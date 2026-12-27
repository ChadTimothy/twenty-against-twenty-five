import Context41
namespace Twenty
set_option maxHeartbeats 1500000

theorem ordinary (h : Nat) (hn : 0<h) (w : (mark h).w=0) (p : Int) (b : p=0 ∨ p=1) :
    both h p=true ∧ ((mark h).q<0 → (mark h).e=0) := by
  have v:=all_good h hn
  simp only [good,w,ite_true,Bool.and_eq_true,decide_eq_true_eq] at v
  rcases b with rfl|rfl
  · exact ⟨v.2.1.2,v.2.1.1⟩
  exact ⟨v.2.2,v.2.1.1⟩

theorem marked (h : Nat) (hn : 0<h) (w : (mark h).w=1) :
    (∃ z ∈ left h, W z=0) ∧
    (∀ z ∈ left h, W z≠0 ∨ (Q z=0 ∧ E z%2=(mark h).e)) ∧
    W (right h) ≥ 2 := by
  have v:=all_good h hn
  simp only [good,ite_eq_right (show ¬(mark h).w=0 by omega),ite_eq_left w,
    Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true,List.all_eq_true] at v
  exact ⟨v.2.1.1,v.2.1.2,v.2.2⟩

theorem blocked (h : Nat) (hn : 0<h) (w : 2≤(mark h).w) :
    (∀ z ∈ left h, W z≠0) ∧ ¬F (right h) := by
  have v:=all_good h hn
  simp only [good,ite_eq_right (show ¬(mark h).w=0 by omega),
    ite_eq_right (show ¬(mark h).w=1 by omega),
    Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at v
  refine ⟨v.2.1,?_⟩
  unfold F
  omega

theorem left_test {h : Nat} {x r z : List Nat} (e : x.Perm (h::r))
    (w : W x=0) (u : W z=0) :
    S (z++r) ↔ attack h z (E x%2) ≤ Q x := by
  have a:=peel e
  have b:=append z r
  unfold S attack
  omega

theorem right_test {h : Nat} {x r : List Nat} (e : x.Perm (h::r))
    (w : W x=0) (u : W (right h) ≤ 1) :
    F (right h++r) ↔ defend h (E x%2) ≤ Q x := by
  have a:=peel e
  have b:=append (right h) r
  unfold F defend
  dsimp
  split <;> omega

theorem b_test {h : Nat} {x r z : List Nat} (e : x.Perm (h::r))
    (v : (mark h).w=1) (u : W z=0) (hz : Q z=0 ∧ E z%2=(mark h).e)
    (q : (mark h).q=0) :
    S (z++r) ↔ F x := by
  have a:=peel e
  have b:=append z r
  unfold F S
  omega

theorem q_marked {h : Nat} (v : (mark h).w=1) : (mark h).q=0 := by
  by_cases ht : h<49
  · have fin : (List.range 49).all (fun h => decide ((mark h).w=1 → (mark h).q=0)) = true := by
      decide +kernel
    exact (of_decide_eq_true (List.all_eq_true.mp fin h (List.mem_range.mpr ht))) v
  have a:=mark_tail h (by omega)
  omega

theorem left_need {x y : List Nat} (hx : Valid x) (m : Step true x y) (s : S y) : F x := by
  obtain ⟨h,r,z,e,hz,rfl⟩ := m
  have hn:=(valid hx e).1
  have a:=peel e
  have b:=append z r
  have g:=s.1
  have u : W z=0 := by omega
  change z ∈ left h at hz
  by_cases o : (mark h).w=0
  · have w : W x=0 := by omega
    have t:=(ordinary h hn o (E x%2) (by omega)).1
    have k:=((both_iff ..).mp t).1 z hz
    have p:=(left_test e w u).mp s
    exact Or.inl ⟨w,by omega⟩
  by_cases v : (mark h).w=1
  · have l:=(marked h hn v).2.1 z hz
    exact (b_test e v u (l.resolve_left (by omega)) (q_marked v)).mp s
  exact False.elim ((blocked h hn (by omega)).1 z hz u)

theorem left_use {x r : List Nat} {h : Nat}
    (w : W x=0) (e : x.Perm (h::r))
    (u : ∃ z ∈ left h, W z=0 ∧ attack h z (E x%2) ≤ Q x) :
    ∃ y, Step true x y ∧ S y := by
  obtain ⟨z,hz,g,k⟩:=u
  exact ⟨z++r,⟨h,r,z,e,hz,rfl⟩,(left_test e w g).mpr k⟩

theorem left_have {x : List Nat} (hx : Valid x) (f : F x) :
    ∃ y, Step true x y ∧ S y := by
  by_cases w : W x=0
  · have hq : Q x≥1-2*(E x%2) := by unfold F at f;omega
    by_cases ng : ∃ n r, x.Perm (n::r) ∧ (mark n).q<0
    · obtain ⟨n,r,e,p⟩:=ng
      have a:=peel e
      have u:=(ordinary n (valid hx e).1 (by omega) (E x%2) (by omega)).1
      obtain ⟨z,y,t,v⟩:=(((both_iff ..).mp u).2.1).resolve_left (by omega)
      exact left_use w e ⟨z,y,t,by omega⟩
    have sel : ∃ n r, x.Perm (n::r) ∧
        (((mark n).q>0 ∧ E x%2=0) ∨ ((mark n).e=1 ∧ E x%2=1)) := by
      by_cases bit : E x%2=0
      · obtain ⟨n,r,e,p⟩:=has_pos (show 0<Q x by omega)
        exact ⟨n,r,e,Or.inl ⟨p,bit⟩⟩
      obtain ⟨n,r,e,p⟩:=has_bit (show E x%2=1 by omega) hx
      exact ⟨n,r,e,Or.inr ⟨p,by omega⟩⟩
    obtain ⟨n,r,e,p⟩:=sel
    have qr : 0≤Q r := by
      apply Int.le_of_not_gt
      intro v
      obtain ⟨i,s,t,g⟩:=has_neg v
      exact ng ⟨i,n::s,e.trans ((t.cons n).trans (List.Perm.swap ..)),g⟩
    have a:=peel e
    have u:=(ordinary n (valid hx e).1 (by omega) (E x%2) (by omega)).1
    obtain ⟨z,y,t,v⟩:=(((both_iff ..).mp u).2.2.1).resolve_left (fun k => k p)
    exact left_use w e ⟨z,y,t,by omega⟩
  · obtain ⟨n,r,e,p⟩:=has_w (show 0<W x by omega)
    have a:=peel e
    have v : (mark n).w=1 := by unfold F at f;omega
    have g:=marked n (valid hx e).1 v
    obtain ⟨z,hz,u⟩:=g.1
    have k:=(g.2.1 z hz).resolve_left (by omega)
    exact ⟨z++r,⟨n,r,z,e,hz,rfl⟩,(b_test e v u k (q_marked v)).mpr f⟩
end Twenty
