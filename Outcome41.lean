import Play41
namespace Twenty
set_option maxHeartbeats 1500000

theorem right_need {x y : List Nat} (hx : Valid x) (m : Step false x y) (s : S x) : F y := by
  obtain ⟨h,r,z,e,hz,rfl⟩ := m
  change z=right h at hz
  subst z
  have hn:=(valid hx e).1
  have a:=peel e
  obtain ⟨w,b⟩:=s
  have u:=(ordinary h hn (by omega) (E x%2) (by omega)).1
  have v:=((both_iff ..).mp u).2.2.2
  exact (right_test e w v.1).mpr (Int.le_trans v.2.1 b)

theorem right_have {x : List Nat} (hx : Valid x) (s : ¬S x) :
    ∃ y, Step false x y ∧ ¬F y := by
  by_cases w : W x=0
  · have low : Q x < 2*(E x%2) := by unfold S at s;omega
    have sel : ∃ n r, x.Perm (n::r) ∧
        ((mark n).q>0 ∨ ((mark n).q<0 ∧ E x%2=0) ∨
        ((mark n).q=0 ∧ E x%2=1 ∧ (mark n).e=1 ∧ Q x≤0)) := by
      by_cases p : 0<Q x
      · obtain ⟨n,r,e,u⟩:=has_pos p
        exact ⟨n,r,e,Or.inl u⟩
      by_cases b : E x%2=0
      · obtain ⟨n,r,e,u⟩:=has_neg (show Q x<0 by omega)
        exact ⟨n,r,e,Or.inr (Or.inl ⟨u,b⟩)⟩
      obtain ⟨n,r,e,u⟩:=has_bit (show E x%2=1 by omega) hx
      have a:=peel e
      have v:=(ordinary n (valid hx e).1 (by omega) 1 (by omega)).2
      exact ⟨n,r,e,by omega⟩
    obtain ⟨n,r,e,p⟩:=sel
    have a:=peel e
    have v:=(ordinary n (valid hx e).1 (by omega) (E x%2) (by omega)).1
    have u:=((both_iff ..).mp v).2.2.2
    refine ⟨right n++r,⟨n,r,right n,e,rfl,rfl⟩,?_⟩
    rw [right_test e w u.1]
    omega
  obtain ⟨n,r,e,p⟩:=has_w (show 0<W x by omega)
  have t:=(valid hx e).1
  by_cases b : (mark n).w=1
  · refine ⟨right n++r,⟨n,r,right n,e,rfl,rfl⟩,?_⟩
    have a:=(append (right n) r).1
    have v:=(marked n t b).2.2
    unfold F
    omega
  cases r with
  | nil =>
    refine ⟨right n,⟨n,[],right n,e,rfl,(List.append_nil _).symm⟩,?_⟩
    exact (blocked n t (by omega)).2
  | cons i y =>
    refine ⟨right i++n::y,⟨i,n::y,right i,e.trans (List.Perm.swap ..),rfl,rfl⟩,?_⟩
    have a:=(append (right i) (n::y)).1
    have g : W (n::y)=(mark n).w+W y := rfl
    unfold F
    omega

/-- Normal play with a move bound. The bound does not truncate any legal
line when set to the original token total. -/
def game : Nat → Bool → List Nat → Prop
  | 0,_,_ => False
  | k+1,t,x => ∃ y, Step t x y ∧ ¬ game k (!t) y

theorem by_fuel (k : Nat) (x : List Nat) (hx : Valid x) (hs : x.sum≤k) :
    (game k true x ↔ F x) ∧ (¬game k false x ↔ S x) := by
  induction k generalizing x with
  | zero =>
    cases x with
    | nil => simp [game,F,S,W,Q,E,total,empty]
    | cons h r =>
      have p:=hx h (by simp)
      rw [List.sum_cons] at hs
      omega
  | succ k ih =>
    constructor
    · constructor
      · rw [game]
        rintro ⟨y,m,s⟩
        have d:=decrease hx m
        exact left_need hx m ((ih y d.2 (by omega)).2.mp s)
      · intro f
        obtain ⟨y,m,s⟩:=left_have hx f
        have d:=decrease hx m
        rw [game]
        exact ⟨y,m,(ih y d.2 (by omega)).2.mpr s⟩
    · rw [game]
      constructor
      · intro nt
        apply Classical.byContradiction
        intro ns
        obtain ⟨y,m,f⟩:=right_have hx ns
        have d:=decrease hx m
        exact nt ⟨y,m,fun p => f ((ih y d.2 (by omega)).1.mp p)⟩
      · rintro s ⟨y,m,f⟩
        have d:=decrease hx m
        exact f ((ih y d.2 (by omega)).1.mpr (right_need hx m s))

theorem outcomes (x : List Nat) (hx : Valid x) :
    (game x.sum true x ↔ F x) ∧ (¬game x.sum false x ↔ S x) :=
  by_fuel x.sum x hx (Nat.le_refl _)
end Twenty
#print axioms Twenty.outcomes
