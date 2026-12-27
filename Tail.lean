import Twenty
namespace Twenty
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
theorem both_iff (h : Nat) (p : Int) :
    both h p = true ↔
    (∀ z ∈ left h, W z ≠ 0 ∨ attack h z p ≥ 1-2*p) ∧
    ((mark h).q≥0 ∨ ∃ z ∈ left h, W z=0 ∧ attack h z p ≤ 1-2*p) ∧
    (¬(((mark h).q>0 ∧ p=0) ∨ ((mark h).e=1 ∧ p=1)) ∨
      ∃ z ∈ left h, W z=0 ∧ attack h z p ≤ (mark h).q) ∧
    W (right h) ≤ 1 ∧ defend h p ≤ 2*p ∧
    (((mark h).q>0 ∨ ((mark h).q<0 ∧ p=0)) → 2*p≤defend h p) ∧
    (((mark h).q=0 ∧ p=1 ∧ (mark h).e=1) → 1≤defend h p) := by
  simp only [both, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true,
    List.any_eq_true, decide_eq_true_eq, and_assoc]

theorem mark_tail (n : Nat) (a : 49≤n) :
    (mark n).w=0 ∧ 0<(mark n).q ∧ ((mark n).e=0 ∨ (mark n).e=1) ∧
    (mark (n+4)).w=(mark n).w ∧ (mark (n+4)).q=(mark n).q+2 ∧
    (mark (n+4)).e=(mark n).e := by
  unfold mark
  rw [ite_eq_right (show ¬n < 49 by omega),ite_eq_right (show ¬n+4 < 49 by omega)]
  dsimp
  split <;> split <;> omega

theorem splits {n : Nat} (hn : 3≤n) (z : List Nat) :
    z ∈ left n ↔ ∃ a b, 0<a ∧ 0<b ∧ a+b+1=n ∧ z=[a,b] := by
  simp only [left,ite_eq_right (show ¬ n=2 by omega),List.mem_map,List.mem_range]
  constructor
  · rintro ⟨i,h,rfl⟩
    exact ⟨i+1,n-2-i,by omega,by omega,by omega,rfl⟩
  · rintro ⟨a,b,p,q,e,rfl⟩
    exact ⟨a-1,by omega,by rw [show a-1+1=a by omega,show n-2-(a-1)=b by omega]⟩

def Lift (x y : List Nat) := W y=W x ∧ Q y=Q x+2 ∧ E y=E x
theorem lift1 (a b : Nat) (ha : 49≤a) : Lift [a,b] [a+4,b] := by
  have h:=mark_tail a ha
  simp [Lift,W,Q,E,total,plus,empty]
  omega
theorem lift2 (a b : Nat) (hb : 49≤b) : Lift [a,b] [a,b+4] := by
  have h:=mark_tail b hb
  simp [Lift,W,Q,E,total,plus,empty]
  omega

theorem forth (n : Nat) (h : 102≤n) (x : List Nat) (hx : x ∈ left n) :
    ∃ y ∈ left (n+4), Lift x y := by
  obtain ⟨a,b,p,q,e,rfl⟩ := (splits (by omega) x).mp hx
  by_cases ha : 49≤a
  · exact ⟨[a+4,b],(splits (by omega) _).mpr ⟨_,_,by omega,q,by omega,rfl⟩,lift1 a b ha⟩
  · exact ⟨[a,b+4],(splits (by omega) _).mpr ⟨_,_,p,by omega,by omega,rfl⟩,lift2 a b (by omega)⟩

theorem back (n : Nat) (h : 102≤n) (x : List Nat) (hx : x ∈ left (n+4)) :
    ∃ y ∈ left n, Lift y x := by
  obtain ⟨a,b,p,q,e,rfl⟩ := (splits (by omega) x).mp hx
  by_cases ha : 53≤a
  · refine ⟨[a-4,b],(splits (by omega) _).mpr ⟨_,_,by omega,q,by omega,rfl⟩,?_⟩
    have t:=lift1 (a-4) b (by omega)
    rwa [show a-4+4=a by omega] at t
  · refine ⟨[a,b-4],(splits (by omega) _).mpr ⟨_,_,p,by omega,by omega,rfl⟩,?_⟩
    have t:=lift2 a (b-4) (by omega)
    rwa [show b-4+4=b by omega] at t

theorem grow (n : Nat) (h : 102≤n) (p : Int) (hp : both n p=true) :
    both (n+4) p=true := by
  have a:=mark_tail n (by omega)
  have e : ∀ x y, Lift x y → attack (n+4) y p=attack n x p := by
    intro x y hxy
    unfold Lift at hxy
    unfold attack
    omega
  obtain ⟨l,_,v,r,s,t,_⟩ := (both_iff n p).mp hp
  have rh : Lift (right n) (right (n+4)) := by
    have b:=mark_tail (n-2) (by omega)
    simp only [Lift,right,ite_eq_right (show ¬n≤2 by omega),ite_eq_right (show ¬n+4≤2 by omega),
      show n+4-2=n-2+4 by omega,W,Q,E,total,plus,empty]
    omega
  have rr : defend (n+4) p=defend n p := by
    unfold defend
    simp only [rh.1,rh.2.1,rh.2.2,a.2.2.2.2.1,a.2.2.2.2.2]
    omega
  rw [both_iff,rr,rh.1]
  refine ⟨?_,Or.inl (by omega),?_,r,s,fun _ => t (Or.inl (by omega)),by omega⟩
  · intro z hz
    obtain ⟨x,hx,g⟩:=back n h z hz
    rw [e _ _ g,g.1]
    exact l x hx
  · rcases v with v|⟨x,hx,w,u⟩
    · exact Or.inl (by omega)
    obtain ⟨y,hy,g⟩:=forth n h x hx
    exact Or.inr ⟨y,hy,g.1.trans w,by rw [e _ _ g];omega⟩

theorem all_good (n : Nat) (p : 0<n) : good n=true := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n≤105
    · have k:=(List.all_eq_true.mp small) (n-1) (List.mem_range.mpr (by omega))
      simpa only [show n-1+1=n by omega] using k
    obtain ⟨m,rfl⟩ : ∃ m, n=m+4 := ⟨n-4,by omega⟩
    have hm:=ih m (by omega) (by omega)
    have a:=mark_tail m (by omega)
    have b:=mark_tail (m+4) (by omega)
    simp only [good,a.1,b.1,ite_true,Bool.and_eq_true,decide_eq_true_eq] at hm ⊢
    exact ⟨b.2.2.1,⟨by omega,grow m (by omega) 0 hm.2.1.2⟩,grow m (by omega) 1 hm.2.2⟩
end Twenty
