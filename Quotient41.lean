import Support41
/-! Exact equivalence under arbitrary additional heaps, Twenty §7.
Use raw minimax with either starter. A common additive test context
with the opposite score and matching bit distinguishes the classes. -/
namespace Twenty.Quotient
set_option maxHeartbeats 3000000
def agree (x y : List Nat) : Prop :=
  ∀ z : List Nat, Valid z → ∀ t : Bool,
    game (x++z).sum t (x++z) ↔ game (y++z).sum t (y++z)
def same (x y : List Nat) : Prop :=
  (W x ≥ 2 ∧ W y ≥ 2) ∨
  (W x = W y ∧ Q x = Q y ∧ E x % 2 = E y % 2)

theorem ordinary (q e : Int) :
    ∃ z, Valid z ∧ W z=0 ∧ Q z=q ∧ E z=e%2 := by
  let r := two q.toNat (-q).toNat
  have a : On domain r := on_app
    (on_rep (show domain 25 by unfold domain;decide) _)
    (on_rep (show domain 20 by unfold domain;decide) _)
  obtain ⟨v,w,u,b⟩ := on_domain a
  have eq : Q r = q := by
    rw [b]
    unfold r two
    rw [joined,repeated,repeated,show weight 25=1 by rfl,show weight 20= -1 by rfl]
    simp only [Int.mul_one,Int.mul_neg]
    omega
  by_cases h : e%2=0
  · exact ⟨r,v,w,eq,u.trans h.symm⟩
  refine ⟨2::r,?_,?_,?_,?_⟩
  · intro i hi
    rcases List.mem_cons.mp hi with rfl|hh
    · decide
    exact v i hh
  · exact (peel (List.Perm.refl (2::r))).1.trans (by rw [w];rfl)
  · exact (peel (List.Perm.refl (2::r))).2.1.trans (by rw [eq];exact Int.zero_add q)
  · exact (peel (List.Perm.refl (2::r))).2.2.trans (by rw [show (mark 2).e=1 by rfl];omega)

theorem realize (w : Nat) (q e : Int) (hw : w≤1) :
    ∃ z, Valid z ∧ W z=w ∧ Q z=q ∧ E z=e%2 := by
  obtain ⟨r,v,a,b,c⟩ := ordinary q e
  cases w with
  | zero => exact ⟨r,v,a,b,c⟩
  | succ w =>
    have : w=0 := by omega
    subst w
    refine ⟨5::r,?_,?_,?_,?_⟩
    · intro i hi
      rcases List.mem_cons.mp hi with rfl|hh
      · decide
      exact v i hh
    · exact (peel (List.Perm.refl (5::r))).1.trans (by rw [a];rfl)
    · exact (peel (List.Perm.refl (5::r))).2.1.trans (by rw [b];exact Int.zero_add q)
    · exact (peel (List.Perm.refl (5::r))).2.2.trans (by rw [c];exact Int.zero_add _)

theorem joinedValid {x z : List Nat} (v : Valid x) (w : Valid z) :
    Valid (x++z) := fun h m => (List.mem_append.mp m).elim (v h) (w h)

variable {x y : List Nat}
def tests (x y : List Nat) :=
  ∀ z, Valid z → (F (x++z) ↔ F (y++z)) ∧ (S (x++z) ↔ S (y++z))

theorem connection (a : Valid x) (b : Valid y) : agree x y ↔ tests x y := by
  constructor
  · intro h z v
    have p := outcomes _ (joinedValid a v)
    have q := outcomes _ (joinedValid b v)
    rw [←p.1,←p.2,←q.1,←q.2]
    exact ⟨h z v true,not_congr (h z v false)⟩
  · intro h z v t
    have p := outcomes _ (joinedValid a v)
    have q := outcomes _ (joinedValid b v)
    cases t with
    | true => exact p.1.trans ((h z v).1.trans q.1.symm)
    | false =>
      have neg := p.2.trans ((h z v).2.trans q.2.symm)
      exact Classical.not_not.symm.trans ((not_congr neg).trans Classical.not_not)

theorem probe (h : tests x y) :
    (W x=0 → W y=0 ∧ Q x=Q y ∧ E x%2=E y%2) ∧
    (W x=1 → W y=1 → Q y-Q x ≥ 2*((E y+E x%2)%2)) ∧
    (W x=1 → W y<2) := by
  obtain ⟨z,v,a,b,c⟩ := ordinary (-Q x) (E x)
  have m := h z v
  have ax := append x z
  have ay := append y z
  unfold F S at m
  rw [ax.1,ax.2.1,ax.2.2,ay.1,ay.2.1,ay.2.2,a,b,c] at m
  omega

theorem exact_classes (a : Valid x) (b : Valid y) : agree x y ↔ same x y := by
  rw [connection a b]
  constructor
  · intro r
    have f := probe r
    have g := probe (x:=y) (y:=x) (fun z v => ⟨(r z v).1.symm,(r z v).2.symm⟩)
    unfold same
    omega
  · intro r z _
    have ax := append x z
    have ay := append y z
    unfold F S
    rw [ax.1,ax.2.1,ax.2.2,ay.1,ay.2.1,ay.2.2]
    unfold same at r
    omega
end Twenty.Quotient
#print axioms Twenty.Quotient.exact_classes
#print axioms Twenty.Quotient.realize
