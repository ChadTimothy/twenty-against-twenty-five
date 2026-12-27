import Support41
/-! A direct zero test with an independent up. Removing up leaves the
base game. Right can instead change up to star, realized by heap 2. -/
namespace Twenty.Unit
set_option maxHeartbeats 3000000

def withUp : Nat → Bool → List Nat → Prop
  | 0,_,_ => False
  | n+1,t,x =>
    (¬game n (!t) (if t then x else 2::x)) ∨
    (∃ y, Step t x y ∧ ¬withUp n (!t) y)

theorem at_single {t : Bool} {h : Nat} {x : List Nat} :
    Step t [h] x ↔ option t h x := by
  constructor
  · rintro ⟨a,r,z,p,o,rfl⟩
    have l := p.length_eq
    simp at l
    subst r
    have e : h=a := by simpa using p.mem_iff.mp (show h ∈ [h] by simp)
    subst a
    simpa using o
  · intro e
    exact ⟨h,[],x,List.Perm.refl _,e,(List.append_nil _).symm⟩

theorem split_check (y : List Nat) (m : Step true [20] y) :
    ¬ F (2::y) := by
  have c : ∀ z ∈ left 20, ¬ F (2::z) := by
    unfold F
    decide +kernel
  exact c y (at_single.mp m)

theorem up_cancels : ¬withUp 23 true [20] ∧ ¬withUp 23 false [20] := by
  constructor
  · rw [withUp]
    rintro (a|⟨y,m,b⟩)
    · have r := (by_fuel 22 [20] (by simp [Valid]) (by decide)).2.mp a
      exact (by unfold S; decide : ¬ S [20]) r
    · apply b
      rw [withUp]
      left
      have d := decrease (by simp [Valid] : Valid [20]) m
      have v : Valid (2::y) := by
        intro i hi
        rcases List.mem_cons.mp hi with rfl|h
        · decide
        exact d.2 i h
      have u := d.1
      change y.sum < 20 at u
      exact fun h => split_check y m ((by_fuel 21 (2::y) v (by simp; omega)).1.mp h)
  · rw [withUp]
    rintro (a|⟨y,m,b⟩)
    · apply a
      exact (by_fuel 22 [2,20] (by simp [Valid]) (by decide)).1.mpr (by unfold F;decide)
    · have e : y=[18] := at_single.mp m
      subst y
      apply b
      rw [withUp]
      left
      exact (by_fuel 21 [18] (by simp [Valid]) (by decide)).2.mpr (by unfold S;decide)

end Twenty.Unit
#print axioms Twenty.Unit.up_cancels
