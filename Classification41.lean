import Support41
namespace Twenty
def pairDomain (a b h : Nat) : Prop := h=a ∨ h=b

-- One theorem for the classification asked for in Problem 8.1.
theorem properly_partial :
    Mixed (pairDomain 20 25) weight ∧
    (∀ a b : Nat, (∃ f, Mixed (pairDomain a b) f) → 25 ≤ max a b) ∧
    (∀ (D : Nat → Prop) (f : Nat → Int), Mixed D f →
       ∀ cutoff : Nat, ∃ h, cutoff ≤ h ∧ ¬ D h) := by
  constructor
  · apply sufficient
    · intro h p
      rcases p with rfl | rfl <;> unfold domain <;> decide
    · exact Or.inl rfl
    · exact ⟨25,Or.inr rfl,by decide⟩
  constructor
  · rintro a b ⟨f,m⟩
    obtain ⟨_,h,u,l⟩ := minimum m
    unfold pairDomain at u
    omega
  · intro D f m cutoff
    refine ⟨4*cutoff+50, by omega, ?_⟩
    intro p
    have r := (tail (4*cutoff+50) (by omega)).mp (unique m p).1
    omega
end Twenty
#print axioms Twenty.properly_partial
