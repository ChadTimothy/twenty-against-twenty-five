import Mixed41
namespace Twenty
set_option maxHeartbeats 1000000
variable {D : Nat → Prop}

theorem on_domain {x : List Nat} (v : On domain x) :
    Valid x ∧ W x=0 ∧ E x=0 ∧ Q x=cost weight x := by
  induction x with
  | nil => simp [Valid,W,E,Q,cost,total,empty]
  | cons h r ih =>
    have d:=v h (by simp)
    have p:=ih (fun i g => v i (by simp [g]))
    have k:=peel (List.Perm.refl (h::r))
    refine ⟨fun i b => (v i b).1,?_⟩
    unfold domain at d
    rw [cost,weight]
    omega

theorem sufficient (d : ∀ h, D h → domain h) (a : D 20)
    (b : ∃ h, D h ∧ 0<weight h) : Mixed D weight where
  positive_sizes := fun h u => (d h u).1
  positive := b
  negative := ⟨20,a,by decide⟩
  rule := by
    intro x u
    have p:=on_domain (x:=x) (fun i g => d i (u i g))
    have o:=outcomes x p.1
    rw [o.1,o.2]
    unfold F S
    omega

theorem criterion (D : Nat → Prop) :
    (∃ f, Mixed D f) ↔
    (∀ h, D h → domain h) ∧ D 20 ∧ (∃ h, D h ∧ 0<weight h) := by
  constructor
  · rintro ⟨f,m⟩
    obtain ⟨h,u,v⟩:=m.positive
    exact ⟨fun _ p => (unique m p).1,(twenty m).1,h,u,(signs m u).2.1 v⟩
  · rintro ⟨d,a,b⟩
    exact ⟨weight,sufficient d a b⟩

theorem largest : Mixed domain weight :=
  sufficient (fun _ u => u) (by unfold domain;decide)
    ⟨25,by unfold domain;decide,by decide⟩

theorem minimum {f : Nat → Int} (m : Mixed D f) : D 20 ∧ ∃ h, D h ∧ 25≤h := by
  obtain ⟨h,u,v⟩:=m.positive
  exact ⟨(twenty m).1,h,u,(small_tags h).2 ((signs m u).2.1 v)⟩

theorem tail (h : Nat) (p : 49≤h) : domain h ↔ (h%4=0 ∨ h%4=1) := by
  induction h using Nat.strongRecOn with
  | ind h ih =>
    by_cases a : h<53
    · have d : h=49 ∨ h=50 ∨ h=51 ∨ h=52 := by omega
      rcases d with rfl|rfl|rfl|rfl <;> unfold domain <;> decide
    obtain ⟨n,rfl⟩ : ∃ n, h=n+4 := ⟨h-4,by omega⟩
    have e:=ih n (by omega) (by omega)
    have b:=mark_tail n (by omega)
    unfold domain at e ⊢
    rw [b.2.2.2.1,b.2.2.2.2.2,show (n+4)%4=n%4 by omega,←e]
    exact and_congr (by omega) (Iff.rfl)
def two (m n : Nat) := List.replicate m 25 ++ List.replicate n 20

theorem pair (m n : Nat) :
    (game (two m n).sum true (two m n) ↔ n<m) ∧
    (¬game (two m n).sum false (two m n) ↔ n≤m) := by
  have r:=largest.rule (two m n) (on_app
    (on_rep (show domain 25 by unfold domain;decide) m)
    (on_rep (show domain 20 by unfold domain;decide) n))
  rw [two,joined,repeated,repeated,show weight 20= -1 by rfl,show weight 25=1 by rfl] at r
  simp only [Int.mul_one,Int.mul_neg] at r
  unfold two
  rw [r.1,r.2]
  constructor <;> constructor <;> omega
end Twenty
#print axioms Twenty.pair
#print axioms Twenty.criterion
#print axioms Twenty.unique
#print axioms Twenty.tail
