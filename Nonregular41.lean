import Machine41

/-! The second-player language of 0.41 : 0.13 is not regular.
The test words all have positive unary runs, with a single separator
between runs and no leading or trailing separators. The token is true.
The original decoder collects the runs in reverse order. -/
namespace Twenty.Nonregular

/-- Neither starting player wins by moving first. -/
def P (word : List Bool) : Prop :=
  let x := Machine.decode [] 0 word
  ¬game x.sum true x ∧ ¬game x.sum false x

def tokens (h : Nat) := List.replicate h true

/-- n copies of a unary heap followed by a delimiter. -/
def blocks (h : Nat) : Nat → List Bool
  | 0 => []
  | n+1 => tokens h ++ false :: blocks h n

def front (m : Nat) := blocks 20 (m+1)
def back (n : Nat) := blocks 25 n ++ tokens 25

theorem decode_tokens (h : Nat) (x : List Nat) (k : Nat) (w : List Bool) :
    Machine.decode x k (tokens h ++ w) = Machine.decode x (k+h) w := by
  induction h generalizing k with
  | zero => simp [tokens]
  | succ h ih =>
    rw [show tokens (h+1) = true :: tokens h from List.replicate_succ,
      List.cons_append, Machine.decode, ih]
    rw [show k+1+h=k+(h+1) by omega]

theorem decode_blocks (h n : Nat) (pos : 0<h) (x : List Nat) (w : List Bool) :
    Machine.decode x 0 (blocks h n ++ w) =
    Machine.decode (List.replicate n h ++ x) 0 w := by
  induction n generalizing x with
  | zero => simp [blocks]
  | succ n ih =>
    rw [blocks,List.append_assoc,decode_tokens,Nat.zero_add,List.cons_append,
      Machine.decode,Machine.put,ite_eq_right (show ¬h=0 by omega),ih,
      List.replicate_succ',List.append_assoc]
    rfl

theorem decode_test (m n : Nat) :
    Machine.decode [] 0 (front m ++ back n) = two (n+1) (m+1) := by
  unfold front back
  rw [decode_blocks _ _ (by decide),List.append_nil,decode_blocks _ _ (by decide)]
  rw [←List.append_nil (tokens 25),decode_tokens,Nat.zero_add,Machine.decode]
  unfold two
  rw [List.replicate_succ (n:=n),List.cons_append]
  rfl

/-- These words detect equality of two arbitrary natural numbers. -/
theorem equality_test (m n : Nat) : P (front m ++ back n) ↔ m=n := by
  unfold P
  rw [decode_test]
  have h := pair (n+1) (m+1)
  change (¬game (two (n+1) (m+1)).sum true (two (n+1) (m+1)) ∧
    ¬game (two (n+1) (m+1)).sum false (two (n+1) (m+1))) ↔ m=n
  rw [h.1,h.2]
  omega

/-- A single common suffix distinguishes any two unequal prefixes. -/
theorem separated {m n : Nat} (hne : m≠n) :
    P (front m ++ back m) ∧ ¬P (front n ++ back m) := by
  rw [equality_test,equality_test]
  exact ⟨rfl,Ne.symm hne⟩

universe u
variable {σ : Type u}

/-- The hypothesis concerns only well-formed test words. -/
def Agrees (step : σ → Bool → σ) (initial : σ) (accept : σ → Prop) : Prop :=
  ∀ m n, accept ((front m ++ back n).foldl step initial) ↔ P (front m ++ back n)

theorem prefixes_injective (step : σ → Bool → σ) (initial : σ) (accept : σ → Prop)
    (ok : Agrees step initial accept) {i j : Nat}
    (eq : (front i).foldl step initial = (front j).foldl step initial) : i=j := by
  have h := (ok i i).mpr ((equality_test i i).mpr rfl)
  rw [List.foldl_append,eq,←List.foldl_append] at h
  exact ((equality_test j i).mp ((ok j i).mp h)).symm

private theorem map_nodup (f : Nat → σ) (inj : ∀ i j, f i = f j → i=j)
    (xs : List Nat) (nd : xs.Nodup) : (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp nd
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih b⟩
    intro bad
    obtain ⟨y,mem,e⟩ := List.mem_map.mp bad
    exact a ((inj y x e) ▸ mem)

/-- Even if the ambient state type is infinite, no finite list can cover
the reached prefixes of a recognizer agreeing on the test words. -/
theorem unbounded (step : σ → Bool → σ) (initial : σ) (accept : σ → Prop)
    (ok : Agrees step initial accept) (states : List σ) :
    ∃ i, i ≤ states.length ∧ (front i).foldl step initial ∉ states := by
  let f := fun i => (front i).foldl step initial
  have inj : ∀ i j, f i=f j → i=j :=
    fun _ _ h => prefixes_injective step initial accept ok h
  have nd := map_nodup f inj (List.range (states.length+1)) List.nodup_range
  apply Classical.byContradiction
  intro bad
  have sub : (List.range (states.length+1)).map f ⊆ states := by
    intro y hy
    obtain ⟨i,mem,rfl⟩ := List.mem_map.mp hy
    have hi := List.mem_range.mp mem
    apply Classical.byContradiction
    exact fun nmem => bad ⟨i,by omega,nmem⟩
  have h := nd.length_le_of_subset sub
  rw [List.length_map,List.length_range] at h
  omega

/-- No finite deterministic recognizer works, even allowing arbitrary
answers outside the family of words used here. -/
theorem no_finite_agreement (step : σ → Bool → σ) (initial : σ) (accept : σ → Prop)
    (states : List σ) (finite : ∀ s, s ∈ states) : ¬Agrees step initial accept := by
  intro ok
  obtain ⟨_,_,h⟩ := unbounded step initial accept ok states
  exact h (finite _)

/-- Nonregularity for P with the exact decoder of Machine41. -/
theorem nonregular (step : σ → Bool → σ) (initial : σ) (accept : σ → Prop)
    (states : List σ) (finite : ∀ s, s ∈ states) :
    ¬ (∀ w : List Bool, accept (w.foldl step initial) ↔ P w) := by
  intro h
  exact no_finite_agreement step initial accept states finite
    (fun i j => h (front i ++ back j))
/-- Usual presentation of an arbitrary k-state DFA. -/
theorem no_dfa (k : Nat) (step : Fin k → Bool → Fin k)
    (initial : Fin k) (accept : Fin k → Prop) :
    ¬ (∀ w : List Bool, accept (w.foldl step initial) ↔ P w) :=
  nonregular step initial accept (List.finRange k) List.mem_finRange

private theorem blocks_length (h n : Nat) : (blocks h n).length = (h+1)*n := by
  induction n with
  | zero => simp [blocks]
  | succ n ih =>
    simp only [blocks,List.length_append,List.length_cons,tokens,List.length_replicate,
      ih,Nat.mul_succ]
    omega

theorem test_length (m n : Nat) :
    (front m ++ back n).length = 21*m + 26*n + 46 := by
  simp only [front,back,List.length_append,blocks_length,tokens,List.length_replicate]
  omega

/-- Any k-state DFA makes an error on a well-formed word of length
at most 47*k + 46. No behavior on other inputs is prescribed. -/
theorem short_error (k : Nat) (step : Fin k → Bool → Fin k)
    (initial : Fin k) (accept : Fin k → Prop) :
    ∃ i j, i ≤ k ∧ j ≤ k ∧ (front i ++ back j).length ≤ 47*k+46 ∧
      ¬ (accept ((front i ++ back j).foldl step initial) ↔ P (front i ++ back j)) := by
  apply Classical.byContradiction
  intro bad
  have ok : ∀ i j, i≤k → j≤k →
      (accept ((front i ++ back j).foldl step initial) ↔ P (front i ++ back j)) := by
    intro i j hi hj
    apply Classical.byContradiction
    intro fail
    exact bad ⟨i,j,hi,hj,by rw [test_length]; omega,fail⟩
  let f := fun i => (front i).foldl step initial
  have inj : ∀ i j, i≤k → j≤k → f i = f j → i=j := by
    intro i j hi hj eq
    have a := (ok i i hi hi).mpr ((equality_test i i).mpr rfl)
    unfold f at eq
    rw [List.foldl_append,eq,←List.foldl_append] at a
    exact ((equality_test j i).mp ((ok j i hj hi).mp a)).symm
  have distinct : ∀ n, n≤k+1 → ((List.range n).map f).Nodup := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro hn
      rw [List.range_succ,List.map_append,List.map_singleton,List.nodup_append]
      refine ⟨ih (by omega),by simp,?_⟩
      intro a ha b hb
      obtain ⟨i,mem,rfl⟩ := List.mem_map.mp ha
      have lt := List.mem_range.mp mem
      have e : b = f n := List.mem_singleton.mp hb
      rw [e]
      intro eq
      have := inj i n (by omega) (by omega) eq
      omega
  have h := (distinct (k+1) (Nat.le_refl _)).length_le_of_subset
    (l₂:=List.finRange k) (fun {_} _ => List.mem_finRange _)
  rw [List.length_map,List.length_range,List.length_finRange] at h
  omega
end Twenty.Nonregular

#print axioms Twenty.Nonregular.equality_test
#print axioms Twenty.Nonregular.unbounded
#print axioms Twenty.Nonregular.nonregular
#print axioms Twenty.Nonregular.short_error
