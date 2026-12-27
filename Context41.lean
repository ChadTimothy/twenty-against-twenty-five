import Tail
namespace Twenty
set_option maxHeartbeats 2000000

def Valid (x : List Nat) := ∀ n ∈ x, 0<n
def option (t : Bool) (h : Nat) (z : List Nat) : Prop :=
  if t then z ∈ left h else z=right h
def Step (t : Bool) (x y : List Nat) : Prop :=
  ∃ h r z, x.Perm (h::r) ∧ option t h z ∧ y=z++r

theorem append (x y : List Nat) :
    W (x++y)=W x+W y ∧ Q (x++y)=Q x+Q y ∧ E (x++y)=E x+E y := by
  induction x with
  | nil => simp [W,Q,E,total,empty]
  | cons h x ih =>
    simp only [W,Q,E,List.cons_append,total,plus] at *
    omega

theorem permute {x y : List Nat} (p : x.Perm y) :
    W x=W y ∧ Q x=Q y ∧ E x=E y ∧ x.sum=y.sum := by
  induction p with
  | nil => exact ⟨rfl,rfl,rfl,rfl⟩
  | cons _ _ ih =>
    simp only [W,Q,E,List.sum_cons,total,plus] at *
    omega
  | swap =>
    simp only [W,Q,E,List.sum_cons,total,plus]
    omega
  | trans _ _ i j => omega

theorem peel {x r : List Nat} {n : Nat} (p : x.Perm (n::r)) :
    W x=(mark n).w+W r ∧ Q x=(mark n).q+Q r ∧ E x=(mark n).e+E r := by
  have a:=permute p
  exact ⟨a.1,a.2.1,a.2.2.1⟩

theorem valid {x r : List Nat} {n : Nat} (h : Valid x) (p : x.Perm (n::r)) :
    0<n ∧ Valid r :=
  ⟨h n (p.mem_iff.mpr (by simp)),fun a b => h a (p.mem_iff.mpr (by simp [b]))⟩

theorem decrease {x y : List Nat} {t : Bool} (hx : Valid x) (e : Step t x y) :
    y.sum < x.sum ∧ Valid y := by
  obtain ⟨h,r,z,p,m,rfl⟩:=e
  obtain ⟨hh,hr⟩:=valid hx p
  have s : z.sum<h ∧ Valid z := by
    cases t with
    | false =>
      simp [option,right] at m
      split at m <;> subst z <;> simp [Valid] <;> omega
    | true =>
      simp [option,left] at m
      split at m
      · simp at m; subst z; simp [Valid];omega
      · simp only [List.mem_map,List.mem_range] at m
        obtain ⟨i,b,rfl⟩:=m
        simp [Valid]
        omega
  rw [(permute p).2.2.2,List.sum_cons,List.sum_append]
  refine ⟨by omega,?_⟩
  intro a ha
  exact (List.mem_append.mp ha).elim (s.2 a) (hr a)

theorem extracted {x : List Nat} {P : Nat → Prop} (h : ∃ n ∈ x, P n) :
    ∃ n r, x.Perm (n::r) ∧ P n := by
  obtain ⟨n,a,b⟩:=h
  exact ⟨n,_,List.perm_cons_erase a,b⟩

theorem has_w {x : List Nat} (h : 0<W x) : ∃ n r, x.Perm (n::r) ∧ 0<(mark n).w := by
  apply extracted
  induction x with
  | nil => exact False.elim ((Nat.lt_irrefl 0) h)
  | cons a b ih =>
    by_cases ha : 0<(mark a).w
    · exact ⟨a,by simp,ha⟩
    change 0<(mark a).w+W b at h
    obtain ⟨m,h₁,h₂⟩ := ih (by omega)
    exact ⟨m,by simp [h₁],h₂⟩

theorem has_neg {x : List Nat} (h : Q x<0) : ∃ n r, x.Perm (n::r) ∧ (mark n).q<0 := by
  apply extracted
  induction x with
  | nil => exact False.elim ((Int.lt_irrefl 0) h)
  | cons a b ih =>
    by_cases ha : (mark a).q<0
    · exact ⟨a,by simp,ha⟩
    change (mark a).q+Q b<0 at h
    obtain ⟨m,h₁,h₂⟩ := ih (by omega)
    exact ⟨m,by simp [h₁],h₂⟩

theorem has_pos {x : List Nat} (h : 0<Q x) : ∃ n r, x.Perm (n::r) ∧ 0<(mark n).q := by
  apply extracted
  induction x with
  | nil => exact False.elim ((Int.lt_irrefl 0) h)
  | cons a b ih =>
    by_cases ha : 0<(mark a).q
    · exact ⟨a,by simp,ha⟩
    change 0<(mark a).q+Q b at h
    obtain ⟨m,h₁,h₂⟩ := ih (by omega)
    exact ⟨m,by simp [h₁],h₂⟩

theorem has_bit {x : List Nat} (h : E x%2=1) (hx : Valid x) :
    ∃ n r, x.Perm (n::r) ∧ (mark n).e=1 := by
  apply extracted
  induction x with
  | nil => contradiction
  | cons a b ih =>
    have p:=all_good a (hx a (by simp))
    simp only [good,Bool.and_eq_true,decide_eq_true_eq] at p
    by_cases ha : (mark a).e=1
    · exact ⟨a,by simp,ha⟩
    change ((mark a).e+E b)%2=1 at h
    obtain ⟨m,h₁,h₂⟩ := ih (by omega) (fun n hn => hx n (by simp [hn]))
    exact ⟨m,by simp [h₁],h₂⟩
end Twenty
