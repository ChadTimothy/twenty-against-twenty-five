import Context41
namespace Twenty.Digits
-- The low three bits permit zero, one or two positive survivors.
def shape (d k h : Nat) : List Nat → Prop
 | [] => d%2=1 ∧ h=k
 | [a] => d/2%2=1 ∧ 0<a ∧ a+k=h
 | [a,b] => d/4%2=1 ∧ 0<a ∧ 0<b ∧ a+b+k=h
 | _ => False

def legal (t : Bool) (h : Nat) (z : List Nat) :=
  shape (if t then 4 else 1) 1 h z ∨ shape (if t then 1 else 3) 2 h z

theorem left_iff (h : Nat) (z : List Nat) :
    z ∈ left h ↔ (h=2 ∧ z=[]) ∨ ∃ a b : Nat, 0<a ∧ 0<b ∧ a+b+1=h ∧ z=[a,b] := by
  by_cases e : h=2
  · subst h
    simp [left]
    intros
    omega
  simp only [left,ite_eq_right e,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨i,l,rfl⟩
    exact Or.inr ⟨i+1,h-2-i,by omega,by omega,by omega,rfl⟩
  · rintro (⟨rfl,_⟩|⟨a,b,p,q,f,rfl⟩)
    · contradiction
    exact ⟨a-1,by omega,by rw [show a-1+1=a by omega,show h-2-(a-1)=b by omega]⟩

theorem digits (t : Bool) {h : Nat} (p : 0<h) (z : List Nat) :
    legal t h z ↔ option t h z := by
  match z with
  | [] | [_] | [_,_] | _::_::_::_ =>
    cases t <;> by_cases w : h≤2 <;> simp [legal,shape,option,left_iff,right,w] <;> try omega
    all_goals
      constructor
      · rintro ⟨u,v,b⟩; exact ⟨_,u,_,v,b,rfl,rfl⟩
      · rintro ⟨_,u,_,v,b,rfl,rfl⟩;exact ⟨u,v,b⟩

theorem moves (t : Bool) {x y : List Nat} (v : Valid x) :
    (∃ h r z, x.Perm (h::r) ∧ legal t h z ∧ y=z++r) ↔ Step t x y := by
  constructor
  · rintro ⟨h,r,z,p,m,e⟩
    exact ⟨h,r,z,p,(digits t (v h (p.mem_iff.mpr (by simp))) z).mp m,e⟩
  · rintro ⟨h,r,z,p,m,e⟩
    exact ⟨h,r,z,p,(digits t (v h (p.mem_iff.mpr (by simp))) z).mpr m,e⟩
end Twenty.Digits
#print axioms Twenty.Digits.moves
