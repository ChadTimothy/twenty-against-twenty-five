import Outcome41
namespace Twenty
set_option maxHeartbeats 1500000

def cost (f : Nat → Int) : List Nat → Int
  | [] => 0
  | h::x => f h + cost f x

def On (D : Nat → Prop) (x : List Nat) := ∀ h ∈ x, D h
structure Mixed (D : Nat → Prop) (f : Nat → Int) : Prop where
  positive_sizes : ∀ h, D h → 0<h
  positive : ∃ h, D h ∧ 0<f h
  negative : ∃ h, D h ∧ f h<0
  rule : ∀ x, On D x →
    (game x.sum true x ↔ 0<cost f x) ∧ (¬game x.sum false x ↔ 0≤cost f x)

def domain (h : Nat) := 0<h ∧ (mark h).w=0 ∧ (mark h).e=0
def weight (h : Nat) := (mark h).q

theorem repeated (n h : Nat) (f : Nat → Int) :
    cost f (List.replicate n h)=n*f h := by
  induction n with
  | zero => simp [cost]
  | succ n ih =>
    rw [List.replicate_succ,cost,ih]
    simp [Int.add_mul,Int.add_comm]

theorem joined (x y : List Nat) (f : Nat → Int) : cost f (x++y)=cost f x+cost f y := by
  induction x with
  | nil => simp [cost]
  | cons h x ih => simp [cost,ih,Int.add_assoc]

variable {D : Nat → Prop} {f : Nat → Int}

theorem on_rep {h : Nat} (u : D h) (n : Nat) : On D (List.replicate n h) := by
  intro i hi
  have t:=(List.mem_replicate.mp hi).2
  exact t.symm ▸ u

theorem on_app {x y : List Nat} (u : On D x) (v : On D y) : On D (x++y) := by
  intro i hi
  exact (List.mem_append.mp hi).elim (u i) (v i)

theorem sign (m : Mixed D f) {x : List Nat} (u : On D x) :
    (F x ↔ 0<cost f x) ∧ (S x ↔ 0≤cost f x) := by
  have p:=outcomes x (fun h b => m.positive_sizes h (u h b))
  rw [←p.1,←p.2]
  exact m.rule x u

theorem zeroes (m : Mixed D f) {x : List Nat} (u : On D x) (c : cost f x=0) :
    W x=0 ∧ Q x=0 ∧ E x%2=0 := by
  have t:=sign m u
  unfold F S at t
  omega

theorem cancels (m : Mixed D f) {a b : Nat} (u : D a) (v : D b)
    (s : 0<f a) (t : f b<0) : (mark a).w=0 ∧ (mark b).w=0 := by
  let i:=(-f b).toNat
  let j:=(f a).toNat
  have i₁ : (i:Int)= -f b := by unfold i;omega
  have j₁ : (j:Int)= f a := by unfold j;omega
  have c : cost f (List.replicate i a ++ List.replicate j b)=0 := by
    rw [joined,repeated,repeated,i₁,j₁,Int.neg_mul,Int.mul_comm (f b)]
    omega
  have z:=(zeroes m (on_app (on_rep u i) (on_rep v j)) c).1
  have y:=(append (List.replicate i a) (List.replicate j b)).1
  have rep : ∀ n h, 0<n → W (List.replicate n h)=0 → (mark h).w=0 := by
    intro n h hn hw
    cases n with
    | zero => omega
    | succ n =>
      rw [List.replicate_succ] at hw
      change (mark h).w+W _=0 at hw
      omega
  exact ⟨rep i a (by omega) (by omega),rep j b (by omega) (by omega)⟩

theorem clean (m : Mixed D f) {h : Nat} (u : D h) : (mark h).w=0 := by
  by_cases p : 0<f h
  · obtain ⟨b,v,t⟩:=m.negative
    exact (cancels m u v p t).1
  by_cases q : f h<0
  · obtain ⟨a,v,t⟩:=m.positive
    exact (cancels m v u t q).2
  have z:=(zeroes m (x:=[h]) (by simpa [On] using u) (by simp [cost];omega)).1
  simpa [W,total,plus,empty] using z

theorem small_tags (h : Nat) :
    ((mark h).q<0 → h=20) ∧ (0<(mark h).q → 25≤h) := by
  by_cases ht : h<49
  · have a : (List.range 49).all (fun i => decide
        (((mark i).q<0 → i=20) ∧ (0<(mark i).q → 25≤i)))=true := by
      decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp a h (List.mem_range.mpr ht))
  have a:=mark_tail h (by omega)
  omega

theorem signs (m : Mixed D f) {h : Nat} (u : D h) :
    (f h<0 → h=20) ∧ (0<f h → 0<(mark h).q) ∧ (f h=0 → (mark h).q=0 ∧ (mark h).e=0) := by
  have a:=clean m u
  have b:=small_tags h
  have c:=all_good h (m.positive_sizes h u)
  simp only [good, Bool.and_eq_true,decide_eq_true_eq] at c
  have k:=c.1
  have t:=sign m (x:=[h]) (by simpa [On] using u)
  simp [F,S,W,Q,E,total,plus,empty,cost,a] at t
  omega

theorem twenty (m : Mixed D f) : D 20 ∧ f 20<0 := by
  obtain ⟨h,u,t⟩:=m.negative
  have a:=(signs m u).1 t
  subst h
  exact ⟨u,t⟩

theorem neg_rep (n : Nat) :
    W (List.replicate n 20)=0 ∧ Q (List.replicate n 20)= -(n:Int) ∧ E (List.replicate n 20)=0 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [List.replicate_succ]
    have t:=peel (List.Perm.refl (20 :: List.replicate n 20))
    rw [show mark 20=⟨0,-1,0⟩ by rfl] at t
    simp only at t
    omega

theorem unique (m : Mixed D f) {h : Nat} (u : D h) :
    domain h ∧ f h= -f 20 * weight h := by
  have cleanh:=clean m u
  refine ⟨⟨m.positive_sizes h u,cleanh,?_⟩,?_⟩
  all_goals
    have c:=signs m u
    by_cases a : f h<0
    · have e:=c.1 a
      subst h
      first | rfl | simp [weight, show (mark 20).q= -1 by rfl]
    by_cases b : f h=0
    · obtain ⟨k,l⟩:=c.2.2 b
      first | exact l | simp [weight,k,b]
    have j:=c.2.1 (by omega)
    let n:=(mark h).q.toNat
    have jn : (n:Int)=(mark h).q := by unfold n;omega
    have r:=neg_rep n
    have t:=sign m (on_app (x:=[h]) (by simpa [On] using u) (on_rep (twenty m).1 n))
    rw [joined,repeated,jn] at t
    have o:=all_good h (m.positive_sizes h u)
    simp only [good,Bool.and_eq_true,decide_eq_true_eq] at o
    have bit:=o.1
    have z : f h+(mark h).q*f 20=0 ∧ (mark h).e=0 := by
      simp only [F,S,List.singleton_append,cost,Int.add_zero] at t
      have i:=peel (List.Perm.refl (h :: List.replicate n 20))
      omega
    first | exact z.2 | rw [weight,Int.neg_mul,Int.mul_comm];omega
end Twenty
