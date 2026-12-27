import Support41
namespace Twenty.Machine
set_option maxHeartbeats 1600000

/-- true is a token, false is a separator. The decoder drops empty runs. -/
def put (x : List Nat) (h : Nat) := if h=0 then x else h::x

def decode : List Nat → Nat → List Bool → List Nat
  | x,h,[] => put x h
  | x,h,true::s => decode x (h+1) s
  | x,h,false::s => decode (put x h) 0 s

def ix (h : Nat) := if h<49 then h else 49+(h-49)%4

theorem index (h : Nat) : ix h<53 := by unfold ix; split <;> omega

theorem fold (h : Nat) :
    (mark (ix h)).w=(mark h).w ∧ (mark (ix h)).e=(mark h).e ∧
    ix (ix h+1)=ix (h+1) ∧
    (mark (ix h+1)).q-(mark (ix h)).q=(mark (h+1)).q-(mark h).q := by
  induction h using Nat.strongRecOn with
  | ind h ih =>
    by_cases p : h<53
    · have t : ix h=h := by unfold ix; split <;> omega
      simp only [t, and_self]
    obtain ⟨n,rfl⟩ : ∃ n,h=n+4 := ⟨h-4,by omega⟩
    have a:=mark_tail n (by omega)
    have b:=mark_tail (n+1) (by omega)
    have r:=ih n (by omega)
    have c : ix (n+4)=ix n := by
      unfold ix
      rw [ite_eq_right (show ¬n+4<49 by omega),ite_eq_right (show ¬n<49 by omega)]
      omega
    have d : ix (n+4+1)=ix (n+1) := by
      unfold ix
      rw [ite_eq_right (show ¬n+4+1<49 by omega),ite_eq_right (show ¬n+1<49 by omega)]
      omega
    rw [c,d,show n+4+1=n+1+4 by omega]
    omega

structure State where
  i : Nat
  w : Nat
  e : Int

def bounded (u : State) := u.i<53 ∧ u.w≤2 ∧ 0≤u.e ∧ u.e<2
def start : State := ⟨0,0,0⟩
def next (u : State) (t : Bool) : State :=
  if t then ⟨ix (u.i+1),u.w,u.e⟩
  else ⟨0,min 2 (u.w+(mark u.i).w),(u.e+(mark u.i).e)%2⟩
def emit (u : State) (t : Bool) : Int :=
  if t then (mark (u.i+1)).q-(mark u.i).q else 0

theorem bounded_next (u : State) (b : bounded u) (t : Bool) :
    bounded (next u t) := by
  have a:=index (u.i+1)
  unfold bounded at b ⊢
  cases t <;> simp [next] <;> omega

def read : State → Int → List Bool → State × Int
  | u,q,[] => (next u false,q)
  | u,q,t::s => read (next u t) (q+emit u t) s

def state (x : List Nat) (h : Nat) : State := ⟨ix h,min 2 (W x),E x%2⟩

theorem put_data (x : List Nat) (h : Nat) :
    W (put x h)=(mark h).w+W x ∧ Q (put x h)=(mark h).q+Q x ∧
    E (put x h)=(mark h).e+E x := by
  unfold put
  split
  · subst h
    rw [show mark 0=⟨0,0,0⟩ by rfl]
    simp
  exact ⟨rfl,rfl,rfl⟩

theorem close (x : List Nat) (h : Nat) :
    next (state x h) false=state (put x h) 0 := by
  have a:=put_data x h
  have b:=fold h
  simp only [next,state,Bool.false_eq_true,ite_false,show ix 0=0 by rfl,State.mk.injEq]
  refine ⟨True.intro,?_,?_⟩ <;> omega

theorem advance (x : List Nat) (h : Nat) :
    next (state x h) true=state x (h+1) := by
  simp [next,state,(fold h).2.2.1]

theorem simulation (s : List Bool) (x : List Nat) (h : Nat) :
    read (state x h) (Q x+(mark h).q) s =
    (state (decode x h s) 0,Q (decode x h s)) := by
  induction s generalizing x h with
  | nil =>
    have a:=put_data x h
    rw [read,decode,close]
    exact Prod.ext rfl (by dsimp;omega)
  | cons t s ih =>
    cases t with
    | true =>
      rw [read,advance,decode,←ih]
      congr 1
      have b:=fold h
      simp only [emit,state,ite_true]
      omega
    | false =>
      rw [read,close,decode,←ih]
      congr 1
      have a:=put_data x h
      simp only [emit,Bool.false_eq_true,ite_false,show (mark 0).q=0 by rfl]
      omega

theorem valid (s : List Bool) (x : List Nat) (h : Nat) (hx : Valid x) :
    Valid (decode x h s) := by
  induction s generalizing x h with
  | nil =>
    simp [decode,put]
    split
    · exact hx
    intro n hn
    rcases List.mem_cons.mp hn with rfl|m
    · omega
    exact hx n m
  | cons t s ih =>
    cases t with
    | true => exact ih _ _ hx
    | false =>
      rw [decode]
      apply ih
      unfold put
      split
      · exact hx
      intro n hn
      rcases List.mem_cons.mp hn with rfl|m
      · omega
      exact hx n m

def first (u : State × Int) :=
  (u.1.w=0 ∧ u.2≥1-2*u.1.e) ∨ (u.1.w=1 ∧ u.2≥2*u.1.e)
def second (u : State × Int) := u.1.w=0 ∧ u.2≥2*u.1.e

theorem machine (s : List Bool) :
    bounded start ∧
    (game (decode [] 0 s).sum true (decode [] 0 s) ↔ first (read start 0 s)) ∧
    (¬game (decode [] 0 s).sum false (decode [] 0 s) ↔ second (read start 0 s)) := by
  have a:=simulation s [] 0
  have b:=outcomes _ (valid s [] 0 (by simp [Valid]))
  change read start 0 s=_ at a
  rw [a,b.1,b.2]
  refine ⟨by unfold bounded start;decide,?_⟩
  simp only [first,second,state,F,S]
  constructor <;> constructor <;> intro <;> omega
end Twenty.Machine
#print axioms Twenty.Machine.machine
