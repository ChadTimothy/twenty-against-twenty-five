import Init
namespace Twenty
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000
structure Tag where
  w : Nat
  q : Int
  e : Int
deriving DecidableEq
def mark (n : Nat) : Tag :=
  if n < 49 then
    match n with
    | 0 => ⟨0,0,0⟩
    | 1 => ⟨2,0,0⟩
    | 2 => ⟨0,0,1⟩
    | 3 => ⟨2,0,0⟩
    | 4 => ⟨0,0,0⟩
    | 5 => ⟨1,0,0⟩
    | 6 => ⟨2,0,0⟩
    | 7 => ⟨0,0,0⟩
    | 8 => ⟨2,0,0⟩
    | 9 => ⟨0,0,1⟩
    | 10 => ⟨1,0,1⟩
    | 11 => ⟨0,0,0⟩
    | 12 => ⟨0,0,1⟩
    | 13 => ⟨2,0,0⟩
    | 14 => ⟨0,0,0⟩
    | 15 => ⟨1,0,0⟩
    | 16 => ⟨0,0,1⟩
    | 17 => ⟨0,0,0⟩
    | 18 => ⟨0,0,0⟩
    | 19 => ⟨0,0,1⟩
    | 20 => ⟨0,-1,0⟩
    | 21 => ⟨0,0,0⟩
    | 22 => ⟨0,0,1⟩
    | 23 => ⟨0,0,1⟩
    | 24 => ⟨0,0,0⟩
    | 25 => ⟨0,1,0⟩
    | 26 => ⟨0,0,1⟩
    | 27 => ⟨0,0,0⟩
    | 28 => ⟨0,0,0⟩
    | 29 => ⟨0,0,1⟩
    | 30 => ⟨0,1,1⟩
    | 31 => ⟨0,0,0⟩
    | 32 => ⟨0,2,0⟩
    | 33 => ⟨0,0,1⟩
    | 34 => ⟨0,0,0⟩
    | 35 => ⟨0,1,0⟩
    | 36 => ⟨0,0,1⟩
    | 37 => ⟨0,2,1⟩
    | 38 => ⟨0,0,0⟩
    | 39 => ⟨0,3,0⟩
    | 40 => ⟨0,1,1⟩
    | 41 => ⟨0,0,0⟩
    | 42 => ⟨0,2,0⟩
    | 43 => ⟨0,0,1⟩
    | 44 => ⟨0,3,1⟩
    | 45 => ⟨0,1,0⟩
    | 46 => ⟨0,4,0⟩
    | 47 => ⟨0,2,1⟩
    | 48 => ⟨0,0,0⟩
    | _ => ⟨0,0,0⟩
  else
    let q := if n%2 = 1 then ((n:Int)-43)/2 else ((n:Int)-48)/2
    ⟨0,q,(q+n)%2⟩
def plus (x y : Tag) : Tag := ⟨x.w+y.w,x.q+y.q,x.e+y.e⟩
def empty : Tag := ⟨0,0,0⟩
def total : List Nat → Tag
| [] => empty
| h::x => plus (mark h) (total x)
def W (x : List Nat) := (total x).w
def Q (x : List Nat) := (total x).q
def E (x : List Nat) := (total x).e
def F (x : List Nat) := (W x = 0 ∧ Q x ≥ 1 - 2*(E x%2)) ∨ (W x = 1 ∧ Q x ≥ 2*(E x%2))
def S (x : List Nat) := W x = 0 ∧ Q x ≥ 2*(E x%2)

def left (h : Nat) : List (List Nat) :=
  if h=2 then [[]] else (List.range (h-2)).map (fun i => [i+1,h-2-i])
def right (h : Nat) : List Nat := if h≤2 then [] else [h-2]
def attack (h : Nat) (z : List Nat) (p : Int) :=
  (mark h).q-Q z + 2*((p-(mark h).e+E z)%2)
def defend (h : Nat) (p : Int) :=
  let z := right h
  let r := (p-(mark h).e+E z)%2
  (mark h).q-Q z + (if W z=1 then 2*r else 1-2*r)
def both (h : Nat) (p : Int) : Bool :=
  let t := mark h
  let a := left h
  let u := defend h p
  (a.all fun z => decide (W z ≠ 0 ∨ attack h z p ≥ 1-2*p)) &&
  (decide (t.q≥0) || a.any fun z => decide (W z = 0 ∧ attack h z p ≤ 1-2*p)) &&
  (decide (¬((t.q>0 ∧ p=0) ∨ (t.e=1 ∧ p=1))) ||
    a.any fun z => decide (W z = 0 ∧ attack h z p ≤ t.q)) &&
  decide (W (right h) ≤ 1 ∧ u≤2*p ∧
    ((t.q>0 ∨ (t.q<0 ∧ p=0)) → 2*p≤u) ∧
    ((t.q=0 ∧ p=1 ∧ t.e=1) → 1≤u))
def good (h : Nat) : Bool :=
  let t:=mark h
  (decide (t.e=0 ∨ t.e=1)) &&
  (if t.w=0 then
    decide (t.q<0 → t.e=0) && both h 0 && both h 1
  else if t.w=1 then
    (left h).any (fun z => decide (W z=0)) &&
    (left h).all (fun z => decide (W z≠0 ∨ (Q z=0 ∧ E z%2=t.e))) &&
    decide (W (right h) ≥ 2)
  else
    (left h).all (fun z => decide (W z ≠ 0)) &&
    decide (W (right h)≥2 ∨ (W (right h)=0 ∧ Q (right h)=0 ∧ E (right h)=0)))

set_option maxHeartbeats 10000000 in
theorem small : (List.range 105).all (fun n => good (n+1)) = true := by decide +kernel
end Twenty
