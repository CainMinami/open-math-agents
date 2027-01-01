import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib
namespace Second.Rect
structure F where
  x : Int
  y : Int
  e : Int
  f : Int
  a : Int
deriving DecidableEq, Inhabited, Repr
def O : F := ⟨0,0,0,0,0⟩
def X : F := ⟨1,0,0,0,0⟩
def Y : F := ⟨0,1,0,0,0⟩
def E : F := ⟨0,0,1,0,0⟩
def G : F := ⟨0,0,0,1,0⟩
def A : F := ⟨0,0,0,0,1⟩
def scale (k : Int) (v : F) : F := ⟨k*v.x,k*v.y,k*v.e,k*v.f,k*v.a⟩
instance : Add F := ⟨fun u v => ⟨u.x+v.x,u.y+v.y,u.e+v.e,u.f+v.f,u.a+v.a⟩⟩
instance : Sub F := ⟨fun u v => ⟨u.x-v.x,u.y-v.y,u.e-v.e,u.f-v.f,u.a-v.a⟩⟩
instance : Neg F := ⟨scale (-1)⟩
def rect : List F := [X+Y,X-Y,-X+Y,-X-Y]
def grid := rect ++ [E,G]
def repeated : List F := [scale 2 X,scale 2 Y,scale (-2) X,scale (-2) Y]
def dd (xs ys : List F) : List F := xs.flatMap fun x => ys.map fun y => x-y
def internal := dd grid grid
def edges := dd (grid ++ [-A]) (grid ++ [A])
def delta := -A-A
def pool := (rect.map fun h => h-A) ++ repeated
def choose : Nat → List F → List (List F)
  | 0, _ => [[]]
  | _+1, [] => []
  | n+1, a::l => ((choose n l).map (a :: ·)) ++ choose (n+1) l
def total (ls : List F) : F := ls.foldr (· + ·) O
def shift (ls : List F) := delta - total ls
def avoid (ls : List F) : List F :=
  let l := shift ls
  l :: (ls ++ ls.map (· + l) ++ grid.map (A - ·) ++ grid.map (A + ·))
def contacts (r : F) : List F :=
  (delta - r) :: ((grid ++ grid.map (-·)).map (A+r - ·))
def wide (ls : List F) : List F := (repeated.map (shift ls - ·)) ++ contacts (shift ls)
def clauses (ls : List F) : List (List F) :=
  let labels := shift ls :: ls
  let ext := [E,G]
  [wide ls, dd labels (dd ext grid), dd labels (dd grid ext)] ++
  ((ls.filter fun r => repeated.contains r).map contacts) ++
  (ls.map fun t => internal.map (t - ·)) ++
  (ls.map fun t => edges.map (t + shift ls - ·))
/-- Elimination along the first nonzero coordinate. The zero equation
must preserve all forms. -/
def pivot (u : F) : F → Int :=
  if u.x != 0 then F.x else if u.y != 0 then F.y else if u.e != 0 then F.e
  else if u.f != 0 then F.f else F.a
def eliminate (u v : F) : F :=
  if pivot u u == 0 then v else scale (pivot u u) v - scale (pivot u v) u
abbrev System := F → F
def extend (r : System) (u : F) : System := fun v => eliminate (r u) (r v)
def vanishes (r : System) (v : F) : Bool := decide (r v = O)
def sameZero (r : System) (xs : List F) (i j : Nat) : Bool :=
  let v := xs[i]?.getD O
  let w := xs[j]?.getD O
  decide (v ≠ w) && vanishes r (v-w)
def forced (r : System) (v w : F) := vanishes r (v-w)
def last (r : System) (ls : List F) : Bool :=
  forced r (shift ls) (scale 2 A) &&
  (grid.all fun w => ([-15,-11,-5,-3,3,5,11,15] : List Int).any fun k =>
    forced r w (scale k A)) &&
  (([-16,-12,4] : List Int).all fun k => ls.any fun w =>
    forced r w (scale k A))
inductive Cert where
 | no (i : Nat)
 | dif (i j : Nat)
 | dup (i j : Nat)
 | done
 | split (i : Nat) (children : List Cert)
def jointly {α β : Type} (p : α → β → Bool) : List α → List β → Bool
  | [], [] => true
  | a::l, b::m => p a b && jointly p l m
  | _, _ => false
def verify (ls : List F) : Nat → System → Cert → Bool
 | 0, _, _ => false
 | _+1, r, .no i => ((avoid ls)[i]?.map (vanishes r)).getD false
 | _+1, r, .dif i j =>
     match internal[i]?,internal[j]? with
     | some _,some _ => sameZero r internal i j
     | _,_ => false
 | _+1, r, .dup i j =>
     match ls[i]?,ls[j]? with
     | some _,some _ => sameZero r ls i j
     | _,_ => false
 | _+1, r, .done => last r ls
 | n+1, r, .split i kids =>
     match (clauses ls)[i]? with
     | none => false
     | some d => jointly (fun t c => verify ls n (extend r t) c) d kids
def bank := choose 6 pool
def check (i : Nat) (c : Cert) : Bool := verify (bank[i]?.getD []) 5 id c
end Second.Rect
namespace Second.Sparse
structure Mark where
  x : Int
  y : Int
  z : Int
  w : Int
deriving DecidableEq
def choices (r : Int) : List Mark :=
  [⟨-2,0,2,r⟩,⟨-2,0,r,2⟩,⟨-2,2,r,0⟩,⟨0,2,r,-2⟩]
def fixed : List Int := [-2,-1,1,2,3]
def positions (r : Int) : List Int := [-2,0,2,r]
def den (q : Mark) (a b c : Int) : Int :=
  (q.x-q.y)*(c-a)-(q.x-q.z)*(b-a)
def num (q : Mark) (a b c : Int) : Int :=
  (q.x-q.y)*(c-a)*b-(q.x-q.z)*(b-a)*c
def possible (d n : Int) := (n-d) :: fixed.map (· * d)
def lo (n a b k : Int) := (k-n)*(b-a)
def hi (q : Mark) (d n a b k : Int) := (q.x-q.y)*(a*d-k)*(b*d-n)
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 5000 in
set_option synthInstance.maxSize 8192 in
theorem clear :
    ∀ r ∈ ([-3,3] : List Int), ∀ q ∈ choices r,
      ∀ a ∈ fixed, ∀ b ∈ fixed, ∀ c ∈ fixed,
      a ≠ b → a ≠ c → b ≠ c →
      let d := den q a b c
      let n := num q a b c
      d ≠ 0 →
      ((possible d n).any fun k => decide ((q.w-q.x)*d*lo n a b k = hi q d n a b k)) = true →
      ((possible d n).any fun k => (possible d n).any fun l => decide (
        hi q d n a b k * lo n a b l - hi q d n a b l * lo n a b k =
        (n-d)*lo n a b k * lo n a b l)) = true → False := by dsimp only; decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 5000 in
set_option synthInstance.maxSize 8192 in
theorem good : ∀ r ∈ ([-3,3] : List Int), ∀ q ∈ choices r,
    q.x ∈ positions r ∧ q.y ∈ positions r ∧ q.z ∈ positions r ∧ q.w ∈ positions r ∧
    q.x ≠ q.y ∧ q.x ≠ q.z ∧ q.y ≠ q.z := by decide +kernel
end Second.Sparse
namespace Second.Charts
open Second.Rect
def sums : List F → List F
  | [] => []
  | u::q => ((u::q).map (u+·)) ++ sums q
def tests : List F → List F
  | [] => []
  | u::q => (q.map (u-·)) ++ tests q
def anchor (q : List F) (w i : Nat) := q[w / 6^i % 6]?.getD O
def liftF (z x y e g : F) (u : F) : F :=
  z + (scale u.x (x-z) + scale u.y (y-z) + scale u.e (e-z) + scale u.f (g-z))
def move (q : List F) (w : Nat) : F → F :=
  liftF (anchor q w 0) (anchor q w 1) (anchor q w 2) (anchor q w 3) (anchor q w 4)
def inCut (t v : F) : Bool := decide (eliminate t v = O)
def step (q : List F) (children : List (List F)) (t : F) (w : Nat) : Bool :=
  if w=0 then decide (t=O)
  else if w<37 then
    match q[(w-1)/6]?, q[(w-1)%6]? with
    | some u,some v => decide (u≠v) && inCut t (u-v)
    | _,_ => false
  else
    let a := w-37
    match children[a%64]? with
    | none => false
    | some b => q.all fun u => b.any fun v => inCut t (u-move q (a/64) v)
def tested (q : List F) (children : List (List F)) (ws : List Nat) :=
  jointly (step q children) (tests (sums q)) ws
def free : List F := [O,X,Y,E,G,A]
def prog : List F := [O,X,Y,E,G,-X]
def box : List F := [O,X,Y,E,G,X-Y]
def high := [prog,box]
end Second.Charts
namespace Second.Rect
set_option maxRecDepth 6000 in
set_option maxHeartbeats 100000000 in
def cert0 : Cert := .split 3 [.split 4 [.dup 2 1,.no 2,.dup 5 1,.no 3,.no 3,.split 5 [.no 0,.no 2,.no 3,.no 3,.no 3,.no 18,.no 8,.no 0,.no 3,.no 3,.no 3,.dif 26 23,.no 9,.dif 12 4,.no 0,.no 2,.no 11,.dif 23 4,.no 10,.no 9,.no 8,.no 0,.dif 6 3,.split 0 [.dif 24 5,.no 11,.no 11,.no 5,.dif 24 5,.no 0,.dif 12 11,.no 10,.no 9,.no 11,.no 5,.no 9,.no 10,.dif 12 11,.no 0,.no 5,.no 0],.no 5,.no 2,.no 5,.no 23,.no 0,.dif 17 2,.split 0 [.dif 23 4,.no 11,.no 11,.no 5,.dif 23 4,.no 0,.dif 17 2,.no 10,.no 9,.no 11,.no 0,.no 9,.no 10,.dif 17 2,.no 0,.no 5,.no 5],.dif 24 5,.dif 16 5,.no 24,.dif 6 5,.no 0],.split 5 [.no 0,.no 2,.no 3,.no 3,.no 17,.no 3,.no 8,.no 0,.no 3,.no 3,.dif 26 23,.no 3,.no 9,.dif 12 5,.no 0,.no 2,.dif 22 5,.no 11,.no 10,.no 9,.no 8,.no 0,.split 0 [.dif 24 5,.no 11,.no 11,.no 5,.dif 24 5,.no 0,.dif 12 10,.no 10,.no 9,.no 5,.no 11,.no 9,.no 10,.dif 12 10,.no 0,.no 0,.no 5],.dif 6 3,.split 0 [.dif 22 5,.no 11,.no 11,.no 5,.dif 22 5,.no 0,.dif 16 2,.no 10,.no 9,.no 0,.no 11,.no 9,.no 10,.dif 16 2,.no 0,.no 5,.no 5],.dif 24 5,.dif 17 4,.no 23,.no 0,.dif 6 4,.no 5,.no 2,.no 5,.no 24,.dif 16 2,.no 0],.no 3,.no 3,.dup 5 1,.no 2,.split 5 [.no 0,.no 2,.no 3,.no 3,.no 17,.no 18,.no 8,.no 0,.no 3,.no 3,.no 5,.dif 17 4,.no 9,.dif 16 3,.no 0,.no 2,.no 2,.dif 27 23,.no 10,.no 9,.no 8,.no 0,.no 5,.split 0 [.dif 22 5,.no 11,.no 11,.no 5,.dif 22 5,.no 0,.dif 12 11,.no 10,.no 9,.no 5,.no 5,.no 9,.no 10,.dif 12 11,.no 0,.no 11,.no 0],.dif 6 3,.no 11,.no 3,.no 3,.no 0,.dif 11 3,.split 0 [.dif 27 23,.no 11,.no 11,.no 5,.dif 27 23,.no 0,.dif 17 2,.no 10,.no 9,.no 5,.no 0,.no 9,.no 10,.dif 17 2,.no 0,.no 11,.no 5],.dif 22 5,.dif 24 11,.no 24,.dif 12 11,.no 0],.split 5 [.no 0,.no 2,.no 3,.no 3,.no 17,.no 18,.no 8,.no 0,.no 3,.no 3,.dif 16 5,.no 5,.no 9,.dif 17 3,.no 0,.no 2,.dif 27 23,.no 2,.no 10,.no 9,.no 8,.no 0,.split 0 [.dif 23 4,.no 11,.no 11,.no 5,.dif 23 4,.no 0,.dif 12 10,.no 10,.no 9,.no 5,.no 5,.no 9,.no 10,.dif 12 10,.no 0,.no 0,.no 11],.no 5,.split 0 [.dif 24 16,.no 11,.no 11,.no 5,.dif 24 16,.no 0,.dif 16 2,.no 10,.no 9,.no 0,.no 5,.no 9,.no 10,.dif 16 2,.no 0,.no 5,.no 11],.dif 23 4,.dif 24 11,.no 23,.no 0,.dif 12 10,.dif 6 3,.no 11,.no 3,.no 3,.dif 10 3,.no 0]],.no 3,.no 4,.dup 4 2,.dup 4 3,.split 4 [.split 5 [.no 0,.no 2,.no 3,.no 2,.no 2,.no 18,.no 8,.no 0,.dif 6 4,.no 3,.no 12,.dif 23 4,.no 9,.no 2,.no 0,.no 2,.no 2,.dif 25 23,.no 10,.no 9,.no 8,.no 0,.dif 12 3,.split 0 [.no 12,.dif 24 5,.no 6,.no 12,.dif 24 5,.no 0,.no 10,.dif 8 5,.no 8,.no 12,.no 6,.no 8,.dif 8 5,.no 10,.no 0,.no 6,.no 0],.no 6,.no 6,.no 3,.no 23,.no 0,.dif 11 1,.split 0 [.no 12,.dif 23 4,.no 6,.no 12,.dif 23 4,.no 0,.no 10,.dif 11 1,.no 8,.no 12,.no 0,.no 8,.dif 11 1,.no 10,.no 0,.no 6,.no 6],.dif 10 5,.dif 24 5,.no 24,.dif 12 5,.no 0],.no 2,.dup 5 1,.no 4,.dup 5 3,.dup 2 1,.dif 17 10,.dup 5 3,.no 4,.dup 5 1,.no 2,.no 4,.dif 25 11],.split 4 [.split 5 [.no 0,.no 2,.no 3,.no 2,.no 17,.no 2,.no 8,.no 0,.dif 6 5,.no 3,.dif 22 5,.no 12,.no 9,.no 2,.no 0,.no 2,.dif 25 23,.no 2,.no 10,.no 9,.no 8,.no 0,.split 0 [.no 12,.dif 24 5,.no 6,.no 12,.dif 24 5,.no 0,.no 10,.dif 8 4,.no 8,.no 6,.no 12,.no 8,.dif 8 4,.no 10,.no 0,.no 0,.no 6],.dif 12 3,.split 0 [.no 12,.dif 22 5,.no 6,.no 12,.dif 22 5,.no 0,.no 10,.dif 10 1,.no 8,.no 0,.no 12,.no 8,.dif 10 1,.no 10,.no 0,.no 6,.no 6],.dif 11 4,.dif 24 5,.no 23,.no 0,.dif 12 4,.no 6,.no 6,.no 3,.no 24,.dif 10 1,.no 0],.no 2,.dup 5 1,.no 4,.dup 5 3,.dif 16 11,.dup 2 1,.dup 5 3,.no 4,.dup 5 1,.no 2,.dif 25 11,.no 4],.dup 4 3,.dup 4 2,.no 4,.no 3,.split 4 [.split 5 [.no 0,.no 2,.no 3,.no 2,.no 17,.no 18,.no 8,.no 0,.dif 10 3,.no 3,.no 3,.dif 27 23,.no 9,.no 2,.no 0,.no 2,.no 6,.dif 11 4,.no 10,.no 9,.no 8,.no 0,.no 6,.split 0 [.no 12,.dif 22 5,.no 6,.no 12,.dif 22 5,.no 0,.no 10,.dif 8 5,.no 8,.no 6,.no 6,.no 8,.dif 8 5,.no 10,.no 0,.no 12,.no 0],.dif 12 3,.no 2,.no 12,.no 2,.no 0,.dif 17 3,.split 0 [.no 12,.dif 27 23,.no 6,.no 12,.dif 27 23,.no 0,.no 10,.dif 11 1,.no 8,.no 6,.no 0,.no 8,.dif 11 1,.no 10,.no 0,.no 12,.no 6],.dif 24 17,.dif 22 5,.no 24,.dif 8 5,.no 0],.no 2,.dup 5 1,.no 4,.dup 5 3,.no 4,.dif 26 17,.dup 5 3,.no 4,.dup 5 1,.no 2,.dup 2 1,.dif 16 11],.split 4 [.split 5 [.no 0,.no 2,.no 3,.no 2,.no 17,.no 18,.no 8,.no 0,.dif 11 3,.no 3,.dif 27 23,.no 3,.no 9,.no 2,.no 0,.no 2,.dif 10 5,.no 6,.no 10,.no 9,.no 8,.no 0,.split 0 [.no 12,.dif 23 4,.no 6,.no 12,.dif 23 4,.no 0,.no 10,.dif 8 4,.no 8,.no 6,.no 6,.no 8,.dif 8 4,.no 10,.no 0,.no 0,.no 12],.no 6,.split 0 [.no 12,.dif 24 10,.no 6,.no 12,.dif 24 10,.no 0,.no 10,.dif 10 1,.no 8,.no 0,.no 6,.no 8,.dif 10 1,.no 10,.no 0,.no 6,.no 12],.dif 24 17,.dif 23 4,.no 23,.no 0,.dif 8 4,.dif 12 3,.no 2,.no 12,.no 2,.dif 16 3,.no 0],.no 2,.dup 5 1,.no 4,.dup 5 3,.dif 26 17,.no 4,.dup 5 3,.no 4,.dup 5 1,.no 2,.dif 17 10,.dup 2 1]]
set_option maxRecDepth 6000 in
set_option maxHeartbeats 100000000 in
theorem clear0 : check 0 cert0 = true := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 100000000 in
def cert1 : Cert := .split 3 [.no 11,.no 3,.no 4,.dup 4 2,.dup 4 3,.split 4 [.no 12,.dup 5 0,.dup 5 1,.no 1,.no 2,.no 5,.split 1 [.no 2,.no 1,.dup 5 1,.dup 5 0,.no 0,.dif 30 23,.dup 4 3,.dup 4 2,.no 4,.no 3,.dif 24 22,.no 0,.dif 24 17,.no 0,.no 3,.no 11,.no 1,.dup 4 2,.dif 30 17,.dif 30 23,.no 1,.no 12,.dif 12 5,.no 1,.no 0,.dif 25 23,.no 11,.no 4,.no 2,.dup 4 3,.dif 30 23,.dif 31 23,.no 12,.no 2,.dif 12 11,.no 2,.no 3,.no 11,.dif 24 16,.dif 24 22,.no 3,.dif 16 2,.no 1,.no 12,.dif 24 17,.no 0,.dup 5 0,.no 3,.no 11,.no 4,.dif 24 22,.dif 25 22,.no 4,.dif 16 3,.no 12,.no 2,.no 0,.dif 25 23,.dup 5 1,.no 4,.no 1,.no 2,.no 3,.no 4,.no 5,.no 5,.dif 12 5,.dif 12 11,.dup 5 0,.dup 5 1,.no 5,.no 5,.dup 4 2,.dup 4 3,.dif 16 2,.dif 16 3,.no 5,.no 5,.no 1,.no 2,.no 3,.no 4,.no 5,.no 5],.no 2,.no 1,.dup 5 1,.dup 5 0,.no 0,.split 0 [.no 12,.dif 11 4,.no 11,.dif 10 5,.no 0,.dif 31 29,.dif 30 29,.dif 29 4,.dif 29 10,.no 12,.split 15 [.no 0,.no 3,.no 0,.no 2,.dif 17 2,.dup 4 2,.dup 5 1,.no 4,.no 0,.no 1,.no 0,.dif 17 3,.dup 4 3,.dup 5 0,.no 0,.dup 5 1,.no 0,.no 3,.done,.dif 16 2,.dif 17 2,.dup 5 0,.no 0,.no 4,.no 0,.done,.dif 16 3,.dif 17 3,.no 4,.no 3,.no 2,.no 1,.no 0,.no 0,.no 0,.dup 5 0,.dup 5 1,.no 1,.no 2,.no 0,.no 0,.no 0,.dif 17 3,.dif 17 2,.dup 5 0,.dup 5 1,.no 0,.no 0,.no 0],.dif 29 10,.dif 29 4,.dif 30 29,.dif 31 29,.split 16 [.no 0,.no 1,.no 0,.dup 4 3,.dup 4 3,.no 1,.dif 16 3,.no 2,.no 0,.dup 4 2,.no 0,.dup 4 2,.no 2,.dif 16 2,.no 0,.no 4,.no 0,.no 1,.no 4,.no 3,.dup 4 3,.no 3,.no 0,.no 2,.no 0,.no 3,.no 4,.dup 4 2,.dup 5 1,.dup 5 0,.dif 17 2,.dif 17 3,.no 0,.no 0,.no 0,.dif 16 2,.dif 16 3,.done,.done,.no 0,.no 0,.no 0,.dup 4 2,.dup 4 3,.dif 16 2,.dif 16 3,.no 0,.no 0,.no 0],.no 11]],.split 4 [.no 12,.dup 5 0,.dup 5 1,.no 1,.no 2,.split 1 [.dup 4 3,.dup 4 2,.no 4,.no 3,.no 0,.dif 30 23,.no 2,.no 1,.dup 5 1,.dup 5 0,.dif 24 22,.no 0,.dif 24 16,.dif 24 22,.no 1,.no 12,.no 1,.dif 12 4,.dif 24 17,.no 0,.no 3,.no 11,.dup 4 2,.no 1,.dif 24 22,.dif 25 22,.no 12,.no 2,.no 2,.dif 12 10,.no 0,.dif 25 23,.no 11,.no 4,.dup 4 3,.no 2,.no 1,.no 12,.dif 24 17,.no 0,.no 3,.dup 5 0,.no 3,.no 11,.dif 30 17,.dif 30 23,.dif 17 2,.no 3,.no 12,.no 2,.no 0,.dif 25 23,.no 4,.dup 5 1,.no 11,.no 4,.dif 30 23,.dif 31 23,.dif 17 3,.no 4,.dif 12 4,.dif 12 10,.dup 5 0,.dup 5 1,.no 5,.no 5,.no 1,.no 2,.no 3,.no 4,.no 5,.no 5,.no 1,.no 2,.no 3,.no 4,.no 5,.no 5,.dup 4 2,.dup 4 3,.dif 17 2,.dif 17 3,.no 5,.no 5],.no 5,.no 2,.no 1,.dup 5 1,.dup 5 0,.split 0 [.no 12,.dif 10 5,.no 11,.dif 11 4,.no 0,.dif 29 10,.dif 29 4,.dif 30 29,.dif 31 29,.split 15 [.no 0,.no 3,.no 0,.no 2,.dup 4 2,.dif 16 2,.dup 5 1,.no 4,.no 0,.no 1,.no 0,.dup 4 3,.dif 16 3,.dup 5 0,.no 0,.dup 5 1,.no 0,.no 3,.dif 17 2,.done,.dif 16 2,.dup 5 0,.no 0,.no 4,.no 0,.dif 17 3,.done,.dif 16 3,.dup 5 0,.dup 5 1,.no 1,.no 2,.no 0,.no 0,.no 0,.no 4,.no 3,.no 2,.no 1,.no 0,.no 0,.no 0,.dif 16 3,.dif 16 2,.dup 5 0,.dup 5 1,.no 0,.no 0,.no 0],.no 12,.dif 31 29,.dif 30 29,.dif 29 4,.dif 29 10,.no 11,.split 16 [.no 0,.no 1,.no 0,.dup 4 3,.no 1,.dup 4 3,.dif 17 3,.no 2,.no 0,.dup 4 2,.no 0,.no 2,.dup 4 2,.dif 17 2,.no 0,.no 4,.no 0,.no 1,.no 3,.no 4,.dup 4 3,.no 3,.no 0,.no 2,.no 0,.no 4,.no 3,.dup 4 2,.dif 17 2,.dif 17 3,.done,.done,.no 0,.no 0,.no 0,.dup 5 1,.dup 5 0,.dif 16 2,.dif 16 3,.no 0,.no 0,.no 0,.dup 4 2,.dup 4 3,.dif 17 2,.dif 17 3,.no 0,.no 0,.no 0]],.no 0],.dup 4 3,.dup 4 2,.no 4,.no 3,.split 4 [.no 12,.dup 5 0,.dup 5 1,.no 1,.no 2,.no 0,.split 0 [.no 12,.dif 10 5,.no 11,.dif 11 4,.no 0,.dif 32 29,.dif 33 29,.dif 29 22,.dif 29 16,.split 16 [.no 0,.no 1,.no 0,.dup 4 3,.dif 12 5,.done,.dif 12 4,.no 2,.no 0,.dup 4 2,.no 0,.dif 12 11,.done,.dif 12 10,.no 0,.no 4,.no 0,.no 1,.dup 5 0,.dif 12 4,.dup 4 3,.no 3,.no 0,.no 2,.no 0,.dup 5 1,.dif 12 10,.dup 4 2,.no 3,.no 4,.dup 4 2,.dup 4 3,.no 0,.no 0,.no 0,.no 4,.no 3,.no 2,.no 1,.no 0,.no 0,.no 0,.dup 4 2,.dup 4 3,.dif 12 10,.dif 12 4,.no 0,.no 0,.no 0],.no 11,.dif 29 16,.dif 29 22,.dif 33 29,.dif 32 29,.no 12,.split 15 [.no 0,.no 3,.no 0,.no 2,.no 1,.no 2,.dup 5 1,.no 4,.no 0,.no 1,.no 0,.no 2,.no 1,.dup 5 0,.no 0,.dup 5 1,.no 0,.no 3,.no 3,.dup 5 1,.dif 12 11,.dup 5 0,.no 0,.no 4,.no 0,.no 4,.dup 5 0,.dif 12 5,.done,.done,.dif 12 5,.dif 12 11,.no 0,.no 0,.no 0,.dif 12 4,.dif 12 10,.dup 4 3,.dup 4 2,.no 0,.no 0,.no 0,.dif 12 5,.dif 12 11,.dup 5 0,.dup 5 1,.no 0,.no 0,.no 0]],.no 2,.no 1,.dup 5 1,.dup 5 0,.no 5,.split 2 [.dup 5 0,.no 3,.dup 5 1,.no 4,.no 1,.dup 4 2,.no 2,.dup 4 3,.no 0,.dif 24 22,.dif 30 23,.no 0,.no 11,.no 12,.no 3,.no 1,.no 0,.dif 30 23,.dif 25 23,.dif 31 23,.no 1,.dif 17 3,.dup 4 2,.no 1,.no 4,.no 2,.no 11,.no 12,.dif 24 17,.dif 30 17,.no 0,.dif 30 23,.no 2,.dif 17 2,.dup 4 3,.no 2,.dif 24 22,.no 0,.dif 25 22,.dif 25 23,.no 11,.no 12,.no 3,.no 1,.no 3,.dup 5 0,.dif 12 10,.no 3,.dif 24 16,.dif 24 17,.dif 24 22,.no 0,.no 4,.no 2,.no 11,.no 12,.no 4,.dup 5 1,.dif 12 4,.no 4,.no 4,.dup 5 1,.no 3,.dup 5 0,.no 2,.dif 17 2,.no 1,.dif 17 3,.no 5,.no 5,.no 5,.no 5,.dif 12 4,.no 4,.dif 12 10,.no 3,.dup 4 3,.no 2,.dup 4 2,.no 1,.no 5,.no 5,.no 5,.no 5]],.split 4 [.no 12,.dup 5 0,.dup 5 1,.no 1,.no 2,.split 0 [.no 12,.dif 11 4,.no 11,.dif 10 5,.no 0,.dif 29 16,.dif 29 22,.dif 33 29,.dif 32 29,.no 11,.split 16 [.no 0,.no 1,.no 0,.dup 4 3,.done,.dif 12 4,.dif 12 5,.no 2,.no 0,.dup 4 2,.no 0,.done,.dif 12 10,.dif 12 11,.no 0,.no 4,.no 0,.no 1,.dif 12 5,.dup 5 0,.dup 4 3,.no 3,.no 0,.no 2,.no 0,.dif 12 11,.dup 5 1,.dup 4 2,.no 4,.no 3,.no 2,.no 1,.no 0,.no 0,.no 0,.no 3,.no 4,.dup 4 2,.dup 4 3,.no 0,.no 0,.no 0,.dup 4 2,.dup 4 3,.dif 12 11,.dif 12 5,.no 0,.no 0,.no 0],.dif 32 29,.dif 33 29,.dif 29 22,.dif 29 16,.split 15 [.no 0,.no 3,.no 0,.no 2,.no 2,.no 1,.dup 5 1,.no 4,.no 0,.no 1,.no 0,.no 1,.no 2,.dup 5 0,.no 0,.dup 5 1,.no 0,.no 3,.dup 5 1,.no 3,.dif 12 10,.dup 5 0,.no 0,.no 4,.no 0,.dup 5 0,.no 4,.dif 12 4,.dif 12 5,.dif 12 11,.dup 4 3,.dup 4 2,.no 0,.no 0,.no 0,.done,.done,.dif 12 4,.dif 12 10,.no 0,.no 0,.no 0,.dif 12 4,.dif 12 10,.dup 5 0,.dup 5 1,.no 0,.no 0,.no 0],.no 12],.no 0,.no 2,.no 1,.dup 5 1,.dup 5 0,.split 2 [.no 3,.dup 5 0,.no 4,.dup 5 1,.dup 4 2,.no 1,.dup 4 3,.no 2,.no 0,.dif 24 22,.dif 30 23,.no 0,.no 12,.no 11,.no 1,.no 3,.dif 24 22,.no 0,.dif 25 22,.dif 25 23,.no 1,.dup 4 2,.dif 16 3,.no 1,.no 2,.no 4,.no 12,.no 11,.dif 24 16,.dif 24 17,.dif 24 22,.no 0,.no 2,.dup 4 3,.dif 16 2,.no 2,.no 0,.dif 30 23,.dif 25 23,.dif 31 23,.no 12,.no 11,.no 1,.no 3,.no 3,.dif 12 11,.dup 5 0,.no 3,.dif 24 17,.dif 30 17,.no 0,.dif 30 23,.no 2,.no 4,.no 12,.no 11,.no 4,.dif 12 5,.dup 5 1,.no 4,.dup 5 1,.no 4,.dup 5 0,.no 3,.dif 16 2,.no 2,.dif 16 3,.no 1,.no 5,.no 5,.no 5,.no 5,.no 4,.dif 12 5,.no 3,.dif 12 11,.no 2,.dup 4 3,.no 1,.dup 4 2,.no 5,.no 5,.no 5,.no 5],.no 5]]
set_option maxRecDepth 6000 in
set_option maxHeartbeats 100000000 in
theorem clear1 : check 1 cert1 = true := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 100000000 in
def cert2 : Cert := .split 3 [.split 4 [.dup 3 0,.dup 5 0,.no 1,.no 3,.no 3,.split 6 [.no 0,.no 7,.no 3,.no 3,.no 3,.dif 26 23,.no 1,.no 0,.no 3,.no 3,.no 3,.no 18,.no 10,.no 9,.no 0,.no 7,.dif 8 1,.split 0 [.dif 25 11,.no 5,.no 11,.no 11,.dif 25 11,.dif 12 5,.no 0,.no 10,.no 9,.no 11,.no 5,.no 9,.no 10,.no 0,.dif 12 5,.no 5,.no 0],.dif 12 10,.no 10,.no 1,.no 0,.no 11,.dif 17 10,.no 1,.no 5,.no 23,.no 5,.no 0,.dif 17 3,.dif 25 11,.split 0 [.dif 17 10,.no 5,.no 11,.no 11,.dif 17 10,.dif 17 3,.no 0,.no 10,.no 9,.no 11,.no 0,.no 9,.no 10,.no 0,.dif 17 3,.no 5,.no 5],.no 24,.dif 16 5,.dif 11 1,.no 0],.split 6 [.no 0,.no 7,.no 3,.no 3,.dif 26 23,.no 3,.no 1,.no 0,.no 3,.no 3,.no 17,.no 3,.no 10,.no 9,.no 0,.no 7,.split 0 [.dif 24 16,.no 5,.no 11,.no 11,.dif 24 16,.dif 12 4,.no 0,.no 10,.no 9,.no 5,.no 11,.no 9,.no 10,.no 0,.dif 12 4,.no 0,.no 5],.dif 8 1,.dif 12 11,.no 10,.no 1,.no 0,.dif 16 11,.no 11,.dif 25 11,.split 0 [.dif 16 11,.no 5,.no 11,.no 11,.dif 16 11,.dif 16 3,.no 0,.no 10,.no 9,.no 0,.no 11,.no 9,.no 10,.no 0,.dif 16 3,.no 5,.no 5],.no 23,.dif 17 4,.no 0,.dif 10 1,.no 1,.no 5,.no 24,.no 5,.dif 16 3,.no 0],.no 3,.no 3,.no 1,.dup 5 0,.split 6 [.no 0,.no 7,.no 3,.no 3,.no 5,.dif 17 4,.no 1,.no 0,.no 3,.no 3,.no 17,.no 18,.no 10,.no 9,.no 0,.no 7,.no 5,.split 0 [.dif 16 11,.no 5,.no 11,.no 11,.dif 16 11,.dif 12 5,.no 0,.no 10,.no 9,.no 5,.no 5,.no 9,.no 10,.no 0,.dif 12 5,.no 11,.no 0],.dif 16 2,.no 10,.no 1,.no 0,.no 1,.dif 26 17,.no 11,.dif 8 1,.no 3,.no 3,.no 0,.dif 8 5,.dif 16 11,.split 0 [.dif 26 17,.no 5,.no 11,.no 11,.dif 26 17,.dif 17 3,.no 0,.no 10,.no 9,.no 5,.no 0,.no 9,.no 10,.no 0,.dif 17 3,.no 11,.no 5],.no 24,.dif 24 11,.dif 12 5,.no 0],.split 6 [.no 0,.no 7,.no 3,.no 3,.dif 16 5,.no 5,.no 1,.no 0,.no 3,.no 3,.no 17,.no 18,.no 10,.no 9,.no 0,.no 7,.split 0 [.dif 17 10,.no 5,.no 11,.no 11,.dif 17 10,.dif 12 4,.no 0,.no 10,.no 9,.no 5,.no 5,.no 9,.no 10,.no 0,.dif 12 4,.no 0,.no 11],.no 5,.dif 17 2,.no 10,.no 1,.no 0,.dif 26 17,.no 1,.dif 17 10,.split 0 [.dif 25 22,.no 5,.no 11,.no 11,.dif 25 22,.dif 16 3,.no 0,.no 10,.no 9,.no 0,.no 5,.no 9,.no 10,.no 0,.dif 16 3,.no 5,.no 11],.no 23,.dif 24 11,.no 0,.dif 12 4,.no 11,.dif 8 1,.no 3,.no 3,.dif 8 4,.no 0]],.no 3,.no 4,.dup 4 2,.dup 4 3,.split 4 [.split 6 [.no 0,.no 7,.no 4,.dif 10 1,.no 12,.dif 17 10,.no 1,.no 0,.no 1,.no 4,.no 1,.no 18,.no 10,.no 9,.no 0,.no 7,.dif 12 8,.split 0 [.no 12,.no 12,.no 6,.dif 25 11,.dif 25 11,.no 9,.no 0,.no 7,.dif 11 3,.no 12,.no 6,.dif 11 3,.no 7,.no 0,.no 9,.no 6,.no 0],.no 1,.no 10,.no 1,.no 0,.no 1,.dif 24 17,.no 6,.no 6,.no 23,.no 4,.no 0,.dif 6 5,.dif 11 4,.split 0 [.no 12,.no 12,.no 6,.dif 17 10,.dif 17 10,.no 9,.no 0,.no 7,.dif 6 5,.no 12,.no 0,.dif 6 5,.no 7,.no 0,.no 9,.no 6,.no 6],.no 24,.dif 25 11,.dif 12 11,.no 0],.dup 5 0,.no 1,.dup 5 2,.no 3,.dup 3 0,.dif 23 4,.no 3,.dup 5 2,.no 1,.dup 5 0,.no 3,.dif 24 5],.split 4 [.split 6 [.no 0,.no 7,.no 4,.dif 11 1,.dif 16 11,.no 12,.no 1,.no 0,.no 1,.no 4,.no 17,.no 1,.no 10,.no 9,.no 0,.no 7,.split 0 [.no 12,.no 12,.no 6,.dif 25 11,.dif 25 11,.no 9,.no 0,.no 7,.dif 10 3,.no 6,.no 12,.dif 10 3,.no 7,.no 0,.no 9,.no 0,.no 6],.dif 12 8,.no 1,.no 10,.no 1,.no 0,.dif 24 17,.no 1,.dif 10 5,.split 0 [.no 12,.no 12,.no 6,.dif 16 11,.dif 16 11,.no 9,.no 0,.no 7,.dif 6 4,.no 0,.no 12,.dif 6 4,.no 7,.no 0,.no 9,.no 6,.no 6],.no 23,.dif 25 11,.no 0,.dif 12 10,.no 6,.no 6,.no 24,.no 4,.dif 6 4,.no 0],.dup 5 0,.no 1,.dup 5 2,.no 3,.dif 22 5,.dup 3 0,.no 3,.dup 5 2,.no 1,.dup 5 0,.dif 24 5,.no 3],.dup 4 3,.dup 4 2,.no 4,.no 3,.split 4 [.split 6 [.no 0,.no 7,.no 4,.dif 8 4,.no 4,.dif 26 17,.no 1,.no 0,.no 1,.no 4,.no 17,.no 18,.no 10,.no 9,.no 0,.no 7,.no 6,.split 0 [.no 12,.no 12,.no 6,.dif 16 11,.dif 16 11,.no 9,.no 0,.no 7,.dif 11 3,.no 6,.no 6,.dif 11 3,.no 7,.no 0,.no 9,.no 12,.no 0],.no 1,.no 10,.no 1,.no 0,.no 6,.dif 10 5,.no 1,.dif 12 8,.no 1,.no 12,.no 0,.dif 17 2,.dif 25 23,.split 0 [.no 12,.no 12,.no 6,.dif 26 17,.dif 26 17,.no 9,.no 0,.no 7,.dif 6 5,.no 6,.no 0,.dif 6 5,.no 7,.no 0,.no 9,.no 12,.no 6],.no 24,.dif 16 11,.dif 11 3,.no 0],.dup 5 0,.no 1,.dup 5 2,.no 3,.no 3,.dif 27 23,.no 3,.dup 5 2,.no 1,.dup 5 0,.dup 3 0,.dif 22 5],.split 4 [.split 6 [.no 0,.no 7,.no 4,.dif 8 5,.dif 26 17,.no 4,.no 1,.no 0,.no 1,.no 4,.no 17,.no 18,.no 10,.no 9,.no 0,.no 7,.split 0 [.no 12,.no 12,.no 6,.dif 17 10,.dif 17 10,.no 9,.no 0,.no 7,.dif 10 3,.no 6,.no 6,.dif 10 3,.no 7,.no 0,.no 9,.no 0,.no 12],.no 6,.no 1,.no 10,.no 1,.no 0,.dif 11 4,.no 6,.dif 25 23,.split 0 [.no 12,.no 12,.no 6,.dif 24 10,.dif 24 10,.no 9,.no 0,.no 7,.dif 6 4,.no 0,.no 6,.dif 6 4,.no 7,.no 0,.no 9,.no 6,.no 12],.no 23,.dif 17 10,.no 0,.dif 10 3,.no 1,.dif 12 8,.no 1,.no 12,.dif 16 2,.no 0],.dup 5 0,.no 1,.dup 5 2,.no 3,.dif 27 23,.no 3,.no 3,.dup 5 2,.no 1,.dup 5 0,.dif 23 4,.dup 3 0]]
set_option maxRecDepth 6000 in
set_option maxHeartbeats 100000000 in
theorem clear2 : check 2 cert2 = true := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 100000000 in
def cert3 : Cert := .split 3 [.split 4 [.dup 3 0,.dup 5 0,.no 2,.no 1,.no 2,.split 7 [.no 0,.no 2,.no 7,.no 2,.no 2,.dif 25 23,.no 10,.no 0,.no 8,.no 7,.dif 12 8,.split 0 [.no 5,.dif 26 17,.no 11,.no 11,.dif 26 17,.dif 6 5,.no 10,.no 0,.no 8,.no 11,.no 5,.no 8,.no 0,.no 10,.dif 6 5,.no 5,.no 0],.no 1,.no 2,.no 0,.no 2,.no 2,.no 18,.dif 8 4,.no 1,.no 10,.no 0,.no 11,.dif 16 11,.no 1,.no 23,.no 5,.no 5,.no 0,.dif 11 3,.dif 26 17,.no 24,.split 0 [.no 5,.dif 16 11,.no 11,.no 11,.dif 16 11,.dif 11 3,.no 10,.no 0,.no 8,.no 11,.no 0,.no 8,.no 0,.no 10,.dif 11 3,.no 5,.no 5],.dif 10 5,.dif 17 2,.no 0],.split 7 [.no 0,.no 2,.no 7,.no 2,.dif 25 23,.no 2,.no 10,.no 0,.no 8,.no 7,.split 0 [.no 5,.dif 24 10,.no 11,.no 11,.dif 24 10,.dif 6 4,.no 10,.no 0,.no 8,.no 5,.no 11,.no 8,.no 0,.no 10,.dif 6 4,.no 0,.no 5],.dif 12 8,.no 1,.no 2,.no 0,.no 2,.no 17,.no 2,.dif 8 5,.no 1,.no 10,.no 0,.dif 17 10,.no 11,.dif 26 17,.no 23,.split 0 [.no 5,.dif 17 10,.no 11,.no 11,.dif 17 10,.dif 10 3,.no 10,.no 0,.no 8,.no 0,.no 11,.no 8,.no 0,.no 10,.dif 10 3,.no 5,.no 5],.dif 11 4,.no 0,.dif 16 2,.no 1,.no 24,.no 5,.no 5,.dif 10 3,.no 0],.no 2,.no 1,.no 2,.dup 5 0,.split 7 [.no 0,.no 2,.no 7,.no 2,.no 5,.dif 11 4,.no 10,.no 0,.no 8,.no 7,.no 5,.split 0 [.no 5,.dif 17 10,.no 11,.no 11,.dif 17 10,.dif 6 5,.no 10,.no 0,.no 8,.no 5,.no 5,.no 8,.no 0,.no 10,.dif 6 5,.no 11,.no 0],.no 1,.no 2,.no 0,.no 2,.no 17,.no 18,.dif 10 1,.no 1,.no 10,.no 0,.no 1,.dif 25 11,.no 11,.no 2,.dif 12 8,.no 2,.no 0,.dif 12 11,.dif 17 10,.no 24,.split 0 [.no 5,.dif 25 11,.no 11,.no 11,.dif 25 11,.dif 11 3,.no 10,.no 0,.no 8,.no 5,.no 0,.no 8,.no 0,.no 10,.dif 11 3,.no 11,.no 5],.dif 24 17,.dif 6 5,.no 0],.split 7 [.no 0,.no 2,.no 7,.no 2,.dif 10 5,.no 5,.no 10,.no 0,.no 8,.no 7,.split 0 [.no 5,.dif 16 11,.no 11,.no 11,.dif 16 11,.dif 6 4,.no 10,.no 0,.no 8,.no 5,.no 5,.no 8,.no 0,.no 10,.dif 6 4,.no 0,.no 11],.no 5,.no 1,.no 2,.no 0,.no 2,.no 17,.no 18,.dif 11 1,.no 1,.no 10,.no 0,.dif 25 11,.no 1,.dif 16 11,.no 23,.split 0 [.no 5,.dif 25 11,.no 11,.no 11,.dif 25 11,.dif 10 3,.no 10,.no 0,.no 8,.no 0,.no 5,.no 8,.no 0,.no 10,.dif 10 3,.no 5,.no 11],.dif 24 17,.no 0,.dif 6 4,.no 11,.no 2,.dif 12 8,.no 2,.dif 12 10,.no 0]],.no 2,.dup 4 1,.no 4,.dup 4 3,.split 4 [.split 7 [.no 0,.no 4,.no 7,.dif 16 2,.no 12,.dif 16 11,.no 10,.no 0,.no 8,.no 7,.dif 8 1,.split 0 [.no 12,.no 12,.dif 26 17,.no 6,.dif 26 17,.no 8,.no 7,.no 0,.dif 17 3,.no 12,.no 6,.dif 17 3,.no 0,.no 7,.no 8,.no 6,.no 0],.no 1,.no 1,.no 0,.no 4,.no 1,.no 18,.no 1,.no 1,.no 10,.no 0,.no 1,.dif 24 11,.no 6,.no 23,.no 6,.no 4,.no 0,.dif 12 5,.dif 17 4,.no 24,.split 0 [.no 12,.no 12,.dif 16 11,.no 6,.dif 16 11,.no 8,.no 7,.no 0,.dif 12 5,.no 12,.no 0,.dif 12 5,.no 0,.no 7,.no 8,.no 6,.no 6],.dif 26 17,.dif 8 5,.no 0],.dup 5 0,.dup 5 1,.no 1,.no 2,.dup 3 0,.dif 23 4,.no 2,.no 1,.dup 5 1,.dup 5 0,.no 2,.dif 24 5],.split 4 [.split 7 [.no 0,.no 4,.no 7,.dif 17 2,.dif 17 10,.no 12,.no 10,.no 0,.no 8,.no 7,.split 0 [.no 12,.no 12,.dif 25 22,.no 6,.dif 25 22,.no 8,.no 7,.no 0,.dif 16 3,.no 6,.no 12,.dif 16 3,.no 0,.no 7,.no 8,.no 0,.no 6],.dif 8 1,.no 1,.no 1,.no 0,.no 4,.no 17,.no 1,.no 1,.no 1,.no 10,.no 0,.dif 24 11,.no 1,.dif 16 5,.no 23,.split 0 [.no 12,.no 12,.dif 17 10,.no 6,.dif 17 10,.no 8,.no 7,.no 0,.dif 12 4,.no 0,.no 12,.dif 12 4,.no 0,.no 7,.no 8,.no 6,.no 6],.dif 26 17,.no 0,.dif 8 4,.no 6,.no 24,.no 6,.no 4,.dif 12 4,.no 0],.dup 5 0,.dup 5 1,.no 1,.no 2,.dif 22 5,.dup 3 0,.no 2,.no 1,.dup 5 1,.dup 5 0,.dif 24 5,.no 2],.dup 4 3,.no 4,.dup 4 1,.no 2,.split 4 [.split 7 [.no 0,.no 4,.no 7,.dif 12 10,.no 4,.dif 25 11,.no 10,.no 0,.no 8,.no 7,.no 6,.split 0 [.no 12,.no 12,.dif 17 10,.no 6,.dif 17 10,.no 8,.no 7,.no 0,.dif 17 3,.no 6,.no 6,.dif 17 3,.no 0,.no 7,.no 8,.no 12,.no 0],.no 1,.no 1,.no 0,.no 4,.no 17,.no 18,.no 1,.no 1,.no 10,.no 0,.no 6,.dif 16 5,.no 1,.no 1,.dif 8 1,.no 12,.no 0,.dif 11 1,.dif 26 23,.no 24,.split 0 [.no 12,.no 12,.dif 25 11,.no 6,.dif 25 11,.no 8,.no 7,.no 0,.dif 12 5,.no 6,.no 0,.dif 12 5,.no 0,.no 7,.no 8,.no 12,.no 6],.dif 17 10,.dif 17 3,.no 0],.dup 5 0,.dup 5 1,.no 1,.no 2,.no 2,.dif 27 23,.no 2,.no 1,.dup 5 1,.dup 5 0,.dup 3 0,.dif 22 5],.split 4 [.split 7 [.no 0,.no 4,.no 7,.dif 12 11,.dif 25 11,.no 4,.no 10,.no 0,.no 8,.no 7,.split 0 [.no 12,.no 12,.dif 16 11,.no 6,.dif 16 11,.no 8,.no 7,.no 0,.dif 16 3,.no 6,.no 6,.dif 16 3,.no 0,.no 7,.no 8,.no 0,.no 12],.no 6,.no 1,.no 1,.no 0,.no 4,.no 17,.no 18,.no 1,.no 1,.no 10,.no 0,.dif 17 4,.no 6,.dif 26 23,.no 23,.split 0 [.no 12,.no 12,.dif 24 16,.no 6,.dif 24 16,.no 8,.no 7,.no 0,.dif 12 4,.no 0,.no 6,.dif 12 4,.no 0,.no 7,.no 8,.no 6,.no 12],.dif 16 11,.no 0,.dif 16 3,.no 1,.no 1,.dif 8 1,.no 12,.dif 10 1,.no 0],.dup 5 0,.dup 5 1,.no 1,.no 2,.dif 27 23,.no 2,.no 2,.no 1,.dup 5 1,.dup 5 0,.dif 23 4,.dup 3 0]]
set_option maxRecDepth 6000 in
set_option maxHeartbeats 100000000 in
theorem clear3 : check 3 cert3 = true := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 100000000 in
def cert4 : Cert := .split 3 [.no 11,.no 2,.dup 4 1,.no 4,.dup 4 3,.split 4 [.no 12,.dup 5 0,.no 1,.dup 5 2,.no 3,.no 5,.split 1 [.no 3,.dup 5 2,.no 1,.dup 5 0,.no 0,.dif 30 23,.dup 4 3,.no 4,.dup 4 1,.no 2,.dif 24 22,.no 0,.dif 24 11,.no 2,.no 0,.no 11,.no 1,.dup 4 1,.dif 30 11,.no 1,.dif 30 23,.no 12,.dif 6 5,.no 1,.no 2,.dif 24 10,.no 11,.dif 24 22,.no 2,.dif 10 1,.no 1,.dif 24 11,.no 12,.no 0,.dup 5 0,.no 2,.no 0,.no 11,.dif 26 23,.no 4,.no 3,.dup 4 3,.dif 30 23,.no 12,.dif 32 23,.no 3,.dif 8 5,.no 3,.no 11,.dif 24 22,.no 4,.dif 26 22,.no 4,.dif 10 3,.no 12,.no 0,.no 3,.dif 26 23,.dup 5 2,.no 4,.no 1,.no 2,.no 3,.no 4,.no 5,.no 5,.dif 6 5,.dup 5 0,.dif 8 5,.dup 5 2,.no 5,.no 5,.dup 4 1,.dif 10 1,.dup 4 3,.dif 10 3,.no 5,.no 5,.no 1,.no 2,.no 3,.no 4,.no 5,.no 5],.no 3,.dup 5 2,.no 1,.dup 5 0,.no 0,.split 0 [.dif 17 4,.no 12,.dif 16 5,.no 11,.no 0,.dif 32 29,.dif 29 4,.dif 30 29,.dif 29 16,.no 12,.split 15 [.no 0,.no 0,.no 2,.no 3,.dif 11 1,.dup 4 1,.dup 5 2,.no 0,.no 0,.dup 5 2,.no 2,.done,.dif 10 1,.dif 11 1,.no 4,.no 1,.no 0,.no 0,.dif 11 3,.dup 4 3,.dup 5 0,.dup 5 0,.no 4,.no 0,.no 0,.done,.dif 10 3,.dif 11 3,.no 4,.no 3,.no 2,.no 1,.no 0,.no 0,.no 0,.dup 5 0,.no 1,.dup 5 2,.no 3,.no 0,.no 0,.no 0,.dif 11 3,.dup 5 0,.dif 11 1,.dup 5 2,.no 0,.no 0,.no 0],.dif 29 16,.dif 30 29,.dif 29 4,.dif 32 29,.split 16 [.no 0,.no 0,.no 1,.dup 4 3,.dup 4 3,.no 1,.dif 10 3,.no 0,.no 0,.no 4,.no 1,.no 4,.no 2,.dup 4 3,.no 3,.dup 4 1,.no 0,.no 0,.dup 4 1,.no 3,.dif 10 1,.no 2,.no 3,.no 0,.no 0,.no 2,.no 4,.dup 4 1,.dup 5 2,.dif 11 1,.dup 5 0,.dif 11 3,.no 0,.no 0,.no 0,.dif 10 1,.done,.dif 10 3,.done,.no 0,.no 0,.no 0,.dup 4 1,.dif 10 1,.dup 4 3,.dif 10 3,.no 0,.no 0,.no 0],.no 11]],.split 4 [.no 12,.dup 5 0,.no 1,.dup 5 2,.no 3,.split 1 [.dup 4 3,.no 4,.dup 4 1,.no 2,.no 0,.dif 30 23,.no 3,.dup 5 2,.no 1,.dup 5 0,.dif 24 22,.no 0,.dif 24 10,.no 1,.dif 24 22,.no 12,.no 1,.dif 6 4,.dif 24 11,.no 2,.no 0,.no 11,.dup 4 1,.no 1,.no 1,.dif 24 11,.no 12,.no 0,.no 2,.dup 5 0,.no 2,.dif 30 11,.no 11,.dif 30 23,.dif 11 1,.no 2,.dif 24 22,.no 12,.dif 26 22,.no 3,.no 3,.dif 8 4,.no 0,.no 11,.dif 26 23,.no 4,.dup 4 3,.no 3,.no 12,.no 0,.no 3,.dif 26 23,.no 4,.dup 5 2,.no 11,.dif 30 23,.no 4,.dif 32 23,.dif 11 3,.no 4,.dif 6 4,.dup 5 0,.dif 8 4,.dup 5 2,.no 5,.no 5,.no 1,.no 2,.no 3,.no 4,.no 5,.no 5,.no 1,.no 2,.no 3,.no 4,.no 5,.no 5,.dup 4 1,.dif 11 1,.dup 4 3,.dif 11 3,.no 5,.no 5],.no 5,.no 3,.dup 5 2,.no 1,.dup 5 0,.split 0 [.dif 16 5,.no 12,.dif 17 4,.no 11,.no 0,.dif 29 16,.dif 30 29,.dif 29 4,.dif 32 29,.split 15 [.no 0,.no 0,.no 2,.no 3,.dup 4 1,.dif 10 1,.dup 5 2,.no 0,.no 0,.dup 5 2,.no 2,.dif 11 1,.done,.dif 10 1,.no 4,.no 1,.no 0,.no 0,.dup 4 3,.dif 10 3,.dup 5 0,.dup 5 0,.no 4,.no 0,.no 0,.dif 11 3,.done,.dif 10 3,.dup 5 0,.no 1,.dup 5 2,.no 3,.no 0,.no 0,.no 0,.no 4,.no 3,.no 2,.no 1,.no 0,.no 0,.no 0,.dif 10 3,.dup 5 0,.dif 10 1,.dup 5 2,.no 0,.no 0,.no 0],.no 12,.dif 32 29,.dif 29 4,.dif 30 29,.dif 29 16,.no 11,.split 16 [.no 0,.no 0,.no 1,.dup 4 3,.no 1,.dup 4 3,.dif 11 3,.no 0,.no 0,.no 4,.no 1,.no 2,.no 4,.dup 4 3,.no 3,.dup 4 1,.no 0,.no 0,.no 3,.dup 4 1,.dif 11 1,.no 2,.no 3,.no 0,.no 0,.no 4,.no 2,.dup 4 1,.dif 11 1,.done,.dif 11 3,.done,.no 0,.no 0,.no 0,.dup 5 2,.dif 10 1,.dup 5 0,.dif 10 3,.no 0,.no 0,.no 0,.dup 4 1,.dif 11 1,.dup 4 3,.dif 11 3,.no 0,.no 0,.no 0]],.no 0],.dup 4 3,.no 4,.dup 4 1,.no 2,.split 4 [.no 12,.dup 5 0,.no 1,.dup 5 2,.no 3,.no 0,.split 0 [.dif 16 5,.no 12,.dif 17 4,.no 11,.no 0,.dif 31 29,.dif 29 22,.dif 33 29,.dif 29 10,.split 16 [.no 0,.no 0,.no 1,.dup 4 3,.dif 6 5,.done,.dif 6 4,.no 0,.no 0,.no 4,.no 1,.dup 5 0,.dif 6 4,.dup 4 3,.no 3,.dup 4 1,.no 0,.no 0,.dif 8 5,.done,.dif 8 4,.no 2,.no 3,.no 0,.no 0,.dup 5 2,.dif 8 4,.dup 4 1,.no 2,.dup 4 1,.no 4,.dup 4 3,.no 0,.no 0,.no 0,.no 4,.no 3,.no 2,.no 1,.no 0,.no 0,.no 0,.dup 4 1,.dif 8 4,.dup 4 3,.dif 6 4,.no 0,.no 0,.no 0],.no 11,.dif 29 10,.dif 33 29,.dif 29 22,.dif 31 29,.no 12,.split 15 [.no 0,.no 0,.no 2,.no 3,.no 1,.no 3,.dup 5 2,.no 0,.no 0,.dup 5 2,.no 2,.no 2,.dup 5 2,.dif 8 5,.no 4,.no 1,.no 0,.no 0,.no 3,.no 1,.dup 5 0,.dup 5 0,.no 4,.no 0,.no 0,.no 4,.dup 5 0,.dif 6 5,.done,.dif 6 5,.done,.dif 8 5,.no 0,.no 0,.no 0,.dif 6 4,.dup 4 3,.dif 8 4,.dup 4 1,.no 0,.no 0,.no 0,.dif 6 5,.dup 5 0,.dif 8 5,.dup 5 2,.no 0,.no 0,.no 0]],.no 3,.dup 5 2,.no 1,.dup 5 0,.no 5,.split 2 [.dup 5 0,.no 2,.no 1,.dup 4 1,.dup 5 2,.no 4,.no 3,.dup 4 3,.no 0,.dif 24 22,.dif 30 23,.no 0,.no 11,.no 12,.no 0,.dif 30 23,.no 2,.no 1,.dif 26 23,.dif 32 23,.no 1,.dif 11 3,.dup 4 1,.no 1,.dif 24 22,.no 0,.no 11,.no 12,.dif 26 22,.dif 26 23,.no 2,.no 1,.no 2,.dup 5 0,.dif 8 4,.no 2,.no 4,.no 3,.dif 24 11,.dif 30 11,.no 11,.no 12,.no 0,.dif 30 23,.no 3,.dif 11 1,.dup 4 3,.no 3,.dif 24 10,.dif 24 11,.no 4,.no 3,.dif 24 22,.no 0,.no 11,.no 12,.no 4,.dup 5 2,.dif 6 4,.no 4,.no 4,.dup 5 2,.no 3,.dif 11 1,.no 2,.dup 5 0,.no 1,.dif 11 3,.no 5,.no 5,.no 5,.no 5,.dif 6 4,.no 4,.dup 4 3,.no 3,.dif 8 4,.no 2,.dup 4 1,.no 1,.no 5,.no 5,.no 5,.no 5]],.split 4 [.no 12,.dup 5 0,.no 1,.dup 5 2,.no 3,.split 0 [.dif 17 4,.no 12,.dif 16 5,.no 11,.no 0,.dif 29 10,.dif 33 29,.dif 29 22,.dif 31 29,.no 11,.split 16 [.no 0,.no 0,.no 1,.dup 4 3,.done,.dif 6 4,.dif 6 5,.no 0,.no 0,.no 4,.no 1,.dif 6 5,.dup 5 0,.dup 4 3,.no 3,.dup 4 1,.no 0,.no 0,.done,.dif 8 4,.dif 8 5,.no 2,.no 3,.no 0,.no 0,.dif 8 5,.dup 5 2,.dup 4 1,.no 4,.no 3,.no 2,.no 1,.no 0,.no 0,.no 0,.no 2,.dup 4 1,.no 4,.dup 4 3,.no 0,.no 0,.no 0,.dup 4 1,.dif 8 5,.dup 4 3,.dif 6 5,.no 0,.no 0,.no 0],.dif 31 29,.dif 29 22,.dif 33 29,.dif 29 10,.split 15 [.no 0,.no 0,.no 2,.no 3,.no 3,.no 1,.dup 5 2,.no 0,.no 0,.dup 5 2,.no 2,.dup 5 2,.no 2,.dif 8 4,.no 4,.no 1,.no 0,.no 0,.no 1,.no 3,.dup 5 0,.dup 5 0,.no 4,.no 0,.no 0,.dup 5 0,.no 4,.dif 6 4,.dif 6 5,.dup 4 3,.dif 8 5,.dup 4 1,.no 0,.no 0,.no 0,.done,.dif 6 4,.done,.dif 8 4,.no 0,.no 0,.no 0,.dif 6 4,.dup 5 0,.dif 8 4,.dup 5 2,.no 0,.no 0,.no 0],.no 12],.no 0,.no 3,.dup 5 2,.no 1,.dup 5 0,.split 2 [.no 2,.dup 5 0,.dup 4 1,.no 1,.no 4,.dup 5 2,.dup 4 3,.no 3,.no 0,.dif 24 22,.dif 30 23,.no 0,.no 12,.no 11,.dif 24 22,.no 0,.no 1,.no 2,.dif 26 22,.dif 26 23,.no 1,.dup 4 1,.dif 10 3,.no 1,.no 0,.dif 30 23,.no 12,.no 11,.dif 26 23,.dif 32 23,.no 1,.no 2,.no 2,.dif 8 5,.dup 5 0,.no 2,.no 3,.no 4,.dif 24 10,.dif 24 11,.no 12,.no 11,.dif 24 22,.no 0,.no 3,.dup 4 3,.dif 10 1,.no 3,.dif 24 11,.dif 30 11,.no 3,.no 4,.no 0,.dif 30 23,.no 12,.no 11,.no 4,.dif 6 5,.dup 5 2,.no 4,.dup 5 2,.no 4,.dif 10 1,.no 3,.dup 5 0,.no 2,.dif 10 3,.no 1,.no 5,.no 5,.no 5,.no 5,.no 4,.dif 6 5,.no 3,.dup 4 3,.no 2,.dif 8 5,.no 1,.dup 4 1,.no 5,.no 5,.no 5,.no 5],.no 5]]
set_option maxRecDepth 6000 in
set_option maxHeartbeats 100000000 in
theorem clear4 : check 4 cert4 = true := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 100000000 in
def cert5 : Cert := .split 3 [.split 4 [.dup 2 1,.no 1,.no 1,.dup 5 2,.no 3,.split 8 [.no 0,.no 9,.no 8,.no 7,.dif 6 3,.split 0 [.no 11,.no 5,.dif 27 23,.no 11,.dif 27 23,.no 8,.no 7,.dif 17 2,.no 0,.no 11,.no 5,.no 0,.dif 17 2,.no 7,.no 8,.no 5,.no 0],.no 3,.no 0,.dif 16 3,.no 8,.no 11,.dif 22 5,.no 1,.no 1,.no 0,.no 9,.no 1,.dif 24 11,.no 1,.no 1,.no 3,.no 0,.no 1,.no 18,.no 23,.no 5,.no 3,.no 5,.no 0,.dif 12 11,.no 24,.dif 17 4,.dif 27 23,.split 0 [.no 11,.no 5,.dif 22 5,.no 11,.dif 22 5,.no 8,.no 7,.dif 12 11,.no 0,.no 11,.no 0,.no 0,.dif 12 11,.no 7,.no 8,.no 5,.no 5],.dif 11 3,.no 0],.split 8 [.no 0,.no 9,.no 8,.no 7,.split 0 [.no 11,.no 5,.dif 24 16,.no 11,.dif 24 16,.no 8,.no 7,.dif 16 2,.no 0,.no 5,.no 11,.no 0,.dif 16 2,.no 7,.no 8,.no 0,.no 5],.dif 6 3,.no 3,.no 0,.dif 17 3,.no 8,.dif 23 4,.no 11,.no 1,.no 1,.no 0,.no 9,.dif 24 11,.no 1,.no 1,.no 1,.no 3,.no 0,.no 17,.no 1,.no 23,.dif 16 5,.dif 27 23,.split 0 [.no 11,.no 5,.dif 23 4,.no 11,.dif 23 4,.no 8,.no 7,.dif 12 10,.no 0,.no 0,.no 11,.no 0,.dif 12 10,.no 7,.no 8,.no 5,.no 5],.no 0,.dif 10 3,.no 24,.no 5,.no 3,.no 5,.dif 12 10,.no 0],.no 3,.dup 5 2,.no 1,.no 1,.split 8 [.no 0,.no 9,.no 8,.no 7,.no 5,.split 0 [.no 11,.no 5,.dif 23 4,.no 11,.dif 23 4,.no 8,.no 7,.dif 17 2,.no 0,.no 5,.no 5,.no 0,.dif 17 2,.no 7,.no 8,.no 11,.no 0],.no 3,.no 0,.dif 12 4,.no 8,.no 3,.dif 24 5,.no 1,.no 1,.no 0,.no 9,.no 5,.dif 16 5,.no 1,.no 1,.no 3,.no 0,.no 17,.no 18,.no 1,.no 1,.no 11,.dif 6 3,.no 0,.dif 6 5,.no 24,.dif 26 23,.dif 23 4,.split 0 [.no 11,.no 5,.dif 24 5,.no 11,.dif 24 5,.no 8,.no 7,.dif 12 11,.no 0,.no 5,.no 0,.no 0,.dif 12 11,.no 7,.no 8,.no 11,.no 5],.dif 17 2,.no 0],.split 8 [.no 0,.no 9,.no 8,.no 7,.split 0 [.no 11,.no 5,.dif 22 5,.no 11,.dif 22 5,.no 8,.no 7,.dif 16 2,.no 0,.no 5,.no 5,.no 0,.dif 16 2,.no 7,.no 8,.no 0,.no 11],.no 5,.no 3,.no 0,.dif 12 5,.no 8,.dif 24 5,.no 3,.no 1,.no 1,.no 0,.no 9,.dif 17 4,.no 5,.no 1,.no 1,.no 3,.no 0,.no 17,.no 18,.no 23,.dif 26 23,.dif 22 5,.split 0 [.no 11,.no 5,.dif 24 5,.no 11,.dif 24 5,.no 8,.no 7,.dif 12 10,.no 0,.no 0,.no 5,.no 0,.dif 12 10,.no 7,.no 8,.no 5,.no 11],.no 0,.dif 16 2,.no 1,.no 1,.no 11,.dif 6 3,.dif 6 4,.no 0]],.dup 4 0,.dup 4 1,.no 1,.no 2,.split 4 [.split 8 [.no 0,.no 9,.no 8,.no 7,.dif 12 3,.split 0 [.no 6,.no 12,.no 12,.dif 27 23,.dif 27 23,.no 9,.dif 11 1,.no 7,.no 0,.no 12,.no 6,.no 0,.no 7,.dif 11 1,.no 9,.no 6,.no 0],.no 1,.no 0,.no 1,.no 8,.no 1,.dif 24 17,.no 2,.dif 10 3,.no 0,.no 9,.no 12,.dif 22 5,.no 1,.no 2,.no 1,.no 0,.no 1,.no 18,.no 23,.no 2,.no 6,.no 6,.no 0,.dif 8 5,.no 24,.dif 27 23,.dif 11 4,.split 0 [.no 6,.no 12,.no 12,.dif 22 5,.dif 22 5,.no 9,.dif 8 5,.no 7,.no 0,.no 12,.no 0,.no 0,.no 7,.dif 8 5,.no 9,.no 6,.no 6],.dif 17 3,.no 0],.dup 5 0,.no 1,.dup 5 2,.no 3,.dup 2 1,.dif 16 11,.no 3,.dup 5 2,.no 1,.dup 5 0,.no 1,.dif 26 17],.split 4 [.split 8 [.no 0,.no 9,.no 8,.no 7,.split 0 [.no 6,.no 12,.no 12,.dif 24 10,.dif 24 10,.no 9,.dif 10 1,.no 7,.no 0,.no 6,.no 12,.no 0,.no 7,.dif 10 1,.no 9,.no 0,.no 6],.dif 12 3,.no 1,.no 0,.no 1,.no 8,.dif 24 17,.no 1,.no 2,.dif 11 3,.no 0,.no 9,.dif 23 4,.no 12,.no 1,.no 2,.no 1,.no 0,.no 17,.no 1,.no 23,.dif 27 23,.dif 10 5,.split 0 [.no 6,.no 12,.no 12,.dif 23 4,.dif 23 4,.no 9,.dif 8 4,.no 7,.no 0,.no 0,.no 12,.no 0,.no 7,.dif 8 4,.no 9,.no 6,.no 6],.no 0,.dif 16 3,.no 24,.no 2,.no 6,.no 6,.dif 8 4,.no 0],.dup 5 0,.no 1,.dup 5 2,.no 3,.dif 17 10,.dup 2 1,.no 3,.dup 5 2,.no 1,.dup 5 0,.dif 26 17,.no 1],.no 2,.no 1,.dup 4 1,.dup 4 0,.split 4 [.split 8 [.no 0,.no 9,.no 8,.no 7,.no 6,.split 0 [.no 6,.no 12,.no 12,.dif 23 4,.dif 23 4,.no 9,.dif 11 1,.no 7,.no 0,.no 6,.no 6,.no 0,.no 7,.dif 11 1,.no 9,.no 12,.no 0],.no 1,.no 0,.no 1,.no 8,.no 6,.dif 10 5,.no 2,.dif 6 4,.no 0,.no 9,.no 2,.dif 24 5,.no 1,.no 2,.no 1,.no 0,.no 17,.no 18,.no 1,.no 12,.no 1,.dif 12 3,.no 0,.dif 12 5,.no 24,.dif 23 4,.dif 25 23,.split 0 [.no 6,.no 12,.no 12,.dif 24 5,.dif 24 5,.no 9,.dif 8 5,.no 7,.no 0,.no 6,.no 0,.no 0,.no 7,.dif 8 5,.no 9,.no 12,.no 6],.dif 11 1,.no 0],.dup 5 0,.no 1,.dup 5 2,.no 3,.no 1,.dif 25 11,.no 3,.dup 5 2,.no 1,.dup 5 0,.dup 2 1,.dif 17 10],.split 4 [.split 8 [.no 0,.no 9,.no 8,.no 7,.split 0 [.no 6,.no 12,.no 12,.dif 22 5,.dif 22 5,.no 9,.dif 10 1,.no 7,.no 0,.no 6,.no 6,.no 0,.no 7,.dif 10 1,.no 9,.no 0,.no 12],.no 6,.no 1,.no 0,.no 1,.no 8,.dif 11 4,.no 6,.no 2,.dif 6 5,.no 0,.no 9,.dif 24 5,.no 2,.no 1,.no 2,.no 1,.no 0,.no 17,.no 18,.no 23,.dif 22 5,.dif 25 23,.split 0 [.no 6,.no 12,.no 12,.dif 24 5,.dif 24 5,.no 9,.dif 8 4,.no 7,.no 0,.no 0,.no 6,.no 0,.no 7,.dif 8 4,.no 9,.no 6,.no 12],.no 0,.dif 10 1,.no 1,.no 12,.no 1,.dif 12 3,.dif 12 4,.no 0],.dup 5 0,.no 1,.dup 5 2,.no 3,.dif 25 11,.no 1,.no 3,.dup 5 2,.no 1,.dup 5 0,.dif 16 11,.dup 2 1]]
set_option maxRecDepth 6000 in
set_option maxHeartbeats 100000000 in
theorem clear5 : check 5 cert5 = true := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 100000000 in
def cert6 : Cert := .split 3 [.split 4 [.dup 2 1,.no 2,.dup 4 1,.no 3,.no 3,.split 5 [.no 4,.dup 5 0,.dup 5 1,.no 1,.no 2,.no 9,.dif 23 4,.no 2,.no 1,.dup 5 1,.dup 5 0,.no 2,.dif 24 5],.split 5 [.no 4,.dup 5 0,.dup 5 1,.no 1,.no 2,.dif 22 5,.no 9,.no 2,.no 1,.dup 5 1,.dup 5 0,.dif 24 5,.no 2],.no 3,.no 3,.dup 4 1,.no 2,.split 5 [.no 4,.dup 5 0,.dup 5 1,.no 1,.no 2,.no 2,.dif 27 23,.no 2,.no 1,.dup 5 1,.dup 5 0,.no 9,.dif 22 5],.split 5 [.no 4,.dup 5 0,.dup 5 1,.no 1,.no 2,.dif 27 23,.no 2,.no 2,.no 1,.dup 5 1,.dup 5 0,.dif 23 4,.no 9]],.no 3,.no 16,.dup 3 2,.split 4 [.no 2,.no 2,.dup 4 1,.no 2,.dup 2 1,.dif 16 2,.dif 17 2,.dup 2 1,.no 2,.dup 4 1,.no 2,.dif 12 10,.dif 12 11],.split 4 [.split 5 [.no 9,.dup 5 0,.no 2,.no 1,.no 2,.no 2,.dif 25 23,.no 2,.no 1,.no 2,.dup 5 0,.no 5,.dif 10 5],.no 2,.dup 4 1,.no 16,.dif 10 1,.dup 2 1,.dif 17 10,.dif 10 1,.no 16,.dup 4 1,.no 2,.no 16,.dif 25 11],.split 4 [.split 5 [.no 9,.dup 5 0,.no 2,.no 1,.no 2,.dif 25 23,.no 2,.no 2,.no 1,.no 2,.dup 5 0,.dif 11 4,.no 5],.no 2,.dup 4 1,.no 16,.dif 11 1,.dif 16 11,.dup 2 1,.dif 11 1,.no 16,.dup 4 1,.no 2,.dif 25 11,.no 16],.split 4 [.no 2,.no 2,.dup 4 1,.no 2,.dup 2 1,.dif 16 2,.dif 17 2,.dup 2 1,.no 2,.dup 4 1,.no 2,.dif 12 10,.dif 12 11],.dup 3 2,.no 16,.no 3,.split 4 [.split 5 [.no 9,.dup 5 0,.no 2,.no 1,.no 2,.no 5,.dif 11 4,.no 2,.no 1,.no 2,.dup 5 0,.no 2,.dif 24 17],.no 2,.dup 4 1,.no 16,.dif 8 4,.no 16,.dif 26 17,.dif 8 4,.no 16,.dup 4 1,.no 2,.dup 2 1,.dif 16 11],.split 4 [.split 5 [.no 9,.dup 5 0,.no 2,.no 1,.no 2,.dif 10 5,.no 5,.no 2,.no 1,.no 2,.dup 5 0,.dif 24 17,.no 2],.no 2,.dup 4 1,.no 16,.dif 8 5,.dif 26 17,.no 16,.dif 8 5,.no 16,.dup 4 1,.no 2,.dif 17 10,.dup 2 1]]
set_option maxRecDepth 6000 in
set_option maxHeartbeats 100000000 in
theorem clear6 : check 6 cert6 = true := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 100000000 in
def cert7 : Cert := .split 3 [.split 4 [.dup 2 1,.no 2,.dup 4 1,.no 3,.no 3,.split 5 [.no 8,.dup 5 0,.no 1,.no 3,.no 3,.no 3,.dif 26 23,.no 3,.no 3,.no 1,.dup 5 0,.no 4,.dif 16 5],.split 5 [.no 8,.dup 5 0,.no 1,.no 3,.no 3,.dif 26 23,.no 3,.no 3,.no 3,.no 1,.dup 5 0,.dif 17 4,.no 4],.no 3,.no 3,.dup 4 1,.no 2,.split 5 [.no 8,.dup 5 0,.no 1,.no 3,.no 3,.no 4,.dif 17 4,.no 3,.no 3,.no 1,.dup 5 0,.no 3,.dif 24 11],.split 5 [.no 8,.dup 5 0,.no 1,.no 3,.no 3,.dif 16 5,.no 4,.no 3,.no 3,.no 1,.dup 5 0,.dif 24 11,.no 3]],.no 3,.no 16,.dup 3 2,.split 4 [.no 2,.no 2,.dup 4 1,.no 2,.dup 2 1,.dif 16 2,.dif 17 2,.dup 2 1,.no 2,.dup 4 1,.no 2,.dif 12 10,.dif 12 11],.split 4 [.split 5 [.no 5,.dup 5 0,.no 1,.dup 5 2,.no 3,.no 8,.dif 23 4,.no 3,.dup 5 2,.no 1,.dup 5 0,.no 3,.dif 24 5],.no 2,.dup 4 1,.no 16,.dif 10 1,.dup 2 1,.dif 17 10,.dif 10 1,.no 16,.dup 4 1,.no 2,.no 16,.dif 25 11],.split 4 [.split 5 [.no 5,.dup 5 0,.no 1,.dup 5 2,.no 3,.dif 22 5,.no 8,.no 3,.dup 5 2,.no 1,.dup 5 0,.dif 24 5,.no 3],.no 2,.dup 4 1,.no 16,.dif 11 1,.dif 16 11,.dup 2 1,.dif 11 1,.no 16,.dup 4 1,.no 2,.dif 25 11,.no 16],.split 4 [.no 2,.no 2,.dup 4 1,.no 2,.dup 2 1,.dif 16 2,.dif 17 2,.dup 2 1,.no 2,.dup 4 1,.no 2,.dif 12 10,.dif 12 11],.dup 3 2,.no 16,.no 3,.split 4 [.split 5 [.no 5,.dup 5 0,.no 1,.dup 5 2,.no 3,.no 3,.dif 27 23,.no 3,.dup 5 2,.no 1,.dup 5 0,.no 8,.dif 22 5],.no 2,.dup 4 1,.no 16,.dif 8 4,.no 16,.dif 26 17,.dif 8 4,.no 16,.dup 4 1,.no 2,.dup 2 1,.dif 16 11],.split 4 [.split 5 [.no 5,.dup 5 0,.no 1,.dup 5 2,.no 3,.dif 27 23,.no 3,.no 3,.dup 5 2,.no 1,.dup 5 0,.dif 23 4,.no 8],.no 2,.dup 4 1,.no 16,.dif 8 5,.dif 26 17,.no 16,.dif 8 5,.no 16,.dup 4 1,.no 2,.dif 17 10,.dup 2 1]]
set_option maxRecDepth 6000 in
set_option maxHeartbeats 100000000 in
theorem clear7 : check 7 cert7 = true := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 100000000 in
def cert8 : Cert := .no 8
set_option maxRecDepth 6000 in
set_option maxHeartbeats 100000000 in
theorem clear8 : check 8 cert8 = true := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 100000000 in
def cert9 : Cert := .no 9
set_option maxRecDepth 6000 in
set_option maxHeartbeats 100000000 in
theorem clear9 : check 9 cert9 = true := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 100000000 in
def cert10 : Cert := .no 7
set_option maxRecDepth 6000 in
set_option maxHeartbeats 100000000 in
theorem clear10 : check 10 cert10 = true := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 100000000 in
def cert11 : Cert := .split 3 [.split 4 [.no 7,.no 2,.dup 4 1,.no 3,.no 3,.split 5 [.dup 2 0,.dup 5 0,.no 1,.no 3,.no 3,.no 3,.dif 26 23,.no 3,.no 3,.no 1,.dup 5 0,.no 4,.dif 16 5],.split 5 [.dup 2 0,.dup 5 0,.no 1,.no 3,.no 3,.dif 26 23,.no 3,.no 3,.no 3,.no 1,.dup 5 0,.dif 17 4,.no 4],.no 3,.no 3,.dup 4 1,.no 2,.split 5 [.dup 2 0,.dup 5 0,.no 1,.no 3,.no 3,.no 4,.dif 17 4,.no 3,.no 3,.no 1,.dup 5 0,.no 3,.dif 24 11],.split 5 [.dup 2 0,.dup 5 0,.no 1,.no 3,.no 3,.dif 16 5,.no 4,.no 3,.no 3,.no 1,.dup 5 0,.dif 24 11,.no 3]],.no 15,.no 3,.split 4 [.no 11,.no 2,.no 3,.no 3,.dup 4 2,.dif 16 8,.dif 17 8,.dup 4 2,.no 3,.no 3,.no 2,.dif 13 10,.dif 13 11],.dup 3 2,.split 4 [.split 5 [.no 5,.dup 5 0,.no 1,.dif 6 4,.no 15,.dup 2 0,.dif 23 4,.no 15,.dif 6 4,.no 1,.dup 5 0,.no 15,.dif 24 5],.no 2,.dup 4 1,.no 3,.dup 4 2,.no 7,.dif 17 10,.dup 4 2,.no 3,.dup 4 1,.no 2,.no 3,.dif 25 11],.split 4 [.split 5 [.no 5,.dup 5 0,.no 1,.dif 6 5,.no 15,.dif 22 5,.dup 2 0,.no 15,.dif 6 5,.no 1,.dup 5 0,.dif 24 5,.no 15],.no 2,.dup 4 1,.no 3,.dup 4 2,.dif 16 11,.no 7,.dup 4 2,.no 3,.dup 4 1,.no 2,.dif 25 11,.no 3],.dup 3 2,.split 4 [.no 11,.no 2,.no 3,.no 3,.dup 4 2,.dif 16 8,.dif 17 8,.dup 4 2,.no 3,.no 3,.no 2,.dif 13 10,.dif 13 11],.no 3,.no 15,.split 4 [.split 5 [.no 5,.dup 5 0,.no 1,.dif 10 3,.no 15,.no 15,.dif 27 23,.no 15,.dif 10 3,.no 1,.dup 5 0,.dup 2 0,.dif 22 5],.no 2,.dup 4 1,.no 3,.dup 4 2,.no 3,.dif 26 17,.dup 4 2,.no 3,.dup 4 1,.no 2,.no 7,.dif 16 11],.split 4 [.split 5 [.no 5,.dup 5 0,.no 1,.dif 11 3,.no 15,.dif 27 23,.no 15,.no 15,.dif 11 3,.no 1,.dup 5 0,.dif 23 4,.dup 2 0],.no 2,.dup 4 1,.no 3,.dup 4 2,.dif 26 17,.no 3,.dup 4 2,.no 3,.dup 4 1,.no 2,.dif 17 10,.no 7]]
set_option maxRecDepth 6000 in
set_option maxHeartbeats 100000000 in
theorem clear11 : check 11 cert11 = true := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 100000000 in
def cert12 : Cert := .split 3 [.split 4 [.no 4,.dup 4 0,.dup 4 1,.no 1,.no 2,.split 5 [.dup 2 0,.dup 5 0,.no 1,.no 3,.no 3,.no 9,.dif 16 11,.no 3,.no 3,.no 1,.dup 5 0,.no 1,.dif 26 17],.split 5 [.dup 2 0,.dup 5 0,.no 1,.no 3,.no 3,.dif 17 10,.no 9,.no 3,.no 3,.no 1,.dup 5 0,.dif 26 17,.no 1],.no 2,.no 1,.dup 4 1,.dup 4 0,.split 5 [.dup 2 0,.dup 5 0,.no 1,.no 3,.no 3,.no 1,.dif 25 11,.no 3,.no 3,.no 1,.dup 5 0,.no 9,.dif 17 10],.split 5 [.dup 2 0,.dup 5 0,.no 1,.no 3,.no 3,.dif 25 11,.no 1,.no 3,.no 3,.no 1,.dup 5 0,.dif 16 11,.no 9]],.no 15,.no 3,.split 4 [.split 5 [.no 0,.no 0,.no 0,.no 0,.no 0,.dif 16 3,.dif 17 3,.no 0,.no 0,.no 0,.no 0,.dif 12 4,.dif 12 5],.no 1,.dup 4 1,.no 1,.no 2,.split 5 [.no 1,.dup 5 0,.no 1,.dup 2 0,.no 1,.no 0,.dif 16 11,.no 1,.dup 2 0,.no 1,.dup 5 0,.no 1,.dif 12 5],.split 5 [.no 1,.dup 5 0,.no 1,.dup 2 0,.no 1,.dif 16 3,.no 0,.no 1,.dup 2 0,.no 1,.dup 5 0,.dif 12 4,.no 1],.no 2,.no 1,.dup 4 1,.no 1,.split 5 [.no 1,.dup 5 0,.no 1,.dup 2 0,.no 1,.no 1,.dif 17 3,.no 1,.dup 2 0,.no 1,.dup 5 0,.no 0,.dif 12 5],.split 5 [.no 1,.dup 5 0,.no 1,.dup 2 0,.no 1,.dif 16 3,.no 1,.no 1,.dup 2 0,.no 1,.dup 5 0,.dif 12 4,.no 0]],.dup 3 2,.split 4 [.split 5 [.no 9,.no 0,.no 0,.no 11,.no 15,.dup 2 0,.dif 23 4,.no 15,.no 11,.no 0,.no 0,.no 15,.dif 24 5],.dup 4 0,.dup 4 1,.no 1,.no 2,.no 4,.split 5 [.dif 24 17,.dup 5 0,.no 1,.dif 6 4,.no 15,.dup 2 0,.no 9,.no 15,.dif 6 4,.no 1,.dup 5 0,.no 15,.no 1],.no 2,.no 1,.dup 4 1,.dup 4 0,.split 5 [.no 6,.no 10,.no 1,.no 0,.no 2,.no 1,.dif 23 4,.no 2,.no 0,.no 1,.no 10,.no 2,.dif 17 10],.split 5 [.dif 11 4,.dup 5 0,.no 1,.dif 6 4,.no 15,.dup 2 0,.no 1,.no 15,.dif 6 4,.no 1,.dup 5 0,.no 15,.no 9]],.split 4 [.split 5 [.no 9,.no 0,.no 0,.no 11,.no 15,.dif 22 5,.dup 2 0,.no 15,.no 11,.no 0,.no 0,.dif 24 5,.no 15],.dup 4 0,.dup 4 1,.no 1,.no 2,.split 5 [.dif 24 17,.dup 5 0,.no 1,.dif 6 5,.no 15,.no 9,.dup 2 0,.no 15,.dif 6 5,.no 1,.dup 5 0,.no 1,.no 15],.no 4,.no 2,.no 1,.dup 4 1,.dup 4 0,.split 5 [.dif 10 5,.dup 5 0,.no 1,.dif 6 5,.no 15,.no 1,.dup 2 0,.no 15,.dif 6 5,.no 1,.dup 5 0,.no 9,.no 15],.split 5 [.no 6,.no 10,.no 1,.no 0,.no 2,.dif 22 5,.no 1,.no 2,.no 0,.no 1,.no 10,.dif 16 11,.no 2]],.dup 3 2,.split 4 [.split 5 [.no 0,.no 0,.no 0,.no 0,.no 0,.dif 16 3,.dif 17 3,.no 0,.no 0,.no 0,.no 0,.dif 12 4,.dif 12 5],.no 1,.dup 4 1,.no 1,.no 2,.split 5 [.no 1,.dup 5 0,.no 1,.dup 2 0,.no 1,.no 0,.dif 16 11,.no 1,.dup 2 0,.no 1,.dup 5 0,.no 1,.dif 12 5],.split 5 [.no 1,.dup 5 0,.no 1,.dup 2 0,.no 1,.dif 16 3,.no 0,.no 1,.dup 2 0,.no 1,.dup 5 0,.dif 12 4,.no 1],.no 2,.no 1,.dup 4 1,.no 1,.split 5 [.no 1,.dup 5 0,.no 1,.dup 2 0,.no 1,.no 1,.dif 17 3,.no 1,.dup 2 0,.no 1,.dup 5 0,.no 0,.dif 12 5],.split 5 [.no 1,.dup 5 0,.no 1,.dup 2 0,.no 1,.dif 16 3,.no 1,.no 1,.dup 2 0,.no 1,.dup 5 0,.dif 12 4,.no 0]],.no 3,.no 15,.split 4 [.split 5 [.no 9,.no 0,.no 0,.no 11,.no 15,.no 15,.dif 27 23,.no 15,.no 11,.no 0,.no 0,.dup 2 0,.dif 22 5],.dup 4 0,.dup 4 1,.no 1,.no 2,.split 5 [.no 6,.no 10,.no 1,.no 0,.no 2,.no 2,.dif 16 11,.no 2,.no 0,.no 1,.no 10,.no 1,.dif 22 5],.split 5 [.dif 10 5,.dup 5 0,.no 1,.dif 10 3,.no 15,.no 15,.no 9,.no 15,.dif 10 3,.no 1,.dup 5 0,.dup 2 0,.no 1],.no 2,.no 1,.dup 4 1,.dup 4 0,.no 4,.split 5 [.dif 25 23,.dup 5 0,.no 1,.dif 10 3,.no 15,.no 15,.no 1,.no 15,.dif 10 3,.no 1,.dup 5 0,.dup 2 0,.no 9]],.split 4 [.split 5 [.no 9,.no 0,.no 0,.no 11,.no 15,.dif 27 23,.no 15,.no 15,.no 11,.no 0,.no 0,.dif 23 4,.dup 2 0],.dup 4 0,.dup 4 1,.no 1,.no 2,.split 5 [.dif 11 4,.dup 5 0,.no 1,.dif 11 3,.no 15,.no 9,.no 15,.no 15,.dif 11 3,.no 1,.dup 5 0,.no 1,.dup 2 0],.split 5 [.no 6,.no 10,.no 1,.no 0,.no 2,.dif 17 10,.no 2,.no 2,.no 0,.no 1,.no 10,.dif 23 4,.no 1],.no 2,.no 1,.dup 4 1,.dup 4 0,.split 5 [.dif 25 23,.dup 5 0,.no 1,.dif 11 3,.no 15,.no 1,.no 15,.no 15,.dif 11 3,.no 1,.dup 5 0,.no 9,.dup 2 0],.no 4]]
set_option maxRecDepth 6000 in
set_option maxHeartbeats 100000000 in
theorem clear12 : check 12 cert12 = true := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 100000000 in
def cert13 : Cert := .no 9
set_option maxRecDepth 6000 in
set_option maxHeartbeats 100000000 in
theorem clear13 : check 13 cert13 = true := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 100000000 in
def cert14 : Cert := .no 9
set_option maxRecDepth 6000 in
set_option maxHeartbeats 100000000 in
theorem clear14 : check 14 cert14 = true := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 100000000 in
def cert15 : Cert := .split 3 [.split 4 [.no 7,.no 14,.no 10,.no 0,.no 0,.split 5 [.no 4,.dup 5 0,.dif 12 4,.no 1,.no 14,.dup 2 0,.dif 23 4,.no 14,.no 1,.dif 12 4,.dup 5 0,.no 14,.dif 24 5],.split 5 [.no 4,.dup 5 0,.dif 12 5,.no 1,.no 14,.dif 22 5,.dup 2 0,.no 14,.no 1,.dif 12 5,.dup 5 0,.dif 24 5,.no 14],.no 0,.no 0,.no 10,.no 14,.split 5 [.no 4,.dup 5 0,.dif 16 3,.no 1,.no 14,.no 14,.dif 27 23,.no 14,.no 1,.dif 16 3,.dup 5 0,.dup 2 0,.dif 22 5],.split 5 [.no 4,.dup 5 0,.dif 17 3,.no 1,.no 14,.dif 27 23,.no 14,.no 14,.no 1,.dif 17 3,.dup 5 0,.dif 23 4,.dup 2 0]],.no 2,.no 3,.dup 3 1,.dup 3 2,.split 4 [.split 5 [.dup 2 0,.dup 5 0,.no 3,.no 1,.no 3,.no 3,.dif 25 23,.no 3,.no 1,.no 3,.dup 5 0,.no 5,.dif 10 5],.no 14,.dif 13 10,.no 3,.dup 4 2,.no 7,.dif 17 10,.dup 4 2,.no 3,.dif 13 10,.no 14,.no 3,.dif 25 11],.split 4 [.split 5 [.dup 2 0,.dup 5 0,.no 3,.no 1,.no 3,.dif 25 23,.no 3,.no 3,.no 1,.no 3,.dup 5 0,.dif 11 4,.no 5],.no 14,.dif 13 11,.no 3,.dup 4 2,.dif 16 11,.no 7,.dup 4 2,.no 3,.dif 13 11,.no 14,.dif 25 11,.no 3],.dup 3 2,.dup 3 1,.no 3,.no 2,.split 4 [.split 5 [.dup 2 0,.dup 5 0,.no 3,.no 1,.no 3,.no 5,.dif 11 4,.no 3,.no 1,.no 3,.dup 5 0,.no 3,.dif 24 17],.no 14,.dif 16 8,.no 3,.dup 4 2,.no 3,.dif 26 17,.dup 4 2,.no 3,.dif 16 8,.no 14,.no 7,.dif 16 11],.split 4 [.split 5 [.dup 2 0,.dup 5 0,.no 3,.no 1,.no 3,.dif 10 5,.no 5,.no 3,.no 1,.no 3,.dup 5 0,.dif 24 17,.no 3],.no 14,.dif 17 8,.no 3,.dup 4 2,.dif 26 17,.no 3,.dup 4 2,.no 3,.dif 17 8,.no 14,.dif 17 10,.no 7]]
set_option maxRecDepth 6000 in
set_option maxHeartbeats 100000000 in
theorem clear15 : check 15 cert15 = true := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 100000000 in
def cert16 : Cert := .no 7
set_option maxRecDepth 6000 in
set_option maxHeartbeats 100000000 in
theorem clear16 : check 16 cert16 = true := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 100000000 in
def cert17 : Cert := .no 9
set_option maxRecDepth 6000 in
set_option maxHeartbeats 100000000 in
theorem clear17 : check 17 cert17 = true := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 100000000 in
def cert18 : Cert := .split 3 [.split 4 [.dup 2 0,.dup 4 0,.no 3,.no 1,.no 3,.split 5 [.no 4,.dup 5 0,.no 1,.dup 5 1,.no 2,.no 9,.dif 16 11,.no 2,.dup 5 1,.no 1,.dup 5 0,.no 1,.dif 26 17],.split 5 [.no 4,.dup 5 0,.no 1,.dup 5 1,.no 2,.dif 17 10,.no 9,.no 2,.dup 5 1,.no 1,.dup 5 0,.dif 26 17,.no 1],.no 3,.no 1,.no 3,.dup 4 0,.split 5 [.no 4,.dup 5 0,.no 1,.dup 5 1,.no 2,.no 1,.dif 25 11,.no 2,.dup 5 1,.no 1,.dup 5 0,.no 9,.dif 17 10],.split 5 [.no 4,.dup 5 0,.no 1,.dup 5 1,.no 2,.dif 25 11,.no 1,.no 2,.dup 5 1,.no 1,.dup 5 0,.dif 16 11,.no 9]],.no 14,.split 4 [.no 1,.dup 4 0,.dup 2 0,.no 1,.no 1,.dif 10 3,.dif 11 3,.no 1,.no 1,.dup 2 0,.dup 4 0,.dif 6 4,.dif 6 5],.no 3,.dup 3 2,.split 4 [.split 5 [.no 9,.no 1,.no 1,.dup 5 1,.no 2,.no 1,.dif 24 11,.no 2,.dup 5 1,.no 1,.no 1,.no 5,.dif 17 4],.dup 4 0,.dif 12 4,.no 1,.no 14,.dup 2 0,.dif 23 4,.no 14,.no 1,.dif 12 4,.dup 4 0,.no 14,.dif 24 5],.split 4 [.split 5 [.no 9,.no 1,.no 1,.dup 5 1,.no 2,.dif 24 11,.no 1,.no 2,.dup 5 1,.no 1,.no 1,.dif 16 5,.no 5],.dup 4 0,.dif 12 5,.no 1,.no 14,.dif 22 5,.dup 2 0,.no 14,.no 1,.dif 12 5,.dup 4 0,.dif 24 5,.no 14],.dup 3 2,.no 3,.split 4 [.no 1,.dup 4 0,.dup 2 0,.no 1,.no 1,.dif 10 3,.dif 11 3,.no 1,.no 1,.dup 2 0,.dup 4 0,.dif 6 4,.dif 6 5],.no 14,.split 4 [.split 5 [.no 9,.no 1,.no 1,.dup 5 1,.no 2,.no 5,.dif 16 5,.no 2,.dup 5 1,.no 1,.no 1,.no 1,.dif 26 23],.dup 4 0,.dif 16 3,.no 1,.no 14,.no 14,.dif 27 23,.no 14,.no 1,.dif 16 3,.dup 4 0,.dup 2 0,.dif 22 5],.split 4 [.split 5 [.no 9,.no 1,.no 1,.dup 5 1,.no 2,.dif 17 4,.no 5,.no 2,.dup 5 1,.no 1,.no 1,.dif 26 23,.no 1],.dup 4 0,.dif 17 3,.no 1,.no 14,.dif 27 23,.no 14,.no 14,.no 1,.dif 17 3,.dup 4 0,.dif 23 4,.dup 2 0]]
set_option maxRecDepth 6000 in
set_option maxHeartbeats 100000000 in
theorem clear18 : check 18 cert18 = true := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 100000000 in
def cert19 : Cert := .no 10
set_option maxRecDepth 6000 in
set_option maxHeartbeats 100000000 in
theorem clear19 : check 19 cert19 = true := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 100000000 in
def cert20 : Cert := .no 0
set_option maxRecDepth 6000 in
set_option maxHeartbeats 100000000 in
theorem clear20 : check 20 cert20 = true := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 100000000 in
def cert21 : Cert := .no 8
set_option maxRecDepth 6000 in
set_option maxHeartbeats 100000000 in
theorem clear21 : check 21 cert21 = true := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 100000000 in
def cert22 : Cert := .no 7
set_option maxRecDepth 6000 in
set_option maxHeartbeats 100000000 in
theorem clear22 : check 22 cert22 = true := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 100000000 in
def cert23 : Cert := .split 3 [.split 4 [.no 4,.split 5 [.no 0,.no 0,.no 0,.no 0,.no 0,.dif 12 10,.dif 12 11,.no 0,.no 0,.no 0,.no 0,.dif 16 2,.dif 17 2],.dup 4 0,.no 13,.no 1,.split 5 [.no 7,.no 10,.no 13,.no 0,.no 0,.dup 1 0,.dif 16 11,.no 0,.no 0,.no 13,.no 10,.no 13,.dif 26 17],.split 5 [.no 7,.no 10,.no 13,.no 0,.no 0,.dif 17 10,.dup 1 0,.no 0,.no 0,.no 13,.no 10,.dif 26 17,.no 13],.no 1,.no 13,.dup 4 0,.split 5 [.no 0,.no 0,.no 0,.no 0,.no 0,.dif 12 10,.dif 12 11,.no 0,.no 0,.no 0,.no 0,.dif 16 2,.dif 17 2],.split 5 [.no 7,.no 10,.no 13,.no 0,.no 0,.no 13,.dif 25 11,.no 0,.no 0,.no 13,.no 10,.dup 1 0,.dif 17 10],.split 5 [.no 7,.no 10,.no 13,.no 0,.no 0,.dif 25 11,.no 13,.no 0,.no 0,.no 13,.no 10,.dif 16 11,.dup 1 0]],.no 2,.no 3,.dup 3 1,.dup 3 2,.split 4 [.split 5 [.dup 1 0,.no 1,.no 1,.dup 5 1,.no 2,.no 7,.dif 23 4,.no 2,.dup 5 1,.no 1,.no 1,.no 2,.dif 24 5],.split 5 [.no 2,.dup 1 0,.no 2,.dup 5 1,.no 2,.no 0,.dif 12 11,.no 2,.dup 5 1,.no 2,.dup 1 0,.no 2,.dif 17 2],.dup 4 0,.no 13,.no 1,.no 4,.split 5 [.dif 24 17,.dif 8 5,.no 13,.dup 5 1,.no 2,.no 7,.dup 1 0,.no 2,.dup 5 1,.no 13,.dif 8 5,.no 2,.no 13],.no 1,.no 13,.dup 4 0,.split 5 [.no 2,.dup 1 0,.no 2,.dup 5 1,.no 2,.no 0,.dif 12 11,.no 2,.dup 5 1,.no 2,.dup 1 0,.no 2,.dif 17 2],.split 5 [.no 6,.no 0,.no 3,.no 11,.no 1,.no 3,.dif 23 4,.no 1,.no 11,.no 3,.no 0,.no 1,.dif 17 10],.split 5 [.dif 11 4,.dif 11 1,.no 13,.dup 5 1,.no 2,.no 7,.no 13,.no 2,.dup 5 1,.no 13,.dif 11 1,.no 2,.dup 1 0]],.split 4 [.split 5 [.dup 1 0,.no 1,.no 1,.dup 5 1,.no 2,.dif 22 5,.no 7,.no 2,.dup 5 1,.no 1,.no 1,.dif 24 5,.no 2],.split 5 [.no 2,.dup 1 0,.no 2,.dup 5 1,.no 2,.dif 12 10,.no 0,.no 2,.dup 5 1,.no 2,.dup 1 0,.dif 16 2,.no 2],.dup 4 0,.no 13,.no 1,.split 5 [.dif 24 17,.dif 8 4,.no 13,.dup 5 1,.no 2,.dup 1 0,.no 7,.no 2,.dup 5 1,.no 13,.dif 8 4,.no 13,.no 2],.no 4,.no 1,.no 13,.dup 4 0,.split 5 [.no 2,.dup 1 0,.no 2,.dup 5 1,.no 2,.dif 12 10,.no 0,.no 2,.dup 5 1,.no 2,.dup 1 0,.dif 16 2,.no 2],.split 5 [.dif 10 5,.dif 10 1,.no 13,.dup 5 1,.no 2,.no 13,.no 7,.no 2,.dup 5 1,.no 13,.dif 10 1,.dup 1 0,.no 2],.split 5 [.no 6,.no 0,.no 3,.no 11,.no 1,.dif 22 5,.no 3,.no 1,.no 11,.no 3,.no 0,.dif 16 11,.no 1]],.dup 3 2,.dup 3 1,.no 3,.no 2,.split 4 [.split 5 [.dup 1 0,.no 1,.no 1,.dup 5 1,.no 2,.no 2,.dif 27 23,.no 2,.dup 5 1,.no 1,.no 1,.no 7,.dif 22 5],.split 5 [.no 2,.dup 1 0,.no 2,.dup 5 1,.no 2,.no 2,.dif 12 11,.no 2,.dup 5 1,.no 2,.dup 1 0,.no 0,.dif 17 2],.dup 4 0,.no 13,.no 1,.split 5 [.no 6,.no 0,.no 3,.no 11,.no 1,.no 1,.dif 16 11,.no 1,.no 11,.no 3,.no 0,.no 3,.dif 22 5],.split 5 [.dif 10 5,.dif 8 5,.no 13,.dup 5 1,.no 2,.no 2,.dup 1 0,.no 2,.dup 5 1,.no 13,.dif 8 5,.no 7,.no 13],.no 1,.no 13,.dup 4 0,.split 5 [.no 2,.dup 1 0,.no 2,.dup 5 1,.no 2,.no 2,.dif 12 11,.no 2,.dup 5 1,.no 2,.dup 1 0,.no 0,.dif 17 2],.no 4,.split 5 [.dif 25 23,.dif 11 1,.no 13,.dup 5 1,.no 2,.no 2,.no 13,.no 2,.dup 5 1,.no 13,.dif 11 1,.no 7,.dup 1 0]],.split 4 [.split 5 [.dup 1 0,.no 1,.no 1,.dup 5 1,.no 2,.dif 27 23,.no 2,.no 2,.dup 5 1,.no 1,.no 1,.dif 23 4,.no 7],.split 5 [.no 2,.dup 1 0,.no 2,.dup 5 1,.no 2,.dif 12 10,.no 2,.no 2,.dup 5 1,.no 2,.dup 1 0,.dif 16 2,.no 0],.dup 4 0,.no 13,.no 1,.split 5 [.dif 11 4,.dif 8 4,.no 13,.dup 5 1,.no 2,.dup 1 0,.no 2,.no 2,.dup 5 1,.no 13,.dif 8 4,.no 13,.no 7],.split 5 [.no 6,.no 0,.no 3,.no 11,.no 1,.dif 17 10,.no 1,.no 1,.no 11,.no 3,.no 0,.dif 23 4,.no 3],.no 1,.no 13,.dup 4 0,.split 5 [.no 2,.dup 1 0,.no 2,.dup 5 1,.no 2,.dif 12 10,.no 2,.no 2,.dup 5 1,.no 2,.dup 1 0,.dif 16 2,.no 0],.split 5 [.dif 25 23,.dif 10 1,.no 13,.dup 5 1,.no 2,.no 13,.no 2,.no 2,.dup 5 1,.no 13,.dif 10 1,.dup 1 0,.no 7],.no 4]]
set_option maxRecDepth 6000 in
set_option maxHeartbeats 100000000 in
theorem clear23 : check 23 cert23 = true := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 100000000 in
def cert24 : Cert := .split 3 [.split 4 [.no 8,.no 10,.no 0,.no 13,.no 0,.split 5 [.no 4,.dif 8 4,.no 13,.dup 5 1,.no 2,.dup 1 0,.dif 16 11,.no 2,.dup 5 1,.no 13,.dif 8 4,.no 13,.dif 26 17],.split 5 [.no 4,.dif 8 5,.no 13,.dup 5 1,.no 2,.dif 17 10,.dup 1 0,.no 2,.dup 5 1,.no 13,.dif 8 5,.dif 26 17,.no 13],.no 0,.no 13,.no 0,.no 10,.split 5 [.no 4,.dif 10 1,.no 13,.dup 5 1,.no 2,.no 13,.dif 25 11,.no 2,.dup 5 1,.no 13,.dif 10 1,.dup 1 0,.dif 17 10],.split 5 [.no 4,.dif 11 1,.no 13,.dup 5 1,.no 2,.dif 25 11,.no 13,.no 2,.dup 5 1,.no 13,.dif 11 1,.dif 16 11,.dup 1 0]],.no 1,.dup 3 0,.no 3,.dup 3 2,.split 4 [.split 5 [.dup 1 0,.no 1,.no 1,.dup 5 1,.no 2,.no 1,.dif 24 11,.no 2,.dup 5 1,.no 1,.no 1,.no 5,.dif 17 4],.dif 18 4,.dup 4 0,.no 13,.no 1,.no 8,.dif 23 4,.no 1,.no 13,.dup 4 0,.dif 18 4,.no 1,.dif 24 5],.split 4 [.split 5 [.dup 1 0,.no 1,.no 1,.dup 5 1,.no 2,.dif 24 11,.no 1,.no 2,.dup 5 1,.no 1,.no 1,.dif 16 5,.no 5],.dif 18 5,.dup 4 0,.no 13,.no 1,.dif 22 5,.no 8,.no 1,.no 13,.dup 4 0,.dif 18 5,.dif 24 5,.no 1],.dup 3 2,.no 3,.dup 3 0,.no 1,.split 4 [.split 5 [.dup 1 0,.no 1,.no 1,.dup 5 1,.no 2,.no 5,.dif 16 5,.no 2,.dup 5 1,.no 1,.no 1,.no 1,.dif 26 23],.dif 22 3,.dup 4 0,.no 13,.no 1,.no 1,.dif 27 23,.no 1,.no 13,.dup 4 0,.dif 22 3,.no 8,.dif 22 5],.split 4 [.split 5 [.dup 1 0,.no 1,.no 1,.dup 5 1,.no 2,.dif 17 4,.no 5,.no 2,.dup 5 1,.no 1,.no 1,.dif 26 23,.no 1],.dif 23 3,.dup 4 0,.no 13,.no 1,.dif 27 23,.no 1,.no 1,.no 13,.dup 4 0,.dif 23 3,.dif 23 4,.no 8]]
set_option maxRecDepth 6000 in
set_option maxHeartbeats 100000000 in
theorem clear24 : check 24 cert24 = true := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 100000000 in
def cert25 : Cert := .no 0
set_option maxRecDepth 6000 in
set_option maxHeartbeats 100000000 in
theorem clear25 : check 25 cert25 = true := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 100000000 in
def cert26 : Cert := .no 12
set_option maxRecDepth 6000 in
set_option maxHeartbeats 100000000 in
theorem clear26 : check 26 cert26 = true := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 100000000 in
def cert27 : Cert := .no 11
set_option maxRecDepth 6000 in
set_option maxHeartbeats 100000000 in
theorem clear27 : check 27 cert27 = true := by decide +kernel
end Second.Rect
namespace Second.Quad
open Second.Rect
structure Q where
  c : Int
  b : Int
  a : Int
deriving DecidableEq
def tern (s x y z : F) : Q :=
  let w := z-y
  let u := x+s
  let v := y-x
  let t := z+s
  ⟨w.x*u.x-v.x*t.x,w.x*u.a+w.a*u.x-v.x*t.a-v.a*t.x,w.a*u.a-v.a*t.a⟩
def pair (p q : Q) : Int × Int :=
  if p.a=0 ∧ (p.b≠0 ∨ p.c≠0) then (-p.c,p.b)
  else if q.a=0 ∧ (q.b≠0 ∨ q.c≠0) then (-q.c,q.b)
  else (q.c*p.a-p.c*q.a,p.b*q.a-q.b*p.a)
def evalAt (n d : Int) (p : Q) := p.c*d*d+p.b*d*n+p.a*n*n
def val (n d : Int) (x : F) := x.x*d+x.a*n
def dist (d l i j t a b : Int) :=
  t*(j-i)*(a+l)*(b+l) == d*(a-b)*(i+l)*(j+l)
def reject (ls : List F) (s x y : F) (p q : Q) : Bool :=
  let nd := pair p q
  let n := nd.1
  let d := nd.2
  let l := val n d s
  let T := ls.map (val n d)
  decide (p=⟨-4,2,-2⟩) ||
  (if d=0 then n != 0 else
   evalAt n d p != 0 || evalAt n d q != 0 ||
   T.any (· == -l) ||
   T.any fun t => !(T.any fun a => T.any fun b => dist d l (val n d x) (val n d y) t a b))
def test (ls : List F) (s : F) :=
  (s == O) || (ls.any fun x => x == -s) ||
  ls.all fun x => ls.all fun y => x == y ||
    ls.all fun z => x == z || y == z ||
      ls.all fun w => x == w || y == w || z == w ||
        reject ls s x y (tern s x y z) (tern s y z w)
def rep : List F := [scale (-2) X,-X,X,scale 2 X]
def line : List F := [-X,O,X,scale 2 X]
def sites (h : F) := line.filter fun v => line.contains (h-v)
def pool4 (h : F) := rep ++ ((sites h).map (· - A))
def light (h : F) (ls : List F) := h-A-A-total ls
def bank4 (h : F) := choose 6 (pool4 h)
def bankPass (h : F) := (bank4 h).all fun ls => test ls (light h ls)
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 8000 in
theorem case0 : bankPass O = true := by decide +kernel
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 8000 in
theorem case1 : bankPass X = true := by decide +kernel
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 8000 in
theorem case2 : bankPass (scale 2 X) = true := by decide +kernel
end Second.Quad
namespace Second.Charts
open Second.Rect
def triple : List (List F) := [[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨0,0,1,0,0⟩,⟨0,-1,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨0,0,1,0,0⟩,⟨2,0,0,0,0⟩,⟨-2,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨0,0,1,0,0⟩,⟨1,-1,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨0,0,1,0,0⟩,⟨2,0,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨0,0,1,0,0⟩,⟨-1,1,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨0,0,1,0,0⟩,⟨0,2,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨0,0,1,0,0⟩,⟨0,1,-1,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨0,0,1,0,0⟩,⟨-1,2,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨0,0,1,0,0⟩,⟨1,1,-1,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨0,0,1,0,0⟩,⟨2,1,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨0,0,1,0,0⟩,⟨0,2,-1,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨0,0,1,0,0⟩,⟨1,0,-1,0,0⟩,⟨1,-1,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨0,0,1,0,0⟩,⟨0,1,-1,0,0⟩,⟨1,-1,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨0,0,1,0,0⟩,⟨0,-1,1,0,0⟩,⟨1,-1,0,0,0⟩]]
def plane : List (List F) := [[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨2,0,0,0,0⟩,⟨-1,0,0,0,0⟩,⟨-2,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨1,-1,0,0,0⟩,⟨0,-1,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨0,2,0,0,0⟩,⟨-1,0,0,0,0⟩,⟨0,-2,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨2,0,0,0,0⟩,⟨0,-1,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨2,-1,0,0,0⟩,⟨0,-1,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨3,0,0,0,0⟩,⟨-3,0,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨3,0,0,0,0⟩,⟨0,-1,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨-1,2,0,0,0⟩,⟨1,-2,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨2,0,0,0,0⟩,⟨4,0,0,0,0⟩,⟨-4,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨1,-1,0,0,0⟩,⟨2,0,0,0,0⟩,⟨-2,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨3,0,0,0,0⟩,⟨2,0,0,0,0⟩,⟨-2,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨-1,1,0,0,0⟩,⟨2,0,0,0,0⟩,⟨-2,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨0,2,0,0,0⟩,⟨2,0,0,0,0⟩,⟨-2,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨-2,1,0,0,0⟩,⟨2,0,0,0,0⟩,⟨-2,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨-4,0,0,0,0⟩,⟨2,0,0,0,0⟩,⟨-2,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨-3,0,0,0,0⟩,⟨2,0,0,0,0⟩,⟨-2,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨-2,-1,0,0,0⟩,⟨2,0,0,0,0⟩,⟨-2,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨-1,2,0,0,0⟩,⟨2,0,0,0,0⟩,⟨-2,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨3,1,0,0,0⟩,⟨2,0,0,0,0⟩,⟨-2,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨-5,0,0,0,0⟩,⟨2,0,0,0,0⟩,⟨-2,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨-2,0,0,0,0⟩,⟨2,0,0,0,0⟩,⟨-6,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨3,-1,0,0,0⟩,⟨2,0,0,0,0⟩,⟨-2,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨5,0,0,0,0⟩,⟨2,0,0,0,0⟩,⟨-2,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨-2,0,0,0,0⟩,⟨-4,0,0,0,0⟩,⟨4,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨-1,-1,0,0,0⟩,⟨2,0,0,0,0⟩,⟨-2,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨-2,2,0,0,0⟩,⟨2,0,0,0,0⟩,⟨-2,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨2,2,0,0,0⟩,⟨2,0,0,0,0⟩,⟨-2,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨4,-1,0,0,0⟩,⟨2,0,0,0,0⟩,⟨-2,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨-4,-1,0,0,0⟩,⟨2,0,0,0,0⟩,⟨-2,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨4,1,0,0,0⟩,⟨2,0,0,0,0⟩,⟨-2,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨2,0,0,0,0⟩,⟨1,-1,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨0,2,0,0,0⟩,⟨1,-2,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨-1,2,0,0,0⟩,⟨1,-1,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨1,1,0,0,0⟩,⟨1,-1,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨0,3,0,0,0⟩,⟨0,2,0,0,0⟩,⟨0,-3,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨0,2,0,0,0⟩,⟨1,-1,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨-2,0,0,0,0⟩,⟨1,-1,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨-1,-1,0,0,0⟩,⟨1,-1,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨-1,2,0,0,0⟩,⟨2,-2,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨2,1,0,0,0⟩,⟨1,-1,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨-1,3,0,0,0⟩,⟨1,-1,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨1,2,0,0,0⟩,⟨1,-1,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨0,-2,0,0,0⟩,⟨1,-1,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨-2,-1,0,0,0⟩,⟨1,-1,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨1,2,0,0,0⟩,⟨0,-2,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨-1,1,0,0,0⟩,⟨2,0,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨0,2,0,0,0⟩,⟨2,0,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨-2,1,0,0,0⟩,⟨2,0,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨-2,2,0,0,0⟩,⟨2,0,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨4,-1,0,0,0⟩,⟨2,0,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨3,1,0,0,0⟩,⟨2,0,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨1,1,0,0,0⟩,⟨-1,1,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨-1,2,0,0,0⟩,⟨-1,1,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨-1,2,0,0,0⟩,⟨-2,2,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨2,1,0,0,0⟩,⟨-1,1,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨2,-2,0,0,0⟩,⟨-1,2,0,0,0⟩,⟨-2,2,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨2,-1,0,0,0⟩,⟨0,2,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨2,-2,0,0,0⟩,⟨0,2,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨2,1,0,0,0⟩,⟨0,2,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨-1,4,0,0,0⟩,⟨0,2,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨-2,2,0,0,0⟩,⟨0,2,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨-2,2,0,0,0⟩,⟨2,0,0,0,0⟩,⟨2,-2,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨2,2,0,0,0⟩,⟨2,1,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨-3,2,0,0,0⟩,⟨-1,2,0,0,0⟩,⟨-1,0,0,0,0⟩]]
end Second.Charts
namespace Second
open Finset
open scoped Classical
noncomputable section
variable {A B C S : Finset ℝ} {L t a b : ℝ} {w : ℝ → ℝ}
def Twice (S : Finset ℝ) (x : ℝ) : Prop :=
  2 ≤ (S.filter fun s => s+x ∈ S).card
theorem seven_match (na : A.card = 7) (nb : B.card = 7) (nc : C.card = 6)
    (balance : L = B.sum id - A.sum id - C.sum id)
    (hw : A.image w = B) (lab : C ⊆ A.image fun t => w t - t) :
    ∃ e ∈ A, w e - e = L ∧
      (∀ i ∈ A.erase e, w i - i ∈ C) ∧
      Set.InjOn (fun t => w t - t) ↑(A.erase e) := by
  let f := fun t => w t - t
  have pick : ∀ x ∈ C, ∃ t ∈ A, f t = x := fun x hx => mem_image.mp (lab hx)
  choose! p hp using pick
  have ii : Set.InjOn p ↑C := fun x hx y hy eq => by rw [← (hp x hx).2,eq,(hp y hy).2]
  have sub : C.image p ⊆ A := image_subset_iff.mpr fun x hx => (hp x hx).1
  have one : (A \ C.image p).card = 1 := by
    rw [card_sdiff_of_subset sub,card_image_iff.mpr ii,na,nc]
  obtain ⟨e,he⟩ := card_eq_one.mp one
  have off := mem_sdiff.mp (show e ∈ A \ C.image p by rw [he]; exact mem_singleton_self _)
  have eq : A.erase e = C.image p := by
    symm
    apply eq_of_subset_of_card_le
    · intro x hx
      exact mem_erase.mpr ⟨fun z => off.2 (z ▸ hx),sub hx⟩
    rw [card_erase_of_mem off.1,card_image_iff.mpr ii,na,nc]
  have re : (A.erase e).image f = C := by
    rw [eq,image_image]
    exact (image_congr (show ∀ x ∈ C, (f ∘ p) x = id x from fun x hx => (hp x hx).2)).trans image_id
  have fi : Set.InjOn f ↑(A.erase e) := card_image_iff.mp (by rw [re,eq,card_image_iff.mpr ii])
  refine ⟨e,off.1,?_,fun i hi => re ▸ mem_image_of_mem f hi,fi⟩
  have wi : Set.InjOn w ↑A := card_image_iff.mp (by rw [hw,na,nb])
  have total : A.sum f = B.sum id - A.sum id := by
    unfold f
    rw [sum_sub_distrib,← hw,sum_image wi]
    rfl
  have part : (A.erase e).sum f = C.sum id := by rw [← re,sum_image fi]; rfl
  rw [← add_sum_erase _ f off.1,part] at total
  change f e = L
  linarith
namespace Pairs
def occ (S : Finset ℝ) (t : ℝ) := (S.filter fun s => s+t ∈ S).card
theorem contacts (rich : 3 ≤ ((insert a S).filter fun s => s+t ∈ insert b S).card)
    (few : occ S t < 3) :
    (t ≠ b-a → a+t ∈ S ∨ b-t ∈ S) ∧
    (occ S t < 2 → t ≠ b-a ∧ a+t ∈ S ∧ b-t ∈ S) := by
  let R := (insert a S).filter fun s => s+t ∈ insert b S
  let I := S.filter fun s => s+t ∈ S
  change I.card < 3 at few
  change 3 ≤ R.card at rich
  have sub : R ⊆ I ∪ ({a,b-t} : Finset ℝ) := by
    intro x hx
    obtain ⟨u,v⟩ := mem_filter.mp hx
    rcases mem_insert.mp u with h|h
    · exact mem_union_right _ (mem_insert.mpr (.inl h))
    rcases mem_insert.mp v with k|k
    · exact mem_union_right _ (mem_insert.mpr (.inr (mem_singleton.mpr (eq_sub_of_add_eq k))))
    exact mem_union_left _ (mem_filter.mpr ⟨h,k⟩)
  constructor
  · intro ne
    by_contra! bad
    have le : R ⊆ I := by
      intro x hx
      obtain ⟨u,v⟩ := mem_filter.mp hx
      rcases mem_insert.mp u with i|i
      · rcases mem_insert.mp v with j|j
        · exact (ne (by linarith)).elim
        exact (bad.1 (i ▸ j)).elim
      rcases mem_insert.mp v with j|j
      · exact (bad.2 ((eq_sub_of_add_eq j) ▸ i)).elim
      exact mem_filter.mpr ⟨i,j⟩
    have := card_le_card le
    omega
  intro single
  change I.card < 2 at single
  have ub := card_union_le I ({a,b-t} : Finset ℝ)
  have ne : a ≠ b-t := by
    intro bad
    have sm : ({a,b-t} : Finset ℝ) = {a} := by rw [← bad]; ext; simp
    have le := (card_le_card sub).trans ub
    rw [sm,card_singleton] at le
    omega
  rw [card_pair ne] at ub
  have eq := eq_of_subset_of_card_le sub (by omega)
  have ext : ({a,b-t} : Finset ℝ) ⊆ R := by rw [eq]; exact subset_union_right
  have s := (mem_filter.mp (ext (mem_insert_self ..))).2
  have q := (mem_filter.mp (ext (mem_insert_of_mem (mem_singleton_self _)))).1
  exact ⟨fun z => ne (by linarith),
    (mem_insert.mp s).resolve_left (fun e => ne (eq_sub_of_add_eq e)),
    (mem_insert.mp q).resolve_left ne.symm⟩
end Pairs
end
end Second
namespace Second.Rect
open Finset
open scoped Classical
noncomputable section
structure Frame where
  x : ℝ
  y : ℝ
  e : ℝ
  g : ℝ
  a : ℝ
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 6000 in
def atF (p : Frame) (v : F) : ℝ :=
  v.x*p.x + v.y*p.y + v.e*p.e + v.f*p.g + v.a*p.a
variable (p : Frame)
@[simp] theorem at_zero : atF p O = 0 := by simp [atF,O]
@[simp] theorem at_A : atF p A = p.a := by simp [atF,A]
@[simp] theorem at_X : atF p X = p.x := by simp [atF,X]
@[simp] theorem at_Y : atF p Y = p.y := by simp [atF,Y]
@[simp] theorem at_E : atF p E = p.e := by simp [atF,E]
@[simp] theorem at_G : atF p G = p.g := by simp [atF,G]
@[simp] theorem at_scale (k : ℤ) (v : F) : atF p (scale k v) = k*atF p v := by
  unfold atF scale; push_cast; ring
@[simp] theorem at_add (v w : F) : atF p (v+w) = atF p v + atF p w := by
  change atF p ⟨v.x+w.x,v.y+w.y,v.e+w.e,v.f+w.f,v.a+w.a⟩ = _
  unfold atF; push_cast; ring
@[simp] theorem at_sub (v w : F) : atF p (v-w) = atF p v - atF p w := by
  change atF p ⟨v.x-w.x,v.y-w.y,v.e-w.e,v.f-w.f,v.a-w.a⟩ = _
  unfold atF; push_cast; ring
@[simp] theorem at_neg (v : F) : atF p (-v) = -atF p v := by
  change atF p (scale (-1) v) = _
  simp
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 6000 in
def models (r : System) : Prop := ∀ v, atF p (r v)=0 ↔ atF p v=0
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 6000 in
def injects (vs : List F) : Prop := ∀ u ∈ vs, ∀ v ∈ vs, atF p u = atF p v → u=v
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 6000 in
def meets (d : List F) : Prop := ∃ t ∈ d, atF p t=0
structure Valid (ls : List F) (m K : ℝ) : Prop where
  kn : K ≠ 0
  safe : ∀ v ∈ avoid ls, atF p v ≠ 0
  dist : injects p internal
  uniq : injects p ls
  req : ∀ d ∈ clauses ls, meets p d
  frac : ∀ v ∈ ls, ∃ w ∈ grid, (m+atF p w)*(atF p v+atF p (shift ls)) = K*atF p v
variable {p} {r : System} {ls : List F} {m K : ℝ}
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 6000 in
theorem extension (h : models p r) {u : F} (hu : atF p u = 0) :
    models p (extend r u) := by
  intro v
  unfold extend eliminate
  split
  · exact h v
  next z =>
    have ne : pivot (r u) (r u) ≠ 0 := fun e => z (by simp [e])
    have nz : ((pivot (r u) (r u)):ℝ) ≠ 0 := by exact_mod_cast ne
    simp only [at_sub,at_scale,(h u).mpr hu,mul_zero,sub_zero,mul_eq_zero,nz,false_or]
    exact h v
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 6000 in
theorem vanish (h : models p r) {v : F} (ok : vanishes r v = true) : atF p v=0 := by
  apply (h v).mp
  rw [show r v = O from of_decide_eq_true ok, at_zero]
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 6000 in
theorem injects.no_collision {vs : List F} (inj : injects p vs) (h : models p r)
    {i j : ℕ} {v w : F} (hi : vs[i]?=some v) (hj : vs[j]?=some w)
    (ok : sameZero r vs i j=true) : False := by
  simp only [sameZero,hi,hj,Option.getD_some,Bool.and_eq_true,decide_eq_true_eq] at ok
  have eq := vanish h ok.2
  rw [at_sub,sub_eq_zero] at eq
  exact ok.1 (inj _ (List.mem_of_getElem? hi) _ (List.mem_of_getElem? hj) eq)
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 6000 in
def finishSet : List ℤ := [-15,-11,-5,-3,3,5,11,15]
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 6000 in
theorem terminal (H : Valid p ls m K) (h : models p r) (ok : last r ls=true) : False := by
  have hit {v w} (q : forced r v w = true) : atF p v=atF p w := by
    have eq : atF p (v-w)=0 := vanish h q
    rw [at_sub,sub_eq_zero] at eq
    exact eq
  rw [last,Bool.and_eq_true,Bool.and_eq_true] at ok
  have sl : atF p (shift ls) = 2*p.a := by simpa using hit ok.1.1
  have nz : p.a ≠ 0 := by
    intro eq
    exact H.safe (shift ls) (by simp [avoid]) (by rw [sl,eq,mul_zero])
  have get (k : ℤ) (hk : k ∈ ([-16,-12,4] : List ℤ)) :
      ∃ i ∈ finishSet, (m+i*p.a)*(k+2) = K*k := by
    obtain ⟨v,hv,e⟩ := List.any_eq_true.mp (List.all_eq_true.mp ok.2 k hk)
    obtain ⟨w,hw,t⟩ := H.frac _ hv
    obtain ⟨i,hi,f⟩ := List.any_eq_true.mp (List.all_eq_true.mp ok.1.2 w hw)
    rw [hit e,hit f,at_scale,at_scale,at_A,sl] at t
    refine ⟨i,hi,mul_right_cancel₀ nz ?_⟩
    linear_combination t
  obtain ⟨i,hi,u⟩ := get (-16) (by decide)
  obtain ⟨j,hj,v⟩ := get (-12) (by decide)
  obtain ⟨k,hk,w⟩ := get 4 (by decide)
  norm_num at u v w
  have eq : 25*((j:ℝ)-i)=3*((i:ℝ)-k) := by
    apply mul_right_cancel₀ nz
    linear_combination -2*u + (5/2)*v + (1/2)*w
  have uniq : ∀ i ∈ finishSet, ∀ j ∈ finishSet, ∀ k ∈ finishSet,
      25*(j-i) = 3*(i-k) → i=j := by decide +kernel
  have ij := uniq i hi j hj k hk (by exact_mod_cast eq)
  subst j
  exact H.kn (by linear_combination (5/4)*u - (7/4)*v)
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 6000 in
theorem joint_seek {α β : Type} {f : α → β → Bool}
    {xs : List α} {ys : List β} (ok : jointly f xs ys = true) {t : α} (ht : t ∈ xs) :
    ∃ c, f t c=true := by
  induction xs generalizing ys with
  | nil => cases ht
  | cons a l ih =>
    cases ys with
    | nil => simp [jointly] at ok
    | cons b r =>
      rw [jointly,Bool.and_eq_true] at ok
      rcases List.mem_cons.mp ht with rfl|ht
      · exact ⟨b,ok.1⟩
      exact ih ok.2 ht
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 6000 in
theorem closed (H : Valid p ls m K) (n : ℕ) (c : Cert) (h : models p r)
    (ok : verify ls n r c=true) : False := by
  induction n generalizing r c with
  | zero => simp [verify] at ok
  | succ n ih =>
    cases c with
    | no i =>
      rw [verify] at ok
      cases e : (avoid ls)[i]? with
      | none => simp [e] at ok
      | some t =>
        simp only [e,Option.map_some,Option.getD_some] at ok
        exact H.safe t (List.mem_of_getElem? e) (vanish h ok)
    | dif i j =>
      rw [verify] at ok
      split at ok
      · exact H.dist.no_collision h (i:=i) (j:=j) (by assumption) (by assumption) ok
      contradiction
    | dup i j =>
      rw [verify] at ok
      split at ok
      · exact H.uniq.no_collision h (i:=i) (j:=j) (by assumption) (by assumption) ok
      contradiction
    | done => exact terminal H h (by rwa [verify] at ok)
    | split i children =>
      rw [verify] at ok
      cases e : (clauses ls)[i]? with
      | none => simp [e] at ok
      | some d =>
        rw [e] at ok
        obtain ⟨u,um,ue⟩ := H.req d (List.mem_of_getElem? e)
        obtain ⟨k,w⟩ := joint_seek ok um
        exact ih k (extension h ue) w
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 6000 in
theorem impossible (H : Valid p ls m K) (mem : ls ∈ bank) : False := by
  obtain ⟨i,a,e⟩ := List.mem_iff_getElem.mp mem
  have ev : bank[i]?.getD [] = ls := by rw [List.getElem?_eq_getElem a, e]; rfl
  have size : bank.length = 28 := by decide +kernel
  rw [size] at a
  have proof : ∃ c, check i c=true := by
    interval_cases i
    · exact ⟨cert0,clear0⟩
    · exact ⟨cert1,clear1⟩
    · exact ⟨cert2,clear2⟩
    · exact ⟨cert3,clear3⟩
    · exact ⟨cert4,clear4⟩
    · exact ⟨cert5,clear5⟩
    · exact ⟨cert6,clear6⟩
    · exact ⟨cert7,clear7⟩
    · exact ⟨cert8,clear8⟩
    · exact ⟨cert9,clear9⟩
    · exact ⟨cert10,clear10⟩
    · exact ⟨cert11,clear11⟩
    · exact ⟨cert12,clear12⟩
    · exact ⟨cert13,clear13⟩
    · exact ⟨cert14,clear14⟩
    · exact ⟨cert15,clear15⟩
    · exact ⟨cert16,clear16⟩
    · exact ⟨cert17,clear17⟩
    · exact ⟨cert18,clear18⟩
    · exact ⟨cert19,clear19⟩
    · exact ⟨cert20,clear20⟩
    · exact ⟨cert21,clear21⟩
    · exact ⟨cert22,clear22⟩
    · exact ⟨cert23,clear23⟩
    · exact ⟨cert24,clear24⟩
    · exact ⟨cert25,clear25⟩
    · exact ⟨cert26,clear26⟩
    · exact ⟨cert27,clear27⟩
  obtain ⟨c,ok⟩ := proof
  unfold check at ok
  rw [ev] at ok
  exact closed H 5 c (fun _ => Iff.rfl) ok
end
end Second.Rect
namespace Second.Rect
open Finset
open scoped Classical
noncomputable section
structure Placed (p : Frame) (m : ℝ) (S : Finset ℝ) : Prop where
  at_grid : ∀ z, z ∈ S ↔ ∃ w ∈ grid, m+atF p w=z
  dist : injects p internal
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4000 in
def Rectangle (S : Finset ℝ) : Prop :=
  ∀ a : ℝ, ∃ p : Frame, ∃ m : ℝ, Placed p m S ∧ a = m+p.a
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4000 in
def reps (p : Frame) := (repeated.map (atF p)).toFinset
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4000 in
def site (p : Frame) (m : ℝ) (v : F) := m+atF p v
variable {p : Frame} {S C : Finset ℝ} {m a b L K t : ℝ} {ls : List F}
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4000 in
theorem mem_dd {us vs : List F} {u v : F} (hu : u ∈ us) (hv : v ∈ vs) :
    u-v ∈ dd us vs :=
  List.mem_flatMap.mpr ⟨u,hu,List.mem_map.mpr ⟨v,hv,rfl⟩⟩
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4000 in
theorem Placed.mem (h : Placed p m S) (v : F) (hv : v ∈ grid) :
    m+atF p v ∈ S := (h.at_grid _).mpr ⟨v,hv,rfl⟩
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4000 in
theorem Placed.separate (h : Placed p m S) :
    site p m E ≠ site p m G := by
  intro e
  have me : E ∈ grid := by decide
  have mg : G ∈ grid := by decide
  have bad : E-G=E-E := h.dist _ (mem_dd me mg) _ (mem_dd me me) (by
    unfold site at e
    rw [at_sub,at_sub,add_left_cancel e])
  exact (by decide : E-G≠E-E) bad
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4000 in
theorem rep_frame : ∀ u ∈ grid, ∀ v ∈ grid, ∀ w ∈ grid, ∀ z ∈ grid,
    u-v=w-z → u ≠ v → u ≠ w → u+z=O ∧ u-v ∈ repeated := by decide +kernel
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4000 in
theorem Placed.equal_edges (h : Placed p m S) {u v w z : ℝ}
    (hu : u ∈ S) (hv : v ∈ S) (hw : w ∈ S) (hz : z ∈ S)
    (eq : u-v=w-z) (uv : u ≠ v) (uw : u ≠ w) : u+z=2*m ∧ u-v ∈ reps p := by
  obtain ⟨i,hi,rfl⟩ := (h.at_grid _).mp hu
  obtain ⟨j,hj,rfl⟩ := (h.at_grid _).mp hv
  obtain ⟨k,hk,rfl⟩ := (h.at_grid _).mp hw
  obtain ⟨l,hl,rfl⟩ := (h.at_grid _).mp hz
  have iz : i-j=k-l := h.dist _ (mem_dd hi hj) _ (mem_dd hk hl) (by
    rw [at_sub,at_sub];linarith)
  obtain ⟨op,r⟩ := rep_frame i hi j hj k hk l hl iz
    (fun e => uv (by rw [e])) (fun e => uw (by rw [e]))
  have opp := congrArg (atF p) op
  rw [at_add,at_zero] at opp
  exact ⟨by linarith,List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,r,by rw [at_sub];ring⟩)⟩
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4000 in
theorem Placed.partner (h : Placed p m S) {u v : ℝ} (hu : u ∈ S) (hv : v ∈ S)
    (eq : u+v=2*m) : ∃ w ∈ rect, m+atF p w=u := by
  obtain ⟨i,hi,rfl⟩ := (h.at_grid _).mp hu
  obtain ⟨j,hj,rfl⟩ := (h.at_grid _).mp hv
  have opp : i-(X+Y)=(-X-Y)-j :=
    h.dist _ (mem_dd hi (show X+Y ∈ grid by decide)) _
      (mem_dd (show -X-Y ∈ grid by decide) hj) (by
        simp only [at_sub,at_add,at_neg];linarith)
  have good : ∀ i ∈ grid, ∀ j ∈ grid, i-(X+Y)=(-X-Y)-j → i ∈ rect := by decide +kernel
  exact ⟨i,good _ hi _ hj opp,rfl⟩
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4000 in
theorem Placed.occs (h : Placed p m S) (nz : t ≠ 0) (two : Twice S t) :
    t ∈ reps p ∧ Pairs.occ S t < 3 := by
  let I := S.filter fun x => x+t ∈ S
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp (show 1 < I.card from two)
  obtain ⟨xs,xt⟩ := mem_filter.mp hx
  have pair {r} (hr : r ∈ I) (rx : x ≠ r) : x+t+r=2*m ∧ t ∈ reps p := by
    obtain ⟨rs,rt⟩ := mem_filter.mp hr
    have z := h.equal_edges xt xs rt rs (by ring)
      (fun e => nz (by linarith)) (fun e => rx (by linarith))
    exact ⟨z.1,by simpa using z.2⟩
  have yes := pair hy ne
  have sub : I ⊆ ({x,y} : Finset ℝ) := by
    intro r hr
    by_cases e : x=r
    · exact mem_insert.mpr (.inl e.symm)
    have yr := pair hr e
    exact mem_insert.mpr (.inr (mem_singleton.mpr (by linarith [yes.1,yr.1])))
  have c := card_le_card sub
  rw [card_pair ne] at c
  exact ⟨yes.2,show I.card < 3 by omega⟩
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4000 in
theorem Placed.few (h : Placed p m S) (nz : t ≠ 0) :
    Pairs.occ S t < 3 := by
  by_cases many : Twice S t
  · exact (h.occs nz many).2
  exact lt_trans (lt_of_not_ge many : Pairs.occ S t < 2) (by decide)
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4000 in
theorem reps_count (p : Frame) : (reps p).card ≤ 4 :=
  (List.toFinset_card_le _).trans (by simp [repeated])
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4000 in
theorem reps_sum (p : Frame) : (reps p).sum id = 0 := by
  have sym : ∀ x ∈ reps p, -x ∈ reps p := by
    intro x hx
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    have r : ∀ u ∈ repeated, -u ∈ repeated := by decide +kernel
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨-u,r _ hu,at_neg p u⟩)
  have inj : Set.InjOn (fun x : ℝ => -x) ↑(reps p) := fun _ _ _ _ e => neg_injective e
  have eq : (reps p).image (fun x => -x)=reps p :=
    eq_of_subset_of_card_le (image_subset_iff.mpr sym)
      (by rw [card_image_iff.mpr inj])
  have sm : (reps p).sum id = -(reps p).sum id := by
    conv => lhs; rw [← eq,sum_image inj]
    exact Finset.sum_neg_distrib (fun x : ℝ => x)
  linarith
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4000 in
theorem two_single (p : Frame) (nc : C.card=6) (ln : L ≠ 0)
    (bal : b-a=L+C.sum id) :
    ∃ x ∈ C, ∃ y ∈ C, x ∉ reps p ∧ y ∉ reps p ∧ x ≠ y ∧ x+y ≠ b-a := by
  let T := C \ reps p
  have ub := reps_count p
  have n : 1 < T.card := by
    have least : C ⊆ T ∪ reps p := by
      intro x hx
      by_cases e : x ∈ reps p
      · exact mem_union_right _ e
      exact mem_union_left _ (mem_sdiff.mpr ⟨hx,e⟩)
    have := (card_le_card least).trans (card_union_le ..)
    omega
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp n
  have xh := mem_sdiff.mp hx
  have yh := mem_sdiff.mp hy
  by_contra bad
  have every {z} (hz : z ∈ T) (nz : x≠z) : x+z=b-a := by
    have zh := mem_sdiff.mp hz
    exact Classical.byContradiction fun e => bad ⟨x,xh.1,z,zh.1,xh.2,zh.2,nz,e⟩
  have pair := every hy ne
  have sub : C ⊆ insert x (insert y (reps p)) := by
    intro z hz
    by_cases hit : z ∈ reps p
    · exact mem_insert_of_mem (mem_insert_of_mem hit)
    by_cases xx : x=z
    · rw [←xx];exact mem_insert_self ..
    have zy := add_left_cancel ((every (mem_sdiff.mpr ⟨hz,hit⟩) xx).trans pair.symm)
    rw [zy];exact mem_insert_of_mem (mem_insert_self ..)
  have off : x ∉ insert y (reps p) := by simp [ne,xh.2]
  have seteq := eq_of_subset_of_card_le sub (by
    rw [card_insert_of_notMem off,card_insert_of_notMem yh.2]
    omega)
  rw [seteq,sum_insert off,sum_insert yh.2,reps_sum,id_eq,id_eq] at bal
  exact ln (by linarith)
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4000 in
theorem Placed.from_pair (h : Placed p m S) (nc : C.card=6) (no : 0 ∉ C)
    (ln : L ≠ 0) (bal : b-a=L+C.sum id)
    (rich : ∀ t ∈ C, 3 ≤ ((insert a S).filter fun z => z+t ∈ insert b S).card) :
    a+b=2*m ∧ ∀ t ∈ C, t ∉ reps p → a+t ∈ S ∧ b-t ∈ S := by
  have both (t) (tc : t ∈ C) (nt : t ∉ reps p) : a+t ∈ S ∧ b-t ∈ S := by
    have nz : t ≠ 0 := fun e => no (e ▸ tc)
    have few : Pairs.occ S t < 2 := lt_of_not_ge fun many => nt (h.occs nz many).1
    exact ((Pairs.contacts (rich _ tc) (h.few nz)).2 few).2
  refine ⟨?_,both⟩
  obtain ⟨x,hx,y,hy,xn,yn,ne,ns⟩ := two_single p nc ln bal
  obtain ⟨xu,xv⟩ := both _ hx xn
  obtain ⟨yu,yv⟩ := both _ hy yn
  have eq := h.equal_edges xu yu yv xv (by ring) (fun e => ne (by linarith)) (fun e => ns (by linarith))
  linarith [eq.1]
end
end Second.Rect
namespace Second.Rect
open Finset
open scoped Classical
noncomputable section
structure Selected (p : Frame) (C : Finset ℝ) (ls : List F) : Prop where
  mem : ∀ z, z ∈ C ↔ ∃ v ∈ ls, atF p v=z
  inj : injects p ls
  sum : atF p (total ls) = C.sum id
variable {p : Frame} {S C : Finset ℝ} {m a b L K t : ℝ} {ls : List F}
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4000 in
theorem subset_choose (p : Frame) (pool' : List F)
    (sub : ∀ z ∈ C, ∃ v ∈ pool', atF p v=z) :
    ∃ ls ∈ choose C.card pool', Selected p C ls := by
  induction pool' generalizing C with
  | nil =>
    have empty : C=∅ := eq_empty_of_forall_notMem fun z hz => by simpa using sub z hz
    subst C
    refine ⟨[],by simp [choose],?_⟩
    constructor
    · simp
    · simp [injects]
    · simp [total]
  | cons v us ih =>
    by_cases hit : atF p v ∈ C
    · have rest : ∀ z ∈ C.erase (atF p v), ∃ w ∈ us, atF p w=z := by
        intro z hz
        obtain ⟨ne,zc⟩ := mem_erase.mp hz
        obtain ⟨w,hw,rfl⟩ := sub _ zc
        exact ⟨w,(List.mem_cons.mp hw).resolve_left (fun e => ne (by rw [e])),rfl⟩
      obtain ⟨l,hl,g⟩ := ih rest
      have card := card_erase_add_one hit
      refine ⟨v::l,?_,?_⟩
      · rw [←card,choose]
        exact List.mem_append_left _ (List.mem_map.mpr ⟨_,hl,rfl⟩)
      constructor
      · intro z
        constructor
        · intro zc
          by_cases eq : z=atF p v
          · exact ⟨v,List.mem_cons_self,eq.symm⟩
          obtain ⟨w,wm,hw⟩ := (g.mem z).mp (mem_erase.mpr ⟨eq,zc⟩)
          exact ⟨w,List.mem_cons_of_mem _ wm,hw⟩
        rintro ⟨w,hw,rfl⟩
        rcases List.mem_cons.mp hw with rfl|h
        · exact hit
        exact (mem_erase.mp ((g.mem _).mpr ⟨w,h,rfl⟩)).2
      · intro x hx y hy eq
        have disj {z} (hz : z ∈ l) : atF p z ≠ atF p v :=
          (mem_erase.mp ((g.mem _).mpr ⟨z,hz,rfl⟩)).1
        rcases List.mem_cons.mp hx with rfl|hx2 <;> rcases List.mem_cons.mp hy with rfl|hy2
        · rfl
        · exact (disj hy2 eq.symm).elim
        · exact (disj hx2 eq).elim
        exact g.inj _ hx2 _ hy2 eq
      · change atF p (v+total l) = _
        rw [at_add,g.sum]
        exact add_sum_erase C id hit
    have rest : ∀ z ∈ C, ∃ w ∈ us, atF p w=z := by
      intro z zc
      obtain ⟨w,hw,rfl⟩ := sub _ zc
      exact ⟨w,(List.mem_cons.mp hw).resolve_left (fun e => hit (by rwa [e] at zc)),rfl⟩
    obtain ⟨l,hl,g⟩ := ih rest
    refine ⟨l,?_,g⟩
    cases h : C.card with
    | zero => rw [h,choose] at hl; rw [choose]; exact hl
    | succ n => rw [h] at hl; rw [choose]; exact List.mem_append_right _ hl
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4000 in
theorem Placed.select (h : Placed p m S) (nc : C.card=6) (ha : a=m+p.a)
    (mid : a+b=2*m)
    (both : ∀ t ∈ C, t ∉ reps p → a+t ∈ S ∧ b-t ∈ S) :
    ∃ ls ∈ bank, Selected p C ls := by
  unfold bank
  rw [←nc]
  apply subset_choose
  intro t tc
  by_cases r : t ∈ reps p
  · obtain ⟨v,hv,e⟩ := List.mem_map.mp (List.mem_toFinset.mp r)
    exact ⟨v,List.mem_append_right _ hv,e⟩
  obtain ⟨u,v⟩ := both _ tc r
  obtain ⟨w,hw,ew⟩ := h.partner u v (by linarith)
  exact ⟨w-A,List.mem_append_left _ (List.mem_map.mpr ⟨w,hw,rfl⟩),by
    rw [at_sub,at_A];linarith⟩
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4000 in
theorem Selected.inC (g : Selected p C ls) (v) (hv : v ∈ ls) : atF p v ∈ C :=
  (g.mem _).mpr ⟨v,hv,rfl⟩
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4000 in
theorem Selected.light (g : Selected p C ls) (bal : b-a=L+C.sum id)
    (ha : a=m+p.a) (hb : b=m-p.a) : atF p (shift ls)=L := by
  rw [shift,delta,at_sub,at_sub,at_neg,at_A,g.sum]; linarith
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4000 in
theorem Selected.safe (g : Selected p C ls) (h : Placed p m S)
    (ha : a=m+p.a) (hb : b=m-p.a) (as' : a ∉ S) (bs : b ∉ S)
    (shifted : atF p (shift ls)=L) (ln : L ≠ 0) (no : 0 ∉ C)
    (pole : ∀ t ∈ C, t ≠ -L) : ∀ v ∈ avoid ls, atF p v ≠ 0 := by
  intro v hv z
  simp only [avoid,List.mem_cons,List.mem_append,List.mem_map] at hv
  rcases hv with hi|(((hi|⟨t,tc,rfl⟩)|⟨u,us,rfl⟩)|⟨u,us,rfl⟩)
  · rw [hi,shifted] at z;exact ln z
  · exact no (z ▸ g.inC _ hi)
  · rw [at_add,shifted] at z;exact pole _ (g.inC _ tc) (by linarith)
  · rw [at_sub,at_A] at z
    exact as' ((show m+atF p u=a by linarith) ▸ h.mem _ us)
  rw [at_add,at_A] at z
  exact bs ((show m+atF p u=b by linarith) ▸ h.mem _ us)
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4000 in
theorem Placed.contacts (h : Placed p m S) (ha : a=m+p.a) (hb : b=m-p.a) {v : F}
    (hit : atF p v ≠ b-a → a+atF p v ∈ S ∨ b-atF p v ∈ S) :
    meets p (contacts v) := by
  by_cases e : atF p v=b-a
  · exact ⟨delta-v,List.mem_cons_self,by rw [delta,at_sub,at_sub,at_neg,at_A];linarith⟩
  rcases hit e with left|right
  · obtain ⟨w,hw,e⟩ := (h.at_grid _).mp left
    exact ⟨A+v-w,List.mem_cons_of_mem _ (List.mem_map.mpr
      ⟨_,List.mem_append_left _ hw,rfl⟩),by rw [at_sub,at_add,at_A];linarith⟩
  obtain ⟨w,hw,e⟩ := (h.at_grid _).mp right
  exact ⟨A+v-(-w),List.mem_cons_of_mem _ (List.mem_map.mpr
    ⟨_,List.mem_append_right _ (List.mem_map.mpr ⟨w,hw,rfl⟩),rfl⟩),by
      rw [at_sub,at_add,at_A,at_neg];linarith⟩
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4000 in
theorem Placed.wide (h : Placed p m S) (ha : a=m+p.a) (hb : b=m-p.a)
    (shifted : atF p (shift ls)=L) (ln : L ≠ 0)
    (two : 2 ≤ ((insert a S).filter fun z => z+L ∈ insert b S).card) :
    meets p (wide ls) := by
  by_cases many : Twice S L
  · obtain ⟨u,hu,e⟩ := List.mem_map.mp (List.mem_toFinset.mp (h.occs ln many).1)
    exact ⟨shift ls-u,List.mem_append_left _ (List.mem_map.mpr ⟨u,hu,rfl⟩),by
      rw [at_sub,shifted,e,sub_self]⟩
  have hit : atF p (shift ls) ≠ b-a →
      a+atF p (shift ls) ∈ S ∨ b-atF p (shift ls) ∈ S := by
    rw [shifted]
    intro ne
    by_contra! miss
    apply many
    refine two.trans (card_le_card ?_)
    intro z hz
    obtain ⟨m1,m2⟩ := mem_filter.mp hz
    rcases mem_insert.mp m1 with rfl|zs
    · rcases mem_insert.mp m2 with eq|mem
      · exact (ne (by linarith)).elim
      exact (miss.1 mem).elim
    rcases mem_insert.mp m2 with eq|mem
    · exact (miss.2 (by rwa [←eq,add_sub_cancel_right])).elim
    exact mem_filter.mpr ⟨zs,mem⟩
  obtain ⟨w,hw,e⟩ := h.contacts ha hb hit
  exact ⟨w,List.mem_append_right _ hw,e⟩
end
end Second.Rect
namespace Second.Rect
open Finset
open scoped Classical
noncomputable section
variable {p : Frame} {S C : Finset ℝ} {m a b L K t : ℝ} {ls : List F}
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 5000 in
theorem Placed.routing (h : Placed p m S) (g : Selected p C ls)
    (shifted : atF p (shift ls)=L)
    (ns : S.card=6) (nc : C.card=6) (as' : a ∉ S) (bs : b ∉ S)
    (bal : b-a=L+C.sum id)
    (perm : ∃ w : ℝ → ℝ, (insert a S).image w=insert b S ∧
      C ⊆ (insert a S).image fun t => w t-t) :
    meets p (dd (shift ls :: ls) (dd [E,G] grid)) ∧
    meets p (dd (shift ls :: ls) (dd grid [E,G])) := by
  obtain ⟨w,hw,lab⟩ := perm
  have na : (insert a S).card = 7 := by rw [card_insert_of_notMem as',ns]
  have nb : (insert b S).card = 7 := by rw [card_insert_of_notMem bs,ns]
  have wi : Set.InjOn w ↑(insert a S) := card_image_iff.mp (by rw [hw,na,nb])
  obtain ⟨e,_,ee,rest,_⟩ := seven_match na nb nc (L:=L)
    (by rw [sum_insert as',sum_insert bs,id_eq,id_eq];linarith) hw lab
  have use {i} (hi : i ∈ S) : ∃ v ∈ shift ls :: ls, atF p v=w i-i := by
    by_cases eq : i=e
    · exact ⟨_,List.mem_cons_self,by rw [eq,ee,shifted]⟩
    obtain ⟨v,hv,eq'⟩ := (g.mem _).mp
      (rest i (mem_erase.mpr ⟨eq,mem_insert_of_mem hi⟩))
    exact ⟨v,List.mem_cons_of_mem _ hv,eq'⟩
  have memE : site p m E ∈ S := h.mem _ (by decide)
  have memG : site p m G ∈ S := h.mem _ (by decide)
  have src (z) (hz : z ∈ S) : ∃ i ∈ insert a S, w i=z :=
    mem_image.mp (by rw [hw];exact mem_insert_of_mem hz)
  have enter : ∃ v ∈ [E,G], ∃ i ∈ S, w i=site p m v := by
    obtain ⟨u,hu,eu⟩ := src _ memE
    obtain ⟨v,hv,ev⟩ := src _ memG
    rcases mem_insert.mp hu with rfl|us
    · refine ⟨G,by decide,v,(mem_insert.mp hv).resolve_left ?_,ev⟩
      intro eq
      exact h.separate (eu.symm.trans ((congrArg w eq.symm).trans ev))
    exact ⟨E,by decide,u,us,eu⟩
  have dest (z) (hz : z ∈ S) : w z=b ∨ w z ∈ S :=
    mem_insert.mp (show w z ∈ insert b S by
      rw [←hw]; exact mem_image_of_mem _ (mem_insert_of_mem hz))
  have leave : ∃ v ∈ [E,G], site p m v ∈ S ∧ w (site p m v) ∈ S := by
    rcases dest _ memE with eu|eu
    · exact ⟨G,by decide,memG,(dest _ memG).resolve_left fun ev =>
        h.separate (wi (mem_insert_of_mem memE) (mem_insert_of_mem memG) (eu.trans ev.symm))⟩
    exact ⟨E,by decide,memE,eu⟩
  constructor
  · obtain ⟨v,hv,i,hi,e⟩ := enter
    obtain ⟨u,hu,f⟩ := (h.at_grid i).mp hi
    obtain ⟨q,hq,z⟩ := use hi
    exact ⟨q-(v-u),mem_dd hq (mem_dd hv hu),by
      unfold site at e
      rw [at_sub,at_sub,z];linarith⟩
  obtain ⟨u,hu,hi,e⟩ := leave
  obtain ⟨v,hv,f⟩ := (h.at_grid _).mp e
  obtain ⟨q,hq,z⟩ := use hi
  exact ⟨q-(v-u),mem_dd hq (mem_dd hv hu),by
    rw [at_sub,at_sub,z];unfold site at *;linarith⟩
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 5000 in
theorem Placed.requirements (h : Placed p m S) (g : Selected p C ls)
    (ha : a=m+p.a) (hb : b=m-p.a) (as' : a ∉ S) (bs : b ∉ S)
    (ns : S.card=6) (nc : C.card=6) (ln : L ≠ 0) (no : 0 ∉ C)
    (bal : b-a=L+C.sum id) (inside : ∀ t ∈ C, ∃ u ∈ S, u+t ∈ S)
    (two : 2 ≤ ((insert a S).filter fun z => z+L ∈ insert b S).card)
    (perm : ∃ w : ℝ → ℝ, (insert a S).image w=insert b S ∧
      C ⊆ (insert a S).image fun t => w t-t)
    (target : ∀ x ∈ C, x ≠ -L ∧ 3 ≤ ((insert a S).filter fun t => t+x ∈ insert b S).card ∧
      ∃ t ∈ insert a S, t+(x+L) ∈ insert b S) :
    ∀ d ∈ clauses ls, meets p d := by
  have shifted := g.light bal ha hb
  have io := h.routing g shifted ns nc as' bs bal perm
  intro d hd
  simp only [clauses,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,
    List.mem_map,List.mem_filter] at hd
  rcases hd with (((rfl|rfl|rfl)|⟨r,⟨hr,_⟩,rfl⟩)|⟨t,ht,rfl⟩)|⟨t,ht,rfl⟩
  · exact h.wide ha hb shifted ln two
  · exact io.1
  · exact io.2
  · have rc := g.inC _ hr
    have nz : atF p r ≠ 0 := fun e => no (e ▸ rc)
    exact h.contacts ha hb (Pairs.contacts (target _ rc).2.1 (h.few nz)).1
  · obtain ⟨s,ss,st⟩ := inside _ (g.inC _ ht)
    obtain ⟨u,hu,eu⟩ := (h.at_grid _).mp ss
    obtain ⟨v,hv,ev⟩ := (h.at_grid _).mp st
    exact ⟨t-(v-u),List.mem_map.mpr ⟨_,mem_dd hv hu,rfl⟩,by
      rw [at_sub,at_sub];linarith⟩
  obtain ⟨s,ss,st⟩ := (target _ (g.inC _ ht)).2.2
  have ux : ∃ u ∈ grid ++ [A], m+atF p u=s := by
    rcases mem_insert.mp ss with eq|sm
    · exact ⟨A,by decide,by rw [at_A,eq,ha]⟩
    obtain ⟨v,hv,e⟩ := (h.at_grid s).mp sm
    exact ⟨v,List.mem_append_left _ hv,e⟩
  have vx : ∃ v ∈ grid ++ [-A], m+atF p v=s+(atF p t+L) := by
    rcases mem_insert.mp st with eq|sm
    · exact ⟨-A,by decide,by rw [at_neg,at_A,eq,hb];ring⟩
    obtain ⟨v,hv,e⟩ := (h.at_grid _).mp sm
    exact ⟨v,List.mem_append_left _ hv,e⟩
  obtain ⟨u,hu,eu⟩ := ux
  obtain ⟨v,hv,ev⟩ := vx
  exact ⟨t+shift ls-(v-u),List.mem_map.mpr ⟨_,mem_dd hv hu,rfl⟩,by
    rw [at_sub,at_sub,at_add,shifted];linarith⟩
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 5000 in
theorem no_rectangle (ns : S.card=6) (nc : C.card=6) (ln : L ≠ 0) (kn : K ≠ 0)
    (no : 0 ∉ C) (as' : a ∉ S) (bs : b ∉ S)
    (bal : b-a=L+C.sum id) (inside : ∀ t ∈ C, ∃ u ∈ S, u+t ∈ S)
    (f : ℝ → ℝ) (im : S.image f=C) (coh : ∀ s ∈ S, s*(f s+L)=K*f s)
    (two : 2 ≤ ((insert a S).filter fun z => z+L ∈ insert b S).card)
    (perm : ∃ w : ℝ → ℝ, (insert a S).image w=insert b S ∧
      C ⊆ (insert a S).image fun t => w t-t)
    (target : ∀ x ∈ C, x ≠ -L ∧ 3 ≤ ((insert a S).filter fun t => t+x ∈ insert b S).card ∧
      ∃ t ∈ insert a S, t+(x+L) ∈ insert b S) :
    ¬ Rectangle S := by
  intro rec'
  obtain ⟨p,m,h,ha⟩ := rec' a
  obtain ⟨mid,both⟩ := h.from_pair nc no ln bal (fun t ht => (target t ht).2.1)
  have hb : b=m-p.a := by linarith
  obtain ⟨ls,hit,g⟩ := h.select nc ha mid both
  have shifted := g.light bal ha hb
  refine impossible (m:=m) (K:=K) (p:=p)
    ⟨kn,g.safe h ha hb as' bs shifted ln no (fun t ht => (target _ ht).1),h.dist,g.inj,
    h.requirements g ha hb as' bs ns nc ln no bal inside two perm target,?_⟩ hit
  intro v hv
  have cm := g.inC v hv
  rw [←im] at cm
  obtain ⟨s,sm,eq⟩ := mem_image.mp cm
  obtain ⟨w,hw,ew⟩ := (h.at_grid _).mp sm
  exact ⟨w,hw,by rw [shifted,←eq,ew];exact coh _ sm⟩
end
end Second.Rect
namespace Second.Charts
open Second.Rect Finset
open scoped Classical
noncomputable section
def Realised (S : Finset ℝ) (q : List F) : Prop :=
  ∃ p : Frame, ∃ m : ℝ, (∀ z, z ∈ S ↔ ∃ u ∈ q, m+atF p u=z) ∧ injects p (dd q q)
end
end Second.Charts
namespace Second.Sparse
open Finset
open scoped Classical
noncomputable section
variable {S C : Finset ℝ} {m t v K L : ℝ} {f : ℝ → ℝ}
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
def pos (m t : ℝ) (i : ℤ) : ℝ := m+i*t
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem sep (nz : t ≠ 0) {i j : ℤ} (h : pos m t i = pos m t j) : i=j := by
  exact_mod_cast (mul_right_cancel₀ nz (add_left_cancel h) : (i : ℝ)=j)
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem determine {q : Mark} {a b c : ℤ} (nz : t ≠ 0)
    (x : pos m t q.x * (a*t+L) = K*(a*t))
    (y : pos m t q.y * (b*t+L) = K*(b*t))
    (z : pos m t q.z * (c*t+L) = K*(c*t)) :
    t*num q a b c + L*den q a b c = 0 := by
  apply mul_left_cancel₀ nz
  unfold pos at x y z
  unfold den num
  push_cast
  linear_combination ((c:ℝ)-a)*(x-y) - ((b:ℝ)-a)*(x-z)
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem project {q : Mark} {a b d n k : ℤ} {s : ℝ}
    (x : pos m t q.x * ((a:ℝ)*d-n) = K*((a:ℝ)*d))
    (y : pos m t q.y * ((b:ℝ)*d-n) = K*((b:ℝ)*d))
    (u : s*((k:ℝ)-n) = K*k) :
    (s-pos m t q.x)*d*lo n a b k = t*hi q d n a b k := by
  unfold pos at *
  unfold lo hi
  push_cast
  linear_combination
    (((b:ℝ)-a)*d)*(u-x) - ((k:ℝ)-a*d)*(y-x)
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem three {r : ℤ} (hr : r ∈ ([-3,3] : List ℤ)) (nz : t ≠ 0)
    (pts : ∀ i ∈ positions r, pos m t i ∈ S)
    (inj : Set.InjOn f ↑S) (v : ℝ) :
    ∃ q ∈ choices r, f (pos m t q.x) ≠ v ∧ f (pos m t q.y) ≠ v ∧
      f (pos m t q.z) ≠ v := by
  have uniq (i j : ℤ) (hi : i ∈ positions r) (hj : j ∈ positions r)
      (ne : i ≠ j) (eq : f (pos m t i)=v) (eq' : f (pos m t j)=v) : False :=
    ne (sep nz (inj (pts _ hi) (pts _ hj) (eq.trans eq'.symm)))
  have n : r ≠ -2 ∧ r ≠ 0 ∧ r ≠ 2 :=
    (show ∀ r ∈ ([-3,3] : List ℤ), r ≠ -2 ∧ r ≠ 0 ∧ r ≠ 2 by decide) _ hr
  have h1 : -2 ∈ positions r := by simp [positions]
  have h2 : 0 ∈ positions r := by simp [positions]
  have h3 : 2 ∈ positions r := by simp [positions]
  have h4 : r ∈ positions r := by simp [positions]
  by_cases a : f (pos m t (-2))=v
  · exact ⟨⟨0,2,r,-2⟩,by simp [choices],uniq (-2) 0 h1 h2 (by decide) a,
      uniq (-2) 2 h1 h3 (by decide) a,uniq _ _ h1 h4 n.1.symm a⟩
  by_cases b : f (pos m t 0)=v
  · exact ⟨⟨-2,2,r,0⟩,by simp [choices],a,
      uniq 0 2 h2 h3 (by decide) b,uniq _ _ h2 h4 n.2.1.symm b⟩
  by_cases c : f (pos m t 2)=v
  · exact ⟨⟨-2,0,r,2⟩,by simp [choices],a,b,uniq _ _ h3 h4 n.2.2.symm c⟩
  exact ⟨⟨-2,0,2,r⟩,by simp [choices],a,b,c⟩
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem impossible {r : ℤ} (hr : r ∈ ([-3,3] : List ℤ)) (nz : t ≠ 0)
    (pts : ∀ i ∈ positions r, pos m t i ∈ S)
    (inj : Set.InjOn f ↑S)
    (coh : ∀ s ∈ S, s*(f s+L)=K*f s)
    (labels : ∀ s ∈ S, f s=v ∨ ∃ a ∈ fixed, f s=a*t)
    (inside : ∃ s ∈ S, s+v ∈ S) (eq : L = -t-v) : False := by
  obtain ⟨q,hq,ia,ib,ic⟩ := three hr nz pts inj v
  obtain ⟨x,y,z,w,xy,xz,yz⟩ := good _ hr _ hq
  have px := pts _ x
  have py := pts _ y
  have pz := pts _ z
  obtain ⟨a,ha,fa⟩ := (labels _ px).resolve_left ia
  obtain ⟨b,hb,fb⟩ := (labels _ py).resolve_left ib
  obtain ⟨c,hc,fc⟩ := (labels _ pz).resolve_left ic
  have ab : a ≠ b := fun e => xy (sep nz (inj px py (by rw [fa,fb,e])))
  have ac : a ≠ c := fun e => xz (sep nz (inj px pz (by rw [fa,fc,e])))
  have bc : b ≠ c := fun e => yz (sep nz (inj py pz (by rw [fb,fc,e])))
  let d := den q a b c
  let n := num q a b c
  have det : t*n+L*d=0 :=
    determine nz (by rw [← fa]; exact coh _ px)
      (by rw [← fb]; exact coh _ py) (by rw [← fc]; exact coh _ pz)
  have dn : d ≠ 0 := by
    intro h
    have nh : n = 0 := by
      rw [h,Int.cast_zero,mul_zero,add_zero] at det
      exact_mod_cast (mul_eq_zero.mp det).resolve_left nz
    have u : (q.x-q.y)*(c-a)*(b-c) = n-d*c := by unfold n d num den; ring
    rw [h,nh,zero_mul,sub_zero] at u
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr xy) (sub_ne_zero.mpr ac.symm))
      (sub_ne_zero.mpr bc) u
  have scaleEq (s : ℝ) (hs : s ∈ S) (k : ℝ) (hk : f s * d = k*t) :
      s*(k-n) = K*k := by
    apply mul_right_cancel₀ nz
    linear_combination (d:ℝ)*(coh s hs) + (K-s)*hk - s*det
  have X := scaleEq _ px ((a:ℝ)*d) (by rw [fa]; ring)
  have Y := scaleEq _ py ((b:ℝ)*d) (by rw [fb]; ring)
  have cover (s : ℝ) (hs : s ∈ S) :
      ∃ k ∈ possible d n, (s-pos m t q.x)*d*lo n a b k = t*hi q d n a b k := by
    have pick : ∃ k ∈ possible d n, f s*d=(k:ℝ)*t := by
      rcases labels s hs with sv|⟨j,hj,fj⟩
      · refine ⟨n-d,List.mem_cons_self,?_⟩
        rw [sv]
        push_cast
        linear_combination -det + (d:ℝ)*eq
      exact ⟨j*d,List.mem_cons_of_mem _ (List.mem_map.mpr ⟨j,hj,rfl⟩),
        by rw [fj];push_cast;ring⟩
    obtain ⟨k,hk,kv⟩ := pick
    exact ⟨k,hk,project X Y (scaleEq s hs k kv)⟩
  apply clear _ hr _ hq _ ha _ hb _ hc ab ac bc dn
  · obtain ⟨k,hk,pk⟩ := cover _ (pts _ w)
    refine List.any_eq_true.mpr ⟨k,hk,decide_eq_true ?_⟩
    have h : ((q.w:ℝ)-q.x)*d*lo n a b k = hi q d n a b k := by
      apply mul_left_cancel₀ nz
      unfold pos at pk
      linear_combination pk
    exact_mod_cast h
  obtain ⟨s,hs,hv⟩ := inside
  obtain ⟨k,hk,pk⟩ := cover _ hv
  obtain ⟨l,hl,pl⟩ := cover _ hs
  refine List.any_eq_true.mpr ⟨k,hk,List.any_eq_true.mpr ⟨l,hl,decide_eq_true ?_⟩⟩
  have h : (hi q d n a b k:ℝ) * lo n a b l - (hi q d n a b l:ℝ) * lo n a b k =
      ((n:ℝ)-d)*lo n a b k * lo n a b l := by
    apply mul_left_cancel₀ nz
    linear_combination
      -(lo n a b l:ℝ)*pk + (lo n a b k:ℝ)*pl
      - ((lo n a b k:ℝ)*lo n a b l)*det + ((d:ℝ)*lo n a b k*lo n a b l)*eq
  exact_mod_cast h
end
end Second.Sparse
namespace Second.Sparse
open Finset
open scoped Classical
noncomputable section
variable {S C R : Finset ℝ} {a b t m L u : ℝ}
structure Thin (S R : Finset ℝ) : Prop where
  few : R.card ≤ 4
  sym : ∀ x ∈ R, -x ∈ R
  tracks : ∀ x : ℝ, x ≠ 0 → Twice S x → x ∈ R
  flat : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, ∀ w ∈ S, x+y=z+w →
    x=z ∨ x=w ∨ x=y ∨ z=w
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem Thin.bound (g : Thin S R) (nz : t ≠ 0) : Pairs.occ S t < 3 := by
  let I := S.filter fun s => s+t ∈ S
  by_cases h : 1 < I.card
  · have pair {x y} (hx : x ∈ I) (hy : y ∈ I) (ne : x ≠ y) : x=y+t ∨ y=x+t := by
      obtain ⟨xs,xt⟩ := mem_filter.mp hx
      obtain ⟨ys,yt⟩ := mem_filter.mp hy
      exact ((g.flat _ xs _ yt _ ys _ xt (by ring)).resolve_left ne).resolve_left
        (fun e => nz (by linarith))
    obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp h
    have sub : I ⊆ ({x,y} : Finset ℝ) := by
      intro z hz
      simp only [mem_insert,mem_singleton]
      by_contra bad
      have xz := pair hz hx (fun e => bad (.inl e))
      have yz := pair hz hy (fun e => bad (.inr e))
      rcases pair hx hy ne with p|p <;> rcases xz with q|q <;> rcases yz with j|j <;>
        exact nz (by linarith)
    have n := card_le_card sub
    rw [card_pair ne] at n
    exact (show I.card<3 by omega)
  exact (show I.card<3 by omega)
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem zero_sum (sym : ∀ x ∈ R, -x ∈ R) : R.sum id=0 := by
  have inj : Set.InjOn (fun x : ℝ => -x) ↑(R) := fun _ _ _ _ e => neg_injective e
  have eq : (R).image (fun x => -x)=R :=
    eq_of_subset_of_card_le (image_subset_iff.mpr sym)
      (by rw [card_image_iff.mpr inj])
  have sm : (R).sum id = -(R).sum id := by
    conv => lhs; rw [← eq,sum_image inj]
    exact Finset.sum_neg_distrib (fun x : ℝ => x)
  linarith
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem two_single (ub : R.card ≤ 4) (rs : R.sum id=0) (nc : C.card=6) (ln : L ≠ 0)
    (bal : b-a=L+C.sum id) :
    ∃ x ∈ C, ∃ y ∈ C, x ∉ R ∧ y ∉ R ∧ x ≠ y ∧ x+y ≠ b-a := by
  let T := C \ R
  have n : 1 < T.card := by
    have least : C ⊆ T ∪ R := by
      intro x hx
      by_cases e : x ∈ R
      · exact mem_union_right _ e
      exact mem_union_left _ (mem_sdiff.mpr ⟨hx,e⟩)
    have := (card_le_card least).trans (card_union_le ..)
    omega
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp n
  have xh := mem_sdiff.mp hx
  have yh := mem_sdiff.mp hy
  by_contra bad
  have every {z} (hz : z ∈ T) (nz : x≠z) : x+z=b-a := by
    have zh := mem_sdiff.mp hz
    exact Classical.byContradiction fun e => bad ⟨x,xh.1,z,zh.1,xh.2,zh.2,nz,e⟩
  have pair := every hy ne
  have sub : C ⊆ insert x (insert y (R)) := by
    intro z hz
    by_cases hit : z ∈ R
    · exact mem_insert_of_mem (mem_insert_of_mem hit)
    by_cases xx : x=z
    · rw [←xx];exact mem_insert_self ..
    have zy := add_left_cancel ((every (mem_sdiff.mpr ⟨hz,hit⟩) xx).trans pair.symm)
    rw [zy];exact mem_insert_of_mem (mem_insert_self ..)
  have off : x ∉ insert y (R) := by simp [ne,xh.2]
  have seteq := eq_of_subset_of_card_le sub (by
    rw [card_insert_of_notMem off,card_insert_of_notMem yh.2]
    omega)
  rw [seteq,sum_insert off,sum_insert yh.2,rs,id_eq,id_eq] at bal
  exact ln (by linarith)
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
def Rich (S C : Finset ℝ) (m t : ℝ) : Prop :=
  ∀ r ∈ C, 3 ≤ ((insert (m-t) S).filter fun z => z+r ∈ insert (m+t) S).card
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem Thin.progression (g : Thin S R) (nc : C.card=6) (no : 0 ∉ C) (ln : L ≠ 0)
    (bal : (m+t)-(m-t)=L+C.sum id) (rich : Rich S C m t) :
    ∃ u : ℝ, u ≠ 0 ∧ u ∈ R ∧ m ∈ S ∧ m+u ∈ S ∧ m-u ∈ S ∧
      t ∈ C ∧ t ∉ R ∧ t+u ∈ C ∧ t+u ∉ R ∧
      ∀ z ∈ C, z ∉ R → z=t ∨ z=t+u ∨ z=t-u := by
  have both (z) (hz : z ∈ C) (nz : z ∉ R) : m-t+z ∈ S ∧ m+t-z ∈ S := by
    have off : z ≠ 0 := fun e => no (e ▸ hz)
    have few : Pairs.occ S z < 2 := lt_of_not_ge fun h => nz (g.tracks z off h)
    exact ((Pairs.contacts (rich _ hz) (g.bound off)).2 few).2
  obtain ⟨x,hx,y,hy,xn,yn,ne,ns⟩ := two_single g.few (zero_sum g.sym) nc ln bal
  obtain ⟨xi,xj⟩ := both _ hx xn
  obtain ⟨yi,yj⟩ := both _ hy yn
  have p : x=t ∨ y=t := by
    rcases g.flat _ xi _ xj _ yi _ yj (by ring) with e|e|e|e
    · exact (ne (by linarith)).elim
    · exact (ns (by linarith)).elim
    · exact .inl (by linarith)
    · exact .inr (by linarith)
  have pick : t ∈ C ∧ t ∉ R ∧ ∃ z ∈ C, z ∉ R ∧ z ≠ t := by
    rcases p with rfl|rfl
    · exact ⟨hx,xn,y,hy,yn,ne.symm⟩
    exact ⟨hy,yn,x,hx,xn,ne⟩
  obtain ⟨tc,tn,z,hz,zn,zt⟩ := pick
  let u := z-t
  have uh : u ≠ 0 := sub_ne_zero.mpr zt
  have idz : z=t+u := by unfold u; ring
  have ml : m ∈ S := by simpa using (both _ tc tn).1
  have pl : m+u ∈ S := by rw [show m+u=m-t+z by rw [idz];ring];exact (both _ hz zn).1
  have mi : m-u ∈ S := by rw [show m-u=m+t-z by rw [idz];ring];exact (both _ hz zn).2
  have ur : u ∈ R := by
    apply g.tracks u uh
    apply one_lt_card.mpr
    exact ⟨m,mem_filter.mpr ⟨ml,pl⟩,m-u,mem_filter.mpr ⟨mi,by simpa⟩,
      fun e => uh (by linarith)⟩
  refine ⟨u,uh,ur,ml,pl,mi,tc,tn,idz ▸ hz,idz ▸ zn,?_⟩
  intro w hw wn
  obtain ⟨wi,wj⟩ := both _ hw wn
  rcases g.flat _ wi _ wj _ pl _ mi (by ring) with e|e|e|e
  · exact .inr (.inl (by linarith))
  · exact .inr (.inr (by linarith))
  · exact .inl (by linarith)
  exact (uh (by linarith)).elim
end
end Second.Sparse
namespace Second.Sparse
open Finset
open scoped Classical
noncomputable section
variable {S C R : Finset ℝ} {a b t m L u K : ℝ} {f : ℝ → ℝ}
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 5000 in
theorem Thin.labels (g : Thin S R) (nc : C.card=6)
    (bal : (m+t)-(m-t)=L+C.sum id) (pole : ∀ x ∈ C, x ≠ -L)
    (nz : u ≠ 0) (ur : u ∈ R) (tc : t ∈ C) (tn : t ∉ R)
    (pc : t+u ∈ C) (pn : t+u ∉ R)
    (strip : ∀ z ∈ C, z ∉ R → z=t ∨ z=t+u ∨ z=t-u) :
    u ∈ C ∧ -u ∈ C ∧ ∃ v ∈ C, L = -t-v ∧ C = {t,t+u,t-u,u,-u,v} := by
  have cr := g.few
  have rs := zero_sum g.sym
  have required : ¬ (C ⊆ insert t (insert (t+u) R)) := by
    intro sub
    have nt : t ∉ insert (t+u) R := by simp [tn,nz]
    have eq := eq_of_subset_of_card_le sub (by
      rw [card_insert_of_notMem nt,card_insert_of_notMem pn];omega)
    rw [eq,sum_insert nt,sum_insert pn,rs,id_eq,id_eq] at bal
    have uc : u ∈ C := by rw [eq];exact mem_insert_of_mem (mem_insert_of_mem ur)
    exact pole _ uc (by linarith)
  have h : t-u ∈ C ∧ t-u ∉ R := by
    by_contra bad
    apply required
    intro z hz
    simp only [mem_insert]
    by_cases zr : z ∈ R
    · exact .inr (.inr zr)
    rcases strip z hz zr with e|e|e
    · exact .inl e
    · exact .inr (.inl e)
    exact (bad ⟨e ▸ hz,e ▸ zr⟩).elim
  let D := C ∩ R
  have rest : D ⊆ R := inter_subset_right
  have eq : C = insert t (insert (t+u) (insert (t-u) D)) := by
    ext z
    simp only [mem_insert]
    constructor
    · intro hz
      by_cases zr : z ∈ R
      · exact .inr (.inr (.inr (mem_inter.mpr ⟨hz,zr⟩)))
      rcases strip z hz zr with e|e|e
      · exact .inl e
      · exact .inr (.inl e)
      exact .inr (.inr (.inl e))
    rintro (rfl|rfl|rfl|hz)
    · exact tc
    · exact pc
    · exact h.1
    exact (mem_inter.mp hz).1
  have off : t-u ∉ D := fun e => h.2 (rest e)
  have op : t+u ∉ insert (t-u) D := by
    intro e
    rcases mem_insert.mp e with e|e
    · exact nz (by linarith)
    exact pn (rest e)
  have ot : t ∉ insert (t+u) (insert (t-u) D) := by
    simp only [mem_insert,not_or]
    exact ⟨fun e => nz (by linarith),fun e => nz (by linarith),fun e => tn (rest e)⟩
  have dn : D.card=3 := by
    rw [eq,card_insert_of_notMem ot,card_insert_of_notMem op,card_insert_of_notMem off] at nc
    omega
  rw [eq,sum_insert ot,sum_insert op,sum_insert off,id_eq,id_eq,id_eq] at bal
  have force (r : ℝ) (hr : r ∈ R) (pc' : t-r ∈ C) : r ∈ D := by
    by_contra out
    have er : insert r D = R := eq_of_subset_of_card_le (insert_subset hr rest)
      (by rw [card_insert_of_notMem out];omega)
    rw [← er,sum_insert out,id_eq] at rs
    exact pole _ pc' (by linarith)
  have ud := force _ ur h.1
  have nd := force _ (g.sym _ ur) (by simpa using pc)
  let J := (D.erase u).erase (-u)
  have un : -u ≠ u := fun e => nz (by linarith)
  have nm : -u ∈ D.erase u := mem_erase.mpr ⟨un,nd⟩
  have j : J.card=1 := by
    unfold J
    rw [card_erase_of_mem nm,card_erase_of_mem ud,dn]
  obtain ⟨v,hv⟩ := card_eq_one.mp j
  have vm : v ∈ J := by rw [hv]; exact mem_singleton_self _
  have vv : v ∈ D := (mem_erase.mp (mem_erase.mp vm).2).2
  refine ⟨(mem_inter.mp ud).1,(mem_inter.mp nd).1,v,(mem_inter.mp vv).1,?_,?_⟩
  · have ds := add_sum_erase D id ud
    have es := add_sum_erase (D.erase u) id nm
    change id (-u)+J.sum id=_ at es
    rw [hv,sum_singleton,id_eq,id_eq] at es
    rw [id_eq] at ds
    linarith
  rw [eq,← hv,show insert (-u) J=D.erase u from insert_erase nm,insert_erase ud]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 5000 in
theorem Thin.touch (g : Thin S R) (rich : Rich S C m t)
    (nz : u ≠ 0) (nt : t ≠ 0) (tn : t ∉ R)
    (pl : m+u ∈ S) (mi : m-u ∈ S) (uc : u ∈ C) (nc : -u ∈ C) :
    (u=2*t ∨ -u=2*t) ∧ (m+3*t ∈ S ∨ m-3*t ∈ S) := by
  have up := (Pairs.contacts (rich _ uc) (g.bound nz)).1
  have dn := (Pairs.contacts (rich _ nc) (g.bound (neg_ne_zero.mpr nz))).1
  have uniq {x y : ℝ} (hx : x ∈ S) (hy : y ∈ S) (xp : x+t ∈ S) (yp : y+t ∈ S) : x=y := by
    by_contra ne
    exact tn (g.tracks t nt (one_lt_card.mpr
      ⟨x,mem_filter.mpr ⟨hx,xp⟩,y,mem_filter.mpr ⟨hy,yp⟩,ne⟩))
  by_cases e : u=2*t
  · refine ⟨.inl e,?_⟩
    rcases dn (fun h => nt (by linarith)) with h|h
    · exact .inr (by rw [show m-3*t=m-t+ -u by linarith];exact h)
    exact .inl (by rw [show m+3*t=m+t- -u by linarith];exact h)
  by_cases j : -u=2*t
  · refine ⟨.inr j,?_⟩
    rcases up (fun h => nt (by linarith)) with h|h
    · exact .inr (by rw [show m-3*t=m-t+u by linarith];exact h)
    exact .inl (by rw [show m+3*t=m+t-u by linarith];exact h)
  have uu : ∃ x ∈ S, x+t ∈ S ∧ (x=m-t+u ∨ x=m-u) := by
    rcases up (fun h => e (by linarith)) with h|h
    · exact ⟨_,h,by rw [show m-t+u+t=m+u by ring];exact pl,.inl rfl⟩
    exact ⟨_,mi,by rw [show m-u+t=m+t-u by ring];exact h,.inr rfl⟩
  have dd : ∃ x ∈ S, x+t ∈ S ∧ (x=m-t-u ∨ x=m+u) := by
    rcases dn (fun h => j (by linarith)) with h|h
    · exact ⟨_,h,by rw [show m-t+ -u+t=m-u by ring];exact mi,.inl (by ring)⟩
    exact ⟨_,pl,by rw [show m+u+t=m+t- -u by ring];exact h,.inr rfl⟩
  obtain ⟨x,hx,xt,xs⟩ := uu
  obtain ⟨y,hy,yt,ys⟩ := dd
  have U := uniq hx hy xt yt
  rcases xs with xh|xh <;> rcases ys with yh|yh <;> exfalso
  · exact nz (by linarith)
  · exact nt (by linarith)
  · exact nt (by linarith)
  exact nz (by linarith)
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 5000 in
theorem Thin.eliminate (g : Thin S R) (nc : C.card=6) (no : 0 ∉ C) (ln : L ≠ 0)
    (bal : (m+t)-(m-t)=L+C.sum id) (rich : Rich S C m t)
    (pole : ∀ x ∈ C, x ≠ -L) (inside : ∀ x ∈ C, ∃ s ∈ S, s+x ∈ S)
    (im : S.image f=C) (inj : Set.InjOn f ↑S)
    (coh : ∀ s ∈ S, s*(f s+L)=K*f s) : False := by
  obtain ⟨u,nz,ur,ml,pl,mi,tc,tn,pc,pn,strip⟩ := g.progression nc no ln bal rich
  obtain ⟨uc,neg,v,hv,eq,cs⟩ := g.labels nc bal pole nz ur tc tn pc pn strip
  have nt : t ≠ 0 := fun e => no (e ▸ tc)
  obtain ⟨du,extra⟩ := g.touch rich nz nt tn pl mi uc neg
  have both : m+2*t ∈ S ∧ m-2*t ∈ S := by
    rcases du with h|h
    · rw [← h]
      exact ⟨pl,mi⟩
    exact ⟨by rw [show m+2*t=m-u by linarith];exact mi,
      by rw [show m-2*t=m+u by linarith];exact pl⟩
  have last : ∃ r ∈ ([-3,3] : List ℤ), pos m t r ∈ S := by
    rcases extra with h|h
    · exact ⟨3,by decide,by simpa [pos] using h⟩
    exact ⟨-3,by decide,by simpa [pos,sub_eq_add_neg] using h⟩
  obtain ⟨r,hr,atR⟩ := last
  have pts : ∀ i ∈ positions r, pos m t i ∈ S := by
    intro i hi
    simp only [positions,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl
    · simpa [pos,sub_eq_add_neg] using both.2
    · simpa [pos] using ml
    · simpa [pos] using both.1
    exact atR
  apply impossible hr nt pts inj coh _ (inside _ hv) eq
  intro s hs
  have fc : f s ∈ C := im ▸ mem_image_of_mem f hs
  rw [cs] at fc
  simp only [mem_insert,mem_singleton] at fc
  simp only [fixed,List.mem_cons,List.not_mem_nil,or_false,exists_eq_or_imp,exists_eq_left]
  push_cast
  rcases du with d|d <;> rcases fc with e|e|e|e|e|e <;>
    first | left;linarith | right;left;linarith | right;right;left;linarith |
      right;right;right;left;linarith | right;right;right;right;left;linarith |
      right;right;right;right;right;linarith
end
end Second.Sparse
namespace Second.Sparse
open Second.Charts Second.Rect Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 5000 in
set_option synthInstance.maxSize 8192 in
def cuts : List (List F × F) :=
  [(triple[1]?.getD [],scale 2 X),(triple[5]?.getD [],Y),
   (triple[7]?.getD [],X-Y),(triple[10]?.getD [],Y-E)]
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 5000 in
set_option synthInstance.maxSize 8192 in
def trim : List (List F) :=
  [0,2,3,4,6,8,9,11,12,13].map fun i => triple[i]?.getD []
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 5000 in
set_option synthInstance.maxSize 8192 in
theorem partition : ∀ q ∈ triple, q ∈ trim ∨ ∃ v ∈ cuts, v.1=q := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 5000 in
set_option synthInstance.maxSize 8192 in
theorem grid_check : ∀ v ∈ cuts, ∀ i ∈ v.1, ∀ j ∈ v.1, ∀ k ∈ v.1, ∀ l ∈ v.1,
    i-j=k-l → i=j ∨ i=k ∨ ((i=l ∨ j=k) ∧ i-j ∈ [X,-X,v.2,-v.2]) := by decide +kernel
variable {S C : Finset ℝ} {a b L K : ℝ} {f : ℝ → ℝ}
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 5000 in
set_option synthInstance.maxSize 8192 in
theorem thin_of_cut {v : List F × F} (hv : v ∈ cuts) (r : Realised S v.1) :
    ∃ R, Thin S R := by
  obtain ⟨p,m,rows,inj⟩ := r
  let R := [X,-X,v.2,-v.2]
  have shape (x) (hx : x ∈ S) (y) (hy : y ∈ S) (z) (hz : z ∈ S) (w) (hw : w ∈ S)
      (eq : x-y=z-w) : x=y ∨ x=z ∨ ((x=w ∨ y=z) ∧ x-y ∈ (R.map (atF p)).toFinset) := by
    obtain ⟨i,hi,ei⟩ := (rows _).mp hx
    obtain ⟨j,hj,ej⟩ := (rows _).mp hy
    obtain ⟨k,hk,ek⟩ := (rows _).mp hz
    obtain ⟨l,hl,el⟩ := (rows _).mp hw
    have match' := inj _ (mem_dd hi hj) _ (mem_dd hk hl)
      (by rw [at_sub,at_sub];linarith)
    rcases grid_check _ hv _ hi _ hj _ hk _ hl match' with e|e|⟨either,rep⟩
    · exact .inl (by rw [e] at ei;linarith)
    · exact .inr (.inl (by rw [e] at ei;linarith))
    refine .inr (.inr ⟨?_,List.mem_toFinset.mpr
      (List.mem_map.mpr ⟨i-j,rep,by rw [at_sub];linarith⟩)⟩)
    rcases either with e|e
    · exact .inl (by rw [e] at ei;linarith)
    exact .inr (by rw [e] at ej;linarith)
  refine ⟨(R.map (atF p)).toFinset,(List.toFinset_card_le _).trans (by simp [R]),?_,?_,?_⟩
  · intro x hx
    simp [R] at hx ⊢
    rcases hx with rfl|rfl|rfl|rfl <;> simp
  · intro t nz tw
    obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp tw
    obtain ⟨xi,xj⟩ := mem_filter.mp hx
    obtain ⟨yi,yj⟩ := mem_filter.mp hy
    have yes := ((shape _ xj _ xi _ yj _ yi (by ring)).resolve_left
      (fun e => nz (by linarith))).resolve_left (fun e => ne (by linarith))
    simpa using yes.2
  intro x hx y hy z hz w hw eq
  rcases shape _ hx _ hz _ hw _ hy (by linarith) with e|e|⟨e|e,_⟩
  · exact .inl e
  · exact .inr (.inl e)
  · exact .inr (.inr (.inl e))
  exact .inr (.inr (.inr e))
end
end Second.Sparse
namespace Second.Quad
open Second.Rect Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
def row (D A' : ℝ) : Frame := ⟨D,0,0,0,A'⟩
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
def root (p : Q) (D A' : ℝ) := (p.c:ℝ)*D*D + (p.b:ℝ)*D*A'+(p.a:ℝ)*A'*A'=0
variable {p q : Q} {D U A' K L : ℝ} {s x y z w : F} {n d : ℤ}
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
theorem at_row (v : F) : atF (row D A') v = v.x*D+v.a*A' := by simp [atF,row]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
theorem triple (nz : D ≠ 0) (h : atF (row D A') s=L)
    (a : U * (atF (row D A') x+L)=K*atF (row D A') x)
    (b : (U+D) * (atF (row D A') y+L)=K*atF (row D A') y)
    (c : (U+D+D) * (atF (row D A') z+L)=K*atF (row D A') z) :
    root (tern s x y z) D A' := by
  have e : (atF (row D A') z-atF (row D A') y)*(atF (row D A') x+L)
      - (atF (row D A') y-atF (row D A') x)*(atF (row D A') z+L) = 0 := by
    apply mul_left_cancel₀ nz
    linear_combination
      (atF (row D A') z-atF (row D A') y)*(b-a) -
      (atF (row D A') y-atF (row D A') x)*(c-b)
  rw [← h] at e
  simp only [at_row] at e
  have sub (v w : F) : (v-w).x=v.x-w.x ∧ (v-w).a=v.a-w.a := ⟨rfl,rfl⟩
  have plus (v w : F) : (v+w).x=v.x+w.x ∧ (v+w).a=v.a+w.a := ⟨rfl,rfl⟩
  simp only [root,tern,fun v w => (sub v w).1,fun v w => (sub v w).2,
    fun v w => (plus v w).1,fun v w => (plus v w).2]
  push_cast
  linear_combination e
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
theorem no_bad (nz : D ≠ 0) (r : root p D A') : p ≠ ⟨-4,2,-2⟩ := by
  rintro rfl
  unfold root at r
  norm_num at r
  nlinarith [sq_nonneg (D-A'),sq_nonneg A',sq_pos_of_ne_zero nz]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
theorem relation (nz : D ≠ 0) (r : root p D A') (u : root q D A') :
    ((pair p q).1:ℝ)*D=((pair p q).2:ℝ)*A' := by
  apply mul_right_cancel₀ nz
  unfold root at r u
  unfold pair
  split
  · rename_i h
    rw [h.1] at r
    push_cast at *
    linear_combination -r
  split
  · rename_i h
    rw [h.1] at u
    push_cast at *
    linear_combination -u
  push_cast
  linear_combination (p.a:ℝ)*u - (q.a:ℝ)*r
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
theorem numer (nz : D ≠ 0) (r : root p D A') (e : (n:ℝ)*D=(d:ℝ)*A') :
    evalAt n d p=0 := by
  have h : (evalAt n d p:ℝ)=0 := by
    apply mul_right_cancel₀ (mul_ne_zero nz nz)
    unfold evalAt
    unfold root at r
    push_cast
    linear_combination ((d:ℝ)*d)*r +
      ((p.b:ℝ)*D*d+(p.a:ℝ)*((n:ℝ)*D+d*A'))*e
  exact_mod_cast h
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
theorem eval_val (e : (n:ℝ)*D=(d:ℝ)*A') (v : F) :
    (val n d v : ℝ)*D = (d:ℝ)*atF (row D A') v := by
  rw [at_row]
  unfold val
  push_cast
  linear_combination (v.a:ℝ)*e
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
theorem gap {a b f g : ℝ} (u : a*(f+L)=K*f) (v : b*(g+L)=K*g) :
    (a-b)*(f+L)*(g+L) = K*L*(f-g) := by
  linear_combination (g+L)*u-(f+L)*v
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
theorem scale_gap {a b i j l r : ℤ} {f g u v X Y : ℝ}
    (nz : D ≠ 0) (si : (i:ℝ)*D=d*X) (sj : (j:ℝ)*D=d*Y)
    (sa : (a:ℝ)*D=d*f) (sb : (b:ℝ)*D=d*g) (sl : (l:ℝ)*D=d*L)
    (sr : (r:ℝ)*D=d*(u-v))
    (apart : (u-v)*(f+L)*(g+L) = K*L*(f-g))
    (base : D*(Y+L)*(X+L) = K*L*(Y-X)) : dist d l i j r a b = true := by
  have h : (r:ℝ)*((j:ℝ)-i)*((a:ℝ)+l)*((b:ℝ)+l) =
      (d:ℝ)*((a:ℝ)-b)*((i:ℝ)+l)*((j:ℝ)+l) := by
    apply mul_right_cancel₀ (pow_ne_zero 4 nz)
    have P (r j i a l b : ℝ) : r*(j-i)*(a+l)*(b+l)*D^4 =
        (r*D)*(j*D-i*D)*(a*D+l*D)*(b*D+l*D) := by ring
    rw [P,P,sr,sj,si,sa,sb,sl]
    linear_combination
      (d:ℝ)^4*(Y-X)*apart - (d:ℝ)^4*(f-g)*base
  apply beq_iff_eq.mpr
  exact_mod_cast h
end
end Second.Quad
namespace Second.Quad
open Second.Rect Finset
open scoped Classical
noncomputable section
variable {S C : Finset ℝ} {D U A' K L : ℝ} {f : ℝ → ℝ}
  {s x y z w : F} {ls : List F} {p q : Q}
structure Input (S C : Finset ℝ) (f : ℝ → ℝ) (D U A' K L : ℝ)
    (s : F) (ls : List F) : Prop where
  nz : D ≠ 0
  ln : L ≠ 0
  light : atF (row D A') s=L
  labels : Selected (row D A') C ls
  pts : U ∈ S ∧ U+D ∈ S ∧ U+D+D ∈ S ∧ U+D+D+D ∈ S
  pole : ∀ a ∈ C, a ≠ -L
  inside : ∀ a ∈ C, ∃ r ∈ S, r+a ∈ S
  im : S.image f=C
  inj : Set.InjOn f ↑S
  coh : ∀ r ∈ S, r*(f r+L)=K*f r
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
theorem Input.deny (g : Input S C f D U A' K L s ls) (rp : root p D A') (rq : root q D A')
    (ex : atF (row D A') x=f U) (ey : atF (row D A') y=f (U+D)) :
    reject ls s x y p q ≠ true := by
  let n := (pair p q).1
  let d := (pair p q).2
  let l := val n d s
  let T := ls.map (val n d)
  have rel : (n:ℝ)*D=d*A' := relation g.nz rp rq
  have ev := eval_val rel
  have sl : (l:ℝ)*D=d*L := by rw [←g.light];exact ev _
  intro fail
  unfold reject at fail
  dsimp only at fail
  rw [Bool.or_eq_true,decide_eq_true_eq] at fail
  have h := fail.resolve_left (no_bad g.nz rp)
  change (if d=0 then n != 0 else
    evalAt n d p != 0 || evalAt n d q != 0 ||
    T.any (· == -l) || T.any fun t =>
      !(T.any fun a => T.any fun b => dist d l (val n d x) (val n d y) t a b)) = true at h
  by_cases e : d=0
  · have en : n=0 := by
      rw [e,Int.cast_zero,zero_mul] at rel
      exact_mod_cast (mul_eq_zero.mp rel).resolve_right g.nz
    rw [if_pos e,en] at h
    contradiction
  rw [if_neg e] at h
  simp only [numer g.nz rp rel,numer g.nz rq rel,bne_self_eq_false,Bool.false_or,
    Bool.or_eq_true,List.any_eq_true,beq_iff_eq] at h
  have dr : (d:ℝ) ≠ 0 := by exact_mod_cast e
  rcases h with bad|bad
  · obtain ⟨k,hk,neg⟩ := bad
    obtain ⟨v,hv,eq⟩ := List.mem_map.mp hk
    apply g.pole _ (g.labels.inC _ hv)
    apply mul_left_cancel₀ dr
    have eq' : (val n d v : ℝ) = -(l:ℝ) := by exact_mod_cast eq.trans neg
    linear_combination D*eq' - (ev v) - sl
  obtain ⟨k,hk,no⟩ := bad
  obtain ⟨v,hv,eq⟩ := List.mem_map.mp hk
  obtain ⟨r,hr,hu⟩ := g.inside _ (g.labels.inC _ hv)
  let u := r+atF (row D A') v
  have pick (a) (ha : a ∈ S) : ∃ i ∈ T, (i:ℝ)*D=d*f a := by
    obtain ⟨b,hb,eb⟩ := (g.labels.mem _).mp (show f a ∈ C by rw [←g.im];exact mem_image_of_mem f ha)
    exact ⟨_,List.mem_map.mpr ⟨b,hb,rfl⟩,by rw [←eb];exact ev _⟩
  obtain ⟨a,ha,sa⟩ := pick u hu
  obtain ⟨b,hb,sb⟩ := pick r hr
  have base := gap (g.coh _ g.pts.2.1) (g.coh _ g.pts.1)
  rw [add_sub_cancel_left] at base
  have si : (val n d x:ℝ)*D=d*f U := by rw [←ex];exact ev _
  have sj : (val n d y:ℝ)*D=d*f (U+D) := by rw [←ey];exact ev _
  have sr : (k:ℝ)*D=d*(u-r) := by rw [←eq,ev];simp [u]
  have yes : (T.any fun a => T.any fun b =>
      dist d l (val n d x) (val n d y) k a b) = true :=
    List.any_eq_true.mpr ⟨a,ha,List.any_eq_true.mpr ⟨b,hb,
      scale_gap g.nz si sj sa sb sl sr (gap (g.coh _ hu) (g.coh _ hr)) base⟩⟩
  rw [yes] at no
  contradiction
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
theorem Input.elim (g : Input S C f D U A' K L s ls) (ok : test ls s=true) : False := by
  have label (r) (hr : r ∈ S) : ∃ v ∈ ls, atF (row D A') v=f r :=
    (g.labels.mem _).mp (by rw [←g.im];exact mem_image_of_mem f hr)
  obtain ⟨u1,u2,u3,u4⟩ := g.pts
  obtain ⟨a,ha,ea⟩ := label _ u1
  obtain ⟨b,hb,eb⟩ := label _ u2
  obtain ⟨c,hc,ec⟩ := label _ u3
  obtain ⟨j,hj,ej⟩ := label _ u4
  have sep {v w : F} {r t : ℝ} (hr : r ∈ S) (ht : t ∈ S)
      (ev : atF (row D A') v=f r) (ew : atF (row D A') w=f t) (ne : r≠t) : v≠w :=
    fun e => ne (g.inj hr ht (by rw [←ev,←ew,e]))
  have nz := g.nz
  unfold test at ok
  rw [Bool.or_eq_true,Bool.or_eq_true,beq_iff_eq,List.any_eq_true] at ok
  rcases ok with (e|⟨v,hv,ev⟩)|pass
  · exact g.ln (by rw [←g.light,e,at_zero])
  · apply g.pole _ (g.labels.inC _ hv)
    rw [beq_iff_eq] at ev
    rw [ev,at_neg,g.light]
  have h := List.all_eq_true.mp (List.all_eq_true.mp pass a ha) b hb
  rw [Bool.or_eq_true,beq_iff_eq] at h
  have i := List.all_eq_true.mp (h.resolve_left
    (sep u1 u2 ea eb (fun e => nz (by linarith)))) c hc
  rw [Bool.or_eq_true,Bool.or_eq_true,beq_iff_eq,beq_iff_eq] at i
  have k := List.all_eq_true.mp (i.resolve_left (not_or.mpr
    ⟨sep u1 u3 ea ec (fun e => nz (by linarith)),sep u2 u3 eb ec (fun e => nz (by linarith))⟩)) j hj
  have p := triple g.nz g.light (U:=U) (K:=K) (x:=a) (y:=b) (z:=c)
    (by rw [ea];exact g.coh _ u1) (by rw [eb];exact g.coh _ u2) (by rw [ec];exact g.coh _ u3)
  have q := triple g.nz g.light (U:=U+D) (K:=K) (x:=b) (y:=c) (z:=j)
    (by rw [eb];exact g.coh _ u2) (by rw [ec];exact g.coh _ u3) (by rw [ej];exact g.coh _ u4)
  simp only [Bool.or_eq_true,beq_iff_eq] at k
  exact g.deny p q ea eb (k.resolve_left (not_or.mpr
    ⟨not_or.mpr ⟨sep u1 u4 ea ej (fun e => nz (by linarith)),
    sep u2 u4 eb ej (fun e => nz (by linarith))⟩,
    sep u3 u4 ec ej (fun e => nz (by linarith))⟩))
end
end Second.Quad
namespace Second.Quad
open Second.Rect Second.Charts Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 21000000 in
set_option maxRecDepth 6000 in
set_option synthInstance.maxSize 8192 in
def block : List F := Charts.triple[3]?.getD []
def centres : List F := [O,X,scale 2 X]
set_option maxHeartbeats 21000000 in
set_option maxRecDepth 6000 in
set_option synthInstance.maxSize 8192 in
theorem repeats : ∀ i ∈ block, ∀ j ∈ block, ∀ k ∈ block, ∀ l ∈ block,
    i-j=k-l → i=j ∨ i=k ∨ i-j ∈ rep := by decide +kernel
set_option maxHeartbeats 21000000 in
set_option maxRecDepth 6000 in
set_option synthInstance.maxSize 8192 in
theorem overlaps : ∀ i ∈ block, ∀ j ∈ block, ∀ k ∈ block, ∀ l ∈ block,
    i-k=l-j → i=k ∨ i=l ∨ i+j ∈ centres := by decide +kernel
set_option maxHeartbeats 21000000 in
set_option maxRecDepth 6000 in
set_option synthInstance.maxSize 8192 in
theorem partners : ∀ h ∈ centres, h ∈ block ∧ ∀ i ∈ block, ∀ j ∈ block,
    i-O=h-j → i ∈ sites h := by decide +kernel
variable {S C : Finset ℝ} {m a b K L : ℝ} {f : ℝ → ℝ} {p : Frame}
set_option maxHeartbeats 21000000 in
set_option maxRecDepth 6000 in
set_option synthInstance.maxSize 8192 in
theorem no_block (r : Realised S block) (nc : C.card=6) (no : 0 ∉ C) (ln : L ≠ 0)
    (bal : b-a=L+C.sum id)
    (rich : ∀ x ∈ C, 3 ≤ ((insert a S).filter fun z => z+x ∈ insert b S).card)
    (pole : ∀ x ∈ C, x ≠ -L) (inside : ∀ x ∈ C, ∃ s ∈ S, s+x ∈ S)
    (im : S.image f=C) (inj : Set.InjOn f ↑S)
    (coh : ∀ s ∈ S, s*(f s+L)=K*f s) : False := by
  obtain ⟨p,m,rows,jct⟩ := r
  let d := row p.x (a-m)
  let R := (rep.map (atF d)).toFinset
  have tiny (v) (hv : v ∈ rep ++ line ++ centres) : atF d v = atF p v := by
    have fine : ∀ w ∈ rep ++ line ++ centres, w.y=0 ∧ w.e=0 ∧ w.f=0 ∧ w.a=0 :=
      by decide +kernel
    obtain ⟨j,k,l,t⟩ := fine _ hv
    simp [atF,d,row,j,k,l,t]
  have cnt : R.card ≤ 4 := (List.toFinset_card_le _).trans (by simp [rep])
  have sym : ∀ z ∈ R, -z ∈ R := by
    intro z hz
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hz)
    have f : ∀ v ∈ rep, -v ∈ rep := by decide +kernel
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨-v,f v hv,at_neg d _⟩)
  have both (t : ℝ) (tc : t ∈ C) (nt : t ∉ R) : a+t ∈ S ∧ b-t ∈ S := by
    have few : Pairs.occ S t < 2 := by
      by_contra! bad
      obtain ⟨u,hu,v,hv,ne⟩ := one_lt_card.mp bad
      obtain ⟨ui,uj⟩ := mem_filter.mp hu
      obtain ⟨vi,vj⟩ := mem_filter.mp hv
      obtain ⟨i,hi,ei⟩ := (rows _).mp uj
      obtain ⟨j,hj,ej⟩ := (rows _).mp ui
      obtain ⟨k,hk,ek⟩ := (rows _).mp vj
      obtain ⟨l,hl,el⟩ := (rows _).mp vi
      have z := jct _ (mem_dd hi hj) _ (mem_dd hk hl) (by rw [at_sub,at_sub];linarith)
      rcases repeats _ hi _ hj _ hk _ hl z with e|e|e
      · rw [e] at ei
        exact no ((show t=0 by linarith) ▸ tc)
      · rw [e] at ei
        exact ne (by linarith)
      apply nt
      refine List.mem_toFinset.mpr (List.mem_map.mpr ⟨i-j,e,?_⟩)
      rw [tiny _ (by simp [e]),at_sub]
      linarith
    exact ((Pairs.contacts (rich _ tc) (lt_trans few (by decide))).2 few).2
  obtain ⟨x,hx,y,hy,xn,yn,ne,ns⟩ := Sparse.two_single cnt (Sparse.zero_sum sym) nc ln bal
  obtain ⟨xi,xj⟩ := both _ hx xn
  obtain ⟨yi,yj⟩ := both _ hy yn
  have mid : ∃ h ∈ centres, 2*m+atF p h=a+b := by
    obtain ⟨i,hi,ei⟩ := (rows _).mp xi
    obtain ⟨j,hj,ej⟩ := (rows _).mp xj
    obtain ⟨k,hk,ek⟩ := (rows _).mp yi
    obtain ⟨l,hl,el⟩ := (rows _).mp yj
    have z := jct _ (mem_dd hi hk) _ (mem_dd hl hj) (by rw [at_sub,at_sub];linarith)
    rcases overlaps _ hi _ hj _ hk _ hl z with e|e|e
    · rw [e] at ei
      exact (ne (by linarith)).elim
    · rw [e] at ei
      exact (ns (by linarith)).elim
    exact ⟨_,e,by rw [at_add];linarith⟩
  obtain ⟨h,hh,ex⟩ := mid
  have sub : ∀ t ∈ C, ∃ v ∈ pool4 h, atF d v=t := by
    intro t tc
    by_cases nt : t ∈ R
    · obtain ⟨v,hv,e⟩ := List.mem_map.mp (List.mem_toFinset.mp nt)
      exact ⟨v,List.mem_append_left _ hv,e⟩
    obtain ⟨ti,tj⟩ := both _ tc nt
    obtain ⟨i,hi,ei⟩ := (rows _).mp ti
    obtain ⟨j,hj,ej⟩ := (rows _).mp tj
    have pair := partners h hh
    have z := jct _ (mem_dd hi (by decide : O ∈ block)) _ (mem_dd pair.1 hj)
      (by rw [at_sub,at_sub,at_zero];linarith)
    have sit := pair.2 _ hi _ hj z
    have il := (List.mem_filter.mp sit).1
    refine ⟨i-A,List.mem_append_right _ (List.mem_map.mpr ⟨i,sit,rfl⟩),?_⟩
    rw [at_sub,tiny _ (by simp [il]),at_A]
    change atF p i - (a-m) = t
    linarith
  obtain ⟨ls,mem,g⟩ := subset_choose d (pool4 h) sub
  rw [nc] at mem
  have ready : bankPass h=true := by
    simp only [centres,List.mem_cons,List.not_mem_nil,or_false] at hh
    rcases hh with rfl|rfl|rfl
    · exact case0
    · exact case1
    exact case2
  have ok := List.all_eq_true.mp ready ls mem
  have nz : p.x ≠ 0 := by
    intro eq
    have o : O ∈ block := by decide
    have bad := jct _ (mem_dd (by decide : X ∈ block) o) _ (mem_dd o o) (by simp [eq])
    exact (by decide : X-O≠O-O) bad
  have rowpts (v) (hv : v ∈ block) : m+atF p v ∈ S := (rows _).mpr ⟨_,hv,rfl⟩
  have pos : m-p.x ∈ S ∧ m-p.x+p.x ∈ S ∧ m-p.x+p.x+p.x ∈ S ∧ m-p.x+p.x+p.x+p.x ∈ S := by
    refine ⟨?_,?_,?_,?_⟩
    · simpa [sub_eq_add_neg] using rowpts (-X) (by decide)
    · simpa using rowpts O (by decide)
    · simpa using rowpts X (by decide)
    rw [show m-p.x+p.x+p.x+p.x=m+2*p.x by ring]
    simpa using rowpts (scale 2 X) (by decide)
  have sh : atF d (light h ls)=L := by
    rw [light,at_sub,at_sub,at_sub,g.sum,at_A,tiny _ (by simp [hh])]
    change atF p h - (a-m) - (a-m) - C.sum id=L
    linarith
  have done : Input S C f p.x (m-p.x) (a-m) K L (light h ls) ls :=
    ⟨nz,ln,sh,g,pos,pole,inside,im,inj,coh⟩
  exact done.elim ok
set_option maxHeartbeats 21000000 in
set_option maxRecDepth 6000 in
set_option synthInstance.maxSize 8192 in
def kept : List (List F) := [0,2,4,6,8,9,11,12,13].map fun i => Charts.triple[i]?.getD []
set_option maxHeartbeats 21000000 in
set_option maxRecDepth 6000 in
set_option synthInstance.maxSize 8192 in
theorem trimmed : ∀ q ∈ Sparse.trim, q=block ∨ q ∈ kept := by decide +kernel
end
end Second.Quad
section
open Finset
open scoped Classical
private theorem expr_to_chart {S : Finset ℝ} (h : (∃ q ∈ (((List.range 14).filter fun i => (0x4aa : Nat).testBit i).map fun i => let d : Nat → Int × Int × Int := fun k => let v := ((0x95a95e96742143742a41641e422413434425134419 : Nat) >>> ((2*i+k)*6)) &&& 63; (Int.ofNat (v/12)-2,Int.ofNat ((v/3)%4)-1,Int.ofNat (v%3)-1); [(0,0,0),(1,0,0),(0,1,0),(0,0,1),d 0,d 1]), ∃ x y e m : ℝ, (∀ z, z ∈ S ↔ ∃ u ∈ q, m+((u.1:ℝ)*x+(u.2.1:ℝ)*y+(u.2.2:ℝ)*e)=z) ∧ ∀ a ∈ q, ∀ b ∈ q, ∀ c ∈ q, ∀ d ∈ q, ((a.1:ℝ)-b.1)*x+((a.2.1:ℝ)-b.2.1)*y+((a.2.2:ℝ)-b.2.2)*e=((c.1:ℝ)-d.1)*x+((c.2.1:ℝ)-d.2.1)*y+((c.2.2:ℝ)-d.2.2)*e → (a.1-b.1,a.2.1-b.2.1,a.2.2-b.2.2)=(c.1-d.1,c.2.1-d.2.1,c.2.2-d.2.2))) :
    ∃ i ∈ ([1,3,5,7,10] : List Nat), Second.Charts.Realised S (Second.Charts.triple[i]?.getD []) := by
  have hdec : ∀ i ∈ ([1,3,5,7,10] : List Nat),
      (fun i => let d : Nat → Int × Int × Int := fun k => let v := ((0x95a95e96742143742a41641e422413434425134419 : Nat) >>> ((2*i+k)*6)) &&& 63; (Int.ofNat (v/12)-2,Int.ofNat ((v/3)%4)-1,Int.ofNat (v%3)-1); [(0,0,0),(1,0,0),(0,1,0),(0,0,1),d 0,d 1]) i = (Second.Charts.triple[i]?.getD []).map (fun v => (v.x, v.y, v.e)) := by decide +kernel
  have hfa : ∀ i ∈ ([1,3,5,7,10] : List Nat),
      ∀ v ∈ (Second.Charts.triple[i]?.getD []), v.f = 0 ∧ v.a = 0 := by decide +kernel
  have hmem : ∀ i ∈ (List.range 14).filter (fun j => (0x4aa : Nat).testBit j),
      i ∈ ([1,3,5,7,10] : List Nat) := by decide +kernel
  obtain ⟨q, hq, x, y, e, m, hcov, hinj⟩ := h
  obtain ⟨i, hi, hq_eq⟩ := List.mem_map.mp hq
  have hi' := hmem i hi
  let q0 := Second.Charts.triple[i]?.getD []
  have hqeq : q = q0.map (fun v => (v.x, v.y, v.e)) := hq_eq.symm.trans (hdec i hi')
  let p : Second.Rect.Frame := ⟨x, y, e, 0, 0⟩
  have hat : ∀ v ∈ q0, Second.Rect.atF p v = (v.x : ℝ) * x + (v.y : ℝ) * y + (v.e : ℝ) * e := by
    intro v hv
    obtain ⟨hf, ha⟩ := hfa i hi' v hv
    simp [Second.Rect.atF, p, hf, ha]
  refine ⟨i, hi', p, m, ?_, ?_⟩
  · intro z
    rw [hcov, hqeq]
    constructor
    · rintro ⟨u, hu, hu_eq⟩
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
      exact ⟨v, hv, by rw [hat v hv]; exact hu_eq⟩
    · rintro ⟨v, hv, hv_eq⟩
      exact ⟨(v.x, v.y, v.e), List.mem_map.mpr ⟨v, hv, rfl⟩, by rw [← hat v hv]; exact hv_eq⟩
  · intro u hu v hv heq
    obtain ⟨a, ha, hbu⟩ := List.mem_flatMap.mp hu
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hbu
    obtain ⟨c, hc, hdv⟩ := List.mem_flatMap.mp hv
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hdv
    rw [Second.Rect.at_sub, Second.Rect.at_sub, hat a ha, hat b hb, hat c hc, hat d hd] at heq
    have heq' :
        ((a.x : ℝ) - b.x) * x + ((a.y : ℝ) - b.y) * y + ((a.e : ℝ) - b.e) * e =
        ((c.x : ℝ) - d.x) * x + ((c.y : ℝ) - d.y) * y + ((c.e : ℝ) - d.e) * e := by linarith
    have ht := hinj (a.x, a.y, a.e) (by rw [hqeq]; exact List.mem_map.mpr ⟨a, ha, rfl⟩)
                    (b.x, b.y, b.e) (by rw [hqeq]; exact List.mem_map.mpr ⟨b, hb, rfl⟩)
                    (c.x, c.y, c.e) (by rw [hqeq]; exact List.mem_map.mpr ⟨c, hc, rfl⟩)
                    (d.x, d.y, d.e) (by rw [hqeq]; exact List.mem_map.mpr ⟨d, hd, rfl⟩) heq'
    simp only [Prod.mk.injEq] at ht
    obtain ⟨hx, hy, he⟩ := ht
    obtain ⟨hfa', haa'⟩ := hfa i hi' a ha
    obtain ⟨hfb', hab'⟩ := hfa i hi' b hb
    obtain ⟨hfc', hac'⟩ := hfa i hi' c hc
    obtain ⟨hfd', had'⟩ := hfa i hi' d hd
    change (⟨a.x - b.x, a.y - b.y, a.e - b.e, a.f - b.f, a.a - b.a⟩ : Second.Rect.F) =
           ⟨c.x - d.x, c.y - d.y, c.e - d.e, c.f - d.f, c.a - d.a⟩
    rw [hx, hy, he, hfa', hfb', hfc', hfd', haa', hab', hac', had']
end
theorem OMA.solution : OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro S C ns nc nz inside L K ln kn f im inj law a b ha hb bal _A _B wide perm rich hsm
  obtain ⟨i, hi, hr⟩ := expr_to_chart hsm
  have kill_cut : ∀ {v : List Second.Rect.F × Second.Rect.F},
      v ∈ Second.Sparse.cuts → Second.Charts.Realised S v.1 → False := by
    intro v hv hvr
    obtain ⟨R, g⟩ := Second.Sparse.thin_of_cut hv hvr
    let m := (a + b) / 2
    let t := (b - a) / 2
    have am : m - t = a := by unfold m t; ring
    have bm : m + t = b := by unfold m t; ring
    exact g.eliminate (m := m) (t := t) nc nz ln (by rw [am, bm]; exact bal)
      (by unfold Second.Sparse.Rich; rw [am, bm]; exact fun r hr => (rich r hr).2.1)
      (fun x hx => (rich x hx).1) inside im inj law
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl
  · exact kill_cut (v := (Second.Charts.triple[1]?.getD [], Second.Rect.scale 2 Second.Rect.X))
      (by simp [Second.Sparse.cuts]) hr
  · exact Second.Quad.no_block hr nc nz ln bal (fun r h => (rich r h).2.1)
      (fun x hx => (rich x hx).1) inside im inj law
  · exact kill_cut (v := (Second.Charts.triple[5]?.getD [], Second.Rect.Y))
      (by simp [Second.Sparse.cuts]) hr
  · exact kill_cut (v := (Second.Charts.triple[7]?.getD [], Second.Rect.X - Second.Rect.Y))
      (by simp [Second.Sparse.cuts]) hr
  · exact kill_cut (v := (Second.Charts.triple[10]?.getD [], Second.Rect.Y - Second.Rect.E))
      (by simp [Second.Sparse.cuts]) hr
