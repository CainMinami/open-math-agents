import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
namespace Second.Charts
open Second.Rect
def triple : List (List F) := [[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨0,0,1,0,0⟩,⟨0,-1,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨0,0,1,0,0⟩,⟨2,0,0,0,0⟩,⟨-2,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨0,0,1,0,0⟩,⟨1,-1,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨0,0,1,0,0⟩,⟨2,0,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨0,0,1,0,0⟩,⟨-1,1,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨0,0,1,0,0⟩,⟨0,2,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨0,0,1,0,0⟩,⟨0,1,-1,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨0,0,1,0,0⟩,⟨-1,2,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨0,0,1,0,0⟩,⟨1,1,-1,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨0,0,1,0,0⟩,⟨2,1,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨0,0,1,0,0⟩,⟨0,2,-1,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨0,0,1,0,0⟩,⟨1,0,-1,0,0⟩,⟨1,-1,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨0,0,1,0,0⟩,⟨0,1,-1,0,0⟩,⟨1,-1,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨0,0,1,0,0⟩,⟨0,-1,1,0,0⟩,⟨1,-1,0,0,0⟩]]
def plane : List (List F) := [[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨2,0,0,0,0⟩,⟨-1,0,0,0,0⟩,⟨-2,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨1,-1,0,0,0⟩,⟨0,-1,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨0,2,0,0,0⟩,⟨-1,0,0,0,0⟩,⟨0,-2,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨2,0,0,0,0⟩,⟨0,-1,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨2,-1,0,0,0⟩,⟨0,-1,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨3,0,0,0,0⟩,⟨-3,0,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨3,0,0,0,0⟩,⟨0,-1,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨-1,2,0,0,0⟩,⟨1,-2,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨2,0,0,0,0⟩,⟨4,0,0,0,0⟩,⟨-4,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨1,-1,0,0,0⟩,⟨2,0,0,0,0⟩,⟨-2,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨3,0,0,0,0⟩,⟨2,0,0,0,0⟩,⟨-2,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨-1,1,0,0,0⟩,⟨2,0,0,0,0⟩,⟨-2,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨0,2,0,0,0⟩,⟨2,0,0,0,0⟩,⟨-2,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨-2,1,0,0,0⟩,⟨2,0,0,0,0⟩,⟨-2,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨-4,0,0,0,0⟩,⟨2,0,0,0,0⟩,⟨-2,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨-3,0,0,0,0⟩,⟨2,0,0,0,0⟩,⟨-2,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨-2,-1,0,0,0⟩,⟨2,0,0,0,0⟩,⟨-2,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨-1,2,0,0,0⟩,⟨2,0,0,0,0⟩,⟨-2,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨3,1,0,0,0⟩,⟨2,0,0,0,0⟩,⟨-2,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨-5,0,0,0,0⟩,⟨2,0,0,0,0⟩,⟨-2,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨-2,0,0,0,0⟩,⟨2,0,0,0,0⟩,⟨-6,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨3,-1,0,0,0⟩,⟨2,0,0,0,0⟩,⟨-2,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨5,0,0,0,0⟩,⟨2,0,0,0,0⟩,⟨-2,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨-2,0,0,0,0⟩,⟨-4,0,0,0,0⟩,⟨4,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨-1,-1,0,0,0⟩,⟨2,0,0,0,0⟩,⟨-2,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨-2,2,0,0,0⟩,⟨2,0,0,0,0⟩,⟨-2,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨2,2,0,0,0⟩,⟨2,0,0,0,0⟩,⟨-2,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨4,-1,0,0,0⟩,⟨2,0,0,0,0⟩,⟨-2,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨-4,-1,0,0,0⟩,⟨2,0,0,0,0⟩,⟨-2,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨4,1,0,0,0⟩,⟨2,0,0,0,0⟩,⟨-2,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨2,0,0,0,0⟩,⟨1,-1,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨0,2,0,0,0⟩,⟨1,-2,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨-1,2,0,0,0⟩,⟨1,-1,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨1,1,0,0,0⟩,⟨1,-1,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨0,3,0,0,0⟩,⟨0,2,0,0,0⟩,⟨0,-3,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨0,2,0,0,0⟩,⟨1,-1,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨-2,0,0,0,0⟩,⟨1,-1,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨-1,-1,0,0,0⟩,⟨1,-1,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨-1,2,0,0,0⟩,⟨2,-2,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨2,1,0,0,0⟩,⟨1,-1,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨-1,3,0,0,0⟩,⟨1,-1,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨1,2,0,0,0⟩,⟨1,-1,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨0,-2,0,0,0⟩,⟨1,-1,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨-2,-1,0,0,0⟩,⟨1,-1,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨1,2,0,0,0⟩,⟨0,-2,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨-1,1,0,0,0⟩,⟨2,0,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨0,2,0,0,0⟩,⟨2,0,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨-2,1,0,0,0⟩,⟨2,0,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨-2,2,0,0,0⟩,⟨2,0,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨4,-1,0,0,0⟩,⟨2,0,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨3,1,0,0,0⟩,⟨2,0,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨1,1,0,0,0⟩,⟨-1,1,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨-1,2,0,0,0⟩,⟨-1,1,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨-1,2,0,0,0⟩,⟨-2,2,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨2,1,0,0,0⟩,⟨-1,1,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨2,-2,0,0,0⟩,⟨-1,2,0,0,0⟩,⟨-2,2,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨2,-1,0,0,0⟩,⟨0,2,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨2,-2,0,0,0⟩,⟨0,2,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨2,1,0,0,0⟩,⟨0,2,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨-1,4,0,0,0⟩,⟨0,2,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨-2,2,0,0,0⟩,⟨0,2,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨-2,2,0,0,0⟩,⟨2,0,0,0,0⟩,⟨2,-2,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨2,2,0,0,0⟩,⟨2,1,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨-3,2,0,0,0⟩,⟨-1,2,0,0,0⟩,⟨-1,0,0,0,0⟩]]
end Second.Charts
namespace Second.Five
open Second.Sparse
structure Hand where
  x : Int
  y : Int
  z : Int
  u : Int
  v : Int
def group (k : Hand) := [k.x,k.y,k.z,k.u,k.v]
def selections (k : Hand) : List Hand :=
  let x := k.x
  let y := k.y
  let z := k.z
  let u := k.u
  let v := k.v
  [⟨x,y,z,u,v⟩,⟨x,y,u,z,v⟩,⟨x,y,v,z,u⟩,⟨x,z,u,y,v⟩,⟨x,z,v,y,u⟩,
    ⟨x,u,v,y,z⟩,⟨y,z,u,x,v⟩,⟨y,z,v,x,u⟩,⟨y,u,v,x,z⟩,⟨z,u,v,x,y⟩]
structure Board where
  h : Hand
  r : List Int
  t : List Int
def mark (k : Hand) : Mark := ⟨k.x,k.y,k.z,k.u⟩
def bot (k : Hand) (a b d n u : Int) :=
  (u-k.x)*d*(b-a)+(k.x-k.y)*(b*d-n)
def top (k : Hand) (a b d n u : Int) :=
  (u-k.x)*n*(b-a)+(k.x-k.y)*a*(b*d-n)
def last (k : Hand) (a b g l e s : Int) (Z R T : List Int) (w : Int) :=
  let delta := Z.sum+w+l
  ((e-g*k.x)*(w+l)*(b-a) == (k.x-k.y)*(g*a-s-w)*(g*b-s+l)) &&
    ((w::Z).all fun t => R.contains t || (0::T).contains (delta-2*t))
def extend (k : Hand) (a b g l s : Int) (Z H R D : List Int) (e : Int) :=
  !(H.contains e) &&
  !(H.any fun i => D.contains (e-i) || H.contains (2*e-i)) &&
  (Z.all fun t => D.contains t || H.contains (e+t) || H.contains (e-t)) &&
  (let T := D ++ (H.map (e-·)) ++ (H.map (· - e))
   T.any (last k a b g l e s Z R T))
def witness (k : Hand) (a b g l s : Int) (Z H R D : List Int) (t : Int) :=
  D.contains t ||
    (H.any fun i => extend k a b g l s Z H R D (i+t) || extend k a b g l s Z H R D (i-t))
def valid (k : Hand) (a b g p s : Int) (F H R D : List Int) :=
  let Z := F.map (· - s)
  let l := s-p
  l != 0 && !(Z.contains 0) && (Z.all (witness k a b g l s Z H R D))
def offsets (m : Bool) (k : Hand) (a b g p u v : Int) (F H R D : List Int) :=
  if m then
    if H.contains u then
      H.contains v || R.any (fun r => valid k a b g p (v-r) F H R D)
    else R.any fun r =>
      (H.contains v || R.contains (v-(u-r))) && valid k a b g p (u-r) F H R D
  else valid k a b g p 0 F H R D
def check (B : Board) (m : Bool) (k : Hand) (a b c : Int) :=
  let d := den (mark k) a b c
  let n := num (mark k) a b c
  let i := bot k a b d n k.u
  let j := bot k a b d n k.v
  let g := d*i*j
  let u := top k a b d n k.u*d*j
  let v := top k a b d n k.v*d*i
  let F := [a*g,b*g,c*g,u,v]
  g != 0 && offsets m k a b g (n*i*j) u v F ((group B.h).map (· * g))
    (B.r.map (· * g)) (B.t.map (· * g))
def options (B : Board) (m : Bool) := if m then group B.h else B.r
def solve (B : Board) (m : Bool) (k : Hand) :=
  let P := options B m
  P.any fun a => P.any fun b => a != b &&
    P.any fun c => a != c && b != c && check B m k a b c
def search (B : Board) :=
  (selections B.h).any fun k => solve B false k || solve B true k
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 10000 in
def B0 : Board := ⟨⟨-2,-1,0,1,2⟩,[-3,-2,-1,1,2,3],[-4,-3,-2,-1,1,2,3,4]⟩
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 10000 in
def B5 : Board := ⟨⟨-3,-1,0,1,3⟩,[-4,-3,-2,-1,1,2,3,4],[-6,-4,-3,-2,-1,1,2,3,4,6]⟩
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 10000 in
def B10 : Board := ⟨⟨-2,0,1,2,3⟩,[-3,-2,-1,1,2,3],[-5,-4,-3,-2,-1,1,2,3,4,5]⟩
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 10000 in
def B15 : Board := ⟨⟨-3,-2,0,1,2⟩,[-4,-3,-2,-1,1,2,3,4],[-5,-4,-3,-2,-1,1,2,3,4,5]⟩
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 10000 in
def B19 : Board := ⟨⟨-5,-2,0,1,2⟩,[-3,-2,-1,1,2,3],[-7,-6,-5,-4,-3,-2,-1,1,2,3,4,5,6,7]⟩
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 10000 in
def B20 : Board := ⟨⟨-6,-2,0,1,2⟩,[-4,-2,-1,1,2,4],[-8,-7,-6,-4,-3,-2,-1,1,2,3,4,6,7,8]⟩
end Second.Five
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
namespace Second.Five
def refresh (k : Hand) (a b g l s : Int) (Z H R D : List Int) (q r : Int) :=
  q != 0 && extend k a b (g*q) (l*q) (s*q) (Z.map (·*q))
    (H.map (·*q)) (R.map (·*q)) (D.map (·*q)) r
def tryCore (k : Hand) (a b g l s : Int) (Z H R D : List Int) (w : Int) :=
  let q := (w+l)*(b-a)
  let r := g*k.x*q+(k.x-k.y)*(g*a-s-w)*(g*b-s+l)
  refresh k a b g l s Z H R D q r
def tryContact (k : Hand) (a b g l s : Int) (Z H R D : List Int) (t : Int) :=
  let J := Z.sum+l-2*t
  let ok := refresh k a b g l s Z H R D
  (R.contains t || (0::D).contains J) ||
    (H.any fun i =>
        ((0::D).any fun j => ok 1 (i+j-J) || ok 1 (i+J-j)) ||
        (H.any fun j => ok 2 (i+j-J) || ok 2 (i+j+J)))
def escapes (k : Hand) (a b g l s : Int) (Z H R D : List Int) :=
  (D.any (tryCore k a b g l s Z H R D)) ||
    (Z.all (tryContact k a b g l s Z H R D))
end Second.Five
namespace Second.Five.Fast
open Second.Sparse
def modOK (g l : Int) (Z : List Int) (t : Int) :=
  [0,1,2,3,4].any fun j => (Z.sum+l-j*t)%g == 0
def witness (k : Hand) (a b g l s : Int) (Z H R D : List Int) (t : Int) :=
  D.contains t ||
    ((R.contains t || modOK g l Z t) &&
    (H.any fun i => extend k a b g l s Z H R D (i+t) || extend k a b g l s Z H R D (i-t)))
def valid (k : Hand) (a b g p s : Int) (F H R D : List Int) :=
  let Z := F.map (· - s)
  let l := s-p
  l != 0 && !(Z.contains 0) && (Z.all (witness k a b g l s Z H R D))
def offsets (m : Bool) (k : Hand) (a b g p u v : Int) (F H R D : List Int) :=
  if m then
    if H.contains u then
      H.contains v || R.any (fun r => valid k a b g p (v-r) F H R D)
    else R.any fun r =>
      (H.contains v || R.contains (v-(u-r))) && valid k a b g p (u-r) F H R D
  else valid k a b g p 0 F H R D
def check (B : Board) (m : Bool) (k : Hand) (a b c : Int) :=
  let d := den (mark k) a b c
  let n := num (mark k) a b c
  let i := bot k a b d n k.u
  let j := bot k a b d n k.v
  let g := d*i*j
  let u := top k a b d n k.u*d*j
  let v := top k a b d n k.v*d*i
  let F := [a*g,b*g,c*g,u,v]
  g != 0 && offsets m k a b g (n*i*j) u v F ((group B.h).map (· * g))
    (B.r.map (· * g)) (B.t.map (· * g))
def options (B : Board) (m : Bool) := if m then group B.h else B.r
def solve (B : Board) (m : Bool) (k : Hand) :=
  let P := options B m
  P.any fun a => P.any fun b => a != b &&
    P.any fun c => a != c && b != c && check B m k a b c
def search (B : Board) :=
  (selections B.h).any fun k => solve B false k || solve B true k
end Second.Five.Fast
namespace Second.Five.Reflect
open Second.Sparse
def B8 : Board :=
  ⟨⟨-4,0,1,2,4⟩,[-4,-2,-1,1,2,4],[-8,-6,-5,-4,-3,-2,-1,1,2,3,4,5,6,8]⟩
def modOK (g l : Int) (Z : List Int) (t : Int) :=
  [0,1,2,3,4].any fun j => (Z.sum+l-j*t)%g == 0
def lastP (k : Hand) (a b g l e s : Int) (Z R T : List Int) (w : Int) :=
  let delta := Z.sum+w+l
  let sing := (w::Z).filter fun t => !(R.contains t)
  ((e-g*k.x)*(w+l)*(b-a) == (k.x-k.y)*(g*a-s-w)*(g*b-s+l)) &&
    (sing.all fun t => (0::T).contains (delta-2*t)) &&
    (sing.all fun x => sing.all fun y => (0::T).contains (y-x))
def extendP (k : Hand) (a b g l s : Int) (Z H R D : List Int) (e : Int) :=
  !(H.contains e) &&
  !(H.any fun i => D.contains (e-i) || H.contains (2*e-i)) &&
  (Z.all fun t => D.contains t || H.contains (e+t) || H.contains (e-t)) &&
  (let T := D ++ (H.map (e-·)) ++ (H.map (· - e))
   T.any (lastP k a b g l e s Z R T))
def refreshP (k : Hand) (a b g l s : Int) (Z H R D : List Int) (q r : Int) :=
  q != 0 && extendP k a b (g*q) (l*q) (s*q) (Z.map (·*q))
    (H.map (·*q)) (R.map (·*q)) (D.map (·*q)) r
def tryCoreP (k : Hand) (a b g l s : Int) (Z H R D : List Int) (w : Int) :=
  let q := (w+l)*(b-a)
  let r := g*k.x*q+(k.x-k.y)*(g*a-s-w)*(g*b-s+l)
  refreshP k a b g l s Z H R D q r
def tryContactP (k : Hand) (a b g l s : Int) (Z H R D : List Int) (t : Int) :=
  let J := Z.sum+l-2*t
  let ok := refreshP k a b g l s Z H R D
  (R.contains t || (0::D).contains J) ||
    (H.any fun i =>
        ((0::D).any fun j => ok 1 (i+j-J) || ok 1 (i+J-j)) ||
        (H.any fun j => ok 2 (i+j-J) || ok 2 (i+j+J)))
def escapesP (k : Hand) (a b g l s : Int) (Z H R D : List Int) :=
  (D.any (tryCoreP k a b g l s Z H R D)) ||
    (Z.all (tryContactP k a b g l s Z H R D))
def witnessP (k : Hand) (a b g l s : Int) (Z H R D : List Int) (t : Int) :=
  D.contains t ||
    ((R.contains t || modOK g l Z t) &&
    (H.any fun i => extendP k a b g l s Z H R D (i+t) || extendP k a b g l s Z H R D (i-t)))
def validP (k : Hand) (a b g p s : Int) (F H R D : List Int) :=
  let Z := F.map (· - s)
  let l := s-p
  l != 0 && !(Z.contains 0) && (Z.all (witnessP k a b g l s Z H R D)) &&
    (!(Z.all D.contains) || escapesP k a b g l s Z H R D)
def reflTriple (H : List Int) (a b c : Int) :=
  ([-8,-7,-6,-5,-4,-3,-2,-1,0,1,2,3,4,5,6,7,8] : List Int).any fun h =>
    H.contains (h-a) && H.contains (h-b) && H.contains (h-c)
def offsets8 (m : Bool) (k : Hand) (a b c g p u v : Int) (F H R D : List Int) :=
  if m then
    reflTriple (group B8.h) a b c &&
      R.any fun r => R.contains (v - (u - r)) && validP k a b g p (u - r) F H R D
  else validP k a b g p 0 F H R D
def check8 (m : Bool) (k : Hand) (a b c : Int) :=
  let d := den (mark k) a b c
  let n := num (mark k) a b c
  let i := bot k a b d n k.u
  let j := bot k a b d n k.v
  let g := d*i*j
  let u := top k a b d n k.u*d*j
  let v := top k a b d n k.v*d*i
  let F := [a*g,b*g,c*g,u,v]
  g != 0 && offsets8 m k a b c g (n*i*j) u v F ((group B8.h).map (· * g))
    (B8.r.map (· * g)) (B8.t.map (· * g))
def solve8 (m : Bool) (k : Hand) :=
  let P := options B8 m
  P.any fun a => P.any fun b => a != b &&
    P.any fun c => a != c && b != c && check8 m k a b c
def search8 :=
  (selections B8.h).any fun k => solve8 false k || solve8 true k
theorem b8_refl_exact :
    ∀ h ∈ ([-8,-7,-6,-5,-4,-3,-2,-1,0,1,2,3,4,5,6,7,8] : List Int),
      ∀ a ∈ group B8.h, ∀ b ∈ group B8.h, ∀ c ∈ group B8.h,
        a ≠ b → a ≠ c → b ≠ c →
        (h - a ∈ group B8.h ∧ h - b ∈ group B8.h ∧ h - c ∈ group B8.h) →
        ∀ r ∈ group B8.h, h - r ∈ group B8.h → r = a ∨ r = b ∨ r = c := by
  have hchk :
      (([-8,-7,-6,-5,-4,-3,-2,-1,0,1,2,3,4,5,6,7,8] : List Int).all fun h =>
        (group B8.h).all fun a => (group B8.h).all fun b => (group B8.h).all fun c =>
          !(a != b && a != c && b != c &&
            (group B8.h).contains (h - a) && (group B8.h).contains (h - b) &&
            (group B8.h).contains (h - c)) ||
          ((group B8.h).all fun r =>
            !((group B8.h).contains (h - r)) || (r == a || r == b || r == c))) = true := by
    decide +kernel
  intro h hh a ha b hb c hc hab hac hbc ⟨hma, hmb, hmc⟩ r hr hmr
  have h0 := List.all_eq_true.mp hchk h hh
  have h1 := List.all_eq_true.mp h0 a ha
  have h2 := List.all_eq_true.mp h1 b hb
  have h3 := List.all_eq_true.mp h2 c hc
  have hcond : (a != b && a != c && b != c &&
      (group B8.h).contains (h - a) && (group B8.h).contains (h - b) &&
      (group B8.h).contains (h - c)) = true := by
    simp [bne_iff_ne, hab, hac, hbc, List.contains_iff_mem, hma, hmb, hmc]
  rw [hcond, Bool.not_true, Bool.false_or] at h3
  have h4 := List.all_eq_true.mp h3 r hr
  rw [List.contains_iff_mem.mpr hmr, Bool.not_true, Bool.false_or] at h4
  simpa [Bool.or_eq_true, beq_iff_eq, or_assoc] using h4
private theorem eq_of_mul_r {x y c : Int} (hc : c ≠ 0) (h : x * c = y * c) : x = y :=
  Int.eq_of_mul_eq_mul_right hc h
private theorem beq_mul_r {x y c : Int} (hc : c ≠ 0) : (x * c == y * c) = (x == y) := by
  by_cases h : x = y
  · rw [h]; simp
  · have h2 : x * c ≠ y * c := fun e => h (eq_of_mul_r hc e)
    simp [h, h2]
private theorem bne_mul_r {x y c : Int} (hc : c ≠ 0) : (x * c != y * c) = (x != y) := by
  simp only [bne, beq_mul_r hc]
private theorem sub_mul_l (a b c : Int) : a * c - b * c = (a - b) * c := (Int.sub_mul a b c).symm
private theorem add_mul_l (a b c : Int) : a * c + b * c = (a + b) * c := (Int.add_mul a b c).symm
private theorem contains_map_mul {L : List Int} {x c : Int} (hc : c ≠ 0) :
    (L.map (· * c)).contains (x * c) = L.contains x := by
  by_cases h : L.contains x = true
  · have hm : x ∈ L := List.contains_iff_mem.mp h
    rw [h, List.contains_iff_mem.mpr (List.mem_map.mpr ⟨x, hm, rfl⟩)]
  · have hnm : x ∉ L := fun hm => h (List.contains_iff_mem.mpr hm)
    have hnm2 : x * c ∉ L.map (· * c) := by
      intro hm
      obtain ⟨y, hy, ey⟩ := List.mem_map.mp hm
      exact hnm (eq_of_mul_r hc ey ▸ hy)
    have hf : L.contains x = false := Bool.eq_false_iff.mpr h
    have hf2 : (L.map (· * c)).contains (x * c) = false :=
      Bool.eq_false_iff.mpr (fun hc' => hnm2 (List.contains_iff_mem.mp hc'))
    rw [hf, hf2]
private theorem sum_map_mul (L : List Int) (c : Int) : (L.map (· * c)).sum = L.sum * c := by
  induction L with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, ih, Int.add_mul]
private theorem map_mul_comm (L : List Int) (c q : Int) :
    (L.map (· * c)).map (· * q) = (L.map (· * q)).map (· * c) := by
  induction L with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, ih]
    rw [Int.mul_right_comm a c q]
private theorem map_mul_sq (L : List Int) (c q : Int) :
    (L.map (· * c)).map (· * (q * c)) = (L.map (· * q)).map (· * (c * c)) := by
  induction L with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, ih]
    rw [Int.mul_assoc a c (q * c), Int.mul_assoc a q (c * c), Int.mul_left_comm c q c]
private theorem any_map_eq {L : List Int} {f g : Int → Bool} {c : Int}
    (h : ∀ x, f (x * c) = g x) : (L.map (· * c)).any f = L.any g := by
  induction L with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.any_cons, h a, ih]
private theorem all_map_eq {L : List Int} {f g : Int → Bool} {c : Int}
    (h : ∀ x, f (x * c) = g x) : (L.map (· * c)).all f = L.all g := by
  induction L with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.all_cons, h a, ih]
private theorem filter_map_mul (L : List Int) (R : List Int) (c : Int) (hc : c ≠ 0) :
    (L.map (· * c)).filter (fun t => !(R.map (· * c)).contains t) =
    (L.filter (fun t => !(R.contains t))).map (· * c) := by
  rw [List.filter_map]
  exact congrArg (List.map (· * c)) (List.filter_congr fun x _ => by
    simp only [Function.comp_apply, contains_map_mul hc])
private theorem map_sub_r_mul (H : List Int) (e c : Int) :
    (H.map (· * c)).map (e * c - ·) = (H.map (e - ·)).map (· * c) := by
  induction H with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, ih, sub_mul_l]
private theorem map_sub_l_mul (H : List Int) (e c : Int) :
    (H.map (· * c)).map (· - e * c) = (H.map (· - e)).map (· * c) := by
  induction H with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, ih, sub_mul_l]
private theorem emod_mul_zero_iff {a g c : Int} (hc : c ≠ 0) :
    ((a * c) % (g * c) = 0) ↔ (a % g = 0) := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero h
    have hsub : a * c = (g * k) * c := by
      rw [hk, Int.mul_right_comm g c k]
    exact Int.emod_eq_zero_of_dvd ⟨k, eq_of_mul_r hc hsub⟩
  · intro h
    obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero h
    have hsub : a * c = (g * c) * k := by
      rw [hk, Int.mul_right_comm g k c]
    exact Int.emod_eq_zero_of_dvd ⟨k, hsub⟩
theorem modOK_scale (g l c t : Int) (Z : List Int) (hc : c ≠ 0) :
    modOK (g * c) (l * c) (Z.map (· * c)) (t * c) = modOK g l Z t := by
  unfold modOK
  have h1 : ∀ j : Int, (((Z.map (· * c)).sum + l * c - j * (t * c)) % (g * c) == 0) =
      ((Z.sum + l - j * t) % g == 0) := by
    intro j
    have heq : (Z.map (· * c)).sum + l * c - j * (t * c) = (Z.sum + l - j * t) * c := by
      rw [sum_map_mul, add_mul_l, ← Int.mul_assoc j t c, sub_mul_l]
    rw [heq]
    by_cases hp : (Z.sum + l - j * t) % g = 0
    · have hp2 : ((Z.sum + l - j * t) * c) % (g * c) = 0 := (emod_mul_zero_iff hc).mpr hp
      simp [hp, hp2]
    · have hp2 : ((Z.sum + l - j * t) * c) % (g * c) ≠ 0 :=
        fun e => hp ((emod_mul_zero_iff hc).mp e)
      simp [hp, hp2]
  simp only [List.any_cons, List.any_nil, h1]
theorem lastP_scale (k : Hand) (a b g l e s c w : Int) (Z R T : List Int) (hc : c ≠ 0) :
    lastP k a b (g*c) (l*c) (e*c) (s*c) (Z.map (·*c)) (R.map (·*c)) (T.map (·*c)) (w*c) =
    lastP k a b g l e s Z R T w := by
  unfold lastP
  have hcc : c * c ≠ 0 := Int.mul_ne_zero hc hc
  have hlhs : (e * c - g * c * k.x) * (w * c + l * c) * (b - a) =
      ((e - g * k.x) * (w + l) * (b - a)) * (c * c) := by
    rw [Int.mul_right_comm g c k.x, sub_mul_l, add_mul_l]
    rw [Int.mul_assoc (e - g * k.x) c ((w + l) * c)]
    rw [Int.mul_left_comm c (w + l) c]
    rw [← Int.mul_assoc (e - g * k.x) (w + l) (c * c)]
    rw [Int.mul_right_comm ((e - g * k.x) * (w + l)) (c * c) (b - a)]
  have hrhs : (k.x - k.y) * (g * c * a - s * c - w * c) * (g * c * b - s * c + l * c) =
      ((k.x - k.y) * (g * a - s - w) * (g * b - s + l)) * (c * c) := by
    rw [Int.mul_right_comm g c a, Int.mul_right_comm g c b]
    rw [sub_mul_l, sub_mul_l, sub_mul_l, add_mul_l]
    rw [Int.mul_assoc (k.x - k.y) ((g * a - s - w) * c) ((g * b - s + l) * c)]
    rw [Int.mul_assoc (g * a - s - w) c ((g * b - s + l) * c)]
    rw [Int.mul_left_comm c (g * b - s + l) c]
    rw [← Int.mul_assoc (g * a - s - w) (g * b - s + l) (c * c)]
    rw [← Int.mul_assoc (k.x - k.y) ((g * a - s - w) * (g * b - s + l)) (c * c)]
    rw [← Int.mul_assoc (k.x - k.y) (g * a - s - w) (g * b - s + l)]
  have hd : (Z.map (· * c)).sum + w * c + l * c = (Z.sum + w + l) * c := by
    rw [sum_map_mul, add_mul_l, add_mul_l]
  have hsing : (w * c :: Z.map (· * c)).filter (fun t => !(R.map (· * c)).contains t) =
      ((w :: Z).filter (fun t => !(R.contains t))).map (· * c) := by
    have : w * c :: Z.map (· * c) = (w :: Z).map (· * c) := rfl
    rw [this, filter_map_mul (w :: Z) R c hc]
  have hconsT : (0 : Int) :: T.map (· * c) = (0 :: T).map (· * c) := by
    simp only [List.map_cons, Int.zero_mul]
  dsimp only
  rw [hlhs, hrhs, beq_mul_r hcc, hd, hsing, hconsT]
  congr 1
  · congr 1
    apply all_map_eq
    intro t
    have hdt : (Z.sum + w + l) * c - 2 * (t * c) = (Z.sum + w + l - 2 * t) * c := by
      rw [← Int.mul_assoc 2 t c, sub_mul_l]
    rw [hdt, contains_map_mul hc]
  · apply all_map_eq
    intro x
    apply all_map_eq
    intro y
    rw [sub_mul_l, contains_map_mul hc]
theorem extendP_scale (k : Hand) (a b g l s c e : Int) (Z H R D : List Int) (hc : c ≠ 0) :
    extendP k a b (g*c) (l*c) (s*c) (Z.map (·*c)) (H.map (·*c)) (R.map (·*c)) (D.map (·*c)) (e*c) =
    extendP k a b g l s Z H R D e := by
  unfold extendP
  dsimp only
  have h1 : (H.map (· * c)).contains (e * c) = H.contains e := contains_map_mul hc
  have h2 : (H.map (· * c)).any (fun i => (D.map (· * c)).contains (e * c - i) ||
      (H.map (· * c)).contains (2 * (e * c) - i)) =
      H.any (fun i => D.contains (e - i) || H.contains (2 * e - i)) := by
    apply any_map_eq
    intro i
    rw [sub_mul_l, ← Int.mul_assoc 2 e c, sub_mul_l, contains_map_mul hc, contains_map_mul hc]
  have h3 : (Z.map (· * c)).all (fun t => (D.map (· * c)).contains t ||
      (H.map (· * c)).contains (e * c + t) || (H.map (· * c)).contains (e * c - t)) =
      Z.all (fun t => D.contains t || H.contains (e + t) || H.contains (e - t)) := by
    apply all_map_eq
    intro t
    rw [add_mul_l, sub_mul_l, contains_map_mul hc, contains_map_mul hc, contains_map_mul hc]
  have hT : D.map (· * c) ++ (H.map (· * c)).map (e * c - ·) ++ (H.map (· * c)).map (· - e * c) =
      (D ++ H.map (e - ·) ++ H.map (· - e)).map (· * c) := by
    rw [map_sub_r_mul, map_sub_l_mul, List.map_append, List.map_append]
  rw [h1, h2, h3, hT]
  congr 1
  apply any_map_eq
  intro w
  exact lastP_scale k a b g l e s c w Z R (D ++ H.map (e - ·) ++ H.map (· - e)) hc
theorem refreshP_scale (k : Hand) (a b g l s c q r : Int) (Z H R D : List Int) (hc : c ≠ 0) :
    refreshP k a b (g*c) (l*c) (s*c) (Z.map (·*c)) (H.map (·*c)) (R.map (·*c)) (D.map (·*c)) q (r*c) =
    refreshP k a b g l s Z H R D q r := by
  unfold refreshP
  rw [Int.mul_right_comm g c q, Int.mul_right_comm l c q, Int.mul_right_comm s c q]
  rw [map_mul_comm Z c q, map_mul_comm H c q, map_mul_comm R c q, map_mul_comm D c q]
  rw [extendP_scale k a b (g*q) (l*q) (s*q) c r (Z.map (·*q)) (H.map (·*q)) (R.map (·*q)) (D.map (·*q)) hc]
theorem refreshP_scale_sq (k : Hand) (a b g l s c q r : Int) (Z H R D : List Int) (hc : c ≠ 0) :
    refreshP k a b (g*c) (l*c) (s*c) (Z.map (·*c)) (H.map (·*c)) (R.map (·*c)) (D.map (·*c)) (q*c) (r*(c*c)) =
    refreshP k a b g l s Z H R D q r := by
  unfold refreshP
  have hcc : c * c ≠ 0 := Int.mul_ne_zero hc hc
  have hq : (q * c != 0) = (q != 0) := by
    have h := bne_mul_r (x := q) (y := 0) hc
    rwa [Int.zero_mul] at h
  have hm (x : Int) : x * c * (q * c) = x * q * (c * c) := by
    rw [Int.mul_assoc x c (q * c), Int.mul_assoc x q (c * c), Int.mul_left_comm c q c]
  rw [hq, hm g, hm l, hm s]
  rw [map_mul_sq Z c q, map_mul_sq H c q, map_mul_sq R c q, map_mul_sq D c q]
  rw [extendP_scale k a b (g*q) (l*q) (s*q) (c*c) r (Z.map (·*q)) (H.map (·*q)) (R.map (·*q)) (D.map (·*q)) hcc]
theorem tryCoreP_scale (k : Hand) (a b g l s c w : Int) (Z H R D : List Int) (hc : c ≠ 0) :
    tryCoreP k a b (g*c) (l*c) (s*c) (Z.map (·*c)) (H.map (·*c)) (R.map (·*c)) (D.map (·*c)) (w*c) =
    tryCoreP k a b g l s Z H R D w := by
  unfold tryCoreP
  dsimp only
  have hq : (w * c + l * c) * (b - a) = ((w + l) * (b - a)) * c := by
    rw [add_mul_l, Int.mul_right_comm (w + l) c (b - a)]
  have hr : g * c * k.x * (((w + l) * (b - a)) * c) +
      (k.x - k.y) * (g * c * a - s * c - w * c) * (g * c * b - s * c + l * c) =
      (g * k.x * ((w + l) * (b - a)) +
      (k.x - k.y) * (g * a - s - w) * (g * b - s + l)) * (c * c) := by
    have t1 : g * c * k.x * (((w + l) * (b - a)) * c) =
        (g * k.x * ((w + l) * (b - a))) * (c * c) := by
      rw [Int.mul_right_comm g c k.x]
      rw [Int.mul_assoc (g * k.x) c (((w + l) * (b - a)) * c)]
      rw [Int.mul_left_comm c ((w + l) * (b - a)) c]
      rw [← Int.mul_assoc (g * k.x) ((w + l) * (b - a)) (c * c)]
    have t2 : (k.x - k.y) * (g * c * a - s * c - w * c) * (g * c * b - s * c + l * c) =
        ((k.x - k.y) * (g * a - s - w) * (g * b - s + l)) * (c * c) := by
      rw [Int.mul_right_comm g c a, Int.mul_right_comm g c b]
      rw [sub_mul_l, sub_mul_l, sub_mul_l, add_mul_l]
      rw [Int.mul_assoc (k.x - k.y) ((g * a - s - w) * c) ((g * b - s + l) * c)]
      rw [Int.mul_assoc (g * a - s - w) c ((g * b - s + l) * c)]
      rw [Int.mul_left_comm c (g * b - s + l) c]
      rw [← Int.mul_assoc (g * a - s - w) (g * b - s + l) (c * c)]
      rw [← Int.mul_assoc (k.x - k.y) ((g * a - s - w) * (g * b - s + l)) (c * c)]
      rw [← Int.mul_assoc (k.x - k.y) (g * a - s - w) (g * b - s + l)]
    rw [t1, t2, add_mul_l]
  rw [hq, hr]
  exact refreshP_scale_sq k a b g l s c ((w + l) * (b - a))
    (g * k.x * ((w + l) * (b - a)) + (k.x - k.y) * (g * a - s - w) * (g * b - s + l)) Z H R D hc
theorem tryContactP_scale (k : Hand) (a b g l s c t : Int) (Z H R D : List Int) (hc : c ≠ 0) :
    tryContactP k a b (g*c) (l*c) (s*c) (Z.map (·*c)) (H.map (·*c)) (R.map (·*c)) (D.map (·*c)) (t*c) =
    tryContactP k a b g l s Z H R D t := by
  unfold tryContactP
  dsimp only
  have hJ : (Z.map (· * c)).sum + l * c - 2 * (t * c) = (Z.sum + l - 2 * t) * c := by
    rw [sum_map_mul, add_mul_l, ← Int.mul_assoc 2 t c, sub_mul_l]
  have hconsD : (0 : Int) :: D.map (· * c) = (0 :: D).map (· * c) := by
    simp only [List.map_cons, Int.zero_mul]
  rw [hJ, hconsD, contains_map_mul hc, contains_map_mul hc]
  congr 1
  apply any_map_eq
  intro i
  congr 1
  · apply any_map_eq
    intro j
    rw [add_mul_l, sub_mul_l, add_mul_l, sub_mul_l]
    rw [refreshP_scale k a b g l s c 1 (i + j - (Z.sum + l - 2 * t)) Z H R D hc]
    rw [refreshP_scale k a b g l s c 1 (i + (Z.sum + l - 2 * t) - j) Z H R D hc]
  · apply any_map_eq
    intro j
    rw [add_mul_l, sub_mul_l, add_mul_l]
    rw [refreshP_scale k a b g l s c 2 (i + j - (Z.sum + l - 2 * t)) Z H R D hc]
    rw [refreshP_scale k a b g l s c 2 (i + j + (Z.sum + l - 2 * t)) Z H R D hc]
theorem escapesP_scale (k : Hand) (a b g l s c : Int) (Z H R D : List Int) (hc : c ≠ 0) :
    escapesP k a b (g*c) (l*c) (s*c) (Z.map (·*c)) (H.map (·*c)) (R.map (·*c)) (D.map (·*c)) =
    escapesP k a b g l s Z H R D := by
  unfold escapesP
  rw [any_map_eq (fun w => tryCoreP_scale k a b g l s c w Z H R D hc)]
  rw [all_map_eq (fun t => tryContactP_scale k a b g l s c t Z H R D hc)]
theorem witnessP_scale (k : Hand) (a b g l s c t : Int) (Z H R D : List Int) (hc : c ≠ 0) :
    witnessP k a b (g*c) (l*c) (s*c) (Z.map (·*c)) (H.map (·*c)) (R.map (·*c)) (D.map (·*c)) (t*c) =
    witnessP k a b g l s Z H R D t := by
  unfold witnessP
  rw [contains_map_mul hc, contains_map_mul hc, modOK_scale g l c t Z hc]
  congr 1
  congr 1
  apply any_map_eq
  intro i
  rw [add_mul_l, sub_mul_l]
  rw [extendP_scale k a b g l s c (i + t) Z H R D hc]
  rw [extendP_scale k a b g l s c (i - t) Z H R D hc]
theorem validP_scale (k : Hand) (a b g p s c : Int) (F H R D : List Int) (hc : c ≠ 0) :
    validP k a b (g*c) (p*c) (s*c) (F.map (·*c)) (H.map (·*c)) (R.map (·*c)) (D.map (·*c)) =
    validP k a b g p s F H R D := by
  unfold validP
  dsimp only
  have hZ : (F.map (· * c)).map (· - s * c) = (F.map (· - s)).map (· * c) :=
    map_sub_l_mul F s c
  have hl : s * c - p * c = (s - p) * c := sub_mul_l s p c
  rw [hZ, hl]
  have hne : ((s - p) * c != 0) = (s - p != 0) := by
    have h := bne_mul_r (x := s - p) (y := 0) hc
    rwa [Int.zero_mul] at h
  have hzc : ((F.map (· - s)).map (· * c)).contains 0 = (F.map (· - s)).contains 0 := by
    have h := contains_map_mul (L := F.map (· - s)) (x := 0) hc
    rwa [Int.zero_mul] at h
  have hw : ((F.map (· - s)).map (· * c)).all
      (witnessP k a b (g*c) ((s-p)*c) (s*c) ((F.map (·-s)).map (·*c)) (H.map (·*c)) (R.map (·*c)) (D.map (·*c))) =
      (F.map (· - s)).all
      (witnessP k a b g (s-p) s (F.map (·-s)) H R D) := by
    apply all_map_eq
    intro t
    exact witnessP_scale k a b g (s - p) s c t (F.map (· - s)) H R D hc
  have hallD : ((F.map (· - s)).map (· * c)).all (D.map (· * c)).contains =
      (F.map (· - s)).all D.contains := by
    apply all_map_eq
    intro t
    exact contains_map_mul hc
  rw [hne, hzc, hw, hallD, escapesP_scale k a b g (s-p) s c (F.map (·-s)) H R D hc]
end Second.Five.Reflect
namespace Second.Five.EscFast
open Second.Sparse
def B34 : Board := ⟨⟨-3,0,1,2,3⟩,[-3,-2,-1,1,2,3],[-6,-5,-4,-3,-2,-1,1,2,3,4,5,6]⟩
def B22 : Board := ⟨⟨-2,0,1,2,5⟩,[-4,-3,-2,-1,1,2,3,4],[-7,-5,-4,-3,-2,-1,1,2,3,4,5,7]⟩
def B23 : Board := ⟨⟨-4,-2,0,1,4⟩,[-4,-3,-2,2,3,4],[-8,-6,-5,-4,-3,-2,-1,1,2,3,4,5,6,8]⟩
def B14 : Board := ⟨⟨-4,-2,0,1,2⟩,[-4,-2,-1,1,2,4],[-6,-5,-4,-3,-2,-1,1,2,3,4,5,6]⟩
def valid (k : Hand) (a b g p s : Int) (F H R D : List Int) :=
  let Z := F.map (· - s)
  Fast.valid k a b g p s F H R D &&
    (!(Z.all D.contains) || escapes k a b g (s-p) s Z H R D)
def offsets (m : Bool) (k : Hand) (a b g p u v : Int) (F H R D : List Int) :=
  if m then
    if H.contains u then
      H.contains v || R.any (fun r => valid k a b g p (v-r) F H R D)
    else R.any fun r =>
      (H.contains v || R.contains (v-(u-r))) && valid k a b g p (u-r) F H R D
  else valid k a b g p 0 F H R D
def check (B : Board) (m : Bool) (k : Hand) (a b c : Int) :=
  let d := den (mark k) a b c
  let n := num (mark k) a b c
  let i := bot k a b d n k.u
  let j := bot k a b d n k.v
  let g := d*i*j
  let u := top k a b d n k.u*d*j
  let v := top k a b d n k.v*d*i
  let F := [a*g,b*g,c*g,u,v]
  g != 0 && offsets m k a b g (n*i*j) u v F ((group B.h).map (· * g))
    (B.r.map (· * g)) (B.t.map (· * g))
def options (B : Board) (m : Bool) := if m then group B.h else B.r
def solve (B : Board) (m : Bool) (k : Hand) :=
  let P := options B m
  P.any fun a => P.any fun b => a != b &&
    P.any fun c => a != c && b != c && check B m k a b c
def search (B : Board) :=
  (selections B.h).any fun k => solve B false k || solve B true k
end Second.Five.EscFast
namespace Second.Five
private theorem eq_of_mul_r {x y c : Int} (hc : c ≠ 0) (h : x * c = y * c) : x = y := by
  exact Int.eq_of_mul_eq_mul_right hc h
private theorem beq_mul_r {x y c : Int} (hc : c ≠ 0) : (x * c == y * c) = (x == y) := by
  by_cases h : x = y
  · rw [h]
    simp
  · have h2 : x * c ≠ y * c := fun e => h (eq_of_mul_r hc e)
    simp [h, h2]
private theorem bne_mul_r {x y c : Int} (hc : c ≠ 0) : (x * c != y * c) = (x != y) := by
  simp only [bne, beq_mul_r hc]
private theorem contains_map_mul {L : List Int} {x c : Int} (hc : c ≠ 0) :
    (L.map (· * c)).contains (x * c) = L.contains x := by
  by_cases h : L.contains x = true
  · have hm : x ∈ L := List.contains_iff_mem.mp h
    rw [h, List.contains_iff_mem.mpr (List.mem_map.mpr ⟨x, hm, rfl⟩)]
  · have hnm : x ∉ L := fun hm => h (List.contains_iff_mem.mpr hm)
    have hnm2 : x * c ∉ L.map (· * c) := by
      intro hm
      obtain ⟨y, hy, ey⟩ := List.mem_map.mp hm
      exact hnm (eq_of_mul_r hc ey ▸ hy)
    have hf : L.contains x = false := Bool.eq_false_iff.mpr h
    have hf2 : (L.map (· * c)).contains (x * c) = false :=
      Bool.eq_false_iff.mpr (fun hc' => hnm2 (List.contains_iff_mem.mp hc'))
    rw [hf, hf2]
private theorem sum_map_mul (L : List Int) (c : Int) : (L.map (· * c)).sum = L.sum * c := by
  induction L with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, ih, Int.add_mul]
private theorem map_mul_comm (L : List Int) (c q : Int) :
    (L.map (· * c)).map (· * q) = (L.map (· * q)).map (· * c) := by
  induction L with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, ih]
    rw [Int.mul_right_comm a c q]
private theorem map_mul_sq (L : List Int) (c q : Int) :
    (L.map (· * c)).map (· * (q * c)) = (L.map (· * q)).map (· * (c * c)) := by
  induction L with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, ih]
    rw [Int.mul_assoc a c (q * c), Int.mul_assoc a q (c * c), Int.mul_left_comm c q c]
private theorem any_map_eq {L : List Int} {f : Int → Bool} {g : Int → Bool} {c : Int}
    (h : ∀ x, f (x * c) = g x) : (L.map (· * c)).any f = L.any g := by
  induction L with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.any_cons, h a, ih]
private theorem all_map_eq {L : List Int} {f : Int → Bool} {g : Int → Bool} {c : Int}
    (h : ∀ x, f (x * c) = g x) : (L.map (· * c)).all f = L.all g := by
  induction L with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.all_cons, h a, ih]
private theorem sub_mul_l (a b c : Int) : a * c - b * c = (a - b) * c := (Int.sub_mul a b c).symm
private theorem add_mul_l (a b c : Int) : a * c + b * c = (a + b) * c := (Int.add_mul a b c).symm
theorem last_scale (k : Hand) (a b g l e s c w : Int) (Z R T : List Int) (hc : c ≠ 0) :
    last k a b (g*c) (l*c) (e*c) (s*c) (Z.map (·*c)) (R.map (·*c)) (T.map (·*c)) (w*c) =
    last k a b g l e s Z R T w := by
  unfold last
  have hcc : c * c ≠ 0 := Int.mul_ne_zero hc hc
  have hlhs : (e * c - g * c * k.x) * (w * c + l * c) * (b - a) =
      ((e - g * k.x) * (w + l) * (b - a)) * (c * c) := by
    rw [Int.mul_right_comm g c k.x, sub_mul_l, add_mul_l]
    rw [Int.mul_assoc (e - g * k.x) c ((w + l) * c)]
    rw [Int.mul_left_comm c (w + l) c]
    rw [← Int.mul_assoc (e - g * k.x) (w + l) (c * c)]
    rw [Int.mul_right_comm ((e - g * k.x) * (w + l)) (c * c) (b - a)]
  have hrhs : (k.x - k.y) * (g * c * a - s * c - w * c) * (g * c * b - s * c + l * c) =
      ((k.x - k.y) * (g * a - s - w) * (g * b - s + l)) * (c * c) := by
    rw [Int.mul_right_comm g c a, Int.mul_right_comm g c b]
    rw [sub_mul_l, sub_mul_l, sub_mul_l, add_mul_l]
    rw [Int.mul_assoc (k.x - k.y) ((g * a - s - w) * c) ((g * b - s + l) * c)]
    rw [Int.mul_assoc (g * a - s - w) c ((g * b - s + l) * c)]
    rw [Int.mul_left_comm c (g * b - s + l) c]
    rw [← Int.mul_assoc (g * a - s - w) (g * b - s + l) (c * c)]
    rw [← Int.mul_assoc (k.x - k.y) ((g * a - s - w) * (g * b - s + l)) (c * c)]
    rw [← Int.mul_assoc (k.x - k.y) (g * a - s - w) (g * b - s + l)]
  have hd : (Z.map (· * c)).sum + w * c + l * c = (Z.sum + w + l) * c := by
    rw [sum_map_mul, add_mul_l, add_mul_l]
  have hconsZ : w * c :: Z.map (· * c) = (w :: Z).map (· * c) := rfl
  have hconsT : (0 : Int) :: T.map (· * c) = (0 :: T).map (· * c) := by
    simp only [List.map_cons, Int.zero_mul]
  dsimp only
  rw [hlhs, hrhs, beq_mul_r hcc, hd, hconsZ, hconsT]
  congr 1
  apply all_map_eq
  intro t
  have hdt : (Z.sum + w + l) * c - 2 * (t * c) = (Z.sum + w + l - 2 * t) * c := by
    rw [← Int.mul_assoc 2 t c, sub_mul_l]
  rw [hdt, contains_map_mul hc, contains_map_mul hc]
private theorem map_sub_r_mul (H : List Int) (e c : Int) :
    (H.map (· * c)).map (e * c - ·) = (H.map (e - ·)).map (· * c) := by
  induction H with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, ih, sub_mul_l]
private theorem map_sub_l_mul (H : List Int) (e c : Int) :
    (H.map (· * c)).map (· - e * c) = (H.map (· - e)).map (· * c) := by
  induction H with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, ih, sub_mul_l]
theorem extend_scale (k : Hand) (a b g l s c e : Int) (Z H R D : List Int) (hc : c ≠ 0) :
    extend k a b (g*c) (l*c) (s*c) (Z.map (·*c)) (H.map (·*c)) (R.map (·*c)) (D.map (·*c)) (e*c) =
    extend k a b g l s Z H R D e := by
  unfold extend
  dsimp only
  have h1 : (H.map (· * c)).contains (e * c) = H.contains e := contains_map_mul hc
  have h2 : (H.map (· * c)).any (fun i => (D.map (· * c)).contains (e * c - i) ||
      (H.map (· * c)).contains (2 * (e * c) - i)) =
      H.any (fun i => D.contains (e - i) || H.contains (2 * e - i)) := by
    apply any_map_eq
    intro i
    rw [sub_mul_l, ← Int.mul_assoc 2 e c, sub_mul_l, contains_map_mul hc, contains_map_mul hc]
  have h3 : (Z.map (· * c)).all (fun t => (D.map (· * c)).contains t ||
      (H.map (· * c)).contains (e * c + t) || (H.map (· * c)).contains (e * c - t)) =
      Z.all (fun t => D.contains t || H.contains (e + t) || H.contains (e - t)) := by
    apply all_map_eq
    intro t
    rw [add_mul_l, sub_mul_l, contains_map_mul hc, contains_map_mul hc, contains_map_mul hc]
  have hT : D.map (· * c) ++ (H.map (· * c)).map (e * c - ·) ++ (H.map (· * c)).map (· - e * c) =
      (D ++ H.map (e - ·) ++ H.map (· - e)).map (· * c) := by
    rw [map_sub_r_mul, map_sub_l_mul, List.map_append, List.map_append]
  rw [h1, h2, h3, hT]
  congr 1
  apply any_map_eq
  intro w
  exact last_scale k a b g l e s c w Z R (D ++ H.map (e - ·) ++ H.map (· - e)) hc
theorem refresh_scale (k : Hand) (a b g l s c q r : Int) (Z H R D : List Int) (hc : c ≠ 0) :
    refresh k a b (g*c) (l*c) (s*c) (Z.map (·*c)) (H.map (·*c)) (R.map (·*c)) (D.map (·*c)) q (r*c) =
    refresh k a b g l s Z H R D q r := by
  unfold refresh
  rw [Int.mul_right_comm g c q, Int.mul_right_comm l c q, Int.mul_right_comm s c q]
  rw [map_mul_comm Z c q, map_mul_comm H c q, map_mul_comm R c q, map_mul_comm D c q]
  rw [extend_scale k a b (g*q) (l*q) (s*q) c r (Z.map (·*q)) (H.map (·*q)) (R.map (·*q)) (D.map (·*q)) hc]
theorem refresh_scale_sq (k : Hand) (a b g l s c q r : Int) (Z H R D : List Int) (hc : c ≠ 0) :
    refresh k a b (g*c) (l*c) (s*c) (Z.map (·*c)) (H.map (·*c)) (R.map (·*c)) (D.map (·*c)) (q*c) (r*(c*c)) =
    refresh k a b g l s Z H R D q r := by
  unfold refresh
  have hcc : c * c ≠ 0 := Int.mul_ne_zero hc hc
  have hq : (q * c != 0) = (q != 0) := by
    have h := bne_mul_r (x := q) (y := 0) hc
    rwa [Int.zero_mul] at h
  have hm (x : Int) : x * c * (q * c) = x * q * (c * c) := by
    rw [Int.mul_assoc x c (q * c), Int.mul_assoc x q (c * c), Int.mul_left_comm c q c]
  rw [hq, hm g, hm l, hm s]
  rw [map_mul_sq Z c q, map_mul_sq H c q, map_mul_sq R c q, map_mul_sq D c q]
  rw [extend_scale k a b (g*q) (l*q) (s*q) (c*c) r (Z.map (·*q)) (H.map (·*q)) (R.map (·*q)) (D.map (·*q)) hcc]
theorem tryCore_scale (k : Hand) (a b g l s c w : Int) (Z H R D : List Int) (hc : c ≠ 0) :
    tryCore k a b (g*c) (l*c) (s*c) (Z.map (·*c)) (H.map (·*c)) (R.map (·*c)) (D.map (·*c)) (w*c) =
    tryCore k a b g l s Z H R D w := by
  unfold tryCore
  dsimp only
  have hq : (w * c + l * c) * (b - a) = ((w + l) * (b - a)) * c := by
    rw [add_mul_l, Int.mul_right_comm (w + l) c (b - a)]
  have hr : g * c * k.x * (((w + l) * (b - a)) * c) +
      (k.x - k.y) * (g * c * a - s * c - w * c) * (g * c * b - s * c + l * c) =
      (g * k.x * ((w + l) * (b - a)) +
      (k.x - k.y) * (g * a - s - w) * (g * b - s + l)) * (c * c) := by
    have t1 : g * c * k.x * (((w + l) * (b - a)) * c) =
        (g * k.x * ((w + l) * (b - a))) * (c * c) := by
      rw [Int.mul_right_comm g c k.x]
      rw [Int.mul_assoc (g * k.x) c (((w + l) * (b - a)) * c)]
      rw [Int.mul_left_comm c ((w + l) * (b - a)) c]
      rw [← Int.mul_assoc (g * k.x) ((w + l) * (b - a)) (c * c)]
    have t2 : (k.x - k.y) * (g * c * a - s * c - w * c) * (g * c * b - s * c + l * c) =
        ((k.x - k.y) * (g * a - s - w) * (g * b - s + l)) * (c * c) := by
      rw [Int.mul_right_comm g c a, Int.mul_right_comm g c b]
      rw [sub_mul_l, sub_mul_l, sub_mul_l, add_mul_l]
      rw [Int.mul_assoc (k.x - k.y) ((g * a - s - w) * c) ((g * b - s + l) * c)]
      rw [Int.mul_assoc (g * a - s - w) c ((g * b - s + l) * c)]
      rw [Int.mul_left_comm c (g * b - s + l) c]
      rw [← Int.mul_assoc (g * a - s - w) (g * b - s + l) (c * c)]
      rw [← Int.mul_assoc (k.x - k.y) ((g * a - s - w) * (g * b - s + l)) (c * c)]
      rw [← Int.mul_assoc (k.x - k.y) (g * a - s - w) (g * b - s + l)]
    rw [t1, t2, add_mul_l]
  rw [hq, hr]
  exact refresh_scale_sq k a b g l s c ((w + l) * (b - a))
    (g * k.x * ((w + l) * (b - a)) + (k.x - k.y) * (g * a - s - w) * (g * b - s + l)) Z H R D hc
theorem tryContact_scale (k : Hand) (a b g l s c t : Int) (Z H R D : List Int) (hc : c ≠ 0) :
    tryContact k a b (g*c) (l*c) (s*c) (Z.map (·*c)) (H.map (·*c)) (R.map (·*c)) (D.map (·*c)) (t*c) =
    tryContact k a b g l s Z H R D t := by
  unfold tryContact
  dsimp only
  have hJ : (Z.map (· * c)).sum + l * c - 2 * (t * c) = (Z.sum + l - 2 * t) * c := by
    rw [sum_map_mul, add_mul_l, ← Int.mul_assoc 2 t c, sub_mul_l]
  have hconsD : (0 : Int) :: D.map (· * c) = (0 :: D).map (· * c) := by
    simp only [List.map_cons, Int.zero_mul]
  rw [hJ, hconsD, contains_map_mul hc, contains_map_mul hc]
  congr 1
  apply any_map_eq
  intro i
  congr 1
  · apply any_map_eq
    intro j
    rw [add_mul_l, sub_mul_l, add_mul_l, sub_mul_l]
    rw [refresh_scale k a b g l s c 1 (i + j - (Z.sum + l - 2 * t)) Z H R D hc]
    rw [refresh_scale k a b g l s c 1 (i + (Z.sum + l - 2 * t) - j) Z H R D hc]
  · apply any_map_eq
    intro j
    rw [add_mul_l, sub_mul_l, add_mul_l]
    rw [refresh_scale k a b g l s c 2 (i + j - (Z.sum + l - 2 * t)) Z H R D hc]
    rw [refresh_scale k a b g l s c 2 (i + j + (Z.sum + l - 2 * t)) Z H R D hc]
theorem escapes_scale (k : Hand) (a b g l s c : Int) (Z H R D : List Int) (hc : c ≠ 0) :
    escapes k a b (g*c) (l*c) (s*c) (Z.map (·*c)) (H.map (·*c)) (R.map (·*c)) (D.map (·*c)) =
    escapes k a b g l s Z H R D := by
  unfold escapes
  rw [any_map_eq (fun w => tryCore_scale k a b g l s c w Z H R D hc)]
  rw [all_map_eq (fun t => tryContact_scale k a b g l s c t Z H R D hc)]
end Second.Five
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
namespace Second.Quad
theorem gap {K L a b f g : ℝ} (u : a*(f+L)=K*f) (v : b*(g+L)=K*g) :
    (a-b)*(f+L)*(g+L) = K*L*(f-g) := by
  linear_combination (g+L)*u-(f+L)*v
end Second.Quad
namespace Second.Five
open Second.Sparse
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 5000 in
def Has (T : List ℤ) (r : ℝ) := ∃ i ∈ T, (i:ℝ)=r
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 5000 in
def Grid (B : Board) (e r : ℝ) := r=e ∨ Has (group B.h) r
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 5000 in
def labels (k : Hand) (f : ℝ → ℝ) := [f k.x,f k.y,f k.z,f k.u,f k.v]
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 5000 in
def InHand (B : Board) (k : Hand) : Prop :=
  k.x ∈ group B.h ∧ k.y ∈ group B.h ∧ k.z ∈ group B.h ∧ k.u ∈ group B.h ∧
  k.v ∈ group B.h ∧ k.x ≠ k.y ∧ k.x ≠ k.z ∧ k.y ≠ k.z
structure Source (B : Board) (e A δ m K L : ℝ) (f : ℝ → ℝ) : Prop where
  ln : L ≠ 0
  miss : ¬ Has (group B.h) e
  apart : ∀ i ∈ group B.h, ¬ Has B.t (e-i) ∧ ¬ Has (group B.h) (2*e-i)
  diffs : ∀ i ∈ group B.h, ∀ j ∈ group B.h, i ≠ j → i-j ∈ B.t
  hands : ∀ k ∈ selections B.h, InHand B k
  inj : ∀ i, Grid B e i → ∀ j, Grid B e j → f i=f j → i=j
  coh : ∀ i, Grid B e i → (m+i)*(f i+L)=K*f i
  clean : ∀ i, Grid B e i → f i ≠ 0 ∧ f i+L ≠ 0
  internal : ∀ i, Grid B e i → Has B.t (f i) ∨ Has (group B.h) (e+f i) ∨ Has (group B.h) (e-f i)
  contacts : ∀ i, Grid B e i → ¬ Has B.r (f i) →
    Grid B e (A+f i) ∧ Grid B e (A+δ-f i)
  balance : ∀ k ∈ selections B.h, (labels k f).sum + f e + L = δ
variable {B : Board} {k : Hand} {a b c d n u v i j g p : ℤ} {f : ℝ → ℝ} {e A δ m K L M : ℝ}
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 5000 in
theorem core {q : ℤ} (h : q ∈ group B.h) : Grid B e q := .inr ⟨q,h,rfl⟩
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 5000 in
theorem Source.cross (G : Source B e A δ m K L f) (hk : k ∈ selections B.h)
    (ha : f k.x+M=(a:ℝ)) (hb : f k.y+M=(b:ℝ)) {t} (ht : Grid B e t) :
    (t-k.x)*(f t+L)*((b:ℝ)-a) =
      ((k.x:ℝ)-k.y)*((a:ℝ)-M-f t)*((b:ℝ)-M+L) := by
  obtain ⟨ix,iy,_⟩ := G.hands k hk
  rw [←ha,←hb]
  have X := G.coh _ (core ix)
  have Y := G.coh _ (core iy)
  have xz := Quad.gap X (G.coh _ ht)
  have xy := Quad.gap X Y
  apply mul_left_cancel₀ (G.clean _ (core ix)).2
  linear_combination (f k.x-f k.y)*xz - (f k.x-f t)*xy
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 5000 in
theorem Source.pole (G : Source B e A δ m K L f) (hk : k ∈ selections B.h)
    (ha : f k.x+M=(a:ℝ)) (hb : f k.y+M=(b:ℝ)) (hc : f k.z+M=(c:ℝ))
    (d0 : d=den (mark k) a b c) (n0 : n=num (mark k) a b c) :
    (d:ℝ)*(M-L)=n := by
  have h := G.cross hk ha hb (core (G.hands _ hk).2.2.1)
  rw [show f k.z=(c:ℝ)-M by linarith] at h
  rw [d0,n0]
  unfold den num mark
  push_cast
  linear_combination -h
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 5000 in
theorem pivot_ne (h : InHand B k) (ac : a ≠ c) (bc : b ≠ c)
    (d0 : d=den (mark k) a b c) (n0 : n=num (mark k) a b c)
    (r : (d:ℝ)*(M-L)=n) : d≠0 := by
  intro z
  have ze : n=0 := by rw [z,Int.cast_zero,zero_mul] at r;exact_mod_cast r.symm
  have bad : (k.x-k.y)*(c-a)*(b-c)=n-d*c := by rw [d0,n0];unfold den num mark;ring
  rw [z,ze,zero_mul,sub_zero] at bad
  exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr h.2.2.2.2.2.1) (sub_ne_zero.mpr ac.symm))
    (sub_ne_zero.mpr bc) bad
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 5000 in
theorem solve_row (G : Source B e A δ m K L f) (hk : k ∈ selections B.h)
    (ha : f k.x+M=(a:ℝ)) (hb : f k.y+M=(b:ℝ))
    (dn : d≠0) (r : (d:ℝ)*(M-L)=n) (hu : u ∈ group B.h) :
    bot k a b d n u ≠ 0 ∧
    (bot k a b d n u : ℝ)*(f u+M)=top k a b d n u := by
  have h : (bot k a b d n u : ℝ)*(f u+M)=top k a b d n u := by
    unfold bot top
    push_cast
    linear_combination (d:ℝ)*(G.cross hk ha hb (core hu)) +
      (((u:ℝ)-k.x)*((b:ℝ)-a)-((k.x:ℝ)-k.y)*((a:ℝ)-M-f u))*r
  refine ⟨?_,h⟩
  intro z
  have ze : top k a b d n u = 0 := by
    rw [z,Int.cast_zero,zero_mul] at h
    exact_mod_cast h.symm
  have bad : (k.x-k.y)*(a*d-n)*(b*d-n) =
      d*top k a b d n u - n*bot k a b d n u := by unfold top bot;ring
  rw [z,ze,mul_zero,mul_zero,sub_zero] at bad
  obtain ⟨ix,iy,_,_,_,ne,_⟩ := G.hands k hk
  have nz {w q : ℤ} (hw : w ∈ group B.h) (eq : f w+M=(q:ℝ)) : q*d-n ≠ 0 := by
    have dr : (d:ℝ) ≠ 0 := by exact_mod_cast dn
    have val : ((q:ℝ)*d-n)=(f w+L)*d := by rw [←r,←eq];ring
    have yes : (q:ℝ)*d-n ≠ 0 := val.symm ▸ mul_ne_zero (G.clean _ (core hw)).2 dr
    exact_mod_cast yes
  exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr ne) (nz ix ha)) (nz iy hb) bad
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 5000 in
def table (T : List ℤ) (g : ℤ) := T.map (· * g)
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 5000 in
def allD (H D : List ℤ) (r : ℤ) := D ++ (H.map (r - ·)) ++ (H.map (· - r))
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 5000 in
theorem scaled {T : List ℤ} {x : ℝ} (m : Has T x) (g : ℤ) :
    Has (table T g) (g*x) := by
  obtain ⟨t,ht,rfl⟩ := m
  exact ⟨t*g,List.mem_map.mpr ⟨_,ht,rfl⟩,by push_cast;ring⟩
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 5000 in
theorem unscaled {T : List ℤ} {x : ℝ} (h : Has (table T g) (g*x)) (ng : g ≠ 0) :
    Has T x := by
  obtain ⟨t,ht,eq⟩ := h
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ht
  push_cast at eq
  rw [mul_comm] at eq
  exact ⟨b,hb,mul_left_cancel₀ (by exact_mod_cast ng : (g:ℝ) ≠ 0) eq⟩
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 5000 in
theorem known {T : List ℤ} {x : ℝ} (h : Has T x) {t : ℤ} (eq : (t:ℝ)=x) : t ∈ T := by
  obtain ⟨a,ha,e⟩ := h
  have k : t=a := Int.cast_inj.mp (eq.trans e.symm)
  exact k.symm ▸ ha
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 5000 in
theorem has_delta (G : Source B e A δ m K L f)
    {r : ℤ} (er : (r:ℝ)=g*e) (t : ℝ)
    (h : Grid B e t) (out : ¬ Has B.r (f t)) :
    Has (0::allD (table (group B.h) g) (table B.t g) r) (g*(δ-2*f t)) := by
  obtain ⟨p,q⟩ := G.contacts t h out
  have raw : ∀ i ∈ group B.h, ∀ j ∈ group B.h, i ≠ j → i-j ∈ B.t := by
    exact G.diffs
  rcases p with x1|⟨i,hi,x1⟩ <;> rcases q with y1|⟨j,hj,y1⟩
  · exact ⟨0,List.mem_cons_self,by push_cast;linear_combination (g:ℝ)*(x1-y1)⟩
  · refine ⟨j*g-r,List.mem_cons_of_mem _ (List.mem_append_right _
      (List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨j,hj,rfl⟩,rfl⟩)),?_⟩
    push_cast
    linear_combination (g:ℝ)*(x1+y1) - er
  · refine ⟨r-i*g,List.mem_cons_of_mem _ (List.mem_append_left _
      (List.mem_append_right _ (List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨i,hi,rfl⟩,rfl⟩))),?_⟩
    push_cast
    linear_combination er - (g:ℝ)*(x1+y1)
  by_cases eq : j=i
  · subst j
    exact ⟨0,List.mem_cons_self,by push_cast;linear_combination (g:ℝ)*(y1-x1)⟩
  refine ⟨(j-i)*g,List.mem_cons_of_mem _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_map.mpr ⟨_,raw _ hj _ hi eq,rfl⟩))),?_⟩
  push_cast
  linear_combination (g:ℝ)*(y1-x1)
end
end Second.Five
namespace Second.Five
open Second.Sparse
open scoped Classical
noncomputable section
variable {B : Board} {k : Hand} {a b c d n u v i j g p l s r w : ℤ}
  {f : ℝ → ℝ} {e A δ m K L M : ℝ} {Z : List ℤ}
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5600 in
theorem and_eq {x y : Bool} : (x && y)=true ↔ x=true ∧ y=true := by rw [Bool.and_eq_true]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5600 in
theorem or_eq {x y : Bool} : (x || y)=true ↔ x=true ∨ y=true := by rw [Bool.or_eq_true]
structure Scale (B : Board) (k : Hand) (f : ℝ → ℝ)
    (M L : ℝ) (g a b l s : ℤ) (Z : List ℤ) : Prop where
  ng : g ≠ 0
  hk : k ∈ selections B.h
  ha : f k.x+M=(a:ℝ)
  hb : f k.y+M=(b:ℝ)
  hl : (l:ℝ)=g*L
  hs : (s:ℝ)=g*M
  each : ∀ z ∈ Z, ∃ i ∈ group B.h, (z:ℝ)=g*f i
  sum : (Z.sum:ℝ) = g*(labels k f).sum
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5600 in
theorem Scale.last_ok (G : Source B e A δ m K L f) (S : Scale B k f M L g a b l s Z)
    (er : (r:ℝ)=g*e) (ew : (w:ℝ)=g*f e) :
    last k a b g l r s Z (table B.r g) (allD (table (group B.h) g) (table B.t g) r) w = true := by
  have delta : (((Z.sum+w+l:ℤ):ℝ))=g*δ := by
    simp only [Int.cast_add]
    rw [ew,S.hl,S.sum,←G.balance k S.hk]
    ring
  apply Five.and_eq.mpr
  constructor
  · apply beq_iff_eq.mpr
    have h : ((r:ℝ)-g*k.x)*(w+(l:ℝ))*((b:ℝ)-a) =
        ((k.x:ℝ)-k.y)*((g:ℝ)*a-s-w)*((g:ℝ)*b-s+l) := by
      rw [er,ew,S.hl,S.hs]
      linear_combination ((g:ℝ)*g)*(G.cross S.hk S.ha S.hb (t:=e) (.inl rfl))
    exact_mod_cast h
  apply List.all_eq_true.mpr
  intro t ht
  have pick : ∃ y, Grid B e y ∧ (t:ℝ)=g*f y := by
    rcases List.mem_cons.mp ht with rfl|h
    · exact ⟨e,.inl rfl,ew⟩
    obtain ⟨i,hi,eq⟩ := S.each t h
    exact ⟨i,core hi,eq⟩
  obtain ⟨y,hy,eq⟩ := pick
  apply Five.or_eq.mpr
  by_cases hit : Has B.r (f y)
  · exact .inl (List.contains_iff_mem.mpr (known (scaled hit g) eq))
  apply Or.inr
  apply List.contains_iff_mem.mpr
  apply known (has_delta G er y hy hit)
  rw [Int.cast_sub,delta]
  push_cast
  rw [eq];ring
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5600 in
theorem Scale.extend_ok (G : Source B e A δ m K L f) (S : Scale B k f M L g a b l s Z)
    (er : (r:ℝ)=g*e) : extend k a b g l s Z (table (group B.h) g) (table B.r g) (table B.t g) r = true := by
  have off : r ∉ (table (group B.h) g) := fun h => G.miss (unscaled ⟨r,h,er⟩ S.ng)
  have clean : (((table (group B.h) g)).any fun i => ((table B.t g)).contains (r-i) || ((table (group B.h) g)).contains (2*r-i)) ≠ true := by
    intro meet
    obtain ⟨j,hj,hit⟩ := List.any_eq_true.mp meet
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj
    rcases Five.or_eq.mp hit with t|h
    · exact (G.apart _ hi).1 (unscaled
        ⟨_,List.contains_iff_mem.mp t,by push_cast;rw [er];ring⟩ S.ng)
    exact (G.apart _ hi).2 (unscaled
      ⟨_,List.contains_iff_mem.mp h,by push_cast;rw [er];ring⟩ S.ng)
  apply Five.and_eq.mpr
  constructor
  · apply Five.and_eq.mpr
    constructor
    · simpa [off] using clean
    apply List.all_eq_true.mpr
    intro t ht
    obtain ⟨i,hi,eq⟩ := S.each _ ht
    simp only [Bool.or_eq_true,List.contains_iff_mem]
    rcases G.internal _ (core hi) with h|h|h
    · exact .inl (.inl (known (scaled h g) eq))
    · exact .inl (.inr (known (scaled h g) (by push_cast;rw [er,eq];ring)))
    exact .inr (known (scaled h g) (by push_cast;rw [er,eq];ring))
  have pick : Has (allD (table (group B.h) g) (table B.t g) r) (g*f e) := by
    rcases G.internal e (.inl rfl) with h|h|h
    · obtain ⟨i,hi,eq⟩ := scaled h g
      exact ⟨_,List.mem_append_left _ (List.mem_append_left _ hi),eq⟩
    · obtain ⟨i,hi,eq⟩ := scaled h g
      exact ⟨i-r,List.mem_append_right _ (List.mem_map.mpr ⟨_,hi,rfl⟩),
        by push_cast;rw [er,eq];ring⟩
    obtain ⟨i,hi,eq⟩ := scaled h g
    exact ⟨r-i,List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨_,hi,rfl⟩)),
      by push_cast;rw [er,eq];ring⟩
  obtain ⟨w,hw,ew⟩ := pick
  exact List.any_eq_true.mpr ⟨w,hw,S.last_ok G er ew⟩
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5600 in
theorem Scale.valid_ok {F : List ℤ} (G : Source B e A δ m K L f)
    (S : Scale B k f M L g a b l s Z) (eZ : Z=F.map (·-s)) (ep : l=s-p) :
    valid k a b g p s F (table (group B.h) g) (table B.r g) (table B.t g) = true := by
  have nl : l≠0 := by
    have h := S.hl
    intro z
    rw [z,Int.cast_zero] at h
    exact mul_ne_zero (by exact_mod_cast S.ng : (g:ℝ) ≠ 0) G.ln h.symm
  have nz : (0:ℤ) ∉ Z := by
    intro z
    obtain ⟨i,hi,h⟩ := S.each _ z
    rw [Int.cast_zero] at h
    exact mul_ne_zero (by exact_mod_cast S.ng : (g:ℝ) ≠ 0) (G.clean _ (core hi)).1 h.symm
  unfold valid
  dsimp only
  rw [←eZ,←ep,Bool.and_eq_true]
  refine ⟨by simp [nl,nz],List.all_eq_true.mpr ?_⟩
  intro t ht
  obtain ⟨i,hi,eq⟩ := S.each _ ht
  apply Five.or_eq.mpr
  rcases G.internal _ (core hi) with h|h|h
  · exact .inl (List.contains_iff_mem.mpr (known (scaled h g) eq))
  · obtain ⟨w,hw,ew⟩ := scaled h g
    exact .inr (List.any_eq_true.mpr ⟨w,hw,Five.or_eq.mpr
      (.inr (S.extend_ok G (by push_cast;rw [eq,ew];ring)))⟩)
  obtain ⟨w,hw,ew⟩ := scaled h g
  exact .inr (List.any_eq_true.mpr ⟨w,hw,Five.or_eq.mpr
    (.inl (S.extend_ok G (by push_cast;rw [eq,ew];ring)))⟩)
end
end Second.Five
namespace Second.Five
open scoped Classical
noncomputable section
variable {B : Board} {k : Hand} {a b g l s r w q t : ℤ} {Z : List ℤ}
  {f : ℝ → ℝ} {e A δ m K L M : ℝ}
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 6000 in
theorem table_table (T : List ℤ) (g q : ℤ) : table (table T g) q = table T (g*q) := by
  simp [table,List.map_map,Function.comp_def,mul_assoc]
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 6000 in
theorem table_sum (T : List ℤ) (q : ℤ) : (table T q).sum = T.sum*q := by
  induction T with
  | nil => simp [table]
  | cons x T ih =>
    unfold table at *
    simp [ih,add_mul]
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 6000 in
theorem Scale.refresh_ok (G : Source B e A δ m K L f) (S : Scale B k f M L g a b l s Z)
    (nq : q ≠ 0) (er : (r:ℝ)=g*q*e) : refresh k a b g l s Z (table (group B.h) g) (table B.r g) (table B.t g) q r=true := by
  have Q : Scale B k f M L (g*q) a b (l*q) (s*q) (table Z q) := by
    refine ⟨mul_ne_zero S.ng nq,S.hk,S.ha,S.hb,?_,?_,?_,?_⟩
    · push_cast;rw [S.hl];ring
    · push_cast;rw [S.hs];ring
    · intro v hv
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
      obtain ⟨i,hi,eq⟩ := S.each u hu
      exact ⟨_,hi,by push_cast;rw [eq];ring⟩
    rw [table_sum,Int.cast_mul,S.sum,Int.cast_mul]
    ring
  apply Five.and_eq.mpr
  refine ⟨by simp [nq],?_⟩
  change extend _ _ _ _ _ _ (table Z q) (table (table (group B.h) g) q) (table (table B.r g) q) (table (table B.t g) q) r=true
  rw [table_table,table_table,table_table]
  exact Q.extend_ok G (by push_cast;exact er)
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 6000 in
theorem Scale.tryCore_ok (G : Source B e A δ m K L f) (S : Scale B k f M L g a b l s Z)
    (ew : (w:ℝ)=g*f e) : tryCore k a b g l s Z (table (group B.h) g) (table B.r g) (table B.t g) w=true := by
  have nw : w+l≠0 := by
    intro h
    have y : (w:ℝ)+l=0 := by exact_mod_cast h
    rw [ew,S.hl,←mul_add] at y
    exact mul_ne_zero (by exact_mod_cast S.ng : (g:ℝ) ≠ 0) (G.clean e (.inl rfl)).2 y
  obtain ⟨ix,iy,_,_,_,xy,_⟩ := G.hands _ S.hk
  have ab : b≠a := by
    intro h
    have eq := S.hb
    rw [h,←S.ha] at eq
    exact xy (Int.cast_inj.mp (G.inj _ (core ix) _ (core iy) (add_right_cancel eq.symm)))
  apply S.refresh_ok G (mul_ne_zero nw (sub_ne_zero.mpr ab))
  push_cast
  rw [ew,S.hl,S.hs]
  linear_combination -((g:ℝ)*g)*(G.cross S.hk S.ha S.hb (t:=e) (.inl rfl))
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 6000 in
theorem scaled_diff {i j : ℤ} (G : Source B e A δ m K L f)
    (hi : i ∈ group B.h) (hj : j ∈ group B.h) :
    (i-j)*g ∈ 0::(table B.t g) := by
  by_cases d : i=j
  · simp [d]
  exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,G.diffs _ hi _ hj d,rfl⟩)
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 6000 in
theorem Scale.esc_ok (G : Source B e A δ m K L f) (S : Scale B k f M L g a b l s Z) :
    escapes k a b g l s Z (table (group B.h) g) (table B.r g) (table B.t g)=true := by
  apply Five.or_eq.mpr
  rcases G.internal e (.inl rfl) with direct|outer
  · obtain ⟨p,hp,ep⟩ := scaled direct g
    exact .inl (List.any_eq_true.mpr ⟨_,hp,S.tryCore_ok G ep⟩)
  apply Or.inr
  apply List.all_eq_true.mpr
  intro z hz
  obtain ⟨u,hu,eu⟩ := S.each _ hz
  unfold tryContact
  dsimp only
  apply Five.or_eq.mpr
  by_cases hit : Has B.r (f u)
  · exact .inl (Five.or_eq.mpr (.inl (List.contains_iff_mem.mpr (known (scaled hit g) eu))))
  let J := Z.sum+l-2*z
  by_cases zero : J ∈ (0::(table B.t g))
  · exact .inl (Five.or_eq.mpr (.inr (List.contains_iff_mem.mpr zero)))
  obtain ⟨X,Y⟩ := G.contacts _ (core hu) hit
  have jv : (J:ℝ)=(g:ℝ)*((A+δ-f u)-(A+f u)-f e) := by
    unfold J
    simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
    rw [S.sum,S.hl,eu,←G.balance _ S.hk]
    ring
  apply Or.inr
  have contact :
      Has (0::(table B.t g)) ((g:ℝ)*((A+δ-f u)-(A+f u))) ∨
      (∃ j ∈ group B.h, (A+δ-f u)-(A+f u)=(j:ℝ)-e) ∨
      (∃ j ∈ group B.h, (A+δ-f u)-(A+f u)=e-(j:ℝ)) := by
    rcases X with hx|⟨x,ix,hx⟩ <;> rcases Y with hy|⟨y,iy,hy⟩
    · exact .inl ⟨0,List.mem_cons_self,by rw [hx,hy];ring⟩
    · exact .inr (.inl ⟨_,iy,by rw [hx,hy]⟩)
    · exact .inr (.inr ⟨_,ix,by rw [hx,hy]⟩)
    exact .inl ⟨_,scaled_diff G iy ix,by push_cast;rw [hx,hy];ring⟩
  rcases outer with ⟨i,hi,ei⟩|⟨i,hi,ei⟩ <;>
    refine List.any_eq_true.mpr ⟨i*g,List.mem_map.mpr ⟨_,hi,rfl⟩,Five.or_eq.mpr ?_⟩
  · rcases contact with ⟨d,hd,ed⟩|⟨j,hj,eq⟩|⟨j,hj,eq⟩
    · refine .inl (List.any_eq_true.mpr ⟨_,hd,Five.or_eq.mpr (.inr ?_)⟩)
      apply S.refresh_ok G (by decide)
      push_cast
      unfold J at jv
      push_cast at jv
      rw [ei,jv,ed]
      ring
    · exfalso
      apply zero
      have h : J=(j-i)*g := by
        apply (Int.cast_inj (α:=ℝ)).mp
        push_cast
        rw [jv,ei,eq]
        ring
      rw [h]
      exact scaled_diff G hj hi
    · refine .inr (List.any_eq_true.mpr ⟨j*g,List.mem_map.mpr ⟨_,hj,rfl⟩,Five.or_eq.mpr (.inr ?_)⟩)
      apply S.refresh_ok G (by decide)
      push_cast
      unfold J at jv
      push_cast at jv
      rw [ei,jv,eq]
      ring
  · rcases contact with ⟨d,hd,ed⟩|⟨j,hj,eq⟩|⟨j,hj,eq⟩
    · refine .inl (List.any_eq_true.mpr ⟨_,hd,Five.or_eq.mpr (.inl ?_)⟩)
      apply S.refresh_ok G (by decide)
      push_cast
      unfold J at jv
      push_cast at jv
      rw [ei,jv,ed]
      ring
    · refine .inr (List.any_eq_true.mpr ⟨j*g,List.mem_map.mpr ⟨_,hj,rfl⟩,Five.or_eq.mpr (.inl ?_)⟩)
      apply S.refresh_ok G (by decide)
      push_cast
      unfold J at jv
      push_cast at jv
      rw [ei,jv,eq]
      ring
    · exfalso
      apply zero
      have h : J=(i-j)*g := by
        apply (Int.cast_inj (α:=ℝ)).mp
        push_cast
        rw [jv,ei,eq]
        ring
      rw [h]
      exact scaled_diff G hi hj
end
end Second.Five
namespace Second.Five
open Second.Sparse
open scoped Classical
noncomputable section
variable {B : Board} {k : Hand} {a b c d n u v i j g p l s r w : ℤ}
  {f : ℝ → ℝ} {e A δ m K L M : ℝ}
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 5600 in
theorem majority (h : Hand) (P : ℤ → Prop) :
    ∃ k ∈ selections h, (P k.x ∧ P k.y ∧ P k.z) ∨ (¬P k.x ∧ ¬P k.y ∧ ¬P k.z) := by
  by_cases x : P h.x <;> by_cases y : P h.y <;> by_cases z : P h.z <;>
    by_cases u : P h.u <;> by_cases v : P h.v <;> simp [selections, *]
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 5600 in
theorem Source.alone (G : Source B e A δ m K L f)
    {x z y : ℝ} (gx : Grid B e x) (gz : Grid B e z) (gy : Grid B e y)
    (eq : e+x=z+y) (nz : z ≠ e) : y=e := by
  obtain ⟨i,hi,rfl⟩ := gz.resolve_left nz
  by_contra ne
  obtain ⟨j,hj,rfl⟩ := gy.resolve_left ne
  rcases gx with ex|⟨t,ht,rfl⟩
  · exact (G.apart _ hi).2 ⟨j,hj,by linarith⟩
  have jt : j≠t := fun h => nz (by rw [h] at eq;linarith)
  exact (G.apart _ hi).1 ⟨_,G.diffs _ hj _ ht jt,by push_cast;linarith⟩
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 5600 in
theorem Source.special (G : Source B e A δ m K L f)
    {x y z : ℤ} (ix : x ∈ group B.h) (iy : y ∈ group B.h) (iz : z ∈ group B.h)
    (xy : x≠y) (xz : x≠z) (yz : y≠z)
    (nx : ¬ Has B.r (f x)) (ny : ¬ Has B.r (f y)) (nz : ¬ Has B.r (f z)) :
    ∀ w ∈ group B.h, ¬ Has B.r (f w) → Has (group B.h) (f w + A) := by
  have nj {r s : ℤ} (hr : r ∈ group B.h) (hs : s ∈ group B.h) (ne : r≠s) :
      f r≠f s := fun eq => ne (Int.cast_inj.mp (G.inj _ (core hr) _ (core hs) eq))
  intro w hw nw
  obtain ⟨U,V⟩ := G.contacts _ (core hw) nw
  rw [add_comm]
  apply U.resolve_left
  intro ext
  have each {r : ℤ} (hr : r ∈ group B.h) (nr : ¬ Has B.r (f r)) :
      A+f r=e ∨ A+δ-f r=e := by
    obtain ⟨hr1,hr2⟩ := G.contacts _ (core hr) nr
    exact or_iff_not_imp_left.mpr (G.alone V hr1 hr2 (by linarith))
  have hxy := nj ix iy xy
  have hxz := nj ix iz xz
  have hyz := nj iy iz yz
  rcases each ix nx with ex|ex <;> rcases each iy ny with ey|ey <;>
    rcases each iz nz with ez|ez <;> first | exact hxy (by linarith) | exact hxz (by linarith) |
      exact hyz (by linarith)
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 5600 in
theorem Source.anchors (G : Source B e A δ m K L f) :
    ∃ k ∈ selections B.h, ∃ h : Bool, ∃ M : ℝ,
      Has (options B h) (f k.x+M) ∧ Has (options B h) (f k.y+M) ∧
      Has (options B h) (f k.z+M) ∧
      (h=false → M=0) ∧ (h=true → ∀ w ∈ group B.h,
        ¬ Has B.r (f w) → Has (group B.h) (f w+M)) := by
  obtain ⟨k,hk,good⟩ := majority B.h (fun i => Has B.r (f i))
  obtain ⟨ix,iy,iz,_,_,xy,xz,yz⟩ := G.hands k hk
  refine ⟨k,hk,?_⟩
  rcases good with ⟨x,y,z⟩|⟨x,y,z⟩
  · exact ⟨false,0,by simpa [options] using x,by simpa [options] using y,by simpa [options] using z,
      fun _ => rfl,by simp⟩
  have sp := G.special ix iy iz xy xz yz x y z
  exact ⟨true,A,sp _ ix x,sp _ iy y,sp _ iz z,by simp,fun _ => sp⟩
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 5600 in
theorem verified (G : Source B e A δ m K L f) (hk : k ∈ selections B.h)
    (ha : f k.x+M=(a:ℝ)) (hb : f k.y+M=(b:ℝ)) (hc : f k.z+M=(c:ℝ))
    (ng : g≠0) (hp : (p:ℝ)=g*(M-L))
    (hu : (u:ℝ)=g*(f k.u+M)) (hv : (v:ℝ)=g*(f k.v+M))
    (hs : (s:ℝ)=g*M) :
    valid k a b g p s [a*g,b*g,c*g,u,v] (table (group B.h) g) (table B.r g) (table B.t g)=true := by
  let F := [a*g,b*g,c*g,u,v]
  let Z := F.map (· - s)
  obtain ⟨ix,iy,iz,iu,iv,_⟩ := G.hands _ hk
  have x : ((a*g-s:ℤ):ℝ)=g*f k.x := by push_cast;rw [←ha,hs];ring
  have y : ((b*g-s:ℤ):ℝ)=g*f k.y := by push_cast;rw [←hb,hs];ring
  have z : ((c*g-s:ℤ):ℝ)=g*f k.z := by push_cast;rw [←hc,hs];ring
  have i : ((u-s:ℤ):ℝ)=g*f k.u := by push_cast;rw [hu,hs];ring
  have j : ((v-s:ℤ):ℝ)=g*f k.v := by push_cast;rw [hv,hs];ring
  have S : Scale B k f M L g a b (s-p) s Z := by
    refine ⟨ng,hk,ha,hb,by push_cast;rw [hp,hs];ring,hs,?_,?_⟩
    · intro t ht
      simp only [Z,F,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at ht
      rcases ht with rfl|rfl|rfl|rfl|rfl
      · exact ⟨_,ix,x⟩
      · exact ⟨_,iy,y⟩
      · exact ⟨_,iz,z⟩
      · exact ⟨_,iu,i⟩
      exact ⟨_,iv,j⟩
    simp only [Z,F,labels,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      Int.cast_add,Int.cast_zero,x,y,z,i,j]
    ring
  exact S.valid_ok G (F:=F) rfl rfl
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 5600 in
theorem offset_ok (G : Source B e A δ m K L f) (hk : k ∈ selections B.h)
    (ha : f k.x+M=(a:ℝ)) (hb : f k.y+M=(b:ℝ)) (hc : f k.z+M=(c:ℝ))
    (ng : g≠0) (hp : (p:ℝ)=g*(M-L))
    (hu : (u:ℝ)=g*(f k.u+M)) (hv : (v:ℝ)=g*(f k.v+M))
    (h : Bool) (hm : h=false → M=0)
    (sp : h=true → ∀ w ∈ group B.h, ¬ Has B.r (f w) → Has (group B.h) (f w+M)) :
    offsets h k a b g p u v [a*g,b*g,c*g,u,v] (table (group B.h) g)
      (table B.r g) (table B.t g) = true := by
  have yes := fun (s : ℤ) (hs : (s:ℝ)=g*M) => verified G hk ha hb hc ng hp hu hv hs
  obtain ⟨_,_,_,iu,iv,_⟩ := G.hands _ hk
  cases h with
  | false => exact yes 0 (by rw [hm rfl];simp)
  | true =>
    have key {w z : ℤ} (hw : w ∈ group B.h) (hz : (z:ℝ)=g*(f w+M))
        (miss : (table (group B.h) g).contains z ≠ true) : Has B.r (f w) := by
      by_contra no
      exact miss (List.contains_iff_mem.mpr (known (scaled (sp rfl _ hw no) g) hz))
    unfold offsets
    rw [if_pos rfl]
    split
    · apply Five.or_eq.mpr
      by_cases good : (table (group B.h) g).contains v=true
      · exact .inl good
      obtain ⟨r,hr,eq⟩ := scaled (key iv hv good) g
      exact .inr (List.any_eq_true.mpr ⟨r,hr,yes (v-r) (by push_cast;rw [eq,hv];ring)⟩)
    rename_i no
    obtain ⟨r,hr,eq⟩ := scaled (key iu hu no) g
    have h : ((u-r:ℤ):ℝ)=g*M := by push_cast;rw [hu,eq];ring
    refine List.any_eq_true.mpr ⟨r,hr,Five.and_eq.mpr ⟨Five.or_eq.mpr ?_,yes _ h⟩⟩
    by_cases good : (table (group B.h) g).contains v=true
    · exact .inl good
    exact .inr (List.contains_iff_mem.mpr (known (scaled (key iv hv good) g)
      (by rw [Int.cast_sub,h,hv];ring)))
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 5600 in
theorem solve_ok (G : Source B e A δ m K L f) (hk : k ∈ selections B.h)
    (ha : f k.x+M=(a:ℝ)) (hb : f k.y+M=(b:ℝ)) (hc : f k.z+M=(c:ℝ))
    (ac : a≠c) (bc : b≠c) (h : Bool) (hm : h=false → M=0)
    (sp : h=true → ∀ w ∈ group B.h, ¬ Has B.r (f w) → Has (group B.h) (f w+M)) :
    check B h k a b c = true := by
  let d := den (mark k) a b c
  let n := num (mark k) a b c
  let i := bot k a b d n k.u
  let j := bot k a b d n k.v
  have pole : (d:ℝ)*(M-L)=n := G.pole hk ha hb hc rfl rfl
  have dn := pivot_ne (G.hands _ hk) ac bc (d:=d) (n:=n) rfl rfl pole
  obtain ⟨_,_,_,iu,iv,_⟩ := G.hands _ hk
  obtain ⟨ine,ie⟩ := solve_row G hk ha hb dn pole iu
  obtain ⟨jne,je⟩ := solve_row G hk ha hb dn pole iv
  have ng : d*i*j≠0 := mul_ne_zero (mul_ne_zero dn ine) jne
  apply Five.and_eq.mpr
  refine ⟨bne_iff_ne.mpr ng,offset_ok G hk ha hb hc ng ?_ ?_ ?_ h hm sp⟩
  · push_cast
    linear_combination -((i:ℝ)*j)*pole
  · push_cast
    unfold i j
    linear_combination -((d:ℝ)*bot k a b d n k.v)*ie
  push_cast
  unfold i j
  linear_combination -((d:ℝ)*bot k a b d n k.u)*je
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 5600 in
theorem Source.search_hit (G : Source B e A δ m K L f) : search B = true := by
  obtain ⟨k,hk,h,U,⟨a,ia,ha⟩,⟨b,ib,hb⟩,⟨c,ic,hc⟩,hm,sp⟩ := G.anchors
  obtain ⟨ix,iy,iz,_,_,xy,xz,yz⟩ := G.hands _ hk
  have sep {i j a b : ℤ} (hi : i ∈ group B.h) (hj : j ∈ group B.h)
      (a' : (a:ℝ)=f i+U) (b' : (b:ℝ)=f j+U) (ne : i≠j) : a≠b := by
    intro eq
    exact ne (Int.cast_inj.mp (G.inj _ (core hi) _ (core hj)
      (add_right_cancel (a'.symm.trans (by rw [eq,b'])))))
  have ab := sep ix iy ha hb xy
  have ac := sep ix iz ha hc xz
  have bc := sep iy iz hb hc yz
  have yes : solve B h k=true :=
    List.any_eq_true.mpr ⟨a,ia,List.any_eq_true.mpr ⟨b,ib,Five.and_eq.mpr
      ⟨bne_iff_ne.mpr ab,List.any_eq_true.mpr ⟨c,ic,Five.and_eq.mpr
        ⟨Five.and_eq.mpr ⟨bne_iff_ne.mpr ac,bne_iff_ne.mpr bc⟩,
          solve_ok G hk ha.symm hb.symm hc.symm ac bc h hm sp⟩⟩⟩⟩⟩
  refine List.any_eq_true.mpr ⟨k,hk,Five.or_eq.mpr ?_⟩
  cases h
  · exact .inl yes
  exact .inr yes
end
end Second.Five
namespace Second.Five
open Second.Charts Second.Rect Finset
open scoped Classical
noncomputable section
variable {B : Board} {k : Hand} {Q : List F} {S C : Finset ℝ} {p : Frame}
  {m e A δ L K D a b : ℝ} {f : ℝ → ℝ}
set_option maxHeartbeats 3400000 in
set_option maxRecDepth 6000 in
set_option synthInstance.maxSize 8192 in
def Fits (B : Board) (Q : List F) : Prop :=
  O ∈ Q ∧ X ∈ Q ∧ Y ∈ Q ∧
  (∀ q ∈ Q, q=Y ∨ ∃ i ∈ group B.h, q=scale i X) ∧
  (∀ i ∈ group B.h, scale i X ∈ Q ∧ Y≠scale i X) ∧
  (∀ t ∈ B.t, scale t X ∈ dd Q Q) ∧
  (∀ i ∈ group B.h, ∀ j ∈ group B.h, i≠j → i-j ∈ B.t) ∧
  (∀ i ∈ group B.h, ∀ t ∈ B.t, Y-scale i X ≠ scale t X) ∧
  (∀ i ∈ group B.h, ∀ j ∈ group B.h, Y-scale i X ≠ scale j X-Y) ∧
  (∀ i ∈ Q, ∀ j ∈ Q, ∀ k ∈ Q, ∀ l ∈ Q,
    i-j=k-l → i=j ∨ i=k ∨ ∃ t ∈ B.r, i-j=scale t X) ∧
  (∀ k ∈ selections B.h, InHand B k ∧ (group k).Nodup)
set_option maxHeartbeats 3400000 in
set_option maxRecDepth 6000 in
set_option synthInstance.maxSize 8192 in
theorem list_measure (r : List ℝ) (h : r.Nodup) (g : ℝ → ℝ) :
    r.toFinset.card=r.length ∧ r.toFinset.sum g=(r.map g).sum := by
  induction r with
  | nil => simp
  | cons x l ih =>
    obtain ⟨out,nd⟩ := List.nodup_cons.mp h
    obtain ⟨hc,hs⟩ := ih nd
    have no : x ∉ l.toFinset := by simpa using out
    simp [card_insert_of_notMem no,sum_insert no,hc,hs]
set_option maxHeartbeats 3400000 in
set_option maxRecDepth 6000 in
set_option synthInstance.maxSize 8192 in
theorem nodup_cast (l : List ℤ) (nd : l.Nodup) :
    (l.map fun (i : ℤ) => (i:ℝ)).Nodup := by
  induction l with
  | nil => simp
  | cons x l ih =>
    obtain ⟨no,nd'⟩ := List.nodup_cons.mp nd
    simp [ih nd',no]
set_option maxHeartbeats 3400000 in
set_option maxRecDepth 6000 in
set_option synthInstance.maxSize 8192 in
theorem sum_row (nk : InHand B k) (nd : (group k).Nodup)
    (ng : ¬ Has (group B.h) e) (nc : C.card=6)
    (image : ∀ i, Grid B e i → D*f i ∈ C)
    (inj : ∀ i, Grid B e i → ∀ j, Grid B e j → D*f i=D*f j → i=j) :
    D*((labels k f).sum+f e)=C.sum id := by
  let l := e :: (group k).map fun (i : ℤ) => (i:ℝ)
  let g := fun i => D*f i
  have sub : ∀ i ∈ group k, i ∈ group B.h := by
    obtain ⟨x,y,z,u,v,_⟩ := nk
    intro t ht
    simp only [group,List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl <;> assumption
  have nl : l.Nodup := by
    refine List.nodup_cons.mpr ⟨?_,nodup_cast _ nd⟩
    intro h
    obtain ⟨i,hi,eq⟩ := List.mem_map.mp h
    exact ng ⟨i,sub _ hi,eq⟩
  have core' {z} (hz : z ∈ l.toFinset) : Grid B e z := by
    rcases List.mem_cons.mp (List.mem_toFinset.mp hz) with rfl|hh
    · exact .inl rfl
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hh
    exact core (sub _ hi)
  have ig : Set.InjOn g ↑l.toFinset := fun i hi j hj => inj i (core' hi) j (core' hj)
  obtain ⟨length,sum⟩ := list_measure _ nl g
  have eq : l.toFinset.image g=C := eq_of_subset_of_card_le
    (image_subset_iff.mpr (fun i hi => image i (core' hi)))
    (by rw [card_image_iff.mpr ig,length,nc];exact le_refl _)
  rw [←eq,sum_image ig]
  change _=l.toFinset.sum g
  rw [sum]
  simp [labels,group,l,g]
  ring
set_option maxHeartbeats 3400000 in
set_option maxRecDepth 6000 in
set_option synthInstance.maxSize 8192 in
theorem normalise (fi : Fits B Q) (r : Realised S Q) (nc : C.card=6)
    (no : 0 ∉ C) (ln : L ≠ 0) (bal : b-a=L+C.sum id)
    (rich : ∀ x ∈ C, 3 ≤ ((insert a S).filter fun z => z+x ∈ insert b S).card)
    (pole : ∀ x ∈ C, x ≠ -L) (inside : ∀ x ∈ C, ∃ s ∈ S, s+x ∈ S)
    (im : S.image f=C) (inj : Set.InjOn f ↑S)
    (coh : ∀ s ∈ S, s*(f s+L)=K*f s) : search B=true := by
  obtain ⟨p,m,rows,jct⟩ := r
  obtain ⟨ho,hx,hy,vw,vb,ddt,diff,unique,notmid,repeat',hands⟩ := fi
  let D := p.x
  let e := p.y/D
  let A := (a-m)/D
  let δ := (b-a)/D
  let g := fun z => f (m+D*z)/D
  have nz : D≠0 := by
    intro eq
    have bad := jct _ (mem_dd hx ho) _ (mem_dd ho ho) (by simp [show p.x=0 from eq])
    exact (by decide : X-O≠O-O) bad
  have del : ∀ x : ℝ, D*(x/D)=x := fun x => by rw [mul_comm];exact div_mul_cancel₀ x nz
  have ed : D*e=p.y := del _
  have nd : ∀ i, D*g i=f (m+D*i) := fun i => del _
  have row (i : ℝ) : Grid B e i ↔ m+D*i ∈ S := by
    rw [rows]
    constructor
    · rintro (rfl|⟨j,hj,rfl⟩)
      · exact ⟨_,hy,by rw [at_Y,ed]⟩
      exact ⟨_,(vb _ hj).1,by rw [at_scale,at_X,mul_comm]⟩
    rintro ⟨q,hq,eq⟩
    apply add_left_cancel at eq
    rcases vw _ hq with rfl|⟨j,hj,rfl⟩
    · rw [at_Y] at eq
      exact .inl (mul_left_cancel₀ nz (eq.symm.trans ed.symm))
    rw [at_scale,at_X,mul_comm] at eq
    exact .inr ⟨_,hj,mul_left_cancel₀ nz eq⟩
  have mem (i) (hi : Grid B e i) : D*g i ∈ C := by
    rw [nd,←im]
    exact mem_image_of_mem f ((row _).mp hi)
  have jp (i) (hi : Grid B e i) (j) (hj : Grid B e j) (eq : D*g i=D*g j) : i=j := by
    rw [nd,nd] at eq
    exact mul_left_cancel₀ nz (add_left_cancel (inj ((row _).mp hi) ((row _).mp hj) eq))
  have miss : ¬ Has (group B.h) e := by
    rintro ⟨i,hi,eq⟩
    have bad := jct _ (mem_dd hy ho) _ (mem_dd (vb _ hi).1 ho)
      (by rw [at_sub,at_sub,at_scale,at_X,at_Y,eq,←ed,mul_comm])
    have h : ∀ w : F, w-O=w := by
      intro w
      change F.mk (w.x-0) (w.y-0) (w.e-0) (w.f-0) (w.a-0)=w
      simp
    rw [h,h] at bad
    exact (vb _ hi).2 bad
  apply Source.search_hit (e:=e) (A:=A) (δ:=δ) (m:=m/D) (K:=K/D) (L:=L/D) (f:=g)
  refine ⟨div_ne_zero ln nz,miss,?_,diff,fun k hk => (hands _ hk).1,
    fun i hi j hj eq => jp i hi j hj (by rw [eq]),?_,?_,?_,?_,?_⟩
  · intro i hi
    constructor
    · rintro ⟨t,ht,eq⟩
      exact unique _ hi _ ht (jct _ (mem_dd hy (vb _ hi).1) _ (ddt _ ht) (by
        rw [at_sub,at_Y,at_scale,at_scale,at_X,eq,←ed];unfold D;ring))
    rintro ⟨j,hj,eq⟩
    exact notmid _ hi _ hj (jct _ (mem_dd hy (vb _ hi).1) _ (mem_dd (vb _ hj).1 hy) (by
      rw [at_sub,at_sub,at_Y,at_scale,at_scale,at_X,eq,←ed];unfold D;ring))
  · intro i hi
    apply mul_left_cancel₀ (mul_ne_zero nz nz)
    calc
      _ = (D*(m/D+i))*(D*(g i+L/D)) := by ring
      _ = (D*(K/D))*(D*g i) := by
        rw [mul_add,mul_add,nd,del m,del L,del K];exact coh _ ((row _).mp hi)
      _ = _ := by ring
  · intro i hi
    refine ⟨?_,?_⟩
    · intro eq
      exact no (by simpa [eq] using mem _ hi)
    intro eq
    apply pole _ (mem i hi)
    linear_combination D*eq - del L
  · intro i hi
    obtain ⟨s,hs,hs'⟩ := inside _ (mem i hi)
    have v := mem i hi
    have ne : g i ≠ 0 := fun eq => no (by simpa [eq] using v)
    obtain ⟨u,hu,eu⟩ := (rows _).mp hs
    obtain ⟨w,hw,ew⟩ := (rows _).mp hs'
    rcases vw _ hu with rfl|⟨j,hj,rfl⟩ <;> rcases vw _ hw with rfl|⟨k,hk,rfl⟩
    · exact (ne (mul_left_cancel₀ nz (by rw [mul_zero];linarith))).elim
    · refine .inr (.inl ⟨_,hk,mul_left_cancel₀ nz ?_⟩)
      rw [at_Y,←ed] at eu
      rw [at_scale,at_X,mul_comm] at ew
      rw [mul_add];change m+D*(k:ℝ)=_ at ew;linarith
    · refine .inr (.inr ⟨_,hj,mul_left_cancel₀ nz ?_⟩)
      rw [at_Y,←ed] at ew
      rw [at_scale,at_X,mul_comm] at eu
      rw [mul_sub];change m+D*(j:ℝ)=_ at eu;linarith
    rw [at_scale,at_X,mul_comm] at ew eu
    change m+D*(j:ℝ)=_ at eu
    change m+D*(k:ℝ)=_ at ew
    have neq : k ≠ j := fun h => ne (mul_left_cancel₀ nz (by rw [h] at ew;rw [mul_zero];linarith))
    exact .inl ⟨_,diff _ hk _ hj neq,mul_left_cancel₀ nz (by push_cast;rw [mul_sub];linarith)⟩
  · intro i hi outside
    have few : Pairs.occ S (D*g i) < 2 := by
      by_contra! big
      obtain ⟨u,hu,v,hv,uv⟩ := one_lt_card.mp big
      obtain ⟨us,ut⟩ := mem_filter.mp hu
      obtain ⟨vs,vt⟩ := mem_filter.mp hv
      obtain ⟨x,hx,ex⟩ := (rows _).mp ut
      obtain ⟨y,hy,ey⟩ := (rows _).mp us
      obtain ⟨z,hz,ez⟩ := (rows _).mp vt
      obtain ⟨w,hw,ew⟩ := (rows _).mp vs
      have eq := jct _ (mem_dd hx hy) _ (mem_dd hz hw) (by rw [at_sub,at_sub];linarith)
      rcases repeat' _ hx _ hy _ hz _ hw eq with r|r|⟨t,ht,r⟩
      · rw [r] at ex
        have off : D*g i ≠ 0 := fun h => no (h ▸ mem i hi)
        exact off (by linarith)
      · rw [r] at ex;exact uv (by linarith)
      apply outside
      have diff' : atF p (x-y)=D*g i := by rw [at_sub];linarith
      rw [r,at_scale,at_X,mul_comm] at diff'
      exact ⟨_,ht,mul_left_cancel₀ nz diff'⟩
    obtain ⟨_,u,v⟩ := (Pairs.contacts (rich _ (mem i hi)) (lt_trans few (by decide))).2 few
    rw [row,row]
    have aa : D*A=a-m := del _
    have bb : D*δ=b-a := del _
    rw [mul_add,mul_sub,mul_add,aa,bb]
    exact ⟨by rw [show m+(a-m+D*g i)=a+D*g i by ring];exact u,
      by rw [show m+(a-m+(b-a)-D*g i)=b-D*g i by ring];exact v⟩
  intro k hk
  have sm := sum_row (hands _ hk).1 (hands _ hk).2 miss nc mem jp
  apply mul_left_cancel₀ nz
  rw [mul_add,sm,del,show D*δ=b-a from del _]
  linarith
end
end Second.Five
namespace Second.Five.Fast
open Second.Sparse
open scoped Classical
variable {a b c g t s l r p i j : ℤ} {D H R F Z : List ℤ} {k : Hand} {B : Board}
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 6000 in
def Span (g t u : ℤ) := ∃ x : ℤ, ∃ j ∈ ([-1,0,1]:List ℤ), u=x*g+j*t
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 6000 in
theorem entries (hi : i ∈ table H g) (e : r=i+t ∨ r=i-t) :
    ∀ u ∈ 0::allD (table H g) (table D g) r, Span g t u := by
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp hi
  intro u hu
  simp only [allD,table,List.mem_cons,List.mem_append,List.mem_map] at hu
  rcases hu with rfl|((⟨x,_,rfl⟩|⟨_,⟨x,_,rfl⟩,rfl⟩)|⟨_,⟨x,_,rfl⟩,rfl⟩)
  · exact ⟨0,0,by decide,by ring⟩
  · exact ⟨x,0,by decide,by ring⟩
  · rcases e with rfl|rfl
    · exact ⟨w-x,1,by decide,by ring⟩
    exact ⟨w-x,-1,by decide,by ring⟩
  rcases e with rfl|rfl
  · exact ⟨x-w,-1,by decide,by ring⟩
  exact ⟨x-w,1,by decide,by ring⟩
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 6000 in
theorem necessary (hi : i ∈ table H g) (e : r=i+t ∨ r=i-t) (ht : t ∈ Z)
    (h : Five.extend k a b g l s Z (table H g) R (table D g) r=true) :
    (R.contains t || modOK g l Z t)=true := by
  apply Five.or_eq.mpr
  by_cases tr : R.contains t=true
  · exact .inl tr
  obtain ⟨u,hu,yes⟩ := List.any_eq_true.mp (Five.and_eq.mp h).2
  have entry := entries (D:=D) hi e
  have y := List.all_eq_true.mp (Five.and_eq.mp yes).2 t (List.mem_cons_of_mem _ ht)
  have z := List.contains_iff_mem.mp ((Five.or_eq.mp y).resolve_left tr)
  obtain ⟨x,m,hm,ex⟩ := entry u (List.mem_cons_of_mem _ hu)
  obtain ⟨w,n,hn,ew⟩ := entry _ z
  change Z.sum+u+l-2*t=w*g+n*t at ew
  have small : ∀ m ∈ ([-1,0,1] : List ℤ), ∀ n ∈ ([-1,0,1] : List ℤ),
      2+n-m ∈ ([0,1,2,3,4] : List ℤ) := by decide
  refine .inr (List.any_eq_true.mpr ⟨_,small _ hm _ hn,beq_iff_eq.mpr ?_⟩)
  rw [show Z.sum+l-(2+n-m)*t=(w-x)*g by linear_combination ew - ex]
  simp
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 6000 in
theorem upgrade_valid (m : Five.valid k a b g p s F (table H g) R (table D g) = true) :
    valid k a b g p s F (table H g) R (table D g)=true := by
  refine Five.and_eq.mpr ⟨(Five.and_eq.mp m).1,List.all_eq_true.mpr ?_⟩
  intro t ht
  have z := List.all_eq_true.mp (Five.and_eq.mp m).2 t ht
  apply Five.or_eq.mpr
  rcases Five.or_eq.mp z with h|h
  · exact .inl h
  refine .inr (Five.and_eq.mpr ⟨?_,h⟩)
  obtain ⟨i,hi,y⟩ := List.any_eq_true.mp h
  rcases Five.or_eq.mp y with l|r
  · exact necessary hi (.inl rfl) ht l
  exact necessary hi (.inr rfl) ht r
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 6000 in
theorem lift_any {f h : ℤ → Bool} {L : List ℤ} (m : L.any f = true)
    (imp : ∀ x, f x=true → h x=true) : L.any h=true := by
  obtain ⟨x,hx,y⟩ := List.any_eq_true.mp m
  exact List.any_eq_true.mpr ⟨x,hx,imp _ y⟩
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 6000 in
theorem upgrade_check {mode : Bool} (h : Five.check B mode k a b c=true) :
    check B mode k a b c=true := by
  refine Five.and_eq.mpr ⟨(Five.and_eq.mp h).1,?_⟩
  have m := (Five.and_eq.mp h).2
  unfold Five.check at h
  dsimp only [Five.check,Five.offsets,offsets] at m ⊢
  split at m <;> rename_i e
  · rw [if_pos e]
    split at m <;> rename_i f
    · rw [if_pos f]
      apply Five.or_eq.mpr
      rcases Five.or_eq.mp m with y|y
      · exact .inl y
      exact .inr (lift_any y fun _ => upgrade_valid)
    rw [if_neg f]
    exact lift_any m fun _ z => Five.and_eq.mpr ⟨(Five.and_eq.mp z).1,
      upgrade_valid (Five.and_eq.mp z).2⟩
  rw [if_neg e]
  exact upgrade_valid m
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 6000 in
theorem upgrade_solve {mode : Bool} (m : Five.solve B mode k=true) : solve B mode k=true := by
  refine lift_any m fun _ h => lift_any h fun _ z => Five.and_eq.mpr
    ⟨(Five.and_eq.mp z).1,lift_any (Five.and_eq.mp z).2 fun _ y =>
      Five.and_eq.mpr ⟨(Five.and_eq.mp y).1,upgrade_check (Five.and_eq.mp y).2⟩⟩
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 6000 in
theorem upgrade (h : Five.search B=true) : search B=true := by
  obtain ⟨j,hj,u⟩ := List.any_eq_true.mp h
  refine List.any_eq_true.mpr ⟨j,hj,Five.or_eq.mpr ?_⟩
  exact (Five.or_eq.mp u).imp upgrade_solve upgrade_solve
end Second.Five.Fast
namespace Second.Five.Reflect
open Second.Sparse
open scoped Classical
noncomputable section
variable {B : Board} {k : Hand} {a b c d n u v i j g p l s r w : ℤ}
  {Z : List ℤ} {f : ℝ → ℝ} {e A δ m K L M : ℝ}
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 5600 in
theorem has_diff (G : Source B e A δ m K L f)
    {r : ℤ} (er : (r:ℝ)=g*e) {x y : ℝ}
    (hx : Grid B e x) (hy : Grid B e y)
    (ox : ¬ Has B.r (f x)) (oy : ¬ Has B.r (f y)) :
    Has (0::allD (table (group B.h) g) (table B.t g) r) (g*(f y - f x)) := by
  obtain ⟨px, _⟩ := G.contacts x hx ox
  obtain ⟨py, _⟩ := G.contacts y hy oy
  rcases px with ux | ⟨ix, hix, ux⟩ <;> rcases py with uy | ⟨iy, hiy, uy⟩
  · exact ⟨0, List.mem_cons_self, by push_cast; linear_combination -(g:ℝ)*(uy - ux)⟩
  · refine ⟨iy*g - r, List.mem_cons_of_mem _ (List.mem_append_right _
      (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨iy, hiy, rfl⟩, rfl⟩)), ?_⟩
    push_cast
    linear_combination (g:ℝ)*(uy + ux) - er
  · refine ⟨r - ix*g, List.mem_cons_of_mem _ (List.mem_append_left _
      (List.mem_append_right _ (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨ix, hix, rfl⟩, rfl⟩))), ?_⟩
    push_cast
    linear_combination er - (g:ℝ)*(uy + ux)
  by_cases eq : iy = ix
  · subst iy
    exact ⟨0, List.mem_cons_self, by push_cast; linear_combination (g:ℝ)*(uy - ux)⟩
  refine ⟨(iy - ix)*g, List.mem_cons_of_mem _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_map.mpr ⟨_, G.diffs _ hiy _ hix eq, rfl⟩))), ?_⟩
  push_cast
  linear_combination (g:ℝ)*(uy - ux)
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 5600 in
theorem lastP_imp_last {T R : List ℤ}
    (h : lastP k a b g l r s Z R T w = true) :
    last k a b g l r s Z R T w = true := by
  unfold lastP at h
  unfold last
  dsimp only at h ⊢
  obtain ⟨h1, _⟩ := Five.and_eq.mp h
  obtain ⟨heq, hs⟩ := Five.and_eq.mp h1
  apply Five.and_eq.mpr
  refine ⟨heq, List.all_eq_true.mpr ?_⟩
  intro t ht
  apply Five.or_eq.mpr
  by_cases hR : R.contains t = true
  · exact .inl hR
  · apply Or.inr
    have hmem : t ∈ (w :: Z).filter (fun x => !(R.contains x)) :=
      List.mem_filter.mpr ⟨ht, by rw [Bool.eq_false_iff.mpr hR]; rfl⟩
    exact List.all_eq_true.mp hs t hmem
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 5600 in
theorem extendP_imp_extend {H R D : List ℤ}
    (h : extendP k a b g l s Z H R D r = true) :
    extend k a b g l s Z H R D r = true := by
  unfold extendP at h
  unfold extend
  dsimp only at h ⊢
  obtain ⟨h1, hany⟩ := Five.and_eq.mp h
  apply Five.and_eq.mpr
  refine ⟨h1, ?_⟩
  obtain ⟨w, hw, hlp⟩ := List.any_eq_true.mp hany
  exact List.any_eq_true.mpr ⟨w, hw, lastP_imp_last hlp⟩
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 5600 in
theorem Scale.lastP_ok (G : Source B e A δ m K L f) (S : Scale B k f M L g a b l s Z)
    (er : (r:ℝ)=g*e) (ew : (w:ℝ)=g*f e) :
    lastP k a b g l r s Z (table B.r g) (allD (table (group B.h) g) (table B.t g) r) w = true := by
  have delta : (((Z.sum+w+l:ℤ):ℝ)) = g*δ := by
    simp only [Int.cast_add]
    rw [ew, S.hl, S.sum, ← G.balance k S.hk]
    ring
  have pick : ∀ t ∈ w::Z, ∃ y, Grid B e y ∧ (t:ℝ) = g*f y := by
    intro t ht
    rcases List.mem_cons.mp ht with rfl | h
    · exact ⟨e, .inl rfl, ew⟩
    obtain ⟨q, hq, eq⟩ := S.each t h
    exact ⟨q, core hq, eq⟩
  have isSing : ∀ t ∈ ((w::Z).filter fun t => !((table B.r g).contains t)),
      ∃ y, Grid B e y ∧ (t:ℝ) = g*f y ∧ ¬ Has B.r (f y) := by
    intro t ht
    obtain ⟨hm, hnr⟩ := List.mem_filter.mp ht
    obtain ⟨y, hy, eq⟩ := pick t hm
    refine ⟨y, hy, eq, ?_⟩
    intro hR
    have hc : (table B.r g).contains t = true := List.contains_iff_mem.mpr (known (scaled hR g) eq)
    rw [hc] at hnr
    exact Bool.false_ne_true hnr
  unfold lastP
  dsimp only
  apply Five.and_eq.mpr
  constructor
  · apply Five.and_eq.mpr
    constructor
    · apply beq_iff_eq.mpr
      have h : ((r:ℝ)-g*k.x)*(w+(l:ℝ))*((b:ℝ)-a) =
          ((k.x:ℝ)-k.y)*((g:ℝ)*a-s-w)*((g:ℝ)*b-s+l) := by
        rw [er, ew, S.hl, S.hs]
        linear_combination ((g:ℝ)*g)*(G.cross S.hk S.ha S.hb (t:=e) (.inl rfl))
      exact_mod_cast h
    · apply List.all_eq_true.mpr
      intro t ht
      obtain ⟨y, hy, eq, oy⟩ := isSing t ht
      apply List.contains_iff_mem.mpr
      apply known (has_delta G er y hy oy)
      rw [Int.cast_sub, delta]
      push_cast
      rw [eq]; ring
  · apply List.all_eq_true.mpr
    intro x hx
    obtain ⟨yx, hyx, ex, ox⟩ := isSing x hx
    apply List.all_eq_true.mpr
    intro y hy
    obtain ⟨yy, hyy, ey, oy⟩ := isSing y hy
    apply List.contains_iff_mem.mpr
    apply known (has_diff G er hyx hyy ox oy)
    rw [Int.cast_sub, ex, ey]; ring
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 5600 in
theorem Scale.extendP_ok (G : Source B e A δ m K L f) (S : Scale B k f M L g a b l s Z)
    (er : (r:ℝ)=g*e) : extendP k a b g l s Z (table (group B.h) g) (table B.r g) (table B.t g) r = true := by
  have off : r ∉ (table (group B.h) g) := fun h => G.miss (unscaled ⟨r,h,er⟩ S.ng)
  have clean : (((table (group B.h) g)).any fun i => ((table B.t g)).contains (r-i) || ((table (group B.h) g)).contains (2*r-i)) ≠ true := by
    intro meet
    obtain ⟨j,hj,hit⟩ := List.any_eq_true.mp meet
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj
    rcases Five.or_eq.mp hit with t|h
    · exact (G.apart _ hi).1 (unscaled
        ⟨_,List.contains_iff_mem.mp t,by push_cast;rw [er];ring⟩ S.ng)
    exact (G.apart _ hi).2 (unscaled
      ⟨_,List.contains_iff_mem.mp h,by push_cast;rw [er];ring⟩ S.ng)
  apply Five.and_eq.mpr
  constructor
  · apply Five.and_eq.mpr
    constructor
    · simpa [off] using clean
    apply List.all_eq_true.mpr
    intro t ht
    obtain ⟨i,hi,eq⟩ := S.each _ ht
    simp only [Bool.or_eq_true,List.contains_iff_mem]
    rcases G.internal _ (core hi) with h|h|h
    · exact .inl (.inl (known (scaled h g) eq))
    · exact .inl (.inr (known (scaled h g) (by push_cast;rw [er,eq];ring)))
    exact .inr (known (scaled h g) (by push_cast;rw [er,eq];ring))
  have pick : Has (allD (table (group B.h) g) (table B.t g) r) (g*f e) := by
    rcases G.internal e (.inl rfl) with h|h|h
    · obtain ⟨i,hi,eq⟩ := scaled h g
      exact ⟨_,List.mem_append_left _ (List.mem_append_left _ hi),eq⟩
    · obtain ⟨i,hi,eq⟩ := scaled h g
      exact ⟨i-r,List.mem_append_right _ (List.mem_map.mpr ⟨_,hi,rfl⟩),
        by push_cast;rw [er,eq];ring⟩
    obtain ⟨i,hi,eq⟩ := scaled h g
    exact ⟨r-i,List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨_,hi,rfl⟩)),
      by push_cast;rw [er,eq];ring⟩
  obtain ⟨w,hw,ew⟩ := pick
  exact List.any_eq_true.mpr ⟨w,hw,Scale.lastP_ok G S er ew⟩
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 5600 in
theorem Scale.refreshP_ok (G : Source B e A δ m K L f) (S : Scale B k f M L g a b l s Z)
    {q r : ℤ} (nq : q ≠ 0) (er : (r:ℝ)=g*q*e) :
    refreshP k a b g l s Z (table (group B.h) g) (table B.r g) (table B.t g) q r = true := by
  have Q : Scale B k f M L (g*q) a b (l*q) (s*q) (table Z q) := by
    refine ⟨mul_ne_zero S.ng nq,S.hk,S.ha,S.hb,?_,?_,?_,?_⟩
    · push_cast;rw [S.hl];ring
    · push_cast;rw [S.hs];ring
    · intro v hv
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
      obtain ⟨i,hi,eq⟩ := S.each u hu
      exact ⟨_,hi,by push_cast;rw [eq];ring⟩
    rw [table_sum,Int.cast_mul,S.sum,Int.cast_mul]
    ring
  apply Five.and_eq.mpr
  refine ⟨by simp [nq],?_⟩
  change extendP _ _ _ _ _ _ (table Z q) (table (table (group B.h) g) q) (table (table B.r g) q) (table (table B.t g) q) r = true
  rw [table_table,table_table,table_table]
  exact Scale.extendP_ok G Q (by push_cast;exact er)
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 5600 in
theorem Scale.tryCoreP_ok (G : Source B e A δ m K L f) (S : Scale B k f M L g a b l s Z)
    (ew : (w:ℝ)=g*f e) : tryCoreP k a b g l s Z (table (group B.h) g) (table B.r g) (table B.t g) w = true := by
  have nw : w+l≠0 := by
    intro h
    have y : (w:ℝ)+l=0 := by exact_mod_cast h
    rw [ew,S.hl,←mul_add] at y
    exact mul_ne_zero (by exact_mod_cast S.ng : (g:ℝ) ≠ 0) (G.clean e (.inl rfl)).2 y
  obtain ⟨ix,iy,_,_,_,xy,_⟩ := G.hands _ S.hk
  have ab : b≠a := by
    intro h
    have eq := S.hb
    rw [h,←S.ha] at eq
    exact xy (Int.cast_inj.mp (G.inj _ (core ix) _ (core iy) (add_right_cancel eq.symm)))
  apply Scale.refreshP_ok G S (mul_ne_zero nw (sub_ne_zero.mpr ab))
  push_cast
  rw [ew,S.hl,S.hs]
  linear_combination -((g:ℝ)*g)*(G.cross S.hk S.ha S.hb (t:=e) (.inl rfl))
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 5600 in
theorem Scale.escP_ok (G : Source B e A δ m K L f) (S : Scale B k f M L g a b l s Z) :
    escapesP k a b g l s Z (table (group B.h) g) (table B.r g) (table B.t g) = true := by
  apply Five.or_eq.mpr
  rcases G.internal e (.inl rfl) with direct|outer
  · obtain ⟨p,hp,ep⟩ := scaled direct g
    exact .inl (List.any_eq_true.mpr ⟨_,hp,Scale.tryCoreP_ok G S ep⟩)
  apply Or.inr
  apply List.all_eq_true.mpr
  intro z hz
  obtain ⟨u,hu,eu⟩ := S.each _ hz
  unfold tryContactP
  dsimp only
  apply Five.or_eq.mpr
  by_cases hit : Has B.r (f u)
  · exact .inl (Five.or_eq.mpr (.inl (List.contains_iff_mem.mpr (known (scaled hit g) eu))))
  let J := Z.sum+l-2*z
  by_cases zero : J ∈ (0::(table B.t g))
  · exact .inl (Five.or_eq.mpr (.inr (List.contains_iff_mem.mpr zero)))
  obtain ⟨X,Y⟩ := G.contacts _ (core hu) hit
  have jv : (J:ℝ)=(g:ℝ)*((A+δ-f u)-(A+f u)-f e) := by
    unfold J
    simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
    rw [S.sum,S.hl,eu,←G.balance _ S.hk]
    ring
  apply Or.inr
  have contact :
      Has (0::(table B.t g)) ((g:ℝ)*((A+δ-f u)-(A+f u))) ∨
      (∃ j ∈ group B.h, (A+δ-f u)-(A+f u)=(j:ℝ)-e) ∨
      (∃ j ∈ group B.h, (A+δ-f u)-(A+f u)=e-(j:ℝ)) := by
    rcases X with hx|⟨x,ix,hx⟩ <;> rcases Y with hy|⟨y,iy,hy⟩
    · exact .inl ⟨0,List.mem_cons_self,by rw [hx,hy];ring⟩
    · exact .inr (.inl ⟨_,iy,by rw [hx,hy]⟩)
    · exact .inr (.inr ⟨_,ix,by rw [hx,hy]⟩)
    exact .inl ⟨_,scaled_diff G iy ix,by push_cast;rw [hx,hy];ring⟩
  rcases outer with ⟨i,hi,ei⟩|⟨i,hi,ei⟩ <;>
    refine List.any_eq_true.mpr ⟨i*g,List.mem_map.mpr ⟨_,hi,rfl⟩,Five.or_eq.mpr ?_⟩
  · rcases contact with ⟨d,hd,ed⟩|⟨j,hj,eq⟩|⟨j,hj,eq⟩
    · refine .inl (List.any_eq_true.mpr ⟨_,hd,Five.or_eq.mpr (.inr ?_)⟩)
      apply Scale.refreshP_ok G S (by decide)
      push_cast; unfold J at jv; push_cast at jv; rw [ei,jv,ed]; ring
    · exfalso; apply zero
      have h : J=(j-i)*g := by apply (Int.cast_inj (α:=ℝ)).mp; push_cast; rw [jv,ei,eq]; ring
      rw [h]; exact scaled_diff G hj hi
    · refine .inr (List.any_eq_true.mpr ⟨j*g,List.mem_map.mpr ⟨_,hj,rfl⟩,Five.or_eq.mpr (.inr ?_)⟩)
      apply Scale.refreshP_ok G S (by decide)
      push_cast; unfold J at jv; push_cast at jv; rw [ei,jv,eq]; ring
  · rcases contact with ⟨d,hd,ed⟩|⟨j,hj,eq⟩|⟨j,hj,eq⟩
    · refine .inl (List.any_eq_true.mpr ⟨_,hd,Five.or_eq.mpr (.inl ?_)⟩)
      apply Scale.refreshP_ok G S (by decide)
      push_cast; unfold J at jv; push_cast at jv; rw [ei,jv,ed]; ring
    · refine .inr (List.any_eq_true.mpr ⟨j*g,List.mem_map.mpr ⟨_,hj,rfl⟩,Five.or_eq.mpr (.inl ?_)⟩)
      apply Scale.refreshP_ok G S (by decide)
      push_cast; unfold J at jv; push_cast at jv; rw [ei,jv,eq]; ring
    · exfalso; apply zero
      have h : J=(i-j)*g := by apply (Int.cast_inj (α:=ℝ)).mp; push_cast; rw [jv,ei,eq]; ring
      rw [h]; exact scaled_diff G hi hj
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 5600 in
theorem Scale.validP_ok {F : List ℤ} (G : Source B e A δ m K L f)
    (S : Scale B k f M L g a b l s Z) (eZ : Z = F.map (· - s)) (ep : l = s - p) :
    validP k a b g p s F (table (group B.h) g) (table B.r g) (table B.t g) = true := by
  have nl : l ≠ 0 := by
    have h := S.hl
    intro z
    rw [z, Int.cast_zero] at h
    exact mul_ne_zero (by exact_mod_cast S.ng : (g:ℝ) ≠ 0) G.ln h.symm
  have nz : (0:ℤ) ∉ Z := by
    intro z
    obtain ⟨i,hi,h⟩ := S.each _ z
    rw [Int.cast_zero] at h
    exact mul_ne_zero (by exact_mod_cast S.ng : (g:ℝ) ≠ 0) (G.clean _ (core hi)).1 h.symm
  unfold validP
  dsimp only
  rw [← eZ, ← ep]
  apply Five.and_eq.mpr
  refine ⟨Five.and_eq.mpr ⟨by simp [nl, nz], List.all_eq_true.mpr ?_⟩,
    Five.or_eq.mpr (.inr (Scale.escP_ok G S))⟩
  intro t ht
  obtain ⟨i,hi,eq⟩ := S.each _ ht
  apply Five.or_eq.mpr
  rcases G.internal _ (core hi) with h|h|h
  · exact .inl (List.contains_iff_mem.mpr (known (scaled h g) eq))
  · obtain ⟨w,hw,ew⟩ := scaled h g
    have hep := Scale.extendP_ok G S (r := w - t) (by push_cast; rw [eq, ew]; ring)
    have hmod : ((table B.r g).contains t || modOK g l Z t) = true :=
      Fast.necessary hw (.inr rfl) ht (extendP_imp_extend hep)
    exact .inr (Five.and_eq.mpr ⟨hmod, List.any_eq_true.mpr ⟨w, hw, Five.or_eq.mpr (.inr hep)⟩⟩)
  · obtain ⟨w,hw,ew⟩ := scaled h g
    have hep := Scale.extendP_ok G S (r := w + t) (by push_cast; rw [eq, ew]; ring)
    have hmod : ((table B.r g).contains t || modOK g l Z t) = true :=
      Fast.necessary hw (.inl rfl) ht (extendP_imp_extend hep)
    exact .inr (Five.and_eq.mpr ⟨hmod, List.any_eq_true.mpr ⟨w, hw, Five.or_eq.mpr (.inl hep)⟩⟩)
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 5600 in
theorem verifiedP (G : Source B e A δ m K L f) (hk : k ∈ selections B.h)
    (ha : f k.x+M=(a:ℝ)) (hb : f k.y+M=(b:ℝ)) (hc : f k.z+M=(c:ℝ))
    (ng : g≠0) (hp : (p:ℝ)=g*(M-L))
    (hu : (u:ℝ)=g*(f k.u+M)) (hv : (v:ℝ)=g*(f k.v+M))
    (hs : (s:ℝ)=g*M) :
    validP k a b g p s [a*g,b*g,c*g,u,v] (table (group B.h) g) (table B.r g) (table B.t g) = true := by
  let F := [a*g,b*g,c*g,u,v]
  let Z := F.map (· - s)
  obtain ⟨ix,iy,iz,iu,iv,_⟩ := G.hands _ hk
  have x : ((a*g-s:ℤ):ℝ)=g*f k.x := by push_cast;rw [←ha,hs];ring
  have y : ((b*g-s:ℤ):ℝ)=g*f k.y := by push_cast;rw [←hb,hs];ring
  have z : ((c*g-s:ℤ):ℝ)=g*f k.z := by push_cast;rw [←hc,hs];ring
  have i' : ((u-s:ℤ):ℝ)=g*f k.u := by push_cast;rw [hu,hs];ring
  have j' : ((v-s:ℤ):ℝ)=g*f k.v := by push_cast;rw [hv,hs];ring
  have S : Scale B k f M L g a b (s-p) s Z := by
    refine ⟨ng,hk,ha,hb,by push_cast;rw [hp,hs];ring,hs,?_,?_⟩
    · intro t ht
      simp only [Z,F,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at ht
      rcases ht with rfl|rfl|rfl|rfl|rfl
      · exact ⟨_,ix,x⟩
      · exact ⟨_,iy,y⟩
      · exact ⟨_,iz,z⟩
      · exact ⟨_,iu,i'⟩
      exact ⟨_,iv,j'⟩
    simp only [Z,F,labels,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      Int.cast_add,Int.cast_zero,x,y,z,i',j']
    ring
  exact Scale.validP_ok G S (F:=F) rfl rfl
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 5600 in
theorem b8_both_in_core (G : Source B8 e A δ m K L f)
    {x y z : ℤ} (ix : x ∈ group B8.h) (iy : y ∈ group B8.h) (iz : z ∈ group B8.h)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (nx : ¬ Has B8.r (f x)) (ny : ¬ Has B8.r (f y)) (nz : ¬ Has B8.r (f z)) :
    ∀ w ∈ group B8.h, ¬ Has B8.r (f w) →
      Has (group B8.h) (f w + A) ∧ Has (group B8.h) (A + δ - f w) := by
  have sp := G.special ix iy iz xy xz yz nx ny nz
  have nj {r s : ℤ} (hr : r ∈ group B8.h) (hs : s ∈ group B8.h) (ne : r ≠ s) :
      f r ≠ f s := fun eq => ne (Int.cast_inj.mp (G.inj _ (core hr) _ (core hs) eq))
  intro w hw nw
  refine ⟨sp _ hw nw, ?_⟩
  obtain ⟨Uw, Vw⟩ := G.contacts _ (core hw) nw
  apply Vw.resolve_left
  intro ext
  have each {r : ℤ} (hr : r ∈ group B8.h) (nr : ¬ Has B8.r (f r)) :
      A + δ - f r = e := by
    obtain ⟨hr1, hr2⟩ := G.contacts _ (core hr) nr
    obtain ⟨pr, hpr, epr⟩ := sp _ hr nr
    have n1 : A + f r ≠ e := fun h => G.miss ⟨pr, hpr, by linarith⟩
    exact G.alone Uw hr1 hr2 (by linarith) n1
  exact nj ix iy xy (by linarith [each ix nx, each iy ny])
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 5600 in
theorem b8_refl_anchors (G : Source B8 e A δ m K L f) :
    ∃ k ∈ selections B8.h, ∃ h : Bool, ∃ M : ℝ,
      Has (options B8 h) (f k.x+M) ∧ Has (options B8 h) (f k.y+M) ∧
      Has (options B8 h) (f k.z+M) ∧
      (h = false → M = 0) ∧
      (h = true → (∀ a b c : ℤ,
        f k.x+M = (a:ℝ) → f k.y+M = (b:ℝ) → f k.z+M = (c:ℝ) →
        reflTriple (group B8.h) a b c = true ∧ Has B8.r (f k.u) ∧ Has B8.r (f k.v))) := by
  obtain ⟨k, hk, good⟩ := majority B8.h (fun i => Has B8.r (f i))
  obtain ⟨ix, iy, iz, iu, iv, xy, xz, yz⟩ := G.hands k hk
  refine ⟨k, hk, ?_⟩
  rcases good with ⟨x, y, z⟩ | ⟨nx, ny, nz⟩
  · exact ⟨false, 0, by simpa [options] using x, by simpa [options] using y,
      by simpa [options] using z, fun _ => rfl, by simp⟩
  have both := b8_both_in_core G ix iy iz xy xz yz nx ny nz
  have spx := (both _ ix nx).1
  have spy := (both _ iy ny).1
  have spz := (both _ iz nz).1
  refine ⟨true, A, spx, spy, spz, by simp, ?_⟩
  intro _ a b c ha hb hc
  obtain ⟨ax, iax, eax⟩ := spx
  obtain ⟨ay, iay, eay⟩ := spy
  obtain ⟨az, iaz, eaz⟩ := spz
  have hax : ax = a := Int.cast_inj.mp (eax.trans ha)
  have hay : ay = b := Int.cast_inj.mp (eay.trans hb)
  have haz : az = c := Int.cast_inj.mp (eaz.trans hc)
  subst ax; subst ay; subst az
  obtain ⟨ax', iax', eax'⟩ := (both _ ix nx).2
  obtain ⟨ay', iay', eay'⟩ := (both _ iy ny).2
  obtain ⟨az', iaz', eaz'⟩ := (both _ iz nz).2
  let H := a + ax'
  have hA : (H : ℝ) = 2 * A + δ := by unfold H; push_cast; linarith
  have hmem {q : ℤ} {r : ℤ} (heq : (q : ℝ) = A + δ - f r)
      {s : ℤ} (hs : f r + A = (s : ℝ)) : H - s = q := by
    apply (Int.cast_inj (α := ℝ)).mp
    push_cast
    linarith
  have hma : H - a ∈ group B8.h := (hmem eax' ha).symm ▸ iax'
  have hmb : H - b ∈ group B8.h := (hmem eay' hb).symm ▸ iay'
  have hmc : H - c ∈ group B8.h := (hmem eaz' hc).symm ▸ iaz'
  have hrange : H ∈ ([-8,-7,-6,-5,-4,-3,-2,-1,0,1,2,3,4,5,6,7,8] : List ℤ) := by
    have bnd : ∀ q ∈ group B8.h, -4 ≤ q ∧ q ≤ 4 := by decide
    obtain ⟨l1, r1⟩ := bnd _ iax
    obtain ⟨l2, r2⟩ := bnd _ iax'
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  have sep {i j p q : ℤ} (hi : i ∈ group B8.h) (hj : j ∈ group B8.h)
      (ep : f i + A = (p : ℝ)) (eq : f j + A = (q : ℝ)) (ne : i ≠ j) : p ≠ q := by
    intro h
    exact ne (Int.cast_inj.mp (G.inj _ (core hi) _ (core hj)
      (add_right_cancel (ep.trans (by rw [h, ← eq])))))
  have hab := sep ix iy ha hb xy
  have hac := sep ix iz ha hc xz
  have hbc := sep iy iz hb hc yz
  have hrefl : reflTriple (group B8.h) a b c = true :=
    List.any_eq_true.mpr ⟨H, hrange, Five.and_eq.mpr
      ⟨Five.and_eq.mpr ⟨List.contains_iff_mem.mpr hma, List.contains_iff_mem.mpr hmb⟩,
        List.contains_iff_mem.mpr hmc⟩⟩
  have exact_only := b8_refl_exact H hrange a iax b iay c iaz hab hac hbc ⟨hma, hmb, hmc⟩
  have not_sing {w : ℤ} (hw : w ∈ group B8.h) (wx : w ≠ k.x) (wy : w ≠ k.y) (wz : w ≠ k.z) :
      Has B8.r (f w) := by
    by_contra nw
    obtain ⟨⟨rw', irw', erw'⟩, ⟨rw2, irw2, erw2⟩⟩ := both _ hw nw
    have hmw : H - rw' ∈ group B8.h := (hmem erw2 erw'.symm).symm ▸ irw2
    rcases exact_only rw' irw' hmw with rfl | rfl | rfl
    · exact wx (Int.cast_inj.mp (G.inj _ (core hw) _ (core ix) (add_right_cancel (erw'.symm.trans ha.symm))))
    · exact wy (Int.cast_inj.mp (G.inj _ (core hw) _ (core iy) (add_right_cancel (erw'.symm.trans hb.symm))))
    · exact wz (Int.cast_inj.mp (G.inj _ (core hw) _ (core iz) (add_right_cancel (erw'.symm.trans hc.symm))))
  have distinct : ∀ q ∈ selections B8.h,
      q.u ≠ q.x ∧ q.u ≠ q.y ∧ q.u ≠ q.z ∧ q.v ≠ q.x ∧ q.v ≠ q.y ∧ q.v ≠ q.z := by decide
  obtain ⟨ux, uy, uz, vx, vy, vz⟩ := distinct k hk
  exact ⟨hrefl, not_sing iu ux uy uz, not_sing iv vx vy vz⟩
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 5600 in
theorem solve8_ok (G : Source B8 e A δ m K L f) (hk : k ∈ selections B8.h)
    (ha : f k.x+M=(a:ℝ)) (hb : f k.y+M=(b:ℝ)) (hc : f k.z+M=(c:ℝ))
    (ac : a ≠ c) (bc : b ≠ c) (h : Bool) (hm : h = false → M = 0)
    (hr : h = true → reflTriple (group B8.h) a b c = true ∧ Has B8.r (f k.u) ∧ Has B8.r (f k.v)) :
    check8 h k a b c = true := by
  let d := den (mark k) a b c
  let n := num (mark k) a b c
  let i' := bot k a b d n k.u
  let j' := bot k a b d n k.v
  have pole : (d:ℝ)*(M-L) = n := G.pole hk ha hb hc rfl rfl
  have dn := pivot_ne (G.hands _ hk) ac bc (d:=d) (n:=n) rfl rfl pole
  obtain ⟨_,_,_,iu,iv,_⟩ := G.hands _ hk
  obtain ⟨ine, ie⟩ := solve_row G hk ha hb dn pole iu
  obtain ⟨jne, je⟩ := solve_row G hk ha hb dn pole iv
  have ng : d*i'*j' ≠ 0 := mul_ne_zero (mul_ne_zero dn ine) jne
  have hp : ((n*i'*j':ℤ):ℝ) = ((d*i'*j':ℤ):ℝ)*(M-L) := by
    push_cast; linear_combination -((i':ℝ)*j')*pole
  have hu : ((top k a b d n k.u*d*j':ℤ):ℝ) = ((d*i'*j':ℤ):ℝ)*(f k.u+M) := by
    push_cast; unfold i' j'; linear_combination -((d:ℝ)*bot k a b d n k.v)*ie
  have hv : ((top k a b d n k.v*d*i':ℤ):ℝ) = ((d*i'*j':ℤ):ℝ)*(f k.v+M) := by
    push_cast; unfold i' j'; linear_combination -((d:ℝ)*bot k a b d n k.u)*je
  apply Five.and_eq.mpr
  refine ⟨bne_iff_ne.mpr ng, ?_⟩
  cases h with
  | false =>
    exact verifiedP G hk ha hb hc ng hp hu hv (by rw [hm rfl]; simp)
  | true =>
    obtain ⟨hrefl, ru, rv⟩ := hr rfl
    obtain ⟨r1, hr1, e1⟩ := scaled ru (d*i'*j')
    obtain ⟨r2, hr2, e2⟩ := scaled rv (d*i'*j')
    let u0 := top k a b d n k.u*d*j'
    let v0 := top k a b d n k.v*d*i'
    have hs : ((u0 - r1:ℤ):ℝ) = ((d*i'*j':ℤ):ℝ)*M := by
      rw [Int.cast_sub, show (u0 : ℝ) = ((d*i'*j':ℤ):ℝ)*(f k.u+M) from hu, e1]; ring
    have hvmem : v0 - (u0 - r1) ∈ table B8.r (d*i'*j') :=
      known ⟨r2, hr2, e2⟩ (by
        rw [Int.cast_sub, hs, show (v0 : ℝ) = ((d*i'*j':ℤ):ℝ)*(f k.v+M) from hv]; ring)
    apply Five.and_eq.mpr
    refine ⟨hrefl, List.any_eq_true.mpr ⟨r1, hr1, Five.and_eq.mpr
      ⟨List.contains_iff_mem.mpr hvmem, verifiedP G hk ha hb hc ng hp hu hv hs⟩⟩⟩
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 5600 in
theorem search8_hit (G : Source B8 e A δ m K L f) : search8 = true := by
  obtain ⟨k, hk, h, U, ⟨a, ia, ha⟩, ⟨b, ib, hb⟩, ⟨c, ic, hc⟩, hm, hr⟩ := b8_refl_anchors G
  obtain ⟨ix, iy, iz, _, _, xy, xz, yz⟩ := G.hands _ hk
  have sep {i j p q : ℤ} (hi : i ∈ group B8.h) (hj : j ∈ group B8.h)
      (ep : (p:ℝ) = f i + U) (eq : (q:ℝ) = f j + U) (ne : i ≠ j) : p ≠ q := by
    intro h
    exact ne (Int.cast_inj.mp (G.inj _ (core hi) _ (core hj)
      (add_right_cancel (ep.symm.trans (by rw [h, eq])))))
  have ab := sep ix iy ha hb xy
  have ac := sep ix iz ha hc xz
  have bc := sep iy iz hb hc yz
  have yes : solve8 h k = true :=
    List.any_eq_true.mpr ⟨a, ia, List.any_eq_true.mpr ⟨b, ib, Five.and_eq.mpr
      ⟨bne_iff_ne.mpr ab, List.any_eq_true.mpr ⟨c, ic, Five.and_eq.mpr
        ⟨Five.and_eq.mpr ⟨bne_iff_ne.mpr ac, bne_iff_ne.mpr bc⟩,
          solve8_ok G hk ha.symm hb.symm hc.symm ac bc h hm (fun ht => hr ht a b c ha.symm hb.symm hc.symm)⟩⟩⟩⟩⟩
  refine List.any_eq_true.mpr ⟨k, hk, Five.or_eq.mpr ?_⟩
  cases h
  · exact .inl yes
  exact .inr yes
end
end Second.Five.Reflect
namespace Second.Five.Reflect
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem any_false_of_forall {L : List Int} {f : Int → Bool}
    (h : ∀ x ∈ L, f x = false) : L.any f = false := by
  induction L with
  | nil => rfl
  | cons a l ih =>
    simp only [List.any_cons, h a (List.mem_cons.mpr (.inl rfl)),
      ih (fun x hx => h x (List.mem_cons.mpr (.inr hx))), Bool.or_false]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem validP_false_of_esc (k : Hand) (a b g p l s : Int) (F Z H R D : List Int)
    (hZ : F.map (· - s) = Z) (hl : s - p = l)
    (hall : Z.all D.contains = true)
    (hesc : escapesP k a b g l s Z H R D = false) :
    validP k a b g p s F H R D = false := by
  unfold validP
  dsimp only
  rw [hZ, hl, hall, Bool.not_true, Bool.false_or, hesc, Bool.and_false]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
theorem cell_8_0_a : solve8 false ⟨B8.h.x,B8.h.y,B8.h.z,B8.h.u,B8.h.v⟩ = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
theorem cell_8_0_b : solve8 true ⟨B8.h.x,B8.h.y,B8.h.z,B8.h.u,B8.h.v⟩ = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
theorem cell_8_0 : (solve8 false ⟨B8.h.x,B8.h.y,B8.h.z,B8.h.u,B8.h.v⟩ || solve8 true ⟨B8.h.x,B8.h.y,B8.h.z,B8.h.u,B8.h.v⟩) = false := by rw [cell_8_0_a, cell_8_0_b]; rfl
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_1_a_a0_b1 : (options B8 false).any (fun c => (-4 : Int) != c && (-2 : Int) != c && check8 false ⟨B8.h.x,B8.h.y,B8.h.u,B8.h.z,B8.h.v⟩ (-4) (-2) c) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_1_a_a0_b2_c1 : check8 false ⟨B8.h.x,B8.h.y,B8.h.u,B8.h.z,B8.h.v⟩ (-4) (-1) (-2) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_1_a_a0_b2_c3 : check8 false ⟨B8.h.x,B8.h.y,B8.h.u,B8.h.z,B8.h.v⟩ (-4) (-1) (1) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_1_a_a0_b2_c4_red : validP ⟨-4,0,2,1,4⟩ (-4) (-1) (-7) (70) (0) [28,7,-14,-2,-56] [28,0,-7,-14,-28] [28,14,7,-7,-14,-28] [56,42,35,28,21,14,7,-7,-14,-21,-28,-35,-42,-56] = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_1_a_a0_b2_c4_val : validP ⟨-4,0,2,1,4⟩ (-4) (-1) (-54432) (544320) (0) [217728,54432,-108864,-15552,-435456] [217728,0,-54432,-108864,-217728] [217728,108864,54432,-54432,-108864,-217728] [435456,326592,272160,217728,163296,108864,54432,-54432,-108864,-163296,-217728,-272160,-326592,-435456] = false := by
  have hs := validP_scale ⟨-4,0,2,1,4⟩ (-4) (-1) (-7) (70) (0) (7776) [28,7,-14,-2,-56] [28,0,-7,-14,-28] [28,14,7,-7,-14,-28] [56,42,35,28,21,14,7,-7,-14,-21,-28,-35,-42,-56] (by decide)
  have hg : (-7 : Int) * (7776) = (-54432) := by decide
  have hp : (70 : Int) * (7776) = (544320) := by decide
  have hs' : (0 : Int) * (7776) = (0) := by decide
  have hF : ([28,7,-14,-2,-56] : List Int).map (· * (7776 : Int)) = [217728,54432,-108864,-15552,-435456] := by decide
  have hH : ([28,0,-7,-14,-28] : List Int).map (· * (7776 : Int)) = [217728,0,-54432,-108864,-217728] := by decide
  have hR : ([28,14,7,-7,-14,-28] : List Int).map (· * (7776 : Int)) = [217728,108864,54432,-54432,-108864,-217728] := by decide
  have hD : ([56,42,35,28,21,14,7,-7,-14,-21,-28,-35,-42,-56] : List Int).map (· * (7776 : Int)) = [435456,326592,272160,217728,163296,108864,54432,-54432,-108864,-163296,-217728,-272160,-326592,-435456] := by decide
  simp only [hg, hp, hs', hF, hH, hR, hD] at hs
  exact hs.trans cell_8_1_a_a0_b2_c4_red
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_1_a_a0_b2_c4 : check8 false ⟨B8.h.x,B8.h.y,B8.h.u,B8.h.z,B8.h.v⟩ (-4) (-1) (2) = false := by
  have hdef : check8 false ⟨B8.h.x,B8.h.y,B8.h.u,B8.h.z,B8.h.v⟩ (-4) (-1) (2) = (true && validP ⟨-4,0,2,1,4⟩ (-4) (-1) (-54432) (544320) (0) [217728,54432,-108864,-15552,-435456] [217728,0,-54432,-108864,-217728] [217728,108864,54432,-54432,-108864,-217728] [435456,326592,272160,217728,163296,108864,54432,-54432,-108864,-163296,-217728,-272160,-326592,-435456]) := rfl
  rw [hdef, cell_8_1_a_a0_b2_c4_val, Bool.and_false]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_1_a_a0_b2_c5 : check8 false ⟨B8.h.x,B8.h.y,B8.h.u,B8.h.z,B8.h.v⟩ (-4) (-1) (4) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_1_a_a0_b2 : (options B8 false).any (fun c => (-4 : Int) != c && (-1 : Int) != c && check8 false ⟨B8.h.x,B8.h.y,B8.h.u,B8.h.z,B8.h.v⟩ (-4) (-1) c) = false := by
  change ([-4,-2,-1,1,2,4] : List Int).any (fun c => (-4 : Int) != c && (-1 : Int) != c && check8 false ⟨B8.h.x,B8.h.y,B8.h.u,B8.h.z,B8.h.v⟩ (-4) (-1) c) = false
  apply any_false_of_forall; intro c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · simp [bne_self_eq_false]
  · rw [cell_8_1_a_a0_b2_c1, Bool.and_false]
  · simp [bne_self_eq_false]
  · rw [cell_8_1_a_a0_b2_c3, Bool.and_false]
  · rw [cell_8_1_a_a0_b2_c4, Bool.and_false]
  · rw [cell_8_1_a_a0_b2_c5, Bool.and_false]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_1_a_a0_b3 : (options B8 false).any (fun c => (-4 : Int) != c && (1 : Int) != c && check8 false ⟨B8.h.x,B8.h.y,B8.h.u,B8.h.z,B8.h.v⟩ (-4) (1) c) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_1_a_a0_b4 : (options B8 false).any (fun c => (-4 : Int) != c && (2 : Int) != c && check8 false ⟨B8.h.x,B8.h.y,B8.h.u,B8.h.z,B8.h.v⟩ (-4) (2) c) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_1_a_a0_b5 : (options B8 false).any (fun c => (-4 : Int) != c && (4 : Int) != c && check8 false ⟨B8.h.x,B8.h.y,B8.h.u,B8.h.z,B8.h.v⟩ (-4) (4) c) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_1_a_a0 : (options B8 false).any (fun b => (-4 : Int) != b && (options B8 false).any (fun c => (-4 : Int) != c && b != c && check8 false ⟨B8.h.x,B8.h.y,B8.h.u,B8.h.z,B8.h.v⟩ (-4) b c)) = false := by
  change ([-4,-2,-1,1,2,4] : List Int).any (fun b => (-4 : Int) != b && (options B8 false).any (fun c => (-4 : Int) != c && b != c && check8 false ⟨B8.h.x,B8.h.y,B8.h.u,B8.h.z,B8.h.v⟩ (-4) b c)) = false
  apply any_false_of_forall; intro b hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
  · simp [bne_self_eq_false]
  · rw [cell_8_1_a_a0_b1, Bool.and_false]
  · rw [cell_8_1_a_a0_b2, Bool.and_false]
  · rw [cell_8_1_a_a0_b3, Bool.and_false]
  · rw [cell_8_1_a_a0_b4, Bool.and_false]
  · rw [cell_8_1_a_a0_b5, Bool.and_false]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_1_a_a1 : (options B8 false).any (fun b => (-2 : Int) != b && (options B8 false).any (fun c => (-2 : Int) != c && b != c && check8 false ⟨B8.h.x,B8.h.y,B8.h.u,B8.h.z,B8.h.v⟩ (-2) b c)) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_1_a_a2 : (options B8 false).any (fun b => (-1 : Int) != b && (options B8 false).any (fun c => (-1 : Int) != c && b != c && check8 false ⟨B8.h.x,B8.h.y,B8.h.u,B8.h.z,B8.h.v⟩ (-1) b c)) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_1_a_a3 : (options B8 false).any (fun b => (1 : Int) != b && (options B8 false).any (fun c => (1 : Int) != c && b != c && check8 false ⟨B8.h.x,B8.h.y,B8.h.u,B8.h.z,B8.h.v⟩ (1) b c)) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_1_a_a4 : (options B8 false).any (fun b => (2 : Int) != b && (options B8 false).any (fun c => (2 : Int) != c && b != c && check8 false ⟨B8.h.x,B8.h.y,B8.h.u,B8.h.z,B8.h.v⟩ (2) b c)) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_1_a_a5_b0 : (options B8 false).any (fun c => (4 : Int) != c && (-4 : Int) != c && check8 false ⟨B8.h.x,B8.h.y,B8.h.u,B8.h.z,B8.h.v⟩ (4) (-4) c) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_1_a_a5_b1 : (options B8 false).any (fun c => (4 : Int) != c && (-2 : Int) != c && check8 false ⟨B8.h.x,B8.h.y,B8.h.u,B8.h.z,B8.h.v⟩ (4) (-2) c) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_1_a_a5_b2 : (options B8 false).any (fun c => (4 : Int) != c && (-1 : Int) != c && check8 false ⟨B8.h.x,B8.h.y,B8.h.u,B8.h.z,B8.h.v⟩ (4) (-1) c) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_1_a_a5_b3_c0 : check8 false ⟨B8.h.x,B8.h.y,B8.h.u,B8.h.z,B8.h.v⟩ (4) (1) (-4) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_1_a_a5_b3_c1_red : validP ⟨-4,0,2,1,4⟩ (4) (1) (7) (70) (0) [28,7,-14,-2,-56] [-28,0,7,14,28] [-28,-14,-7,7,14,28] [-56,-42,-35,-28,-21,-14,-7,7,14,21,28,35,42,56] = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_1_a_a5_b3_c1_val : validP ⟨-4,0,2,1,4⟩ (4) (1) (54432) (544320) (0) [217728,54432,-108864,-15552,-435456] [-217728,0,54432,108864,217728] [-217728,-108864,-54432,54432,108864,217728] [-435456,-326592,-272160,-217728,-163296,-108864,-54432,54432,108864,163296,217728,272160,326592,435456] = false := by
  have hs := validP_scale ⟨-4,0,2,1,4⟩ (4) (1) (7) (70) (0) (7776) [28,7,-14,-2,-56] [-28,0,7,14,28] [-28,-14,-7,7,14,28] [-56,-42,-35,-28,-21,-14,-7,7,14,21,28,35,42,56] (by decide)
  have hg : (7 : Int) * (7776) = (54432) := by decide
  have hp : (70 : Int) * (7776) = (544320) := by decide
  have hs' : (0 : Int) * (7776) = (0) := by decide
  have hF : ([28,7,-14,-2,-56] : List Int).map (· * (7776 : Int)) = [217728,54432,-108864,-15552,-435456] := by decide
  have hH : ([-28,0,7,14,28] : List Int).map (· * (7776 : Int)) = [-217728,0,54432,108864,217728] := by decide
  have hR : ([-28,-14,-7,7,14,28] : List Int).map (· * (7776 : Int)) = [-217728,-108864,-54432,54432,108864,217728] := by decide
  have hD : ([-56,-42,-35,-28,-21,-14,-7,7,14,21,28,35,42,56] : List Int).map (· * (7776 : Int)) = [-435456,-326592,-272160,-217728,-163296,-108864,-54432,54432,108864,163296,217728,272160,326592,435456] := by decide
  simp only [hg, hp, hs', hF, hH, hR, hD] at hs
  exact hs.trans cell_8_1_a_a5_b3_c1_red
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_1_a_a5_b3_c1 : check8 false ⟨B8.h.x,B8.h.y,B8.h.u,B8.h.z,B8.h.v⟩ (4) (1) (-2) = false := by
  have hdef : check8 false ⟨B8.h.x,B8.h.y,B8.h.u,B8.h.z,B8.h.v⟩ (4) (1) (-2) = (true && validP ⟨-4,0,2,1,4⟩ (4) (1) (54432) (544320) (0) [217728,54432,-108864,-15552,-435456] [-217728,0,54432,108864,217728] [-217728,-108864,-54432,54432,108864,217728] [-435456,-326592,-272160,-217728,-163296,-108864,-54432,54432,108864,163296,217728,272160,326592,435456]) := rfl
  rw [hdef, cell_8_1_a_a5_b3_c1_val, Bool.and_false]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_1_a_a5_b3_c2 : check8 false ⟨B8.h.x,B8.h.y,B8.h.u,B8.h.z,B8.h.v⟩ (4) (1) (-1) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_1_a_a5_b3_c4 : check8 false ⟨B8.h.x,B8.h.y,B8.h.u,B8.h.z,B8.h.v⟩ (4) (1) (2) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_1_a_a5_b3 : (options B8 false).any (fun c => (4 : Int) != c && (1 : Int) != c && check8 false ⟨B8.h.x,B8.h.y,B8.h.u,B8.h.z,B8.h.v⟩ (4) (1) c) = false := by
  change ([-4,-2,-1,1,2,4] : List Int).any (fun c => (4 : Int) != c && (1 : Int) != c && check8 false ⟨B8.h.x,B8.h.y,B8.h.u,B8.h.z,B8.h.v⟩ (4) (1) c) = false
  apply any_false_of_forall; intro c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [cell_8_1_a_a5_b3_c0, Bool.and_false]
  · rw [cell_8_1_a_a5_b3_c1, Bool.and_false]
  · rw [cell_8_1_a_a5_b3_c2, Bool.and_false]
  · simp [bne_self_eq_false]
  · rw [cell_8_1_a_a5_b3_c4, Bool.and_false]
  · simp [bne_self_eq_false]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_1_a_a5_b4 : (options B8 false).any (fun c => (4 : Int) != c && (2 : Int) != c && check8 false ⟨B8.h.x,B8.h.y,B8.h.u,B8.h.z,B8.h.v⟩ (4) (2) c) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_1_a_a5 : (options B8 false).any (fun b => (4 : Int) != b && (options B8 false).any (fun c => (4 : Int) != c && b != c && check8 false ⟨B8.h.x,B8.h.y,B8.h.u,B8.h.z,B8.h.v⟩ (4) b c)) = false := by
  change ([-4,-2,-1,1,2,4] : List Int).any (fun b => (4 : Int) != b && (options B8 false).any (fun c => (4 : Int) != c && b != c && check8 false ⟨B8.h.x,B8.h.y,B8.h.u,B8.h.z,B8.h.v⟩ (4) b c)) = false
  apply any_false_of_forall; intro b hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [cell_8_1_a_a5_b0, Bool.and_false]
  · rw [cell_8_1_a_a5_b1, Bool.and_false]
  · rw [cell_8_1_a_a5_b2, Bool.and_false]
  · rw [cell_8_1_a_a5_b3, Bool.and_false]
  · rw [cell_8_1_a_a5_b4, Bool.and_false]
  · simp [bne_self_eq_false]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
theorem cell_8_1_a : solve8 false ⟨B8.h.x,B8.h.y,B8.h.u,B8.h.z,B8.h.v⟩ = false := by
  change ([-4,-2,-1,1,2,4] : List Int).any (fun a => (options B8 false).any (fun b => a != b && (options B8 false).any (fun c => a != c && b != c && check8 false ⟨B8.h.x,B8.h.y,B8.h.u,B8.h.z,B8.h.v⟩ a b c))) = false
  apply any_false_of_forall; intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell_8_1_a_a0
  · exact cell_8_1_a_a1
  · exact cell_8_1_a_a2
  · exact cell_8_1_a_a3
  · exact cell_8_1_a_a4
  · exact cell_8_1_a_a5
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
theorem cell_8_1_b : solve8 true ⟨B8.h.x,B8.h.y,B8.h.u,B8.h.z,B8.h.v⟩ = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
theorem cell_8_1 : (solve8 false ⟨B8.h.x,B8.h.y,B8.h.u,B8.h.z,B8.h.v⟩ || solve8 true ⟨B8.h.x,B8.h.y,B8.h.u,B8.h.z,B8.h.v⟩) = false := by rw [cell_8_1_a, cell_8_1_b]; rfl
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_2_a_a0 : (options B8 false).any (fun b => (-4 : Int) != b && (options B8 false).any (fun c => (-4 : Int) != c && b != c && check8 false ⟨B8.h.x,B8.h.y,B8.h.v,B8.h.z,B8.h.u⟩ (-4) b c)) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_2_a_a1_b0 : (options B8 false).any (fun c => (-2 : Int) != c && (-4 : Int) != c && check8 false ⟨B8.h.x,B8.h.y,B8.h.v,B8.h.z,B8.h.u⟩ (-2) (-4) c) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_2_a_a1_b2 : (options B8 false).any (fun c => (-2 : Int) != c && (-1 : Int) != c && check8 false ⟨B8.h.x,B8.h.y,B8.h.v,B8.h.z,B8.h.u⟩ (-2) (-1) c) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_2_a_a1_b3 : (options B8 false).any (fun c => (-2 : Int) != c && (1 : Int) != c && check8 false ⟨B8.h.x,B8.h.y,B8.h.v,B8.h.z,B8.h.u⟩ (-2) (1) c) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_2_a_a1_b4 : (options B8 false).any (fun c => (-2 : Int) != c && (2 : Int) != c && check8 false ⟨B8.h.x,B8.h.y,B8.h.v,B8.h.z,B8.h.u⟩ (-2) (2) c) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_2_a_a1_b5_c0 : check8 false ⟨B8.h.x,B8.h.y,B8.h.v,B8.h.z,B8.h.u⟩ (-2) (4) (-4) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_2_a_a1_b5_c2 : check8 false ⟨B8.h.x,B8.h.y,B8.h.v,B8.h.z,B8.h.u⟩ (-2) (4) (-1) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_2_a_a1_b5_c3 : check8 false ⟨B8.h.x,B8.h.y,B8.h.v,B8.h.z,B8.h.u⟩ (-2) (4) (1) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_2_a_a1_b5_c4_red : validP ⟨-4,0,4,1,2⟩ (-2) (4) (2) (2) (0) [-4,8,4,6,5] [-8,0,2,4,8] [-8,-4,-2,2,4,8] [-16,-12,-10,-8,-6,-4,-2,2,4,6,8,10,12,16] = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_2_a_a1_b5_c4_val : validP ⟨-4,0,4,1,2⟩ (-2) (4) (14155776) (14155776) (0) [-28311552,56623104,28311552,42467328,35389440] [-56623104,0,14155776,28311552,56623104] [-56623104,-28311552,-14155776,14155776,28311552,56623104] [-113246208,-84934656,-70778880,-56623104,-42467328,-28311552,-14155776,14155776,28311552,42467328,56623104,70778880,84934656,113246208] = false := by
  have hs := validP_scale ⟨-4,0,4,1,2⟩ (-2) (4) (2) (2) (0) (7077888) [-4,8,4,6,5] [-8,0,2,4,8] [-8,-4,-2,2,4,8] [-16,-12,-10,-8,-6,-4,-2,2,4,6,8,10,12,16] (by decide)
  have hg : (2 : Int) * (7077888) = (14155776) := by decide
  have hp : (2 : Int) * (7077888) = (14155776) := by decide
  have hs' : (0 : Int) * (7077888) = (0) := by decide
  have hF : ([-4,8,4,6,5] : List Int).map (· * (7077888 : Int)) = [-28311552,56623104,28311552,42467328,35389440] := by decide
  have hH : ([-8,0,2,4,8] : List Int).map (· * (7077888 : Int)) = [-56623104,0,14155776,28311552,56623104] := by decide
  have hR : ([-8,-4,-2,2,4,8] : List Int).map (· * (7077888 : Int)) = [-56623104,-28311552,-14155776,14155776,28311552,56623104] := by decide
  have hD : ([-16,-12,-10,-8,-6,-4,-2,2,4,6,8,10,12,16] : List Int).map (· * (7077888 : Int)) = [-113246208,-84934656,-70778880,-56623104,-42467328,-28311552,-14155776,14155776,28311552,42467328,56623104,70778880,84934656,113246208] := by decide
  simp only [hg, hp, hs', hF, hH, hR, hD] at hs
  exact hs.trans cell_8_2_a_a1_b5_c4_red
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_2_a_a1_b5_c4 : check8 false ⟨B8.h.x,B8.h.y,B8.h.v,B8.h.z,B8.h.u⟩ (-2) (4) (2) = false := by
  have hdef : check8 false ⟨B8.h.x,B8.h.y,B8.h.v,B8.h.z,B8.h.u⟩ (-2) (4) (2) = (true && validP ⟨-4,0,4,1,2⟩ (-2) (4) (14155776) (14155776) (0) [-28311552,56623104,28311552,42467328,35389440] [-56623104,0,14155776,28311552,56623104] [-56623104,-28311552,-14155776,14155776,28311552,56623104] [-113246208,-84934656,-70778880,-56623104,-42467328,-28311552,-14155776,14155776,28311552,42467328,56623104,70778880,84934656,113246208]) := rfl
  rw [hdef, cell_8_2_a_a1_b5_c4_val, Bool.and_false]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_2_a_a1_b5 : (options B8 false).any (fun c => (-2 : Int) != c && (4 : Int) != c && check8 false ⟨B8.h.x,B8.h.y,B8.h.v,B8.h.z,B8.h.u⟩ (-2) (4) c) = false := by
  change ([-4,-2,-1,1,2,4] : List Int).any (fun c => (-2 : Int) != c && (4 : Int) != c && check8 false ⟨B8.h.x,B8.h.y,B8.h.v,B8.h.z,B8.h.u⟩ (-2) (4) c) = false
  apply any_false_of_forall; intro c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [cell_8_2_a_a1_b5_c0, Bool.and_false]
  · simp [bne_self_eq_false]
  · rw [cell_8_2_a_a1_b5_c2, Bool.and_false]
  · rw [cell_8_2_a_a1_b5_c3, Bool.and_false]
  · rw [cell_8_2_a_a1_b5_c4, Bool.and_false]
  · simp [bne_self_eq_false]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_2_a_a1 : (options B8 false).any (fun b => (-2 : Int) != b && (options B8 false).any (fun c => (-2 : Int) != c && b != c && check8 false ⟨B8.h.x,B8.h.y,B8.h.v,B8.h.z,B8.h.u⟩ (-2) b c)) = false := by
  change ([-4,-2,-1,1,2,4] : List Int).any (fun b => (-2 : Int) != b && (options B8 false).any (fun c => (-2 : Int) != c && b != c && check8 false ⟨B8.h.x,B8.h.y,B8.h.v,B8.h.z,B8.h.u⟩ (-2) b c)) = false
  apply any_false_of_forall; intro b hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [cell_8_2_a_a1_b0, Bool.and_false]
  · simp [bne_self_eq_false]
  · rw [cell_8_2_a_a1_b2, Bool.and_false]
  · rw [cell_8_2_a_a1_b3, Bool.and_false]
  · rw [cell_8_2_a_a1_b4, Bool.and_false]
  · rw [cell_8_2_a_a1_b5, Bool.and_false]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_2_a_a2_b0 : (options B8 false).any (fun c => (-1 : Int) != c && (-4 : Int) != c && check8 false ⟨B8.h.x,B8.h.y,B8.h.v,B8.h.z,B8.h.u⟩ (-1) (-4) c) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_2_a_a2_b1 : (options B8 false).any (fun c => (-1 : Int) != c && (-2 : Int) != c && check8 false ⟨B8.h.x,B8.h.y,B8.h.v,B8.h.z,B8.h.u⟩ (-1) (-2) c) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_2_a_a2_b3 : (options B8 false).any (fun c => (-1 : Int) != c && (1 : Int) != c && check8 false ⟨B8.h.x,B8.h.y,B8.h.v,B8.h.z,B8.h.u⟩ (-1) (1) c) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_2_a_a2_b4_c0_red : validP ⟨-4,0,4,1,2⟩ (-1) (2) (-1) (2) (0) [1,-2,4,-14,10] [4,0,-1,-2,-4] [4,2,1,-1,-2,-4] [8,6,5,4,3,2,1,-1,-2,-3,-4,-5,-6,-8] = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_2_a_a2_b4_c0_val : validP ⟨-4,0,4,1,2⟩ (-1) (2) (-93312) (186624) (0) [93312,-186624,373248,-1306368,933120] [373248,0,-93312,-186624,-373248] [373248,186624,93312,-93312,-186624,-373248] [746496,559872,466560,373248,279936,186624,93312,-93312,-186624,-279936,-373248,-466560,-559872,-746496] = false := by
  have hs := validP_scale ⟨-4,0,4,1,2⟩ (-1) (2) (-1) (2) (0) (93312) [1,-2,4,-14,10] [4,0,-1,-2,-4] [4,2,1,-1,-2,-4] [8,6,5,4,3,2,1,-1,-2,-3,-4,-5,-6,-8] (by decide)
  have hg : (-1 : Int) * (93312) = (-93312) := by decide
  have hp : (2 : Int) * (93312) = (186624) := by decide
  have hs' : (0 : Int) * (93312) = (0) := by decide
  have hF : ([1,-2,4,-14,10] : List Int).map (· * (93312 : Int)) = [93312,-186624,373248,-1306368,933120] := by decide
  have hH : ([4,0,-1,-2,-4] : List Int).map (· * (93312 : Int)) = [373248,0,-93312,-186624,-373248] := by decide
  have hR : ([4,2,1,-1,-2,-4] : List Int).map (· * (93312 : Int)) = [373248,186624,93312,-93312,-186624,-373248] := by decide
  have hD : ([8,6,5,4,3,2,1,-1,-2,-3,-4,-5,-6,-8] : List Int).map (· * (93312 : Int)) = [746496,559872,466560,373248,279936,186624,93312,-93312,-186624,-279936,-373248,-466560,-559872,-746496] := by decide
  simp only [hg, hp, hs', hF, hH, hR, hD] at hs
  exact hs.trans cell_8_2_a_a2_b4_c0_red
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_2_a_a2_b4_c0 : check8 false ⟨B8.h.x,B8.h.y,B8.h.v,B8.h.z,B8.h.u⟩ (-1) (2) (-4) = false := by
  have hdef : check8 false ⟨B8.h.x,B8.h.y,B8.h.v,B8.h.z,B8.h.u⟩ (-1) (2) (-4) = (true && validP ⟨-4,0,4,1,2⟩ (-1) (2) (-93312) (186624) (0) [93312,-186624,373248,-1306368,933120] [373248,0,-93312,-186624,-373248] [373248,186624,93312,-93312,-186624,-373248] [746496,559872,466560,373248,279936,186624,93312,-93312,-186624,-279936,-373248,-466560,-559872,-746496]) := rfl
  rw [hdef, cell_8_2_a_a2_b4_c0_val, Bool.and_false]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_2_a_a2_b4_c1 : check8 false ⟨B8.h.x,B8.h.y,B8.h.v,B8.h.z,B8.h.u⟩ (-1) (2) (-2) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_2_a_a2_b4_c3 : check8 false ⟨B8.h.x,B8.h.y,B8.h.v,B8.h.z,B8.h.u⟩ (-1) (2) (1) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_2_a_a2_b4_c5 : check8 false ⟨B8.h.x,B8.h.y,B8.h.v,B8.h.z,B8.h.u⟩ (-1) (2) (4) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_2_a_a2_b4 : (options B8 false).any (fun c => (-1 : Int) != c && (2 : Int) != c && check8 false ⟨B8.h.x,B8.h.y,B8.h.v,B8.h.z,B8.h.u⟩ (-1) (2) c) = false := by
  change ([-4,-2,-1,1,2,4] : List Int).any (fun c => (-1 : Int) != c && (2 : Int) != c && check8 false ⟨B8.h.x,B8.h.y,B8.h.v,B8.h.z,B8.h.u⟩ (-1) (2) c) = false
  apply any_false_of_forall; intro c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [cell_8_2_a_a2_b4_c0, Bool.and_false]
  · rw [cell_8_2_a_a2_b4_c1, Bool.and_false]
  · simp [bne_self_eq_false]
  · rw [cell_8_2_a_a2_b4_c3, Bool.and_false]
  · simp [bne_self_eq_false]
  · rw [cell_8_2_a_a2_b4_c5, Bool.and_false]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_2_a_a2_b5 : (options B8 false).any (fun c => (-1 : Int) != c && (4 : Int) != c && check8 false ⟨B8.h.x,B8.h.y,B8.h.v,B8.h.z,B8.h.u⟩ (-1) (4) c) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_2_a_a2 : (options B8 false).any (fun b => (-1 : Int) != b && (options B8 false).any (fun c => (-1 : Int) != c && b != c && check8 false ⟨B8.h.x,B8.h.y,B8.h.v,B8.h.z,B8.h.u⟩ (-1) b c)) = false := by
  change ([-4,-2,-1,1,2,4] : List Int).any (fun b => (-1 : Int) != b && (options B8 false).any (fun c => (-1 : Int) != c && b != c && check8 false ⟨B8.h.x,B8.h.y,B8.h.v,B8.h.z,B8.h.u⟩ (-1) b c)) = false
  apply any_false_of_forall; intro b hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [cell_8_2_a_a2_b0, Bool.and_false]
  · rw [cell_8_2_a_a2_b1, Bool.and_false]
  · simp [bne_self_eq_false]
  · rw [cell_8_2_a_a2_b3, Bool.and_false]
  · rw [cell_8_2_a_a2_b4, Bool.and_false]
  · rw [cell_8_2_a_a2_b5, Bool.and_false]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_2_a_a3_b0 : (options B8 false).any (fun c => (1 : Int) != c && (-4 : Int) != c && check8 false ⟨B8.h.x,B8.h.y,B8.h.v,B8.h.z,B8.h.u⟩ (1) (-4) c) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_2_a_a3_b1_c0 : check8 false ⟨B8.h.x,B8.h.y,B8.h.v,B8.h.z,B8.h.u⟩ (1) (-2) (-4) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_2_a_a3_b1_c2 : check8 false ⟨B8.h.x,B8.h.y,B8.h.v,B8.h.z,B8.h.u⟩ (1) (-2) (-1) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_2_a_a3_b1_c4 : check8 false ⟨B8.h.x,B8.h.y,B8.h.v,B8.h.z,B8.h.u⟩ (1) (-2) (2) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_2_a_a3_b1_c5_red : validP ⟨-4,0,4,1,2⟩ (1) (-2) (1) (2) (0) [1,-2,4,-14,10] [-4,0,1,2,4] [-4,-2,-1,1,2,4] [-8,-6,-5,-4,-3,-2,-1,1,2,3,4,5,6,8] = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_2_a_a3_b1_c5_val : validP ⟨-4,0,4,1,2⟩ (1) (-2) (93312) (186624) (0) [93312,-186624,373248,-1306368,933120] [-373248,0,93312,186624,373248] [-373248,-186624,-93312,93312,186624,373248] [-746496,-559872,-466560,-373248,-279936,-186624,-93312,93312,186624,279936,373248,466560,559872,746496] = false := by
  have hs := validP_scale ⟨-4,0,4,1,2⟩ (1) (-2) (1) (2) (0) (93312) [1,-2,4,-14,10] [-4,0,1,2,4] [-4,-2,-1,1,2,4] [-8,-6,-5,-4,-3,-2,-1,1,2,3,4,5,6,8] (by decide)
  have hg : (1 : Int) * (93312) = (93312) := by decide
  have hp : (2 : Int) * (93312) = (186624) := by decide
  have hs' : (0 : Int) * (93312) = (0) := by decide
  have hF : ([1,-2,4,-14,10] : List Int).map (· * (93312 : Int)) = [93312,-186624,373248,-1306368,933120] := by decide
  have hH : ([-4,0,1,2,4] : List Int).map (· * (93312 : Int)) = [-373248,0,93312,186624,373248] := by decide
  have hR : ([-4,-2,-1,1,2,4] : List Int).map (· * (93312 : Int)) = [-373248,-186624,-93312,93312,186624,373248] := by decide
  have hD : ([-8,-6,-5,-4,-3,-2,-1,1,2,3,4,5,6,8] : List Int).map (· * (93312 : Int)) = [-746496,-559872,-466560,-373248,-279936,-186624,-93312,93312,186624,279936,373248,466560,559872,746496] := by decide
  simp only [hg, hp, hs', hF, hH, hR, hD] at hs
  exact hs.trans cell_8_2_a_a3_b1_c5_red
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_2_a_a3_b1_c5 : check8 false ⟨B8.h.x,B8.h.y,B8.h.v,B8.h.z,B8.h.u⟩ (1) (-2) (4) = false := by
  have hdef : check8 false ⟨B8.h.x,B8.h.y,B8.h.v,B8.h.z,B8.h.u⟩ (1) (-2) (4) = (true && validP ⟨-4,0,4,1,2⟩ (1) (-2) (93312) (186624) (0) [93312,-186624,373248,-1306368,933120] [-373248,0,93312,186624,373248] [-373248,-186624,-93312,93312,186624,373248] [-746496,-559872,-466560,-373248,-279936,-186624,-93312,93312,186624,279936,373248,466560,559872,746496]) := rfl
  rw [hdef, cell_8_2_a_a3_b1_c5_val, Bool.and_false]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_2_a_a3_b1 : (options B8 false).any (fun c => (1 : Int) != c && (-2 : Int) != c && check8 false ⟨B8.h.x,B8.h.y,B8.h.v,B8.h.z,B8.h.u⟩ (1) (-2) c) = false := by
  change ([-4,-2,-1,1,2,4] : List Int).any (fun c => (1 : Int) != c && (-2 : Int) != c && check8 false ⟨B8.h.x,B8.h.y,B8.h.v,B8.h.z,B8.h.u⟩ (1) (-2) c) = false
  apply any_false_of_forall; intro c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [cell_8_2_a_a3_b1_c0, Bool.and_false]
  · simp [bne_self_eq_false]
  · rw [cell_8_2_a_a3_b1_c2, Bool.and_false]
  · simp [bne_self_eq_false]
  · rw [cell_8_2_a_a3_b1_c4, Bool.and_false]
  · rw [cell_8_2_a_a3_b1_c5, Bool.and_false]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_2_a_a3_b2 : (options B8 false).any (fun c => (1 : Int) != c && (-1 : Int) != c && check8 false ⟨B8.h.x,B8.h.y,B8.h.v,B8.h.z,B8.h.u⟩ (1) (-1) c) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_2_a_a3_b4 : (options B8 false).any (fun c => (1 : Int) != c && (2 : Int) != c && check8 false ⟨B8.h.x,B8.h.y,B8.h.v,B8.h.z,B8.h.u⟩ (1) (2) c) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_2_a_a3_b5 : (options B8 false).any (fun c => (1 : Int) != c && (4 : Int) != c && check8 false ⟨B8.h.x,B8.h.y,B8.h.v,B8.h.z,B8.h.u⟩ (1) (4) c) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_2_a_a3 : (options B8 false).any (fun b => (1 : Int) != b && (options B8 false).any (fun c => (1 : Int) != c && b != c && check8 false ⟨B8.h.x,B8.h.y,B8.h.v,B8.h.z,B8.h.u⟩ (1) b c)) = false := by
  change ([-4,-2,-1,1,2,4] : List Int).any (fun b => (1 : Int) != b && (options B8 false).any (fun c => (1 : Int) != c && b != c && check8 false ⟨B8.h.x,B8.h.y,B8.h.v,B8.h.z,B8.h.u⟩ (1) b c)) = false
  apply any_false_of_forall; intro b hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [cell_8_2_a_a3_b0, Bool.and_false]
  · rw [cell_8_2_a_a3_b1, Bool.and_false]
  · rw [cell_8_2_a_a3_b2, Bool.and_false]
  · simp [bne_self_eq_false]
  · rw [cell_8_2_a_a3_b4, Bool.and_false]
  · rw [cell_8_2_a_a3_b5, Bool.and_false]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_2_a_a4_b0_c1_red : validP ⟨-4,0,4,1,2⟩ (2) (-4) (-2) (2) (0) [-4,8,4,6,5] [8,0,-2,-4,-8] [8,4,2,-2,-4,-8] [16,12,10,8,6,4,2,-2,-4,-6,-8,-10,-12,-16] = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_2_a_a4_b0_c1_val : validP ⟨-4,0,4,1,2⟩ (2) (-4) (-14155776) (14155776) (0) [-28311552,56623104,28311552,42467328,35389440] [56623104,0,-14155776,-28311552,-56623104] [56623104,28311552,14155776,-14155776,-28311552,-56623104] [113246208,84934656,70778880,56623104,42467328,28311552,14155776,-14155776,-28311552,-42467328,-56623104,-70778880,-84934656,-113246208] = false := by
  have hs := validP_scale ⟨-4,0,4,1,2⟩ (2) (-4) (-2) (2) (0) (7077888) [-4,8,4,6,5] [8,0,-2,-4,-8] [8,4,2,-2,-4,-8] [16,12,10,8,6,4,2,-2,-4,-6,-8,-10,-12,-16] (by decide)
  have hg : (-2 : Int) * (7077888) = (-14155776) := by decide
  have hp : (2 : Int) * (7077888) = (14155776) := by decide
  have hs' : (0 : Int) * (7077888) = (0) := by decide
  have hF : ([-4,8,4,6,5] : List Int).map (· * (7077888 : Int)) = [-28311552,56623104,28311552,42467328,35389440] := by decide
  have hH : ([8,0,-2,-4,-8] : List Int).map (· * (7077888 : Int)) = [56623104,0,-14155776,-28311552,-56623104] := by decide
  have hR : ([8,4,2,-2,-4,-8] : List Int).map (· * (7077888 : Int)) = [56623104,28311552,14155776,-14155776,-28311552,-56623104] := by decide
  have hD : ([16,12,10,8,6,4,2,-2,-4,-6,-8,-10,-12,-16] : List Int).map (· * (7077888 : Int)) = [113246208,84934656,70778880,56623104,42467328,28311552,14155776,-14155776,-28311552,-42467328,-56623104,-70778880,-84934656,-113246208] := by decide
  simp only [hg, hp, hs', hF, hH, hR, hD] at hs
  exact hs.trans cell_8_2_a_a4_b0_c1_red
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_2_a_a4_b0_c1 : check8 false ⟨B8.h.x,B8.h.y,B8.h.v,B8.h.z,B8.h.u⟩ (2) (-4) (-2) = false := by
  have hdef : check8 false ⟨B8.h.x,B8.h.y,B8.h.v,B8.h.z,B8.h.u⟩ (2) (-4) (-2) = (true && validP ⟨-4,0,4,1,2⟩ (2) (-4) (-14155776) (14155776) (0) [-28311552,56623104,28311552,42467328,35389440] [56623104,0,-14155776,-28311552,-56623104] [56623104,28311552,14155776,-14155776,-28311552,-56623104] [113246208,84934656,70778880,56623104,42467328,28311552,14155776,-14155776,-28311552,-42467328,-56623104,-70778880,-84934656,-113246208]) := rfl
  rw [hdef, cell_8_2_a_a4_b0_c1_val, Bool.and_false]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_2_a_a4_b0_c2 : check8 false ⟨B8.h.x,B8.h.y,B8.h.v,B8.h.z,B8.h.u⟩ (2) (-4) (-1) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_2_a_a4_b0_c3 : check8 false ⟨B8.h.x,B8.h.y,B8.h.v,B8.h.z,B8.h.u⟩ (2) (-4) (1) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_2_a_a4_b0_c5 : check8 false ⟨B8.h.x,B8.h.y,B8.h.v,B8.h.z,B8.h.u⟩ (2) (-4) (4) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_2_a_a4_b0 : (options B8 false).any (fun c => (2 : Int) != c && (-4 : Int) != c && check8 false ⟨B8.h.x,B8.h.y,B8.h.v,B8.h.z,B8.h.u⟩ (2) (-4) c) = false := by
  change ([-4,-2,-1,1,2,4] : List Int).any (fun c => (2 : Int) != c && (-4 : Int) != c && check8 false ⟨B8.h.x,B8.h.y,B8.h.v,B8.h.z,B8.h.u⟩ (2) (-4) c) = false
  apply any_false_of_forall; intro c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · simp [bne_self_eq_false]
  · rw [cell_8_2_a_a4_b0_c1, Bool.and_false]
  · rw [cell_8_2_a_a4_b0_c2, Bool.and_false]
  · rw [cell_8_2_a_a4_b0_c3, Bool.and_false]
  · simp [bne_self_eq_false]
  · rw [cell_8_2_a_a4_b0_c5, Bool.and_false]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_2_a_a4_b1 : (options B8 false).any (fun c => (2 : Int) != c && (-2 : Int) != c && check8 false ⟨B8.h.x,B8.h.y,B8.h.v,B8.h.z,B8.h.u⟩ (2) (-2) c) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_2_a_a4_b2 : (options B8 false).any (fun c => (2 : Int) != c && (-1 : Int) != c && check8 false ⟨B8.h.x,B8.h.y,B8.h.v,B8.h.z,B8.h.u⟩ (2) (-1) c) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_2_a_a4_b3 : (options B8 false).any (fun c => (2 : Int) != c && (1 : Int) != c && check8 false ⟨B8.h.x,B8.h.y,B8.h.v,B8.h.z,B8.h.u⟩ (2) (1) c) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_2_a_a4_b5 : (options B8 false).any (fun c => (2 : Int) != c && (4 : Int) != c && check8 false ⟨B8.h.x,B8.h.y,B8.h.v,B8.h.z,B8.h.u⟩ (2) (4) c) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_2_a_a4 : (options B8 false).any (fun b => (2 : Int) != b && (options B8 false).any (fun c => (2 : Int) != c && b != c && check8 false ⟨B8.h.x,B8.h.y,B8.h.v,B8.h.z,B8.h.u⟩ (2) b c)) = false := by
  change ([-4,-2,-1,1,2,4] : List Int).any (fun b => (2 : Int) != b && (options B8 false).any (fun c => (2 : Int) != c && b != c && check8 false ⟨B8.h.x,B8.h.y,B8.h.v,B8.h.z,B8.h.u⟩ (2) b c)) = false
  apply any_false_of_forall; intro b hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [cell_8_2_a_a4_b0, Bool.and_false]
  · rw [cell_8_2_a_a4_b1, Bool.and_false]
  · rw [cell_8_2_a_a4_b2, Bool.and_false]
  · rw [cell_8_2_a_a4_b3, Bool.and_false]
  · simp [bne_self_eq_false]
  · rw [cell_8_2_a_a4_b5, Bool.and_false]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_2_a_a5 : (options B8 false).any (fun b => (4 : Int) != b && (options B8 false).any (fun c => (4 : Int) != c && b != c && check8 false ⟨B8.h.x,B8.h.y,B8.h.v,B8.h.z,B8.h.u⟩ (4) b c)) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
theorem cell_8_2_a : solve8 false ⟨B8.h.x,B8.h.y,B8.h.v,B8.h.z,B8.h.u⟩ = false := by
  change ([-4,-2,-1,1,2,4] : List Int).any (fun a => (options B8 false).any (fun b => a != b && (options B8 false).any (fun c => a != c && b != c && check8 false ⟨B8.h.x,B8.h.y,B8.h.v,B8.h.z,B8.h.u⟩ a b c))) = false
  apply any_false_of_forall; intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell_8_2_a_a0
  · exact cell_8_2_a_a1
  · exact cell_8_2_a_a2
  · exact cell_8_2_a_a3
  · exact cell_8_2_a_a4
  · exact cell_8_2_a_a5
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
theorem cell_8_2_b : solve8 true ⟨B8.h.x,B8.h.y,B8.h.v,B8.h.z,B8.h.u⟩ = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
theorem cell_8_2 : (solve8 false ⟨B8.h.x,B8.h.y,B8.h.v,B8.h.z,B8.h.u⟩ || solve8 true ⟨B8.h.x,B8.h.y,B8.h.v,B8.h.z,B8.h.u⟩) = false := by rw [cell_8_2_a, cell_8_2_b]; rfl
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_3_a_a0_b1_c2 : check8 false ⟨B8.h.x,B8.h.z,B8.h.u,B8.h.y,B8.h.v⟩ (-4) (-2) (-1) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_3_a_a0_b1_c3 : check8 false ⟨B8.h.x,B8.h.z,B8.h.u,B8.h.y,B8.h.v⟩ (-4) (-2) (1) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_3_a_a0_b1_c4_tc : (([-24,-18,-15,-12,-9,-6,-3,3,6,9,12,15,18,24] : List Int).any (tryCoreP ⟨-4,1,2,0,4⟩ (-4) (-2) (3) (14) (0) [-12,-6,6,-9,-24] [-12,0,3,6,12] [-12,-6,-3,3,6,12] [-24,-18,-15,-12,-9,-6,-3,3,6,9,12,15,18,24])) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_3_a_a0_b1_c4_ct : tryContactP ⟨-4,1,2,0,4⟩ (-4) (-2) (3) (14) (0) [-12,-6,6,-9,-24] [-12,0,3,6,12] [-12,-6,-3,3,6,12] [-24,-18,-15,-12,-9,-6,-3,3,6,9,12,15,18,24] (-9) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_3_a_a0_b1_c4_red : validP ⟨-4,1,2,0,4⟩ (-4) (-2) (3) (-14) (0) [-12,-6,6,-9,-24] [-12,0,3,6,12] [-12,-6,-3,3,6,12] [-24,-18,-15,-12,-9,-6,-3,3,6,9,12,15,18,24] = false := by
  have hesc : escapesP ⟨-4,1,2,0,4⟩ (-4) (-2) (3) (14) (0) [-12,-6,6,-9,-24] [-12,0,3,6,12] [-12,-6,-3,3,6,12] [-24,-18,-15,-12,-9,-6,-3,3,6,9,12,15,18,24] = false := by
    unfold escapesP; rw [cell_8_3_a_a0_b1_c4_tc, Bool.false_or]
    apply Bool.eq_false_iff.mpr; intro hall
    have hmem : (-9 : Int) ∈ ([-12,-6,6,-9,-24] : List Int) := by decide
    have hh := List.all_eq_true.mp hall (-9) hmem
    rw [cell_8_3_a_a0_b1_c4_ct] at hh; exact Bool.false_ne_true hh
  have hZ : ([-12,-6,6,-9,-24] : List Int).map (· - (0 : Int)) = [-12,-6,6,-9,-24] := by decide
  have hl : (0 : Int) - (-14) = (14) := by decide
  have hallD : ([-12,-6,6,-9,-24] : List Int).all ([-24,-18,-15,-12,-9,-6,-3,3,6,9,12,15,18,24] : List Int).contains = true := by decide +kernel
  exact validP_false_of_esc ⟨-4,1,2,0,4⟩ (-4) (-2) (3) (-14) (14) (0) [-12,-6,6,-9,-24] [-12,-6,6,-9,-24] [-12,0,3,6,12] [-12,-6,-3,3,6,12] [-24,-18,-15,-12,-9,-6,-3,3,6,9,12,15,18,24] hZ hl hallD hesc
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_3_a_a0_b1_c4_val : validP ⟨-4,1,2,0,4⟩ (-4) (-2) (82944) (-387072) (0) [-331776,-165888,165888,-248832,-663552] [-331776,0,82944,165888,331776] [-331776,-165888,-82944,82944,165888,331776] [-663552,-497664,-414720,-331776,-248832,-165888,-82944,82944,165888,248832,331776,414720,497664,663552] = false := by
  have hs := validP_scale ⟨-4,1,2,0,4⟩ (-4) (-2) (3) (-14) (0) (27648) [-12,-6,6,-9,-24] [-12,0,3,6,12] [-12,-6,-3,3,6,12] [-24,-18,-15,-12,-9,-6,-3,3,6,9,12,15,18,24] (by decide)
  have hg : (3 : Int) * (27648) = (82944) := by decide
  have hp : (-14 : Int) * (27648) = (-387072) := by decide
  have hs' : (0 : Int) * (27648) = (0) := by decide
  have hF : ([-12,-6,6,-9,-24] : List Int).map (· * (27648 : Int)) = [-331776,-165888,165888,-248832,-663552] := by decide
  have hH : ([-12,0,3,6,12] : List Int).map (· * (27648 : Int)) = [-331776,0,82944,165888,331776] := by decide
  have hR : ([-12,-6,-3,3,6,12] : List Int).map (· * (27648 : Int)) = [-331776,-165888,-82944,82944,165888,331776] := by decide
  have hD : ([-24,-18,-15,-12,-9,-6,-3,3,6,9,12,15,18,24] : List Int).map (· * (27648 : Int)) = [-663552,-497664,-414720,-331776,-248832,-165888,-82944,82944,165888,248832,331776,414720,497664,663552] := by decide
  simp only [hg, hp, hs', hF, hH, hR, hD] at hs
  exact hs.trans cell_8_3_a_a0_b1_c4_red
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_3_a_a0_b1_c4 : check8 false ⟨B8.h.x,B8.h.z,B8.h.u,B8.h.y,B8.h.v⟩ (-4) (-2) (2) = false := by
  have hdef : check8 false ⟨B8.h.x,B8.h.z,B8.h.u,B8.h.y,B8.h.v⟩ (-4) (-2) (2) = (true && validP ⟨-4,1,2,0,4⟩ (-4) (-2) (82944) (-387072) (0) [-331776,-165888,165888,-248832,-663552] [-331776,0,82944,165888,331776] [-331776,-165888,-82944,82944,165888,331776] [-663552,-497664,-414720,-331776,-248832,-165888,-82944,82944,165888,248832,331776,414720,497664,663552]) := rfl
  rw [hdef, cell_8_3_a_a0_b1_c4_val, Bool.and_false]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_3_a_a0_b1_c5 : check8 false ⟨B8.h.x,B8.h.z,B8.h.u,B8.h.y,B8.h.v⟩ (-4) (-2) (4) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_3_a_a0_b1 : (options B8 false).any (fun c => (-4 : Int) != c && (-2 : Int) != c && check8 false ⟨B8.h.x,B8.h.z,B8.h.u,B8.h.y,B8.h.v⟩ (-4) (-2) c) = false := by
  change ([-4,-2,-1,1,2,4] : List Int).any (fun c => (-4 : Int) != c && (-2 : Int) != c && check8 false ⟨B8.h.x,B8.h.z,B8.h.u,B8.h.y,B8.h.v⟩ (-4) (-2) c) = false
  apply any_false_of_forall; intro c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · simp [bne_self_eq_false]
  · simp [bne_self_eq_false]
  · rw [cell_8_3_a_a0_b1_c2, Bool.and_false]
  · rw [cell_8_3_a_a0_b1_c3, Bool.and_false]
  · rw [cell_8_3_a_a0_b1_c4, Bool.and_false]
  · rw [cell_8_3_a_a0_b1_c5, Bool.and_false]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_3_a_a0_b2 : (options B8 false).any (fun c => (-4 : Int) != c && (-1 : Int) != c && check8 false ⟨B8.h.x,B8.h.z,B8.h.u,B8.h.y,B8.h.v⟩ (-4) (-1) c) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_3_a_a0_b3 : (options B8 false).any (fun c => (-4 : Int) != c && (1 : Int) != c && check8 false ⟨B8.h.x,B8.h.z,B8.h.u,B8.h.y,B8.h.v⟩ (-4) (1) c) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_3_a_a0_b4 : (options B8 false).any (fun c => (-4 : Int) != c && (2 : Int) != c && check8 false ⟨B8.h.x,B8.h.z,B8.h.u,B8.h.y,B8.h.v⟩ (-4) (2) c) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_3_a_a0_b5 : (options B8 false).any (fun c => (-4 : Int) != c && (4 : Int) != c && check8 false ⟨B8.h.x,B8.h.z,B8.h.u,B8.h.y,B8.h.v⟩ (-4) (4) c) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_3_a_a0 : (options B8 false).any (fun b => (-4 : Int) != b && (options B8 false).any (fun c => (-4 : Int) != c && b != c && check8 false ⟨B8.h.x,B8.h.z,B8.h.u,B8.h.y,B8.h.v⟩ (-4) b c)) = false := by
  change ([-4,-2,-1,1,2,4] : List Int).any (fun b => (-4 : Int) != b && (options B8 false).any (fun c => (-4 : Int) != c && b != c && check8 false ⟨B8.h.x,B8.h.z,B8.h.u,B8.h.y,B8.h.v⟩ (-4) b c)) = false
  apply any_false_of_forall; intro b hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
  · simp [bne_self_eq_false]
  · rw [cell_8_3_a_a0_b1, Bool.and_false]
  · rw [cell_8_3_a_a0_b2, Bool.and_false]
  · rw [cell_8_3_a_a0_b3, Bool.and_false]
  · rw [cell_8_3_a_a0_b4, Bool.and_false]
  · rw [cell_8_3_a_a0_b5, Bool.and_false]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_3_a_a1 : (options B8 false).any (fun b => (-2 : Int) != b && (options B8 false).any (fun c => (-2 : Int) != c && b != c && check8 false ⟨B8.h.x,B8.h.z,B8.h.u,B8.h.y,B8.h.v⟩ (-2) b c)) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_3_a_a2 : (options B8 false).any (fun b => (-1 : Int) != b && (options B8 false).any (fun c => (-1 : Int) != c && b != c && check8 false ⟨B8.h.x,B8.h.z,B8.h.u,B8.h.y,B8.h.v⟩ (-1) b c)) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_3_a_a3 : (options B8 false).any (fun b => (1 : Int) != b && (options B8 false).any (fun c => (1 : Int) != c && b != c && check8 false ⟨B8.h.x,B8.h.z,B8.h.u,B8.h.y,B8.h.v⟩ (1) b c)) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_3_a_a4 : (options B8 false).any (fun b => (2 : Int) != b && (options B8 false).any (fun c => (2 : Int) != c && b != c && check8 false ⟨B8.h.x,B8.h.z,B8.h.u,B8.h.y,B8.h.v⟩ (2) b c)) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_3_a_a5_b0 : (options B8 false).any (fun c => (4 : Int) != c && (-4 : Int) != c && check8 false ⟨B8.h.x,B8.h.z,B8.h.u,B8.h.y,B8.h.v⟩ (4) (-4) c) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_3_a_a5_b1 : (options B8 false).any (fun c => (4 : Int) != c && (-2 : Int) != c && check8 false ⟨B8.h.x,B8.h.z,B8.h.u,B8.h.y,B8.h.v⟩ (4) (-2) c) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_3_a_a5_b2 : (options B8 false).any (fun c => (4 : Int) != c && (-1 : Int) != c && check8 false ⟨B8.h.x,B8.h.z,B8.h.u,B8.h.y,B8.h.v⟩ (4) (-1) c) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_3_a_a5_b3 : (options B8 false).any (fun c => (4 : Int) != c && (1 : Int) != c && check8 false ⟨B8.h.x,B8.h.z,B8.h.u,B8.h.y,B8.h.v⟩ (4) (1) c) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_3_a_a5_b4_c0 : check8 false ⟨B8.h.x,B8.h.z,B8.h.u,B8.h.y,B8.h.v⟩ (4) (2) (-4) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_3_a_a5_b4_c1_tc : (([24,18,15,12,9,6,3,-3,-6,-9,-12,-15,-18,-24] : List Int).any (tryCoreP ⟨-4,1,2,0,4⟩ (4) (2) (-3) (14) (0) [-12,-6,6,-9,-24] [12,0,-3,-6,-12] [12,6,3,-3,-6,-12] [24,18,15,12,9,6,3,-3,-6,-9,-12,-15,-18,-24])) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_3_a_a5_b4_c1_ct : tryContactP ⟨-4,1,2,0,4⟩ (4) (2) (-3) (14) (0) [-12,-6,6,-9,-24] [12,0,-3,-6,-12] [12,6,3,-3,-6,-12] [24,18,15,12,9,6,3,-3,-6,-9,-12,-15,-18,-24] (-9) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_3_a_a5_b4_c1_red : validP ⟨-4,1,2,0,4⟩ (4) (2) (-3) (-14) (0) [-12,-6,6,-9,-24] [12,0,-3,-6,-12] [12,6,3,-3,-6,-12] [24,18,15,12,9,6,3,-3,-6,-9,-12,-15,-18,-24] = false := by
  have hesc : escapesP ⟨-4,1,2,0,4⟩ (4) (2) (-3) (14) (0) [-12,-6,6,-9,-24] [12,0,-3,-6,-12] [12,6,3,-3,-6,-12] [24,18,15,12,9,6,3,-3,-6,-9,-12,-15,-18,-24] = false := by
    unfold escapesP; rw [cell_8_3_a_a5_b4_c1_tc, Bool.false_or]
    apply Bool.eq_false_iff.mpr; intro hall
    have hmem : (-9 : Int) ∈ ([-12,-6,6,-9,-24] : List Int) := by decide
    have hh := List.all_eq_true.mp hall (-9) hmem
    rw [cell_8_3_a_a5_b4_c1_ct] at hh; exact Bool.false_ne_true hh
  have hZ : ([-12,-6,6,-9,-24] : List Int).map (· - (0 : Int)) = [-12,-6,6,-9,-24] := by decide
  have hl : (0 : Int) - (-14) = (14) := by decide
  have hallD : ([-12,-6,6,-9,-24] : List Int).all ([24,18,15,12,9,6,3,-3,-6,-9,-12,-15,-18,-24] : List Int).contains = true := by decide +kernel
  exact validP_false_of_esc ⟨-4,1,2,0,4⟩ (4) (2) (-3) (-14) (14) (0) [-12,-6,6,-9,-24] [-12,-6,6,-9,-24] [12,0,-3,-6,-12] [12,6,3,-3,-6,-12] [24,18,15,12,9,6,3,-3,-6,-9,-12,-15,-18,-24] hZ hl hallD hesc
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_3_a_a5_b4_c1_val : validP ⟨-4,1,2,0,4⟩ (4) (2) (-82944) (-387072) (0) [-331776,-165888,165888,-248832,-663552] [331776,0,-82944,-165888,-331776] [331776,165888,82944,-82944,-165888,-331776] [663552,497664,414720,331776,248832,165888,82944,-82944,-165888,-248832,-331776,-414720,-497664,-663552] = false := by
  have hs := validP_scale ⟨-4,1,2,0,4⟩ (4) (2) (-3) (-14) (0) (27648) [-12,-6,6,-9,-24] [12,0,-3,-6,-12] [12,6,3,-3,-6,-12] [24,18,15,12,9,6,3,-3,-6,-9,-12,-15,-18,-24] (by decide)
  have hg : (-3 : Int) * (27648) = (-82944) := by decide
  have hp : (-14 : Int) * (27648) = (-387072) := by decide
  have hs' : (0 : Int) * (27648) = (0) := by decide
  have hF : ([-12,-6,6,-9,-24] : List Int).map (· * (27648 : Int)) = [-331776,-165888,165888,-248832,-663552] := by decide
  have hH : ([12,0,-3,-6,-12] : List Int).map (· * (27648 : Int)) = [331776,0,-82944,-165888,-331776] := by decide
  have hR : ([12,6,3,-3,-6,-12] : List Int).map (· * (27648 : Int)) = [331776,165888,82944,-82944,-165888,-331776] := by decide
  have hD : ([24,18,15,12,9,6,3,-3,-6,-9,-12,-15,-18,-24] : List Int).map (· * (27648 : Int)) = [663552,497664,414720,331776,248832,165888,82944,-82944,-165888,-248832,-331776,-414720,-497664,-663552] := by decide
  simp only [hg, hp, hs', hF, hH, hR, hD] at hs
  exact hs.trans cell_8_3_a_a5_b4_c1_red
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_3_a_a5_b4_c1 : check8 false ⟨B8.h.x,B8.h.z,B8.h.u,B8.h.y,B8.h.v⟩ (4) (2) (-2) = false := by
  have hdef : check8 false ⟨B8.h.x,B8.h.z,B8.h.u,B8.h.y,B8.h.v⟩ (4) (2) (-2) = (true && validP ⟨-4,1,2,0,4⟩ (4) (2) (-82944) (-387072) (0) [-331776,-165888,165888,-248832,-663552] [331776,0,-82944,-165888,-331776] [331776,165888,82944,-82944,-165888,-331776] [663552,497664,414720,331776,248832,165888,82944,-82944,-165888,-248832,-331776,-414720,-497664,-663552]) := rfl
  rw [hdef, cell_8_3_a_a5_b4_c1_val, Bool.and_false]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_3_a_a5_b4_c2 : check8 false ⟨B8.h.x,B8.h.z,B8.h.u,B8.h.y,B8.h.v⟩ (4) (2) (-1) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_3_a_a5_b4_c3 : check8 false ⟨B8.h.x,B8.h.z,B8.h.u,B8.h.y,B8.h.v⟩ (4) (2) (1) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_3_a_a5_b4 : (options B8 false).any (fun c => (4 : Int) != c && (2 : Int) != c && check8 false ⟨B8.h.x,B8.h.z,B8.h.u,B8.h.y,B8.h.v⟩ (4) (2) c) = false := by
  change ([-4,-2,-1,1,2,4] : List Int).any (fun c => (4 : Int) != c && (2 : Int) != c && check8 false ⟨B8.h.x,B8.h.z,B8.h.u,B8.h.y,B8.h.v⟩ (4) (2) c) = false
  apply any_false_of_forall; intro c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [cell_8_3_a_a5_b4_c0, Bool.and_false]
  · rw [cell_8_3_a_a5_b4_c1, Bool.and_false]
  · rw [cell_8_3_a_a5_b4_c2, Bool.and_false]
  · rw [cell_8_3_a_a5_b4_c3, Bool.and_false]
  · simp [bne_self_eq_false]
  · simp [bne_self_eq_false]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_3_a_a5 : (options B8 false).any (fun b => (4 : Int) != b && (options B8 false).any (fun c => (4 : Int) != c && b != c && check8 false ⟨B8.h.x,B8.h.z,B8.h.u,B8.h.y,B8.h.v⟩ (4) b c)) = false := by
  change ([-4,-2,-1,1,2,4] : List Int).any (fun b => (4 : Int) != b && (options B8 false).any (fun c => (4 : Int) != c && b != c && check8 false ⟨B8.h.x,B8.h.z,B8.h.u,B8.h.y,B8.h.v⟩ (4) b c)) = false
  apply any_false_of_forall; intro b hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [cell_8_3_a_a5_b0, Bool.and_false]
  · rw [cell_8_3_a_a5_b1, Bool.and_false]
  · rw [cell_8_3_a_a5_b2, Bool.and_false]
  · rw [cell_8_3_a_a5_b3, Bool.and_false]
  · rw [cell_8_3_a_a5_b4, Bool.and_false]
  · simp [bne_self_eq_false]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
theorem cell_8_3_a : solve8 false ⟨B8.h.x,B8.h.z,B8.h.u,B8.h.y,B8.h.v⟩ = false := by
  change ([-4,-2,-1,1,2,4] : List Int).any (fun a => (options B8 false).any (fun b => a != b && (options B8 false).any (fun c => a != c && b != c && check8 false ⟨B8.h.x,B8.h.z,B8.h.u,B8.h.y,B8.h.v⟩ a b c))) = false
  apply any_false_of_forall; intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell_8_3_a_a0
  · exact cell_8_3_a_a1
  · exact cell_8_3_a_a2
  · exact cell_8_3_a_a3
  · exact cell_8_3_a_a4
  · exact cell_8_3_a_a5
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
theorem cell_8_3_b : solve8 true ⟨B8.h.x,B8.h.z,B8.h.u,B8.h.y,B8.h.v⟩ = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
theorem cell_8_3 : (solve8 false ⟨B8.h.x,B8.h.z,B8.h.u,B8.h.y,B8.h.v⟩ || solve8 true ⟨B8.h.x,B8.h.z,B8.h.u,B8.h.y,B8.h.v⟩) = false := by rw [cell_8_3_a, cell_8_3_b]; rfl
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_4_a_a0_b1_c2 : check8 false ⟨B8.h.x,B8.h.z,B8.h.v,B8.h.y,B8.h.u⟩ (-4) (-2) (-1) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_4_a_a0_b1_c3 : check8 false ⟨B8.h.x,B8.h.z,B8.h.v,B8.h.y,B8.h.u⟩ (-4) (-2) (1) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_4_a_a0_b1_c4 : check8 false ⟨B8.h.x,B8.h.z,B8.h.v,B8.h.y,B8.h.u⟩ (-4) (-2) (2) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_4_a_a0_b1_c5_red : validP ⟨-4,1,4,0,2⟩ (-4) (-2) (-3) (18) (0) [12,6,-12,8,3] [12,0,-3,-6,-12] [12,6,3,-3,-6,-12] [24,18,15,12,9,6,3,-3,-6,-9,-12,-15,-18,-24] = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_4_a_a0_b1_c5_val : validP ⟨-4,1,4,0,2⟩ (-4) (-2) (-1327104) (7962624) (0) [5308416,2654208,-5308416,3538944,1327104] [5308416,0,-1327104,-2654208,-5308416] [5308416,2654208,1327104,-1327104,-2654208,-5308416] [10616832,7962624,6635520,5308416,3981312,2654208,1327104,-1327104,-2654208,-3981312,-5308416,-6635520,-7962624,-10616832] = false := by
  have hs := validP_scale ⟨-4,1,4,0,2⟩ (-4) (-2) (-3) (18) (0) (442368) [12,6,-12,8,3] [12,0,-3,-6,-12] [12,6,3,-3,-6,-12] [24,18,15,12,9,6,3,-3,-6,-9,-12,-15,-18,-24] (by decide)
  have hg : (-3 : Int) * (442368) = (-1327104) := by decide
  have hp : (18 : Int) * (442368) = (7962624) := by decide
  have hs' : (0 : Int) * (442368) = (0) := by decide
  have hF : ([12,6,-12,8,3] : List Int).map (· * (442368 : Int)) = [5308416,2654208,-5308416,3538944,1327104] := by decide
  have hH : ([12,0,-3,-6,-12] : List Int).map (· * (442368 : Int)) = [5308416,0,-1327104,-2654208,-5308416] := by decide
  have hR : ([12,6,3,-3,-6,-12] : List Int).map (· * (442368 : Int)) = [5308416,2654208,1327104,-1327104,-2654208,-5308416] := by decide
  have hD : ([24,18,15,12,9,6,3,-3,-6,-9,-12,-15,-18,-24] : List Int).map (· * (442368 : Int)) = [10616832,7962624,6635520,5308416,3981312,2654208,1327104,-1327104,-2654208,-3981312,-5308416,-6635520,-7962624,-10616832] := by decide
  simp only [hg, hp, hs', hF, hH, hR, hD] at hs
  exact hs.trans cell_8_4_a_a0_b1_c5_red
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_4_a_a0_b1_c5 : check8 false ⟨B8.h.x,B8.h.z,B8.h.v,B8.h.y,B8.h.u⟩ (-4) (-2) (4) = false := by
  have hdef : check8 false ⟨B8.h.x,B8.h.z,B8.h.v,B8.h.y,B8.h.u⟩ (-4) (-2) (4) = (true && validP ⟨-4,1,4,0,2⟩ (-4) (-2) (-1327104) (7962624) (0) [5308416,2654208,-5308416,3538944,1327104] [5308416,0,-1327104,-2654208,-5308416] [5308416,2654208,1327104,-1327104,-2654208,-5308416] [10616832,7962624,6635520,5308416,3981312,2654208,1327104,-1327104,-2654208,-3981312,-5308416,-6635520,-7962624,-10616832]) := rfl
  rw [hdef, cell_8_4_a_a0_b1_c5_val, Bool.and_false]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_4_a_a0_b1 : (options B8 false).any (fun c => (-4 : Int) != c && (-2 : Int) != c && check8 false ⟨B8.h.x,B8.h.z,B8.h.v,B8.h.y,B8.h.u⟩ (-4) (-2) c) = false := by
  change ([-4,-2,-1,1,2,4] : List Int).any (fun c => (-4 : Int) != c && (-2 : Int) != c && check8 false ⟨B8.h.x,B8.h.z,B8.h.v,B8.h.y,B8.h.u⟩ (-4) (-2) c) = false
  apply any_false_of_forall; intro c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · simp [bne_self_eq_false]
  · simp [bne_self_eq_false]
  · rw [cell_8_4_a_a0_b1_c2, Bool.and_false]
  · rw [cell_8_4_a_a0_b1_c3, Bool.and_false]
  · rw [cell_8_4_a_a0_b1_c4, Bool.and_false]
  · rw [cell_8_4_a_a0_b1_c5, Bool.and_false]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_4_a_a0_b2 : (options B8 false).any (fun c => (-4 : Int) != c && (-1 : Int) != c && check8 false ⟨B8.h.x,B8.h.z,B8.h.v,B8.h.y,B8.h.u⟩ (-4) (-1) c) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_4_a_a0_b3 : (options B8 false).any (fun c => (-4 : Int) != c && (1 : Int) != c && check8 false ⟨B8.h.x,B8.h.z,B8.h.v,B8.h.y,B8.h.u⟩ (-4) (1) c) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_4_a_a0_b4 : (options B8 false).any (fun c => (-4 : Int) != c && (2 : Int) != c && check8 false ⟨B8.h.x,B8.h.z,B8.h.v,B8.h.y,B8.h.u⟩ (-4) (2) c) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_4_a_a0_b5 : (options B8 false).any (fun c => (-4 : Int) != c && (4 : Int) != c && check8 false ⟨B8.h.x,B8.h.z,B8.h.v,B8.h.y,B8.h.u⟩ (-4) (4) c) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_4_a_a0 : (options B8 false).any (fun b => (-4 : Int) != b && (options B8 false).any (fun c => (-4 : Int) != c && b != c && check8 false ⟨B8.h.x,B8.h.z,B8.h.v,B8.h.y,B8.h.u⟩ (-4) b c)) = false := by
  change ([-4,-2,-1,1,2,4] : List Int).any (fun b => (-4 : Int) != b && (options B8 false).any (fun c => (-4 : Int) != c && b != c && check8 false ⟨B8.h.x,B8.h.z,B8.h.v,B8.h.y,B8.h.u⟩ (-4) b c)) = false
  apply any_false_of_forall; intro b hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
  · simp [bne_self_eq_false]
  · rw [cell_8_4_a_a0_b1, Bool.and_false]
  · rw [cell_8_4_a_a0_b2, Bool.and_false]
  · rw [cell_8_4_a_a0_b3, Bool.and_false]
  · rw [cell_8_4_a_a0_b4, Bool.and_false]
  · rw [cell_8_4_a_a0_b5, Bool.and_false]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_4_a_a1_b0_c2 : check8 false ⟨B8.h.x,B8.h.z,B8.h.v,B8.h.y,B8.h.u⟩ (-2) (-4) (-1) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_4_a_a1_b0_c3 : check8 false ⟨B8.h.x,B8.h.z,B8.h.v,B8.h.y,B8.h.u⟩ (-2) (-4) (1) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_4_a_a1_b0_c4_tc : (([24,18,15,12,9,6,3,-3,-6,-9,-12,-15,-18,-24] : List Int).any (tryCoreP ⟨-4,1,4,0,2⟩ (-2) (-4) (-3) (-4) (0) [6,12,-6,9,24] [12,0,-3,-6,-12] [12,6,3,-3,-6,-12] [24,18,15,12,9,6,3,-3,-6,-9,-12,-15,-18,-24])) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_4_a_a1_b0_c4_ct : tryContactP ⟨-4,1,4,0,2⟩ (-2) (-4) (-3) (-4) (0) [6,12,-6,9,24] [12,0,-3,-6,-12] [12,6,3,-3,-6,-12] [24,18,15,12,9,6,3,-3,-6,-9,-12,-15,-18,-24] (9) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_4_a_a1_b0_c4_red : validP ⟨-4,1,4,0,2⟩ (-2) (-4) (-3) (4) (0) [6,12,-6,9,24] [12,0,-3,-6,-12] [12,6,3,-3,-6,-12] [24,18,15,12,9,6,3,-3,-6,-9,-12,-15,-18,-24] = false := by
  have hesc : escapesP ⟨-4,1,4,0,2⟩ (-2) (-4) (-3) (-4) (0) [6,12,-6,9,24] [12,0,-3,-6,-12] [12,6,3,-3,-6,-12] [24,18,15,12,9,6,3,-3,-6,-9,-12,-15,-18,-24] = false := by
    unfold escapesP; rw [cell_8_4_a_a1_b0_c4_tc, Bool.false_or]
    apply Bool.eq_false_iff.mpr; intro hall
    have hmem : (9 : Int) ∈ ([6,12,-6,9,24] : List Int) := by decide
    have hh := List.all_eq_true.mp hall (9) hmem
    rw [cell_8_4_a_a1_b0_c4_ct] at hh; exact Bool.false_ne_true hh
  have hZ : ([6,12,-6,9,24] : List Int).map (· - (0 : Int)) = [6,12,-6,9,24] := by decide
  have hl : (0 : Int) - (4) = (-4) := by decide
  have hallD : ([6,12,-6,9,24] : List Int).all ([24,18,15,12,9,6,3,-3,-6,-9,-12,-15,-18,-24] : List Int).contains = true := by decide +kernel
  exact validP_false_of_esc ⟨-4,1,4,0,2⟩ (-2) (-4) (-3) (4) (-4) (0) [6,12,-6,9,24] [6,12,-6,9,24] [12,0,-3,-6,-12] [12,6,3,-3,-6,-12] [24,18,15,12,9,6,3,-3,-6,-9,-12,-15,-18,-24] hZ hl hallD hesc
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_4_a_a1_b0_c4_val : validP ⟨-4,1,4,0,2⟩ (-2) (-4) (-331776) (442368) (0) [663552,1327104,-663552,995328,2654208] [1327104,0,-331776,-663552,-1327104] [1327104,663552,331776,-331776,-663552,-1327104] [2654208,1990656,1658880,1327104,995328,663552,331776,-331776,-663552,-995328,-1327104,-1658880,-1990656,-2654208] = false := by
  have hs := validP_scale ⟨-4,1,4,0,2⟩ (-2) (-4) (-3) (4) (0) (110592) [6,12,-6,9,24] [12,0,-3,-6,-12] [12,6,3,-3,-6,-12] [24,18,15,12,9,6,3,-3,-6,-9,-12,-15,-18,-24] (by decide)
  have hg : (-3 : Int) * (110592) = (-331776) := by decide
  have hp : (4 : Int) * (110592) = (442368) := by decide
  have hs' : (0 : Int) * (110592) = (0) := by decide
  have hF : ([6,12,-6,9,24] : List Int).map (· * (110592 : Int)) = [663552,1327104,-663552,995328,2654208] := by decide
  have hH : ([12,0,-3,-6,-12] : List Int).map (· * (110592 : Int)) = [1327104,0,-331776,-663552,-1327104] := by decide
  have hR : ([12,6,3,-3,-6,-12] : List Int).map (· * (110592 : Int)) = [1327104,663552,331776,-331776,-663552,-1327104] := by decide
  have hD : ([24,18,15,12,9,6,3,-3,-6,-9,-12,-15,-18,-24] : List Int).map (· * (110592 : Int)) = [2654208,1990656,1658880,1327104,995328,663552,331776,-331776,-663552,-995328,-1327104,-1658880,-1990656,-2654208] := by decide
  simp only [hg, hp, hs', hF, hH, hR, hD] at hs
  exact hs.trans cell_8_4_a_a1_b0_c4_red
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_4_a_a1_b0_c4 : check8 false ⟨B8.h.x,B8.h.z,B8.h.v,B8.h.y,B8.h.u⟩ (-2) (-4) (2) = false := by
  have hdef : check8 false ⟨B8.h.x,B8.h.z,B8.h.v,B8.h.y,B8.h.u⟩ (-2) (-4) (2) = (true && validP ⟨-4,1,4,0,2⟩ (-2) (-4) (-331776) (442368) (0) [663552,1327104,-663552,995328,2654208] [1327104,0,-331776,-663552,-1327104] [1327104,663552,331776,-331776,-663552,-1327104] [2654208,1990656,1658880,1327104,995328,663552,331776,-331776,-663552,-995328,-1327104,-1658880,-1990656,-2654208]) := rfl
  rw [hdef, cell_8_4_a_a1_b0_c4_val, Bool.and_false]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_4_a_a1_b0_c5 : check8 false ⟨B8.h.x,B8.h.z,B8.h.v,B8.h.y,B8.h.u⟩ (-2) (-4) (4) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_4_a_a1_b0 : (options B8 false).any (fun c => (-2 : Int) != c && (-4 : Int) != c && check8 false ⟨B8.h.x,B8.h.z,B8.h.v,B8.h.y,B8.h.u⟩ (-2) (-4) c) = false := by
  change ([-4,-2,-1,1,2,4] : List Int).any (fun c => (-2 : Int) != c && (-4 : Int) != c && check8 false ⟨B8.h.x,B8.h.z,B8.h.v,B8.h.y,B8.h.u⟩ (-2) (-4) c) = false
  apply any_false_of_forall; intro c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · simp [bne_self_eq_false]
  · simp [bne_self_eq_false]
  · rw [cell_8_4_a_a1_b0_c2, Bool.and_false]
  · rw [cell_8_4_a_a1_b0_c3, Bool.and_false]
  · rw [cell_8_4_a_a1_b0_c4, Bool.and_false]
  · rw [cell_8_4_a_a1_b0_c5, Bool.and_false]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_4_a_a1_b2 : (options B8 false).any (fun c => (-2 : Int) != c && (-1 : Int) != c && check8 false ⟨B8.h.x,B8.h.z,B8.h.v,B8.h.y,B8.h.u⟩ (-2) (-1) c) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_4_a_a1_b3 : (options B8 false).any (fun c => (-2 : Int) != c && (1 : Int) != c && check8 false ⟨B8.h.x,B8.h.z,B8.h.v,B8.h.y,B8.h.u⟩ (-2) (1) c) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_4_a_a1_b4 : (options B8 false).any (fun c => (-2 : Int) != c && (2 : Int) != c && check8 false ⟨B8.h.x,B8.h.z,B8.h.v,B8.h.y,B8.h.u⟩ (-2) (2) c) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_4_a_a1_b5 : (options B8 false).any (fun c => (-2 : Int) != c && (4 : Int) != c && check8 false ⟨B8.h.x,B8.h.z,B8.h.v,B8.h.y,B8.h.u⟩ (-2) (4) c) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_4_a_a1 : (options B8 false).any (fun b => (-2 : Int) != b && (options B8 false).any (fun c => (-2 : Int) != c && b != c && check8 false ⟨B8.h.x,B8.h.z,B8.h.v,B8.h.y,B8.h.u⟩ (-2) b c)) = false := by
  change ([-4,-2,-1,1,2,4] : List Int).any (fun b => (-2 : Int) != b && (options B8 false).any (fun c => (-2 : Int) != c && b != c && check8 false ⟨B8.h.x,B8.h.z,B8.h.v,B8.h.y,B8.h.u⟩ (-2) b c)) = false
  apply any_false_of_forall; intro b hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [cell_8_4_a_a1_b0, Bool.and_false]
  · simp [bne_self_eq_false]
  · rw [cell_8_4_a_a1_b2, Bool.and_false]
  · rw [cell_8_4_a_a1_b3, Bool.and_false]
  · rw [cell_8_4_a_a1_b4, Bool.and_false]
  · rw [cell_8_4_a_a1_b5, Bool.and_false]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_4_a_a2 : (options B8 false).any (fun b => (-1 : Int) != b && (options B8 false).any (fun c => (-1 : Int) != c && b != c && check8 false ⟨B8.h.x,B8.h.z,B8.h.v,B8.h.y,B8.h.u⟩ (-1) b c)) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_4_a_a3 : (options B8 false).any (fun b => (1 : Int) != b && (options B8 false).any (fun c => (1 : Int) != c && b != c && check8 false ⟨B8.h.x,B8.h.z,B8.h.v,B8.h.y,B8.h.u⟩ (1) b c)) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_4_a_a4_b0 : (options B8 false).any (fun c => (2 : Int) != c && (-4 : Int) != c && check8 false ⟨B8.h.x,B8.h.z,B8.h.v,B8.h.y,B8.h.u⟩ (2) (-4) c) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_4_a_a4_b1 : (options B8 false).any (fun c => (2 : Int) != c && (-2 : Int) != c && check8 false ⟨B8.h.x,B8.h.z,B8.h.v,B8.h.y,B8.h.u⟩ (2) (-2) c) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_4_a_a4_b2 : (options B8 false).any (fun c => (2 : Int) != c && (-1 : Int) != c && check8 false ⟨B8.h.x,B8.h.z,B8.h.v,B8.h.y,B8.h.u⟩ (2) (-1) c) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_4_a_a4_b3 : (options B8 false).any (fun c => (2 : Int) != c && (1 : Int) != c && check8 false ⟨B8.h.x,B8.h.z,B8.h.v,B8.h.y,B8.h.u⟩ (2) (1) c) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_4_a_a4_b5_c0 : check8 false ⟨B8.h.x,B8.h.z,B8.h.v,B8.h.y,B8.h.u⟩ (2) (4) (-4) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_4_a_a4_b5_c1_tc : (([-24,-18,-15,-12,-9,-6,-3,3,6,9,12,15,18,24] : List Int).any (tryCoreP ⟨-4,1,4,0,2⟩ (2) (4) (3) (-4) (0) [6,12,-6,9,24] [-12,0,3,6,12] [-12,-6,-3,3,6,12] [-24,-18,-15,-12,-9,-6,-3,3,6,9,12,15,18,24])) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_4_a_a4_b5_c1_ct : tryContactP ⟨-4,1,4,0,2⟩ (2) (4) (3) (-4) (0) [6,12,-6,9,24] [-12,0,3,6,12] [-12,-6,-3,3,6,12] [-24,-18,-15,-12,-9,-6,-3,3,6,9,12,15,18,24] (9) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_4_a_a4_b5_c1_red : validP ⟨-4,1,4,0,2⟩ (2) (4) (3) (4) (0) [6,12,-6,9,24] [-12,0,3,6,12] [-12,-6,-3,3,6,12] [-24,-18,-15,-12,-9,-6,-3,3,6,9,12,15,18,24] = false := by
  have hesc : escapesP ⟨-4,1,4,0,2⟩ (2) (4) (3) (-4) (0) [6,12,-6,9,24] [-12,0,3,6,12] [-12,-6,-3,3,6,12] [-24,-18,-15,-12,-9,-6,-3,3,6,9,12,15,18,24] = false := by
    unfold escapesP; rw [cell_8_4_a_a4_b5_c1_tc, Bool.false_or]
    apply Bool.eq_false_iff.mpr; intro hall
    have hmem : (9 : Int) ∈ ([6,12,-6,9,24] : List Int) := by decide
    have hh := List.all_eq_true.mp hall (9) hmem
    rw [cell_8_4_a_a4_b5_c1_ct] at hh; exact Bool.false_ne_true hh
  have hZ : ([6,12,-6,9,24] : List Int).map (· - (0 : Int)) = [6,12,-6,9,24] := by decide
  have hl : (0 : Int) - (4) = (-4) := by decide
  have hallD : ([6,12,-6,9,24] : List Int).all ([-24,-18,-15,-12,-9,-6,-3,3,6,9,12,15,18,24] : List Int).contains = true := by decide +kernel
  exact validP_false_of_esc ⟨-4,1,4,0,2⟩ (2) (4) (3) (4) (-4) (0) [6,12,-6,9,24] [6,12,-6,9,24] [-12,0,3,6,12] [-12,-6,-3,3,6,12] [-24,-18,-15,-12,-9,-6,-3,3,6,9,12,15,18,24] hZ hl hallD hesc
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_4_a_a4_b5_c1_val : validP ⟨-4,1,4,0,2⟩ (2) (4) (331776) (442368) (0) [663552,1327104,-663552,995328,2654208] [-1327104,0,331776,663552,1327104] [-1327104,-663552,-331776,331776,663552,1327104] [-2654208,-1990656,-1658880,-1327104,-995328,-663552,-331776,331776,663552,995328,1327104,1658880,1990656,2654208] = false := by
  have hs := validP_scale ⟨-4,1,4,0,2⟩ (2) (4) (3) (4) (0) (110592) [6,12,-6,9,24] [-12,0,3,6,12] [-12,-6,-3,3,6,12] [-24,-18,-15,-12,-9,-6,-3,3,6,9,12,15,18,24] (by decide)
  have hg : (3 : Int) * (110592) = (331776) := by decide
  have hp : (4 : Int) * (110592) = (442368) := by decide
  have hs' : (0 : Int) * (110592) = (0) := by decide
  have hF : ([6,12,-6,9,24] : List Int).map (· * (110592 : Int)) = [663552,1327104,-663552,995328,2654208] := by decide
  have hH : ([-12,0,3,6,12] : List Int).map (· * (110592 : Int)) = [-1327104,0,331776,663552,1327104] := by decide
  have hR : ([-12,-6,-3,3,6,12] : List Int).map (· * (110592 : Int)) = [-1327104,-663552,-331776,331776,663552,1327104] := by decide
  have hD : ([-24,-18,-15,-12,-9,-6,-3,3,6,9,12,15,18,24] : List Int).map (· * (110592 : Int)) = [-2654208,-1990656,-1658880,-1327104,-995328,-663552,-331776,331776,663552,995328,1327104,1658880,1990656,2654208] := by decide
  simp only [hg, hp, hs', hF, hH, hR, hD] at hs
  exact hs.trans cell_8_4_a_a4_b5_c1_red
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_4_a_a4_b5_c1 : check8 false ⟨B8.h.x,B8.h.z,B8.h.v,B8.h.y,B8.h.u⟩ (2) (4) (-2) = false := by
  have hdef : check8 false ⟨B8.h.x,B8.h.z,B8.h.v,B8.h.y,B8.h.u⟩ (2) (4) (-2) = (true && validP ⟨-4,1,4,0,2⟩ (2) (4) (331776) (442368) (0) [663552,1327104,-663552,995328,2654208] [-1327104,0,331776,663552,1327104] [-1327104,-663552,-331776,331776,663552,1327104] [-2654208,-1990656,-1658880,-1327104,-995328,-663552,-331776,331776,663552,995328,1327104,1658880,1990656,2654208]) := rfl
  rw [hdef, cell_8_4_a_a4_b5_c1_val, Bool.and_false]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_4_a_a4_b5_c2 : check8 false ⟨B8.h.x,B8.h.z,B8.h.v,B8.h.y,B8.h.u⟩ (2) (4) (-1) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_4_a_a4_b5_c3 : check8 false ⟨B8.h.x,B8.h.z,B8.h.v,B8.h.y,B8.h.u⟩ (2) (4) (1) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_4_a_a4_b5 : (options B8 false).any (fun c => (2 : Int) != c && (4 : Int) != c && check8 false ⟨B8.h.x,B8.h.z,B8.h.v,B8.h.y,B8.h.u⟩ (2) (4) c) = false := by
  change ([-4,-2,-1,1,2,4] : List Int).any (fun c => (2 : Int) != c && (4 : Int) != c && check8 false ⟨B8.h.x,B8.h.z,B8.h.v,B8.h.y,B8.h.u⟩ (2) (4) c) = false
  apply any_false_of_forall; intro c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [cell_8_4_a_a4_b5_c0, Bool.and_false]
  · rw [cell_8_4_a_a4_b5_c1, Bool.and_false]
  · rw [cell_8_4_a_a4_b5_c2, Bool.and_false]
  · rw [cell_8_4_a_a4_b5_c3, Bool.and_false]
  · simp [bne_self_eq_false]
  · simp [bne_self_eq_false]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_4_a_a4 : (options B8 false).any (fun b => (2 : Int) != b && (options B8 false).any (fun c => (2 : Int) != c && b != c && check8 false ⟨B8.h.x,B8.h.z,B8.h.v,B8.h.y,B8.h.u⟩ (2) b c)) = false := by
  change ([-4,-2,-1,1,2,4] : List Int).any (fun b => (2 : Int) != b && (options B8 false).any (fun c => (2 : Int) != c && b != c && check8 false ⟨B8.h.x,B8.h.z,B8.h.v,B8.h.y,B8.h.u⟩ (2) b c)) = false
  apply any_false_of_forall; intro b hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [cell_8_4_a_a4_b0, Bool.and_false]
  · rw [cell_8_4_a_a4_b1, Bool.and_false]
  · rw [cell_8_4_a_a4_b2, Bool.and_false]
  · rw [cell_8_4_a_a4_b3, Bool.and_false]
  · simp [bne_self_eq_false]
  · rw [cell_8_4_a_a4_b5, Bool.and_false]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_4_a_a5_b0 : (options B8 false).any (fun c => (4 : Int) != c && (-4 : Int) != c && check8 false ⟨B8.h.x,B8.h.z,B8.h.v,B8.h.y,B8.h.u⟩ (4) (-4) c) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_4_a_a5_b1 : (options B8 false).any (fun c => (4 : Int) != c && (-2 : Int) != c && check8 false ⟨B8.h.x,B8.h.z,B8.h.v,B8.h.y,B8.h.u⟩ (4) (-2) c) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_4_a_a5_b2 : (options B8 false).any (fun c => (4 : Int) != c && (-1 : Int) != c && check8 false ⟨B8.h.x,B8.h.z,B8.h.v,B8.h.y,B8.h.u⟩ (4) (-1) c) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_4_a_a5_b3 : (options B8 false).any (fun c => (4 : Int) != c && (1 : Int) != c && check8 false ⟨B8.h.x,B8.h.z,B8.h.v,B8.h.y,B8.h.u⟩ (4) (1) c) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_4_a_a5_b4_c0_red : validP ⟨-4,1,4,0,2⟩ (4) (2) (3) (18) (0) [12,6,-12,8,3] [-12,0,3,6,12] [-12,-6,-3,3,6,12] [-24,-18,-15,-12,-9,-6,-3,3,6,9,12,15,18,24] = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_4_a_a5_b4_c0_val : validP ⟨-4,1,4,0,2⟩ (4) (2) (1327104) (7962624) (0) [5308416,2654208,-5308416,3538944,1327104] [-5308416,0,1327104,2654208,5308416] [-5308416,-2654208,-1327104,1327104,2654208,5308416] [-10616832,-7962624,-6635520,-5308416,-3981312,-2654208,-1327104,1327104,2654208,3981312,5308416,6635520,7962624,10616832] = false := by
  have hs := validP_scale ⟨-4,1,4,0,2⟩ (4) (2) (3) (18) (0) (442368) [12,6,-12,8,3] [-12,0,3,6,12] [-12,-6,-3,3,6,12] [-24,-18,-15,-12,-9,-6,-3,3,6,9,12,15,18,24] (by decide)
  have hg : (3 : Int) * (442368) = (1327104) := by decide
  have hp : (18 : Int) * (442368) = (7962624) := by decide
  have hs' : (0 : Int) * (442368) = (0) := by decide
  have hF : ([12,6,-12,8,3] : List Int).map (· * (442368 : Int)) = [5308416,2654208,-5308416,3538944,1327104] := by decide
  have hH : ([-12,0,3,6,12] : List Int).map (· * (442368 : Int)) = [-5308416,0,1327104,2654208,5308416] := by decide
  have hR : ([-12,-6,-3,3,6,12] : List Int).map (· * (442368 : Int)) = [-5308416,-2654208,-1327104,1327104,2654208,5308416] := by decide
  have hD : ([-24,-18,-15,-12,-9,-6,-3,3,6,9,12,15,18,24] : List Int).map (· * (442368 : Int)) = [-10616832,-7962624,-6635520,-5308416,-3981312,-2654208,-1327104,1327104,2654208,3981312,5308416,6635520,7962624,10616832] := by decide
  simp only [hg, hp, hs', hF, hH, hR, hD] at hs
  exact hs.trans cell_8_4_a_a5_b4_c0_red
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_4_a_a5_b4_c0 : check8 false ⟨B8.h.x,B8.h.z,B8.h.v,B8.h.y,B8.h.u⟩ (4) (2) (-4) = false := by
  have hdef : check8 false ⟨B8.h.x,B8.h.z,B8.h.v,B8.h.y,B8.h.u⟩ (4) (2) (-4) = (true && validP ⟨-4,1,4,0,2⟩ (4) (2) (1327104) (7962624) (0) [5308416,2654208,-5308416,3538944,1327104] [-5308416,0,1327104,2654208,5308416] [-5308416,-2654208,-1327104,1327104,2654208,5308416] [-10616832,-7962624,-6635520,-5308416,-3981312,-2654208,-1327104,1327104,2654208,3981312,5308416,6635520,7962624,10616832]) := rfl
  rw [hdef, cell_8_4_a_a5_b4_c0_val, Bool.and_false]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_4_a_a5_b4_c1 : check8 false ⟨B8.h.x,B8.h.z,B8.h.v,B8.h.y,B8.h.u⟩ (4) (2) (-2) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_4_a_a5_b4_c2 : check8 false ⟨B8.h.x,B8.h.z,B8.h.v,B8.h.y,B8.h.u⟩ (4) (2) (-1) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_4_a_a5_b4_c3 : check8 false ⟨B8.h.x,B8.h.z,B8.h.v,B8.h.y,B8.h.u⟩ (4) (2) (1) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_4_a_a5_b4 : (options B8 false).any (fun c => (4 : Int) != c && (2 : Int) != c && check8 false ⟨B8.h.x,B8.h.z,B8.h.v,B8.h.y,B8.h.u⟩ (4) (2) c) = false := by
  change ([-4,-2,-1,1,2,4] : List Int).any (fun c => (4 : Int) != c && (2 : Int) != c && check8 false ⟨B8.h.x,B8.h.z,B8.h.v,B8.h.y,B8.h.u⟩ (4) (2) c) = false
  apply any_false_of_forall; intro c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [cell_8_4_a_a5_b4_c0, Bool.and_false]
  · rw [cell_8_4_a_a5_b4_c1, Bool.and_false]
  · rw [cell_8_4_a_a5_b4_c2, Bool.and_false]
  · rw [cell_8_4_a_a5_b4_c3, Bool.and_false]
  · simp [bne_self_eq_false]
  · simp [bne_self_eq_false]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_4_a_a5 : (options B8 false).any (fun b => (4 : Int) != b && (options B8 false).any (fun c => (4 : Int) != c && b != c && check8 false ⟨B8.h.x,B8.h.z,B8.h.v,B8.h.y,B8.h.u⟩ (4) b c)) = false := by
  change ([-4,-2,-1,1,2,4] : List Int).any (fun b => (4 : Int) != b && (options B8 false).any (fun c => (4 : Int) != c && b != c && check8 false ⟨B8.h.x,B8.h.z,B8.h.v,B8.h.y,B8.h.u⟩ (4) b c)) = false
  apply any_false_of_forall; intro b hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [cell_8_4_a_a5_b0, Bool.and_false]
  · rw [cell_8_4_a_a5_b1, Bool.and_false]
  · rw [cell_8_4_a_a5_b2, Bool.and_false]
  · rw [cell_8_4_a_a5_b3, Bool.and_false]
  · rw [cell_8_4_a_a5_b4, Bool.and_false]
  · simp [bne_self_eq_false]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
theorem cell_8_4_a : solve8 false ⟨B8.h.x,B8.h.z,B8.h.v,B8.h.y,B8.h.u⟩ = false := by
  change ([-4,-2,-1,1,2,4] : List Int).any (fun a => (options B8 false).any (fun b => a != b && (options B8 false).any (fun c => a != c && b != c && check8 false ⟨B8.h.x,B8.h.z,B8.h.v,B8.h.y,B8.h.u⟩ a b c))) = false
  apply any_false_of_forall; intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell_8_4_a_a0
  · exact cell_8_4_a_a1
  · exact cell_8_4_a_a2
  · exact cell_8_4_a_a3
  · exact cell_8_4_a_a4
  · exact cell_8_4_a_a5
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
theorem cell_8_4_b : solve8 true ⟨B8.h.x,B8.h.z,B8.h.v,B8.h.y,B8.h.u⟩ = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
theorem cell_8_4 : (solve8 false ⟨B8.h.x,B8.h.z,B8.h.v,B8.h.y,B8.h.u⟩ || solve8 true ⟨B8.h.x,B8.h.z,B8.h.v,B8.h.y,B8.h.u⟩) = false := by rw [cell_8_4_a, cell_8_4_b]; rfl
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_5_a_a0_b1 : (options B8 false).any (fun c => (-4 : Int) != c && (-2 : Int) != c && check8 false ⟨B8.h.x,B8.h.u,B8.h.v,B8.h.y,B8.h.z⟩ (-4) (-2) c) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_5_a_a0_b2_c1 : check8 false ⟨B8.h.x,B8.h.u,B8.h.v,B8.h.y,B8.h.z⟩ (-4) (-1) (-2) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_5_a_a0_b2_c3 : check8 false ⟨B8.h.x,B8.h.u,B8.h.v,B8.h.y,B8.h.z⟩ (-4) (-1) (1) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_5_a_a0_b2_c4 : check8 false ⟨B8.h.x,B8.h.u,B8.h.v,B8.h.y,B8.h.z⟩ (-4) (-1) (2) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_5_a_a0_b2_c5_red : validP ⟨-4,2,4,0,1⟩ (-4) (-1) (-3) (18) (0) [12,3,-12,8,6] [12,0,-3,-6,-12] [12,6,3,-3,-6,-12] [24,18,15,12,9,6,3,-3,-6,-9,-12,-15,-18,-24] = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_5_a_a0_b2_c5_val : validP ⟨-4,2,4,0,1⟩ (-4) (-1) (-3732480) (22394880) (0) [14929920,3732480,-14929920,9953280,7464960] [14929920,0,-3732480,-7464960,-14929920] [14929920,7464960,3732480,-3732480,-7464960,-14929920] [29859840,22394880,18662400,14929920,11197440,7464960,3732480,-3732480,-7464960,-11197440,-14929920,-18662400,-22394880,-29859840] = false := by
  have hs := validP_scale ⟨-4,2,4,0,1⟩ (-4) (-1) (-3) (18) (0) (1244160) [12,3,-12,8,6] [12,0,-3,-6,-12] [12,6,3,-3,-6,-12] [24,18,15,12,9,6,3,-3,-6,-9,-12,-15,-18,-24] (by decide)
  have hg : (-3 : Int) * (1244160) = (-3732480) := by decide
  have hp : (18 : Int) * (1244160) = (22394880) := by decide
  have hs' : (0 : Int) * (1244160) = (0) := by decide
  have hF : ([12,3,-12,8,6] : List Int).map (· * (1244160 : Int)) = [14929920,3732480,-14929920,9953280,7464960] := by decide
  have hH : ([12,0,-3,-6,-12] : List Int).map (· * (1244160 : Int)) = [14929920,0,-3732480,-7464960,-14929920] := by decide
  have hR : ([12,6,3,-3,-6,-12] : List Int).map (· * (1244160 : Int)) = [14929920,7464960,3732480,-3732480,-7464960,-14929920] := by decide
  have hD : ([24,18,15,12,9,6,3,-3,-6,-9,-12,-15,-18,-24] : List Int).map (· * (1244160 : Int)) = [29859840,22394880,18662400,14929920,11197440,7464960,3732480,-3732480,-7464960,-11197440,-14929920,-18662400,-22394880,-29859840] := by decide
  simp only [hg, hp, hs', hF, hH, hR, hD] at hs
  exact hs.trans cell_8_5_a_a0_b2_c5_red
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_5_a_a0_b2_c5 : check8 false ⟨B8.h.x,B8.h.u,B8.h.v,B8.h.y,B8.h.z⟩ (-4) (-1) (4) = false := by
  have hdef : check8 false ⟨B8.h.x,B8.h.u,B8.h.v,B8.h.y,B8.h.z⟩ (-4) (-1) (4) = (true && validP ⟨-4,2,4,0,1⟩ (-4) (-1) (-3732480) (22394880) (0) [14929920,3732480,-14929920,9953280,7464960] [14929920,0,-3732480,-7464960,-14929920] [14929920,7464960,3732480,-3732480,-7464960,-14929920] [29859840,22394880,18662400,14929920,11197440,7464960,3732480,-3732480,-7464960,-11197440,-14929920,-18662400,-22394880,-29859840]) := rfl
  rw [hdef, cell_8_5_a_a0_b2_c5_val, Bool.and_false]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_5_a_a0_b2 : (options B8 false).any (fun c => (-4 : Int) != c && (-1 : Int) != c && check8 false ⟨B8.h.x,B8.h.u,B8.h.v,B8.h.y,B8.h.z⟩ (-4) (-1) c) = false := by
  change ([-4,-2,-1,1,2,4] : List Int).any (fun c => (-4 : Int) != c && (-1 : Int) != c && check8 false ⟨B8.h.x,B8.h.u,B8.h.v,B8.h.y,B8.h.z⟩ (-4) (-1) c) = false
  apply any_false_of_forall; intro c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · simp [bne_self_eq_false]
  · rw [cell_8_5_a_a0_b2_c1, Bool.and_false]
  · simp [bne_self_eq_false]
  · rw [cell_8_5_a_a0_b2_c3, Bool.and_false]
  · rw [cell_8_5_a_a0_b2_c4, Bool.and_false]
  · rw [cell_8_5_a_a0_b2_c5, Bool.and_false]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_5_a_a0_b3 : (options B8 false).any (fun c => (-4 : Int) != c && (1 : Int) != c && check8 false ⟨B8.h.x,B8.h.u,B8.h.v,B8.h.y,B8.h.z⟩ (-4) (1) c) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_5_a_a0_b4 : (options B8 false).any (fun c => (-4 : Int) != c && (2 : Int) != c && check8 false ⟨B8.h.x,B8.h.u,B8.h.v,B8.h.y,B8.h.z⟩ (-4) (2) c) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_5_a_a0_b5 : (options B8 false).any (fun c => (-4 : Int) != c && (4 : Int) != c && check8 false ⟨B8.h.x,B8.h.u,B8.h.v,B8.h.y,B8.h.z⟩ (-4) (4) c) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_5_a_a0 : (options B8 false).any (fun b => (-4 : Int) != b && (options B8 false).any (fun c => (-4 : Int) != c && b != c && check8 false ⟨B8.h.x,B8.h.u,B8.h.v,B8.h.y,B8.h.z⟩ (-4) b c)) = false := by
  change ([-4,-2,-1,1,2,4] : List Int).any (fun b => (-4 : Int) != b && (options B8 false).any (fun c => (-4 : Int) != c && b != c && check8 false ⟨B8.h.x,B8.h.u,B8.h.v,B8.h.y,B8.h.z⟩ (-4) b c)) = false
  apply any_false_of_forall; intro b hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
  · simp [bne_self_eq_false]
  · rw [cell_8_5_a_a0_b1, Bool.and_false]
  · rw [cell_8_5_a_a0_b2, Bool.and_false]
  · rw [cell_8_5_a_a0_b3, Bool.and_false]
  · rw [cell_8_5_a_a0_b4, Bool.and_false]
  · rw [cell_8_5_a_a0_b5, Bool.and_false]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_5_a_a1 : (options B8 false).any (fun b => (-2 : Int) != b && (options B8 false).any (fun c => (-2 : Int) != c && b != c && check8 false ⟨B8.h.x,B8.h.u,B8.h.v,B8.h.y,B8.h.z⟩ (-2) b c)) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_5_a_a2 : (options B8 false).any (fun b => (-1 : Int) != b && (options B8 false).any (fun c => (-1 : Int) != c && b != c && check8 false ⟨B8.h.x,B8.h.u,B8.h.v,B8.h.y,B8.h.z⟩ (-1) b c)) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_5_a_a3 : (options B8 false).any (fun b => (1 : Int) != b && (options B8 false).any (fun c => (1 : Int) != c && b != c && check8 false ⟨B8.h.x,B8.h.u,B8.h.v,B8.h.y,B8.h.z⟩ (1) b c)) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_5_a_a4 : (options B8 false).any (fun b => (2 : Int) != b && (options B8 false).any (fun c => (2 : Int) != c && b != c && check8 false ⟨B8.h.x,B8.h.u,B8.h.v,B8.h.y,B8.h.z⟩ (2) b c)) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_5_a_a5_b0 : (options B8 false).any (fun c => (4 : Int) != c && (-4 : Int) != c && check8 false ⟨B8.h.x,B8.h.u,B8.h.v,B8.h.y,B8.h.z⟩ (4) (-4) c) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_5_a_a5_b1 : (options B8 false).any (fun c => (4 : Int) != c && (-2 : Int) != c && check8 false ⟨B8.h.x,B8.h.u,B8.h.v,B8.h.y,B8.h.z⟩ (4) (-2) c) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_5_a_a5_b2 : (options B8 false).any (fun c => (4 : Int) != c && (-1 : Int) != c && check8 false ⟨B8.h.x,B8.h.u,B8.h.v,B8.h.y,B8.h.z⟩ (4) (-1) c) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_5_a_a5_b3_c0_red : validP ⟨-4,2,4,0,1⟩ (4) (1) (3) (18) (0) [12,3,-12,8,6] [-12,0,3,6,12] [-12,-6,-3,3,6,12] [-24,-18,-15,-12,-9,-6,-3,3,6,9,12,15,18,24] = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_5_a_a5_b3_c0_val : validP ⟨-4,2,4,0,1⟩ (4) (1) (3732480) (22394880) (0) [14929920,3732480,-14929920,9953280,7464960] [-14929920,0,3732480,7464960,14929920] [-14929920,-7464960,-3732480,3732480,7464960,14929920] [-29859840,-22394880,-18662400,-14929920,-11197440,-7464960,-3732480,3732480,7464960,11197440,14929920,18662400,22394880,29859840] = false := by
  have hs := validP_scale ⟨-4,2,4,0,1⟩ (4) (1) (3) (18) (0) (1244160) [12,3,-12,8,6] [-12,0,3,6,12] [-12,-6,-3,3,6,12] [-24,-18,-15,-12,-9,-6,-3,3,6,9,12,15,18,24] (by decide)
  have hg : (3 : Int) * (1244160) = (3732480) := by decide
  have hp : (18 : Int) * (1244160) = (22394880) := by decide
  have hs' : (0 : Int) * (1244160) = (0) := by decide
  have hF : ([12,3,-12,8,6] : List Int).map (· * (1244160 : Int)) = [14929920,3732480,-14929920,9953280,7464960] := by decide
  have hH : ([-12,0,3,6,12] : List Int).map (· * (1244160 : Int)) = [-14929920,0,3732480,7464960,14929920] := by decide
  have hR : ([-12,-6,-3,3,6,12] : List Int).map (· * (1244160 : Int)) = [-14929920,-7464960,-3732480,3732480,7464960,14929920] := by decide
  have hD : ([-24,-18,-15,-12,-9,-6,-3,3,6,9,12,15,18,24] : List Int).map (· * (1244160 : Int)) = [-29859840,-22394880,-18662400,-14929920,-11197440,-7464960,-3732480,3732480,7464960,11197440,14929920,18662400,22394880,29859840] := by decide
  simp only [hg, hp, hs', hF, hH, hR, hD] at hs
  exact hs.trans cell_8_5_a_a5_b3_c0_red
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_5_a_a5_b3_c0 : check8 false ⟨B8.h.x,B8.h.u,B8.h.v,B8.h.y,B8.h.z⟩ (4) (1) (-4) = false := by
  have hdef : check8 false ⟨B8.h.x,B8.h.u,B8.h.v,B8.h.y,B8.h.z⟩ (4) (1) (-4) = (true && validP ⟨-4,2,4,0,1⟩ (4) (1) (3732480) (22394880) (0) [14929920,3732480,-14929920,9953280,7464960] [-14929920,0,3732480,7464960,14929920] [-14929920,-7464960,-3732480,3732480,7464960,14929920] [-29859840,-22394880,-18662400,-14929920,-11197440,-7464960,-3732480,3732480,7464960,11197440,14929920,18662400,22394880,29859840]) := rfl
  rw [hdef, cell_8_5_a_a5_b3_c0_val, Bool.and_false]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_5_a_a5_b3_c1 : check8 false ⟨B8.h.x,B8.h.u,B8.h.v,B8.h.y,B8.h.z⟩ (4) (1) (-2) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_5_a_a5_b3_c2 : check8 false ⟨B8.h.x,B8.h.u,B8.h.v,B8.h.y,B8.h.z⟩ (4) (1) (-1) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_5_a_a5_b3_c4 : check8 false ⟨B8.h.x,B8.h.u,B8.h.v,B8.h.y,B8.h.z⟩ (4) (1) (2) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_5_a_a5_b3 : (options B8 false).any (fun c => (4 : Int) != c && (1 : Int) != c && check8 false ⟨B8.h.x,B8.h.u,B8.h.v,B8.h.y,B8.h.z⟩ (4) (1) c) = false := by
  change ([-4,-2,-1,1,2,4] : List Int).any (fun c => (4 : Int) != c && (1 : Int) != c && check8 false ⟨B8.h.x,B8.h.u,B8.h.v,B8.h.y,B8.h.z⟩ (4) (1) c) = false
  apply any_false_of_forall; intro c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [cell_8_5_a_a5_b3_c0, Bool.and_false]
  · rw [cell_8_5_a_a5_b3_c1, Bool.and_false]
  · rw [cell_8_5_a_a5_b3_c2, Bool.and_false]
  · simp [bne_self_eq_false]
  · rw [cell_8_5_a_a5_b3_c4, Bool.and_false]
  · simp [bne_self_eq_false]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_5_a_a5_b4 : (options B8 false).any (fun c => (4 : Int) != c && (2 : Int) != c && check8 false ⟨B8.h.x,B8.h.u,B8.h.v,B8.h.y,B8.h.z⟩ (4) (2) c) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_5_a_a5 : (options B8 false).any (fun b => (4 : Int) != b && (options B8 false).any (fun c => (4 : Int) != c && b != c && check8 false ⟨B8.h.x,B8.h.u,B8.h.v,B8.h.y,B8.h.z⟩ (4) b c)) = false := by
  change ([-4,-2,-1,1,2,4] : List Int).any (fun b => (4 : Int) != b && (options B8 false).any (fun c => (4 : Int) != c && b != c && check8 false ⟨B8.h.x,B8.h.u,B8.h.v,B8.h.y,B8.h.z⟩ (4) b c)) = false
  apply any_false_of_forall; intro b hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [cell_8_5_a_a5_b0, Bool.and_false]
  · rw [cell_8_5_a_a5_b1, Bool.and_false]
  · rw [cell_8_5_a_a5_b2, Bool.and_false]
  · rw [cell_8_5_a_a5_b3, Bool.and_false]
  · rw [cell_8_5_a_a5_b4, Bool.and_false]
  · simp [bne_self_eq_false]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
theorem cell_8_5_a : solve8 false ⟨B8.h.x,B8.h.u,B8.h.v,B8.h.y,B8.h.z⟩ = false := by
  change ([-4,-2,-1,1,2,4] : List Int).any (fun a => (options B8 false).any (fun b => a != b && (options B8 false).any (fun c => a != c && b != c && check8 false ⟨B8.h.x,B8.h.u,B8.h.v,B8.h.y,B8.h.z⟩ a b c))) = false
  apply any_false_of_forall; intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell_8_5_a_a0
  · exact cell_8_5_a_a1
  · exact cell_8_5_a_a2
  · exact cell_8_5_a_a3
  · exact cell_8_5_a_a4
  · exact cell_8_5_a_a5
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
theorem cell_8_5_b : solve8 true ⟨B8.h.x,B8.h.u,B8.h.v,B8.h.y,B8.h.z⟩ = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
theorem cell_8_5 : (solve8 false ⟨B8.h.x,B8.h.u,B8.h.v,B8.h.y,B8.h.z⟩ || solve8 true ⟨B8.h.x,B8.h.u,B8.h.v,B8.h.y,B8.h.z⟩) = false := by rw [cell_8_5_a, cell_8_5_b]; rfl
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
theorem cell_8_6_a : solve8 false ⟨B8.h.y,B8.h.z,B8.h.u,B8.h.x,B8.h.v⟩ = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
theorem cell_8_6_b : solve8 true ⟨B8.h.y,B8.h.z,B8.h.u,B8.h.x,B8.h.v⟩ = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
theorem cell_8_6 : (solve8 false ⟨B8.h.y,B8.h.z,B8.h.u,B8.h.x,B8.h.v⟩ || solve8 true ⟨B8.h.y,B8.h.z,B8.h.u,B8.h.x,B8.h.v⟩) = false := by rw [cell_8_6_a, cell_8_6_b]; rfl
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_7_a_a0_b1 : (options B8 false).any (fun c => (-4 : Int) != c && (-2 : Int) != c && check8 false ⟨B8.h.y,B8.h.z,B8.h.v,B8.h.x,B8.h.u⟩ (-4) (-2) c) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_7_a_a0_b2 : (options B8 false).any (fun c => (-4 : Int) != c && (-1 : Int) != c && check8 false ⟨B8.h.y,B8.h.z,B8.h.v,B8.h.x,B8.h.u⟩ (-4) (-1) c) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_7_a_a0_b3_c1 : check8 false ⟨B8.h.y,B8.h.z,B8.h.v,B8.h.x,B8.h.u⟩ (-4) (1) (-2) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_7_a_a0_b3_c2 : check8 false ⟨B8.h.y,B8.h.z,B8.h.v,B8.h.x,B8.h.u⟩ (-4) (1) (-1) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_7_a_a0_b3_c4 : check8 false ⟨B8.h.y,B8.h.z,B8.h.v,B8.h.x,B8.h.u⟩ (-4) (1) (2) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_7_a_a0_b3_c5_red : validP ⟨0,1,4,-4,2⟩ (-4) (1) (-3) (-18) (0) [12,-3,-12,-28,-8] [12,0,-3,-6,-12] [12,6,3,-3,-6,-12] [24,18,15,12,9,6,3,-3,-6,-9,-12,-15,-18,-24] = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_7_a_a0_b3_c5_val : validP ⟨0,1,4,-4,2⟩ (-4) (1) (-388800) (-2332800) (0) [1555200,-388800,-1555200,-3628800,-1036800] [1555200,0,-388800,-777600,-1555200] [1555200,777600,388800,-388800,-777600,-1555200] [3110400,2332800,1944000,1555200,1166400,777600,388800,-388800,-777600,-1166400,-1555200,-1944000,-2332800,-3110400] = false := by
  have hs := validP_scale ⟨0,1,4,-4,2⟩ (-4) (1) (-3) (-18) (0) (129600) [12,-3,-12,-28,-8] [12,0,-3,-6,-12] [12,6,3,-3,-6,-12] [24,18,15,12,9,6,3,-3,-6,-9,-12,-15,-18,-24] (by decide)
  have hg : (-3 : Int) * (129600) = (-388800) := by decide
  have hp : (-18 : Int) * (129600) = (-2332800) := by decide
  have hs' : (0 : Int) * (129600) = (0) := by decide
  have hF : ([12,-3,-12,-28,-8] : List Int).map (· * (129600 : Int)) = [1555200,-388800,-1555200,-3628800,-1036800] := by decide
  have hH : ([12,0,-3,-6,-12] : List Int).map (· * (129600 : Int)) = [1555200,0,-388800,-777600,-1555200] := by decide
  have hR : ([12,6,3,-3,-6,-12] : List Int).map (· * (129600 : Int)) = [1555200,777600,388800,-388800,-777600,-1555200] := by decide
  have hD : ([24,18,15,12,9,6,3,-3,-6,-9,-12,-15,-18,-24] : List Int).map (· * (129600 : Int)) = [3110400,2332800,1944000,1555200,1166400,777600,388800,-388800,-777600,-1166400,-1555200,-1944000,-2332800,-3110400] := by decide
  simp only [hg, hp, hs', hF, hH, hR, hD] at hs
  exact hs.trans cell_8_7_a_a0_b3_c5_red
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_7_a_a0_b3_c5 : check8 false ⟨B8.h.y,B8.h.z,B8.h.v,B8.h.x,B8.h.u⟩ (-4) (1) (4) = false := by
  have hdef : check8 false ⟨B8.h.y,B8.h.z,B8.h.v,B8.h.x,B8.h.u⟩ (-4) (1) (4) = (true && validP ⟨0,1,4,-4,2⟩ (-4) (1) (-388800) (-2332800) (0) [1555200,-388800,-1555200,-3628800,-1036800] [1555200,0,-388800,-777600,-1555200] [1555200,777600,388800,-388800,-777600,-1555200] [3110400,2332800,1944000,1555200,1166400,777600,388800,-388800,-777600,-1166400,-1555200,-1944000,-2332800,-3110400]) := rfl
  rw [hdef, cell_8_7_a_a0_b3_c5_val, Bool.and_false]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_7_a_a0_b3 : (options B8 false).any (fun c => (-4 : Int) != c && (1 : Int) != c && check8 false ⟨B8.h.y,B8.h.z,B8.h.v,B8.h.x,B8.h.u⟩ (-4) (1) c) = false := by
  change ([-4,-2,-1,1,2,4] : List Int).any (fun c => (-4 : Int) != c && (1 : Int) != c && check8 false ⟨B8.h.y,B8.h.z,B8.h.v,B8.h.x,B8.h.u⟩ (-4) (1) c) = false
  apply any_false_of_forall; intro c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · simp [bne_self_eq_false]
  · rw [cell_8_7_a_a0_b3_c1, Bool.and_false]
  · rw [cell_8_7_a_a0_b3_c2, Bool.and_false]
  · simp [bne_self_eq_false]
  · rw [cell_8_7_a_a0_b3_c4, Bool.and_false]
  · rw [cell_8_7_a_a0_b3_c5, Bool.and_false]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_7_a_a0_b4 : (options B8 false).any (fun c => (-4 : Int) != c && (2 : Int) != c && check8 false ⟨B8.h.y,B8.h.z,B8.h.v,B8.h.x,B8.h.u⟩ (-4) (2) c) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_7_a_a0_b5 : (options B8 false).any (fun c => (-4 : Int) != c && (4 : Int) != c && check8 false ⟨B8.h.y,B8.h.z,B8.h.v,B8.h.x,B8.h.u⟩ (-4) (4) c) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_7_a_a0 : (options B8 false).any (fun b => (-4 : Int) != b && (options B8 false).any (fun c => (-4 : Int) != c && b != c && check8 false ⟨B8.h.y,B8.h.z,B8.h.v,B8.h.x,B8.h.u⟩ (-4) b c)) = false := by
  change ([-4,-2,-1,1,2,4] : List Int).any (fun b => (-4 : Int) != b && (options B8 false).any (fun c => (-4 : Int) != c && b != c && check8 false ⟨B8.h.y,B8.h.z,B8.h.v,B8.h.x,B8.h.u⟩ (-4) b c)) = false
  apply any_false_of_forall; intro b hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
  · simp [bne_self_eq_false]
  · rw [cell_8_7_a_a0_b1, Bool.and_false]
  · rw [cell_8_7_a_a0_b2, Bool.and_false]
  · rw [cell_8_7_a_a0_b3, Bool.and_false]
  · rw [cell_8_7_a_a0_b4, Bool.and_false]
  · rw [cell_8_7_a_a0_b5, Bool.and_false]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_7_a_a1_b0 : (options B8 false).any (fun c => (-2 : Int) != c && (-4 : Int) != c && check8 false ⟨B8.h.y,B8.h.z,B8.h.v,B8.h.x,B8.h.u⟩ (-2) (-4) c) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_7_a_a1_b2 : (options B8 false).any (fun c => (-2 : Int) != c && (-1 : Int) != c && check8 false ⟨B8.h.y,B8.h.z,B8.h.v,B8.h.x,B8.h.u⟩ (-2) (-1) c) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_7_a_a1_b3 : (options B8 false).any (fun c => (-2 : Int) != c && (1 : Int) != c && check8 false ⟨B8.h.y,B8.h.z,B8.h.v,B8.h.x,B8.h.u⟩ (-2) (1) c) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_7_a_a1_b4_c0_tc : (([24,18,15,12,9,6,3,-3,-6,-9,-12,-15,-18,-24] : List Int).any (tryCoreP ⟨0,1,4,-4,2⟩ (-2) (2) (-3) (-10) (0) [6,-6,12,9,18] [12,0,-3,-6,-12] [12,6,3,-3,-6,-12] [24,18,15,12,9,6,3,-3,-6,-9,-12,-15,-18,-24])) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_7_a_a1_b4_c0_ct : tryContactP ⟨0,1,4,-4,2⟩ (-2) (2) (-3) (-10) (0) [6,-6,12,9,18] [12,0,-3,-6,-12] [12,6,3,-3,-6,-12] [24,18,15,12,9,6,3,-3,-6,-9,-12,-15,-18,-24] (9) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_7_a_a1_b4_c0_red : validP ⟨0,1,4,-4,2⟩ (-2) (2) (-3) (10) (0) [6,-6,12,9,18] [12,0,-3,-6,-12] [12,6,3,-3,-6,-12] [24,18,15,12,9,6,3,-3,-6,-9,-12,-15,-18,-24] = false := by
  have hesc : escapesP ⟨0,1,4,-4,2⟩ (-2) (2) (-3) (-10) (0) [6,-6,12,9,18] [12,0,-3,-6,-12] [12,6,3,-3,-6,-12] [24,18,15,12,9,6,3,-3,-6,-9,-12,-15,-18,-24] = false := by
    unfold escapesP; rw [cell_8_7_a_a1_b4_c0_tc, Bool.false_or]
    apply Bool.eq_false_iff.mpr; intro hall
    have hmem : (9 : Int) ∈ ([6,-6,12,9,18] : List Int) := by decide
    have hh := List.all_eq_true.mp hall (9) hmem
    rw [cell_8_7_a_a1_b4_c0_ct] at hh; exact Bool.false_ne_true hh
  have hZ : ([6,-6,12,9,18] : List Int).map (· - (0 : Int)) = [6,-6,12,9,18] := by decide
  have hl : (0 : Int) - (10) = (-10) := by decide
  have hallD : ([6,-6,12,9,18] : List Int).all ([24,18,15,12,9,6,3,-3,-6,-9,-12,-15,-18,-24] : List Int).contains = true := by decide +kernel
  exact validP_false_of_esc ⟨0,1,4,-4,2⟩ (-2) (2) (-3) (10) (-10) (0) [6,-6,12,9,18] [6,-6,12,9,18] [12,0,-3,-6,-12] [12,6,3,-3,-6,-12] [24,18,15,12,9,6,3,-3,-6,-9,-12,-15,-18,-24] hZ hl hallD hesc
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_7_a_a1_b4_c0_val : validP ⟨0,1,4,-4,2⟩ (-2) (2) (-331776) (1105920) (0) [663552,-663552,1327104,995328,1990656] [1327104,0,-331776,-663552,-1327104] [1327104,663552,331776,-331776,-663552,-1327104] [2654208,1990656,1658880,1327104,995328,663552,331776,-331776,-663552,-995328,-1327104,-1658880,-1990656,-2654208] = false := by
  have hs := validP_scale ⟨0,1,4,-4,2⟩ (-2) (2) (-3) (10) (0) (110592) [6,-6,12,9,18] [12,0,-3,-6,-12] [12,6,3,-3,-6,-12] [24,18,15,12,9,6,3,-3,-6,-9,-12,-15,-18,-24] (by decide)
  have hg : (-3 : Int) * (110592) = (-331776) := by decide
  have hp : (10 : Int) * (110592) = (1105920) := by decide
  have hs' : (0 : Int) * (110592) = (0) := by decide
  have hF : ([6,-6,12,9,18] : List Int).map (· * (110592 : Int)) = [663552,-663552,1327104,995328,1990656] := by decide
  have hH : ([12,0,-3,-6,-12] : List Int).map (· * (110592 : Int)) = [1327104,0,-331776,-663552,-1327104] := by decide
  have hR : ([12,6,3,-3,-6,-12] : List Int).map (· * (110592 : Int)) = [1327104,663552,331776,-331776,-663552,-1327104] := by decide
  have hD : ([24,18,15,12,9,6,3,-3,-6,-9,-12,-15,-18,-24] : List Int).map (· * (110592 : Int)) = [2654208,1990656,1658880,1327104,995328,663552,331776,-331776,-663552,-995328,-1327104,-1658880,-1990656,-2654208] := by decide
  simp only [hg, hp, hs', hF, hH, hR, hD] at hs
  exact hs.trans cell_8_7_a_a1_b4_c0_red
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_7_a_a1_b4_c0 : check8 false ⟨B8.h.y,B8.h.z,B8.h.v,B8.h.x,B8.h.u⟩ (-2) (2) (-4) = false := by
  have hdef : check8 false ⟨B8.h.y,B8.h.z,B8.h.v,B8.h.x,B8.h.u⟩ (-2) (2) (-4) = (true && validP ⟨0,1,4,-4,2⟩ (-2) (2) (-331776) (1105920) (0) [663552,-663552,1327104,995328,1990656] [1327104,0,-331776,-663552,-1327104] [1327104,663552,331776,-331776,-663552,-1327104] [2654208,1990656,1658880,1327104,995328,663552,331776,-331776,-663552,-995328,-1327104,-1658880,-1990656,-2654208]) := rfl
  rw [hdef, cell_8_7_a_a1_b4_c0_val, Bool.and_false]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_7_a_a1_b4_c2 : check8 false ⟨B8.h.y,B8.h.z,B8.h.v,B8.h.x,B8.h.u⟩ (-2) (2) (-1) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_7_a_a1_b4_c3 : check8 false ⟨B8.h.y,B8.h.z,B8.h.v,B8.h.x,B8.h.u⟩ (-2) (2) (1) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_7_a_a1_b4_c5 : check8 false ⟨B8.h.y,B8.h.z,B8.h.v,B8.h.x,B8.h.u⟩ (-2) (2) (4) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_7_a_a1_b4 : (options B8 false).any (fun c => (-2 : Int) != c && (2 : Int) != c && check8 false ⟨B8.h.y,B8.h.z,B8.h.v,B8.h.x,B8.h.u⟩ (-2) (2) c) = false := by
  change ([-4,-2,-1,1,2,4] : List Int).any (fun c => (-2 : Int) != c && (2 : Int) != c && check8 false ⟨B8.h.y,B8.h.z,B8.h.v,B8.h.x,B8.h.u⟩ (-2) (2) c) = false
  apply any_false_of_forall; intro c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [cell_8_7_a_a1_b4_c0, Bool.and_false]
  · simp [bne_self_eq_false]
  · rw [cell_8_7_a_a1_b4_c2, Bool.and_false]
  · rw [cell_8_7_a_a1_b4_c3, Bool.and_false]
  · simp [bne_self_eq_false]
  · rw [cell_8_7_a_a1_b4_c5, Bool.and_false]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_7_a_a1_b5 : (options B8 false).any (fun c => (-2 : Int) != c && (4 : Int) != c && check8 false ⟨B8.h.y,B8.h.z,B8.h.v,B8.h.x,B8.h.u⟩ (-2) (4) c) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_7_a_a1 : (options B8 false).any (fun b => (-2 : Int) != b && (options B8 false).any (fun c => (-2 : Int) != c && b != c && check8 false ⟨B8.h.y,B8.h.z,B8.h.v,B8.h.x,B8.h.u⟩ (-2) b c)) = false := by
  change ([-4,-2,-1,1,2,4] : List Int).any (fun b => (-2 : Int) != b && (options B8 false).any (fun c => (-2 : Int) != c && b != c && check8 false ⟨B8.h.y,B8.h.z,B8.h.v,B8.h.x,B8.h.u⟩ (-2) b c)) = false
  apply any_false_of_forall; intro b hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [cell_8_7_a_a1_b0, Bool.and_false]
  · simp [bne_self_eq_false]
  · rw [cell_8_7_a_a1_b2, Bool.and_false]
  · rw [cell_8_7_a_a1_b3, Bool.and_false]
  · rw [cell_8_7_a_a1_b4, Bool.and_false]
  · rw [cell_8_7_a_a1_b5, Bool.and_false]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_7_a_a2 : (options B8 false).any (fun b => (-1 : Int) != b && (options B8 false).any (fun c => (-1 : Int) != c && b != c && check8 false ⟨B8.h.y,B8.h.z,B8.h.v,B8.h.x,B8.h.u⟩ (-1) b c)) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_7_a_a3 : (options B8 false).any (fun b => (1 : Int) != b && (options B8 false).any (fun c => (1 : Int) != c && b != c && check8 false ⟨B8.h.y,B8.h.z,B8.h.v,B8.h.x,B8.h.u⟩ (1) b c)) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_7_a_a4_b0 : (options B8 false).any (fun c => (2 : Int) != c && (-4 : Int) != c && check8 false ⟨B8.h.y,B8.h.z,B8.h.v,B8.h.x,B8.h.u⟩ (2) (-4) c) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_7_a_a4_b1_c0 : check8 false ⟨B8.h.y,B8.h.z,B8.h.v,B8.h.x,B8.h.u⟩ (2) (-2) (-4) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_7_a_a4_b1_c2 : check8 false ⟨B8.h.y,B8.h.z,B8.h.v,B8.h.x,B8.h.u⟩ (2) (-2) (-1) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_7_a_a4_b1_c3 : check8 false ⟨B8.h.y,B8.h.z,B8.h.v,B8.h.x,B8.h.u⟩ (2) (-2) (1) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_7_a_a4_b1_c5_tc : (([-24,-18,-15,-12,-9,-6,-3,3,6,9,12,15,18,24] : List Int).any (tryCoreP ⟨0,1,4,-4,2⟩ (2) (-2) (3) (-10) (0) [6,-6,12,9,18] [-12,0,3,6,12] [-12,-6,-3,3,6,12] [-24,-18,-15,-12,-9,-6,-3,3,6,9,12,15,18,24])) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_7_a_a4_b1_c5_ct : tryContactP ⟨0,1,4,-4,2⟩ (2) (-2) (3) (-10) (0) [6,-6,12,9,18] [-12,0,3,6,12] [-12,-6,-3,3,6,12] [-24,-18,-15,-12,-9,-6,-3,3,6,9,12,15,18,24] (9) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_7_a_a4_b1_c5_red : validP ⟨0,1,4,-4,2⟩ (2) (-2) (3) (10) (0) [6,-6,12,9,18] [-12,0,3,6,12] [-12,-6,-3,3,6,12] [-24,-18,-15,-12,-9,-6,-3,3,6,9,12,15,18,24] = false := by
  have hesc : escapesP ⟨0,1,4,-4,2⟩ (2) (-2) (3) (-10) (0) [6,-6,12,9,18] [-12,0,3,6,12] [-12,-6,-3,3,6,12] [-24,-18,-15,-12,-9,-6,-3,3,6,9,12,15,18,24] = false := by
    unfold escapesP; rw [cell_8_7_a_a4_b1_c5_tc, Bool.false_or]
    apply Bool.eq_false_iff.mpr; intro hall
    have hmem : (9 : Int) ∈ ([6,-6,12,9,18] : List Int) := by decide
    have hh := List.all_eq_true.mp hall (9) hmem
    rw [cell_8_7_a_a4_b1_c5_ct] at hh; exact Bool.false_ne_true hh
  have hZ : ([6,-6,12,9,18] : List Int).map (· - (0 : Int)) = [6,-6,12,9,18] := by decide
  have hl : (0 : Int) - (10) = (-10) := by decide
  have hallD : ([6,-6,12,9,18] : List Int).all ([-24,-18,-15,-12,-9,-6,-3,3,6,9,12,15,18,24] : List Int).contains = true := by decide +kernel
  exact validP_false_of_esc ⟨0,1,4,-4,2⟩ (2) (-2) (3) (10) (-10) (0) [6,-6,12,9,18] [6,-6,12,9,18] [-12,0,3,6,12] [-12,-6,-3,3,6,12] [-24,-18,-15,-12,-9,-6,-3,3,6,9,12,15,18,24] hZ hl hallD hesc
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_7_a_a4_b1_c5_val : validP ⟨0,1,4,-4,2⟩ (2) (-2) (331776) (1105920) (0) [663552,-663552,1327104,995328,1990656] [-1327104,0,331776,663552,1327104] [-1327104,-663552,-331776,331776,663552,1327104] [-2654208,-1990656,-1658880,-1327104,-995328,-663552,-331776,331776,663552,995328,1327104,1658880,1990656,2654208] = false := by
  have hs := validP_scale ⟨0,1,4,-4,2⟩ (2) (-2) (3) (10) (0) (110592) [6,-6,12,9,18] [-12,0,3,6,12] [-12,-6,-3,3,6,12] [-24,-18,-15,-12,-9,-6,-3,3,6,9,12,15,18,24] (by decide)
  have hg : (3 : Int) * (110592) = (331776) := by decide
  have hp : (10 : Int) * (110592) = (1105920) := by decide
  have hs' : (0 : Int) * (110592) = (0) := by decide
  have hF : ([6,-6,12,9,18] : List Int).map (· * (110592 : Int)) = [663552,-663552,1327104,995328,1990656] := by decide
  have hH : ([-12,0,3,6,12] : List Int).map (· * (110592 : Int)) = [-1327104,0,331776,663552,1327104] := by decide
  have hR : ([-12,-6,-3,3,6,12] : List Int).map (· * (110592 : Int)) = [-1327104,-663552,-331776,331776,663552,1327104] := by decide
  have hD : ([-24,-18,-15,-12,-9,-6,-3,3,6,9,12,15,18,24] : List Int).map (· * (110592 : Int)) = [-2654208,-1990656,-1658880,-1327104,-995328,-663552,-331776,331776,663552,995328,1327104,1658880,1990656,2654208] := by decide
  simp only [hg, hp, hs', hF, hH, hR, hD] at hs
  exact hs.trans cell_8_7_a_a4_b1_c5_red
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_7_a_a4_b1_c5 : check8 false ⟨B8.h.y,B8.h.z,B8.h.v,B8.h.x,B8.h.u⟩ (2) (-2) (4) = false := by
  have hdef : check8 false ⟨B8.h.y,B8.h.z,B8.h.v,B8.h.x,B8.h.u⟩ (2) (-2) (4) = (true && validP ⟨0,1,4,-4,2⟩ (2) (-2) (331776) (1105920) (0) [663552,-663552,1327104,995328,1990656] [-1327104,0,331776,663552,1327104] [-1327104,-663552,-331776,331776,663552,1327104] [-2654208,-1990656,-1658880,-1327104,-995328,-663552,-331776,331776,663552,995328,1327104,1658880,1990656,2654208]) := rfl
  rw [hdef, cell_8_7_a_a4_b1_c5_val, Bool.and_false]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_7_a_a4_b1 : (options B8 false).any (fun c => (2 : Int) != c && (-2 : Int) != c && check8 false ⟨B8.h.y,B8.h.z,B8.h.v,B8.h.x,B8.h.u⟩ (2) (-2) c) = false := by
  change ([-4,-2,-1,1,2,4] : List Int).any (fun c => (2 : Int) != c && (-2 : Int) != c && check8 false ⟨B8.h.y,B8.h.z,B8.h.v,B8.h.x,B8.h.u⟩ (2) (-2) c) = false
  apply any_false_of_forall; intro c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [cell_8_7_a_a4_b1_c0, Bool.and_false]
  · simp [bne_self_eq_false]
  · rw [cell_8_7_a_a4_b1_c2, Bool.and_false]
  · rw [cell_8_7_a_a4_b1_c3, Bool.and_false]
  · simp [bne_self_eq_false]
  · rw [cell_8_7_a_a4_b1_c5, Bool.and_false]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_7_a_a4_b2 : (options B8 false).any (fun c => (2 : Int) != c && (-1 : Int) != c && check8 false ⟨B8.h.y,B8.h.z,B8.h.v,B8.h.x,B8.h.u⟩ (2) (-1) c) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_7_a_a4_b3 : (options B8 false).any (fun c => (2 : Int) != c && (1 : Int) != c && check8 false ⟨B8.h.y,B8.h.z,B8.h.v,B8.h.x,B8.h.u⟩ (2) (1) c) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_7_a_a4_b5 : (options B8 false).any (fun c => (2 : Int) != c && (4 : Int) != c && check8 false ⟨B8.h.y,B8.h.z,B8.h.v,B8.h.x,B8.h.u⟩ (2) (4) c) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_7_a_a4 : (options B8 false).any (fun b => (2 : Int) != b && (options B8 false).any (fun c => (2 : Int) != c && b != c && check8 false ⟨B8.h.y,B8.h.z,B8.h.v,B8.h.x,B8.h.u⟩ (2) b c)) = false := by
  change ([-4,-2,-1,1,2,4] : List Int).any (fun b => (2 : Int) != b && (options B8 false).any (fun c => (2 : Int) != c && b != c && check8 false ⟨B8.h.y,B8.h.z,B8.h.v,B8.h.x,B8.h.u⟩ (2) b c)) = false
  apply any_false_of_forall; intro b hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [cell_8_7_a_a4_b0, Bool.and_false]
  · rw [cell_8_7_a_a4_b1, Bool.and_false]
  · rw [cell_8_7_a_a4_b2, Bool.and_false]
  · rw [cell_8_7_a_a4_b3, Bool.and_false]
  · simp [bne_self_eq_false]
  · rw [cell_8_7_a_a4_b5, Bool.and_false]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_7_a_a5_b0 : (options B8 false).any (fun c => (4 : Int) != c && (-4 : Int) != c && check8 false ⟨B8.h.y,B8.h.z,B8.h.v,B8.h.x,B8.h.u⟩ (4) (-4) c) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_7_a_a5_b1 : (options B8 false).any (fun c => (4 : Int) != c && (-2 : Int) != c && check8 false ⟨B8.h.y,B8.h.z,B8.h.v,B8.h.x,B8.h.u⟩ (4) (-2) c) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_7_a_a5_b2_c0_red : validP ⟨0,1,4,-4,2⟩ (4) (-1) (3) (-18) (0) [12,-3,-12,-28,-8] [-12,0,3,6,12] [-12,-6,-3,3,6,12] [-24,-18,-15,-12,-9,-6,-3,3,6,9,12,15,18,24] = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_7_a_a5_b2_c0_val : validP ⟨0,1,4,-4,2⟩ (4) (-1) (388800) (-2332800) (0) [1555200,-388800,-1555200,-3628800,-1036800] [-1555200,0,388800,777600,1555200] [-1555200,-777600,-388800,388800,777600,1555200] [-3110400,-2332800,-1944000,-1555200,-1166400,-777600,-388800,388800,777600,1166400,1555200,1944000,2332800,3110400] = false := by
  have hs := validP_scale ⟨0,1,4,-4,2⟩ (4) (-1) (3) (-18) (0) (129600) [12,-3,-12,-28,-8] [-12,0,3,6,12] [-12,-6,-3,3,6,12] [-24,-18,-15,-12,-9,-6,-3,3,6,9,12,15,18,24] (by decide)
  have hg : (3 : Int) * (129600) = (388800) := by decide
  have hp : (-18 : Int) * (129600) = (-2332800) := by decide
  have hs' : (0 : Int) * (129600) = (0) := by decide
  have hF : ([12,-3,-12,-28,-8] : List Int).map (· * (129600 : Int)) = [1555200,-388800,-1555200,-3628800,-1036800] := by decide
  have hH : ([-12,0,3,6,12] : List Int).map (· * (129600 : Int)) = [-1555200,0,388800,777600,1555200] := by decide
  have hR : ([-12,-6,-3,3,6,12] : List Int).map (· * (129600 : Int)) = [-1555200,-777600,-388800,388800,777600,1555200] := by decide
  have hD : ([-24,-18,-15,-12,-9,-6,-3,3,6,9,12,15,18,24] : List Int).map (· * (129600 : Int)) = [-3110400,-2332800,-1944000,-1555200,-1166400,-777600,-388800,388800,777600,1166400,1555200,1944000,2332800,3110400] := by decide
  simp only [hg, hp, hs', hF, hH, hR, hD] at hs
  exact hs.trans cell_8_7_a_a5_b2_c0_red
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_7_a_a5_b2_c0 : check8 false ⟨B8.h.y,B8.h.z,B8.h.v,B8.h.x,B8.h.u⟩ (4) (-1) (-4) = false := by
  have hdef : check8 false ⟨B8.h.y,B8.h.z,B8.h.v,B8.h.x,B8.h.u⟩ (4) (-1) (-4) = (true && validP ⟨0,1,4,-4,2⟩ (4) (-1) (388800) (-2332800) (0) [1555200,-388800,-1555200,-3628800,-1036800] [-1555200,0,388800,777600,1555200] [-1555200,-777600,-388800,388800,777600,1555200] [-3110400,-2332800,-1944000,-1555200,-1166400,-777600,-388800,388800,777600,1166400,1555200,1944000,2332800,3110400]) := rfl
  rw [hdef, cell_8_7_a_a5_b2_c0_val, Bool.and_false]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_7_a_a5_b2_c1 : check8 false ⟨B8.h.y,B8.h.z,B8.h.v,B8.h.x,B8.h.u⟩ (4) (-1) (-2) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_7_a_a5_b2_c3 : check8 false ⟨B8.h.y,B8.h.z,B8.h.v,B8.h.x,B8.h.u⟩ (4) (-1) (1) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_7_a_a5_b2_c4 : check8 false ⟨B8.h.y,B8.h.z,B8.h.v,B8.h.x,B8.h.u⟩ (4) (-1) (2) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_7_a_a5_b2 : (options B8 false).any (fun c => (4 : Int) != c && (-1 : Int) != c && check8 false ⟨B8.h.y,B8.h.z,B8.h.v,B8.h.x,B8.h.u⟩ (4) (-1) c) = false := by
  change ([-4,-2,-1,1,2,4] : List Int).any (fun c => (4 : Int) != c && (-1 : Int) != c && check8 false ⟨B8.h.y,B8.h.z,B8.h.v,B8.h.x,B8.h.u⟩ (4) (-1) c) = false
  apply any_false_of_forall; intro c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [cell_8_7_a_a5_b2_c0, Bool.and_false]
  · rw [cell_8_7_a_a5_b2_c1, Bool.and_false]
  · simp [bne_self_eq_false]
  · rw [cell_8_7_a_a5_b2_c3, Bool.and_false]
  · rw [cell_8_7_a_a5_b2_c4, Bool.and_false]
  · simp [bne_self_eq_false]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_7_a_a5_b3 : (options B8 false).any (fun c => (4 : Int) != c && (1 : Int) != c && check8 false ⟨B8.h.y,B8.h.z,B8.h.v,B8.h.x,B8.h.u⟩ (4) (1) c) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_7_a_a5_b4 : (options B8 false).any (fun c => (4 : Int) != c && (2 : Int) != c && check8 false ⟨B8.h.y,B8.h.z,B8.h.v,B8.h.x,B8.h.u⟩ (4) (2) c) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_7_a_a5 : (options B8 false).any (fun b => (4 : Int) != b && (options B8 false).any (fun c => (4 : Int) != c && b != c && check8 false ⟨B8.h.y,B8.h.z,B8.h.v,B8.h.x,B8.h.u⟩ (4) b c)) = false := by
  change ([-4,-2,-1,1,2,4] : List Int).any (fun b => (4 : Int) != b && (options B8 false).any (fun c => (4 : Int) != c && b != c && check8 false ⟨B8.h.y,B8.h.z,B8.h.v,B8.h.x,B8.h.u⟩ (4) b c)) = false
  apply any_false_of_forall; intro b hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [cell_8_7_a_a5_b0, Bool.and_false]
  · rw [cell_8_7_a_a5_b1, Bool.and_false]
  · rw [cell_8_7_a_a5_b2, Bool.and_false]
  · rw [cell_8_7_a_a5_b3, Bool.and_false]
  · rw [cell_8_7_a_a5_b4, Bool.and_false]
  · simp [bne_self_eq_false]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
theorem cell_8_7_a : solve8 false ⟨B8.h.y,B8.h.z,B8.h.v,B8.h.x,B8.h.u⟩ = false := by
  change ([-4,-2,-1,1,2,4] : List Int).any (fun a => (options B8 false).any (fun b => a != b && (options B8 false).any (fun c => a != c && b != c && check8 false ⟨B8.h.y,B8.h.z,B8.h.v,B8.h.x,B8.h.u⟩ a b c))) = false
  apply any_false_of_forall; intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell_8_7_a_a0
  · exact cell_8_7_a_a1
  · exact cell_8_7_a_a2
  · exact cell_8_7_a_a3
  · exact cell_8_7_a_a4
  · exact cell_8_7_a_a5
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
theorem cell_8_7_b : solve8 true ⟨B8.h.y,B8.h.z,B8.h.v,B8.h.x,B8.h.u⟩ = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
theorem cell_8_7 : (solve8 false ⟨B8.h.y,B8.h.z,B8.h.v,B8.h.x,B8.h.u⟩ || solve8 true ⟨B8.h.y,B8.h.z,B8.h.v,B8.h.x,B8.h.u⟩) = false := by rw [cell_8_7_a, cell_8_7_b]; rfl
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_8_a_a0_b1_c2 : check8 false ⟨B8.h.y,B8.h.u,B8.h.v,B8.h.x,B8.h.z⟩ (-4) (-2) (-1) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_8_a_a0_b1_c3 : check8 false ⟨B8.h.y,B8.h.u,B8.h.v,B8.h.x,B8.h.z⟩ (-4) (-2) (1) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_8_a_a0_b1_c4_red : validP ⟨0,2,4,-4,1⟩ (-4) (-2) (-7) (70) (0) [28,14,-14,42,22] [28,0,-7,-14,-28] [28,14,7,-7,-14,-28] [56,42,35,28,21,14,7,-7,-14,-21,-28,-35,-42,-56] = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_8_a_a0_b1_c4_val : validP ⟨0,2,4,-4,1⟩ (-4) (-2) (-21504) (215040) (0) [86016,43008,-43008,129024,67584] [86016,0,-21504,-43008,-86016] [86016,43008,21504,-21504,-43008,-86016] [172032,129024,107520,86016,64512,43008,21504,-21504,-43008,-64512,-86016,-107520,-129024,-172032] = false := by
  have hs := validP_scale ⟨0,2,4,-4,1⟩ (-4) (-2) (-7) (70) (0) (3072) [28,14,-14,42,22] [28,0,-7,-14,-28] [28,14,7,-7,-14,-28] [56,42,35,28,21,14,7,-7,-14,-21,-28,-35,-42,-56] (by decide)
  have hg : (-7 : Int) * (3072) = (-21504) := by decide
  have hp : (70 : Int) * (3072) = (215040) := by decide
  have hs' : (0 : Int) * (3072) = (0) := by decide
  have hF : ([28,14,-14,42,22] : List Int).map (· * (3072 : Int)) = [86016,43008,-43008,129024,67584] := by decide
  have hH : ([28,0,-7,-14,-28] : List Int).map (· * (3072 : Int)) = [86016,0,-21504,-43008,-86016] := by decide
  have hR : ([28,14,7,-7,-14,-28] : List Int).map (· * (3072 : Int)) = [86016,43008,21504,-21504,-43008,-86016] := by decide
  have hD : ([56,42,35,28,21,14,7,-7,-14,-21,-28,-35,-42,-56] : List Int).map (· * (3072 : Int)) = [172032,129024,107520,86016,64512,43008,21504,-21504,-43008,-64512,-86016,-107520,-129024,-172032] := by decide
  simp only [hg, hp, hs', hF, hH, hR, hD] at hs
  exact hs.trans cell_8_8_a_a0_b1_c4_red
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_8_a_a0_b1_c4 : check8 false ⟨B8.h.y,B8.h.u,B8.h.v,B8.h.x,B8.h.z⟩ (-4) (-2) (2) = false := by
  have hdef : check8 false ⟨B8.h.y,B8.h.u,B8.h.v,B8.h.x,B8.h.z⟩ (-4) (-2) (2) = (true && validP ⟨0,2,4,-4,1⟩ (-4) (-2) (-21504) (215040) (0) [86016,43008,-43008,129024,67584] [86016,0,-21504,-43008,-86016] [86016,43008,21504,-21504,-43008,-86016] [172032,129024,107520,86016,64512,43008,21504,-21504,-43008,-64512,-86016,-107520,-129024,-172032]) := rfl
  rw [hdef, cell_8_8_a_a0_b1_c4_val, Bool.and_false]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_8_a_a0_b1_c5_red : validP ⟨0,2,4,-4,1⟩ (-4) (-2) (-5) (40) (0) [20,10,-20,28,16] [20,0,-5,-10,-20] [20,10,5,-5,-10,-20] [40,30,25,20,15,10,5,-5,-10,-15,-20,-25,-30,-40] = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_8_a_a0_b1_c5_val : validP ⟨0,2,4,-4,1⟩ (-4) (-2) (-102400) (819200) (0) [409600,204800,-409600,573440,327680] [409600,0,-102400,-204800,-409600] [409600,204800,102400,-102400,-204800,-409600] [819200,614400,512000,409600,307200,204800,102400,-102400,-204800,-307200,-409600,-512000,-614400,-819200] = false := by
  have hs := validP_scale ⟨0,2,4,-4,1⟩ (-4) (-2) (-5) (40) (0) (20480) [20,10,-20,28,16] [20,0,-5,-10,-20] [20,10,5,-5,-10,-20] [40,30,25,20,15,10,5,-5,-10,-15,-20,-25,-30,-40] (by decide)
  have hg : (-5 : Int) * (20480) = (-102400) := by decide
  have hp : (40 : Int) * (20480) = (819200) := by decide
  have hs' : (0 : Int) * (20480) = (0) := by decide
  have hF : ([20,10,-20,28,16] : List Int).map (· * (20480 : Int)) = [409600,204800,-409600,573440,327680] := by decide
  have hH : ([20,0,-5,-10,-20] : List Int).map (· * (20480 : Int)) = [409600,0,-102400,-204800,-409600] := by decide
  have hR : ([20,10,5,-5,-10,-20] : List Int).map (· * (20480 : Int)) = [409600,204800,102400,-102400,-204800,-409600] := by decide
  have hD : ([40,30,25,20,15,10,5,-5,-10,-15,-20,-25,-30,-40] : List Int).map (· * (20480 : Int)) = [819200,614400,512000,409600,307200,204800,102400,-102400,-204800,-307200,-409600,-512000,-614400,-819200] := by decide
  simp only [hg, hp, hs', hF, hH, hR, hD] at hs
  exact hs.trans cell_8_8_a_a0_b1_c5_red
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_8_a_a0_b1_c5 : check8 false ⟨B8.h.y,B8.h.u,B8.h.v,B8.h.x,B8.h.z⟩ (-4) (-2) (4) = false := by
  have hdef : check8 false ⟨B8.h.y,B8.h.u,B8.h.v,B8.h.x,B8.h.z⟩ (-4) (-2) (4) = (true && validP ⟨0,2,4,-4,1⟩ (-4) (-2) (-102400) (819200) (0) [409600,204800,-409600,573440,327680] [409600,0,-102400,-204800,-409600] [409600,204800,102400,-102400,-204800,-409600] [819200,614400,512000,409600,307200,204800,102400,-102400,-204800,-307200,-409600,-512000,-614400,-819200]) := rfl
  rw [hdef, cell_8_8_a_a0_b1_c5_val, Bool.and_false]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_8_a_a0_b1 : (options B8 false).any (fun c => (-4 : Int) != c && (-2 : Int) != c && check8 false ⟨B8.h.y,B8.h.u,B8.h.v,B8.h.x,B8.h.z⟩ (-4) (-2) c) = false := by
  change ([-4,-2,-1,1,2,4] : List Int).any (fun c => (-4 : Int) != c && (-2 : Int) != c && check8 false ⟨B8.h.y,B8.h.u,B8.h.v,B8.h.x,B8.h.z⟩ (-4) (-2) c) = false
  apply any_false_of_forall; intro c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · simp [bne_self_eq_false]
  · simp [bne_self_eq_false]
  · rw [cell_8_8_a_a0_b1_c2, Bool.and_false]
  · rw [cell_8_8_a_a0_b1_c3, Bool.and_false]
  · rw [cell_8_8_a_a0_b1_c4, Bool.and_false]
  · rw [cell_8_8_a_a0_b1_c5, Bool.and_false]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_8_a_a0_b2 : (options B8 false).any (fun c => (-4 : Int) != c && (-1 : Int) != c && check8 false ⟨B8.h.y,B8.h.u,B8.h.v,B8.h.x,B8.h.z⟩ (-4) (-1) c) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_8_a_a0_b3_c1 : check8 false ⟨B8.h.y,B8.h.u,B8.h.v,B8.h.x,B8.h.z⟩ (-4) (1) (-2) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_8_a_a0_b3_c2 : check8 false ⟨B8.h.y,B8.h.u,B8.h.v,B8.h.x,B8.h.z⟩ (-4) (1) (-1) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_8_a_a0_b3_c4_red : validP ⟨0,2,4,-4,1⟩ (-4) (1) (-4) (-14) (0) [16,-4,-8,-24,1] [16,0,-4,-8,-16] [16,8,4,-4,-8,-16] [32,24,20,16,12,8,4,-4,-8,-12,-16,-20,-24,-32] = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_8_a_a0_b3_c4_val : validP ⟨0,2,4,-4,1⟩ (-4) (1) (-76800) (-268800) (0) [307200,-76800,-153600,-460800,19200] [307200,0,-76800,-153600,-307200] [307200,153600,76800,-76800,-153600,-307200] [614400,460800,384000,307200,230400,153600,76800,-76800,-153600,-230400,-307200,-384000,-460800,-614400] = false := by
  have hs := validP_scale ⟨0,2,4,-4,1⟩ (-4) (1) (-4) (-14) (0) (19200) [16,-4,-8,-24,1] [16,0,-4,-8,-16] [16,8,4,-4,-8,-16] [32,24,20,16,12,8,4,-4,-8,-12,-16,-20,-24,-32] (by decide)
  have hg : (-4 : Int) * (19200) = (-76800) := by decide
  have hp : (-14 : Int) * (19200) = (-268800) := by decide
  have hs' : (0 : Int) * (19200) = (0) := by decide
  have hF : ([16,-4,-8,-24,1] : List Int).map (· * (19200 : Int)) = [307200,-76800,-153600,-460800,19200] := by decide
  have hH : ([16,0,-4,-8,-16] : List Int).map (· * (19200 : Int)) = [307200,0,-76800,-153600,-307200] := by decide
  have hR : ([16,8,4,-4,-8,-16] : List Int).map (· * (19200 : Int)) = [307200,153600,76800,-76800,-153600,-307200] := by decide
  have hD : ([32,24,20,16,12,8,4,-4,-8,-12,-16,-20,-24,-32] : List Int).map (· * (19200 : Int)) = [614400,460800,384000,307200,230400,153600,76800,-76800,-153600,-230400,-307200,-384000,-460800,-614400] := by decide
  simp only [hg, hp, hs', hF, hH, hR, hD] at hs
  exact hs.trans cell_8_8_a_a0_b3_c4_red
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_8_a_a0_b3_c4 : check8 false ⟨B8.h.y,B8.h.u,B8.h.v,B8.h.x,B8.h.z⟩ (-4) (1) (2) = false := by
  have hdef : check8 false ⟨B8.h.y,B8.h.u,B8.h.v,B8.h.x,B8.h.z⟩ (-4) (1) (2) = (true && validP ⟨0,2,4,-4,1⟩ (-4) (1) (-76800) (-268800) (0) [307200,-76800,-153600,-460800,19200] [307200,0,-76800,-153600,-307200] [307200,153600,76800,-76800,-153600,-307200] [614400,460800,384000,307200,230400,153600,76800,-76800,-153600,-230400,-307200,-384000,-460800,-614400]) := rfl
  rw [hdef, cell_8_8_a_a0_b3_c4_val, Bool.and_false]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_8_a_a0_b3_c5 : check8 false ⟨B8.h.y,B8.h.u,B8.h.v,B8.h.x,B8.h.z⟩ (-4) (1) (4) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_8_a_a0_b3 : (options B8 false).any (fun c => (-4 : Int) != c && (1 : Int) != c && check8 false ⟨B8.h.y,B8.h.u,B8.h.v,B8.h.x,B8.h.z⟩ (-4) (1) c) = false := by
  change ([-4,-2,-1,1,2,4] : List Int).any (fun c => (-4 : Int) != c && (1 : Int) != c && check8 false ⟨B8.h.y,B8.h.u,B8.h.v,B8.h.x,B8.h.z⟩ (-4) (1) c) = false
  apply any_false_of_forall; intro c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · simp [bne_self_eq_false]
  · rw [cell_8_8_a_a0_b3_c1, Bool.and_false]
  · rw [cell_8_8_a_a0_b3_c2, Bool.and_false]
  · simp [bne_self_eq_false]
  · rw [cell_8_8_a_a0_b3_c4, Bool.and_false]
  · rw [cell_8_8_a_a0_b3_c5, Bool.and_false]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_8_a_a0_b4 : (options B8 false).any (fun c => (-4 : Int) != c && (2 : Int) != c && check8 false ⟨B8.h.y,B8.h.u,B8.h.v,B8.h.x,B8.h.z⟩ (-4) (2) c) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_8_a_a0_b5 : (options B8 false).any (fun c => (-4 : Int) != c && (4 : Int) != c && check8 false ⟨B8.h.y,B8.h.u,B8.h.v,B8.h.x,B8.h.z⟩ (-4) (4) c) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_8_a_a0 : (options B8 false).any (fun b => (-4 : Int) != b && (options B8 false).any (fun c => (-4 : Int) != c && b != c && check8 false ⟨B8.h.y,B8.h.u,B8.h.v,B8.h.x,B8.h.z⟩ (-4) b c)) = false := by
  change ([-4,-2,-1,1,2,4] : List Int).any (fun b => (-4 : Int) != b && (options B8 false).any (fun c => (-4 : Int) != c && b != c && check8 false ⟨B8.h.y,B8.h.u,B8.h.v,B8.h.x,B8.h.z⟩ (-4) b c)) = false
  apply any_false_of_forall; intro b hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
  · simp [bne_self_eq_false]
  · rw [cell_8_8_a_a0_b1, Bool.and_false]
  · rw [cell_8_8_a_a0_b2, Bool.and_false]
  · rw [cell_8_8_a_a0_b3, Bool.and_false]
  · rw [cell_8_8_a_a0_b4, Bool.and_false]
  · rw [cell_8_8_a_a0_b5, Bool.and_false]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_8_a_a1 : (options B8 false).any (fun b => (-2 : Int) != b && (options B8 false).any (fun c => (-2 : Int) != c && b != c && check8 false ⟨B8.h.y,B8.h.u,B8.h.v,B8.h.x,B8.h.z⟩ (-2) b c)) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_8_a_a2_b0 : (options B8 false).any (fun c => (-1 : Int) != c && (-4 : Int) != c && check8 false ⟨B8.h.y,B8.h.u,B8.h.v,B8.h.x,B8.h.z⟩ (-1) (-4) c) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_8_a_a2_b1 : (options B8 false).any (fun c => (-1 : Int) != c && (-2 : Int) != c && check8 false ⟨B8.h.y,B8.h.u,B8.h.v,B8.h.x,B8.h.z⟩ (-1) (-2) c) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_8_a_a2_b3 : (options B8 false).any (fun c => (-1 : Int) != c && (1 : Int) != c && check8 false ⟨B8.h.y,B8.h.u,B8.h.v,B8.h.x,B8.h.z⟩ (-1) (1) c) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_8_a_a2_b4_c0_red : validP ⟨0,2,4,-4,1⟩ (-1) (2) (5) (-10) (0) [-5,10,-20,-8,-2] [-20,0,5,10,20] [-20,-10,-5,5,10,20] [-40,-30,-25,-20,-15,-10,-5,5,10,15,20,25,30,40] = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_8_a_a2_b4_c0_val : validP ⟨0,2,4,-4,1⟩ (-1) (2) (583200) (-1166400) (0) [-583200,1166400,-2332800,-933120,-233280] [-2332800,0,583200,1166400,2332800] [-2332800,-1166400,-583200,583200,1166400,2332800] [-4665600,-3499200,-2916000,-2332800,-1749600,-1166400,-583200,583200,1166400,1749600,2332800,2916000,3499200,4665600] = false := by
  have hs := validP_scale ⟨0,2,4,-4,1⟩ (-1) (2) (5) (-10) (0) (116640) [-5,10,-20,-8,-2] [-20,0,5,10,20] [-20,-10,-5,5,10,20] [-40,-30,-25,-20,-15,-10,-5,5,10,15,20,25,30,40] (by decide)
  have hg : (5 : Int) * (116640) = (583200) := by decide
  have hp : (-10 : Int) * (116640) = (-1166400) := by decide
  have hs' : (0 : Int) * (116640) = (0) := by decide
  have hF : ([-5,10,-20,-8,-2] : List Int).map (· * (116640 : Int)) = [-583200,1166400,-2332800,-933120,-233280] := by decide
  have hH : ([-20,0,5,10,20] : List Int).map (· * (116640 : Int)) = [-2332800,0,583200,1166400,2332800] := by decide
  have hR : ([-20,-10,-5,5,10,20] : List Int).map (· * (116640 : Int)) = [-2332800,-1166400,-583200,583200,1166400,2332800] := by decide
  have hD : ([-40,-30,-25,-20,-15,-10,-5,5,10,15,20,25,30,40] : List Int).map (· * (116640 : Int)) = [-4665600,-3499200,-2916000,-2332800,-1749600,-1166400,-583200,583200,1166400,1749600,2332800,2916000,3499200,4665600] := by decide
  simp only [hg, hp, hs', hF, hH, hR, hD] at hs
  exact hs.trans cell_8_8_a_a2_b4_c0_red
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_8_a_a2_b4_c0 : check8 false ⟨B8.h.y,B8.h.u,B8.h.v,B8.h.x,B8.h.z⟩ (-1) (2) (-4) = false := by
  have hdef : check8 false ⟨B8.h.y,B8.h.u,B8.h.v,B8.h.x,B8.h.z⟩ (-1) (2) (-4) = (true && validP ⟨0,2,4,-4,1⟩ (-1) (2) (583200) (-1166400) (0) [-583200,1166400,-2332800,-933120,-233280] [-2332800,0,583200,1166400,2332800] [-2332800,-1166400,-583200,583200,1166400,2332800] [-4665600,-3499200,-2916000,-2332800,-1749600,-1166400,-583200,583200,1166400,1749600,2332800,2916000,3499200,4665600]) := rfl
  rw [hdef, cell_8_8_a_a2_b4_c0_val, Bool.and_false]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_8_a_a2_b4_c1 : check8 false ⟨B8.h.y,B8.h.u,B8.h.v,B8.h.x,B8.h.z⟩ (-1) (2) (-2) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_8_a_a2_b4_c3 : check8 false ⟨B8.h.y,B8.h.u,B8.h.v,B8.h.x,B8.h.z⟩ (-1) (2) (1) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_8_a_a2_b4_c5 : check8 false ⟨B8.h.y,B8.h.u,B8.h.v,B8.h.x,B8.h.z⟩ (-1) (2) (4) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_8_a_a2_b4 : (options B8 false).any (fun c => (-1 : Int) != c && (2 : Int) != c && check8 false ⟨B8.h.y,B8.h.u,B8.h.v,B8.h.x,B8.h.z⟩ (-1) (2) c) = false := by
  change ([-4,-2,-1,1,2,4] : List Int).any (fun c => (-1 : Int) != c && (2 : Int) != c && check8 false ⟨B8.h.y,B8.h.u,B8.h.v,B8.h.x,B8.h.z⟩ (-1) (2) c) = false
  apply any_false_of_forall; intro c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [cell_8_8_a_a2_b4_c0, Bool.and_false]
  · rw [cell_8_8_a_a2_b4_c1, Bool.and_false]
  · simp [bne_self_eq_false]
  · rw [cell_8_8_a_a2_b4_c3, Bool.and_false]
  · simp [bne_self_eq_false]
  · rw [cell_8_8_a_a2_b4_c5, Bool.and_false]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_8_a_a2_b5 : (options B8 false).any (fun c => (-1 : Int) != c && (4 : Int) != c && check8 false ⟨B8.h.y,B8.h.u,B8.h.v,B8.h.x,B8.h.z⟩ (-1) (4) c) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_8_a_a2 : (options B8 false).any (fun b => (-1 : Int) != b && (options B8 false).any (fun c => (-1 : Int) != c && b != c && check8 false ⟨B8.h.y,B8.h.u,B8.h.v,B8.h.x,B8.h.z⟩ (-1) b c)) = false := by
  change ([-4,-2,-1,1,2,4] : List Int).any (fun b => (-1 : Int) != b && (options B8 false).any (fun c => (-1 : Int) != c && b != c && check8 false ⟨B8.h.y,B8.h.u,B8.h.v,B8.h.x,B8.h.z⟩ (-1) b c)) = false
  apply any_false_of_forall; intro b hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [cell_8_8_a_a2_b0, Bool.and_false]
  · rw [cell_8_8_a_a2_b1, Bool.and_false]
  · simp [bne_self_eq_false]
  · rw [cell_8_8_a_a2_b3, Bool.and_false]
  · rw [cell_8_8_a_a2_b4, Bool.and_false]
  · rw [cell_8_8_a_a2_b5, Bool.and_false]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_8_a_a3_b0 : (options B8 false).any (fun c => (1 : Int) != c && (-4 : Int) != c && check8 false ⟨B8.h.y,B8.h.u,B8.h.v,B8.h.x,B8.h.z⟩ (1) (-4) c) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_8_a_a3_b1_c0 : check8 false ⟨B8.h.y,B8.h.u,B8.h.v,B8.h.x,B8.h.z⟩ (1) (-2) (-4) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_8_a_a3_b1_c2 : check8 false ⟨B8.h.y,B8.h.u,B8.h.v,B8.h.x,B8.h.z⟩ (1) (-2) (-1) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_8_a_a3_b1_c4 : check8 false ⟨B8.h.y,B8.h.u,B8.h.v,B8.h.x,B8.h.z⟩ (1) (-2) (2) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_8_a_a3_b1_c5_red : validP ⟨0,2,4,-4,1⟩ (1) (-2) (-5) (-10) (0) [-5,10,-20,-8,-2] [20,0,-5,-10,-20] [20,10,5,-5,-10,-20] [40,30,25,20,15,10,5,-5,-10,-15,-20,-25,-30,-40] = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_8_a_a3_b1_c5_val : validP ⟨0,2,4,-4,1⟩ (1) (-2) (-583200) (-1166400) (0) [-583200,1166400,-2332800,-933120,-233280] [2332800,0,-583200,-1166400,-2332800] [2332800,1166400,583200,-583200,-1166400,-2332800] [4665600,3499200,2916000,2332800,1749600,1166400,583200,-583200,-1166400,-1749600,-2332800,-2916000,-3499200,-4665600] = false := by
  have hs := validP_scale ⟨0,2,4,-4,1⟩ (1) (-2) (-5) (-10) (0) (116640) [-5,10,-20,-8,-2] [20,0,-5,-10,-20] [20,10,5,-5,-10,-20] [40,30,25,20,15,10,5,-5,-10,-15,-20,-25,-30,-40] (by decide)
  have hg : (-5 : Int) * (116640) = (-583200) := by decide
  have hp : (-10 : Int) * (116640) = (-1166400) := by decide
  have hs' : (0 : Int) * (116640) = (0) := by decide
  have hF : ([-5,10,-20,-8,-2] : List Int).map (· * (116640 : Int)) = [-583200,1166400,-2332800,-933120,-233280] := by decide
  have hH : ([20,0,-5,-10,-20] : List Int).map (· * (116640 : Int)) = [2332800,0,-583200,-1166400,-2332800] := by decide
  have hR : ([20,10,5,-5,-10,-20] : List Int).map (· * (116640 : Int)) = [2332800,1166400,583200,-583200,-1166400,-2332800] := by decide
  have hD : ([40,30,25,20,15,10,5,-5,-10,-15,-20,-25,-30,-40] : List Int).map (· * (116640 : Int)) = [4665600,3499200,2916000,2332800,1749600,1166400,583200,-583200,-1166400,-1749600,-2332800,-2916000,-3499200,-4665600] := by decide
  simp only [hg, hp, hs', hF, hH, hR, hD] at hs
  exact hs.trans cell_8_8_a_a3_b1_c5_red
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_8_a_a3_b1_c5 : check8 false ⟨B8.h.y,B8.h.u,B8.h.v,B8.h.x,B8.h.z⟩ (1) (-2) (4) = false := by
  have hdef : check8 false ⟨B8.h.y,B8.h.u,B8.h.v,B8.h.x,B8.h.z⟩ (1) (-2) (4) = (true && validP ⟨0,2,4,-4,1⟩ (1) (-2) (-583200) (-1166400) (0) [-583200,1166400,-2332800,-933120,-233280] [2332800,0,-583200,-1166400,-2332800] [2332800,1166400,583200,-583200,-1166400,-2332800] [4665600,3499200,2916000,2332800,1749600,1166400,583200,-583200,-1166400,-1749600,-2332800,-2916000,-3499200,-4665600]) := rfl
  rw [hdef, cell_8_8_a_a3_b1_c5_val, Bool.and_false]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_8_a_a3_b1 : (options B8 false).any (fun c => (1 : Int) != c && (-2 : Int) != c && check8 false ⟨B8.h.y,B8.h.u,B8.h.v,B8.h.x,B8.h.z⟩ (1) (-2) c) = false := by
  change ([-4,-2,-1,1,2,4] : List Int).any (fun c => (1 : Int) != c && (-2 : Int) != c && check8 false ⟨B8.h.y,B8.h.u,B8.h.v,B8.h.x,B8.h.z⟩ (1) (-2) c) = false
  apply any_false_of_forall; intro c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [cell_8_8_a_a3_b1_c0, Bool.and_false]
  · simp [bne_self_eq_false]
  · rw [cell_8_8_a_a3_b1_c2, Bool.and_false]
  · simp [bne_self_eq_false]
  · rw [cell_8_8_a_a3_b1_c4, Bool.and_false]
  · rw [cell_8_8_a_a3_b1_c5, Bool.and_false]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_8_a_a3_b2 : (options B8 false).any (fun c => (1 : Int) != c && (-1 : Int) != c && check8 false ⟨B8.h.y,B8.h.u,B8.h.v,B8.h.x,B8.h.z⟩ (1) (-1) c) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_8_a_a3_b4 : (options B8 false).any (fun c => (1 : Int) != c && (2 : Int) != c && check8 false ⟨B8.h.y,B8.h.u,B8.h.v,B8.h.x,B8.h.z⟩ (1) (2) c) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_8_a_a3_b5 : (options B8 false).any (fun c => (1 : Int) != c && (4 : Int) != c && check8 false ⟨B8.h.y,B8.h.u,B8.h.v,B8.h.x,B8.h.z⟩ (1) (4) c) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_8_a_a3 : (options B8 false).any (fun b => (1 : Int) != b && (options B8 false).any (fun c => (1 : Int) != c && b != c && check8 false ⟨B8.h.y,B8.h.u,B8.h.v,B8.h.x,B8.h.z⟩ (1) b c)) = false := by
  change ([-4,-2,-1,1,2,4] : List Int).any (fun b => (1 : Int) != b && (options B8 false).any (fun c => (1 : Int) != c && b != c && check8 false ⟨B8.h.y,B8.h.u,B8.h.v,B8.h.x,B8.h.z⟩ (1) b c)) = false
  apply any_false_of_forall; intro b hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [cell_8_8_a_a3_b0, Bool.and_false]
  · rw [cell_8_8_a_a3_b1, Bool.and_false]
  · rw [cell_8_8_a_a3_b2, Bool.and_false]
  · simp [bne_self_eq_false]
  · rw [cell_8_8_a_a3_b4, Bool.and_false]
  · rw [cell_8_8_a_a3_b5, Bool.and_false]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_8_a_a4 : (options B8 false).any (fun b => (2 : Int) != b && (options B8 false).any (fun c => (2 : Int) != c && b != c && check8 false ⟨B8.h.y,B8.h.u,B8.h.v,B8.h.x,B8.h.z⟩ (2) b c)) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_8_a_a5_b0 : (options B8 false).any (fun c => (4 : Int) != c && (-4 : Int) != c && check8 false ⟨B8.h.y,B8.h.u,B8.h.v,B8.h.x,B8.h.z⟩ (4) (-4) c) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_8_a_a5_b1 : (options B8 false).any (fun c => (4 : Int) != c && (-2 : Int) != c && check8 false ⟨B8.h.y,B8.h.u,B8.h.v,B8.h.x,B8.h.z⟩ (4) (-2) c) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_8_a_a5_b2_c0 : check8 false ⟨B8.h.y,B8.h.u,B8.h.v,B8.h.x,B8.h.z⟩ (4) (-1) (-4) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_8_a_a5_b2_c1_red : validP ⟨0,2,4,-4,1⟩ (4) (-1) (4) (-14) (0) [16,-4,-8,-24,1] [-16,0,4,8,16] [-16,-8,-4,4,8,16] [-32,-24,-20,-16,-12,-8,-4,4,8,12,16,20,24,32] = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_8_a_a5_b2_c1_val : validP ⟨0,2,4,-4,1⟩ (4) (-1) (76800) (-268800) (0) [307200,-76800,-153600,-460800,19200] [-307200,0,76800,153600,307200] [-307200,-153600,-76800,76800,153600,307200] [-614400,-460800,-384000,-307200,-230400,-153600,-76800,76800,153600,230400,307200,384000,460800,614400] = false := by
  have hs := validP_scale ⟨0,2,4,-4,1⟩ (4) (-1) (4) (-14) (0) (19200) [16,-4,-8,-24,1] [-16,0,4,8,16] [-16,-8,-4,4,8,16] [-32,-24,-20,-16,-12,-8,-4,4,8,12,16,20,24,32] (by decide)
  have hg : (4 : Int) * (19200) = (76800) := by decide
  have hp : (-14 : Int) * (19200) = (-268800) := by decide
  have hs' : (0 : Int) * (19200) = (0) := by decide
  have hF : ([16,-4,-8,-24,1] : List Int).map (· * (19200 : Int)) = [307200,-76800,-153600,-460800,19200] := by decide
  have hH : ([-16,0,4,8,16] : List Int).map (· * (19200 : Int)) = [-307200,0,76800,153600,307200] := by decide
  have hR : ([-16,-8,-4,4,8,16] : List Int).map (· * (19200 : Int)) = [-307200,-153600,-76800,76800,153600,307200] := by decide
  have hD : ([-32,-24,-20,-16,-12,-8,-4,4,8,12,16,20,24,32] : List Int).map (· * (19200 : Int)) = [-614400,-460800,-384000,-307200,-230400,-153600,-76800,76800,153600,230400,307200,384000,460800,614400] := by decide
  simp only [hg, hp, hs', hF, hH, hR, hD] at hs
  exact hs.trans cell_8_8_a_a5_b2_c1_red
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_8_a_a5_b2_c1 : check8 false ⟨B8.h.y,B8.h.u,B8.h.v,B8.h.x,B8.h.z⟩ (4) (-1) (-2) = false := by
  have hdef : check8 false ⟨B8.h.y,B8.h.u,B8.h.v,B8.h.x,B8.h.z⟩ (4) (-1) (-2) = (true && validP ⟨0,2,4,-4,1⟩ (4) (-1) (76800) (-268800) (0) [307200,-76800,-153600,-460800,19200] [-307200,0,76800,153600,307200] [-307200,-153600,-76800,76800,153600,307200] [-614400,-460800,-384000,-307200,-230400,-153600,-76800,76800,153600,230400,307200,384000,460800,614400]) := rfl
  rw [hdef, cell_8_8_a_a5_b2_c1_val, Bool.and_false]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_8_a_a5_b2_c3 : check8 false ⟨B8.h.y,B8.h.u,B8.h.v,B8.h.x,B8.h.z⟩ (4) (-1) (1) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_8_a_a5_b2_c4 : check8 false ⟨B8.h.y,B8.h.u,B8.h.v,B8.h.x,B8.h.z⟩ (4) (-1) (2) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_8_a_a5_b2 : (options B8 false).any (fun c => (4 : Int) != c && (-1 : Int) != c && check8 false ⟨B8.h.y,B8.h.u,B8.h.v,B8.h.x,B8.h.z⟩ (4) (-1) c) = false := by
  change ([-4,-2,-1,1,2,4] : List Int).any (fun c => (4 : Int) != c && (-1 : Int) != c && check8 false ⟨B8.h.y,B8.h.u,B8.h.v,B8.h.x,B8.h.z⟩ (4) (-1) c) = false
  apply any_false_of_forall; intro c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [cell_8_8_a_a5_b2_c0, Bool.and_false]
  · rw [cell_8_8_a_a5_b2_c1, Bool.and_false]
  · simp [bne_self_eq_false]
  · rw [cell_8_8_a_a5_b2_c3, Bool.and_false]
  · rw [cell_8_8_a_a5_b2_c4, Bool.and_false]
  · simp [bne_self_eq_false]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_8_a_a5_b3 : (options B8 false).any (fun c => (4 : Int) != c && (1 : Int) != c && check8 false ⟨B8.h.y,B8.h.u,B8.h.v,B8.h.x,B8.h.z⟩ (4) (1) c) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_8_a_a5_b4_c0_red : validP ⟨0,2,4,-4,1⟩ (4) (2) (5) (40) (0) [20,10,-20,28,16] [-20,0,5,10,20] [-20,-10,-5,5,10,20] [-40,-30,-25,-20,-15,-10,-5,5,10,15,20,25,30,40] = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_8_a_a5_b4_c0_val : validP ⟨0,2,4,-4,1⟩ (4) (2) (102400) (819200) (0) [409600,204800,-409600,573440,327680] [-409600,0,102400,204800,409600] [-409600,-204800,-102400,102400,204800,409600] [-819200,-614400,-512000,-409600,-307200,-204800,-102400,102400,204800,307200,409600,512000,614400,819200] = false := by
  have hs := validP_scale ⟨0,2,4,-4,1⟩ (4) (2) (5) (40) (0) (20480) [20,10,-20,28,16] [-20,0,5,10,20] [-20,-10,-5,5,10,20] [-40,-30,-25,-20,-15,-10,-5,5,10,15,20,25,30,40] (by decide)
  have hg : (5 : Int) * (20480) = (102400) := by decide
  have hp : (40 : Int) * (20480) = (819200) := by decide
  have hs' : (0 : Int) * (20480) = (0) := by decide
  have hF : ([20,10,-20,28,16] : List Int).map (· * (20480 : Int)) = [409600,204800,-409600,573440,327680] := by decide
  have hH : ([-20,0,5,10,20] : List Int).map (· * (20480 : Int)) = [-409600,0,102400,204800,409600] := by decide
  have hR : ([-20,-10,-5,5,10,20] : List Int).map (· * (20480 : Int)) = [-409600,-204800,-102400,102400,204800,409600] := by decide
  have hD : ([-40,-30,-25,-20,-15,-10,-5,5,10,15,20,25,30,40] : List Int).map (· * (20480 : Int)) = [-819200,-614400,-512000,-409600,-307200,-204800,-102400,102400,204800,307200,409600,512000,614400,819200] := by decide
  simp only [hg, hp, hs', hF, hH, hR, hD] at hs
  exact hs.trans cell_8_8_a_a5_b4_c0_red
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_8_a_a5_b4_c0 : check8 false ⟨B8.h.y,B8.h.u,B8.h.v,B8.h.x,B8.h.z⟩ (4) (2) (-4) = false := by
  have hdef : check8 false ⟨B8.h.y,B8.h.u,B8.h.v,B8.h.x,B8.h.z⟩ (4) (2) (-4) = (true && validP ⟨0,2,4,-4,1⟩ (4) (2) (102400) (819200) (0) [409600,204800,-409600,573440,327680] [-409600,0,102400,204800,409600] [-409600,-204800,-102400,102400,204800,409600] [-819200,-614400,-512000,-409600,-307200,-204800,-102400,102400,204800,307200,409600,512000,614400,819200]) := rfl
  rw [hdef, cell_8_8_a_a5_b4_c0_val, Bool.and_false]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_8_a_a5_b4_c1_red : validP ⟨0,2,4,-4,1⟩ (4) (2) (7) (70) (0) [28,14,-14,42,22] [-28,0,7,14,28] [-28,-14,-7,7,14,28] [-56,-42,-35,-28,-21,-14,-7,7,14,21,28,35,42,56] = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_8_a_a5_b4_c1_val : validP ⟨0,2,4,-4,1⟩ (4) (2) (21504) (215040) (0) [86016,43008,-43008,129024,67584] [-86016,0,21504,43008,86016] [-86016,-43008,-21504,21504,43008,86016] [-172032,-129024,-107520,-86016,-64512,-43008,-21504,21504,43008,64512,86016,107520,129024,172032] = false := by
  have hs := validP_scale ⟨0,2,4,-4,1⟩ (4) (2) (7) (70) (0) (3072) [28,14,-14,42,22] [-28,0,7,14,28] [-28,-14,-7,7,14,28] [-56,-42,-35,-28,-21,-14,-7,7,14,21,28,35,42,56] (by decide)
  have hg : (7 : Int) * (3072) = (21504) := by decide
  have hp : (70 : Int) * (3072) = (215040) := by decide
  have hs' : (0 : Int) * (3072) = (0) := by decide
  have hF : ([28,14,-14,42,22] : List Int).map (· * (3072 : Int)) = [86016,43008,-43008,129024,67584] := by decide
  have hH : ([-28,0,7,14,28] : List Int).map (· * (3072 : Int)) = [-86016,0,21504,43008,86016] := by decide
  have hR : ([-28,-14,-7,7,14,28] : List Int).map (· * (3072 : Int)) = [-86016,-43008,-21504,21504,43008,86016] := by decide
  have hD : ([-56,-42,-35,-28,-21,-14,-7,7,14,21,28,35,42,56] : List Int).map (· * (3072 : Int)) = [-172032,-129024,-107520,-86016,-64512,-43008,-21504,21504,43008,64512,86016,107520,129024,172032] := by decide
  simp only [hg, hp, hs', hF, hH, hR, hD] at hs
  exact hs.trans cell_8_8_a_a5_b4_c1_red
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_8_a_a5_b4_c1 : check8 false ⟨B8.h.y,B8.h.u,B8.h.v,B8.h.x,B8.h.z⟩ (4) (2) (-2) = false := by
  have hdef : check8 false ⟨B8.h.y,B8.h.u,B8.h.v,B8.h.x,B8.h.z⟩ (4) (2) (-2) = (true && validP ⟨0,2,4,-4,1⟩ (4) (2) (21504) (215040) (0) [86016,43008,-43008,129024,67584] [-86016,0,21504,43008,86016] [-86016,-43008,-21504,21504,43008,86016] [-172032,-129024,-107520,-86016,-64512,-43008,-21504,21504,43008,64512,86016,107520,129024,172032]) := rfl
  rw [hdef, cell_8_8_a_a5_b4_c1_val, Bool.and_false]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_8_a_a5_b4_c2 : check8 false ⟨B8.h.y,B8.h.u,B8.h.v,B8.h.x,B8.h.z⟩ (4) (2) (-1) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_8_a_a5_b4_c3 : check8 false ⟨B8.h.y,B8.h.u,B8.h.v,B8.h.x,B8.h.z⟩ (4) (2) (1) = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_8_a_a5_b4 : (options B8 false).any (fun c => (4 : Int) != c && (2 : Int) != c && check8 false ⟨B8.h.y,B8.h.u,B8.h.v,B8.h.x,B8.h.z⟩ (4) (2) c) = false := by
  change ([-4,-2,-1,1,2,4] : List Int).any (fun c => (4 : Int) != c && (2 : Int) != c && check8 false ⟨B8.h.y,B8.h.u,B8.h.v,B8.h.x,B8.h.z⟩ (4) (2) c) = false
  apply any_false_of_forall; intro c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [cell_8_8_a_a5_b4_c0, Bool.and_false]
  · rw [cell_8_8_a_a5_b4_c1, Bool.and_false]
  · rw [cell_8_8_a_a5_b4_c2, Bool.and_false]
  · rw [cell_8_8_a_a5_b4_c3, Bool.and_false]
  · simp [bne_self_eq_false]
  · simp [bne_self_eq_false]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
private theorem cell_8_8_a_a5 : (options B8 false).any (fun b => (4 : Int) != b && (options B8 false).any (fun c => (4 : Int) != c && b != c && check8 false ⟨B8.h.y,B8.h.u,B8.h.v,B8.h.x,B8.h.z⟩ (4) b c)) = false := by
  change ([-4,-2,-1,1,2,4] : List Int).any (fun b => (4 : Int) != b && (options B8 false).any (fun c => (4 : Int) != c && b != c && check8 false ⟨B8.h.y,B8.h.u,B8.h.v,B8.h.x,B8.h.z⟩ (4) b c)) = false
  apply any_false_of_forall; intro b hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [cell_8_8_a_a5_b0, Bool.and_false]
  · rw [cell_8_8_a_a5_b1, Bool.and_false]
  · rw [cell_8_8_a_a5_b2, Bool.and_false]
  · rw [cell_8_8_a_a5_b3, Bool.and_false]
  · rw [cell_8_8_a_a5_b4, Bool.and_false]
  · simp [bne_self_eq_false]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
theorem cell_8_8_a : solve8 false ⟨B8.h.y,B8.h.u,B8.h.v,B8.h.x,B8.h.z⟩ = false := by
  change ([-4,-2,-1,1,2,4] : List Int).any (fun a => (options B8 false).any (fun b => a != b && (options B8 false).any (fun c => a != c && b != c && check8 false ⟨B8.h.y,B8.h.u,B8.h.v,B8.h.x,B8.h.z⟩ a b c))) = false
  apply any_false_of_forall; intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell_8_8_a_a0
  · exact cell_8_8_a_a1
  · exact cell_8_8_a_a2
  · exact cell_8_8_a_a3
  · exact cell_8_8_a_a4
  · exact cell_8_8_a_a5
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
theorem cell_8_8_b : solve8 true ⟨B8.h.y,B8.h.u,B8.h.v,B8.h.x,B8.h.z⟩ = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
theorem cell_8_8 : (solve8 false ⟨B8.h.y,B8.h.u,B8.h.v,B8.h.x,B8.h.z⟩ || solve8 true ⟨B8.h.y,B8.h.u,B8.h.v,B8.h.x,B8.h.z⟩) = false := by rw [cell_8_8_a, cell_8_8_b]; rfl
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
theorem cell_8_9_a : solve8 false ⟨B8.h.z,B8.h.u,B8.h.v,B8.h.x,B8.h.y⟩ = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
theorem cell_8_9_b : solve8 true ⟨B8.h.z,B8.h.u,B8.h.v,B8.h.x,B8.h.y⟩ = false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
theorem cell_8_9 : (solve8 false ⟨B8.h.z,B8.h.u,B8.h.v,B8.h.x,B8.h.y⟩ || solve8 true ⟨B8.h.z,B8.h.u,B8.h.v,B8.h.x,B8.h.y⟩) = false := by rw [cell_8_9_a, cell_8_9_b]; rfl
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
theorem board8 : search8 = false := by
  simp only [search8, selections, List.any_cons, List.any_nil, cell_8_0, cell_8_1, cell_8_2, cell_8_3, cell_8_4, cell_8_5, cell_8_6, cell_8_7, cell_8_8, cell_8_9, Bool.false_or]
end Second.Five.Reflect
namespace Second.Five.Reflect
open Second.Charts Second.Rect Finset
open scoped Classical
noncomputable section
variable {Q : List F} {S C : Finset ℝ} {L K a b : ℝ} {f : ℝ → ℝ}
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 6000 in
set_option synthInstance.maxSize 8192 in
theorem normalise8 (fi : Fits B8 Q) (r : Realised S Q) (nc : C.card=6)
    (no : 0 ∉ C) (ln : L ≠ 0) (bal : b-a=L+C.sum id)
    (rich : ∀ x ∈ C, 3 ≤ ((insert a S).filter fun z => z+x ∈ insert b S).card)
    (pole : ∀ x ∈ C, x ≠ -L) (inside : ∀ x ∈ C, ∃ s ∈ S, s+x ∈ S)
    (im : S.image f=C) (inj : Set.InjOn f ↑S)
    (coh : ∀ s ∈ S, s*(f s+L)=K*f s) : search8 = true := by
  obtain ⟨p,m,rows,jct⟩ := r
  obtain ⟨ho,hx,hy,vw,vb,ddt,diff,unique,notmid,repeat',hands⟩ := fi
  let D := p.x
  let e := p.y/D
  let A := (a-m)/D
  let δ := (b-a)/D
  let g := fun z => f (m+D*z)/D
  have nz : D≠0 := by
    intro eq
    have bad := jct _ (mem_dd hx ho) _ (mem_dd ho ho) (by simp [show p.x=0 from eq])
    exact (by decide : X-O≠O-O) bad
  have del : ∀ x : ℝ, D*(x/D)=x := fun x => by rw [mul_comm];exact div_mul_cancel₀ x nz
  have ed : D*e=p.y := del _
  have nd : ∀ i, D*g i=f (m+D*i) := fun i => del _
  have row (i : ℝ) : Grid B8 e i ↔ m+D*i ∈ S := by
    rw [rows]
    constructor
    · rintro (rfl|⟨j,hj,rfl⟩)
      · exact ⟨_,hy,by rw [at_Y,ed]⟩
      exact ⟨_,(vb _ hj).1,by rw [at_scale,at_X,mul_comm]⟩
    rintro ⟨q,hq,eq⟩
    apply add_left_cancel at eq
    rcases vw _ hq with rfl|⟨j,hj,rfl⟩
    · rw [at_Y] at eq
      exact .inl (mul_left_cancel₀ nz (eq.symm.trans ed.symm))
    rw [at_scale,at_X,mul_comm] at eq
    exact .inr ⟨_,hj,mul_left_cancel₀ nz eq⟩
  have mem (i) (hi : Grid B8 e i) : D*g i ∈ C := by
    rw [nd,←im]
    exact mem_image_of_mem f ((row _).mp hi)
  have jp (i) (hi : Grid B8 e i) (j) (hj : Grid B8 e j) (eq : D*g i=D*g j) : i=j := by
    rw [nd,nd] at eq
    exact mul_left_cancel₀ nz (add_left_cancel (inj ((row _).mp hi) ((row _).mp hj) eq))
  have miss : ¬ Has (group B8.h) e := by
    rintro ⟨i,hi,eq⟩
    have bad := jct _ (mem_dd hy ho) _ (mem_dd (vb _ hi).1 ho)
      (by rw [at_sub,at_sub,at_scale,at_X,at_Y,eq,←ed,mul_comm])
    have h : ∀ w : F, w-O=w := by
      intro w
      change F.mk (w.x-0) (w.y-0) (w.e-0) (w.f-0) (w.a-0)=w
      simp
    rw [h,h] at bad
    exact (vb _ hi).2 bad
  apply search8_hit (e:=e) (A:=A) (δ:=δ) (m:=m/D) (K:=K/D) (L:=L/D) (f:=g)
  refine ⟨div_ne_zero ln nz,miss,?_,diff,fun k hk => (hands _ hk).1,
    fun i hi j hj eq => jp i hi j hj (by rw [eq]),?_,?_,?_,?_,?_⟩
  · intro i hi
    constructor
    · rintro ⟨t,ht,eq⟩
      exact unique _ hi _ ht (jct _ (mem_dd hy (vb _ hi).1) _ (ddt _ ht) (by
        rw [at_sub,at_Y,at_scale,at_scale,at_X,eq,←ed];unfold D;ring))
    rintro ⟨j,hj,eq⟩
    exact notmid _ hi _ hj (jct _ (mem_dd hy (vb _ hi).1) _ (mem_dd (vb _ hj).1 hy) (by
      rw [at_sub,at_sub,at_Y,at_scale,at_scale,at_X,eq,←ed];unfold D;ring))
  · intro i hi
    apply mul_left_cancel₀ (mul_ne_zero nz nz)
    calc
      _ = (D*(m/D+i))*(D*(g i+L/D)) := by ring
      _ = (D*(K/D))*(D*g i) := by
        rw [mul_add,mul_add,nd,del m,del L,del K];exact coh _ ((row _).mp hi)
      _ = _ := by ring
  · intro i hi
    refine ⟨?_,?_⟩
    · intro eq
      exact no (by simpa [eq] using mem _ hi)
    intro eq
    apply pole _ (mem i hi)
    linear_combination D*eq - del L
  · intro i hi
    obtain ⟨s,hs,hs'⟩ := inside _ (mem i hi)
    have v := mem i hi
    have ne : g i ≠ 0 := fun eq => no (by simpa [eq] using v)
    obtain ⟨u,hu,eu⟩ := (rows _).mp hs
    obtain ⟨w,hw,ew⟩ := (rows _).mp hs'
    rcases vw _ hu with rfl|⟨j,hj,rfl⟩ <;> rcases vw _ hw with rfl|⟨k,hk,rfl⟩
    · exact (ne (mul_left_cancel₀ nz (by rw [mul_zero];linarith))).elim
    · refine .inr (.inl ⟨_,hk,mul_left_cancel₀ nz ?_⟩)
      rw [at_Y,←ed] at eu
      rw [at_scale,at_X,mul_comm] at ew
      rw [mul_add];change m+D*(k:ℝ)=_ at ew;linarith
    · refine .inr (.inr ⟨_,hj,mul_left_cancel₀ nz ?_⟩)
      rw [at_Y,←ed] at ew
      rw [at_scale,at_X,mul_comm] at eu
      rw [mul_sub];change m+D*(j:ℝ)=_ at eu;linarith
    rw [at_scale,at_X,mul_comm] at ew eu
    change m+D*(j:ℝ)=_ at eu
    change m+D*(k:ℝ)=_ at ew
    have neq : k ≠ j := fun h => ne (mul_left_cancel₀ nz (by rw [h] at ew;rw [mul_zero];linarith))
    exact .inl ⟨_,diff _ hk _ hj neq,mul_left_cancel₀ nz (by push_cast;rw [mul_sub];linarith)⟩
  · intro i hi outside
    have few : Pairs.occ S (D*g i) < 2 := by
      by_contra! big
      obtain ⟨u,hu,v,hv,uv⟩ := one_lt_card.mp big
      obtain ⟨us,ut⟩ := mem_filter.mp hu
      obtain ⟨vs,vt⟩ := mem_filter.mp hv
      obtain ⟨x,hx,ex⟩ := (rows _).mp ut
      obtain ⟨y,hy,ey⟩ := (rows _).mp us
      obtain ⟨z,hz,ez⟩ := (rows _).mp vt
      obtain ⟨w,hw,ew⟩ := (rows _).mp vs
      have eq := jct _ (mem_dd hx hy) _ (mem_dd hz hw) (by rw [at_sub,at_sub];linarith)
      rcases repeat' _ hx _ hy _ hz _ hw eq with r|r|⟨t,ht,r⟩
      · rw [r] at ex
        have off : D*g i ≠ 0 := fun h => no (h ▸ mem i hi)
        exact off (by linarith)
      · rw [r] at ex;exact uv (by linarith)
      apply outside
      have diff' : atF p (x-y)=D*g i := by rw [at_sub];linarith
      rw [r,at_scale,at_X,mul_comm] at diff'
      exact ⟨_,ht,mul_left_cancel₀ nz diff'⟩
    obtain ⟨_,u,v⟩ := (Pairs.contacts (rich _ (mem i hi)) (lt_trans few (by decide))).2 few
    rw [row,row]
    have aa : D*A=a-m := del _
    have bb : D*δ=b-a := del _
    rw [mul_add,mul_sub,mul_add,aa,bb]
    exact ⟨by rw [show m+(a-m+D*g i)=a+D*g i by ring];exact u,
      by rw [show m+(a-m+(b-a)-D*g i)=b-D*g i by ring];exact v⟩
  intro k hk
  have sm := sum_row (hands _ hk).1 (hands _ hk).2 miss nc mem jp
  apply mul_left_cancel₀ nz
  rw [mul_add,sm,del,show D*δ=b-a from del _]
  linarith
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 6000 in
set_option synthInstance.maxSize 8192 in
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 6000 in
set_option synthInstance.maxSize 8192 in
theorem fit8 : Fits B8 (plane[8]?.getD []) := by unfold Fits InHand; decide +kernel
end
end Second.Five.Reflect
section
open Finset
open scoped Classical
private theorem expr_to_chart {S : Finset ℝ} (h : (∃ q ∈ (((List.range 64).filter fun i => (0x100 : Nat).testBit i).map fun i => let d : Nat → Int × Int × Int := fun k => let v := ((0x56b4eab89160c34aadaa556d57ab6b115b582adac24ab60ab59115a55aad62d56b1e2b87315c3a4ae1a5570d22b86d55c358ad8bd56e912b74c55ba7aadd2e56ea22b82b55ba54add2356e9ab06ad95ba78add2d56e5aab750d1c3a88e192470e92387151c34a8e1aaa64d1a3876d1c3940e1a3470c5a387311c35a8e1a2470cda3864d1c3488e1b5470d623872d1c3744e9c356e56ab652d59b96ad94256ca1b156d55b2748d5c3 : Nat) >>> ((3*i+k)*7)) &&& 127; (Int.ofNat (v/8)-6,Int.ofNat (v%8)-3,0); [(0,0,0),(1,0,0),(0,1,0),d 0,d 1,d 2]), ∃ x y e m : ℝ, (∀ z, z ∈ S ↔ ∃ u ∈ q, m+((u.1:ℝ)*x+(u.2.1:ℝ)*y+(u.2.2:ℝ)*e)=z) ∧ ∀ a ∈ q, ∀ b ∈ q, ∀ c ∈ q, ∀ d ∈ q, ((a.1:ℝ)-b.1)*x+((a.2.1:ℝ)-b.2.1)*y+((a.2.2:ℝ)-b.2.2)*e=((c.1:ℝ)-d.1)*x+((c.2.1:ℝ)-d.2.1)*y+((c.2.2:ℝ)-d.2.2)*e → (a.1-b.1,a.2.1-b.2.1,a.2.2-b.2.2)=(c.1-d.1,c.2.1-d.2.1,c.2.2-d.2.2))) :
    ∃ i ∈ ([8] : List Nat), Second.Charts.Realised S (Second.Charts.plane[i]?.getD []) := by
  have hdec : ∀ i ∈ ([8] : List Nat),
      (fun i => let d : Nat → Int × Int × Int := fun k => let v := ((0x56b4eab89160c34aadaa556d57ab6b115b582adac24ab60ab59115a55aad62d56b1e2b87315c3a4ae1a5570d22b86d55c358ad8bd56e912b74c55ba7aadd2e56ea22b82b55ba54add2356e9ab06ad95ba78add2d56e5aab750d1c3a88e192470e92387151c34a8e1aaa64d1a3876d1c3940e1a3470c5a387311c35a8e1a2470cda3864d1c3488e1b5470d623872d1c3744e9c356e56ab652d59b96ad94256ca1b156d55b2748d5c3 : Nat) >>> ((3*i+k)*7)) &&& 127; (Int.ofNat (v/8)-6,Int.ofNat (v%8)-3,0); [(0,0,0),(1,0,0),(0,1,0),d 0,d 1,d 2]) i = (Second.Charts.plane[i]?.getD []).map (fun v => (v.x, v.y, v.e)) := by decide +kernel
  have hfa : ∀ i ∈ ([8] : List Nat),
      ∀ v ∈ (Second.Charts.plane[i]?.getD []), v.f = 0 ∧ v.a = 0 := by decide +kernel
  have hmem : ∀ i ∈ (List.range 64).filter (fun j => (0x100 : Nat).testBit j),
      i ∈ ([8] : List Nat) := by decide +kernel
  obtain ⟨q, hq, x, y, e, m, hcov, hinj⟩ := h
  obtain ⟨i, hi, hq_eq⟩ := List.mem_map.mp hq
  have hi' := hmem i hi
  let q0 := Second.Charts.plane[i]?.getD []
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
theorem OMA.solution : OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H3 := by
  intro S C ns nc nz inside L K ln kn f im inj law a b ha hb bal _A _B wide perm rich hsm
  obtain ⟨i, hi, hr⟩ := expr_to_chart hsm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl
  exact (Bool.false_ne_true (Second.Five.Reflect.board8.symm.trans (Second.Five.Reflect.normalise8 Second.Five.Reflect.fit8 hr nc nz ln bal (fun r h => (rich r h).2.1) (fun r h => (rich r h).1) inside im inj law))).elim
