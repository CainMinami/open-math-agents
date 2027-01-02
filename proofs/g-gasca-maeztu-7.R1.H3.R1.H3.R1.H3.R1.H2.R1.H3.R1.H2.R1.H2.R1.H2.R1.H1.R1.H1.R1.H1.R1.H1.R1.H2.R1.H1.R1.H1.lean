import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
import Mathlib

/-!
# S0b_H1_H1_OMA (memory-lean canary): End-to-end `OMA.solution` for `OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1`

- `noncomputable section` around `Leaf_S0b_H1_H1_OMA` (zero bytecode/IR gen).
- Lossless 122-bit single-Nat packing for `q*`, `p*`, `repCerts*` (~10x fewer AST nodes).
- Balanced <=8-way `if`-tree dispatchers for ALL tables (including `badAt` — compact lookup tables).
- `4`-row `decide +kernel` chunks for `qOv4Blk`, `qCoreBlk`, `qFullBlk`, `pBlk`.

-/

-- === SECTION 1: RepeatSeeds + RepeatLatticeBase ===
-- === BEGIN RepeatSeeds.lean ===
namespace RepeatSeeds

def seedCodes : List Nat := [
  38079111744,30428246592,21972529728,
  20630869632,35797382784,18483394176]

def seedAt (k : Nat) : Nat :=
  if k == 0 then 38079111744 else
  if k == 1 then 30428246592 else
  if k == 2 then 21972529728 else
  if k == 3 then 20630869632 else
  if k == 4 then 35797382784 else
  18483394176

def ov0Codes : List Nat := [
  36736874001,36602689041,12979942929,10832983569,2377266705,
  38289032721,37232068113,11468555793,37230003729,2878653969,
  38079070353,11906713233,3450996369,8685500049,3447899793]

def ov0At (k : Nat) : Nat :=
  if k == 0 then 36736874001 else
  if k == 1 then 36602689041 else
  if k == 2 then 12979942929 else
  if k == 3 then 10832983569 else
  if k == 4 then 2377266705 else
  if k == 5 then 38289032721 else
  if k == 6 then 37232068113 else
  if k == 7 then 11468555793 else
  if k == 8 then 37230003729 else
  if k == 9 then 2878653969 else
  if k == 10 then 38079070353 else
  if k == 11 then 11906713233 else
  if k == 12 then 3450996369 else
  if k == 13 then 8685500049 else
  3447899793

end RepeatSeeds
-- === END RepeatSeeds.lean ===

-- === BEGIN RepeatLatticeBase.lean ===
namespace RepeatLattice

/-!
# RepeatLatticeBase

Pure `Init` compact representation for the `S2 -> S3 -> S4 -> S5` inductive canonical
lattice closing `Crossings.Question` (`W30RepeatTiny.lean`).

- A row (matching of 6 cells `[(0,y0,z0),...,(5,y5,z5)]`) is packed into a 36-bit `Nat`:
  entry `i` occupies bits `6*i .. 6*i+5`, with `y_i` in bits `0..2` and `z_i` in bits `3..5`.
- A symmetry `w = (m, x, y, z) ∈ S₃ × S₆³` is packed into a 57-bit `Nat`:
  `m` in bits `0..2`, `x0..x5` in bits `3..20`, `y0..y5` in bits `21..38`, `z0..z5` in bits `39..56`.
  Move order matches `Crossings.Move`: `0=abc, 1=acb, 2=bac, 3=bca, 4=cab, 5=cba`.
-/

def oct6 (n : Nat) : Nat := (n % 8) % 6
def rowY (c i : Nat) : Nat := (c >>> (6 * i)) &&& 7
def rowZ (c i : Nat) : Nat := (c >>> (6 * i + 3)) &&& 7

def legalN (x y z : Nat) : Bool :=
  (x == y && y == z) || (x != y && y != z && x != z)

def allLt6 (f : Nat → Nat) : Bool :=
  f 0 < 6 && f 1 < 6 && f 2 < 6 && f 3 < 6 && f 4 < 6 && f 5 < 6

def allNe6 (f : Nat → Nat) : Bool :=
  f 0 != f 1 && f 0 != f 2 && f 0 != f 3 && f 0 != f 4 && f 0 != f 5 &&
  f 1 != f 2 && f 1 != f 3 && f 1 != f 4 && f 1 != f 5 &&
  f 2 != f 3 && f 2 != f 4 && f 2 != f 5 &&
  f 3 != f 4 && f 3 != f 5 &&
  f 4 != f 5

def isPerm6 (f : Nat → Nat) : Bool :=
  allLt6 f && allNe6 f

def validCode (c : Nat) : Bool :=
  c < (1 <<< 36) &&
  isPerm6 (rowY c) &&
  isPerm6 (rowZ c) &&
  legalN 0 (rowY c 0) (rowZ c 0) &&
  legalN 1 (rowY c 1) (rowZ c 1) &&
  legalN 2 (rowY c 2) (rowZ c 2) &&
  legalN 3 (rowY c 3) (rowZ c 3) &&
  legalN 4 (rowY c 4) (rowZ c 4) &&
  legalN 5 (rowY c 5) (rowZ c 5)

def diagCode : Nat :=
  0 ||| (9 <<< 6) ||| (18 <<< 12) ||| (27 <<< 18) ||| (36 <<< 24) ||| (45 <<< 30)

def yzMask (c : Nat) : Nat :=
  (1 <<< (6 * rowY c 0 + rowZ c 0)) |||
  (1 <<< (6 * rowY c 1 + rowZ c 1)) |||
  (1 <<< (6 * rowY c 2 + rowZ c 2)) |||
  (1 <<< (6 * rowY c 3 + rowZ c 3)) |||
  (1 <<< (6 * rowY c 4 + rowZ c 4)) |||
  (1 <<< (6 * rowY c 5 + rowZ c 5))

def ovStep (c1 c2 i : Nat) : Nat :=
  if rowY c1 i == rowY c2 i && rowZ c1 i == rowZ c2 i then 1 else 0

def ovCode (c1 c2 : Nat) : Nat :=
  ovStep c1 c2 0 + ovStep c1 c2 1 + ovStep c1 c2 2 +
  ovStep c1 c2 3 + ovStep c1 c2 4 + ovStep c1 c2 5

def pairOkAt (c1 c2 m2 i : Nat) : Bool :=
  let y1 := rowY c1 i; let z1 := rowZ c1 i
  let y2 := rowY c2 i; let z2 := rowZ c2 i
  if y1 == y2 && z1 == z2 then true
  else y1 != y2 && z1 != z2 && ((m2 >>> (6 * y1 + z1)) &&& 1) == 0

def pairOkCode (v c1 c2 : Nat) : Bool :=
  let m2 := yzMask c2
  decide (ovCode c1 c2 ≤ v) &&
  pairOkAt c1 c2 m2 0 && pairOkAt c1 c2 m2 1 && pairOkAt c1 c2 m2 2 &&
  pairOkAt c1 c2 m2 3 && pairOkAt c1 c2 m2 4 && pairOkAt c1 c2 m2 5

/-! ## Symmetry group S₃ × S₆³ packed in 57 bits -/

def symM (w : Nat) : Nat := w &&& 7
def symX (w i : Nat) : Nat := (w >>> (3 + 3 * i)) &&& 7
def symY (w i : Nat) : Nat := (w >>> (21 + 3 * i)) &&& 7
def symZ (w i : Nat) : Nat := (w >>> (39 + 3 * i)) &&& 7

def packPerm6 (f : Nat → Nat) : Nat :=
  f 0 ||| (f 1 <<< 3) ||| (f 2 <<< 6) ||| (f 3 <<< 9) ||| (f 4 <<< 12) ||| (f 5 <<< 15)

def packSym (m : Nat) (x y z : Nat → Nat) : Nat :=
  m ||| (packPerm6 x <<< 3) ||| (packPerm6 y <<< 21) ||| (packPerm6 z <<< 39)

def idSym : Nat := packSym 0 id id id

def validSym (w : Nat) : Bool :=
  w < (1 <<< 57) &&
  symM w < 6 &&
  isPerm6 (symX w) &&
  isPerm6 (symY w) &&
  isPerm6 (symZ w)

def axisN (m a b c : Nat) : Nat × Nat × Nat :=
  match m with
  | 0 => (a, b, c)
  | 1 => (a, c, b)
  | 2 => (b, a, c)
  | 3 => (b, c, a)
  | 4 => (c, a, b)
  | _ => (c, b, a)

def renCell (w a b c : Nat) : Nat × Nat × Nat :=
  let (r0, r1, r2) := axisN (symM w) a b c
  (symX w r0, symY w r1, symZ w r2)

def cellBits (a b c : Nat) : Nat := (b ||| (c <<< 3)) <<< (6 * a)

def actCode (w c : Nat) : Nat :=
  let (a0, b0, d0) := renCell w 0 (rowY c 0) (rowZ c 0)
  let (a1, b1, d1) := renCell w 1 (rowY c 1) (rowZ c 1)
  let (a2, b2, d2) := renCell w 2 (rowY c 2) (rowZ c 2)
  let (a3, b3, d3) := renCell w 3 (rowY c 3) (rowZ c 3)
  let (a4, b4, d4) := renCell w 4 (rowY c 4) (rowZ c 4)
  let (a5, b5, d5) := renCell w 5 (rowY c 5) (rowZ c 5)
  cellBits a0 b0 d0 ||| cellBits a1 b1 d1 ||| cellBits a2 b2 d2 |||
  cellBits a3 b3 d3 ||| cellBits a4 b4 d4 ||| cellBits a5 b5 d5

def invPerm6 (f : Nat → Nat) (v : Nat) : Nat :=
  if f 0 == v then 0 else if f 1 == v then 1 else if f 2 == v then 2 else
  if f 3 == v then 3 else if f 4 == v then 4 else 5

def invSym (w : Nat) : Nat :=
  let m := symM w
  let ix := invPerm6 (symX w)
  let iy := invPerm6 (symY w)
  let iz := invPerm6 (symZ w)
  match m with
  | 0 => packSym 0 ix iy iz
  | 1 => packSym 1 ix iz iy
  | 2 => packSym 2 iy ix iz
  | 3 => packSym 4 iz ix iy
  | 4 => packSym 3 iy iz ix
  | _ => packSym 5 iz iy ix

def compAxis (m2 m1 : Nat) : Nat :=
  let (a, b, c) := axisN m1 0 1 2
  let (x, y, z) := axisN m2 a b c
  match x, y, z with
  | 0, 1, 2 => 0 | 0, 2, 1 => 1 | 1, 0, 2 => 2
  | 1, 2, 0 => 3 | 2, 0, 1 => 4 | _, _, _ => 5

def pickPerm (p0 p1 p2 : Nat → Nat) (k : Nat) : Nat → Nat :=
  match k with | 0 => p0 | 1 => p1 | _ => p2

def compSym (w2 w1 : Nat) : Nat :=
  let m1 := symM w1; let m2 := symM w2
  let (q0, q1, q2) := axisN m2 0 1 2
  let p0 := symX w1; let p1 := symY w1; let p2 := symZ w1
  packSym (compAxis m2 m1)
    (fun i => symX w2 (pickPerm p0 p1 p2 q0 i))
    (fun i => symY w2 (pickPerm p0 p1 p2 q1 i))
    (fun i => symZ w2 (pickPerm p0 p1 p2 q2 i))

def normSym (c : Nat) : Nat :=
  packSym 0 id (invPerm6 (rowY c)) (invPerm6 (rowZ c))

/-! ## Containment, relabelling, and slimness checks -/

def unpackRow (n u : Nat) : Nat := (n >>> (36 * u)) &&& ((1 <<< 36) - 1)

def cellInRow (c a b d : Nat) : Bool :=
  a < 6 && rowY c a == b && rowZ c a == d

def cellInRows (rows : List Nat) (a b d : Nat) : Bool :=
  rows.any (fun c => cellInRow c a b d)

def badEntryOk (rows : List Nat) (w n u i : Nat) : Bool :=
  let x := n >>> (36 * u + 6 * i)
  let (a, b, d) := renCell w i (oct6 x) (oct6 (x >>> 3))
  cellInRows rows a b d

def badBlockOk (rows : List Nat) (w n u : Nat) : Bool :=
  badEntryOk rows w n u 0 && badEntryOk rows w n u 1 && badEntryOk rows w n u 2 &&
  badEntryOk rows w n u 3 && badEntryOk rows w n u 4 && badEntryOk rows w n u 5

def containsBadCode (rows : List Nat) (n w : Nat) : Bool :=
  validSym w &&
  badBlockOk rows w n 0 && badBlockOk rows w n 1 && badBlockOk rows w n 2 &&
  badBlockOk rows w n 3 && badBlockOk rows w n 4

def rowAt3 (r0 r1 r2 u : Nat) : Nat :=
  match u with | 0 => r0 | 1 => r1 | _ => r2

def rowAt4 (r0 r1 r2 r3 u : Nat) : Nat :=
  match u with | 0 => r0 | 1 => r1 | 2 => r2 | _ => r3

def rowAt5 (r0 r1 r2 r3 r4 u : Nat) : Nat :=
  match u with | 0 => r0 | 1 => r1 | 2 => r2 | 3 => r3 | _ => r4

def pmAt2 (pm u : Nat) : Nat := (pm >>> (2 * u)) &&& 3
def pmAt3 (pm u : Nat) : Nat := (pm >>> (3 * u)) &&& 7

def isPerm3 (pm : Nat) : Bool :=
  let p0 := pmAt2 pm 0; let p1 := pmAt2 pm 1; let p2 := pmAt2 pm 2
  p0 < 3 && p1 < 3 && p2 < 3 && p0 != p1 && p0 != p2 && p1 != p2

def isPerm4 (pm : Nat) : Bool :=
  let p0 := pmAt2 pm 0; let p1 := pmAt2 pm 1; let p2 := pmAt2 pm 2; let p3 := pmAt2 pm 3
  p0 < 4 && p1 < 4 && p2 < 4 && p3 < 4 &&
  p0 != p1 && p0 != p2 && p0 != p3 && p1 != p2 && p1 != p3 && p2 != p3

def isPerm5 (pm : Nat) : Bool :=
  let p0 := pmAt3 pm 0; let p1 := pmAt3 pm 1; let p2 := pmAt3 pm 2
  let p3 := pmAt3 pm 3; let p4 := pmAt3 pm 4
  p0 < 5 && p1 < 5 && p2 < 5 && p3 < 5 && p4 < 5 &&
  p0 != p1 && p0 != p2 && p0 != p3 && p0 != p4 &&
  p1 != p2 && p1 != p3 && p1 != p4 &&
  p2 != p3 && p2 != p4 && p3 != p4

def isoTripleOk (s0 s1 s2 t0 t1 t2 pm w : Nat) : Bool :=
  validSym w && isPerm3 pm &&
  actCode w s0 == rowAt3 t0 t1 t2 (pmAt2 pm 0) &&
  actCode w s1 == rowAt3 t0 t1 t2 (pmAt2 pm 1) &&
  actCode w s2 == rowAt3 t0 t1 t2 (pmAt2 pm 2)

def isoQuadOk (s0 s1 s2 s3 t0 t1 t2 t3 pm w : Nat) : Bool :=
  validSym w && isPerm4 pm &&
  actCode w s0 == rowAt4 t0 t1 t2 t3 (pmAt2 pm 0) &&
  actCode w s1 == rowAt4 t0 t1 t2 t3 (pmAt2 pm 1) &&
  actCode w s2 == rowAt4 t0 t1 t2 t3 (pmAt2 pm 2) &&
  actCode w s3 == rowAt4 t0 t1 t2 t3 (pmAt2 pm 3)

def relabelsGoodCode (r0 r1 r2 r3 r4 gn pm w : Nat) : Bool :=
  validSym w && isPerm5 pm &&
  actCode w (unpackRow gn 0) == rowAt5 r0 r1 r2 r3 r4 (pmAt3 pm 0) &&
  actCode w (unpackRow gn 1) == rowAt5 r0 r1 r2 r3 r4 (pmAt3 pm 1) &&
  actCode w (unpackRow gn 2) == rowAt5 r0 r1 r2 r3 r4 (pmAt3 pm 2) &&
  actCode w (unpackRow gn 3) == rowAt5 r0 r1 r2 r3 r4 (pmAt3 pm 3) &&
  actCode w (unpackRow gn 4) == rowAt5 r0 r1 r2 r3 r4 (pmAt3 pm 4)

def countCell5 (r0 r1 r2 r3 r4 a b d : Nat) : Nat :=
  (if cellInRow r0 a b d then 1 else 0) +
  (if cellInRow r1 a b d then 1 else 0) +
  (if cellInRow r2 a b d then 1 else 0) +
  (if cellInRow r3 a b d then 1 else 0) +
  (if cellInRow r4 a b d then 1 else 0)

def has5InRow (r0 r1 r2 r3 r4 c : Nat) : Bool :=
  let f (i : Nat) := countCell5 r0 r1 r2 r3 r4 i (rowY c i) (rowZ c i) == 5
  f 0 || f 1 || f 2 || f 3 || f 4 || f 5

def dup4Cells (r0 r1 r2 r3 r4 c : Nat) : List (Nat × Nat × Nat) :=
  (List.range 6).flatMap fun i =>
    let y := rowY c i; let z := rowZ c i
    if countCell5 r0 r1 r2 r3 r4 i y z == 4 then [(i, y, z)] else []

def notSlimWitness (r0 r1 r2 r3 r4 : Nat) : Bool :=
  has5InRow r0 r1 r2 r3 r4 r0 ||
  ((dup4Cells r0 r1 r2 r3 r4 r0 ++ dup4Cells r0 r1 r2 r3 r4 r1).eraseDups.length ≥ 2)

/-! ## Compact roster generation matching Crossings.smart -/

def compatCellN (a1 b1 d1 a2 b2 d2 : Nat) : Bool :=
  (a1 == a2 && b1 == b2 && d1 == d2) ||
  (!(a1 == a2 && b1 == b2) && !(a1 == a2 && d1 == d2) && !(b1 == b2 && d1 == d2))

def allowedN (k a b d c : Nat) : Bool :=
  (!cellInRow c a b d || decide (0 < k)) &&
  compatCellN a b d 0 (rowY c 0) (rowZ c 0) &&
  compatCellN a b d 1 (rowY c 1) (rowZ c 1) &&
  compatCellN a b d 2 (rowY c 2) (rowZ c 2) &&
  compatCellN a b d 3 (rowY c 3) (rowZ c 3) &&
  compatCellN a b d 4 (rowY c 4) (rowZ c 4) &&
  compatCellN a b d 5 (rowY c 5) (rowZ c 5)

def nextN (k a b d c : Nat) : Nat := if cellInRow c a b d then k - 1 else k

def smartCode (p : Nat) : List Nat → List Nat → List Nat → Nat → Nat → List Nat
  | [], _, _, _, _ => [0]
  | x :: xs, ys, zs, a, b => ys.flatMap fun y => zs.flatMap fun z =>
      if legalN x y z && allowedN a x y z diagCode && allowedN b x y z p then
        (smartCode p xs (ys.erase y) (zs.erase z) (nextN a x y z diagCode) (nextN b x y z p)).map
          (fun rest => rest ||| cellBits x y z)
      else []

def rosterCodes (p : Nat) : List Nat :=
  let k := ovCode diagCode p
  smartCode p [0,1,2,3,4,5] [0,1,2,3,4,5] [0,1,2,3,4,5] k k

/-! ## Fast sorted list operations -/

def insertNat (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys =>
      if x < y then x :: y :: ys
      else if x == y then y :: ys
      else y :: insertNat x ys

def sortUnique (xs : List Nat) : List Nat := xs.foldr insertNat []

def interSortedStep (x : Nat) (rec : List Nat → List Nat) : List Nat → List Nat
  | [] => []
  | y :: ys =>
      if x < y then rec (y :: ys)
      else if y < x then interSortedStep x rec ys
      else x :: rec ys

def interSorted (xs ys : List Nat) : List Nat :=
  xs.foldr interSortedStep (fun _ => []) ys

theorem interSorted_nil_left (ys : List Nat) : interSorted [] ys = [] := rfl
theorem interSorted_nil_right (xs : List Nat) : interSorted xs [] = [] := by cases xs <;> rfl
theorem interSorted_cons_cons (x : Nat) (xs : List Nat) (y : Nat) (ys : List Nat) :
    interSorted (x :: xs) (y :: ys) =
      if x < y then interSorted xs (y :: ys)
      else if y < x then interSorted (x :: xs) ys
      else x :: interSorted xs ys := rfl

def memSorted (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys =>
      if x < y then false
      else if x == y then true
      else memSorted x ys

/-! ## Core pure-Init structural lemmas -/

theorem containsBadCode_mono {rs rs' : List Nat} {n w : Nat}
    (hsub : ∀ r, r ∈ rs → r ∈ rs')
    (h : containsBadCode rs n w = true) : containsBadCode rs' n w = true := by
  have cellMono : ∀ a b d, cellInRows rs a b d = true → cellInRows rs' a b d = true := by
    intro a b d h1
    simp only [cellInRows, List.any_eq_true] at h1 ⊢
    rcases h1 with ⟨r, hr, hc⟩
    exact ⟨r, hsub r hr, hc⟩
  have entryMono : ∀ u i, badEntryOk rs w n u i = true → badEntryOk rs' w n u i = true := by
    intro u i h1
    simp only [badEntryOk] at h1 ⊢
    exact cellMono _ _ _ h1
  have blockMono : ∀ u, badBlockOk rs w n u = true → badBlockOk rs' w n u = true := by
    intro u h1
    simp only [badBlockOk, Bool.and_eq_true] at h1 ⊢
    refine ⟨⟨⟨⟨⟨entryMono u 0 h1.1.1.1.1.1, entryMono u 1 h1.1.1.1.1.2⟩,
      entryMono u 2 h1.1.1.1.2⟩, entryMono u 3 h1.1.1.2⟩,
      entryMono u 4 h1.1.2⟩, entryMono u 5 h1.2⟩
  simp only [containsBadCode, Bool.and_eq_true] at h ⊢
  exact ⟨⟨⟨⟨⟨h.1.1.1.1.1, blockMono 0 h.1.1.1.1.2⟩, blockMono 1 h.1.1.1.2⟩,
    blockMono 2 h.1.1.2⟩, blockMono 3 h.1.2⟩, blockMono 4 h.2⟩

theorem isPerm6_lt {f : Nat → Nat} (hp : isPerm6 f = true) :
    ∀ i, i < 6 → f i < 6 := by
  simp only [isPerm6, allLt6, Bool.and_eq_true, decide_eq_true_eq] at hp
  intro i hi
  match i, hi with
  | 0, _ => exact hp.1.1.1.1.1.1
  | 1, _ => exact hp.1.1.1.1.1.2
  | 2, _ => exact hp.1.1.1.1.2
  | 3, _ => exact hp.1.1.1.2
  | 4, _ => exact hp.1.1.2
  | 5, _ => exact hp.1.2

theorem isPerm6_inj {f : Nat → Nat} (hp : isPerm6 f = true) :
    ∀ i j, i < 6 → j < 6 → f i = f j → i = j := by
  simp only [isPerm6, allNe6, Bool.and_eq_true, bne_iff_ne] at hp
  rcases hp.2 with
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h01, h02⟩, h03⟩, h04⟩, h05⟩, h12⟩, h13⟩, h14⟩, h15⟩, h23⟩, h24⟩, h25⟩, h34⟩, h35⟩, h45⟩
  intro i j hi hj heq
  match i, hi, j, hj with
  | 0, _, 0, _ | 1, _, 1, _ | 2, _, 2, _ | 3, _, 3, _ | 4, _, 4, _ | 5, _, 5, _ => rfl
  | 0, _, 1, _ => exact absurd heq h01
  | 0, _, 2, _ => exact absurd heq h02
  | 0, _, 3, _ => exact absurd heq h03
  | 0, _, 4, _ => exact absurd heq h04
  | 0, _, 5, _ => exact absurd heq h05
  | 1, _, 0, _ => exact absurd heq.symm h01
  | 1, _, 2, _ => exact absurd heq h12
  | 1, _, 3, _ => exact absurd heq h13
  | 1, _, 4, _ => exact absurd heq h14
  | 1, _, 5, _ => exact absurd heq h15
  | 2, _, 0, _ => exact absurd heq.symm h02
  | 2, _, 1, _ => exact absurd heq.symm h12
  | 2, _, 3, _ => exact absurd heq h23
  | 2, _, 4, _ => exact absurd heq h24
  | 2, _, 5, _ => exact absurd heq h25
  | 3, _, 0, _ => exact absurd heq.symm h03
  | 3, _, 1, _ => exact absurd heq.symm h13
  | 3, _, 2, _ => exact absurd heq.symm h23
  | 3, _, 4, _ => exact absurd heq h34
  | 3, _, 5, _ => exact absurd heq h35
  | 4, _, 0, _ => exact absurd heq.symm h04
  | 4, _, 1, _ => exact absurd heq.symm h14
  | 4, _, 2, _ => exact absurd heq.symm h24
  | 4, _, 3, _ => exact absurd heq.symm h34
  | 4, _, 5, _ => exact absurd heq h45
  | 5, _, 0, _ => exact absurd heq.symm h05
  | 5, _, 1, _ => exact absurd heq.symm h15
  | 5, _, 2, _ => exact absurd heq.symm h25
  | 5, _, 3, _ => exact absurd heq.symm h35
  | 5, _, 4, _ => exact absurd heq.symm h45

theorem validSym_idSym : validSym idSym = true := by decide

end RepeatLattice
-- === END RepeatLatticeBase.lean ===

-- === SECTION 2: W30Repeat Core (Transfer, Two, Basis, Sound, Minor, Symmetry) ===
-- === BEGIN W30RepeatFast.lean ===
section
namespace RepeatFast

abbrev Item := Nat × Nat
abbrev Row := Nat × List Item
abbrev Board := List Row

/-- A slot is encoded by a single bit, paired with the mask for itself and all
other slots agreeing with it on an axis. Rows are ordered cover requests.
A zero row mask allows skipping the request. -/
def add (forbid : Nat) (xs : List Item) (f : Nat → List Nat) (x : Nat) : List Nat :=
  xs.flatMap fun t => if x &&& t.2 == 0 && forbid &&& t.1 == 0 then f (x ||| t.1) else []

def covers (forbid : Nat) : Board → Nat → List Nat
  | [], x => [x]
  | r :: rs, x =>
    if r.1 == 0 then
      covers forbid rs x ++ add forbid r.2 (covers forbid rs) x
    else if r.1 != forbid && r.1 &&& x == 0 then
      add forbid r.2 (covers forbid rs) x
    else covers forbid rs x

def close (x y : Nat) : Bool :=
  let v := x &&& y
  v &&& (v-1) == 0

def chooseTail (f : Nat → List Nat → Bool) : List Nat → Bool
  | [] => false
  | x :: r => f x r || chooseTail f r

def clique : Nat → List Nat → Bool
  | 0, _ => true
  | n+1, ys => decide (n < ys.length) && chooseTail (fun x r => clique n (r.filter (close x))) ys

def extend (need : Nat) : Nat → List Nat → List (List Nat) → Bool
  | blocked, ys, [] => blocked &&& need == need && clique 6 ys
  | blocked, ys, a :: r =>
    a.any fun x => x &&& blocked == 0 &&
      let zs := ys.filter (close x)
      clique 6 zs && extend need (blocked ||| x) zs r

def compatible (rs : Board) (spares : List Item) : Bool :=
  let ys := (covers 0 rs 0).eraseDups
  clique 6 ys &&
    let need := spares.foldr (fun t v => t.1 ||| v) 0
    let options := rs.map (fun r => (covers r.1 (rs ++ (spares.map fun t => (0,[t]))) 0).eraseDups)
    extend need 0 ys options
end RepeatFast
end
-- === END W30RepeatFast.lean ===
-- === BEGIN W30RepeatSound.lean ===
section
namespace RepeatFast
/-- Bitset inclusion. -/
def le (x y : Nat) := ∀ i, x.testBit i → y.testBit i

theorem ll (x : Nat) : le x x := fun _ h => h

theorem lzero (x : Nat) : le 0 x := by simp [le]

theorem lt' {x y z : Nat} (a : le x y) (b : le y z) : le x z :=
  fun i h => b i (a i h)

theorem left (x y : Nat) : le x (x ||| y) := by
  intro i h
  simp [h]

theorem right (x y : Nat) : le y (x ||| y) := by
  intro i h
  simp [h]

theorem both {x y z : Nat} (a : le x z) (b : le y z) : le (x ||| y) z := by
  intro i h
  rw [Nat.testBit_or,Bool.or_eq_true] at h
  exact h.elim (a i) (b i)

theorem landed {x y : Nat} (a : le x y) : y &&& x = x := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  cases e : x.testBit i with
  | false => simp
  | true => simp [a i e]

theorem zero_of_le {x y z : Nat} (a : le x y) (b : y &&& z = 0) : x &&& z = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and,Nat.zero_testBit]
  cases e : x.testBit i with
  | false => simp
  | true =>
    have q := congrArg (fun n : Nat => n.testBit i) b
    simp [a i e] at q
    simp [q]

theorem incompatible {x y z : Nat} (a : x &&& z = 0) (b : y &&& z = 0) :
    (x ||| y) &&& z = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  have u := congrArg (fun n : Nat => n.testBit i) a
  have v := congrArg (fun n : Nat => n.testBit i) b
  cases e : z.testBit i <;> simp [e] at u v ⊢
  simp [u,v]

def good (mask ban : Nat) (t : Item) :=
  le t.1 mask ∧ (∀ y, t.1 &&& y ≠ 0 → le t.1 y) ∧ ban &&& t.1 = 0 ∧
    (∀ x, le x mask → t.1 &&& x = 0 → x &&& t.2 = 0)

/-- An active row must supply an allowed hit whenever it is still uncovered.
The optional list consists of all shared slots for the private marks. -/
def enough (rs : Board) (mask ban : Nat) :=
  ∀ r ∈ rs, r.1 ≠ 0 → r.1 ≠ ban →
    ∃ t ∈ r.2, le t.1 r.1 ∧ good mask ban t

def extra (ps : List Item) (mask ban : Nat) :=
  ∀ t ∈ ps, t.1 &&& mask ≠ 0 → good mask ban t

def optionalRows (ps : List Item) := ps.map fun t => ((0:Nat),[t])

theorem add_mem {xs : List Item} {f : Nat → List Nat} {x z ban : Nat} {t : Item}
    (mem : t ∈ xs) (zero : x &&& t.2 = 0) (ok : ban &&& t.1 = 0)
    (hit : z ∈ f (x ||| t.1)) : z ∈ add ban xs f x := by
  apply List.mem_flatMap.mpr
  exact ⟨t,mem,by simp [zero,ok,hit]⟩

theorem optional (ps : List Item) (mask ban : Nat) (ex : extra ps mask ban)
    (x) (sub : le x mask) :
    ∃ w ∈ covers ban (optionalRows ps) x, le w mask ∧ le x w ∧
      ∀ t ∈ ps, t.1 &&& mask ≠ 0 → le t.1 w := by
  induction ps generalizing x with
  | nil => exact ⟨x,by simp [optionalRows,covers],sub,ll _,by simp⟩
  | cons t ps ih =>
    have follow : extra ps mask ban := fun u mem => ex u (List.mem_cons_of_mem _ mem)
    by_cases h : t.1 &&& mask = 0
    · obtain ⟨w,hw,wm,xw,good⟩ := ih follow x sub
      refine ⟨w,?_,wm,xw,?_⟩
      · change w ∈ covers ban ((0,[t])::optionalRows ps) x
        rw [covers,if_pos (by decide : ((0:Nat) == 0) = true)]
        exact List.mem_append_left _ hw
      intro u m nz
      rcases List.mem_cons.mp m with rfl|e
      · exact (nz h).elim
      exact good u e nz
    obtain ⟨tm,mono,tb,alone⟩ := ex _ List.mem_cons_self h
    by_cases tx : t.1 &&& x = 0
    · obtain ⟨w,hw,wm,xw,good⟩ := ih follow _ (both sub tm)
      refine ⟨w,?_,wm,lt' (left _ _) xw,?_⟩
      · change w ∈ covers ban ((0,[t])::optionalRows ps) x
        rw [covers,if_pos (by decide : ((0:Nat) == 0) = true)]
        exact List.mem_append_right _ (add_mem List.mem_cons_self (alone _ sub tx) tb hw)
      intro u m nz
      rcases List.mem_cons.mp m with rfl|e
      · exact lt' (right _ _) xw
      exact good u e nz
    obtain ⟨w,hw,wm,xw,good⟩ := ih follow x sub
    refine ⟨w,?_,wm,xw,?_⟩
    · change w ∈ covers ban ((0,[t])::optionalRows ps) x
      rw [covers,if_pos (by decide : ((0:Nat) == 0) = true)]
      exact List.mem_append_left _ hw
    intro u m nz
    rcases List.mem_cons.mp m with rfl|e
    · exact lt' (mono x tx) xw
    exact good u e nz

theorem generate (rs : Board) (ps : List Item) (mask ban : Nat)
    (ok : enough rs mask ban) (ex : extra ps mask ban)
    (x) (sub : le x mask) :
    ∃ w ∈ covers ban (rs ++ optionalRows ps) x, le w mask ∧ le x w ∧
      ∀ t ∈ ps, t.1 &&& mask ≠ 0 → le t.1 w := by
  induction rs generalizing x with
  | nil => exact optional ps mask ban ex x sub
  | cons r rs ih =>
    have follow : enough rs mask ban := fun u mem => ok u (List.mem_cons_of_mem _ mem)
    rw [List.cons_append,covers]
    split
    · obtain ⟨w,hw,wm,xw,q⟩ := ih follow x sub
      exact ⟨w,List.mem_append_left _ hw,wm,xw,q⟩
    next hn =>
      split
      next hit =>
        simp only [Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at hit
        obtain ⟨t,tr,inside,tm,_,tb,alone⟩ :=
          ok r List.mem_cons_self (by simpa using hn) hit.1
        obtain ⟨w,hw,wm,xw,q⟩ := ih follow _ (both sub tm)
        exact ⟨w,add_mem tr (alone _ sub (zero_of_le inside hit.2)) tb hw,
          wm,lt' (left _ _) xw,q⟩
      exact ih follow x sub

theorem close_rev {a b : Nat} (h : close a b) : close b a := by
  unfold close at *
  rw [Nat.and_comm b a]
  exact h

def Together (L : List Nat) :=
  L.Nodup ∧ ∀ x ∈ L, ∀ y ∈ L, x ≠ y → close x y

theorem pack (w : List Nat) (h : Together w) (r : List Nat) (sub : w ⊆ r) :
    clique w.length r := by
  suffices ∀ n, ∀ zs z : List Nat, Together z → z ⊆ zs → z.length = n → clique n zs from
    this _ r w h sub rfl
  intro n
  induction n with
  | zero => intro _ _ _ _ _;rfl
  | succ n ih =>
    intro zs z hz incl size
    have len := hz.1.length_le_of_subset incl
    rw [clique,Bool.and_eq_true]
    refine ⟨decide_eq_true (by omega),?_⟩
    clear len
    induction zs with
    | nil =>
      have bad := hz.1.length_le_of_subset incl
      simp [size] at bad
    | cons x xs rec =>
      rw [chooseTail,Bool.or_eq_true]
      by_cases mem : x ∈ z
      · apply Or.inl
        have er : z.erase x ⊆ z := List.erase_subset
        refine ih _ (z.erase x) ⟨hz.1.sublist List.erase_sublist,?_⟩ ?_ ?_
        · exact fun a ha b hb => hz.2 _ (er ha) _ (er hb)
        · intro a ha
          have ne : x ≠ a := fun e => hz.1.not_mem_erase (e.symm ▸ ha)
          exact List.mem_filter.mpr ⟨(List.mem_cons.mp (incl (er ha))).resolve_left
            (fun e => ne e.symm),hz.2 _ mem a (er ha) ne⟩
        rw [List.length_erase_of_mem mem,size,Nat.succ_sub_one]
      exact Or.inr (rec (fun _ hm => (List.mem_cons.mp (incl hm)).resolve_left
        (fun e => mem (e ▸ hm))))

end RepeatFast
end
-- === END W30RepeatSound.lean ===
-- === BEGIN W30RepeatSplit.lean ===
section
namespace RepeatFast
def cut (p : List Nat → List Nat) (z : Board × List Item) : Bool :=
  let rs := z.1
  let spares := z.2
  let ys := (covers 0 rs 0).eraseDups
  clique 6 ys &&
    let need := spares.foldr (fun t v => t.1 ||| v) 0
    let options := rs.map (fun r => (covers r.1 (rs ++ (spares.map fun t => (0,[t]))) 0).eraseDups)
    extend need 0 ys (options.modify 0 p)
theorem sliced (z : Board × List Item) (p : List Nat → List Nat) (k : Nat)
    (l : cut (fun xs => (p xs).take k) z = false)
    (r : cut (fun xs => (p xs).drop k) z = false) :
    cut p z = false := by
  have cut' (a b : Nat) (ys : List Nat) (xs : List (List Nat)) :
      extend a b ys (xs.modify 0 p) =
      (extend a b ys (xs.modify 0 (fun t => (p t).take k)) ||
       extend a b ys (xs.modify 0 (fun t => (p t).drop k))) := by
    cases xs with
    | nil => simp
    | cons x xs =>
      change extend a b ys (p x :: xs) =
        (extend a b ys ((p x).take k :: xs) || extend a b ys ((p x).drop k :: xs))
      rw [extend, extend, extend, ← List.any_append, List.take_append_drop]
  suffices cut p z =
      (cut (fun xs => (p xs).take k) z || cut (fun xs => (p xs).drop k) z) by
    rw [this,l,r];rfl
  unfold cut
  dsimp only
  rw [← Bool.and_or_distrib_left]
  exact congrArg (fun x => _ && x) (cut' _ _ _ _)

theorem decided (z : Board × List Item) (h : cut id z = false) :
    [z].all (fun y => !(compatible y.1 y.2)) = true := by
  suffices cut id z = compatible z.1 z.2 by
    simp [← this,h]
  unfold cut compatible
  dsimp only
  have same (xs : List (List Nat)) : xs.modify 0 id = xs := by cases xs <;> rfl
  rw [same]

end RepeatFast
end
-- === END W30RepeatSplit.lean ===
-- === BEGIN W30RepeatWitness.lean ===
section
namespace RepeatFast

/-- Two marks cannot share two slots. It suffices to check their intersection
has at most one bit. -/
def Near (x y : Nat) := ∀ u v, le u x → le v y → close u v

def demand (rs : Board) (ps : List Item) (r : Row) (m : Nat) :=
  enough rs m r.1 ∧ extra ps m r.1

def options (rs : Board) (ps : List Item) (r : Row) :=
  (covers r.1 (rs ++ optionalRows ps) 0).eraseDups

def YCand (rs : Board) := (covers 0 rs 0).eraseDups

theorem makeY (rs : Board) (mask : Nat) (ok : enough rs mask 0) :
    ∃ w ∈ YCand rs, le w mask := by
  obtain ⟨w,hw,wm,_⟩ := generate rs [] mask 0 ok (by simp [extra]) 0 (lzero mask)
  exact ⟨w,by simpa [YCand,optionalRows] using hw,wm⟩

def Separate (rs : Board) (x y : Nat) :=
  Near x y ∧ ∀ z ∈ YCand rs, le z x → ¬le z y

/-- A pair of residual marks cannot shrink to the same generated support,
since every residual cover needs two different slots. -/
theorem extractY (rs : Board) (L : List Nat) (ok : ∀ x ∈ L, enough rs x 0)
    (pair : L.Pairwise (Separate rs)) :
    ∃ w, w ⊆ YCand rs ∧ w.length = L.length ∧ Together w ∧
      ∀ y ∈ w, ∃ x ∈ L, le y x := by
  induction L with
  | nil => exact ⟨[],by simp,rfl,by simp [Together],by simp⟩
  | cons x xs ih =>
    obtain ⟨hl,rest⟩ := List.pairwise_cons.mp pair
    obtain ⟨w,sub,len,both,prior⟩ := ih (fun _ hx => ok _ (List.mem_cons_of_mem _ hx)) rest
    obtain ⟨y,hy,yx⟩ := makeY _ _ (ok x List.mem_cons_self)
    have notin : y ∉ w := by
      intro e
      obtain ⟨z,hz,yz⟩ := prior _ e
      exact (hl z hz).2 _ hy yx yz
    have link (z) (hz : z ∈ w) : close y z := by
      obtain ⟨u,hu,zu⟩ := prior _ hz
      exact (hl u hu).1 y z yx zu
    refine ⟨y::w,?_,by simp [len],⟨List.nodup_cons.mpr ⟨notin,both.1⟩,?_⟩,?_⟩
    · intro z hz
      exact (List.mem_cons.mp hz).elim (fun e => e.symm ▸ hy) (fun t => sub t)
    · intro a ha b hb ab
      rcases List.mem_cons.mp ha with rfl|h
      · rcases List.mem_cons.mp hb with rfl|h'
        · exact (ab rfl).elim
        exact link _ h'
      rcases List.mem_cons.mp hb with rfl|h'
      · exact close_rev (link _ h)
      exact both.2 a h b h' ab
    intro z hz
    rcases List.mem_cons.mp hz with rfl|h
    · exact ⟨x,List.mem_cons_self,yx⟩
    obtain ⟨u,hu,zu⟩ := prior _ h
    exact ⟨u,List.mem_cons_of_mem x hu,zu⟩

def target (ps : List Item) : Nat := ps.foldr (fun t v => t.1 ||| v) 0

theorem target_inc (ps : List Item) {x : Nat} (h : ∀ p ∈ ps, le p.1 x) :
    le (target ps) x := by
  induction ps with
  | nil => exact lzero x
  | cons t ts ih =>
    exact both (h t List.mem_cons_self) (ih (fun p hp => h p (List.mem_cons_of_mem t hp)))

def dis (x y : Nat) : Prop := x &&& y = 0

inductive Joint (r : Row → Nat → Prop) : Board → List Nat → Prop where
  | nil : Joint r [] []
  | cons {t : Row} {a : Nat} {ts : Board} {as : List Nat} (ok : r t a) (more : Joint r ts as) : Joint r (t::ts) (a::as)

theorem matching (rs : Board) (ps : List Item) (jobs : Board)
    (masks : List Nat) (ys : List Nat) (bus : Nat) (w : List Nat)
    (hw : w ⊆ ys) (pw : Together w) (six : w.length = 6)
    (ok : Joint (demand rs ps) jobs masks)
    (away : ∀ a ∈ masks, ∀ y ∈ w, ∀ v, le v a → close v y)
    (apart : masks.Pairwise dis)
    (off : ∀ a ∈ masks, dis bus a)
    (full : ∀ p ∈ ps, le p.1 bus ∨ ∃ a ∈ masks, p.1 &&& a ≠ 0) :
    extend (target ps) bus ys (jobs.map (options rs ps)) := by
  induction ok generalizing ys bus with
  | nil =>
    have sub := target_inc (x:=bus) ps (fun p hp => (full p hp).resolve_right (by simp))
    have cp := pack _ pw _ hw
    rw [six] at cp
    simp [extend,landed sub,cp]
  | @cons t a rows rest ha _ ih =>
    obtain ⟨x,xm,xa,_,reach⟩ := generate rs ps a t.1 ha.1 ha.2 0 (lzero a)
    have xb := zero_of_le xa (show a &&& bus = 0 by
      rw [Nat.and_comm];exact off a List.mem_cons_self)
    have inW : w ⊆ ys.filter (close x) := by
      intro y hy
      exact List.mem_filter.mpr ⟨hw hy,away _ List.mem_cons_self y hy x xa⟩
    have cp := pack _ pw _ inW
    rw [six] at cp
    have iso := List.pairwise_cons.mp apart
    rw [List.map_cons,extend,List.any_eq_true]
    refine ⟨x,by simpa [options] using xm,?_⟩
    simp only [xb,beq_self_eq_true,Bool.true_and,cp]
    refine ih _ _ inW (fun u hu => away u (List.mem_cons_of_mem _ hu)) iso.2 ?_ ?_
    · intro b hb
      exact incompatible (off _ (List.mem_cons_of_mem a hb)) (zero_of_le xa (iso.1 b hb))
    intro p hp
    rcases full p hp with h|⟨v,hv,seen⟩
    · exact Or.inl (lt' h (left _ _))
    rcases List.mem_cons.mp hv with rfl|m
    · exact Or.inl (lt' (reach p hp seen) (right _ _))
    exact Or.inr ⟨v,m,seen⟩

structure Model (rs : Board) (ps : List Item) (A Y : List Nat) : Prop where
  size : Y.length = 6
  req : ∀ y ∈ Y, enough rs y 0
  separate : Y.Pairwise (Separate rs)
  privateHit : Joint (demand rs ps) rs A
  cross : ∀ a ∈ A, ∀ y ∈ Y, Near a y
  simple : A.Pairwise dis
  shared : ∀ p ∈ ps, ∃ a ∈ A, p.1 &&& a ≠ 0

theorem sound {rs : Board} {ps : List Item} {A Y : List Nat} (h : Model rs ps A Y) :
    compatible rs ps := by
  obtain ⟨w,hw,len,pw,cover⟩ := extractY rs Y h.req h.separate
  have six := len.trans h.size
  have cp := pack _ pw _ hw
  rw [six] at cp
  unfold compatible
  rw [Bool.and_eq_true]
  refine ⟨cp,?_⟩
  refine matching rs ps rs A _ 0 w hw pw six h.privateHit ?_ h.simple
    (fun _ _ => by simp [dis]) (fun p hp => Or.inr (h.shared p hp))
  intro a ha y hy v va
  obtain ⟨z,hz,yz⟩ := cover _ hy
  exact h.cross a ha z hz v y va yz

end RepeatFast
end
-- === END W30RepeatWitness.lean ===
-- === BEGIN W30RepeatSemantic.lean ===
section
namespace RepeatFast

theorem same {a b : Nat} (m : a &&& b ≠ 0) :
    ∃ i, a.testBit i ∧ b.testBit i := by
  obtain ⟨i,e⟩ := Nat.exists_testBit_of_ne_zero m
  exact ⟨i,by simpa using e⟩

theorem no {a b : Nat} (h : ∀ i, a.testBit i → b.testBit i → False) : a &&& b = 0 := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨i,x,y⟩ := same bad
  exact h i x y

theorem twoLe {i y : Nat} (hy : y.testBit i) : le (2^i) y := by
  intro q h
  have e : i = q := by simpa [Nat.testBit_two_pow] using h
  exact e ▸ hy

theorem share {a b i : Nat} (ha : a.testBit i) (hb : b.testBit i) : a &&& b ≠ 0 := by
  intro e
  have p : (a &&& b).testBit i := by simp [ha,hb]
  simp [e] at p

theorem touching {a b : Nat}
    (isolated : ∀ i j, a.testBit i → b.testBit i → a.testBit j → b.testBit j → i = j) :
    Near a b := by
  intro u v ua vb
  by_cases zero : u &&& v = 0
  · simp [close,zero]
  obtain ⟨i,ui,vi⟩ := same zero
  have eq : u &&& v = 2^i := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and,Nat.testBit_two_pow]
    by_cases h : i = j
    · subst j;simp [ui,vi]
    have none : u.testBit j → v.testBit j → False :=
      fun uj vj => h (isolated _ _ (ua i ui) (vb i vi) (ua j uj) (vb j vj))
    cases p : u.testBit j with
    | false => simp [h]
    | true =>
      have nv : v.testBit j = false := by
        cases q : v.testBit j
        · rfl
        exact (none p q).elim
      simp [nv,h]
  unfold close
  rw [eq]
  apply beq_iff_eq.mpr
  apply no
  intro j a b
  have e : i = j := by simpa [Nat.testBit_two_pow] using a
  subst j
  simp at b

def well (r : Row) := r.1 ≠ 0 ∧ ∀ t ∈ r.2, t.1 ≠ 0 ∧ le t.1 r.1

theorem from_add {ban x w : Nat} {rows : Board} {r : Row}
    (ok : well r) (h : w ∈ add ban r.2 (covers ban rows) x) :
    ∃ t ∈ r.2, w ∈ covers ban rows (x ||| t.1) ∧ r.1 &&& (x ||| t.1) ≠ 0 := by
  obtain ⟨t,ht,hit⟩ := List.mem_flatMap.mp h
  have z : w ∈ covers ban rows (x ||| t.1) := by
    split at hit
    · exact hit
    simp at hit
  obtain ⟨nz,sub⟩ := ok.2 _ ht
  obtain ⟨i,hi⟩ := Nat.exists_testBit_of_ne_zero nz
  exact ⟨t,ht,z,share (sub _ hi) (by simp [hi])⟩

theorem covered (rs : Board) (x z : Nat) (ok : ∀ r ∈ rs, well r)
    (w : z ∈ covers 0 rs x) :
    le x z ∧ ∀ r ∈ rs, r.1 &&& z ≠ 0 := by
  induction rs generalizing x with
  | nil =>
    have eq : z = x := by simpa [covers] using w
    exact ⟨eq.symm ▸ ll _,by simp⟩
  | cons r rs ih =>
    have kr := ok _ List.mem_cons_self
    have go := fun x => ih x (fun u h => ok u (List.mem_cons_of_mem _ h))
    have next (x' : Nat) (ww : z ∈ covers 0 rs x') (xx : le x x') (m : r.1 &&& x' ≠ 0) :
        le x z ∧ ∀ t ∈ r::rs, t.1 &&& z ≠ 0 := by
      obtain ⟨xz,tail⟩ := go _ ww
      refine ⟨lt' xx xz,?_⟩
      intro t ht
      rcases List.mem_cons.mp ht with rfl|h
      · obtain ⟨i,ri,xi⟩ := same m
        exact share ri (xz i xi)
      exact tail t h
    rw [covers,if_neg (by simpa using kr.1 : ¬(r.1 == 0) = true)] at w
    split at w
    · obtain ⟨t,_,hit,c⟩ := from_add kr w
      exact next _ hit (left _ _) c
    next h =>
      exact next _ w (ll x) (fun e => h (by simp [e,kr.1]))

theorem separate_of_common {rs : Board} {a b : Nat} (live : rs ≠ [])
    (valid : ∀ r ∈ rs, well r) (hole : ∀ i, ∃ r ∈ rs, r.1.testBit i = false)
    (isolated : ∀ i j, a.testBit i → b.testBit i → a.testBit j → b.testBit j → i = j) :
    Separate rs a b := by
  refine ⟨touching isolated,?_⟩
  intro z hz za zb
  have mem : z ∈ covers 0 rs 0 := by simpa [YCand] using hz
  have cov := (covered rs 0 z valid mem).2
  obtain ⟨r,hr⟩ := List.exists_mem_of_ne_nil rs live
  obtain ⟨i,_,zi⟩ := same (cov _ hr)
  obtain ⟨t,ht,off⟩ := hole i
  obtain ⟨j,tj,zj⟩ := same (cov _ ht)
  have eq := isolated i j (za i zi) (zb i zi) (za j zj) (zb j zj)
  rw [← eq,off] at tj
  contradiction

noncomputable def mark (keys : List Nat) (F : Nat → Prop) : Nat := by
  classical
  exact keys.foldr (fun i z => if F i then z ||| 2^i else z) 0

theorem readMark {keys : List Nat} {F : Nat → Prop} {i} :
    (mark keys F).testBit i ↔ i ∈ keys ∧ F i := by
  classical
  unfold mark
  induction keys with
  | nil => simp
  | cons j ks ih =>
    rw [List.foldr_cons,List.mem_cons]
    by_cases fj : F j
    · rw [if_pos fj,Nat.testBit_or,Bool.or_eq_true,ih,Nat.testBit_two_pow]
      by_cases ij : i = j
      · subst j;simp [fj]
      simp [ij,Ne.symm ij]
    rw [if_neg fj,ih]
    by_cases ij : i = j
    · subst j;simp [fj]
    simp [ij]

theorem singleGood {ban : Nat} {t : Item} {keys : List Nat} {F : Nat → Prop} {i}
    (sym : t.1 = 2^i) (active : i ∈ keys) (hit : F i)
    (off : ban.testBit i = false)
    (one : ∀ j ∈ keys, F j → t.2.testBit j → i = j) :
    good (mark keys F) ban t := by
  unfold good
  rw [sym]
  refine ⟨twoLe (readMark.mpr ⟨active,hit⟩),?_,?_,?_⟩
  · intro y e
    obtain ⟨j,hj,yj⟩ := same e
    have eq : i = j := by simpa [Nat.testBit_two_pow] using hj
    subst j
    exact twoLe yj
  · apply no
    intro j bj hj
    have eq : i = j := by simpa [Nat.testBit_two_pow] using hj
    subst j
    simp [off] at bj
  intro x sub missing
  apply no
  intro j xj tj
  obtain ⟨jm,hj⟩ := readMark.mp (sub _ xj)
  have eq := one j jm hj tj
  subst j
  exact share (Nat.testBit_two_pow_self) xj missing

end RepeatFast
end
-- === END W30RepeatSemantic.lean ===
-- === BEGIN W30RepeatIncidence.lean ===
section
namespace RepeatFast

def access (keys : List Nat) (rs : Board) (F : Nat → Prop) (ban : Nat) : Prop :=
  ∀ r ∈ rs, r.1 ≠ ban → ∃ t ∈ r.2, ∃ i ∈ keys,
    t.1 = 2^i ∧ F i ∧ ban.testBit i = false ∧
    ∀ j ∈ keys, F j → t.2.testBit j → i = j

def rare (keys : List Nat) (F G : Nat → Prop) : Prop :=
  ∀ i ∈ keys, ∀ j ∈ keys, F i → G i → F j → G j → i = j

/-- The row r requests a slot, listed in r.2. The private mark of this row
is excluded from every such slot. A residual mark must meet every row.
The second part of each token records which slots clash on an axis. -/
structure Incidence (rs : Board) (ps : List Item) (keys : List Nat)
    (A : Row → Nat → Prop) (Y : Nat → Nat → Prop) : Prop where
  live : rs ≠ []
  valid : ∀ r ∈ rs, well r
  hole : ∀ i, ∃ r ∈ rs, r.1.testBit i = false
  row : ∀ r ∈ rs, access keys rs (A r) r.1
  other : ∀ n < 6, access keys rs (Y n) 0
  once : rs.Pairwise (fun r s => ∀ i ∈ keys, A r i → A s i → False)
  one : ∀ n m, n ≠ m → rare keys (Y n) (Y m)
  different : ∀ r ∈ rs, ∀ n < 6, rare keys (A r) (Y n)
  shared : ∀ p ∈ ps, ∃ i ∈ keys, p.1 = 2^i ∧ (∃ r ∈ rs, A r i) ∧
    ∀ r ∈ rs, A r i → r.1.testBit i = false ∧
      ∀ j ∈ keys, A r j → p.2.testBit j → i = j

variable {rs : Board} {ps : List Item} {keys : List Nat}
variable {A : Row → Nat → Prop} {Y : Nat → Nat → Prop}

theorem access.sufficient {F : Nat → Prop} {ban : Nat}
    (h : access keys rs F ban) (valid : ∀ r ∈ rs, well r) :
    enough rs (mark keys F) ban := by
  intro r hr _ ne
  obtain ⟨t,ht,i,ik,ti,hit,off,one⟩ := h _ hr ne
  exact ⟨t,ht,((valid _ hr).2 _ ht).2,singleGood ti ik hit off one⟩

theorem rare.atMostOne {F G : Nat → Prop} (h : rare keys F G) :
    ∀ i j, (mark keys F).testBit i → (mark keys G).testBit i →
      (mark keys F).testBit j → (mark keys G).testBit j → i = j := by
  intro i j fi gi fj gj
  obtain ⟨ik,fi⟩ := readMark.mp fi
  obtain ⟨jk,fj⟩ := readMark.mp fj
  exact h i ik j jk fi (readMark.mp gi).2 fj (readMark.mp gj).2

theorem incidence_model (s : Incidence rs ps keys A Y) :
    Model rs ps (rs.map (fun r => mark keys (A r)))
      ((List.range 6).map fun i => mark keys (Y i)) := by
  refine ⟨by simp,?_,?_,?_,?_,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    exact (s.other _ (List.mem_range.mp hi)).sufficient s.valid
  · rw [List.pairwise_map]
    have nd : (List.range 6).Pairwise (· ≠ ·) := List.nodup_range
    exact nd.imp (fun {i j} ne => separate_of_common s.live s.valid s.hole
      (s.one i j ne).atMostOne)
  · suffices ∀ rows : Board, rows ⊆ rs → Joint (demand rs ps) rows
        (rows.map fun r => mark keys (A r)) from this rs (fun _ h => h)
    intro rows
    induction rows with
    | nil => intro _; exact Joint.nil
    | cons r rows ih =>
      intro sub
      have hr : r ∈ rs := sub List.mem_cons_self
      apply Joint.cons
      · refine ⟨(s.row r hr).sufficient s.valid,?_⟩
        intro t ht nz
        obtain ⟨i,ik,ti,_,uniq⟩ := s.shared t ht
        obtain ⟨j,jt,jm⟩ := same nz
        rw [ti,Nat.testBit_two_pow] at jt
        have e : i = j := of_decide_eq_true jt
        subst j
        have seen := (readMark.mp jm).2
        exact singleGood ti ik seen (uniq r hr seen).1 (uniq r hr seen).2
      exact ih fun _ h => sub (List.mem_cons_of_mem _ h)
  · intro x hx y hy
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hy
    exact touching (s.different _ hr _ (List.mem_range.mp hi)).atMostOne
  · rw [List.pairwise_map]
    apply s.once.imp
    intro r t away
    apply no
    intro i ri ti
    exact away i (readMark.mp ri).1 (readMark.mp ri).2 (readMark.mp ti).2
  intro p hp
  obtain ⟨i,ik,pi,⟨r,hr,hit⟩,_⟩ := s.shared p hp
  refine ⟨mark keys (A r),List.mem_map.mpr ⟨r,hr,rfl⟩,?_⟩
  rw [pi]
  exact share Nat.testBit_two_pow_self (readMark.mpr ⟨ik,hit⟩)

def Rejected (x : Board × List Item) :=
  ∀ keys A Y, Incidence x.1 x.2 keys A Y → False

theorem reject {xs : List (Board × List Item)}
    (h : xs.all (fun z => !(compatible z.1 z.2)) = true) :
    ∀ t ∈ xs, Rejected t := by
  intro t ht keys A Y s
  have pass := sound (incidence_model s)
  have fail := List.all_eq_true.mp h t ht
  simp [pass] at fail

end RepeatFast
end
-- === END W30RepeatIncidence.lean ===
-- === BEGIN W30RepeatFrame.lean ===
section
namespace RepeatFast
namespace Chart

abbrev U := Fin 5
abbrev I := Fin 6
abbrev C := I × I × I
abbrev M := U ⊕ I
abbrev Grid := U → I → C

def shareAxis (c d : C) : Prop :=
  c.1 = d.1 ∨ c.2.1 = d.2.1 ∨ c.2.2 = d.2.2
def uses (B : Grid) (k : U) (d : C) : Prop := ∃ v, B k v = d
def twice (B : Grid) (d : C) : Prop := ∃ i k, i ≠ k ∧ uses B i d ∧ uses B k d

/-- This part of the geometric hypothesis is independent of the additive labels. -/
structure Facts (B : Grid) (H : M → C → Prop) : Prop where
  cover : ∀ i w, w ≠ .inl i → ∃ j, H w (B i j)
  miss : ∀ i j, ¬ H (.inl i) (B i j)
  shared : ∀ i j k l, i ≠ k → B i j = B k l → ∃ a, H (.inl a) (B i j)
  simple : ∀ i j d, H (.inl i) d → H (.inl j) d → i = j
  clash : ∀ w d e, H w d → H w e → shareAxis d e → d = e
  pair : ∀ w z d e, w ≠ z → H w d → H w e → H z d → H z e → d = e

def describes (keys : List Nat) (cell : Nat → C) (t : Item) (i : Nat) :=
  i ∈ keys ∧ t.1 = 2^i ∧ ∀ j ∈ keys, t.2.testBit j → shareAxis (cell i) (cell j)

/-- A certificate of embedding into a tabulated board. Decoding maps integers
to the original coordinates, so any permutations of users, axes or indices can
be absorbed by the embedding. No recourse to mark assignments is needed. -/
structure Encoding (B : Grid) (rs : Board) (ps : List Item) where
  keys : List Nat
  cell : Nat → C
  who : Row → U
  onto : ∀ i, ∃ r ∈ rs, who r = i
  unique : rs.Pairwise (fun r s => who r ≠ who s)
  consistent : ∀ r ∈ rs, ∀ s ∈ rs, who r = who s → r.1 = s.1
  wellformed : ∀ r ∈ rs, well r
  one : ∀ i ∈ keys, ∀ j ∈ keys, cell i = cell j → i = j
  domain : ∀ r ∈ rs, ∀ i, r.1.testBit i → i ∈ keys ∧ uses B (who r) (cell i)
  menu : ∀ r ∈ rs, ∀ j, ∃ t ∈ r.2, ∃ i, describes keys cell t i ∧ cell i = B (who r) j
  extra : ∀ p ∈ ps, ∃ i, describes keys cell p i ∧ twice B (cell i)

variable {B : Grid} {H : M → C → Prop} {rs : Board} {ps : List Item}

theorem Facts.sharedHit (s : Facts B H) {d : C} (two : twice B d) :
    ∃ a, H (.inl a) d := by
  obtain ⟨i,k,ne,⟨j,rfl⟩,⟨l,hl⟩⟩ := two
  exact s.shared i j k l ne hl.symm

theorem Facts.absent (s : Facts B H) (d : C) : ∃ a, ¬uses B a d := by
  apply Classical.byContradiction
  intro bad
  have all (a) : uses B a d := Classical.byContradiction (fun h => bad ⟨a,h⟩)
  obtain ⟨a,ha⟩ := s.sharedHit (d:=d) ⟨0,1,by decide,all _,all _⟩
  obtain ⟨j,rfl⟩ := all a
  exact s.miss _ _ ha

def residual (n : Nat) : M := .inr ⟨n%6,Nat.mod_lt n (by decide)⟩

theorem make (s : Facts B H) (e : Encoding B rs ps) :
    Incidence rs ps e.keys
      (fun r i => H (.inl (e.who r)) (e.cell i))
      (fun n i => n < 6 ∧ H (residual n) (e.cell i)) := by
  have avoid (r) (hr : r ∈ rs) (i) (hit : H (.inl (e.who r)) (e.cell i)) :
      r.1.testBit i = false := by
    cases p : r.1.testBit i with
    | false => rfl
    | true =>
      obtain ⟨j,hj⟩ := (e.domain r hr i p).2
      rw [← hj] at hit
      exact (s.miss _ _ hit).elim
  have isolated (w) (t i) (h : describes e.keys e.cell t i) (ht : H w (e.cell i))
      (j) (jk : j ∈ e.keys) (hj : H w (e.cell j)) (bit : t.2.testBit j) : i = j :=
    e.one i h.1 j jk (s.clash w _ _ ht hj (h.2.2 j jk bit))
  have meet (w : M) (ban : Nat)
      (off : ∀ r ∈ rs, r.1 ≠ ban → w ≠ .inl (e.who r))
      (skip : ∀ i, H w (e.cell i) → ban.testBit i = false) :
      access e.keys rs (fun i => H w (e.cell i)) ban := by
    intro r hr ne
    obtain ⟨j,hj⟩ := s.cover _ w (off r hr ne)
    obtain ⟨t,ht,i,desc,cell⟩ := e.menu r hr j
    rw [← cell] at hj
    exact ⟨t,ht,i,desc.1,desc.2.1,hj,skip i hj,isolated w t i desc hj⟩
  have bound (w z : M) (ne : w ≠ z) :
      rare e.keys (fun i => H w (e.cell i)) (fun i => H z (e.cell i)) := by
    intro i hi j hj a b c d
    exact e.one i hi j hj (s.pair w z _ _ ne a c b d)
  refine ⟨?_,e.wellformed,?_,?_,?_,?_,?_,?_,?_⟩
  · obtain ⟨r,hr,_⟩ := e.onto 0
    intro eq
    simp [eq] at hr
  · intro i
    obtain ⟨u,miss⟩ := s.absent (e.cell i)
    obtain ⟨r,hr,hu⟩ := e.onto u
    refine ⟨r,hr,?_⟩
    cases bit : r.1.testBit i with
    | false => rfl
    | true => exact (miss (hu ▸ (e.domain r hr i bit).2)).elim
  · intro a ha
    refine meet _ _ ?_ (avoid a ha)
    intro r hr ne eq
    exact ne (e.consistent r hr a ha (Sum.inl.inj eq).symm)
  · intro n hn
    have sub := meet (residual n) 0 (fun _ _ _ e => by cases e) (fun _ _ => Nat.zero_testBit _)
    simpa [hn] using sub
  · apply e.unique.imp
    intro r t ne i _ x y
    exact ne (s.simple _ _ _ x y)
  · intro n m ne i ik j jk a b c d

    have hn := a.1
    have hm₀ := b.1
    refine bound _ _ ?_ i ik j jk a.2 b.2 c.2 d.2
    intro h
    have hm := congrArg Fin.val (Sum.inr.inj h)
    change n%6 = m%6 at hm
    omega
  · intro r _ n hn
    have zz := bound (.inl (e.who r)) (residual n) (fun h => by cases h)
    simpa [hn] using zz
  intro p hp
  obtain ⟨i,desc,two⟩ := e.extra p hp
  obtain ⟨a,ha⟩ := s.sharedHit two
  obtain ⟨r,hr,eq⟩ := e.onto a
  refine ⟨i,desc.1,desc.2.1,⟨r,hr,?_⟩,?_⟩
  · exact eq.symm ▸ ha
  intro r' h' hit
  exact ⟨avoid _ h' i hit,isolated _ _ _ desc hit⟩

theorem exclude {x : Board × List Item} (h : Rejected x)
    (e : Encoding B x.1 x.2) (s : Facts B H) : False :=
  h _ _ _ (make s e)

end Chart
end RepeatFast
end
-- === END W30RepeatFrame.lean ===
-- === BEGIN W30RepeatRanker.lean ===
section
namespace RepeatFast.Chart

abbrev Key := I ⊕ I ⊕ I
abbrev Expr := Key → Int

def a (i : I) : Key := .inl i
def b (i : I) : Key := .inr (.inl i)
def c (i : I) : Key := .inr (.inr i)

def elimVars := (List.finRange 6).map a ++ (List.finRange 6).map b ++ (List.finRange 6).map c

def unit (x : Key) : Expr := fun y => if y = x then 1 else 0
def diff (x y : Key) : Expr := fun i => unit x i - unit y i
def relation (z : C) : Expr := fun i => unit (a z.1) i + unit (b z.2.1) i + unit (c z.2.2) i

def rows (B : Grid) : List Expr :=
  (List.finRange 5).flatMap fun u => (List.finRange 6).map fun i => relation (B u i)

def kill (i : Key) (p r : Expr) : Expr := fun k => p i * r k - r i * p k

def clearAll : List Key → List Expr → Expr → Expr
  | [], _, r => r
  | i::is, ps, r =>
    match ps.find? (fun p => p i != 0) with
    | none => clearAll is ps r
    | some p => clearAll is (ps.map (kill i p)) (kill i p r)

def nonzero (B : Grid) (x y : Key) :=
  ∃ k, clearAll elimVars (rows B) (diff x y) k ≠ 0

/-- An abstract vanishing predicate separates the exact-integer calculation
from the real arithmetic used to justify the initial constraints. -/
structure Evaluator (B : Grid) (P : Expr → Prop) : Prop where
  null : P (fun _ => 0)
  item : ∀ u i, P (relation (B u i))
  clear : ∀ i p r, p i ≠ 0 → P p → (P (kill i p r) ↔ P r)

variable {B : Grid} {P : Expr → Prop}

theorem transport (ev : Evaluator B P) (ks : List Key) (ps : List Expr) (r : Expr)
    (ok : ∀ p ∈ ps, P p) : P (clearAll ks ps r) ↔ P r := by
  induction ks generalizing ps r with
  | nil => rfl
  | cons i is ih =>
    rw [clearAll]
    cases eq : ps.find? (fun p => p i != 0) with
    | none => exact ih _ _ ok
    | some p =>
      have mem := List.mem_of_find?_eq_some eq
      have nz : p i ≠ 0 := by simpa using List.find?_some eq
      have pass := ev.clear i p r nz (ok p mem)
      refine Iff.trans (ih _ _ ?_) pass
      intro x hx
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
      exact (ev.clear _ _ _ nz (ok p mem)).mpr (ok v hv)

theorem detectable (ev : Evaluator B P) (x y : Key) (ne : ¬P (diff x y)) :
    nonzero B x y := by
  apply Classical.byContradiction
  intro no
  have zero : clearAll elimVars (rows B) (diff x y) = (fun _ => 0) := by
    funext k
    exact Classical.byContradiction (fun h => no ⟨k,h⟩)
  have ok : ∀ r ∈ rows B, P r := by
    intro r hr
    obtain ⟨u,_,hu⟩ := List.mem_flatMap.mp hr
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hu
    exact ev.item u i
  apply ne
  apply (transport ev _ _ _ ok).mp
  rw [zero]
  exact ev.null

def phaseOK {α : Type} [Add α] [Zero α] (B : Grid) (phase : Key → α) :=
  ∀ u i, phase (a (B u i).1) + phase (b (B u i).2.1) + phase (c (B u i).2.2) = 0

def untied {α : Type} (B : Grid) (phase : Key → α) (s : I → Key) :=
  ∀ i j, i ≠ j → phase (s i) = phase (s j) → nonzero B (s i) (s j)

def viable (B : Grid) (α : Type) [Add α] [Zero α] :=
  ∃ phase : Key → α, phaseOK B phase ∧ untied B phase a ∧ untied B phase b ∧ untied B phase c

def axisSep {α : Type} (P : Expr → Prop) (phase : Key → α) (s : I → Key) :=
  ∀ i j, phase (s i) = phase (s j) → P (diff (s i) (s j)) → i = j

theorem reduce_phase {α : Type} [Add α] [Zero α] (ev : Evaluator B P) (phase : Key → α)
    (ok : phaseOK B phase)
    (h₁ : axisSep P phase a) (h₂ : axisSep P phase b) (h₃ : axisSep P phase c) :
    viable B α := by
  have pass (s) (hs : axisSep P phase s) : untied B phase s :=
    fun i j ne eq => detectable ev _ _ (fun kd => ne (hs i j eq kd))
  exact ⟨phase,ok,pass _ h₁,pass _ h₂,pass _ h₃⟩

end RepeatFast.Chart
end
-- === END W30RepeatRanker.lean ===
-- === BEGIN W30RepeatLinear.lean ===
section
namespace RepeatFast.Chart

def null (ps : List Expr) (r : Expr) :=
  ∀ i, clearAll elimVars ps r i = 0

def scale (n : Int) (r : Expr) : Expr := fun i => n * r i
def combine (v w : Expr) : Expr := fun i => v i + w i

theorem along_add (i : Key) (p v w : Expr) :
    kill i p (combine v w) = combine (kill i p v) (kill i p w) := by
  funext j
  simp only [kill,combine,Int.mul_add,Int.add_mul]
  omega

theorem along_scale (i : Key) (p : Expr) (n : Int) (v : Expr) :
    kill i p (scale n v) = scale n (kill i p v) := by
  funext j
  simp only [kill,scale,Int.mul_sub,Int.mul_assoc]
  rw [Int.mul_left_comm (p i) n (v j)]

theorem additive (ks : List Key) (ps : List Expr) (v w : Expr) :
    clearAll ks ps (combine v w) = combine (clearAll ks ps v) (clearAll ks ps w) := by
  induction ks generalizing ps v w with
  | nil => rfl
  | cons i is ih =>
    rw [clearAll,clearAll,clearAll]
    split
    · exact ih _ _ _
    rw [along_add]
    exact ih _ _ _

theorem homogeneous (ks : List Key) (ps : List Expr) (n : Int) (v : Expr) :
    clearAll ks ps (scale n v) = scale n (clearAll ks ps v) := by
  induction ks generalizing ps v with
  | nil => rfl
  | cons i is ih =>
    rw [clearAll,clearAll]
    split
    · exact ih _ _
    rw [along_scale]
    exact ih _ _

theorem vanishes (ks : List Key) (ps : List Expr) (v : Expr) (hv : v ∈ ps)
    (i : Key) (test : i ∈ ks ∨ ∀ r ∈ ps, r i = 0) :
    clearAll ks ps v i = 0 := by
  induction ks generalizing ps v with
  | nil => exact (test.resolve_left (by simp)) _ hv
  | cons j js ih =>
    rw [clearAll]
    cases eq : ps.find? (fun p => p j != 0) with
    | none =>
      refine ih ps v hv ?_
      rcases test with m|h
      · rcases List.mem_cons.mp m with e|e
        · subst i
          right
          intro r hr
          have h := List.find?_eq_none.mp eq r hr
          simpa using h
        exact Or.inl e
      exact Or.inr h
    | some p =>
      apply ih _ _ (List.mem_map.mpr ⟨v,hv,rfl⟩)
      by_cases e : i ∈ js
      · exact Or.inl e
      right
      intro w hw
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hw
      rcases test with h|h
      · have m := (List.mem_cons.mp h).resolve_right e
        subst i
        simp [kill,Int.mul_comm]
      have m := List.mem_of_find?_eq_some eq
      simp [kill,h p m,h r hr]

theorem allKeys (i : Key) : i ∈ elimVars := by
  rcases i with x|x|x <;> simp [elimVars,a,b,c]

theorem null_row (ps : List Expr) (v : Expr) (h : v ∈ ps) : null ps v :=
  fun i => vanishes elimVars ps v h i (Or.inl (allKeys i))

theorem null_add {ps : List Expr} {v w : Expr} (hv : null ps v) (hw : null ps w) :
    null ps (combine v w) := by
  intro i
  rw [additive]
  simp [combine,hv i,hw i]

theorem null_scale {ps : List Expr} {v : Expr} (n : Int) (hv : null ps v) :
    null ps (scale n v) := by
  intro i
  rw [homogeneous]
  simp [scale,hv i]

theorem unscale {ps : List Expr} {v : Expr} {n : Int} (hn : n ≠ 0)
    (h : null ps (scale n v)) : null ps v := by
  intro i
  have e := h i
  rw [homogeneous,scale] at e
  exact (Int.mul_eq_zero.mp e).resolve_left hn

theorem nil_null (ps : List Expr) : null ps (fun _ => 0) := by
  intro i
  have e := congrArg (fun r : Expr => r i) (homogeneous elimVars ps 0 (fun _ => 0))
  have z : scale 0 (fun _ => 0) = (fun _ => 0) := by funext; simp [scale]
  rw [z] at e
  simpa [scale] using e

abbrev Term := Int × C
def sumTerms : List Term → Expr
  | [] => fun _ => 0
  | (n,t)::xs => combine (scale n (relation t)) (sumTerms xs)

theorem contained {B : Grid} {x : C} (hx : ∃ i j, B i j = x) :
    relation x ∈ rows B := by
  obtain ⟨i,j,rfl⟩ := hx
  exact List.mem_flatMap.mpr ⟨i,List.mem_finRange i,List.mem_map.mpr ⟨j,List.mem_finRange j,rfl⟩⟩

theorem certificate {B : Grid} {xs : List Term} {x y : Key} {n : Int}
    (hn : n ≠ 0) (h : ∀ v ∈ xs, ∃ i j, B i j = v.2)
    (eq : sumTerms xs = scale n (diff x y)) : ¬nonzero B x y := by
  have ok : null (rows B) (sumTerms xs) := by
    clear eq
    induction xs with
    | nil => exact nil_null _
    | cons t xs ih =>
      exact null_add (null_scale _ (null_row _ _ (contained (h _ (by simp)))))
        (ih (fun v hv => h v (List.mem_cons_of_mem _ hv)))
  rw [eq] at ok
  rintro ⟨i,hi⟩
  exact hi (unscale hn ok i)

end RepeatFast.Chart
end
-- === END W30RepeatLinear.lean ===
-- === BEGIN W30RepeatRule.lean ===
section
namespace RepeatFast.Chart

def popular (B : Grid) (d : C) := ∃ i, ∀ k, k ≠ i → uses B k d

/-- The only remaining obligation involves ordered finite index sets and
integer reduction of fixed 18-column arrays. There are no projective coordinates. -/
structure Candidate (B : Grid) (α : Type) [Add α] [Zero α] : Prop where
  balanced : viable B α
  axes : ∀ i, (∀ z, ∃ j, (B i j).1 = z) ∧
    (∀ z, ∃ j, (B i j).2.1 = z) ∧ (∀ z, ∃ j, (B i j).2.2 = z)
  different : ∀ i k, i ≠ k → ∃ d, uses B i d ∧ ¬uses B k d
  missing : ∀ d, ∃ a, ¬uses B a d
  single : ∀ d e, popular B d → popular B e → d = e
  start : ∃ i j k l, i ≠ k ∧ B i j = B k l

abbrev Catalogue := List (Board × List Item)

/-- A certificate need only exhibit a permutation of the occupied cells, with
slot masks matching the recovered users and axis intersections. -/
def Exhaustive (L : Catalogue) (α : Type) [Add α] [Zero α] :=
  ∀ B, Candidate B α → ∃ x ∈ L, Nonempty (Encoding B x.1 x.2)

theorem from_tests {L : Catalogue} {α : Type} [Add α] [Zero α]
    (cover : Exhaustive L α) (done : ∀ x ∈ L, Rejected x)
    {B : Grid} (c : Candidate B α) {H : M → C → Prop} (f : Facts B H) : False := by
  obtain ⟨x,hx,⟨e⟩⟩ := cover B c
  exact exclude (done _ hx) e f

abbrev Verified := { xs : Catalogue // xs.all (fun z => !(compatible z.1 z.2)) = true }

def merge (groups : List Verified) : Catalogue := groups.flatMap (fun z => z.val)

theorem batch (groups : List Verified) : ∀ x ∈ merge groups, Rejected x := by
  intro x hx
  obtain ⟨group,_,inGroup⟩ := List.mem_flatMap.mp hx
  exact reject group.property _ inGroup

end RepeatFast.Chart
end
-- === END W30RepeatRule.lean ===
-- === BEGIN W30RepeatProof.lean ===
section
namespace RepeatFast.Chart

structure Bits (A : Type) [Add A] [Zero A] where
  val : A → Bool
  injective : Function.Injective val
  add : ∀ x y, val (x+y) = (val x ^^ val y)
  zero : val 0 = false

local instance : BEq Key := ⟨fun x y => decide (x = y)⟩
local instance : LawfulBEq Key where
  eq_of_beq := by
    intro x y h
    exact of_decide_eq_true h
  rfl := by
    intro x
    exact decide_eq_true rfl

def toggle (x : Key) (xs : List Key) :=
  if xs.contains x then xs.erase x else x :: xs

def simplify : List Key → List Key
  | [] => []
  | x::xs => toggle x (simplify xs)

def parity (f : Key → Bool) : List Key → Bool
  | [] => false
  | x::xs => f x ^^ parity f xs

theorem erase (f : Key → Bool) (x : Key) (xs : List Key) (h : x ∈ xs) :
    parity f xs = (f x ^^ parity f (xs.erase x)) := by
  induction xs with
  | nil => simp at h
  | cons y ys ih =>
    by_cases e : y = x
    · subst y; simp [parity]
    have m := ih ((List.mem_cons.mp h).resolve_left (Ne.symm e))
    rw [List.erase_cons,if_neg (fun eq => e (eq_of_beq eq)),parity,parity,m]
    cases f y <;> cases f x <;> simp

theorem simple (f : Key → Bool) (xs : List Key) : parity f (simplify xs) = parity f xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [simplify,parity,← ih]
    unfold toggle
    split
    · rename_i h
      rw [erase f x _ (List.contains_iff_mem.mp h)]
      simp
    exact parity.eq_2 ..

theorem parity_join (f : Key → Bool) (xs ys : List Key) :
    parity f (xs ++ ys) = (parity f xs ^^ parity f ys) := by
  induction xs with
  | nil => simp [parity]
  | cons x xs ih => simp [parity,ih]

structure Tie where
  axis : Nat
  i : I
  j : I
  multiplier : Int
  terms : List Term

def select : Nat → I → Key
  | 0 => a
  | 1 => b
  | _ => c

def Tie.cols (t : Tie) := [select t.axis t.i,select t.axis t.j]

def Tie.test (t : Tie) (rows : List C) :=
  t.i != t.j && t.multiplier != 0 &&
    (t.terms.all fun x => rows.contains x.2) &&
    (elimVars.all fun k => sumTerms t.terms k ==
      scale t.multiplier (diff (select t.axis t.i) (select t.axis t.j)) k)

def triple (z : C) : List Key := [a z.1,b z.2.1,c z.2.2]

structure Packet where
  ties : List Tie
  equations : List C

def Packet.test (p : Packet) (xs : List C) :=
  (p.ties.length % 2 == 1) &&
    (p.ties.all fun t => t.test xs) &&
    (p.equations.all fun t => xs.contains t) &&
    (simplify (p.ties.flatMap Tie.cols ++ p.equations.flatMap triple)).isEmpty

variable {A : Type} [Add A] [Zero A] {B : Grid} {g : Key → A} {xs : List C}

theorem live (s : Bits A) (u : ∀ n, untied B g (select n))
    (sub : ∀ e ∈ xs, ∃ i j, B i j = e)
    (t : Tie) (ok : t.test xs) : parity (s.val ∘ g) t.cols = true := by
  simp only [Tie.test,Bool.and_eq_true,bne_iff_ne] at ok
  obtain ⟨⟨⟨different,nonzero⟩,good⟩,test⟩ := ok
  have gap : s.val (g (select t.axis t.i)) ≠ s.val (g (select t.axis t.j)) := by
    intro eq
    refine certificate (xs:=t.terms) nonzero ?_ ?_
      (u _ _ _ different (s.injective eq))
    · intro v hv
      exact sub _ (List.contains_iff_mem.mp (List.all_eq_true.mp good _ hv))
    funext i
    exact eq_of_beq (List.all_eq_true.mp test _ (allKeys i))
  simp [Tie.cols,parity]
  exact gap

theorem odd (s : Bits A) (u : ∀ n, untied B g (select n))
    (sub : ∀ e ∈ xs, ∃ i j, B i j = e)
    (ts : List Tie) (ok : ∀ t ∈ ts, t.test xs) :
    parity (s.val ∘ g) (ts.flatMap Tie.cols) = decide (ts.length % 2 = 1) := by
  induction ts with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons,parity_join,live s u sub _ (ok _ (by simp)),
      ih (fun t h => ok _ (List.mem_cons_of_mem _ h)),List.length_cons]
    apply Bool.eq_iff_iff.mpr
    simp
    omega

theorem even (s : Bits A) (h : phaseOK B g)
    (es : List C) (ok : ∀ e ∈ es, ∃ i j, B i j = e) :
    parity (s.val ∘ g) (es.flatMap triple) = false := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨i,j,rfl⟩ := ok e (by simp)
    have law := congrArg s.val (h i j)
    rw [s.add,s.add,s.zero,Bool.xor_assoc] at law
    rw [List.flatMap_cons,parity_join,ih (fun t ht => ok t (List.mem_cons_of_mem _ ht))]
    simpa only [triple,parity,Function.comp_apply,Bool.xor_false] using law

theorem reject_packet (s : Bits A) (sub : ∀ e ∈ xs, ∃ i j, B i j = e)
    (p : Packet) (ok : p.test xs) : ¬ viable B A := by
  rintro ⟨f,h,v,w,z⟩
  have unt (n) : untied B f (select n) := by
    cases n with
    | zero => exact v
    | succ n => cases n with
      | zero => exact w
      | succ n => exact z
  simp only [Packet.test,Bool.and_eq_true,beq_iff_eq,List.isEmpty_iff] at ok
  obtain ⟨⟨⟨o,t⟩,eq⟩,pairs⟩ := ok
  have e := simple (s.val ∘ f) (p.ties.flatMap Tie.cols ++ p.equations.flatMap triple)
  rw [pairs,parity,parity_join,odd s unt sub _ (List.all_eq_true.mp t),
    even s h _ (fun e he => sub _ (List.contains_iff_mem.mp (List.all_eq_true.mp eq _ he))),o] at e
  contradiction

end RepeatFast.Chart
end
-- === END W30RepeatProof.lean ===
-- === BEGIN W30RepeatTemplate.lean ===
section
namespace RepeatFast.Chart

/-- A catalogue entry before masks and positions have been computed. -/
structure Template where
  cells : List C
  deck : U → List C
  extras : List C

/-- Send old coordinates back to an arbitrary grid. The order inside a row
is immaterial. No condition on unused cells or unused marks is needed. -/
structure Placement (B : Grid) (t : Template) where
  cell : C → C
  one : ∀ x y, cell x = cell y → x = y
  clash : ∀ x y, shareAxis x y → shareAxis (cell x) (cell y)
  order : U → U
  inj : ∀ i j, order i = order j → i = j
  onto : ∀ u, ∃ i, order i = u
  domain : ∀ i x, x ∈ t.deck i → x ∈ t.cells ∧ uses B (order i) (cell x)
  menu : ∀ i j, ∃ x ∈ t.deck i, cell x = B (order i) j
  extra : ∀ x ∈ t.extras, x ∈ t.cells ∧ twice B (cell x)

namespace Template

variable (t : Template)
def key (x : C) := t.cells.idxOf x
def read (n : Nat) : C := (t.cells[n]?).getD (0,0,0)
def codes := t.cells.map t.key
def mask (xs : List C) : Nat := xs.foldr (fun x z => 2 ^ t.key x ||| z) 0
def near (x : C) : List C :=
  t.cells.filter (fun y => x.1 == y.1 || x.2.1 == y.2.1 || x.2.2 == y.2.2)
def token (x : C) : Item := (2 ^ t.key x, t.mask (t.near x))
def row (i : U) : Row := (t.mask (t.deck i), (t.deck i).map t.token)
def board : Board := (List.finRange 5).map t.row
def entry : Board × List Item := (t.board,t.extras.map t.token)

theorem bit (n : Nat) (xs : List C) :
    (t.mask xs).testBit n ↔ ∃ x ∈ xs, t.key x = n := by
  induction xs with
  | nil => simp [mask]
  | cons x xs ih =>
    change (2^t.key x ||| t.mask xs).testBit n ↔ _
    simp [Nat.testBit_two_pow,ih]

theorem inverse (x : C) (hx : x ∈ t.cells) : t.read (t.key x) = x := by
  have lt := List.idxOf_lt_length_iff.mpr hx
  unfold key read
  rw [List.getElem?_eq_getElem lt,List.getElem_idxOf lt]
  rfl

theorem recover (n : Nat) (hn : n ∈ t.codes) : t.key (t.read n) = n := by
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hn
  rw [t.inverse x hx]

theorem member (x : C) (hx : x ∈ t.cells) : t.key x ∈ t.codes :=
  List.mem_map.mpr ⟨x,hx,rfl⟩

theorem soundBit (x : C) (n : Nat) (h : (t.token x).2.testBit n) :
    shareAxis x (t.read n) := by
  obtain ⟨y,hy,rfl⟩ := (t.bit n _).mp h
  obtain ⟨hm,eq⟩ := List.mem_filter.mp hy
  rw [t.inverse y hm]
  simpa [shareAxis,or_assoc] using eq

theorem marked (i : U) (x : C) (hx : x ∈ t.deck i) :
    (t.row i).1.testBit (t.key x) :=
  (t.bit _ _).mpr ⟨x,hx,rfl⟩

theorem listed (i : U) : t.row i ∈ t.board :=
  List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩

variable {B : Grid} (p : Placement B t)
include p

theorem coversBit (i : U) (n : Nat) (h : (t.row i).1.testBit n) :
    n ∈ t.codes ∧ uses B (p.order i) (p.cell (t.read n)) := by
  obtain ⟨x,hx,rfl⟩ := (t.bit n _).mp h
  obtain ⟨hc,hu⟩ := p.domain i x hx
  rw [t.inverse x hc]
  exact ⟨t.member x hc,hu⟩

theorem describesToken (x : C) (hx : x ∈ t.cells) :
    describes t.codes (fun n => p.cell (t.read n)) (t.token x) (t.key x) := by
  refine ⟨t.member x hx,rfl,?_⟩
  intro n _ bit
  dsimp only
  rw [t.inverse x hx]
  exact p.clash _ _ (t.soundBit x n bit)

theorem properRow (i : U) : well (t.row i) := by
  refine ⟨?_,?_⟩
  · obtain ⟨x,hx,_⟩ := p.menu i 0
    have bit := t.marked i x hx
    intro z
    rw [z] at bit
    exact Bool.false_ne_true ((Nat.zero_testBit _).symm.trans bit)
  intro y hy
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
  exact ⟨Nat.ne_of_gt (Nat.pow_pos (by decide)),twoLe (t.marked i x hx)⟩

theorem decode (differs : ∀ i j, i ≠ j → ∃ d, uses B i d ∧ ¬uses B j d) :
    Nonempty (Encoding B t.entry.1 t.entry.2) := by
  have inj (i j) (e : t.row i = t.row j) : i = j := by
    apply p.inj
    apply Classical.byContradiction
    intro ne
    obtain ⟨d,⟨a,rfl⟩,no⟩ := differs _ _ ne
    obtain ⟨x,hx,ex⟩ := p.menu i a
    have bit := t.marked i x hx
    rw [e] at bit
    have h := (t.coversBit p j _ bit).2
    rw [t.inverse _ (p.domain _ _ hx).1,ex] at h
    exact no h
  have inv (r : Row) : ∃ u, ∀ i, r = t.row i → u = p.order i := by
    by_cases e : ∃ i, r = t.row i
    · obtain ⟨i,hi⟩ := e
      exact ⟨p.order i,fun j hj => congrArg p.order (inj i j (hi.symm.trans hj))⟩
    exact ⟨0,fun i hi => (e ⟨i,hi⟩).elim⟩
  let who (r : Row) := Classical.choose (inv r)
  have eq (i) : who (t.row i) = p.order i := Classical.choose_spec (inv _) i rfl
  refine ⟨⟨t.codes,fun n => p.cell (t.read n),who,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · intro u
    obtain ⟨i,hi⟩ := p.onto u
    exact ⟨_,t.listed i,(eq i).trans hi⟩
  · apply List.pairwise_map.mpr
    apply (List.nodup_finRange 5).imp
    intro i j h ne
    exact h (p.inj i j ((eq i).symm.trans (ne.trans (eq j))))
  · intro r hr s hs same
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hs
    rw [eq i,eq j] at same
    rw [p.inj i j same]
  · intro r hr
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
    exact t.properRow p i
  · intro i hi j hj e
    exact (t.recover i hi).symm.trans ((congrArg t.key (p.one _ _ e)).trans (t.recover j hj))
  · intro r hr n hn
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
    rw [eq i]
    exact t.coversBit p i n hn
  · intro r hr j
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
    obtain ⟨x,hx,xe⟩ := p.menu i j
    have inC := (p.domain i x hx).1
    refine ⟨_,List.mem_map.mpr ⟨x,hx,rfl⟩,_,t.describesToken p x inC,?_⟩
    rw [eq i,t.inverse x inC]
    exact xe
  intro q hq
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hq
  obtain ⟨inC,twice⟩ := p.extra x hx
  refine ⟨_,t.describesToken p x inC,?_⟩
  rw [t.inverse x inC]
  exact twice

end Template

def Reached (L : Catalogue) (B : Grid) :=
  ∃ t : Template, t.entry ∈ L ∧ Nonempty (Placement B t)

theorem enough {L : Catalogue} {α : Type} [Add α] [Zero α]
    (h : ∀ B, Candidate B α → Reached L B) : Exhaustive L α := by
  intro B c
  obtain ⟨t,ht,⟨p⟩⟩ := h B c
  exact ⟨_,ht,t.decode p c.different⟩

end RepeatFast.Chart
end
-- === END W30RepeatTemplate.lean ===
-- === BEGIN W30RepeatDeny.lean ===
section
namespace RepeatFast.Chart

abbrev Job := List C × Packet
def passed (j : Job) := j.2.test j.1
abbrev Bundle := {js : List Job // js.all passed = true}
def blocked (bs : List Bundle) := bs.flatMap fun b => b.val.map Prod.fst

theorem rejected {bs : List Bundle} {B : Grid} {A : Type} [Add A] [Zero A]
    (bits : Bits A) {ds : List C} (h : ds ∈ blocked bs)
    (sub : ∀ d ∈ ds, ∃ i j, B i j = d) : ¬ viable B A := by
  obtain ⟨b,_,hb⟩ := List.mem_flatMap.mp h
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hb
  exact reject_packet bits sub j.2 (List.all_eq_true.mp b.property _ hj)

end RepeatFast.Chart
end
-- === END W30RepeatDeny.lean ===
-- === BEGIN W30RepeatPack.lean ===
section
namespace RepeatFast.Chart

/-- A diagram is represented by five blocks of six entries. Each entry is a
six-bit octal pair, giving two coordinates, with the first coordinate implicit. -/
def oct (n : Nat) : I := ⟨(n % 8) % 6,Nat.mod_lt _ (by decide)⟩
def unpack (n : Nat) (u : U) (i : I) : C :=
  let x := n >>> (36 * u.val + 6 * i.val)
  (i, oct x, oct (x >>> 3))

def deckOf (B : Grid) (u : U) := (List.finRange 6).map (B u)

def many (B : Grid) (x : C) : Bool :=
  ((List.finRange 5).filter fun i => (deckOf B i).contains x).length > 1

def index (x : C) : Nat := x.1.val * 36 + x.2.1.val * 6 + x.2.2.val

def insert (x : C) : List C → List C
  | [] => [x]
  | y::ys => if index x ≤ index y then x::y::ys else y :: insert x ys

def ordered (xs : List C) := xs.foldr insert []

def table (B : Grid) : Template :=
  let cells := ordered (((List.finRange 5).flatMap (deckOf B)).eraseDups)
  ⟨cells,deckOf B,cells.filter (many B)⟩

def showEntry (n : Nat) := (table (unpack n)).entry
end RepeatFast.Chart
end
-- === END W30RepeatPack.lean ===
-- === BEGIN W30RepeatBind.lean ===
section
namespace RepeatFast.Chart

theorem part (n : Nat) {xs : List Nat} {ys : Catalogue}
    (left : ((xs.take n).map showEntry == ys.take n) = true)
    (right : (xs.drop n).map showEntry = ys.drop n) :
    xs.map showEntry = ys := by
  rw [← List.take_append_drop n xs,List.map_append,eq_of_beq left,right,List.take_append_drop]

end RepeatFast.Chart
end
-- === END W30RepeatBind.lean ===
-- === BEGIN W30RepeatCondense.lean ===
section
namespace RepeatFast.Chart
def unpackCells (n : Nat) := (table (unpack n)).cells
end RepeatFast.Chart
end
-- === END W30RepeatCondense.lean ===
-- === BEGIN W30RepeatSimilar.lean ===
section
namespace RepeatFast.Chart

structure Similar (B D : Grid) where
  cell : C → C
  one : ∀ x y, cell x = cell y → x = y
  clash : ∀ x y, shareAxis x y → shareAxis (cell x) (cell y)
  order : U → U
  inj : ∀ i j, order i = order j → i = j
  onto : ∀ u, ∃ i, order i = u
  forward : ∀ i j, uses B (order i) (cell (D i j))
  backward : ∀ i j, ∃ k, cell (D i k) = B (order i) j

theorem mem_insert (x y : C) (xs : List C) :
    y ∈ insert x xs ↔ y = x ∨ y ∈ xs := by
  induction xs with
  | nil => simp [insert]
  | cons a as ih =>
    rw [insert]
    split
    · simp
    · simp only [List.mem_cons,ih]
      exact or_left_comm

theorem mem_ordered (x : C) (xs : List C) :
    x ∈ ordered xs ↔ x ∈ xs := by
  unfold ordered
  induction xs with
  | nil => rfl
  | cons a as ih => simp [mem_insert,ih]

theorem stored (D : Grid) (i : U) (x : C) (hx : x ∈ deckOf D i) :
    x ∈ (table D).cells := by
  unfold table
  dsimp only
  rw [mem_ordered,List.mem_eraseDups]
  exact List.mem_flatMap.mpr ⟨i,List.mem_finRange i,hx⟩

theorem doubled (D : Grid) (x : C) (h : many D x) :
    ∃ i j, i ≠ j ∧ x ∈ deckOf D i ∧ x ∈ deckOf D j := by
  let f (u : U) := (deckOf D u).contains x
  let xs := (List.finRange 5).filter f
  have length : 1 < xs.length := of_decide_eq_true h
  have unique : xs.Nodup := List.Pairwise.sublist (List.filter_sublist) (List.nodup_finRange 5)
  have hit (u : U) (hu : u ∈ xs) : x ∈ deckOf D u :=
    List.contains_iff_mem.mp (List.mem_filter.mp hu).2
  cases eq : xs with
  | nil => simp [eq] at length
  | cons a as =>
    cases as with
    | nil => simp [eq] at length
    | cons b bs =>
      rw [eq] at unique
      refine ⟨a,b,?_,hit _ (by rw [eq]; simp),hit _ (by rw [eq]; simp)⟩
      intro e
      exact (List.nodup_cons.mp unique).1 (by simp [e])

theorem Similar.place {B D : Grid} (s : Similar B D) :
    Nonempty (Placement B (table D)) := by
  have member (i) (x) (h : x ∈ deckOf D i) : uses B (s.order i) (s.cell x) := by
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
    exact s.forward i j
  refine ⟨⟨s.cell,s.one,s.clash,s.order,s.inj,s.onto,?_,?_,?_⟩⟩
  · intro i x h
    exact ⟨stored D i x h,member i x h⟩
  · intro i j
    obtain ⟨k,e⟩ := s.backward i j
    exact ⟨_,List.mem_map.mpr ⟨k,List.mem_finRange k,rfl⟩,e⟩
  intro x h
  obtain ⟨mem,hx⟩ := List.mem_filter.mp h
  obtain ⟨i,j,ne,hi,hj⟩ := doubled D x hx
  exact ⟨mem,s.order i,s.order j,fun e => ne (s.inj _ _ e),member i x hi,member j x hj⟩

def Covered (codes : List Nat) (α : Type) [Add α] [Zero α] :=
  ∀ B, Candidate B α → ∃ n ∈ codes, Nonempty (Similar B (unpack n))

theorem via {L : Catalogue} {α : Type} [Add α] [Zero α] {codes : List Nat}
    (cover : Covered codes α) (eq : codes.map showEntry = L) : Exhaustive L α := by
  apply enough
  intro B c
  obtain ⟨n,hn,⟨s⟩⟩ := cover _ c
  refine ⟨table (unpack n),?_,s.place⟩
  rw [← eq]
  exact List.mem_map.mpr ⟨n,hn,rfl⟩

end RepeatFast.Chart
end
-- === END W30RepeatSimilar.lean ===
-- === BEGIN W30RepeatSym.lean ===
section
namespace RepeatFast.Chart

structure Raw (B : Grid) (H : M → C → Prop) (A : Type) [Add A] [Zero A]
    : Prop extends Facts B H where
  labels : ∃ x y z : I → A, Function.Injective x ∧ Function.Injective y ∧
    Function.Injective z ∧ ∀ i j, x (B i j).1 + y (B i j).2.1 + z (B i j).2.2 = 0
  axes : ∀ i, (∀ z, ∃ j, (B i j).1 = z) ∧
    (∀ z, ∃ j, (B i j).2.1 = z) ∧ (∀ z, ∃ j, (B i j).2.2 = z)
  single : ∀ d e, popular B d → popular B e → d = e
  start : ∃ i j k l, i ≠ k ∧ B i j = B k l

theorem perm {n : Nat} (f : Fin n → Fin n) (onto : ∀ i, ∃ j, f j = i) :
    Function.Injective f := by
  intro x y eq
  apply Classical.byContradiction
  intro ne
  let is := List.finRange n
  have h : is ⊆ (is.erase x).map f := by
    intro i _
    obtain ⟨j,hj⟩ := onto i
    by_cases z : j = x
    · subst j
      exact List.mem_map.mpr ⟨y,(List.mem_erase_of_ne (Ne.symm ne)).mpr (List.mem_finRange y),
        eq.symm.trans hj⟩
    exact List.mem_map.mpr ⟨j,(List.mem_erase_of_ne z).mpr (List.mem_finRange j),hj⟩
  have len := (List.nodup_finRange n).length_le_of_subset h
  unfold is at len
  rw [List.length_map,List.length_erase_of_mem (List.mem_finRange _),List.length_finRange] at len
  omega

def flip (x y z : U) := if z = x then y else if z = y then x else z

theorem flip_flip (x y z : U) : flip x y (flip x y z) = z := by
  by_cases e : z = x
  · subst z
    by_cases h : y = x
    · subst y; simp [flip]
    simp [flip,h]
  by_cases h : z = y
  · subst z; simp [flip,e]
  simp [flip,e,h]

theorem arrange (a b : U) (ne : a ≠ b) :
    ∃ p : U → U, p 0 = a ∧ p 1 = b ∧ ∀ y, ∃ x, p x = y := by
  let c := flip 0 a b
  have nc : c ≠ 0 := by
    intro h
    have e := flip_flip 0 a b
    change flip 0 a c = b at e
    rw [h] at e
    exact ne (by simpa [flip] using e)
  refine ⟨fun i => flip 0 a (flip 1 c i),?_,?_,?_⟩
  · simp [flip,Ne.symm nc]
  · have e : flip 1 c 1 = c := by simp [flip]
    dsimp only
    rw [e]
    exact flip_flip _ _ _
  intro i
  exact ⟨flip 1 c (flip 0 a i),by simp only [flip_flip]⟩

def score (B : Grid) (u v : U) :=
  ((List.finRange 6).filter fun j => (deckOf B v).contains (B u j)).length

theorem deck_uses {B : Grid} {i : U} {d : C} :
    d ∈ deckOf B i ↔ uses B i d := by
  simp [deckOf,uses]

theorem peak {B : Grid} (start : ∃ i j k l, i ≠ k ∧ B i j = B k l) :
    ∃ a b, a ≠ b ∧ 0 < score B a b ∧ ∀ i j, i ≠ j → score B i j ≤ score B a b := by
  obtain ⟨i,j,k,l,ne,eq⟩ := start
  have pos : 0 < score B i k := by
    exact List.length_pos_of_mem (List.mem_filter.mpr ⟨List.mem_finRange j,List.contains_iff_mem.mpr
      (deck_uses.mpr ⟨l,eq.symm⟩)⟩)
  let r := (List.finRange 5).flatMap (fun u => (List.finRange 5).map (fun v => (u,v)))
  have bound (xs : List (U × U)) : ∃ a b, a ≠ b ∧ 0 < score B a b ∧
      ∀ c ∈ xs, c.1 ≠ c.2 → score B c.1 c.2 ≤ score B a b := by
    induction xs with
    | nil => exact ⟨i,k,ne,pos,by simp⟩
    | cons x xs ih =>
      obtain ⟨a,b,ab,p,h⟩ := ih
      by_cases good : x.1 ≠ x.2 ∧ score B a b < score B x.1 x.2
      · refine ⟨x.1,x.2,good.1,Nat.lt_trans p good.2,?_⟩
        intro y hy yn
        rcases List.mem_cons.mp hy with rfl|mem
        · exact Nat.le_refl _
        exact Nat.le_trans (h _ mem yn) (Nat.le_of_lt good.2)
      refine ⟨a,b,ab,p,?_⟩
      intro y hy yn
      rcases List.mem_cons.mp hy with rfl|mem
      · exact Nat.le_of_not_lt (fun z => good ⟨yn,z⟩)
      exact h _ mem yn
  obtain ⟨a,b,ab,p,h⟩ := bound r
  exact ⟨a,b,ab,p,fun u v uv => h (u,v) (List.mem_flatMap.mpr
    ⟨u,List.mem_finRange u,List.mem_map.mpr ⟨v,List.mem_finRange v,rfl⟩⟩) uv⟩

structure Anchored (B : Grid) : Prop where
  diagonal : ∀ i, B 0 i = (i,i,i)
  pair : 0 < score B 0 1
  maximal : ∀ i j, i ≠ j → score B i j ≤ score B 0 1

end RepeatFast.Chart
end
-- === END W30RepeatSym.lean ===
-- === BEGIN W30RepeatAlign.lean ===
section
namespace RepeatFast.Chart

theorem rename {p : U → U} (ip : Function.Injective p) :
    Function.Injective (Sum.elim (fun i => (Sum.inl (p i) : M)) (fun t : I => Sum.inr t)) := by
  intro v w e
  cases v <;> cases w <;> simp at e ⊢
  · exact ip e
  · exact e

def along (f g h : I → I) (d : C) : C := (f d.1,g d.2.1,h d.2.2)

theorem cart {f g h : I → I} (i : Function.Injective f) (j : Function.Injective g)
    (k : Function.Injective h) : Function.Injective (along f g h) := by
  intro d e eq
  exact Prod.ext (i (congrArg Prod.fst eq)) (Prod.ext
    (j (congrArg (fun t : C => t.2.1) eq)) (k (congrArg (fun t : C => t.2.2) eq)))

theorem align {A : Type} [Add A] [Zero A] {B : Grid} {H : M → C → Prop}
    (s : Raw B H A) : ∃ D G, Raw D G A ∧ Anchored D ∧
      ∀ i j, i ≠ j → score B i j ≤ score D 0 1 := by
  obtain ⟨a,b,ne,pos,mx⟩ := peak s.start
  obtain ⟨p,pa,pb,sp⟩ := arrange _ _ ne
  have ip := perm p sp
  let f (j : I) := (B a j).1
  let g (j : I) := (B a j).2.1
  let h (j : I) := (B a j).2.2
  have fi : Function.Injective f := perm f (s.axes a).1
  have gi : Function.Injective g := perm g (s.axes a).2.1
  have hi : Function.Injective h := perm h (s.axes a).2.2
  let c := along f g h
  have ic : Function.Injective c := cart fi gi hi
  have pull (i : U) (j : I) : ∃ d, c d = B (p i) j := by
    obtain ⟨x,hx⟩ := (s.axes a).1 (B (p i) j).1
    obtain ⟨y,hy⟩ := (s.axes a).2.1 (B (p i) j).2.1
    obtain ⟨z,hz⟩ := (s.axes a).2.2 (B (p i) j).2.2
    exact ⟨(x,y,z),Prod.ext hx (Prod.ext hy hz)⟩
  let D : Grid := fun i j => Classical.choose (pull i j)
  have link (i j) : c (D i j) = B (p i) j := Classical.choose_spec (pull i j)
  have same (i j k l) : D i j = D k l ↔ B (p i) j = B (p k) l := by
    rw [← link,← link]
    exact ⟨congrArg c,fun h => ic h⟩
  have cost (i k) : score D i k = score B (p i) (p k) := by
    have e : (fun j => (deckOf D k).contains (D i j)) =
        (fun j => (deckOf B (p k)).contains (B (p i) j)) := by
      funext j
      apply Bool.eq_iff_iff.mpr
      simp only [List.contains_iff_mem,deck_uses,uses,same]
    unfold score
    rw [e]
  let m : M → M := Sum.elim (fun i => Sum.inl (p i)) Sum.inr
  have im : Function.Injective m := rename ip
  let G (v : M) (d : C) := H (m v) (c d)
  have facts : Facts D G := by
    constructor
    · intro i w ne
      obtain ⟨j,hj⟩ := s.cover (p i) (m w) (fun e => ne (im e))
      exact ⟨j,by unfold G; rw [link]; exact hj⟩
    · intro i j e
      unfold G at e
      rw [link] at e
      exact s.miss _ _ e
    · intro i j k l n e
      obtain ⟨u,hu⟩ := s.shared _ _ _ _ (fun eq => n (ip eq)) ((same _ _ _ _).mp e)
      obtain ⟨v,hv⟩ := sp u
      refine ⟨v,?_⟩
      change H (.inl (p v)) (c (D i j))
      rw [hv,link]
      exact hu
    · intro i j d x y
      exact ip (s.simple _ _ _ x y)
    · intro w d e y z sh
      apply ic
      apply s.clash _ _ _ y z
      rcases sh with u|u|u
      · exact Or.inl (congrArg f u)
      · exact Or.inr (Or.inl (congrArg g u))
      exact Or.inr (Or.inr (congrArg h u))
    intro w z d e n x y t u
    exact ic (s.pair _ _ _ _ (fun eq => n (im eq)) x y t u)
  have pop (d) (hd : popular D d) : popular B (c d) := by
    obtain ⟨i,hi⟩ := hd
    refine ⟨p i,?_⟩
    intro k ne
    obtain ⟨u,rfl⟩ := sp k
    obtain ⟨j,rfl⟩ := hi u (fun e => ne (congrArg p e))
    exact ⟨j,(link _ _).symm⟩
  have pos' : 0 < score D 0 1 := by rw [cost,pa,pb]; exact pos
  refine ⟨D,G,⟨facts,?_,?_,?_,?_⟩,⟨?_,pos',?_⟩,?_⟩
  · obtain ⟨x,y,z,hx,hy,hz,law⟩ := s.labels
    refine ⟨x ∘ f,y ∘ g,z ∘ h,fun _ _ e => fi (hx e),fun _ _ e => gi (hy e),
      fun _ _ e => hi (hz e),?_⟩
    intro i j
    change x (c (D i j)).1 + y (c (D i j)).2.1 + z (c (D i j)).2.2 = 0
    rw [link]
    exact law _ _
  · intro i
    refine ⟨?_,?_,?_⟩
    · intro v
      obtain ⟨j,hj⟩ := (s.axes (p i)).1 (f v)
      exact ⟨j,fi ((congrArg Prod.fst (link i j)).trans hj)⟩
    · intro v
      obtain ⟨j,hj⟩ := (s.axes (p i)).2.1 (g v)
      exact ⟨j,gi ((congrArg (fun z : C => z.2.1) (link i j)).trans hj)⟩
    intro v
    obtain ⟨j,hj⟩ := (s.axes (p i)).2.2 (h v)
    exact ⟨j,hi ((congrArg (fun z : C => z.2.2) (link i j)).trans hj)⟩
  · intro d e u v
    exact ic (s.single _ _ (pop _ u) (pop _ v))
  · obtain ⟨i,j,k,l,ne,eq⟩ := s.start
    obtain ⟨v,rfl⟩ := sp i
    obtain ⟨w,rfl⟩ := sp k
    exact ⟨v,j,w,l,fun e => ne (congrArg p e),(same _ _ _ _).mpr eq⟩
  · intro i
    apply ic
    rw [link,pa]
    rfl
  · intro i j n
    rw [cost,cost,pa,pb]
    exact mx _ _ (fun e => n (ip e))
  rw [cost,pa,pb]
  exact mx

end RepeatFast.Chart
end
-- === END W30RepeatAlign.lean ===
-- === BEGIN W30RepeatLatin.lean ===
section
namespace RepeatFast.Chart

structure Latin (B : Grid) : Prop where
  ab : ∀ i j k l, (B i j).1 = (B k l).1 → (B i j).2.1 = (B k l).2.1 → B i j = B k l
  ac : ∀ i j k l, (B i j).1 = (B k l).1 → (B i j).2.2 = (B k l).2.2 → B i j = B k l
  bc : ∀ i j k l, (B i j).2.1 = (B k l).2.1 → (B i j).2.2 = (B k l).2.2 → B i j = B k l

variable {A : Type} [Add A] [Zero A] {B : Grid} {H : M → C → Prop}

theorem labelLatin (s : Raw B H A)
    (left : ∀ a b c : A, a + b = a + c → b = c)
    (right : ∀ a b c : A, b + a = c + a → b = c) : Latin B := by
  obtain ⟨x,y,z,ix,iy,iz,law⟩ := s.labels
  constructor
  · intro i j k l e f
    have h := (law i j).trans (law k l).symm
    rw [e,f] at h
    exact Prod.ext e (Prod.ext f (iz (left _ _ _ h)))
  · intro i j k l e f
    have h := (law i j).trans (law k l).symm
    rw [e,f] at h
    exact Prod.ext e (Prod.ext (iy (left _ _ _ (right _ _ _ h))) f)
  intro i j k l e f
  have h := (law i j).trans (law k l).symm
  rw [e,f] at h
  exact Prod.ext (ix (right _ _ _ (right _ _ _ h))) (Prod.ext e f)

theorem absent3 (f : I → Bool) (x y z : I)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (hx : ¬f x) (hy : ¬f y) (hz : ¬f z) :
    ((List.finRange 6).filter f).length ≤ 3 := by
  let r := List.finRange 6
  have h : (r.filter f) ⊆ (((r.erase x).erase y).erase z) := by
    intro i hi
    obtain ⟨mem,p⟩ := List.mem_filter.mp hi
    exact (List.mem_erase_of_ne (show i ≠ z from fun e => hz (e ▸ p))).mpr
      ((List.mem_erase_of_ne (show i ≠ y from fun e => hy (e ▸ p))).mpr
       ((List.mem_erase_of_ne (show i ≠ x from fun e => hx (e ▸ p))).mpr mem))
  have ny : y ∈ r.erase x := (List.mem_erase_of_ne (Ne.symm xy)).mpr (List.mem_finRange y)
  have nz : z ∈ (r.erase x).erase y := (List.mem_erase_of_ne (Ne.symm yz)).mpr
      ((List.mem_erase_of_ne (Ne.symm xz)).mpr (List.mem_finRange z))
  have nodup : (r.filter f).Nodup := List.Pairwise.sublist List.filter_sublist (List.nodup_finRange 6)
  have le := nodup.length_le_of_subset h
  rw [List.length_erase_of_mem nz,List.length_erase_of_mem ny,
    List.length_erase_of_mem (List.mem_finRange x),List.length_finRange] at le
  exact le

theorem ceiling (cand : Candidate B A) (anc : Anchored B) (lat : Latin B) :
    score B 0 1 ≤ 3 := by
  obtain ⟨d,⟨j,rfl⟩,n⟩ := cand.different 1 0 (by decide)
  let x := (B 1 j).1
  let y := (B 1 j).2.1
  let z := (B 1 j).2.2
  have xy : x ≠ y := by
    intro e
    exact n ⟨x, (lat.ab 1 j 0 x (by rw [anc.diagonal])
      (by rw [anc.diagonal];exact e.symm)).symm⟩
  have xz : x ≠ z := by
    intro e
    exact n ⟨x,(lat.ac 1 j 0 x (by rw [anc.diagonal])
      (by rw [anc.diagonal];exact e.symm)).symm⟩
  have yz : y ≠ z := by
    intro e
    exact n ⟨y,(lat.bc 1 j 0 y (by rw [anc.diagonal])
      (by rw [anc.diagonal];exact e.symm)).symm⟩
  have miss (p : C → I) (on : ∀ u, p (B 0 u) = u) (full : ∀ t, ∃ i, p (B 1 i) = t) :
      ¬ (deckOf B 1).contains (B 0 (p (B 1 j))) := by
    intro h
    obtain ⟨l,hl⟩ := deck_uses.mp (List.contains_iff_mem.mp h)
    have e : l = j := perm (fun i => p (B 1 i)) full
      ((congrArg p hl).trans (on _))
    subst l
    exact n ⟨_,hl.symm⟩
  exact absent3 _ x y z xy xz yz
    (miss Prod.fst (by intro u; rw [anc.diagonal]) (cand.axes 1).1)
    (miss (fun t => t.2.1) (by intro u; rw [anc.diagonal]) (cand.axes 1).2.1)
    (miss (fun t => t.2.2) (by intro u; rw [anc.diagonal]) (cand.axes 1).2.2)

def prefixes (B : Grid) (A : Type) [Add A] [Zero A] :=
  ∀ D : Grid, (∀ i j, ∃ k l, D i j = B k l) → viable D A

structure Starting (B : Grid) (A : Type) [Add A] [Zero A] : Prop
    extends Candidate B A, Anchored B, Latin B where
  bound : score B 0 1 ≤ 3
  prefixOK : prefixes B A

def Lookup (L : Catalogue) (A : Type) [Add A] [Zero A] :=
  ∀ B, Starting B A → ∃ n, showEntry n ∈ L ∧ Nonempty (Similar B (unpack n))

theorem excludes {L : Catalogue} (h : Lookup L A) (cert : ∀ t ∈ L, Rejected t)
    (s : Starting B A) (f : Facts B H) : False := by
  obtain ⟨n,hn,⟨e⟩⟩ := h B s
  obtain ⟨p⟩ := e.place
  obtain ⟨decoded⟩ := (table (unpack n)).decode p s.different
  exact exclude (cert _ hn) decoded f

end RepeatFast.Chart
end
-- === END W30RepeatLatin.lean ===
-- === BEGIN W30RepeatSeed.lean ===
section
namespace RepeatFast.Chart.Seed

def legal (x y z : I) : Bool :=
  (x == y && y == z) || (x != y && y != z && x != z)

def tails : List I → List I → List I → List (List C)
  | [], _, _ => [[]]
  | x::xs, ys, zs => ys.flatMap fun y => zs.flatMap fun z =>
    if legal x y z then (tails xs (ys.erase y) (zs.erase z)).map ((x,y,z) :: ·) else []

def seeds : List (List C) :=
  (tails [2,3,4,5] [1,3,4,5] [1,2,4,5]).map fun t => (0,0,0)::(1,2,3)::t

theorem count : seeds.length = 55 := by decide +kernel

theorem complete (y z : I → I) (iy : Function.Injective y) (iz : Function.Injective z)
    (h : ∀ x, legal x (y x) (z x)) (xs ys zs : List I) (nd : xs.Nodup)
    (ys' : ∀ x ∈ xs, y x ∈ ys) (zs' : ∀ x ∈ xs, z x ∈ zs) :
    xs.map (fun x => (x,y x,z x)) ∈ tails xs ys zs := by
  induction xs generalizing ys zs with
  | nil => simp [tails]
  | cons x xs ih =>
    obtain ⟨n,ok⟩ := List.nodup_cons.mp nd
    rw [tails,List.map_cons]
    refine List.mem_flatMap.mpr ⟨y x,ys' _ (by simp),List.mem_flatMap.mpr
      ⟨z x,zs' _ (by simp),?_⟩⟩
    rw [if_pos (h x)]
    refine List.mem_map.mpr ⟨_,ih _ _ ok ?_ ?_,rfl⟩
    · intro u hu
      exact (List.mem_erase_of_ne (show y u ≠ y x from fun e => n (iy e ▸ hu))).mpr
        (ys' _ (List.mem_cons_of_mem _ hu))
    intro u hu
    exact (List.mem_erase_of_ne (show z u ≠ z x from fun e => n (iz e ▸ hu))).mpr
      (zs' _ (List.mem_cons_of_mem _ hu))

theorem generated (y z : I → I) (iy : Function.Injective y) (iz : Function.Injective z)
    (h : ∀ x, legal x (y x) (z x)) (a : y 0 = 0) (b : z 0 = 0) (c : y 1 = 2) (d : z 1 = 3) :
    (List.finRange 6).map (fun x => (x,y x,z x)) ∈ seeds := by
  have r : List.finRange 6 = [0,1,2,3,4,5] := by decide
  have outside (x : I) (hx : x ∈ [2,3,4,5]) : x ≠ 0 ∧ x ≠ 1 := by
    have e : ∀ v : I, v ∈ [2,3,4,5] → v ≠ 0 ∧ v ≠ 1 := by decide
    exact e _ hx
  rw [r,List.map_cons,List.map_cons,a,b,c,d]
  refine List.mem_map.mpr ⟨_,complete y z iy iz h _ _ _ (by decide) ?_ ?_,rfl⟩
  · intro x hx
    have e : ∀ v : I, v ≠ 0 → v ≠ 2 → v ∈ [1,3,4,5] := by decide
    exact e _ (fun q => (outside _ hx).1 (iy (q.trans a.symm)))
      (fun q => (outside _ hx).2 (iy (q.trans c.symm)))
  intro x hx
  have e : ∀ v : I, v ≠ 0 → v ≠ 3 → v ∈ [1,2,4,5] := by decide
  exact e _ (fun q => (outside _ hx).1 (iz (q.trans b.symm)))
    (fun q => (outside _ hx).2 (iz (q.trans d.symm)))

def exchange (x y z : I) := if z = x then y else if z = y then x else z

theorem reverse (x y z : I) : exchange x y (exchange x y z) = z := by
  by_cases e : z = x
  · subst z
    by_cases h : y = x
    · subst y; simp [exchange]
    simp [exchange,h]
  by_cases h : z = y
  · subst z; simp [exchange,e]
  simp [exchange,e,h]

theorem fixed (a b c d : I) (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) :
    ∃ f : I → I, (∀ j, ∃ i, f i = j) ∧ f a = 0 ∧ f b = 1 ∧ f c = 2 ∧ f d = 3 := by
  let x := exchange a 0
  have xlive (j) : ∃ i, x i = j := ⟨x j,reverse _ _ _⟩
  have xa : x a = 0 := by simp [x,exchange]
  let y := fun i => exchange (x b) 1 (x i)
  have ylive (j) : ∃ i, y i = j := by
    obtain ⟨i,e⟩ := xlive (exchange (x b) 1 j)
    exact ⟨i,by unfold y;rw [e,reverse]⟩
  have ya : y a = 0 := by
    have ne : x a ≠ x b := fun e => ab (perm x xlive e)
    unfold y exchange
    rw [if_neg ne,xa]
    rfl
  have yb : y b = 1 := by simp [y,exchange]
  let z := fun i => exchange (y c) 2 (y i)
  have zlive (j) : ∃ i, z i = j := by
    obtain ⟨i,e⟩ := ylive (exchange (y c) 2 j)
    exact ⟨i,by unfold z;rw [e,reverse]⟩
  have za : z a = 0 := by
    unfold z exchange
    rw [if_neg (fun e => ac (perm y ylive e)),ya]
    rfl
  have zb : z b = 1 := by
    unfold z exchange
    rw [if_neg (fun e => bc (perm y ylive e)),yb]
    rfl
  have zc : z c = 2 := by simp [z,exchange]
  let f := fun i => exchange (z d) 3 (z i)
  refine ⟨f,?_,?_,?_,?_,by simp [f,exchange]⟩
  · intro j
    obtain ⟨i,e⟩ := zlive (exchange (z d) 3 j)
    exact ⟨i,by unfold f;rw [e,reverse]⟩
  · unfold f exchange
    rw [if_neg (fun e => ad (perm z zlive e)),za]
    rfl
  · unfold f exchange
    rw [if_neg (fun e => bd (perm z zlive e)),zb]
    rfl
  unfold f exchange
  rw [if_neg (fun e => cd (perm z zlive e)),zc]
  rfl

end RepeatFast.Chart.Seed
end
-- === END W30RepeatSeed.lean ===
-- === BEGIN W30RepeatExtract.lean ===
section
namespace RepeatFast.Chart.Seed
variable {A : Type} [Add A] [Zero A] {B : Grid}
theorem common (s : Starting B A) : ∃ j, B 1 j = ((B 1 j).1,(B 1 j).1,(B 1 j).1) := by
  have h := s.pair
  unfold score at h
  have ne : ((List.finRange 6).filter fun j => (deckOf B 1).contains (B 0 j)) ≠ [] :=
    fun e => by rw [e] at h; exact Nat.lt_irrefl 0 h
  obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ ne
  obtain ⟨j,hj⟩ := deck_uses.mp (List.contains_iff_mem.mp (List.mem_filter.mp hi).2)
  refine ⟨j,?_⟩
  rw [hj,s.diagonal]

theorem off (s : Starting B A) (j : I) : legal (B 1 j).1 (B 1 j).2.1 (B 1 j).2.2 := by
  by_cases e : (B 1 j).1 = (B 1 j).2.1
  · have w := s.ab 1 j 0 (B 1 j).1 (by rw [s.diagonal])
      (by rw [s.diagonal];exact e.symm)
    rw [s.diagonal] at w
    rw [w]
    simp [legal]
  by_cases h : (B 1 j).1 = (B 1 j).2.2
  · have w := s.ac 1 j 0 (B 1 j).1 (by rw [s.diagonal])
      (by rw [s.diagonal];exact h.symm)
    rw [s.diagonal] at w
    exact (e (congrArg (fun t : C => t.2.1) w).symm).elim
  by_cases f : (B 1 j).2.1 = (B 1 j).2.2
  · have w := s.bc 1 j 0 (B 1 j).2.1 (by rw [s.diagonal])
      (by rw [s.diagonal];exact f.symm)
    rw [s.diagonal] at w
    exact (e (congrArg Prod.fst w)).elim
  simp [legal,e,h,f]

def Pattern (B : Grid) (xs : List C) :=
  ∃ f : I → I, (∀ i, ∃ j, f j = i) ∧ ∀ d, d ∈ xs ↔ ∃ j, along f f f (B 1 j) = d

theorem extract (s : Starting B A) : ∃ t ∈ seeds, Pattern B t := by
  obtain ⟨d,diag⟩ := common s
  obtain ⟨_,⟨k,rfl⟩,n⟩ := s.different 1 0 (by decide)
  have dk : d ≠ k := by
    intro e
    subst k
    exact n ⟨_,(s.diagonal _).trans diag.symm⟩
  let x := fun j => (B 1 j).1
  let y := fun j => (B 1 j).2.1
  let z := fun j => (B 1 j).2.2
  have ix : Function.Injective x := perm x (s.axes 1).1
  have iy : Function.Injective y := perm y (s.axes 1).2.1
  have iz : Function.Injective z := perm z (s.axes 1).2.2
  have yd : y d = x d := congrArg (fun u : C => u.2.1) diag
  have zd : z d = x d := congrArg (fun u : C => u.2.2) diag
  have neq : x k ≠ y k ∧ y k ≠ z k ∧ x k ≠ z k := by
    have h : legal (x k) (y k) (z k) := off s k
    simp [legal] at h
    rcases h with ⟨e,t⟩|⟨⟨u,v⟩,w⟩
    · exact (n ⟨x k,(s.diagonal _).trans
        (Prod.ext rfl (Prod.ext e (e.trans t)))⟩).elim
    exact ⟨u,v,w⟩
  obtain ⟨f,full,fd,fx,fy,fz⟩ := fixed (x d) (x k) (y k) (z k)
    (fun e => dk (ix e)) (fun e => dk (iy (yd.trans e))) (fun e => dk (iz (zd.trans e)))
    neq.1 neq.2.2 neq.2.1
  have fi := perm f full
  have on (i : I) : ∃ j, f (x j) = i := by
    obtain ⟨v,hv⟩ := full i
    obtain ⟨j,hj⟩ := (s.axes 1).1 v
    exact ⟨j,(congrArg f hj).trans hv⟩
  let pick := fun i => Classical.choose (on i)
  have p (i) : f (x (pick i)) = i := Classical.choose_spec (on i)
  have recover (j) : pick (f (x j)) = j := ix (fi (p _))
  have inj : Function.Injective pick := fun i j e =>
    (p i).symm.trans ((congrArg (fun t => f (x t)) e).trans (p j))
  let g := fun i => f (y (pick i))
  let h := fun i => f (z (pick i))
  have ok (i) : legal i (g i) (h i) := by
    have src : legal (x (pick i)) (y (pick i)) (z (pick i)) := off s (pick i)
    have eq (a b) : f a = f b ↔ a = b := ⟨fun z => fi z,congrArg f⟩
    have lifted : legal (f (x (pick i))) (f (y (pick i))) (f (z (pick i))) := by
      simpa [legal,eq] using src
    rw [p] at lifted
    exact lifted
  have at0 : pick 0 = d := ix (fi ((p _).trans fd.symm))
  have at1 : pick 1 = k := ix (fi ((p _).trans fx.symm))
  have gen := generated g h (fun _ _ e => inj (iy (fi e))) (fun _ _ e => inj (iz (fi e))) ok
    (by unfold g;rw [at0,yd,fd]) (by unfold h;rw [at0,zd,fd])
    (by unfold g;rw [at1,fy]) (by unfold h;rw [at1,fz])
  refine ⟨_,gen,f,full,?_⟩
  intro v
  constructor
  · intro hv
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hv
    exact ⟨pick i,Prod.ext (p i) rfl⟩
  rintro ⟨j,rfl⟩
  refine List.mem_map.mpr ⟨f (x j),List.mem_finRange _,?_⟩
  dsimp only [g,h]
  rw [recover]
  rfl

end RepeatFast.Chart.Seed
end
-- === END W30RepeatExtract.lean ===
-- === BEGIN W30RepeatOrbits.lean ===
section
namespace RepeatFast.Chart.Seed

inductive Move where
  | abc | acb | bac | bca | cab | cba

def axis : Move → C → C
  | .abc, x => x
  | .acb, (i,j,k) => (i,k,j)
  | .bac, (i,j,k) => (j,i,k)
  | .bca, (i,j,k) => (j,k,i)
  | .cab, (i,j,k) => (k,i,j)
  | .cba, (i,j,k) => (k,j,i)

theorem direct (m : Move) : Function.Injective (axis m) := by
  rintro ⟨a,b,c⟩ ⟨i,j,k⟩ h
  cases m <;> simp [axis] at h ⊢ <;> rcases h with ⟨rfl,rfl,rfl⟩ <;> simp

theorem related (m : Move) (d e : C) (h : shareAxis d e) :
    shareAxis (axis m d) (axis m e) := by
  cases m <;> simp [shareAxis,axis] at h ⊢ <;> grind

structure Witness where
  base : List C
  shift : Move
  names : List I

def name (w : Witness) (x : I) : I := w.names[x.val]?.getD 0

def send (w : Witness) (x : C) :=
  along (name w) (name w) (name w) (axis w.shift x)

def valid (bases : List (List C)) (xs : List C) (w : Witness) : Bool :=
  bases.contains w.base &&
  ((List.finRange 6).all fun i => ((List.finRange 6).map (name w)).contains i) &&
  (ordered (w.base.map (send w)) == xs)

theorem faithful {bases xs w} (h : valid bases xs w) :
    w.base ∈ bases ∧ Function.Injective (name w) ∧
    ∀ d, d ∈ w.base ↔ send w d ∈ xs := by
  simp only [valid,Bool.and_eq_true] at h
  obtain ⟨⟨base,onto⟩,eq⟩ := h
  have inj : Function.Injective (name w) := by
    apply perm
    intro i
    obtain ⟨j,_,ej⟩ := List.mem_map.mp (List.contains_iff_mem.mp
      (List.all_eq_true.mp onto i (List.mem_finRange i)))
    exact ⟨j,ej⟩
  refine ⟨List.contains_iff_mem.mp base,inj,?_⟩
  intro d
  rw [← eq_of_beq eq, mem_ordered]
  constructor
  · exact fun hd => List.mem_map.mpr ⟨d,hd,rfl⟩
  intro mem
  obtain ⟨u,hu,e⟩ := List.mem_map.mp mem
  have same : u = d := direct w.shift (cart inj inj inj e)
  exact same ▸ hu

def Represents (B : Grid) (ys : List C) :=
  ∃ g : I → I, ∃ m : Move, Function.Injective g ∧
    ∀ d, d ∈ ys ↔ uses B 1 (along g g g (axis m d))

theorem mapped {B xs bases w} (occ : Pattern B xs) (h : valid bases xs w) :
    ∃ ys ∈ bases, Represents B ys := by
  obtain ⟨f,on,eq⟩ := occ
  obtain ⟨base,inj,showing⟩ := faithful h
  let g := fun i => Classical.choose (on (name w i))
  have repr (i) : f (g i) = name w i := Classical.choose_spec (on _)
  have fi := perm f on
  refine ⟨_,base,g,w.shift,?_,?_⟩
  · intro i j e
    exact inj ((repr i).symm.trans ((congrArg f e).trans (repr j)))
  intro d
  have link : along f f f (along g g g (axis w.shift d)) = send w d :=
    Prod.ext (repr _) (Prod.ext (repr _) (repr _))
  rw [showing,eq,← link]
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨i,cart fi fi fi hi⟩
  rintro ⟨i,hi⟩
  exact ⟨i,congrArg (along f f f) hi⟩

def checks (bases : List (List C)) : List (List C) → List Witness → Bool
  | [], [] => true
  | x::xs, w::ws => valid bases x w && checks bases xs ws
  | _, _ => false

theorem thorough {bases xs ws} (h : checks bases xs ws) :
    ∀ t ∈ xs, ∃ w, valid bases t w := by
  induction xs generalizing ws with
  | nil => simp
  | cons a as ih =>
    cases ws with
    | nil => contradiction
    | cons b bs =>
      simp only [checks,Bool.and_eq_true] at h
      obtain ⟨good,rest⟩ := h
      intro t ht
      rcases List.mem_cons.mp ht with rfl|mem
      · exact ⟨_,good⟩
      exact ih rest _ mem

end RepeatFast.Chart.Seed
end
-- === END W30RepeatOrbits.lean ===
-- === BEGIN W30RepeatTwo.lean ===
section
namespace RepeatFast.Chart.Seed
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def bases : List (List C) := [
[(0,0,0),(1,1,1),(2,2,2),(3,4,5),(4,5,3),(5,3,4)],
[(0,0,0),(1,1,1),(2,3,4),(3,2,5),(4,5,2),(5,4,3)],
[(0,0,0),(1,1,1),(2,3,4),(3,2,5),(4,5,3),(5,4,2)],
[(0,0,0),(1,2,3),(2,1,4),(3,4,5),(4,5,1),(5,3,2)],
[(0,0,0),(1,2,3),(2,3,1),(3,4,5),(4,5,2),(5,1,4)],
[(0,0,0),(1,2,3),(2,3,4),(3,4,5),(4,5,1),(5,1,2)]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def witness : List Witness := [
  ⟨[(0,0,0),(1,1,1),(2,3,4),(3,2,5),(4,5,2),(5,4,3)],.abc,[5,0,4,3,2,1]⟩,
  ⟨[(0,0,0),(1,1,1),(2,3,4),(3,2,5),(4,5,3),(5,4,2)],.bac,[5,0,4,3,2,1]⟩,
  ⟨[(0,0,0),(1,2,3),(2,1,4),(3,4,5),(4,5,1),(5,3,2)],.cba,[0,3,2,1,5,4]⟩,
  ⟨[(0,0,0),(1,2,3),(2,1,4),(3,4,5),(4,5,1),(5,3,2)],.bca,[0,4,2,1,5,3]⟩,
  ⟨[(0,0,0),(1,2,3),(2,1,4),(3,4,5),(4,5,1),(5,3,2)],.bca,[0,3,1,2,5,4]⟩,
  ⟨[(0,0,0),(1,2,3),(2,1,4),(3,4,5),(4,5,1),(5,3,2)],.cba,[0,4,1,2,5,3]⟩,
  ⟨[(0,0,0),(1,2,3),(2,1,4),(3,4,5),(4,5,1),(5,3,2)],.bca,[0,3,1,2,4,5]⟩,
  ⟨[(0,0,0),(1,2,3),(2,1,4),(3,4,5),(4,5,1),(5,3,2)],.cba,[0,5,1,2,4,3]⟩,
  ⟨[(0,0,0),(1,1,1),(2,3,4),(3,2,5),(4,5,2),(5,4,3)],.abc,[4,0,5,3,2,1]⟩,
  ⟨[(0,0,0),(1,1,1),(2,3,4),(3,2,5),(4,5,3),(5,4,2)],.bac,[4,0,5,3,2,1]⟩,
  ⟨[(0,0,0),(1,2,3),(2,1,4),(3,4,5),(4,5,1),(5,3,2)],.bca,[0,5,2,1,4,3]⟩,
  ⟨[(0,0,0),(1,2,3),(2,1,4),(3,4,5),(4,5,1),(5,3,2)],.cba,[0,3,2,1,4,5]⟩,
  ⟨[(0,0,0),(1,1,1),(2,2,2),(3,4,5),(4,5,3),(5,3,4)],.cba,[5,4,0,3,2,1]⟩,
  ⟨[(0,0,0),(1,2,3),(2,3,1),(3,4,5),(4,5,2),(5,1,4)],.bac,[0,3,2,1,5,4]⟩,
  ⟨[(0,0,0),(1,2,3),(2,3,1),(3,4,5),(4,5,2),(5,1,4)],.bac,[0,3,2,1,4,5]⟩,
  ⟨[(0,0,0),(1,2,3),(2,1,4),(3,4,5),(4,5,1),(5,3,2)],.abc,[0,4,5,1,2,3]⟩,
  ⟨[(0,0,0),(1,2,3),(2,1,4),(3,4,5),(4,5,1),(5,3,2)],.bac,[0,5,4,2,1,3]⟩,
  ⟨[(0,0,0),(1,1,1),(2,3,4),(3,2,5),(4,5,3),(5,4,2)],.bca,[5,0,4,2,3,1]⟩,
  ⟨[(0,0,0),(1,2,3),(2,3,4),(3,4,5),(4,5,1),(5,1,2)],.cba,[0,5,4,3,2,1]⟩,
  ⟨[(0,0,0),(1,2,3),(2,1,4),(3,4,5),(4,5,1),(5,3,2)],.cab,[0,5,1,3,4,2]⟩,
  ⟨[(0,0,0),(1,2,3),(2,3,1),(3,4,5),(4,5,2),(5,1,4)],.abc,[0,5,4,1,2,3]⟩,
  ⟨[(0,0,0),(1,2,3),(2,1,4),(3,4,5),(4,5,1),(5,3,2)],.bac,[0,4,5,2,1,3]⟩,
  ⟨[(0,0,0),(1,2,3),(2,1,4),(3,4,5),(4,5,1),(5,3,2)],.abc,[0,5,4,1,2,3]⟩,
  ⟨[(0,0,0),(1,2,3),(2,1,4),(3,4,5),(4,5,1),(5,3,2)],.cab,[0,4,1,3,5,2]⟩,
  ⟨[(0,0,0),(1,2,3),(2,3,1),(3,4,5),(4,5,2),(5,1,4)],.acb,[0,5,4,1,3,2]⟩,
  ⟨[(0,0,0),(1,1,1),(2,3,4),(3,2,5),(4,5,3),(5,4,2)],.bca,[4,0,5,2,3,1]⟩,
  ⟨[(0,0,0),(1,2,3),(2,3,4),(3,4,5),(4,5,1),(5,1,2)],.abc,[0,5,4,1,2,3]⟩,
  ⟨[(0,0,0),(1,1,1),(2,3,4),(3,2,5),(4,5,3),(5,4,2)],.cba,[5,0,4,1,3,2]⟩,
  ⟨[(0,0,0),(1,2,3),(2,3,4),(3,4,5),(4,5,1),(5,1,2)],.bac,[0,5,4,2,1,3]⟩,
  ⟨[(0,0,0),(1,2,3),(2,1,4),(3,4,5),(4,5,1),(5,3,2)],.bca,[0,4,5,3,1,2]⟩,
  ⟨[(0,0,0),(1,2,3),(2,1,4),(3,4,5),(4,5,1),(5,3,2)],.acb,[0,5,4,1,3,2]⟩,
  ⟨[(0,0,0),(1,2,3),(2,1,4),(3,4,5),(4,5,1),(5,3,2)],.abc,[0,5,3,2,4,1]⟩,
  ⟨[(0,0,0),(1,2,3),(2,3,1),(3,4,5),(4,5,2),(5,1,4)],.bca,[0,5,4,3,1,2]⟩,
  ⟨[(0,0,0),(1,2,3),(2,3,1),(3,4,5),(4,5,2),(5,1,4)],.cba,[0,3,2,1,5,4]⟩,
  ⟨[(0,0,0),(1,2,3),(2,1,4),(3,4,5),(4,5,1),(5,3,2)],.acb,[0,5,2,3,4,1]⟩,
  ⟨[(0,0,0),(1,2,3),(2,3,1),(3,4,5),(4,5,2),(5,1,4)],.bac,[0,5,4,2,1,3]⟩,
  ⟨[(0,0,0),(1,2,3),(2,1,4),(3,4,5),(4,5,1),(5,3,2)],.bac,[0,5,3,1,4,2]⟩,
  ⟨[(0,0,0),(1,2,3),(2,1,4),(3,4,5),(4,5,1),(5,3,2)],.cab,[0,2,3,1,4,5]⟩,
  ⟨[(0,0,0),(1,2,3),(2,3,4),(3,4,5),(4,5,1),(5,1,2)],.acb,[0,5,4,1,3,2]⟩,
  ⟨[(0,0,0),(1,2,3),(2,1,4),(3,4,5),(4,5,1),(5,3,2)],.cba,[0,4,5,3,2,1]⟩,
  ⟨[(0,0,0),(1,2,3),(2,1,4),(3,4,5),(4,5,1),(5,3,2)],.cab,[0,4,5,2,3,1]⟩,
  ⟨[(0,0,0),(1,2,3),(2,3,4),(3,4,5),(4,5,1),(5,1,2)],.bca,[0,5,4,3,1,2]⟩,
  ⟨[(0,0,0),(1,1,1),(2,3,4),(3,2,5),(4,5,3),(5,4,2)],.cba,[4,0,5,1,3,2]⟩,
  ⟨[(0,0,0),(1,2,3),(2,1,4),(3,4,5),(4,5,1),(5,3,2)],.acb,[0,4,5,1,3,2]⟩,
  ⟨[(0,0,0),(1,2,3),(2,1,4),(3,4,5),(4,5,1),(5,3,2)],.bca,[0,5,4,3,1,2]⟩,
  ⟨[(0,0,0),(1,2,3),(2,3,1),(3,4,5),(4,5,2),(5,1,4)],.cba,[0,5,4,3,2,1]⟩,
  ⟨[(0,0,0),(1,2,3),(2,1,4),(3,4,5),(4,5,1),(5,3,2)],.abc,[0,4,3,2,5,1]⟩,
  ⟨[(0,0,0),(1,2,3),(2,3,1),(3,4,5),(4,5,2),(5,1,4)],.cba,[0,3,2,1,4,5]⟩,
  ⟨[(0,0,0),(1,2,3),(2,3,1),(3,4,5),(4,5,2),(5,1,4)],.cab,[0,5,4,2,3,1]⟩,
  ⟨[(0,0,0),(1,2,3),(2,1,4),(3,4,5),(4,5,1),(5,3,2)],.acb,[0,4,2,3,5,1]⟩,
  ⟨[(0,0,0),(1,2,3),(2,1,4),(3,4,5),(4,5,1),(5,3,2)],.cab,[0,2,3,1,5,4]⟩,
  ⟨[(0,0,0),(1,2,3),(2,1,4),(3,4,5),(4,5,1),(5,3,2)],.bac,[0,4,3,1,5,2]⟩,
  ⟨[(0,0,0),(1,2,3),(2,3,4),(3,4,5),(4,5,1),(5,1,2)],.cab,[0,5,4,2,3,1]⟩,
  ⟨[(0,0,0),(1,2,3),(2,1,4),(3,4,5),(4,5,1),(5,3,2)],.cab,[0,5,4,2,3,1]⟩,
  ⟨[(0,0,0),(1,2,3),(2,1,4),(3,4,5),(4,5,1),(5,3,2)],.cba,[0,5,4,3,2,1]⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem confirmed : checks bases seeds witness = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem two {A : Type} [Add A] [Zero A] {B : Grid} (s : Starting B A) :
    ∃ p ∈ bases, Represents B p := by
  obtain ⟨t,h,pat⟩ := extract s
  obtain ⟨w,ok⟩ := thorough confirmed t h
  exact mapped pat ok

end RepeatFast.Chart.Seed
end
-- === END W30RepeatTwo.lean ===
-- === BEGIN W30RepeatBasis.lean ===
section
namespace RepeatFast.Chart.Seed

def frame (g : I → I) (m : Move) (x : C) := along g g g (axis m x)

def undo : Move → Move
  | .bca => .cab
  | .cab => .bca
  | m => m

theorem back (m : Move) (d : C) : axis m (axis (undo m) d) = d := by
  cases m <;> rfl

theorem samePoint (g : I → I) (m : Move) (j : I) :
    frame g m (j,j,j) = (g j,g j,g j) := by
  cases m <;> rfl

theorem trans (g : I → I) (m : Move) (x y : C) (h : shareAxis x y) :
    shareAxis (frame g m x) (frame g m y) := by
  rcases related m _ _ h with h|h|h
  · exact Or.inl (congrArg g h)
  · exact Or.inr (Or.inl (congrArg g h))
  exact Or.inr (Or.inr (congrArg g h))

theorem onto {g : I → I} (inj : Function.Injective g) (i : I) : ∃ j, g j = i := by
  apply Classical.byContradiction
  intro bad
  have bound : ((List.finRange 6).map g) ⊆ (List.finRange 6).erase i := by
    intro y hy
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hy
    exact (List.mem_erase_of_ne (show g j ≠ i from fun e => bad ⟨j,e⟩)).mpr (List.mem_finRange _)
  have nd : ((List.finRange 6).map g).Nodup := by
    apply List.pairwise_map.mpr
    apply (List.nodup_finRange 6).imp
    exact fun ne eq => ne (inj eq)
  have len := nd.length_le_of_subset bound
  rw [List.length_map,List.length_erase_of_mem (List.mem_finRange i),List.length_finRange] at len
  exact Nat.not_succ_le_self 5 len

theorem frame_onto {g : I → I} (inj : Function.Injective g) (m : Move) (d : C) :
    ∃ x, frame g m x = d := by
  obtain ⟨i,hi⟩ := onto inj d.1
  obtain ⟨j,hj⟩ := onto inj d.2.1
  obtain ⟨k,hk⟩ := onto inj d.2.2
  refine ⟨axis (undo m) (i,j,k),?_⟩
  rw [frame,back]
  exact Prod.ext hi (Prod.ext hj hk)

theorem frame_inj {g : I → I} (inj : Function.Injective g) (m : Move) :
    Function.Injective (frame g m) :=
  fun _ _ e => direct m (cart inj inj inj e)

def Clash (d e : C) := (d.1 = e.1 ∧ d.2.1 = e.2.1) ∨
    (d.1 = e.1 ∧ d.2.2 = e.2.2) ∨ (d.2.1 = e.2.1 ∧ d.2.2 = e.2.2)

theorem lift_clash (g : I → I) (m : Move) (d e : C) (h : Clash d e) :
    Clash (frame g m d) (frame g m e) := by
  cases m <;> simp [Clash,frame,axis,along] at h ⊢ <;> grind

variable {A : Type} [Add A] [Zero A] {B : Grid} {g : I → I} {m : Move}

structure Located (B : Grid) (A : Type) [Add A] [Zero A] : Prop
    extends Candidate B A, Latin B where
  diagonal : ∀ i, uses B 0 (i,i,i)
  maximal : ∀ i j, i ≠ j → score B i j ≤ score B 0 1
  prefixOK : prefixes B A

theorem no_clash (s : Located B A) (inj : Function.Injective g)
    {i j : U} {d e : C} (di : uses B i (frame g m d))
    (ej : uses B j (frame g m e)) (h : Clash d e) : d = e := by
  obtain ⟨k,hk⟩ := di
  obtain ⟨l,hl⟩ := ej
  have p := lift_clash g m d e h
  rw [← hk,← hl] at p
  apply frame_inj inj m
  rw [← hk,← hl]
  rcases p with ⟨x,y⟩|⟨x,y⟩|⟨x,y⟩
  · exact s.ab _ _ _ _ x y
  · exact s.ac _ _ _ _ x y
  exact s.bc _ _ _ _ x y

def Mapped (B : Grid) (i : U) (g : I → I) (m : Move) (ds : List C) :=
  ∀ d, d ∈ ds ↔ uses B i (frame g m d)

def diag : List C := (List.finRange 6).map fun x => (x,x,x)

theorem first (s : Located B A) (ig : Function.Injective g) (v : Move) :
    Mapped B 0 g v diag := by
  intro d
  constructor
  · intro h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    rw [samePoint]
    exact s.diagonal _
  rintro ⟨i,hi⟩
  obtain ⟨j,hj⟩ := onto ig (B 0 i).1
  obtain ⟨k,hk⟩ := s.diagonal (g j)
  have ki : k = i := perm (fun l => (B 0 l).1) (s.axes 0).1 ((congrArg Prod.fst hk).trans hj)
  subst k
  have e := frame_inj ig v ((samePoint g v j).trans (hk.symm.trans hi))
  exact List.mem_map.mpr ⟨j,List.mem_finRange j,e⟩

theorem mapped_row (s : Located B A) (ig : Function.Injective g) (v : Move) (i : U) :
    ∃ y z : I → I, Function.Injective y ∧ Function.Injective z ∧
      (∀ x, legal x (y x) (z x)) ∧
      Mapped B i g v ((List.finRange 6).map (fun x => (x,y x,z x))) := by
  let D : I → C := fun j => Classical.choose (frame_onto ig v (B i j))
  have link (j) : frame g v (D j) = B i j := Classical.choose_spec (frame_onto ig v (B i j))
  have sep (j k) (h : shareAxis (D j) (D k)) : j = k := by
    have e := trans g v _ _ h
    rw [link,link] at e
    rcases e with e|e|e
    · exact perm (fun l => (B i l).1) (s.axes i).1 e
    · exact perm (fun l => (B i l).2.1) (s.axes i).2.1 e
    exact perm (fun l => (B i l).2.2) (s.axes i).2.2 e
  have fi : Function.Injective (fun j => (D j).1) := fun _ _ e => sep _ _ (Or.inl e)
  let j := fun x => Classical.choose (onto fi x)
  have xx (x) : (D (j x)).1 = x := Classical.choose_spec (onto fi x)
  have ji : Function.Injective j := fun a b e =>
    (xx a).symm.trans ((congrArg (fun z => (D z).1) e).trans (xx b))
  let y := fun x => (D (j x)).2.1
  let z := fun x => (D (j x)).2.2
  have key (x) : D (j x) = (x,y x,z x) := Prod.ext (xx x) rfl
  have h (x) : B i (j x) = frame g v (x,y x,z x) := by rw [← link, key]
  refine ⟨y,z,fun _ _ e => ji (sep _ _ (Or.inr (Or.inl e))),
    fun _ _ e => ji (sep _ _ (Or.inr (Or.inr e))),?_,?_⟩
  · intro x
    have hit : uses B i (frame g v (x,y x,z x)) := ⟨j x,h x⟩
    have triangle (u) : uses B 0 (frame g v (u,u,u)) :=
      (first s ig v _).mp (List.mem_map.mpr ⟨u,List.mem_finRange _,rfl⟩)
    have ab := no_clash s ig hit (triangle x)
    have bc := no_clash s ig hit (triangle (y x))
    simp [Clash,legal] at ab bc ⊢
    grind
  intro d
  constructor
  · intro hd
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hd
    exact ⟨j _,h _⟩
  rintro ⟨l,hl⟩
  obtain ⟨x,rfl⟩ := onto ji l
  exact List.mem_map.mpr ⟨x,List.mem_finRange x,frame_inj ig v ((h x).symm.trans hl)⟩

end RepeatFast.Chart.Seed
end
-- === END W30RepeatBasis.lean ===
-- === BEGIN W30RepeatScore.lean ===
section
namespace RepeatFast.Chart.Seed

def amount (ds es : List C) := (ds.filter es.contains).length

theorem mapped_count {A : Type} [Add A] [Zero A] {B : Grid} {g : I → I} {m : Move}
    {ds es : List C} {u v : U} (s : Located B A) (ig : Function.Injective g)
    (nd : ds.Nodup) (d : Mapped B u g m ds) (e : Mapped B v g m es) :
    amount ds es = score B u v := by
  let rs := (List.finRange 6).filter fun j => (deckOf B v).contains (B u j)
  let ls := ds.filter es.contains
  have lnd : ls.Nodup := List.Pairwise.sublist List.filter_sublist nd
  have rnd : rs.Nodup := List.Pairwise.sublist List.filter_sublist (List.nodup_finRange 6)
  have left : (ls.map (frame g m)).Nodup := by
    apply List.pairwise_map.mpr
    apply lnd.imp
    exact fun ne eq => ne (frame_inj ig m eq)
  have right : (rs.map (B u)).Nodup := by
    apply List.pairwise_map.mpr
    apply rnd.imp
    intro j k ne eq
    exact ne (perm (fun i => (B u i).1) (s.axes u).1 (congrArg Prod.fst eq))
  have eq (t : C) : t ∈ ls.map (frame g m) ↔ t ∈ rs.map (B u) := by
    constructor
    · intro h
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
      obtain ⟨xd,xe⟩ := List.mem_filter.mp hx
      obtain ⟨j,hj⟩ := (d _).mp xd
      refine List.mem_map.mpr ⟨j,List.mem_filter.mpr ⟨List.mem_finRange _,?_⟩,hj⟩
      rw [hj]
      exact List.contains_iff_mem.mpr (deck_uses.mpr ((e _).mp (List.contains_iff_mem.mp xe)))
    intro h
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    obtain ⟨x,hx⟩ := frame_onto ig m (B u j)
    have hit := deck_uses.mp (List.contains_iff_mem.mp (List.mem_filter.mp hj).2)
    refine List.mem_map.mpr ⟨x,List.mem_filter.mpr ⟨(d _).mpr ⟨j,hx.symm⟩,?_⟩,hx⟩
    exact List.contains_iff_mem.mpr ((e _).mpr (hx.symm ▸ hit))
  have length := Nat.le_antisymm
    (left.length_le_of_subset (fun {_} ht => (eq _).mp ht))
    (right.length_le_of_subset (fun {_} ht => (eq _).mpr ht))
  rw [List.length_map,List.length_map] at length
  exact length

def compatibleCell (x y : C) :=
  (x == y) ||
   (!((x.1 == y.1) && (x.2.1 == y.2.1)) &&
    !((x.1 == y.1) && (x.2.2 == y.2.2)) &&
    !((x.2.1 == y.2.1) && (x.2.2 == y.2.2)))

def adjacent (k : Nat) (ds es : List C) : Bool :=
  decide (amount ds es ≤ k) && ds.all fun d => es.all fun e => compatibleCell d e

theorem near {A : Type} [Add A] [Zero A] {B : Grid} {g : I → I} {m : Move}
    {ds es : List C} {u v : U} (s : Located B A) (ig : Function.Injective g)
    (nd : ds.Nodup) (d : Mapped B u g m ds) (e : Mapped B v g m es) (ne : u ≠ v) :
    adjacent (score B 0 1) ds es = true := by
  unfold adjacent
  rw [Bool.and_eq_true, decide_eq_true_eq,mapped_count s ig nd d e]
  refine ⟨s.maximal _ _ ne,List.all_eq_true.mpr ?_⟩
  intro x hx
  apply List.all_eq_true.mpr
  intro y hy
  have bound := no_clash s ig ((d _).mp hx) ((e _).mp hy)
  by_cases eq : x = y
  · simp [compatibleCell,eq]
  have hh : ¬Clash x y := fun h => eq (bound h)
  simp only [Clash] at hh
  simp [compatibleCell,eq]
  grind

def candidates := tails (List.finRange 6) (List.finRange 6) (List.finRange 6)
def neighbours (p : List C) :=
  candidates.filter fun ds => adjacent (amount diag p) ds diag && adjacent (amount diag p) ds p

theorem all_mapped {A : Type} [Add A] [Zero A] {B : Grid} {g : I → I} {m : Move}
    {p : List C} (s : Located B A) (ig : Function.Injective g)
    (hp : Mapped B 1 g m p) (i : U) (ne : i ≠ 0) (ne' : i ≠ 1) :
    ∃ ds ∈ neighbours p, ds.Nodup ∧ Mapped B i g m ds := by
  obtain ⟨y,z,iy,iz,h,matchRow⟩ := mapped_row s ig m i
  have nd : ((List.finRange 6).map (fun x => (x,y x,z x))).Nodup := by
    apply List.pairwise_map.mpr
    apply (List.nodup_finRange 6).imp
    exact fun ne e => ne (congrArg Prod.fst e)
  have dg : diag.Nodup := by decide
  refine ⟨_,List.mem_filter.mpr ⟨?_,?_⟩,nd,matchRow⟩
  · exact complete y z iy iz h _ _ _ (List.nodup_finRange 6)
      (fun _ _ => List.mem_finRange _) (fun _ _ => List.mem_finRange _)
  have hf := first s ig m
  rw [mapped_count s ig dg hf hp, Bool.and_eq_true]
  exact ⟨near s ig nd matchRow hf ne,near s ig nd matchRow hp ne'⟩

end RepeatFast.Chart.Seed
end
-- === END W30RepeatScore.lean ===
-- === BEGIN W30RepeatShape.lean ===
section
namespace RepeatFast.Chart.Seed

abbrev Rows := U → List C

def pack (p a b c : List C) (i : U) :=
  match i.val with
  | 0 => diag
  | 1 => p
  | 2 => a
  | 3 => b
  | _ => c

def compatible (k : Nat) (a b c : List C) :=
  adjacent k a b && adjacent k a c && adjacent k b c

/-- All proper submatchings must pass the same integer rank test as the
full array. The permitted change of coordinates is common to all 30 cells. -/
def survives (R : Rows) (A : Type) [Add A] [Zero A] :=
  ∃ g : I → I, ∃ m : Move, Function.Injective g ∧
    ∀ D : Grid, (∀ i j, ∃ k, ∃ x ∈ R k, D i j = frame g m x) → viable D A

def slim (R : Rows) :=
  (∀ x, ∃ i, x ∉ R i) ∧
  ∀ x y, (∃ a, ∀ k, k ≠ a → x ∈ R k) →
    (∃ a, ∀ k, k ≠ a → y ∈ R k) → x = y

structure Relabelling (R : Rows) (D : Grid) where
  cell : C → C
  one : ∀ x y, cell x = cell y → x = y
  clash : ∀ x y, shareAxis x y → shareAxis (cell x) (cell y)
  order : U → U
  inj : ∀ i j, order i = order j → i = j
  onto : ∀ u, ∃ i, order i = u
  forward : ∀ i j, cell (D i j) ∈ R (order i)
  backward : ∀ i d, d ∈ R (order i) → ∃ k, cell (D i k) = d

def Sheet (L : Catalogue) (A : Type) [Add A] [Zero A] (p : List C) :=
  ∀ a ∈ neighbours p, ∀ b ∈ neighbours p, ∀ c ∈ neighbours p,
    compatible (amount diag p) a b c → slim (pack p a b c) →
    survives (pack p a b c) A →
    ∃ n, showEntry n ∈ L ∧ Nonempty (Relabelling (pack p a b c) (unpack n))

variable {A : Type} [Add A] [Zero A] {B : Grid} {R : Rows}
    {g : I → I} {m : Move} {D : Grid}

theorem restore (ig : Function.Injective g) (matchR : ∀ i, Mapped B i g m (R i))
    (r : Relabelling R D) : Nonempty (Similar B D) := by
  refine ⟨⟨frame g m ∘ r.cell,?_,?_,r.order,r.inj,r.onto,?_,?_⟩⟩
  · intro x y e
    exact r.one _ _ (frame_inj ig m e)
  · intro x y h
    exact trans _ _ _ _ (r.clash _ _ h)
  · intro i j
    exact (matchR _ _).mp (r.forward _ _)
  intro i j
  obtain ⟨x,hx⟩ := frame_onto ig m (B (r.order i) j)
  obtain ⟨k,hk⟩ := r.backward i x ((matchR _ _).mpr ⟨j,hx.symm⟩)
  exact ⟨k,(congrArg (frame g m) hk).trans hx⟩

theorem check_slim (s : Located B A) (ig : Function.Injective g)
    (matchR : ∀ i, Mapped B i g m (R i)) : slim R := by
  constructor
  · intro x
    obtain ⟨i,hi⟩ := s.missing (frame g m x)
    exact ⟨i,fun h => hi ((matchR _ _).mp h)⟩
  rintro x y ⟨a,ha⟩ ⟨b,hb⟩
  exact frame_inj ig m (s.single _ _ ⟨a,fun k ne => (matchR _ _).mp (ha k ne)⟩
    ⟨b,fun k ne => (matchR _ _).mp (hb k ne)⟩)

theorem rank_test (s : Located B A) (ig : Function.Injective g)
    (matchR : ∀ i, Mapped B i g m (R i)) : survives R A := by
  refine ⟨g,m,ig,?_⟩
  intro D usable
  apply s.prefixOK
  intro i j
  obtain ⟨k,x,hx,eq⟩ := usable i j
  obtain ⟨l,hl⟩ := (matchR k x).mp hx
  exact ⟨k,l,eq.trans hl.symm⟩

theorem six {L : Catalogue} (h : ∀ p ∈ bases, Sheet L A p) : Lookup L A := by
  intro B s
  obtain ⟨p,hp,g,m,ig,mapP⟩ := two s
  have mp : Mapped B 1 g m p := mapP
  have s : Located B A :=
    ⟨s.toCandidate, s.toLatin, fun i => ⟨i,s.diagonal i⟩, s.maximal, s.prefixOK⟩
  obtain ⟨a,ha,na,ma⟩ := all_mapped s ig mp 2 (by decide) (by decide)
  obtain ⟨b,hb,nb,mb⟩ := all_mapped s ig mp 3 (by decide) (by decide)
  obtain ⟨c,hc,_,mc⟩ := all_mapped s ig mp 4 (by decide) (by decide)
  have all (i : U) : Mapped B i g m (pack p a b c i) := by
    have e : ∀ i : U, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by decide
    rcases e i with rfl|rfl|rfl|rfl|rfl
    · exact first s ig m
    · exact mp
    · exact ma
    · exact mb
    exact mc
  have adj : compatible (amount diag p) a b c := by
    rw [mapped_count s ig (show diag.Nodup by decide) (first s ig m) mp]
    unfold compatible
    rw [Bool.and_eq_true,Bool.and_eq_true]
    exact ⟨⟨near s ig na ma mb (by decide),near s ig na ma mc (by decide)⟩,
      near s ig nb mb mc (by decide)⟩
  obtain ⟨n,hn,⟨r⟩⟩ := h _ hp a ha b hb c hc adj (check_slim s ig all) (rank_test s ig all)
  exact ⟨n,hn,restore ig all r⟩

end RepeatFast.Chart.Seed
end
-- === END W30RepeatShape.lean ===
-- === BEGIN W30RepeatShift.lean ===
section
namespace RepeatFast.Chart.Seed

def shuffle (x y z : I → Key) : Key → Key := Sum.elim x (Sum.elim y z)

def shift (g : I → I) : Move → Key → Key
  | .abc => shuffle (a ∘ g) (b ∘ g) (c ∘ g)
  | .acb => shuffle (a ∘ g) (c ∘ g) (b ∘ g)
  | .bac => shuffle (b ∘ g) (a ∘ g) (c ∘ g)
  | .bca => shuffle (c ∘ g) (a ∘ g) (b ∘ g)
  | .cab => shuffle (b ∘ g) (c ∘ g) (a ∘ g)
  | .cba => shuffle (c ∘ g) (b ∘ g) (a ∘ g)

variable {g : I → I} {m : Move}

theorem shift_one (ig : Function.Injective g) (v : Move) :
    Function.Injective (shift g v) := by
  have iff (x y) : g x = g y ↔ x = y := ⟨fun e => ig e,congrArg g⟩
  intro x y e
  cases v <;> rcases x with x|x|x <;> rcases y with y|y|y <;>
    simp [shift,shuffle,a,b,c,iff] at e ⊢ <;> exact e

theorem shift_on (ig : Function.Injective g) (v : Move) (key : Key) :
    ∃ x, shift g v x = key := by
  rcases key with i|i|i <;> obtain ⟨x,rfl⟩ := onto ig i <;> cases v <;>
    first | exact ⟨a x,rfl⟩ | exact ⟨b x,rfl⟩ | exact ⟨c x,rfl⟩

theorem related_row (ig : Function.Injective g) (v : Move) (d : C) (k : Key) :
    relation (frame g v d) (shift g v k) = relation d k := by
  have iff (x y) : g x = g y ↔ x = y := ⟨fun e => ig e,congrArg g⟩
  cases v <;> rcases k with k|k|k <;>
    simp [relation,unit,shift,shuffle,frame,axis,along,a,b,c,iff]

def liftTerm (g : I → I) (m : Move) (r : Term) : Term := (r.1,frame g m r.2)

theorem related_sum (ig : Function.Injective g) (v : Move) (xs : List Term) (k : Key) :
    sumTerms (xs.map (liftTerm g v)) (shift g v k) = sumTerms xs k := by
  induction xs with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.map_cons,liftTerm,sumTerms,combine,scale,related_row ig,ih]

theorem related_gap (ig : Function.Injective g) (v : Move) (x y k : Key) :
    diff (shift g v x) (shift g v y) (shift g v k) = diff x y k := by
  have iff (x y) : shift g v x = shift g v y ↔ x = y :=
    ⟨fun e => shift_one ig v e,congrArg _⟩
  simp [diff,unit,iff]

theorem shifted {B : Grid} {xs : List Term} {x y : Key} {n : Int} (ig : Function.Injective g)
    (hn : n ≠ 0) (h : ∀ t ∈ xs, ∃ i j, B i j = frame g m t.2)
    (eq : sumTerms xs = scale n (diff x y)) : ¬nonzero B (shift g m x) (shift g m y) := by
  refine certificate (xs:=xs.map (liftTerm g m)) hn ?_ ?_
  · intro t ht
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ht
    exact h _ hr
  funext k
  obtain ⟨i,rfl⟩ := shift_on ig m k
  rw [related_sum ig,eq,scale,scale,related_gap ig]

end RepeatFast.Chart.Seed
end
-- === END W30RepeatShift.lean ===
-- === BEGIN W30RepeatTight.lean ===
section
namespace RepeatFast.Chart.Seed

def allowed (k : Nat) (x : C) (ys : List C) :=
  (!ys.contains x || decide (0 < k)) && ys.all (compatibleCell x)
def next (k : Nat) (x : C) (ys : List C) := if ys.contains x then k-1 else k

theorem step (k : Nat) (x : C) (xs ys : List C) :
    adjacent k (x::xs) ys = (allowed k x ys && adjacent (next k x ys) xs ys) := by
  apply Bool.eq_iff_iff.mpr
  cases h : ys.contains x <;>
    simp only [adjacent,amount,List.filter_cons,h,List.all_cons,allowed,next,
      Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] <;>
    simp <;> grind

def smart (p : List C) : List I → List I → List I → Nat → Nat → List (List C)
  | [], _, _, _, _ => [[]]
  | x::xs, ys, zs, a, b => ys.flatMap fun y => zs.flatMap fun z =>
      let t := (x,y,z)
      if legal x y z && allowed a t diag && allowed b t p then
        (smart p xs (ys.erase y) (zs.erase z) (next a t diag) (next b t p)).map (t :: ·)
      else []

theorem smart_iff (p ds : List C) (xs ys zs : List I) (a b : Nat) :
    ds ∈ smart p xs ys zs a b ↔ ds ∈ tails xs ys zs ∧ adjacent a ds diag ∧ adjacent b ds p := by
  induction xs generalizing ys zs ds a b with
  | nil =>
    cases ds <;> simp [smart,tails,adjacent,amount]
  | cons x xs ih =>
    constructor
    · intro mem
      rw [smart] at mem
      obtain ⟨y,hy,m⟩ := List.mem_flatMap.mp mem
      obtain ⟨z,hz,n⟩ := List.mem_flatMap.mp m
      dsimp only at n
      split at n
      · rename_i yes
        simp only [Bool.and_eq_true] at yes
        obtain ⟨us,hu,rfl⟩ := List.mem_map.mp n
        obtain ⟨ht,hd,hp⟩ := (ih _ _ _ _ _).mp hu
        refine ⟨?_,?_,?_⟩
        · rw [tails]
          refine List.mem_flatMap.mpr ⟨y,hy,List.mem_flatMap.mpr ⟨z,hz,?_⟩⟩
          rw [if_pos yes.1.1]
          exact List.mem_map.mpr ⟨us,ht,rfl⟩
        · rw [step,Bool.and_eq_true]
          exact ⟨yes.1.2,hd⟩
        rw [step,Bool.and_eq_true]
        exact ⟨yes.2,hp⟩
      simp at n
    rintro ⟨mem,d,p'⟩
    rw [tails] at mem
    obtain ⟨y,hy,m⟩ := List.mem_flatMap.mp mem
    obtain ⟨z,hz,n⟩ := List.mem_flatMap.mp m
    split at n
    · rename_i yes
      obtain ⟨us,hu,rfl⟩ := List.mem_map.mp n
      rw [step,Bool.and_eq_true] at d p'
      rw [smart]
      refine List.mem_flatMap.mpr ⟨y,hy,List.mem_flatMap.mpr ⟨z,hz,?_⟩⟩
      dsimp only
      rw [if_pos (by simp only [yes,d.1,p'.1,Bool.and_self])]
      exact List.mem_map.mpr ⟨us,(ih _ _ _ _ _).mpr ⟨hu,d.2,p'.2⟩,rfl⟩
    simp at n

def roster (p : List C) :=
  smart p (List.finRange 6) (List.finRange 6) (List.finRange 6) (amount diag p) (amount diag p)

theorem recognised (p ds : List C) : ds ∈ roster p ↔ ds ∈ neighbours p := by
  unfold roster neighbours candidates
  rw [smart_iff,List.mem_filter,Bool.and_eq_true]

end RepeatFast.Chart.Seed
end
-- === END W30RepeatTight.lean ===
-- === BEGIN W30RepeatCount.lean ===
section
namespace RepeatFast.Chart.Seed

def total {α : Type} (xs : List α) (f : α → Nat) :=
  xs.foldr (fun x t => f x + t) 0

theorem add_flat {α β : Type} (xs : List α) (f : α → List β) (g : α → Nat)
    (e : ∀ a, (f a).length = g a) :
    (xs.flatMap f).length = total xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,e,ih]
    rfl

def cost (p : List C) : List I → List I → List I → Nat → Nat → Nat
  | [], _, _, _, _ => 1
  | x::xs, ys, zs, a, b => total ys fun y => total zs fun z =>
      let t := (x,y,z)
      if legal x y z && allowed a t diag && allowed b t p then
        cost p xs (ys.erase y) (zs.erase z) (next a t diag) (next b t p)
      else 0

theorem length_smart (p : List C) (xs ys zs : List I) (a b : Nat) :
    (smart p xs ys zs a b).length = cost p xs ys zs a b := by
  induction xs generalizing ys zs a b with
  | nil => rfl
  | cons x xs ih =>
    rw [smart,cost]
    refine add_flat _ _ _ (fun y => add_flat _ _ _ (fun z => ?_))
    dsimp only
    split
    · rw [List.length_map,ih]
    rfl

def pop (p : List C) :=
  cost p (List.finRange 6) (List.finRange 6) (List.finRange 6) (amount diag p) (amount diag p)

theorem sizes (p : List C) : (roster p).length = pop p := length_smart _ _ _ _ _ _

def initial (p : List C) (y z : I) :=
  let r := List.finRange 6
  let a := amount diag p
  let t := ((0 : I),y,z)
  if legal 0 y z && allowed a t diag && allowed a t p then
    cost p [1,2,3,4,5] (r.erase y) (r.erase z) (next a t diag) (next a t p)
  else 0

def partialSum (p : List C) (y : I) := total (List.finRange 6) (initial p y)
theorem sum_six (p : List C) :
    pop p = partialSum p 0 + (partialSum p 1 + (partialSum p 2 +
      (partialSum p 3 + (partialSum p 4 + (partialSum p 5 + 0))))) := by
  unfold pop
  rw [show List.finRange 6 = [0,1,2,3,4,5] by decide]
  rfl

theorem sum_row (p : List C) (y : I) :
    partialSum p y = initial p y 0 + (initial p y 1 + (initial p y 2 +
      (initial p y 3 + (initial p y 4 + (initial p y 5 + 0))))) := by
  unfold partialSum
  rw [show List.finRange 6 = [0,1,2,3,4,5] by decide]
  rfl

end RepeatFast.Chart.Seed
end
-- === END W30RepeatCount.lean ===
-- === BEGIN W30RepeatLocal.lean ===
section
namespace RepeatFast.Chart.Seed
variable {A : Type} [Add A] [Zero A] {B : Grid} {p : Key → A} {g : I → I} {m : Move}

theorem phase_shift (w : Bits A) (p : Key → A) (g : I → I) (v : Move) (d : C) :
    parity (w.val ∘ p ∘ shift g v) (triple d) = parity (w.val ∘ p) (triple (frame g v d)) := by
  cases v <;> simp [triple,parity,shift,shuffle,frame,axis,along,a,b,c,
    Bool.xor_left_comm,Bool.xor_comm]

omit [Add A] [Zero A] in
theorem untied_shift (u : ∀ n, untied B p (select n)) (ig : Function.Injective g)
    (v : Move) (r : Nat) : untied B p (shift g v ∘ select r) := by
  have law (n : Nat) : untied B p (select n ∘ g) :=
    fun _ _ ne e => u _ _ _ (fun t => ne (ig t)) e
  cases r with
  | zero => cases v <;> first | exact law 0 | exact law 1 | exact law 2
  | succ r => cases r with
    | zero => cases v <;> first | exact law 0 | exact law 1 | exact law 2
    | succ r => cases v <;> first | exact law 0 | exact law 1 | exact law 2

theorem tie_shift (w : Bits A) (u : ∀ n, untied B p (select n)) (ig : Function.Injective g)
    {xs : List C} (sub : ∀ e ∈ xs, ∃ i j, B i j = frame g m e)
    (t : Tie) (ok : t.test xs) : parity (w.val ∘ p ∘ shift g m) t.cols = true := by
  simp only [Tie.test,Bool.and_eq_true,bne_iff_ne] at ok
  obtain ⟨⟨⟨different,nonzero⟩,good⟩,test⟩ := ok
  have gap : w.val (p (shift g m (select t.axis t.i))) ≠
      w.val (p (shift g m (select t.axis t.j))) := by
    intro eq
    have forced := untied_shift u ig m t.axis _ _ different (w.injective eq)
    refine shifted (xs:=t.terms) (m:=m) (x:=select t.axis t.i) (y:=select t.axis t.j) ig
      nonzero ?_ ?_ forced
    · intro v hv
      exact sub _ (List.contains_iff_mem.mp (List.all_eq_true.mp good _ hv))
    funext i
    exact eq_of_beq (List.all_eq_true.mp test _ (allKeys i))
  simp [Tie.cols,parity]
  exact gap

theorem blocked_shift (w : Bits A) (ig : Function.Injective g)
    {xs : List C} (sub : ∀ e ∈ xs, ∃ i j, B i j = frame g m e)
    (t : Packet) (ok : t.test xs) : ¬viable B A := by
  rintro ⟨f,h,v,y,z⟩
  have unt (n) : untied B f (select n) := by
    cases n with
    | zero => exact v
    | succ n => cases n with
      | zero => exact y
      | succ n => exact z
  let F := w.val ∘ f ∘ shift g m
  have sum (ts : List Tie) (tested : ∀ a ∈ ts, a.test xs) :
      parity F (ts.flatMap Tie.cols) = decide (ts.length % 2 = 1) := by
    induction ts with
    | nil => rfl
    | cons a as ih =>
      have one : parity F a.cols = true := tie_shift w unt ig sub _ (tested _ (by simp))
      rw [List.flatMap_cons,parity_join,one,ih (fun b hb => tested b (List.mem_cons_of_mem _ hb)),
        List.length_cons]
      apply Bool.eq_iff_iff.mpr
      simp
      omega
  have van (ds : List C) (good : ∀ d ∈ ds, d ∈ xs) :
      parity F (ds.flatMap triple) = false := by
    induction ds with
    | nil => rfl
    | cons d ds ih =>
      have one : parity F (triple d) = false := by
        unfold F
        rw [phase_shift]
        obtain ⟨i,j,hij⟩ := sub d (good _ (by simp))
        have r := even w h [frame g m d] (by
          intro x hx
          rw [List.mem_singleton.mp hx]
          exact ⟨i,j,hij⟩)
        simpa using r
      rw [List.flatMap_cons,parity_join,one,ih (fun b hb => good b (List.mem_cons_of_mem _ hb))]
      rfl
  simp only [Packet.test,Bool.and_eq_true,beq_iff_eq,List.isEmpty_iff] at ok
  obtain ⟨⟨⟨o,a⟩,eq⟩,pairs⟩ := ok
  have e := simple F (t.ties.flatMap Tie.cols ++ t.equations.flatMap triple)
  rw [pairs,parity,parity_join,sum _ (List.all_eq_true.mp a),
    van _ (fun e he => List.contains_iff_mem.mp (List.all_eq_true.mp eq _ he)),o] at e
  contradiction

theorem obstruction {R : Rows} {xs : List C} (w : Bits A) (fit : xs.length ≤ 30)
    (ne : xs ≠ []) (sub : ∀ d ∈ xs, ∃ i, d ∈ R i)
    {bs : List Bundle} (h : xs ∈ blocked bs) : ¬survives R A := by
  obtain ⟨b,_,hb⟩ := List.mem_flatMap.mp h
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hb
  obtain ⟨d,hd⟩ := List.exists_mem_of_ne_nil _ ne
  rintro ⟨g,m,ig,ok⟩
  let slot (u : U) (i : I) := (j.1[6*u.val+i.val]?).getD d
  let D : Grid := fun u i => frame g m (slot u i)
  have valid (u i) : slot u i ∈ j.1 := by
    unfold slot
    cases e : j.1[6*u.val+i.val]? with
    | none => exact hd
    | some d => exact List.mem_of_getElem? e
  have v : viable D A := by
    apply ok
    intro u i
    obtain ⟨k,hk⟩ := sub _ (valid u i)
    exact ⟨k,slot u i,hk,rfl⟩
  refine blocked_shift (m:=m) (xs:=j.1) w ig ?_ j.2 (List.all_eq_true.mp b.property _ hj) v
  intro e he
  obtain ⟨n,hn,rfl⟩ := List.mem_iff_getElem.mp he
  refine ⟨⟨n/6,by omega⟩,⟨n%6,by omega⟩,?_⟩
  change frame g m ((j.1[6*(n/6)+n%6]?).getD d) = _
  rw [show 6*(n/6)+n%6 = n by omega,List.getElem?_eq_getElem hn]
  rfl

end RepeatFast.Chart.Seed
end
-- === END W30RepeatLocal.lean ===
-- === BEGIN W30RepeatMotion.lean ===
section
namespace RepeatFast.Chart.Seed

structure Motion where
  cell : C → C
  col : Key → Key
  one : Function.Injective col
  on : ∀ x, ∃ y, col y = x
  row : ∀ d k, relation (cell d) (col k) = relation d k
  axes : ∀ n, ∃ j, ∃ f : I → I, Function.Injective f ∧
    ∀ i, col (select n i) = select j (f i)
  xor : ∀ f d, parity (f ∘ col) (triple d) = parity f (triple (cell d))

namespace Motion

def chain (p q : Motion) : Motion where
  cell := p.cell ∘ q.cell
  col := p.col ∘ q.col
  one := fun _ _ e => q.one (p.one e)
  on := by
    intro x
    obtain ⟨y,hy⟩ := p.on x
    obtain ⟨z,hz⟩ := q.on y
    exact ⟨z,(congrArg p.col hz).trans hy⟩
  row := by
    intro d k
    exact (p.row _ _).trans (q.row _ _)
  axes := by
    intro n
    obtain ⟨j,f,fi,fe⟩ := q.axes n
    obtain ⟨k,g,gi,ge⟩ := p.axes j
    exact ⟨k,g ∘ f,fun _ _ e => fi (gi e),fun i => (congrArg p.col (fe i)).trans (ge _)⟩
  xor := fun f d => (q.xor (f ∘ p.col) d).trans (p.xor f _)

def common (g : I → I) (ig : Function.Injective g) (m : Move) : Motion where
  cell := frame g m
  col := shift g m
  one := shift_one ig m
  on := shift_on ig m
  row := related_row ig m
  axes := by
    intro n
    cases n with
    | zero => cases m <;> first
      | exact ⟨0,g,ig,fun _ => rfl⟩
      | exact ⟨1,g,ig,fun _ => rfl⟩
      | exact ⟨2,g,ig,fun _ => rfl⟩
    | succ n => cases n with
      | zero => cases m <;> first
        | exact ⟨0,g,ig,fun _ => rfl⟩
        | exact ⟨1,g,ig,fun _ => rfl⟩
        | exact ⟨2,g,ig,fun _ => rfl⟩
      | succ n => cases m <;> first
        | exact ⟨0,g,ig,fun _ => rfl⟩
        | exact ⟨1,g,ig,fun _ => rfl⟩
        | exact ⟨2,g,ig,fun _ => rfl⟩
  xor := by
    intro f d
    cases m <;> simp [triple,parity,shift,shuffle,frame,axis,along,a,b,c,Bool.xor_left_comm,
      Bool.xor_comm]

def independent (x y z : I → I) (ix : Function.Injective x)
    (iy : Function.Injective y) (iz : Function.Injective z) : Motion where
  cell := along x y z
  col := shuffle (a ∘ x) (b ∘ y) (c ∘ z)
  one := by
    intro j k e
    rcases j with i|i|i <;> rcases k with k|k|k <;>
      simp [shuffle,a,b,c] at e ⊢
    · exact ix e
    · exact iy e
    exact iz e
  on := by
    rintro (i|i|i)
    · obtain ⟨j,rfl⟩ := onto ix i
      exact ⟨a j,rfl⟩
    · obtain ⟨j,rfl⟩ := onto iy i
      exact ⟨b j,rfl⟩
    obtain ⟨j,rfl⟩ := onto iz i
    exact ⟨c j,rfl⟩
  row := by
    have f (i j) : x i = x j ↔ i = j := ⟨fun e => ix e,congrArg x⟩
    have g (i j) : y i = y j ↔ i = j := ⟨fun e => iy e,congrArg y⟩
    have h (i j) : z i = z j ↔ i = j := ⟨fun e => iz e,congrArg z⟩
    rintro d (i|i|i) <;> simp [relation,unit,shuffle,along,a,b,c,f,g,h]
  axes := by
    intro n
    cases n with
    | zero => exact ⟨0,x,ix,fun _ => rfl⟩
    | succ n => cases n with
      | zero => exact ⟨1,y,iy,fun _ => rfl⟩
      | succ n => exact ⟨2,z,iz,fun _ => rfl⟩
  xor := fun _ _ => rfl

theorem lift_sum (q : Motion) (xs : List Term) (k : Key) :
    sumTerms (xs.map (fun r => (r.1,q.cell r.2))) (q.col k) = sumTerms xs k := by
  induction xs with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.map_cons,sumTerms,combine,scale,q.row,ih]

theorem lift_gap (q : Motion) (x y k : Key) :
    diff (q.col x) (q.col y) (q.col k) = diff x y k := by
  have iff (x y) : q.col x = q.col y ↔ x = y := ⟨fun e => q.one e,congrArg _⟩
  simp [diff,unit,iff]

theorem transports (q : Motion) {B : Grid} {xs : List Term} {x y : Key} {n : Int}
    (hn : n ≠ 0) (h : ∀ t ∈ xs, ∃ i j, B i j = q.cell t.2)
    (eq : sumTerms xs = scale n (diff x y)) : ¬nonzero B (q.col x) (q.col y) := by
  refine certificate (xs:=xs.map (fun r => (r.1,q.cell r.2))) hn ?_ ?_
  · intro t ht
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ht
    exact h _ hr
  funext k
  obtain ⟨i,rfl⟩ := q.on k
  rw [lift_sum,eq,scale,scale,lift_gap]

end Motion
end RepeatFast.Chart.Seed
end
-- === END W30RepeatMotion.lean ===
-- === BEGIN W30RepeatWide.lean ===
section
namespace RepeatFast.Chart.Seed.Motion
variable {A : Type} [Add A] [Zero A] {B : Grid} {p : Key → A}

omit [Add A] [Zero A] in
theorem carried (u : ∀ n, untied B p (select n)) (q : Motion) (r : Nat) :
    untied B p (q.col ∘ select r) := by
  obtain ⟨j,f,fi,eq⟩ := q.axes r
  intro i k ne e
  simp only [Function.comp_apply,eq] at e ⊢
  exact u j _ _ (fun h => ne (fi h)) e

theorem tie_shift (w : Bits A) (u : ∀ n, untied B p (select n)) (q : Motion)
    {xs : List C} (sub : ∀ e ∈ xs, ∃ i j, B i j = q.cell e)
    (t : Tie) (ok : t.test xs) : parity (w.val ∘ p ∘ q.col) t.cols = true := by
  simp only [Tie.test,Bool.and_eq_true,bne_iff_ne] at ok
  obtain ⟨⟨⟨different,nonzero⟩,good⟩,test⟩ := ok
  have gap : w.val (p (q.col (select t.axis t.i))) ≠
      w.val (p (q.col (select t.axis t.j))) := by
    intro eq
    have forced := carried u q t.axis _ _ different (w.injective eq)
    refine transports q (xs:=t.terms) (x:=select t.axis t.i) (y:=select t.axis t.j)
      nonzero ?_ ?_ forced
    · intro v hv
      exact sub _ (List.contains_iff_mem.mp (List.all_eq_true.mp good _ hv))
    funext i
    exact eq_of_beq (List.all_eq_true.mp test _ (allKeys i))
  simp [Tie.cols,parity]
  exact gap

theorem blocked_shift (w : Bits A) (q : Motion)
    {xs : List C} (sub : ∀ e ∈ xs, ∃ i j, B i j = q.cell e)
    (t : Packet) (ok : t.test xs) : ¬viable B A := by
  rintro ⟨f,h,v,y,z⟩
  have unt (n) : untied B f (select n) := by
    cases n with
    | zero => exact v
    | succ n => cases n with
      | zero => exact y
      | succ n => exact z
  let F := w.val ∘ f ∘ q.col
  have sum (ts : List Tie) (tested : ∀ a ∈ ts, a.test xs) :
      parity F (ts.flatMap Tie.cols) = decide (ts.length % 2 = 1) := by
    induction ts with
    | nil => rfl
    | cons a as ih =>
      have one : parity F a.cols = true := tie_shift w unt q sub _ (tested _ (by simp))
      rw [List.flatMap_cons,parity_join,one,ih (fun b hb => tested b (List.mem_cons_of_mem _ hb)),
        List.length_cons]
      apply Bool.eq_iff_iff.mpr
      simp
      omega
  have van (ds : List C) (good : ∀ d ∈ ds, d ∈ xs) :
      parity F (ds.flatMap triple) = false := by
    induction ds with
    | nil => rfl
    | cons d ds ih =>
      have one : parity F (triple d) = false := by
        unfold F
        change parity ((w.val ∘ f) ∘ q.col) (triple d) = false
        rw [q.xor]
        obtain ⟨i,j,hij⟩ := sub d (good _ (by simp))
        have r := even w h [q.cell d] (by
          intro x hx
          rw [List.mem_singleton.mp hx]
          exact ⟨i,j,hij⟩)
        simpa using r
      rw [List.flatMap_cons,parity_join,one,ih (fun b hb => good b (List.mem_cons_of_mem _ hb))]
      rfl
  simp only [Packet.test,Bool.and_eq_true,beq_iff_eq,List.isEmpty_iff] at ok
  obtain ⟨⟨⟨o,a⟩,eq⟩,pairs⟩ := ok
  have e := simple F (t.ties.flatMap Tie.cols ++ t.equations.flatMap triple)
  rw [pairs,parity,parity_join,sum _ (List.all_eq_true.mp a),
    van _ (fun e he => List.contains_iff_mem.mp (List.all_eq_true.mp eq _ he)),o] at e
  contradiction

theorem obstruction {R : Rows} {xs : List C} (w : Bits A) (fit : xs.length ≤ 30)
    (ne : xs ≠ []) (q : Motion) (sub : ∀ d ∈ xs, ∃ i, q.cell d ∈ R i)
    {bs : List Bundle} (h : xs ∈ blocked bs) : ¬survives R A := by
  obtain ⟨b,_,hb⟩ := List.mem_flatMap.mp h
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hb
  obtain ⟨d,hd⟩ := List.exists_mem_of_ne_nil _ ne
  rintro ⟨g,m,ig,ok⟩
  let slot (u : U) (i : I) := (j.1[6*u.val+i.val]?).getD d
  let r := (common g ig m).chain q
  let D : Grid := fun u i => r.cell (slot u i)
  have valid (u i) : slot u i ∈ j.1 := by
    unfold slot
    cases e : j.1[6*u.val+i.val]? with
    | none => exact hd
    | some d => exact List.mem_of_getElem? e
  have v : viable D A := by
    apply ok
    intro u i
    obtain ⟨k,hk⟩ := sub _ (valid u i)
    exact ⟨k,q.cell (slot u i),hk,rfl⟩
  refine blocked_shift (xs:=j.1) w r ?_ j.2 (List.all_eq_true.mp b.property _ hj) v
  intro e he
  obtain ⟨n,hn,rfl⟩ := List.mem_iff_getElem.mp he
  refine ⟨⟨n/6,by omega⟩,⟨n%6,by omega⟩,?_⟩
  change r.cell ((j.1[6*(n/6)+n%6]?).getD d) = _
  rw [show 6*(n/6)+n%6 = n by omega,List.getElem?_eq_getElem hn]
  rfl

end RepeatFast.Chart.Seed.Motion
end
-- === END W30RepeatWide.lean ===
-- === BEGIN W30RepeatTransfer_NoSceneSlice.lean ===
section
namespace OMA.S_g_gasca_maeztu_7.ClusterCharge.Repeated.Label
abbrev H := ℝ × ZMod 2
end OMA.S_g_gasca_maeztu_7.ClusterCharge.Repeated.Label

namespace OMA.S_g_gasca_maeztu_7.ClusterCharge.Repeated.Picture
open Finset
open scoped Classical
abbrev U := Fin 5
abbrev I := Fin 6
abbrev C := I × I × I
abbrev M := U ⊕ I
abbrev Grid := U → I → C

def agree (c d : C) : Prop := c.1 = d.1 ∨ c.2.1 = d.2.1 ∨ c.2.2 = d.2.2

def occurs (B : Grid) (i : U) (c : C) : Prop := ∃ j, B i j = c

def heavy (B : Grid) (c : C) : Prop := ∃ i, ∀ k, k ≠ i → occurs B k c

/-- Only the additive equation in this assertion still quantifies over the reals. -/
structure Scene (B : Grid) (H : M → C → Prop) : Prop where
  perms : ∀ i, (∀ z, ∃ j, (B i j).1 = z) ∧
    (∀ z, ∃ j, (B i j).2.1 = z) ∧ (∀ z, ∃ j, (B i j).2.2 = z)
  labels : ∃ a b c : I → Label.H, Function.Injective a ∧ Function.Injective b ∧
    Function.Injective c ∧ ∀ i j, a (B i j).1 + b (B i j).2.1 + c (B i j).2.2 = 0
  cover : ∀ i w, w ≠ .inl i → ∃ j, H w (B i j)
  miss : ∀ i j, ¬ H (.inl i) (B i j)
  shared : ∀ i j k l, i ≠ k → B i j = B k l → ∃ a, H (.inl a) (B i j)
  simple : ∀ i j d, H (.inl i) d → H (.inl j) d → i = j
  clash : ∀ w d e, H w d → H w e → agree d e → d = e
  pair : ∀ w z d e, w ≠ z → H w d → H w e → H z d → H z e → d = e
  unique : ∀ d e, heavy B d → heavy B e → d = e
  start : ∃ i j k l, i ≠ k ∧ B i j = B k l

def NoScene : Prop := ∀ B H, Scene B H → False

theorem distinct {B : Grid} {H} (s : Scene B H) (i k : U) (ne : i ≠ k) :
    ∃ c, occurs B i c ∧ ¬occurs B k c := by
  obtain ⟨j,hj⟩ := s.cover i (.inl k) (fun e => ne (Sum.inl.inj e).symm)
  refine ⟨B i j,⟨j,rfl⟩,?_⟩
  rintro ⟨l,el⟩
  exact s.miss k l (el.symm ▸ hj)

end OMA.S_g_gasca_maeztu_7.ClusterCharge.Repeated.Picture

namespace RepeatFast.Chart

open Finset
open OMA.S_g_gasca_maeztu_7.ClusterCharge.Repeated
open scoped Classical
noncomputable section

def value (v : Key → ℝ) (r : Expr) : ℝ := ∑ k, (r k : ℝ) * v k

theorem unit_value (v : Key → ℝ) (x : Key) : value v (unit x) = v x := by
  simp [value, unit, ite_mul]

theorem diff_value (v : Key → ℝ) (x y : Key) :
    value v (diff x y) = v x - v y := by
  have val : value v (diff x y) = value v (unit x) - value v (unit y) := by
    unfold value diff
    simp only [Int.cast_sub,sub_mul,sum_sub_distrib]
  rw [val,unit_value,unit_value]

theorem item_value (v : Key → ℝ) (z : C) :
    value v (relation z) = v (a z.1) + v (b z.2.1) + v (c z.2.2) := by
  have val : value v (relation z) =
      value v (unit (a z.1)) + value v (unit (b z.2.1)) + value v (unit (c z.2.2)) := by
    unfold value relation
    simp only [Int.cast_add,add_mul,sum_add_distrib]
  rw [val,unit_value,unit_value,unit_value]

theorem eval_rule {B : Grid} (v : Key → ℝ) (hv : phaseOK B v) :
    Evaluator B (fun r => value v r = 0) where
  null := by simp [value]
  item := fun i j => (item_value _ _).trans (hv i j)
  clear := by
    intro i p r pi pv
    have step : value v (kill i p r) =
        (p i : ℝ) * value v r - (r i : ℝ) * value v p := by
      unfold value kill
      simp only [Int.cast_sub,Int.cast_mul,sub_mul,mul_assoc,sum_sub_distrib,mul_sum]
    have nz : (p i : ℝ) ≠ 0 := by exact_mod_cast pi
    rw [step,pv,mul_zero,sub_zero,mul_eq_zero]
    exact or_iff_right nz

variable {B : Grid} {H : M → C → Prop}

theorem combinatorics (s : Picture.Scene B H) : Facts B H :=
  ⟨s.cover,s.miss,s.shared,s.simple,s.clash,s.pair⟩

theorem to_candidate (s : Picture.Scene B H) : Candidate B (ZMod 2) := by
  refine ⟨?_,s.perms,Picture.distinct s,(combinatorics s).absent,s.unique,s.start⟩
  obtain ⟨x,y,z,ix,iy,iz,tot⟩ := s.labels
  let f : Key → Label.H := Sum.elim x (Sum.elim y z)
  let v := fun k => (f k).1
  let g := fun k => (f k).2
  have vf : phaseOK B v := fun i j => congrArg Prod.fst (tot i j)
  have gf : phaseOK B g := fun i j => congrArg Prod.snd (tot i j)
  have inj (e : I → Key) (ag : Function.Injective (fun i => f (e i))) :
      axisSep (fun r => value v r = 0) g e := by
    intro i j eq h
    rw [diff_value,sub_eq_zero] at h
    exact ag (Prod.ext h eq)
  exact reduce_phase (eval_rule v vf) g gf (inj a ix) (inj b iy) (inj c iz)

end
end RepeatFast.Chart

namespace RepeatFast.Chart

open OMA.S_g_gasca_maeztu_7.ClusterCharge.Repeated
variable {B : Grid} {H : M → C → Prop}

theorem scene_raw (s : Picture.Scene B H) : Raw B H Label.H :=
  ⟨combinatorics s,s.labels,s.perms,s.unique,s.start⟩

theorem raw_scene (s : Raw B H Label.H) : Picture.Scene B H :=
  ⟨s.axes,s.labels,s.cover,s.miss,s.shared,s.simple,s.clash,s.pair,s.single,s.start⟩

theorem all_prefixes (s : Picture.Scene B H) : prefixes B (ZMod 2) := by
  intro D sub
  obtain ⟨x,y,z,ix,iy,iz,tot⟩ := s.labels
  let f : Key → Label.H := Sum.elim x (Sum.elim y z)
  let v := fun k => (f k).1
  let g := fun k => (f k).2
  have live : phaseOK D f := by
    intro i j
    obtain ⟨k,l,e⟩ := sub i j
    rw [e]
    exact tot k l
  have vf : phaseOK D v := fun i j => congrArg Prod.fst (live i j)
  have gf : phaseOK D g := fun i j => congrArg Prod.snd (live i j)
  have inj (e : I → Key) (ag : Function.Injective (fun i => f (e i))) :
      axisSep (fun r => value v r = 0) g e := by
    intro i j eq h
    rw [diff_value,sub_eq_zero] at h
    exact ag (Prod.ext h eq)
  exact reduce_phase (eval_rule v vf) g gf (inj a ix) (inj b iy) (inj c iz)

theorem anchored_seed (s : Picture.Scene B H) :
    ∃ D G, Starting D (ZMod 2) ∧ Facts D G := by
  obtain ⟨D,G,raw,anc,_⟩ := align (scene_raw s)
  have sc := raw_scene raw
  have cand := to_candidate sc
  have lat := labelLatin raw (fun _ _ _ e => add_left_cancel e) (fun _ _ _ e => add_right_cancel e)
  exact ⟨D,G,⟨cand,anc,lat,ceiling cand anc lat,all_prefixes sc⟩,raw.toFacts⟩

end RepeatFast.Chart
end
-- === END W30RepeatTransfer_NoSceneSlice.lean ===

-- === SECTION 3: Crossings Definitions ===
-- === BEGIN W30RepeatTiny.lean ===
section
namespace Crossings

set_option maxRecDepth 8192 in
abbrev U := Fin 5
set_option maxRecDepth 8192 in
abbrev I := Fin 6
set_option maxRecDepth 8192 in
abbrev C := I × I × I
set_option maxRecDepth 8192 in
abbrev Grid := U → I → C
set_option maxRecDepth 8192 in
abbrev Rows := U → List C

set_option maxRecDepth 8192 in
/-- A diagram is represented by five blocks of six entries. Each entry is a
six-bit octal pair, giving two coordinates, with the first coordinate implicit. -/
def oct (n : Nat) : I := ⟨(n % 8) % 6,Nat.mod_lt _ (by decide)⟩
set_option maxRecDepth 8192 in
def unpack (n : Nat) (u : U) (i : I) : C :=
  let x := n >>> (36 * u.val + 6 * i.val)
  (i, oct x, oct (x >>> 3))

set_option maxRecDepth 8192 in
def deckOf (B : Grid) (u : U) := (List.finRange 6).map (B u)

set_option maxRecDepth 8192 in
def index (x : C) : Nat := x.1.val * 36 + x.2.1.val * 6 + x.2.2.val

set_option maxRecDepth 8192 in
def insert (x : C) : List C → List C
  | [] => [x]
  | y::ys => if index x ≤ index y then x::y::ys else y :: insert x ys

set_option maxRecDepth 8192 in
def ordered (xs : List C) := xs.foldr insert []

set_option maxRecDepth 8192 in
def cells (n : Nat) := ordered (((List.finRange 5).flatMap (deckOf (unpack n))).eraseDups)

set_option maxRecDepth 8192 in
def legal (x y z : I) : Bool :=
  (x == y && y == z) || (x != y && y != z && x != z)

set_option maxRecDepth 8192 in
def diag : List C := (List.finRange 6).map fun x => (x,x,x)
set_option maxRecDepth 8192 in
def amount (ds es : List C) := (ds.filter es.contains).length

set_option maxRecDepth 8192 in
def compatibleCell (x y : C) :=
  (x == y) ||
   (!((x.1 == y.1) && (x.2.1 == y.2.1)) &&
    !((x.1 == y.1) && (x.2.2 == y.2.2)) &&
    !((x.2.1 == y.2.1) && (x.2.2 == y.2.2)))

set_option maxRecDepth 8192 in
def adjacent (k : Nat) (ds es : List C) : Bool :=
  decide (amount ds es ≤ k) && ds.all fun d => es.all fun e => compatibleCell d e

set_option maxRecDepth 8192 in
def allowed (k : Nat) (x : C) (ys : List C) :=
  (!ys.contains x || decide (0 < k)) && ys.all (compatibleCell x)
set_option maxRecDepth 8192 in
def next (k : Nat) (x : C) (ys : List C) := if ys.contains x then k-1 else k

set_option maxRecDepth 8192 in
def smart (p : List C) : List I → List I → List I → Nat → Nat → List (List C)
  | [], _, _, _, _ => [[]]
  | x::xs, ys, zs, a, b => ys.flatMap fun y => zs.flatMap fun z =>
      let t := (x,y,z)
      if legal x y z && allowed a t diag && allowed b t p then
        (smart p xs (ys.erase y) (zs.erase z) (next a t diag) (next b t p)).map (t :: ·)
      else []

set_option maxRecDepth 8192 in
def roster (p : List C) :=
  smart p (List.finRange 6) (List.finRange 6) (List.finRange 6) (amount diag p) (amount diag p)

set_option maxRecDepth 8192 in
def pack (p a b c : List C) (i : U) :=
  match i.val with
  | 0 => diag
  | 1 => p
  | 2 => a
  | 3 => b
  | _ => c

set_option maxRecDepth 8192 in
def compatible (k : Nat) (a b c : List C) :=
  adjacent k a b && adjacent k a c && adjacent k b c

set_option maxRecDepth 8192 in
def slim (R : Rows) :=
  (∀ x, ∃ i, x ∉ R i) ∧
  ∀ x y, (∃ a, ∀ k, k ≠ a → x ∈ R k) →
    (∃ a, ∀ k, k ≠ a → y ∈ R k) → x = y

inductive Move where
  | abc | acb | bac | bca | cab | cba

set_option maxRecDepth 8192 in
def axis : Move → C → C
  | .abc, x => x
  | .acb, (i,j,k) => (i,k,j)
  | .bac, (i,j,k) => (j,i,k)
  | .bca, (i,j,k) => (j,k,i)
  | .cab, (i,j,k) => (k,i,j)
  | .cba, (i,j,k) => (k,j,i)

set_option maxRecDepth 8192 in
def rename (m : Move) (x y z : I → I) (t : C) : C :=
  let r := axis m t
  (x r.1,y r.2.1,z r.2.2)

set_option maxRecDepth 8192 in
def contains (R : Rows) (n : Nat) :=
  (cells n).length ≤ 30 ∧ cells n ≠ [] ∧ ∃ m x y z, Function.Injective x ∧
    Function.Injective y ∧ Function.Injective z ∧
    ∀ t ∈ cells n, ∃ i, rename m x y z t ∈ R i

set_option maxRecDepth 8192 in
def relabels (R : Rows) (n : Nat) :=
  ∃ m x y z, Function.Injective x ∧ Function.Injective y ∧ Function.Injective z ∧
    ∃ p : U → U, Function.Injective p ∧ (∀ i, ∃ j, p j = i) ∧
    (∀ i j, rename m x y z (unpack n i j) ∈ R (p i)) ∧
    ∀ i t, t ∈ R (p i) → ∃ j, rename m x y z (unpack n i j) = t

set_option maxRecDepth 8192 in
/-- For each initial pair, test the three further rows. Either the resulting
array includes a forbidden subarray, or it is isomorphic to an accepted one. -/
def Covered (ps : List (List C)) (bad good : List Nat) :=
  ∀ p ∈ ps, ∀ a ∈ roster p, ∀ b ∈ roster p, ∀ c ∈ roster p,
    compatible (amount diag p) a b c → slim (pack p a b c) →
    (∃ n ∈ bad, contains (pack p a b c) n) ∨ ∃ n ∈ good, relabels (pack p a b c) n

set_option maxRecDepth 8192 in
def bases : List (List C) := [
[(0,0,0),(1,1,1),(2,2,2),(3,4,5),(4,5,3),(5,3,4)],
[(0,0,0),(1,1,1),(2,3,4),(3,2,5),(4,5,2),(5,4,3)],
[(0,0,0),(1,1,1),(2,3,4),(3,2,5),(4,5,3),(5,4,2)],
[(0,0,0),(1,2,3),(2,1,4),(3,4,5),(4,5,1),(5,3,2)],
[(0,0,0),(1,2,3),(2,3,1),(3,4,5),(4,5,2),(5,1,4)],
[(0,0,0),(1,2,3),(2,3,4),(3,4,5),(4,5,1),(5,1,2)]]

set_option maxRecDepth 8192 in
-- `bad`, `good`, and `Question` are bound per-leaf from the leaf's sliced tables below.
def bad : List Nat := []
def good : List Nat := []
def Question : Prop := Covered bases bad good
end Crossings
end
-- === END W30RepeatTiny.lean ===

-- === SECTION 4b: RepeatCrossingsBridge (leaf-local helpers) ===
namespace RepeatCrossingsBridge

open RepeatLattice RepeatSeeds

set_option maxRecDepth 8192 in
def toMove (m : Nat) : Crossings.Move :=
  match m with
  | 0 => .abc | 1 => .acb | 2 => .bac | 3 => .bca | 4 => .cab | _ => .cba

set_option maxRecDepth 8192 in
def toFin6 (n : Nat) : Crossings.I := ⟨n % 6, Nat.mod_lt _ (by decide)⟩
set_option maxRecDepth 8192 in
def toFin5 (n : Nat) : Crossings.U := ⟨n % 5, Nat.mod_lt _ (by decide)⟩

set_option maxRecDepth 8192 in
def toPermFun (f : Nat → Nat) : Crossings.I → Crossings.I :=
  fun i => toFin6 (f i.val)

set_option maxRecDepth 8192 in
def decodeRow (c : Nat) : List Crossings.C :=
  (List.finRange 6).map fun i => (i, toFin6 (rowY c i.val), toFin6 (rowZ c i.val))

set_option maxRecDepth 8192 in
theorem seedCodes_eq_bases : seedCodes.map decodeRow = Crossings.bases := by decide
set_option maxRecDepth 8192 in
theorem decodeRow_diag : decodeRow diagCode = Crossings.diag := by decide

set_option maxRecDepth 8192 in
theorem toPermFun_injective {f : Nat → Nat} (hp : isPerm6 f = true) :
    Function.Injective (toPermFun f) := by
  intro a b hab
  have hlt_a : f a.val < 6 := isPerm6_lt hp a.val a.isLt
  have hlt_b : f b.val < 6 := isPerm6_lt hp b.val b.isLt
  have hval : (toPermFun f a).val = (toPermFun f b).val := congrArg Fin.val hab
  simp only [toPermFun, toFin6, Nat.mod_eq_of_lt hlt_a, Nat.mod_eq_of_lt hlt_b] at hval
  exact Fin.ext (isPerm6_inj hp a.val b.val a.isLt b.isLt hval)

set_option maxRecDepth 8192 in
theorem oct6_eq_crossings_oct (n : Nat) : oct6 n = (Crossings.oct n).val := rfl

set_option maxRecDepth 8192 in
theorem insert_mem (x : Crossings.C) (xs : List Crossings.C) (y : Crossings.C) :
    y ∈ Crossings.insert x xs ↔ y = x ∨ y ∈ xs := by
  induction xs with
  | nil => simp [Crossings.insert]
  | cons z zs ih =>
    simp only [Crossings.insert]
    split
    · simp
    · simp [ih, or_left_comm]

set_option maxRecDepth 8192 in
theorem ordered_mem (xs : List Crossings.C) (y : Crossings.C) :
    y ∈ Crossings.ordered xs ↔ y ∈ xs := by
  induction xs with
  | nil => simp [Crossings.ordered]
  | cons z zs ih =>
    simp only [Crossings.ordered, List.foldr_cons, insert_mem]
    simp only [Crossings.ordered] at ih
    rw [ih, List.mem_cons]

set_option maxRecDepth 8192 in
theorem cells_unpack_exists (n : Nat) (t : Crossings.C) (ht : t ∈ Crossings.cells n) :
    ∃ u : Crossings.U, ∃ i : Crossings.I, Crossings.unpack n u i = t := by
  simp only [Crossings.cells] at ht
  have hmem := List.mem_eraseDups.mp ((ordered_mem _ t).mp ht)
  simp only [List.mem_flatMap, Crossings.deckOf, List.mem_map, List.mem_finRange, true_and] at hmem
  exact hmem

end RepeatCrossingsBridge

-- === SECTION 4: Memory-Lean Remapped Tables (S0b_H1_H1_OMA) ===
namespace Leaf_S0b_H1_H1_OMA
noncomputable section
open RepeatLattice RepeatSeeds RepeatFast RepeatFast.Chart

def certA   (e : Nat) : Nat := e &&& 0xfffffffff
def certKi  (e : Nat) : Nat := (e >>> 36) &&& 3
def certIdx (e : Nat) : Nat := (e >>> 38) &&& 0xfff
def certPm  (e : Nat) : Nat := (e >>> 50) &&& 0x7fff
def certW   (e : Nat) : Nat := e >>> 65

def s3SeedAt_b0 (i : Nat) : Nat :=
  match i with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | _ => 0

def s3SeedAt_b1 (i : Nat) : Nat :=
  match i with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | _ => 0

def s3SeedAt_b2 (i : Nat) : Nat :=
  match i with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | _ => 0

def s3SeedAt_b3 (i : Nat) : Nat :=
  match i with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | _ => 0

def s3SeedAt_b4 (i : Nat) : Nat :=
  match i with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | _ => 0

def s3SeedAt (i : Nat) : Nat :=
  if i < 39 then
    if i < 16 then
      if i < 8 then
        s3SeedAt_b0 (i - 0)
      else
        s3SeedAt_b1 (i - 8)
    else
      if i < 24 then
        s3SeedAt_b2 (i - 16)
      else
        if i < 32 then
          s3SeedAt_b3 (i - 24)
        else
          s3SeedAt_b4 (i - 32)
  else 0

def s3ICodeAt_b0 (i : Nat) : Nat :=
  match i with
  | 0 => 0x51d8ab240
  | 1 => 0x52b361680
  | 2 => 0xb6444b680
  | 3 => 0x52994b680
  | 4 => 0x46436b680
  | 5 => 0xb64283611
  | 6 => 0x32a943611
  | 7 => 0xb6408b611
  | _ => 0

def s3ICodeAt_b1 (i : Nat) : Nat :=
  match i with
  | 0 => 0x12a94b611
  | 1 => 0x2a416b611
  | 2 => 0xa436b611
  | 3 => 0xb646c8091
  | 4 => 0x31d82b091
  | 5 => 0x32b160691
  | 6 => 0x12b360691
  | 7 => 0x22416b691
  | _ => 0

def s3ICodeAt_b2 (i : Nat) : Nat :=
  match i with
  | 0 => 0x10896b691
  | 1 => 0xb4380c691
  | 2 => 0x52a343819
  | 3 => 0x32a543819
  | 4 => 0xb53284819
  | 5 => 0x2ab544819
  | 6 => 0xab54c819
  | 7 => 0x50b168899
  | _ => 0

def s3ICodeAt_b3 (i : Nat) : Nat :=
  match i with
  | 0 => 0x313168899
  | 1 => 0x113368899
  | 2 => 0x528343899
  | 3 => 0x328543899
  | 4 => 0x12854b899
  | 5 => 0xb53204899
  | 6 => 0xb4b404899
  | 7 => 0x42b344899
  | _ => 0

def s3ICodeAt_b4 (i : Nat) : Nat :=
  match i with
  | 0 => 0x22b544899
  | 1 => 0x42b14c899
  | 2 => 0x40bb05899
  | 3 => 0x213b05899
  | 4 => 0x52a2250d9
  | 5 => 0x3280a54d9
  | 6 => 0x50280dad9
  | _ => 0

def s3ICodeAt (i : Nat) : Nat :=
  if i < 39 then
    if i < 16 then
      if i < 8 then
        s3ICodeAt_b0 (i - 0)
      else
        s3ICodeAt_b1 (i - 8)
    else
      if i < 24 then
        s3ICodeAt_b2 (i - 16)
      else
        if i < 32 then
          s3ICodeAt_b3 (i - 24)
        else
          s3ICodeAt_b4 (i - 32)
  else 0

def s4SeedAt_b0 (i : Nat) : Nat :=
  match i with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | _ => 0

def s4SeedAt_b1 (i : Nat) : Nat :=
  match i with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | _ => 0

def s4SeedAt_b2 (i : Nat) : Nat :=
  match i with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | _ => 0

def s4SeedAt_b3 (i : Nat) : Nat :=
  match i with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | _ => 0

def s4SeedAt_b4 (i : Nat) : Nat :=
  match i with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | _ => 0

def s4SeedAt_b5 (i : Nat) : Nat :=
  match i with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | _ => 0

def s4SeedAt_b6 (i : Nat) : Nat :=
  match i with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | _ => 0

def s4SeedAt_b7 (i : Nat) : Nat :=
  match i with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | _ => 0

def s4SeedAt_b8 (i : Nat) : Nat :=
  match i with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | _ => 0

def s4SeedAt_b9 (i : Nat) : Nat :=
  match i with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | _ => 0

def s4SeedAt_b10 (i : Nat) : Nat :=
  match i with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | _ => 0

def s4SeedAt_b11 (i : Nat) : Nat :=
  match i with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | _ => 0

def s4SeedAt_b12 (i : Nat) : Nat :=
  match i with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | _ => 0

def s4SeedAt_b13 (i : Nat) : Nat :=
  match i with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | _ => 0

def s4SeedAt_b14 (i : Nat) : Nat :=
  match i with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | _ => 0

def s4SeedAt_b15 (i : Nat) : Nat :=
  match i with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | _ => 0

def s4SeedAt_b16 (i : Nat) : Nat :=
  match i with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | _ => 0

def s4SeedAt_b17 (i : Nat) : Nat :=
  match i with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | _ => 0

def s4SeedAt_b18 (i : Nat) : Nat :=
  match i with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | _ => 0

def s4SeedAt_b19 (i : Nat) : Nat :=
  match i with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | _ => 0

def s4SeedAt_b20 (i : Nat) : Nat :=
  match i with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | _ => 0

def s4SeedAt_b21 (i : Nat) : Nat :=
  match i with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | _ => 0

def s4SeedAt_b22 (i : Nat) : Nat :=
  match i with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | _ => 0

def s4SeedAt_b23 (i : Nat) : Nat :=
  match i with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | _ => 0

def s4SeedAt_b24 (i : Nat) : Nat :=
  match i with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | _ => 0

def s4SeedAt_b25 (i : Nat) : Nat :=
  match i with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | _ => 0

def s4SeedAt_b26 (i : Nat) : Nat :=
  match i with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | _ => 0

def s4SeedAt_b27 (i : Nat) : Nat :=
  match i with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | _ => 0

def s4SeedAt_b28 (i : Nat) : Nat :=
  match i with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | _ => 0

def s4SeedAt_b29 (i : Nat) : Nat :=
  match i with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | _ => 0

def s4SeedAt_b30 (i : Nat) : Nat :=
  match i with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | _ => 0

def s4SeedAt_b31 (i : Nat) : Nat :=
  match i with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | _ => 0

def s4SeedAt_b32 (i : Nat) : Nat :=
  match i with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | _ => 0

def s4SeedAt_b33 (i : Nat) : Nat :=
  match i with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | _ => 0

def s4SeedAt_b34 (i : Nat) : Nat :=
  match i with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | _ => 0

def s4SeedAt (i : Nat) : Nat :=
  if i < 276 then
    if i < 136 then
      if i < 64 then
        if i < 32 then
          if i < 16 then
            if i < 8 then
              s4SeedAt_b0 (i - 0)
            else
              s4SeedAt_b1 (i - 8)
          else
            if i < 24 then
              s4SeedAt_b2 (i - 16)
            else
              s4SeedAt_b3 (i - 24)
        else
          if i < 48 then
            if i < 40 then
              s4SeedAt_b4 (i - 32)
            else
              s4SeedAt_b5 (i - 40)
          else
            if i < 56 then
              s4SeedAt_b6 (i - 48)
            else
              s4SeedAt_b7 (i - 56)
      else
        if i < 96 then
          if i < 80 then
            if i < 72 then
              s4SeedAt_b8 (i - 64)
            else
              s4SeedAt_b9 (i - 72)
          else
            if i < 88 then
              s4SeedAt_b10 (i - 80)
            else
              s4SeedAt_b11 (i - 88)
        else
          if i < 112 then
            if i < 104 then
              s4SeedAt_b12 (i - 96)
            else
              s4SeedAt_b13 (i - 104)
          else
            if i < 120 then
              s4SeedAt_b14 (i - 112)
            else
              if i < 128 then
                s4SeedAt_b15 (i - 120)
              else
                s4SeedAt_b16 (i - 128)
    else
      if i < 208 then
        if i < 168 then
          if i < 152 then
            if i < 144 then
              s4SeedAt_b17 (i - 136)
            else
              s4SeedAt_b18 (i - 144)
          else
            if i < 160 then
              s4SeedAt_b19 (i - 152)
            else
              s4SeedAt_b20 (i - 160)
        else
          if i < 184 then
            if i < 176 then
              s4SeedAt_b21 (i - 168)
            else
              s4SeedAt_b22 (i - 176)
          else
            if i < 192 then
              s4SeedAt_b23 (i - 184)
            else
              if i < 200 then
                s4SeedAt_b24 (i - 192)
              else
                s4SeedAt_b25 (i - 200)
      else
        if i < 240 then
          if i < 224 then
            if i < 216 then
              s4SeedAt_b26 (i - 208)
            else
              s4SeedAt_b27 (i - 216)
          else
            if i < 232 then
              s4SeedAt_b28 (i - 224)
            else
              s4SeedAt_b29 (i - 232)
        else
          if i < 256 then
            if i < 248 then
              s4SeedAt_b30 (i - 240)
            else
              s4SeedAt_b31 (i - 248)
          else
            if i < 264 then
              s4SeedAt_b32 (i - 256)
            else
              if i < 272 then
                s4SeedAt_b33 (i - 264)
              else
                s4SeedAt_b34 (i - 272)
  else 0

def s4ICodeAt_b0 (i : Nat) : Nat :=
  match i with
  | 0 => 0xb4380c691
  | 1 => 0x52a343819
  | 2 => 0xb53284819
  | 3 => 0xb53204899
  | 4 => 0x51d8ab240
  | 5 => 0x51d8ab240
  | 6 => 0x51d8ab240
  | 7 => 0x51d8ab240
  | _ => 0

def s4ICodeAt_b1 (i : Nat) : Nat :=
  match i with
  | 0 => 0x51d8ab240
  | 1 => 0x51d8ab240
  | 2 => 0x51d8ab240
  | 3 => 0x51d8ab240
  | 4 => 0x51d8ab240
  | 5 => 0x51d8ab240
  | 6 => 0x51d8ab240
  | 7 => 0x51d8ab240
  | _ => 0

def s4ICodeAt_b2 (i : Nat) : Nat :=
  match i with
  | 0 => 0x51d8ab240
  | 1 => 0x51d8ab240
  | 2 => 0x51d8ab240
  | 3 => 0x51d8ab240
  | 4 => 0x51d8ab240
  | 5 => 0x51d8ab240
  | 6 => 0x51d8ab240
  | 7 => 0x52b361680
  | _ => 0

def s4ICodeAt_b3 (i : Nat) : Nat :=
  match i with
  | 0 => 0x52b361680
  | 1 => 0x52b361680
  | 2 => 0x52b361680
  | 3 => 0x52b361680
  | 4 => 0xb6444b680
  | 5 => 0xb6444b680
  | 6 => 0xb6444b680
  | 7 => 0xb6444b680
  | _ => 0

def s4ICodeAt_b4 (i : Nat) : Nat :=
  match i with
  | 0 => 0xb6444b680
  | 1 => 0xb6444b680
  | 2 => 0xb6444b680
  | 3 => 0xb6444b680
  | 4 => 0xb6444b680
  | 5 => 0xb6444b680
  | 6 => 0xb6444b680
  | 7 => 0xb6444b680
  | _ => 0

def s4ICodeAt_b5 (i : Nat) : Nat :=
  match i with
  | 0 => 0xb6444b680
  | 1 => 0xb6444b680
  | 2 => 0xb6444b680
  | 3 => 0xb6444b680
  | 4 => 0xb6444b680
  | 5 => 0xb6444b680
  | 6 => 0xb6444b680
  | 7 => 0xb6444b680
  | _ => 0

def s4ICodeAt_b6 (i : Nat) : Nat :=
  match i with
  | 0 => 0xb6444b680
  | 1 => 0xb6444b680
  | 2 => 0xb6444b680
  | 3 => 0xb6444b680
  | 4 => 0xb6444b680
  | 5 => 0xb6444b680
  | 6 => 0xb6444b680
  | 7 => 0xb6444b680
  | _ => 0

def s4ICodeAt_b7 (i : Nat) : Nat :=
  match i with
  | 0 => 0xb6444b680
  | 1 => 0xb6444b680
  | 2 => 0xb6444b680
  | 3 => 0xb6444b680
  | 4 => 0xb6444b680
  | 5 => 0xb6444b680
  | 6 => 0xb6444b680
  | 7 => 0xb6444b680
  | _ => 0

def s4ICodeAt_b8 (i : Nat) : Nat :=
  match i with
  | 0 => 0xb6444b680
  | 1 => 0xb6444b680
  | 2 => 0xb6444b680
  | 3 => 0xb6444b680
  | 4 => 0x52994b680
  | 5 => 0x52994b680
  | 6 => 0x52994b680
  | 7 => 0x52994b680
  | _ => 0

def s4ICodeAt_b9 (i : Nat) : Nat :=
  match i with
  | 0 => 0x52994b680
  | 1 => 0x52994b680
  | 2 => 0x52994b680
  | 3 => 0x52994b680
  | 4 => 0x52994b680
  | 5 => 0x52994b680
  | 6 => 0x52994b680
  | 7 => 0x52994b680
  | _ => 0

def s4ICodeAt_b10 (i : Nat) : Nat :=
  match i with
  | 0 => 0x52994b680
  | 1 => 0x52994b680
  | 2 => 0x46436b680
  | 3 => 0x46436b680
  | 4 => 0x46436b680
  | 5 => 0x46436b680
  | 6 => 0x46436b680
  | 7 => 0x46436b680
  | _ => 0

def s4ICodeAt_b11 (i : Nat) : Nat :=
  match i with
  | 0 => 0x46436b680
  | 1 => 0x46436b680
  | 2 => 0x46436b680
  | 3 => 0x46436b680
  | 4 => 0x46436b680
  | 5 => 0x46436b680
  | 6 => 0x46436b680
  | 7 => 0x46436b680
  | _ => 0

def s4ICodeAt_b12 (i : Nat) : Nat :=
  match i with
  | 0 => 0x46436b680
  | 1 => 0x46436b680
  | 2 => 0x46436b680
  | 3 => 0x46436b680
  | 4 => 0x46436b680
  | 5 => 0x46436b680
  | 6 => 0x46436b680
  | 7 => 0x46436b680
  | _ => 0

def s4ICodeAt_b13 (i : Nat) : Nat :=
  match i with
  | 0 => 0x46436b680
  | 1 => 0x46436b680
  | 2 => 0x46436b680
  | 3 => 0x46436b680
  | 4 => 0x46436b680
  | 5 => 0xb64283611
  | 6 => 0xb64283611
  | 7 => 0xb64283611
  | _ => 0

def s4ICodeAt_b14 (i : Nat) : Nat :=
  match i with
  | 0 => 0xb64283611
  | 1 => 0xb64283611
  | 2 => 0xb64283611
  | 3 => 0xb64283611
  | 4 => 0xb64283611
  | 5 => 0xb64283611
  | 6 => 0xb64283611
  | 7 => 0xb64283611
  | _ => 0

def s4ICodeAt_b15 (i : Nat) : Nat :=
  match i with
  | 0 => 0xb64283611
  | 1 => 0xb64283611
  | 2 => 0x32a943611
  | 3 => 0xb6408b611
  | 4 => 0xb6408b611
  | 5 => 0xb6408b611
  | 6 => 0xb6408b611
  | 7 => 0xb6408b611
  | _ => 0

def s4ICodeAt_b16 (i : Nat) : Nat :=
  match i with
  | 0 => 0xb6408b611
  | 1 => 0xb6408b611
  | 2 => 0xb6408b611
  | 3 => 0xb6408b611
  | 4 => 0xb6408b611
  | 5 => 0xb6408b611
  | 6 => 0xb6408b611
  | 7 => 0xb6408b611
  | _ => 0

def s4ICodeAt_b17 (i : Nat) : Nat :=
  match i with
  | 0 => 0xb6408b611
  | 1 => 0xb6408b611
  | 2 => 0xb6408b611
  | 3 => 0xb6408b611
  | 4 => 0xb6408b611
  | 5 => 0xb6408b611
  | 6 => 0xb6408b611
  | 7 => 0xb6408b611
  | _ => 0

def s4ICodeAt_b18 (i : Nat) : Nat :=
  match i with
  | 0 => 0xb6408b611
  | 1 => 0xb6408b611
  | 2 => 0xb6408b611
  | 3 => 0xb6408b611
  | 4 => 0xb6408b611
  | 5 => 0xb6408b611
  | 6 => 0x2a416b611
  | 7 => 0x2a416b611
  | _ => 0

def s4ICodeAt_b19 (i : Nat) : Nat :=
  match i with
  | 0 => 0x2a416b611
  | 1 => 0x2a416b611
  | 2 => 0xa436b611
  | 3 => 0xa436b611
  | 4 => 0xa436b611
  | 5 => 0xa436b611
  | 6 => 0xa436b611
  | 7 => 0xa436b611
  | _ => 0

def s4ICodeAt_b20 (i : Nat) : Nat :=
  match i with
  | 0 => 0x31d82b091
  | 1 => 0x31d82b091
  | 2 => 0x32b160691
  | 3 => 0x22416b691
  | 4 => 0x22416b691
  | 5 => 0x22416b691
  | 6 => 0x22416b691
  | 7 => 0x22416b691
  | _ => 0

def s4ICodeAt_b21 (i : Nat) : Nat :=
  match i with
  | 0 => 0x22416b691
  | 1 => 0x22416b691
  | 2 => 0x22416b691
  | 3 => 0x22416b691
  | 4 => 0x22416b691
  | 5 => 0xb4380c691
  | 6 => 0xb4380c691
  | 7 => 0xb4380c691
  | _ => 0

def s4ICodeAt_b22 (i : Nat) : Nat :=
  match i with
  | 0 => 0xb4380c691
  | 1 => 0xb4380c691
  | 2 => 0xb4380c691
  | 3 => 0xb4380c691
  | 4 => 0xb4380c691
  | 5 => 0xb4380c691
  | 6 => 0xb4380c691
  | 7 => 0xb4380c691
  | _ => 0

def s4ICodeAt_b23 (i : Nat) : Nat :=
  match i with
  | 0 => 0xb4380c691
  | 1 => 0xb4380c691
  | 2 => 0xb4380c691
  | 3 => 0xb4380c691
  | 4 => 0xb4380c691
  | 5 => 0xb4380c691
  | 6 => 0x52a343819
  | 7 => 0x52a343819
  | _ => 0

def s4ICodeAt_b24 (i : Nat) : Nat :=
  match i with
  | 0 => 0x52a343819
  | 1 => 0x52a343819
  | 2 => 0x32a543819
  | 3 => 0x32a543819
  | 4 => 0x32a543819
  | 5 => 0xb53284819
  | 6 => 0xb53284819
  | 7 => 0xb53284819
  | _ => 0

def s4ICodeAt_b25 (i : Nat) : Nat :=
  match i with
  | 0 => 0xb53284819
  | 1 => 0xb53284819
  | 2 => 0xb53284819
  | 3 => 0xb53284819
  | 4 => 0xb53284819
  | 5 => 0xb53284819
  | 6 => 0xb53284819
  | 7 => 0xb53284819
  | _ => 0

def s4ICodeAt_b26 (i : Nat) : Nat :=
  match i with
  | 0 => 0xb53284819
  | 1 => 0xb53284819
  | 2 => 0xb53284819
  | 3 => 0xb53284819
  | 4 => 0xb53284819
  | 5 => 0xb53284819
  | 6 => 0xb53284819
  | 7 => 0xb53284819
  | _ => 0

def s4ICodeAt_b27 (i : Nat) : Nat :=
  match i with
  | 0 => 0xb53284819
  | 1 => 0xb53284819
  | 2 => 0xb53284819
  | 3 => 0xb53284819
  | 4 => 0xb53284819
  | 5 => 0xb53284819
  | 6 => 0xb53284819
  | 7 => 0xb53284819
  | _ => 0

def s4ICodeAt_b28 (i : Nat) : Nat :=
  match i with
  | 0 => 0xb53284819
  | 1 => 0xb53284819
  | 2 => 0xb53284819
  | 3 => 0xb53284819
  | 4 => 0xb53284819
  | 5 => 0xb53284819
  | 6 => 0xb53284819
  | 7 => 0xb53284819
  | _ => 0

def s4ICodeAt_b29 (i : Nat) : Nat :=
  match i with
  | 0 => 0xb53284819
  | 1 => 0xb53284819
  | 2 => 0xb53284819
  | 3 => 0xb53284819
  | 4 => 0x2ab544819
  | 5 => 0x2ab544819
  | 6 => 0x2ab544819
  | 7 => 0xab54c819
  | _ => 0

def s4ICodeAt_b30 (i : Nat) : Nat :=
  match i with
  | 0 => 0xab54c819
  | 1 => 0x313168899
  | 2 => 0x313168899
  | 3 => 0x528343899
  | 4 => 0x328543899
  | 5 => 0x328543899
  | 6 => 0x328543899
  | 7 => 0x12854b899
  | _ => 0

def s4ICodeAt_b31 (i : Nat) : Nat :=
  match i with
  | 0 => 0x12854b899
  | 1 => 0x12854b899
  | 2 => 0x12854b899
  | 3 => 0x12854b899
  | 4 => 0x12854b899
  | 5 => 0x12854b899
  | 6 => 0xb53204899
  | 7 => 0xb53204899
  | _ => 0

def s4ICodeAt_b32 (i : Nat) : Nat :=
  match i with
  | 0 => 0xb53204899
  | 1 => 0xb53204899
  | 2 => 0xb53204899
  | 3 => 0xb53204899
  | 4 => 0xb53204899
  | 5 => 0xb53204899
  | 6 => 0xb53204899
  | 7 => 0xb53204899
  | _ => 0

def s4ICodeAt_b33 (i : Nat) : Nat :=
  match i with
  | 0 => 0xb53204899
  | 1 => 0xb53204899
  | 2 => 0xb53204899
  | 3 => 0xb53204899
  | 4 => 0xb53204899
  | 5 => 0xb53204899
  | 6 => 0xb53204899
  | 7 => 0xb53204899
  | _ => 0

def s4ICodeAt_b34 (i : Nat) : Nat :=
  match i with
  | 0 => 0xb53204899
  | 1 => 0xb53204899
  | 2 => 0xb53204899
  | 3 => 0x22b544899
  | _ => 0

def s4ICodeAt (i : Nat) : Nat :=
  if i < 276 then
    if i < 136 then
      if i < 64 then
        if i < 32 then
          if i < 16 then
            if i < 8 then
              s4ICodeAt_b0 (i - 0)
            else
              s4ICodeAt_b1 (i - 8)
          else
            if i < 24 then
              s4ICodeAt_b2 (i - 16)
            else
              s4ICodeAt_b3 (i - 24)
        else
          if i < 48 then
            if i < 40 then
              s4ICodeAt_b4 (i - 32)
            else
              s4ICodeAt_b5 (i - 40)
          else
            if i < 56 then
              s4ICodeAt_b6 (i - 48)
            else
              s4ICodeAt_b7 (i - 56)
      else
        if i < 96 then
          if i < 80 then
            if i < 72 then
              s4ICodeAt_b8 (i - 64)
            else
              s4ICodeAt_b9 (i - 72)
          else
            if i < 88 then
              s4ICodeAt_b10 (i - 80)
            else
              s4ICodeAt_b11 (i - 88)
        else
          if i < 112 then
            if i < 104 then
              s4ICodeAt_b12 (i - 96)
            else
              s4ICodeAt_b13 (i - 104)
          else
            if i < 120 then
              s4ICodeAt_b14 (i - 112)
            else
              if i < 128 then
                s4ICodeAt_b15 (i - 120)
              else
                s4ICodeAt_b16 (i - 128)
    else
      if i < 208 then
        if i < 168 then
          if i < 152 then
            if i < 144 then
              s4ICodeAt_b17 (i - 136)
            else
              s4ICodeAt_b18 (i - 144)
          else
            if i < 160 then
              s4ICodeAt_b19 (i - 152)
            else
              s4ICodeAt_b20 (i - 160)
        else
          if i < 184 then
            if i < 176 then
              s4ICodeAt_b21 (i - 168)
            else
              s4ICodeAt_b22 (i - 176)
          else
            if i < 192 then
              s4ICodeAt_b23 (i - 184)
            else
              if i < 200 then
                s4ICodeAt_b24 (i - 192)
              else
                s4ICodeAt_b25 (i - 200)
      else
        if i < 240 then
          if i < 224 then
            if i < 216 then
              s4ICodeAt_b26 (i - 208)
            else
              s4ICodeAt_b27 (i - 216)
          else
            if i < 232 then
              s4ICodeAt_b28 (i - 224)
            else
              s4ICodeAt_b29 (i - 232)
        else
          if i < 256 then
            if i < 248 then
              s4ICodeAt_b30 (i - 240)
            else
              s4ICodeAt_b31 (i - 248)
          else
            if i < 264 then
              s4ICodeAt_b32 (i - 256)
            else
              if i < 272 then
                s4ICodeAt_b33 (i - 264)
              else
                s4ICodeAt_b34 (i - 272)
  else 0

def s4JCodeAt_b0 (i : Nat) : Nat :=
  match i with
  | 0 => 0x2290a54dc
  | 1 => 0x50b2568b
  | 2 => 0x681425acc
  | 3 => 0x2a99580d4
  | 4 => 0xb426cc811
  | 5 => 0x68bb05811
  | 6 => 0x683b0d811
  | 7 => 0x8e835c091
  | _ => 0

def s4JCodeAt_b1 (i : Nat) : Nat :=
  match i with
  | 0 => 0x22416b691
  | 1 => 0x8e814c691
  | 2 => 0x2246c5a91
  | 3 => 0xb4889c0d1
  | 4 => 0x21d8ab111
  | 5 => 0x22a6e5111
  | 6 => 0x68b544a21
  | 7 => 0x50a6c5a21
  | _ => 0

def s4JCodeAt_b2 (i : Nat) : Nat :=
  match i with
  | 0 => 0xb4340c6a1
  | 1 => 0x213b056a1
  | 2 => 0x50b158aa1
  | 3 => 0x21315caa1
  | 4 => 0x52a3580e1
  | 5 => 0x62a3444e1
  | 6 => 0x60ab054e1
  | 7 => 0x51d08b829
  | _ => 0

def s4JCodeAt_b3 (i : Nat) : Nat :=
  match i with
  | 0 => 0x29d8044e9
  | 1 => 0x2906c4969
  | 2 => 0x8dd052a0c
  | 3 => 0x62b0a154c
  | 4 => 0x12a94b419
  | 5 => 0x8ea344419
  | 6 => 0x8cab05419
  | 7 => 0x283b25419
  | _ => 0

def s4JCodeAt_b4 (i : Nat) : Nat :=
  match i with
  | 0 => 0x293b05819
  | 1 => 0x50294ba19
  | 2 => 0x50a9680d9
  | 3 => 0x3289520d9
  | 4 => 0x40ab250d9
  | 5 => 0x32a1604d9
  | 6 => 0xa43684d9
  | 7 => 0x3029684d9
  | _ => 0

def s4JCodeAt_b5 (i : Nat) : Nat :=
  match i with
  | 0 => 0x22a9444d9
  | 1 => 0x32a8054d9
  | 2 => 0x88b254d9
  | 3 => 0x40a944ad9
  | 4 => 0x424285ad9
  | 5 => 0x5080a5ad9
  | 6 => 0x42a94b119
  | 7 => 0xab360519
  | _ => 0

def s4JCodeAt_b6 (i : Nat) : Nat :=
  match i with
  | 0 => 0xb4280b519
  | 1 => 0x2ab805519
  | 2 => 0x8e8285519
  | 3 => 0x293b20159
  | 4 => 0x3138a8159
  | 5 => 0x8c8b12159
  | 6 => 0x52a80b159
  | 7 => 0x1132a8959
  | _ => 0

def s4JCodeAt_b7 (i : Nat) : Nat :=
  match i with
  | 0 => 0x52808b959
  | 1 => 0x90b0b959
  | 2 => 0x402b0b959
  | 3 => 0x42b284959
  | 4 => 0x50a6c5a21
  | 5 => 0x213b056a1
  | 6 => 0x7023684e1
  | 7 => 0x50a6e8161
  | _ => 0

def s4JCodeAt_b8 (i : Nat) : Nat :=
  match i with
  | 0 => 0x2a86c4561
  | 1 => 0x2026e5529
  | 2 => 0x2906c4969
  | 3 => 0x1296e540a
  | 4 => 0x50294ba19
  | 5 => 0x51d08ba21
  | 6 => 0x50a6c5a21
  | 7 => 0x51d2a80e1
  | _ => 0

def s4JCodeAt_b9 (i : Nat) : Nat :=
  match i with
  | 0 => 0x602b0b561
  | 1 => 0xb646c140a
  | 2 => 0x2296c4562
  | 3 => 0x62444b16a
  | 4 => 0x8c845c16a
  | 5 => 0x29d44482b
  | 6 => 0x5089416ab
  | 7 => 0x2244456ab
  | _ => 0

def s4JCodeAt_b10 (i : Nat) : Nat :=
  match i with
  | 0 => 0x29d46012b
  | 1 => 0x2a445816b
  | 2 => 0xb4280c4d9
  | 3 => 0x8e808c559
  | 4 => 0x213b056a1
  | 5 => 0x12a3584e1
  | 6 => 0x62a3444e1
  | 7 => 0x21d0ab521
  | _ => 0

def s4JCodeAt_b11 (i : Nat) : Nat :=
  match i with
  | 0 => 0x29d8044e9
  | 1 => 0x2906c4969
  | 2 => 0x1286e154a
  | 3 => 0x603b2154a
  | 4 => 0x21d06b522
  | 5 => 0x44bb18162
  | 6 => 0x44335c82a
  | 7 => 0x4643580ea
  | _ => 0

def s4JCodeAt_b12 (i : Nat) : Nat :=
  match i with
  | 0 => 0x31d4210ea
  | 1 => 0x7103610ea
  | 2 => 0x31d0604ea
  | 3 => 0x21d8444ea
  | 4 => 0x31381916a
  | 5 => 0xb5084468b
  | 6 => 0x29d844a13
  | 7 => 0xb48844693
  | _ => 0

def s4JCodeAt_b13 (i : Nat) : Nat :=
  match i with
  | 0 => 0xb4a858113
  | 1 => 0x62a361113
  | 2 => 0xb4342168c
  | 3 => 0x203b21695
  | 4 => 0x443b086a5
  | 5 => 0x1286cd891
  | 6 => 0x48b254da
  | 7 => 0x201b254da
  | _ => 0

def s4JCodeAt_b14 (i : Nat) : Nat :=
  match i with
  | 0 => 0x6440dada
  | 1 => 0x301425ada
  | 2 => 0x8c816951a
  | 3 => 0xb4884351a
  | 4 => 0x4bb2055a
  | 5 => 0x32884355a
  | 6 => 0x329543622
  | 7 => 0x6b54c622
  | _ => 0

def s4JCodeAt_b15 (i : Nat) : Nat :=
  match i with
  | 0 => 0x686cd522
  | 1 => 0x5394c62a
  | 2 => 0xb646c8091
  | 3 => 0x11d80ba91
  | 4 => 0x688b250d1
  | 5 => 0x22a6e5111
  | 6 => 0x53b2560a
  | 7 => 0x41d844aca
  | _ => 0

def s4JCodeAt_b16 (i : Nat) : Nat :=
  match i with
  | 0 => 0xb4381950a
  | 1 => 0x1286e154a
  | 2 => 0x4296c494a
  | 3 => 0x48b254da
  | 4 => 0x201b254da
  | 5 => 0x8d036911a
  | 6 => 0xb4322151a
  | 7 => 0xb4180b51a
  | _ => 0

def s4JCodeAt_b17 (i : Nat) : Nat :=
  match i with
  | 0 => 0x8e920551a
  | 1 => 0x52980b15a
  | 2 => 0x50b0b95a
  | 3 => 0x12954b622
  | 4 => 0x3106e9162
  | 5 => 0x31d4210ea
  | 6 => 0x21d8444ea
  | 7 => 0x5d80b52a
  | _ => 0

def s4JCodeAt_b18 (i : Nat) : Nat :=
  match i with
  | 0 => 0x486e552a
  | 1 => 0x2016e552a
  | 2 => 0x3016e056a
  | 3 => 0x8c121c56a
  | 4 => 0x6480a552b
  | 5 => 0x8c141ca8d
  | 6 => 0x1286cd891
  | 7 => 0x5d22b522
  | _ => 0

def s4JCodeAt_b19 (i : Nat) : Nat :=
  match i with
  | 0 => 0x11d2214ea
  | 1 => 0xb5388160c
  | 2 => 0xb4889c0d1
  | 3 => 0x21d8ab111
  | 4 => 0xb5304c622
  | 5 => 0x4243590ea
  | 6 => 0xb5388160c
  | 7 => 0x40ab190e5
  | _ => 0

def s4JCodeAt_b20 (i : Nat) : Nat :=
  match i with
  | 0 => 0x62436b091
  | 1 => 0x6456b60a
  | 2 => 0x3016e056a
  | 3 => 0xb4380c691
  | 4 => 0x8e814c691
  | 5 => 0x8bb18951
  | 6 => 0x4bb18562
  | 7 => 0x203b19562
  | _ => 0

def s4JCodeAt_b21 (i : Nat) : Nat :=
  match i with
  | 0 => 0x2296c4562
  | 1 => 0x686cc562
  | 2 => 0x21d8444ea
  | 3 => 0x51d881a0b
  | 4 => 0x52916068b
  | 5 => 0xa4358ad1
  | 6 => 0x64354ca22
  | 7 => 0x66814c4e2
  | _ => 0

def s4JCodeAt_b22 (i : Nat) : Nat :=
  match i with
  | 0 => 0x686cc562
  | 1 => 0x643584ea
  | 2 => 0x5d80c4ea
  | 3 => 0x64380c56a
  | 4 => 0x506cc96a
  | 5 => 0x11d2a142b
  | 6 => 0x1103616ab
  | 7 => 0x1085616ab
  | _ => 0

def s4JCodeAt_b23 (i : Nat) : Nat :=
  match i with
  | 0 => 0x29d80152b
  | 1 => 0x10a81956b
  | 2 => 0xb432a141c
  | 3 => 0x8d02a915c
  | 4 => 0x28382955c
  | 5 => 0x4a82b55c
  | 6 => 0xa43684d9
  | 7 => 0x88b254d9
  | _ => 0

def s4JCodeAt_b24 (i : Nat) : Nat :=
  match i with
  | 0 => 0x62a84354c
  | 1 => 0x6a6cc815
  | 2 => 0x3138a8159
  | 3 => 0x3116e8162
  | 4 => 0xb48843694
  | 5 => 0x93b0d819
  | 6 => 0x42414ba99
  | 7 => 0x8c8544a99
  | _ => 0

def s4JCodeAt_b25 (i : Nat) : Nat :=
  match i with
  | 0 => 0x213944a99
  | 1 => 0xa440dad9
  | 2 => 0x4242ab159
  | 3 => 0x8e8284559
  | 4 => 0x51d04b82a
  | 5 => 0x71304d82a
  | 6 => 0x21316172a
  | 7 => 0x5086e116a
  | _ => 0

def s4JCodeAt_b26 (i : Nat) : Nat :=
  match i with
  | 0 => 0x6a954480b
  | 1 => 0x64558a8b
  | 2 => 0x41d844a8b
  | 3 => 0x6a884454b
  | 4 => 0x45d28482b
  | 5 => 0x4489446ab
  | 6 => 0x69316980c
  | 7 => 0x9d46b80c
  | _ => 0

def s4JCodeAt_b27 (i : Nat) : Nat :=
  match i with
  | 0 => 0x68156b80c
  | 1 => 0x8c156868c
  | 2 => 0x8c1558a8c
  | 3 => 0x4016e5a8c
  | 4 => 0x8ea45814c
  | 5 => 0xa86e154c
  | 6 => 0x6a914b814
  | 7 => 0x5d2ab814
  | _ => 0

def s4JCodeAt_b28 (i : Nat) : Nat :=
  match i with
  | 0 => 0xa96cd814
  | 1 => 0x8e9298154
  | 2 => 0x46a6c480d
  | 3 => 0x613844a8d
  | 4 => 0x3026e9815
  | 5 => 0x681b0b815
  | 6 => 0x7012ab815
  | 7 => 0x64298ad5
  | _ => 0

def s4JCodeAt_b29 (i : Nat) : Nat :=
  match i with
  | 0 => 0x8c12a8715
  | 1 => 0x886e9525
  | 2 => 0x2026e9525
  | 3 => 0x532a8725
  | 4 => 0x8c8544a99
  | 5 => 0x29d8680d4
  | 6 => 0x2ab858154
  | 7 => 0xb5088c0d9
  | _ => 0

def s4JCodeAt_b30 (i : Nat) : Nat :=
  match i with
  | 0 => 0xab225519
  | 1 => 0xb4a803519
  | 2 => 0x45d2048ab
  | 3 => 0x686cc895
  | 4 => 0x3280a54d9
  | 5 => 0xb4a803519
  | 6 => 0x686cd894
  | 7 => 0x213b05899
  | _ => 0

def s4JCodeAt_b31 (i : Nat) : Nat :=
  match i with
  | 0 => 0x8e8285519
  | 1 => 0x8c256960c
  | 2 => 0x4686c588c
  | 3 => 0xb4284b614
  | 4 => 0x442b0b625
  | 5 => 0x46808b725
  | 6 => 0x2a45680d9
  | 7 => 0x52a2250d9
  | _ => 0

def s4JCodeAt_b32 (i : Nat) : Nat :=
  match i with
  | 0 => 0x40ab250d9
  | 1 => 0x8ca168519
  | 2 => 0xa422b559
  | 3 => 0x45d2048ab
  | 4 => 0x693065a0c
  | 5 => 0x8ea05854c
  | 6 => 0x6a6e054c
  | 7 => 0x29d8680d4
  | _ => 0

def s4JCodeAt_b33 (i : Nat) : Nat :=
  match i with
  | 0 => 0x93b2160d
  | 1 => 0x53b1888d
  | 2 => 0x71306888d
  | 3 => 0x5016e888d
  | 4 => 0x4686c488d
  | 5 => 0x4296c488d
  | 6 => 0x3026e1a15
  | 7 => 0x3016e8895
  | _ => 0

def s4JCodeAt_b34 (i : Nat) : Nat :=
  match i with
  | 0 => 0x601b0b895
  | 1 => 0x60ab210d5
  | 2 => 0x6a42290d5
  | 3 => 0xb4a8044d9
  | _ => 0

def s4JCodeAt (i : Nat) : Nat :=
  if i < 276 then
    if i < 136 then
      if i < 64 then
        if i < 32 then
          if i < 16 then
            if i < 8 then
              s4JCodeAt_b0 (i - 0)
            else
              s4JCodeAt_b1 (i - 8)
          else
            if i < 24 then
              s4JCodeAt_b2 (i - 16)
            else
              s4JCodeAt_b3 (i - 24)
        else
          if i < 48 then
            if i < 40 then
              s4JCodeAt_b4 (i - 32)
            else
              s4JCodeAt_b5 (i - 40)
          else
            if i < 56 then
              s4JCodeAt_b6 (i - 48)
            else
              s4JCodeAt_b7 (i - 56)
      else
        if i < 96 then
          if i < 80 then
            if i < 72 then
              s4JCodeAt_b8 (i - 64)
            else
              s4JCodeAt_b9 (i - 72)
          else
            if i < 88 then
              s4JCodeAt_b10 (i - 80)
            else
              s4JCodeAt_b11 (i - 88)
        else
          if i < 112 then
            if i < 104 then
              s4JCodeAt_b12 (i - 96)
            else
              s4JCodeAt_b13 (i - 104)
          else
            if i < 120 then
              s4JCodeAt_b14 (i - 112)
            else
              if i < 128 then
                s4JCodeAt_b15 (i - 120)
              else
                s4JCodeAt_b16 (i - 128)
    else
      if i < 208 then
        if i < 168 then
          if i < 152 then
            if i < 144 then
              s4JCodeAt_b17 (i - 136)
            else
              s4JCodeAt_b18 (i - 144)
          else
            if i < 160 then
              s4JCodeAt_b19 (i - 152)
            else
              s4JCodeAt_b20 (i - 160)
        else
          if i < 184 then
            if i < 176 then
              s4JCodeAt_b21 (i - 168)
            else
              s4JCodeAt_b22 (i - 176)
          else
            if i < 192 then
              s4JCodeAt_b23 (i - 184)
            else
              if i < 200 then
                s4JCodeAt_b24 (i - 192)
              else
                s4JCodeAt_b25 (i - 200)
      else
        if i < 240 then
          if i < 224 then
            if i < 216 then
              s4JCodeAt_b26 (i - 208)
            else
              s4JCodeAt_b27 (i - 216)
          else
            if i < 232 then
              s4JCodeAt_b28 (i - 224)
            else
              s4JCodeAt_b29 (i - 232)
        else
          if i < 256 then
            if i < 248 then
              s4JCodeAt_b30 (i - 240)
            else
              s4JCodeAt_b31 (i - 248)
          else
            if i < 264 then
              s4JCodeAt_b32 (i - 256)
            else
              if i < 272 then
                s4JCodeAt_b33 (i - 264)
              else
                s4JCodeAt_b34 (i - 272)
  else 0

def ext4At_b0 (i : Nat) : List Nat :=
  match i with
  | 0 => []
  | 1 => []
  | 2 => []
  | 3 => []
  | 4 => []
  | 5 => []
  | 6 => []
  | 7 => []
  | _ => []

def ext4At_b1 (i : Nat) : List Nat :=
  match i with
  | 0 => []
  | 1 => []
  | 2 => []
  | 3 => []
  | 4 => []
  | 5 => []
  | 6 => []
  | 7 => []
  | _ => []

def ext4At_b2 (i : Nat) : List Nat :=
  match i with
  | 0 => []
  | 1 => [0x52a6e5240,0x8e954c680,0xb642994c0,0x29db214c0,0x64ab254c0,0x51d2a1ac0,0x664352ac0,0xb4a6e1500,0x8dd2a9500,0x8cab19540,0x2a46e9540,0x6642ab540,0x50a6e9940,0x8dd08ca11,0x2a46c5a11,0x10a6e5a11,0x22416b691,0x8e814c691,0x8c8b05691,0x203b25691,0xa4358ad1,0x9d80cad1,0x624285ad1,0x8ea358111,0x8dd2a8111,0x29d82b111,0x22a6e5111,0x8cab18151,0x2a46e8151,0x6242ab151,0x283b18951,0x10a6e8951,0xa86cc951,0xb646c140a,0x8ddb0140a,0x643b2540a,0xb640584ca,0x51d801aca,0xb506e110a,0x4246e914a,0x646e854a,0x64354ca22,0x21db014e2,0x66814c4e2,0x686cc562,0x8dd04c42a,0x4246c526a,0x643584ea,0x5d80c4ea,0x2246c156a,0x64380c56a,0x506cc96a,0x9db2140b,0x52816168b,0x42416968b,0x52980568b,0x11d2a142b,0x11d81226b,0x4243416ab,0x2245416ab,0x1103616ab,0x1085616ab,0x29d80152b,0x10a81956b,0xb432a141c,0x8ca16941c,0x8e928541c,0x8ca541a1c,0xb4381225c,0x8e815225c,0xb4a8014dc,0x2290a54dc,0x88561adc,0x8d02a915c,0x8ca06855c,0x8e828155c,0x28382955c,0x4a82b55c,0x4032a995c,0xa46e940d,0x646d2a0d,0x8d0b0168d,0x403b2168d,0x50382968d,0x42406b68d,0x42a6e110d,0x283b19425,0xa96cc425,0x6a6cc425,0x603b12265,0x60ab014e5,0x62a04c4e5,0x62908c4e5,0x6032a9525]
  | 2 => [0x52a6e5240,0x693b25240,0x213b25099,0xa43684d9,0x88b254d9,0x8c8b12159,0x5db1280b,0x50b2568b,0xb416d280c,0x62a84354c,0x6a6cc815,0xa46e8255]
  | 3 => []
  | 4 => [0x6a456b240,0x52a6e5240,0x693b25240,0x313969680,0xb6444b680,0x51d84ba80,0x71384da80,0x4646cda80,0x51d2a1ac0,0x31d852ac0,0x8dd2a9500,0xb532a1700,0x8ea44d700,0x93b0d819,0x313968099,0xb6440b099,0x22456b099,0x213b25099,0x42414ba99,0x8c8544a99,0x213944a99,0x224152ad9,0xa440dad9,0x302425ad9,0x8c8b12159,0x4242ab159,0x8c2b08559,0x8e8284559,0x51d04b82a,0x71304d82a,0x8dd40426a,0x61394426a,0x8dd04852a,0x21316172a,0x31385816a,0x5086e116a,0x646c856a,0x5db1280b,0x72915280b,0x6a954480b,0x41db2108b,0x64558a8b,0x41d844a8b,0x6895270b,0x6a884454b,0x31d05282b,0x45d28482b,0x62415226b,0x4641486ab,0x4489446ab,0x46429816b,0x70885216b,0x69316980c,0xb416d280c,0x9d46b80c,0x68156b80c,0x8dd46808c,0x8dd42908c,0x8c156868c,0x8c1558a8c,0x4016e5a8c,0x601952acc,0x681425acc,0x8ea45814c,0xa86e154c,0x6a914b814,0x5d2ab814,0xa96cd814,0x2296e5094,0x8e9148694,0x8dd048a94,0x8e9298154,0x46a6c480d,0x4646e808d,0x613b2108d,0x613844a8d,0x624052acd,0x8e805270d,0x3026e9815,0x681b0b815,0x7012ab815,0x8c2b18255,0xa46e8255,0x2246e9095,0x8c1b08695,0x646c8a95,0x64298ad5,0x8c12a8715,0x93b18265,0x42a6c4265,0x886e9525,0x2026e9525,0x532a8725]
  | 5 => []
  | 6 => []
  | 7 => []
  | _ => []

def ext4At_b3 (i : Nat) : List Nat :=
  match i with
  | 0 => []
  | 1 => []
  | 2 => []
  | 3 => [0x31d852ac0,0xb4a6e1500,0xb532a1700,0xb4b852700,0xb64283419,0xb640884d9,0x3280a54d9,0xa4548ad9,0xb4a803519,0x8e808d519,0x31d84342a,0x62454326a,0xb6405260b,0xb64098253,0x9db20253,0xa455826b,0x3015588ab,0xb4a843614,0xa86e5254,0xb416c8894,0x686cd894,0x9d848ad4,0x8c1b1260d,0x8e805270d]
  | 4 => [0x45db0b880,0xb4a6e1500,0x8dd2a9500,0xb6408b419,0x213b05899,0xb642120d9,0xb4280b519,0x8e8285519,0x45db200ca,0xb64098253,0x21db01893,0x11d229893,0x11d81226b,0x8c256960c,0x60356988c,0x4686c588c,0xb4284b614,0xb426e0254,0x442b0b625,0x1286d2265,0x603b12265,0x44ab180e5,0x2a86c1525,0x46808b725]
  | 5 => [0x6a456b240,0x52a6e5240,0x693b25240,0x45db0b880,0x31d46b880,0xb4a6e1500,0x29d86b500,0x8ca569700,0x293969700,0x46a94b700,0x32a6e1540,0x2a46e9540,0x72a84b540,0xb6408b419,0x2a416b419,0x8ca544a19,0x293944a19,0x313168899,0x2a45680d9,0xb642120d9,0x3289520d9,0x52a2250d9,0x40ab250d9,0x8ca168519,0xa422b559,0x8ea204559,0xb5384460a,0x8e954460a,0x8dd444a0a,0xb644580ca,0x45db200ca,0x51d8680ca,0x41db210ca,0xb416e050a,0x8dd06850a,0xb5306070a,0x8c1b1854a,0x646e854a,0x9db2140b,0x681b2540b,0x62954488b,0x62a84454b,0x31d0a142b,0x29d84442b,0x44a94462b,0x62415226b,0x45d2048ab,0x68122552b,0x44222572b,0x8dd0a940c,0x8dd052a0c,0x693065a0c,0xb5305888c,0x61316988c,0x6a84650cc,0x8ea05854c,0x6a6e054c,0xb426e0254,0x8dd0a8254,0x62914b894,0x5d22b894,0x2a99580d4,0x29d8680d4,0x6a92250d4,0x93b2160d,0x8c1b1260d,0x646d2a0d,0x693844a0d,0x53b1888d,0x71306888d,0x5016e888d,0x4686c488d,0x4296c488d,0x6a44680cd,0x7288520cd,0x8e805270d,0x3026e1a15,0x8c2b18255,0xa46e8255,0x6240ab255,0x3016e8895,0x601b0b895,0x70122b895,0x60ab210d5,0x6a42290d5,0x8c2229715,0x2a96c4425,0x442b0b625,0x93b18265,0x7130a8265,0x42a6c4265,0x7292120e5,0x93229725]
  | 6 => []
  | 7 => []
  | _ => []

def ext4At_b4 (i : Nat) : List Nat :=
  match i with
  | 0 => [0x45db0b880,0xb4a6e1500,0x8dd2a9500,0x8ca569700,0xb6408b419,0x8c2b0d419,0xa454ba19,0x8ca544a19,0xb4a8044d9,0xb6405260b,0x8dd052a0c,0xb426e0254,0x8dd0a8254,0x8c1b1260d,0x646d2a0d,0x442b0b625,0x46b284625,0x44a6c4a25,0x22b052725]
  | 1 => []
  | 2 => []
  | 3 => []
  | 4 => []
  | 5 => []
  | 6 => []
  | _ => []

def ext4At (i : Nat) : List Nat :=
  if i < 39 then
    if i < 16 then
      if i < 8 then
        ext4At_b0 (i - 0)
      else
        ext4At_b1 (i - 8)
    else
      if i < 24 then
        ext4At_b2 (i - 16)
      else
        if i < 32 then
          ext4At_b3 (i - 24)
        else
          ext4At_b4 (i - 32)
  else []

def badAt_b0 (i : Nat) : Nat :=
  match i with
  | 0 => 0xb646d2240b646d2240b646d22408cdb18091b646d2240
  | 1 => 0xb646d2240b646d224072b9522408ddb12240b646d2240
  | 2 => 0xb646d2240b646d224071194ba808ddb12240b646d2240
  | 3 => 0xb646d2240b646d224070a943a118ddb12240b646d2240
  | 4 => 0xb646d2240b646d224070294ba118ddb12240b646d2240
  | 5 => 0xb646d2240b646d224072b9480918ddb12240b646d2240
  | 6 => 0xb646d2240b646d22404e994c680715aa3240b646d2240
  | 7 => 0xb646d2240b646d22408ab344611715aa3240b646d2240
  | _ => 0

def badAt_b1 (i : Nat) : Nat :=
  match i with
  | 0 => 0xb646d2240b646d22400d53286a1715aa3240b646d2240
  | 1 => 0xb646d2240b646d22400e894c691715aa3240b646d2240
  | 2 => 0xb646d2240b646d22404c896c099715aa3240b646d2240
  | 3 => 0xb646d2240b646d22404e814c6a1715aa3240b646d2240
  | 4 => 0xb646d2240b646d224082b344691715aa3240b646d2240
  | 5 => 0xb646d2240b646d224082b14c691715aa3240b646d2240
  | 6 => 0xb646d2240b646d224080b16c691715aa3240b646d2240
  | 7 => 0xb646d2240b646d224040b9446a9715aa3240b646d2240
  | _ => 0

def badAt_b2 (i : Nat) : Nat :=
  match i with
  | 0 => 0xb646d2240b646d22402e895c09151daa3240b646d2240
  | 1 => 0xb646d2240b646d224080b56c09951daa3240b646d2240
  | 2 => 0xb646d2240b646d224021396c09951daa3240b646d2240
  | 3 => 0xb646d2240b646d224082b30569151daa3240b646d2240
  | 4 => 0xb646d2240b646d224082b10d69151daa3240b646d2240
  | 5 => 0xb646d2240b646d224005d3284e251daa3240b646d2240
  | 6 => 0xb646d2240b646d2240850305ada51daa3240b646d2240
  | 7 => 0xb646d2240b646d2240811305ada51daa3240b646d2240
  | _ => 0

def badAt_b3 (i : Nat) : Nat :=
  match i with
  | 0 => 0xb646d2240b646d22400d196870a51daa3240b646d2240
  | 1 => 0xb646d2240b646d2240843558b0a51daa3240b646d2240
  | 2 => 0xb646d2240b646d22402d0941b1a51daa3240b646d2240
  | 3 => 0xb646d2240b646d22402d1805b1a51daa3240b646d2240
  | 4 => 0xb646d2240b646d22400d084db1a51daa3240b646d2240
  | 5 => 0xb646d2240b646d224089954cac04cdb21680b646d2240
  | 6 => 0xb646d2240b646d224066a54c8c04cdb21680b646d2240
  | 7 => 0xb646d2240b646d224032a45d8c04cdb21680b646d2240
  | _ => 0

def badAt_b4 (i : Nat) : Nat :=
  match i with
  | 0 => 0xb646d2240b646d2240303952a194cdb21680b646d2240
  | 1 => 0xb646d2240b646d224032a9434194cdb21680b646d2240
  | 2 => 0xb646d2240b646d224012a94b4194cdb21680b646d2240
  | 3 => 0xb646d2240b646d224030296b4194cdb21680b646d2240
  | 4 => 0xb646d2240b646d224012a54b8194cdb21680b646d2240
  | 5 => 0xb646d2240b646d224070254b8294cdb21680b646d2240
  | 6 => 0xb646d2240b646d22400a454ba194cdb21680b646d2240
  | 7 => 0xb646d2240b646d22404ea14c8194cdb21680b646d2240
  | _ => 0

def badAt_b5 (i : Nat) : Nat :=
  match i with
  | 0 => 0xb646d2240b646d224028395ca114cdb21680b646d2240
  | 1 => 0xb646d2240b646d22408ab14c4194cdb21680b646d2240
  | 2 => 0xb646d2240b646d224028395c4294cdb21680b646d2240
  | 3 => 0xb646d2240b646d224032b09d8114cdb21680b646d2240
  | 4 => 0xb646d2240b646d224030389da114cdb21680b646d2240
  | 5 => 0xb646d2240b646d224030389d4294cdb21680b646d2240
  | 6 => 0xb646d2240b646d2240283b1d8114cdb21680b646d2240
  | 7 => 0xb646d2240b646d22403289436914cdb21680b646d2240
  | _ => 0

def badAt_b6 (i : Nat) : Nat :=
  match i with
  | 0 => 0xb646d2240b646d2240b4240c8d94cdb21680b646d2240
  | 1 => 0xb646d2240b646d2240b502848d94cdb21680b646d2240
  | 2 => 0xb646d2240b646d2240b5008c8d94cdb21680b646d2240
  | 3 => 0xb646d2240b646d22402a895c0d14cdb21680b646d2240
  | 4 => 0xb646d2240b646d22402a85448d94cdb21680b646d2240
  | 5 => 0xb646d2240b646d22400a854c8d94cdb21680b646d2240
  | 6 => 0xb646d2240b646d224009854c8e94cdb21680b646d2240
  | 7 => 0xb646d2240b646d224062a14c8d14cdb21680b646d2240
  | _ => 0

def badAt_b7 (i : Nat) : Nat :=
  match i with
  | 0 => 0xb646d2240b646d224022a15c8d14cdb21680b646d2240
  | 1 => 0xb646d2240b646d224022a5448d94cdb21680b646d2240
  | 2 => 0xb646d2240b646d224080254cad94cdb21680b646d2240
  | 3 => 0xb646d2240b646d224060254c8e94cdb21680b646d2240
  | 4 => 0xb646d2240b646d224032a81d0d14cdb21680b646d2240
  | 5 => 0xb646d2240b646d224012a21d8d14cdb21680b646d2240
  | 6 => 0xb646d2240b646d224030281dad14cdb21680b646d2240
  | 7 => 0xb646d2240b646d224032a4058d94cdb21680b646d2240
  | _ => 0

def badAt_b8 (i : Nat) : Nat :=
  match i with
  | 0 => 0xb646d2240b646d22400a421dad14cdb21680b646d2240
  | 1 => 0xb646d2240b646d224032889d0d14cdb21680b646d2240
  | 2 => 0xb646d2240b646d22407282858d14cdb21680b646d2240
  | 3 => 0xb646d2240b646d224032809d8d14cdb21680b646d2240
  | 4 => 0xb646d2240b646d224012829d8d14cdb21680b646d2240
  | 5 => 0xb646d2240b646d2240318885ad14cdb21680b646d2240
  | 6 => 0xb646d2240b646d22407102858e94cdb21680b646d2240
  | 7 => 0xb646d2240b646d224031009d8e94cdb21680b646d2240
  | _ => 0

def badAt_b9 (i : Nat) : Nat :=
  match i with
  | 0 => 0xb646d2240b646d224011029d8e94cdb21680b646d2240
  | 1 => 0xb646d2240b646d224022409dad14cdb21680b646d2240
  | 2 => 0xb646d2240b646d2240290b058d94cdb21680b646d2240
  | 3 => 0xb646d2240b646d22408ab21d1114cdb21680b646d2240
  | 4 => 0xb646d2240b646d22402ab81d1114cdb21680b646d2240
  | 5 => 0xb646d2240b646d22408ab2055194cdb21680b646d2240
  | 6 => 0xb646d2240b646d22402ab8055194cdb21680b646d2240
  | 7 => 0xb646d2240b646d224088321d5294cdb21680b646d2240
  | _ => 0

def badAt_b10 (i : Nat) : Nat :=
  match i with
  | 0 => 0xb646d2240b646d224028381d5294cdb21680b646d2240
  | 1 => 0xb646d2240b646d22408ab21c1514cdb21680b646d2240
  | 2 => 0xb646d2240b646d22408ab40c1594cdb21680b646d2240
  | 3 => 0xb646d2240b646d22408ab2045594cdb21680b646d2240
  | 4 => 0xb646d2240b646d224088321c5694cdb21680b646d2240
  | 5 => 0xb646d2240b646d22404e808c9594cdb21680b646d2240
  | 6 => 0xb646d2240b646d224011996b40a4cdb21680b646d2240
  | 7 => 0xb646d2240b646d224011956b80a4cdb21680b646d2240
  | _ => 0

def badAt_b11 (i : Nat) : Nat :=
  match i with
  | 0 => 0xb646d2240b646d224031916b4224cdb21680b646d2240
  | 1 => 0xb646d2240b646d224071114ba224cdb21680b646d2240
  | 2 => 0xb646d2240b646d224070154ba224cdb21680b646d2240
  | 3 => 0xb646d2240b646d224011954ba224cdb21680b646d2240
  | 4 => 0xb646d2240b646d224070194b42a4cdb21680b646d2240
  | 5 => 0xb646d2240b646d224071114b82a4cdb21680b646d2240
  | 6 => 0xb646d2240b646d224070154b82a4cdb21680b646d2240
  | 7 => 0xb646d2240b646d224066416b40a4cdb21680b646d2240
  | _ => 0

def badAt_b12 (i : Nat) : Nat :=
  match i with
  | 0 => 0xb646d2240b646d224066b54480a4cdb21680b646d2240
  | 1 => 0xb646d2240b646d224006b55c80a4cdb21680b646d2240
  | 2 => 0xb646d2240b646d224012b45d80a4cdb21680b646d2240
  | 3 => 0xb646d2240b646d224032b05d4224cdb21680b646d2240
  | 4 => 0xb646d2240b646d22404e405da0a4cdb21680b646d2240
  | 5 => 0xb646d2240b646d22403116c582a4cdb21680b646d2240
  | 6 => 0xb646d2240b646d224011856b2624cdb21680b646d2240
  | 7 => 0xb646d2240b646d2240b594048ca4cdb21680b646d2240
  | _ => 0

def badAt_b13 (i : Nat) : Nat :=
  match i with
  | 0 => 0xb646d2240b646d224006855c8ca4cdb21680b646d2240
  | 1 => 0xb646d2240b646d224005854c8ea4cdb21680b646d2240
  | 2 => 0xb646d2240b646d22406295448ca4cdb21680b646d2240
  | 3 => 0xb646d2240b646d2240611944aca4cdb21680b646d2240
  | 4 => 0xb646d2240b646d224080155caca4cdb21680b646d2240
  | 5 => 0xb646d2240b646d224020155cae24cdb21680b646d2240
  | 6 => 0xb646d2240b646d22402195448ea4cdb21680b646d2240
  | 7 => 0xb646d2240b646d224060154c8ea4cdb21680b646d2240
  | _ => 0

def badAt_b14 (i : Nat) : Nat :=
  match i with
  | 0 => 0xb646d2240b646d224021115c8ea4cdb21680b646d2240
  | 1 => 0xb646d2240b646d22407294058ca4cdb21680b646d2240
  | 2 => 0xb646d2240b646d224012941d8ca4cdb21680b646d2240
  | 3 => 0xb646d2240b646d2240711805aca4cdb21680b646d2240
  | 4 => 0xb646d2240b646d224011181daca4cdb21680b646d2240
  | 5 => 0xb646d2240b646d2240319405ae24cdb21680b646d2240
  | 6 => 0xb646d2240b646d224011121dae24cdb21680b646d2240
  | 7 => 0xb646d2240b646d224030141dae24cdb21680b646d2240
  | _ => 0

def badAt_b15 (i : Nat) : Nat :=
  match i with
  | 0 => 0xb646d2240b646d22407112058ea4cdb21680b646d2240
  | 1 => 0xb646d2240b646d224011121d8ea4cdb21680b646d2240
  | 2 => 0xb646d2240b646d224030141d8ea4cdb21680b646d2240
  | 3 => 0xb646d2240b646d2240664405aca4cdb21680b646d2240
  | 4 => 0xb646d2240b646d22407284458ca4cdb21680b646d2240
  | 5 => 0xb646d2240b646d224012845d8ca4cdb21680b646d2240
  | 6 => 0xb646d2240b646d224031005dae24cdb21680b646d2240
  | 7 => 0xb646d2240b646d22403184458ea4cdb21680b646d2240
  | _ => 0

def badAt_b16 (i : Nat) : Nat :=
  match i with
  | 0 => 0xb646d2240b646d224031005d8ea4cdb21680b646d2240
  | 1 => 0xb646d2240b646d2240050b1d8ca4cdb21680b646d2240
  | 2 => 0xb646d2240b646d2240611b058ca4cdb21680b646d2240
  | 3 => 0xb646d2240b646d22404e921d1224cdb21680b646d2240
  | 4 => 0xb646d2240b646d224066b80550a4cdb21680b646d2240
  | 5 => 0xb646d2240b646d224006b81d50a4cdb21680b646d2240
  | 6 => 0xb646d2240b646d224066b2055224cdb21680b646d2240
  | 7 => 0xb646d2240b646d224006b21d5224cdb21680b646d2240
  | _ => 0

def badAt_b17 (i : Nat) : Nat :=
  match i with
  | 0 => 0xb646d2240b646d22404d920496a4cdb21680b646d2240
  | 1 => 0xb646d2240b646d224006b81c54a4cdb21680b646d2240
  | 2 => 0xb646d2240b646d224066b40494a4cdb21680b646d2240
  | 3 => 0xb646d2240b646d224006b21c5624cdb21680b646d2240
  | 4 => 0xb646d2240b646d22404d804c96a4cdb21680b646d2240
  | 5 => 0xb646d2240b646d2240b4189c40b4cdb21680b646d2240
  | 6 => 0xb646d2240b646d224028195c42b4cdb21680b646d2240
  | 7 => 0xb646d2240b646d224066a94440b4cdb21680b646d2240
  | _ => 0

def badAt_b18 (i : Nat) : Nat :=
  match i with
  | 0 => 0xb646d2240b646d224066a54480b4cdb21680b646d2240
  | 1 => 0xb646d2240b646d224006a55c80b4cdb21680b646d2240
  | 2 => 0xb646d2240b646d224066a14c4234cdb21680b646d2240
  | 3 => 0xb646d2240b646d224072a44580b4cdb21680b646d2240
  | 4 => 0xb646d2240b646d224012a45d80b4cdb21680b646d2240
  | 5 => 0xb646d2240b646d224032a05d4234cdb21680b646d2240
  | 6 => 0xb646d2240b646d224012989d40b4cdb21680b646d2240
  | 7 => 0xb646d2240b646d224011189da0b4cdb21680b646d2240
  | _ => 0

def badAt_b19 (i : Nat) : Nat :=
  match i with
  | 0 => 0xb646d2240b646d22407292854234cdb21680b646d2240
  | 1 => 0xb646d2240b646d224012929d4234cdb21680b646d2240
  | 2 => 0xb646d2240b646d224011129da234cdb21680b646d2240
  | 3 => 0xb646d2240b646d224030189d42b4cdb21680b646d2240
  | 4 => 0xb646d2240b646d224011129d82b4cdb21680b646d2240
  | 5 => 0xb646d2240b646d224006854c6a34cdb21680b646d2240
  | 6 => 0xb646d2240b646d22408a941d10b4cdb21680b646d2240
  | 7 => 0xb646d2240b646d22402a941d1234cdb21680b646d2240
  | _ => 0

def badAt_b20 (i : Nat) : Nat :=
  match i with
  | 0 => 0xb646d2240b646d224089121d12b4cdb21680b646d2240
  | 1 => 0xb646d2240b646d224029181d12b4cdb21680b646d2240
  | 2 => 0xb646d2240b646d224029980552b4cdb21680b646d2240
  | 3 => 0xb646d2240b646d224088121d52b4cdb21680b646d2240
  | 4 => 0xb646d2240b646d224066a80550b4cdb21680b646d2240
  | 5 => 0xb646d2240b646d224006a81d50b4cdb21680b646d2240
  | 6 => 0xb646d2240b646d22408a845d10b4cdb21680b646d2240
  | 7 => 0xb646d2240b646d22408a805d50b4cdb21680b646d2240
  | _ => 0

def badAt_b21 (i : Nat) : Nat :=
  match i with
  | 0 => 0xb646d2240b646d22402a845d1234cdb21680b646d2240
  | 1 => 0xb646d2240b646d22402a805d5234cdb21680b646d2240
  | 2 => 0xb646d2240b646d22408a941c14b4cdb21680b646d2240
  | 3 => 0xb646d2240b646d224089121c16b4cdb21680b646d2240
  | 4 => 0xb646d2240b646d224089920456b4cdb21680b646d2240
  | 5 => 0xb646d2240b646d224088121c56b4cdb21680b646d2240
  | 6 => 0xb646d2240b646d224028181c56b4cdb21680b646d2240
  | 7 => 0xb646d2240b646d224006a81c54b4cdb21680b646d2240
  | _ => 0

def badAt_b22 (i : Nat) : Nat :=
  match i with
  | 0 => 0xb646d2240b646d224066a40494b4cdb21680b646d2240
  | 1 => 0xb646d2240b646d224066a40c1634cdb21680b646d2240
  | 2 => 0xb646d2240b646d224066a2045634cdb21680b646d2240
  | 3 => 0xb646d2240b646d22408a845c14b4cdb21680b646d2240
  | 4 => 0xb646d2240b646d22402a805c5634cdb21680b646d2240
  | 5 => 0xb646d2240b646d224089844c16b4cdb21680b646d2240
  | 6 => 0xb646d2240b646d224089916b40c4cdb21680b646d2240
  | 7 => 0xb646d2240b646d224089914ba144cdb21680b646d2240
  | _ => 0

def badAt_b23 (i : Nat) : Nat :=
  match i with
  | 0 => 0xb646d2240b646d224066a14b8144cdb21680b646d2240
  | 1 => 0xb646d2240b646d22402ab44581c4cdb21680b646d2240
  | 2 => 0xb646d2240b646d224066b88540c4cdb21680b646d2240
  | 3 => 0xb646d2240b646d224066b2858144cdb21680b646d2240
  | 4 => 0xb646d2240b646d22402991688d44cdb21680b646d2240
  | 5 => 0xb646d2240b646d22402911688dc4cdb21680b646d2240
  | 6 => 0xb646d2240b646d2240891148adc4cdb21680b646d2240
  | 7 => 0xb646d2240b646d2240899205ad44cdb21680b646d2240
  | _ => 0

def badAt_b24 (i : Nat) : Nat :=
  match i with
  | 0 => 0xb646d2240b646d22402a94058dc4cdb21680b646d2240
  | 1 => 0xb646d2240b646d22402a84458dc4cdb21680b646d2240
  | 2 => 0xb646d2240b646d224022a4458dc4cdb21680b646d2240
  | 3 => 0xb646d2240b646d2240811285adc4cdb21680b646d2240
  | 4 => 0xb646d2240b646d22408ab44815c4cdb21680b646d2240
  | 5 => 0xb646d2240b646d224089122b15c4cdb21680b646d2240
  | 6 => 0xb646d2240b646d22408112ab15c4cdb21680b646d2240
  | 7 => 0xb646d2240b646d224032a9594c0855b0b680b646d2240
  | _ => 0

def badAt_b25 (i : Nat) : Nat :=
  match i with
  | 0 => 0xb646d2240b646d224070a9694c0855b0b680b646d2240
  | 1 => 0xb646d2240b646d224050294ba19855b0b680b646d2240
  | 2 => 0xb646d2240b646d22400ea35c811855b0b680b646d2240
  | 3 => 0xb646d2240b646d22400ca95ca11855b0b680b646d2240
  | 4 => 0xb646d2240b646d22404ca944a19855b0b680b646d2240
  | 5 => 0xb646d2240b646d22400ca95c429855b0b680b646d2240
  | 6 => 0xb646d2240b646d22404ca15c829855b0b680b646d2240
  | 7 => 0xb646d2240b646d22404c235c829855b0b680b646d2240
  | _ => 0

def badAt_b26 (i : Nat) : Nat :=
  match i with
  | 0 => 0xb646d2240b646d22402ab15c811855b0b680b646d2240
  | 1 => 0xb646d2240b646d224028395ca11855b0b680b646d2240
  | 2 => 0xb646d2240b646d224072b285811855b0b680b646d2240
  | 3 => 0xb646d2240b646d224032b09d811855b0b680b646d2240
  | 4 => 0xb646d2240b646d224012b29d811855b0b680b646d2240
  | 5 => 0xb646d2240b646d224030389da11855b0b680b646d2240
  | 6 => 0xb646d2240b646d224012b2a5419855b0b680b646d2240
  | 7 => 0xb646d2240b646d224030389d429855b0b680b646d2240
  | _ => 0

def badAt_b27 (i : Nat) : Nat :=
  match i with
  | 0 => 0xb646d2240b646d22400cab1d811855b0b680b646d2240
  | 1 => 0xb646d2240b646d224012b360691855b0b680b646d2240
  | 2 => 0xb646d2240b646d224032a9580d1855b0b680b646d2240
  | 3 => 0xb646d2240b646d224072a3600d1855b0b680b646d2240
  | 4 => 0xb646d2240b646d224070a9680d1855b0b680b646d2240
  | 5 => 0xb646d2240b646d224032a1588d1855b0b680b646d2240
  | 6 => 0xb646d2240b646d224012a3588d1855b0b680b646d2240
  | 7 => 0xb646d2240b646d224070a1688d1855b0b680b646d2240
  | _ => 0

def badAt_b28 (i : Nat) : Nat :=
  match i with
  | 0 => 0xb646d2240b646d224010a958ad1855b0b680b646d2240
  | 1 => 0xb646d2240b646d224070a160ad1855b0b680b646d2240
  | 2 => 0xb646d2240b646d224050a9680d9855b0b680b646d2240
  | 3 => 0xb646d2240b646d224012a3604d9855b0b680b646d2240
  | 4 => 0xb646d2240b646d224008895cad1855b0b680b646d2240
  | 5 => 0xb646d2240b646d2240088b1d8d1855b0b680b646d2240
  | 6 => 0xb646d2240b646d22404ca968119855b0b680b646d2240
  | 7 => 0xb646d2240b646d22400ca968519855b0b680b646d2240
  | _ => 0

def badAt_b29 (i : Nat) : Nat :=
  match i with
  | 0 => 0xb646d2240b646d22400ca958529855b0b680b646d2240
  | 1 => 0xb646d2240b646d22402ab805519855b0b680b646d2240
  | 2 => 0xb646d2240b646d2240503959a0a855b0b680b646d2240
  | 3 => 0xb646d2240b646d22404d9344a22855b0b680b646d2240
  | 4 => 0xb646d2240b646d22405296c580a855b0b680b646d2240
  | 5 => 0xb646d2240b646d22405299580ca855b0b680b646d2240
  | 6 => 0xb646d2240b646d22401199684ca855b0b680b646d2240
  | 7 => 0xb646d2240b646d22405193680e2855b0b680b646d2240
  | _ => 0

def badAt_b30 (i : Nat) : Nat :=
  match i with
  | 0 => 0xb646d2240b646d22405193600ea855b0b680b646d2240
  | 1 => 0xb646d2240b646d22405183690e2855b0b680b646d2240
  | 2 => 0xb646d2240b646d22406293444e2855b0b680b646d2240
  | 3 => 0xb646d2240b646d22402199444ea855b0b680b646d2240
  | 4 => 0xb646d2240b646d22404d9368122855b0b680b646d2240
  | 5 => 0xb646d2240b646d22402ea54481944db23680b646d2240
  | 6 => 0xb646d2240b646d22400ea54c81944db23680b646d2240
  | 7 => 0xb646d2240b646d22402c255c82944db23680b646d2240
  | _ => 0

def badAt_b31 (i : Nat) : Nat :=
  match i with
  | 0 => 0xb646d2240b646d22402ab54481944db23680b646d2240
  | 1 => 0xb646d2240b646d2240293944a1944db23680b646d2240
  | 2 => 0xb646d2240b646d224089314ca1944db23680b646d2240
  | 3 => 0xb646d2240b646d224029315ca2144db23680b646d2240
  | 4 => 0xb646d2240b646d224012b29d42144db23680b646d2240
  | 5 => 0xb646d2240b646d2240713285a2144db23680b646d2240
  | 6 => 0xb646d2240b646d224031309da2144db23680b646d2240
  | 7 => 0xb646d2240b646d224071328582944db23680b646d2240
  | _ => 0

def badAt_b32 (i : Nat) : Nat :=
  match i with
  | 0 => 0xb646d2240b646d224031309d82944db23680b646d2240
  | 1 => 0xb646d2240b646d22403029684d944db23680b646d2240
  | 2 => 0xb646d2240b646d224072a5480e144db23680b646d2240
  | 3 => 0xb646d2240b646d2240702548ae144db23680b646d2240
  | 4 => 0xb646d2240b646d22407029484e944db23680b646d2240
  | 5 => 0xb646d2240b646d22408a854c0d944db23680b646d2240
  | 6 => 0xb646d2240b646d2240290944ad944db23680b646d2240
  | 7 => 0xb646d2240b646d224089014cad944db23680b646d2240
  | _ => 0

def badAt_b33 (i : Nat) : Nat :=
  match i with
  | 0 => 0xb646d2240b646d2240298544ae144db23680b646d2240
  | 1 => 0xb646d2240b646d22402ea55812144db23680b646d2240
  | 2 => 0xb646d2240b646d224088321d52944db23680b646d2240
  | 3 => 0xb646d2240b646d22402ab40495944db23680b646d2240
  | 4 => 0xb646d2240b646d22406689444ca305aa3611b646d2240
  | 5 => 0xb646d2240b646d2240650344ae2305aa3611b646d2240
  | 6 => 0xb646d2240b646d224041996c0ca305aa3611b646d2240
  | 7 => 0xb646d2240b646d2240819544aca305aa3611b646d2240
  | _ => 0

def badAt_b34 (i : Nat) : Nat :=
  match i with
  | 0 => 0xb646d2240b646d22408293444da305aa3611b646d2240
  | 1 => 0xb646d2240b646d224082911d4ca305aa3611b646d2240
  | 2 => 0xb646d2240b646d224082910d4da305aa3611b646d2240
  | 3 => 0xb646d2240b646d224041910dae2305aa3611b646d2240
  | 4 => 0xb646d2240b646d22404d996810a305aa3611b646d2240
  | 5 => 0xb646d2240b646d22400d996850a305aa3611b646d2240
  | 6 => 0xb646d2240b646d22404e994811a305aa3611b646d2240
  | 7 => 0xb646d2240b646d22400e994851a305aa3611b646d2240
  | _ => 0

def badAt_b35 (i : Nat) : Nat :=
  match i with
  | 0 => 0xb646d2240b646d22404d9368122305aa3611b646d2240
  | 1 => 0xb646d2240b646d22400d9368522305aa3611b646d2240
  | 2 => 0xb646d2240b646d22400d9548b22305aa3611b646d2240
  | 3 => 0xb646d2240b646d224065396810a305aa3611b646d2240
  | 4 => 0xb646d2240b646d224086b54811a305aa3611b646d2240
  | 5 => 0xb646d2240b646d224085336811a305aa3611b646d2240
  | 6 => 0xb646d2240b646d224084b56811a305aa3611b646d2240
  | 7 => 0xb646d2240b646d224006b94851a305aa3611b646d2240
  | _ => 0

def badAt_b36 (i : Nat) : Nat :=
  match i with
  | 0 => 0xb646d2240b646d224004b96851a305aa3611b646d2240
  | 1 => 0xb646d2240b646d2240053948b1a305aa3611b646d2240
  | 2 => 0xb646d2240b646d224066b548122305aa3611b646d2240
  | 3 => 0xb646d2240b646d2240653368122305aa3611b646d2240
  | 4 => 0xb646d2240b646d224064b568122305aa3611b646d2240
  | 5 => 0xb646d2240b646d22404e981d10a305aa3611b646d2240
  | 6 => 0xb646d2240b646d22400e981d50a305aa3611b646d2240
  | 7 => 0xb646d2240b646d22404e980d11a305aa3611b646d2240
  | _ => 0

def badAt_b37 (i : Nat) : Nat :=
  match i with
  | 0 => 0xb646d2240b646d22400e921d522305aa3611b646d2240
  | 1 => 0xb646d2240b646d22404d912894a305aa3611b646d2240
  | 2 => 0xb646d2240b646d22400d952894a305aa3611b646d2240
  | 3 => 0xb646d2240b646d22400e950895a305aa3611b646d2240
  | 4 => 0xb646d2240b646d22400e851994a305aa3611b646d2240
  | 5 => 0xb646d2240b646d22404c812995a305aa3611b646d2240
  | 6 => 0xb646d2240b646d22400c852995a305aa3611b646d2240
  | 7 => 0xb646d2240b646d22400e885c54a305aa3611b646d2240
  | _ => 0

def badAt_b38 (i : Nat) : Nat :=
  match i with
  | 0 => 0xb646d2240b646d22404e805c94a305aa3611b646d2240
  | 1 => 0xb646d2240b646d22400c886c55a305aa3611b646d2240
  | 2 => 0xb646d2240b646d22404c806c95a305aa3611b646d2240
  | 3 => 0xb646d2240b646d224082951d08b305aa3611b646d2240
  | 4 => 0xb646d2240b646d224085816c4ca70da83811b646d2240
  | 5 => 0xb646d2240b646d224005896c4ca70da83811b646d2240
  | 6 => 0xb646d2240b646d224006894c4da70da83811b646d2240
  | 7 => 0xb646d2240b646d224085014cada70da83811b646d2240
  | _ => 0

def badAt_b39 (i : Nat) : Nat :=
  match i with
  | 0 => 0xb646d2240b646d224005094cada70da83811b646d2240
  | 1 => 0xb646d2240b646d22408d916850a70da83811b646d2240
  | 2 => 0xb646d2240b646d2240053958b0a70da83811b646d2240
  | 3 => 0xb646d2240b646d22408e815950a70da83811b646d2240
  | 4 => 0xb646d2240b646d22408d0159b0a70da83811b646d2240
  | 5 => 0xb646d2240b646d22402e816151a70da83811b646d2240
  | 6 => 0xb646d2240b646d22402e815952270da83811b646d2240
  | 7 => 0xb646d2240b646d224022b16151a70da83811b646d2240
  | _ => 0

def badAt_b40 (i : Nat) : Nat :=
  match i with
  | 0 => 0xb646d2240b646d2240213161b1a70da83811b646d2240
  | 1 => 0xb646d2240b646d224006b22551a70da83811b646d2240
  | 2 => 0xb646d2240b646d224006895c4ca31da83811b646d2240
  | 3 => 0xb646d2240b646d224085015caca31da83811b646d2240
  | 4 => 0xb646d2240b646d224005095caca31da83811b646d2240
  | 5 => 0xb646d2240b646d224040135cae231da83811b646d2240
  | 6 => 0xb646d2240b646d22406681254ca31da83811b646d2240
  | 7 => 0xb646d2240b646d2240650125aca31da83811b646d2240
  | _ => 0

def badAt_b41 (i : Nat) : Nat :=
  match i with
  | 0 => 0xb646d2240b646d224085010dada31da83811b646d2240
  | 1 => 0xb646d2240b646d224066810d4e231da83811b646d2240
  | 2 => 0xb646d2240b646d22406291254ca31da83811b646d2240
  | 3 => 0xb646d2240b646d2240601525aca31da83811b646d2240
  | 4 => 0xb646d2240b646d224060150dae231da83811b646d2240
  | 5 => 0xb646d2240b646d22408c156870a31da83811b646d2240
  | 6 => 0xb646d2240b646d224005396870a31da83811b646d2240
  | 7 => 0xb646d2240b646d2240053958b0a31da83811b646d2240
  | _ => 0

def badAt_b42 (i : Nat) : Nat :=
  match i with
  | 0 => 0xb646d2240b646d224084b56811a31da83811b646d2240
  | 1 => 0xb646d2240b646d224084b16851a31da83811b646d2240
  | 2 => 0xb646d2240b646d224065336812231da83811b646d2240
  | 3 => 0xb646d2240b646d22408e855910a31da83811b646d2240
  | 4 => 0xb646d2240b646d22408e815950a31da83811b646d2240
  | 5 => 0xb646d2240b646d22408d016970a31da83811b646d2240
  | 6 => 0xb646d2240b646d22408d0159b0a31da83811b646d2240
  | 7 => 0xb646d2240b646d22404e836111a31da83811b646d2240
  | _ => 0

def badAt_b43 (i : Nat) : Nat :=
  match i with
  | 0 => 0xb646d2240b646d22404c896911a31da83811b646d2240
  | 1 => 0xb646d2240b646d22408c816951a31da83811b646d2240
  | 2 => 0xb646d2240b646d22404c8161b1a31da83811b646d2240
  | 3 => 0xb646d2240b646d22404e835912231da83811b646d2240
  | 4 => 0xb646d2240b646d22404e922511a31da83811b646d2240
  | 5 => 0xb646d2240b646d224066b42510a31da83811b646d2240
  | 6 => 0xb646d2240b646d224006b22551a31da83811b646d2240
  | 7 => 0xb646d2240b646d2240053225b1a31da83811b646d2240
  | _ => 0

def badAt_b44 (i : Nat) : Nat :=
  match i with
  | 0 => 0xb646d2240b646d224066b40d12231da83811b646d2240
  | 1 => 0xb646d2240b646d224006b40d72231da83811b646d2240
  | 2 => 0xb646d2240b646d22404e806570a31da83811b646d2240
  | 3 => 0xb646d2240b646d224042b84d11a31da83811b646d2240
  | 4 => 0xb646d2240b646d22408e851914a31da83811b646d2240
  | 5 => 0xb646d2240b646d22408c852915a31da83811b646d2240
  | 6 => 0xb646d2240b646d22408c812955a31da83811b646d2240
  | 7 => 0xb646d2240b646d22408c122c55a31da83811b646d2240
  | _ => 0

def badAt_b45 (i : Nat) : Nat :=
  match i with
  | 0 => 0xb646d2240b646d224065322c16231da83811b646d2240
  | 1 => 0xb646d2240b646d224064b42c16231da83811b646d2240
  | 2 => 0xb646d2240b646d224042b85c14a31da83811b646d2240
  | 3 => 0xb646d2240b646d224040b86c15a31da83811b646d2240
  | 4 => 0xb646d2240b646d22408d004d6ac31da83811b646d2240
  | 5 => 0xb646d2240b646d224065322c0a531da83811b646d2240
  | 6 => 0xb646d2240b646d22404e885c08d31da83811b646d2240
  | 7 => 0xb646d2240b646d22408d006c68d31da83811b646d2240
  | _ => 0

def badAt_b46 (i : Nat) : Nat :=
  match i with
  | 0 => 0xb646d2240b646d22407291604ca88db03611b646d2240
  | 1 => 0xb646d2240b646d22401199684ca88db03611b646d2240
  | 2 => 0xb646d2240b646d22405191688ca88db03611b646d2240
  | 3 => 0xb646d2240b646d22407015688ca88db03611b646d2240
  | 4 => 0xb646d2240b646d22401195688ca88db03611b646d2240
  | 5 => 0xb646d2240b646d2240519160aca88db03611b646d2240
  | 6 => 0xb646d2240b646d2240701560aca88db03611b646d2240
  | 7 => 0xb646d2240b646d22401299484da88db03611b646d2240
  | _ => 0

def badAt_b47 (i : Nat) : Nat :=
  match i with
  | 0 => 0xb646d2240b646d22403291604da88db03611b646d2240
  | 1 => 0xb646d2240b646d22405291488da88db03611b646d2240
  | 2 => 0xb646d2240b646d22401295488da88db03611b646d2240
  | 3 => 0xb646d2240b646d22403015688da88db03611b646d2240
  | 4 => 0xb646d2240b646d2240501948ada88db03611b646d2240
  | 5 => 0xb646d2240b646d22403191604ea88db03611b646d2240
  | 6 => 0xb646d2240b646d22405191488ea88db03611b646d2240
  | 7 => 0xb646d2240b646d22407281614ca88db03611b646d2240
  | _ => 0

def badAt_b48 (i : Nat) : Nat :=
  match i with
  | 0 => 0xb646d2240b646d22401285598ca88db03611b646d2240
  | 1 => 0xb646d2240b646d2240710161aca88db03611b646d2240
  | 2 => 0xb646d2240b646d22403101698da88db03611b646d2240
  | 3 => 0xb646d2240b646d22403101598ea88db03611b646d2240
  | 4 => 0xb646d2240b646d224006894c4da88db03611b646d2240
  | 5 => 0xb646d2240b646d224006854c8da88db03611b646d2240
  | 6 => 0xb646d2240b646d224005094cada88db03611b646d2240
  | 7 => 0xb646d2240b646d224042915c8ca88db03611b646d2240
  | _ => 0

def badAt_b49 (i : Nat) : Nat :=
  match i with
  | 0 => 0xb646d2240b646d224040194cada88db03611b646d2240
  | 1 => 0xb646d2240b646d224012941d8ca88db03611b646d2240
  | 2 => 0xb646d2240b646d2240701425aca88db03611b646d2240
  | 3 => 0xb646d2240b646d2240501225ada88db03611b646d2240
  | 4 => 0xb646d2240b646d224030181d4ea88db03611b646d2240
  | 5 => 0xb646d2240b646d224050121d8ea88db03611b646d2240
  | 6 => 0xb646d2240b646d224030141d8ea88db03611b646d2240
  | 7 => 0xb646d2240b646d2240710065aca88db03611b646d2240
  | _ => 0

def badAt_b50 (i : Nat) : Nat :=
  match i with
  | 0 => 0xb646d2240b646d224031005d8ea88db03611b646d2240
  | 1 => 0xb646d2240b646d224066b56010a88db03611b646d2240
  | 2 => 0xb646d2240b646d224065396810a88db03611b646d2240
  | 3 => 0xb646d2240b646d22402e856111a88db03611b646d2240
  | 4 => 0xb646d2240b646d22402d096911a88db03611b646d2240
  | 5 => 0xb646d2240b646d22402d095912a88db03611b646d2240
  | 6 => 0xb646d2240b646d224022b56111a88db03611b646d2240
  | 7 => 0xb646d2240b646d22402d942512a88db03611b646d2240
  | _ => 0

def badAt_b51 (i : Nat) : Nat :=
  match i with
  | 0 => 0xb646d2240b646d22402c181d52a88db03611b646d2240
  | 1 => 0xb646d2240b646d22402d085d12a88db03611b646d2240
  | 2 => 0xb646d2240b646d224012b84855a88db03611b646d2240
  | 3 => 0xb646d2240b646d224052b04895a88db03611b646d2240
  | 4 => 0xb646d2240b646d22404e980c15a88db03611b646d2240
  | 5 => 0xb646d2240b646d22404d980c16a88db03611b646d2240
  | 6 => 0xb646d2240b646d22402d085c16a88db03611b646d2240
  | 7 => 0xb646d2240b646d22405192a816388db03611b646d2240
  | _ => 0

def badAt_b52 (i : Nat) : Nat :=
  match i with
  | 0 => 0xb646d2240b646d22401192a856388db03611b646d2240
  | 1 => 0xb646d2240b646d224041a84c16b88db03611b646d2240
  | 2 => 0xb646d2240b646d224006829c56388db03611b646d2240
  | 3 => 0xb646d2240b646d22401282994e588db03611b646d2240
  | 4 => 0xb646d2240b646d22407295600ca885b0b611b646d2240
  | 5 => 0xb646d2240b646d22401195688ca885b0b611b646d2240
  | 6 => 0xb646d2240b646d2240119560aca885b0b611b646d2240
  | 7 => 0xb646d2240b646d22407285610ca885b0b611b646d2240
  | _ => 0

def badAt_b53 (i : Nat) : Nat :=
  match i with
  | 0 => 0xb646d2240b646d22407109690ca885b0b611b646d2240
  | 1 => 0xb646d2240b646d22405283610da885b0b611b646d2240
  | 2 => 0xb646d2240b646d22403285610da885b0b611b646d2240
  | 3 => 0xb646d2240b646d22405283418da885b0b611b646d2240
  | 4 => 0xb646d2240b646d22403285418da885b0b611b646d2240
  | 5 => 0xb646d2240b646d22401085698da885b0b611b646d2240
  | 6 => 0xb646d2240b646d2240508941ada885b0b611b646d2240
  | 7 => 0xb646d2240b646d2240310941ada885b0b611b646d2240
  | _ => 0

def badAt_b54 (i : Nat) : Nat :=
  match i with
  | 0 => 0xb646d2240b646d2240108561ada885b0b611b646d2240
  | 1 => 0xb646d2240b646d22407103610ea885b0b611b646d2240
  | 2 => 0xb646d2240b646d22407085610ea885b0b611b646d2240
  | 3 => 0xb646d2240b646d22407103418ea885b0b611b646d2240
  | 4 => 0xb646d2240b646d224005095caca885b0b611b646d2240
  | 5 => 0xb646d2240b646d224004895c4ea885b0b611b646d2240
  | 6 => 0xb646d2240b646d224005035c8ea885b0b611b646d2240
  | 7 => 0xb646d2240b646d224042995c0ca885b0b611b646d2240
  | _ => 0

def badAt_b55 (i : Nat) : Nat :=
  match i with
  | 0 => 0xb646d2240b646d22402199444ea885b0b611b646d2240
  | 1 => 0xb646d2240b646d22402195448ea885b0b611b646d2240
  | 2 => 0xb646d2240b646d224012941d8ca885b0b611b646d2240
  | 3 => 0xb646d2240b646d22407280654ca885b0b611b646d2240
  | 4 => 0xb646d2240b646d224011085daca885b0b611b646d2240
  | 5 => 0xb646d2240b646d2240710065aca885b0b611b646d2240
  | 6 => 0xb646d2240b646d224050885d0ea885b0b611b646d2240
  | 7 => 0xb646d2240b646d22407080654ea885b0b611b646d2240
  | _ => 0

def badAt_b56 (i : Nat) : Nat :=
  match i with
  | 0 => 0xb646d2240b646d224031005d8ea885b0b611b646d2240
  | 1 => 0xb646d2240b646d224065396810a885b0b611b646d2240
  | 2 => 0xb646d2240b646d22400e836151a885b0b611b646d2240
  | 3 => 0xb646d2240b646d22400c896951a885b0b611b646d2240
  | 4 => 0xb646d2240b646d22404c895912a885b0b611b646d2240
  | 5 => 0xb646d2240b646d224022b56111a885b0b611b646d2240
  | 6 => 0xb646d2240b646d224021396911a885b0b611b646d2240
  | 7 => 0xb646d2240b646d22400e981d50a885b0b611b646d2240
  | _ => 0

def badAt_b57 (i : Nat) : Nat :=
  match i with
  | 0 => 0xb646d2240b646d22404e922511a885b0b611b646d2240
  | 1 => 0xb646d2240b646d22400d922552a885b0b611b646d2240
  | 2 => 0xb646d2240b646d22400e885d50a885b0b611b646d2240
  | 3 => 0xb646d2240b646d224021385d12a885b0b611b646d2240
  | 4 => 0xb646d2240b646d224072b06054a885b0b611b646d2240
  | 5 => 0xb646d2240b646d224071306894a885b0b611b646d2240
  | 6 => 0xb646d2240b646d22400e981c54a885b0b611b646d2240
  | 7 => 0xb646d2240b646d22400c885c56a885b0b611b646d2240
  | _ => 0

def badAt_b58 (i : Nat) : Nat :=
  match i with
  | 0 => 0xb646d2240b646d22404c805c96a885b0b611b646d2240
  | 1 => 0xb646d2240b646d224022b84455a885b0b611b646d2240
  | 2 => 0xb646d2240b646d224021305c96a885b0b611b646d2240
  | 3 => 0xb646d2240b646d22403195680a3885b0b611b646d2240
  | 4 => 0xb646d2240b646d22405283590a3885b0b611b646d2240
  | 5 => 0xb646d2240b646d22403285590a3885b0b611b646d2240
  | 6 => 0xb646d2240b646d2240648544aa3885b0b611b646d2240
  | 7 => 0xb646d2240b646d224005035caa3885b0b611b646d2240
  | _ => 0

def badAt_b59 (i : Nat) : Nat :=
  match i with
  | 0 => 0xb646d2240b646d224022955c0a3885b0b611b646d2240
  | 1 => 0xb646d2240b646d2240219544aa3885b0b611b646d2240
  | 2 => 0xb646d2240b646d224031005daa3885b0b611b646d2240
  | 3 => 0xb646d2240b646d224064a568123885b0b611b646d2240
  | 4 => 0xb646d2240b646d224021a569123885b0b611b646d2240
  | 5 => 0xb646d2240b646d224040a95912b885b0b611b646d2240
  | 6 => 0xb646d2240b646d224041a36112b885b0b611b646d2240
  | 7 => 0xb646d2240b646d224021a94152b885b0b611b646d2240
  | _ => 0

def badAt_b60 (i : Nat) : Nat :=
  match i with
  | 0 => 0xb646d2240b646d224022a05d523885b0b611b646d2240
  | 1 => 0xb646d2240b646d224040a85d12b885b0b611b646d2240
  | 2 => 0xb646d2240b646d224006829d523885b0b611b646d2240
  | 3 => 0xb646d2240b646d22406502a512b885b0b611b646d2240
  | 4 => 0xb646d2240b646d224042929d123885b0b611b646d2240
  | 5 => 0xb646d2240b646d224022909d523885b0b611b646d2240
  | 6 => 0xb646d2240b646d22404192a512b885b0b611b646d2240
  | 7 => 0xb646d2240b646d22402190a552b885b0b611b646d2240
  | _ => 0

def badAt_b61 (i : Nat) : Nat :=
  match i with
  | 0 => 0xb646d2240b646d22403190a8563885b0b611b646d2240
  | 1 => 0xb646d2240b646d22401192a056b885b0b611b646d2240
  | 2 => 0xb646d2240b646d224021a84456b885b0b611b646d2240
  | 3 => 0xb646d2240b646d224040a05c96b885b0b611b646d2240
  | 4 => 0xb646d2240b646d2240668284563885b0b611b646d2240
  | 5 => 0xb646d2240b646d224022b56109c885b0b611b646d2240
  | 6 => 0xb646d2240b646d22400d085da8c885b0b611b646d2240
  | 7 => 0xb646d2240b646d224041a941acc885b0b611b646d2240
  | _ => 0

def badAt_b62 (i : Nat) : Nat :=
  match i with
  | 0 => 0xb646d2240b646d224042a3610dc885b0b611b646d2240
  | 1 => 0xb646d2240b646d224040a9690dc885b0b611b646d2240
  | 2 => 0xb646d2240b646d22400502a5adc885b0b611b646d2240
  | 3 => 0xb646d2240b646d22404292a50dc885b0b611b646d2240
  | 4 => 0xb646d2240b646d22400d02a995c885b0b611b646d2240
  | 5 => 0xb646d2240b646d22404e885c08d885b0b611b646d2240
  | 6 => 0xb646d2240b646d22400d085ca8d885b0b611b646d2240
  | 7 => 0xb646d2240b646d22405282818dd885b0b611b646d2240
  | _ => 0

def badAt_b63 (i : Nat) : Nat :=
  match i with
  | 0 => 0xb646d2240b646d2240119548ae2285b23611b646d2240
  | 1 => 0xb646d2240b646d22407085690e2285b23611b646d2240
  | 2 => 0xb646d2240b646d224086854c0da285b23611b646d2240
  | 3 => 0xb646d2240b646d2240848544ada285b23611b646d2240
  | 4 => 0xb646d2240b646d224085035c0ea285b23611b646d2240
  | 5 => 0xb646d2240b646d224042935c0e2285b23611b646d2240
  | 6 => 0xb646d2240b646d224072940d0e2285b23611b646d2240
  | 7 => 0xb646d2240b646d224052884d0da285b23611b646d2240
  | _ => 0

def badAt_b64 (i : Nat) : Nat :=
  match i with
  | 0 => 0xb646d2240b646d224072804d4e2285b23611b646d2240
  | 1 => 0xb646d2240b646d224085336811a285b23611b646d2240
  | 2 => 0xb646d2240b646d22400e8359522285b23611b646d2240
  | 3 => 0xb646d2240b646d224080b56911a285b23611b646d2240
  | 4 => 0xb646d2240b646d224082b34151a285b23611b646d2240
  | 5 => 0xb646d2240b646d224012b219562285b23611b646d2240
  | 6 => 0xb646d2240b646d22400e921c562285b23611b646d2240
  | 7 => 0xb646d2240b646d22404e804c95a285b23611b646d2240
  | _ => 0

def badAt_b65 (i : Nat) : Nat :=
  match i with
  | 0 => 0xb646d2240b646d224080b05c56a285b23611b646d2240
  | 1 => 0xb646d2240b646d224005a96850b285b23611b646d2240
  | 2 => 0xb646d2240b646d224081a34152b285b23611b646d2240
  | 3 => 0xb646d2240b646d224006a81d50b285b23611b646d2240
  | 4 => 0xb646d2240b646d224011a86854b285b23611b646d2240
  | 5 => 0xb646d2240b646d22403109690da08db23611b646d2240
  | 6 => 0xb646d2240b646d22403109590ea08db23611b646d2240
  | 7 => 0xb646d2240b646d224022915c4e208db23611b646d2240
  | _ => 0

def badAt_b66 (i : Nat) : Nat :=
  match i with
  | 0 => 0xb646d2240b646d22402199444ea08db23611b646d2240
  | 1 => 0xb646d2240b646d22407298054ca08db23611b646d2240
  | 2 => 0xb646d2240b646d22407292054e208db23611b646d2240
  | 3 => 0xb646d2240b646d224032805d4e208db23611b646d2240
  | 4 => 0xb646d2240b646d224064396850a08db23611b646d2240
  | 5 => 0xb646d2240b646d22402e805d52208db23611b646d2240
  | 6 => 0xb646d2240b646d224085015ca8b08db23611b646d2240
  | 7 => 0xb646d2240b646d22402195448ab08db23611b646d2240
  | _ => 0

def badAt_b67 (i : Nat) : Nat :=
  match i with
  | 0 => 0xb646d2240b646d224085a56810b08db23611b646d2240
  | 1 => 0xb646d2240b646d224085a16850b08db23611b646d2240
  | 2 => 0xb646d2240b646d224085a54812b08db23611b646d2240
  | 3 => 0xb646d2240b646d224085a20552b08db23611b646d2240
  | 4 => 0xb646d2240b646d224085029d12b08db23611b646d2240
  | 5 => 0xb646d2240b646d224080129d52b08db23611b646d2240
  | 6 => 0xb646d2240b646d224072a80154b08db23611b646d2240
  | 7 => 0xb646d2240b646d224080129c56b08db23611b646d2240
  | _ => 0

def badAt_b68 (i : Nat) : Nat :=
  match i with
  | 0 => 0xb646d2240b646d224066a8054cc08db23611b646d2240
  | 1 => 0xb646d2240b646d22402298854dc08db23611b646d2240
  | 2 => 0xb646d2240b646d22403195680a3685b0b811b646d2240
  | 3 => 0xb646d2240b646d224085321d12a2c5b20691b646d2240
  | 4 => 0xb646d2240b646d22406299444ca0cdb20691b646d2240
  | 5 => 0xb646d2240b646d224085321d12a0cdb20691b646d2240
  | 6 => 0xb646d2240b646d224066a4058cc0cdb20691b646d2240
  | 7 => 0xb646d2240b646d22406295448ca4c5320a99b646d2240
  | _ => 0

def badAt_b69 (i : Nat) : Nat :=
  match i with
  | 0 => 0xb646d2240b646d224085aa0d0d44c5320a99b646d2240
  | 1 => 0xb646d224062408b56952b3616808ddb12240b646d2240
  | 2 => 0xb646d2240090b0b95952b3616808ddb12240b646d2240
  | 3 => 0xb646d22400ab45894c52b3616808ddb12240b646d2240
  | 4 => 0xb646d2240b5328462131d46b8808ddb12240b646d2240
  | 5 => 0xb646d22403130a5a1931d46b8808ddb12240b646d2240
  | 6 => 0xb646d224062a3444e131d46b8808ddb12240b646d2240
  | 7 => 0xb646d2240b5329812131d46b8808ddb12240b646d2240
  | _ => 0

def badAt_b70 (i : Nat) : Nat :=
  match i with
  | 0 => 0xb646d224005336072a31d46b8808ddb12240b646d2240
  | 1 => 0xb646d2240b4322151a31d46b8808ddb12240b646d2240
  | 2 => 0xb646d224060336152a31d46b8808ddb12240b646d2240
  | 3 => 0xb646d224040336172a31d46b8808ddb12240b646d2240
  | 4 => 0xb646d224030381956a31d46b8808ddb12240b646d2240
  | 5 => 0xb646d2240b5328481952994b6808ddb12240b646d2240
  | 6 => 0xb646d2240213b056a152994b6808ddb12240b646d2240
  | 7 => 0xb646d2240b5329812152994b6808ddb12240b646d2240
  | _ => 0

def badAt_b71 (i : Nat) : Nat :=
  match i with
  | 0 => 0xb646d224029396811952994b6808ddb12240b646d2240
  | 1 => 0xb646d2240203b1956252994b6808ddb12240b646d2240
  | 2 => 0xb646d224029095912b52994b6808ddb12240b646d2240
  | 3 => 0xb646d22403285590e231d0ab8118ddb12240b646d2240
  | 4 => 0xb646d22403109590ea31d0ab8118ddb12240b646d2240
  | 5 => 0xb646d224005d22b52231d0ab8118ddb12240b646d2240
  | 6 => 0xb646d224006422b55a31d0ab8118ddb12240b646d2240
  | 7 => 0xb646d2240b500a170b31d0ab8118ddb12240b646d2240
  | _ => 0

def badAt_b72 (i : Nat) : Nat :=
  match i with
  | 0 => 0xb646d22406a856110b31d0ab8118ddb12240b646d2240
  | 1 => 0xb646d224004a56b81c31d0ab8118ddb12240b646d2240
  | 2 => 0xb646d2240303419aa531d0ab8118ddb12240b646d2240
  | 3 => 0xb646d224065314c82a11d2ab8118ddb12240b646d2240
  | 4 => 0xb646d2240b4b40172211d2ab8118ddb12240b646d2240
  | 5 => 0xb646d224061384c16a11d2ab8118ddb12240b646d2240
  | 6 => 0xb646d22406a85610cc11d2ab8118ddb12240b646d2240
  | 7 => 0xb646d224020286b55c11d2ab8118ddb12240b646d2240
  | _ => 0

def badAt_b73 (i : Nat) : Nat :=
  match i with
  | 0 => 0xb646d224069314ca2151d283a218ddb12240b646d2240
  | 1 => 0xb646d224008b55ca2151d283a218ddb12240b646d2240
  | 2 => 0xb646d224062b54c0a151d283a218ddb12240b646d2240
  | 3 => 0xb646d22400ab54872151d283a218ddb12240b646d2240
  | 4 => 0xb646d224065380d12a51d283a218ddb12240b646d2240
  | 5 => 0xb646d224052b04895a51d283a218ddb12240b646d2240
  | 6 => 0xb646d224006b40c95a51d283a218ddb12240b646d2240
  | 7 => 0xb646d224065380c16a51d283a218ddb12240b646d2240
  | _ => 0

def badAt_b74 (i : Nat) : Nat :=
  match i with
  | 0 => 0xb646d224004b81c56a51d283a218ddb12240b646d2240
  | 1 => 0xb646d224068194ca1351d283a218ddb12240b646d2240
  | 2 => 0xb646d224052995808b51d283a218ddb12240b646d2240
  | 3 => 0xb646d224052916068b51d283a218ddb12240b646d2240
  | 4 => 0xb646d224052915888b51d283a218ddb12240b646d2240
  | 5 => 0xb646d22405019486ab51d283a218ddb12240b646d2240
  | 6 => 0xb646d2240b4180c69351d283a218ddb12240b646d2240
  | 7 => 0xb646d224065094c0ab51d283a218ddb12240b646d2240
  | _ => 0

def badAt_b75 (i : Nat) : Nat :=
  match i with
  | 0 => 0xb646d2240b412a071351d283a218ddb12240b646d2240
  | 1 => 0xb646d224062a46510b51d283a218ddb12240b646d2240
  | 2 => 0xb646d22406112a512b51d283a218ddb12240b646d2240
  | 3 => 0xb646d22406a444816b51d283a218ddb12240b646d2240
  | 4 => 0xb646d224062954388c51d283a218ddb12240b646d2240
  | 5 => 0xb646d22400a96e054c51d283a218ddb12240b646d2240
  | 6 => 0xb646d22400ab41994c51d283a218ddb12240b646d2240
  | 7 => 0xb646d22406a980354c51d283a218ddb12240b646d2240
  | _ => 0

def badAt_b76 (i : Nat) : Nat :=
  match i with
  | 0 => 0xb646d224006b41c88d51d283a218ddb12240b646d2240
  | 1 => 0xb646d224066b80c09551d283a218ddb12240b646d2240
  | 2 => 0xb646d22406ab46010d51d283a218ddb12240b646d2240
  | 3 => 0xb646d22401089694da12a94b6118ddb12240b646d2240
  | 4 => 0xb646d22401086e956212a94b6118ddb12240b646d2240
  | 5 => 0xb646d22408c80a955c12a94b6118ddb12240b646d2240
  | 6 => 0xb646d224051d0a980b52a3438198ddb12240b646d2240
  | 7 => 0xb646d224062a84c15352a3438198ddb12240b646d2240
  | _ => 0

def badAt_b77 (i : Nat) : Nat :=
  match i with
  | 0 => 0xb646d224009d8684cc52a3438198ddb12240b646d2240
  | 1 => 0xb646d224042404d6ab32a5438198ddb12240b646d2240
  | 2 => 0xb646d224061194b12a50294ba198ddb12240b646d2240
  | 3 => 0xb646d224062444b16a50294ba198ddb12240b646d2240
  | 4 => 0xb646d22408e940570a1133688998ddb12240b646d2240
  | 5 => 0xb646d224030156b62231d82b0918ddb12240b646d2240
  | 6 => 0xb646d224004b55ca2231d82b0918ddb12240b646d2240
  | 7 => 0xb646d224031306562a31d82b0918ddb12240b646d2240
  | _ => 0

def badAt_b78 (i : Nat) : Nat :=
  match i with
  | 0 => 0xb646d22404296c494a31d82b0918ddb12240b646d2240
  | 1 => 0xb646d224012a56160b11d22b8918ddb12240b646d2240
  | 2 => 0xb646d2240683561a0c11d22b8918ddb12240b646d2240
  | 3 => 0xb646d22401283614da11d80ba918ddb12240b646d2240
  | 4 => 0xb646d2240b4381950a11d80ba918ddb12240b646d2240
  | 5 => 0xb646d22401086e956211d80ba918ddb12240b646d2240
  | 6 => 0xb646d224010a56162b11d80ba918ddb12240b646d2240
  | 7 => 0xb646d224029016172b11d80ba918ddb12240b646d2240
  | _ => 0

def badAt_b79 (i : Nat) : Nat :=
  match i with
  | 0 => 0xb646d224022409956b11d80ba918ddb12240b646d2240
  | 1 => 0xb646d22404032a995c11d80ba918ddb12240b646d2240
  | 2 => 0xb646d22400ab21c56151d203aa18ddb12240b646d2240
  | 3 => 0xb646d224051d0a980b51d203aa18ddb12240b646d2240
  | 4 => 0xb646d2240653160a8c51d203aa18ddb12240b646d2240
  | 5 => 0xb646d224004a9684dc51d203aa18ddb12240b646d2240
  | 6 => 0xb646d22400916e894c51d203aa18ddb12240b646d2240
  | 7 => 0xb646d224009322995c51d203aa18ddb12240b646d2240
  | _ => 0

def badAt_b80 (i : Nat) : Nat :=
  match i with
  | 0 => 0xb646d224052b09980d51d203aa18ddb12240b646d2240
  | 1 => 0xb646d224066b08c81551d203aa18ddb12240b646d2240
  | 2 => 0xb646d2240b4809c4e131d403aa18ddb12240b646d2240
  | 3 => 0xb646d22400ab35852131d403aa18ddb12240b646d2240
  | 4 => 0xb646d224009336872131d403aa18ddb12240b646d2240
  | 5 => 0xb646d224004a96871331d403aa18ddb12240b646d2240
  | 6 => 0xb646d224028195ca1351d2038a98ddb12240b646d2240
  | 7 => 0xb646d2240b5005c88b51d2038a98ddb12240b646d2240
  | _ => 0

def badAt_b81 (i : Nat) : Nat :=
  match i with
  | 0 => 0xb646d224004a9684dc51d2038a98ddb12240b646d2240
  | 1 => 0xb646d22400ab84c61551d2038a98ddb12240b646d2240
  | 2 => 0xb646d224008b45ca2551d2038a98ddb12240b646d2240
  | 3 => 0xb646d224006835c8935283438998ddb12240b646d2240
  | 4 => 0xb646d224030256162b3285438998ddb12240b646d2240
  | 5 => 0xb646d22400a856170b3285438998ddb12240b646d2240
  | 6 => 0xb646d22400682a57133285438998ddb12240b646d2240
  | 7 => 0xb646d224010a56162b12854b8998ddb12240b646d2240
  | _ => 0

def badAt_b82 (i : Nat) : Nat :=
  match i with
  | 0 => 0xb646d224009396960c508943a998ddb12240b646d2240
  | 1 => 0xb646d22406029694cc508943a998ddb12240b646d2240
  | 2 => 0xb646d22403029684d9310943a998ddb12240b646d2240
  | 3 => 0xb646d224044296870b310943a998ddb12240b646d2240
  | 4 => 0xb646d224004b958a94310943a998ddb12240b646d2240
  | 5 => 0xb646d224010a96961311094ba998ddb12240b646d2240
  | 6 => 0xb646d224020296971311094ba998ddb12240b646d2240
  | 7 => 0xb646d224060194ba9411094ba998ddb12240b646d2240
  | _ => 0

def badAt_b83 (i : Nat) : Nat :=
  match i with
  | 0 => 0xb646d224071506888b2ab944611715aa3240b646d2240
  | 1 => 0xb646d224085a34442bb48523099715aa3240b646d2240
  | 2 => 0xb646d22400a936341cb531086a151daa3240b646d2240
  | 3 => 0xb646d2240050363b1a2dd12889151daa3240b646d2240
  | 4 => 0xb646d2240691805b0b52836309951daa3240b646d2240
  | 5 => 0xb646d224060a12995352836309951daa3240b646d2240
  | 6 => 0xb646d22402029694dc0e894c69151daa3240b646d2240
  | 7 => 0xb646d22402245416abb513180e251daa3240b646d2240
  | _ => 0

def badAt_b84 (i : Nat) : Nat :=
  match i with
  | 0 => 0xb646d22406423284e582915c4ca51daa3240b646d2240
  | 1 => 0xb646d224066a1488d488d6c44294cdb21680b646d2240
  | 2 => 0xb646d2240219b1216350329d829855b0b680b646d2240
  | 3 => 0xb646d224010845dae2283968519855b0b680b646d2240
  | _ => 0

def badAt (i : Nat) : Nat :=
  if i < 676 then
    if i < 336 then
      if i < 168 then
        if i < 80 then
          if i < 40 then
            if i < 16 then
              if i < 8 then
                badAt_b0 (i - 0)
              else
                badAt_b1 (i - 8)
            else
              if i < 24 then
                badAt_b2 (i - 16)
              else
                if i < 32 then
                  badAt_b3 (i - 24)
                else
                  badAt_b4 (i - 32)
          else
            if i < 56 then
              if i < 48 then
                badAt_b5 (i - 40)
              else
                badAt_b6 (i - 48)
            else
              if i < 64 then
                badAt_b7 (i - 56)
              else
                if i < 72 then
                  badAt_b8 (i - 64)
                else
                  badAt_b9 (i - 72)
        else
          if i < 120 then
            if i < 96 then
              if i < 88 then
                badAt_b10 (i - 80)
              else
                badAt_b11 (i - 88)
            else
              if i < 104 then
                badAt_b12 (i - 96)
              else
                if i < 112 then
                  badAt_b13 (i - 104)
                else
                  badAt_b14 (i - 112)
          else
            if i < 144 then
              if i < 128 then
                badAt_b15 (i - 120)
              else
                if i < 136 then
                  badAt_b16 (i - 128)
                else
                  badAt_b17 (i - 136)
            else
              if i < 152 then
                badAt_b18 (i - 144)
              else
                if i < 160 then
                  badAt_b19 (i - 152)
                else
                  badAt_b20 (i - 160)
      else
        if i < 248 then
          if i < 208 then
            if i < 184 then
              if i < 176 then
                badAt_b21 (i - 168)
              else
                badAt_b22 (i - 176)
            else
              if i < 192 then
                badAt_b23 (i - 184)
              else
                if i < 200 then
                  badAt_b24 (i - 192)
                else
                  badAt_b25 (i - 200)
          else
            if i < 224 then
              if i < 216 then
                badAt_b26 (i - 208)
              else
                badAt_b27 (i - 216)
            else
              if i < 232 then
                badAt_b28 (i - 224)
              else
                if i < 240 then
                  badAt_b29 (i - 232)
                else
                  badAt_b30 (i - 240)
        else
          if i < 288 then
            if i < 264 then
              if i < 256 then
                badAt_b31 (i - 248)
              else
                badAt_b32 (i - 256)
            else
              if i < 272 then
                badAt_b33 (i - 264)
              else
                if i < 280 then
                  badAt_b34 (i - 272)
                else
                  badAt_b35 (i - 280)
          else
            if i < 312 then
              if i < 296 then
                badAt_b36 (i - 288)
              else
                if i < 304 then
                  badAt_b37 (i - 296)
                else
                  badAt_b38 (i - 304)
            else
              if i < 320 then
                badAt_b39 (i - 312)
              else
                if i < 328 then
                  badAt_b40 (i - 320)
                else
                  badAt_b41 (i - 328)
    else
      if i < 504 then
        if i < 416 then
          if i < 376 then
            if i < 352 then
              if i < 344 then
                badAt_b42 (i - 336)
              else
                badAt_b43 (i - 344)
            else
              if i < 360 then
                badAt_b44 (i - 352)
              else
                if i < 368 then
                  badAt_b45 (i - 360)
                else
                  badAt_b46 (i - 368)
          else
            if i < 392 then
              if i < 384 then
                badAt_b47 (i - 376)
              else
                badAt_b48 (i - 384)
            else
              if i < 400 then
                badAt_b49 (i - 392)
              else
                if i < 408 then
                  badAt_b50 (i - 400)
                else
                  badAt_b51 (i - 408)
        else
          if i < 456 then
            if i < 432 then
              if i < 424 then
                badAt_b52 (i - 416)
              else
                badAt_b53 (i - 424)
            else
              if i < 440 then
                badAt_b54 (i - 432)
              else
                if i < 448 then
                  badAt_b55 (i - 440)
                else
                  badAt_b56 (i - 448)
          else
            if i < 480 then
              if i < 464 then
                badAt_b57 (i - 456)
              else
                if i < 472 then
                  badAt_b58 (i - 464)
                else
                  badAt_b59 (i - 472)
            else
              if i < 488 then
                badAt_b60 (i - 480)
              else
                if i < 496 then
                  badAt_b61 (i - 488)
                else
                  badAt_b62 (i - 496)
      else
        if i < 592 then
          if i < 544 then
            if i < 520 then
              if i < 512 then
                badAt_b63 (i - 504)
              else
                badAt_b64 (i - 512)
            else
              if i < 528 then
                badAt_b65 (i - 520)
              else
                if i < 536 then
                  badAt_b66 (i - 528)
                else
                  badAt_b67 (i - 536)
          else
            if i < 568 then
              if i < 552 then
                badAt_b68 (i - 544)
              else
                if i < 560 then
                  badAt_b69 (i - 552)
                else
                  badAt_b70 (i - 560)
            else
              if i < 576 then
                badAt_b71 (i - 568)
              else
                if i < 584 then
                  badAt_b72 (i - 576)
                else
                  badAt_b73 (i - 584)
        else
          if i < 632 then
            if i < 608 then
              if i < 600 then
                badAt_b74 (i - 592)
              else
                badAt_b75 (i - 600)
            else
              if i < 616 then
                badAt_b76 (i - 608)
              else
                if i < 624 then
                  badAt_b77 (i - 616)
                else
                  badAt_b78 (i - 624)
          else
            if i < 656 then
              if i < 640 then
                badAt_b79 (i - 632)
              else
                if i < 648 then
                  badAt_b80 (i - 640)
                else
                  badAt_b81 (i - 648)
            else
              if i < 664 then
                badAt_b82 (i - 656)
              else
                if i < 672 then
                  badAt_b83 (i - 664)
                else
                  badAt_b84 (i - 672)
  else 0

def leafBad : List Nat := (List.range 676).map badAt

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
def leafGood : List Nat := [
  0x6480a552b11d80ba91b6408b6118ddb12240b646d2240,0x9db2025332a6c5421b6444b6808ddb12240b646d2240,0x8c141ca8d5016e0a8db6408b6118ddb12240b646d2240,
  0xb4344889c32a81915331d46b8808ddb12240b646d2240,0xab45894c42414b6a9b6444b6808ddb12240b646d2240,0x51d0a026b8cab05419b6444b6808ddb12240b646d2240,
  0x8c141ca8d28141c96bb6408b6118ddb12240b646d2240,0x22a4650dc51d08ba21b6444b6808ddb12240b646d2240,0xb418984cc50a16b81951d8ab2408ddb12240b646d2240,
  0xb6421909350a6c5a2151d8ab2408ddb12240b646d2240,0x6888d71351d22b0a151d8ab2408ddb12240b646d2240]
def goodAt_b0 (i : Nat) : Nat :=
  match i with
  | 0 => 0x6480a552b11d80ba91b6408b6118ddb12240b646d2240
  | 1 => 0x9db2025332a6c5421b6444b6808ddb12240b646d2240
  | 2 => 0x8c141ca8d5016e0a8db6408b6118ddb12240b646d2240
  | 3 => 0xb4344889c32a81915331d46b8808ddb12240b646d2240
  | 4 => 0xab45894c42414b6a9b6444b6808ddb12240b646d2240
  | 5 => 0x51d0a026b8cab05419b6444b6808ddb12240b646d2240
  | 6 => 0x8c141ca8d28141c96bb6408b6118ddb12240b646d2240
  | 7 => 0x22a4650dc51d08ba21b6444b6808ddb12240b646d2240
  | _ => 0

def goodAt_b1 (i : Nat) : Nat :=
  match i with
  | 0 => 0xb418984cc50a16b81951d8ab2408ddb12240b646d2240
  | 1 => 0xb6421909350a6c5a2151d8ab2408ddb12240b646d2240
  | 2 => 0x6888d71351d22b0a151d8ab2408ddb12240b646d2240
  | _ => 0

def goodAt (i : Nat) : Nat :=
  if i < 11 then
    if i < 8 then
      goodAt_b0 (i - 0)
    else
      goodAt_b1 (i - 8)
  else 0

namespace T0
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
def autSyms : List Nat := [
  0x1634458d1163440,0x1634458d1163443,0x1634458d1163444,0x12b444ad112b441,
  0x12b444ad112b442,0x12b444ad112b445,0x15c44571115c441,0x15c44571115c442,
  0x15c44571115c445,0xec443b110ec440,0xec443b110ec443,0xec443b110ec444,
  0x11d44475111d440,0x11d44475111d443,0x11d44475111d444,0xe54439510e5441,
  0xe54439510e5442,0xe54439510e5445,0x1632858ca163280,0x1632858ca163283,
  0x1632858ca163284,0x12b284aca12b281,0x12b284aca12b282,0x12b284aca12b285,
  0x15c28570a15c281,0x15c28570a15c282,0x15c28570a15c285,0xec283b0a0ec280,
  0xec283b0a0ec283,0xec283b0a0ec284,0x11d28474a11d280,0x11d28474a11d283,
  0x11d28474a11d284,0xe528394a0e5281,0xe528394a0e5282,0xe528394a0e5285,
  0x16340d8d0363408,0x16340d8d036340b,0x16340d8d036340c,0x12b40cad032b409,
  0x12b40cad032b40a,0x12b40cad032b40d,0x15c40d71035c409,0x15c40d71035c40a,
  0x15c40d71035c40d,0xec40bb102ec408,0xec40bb102ec40b,0xec40bb102ec40c,
  0x11d40c75031d408,0x11d40c75031d40b,0x11d40c75031d40c,0xe540b9502e5409,
  0xe540b9502e540a,0xe540b9502e540d,0x16308d8c2363088,0x16308d8c236308b,
  0x16308d8c236308c,0x12b08cac232b089,0x12b08cac232b08a,0x12b08cac232b08d,
  0x15c08d70235c089,0x15c08d70235c08a,0x15c08d70235c08d,0xec08bb022ec088,
  0xec08bb022ec08b,0xec08bb022ec08c,0x11d08c74231d088,0x11d08c74231d08b,
  0x11d08c74231d08c,0xe508b9422e5089,0xe508b9422e508a,0xe508b9422e508d,
  0x1632158c8563210,0x1632158c8563213,0x1632158c8563214,0x12b214ac852b211,
  0x12b214ac852b212,0x12b214ac852b215,0x15c21570855c211,0x15c21570855c212,
  0x15c21570855c215,0xec213b084ec210,0xec213b084ec213,0xec213b084ec214,
  0x11d21474851d210,0x11d21474851d213,0x11d21474851d214,0xe52139484e5211,
  0xe52139484e5212,0xe52139484e5215,0x1630558c1563050,0x1630558c1563053,
  0x1630558c1563054,0x12b054ac152b051,0x12b054ac152b052,0x12b054ac152b055,
  0x15c05570155c051,0x15c05570155c052,0x15c05570155c055,0xec053b014ec050,
  0xec053b014ec053,0xec053b014ec054,0x11d05474151d050,0x11d05474151d053,
  0x11d05474151d054,0xe50539414e5051,0xe50539414e5052,0xe50539414e5055]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
def repCerts : List Nat := [
  0x2c688b1a22c6880000000472b952240,0x2c688b1a22c6880009000151d8ab240,0x23a8876222c688200840016a456b240,
  0x2c688b1a22c6880009000552b361680,0x2c688b1a22c68800090009b6444b680,0x2c688b1a22c6880009000d52994b680,
  0x2c688b1a22c6880009001146436b680,0x2b88895a21ca886008400d31196b680,0x2b88895a21ca88800840118e954c680,
  0x2c688b1a22c6888000000846b94c680,0x2568872a22b888000840098d1b0d680,0x2c688b1a22c68800090015b64283611,
  0x2c688b1a22c6880009001932a943611,0x2c688b1a22c6880009001db6408b611,0x2c688b1a22c6880009002112a94b611,
  0x2c688b1a22c688000900252a416b611,0x2c688b1a22c688000900290a436b611,0x2c6818ea05d8814008402130296b611,
  0x2c6818ea05d8814008401910a96b611,0x2c6818ea05d881400840258ea344611,0x1d88876221d8880000000c2ab944611,
  0x2c6818ea05d881400840298ea14c611,0x1d88876221d888000000100ab94c611,0x2568872a22b888000840158cab05611,
  0x2568872a22b8880008401d8c2b0d611,0x2c688b1a22c6880009002db646c8091,0x1ca88ae22256880008402d8ddb08091,
  0x2c688b1a22c6880000001472b948091,0x2568895a2256880000000032b958091,0x2c688b1a22c6880009003131d82b091,
  0x2b88895a21ca880008403162436b091,0x2c688b1a22c6880009003532b160691,0x2c688b1a22c6880009003912b360691,
  0x2568872a22b88800084035303968691,0x2568872a22b8880008403910b968691,0x2c099b0266c099a000000012894b691,
  0x2c688b1a22c6880009003d22416b691,0x2c688b1a22c6880009004110896b691,0x2c688b1a22c68800090045b4380c691,
  0x2568872a22b888000840458e814c691,0x25099702a6b0a1a000000012b80d691,0x2568872a22b8880008404112b225691,
  0x2568872a22b8880008403d203b25691,0x2c688b1a22c6880009004952a343819,0x2c688b1a22c6880009004d32a543819,
  0x2b88195a05ca810008404d52a14b819,0x2b88195a05ca810008404912a54b819,0x2c688b1a22c68800090051b53284819,
  0x2c688b1a22c688000900552ab544819,0x2c688b1a22c688000900590ab54c819,0x2c6818ea05d88140084051293b05819,
  0x2c688b1a22c6880009005d50b168899,0x2c688b1a22c68800090061313168899,0x2c688b1a22c68800090065113368899,
  0x2c688b1a22c68800090069528343899,0x2c688b1a22c6880009006d328543899,0x222e868d82a3186000000052814b899,
  0x2c688b1a22c6880009007112854b899,0x2c688b1a22c68800090075b53204899,0x2c688b1a22c68800090079b4b404899,
  0x2c688b1a22c6880009007d42b344899,0x2c688b1a22c6880009008122b544899,0x2c688b1a22c6880009008542b14c899,
  0x2c688b1a22c6880009008940bb05899,0x2c688b1a22c6880009008d213b05899,0x2b81195845ca110008406150b160a99,
  0x23a5076142c65040084065313160a99,0x2568872a22b8880008405d503360a99,0x2568872a22b88800084089424343a99,
  0x2568872a22b8880008408d224543a99,0x1d80ab182a3a0a40084085508943a99,0x1d80ab182a3a0a4008407d310943a99,
  0x1d80ab182a3a0a4008408111094ba99,0x2568872a22b888000840798d0344a99,0x2568872a22b888000840758c8544a99,
  0x2568872a22b8880008406950b805a99,0x2568872a22b8880008406d313805a99,0x2a2e0a8b82a2e06000000050380da99,
  0x2568872a22b8880008407111380da99,0x2c688b1a22c6880009009152a2250d9,0x254c89532254c80000000032a4250d9,
  0x2c688b1a22c688000900953280a54d9,0x1d811b18463a112008409550a805ad9,0x2c4c88d521d50880000000508885ad9,
  0x2c688b1a22c6880009009950280dad9,0x2568872a22b888000840915088ab159,0x2568872a22b8880008409952808b959]
def autAt_b0 (i : Nat) : Nat :=
  match i with
  | 0 => 0x1634458d1163440
  | 1 => 0x1634458d1163443
  | 2 => 0x1634458d1163444
  | 3 => 0x12b444ad112b441
  | 4 => 0x12b444ad112b442
  | 5 => 0x12b444ad112b445
  | 6 => 0x15c44571115c441
  | 7 => 0x15c44571115c442
  | _ => 0

def autAt_b1 (i : Nat) : Nat :=
  match i with
  | 0 => 0x15c44571115c445
  | 1 => 0xec443b110ec440
  | 2 => 0xec443b110ec443
  | 3 => 0xec443b110ec444
  | 4 => 0x11d44475111d440
  | 5 => 0x11d44475111d443
  | 6 => 0x11d44475111d444
  | 7 => 0xe54439510e5441
  | _ => 0

def autAt_b2 (i : Nat) : Nat :=
  match i with
  | 0 => 0xe54439510e5442
  | 1 => 0xe54439510e5445
  | 2 => 0x1632858ca163280
  | 3 => 0x1632858ca163283
  | 4 => 0x1632858ca163284
  | 5 => 0x12b284aca12b281
  | 6 => 0x12b284aca12b282
  | 7 => 0x12b284aca12b285
  | _ => 0

def autAt_b3 (i : Nat) : Nat :=
  match i with
  | 0 => 0x15c28570a15c281
  | 1 => 0x15c28570a15c282
  | 2 => 0x15c28570a15c285
  | 3 => 0xec283b0a0ec280
  | 4 => 0xec283b0a0ec283
  | 5 => 0xec283b0a0ec284
  | 6 => 0x11d28474a11d280
  | 7 => 0x11d28474a11d283
  | _ => 0

def autAt_b4 (i : Nat) : Nat :=
  match i with
  | 0 => 0x11d28474a11d284
  | 1 => 0xe528394a0e5281
  | 2 => 0xe528394a0e5282
  | 3 => 0xe528394a0e5285
  | 4 => 0x16340d8d0363408
  | 5 => 0x16340d8d036340b
  | 6 => 0x16340d8d036340c
  | 7 => 0x12b40cad032b409
  | _ => 0

def autAt_b5 (i : Nat) : Nat :=
  match i with
  | 0 => 0x12b40cad032b40a
  | 1 => 0x12b40cad032b40d
  | 2 => 0x15c40d71035c409
  | 3 => 0x15c40d71035c40a
  | 4 => 0x15c40d71035c40d
  | 5 => 0xec40bb102ec408
  | 6 => 0xec40bb102ec40b
  | 7 => 0xec40bb102ec40c
  | _ => 0

def autAt_b6 (i : Nat) : Nat :=
  match i with
  | 0 => 0x11d40c75031d408
  | 1 => 0x11d40c75031d40b
  | 2 => 0x11d40c75031d40c
  | 3 => 0xe540b9502e5409
  | 4 => 0xe540b9502e540a
  | 5 => 0xe540b9502e540d
  | 6 => 0x16308d8c2363088
  | 7 => 0x16308d8c236308b
  | _ => 0

def autAt_b7 (i : Nat) : Nat :=
  match i with
  | 0 => 0x16308d8c236308c
  | 1 => 0x12b08cac232b089
  | 2 => 0x12b08cac232b08a
  | 3 => 0x12b08cac232b08d
  | 4 => 0x15c08d70235c089
  | 5 => 0x15c08d70235c08a
  | 6 => 0x15c08d70235c08d
  | 7 => 0xec08bb022ec088
  | _ => 0

def autAt_b8 (i : Nat) : Nat :=
  match i with
  | 0 => 0xec08bb022ec08b
  | 1 => 0xec08bb022ec08c
  | 2 => 0x11d08c74231d088
  | 3 => 0x11d08c74231d08b
  | 4 => 0x11d08c74231d08c
  | 5 => 0xe508b9422e5089
  | 6 => 0xe508b9422e508a
  | 7 => 0xe508b9422e508d
  | _ => 0

def autAt_b9 (i : Nat) : Nat :=
  match i with
  | 0 => 0x1632158c8563210
  | 1 => 0x1632158c8563213
  | 2 => 0x1632158c8563214
  | 3 => 0x12b214ac852b211
  | 4 => 0x12b214ac852b212
  | 5 => 0x12b214ac852b215
  | 6 => 0x15c21570855c211
  | 7 => 0x15c21570855c212
  | _ => 0

def autAt_b10 (i : Nat) : Nat :=
  match i with
  | 0 => 0x15c21570855c215
  | 1 => 0xec213b084ec210
  | 2 => 0xec213b084ec213
  | 3 => 0xec213b084ec214
  | 4 => 0x11d21474851d210
  | 5 => 0x11d21474851d213
  | 6 => 0x11d21474851d214
  | 7 => 0xe52139484e5211
  | _ => 0

def autAt_b11 (i : Nat) : Nat :=
  match i with
  | 0 => 0xe52139484e5212
  | 1 => 0xe52139484e5215
  | 2 => 0x1630558c1563050
  | 3 => 0x1630558c1563053
  | 4 => 0x1630558c1563054
  | 5 => 0x12b054ac152b051
  | 6 => 0x12b054ac152b052
  | 7 => 0x12b054ac152b055
  | _ => 0

def autAt_b12 (i : Nat) : Nat :=
  match i with
  | 0 => 0x15c05570155c051
  | 1 => 0x15c05570155c052
  | 2 => 0x15c05570155c055
  | 3 => 0xec053b014ec050
  | 4 => 0xec053b014ec053
  | 5 => 0xec053b014ec054
  | 6 => 0x11d05474151d050
  | 7 => 0x11d05474151d053
  | _ => 0

def autAt_b13 (i : Nat) : Nat :=
  match i with
  | 0 => 0x11d05474151d054
  | 1 => 0xe50539414e5051
  | 2 => 0xe50539414e5052
  | 3 => 0xe50539414e5055
  | _ => 0

def autAt (i : Nat) : Nat :=
  if i < 108 then
    if i < 56 then
      if i < 24 then
        if i < 8 then
          autAt_b0 (i - 0)
        else
          if i < 16 then
            autAt_b1 (i - 8)
          else
            autAt_b2 (i - 16)
      else
        if i < 40 then
          if i < 32 then
            autAt_b3 (i - 24)
          else
            autAt_b4 (i - 32)
        else
          if i < 48 then
            autAt_b5 (i - 40)
          else
            autAt_b6 (i - 48)
    else
      if i < 80 then
        if i < 64 then
          autAt_b7 (i - 56)
        else
          if i < 72 then
            autAt_b8 (i - 64)
          else
            autAt_b9 (i - 72)
      else
        if i < 96 then
          if i < 88 then
            autAt_b10 (i - 80)
          else
            autAt_b11 (i - 88)
        else
          if i < 104 then
            autAt_b12 (i - 96)
          else
            autAt_b13 (i - 104)
  else 0
def repA_b0 (i : Nat) : Nat :=
  match i with
  | 0 => 0x72b952240
  | 1 => 0x51d8ab240
  | 2 => 0x6a456b240
  | 3 => 0x52b361680
  | 4 => 0xb6444b680
  | 5 => 0x52994b680
  | 6 => 0x46436b680
  | 7 => 0x31196b680
  | _ => 0

def repA_b1 (i : Nat) : Nat :=
  match i with
  | 0 => 0x8e954c680
  | 1 => 0x46b94c680
  | 2 => 0x8d1b0d680
  | 3 => 0xb64283611
  | 4 => 0x32a943611
  | 5 => 0xb6408b611
  | 6 => 0x12a94b611
  | 7 => 0x2a416b611
  | _ => 0

def repA_b2 (i : Nat) : Nat :=
  match i with
  | 0 => 0xa436b611
  | 1 => 0x30296b611
  | 2 => 0x10a96b611
  | 3 => 0x8ea344611
  | 4 => 0x2ab944611
  | 5 => 0x8ea14c611
  | 6 => 0xab94c611
  | 7 => 0x8cab05611
  | _ => 0

def repA_b3 (i : Nat) : Nat :=
  match i with
  | 0 => 0x8c2b0d611
  | 1 => 0xb646c8091
  | 2 => 0x8ddb08091
  | 3 => 0x72b948091
  | 4 => 0x32b958091
  | 5 => 0x31d82b091
  | 6 => 0x62436b091
  | 7 => 0x32b160691
  | _ => 0

def repA_b4 (i : Nat) : Nat :=
  match i with
  | 0 => 0x12b360691
  | 1 => 0x303968691
  | 2 => 0x10b968691
  | 3 => 0x12894b691
  | 4 => 0x22416b691
  | 5 => 0x10896b691
  | 6 => 0xb4380c691
  | 7 => 0x8e814c691
  | _ => 0

def repA_b5 (i : Nat) : Nat :=
  match i with
  | 0 => 0x12b80d691
  | 1 => 0x12b225691
  | 2 => 0x203b25691
  | 3 => 0x52a343819
  | 4 => 0x32a543819
  | 5 => 0x52a14b819
  | 6 => 0x12a54b819
  | 7 => 0xb53284819
  | _ => 0

def repA_b6 (i : Nat) : Nat :=
  match i with
  | 0 => 0x2ab544819
  | 1 => 0xab54c819
  | 2 => 0x293b05819
  | 3 => 0x50b168899
  | 4 => 0x313168899
  | 5 => 0x113368899
  | 6 => 0x528343899
  | 7 => 0x328543899
  | _ => 0

def repA_b7 (i : Nat) : Nat :=
  match i with
  | 0 => 0x52814b899
  | 1 => 0x12854b899
  | 2 => 0xb53204899
  | 3 => 0xb4b404899
  | 4 => 0x42b344899
  | 5 => 0x22b544899
  | 6 => 0x42b14c899
  | 7 => 0x40bb05899
  | _ => 0

def repA_b8 (i : Nat) : Nat :=
  match i with
  | 0 => 0x213b05899
  | 1 => 0x50b160a99
  | 2 => 0x313160a99
  | 3 => 0x503360a99
  | 4 => 0x424343a99
  | 5 => 0x224543a99
  | 6 => 0x508943a99
  | 7 => 0x310943a99
  | _ => 0

def repA_b9 (i : Nat) : Nat :=
  match i with
  | 0 => 0x11094ba99
  | 1 => 0x8d0344a99
  | 2 => 0x8c8544a99
  | 3 => 0x50b805a99
  | 4 => 0x313805a99
  | 5 => 0x50380da99
  | 6 => 0x11380da99
  | 7 => 0x52a2250d9
  | _ => 0

def repA_b10 (i : Nat) : Nat :=
  match i with
  | 0 => 0x32a4250d9
  | 1 => 0x3280a54d9
  | 2 => 0x50a805ad9
  | 3 => 0x508885ad9
  | 4 => 0x50280dad9
  | 5 => 0x5088ab159
  | 6 => 0x52808b959
  | _ => 0

def repA (i : Nat) : Nat :=
  if i < 87 then
    if i < 40 then
      if i < 16 then
        if i < 8 then
          repA_b0 (i - 0)
        else
          repA_b1 (i - 8)
      else
        if i < 24 then
          repA_b2 (i - 16)
        else
          if i < 32 then
            repA_b3 (i - 24)
          else
            repA_b4 (i - 32)
    else
      if i < 64 then
        if i < 48 then
          repA_b5 (i - 40)
        else
          if i < 56 then
            repA_b6 (i - 48)
          else
            repA_b7 (i - 56)
      else
        if i < 72 then
          repA_b8 (i - 64)
        else
          if i < 80 then
            repA_b9 (i - 72)
          else
            repA_b10 (i - 80)
  else 0
def repKi_b0 (i : Nat) : Nat :=
  match i with
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | 3 => 1
  | 4 => 1
  | 5 => 1
  | 6 => 1
  | 7 => 1
  | _ => 0

def repKi_b1 (i : Nat) : Nat :=
  match i with
  | 0 => 1
  | 1 => 0
  | 2 => 1
  | 3 => 1
  | 4 => 1
  | 5 => 1
  | 6 => 1
  | 7 => 1
  | _ => 0

def repKi_b2 (i : Nat) : Nat :=
  match i with
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | 3 => 1
  | 4 => 0
  | 5 => 1
  | 6 => 0
  | 7 => 1
  | _ => 0

def repKi_b3 (i : Nat) : Nat :=
  match i with
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | 3 => 0
  | 4 => 0
  | 5 => 1
  | 6 => 1
  | 7 => 1
  | _ => 0

def repKi_b4 (i : Nat) : Nat :=
  match i with
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | 3 => 0
  | 4 => 1
  | 5 => 1
  | 6 => 1
  | 7 => 1
  | _ => 0

def repKi_b5 (i : Nat) : Nat :=
  match i with
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | 3 => 1
  | 4 => 1
  | 5 => 1
  | 6 => 1
  | 7 => 1
  | _ => 0

def repKi_b6 (i : Nat) : Nat :=
  match i with
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | 3 => 1
  | 4 => 1
  | 5 => 1
  | 6 => 1
  | 7 => 1
  | _ => 0

def repKi_b7 (i : Nat) : Nat :=
  match i with
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | 3 => 1
  | 4 => 1
  | 5 => 1
  | 6 => 1
  | 7 => 1
  | _ => 0

def repKi_b8 (i : Nat) : Nat :=
  match i with
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | 3 => 1
  | 4 => 1
  | 5 => 1
  | 6 => 1
  | 7 => 1
  | _ => 0

def repKi_b9 (i : Nat) : Nat :=
  match i with
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | 3 => 1
  | 4 => 1
  | 5 => 0
  | 6 => 1
  | 7 => 1
  | _ => 0

def repKi_b10 (i : Nat) : Nat :=
  match i with
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | 3 => 0
  | 4 => 1
  | 5 => 1
  | 6 => 1
  | _ => 0

def repKi (i : Nat) : Nat :=
  if i < 87 then
    if i < 40 then
      if i < 16 then
        if i < 8 then
          repKi_b0 (i - 0)
        else
          repKi_b1 (i - 8)
      else
        if i < 24 then
          repKi_b2 (i - 16)
        else
          if i < 32 then
            repKi_b3 (i - 24)
          else
            repKi_b4 (i - 32)
    else
      if i < 64 then
        if i < 48 then
          repKi_b5 (i - 40)
        else
          if i < 56 then
            repKi_b6 (i - 48)
          else
            repKi_b7 (i - 56)
      else
        if i < 72 then
          repKi_b8 (i - 64)
        else
          if i < 80 then
            repKi_b9 (i - 72)
          else
            repKi_b10 (i - 80)
  else 0
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
def ds0 : List (Nat × Nat) := [(0,0),(1,0),(2,0),(2,3),(1,2),(2,6),(1,1),(3,0),(3,7),(3,27),(3,22),(4,0),(5,0),(6,0),(7,0),(6,14),(8,0),(9,0),(7,11),(10,0),(5,1),(8,10),(3,25),(3,18),(3,16),(3,12),(10,2),(7,2),(8,1),(5,13),(4,12),(5,12),(6,12),(7,12),(9,1),(6,11),(8,12),(3,4),(3,9),(3,30),(3,34),(8,9),(6,2),(9,2),(10,1),(7,14),(8,13),(5,10),(5,9),(4,9),(7,9),(6,9),(4,3),(5,3),(10,3),(7,7),(8,3),(6,16),(9,3),(3,20),(3,24),(6,3),(7,3),(3,3),(3,11),(5,5),(8,8),(6,17),(7,8),(8,7),(5,7),(1,18),(2,18),(8,14),(5,14),(3,17),(3,31),(6,1),(7,13),(3,1),(3,26),(6,4),(8,6),(9,4),(4,6),(5,6),(10,5),(7,16),(3,6),(3,2),(8,17),(5,8),(3,33),(3,32),(7,6),(6,6),(6,5),(7,17),(8,16),(5,16),(2,21),(1,20),(6,13),(7,10),(3,13),(3,35),(8,11),(5,11),(3,28),(3,5),(7,4),(10,4),(9,5),(6,7),(8,15),(5,15),(4,15),(3,29),(3,21),(7,15),(6,15),(3,14),(3,15),(5,17),(8,5),(5,4),(8,4),(7,5),(6,8),(2,24),(1,19),(5,2),(8,2),(3,8),(3,19),(7,1),(6,10),(3,23),(3,10)]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
def ds1 : List (Nat × Nat) := [(11,0),(12,0),(13,0),(14,0),(15,0),(16,0),(17,0),(18,0),(15,40),(19,0),(20,0),(16,40),(21,0),(22,0),(18,40),(23,0),(17,40),(24,0),(14,40),(12,40),(19,40),(21,40),(23,12),(18,43),(24,12),(17,43),(21,43),(19,43),(12,43),(14,43),(11,12),(12,12),(13,12),(14,12),(16,12),(15,12),(18,12),(17,12),(20,12),(15,43),(19,12),(22,12),(16,43),(21,12),(19,9),(15,52),(20,9),(21,9),(16,52),(22,9),(23,9),(18,52),(24,9),(17,52),(19,52),(21,52),(12,52),(14,52),(12,9),(11,9),(14,9),(13,9),(17,9),(18,9),(16,9),(15,9),(25,0),(26,0),(27,0),(28,0),(28,12),(28,9),(28,39),(29,0),(30,0),(28,26),(28,42),(30,12),(29,12),(28,35),(28,51),(28,23),(30,9),(29,9),(28,40),(31,0),(32,0),(33,0),(34,0),(13,21),(14,21),(35,0),(36,0),(37,0),(16,68),(21,24),(22,24),(38,0),(39,0),(17,65),(24,33),(40,0),(41,0),(42,0),(28,43),(34,12),(33,12),(32,12),(31,12),(24,21),(17,56),(40,12),(42,12),(41,12),(13,24),(14,24),(35,12),(36,12),(37,12),(22,33),(16,65),(21,33),(38,12),(39,12),(28,52),(32,9),(31,9),(33,9),(34,9),(21,21),(16,56),(22,21),(39,9),(38,9),(24,24),(17,68),(40,9),(42,9),(41,9),(14,33),(13,33),(35,9),(37,9),(36,9),(28,21),(13,73),(41,40),(24,82),(37,43),(42,52),(36,52),(22,85),(31,24),(32,24),(16,85),(38,56),(17,82),(40,56),(34,33),(33,33),(35,56),(14,95),(39,56),(21,98),(29,13),(30,1),(28,13),(16,107),(38,40),(40,40),(17,98),(39,43),(21,73),(14,85),(35,43),(19,68),(21,68),(14,68),(12,68),(42,24),(41,24),(33,82),(32,85),(16,33),(18,33),(15,33),(17,33),(37,33),(36,33),(34,85),(31,73),(28,24),(36,40),(42,40),(22,82),(13,85),(41,43),(24,73),(37,52),(34,21),(33,21),(21,107),(39,68),(35,68),(14,98),(32,33),(31,33),(40,68),(17,73),(16,82),(38,68),(30,13),(29,10),(28,10),(38,43),(16,95),(17,107),(40,43),(21,85),(39,52),(14,82),(35,52),(15,21),(16,21),(18,21),(17,21),(36,21),(37,21),(34,82),(31,85),(21,65),(12,65),(19,65),(14,65),(41,33),(42,33),(32,82),(33,73),(28,33),(37,40),(24,85),(22,73),(36,43),(42,43),(41,52),(13,82),(31,21),(32,21),(38,65),(17,85),(16,73),(40,65),(33,24),(34,24),(39,65),(14,107),(21,95),(35,65),(28,1),(30,10),(29,1),(35,40),(14,73),(21,82),(39,40),(40,52),(17,95),(38,52),(16,98),(14,56),(12,56),(21,56),(19,56),(41,21),(42,21),(33,85),(32,73),(17,24),(18,24),(15,24),(16,24),(37,24),(36,24),(31,82),(34,73)]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
def ds2 : List (Nat × Nat) := [(13,4),(14,36),(11,4),(12,36),(16,36),(15,36),(18,36),(17,36),(16,4),(21,36),(22,4),(15,4),(19,36),(20,4),(17,4),(24,4),(18,4),(23,4),(12,4),(14,4),(21,4),(19,4),(3,54),(3,61),(43,0),(44,0),(45,0),(46,0),(46,7),(44,7),(43,7),(45,7),(47,0),(48,0),(47,7),(49,0),(49,7),(50,0),(48,7),(50,7),(3,99),(3,94),(47,40),(49,45),(47,45),(48,45),(50,40),(48,40),(50,45),(49,40),(46,45),(45,45),(44,45),(43,45),(45,40),(46,40),(43,40),(44,40),(28,22),(34,84),(33,84),(32,81),(31,81),(13,23),(41,2),(16,35),(38,64),(40,67),(17,26),(36,14),(42,14),(22,35),(37,11),(24,26),(35,55),(14,55),(21,64),(39,64),(32,25),(31,25),(51,0),(52,0),(52,63),(53,0),(53,34),(52,40),(54,0),(55,0),(56,0),(57,0),(56,97),(54,97),(55,97),(57,97),(58,0),(59,0),(60,0),(61,0),(58,97),(62,0),(62,97),(60,97),(63,0),(64,0),(61,97),(64,97),(34,34),(33,34),(65,0),(66,0),(67,0),(65,25),(65,81),(66,25),(68,0),(69,0),(70,0),(71,0),(69,106),(72,0),(73,0),(74,0),(71,106),(72,106),(74,106),(70,106),(75,0),(76,0),(77,0),(78,0),(77,106),(78,106),(75,106),(76,106),(35,54),(77,66),(78,66),(58,40),(62,63),(4,54),(5,54),(58,2),(62,96),(77,105),(78,105),(79,0),(80,0),(80,39),(63,31),(73,28),(13,74),(14,93),(76,66),(75,66),(59,40),(58,63),(61,63),(60,63),(69,75),(68,32),(70,75),(71,75),(47,92),(49,96),(55,75),(54,75),(44,75),(43,75),(80,40),(81,0),(80,77),(74,44),(64,53),(36,53),(37,44),(75,40),(77,40),(78,40),(76,40),(6,54),(7,54),(62,89),(72,80),(49,35),(48,71),(69,19),(82,0),(58,28),(83,0),(83,31),(47,59),(84,0),(47,28),(82,31),(77,67),(44,19),(55,19),(57,55),(46,55),(75,31),(38,54),(39,54),(69,40),(72,66),(64,40),(61,40),(6,68),(8,54),(9,54),(69,14),(72,93),(60,89),(71,80),(64,14),(61,14),(71,19),(60,28),(16,86),(21,96),(22,86),(69,66),(68,40),(71,66),(70,66),(63,40),(64,63),(60,40),(62,40),(58,78),(59,20),(61,78),(60,78),(47,78),(48,78),(70,44),(61,53),(73,29),(72,29),(74,78),(71,29),(48,104),(50,104),(62,64),(72,55),(40,54),(70,40),(74,40),(56,63),(57,63),(7,65),(10,54),(57,93),(56,93),(68,19),(83,40),(59,28),(85,0),(83,11),(74,11),(70,11),(17,83),(24,83),(72,40),(71,40),(73,40),(74,66),(55,63),(54,63),(75,87),(76,87),(46,93),(45,93),(58,41),(82,87),(83,87),(69,53),(83,44),(63,32),(62,32),(64,87),(60,32),(49,86),(50,87),(41,41),(42,53),(56,40),(57,40),(54,40),(55,40),(5,55),(8,64),(80,1),(80,20),(81,57),(64,31),(74,28),(81,40),(86,0),(50,31),(50,71),(78,67),(43,19),(54,19),(56,55),(45,55),(76,31),(70,19),(61,28),(49,64),(48,28)]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
def ds3 : List (Nat × Nat) := [(24,7),(17,7),(23,7),(18,7),(19,7),(21,7),(14,7),(12,7),(13,7),(14,48),(11,7),(12,48),(15,48),(16,48),(17,48),(18,48),(22,7),(16,7),(21,48),(20,7),(15,7),(19,48),(3,97),(3,90),(45,36),(46,36),(43,36),(44,36),(44,43),(46,43),(45,43),(43,43),(47,43),(49,36),(47,36),(48,36),(48,43),(50,43),(49,43),(50,36),(3,70),(3,66),(50,12),(49,16),(50,16),(48,16),(44,12),(43,12),(46,12),(45,12),(45,16),(43,16),(46,16),(44,16),(48,12),(47,12),(49,12),(47,16),(28,25),(31,72),(32,72),(33,81),(34,81),(24,35),(37,2),(39,55),(21,55),(14,67),(35,67),(13,26),(41,14),(38,55),(16,23),(17,35),(40,64),(22,23),(36,11),(42,11),(33,22),(34,22),(65,34),(66,34),(66,12),(65,72),(65,12),(67,12),(76,12),(75,12),(78,12),(77,12),(78,94),(76,94),(75,94),(77,94),(69,12),(68,12),(71,12),(70,12),(69,94),(72,12),(72,94),(71,94),(73,12),(74,12),(70,94),(74,94),(31,34),(32,34),(53,12),(52,43),(52,12),(53,22),(51,12),(52,54),(64,12),(63,12),(60,106),(62,106),(64,106),(61,106),(55,12),(54,12),(57,12),(56,12),(55,106),(57,106),(54,106),(56,106),(61,12),(60,12),(58,12),(59,12),(62,12),(58,106),(40,66),(57,54),(56,54),(74,43),(70,43),(10,56),(7,56),(57,96),(56,96),(59,19),(68,31),(83,2),(83,43),(85,2),(70,2),(74,2),(24,74),(17,74),(54,54),(55,54),(74,63),(73,43),(71,43),(72,43),(75,75),(76,75),(46,96),(45,96),(69,41),(58,44),(83,75),(83,53),(82,75),(60,29),(62,29),(63,29),(64,75),(49,83),(50,75),(42,41),(41,44),(55,43),(57,43),(56,43),(54,43),(8,55),(5,67),(74,19),(64,28),(80,32),(80,13),(81,60),(50,59),(50,28),(81,43),(86,12),(54,31),(76,28),(43,31),(45,67),(78,64),(56,67),(61,19),(70,31),(48,19),(49,55),(35,66),(58,43),(62,54),(78,63),(77,63),(4,66),(5,66),(77,93),(78,93),(73,19),(63,28),(80,12),(79,12),(80,42),(62,105),(58,14),(13,86),(14,96),(58,54),(59,43),(60,54),(61,54),(75,63),(76,63),(55,78),(54,78),(44,78),(43,78),(64,41),(74,53),(80,43),(80,80),(81,12),(71,78),(70,78),(69,78),(68,29),(49,105),(47,104),(36,41),(37,53),(76,43),(78,43),(75,43),(77,43),(6,66),(7,66),(58,19),(69,31),(83,28),(82,12),(83,12),(47,19),(47,62),(82,28),(84,12),(55,31),(75,28),(44,31),(46,67),(77,64),(57,67),(72,89),(62,77),(48,59),(49,23),(38,66),(39,66),(61,43),(64,43),(72,63),(69,43),(9,55),(6,65),(8,66),(61,11),(64,11),(60,19),(71,31),(72,96),(69,11),(71,89),(60,77),(22,83),(16,83),(21,105),(62,43),(60,43),(63,43),(64,54),(70,63),(71,63),(69,63),(68,43),(71,20),(72,20),(73,20),(74,87),(48,101),(50,101),(72,67),(62,55),(60,87),(61,87),(58,87),(59,32),(48,87),(47,87),(61,41),(70,53)]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
def ds4 : List (Nat × Nat) := [(21,45),(16,16),(22,16),(19,45),(15,16),(20,16),(24,16),(17,16),(23,16),(18,16),(21,16),(19,16),(14,16),(12,16),(14,45),(13,16),(12,45),(11,16),(18,45),(17,45),(15,45),(16,45),(3,58),(3,63),(47,9),(48,9),(47,4),(49,9),(50,9),(49,4),(50,4),(48,4),(44,9),(43,9),(46,9),(45,9),(43,4),(44,4),(45,4),(46,4),(3,102),(3,106),(50,52),(48,52),(50,48),(49,52),(46,48),(45,48),(44,48),(43,48),(43,52),(45,52),(44,52),(46,52),(49,48),(47,52),(48,48),(47,48),(28,34),(33,72),(34,72),(32,84),(31,84),(42,2),(36,2),(22,26),(24,23),(37,14),(21,67),(39,67),(14,64),(35,64),(41,11),(13,35),(40,55),(17,23),(38,67),(16,26),(31,22),(32,22),(53,25),(52,66),(52,52),(51,9),(53,9),(52,9),(59,9),(58,9),(61,9),(60,9),(58,94),(62,9),(63,9),(64,9),(60,94),(62,94),(64,94),(61,94),(55,9),(54,9),(57,9),(56,9),(57,94),(56,94),(55,94),(54,94),(34,25),(33,25),(65,84),(67,9),(66,22),(65,9),(65,22),(66,9),(74,9),(73,9),(71,97),(72,97),(74,97),(70,97),(75,9),(76,9),(77,9),(78,9),(75,97),(77,97),(76,97),(78,97),(70,9),(71,9),(69,9),(68,9),(72,9),(69,97),(39,63),(38,63),(69,52),(72,54),(64,52),(61,52),(8,63),(6,56),(9,56),(64,2),(61,2),(60,31),(71,28),(69,2),(72,105),(60,80),(71,77),(21,93),(16,74),(22,74),(68,52),(69,54),(70,54),(71,54),(64,66),(63,52),(60,52),(62,52),(74,75),(73,32),(71,32),(72,32),(50,92),(48,92),(72,64),(62,67),(59,29),(61,75),(58,75),(60,75),(48,75),(47,75),(70,41),(61,44),(40,63),(74,52),(70,52),(56,66),(57,66),(10,55),(7,68),(74,14),(70,14),(56,105),(57,105),(85,1),(83,14),(83,52),(59,31),(68,28),(24,86),(17,86),(73,52),(74,54),(71,52),(72,52),(55,66),(54,66),(64,78),(63,20),(60,20),(62,20),(50,78),(49,74),(76,78),(75,78),(45,105),(46,105),(83,41),(82,78),(83,78),(69,44),(58,53),(42,44),(41,53),(54,52),(56,52),(55,52),(57,52),(8,67),(5,64),(61,31),(70,28),(48,31),(49,67),(64,19),(81,69),(74,31),(80,29),(80,10),(50,19),(86,9),(50,62),(81,52),(56,64),(76,19),(45,64),(43,28),(78,55),(54,28),(35,63),(78,54),(77,54),(62,66),(58,52),(5,63),(4,63),(58,11),(62,93),(78,96),(77,96),(63,19),(80,51),(73,31),(80,9),(79,9),(14,105),(13,83),(75,54),(76,54),(61,66),(60,66),(58,66),(59,52),(68,20),(70,87),(69,87),(71,87),(49,93),(47,101),(54,87),(55,87),(43,87),(44,87),(74,41),(80,89),(81,9),(64,44),(80,52),(37,41),(36,44),(78,52),(77,52),(76,52),(75,52),(7,63),(6,63),(62,80),(72,77),(49,26),(48,62),(83,9),(83,19),(82,9),(58,31),(69,28),(82,19),(84,9),(47,31),(47,71),(57,64),(75,19),(46,64),(44,28),(77,55),(55,28)]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
def ds5 : List (Nat × Nat) := [(25,3),(26,3),(27,3),(28,36),(28,48),(28,45),(28,3),(29,15),(30,15),(28,31),(28,6),(30,3),(29,3),(28,28),(28,15),(28,19),(30,6),(29,6),(28,18),(34,30),(33,30),(32,27),(31,27),(13,77),(41,38),(16,89),(38,58),(40,58),(17,80),(36,50),(42,50),(22,89),(37,47),(24,80),(35,58),(14,91),(21,100),(39,58),(28,30),(31,18),(32,18),(33,27),(34,27),(24,89),(37,38),(39,61),(21,91),(14,103),(35,61),(13,80),(41,50),(38,61),(16,77),(17,89),(40,61),(22,77),(36,47),(42,47),(28,27),(33,18),(34,18),(32,30),(31,30),(42,38),(36,38),(22,80),(24,77),(37,50),(21,103),(39,70),(14,100),(35,70),(41,47),(13,89),(40,70),(17,77),(38,70),(16,80),(11,3),(12,3),(23,3),(18,38),(19,3),(15,38),(20,3),(13,3),(14,3),(24,3),(17,38),(21,3),(16,38),(22,3),(15,3),(16,3),(18,3),(17,3),(14,38),(12,38),(21,38),(19,38),(13,18),(14,18),(24,30),(17,61),(21,27),(16,70),(22,27),(28,38),(35,3),(40,3),(39,3),(38,3),(34,3),(33,3),(36,3),(37,3),(31,3),(32,3),(41,3),(42,3),(15,18),(16,18),(17,18),(18,18),(21,61),(19,61),(12,61),(14,61),(29,8),(30,17),(28,8),(36,18),(37,18),(42,30),(41,30),(21,89),(39,50),(35,50),(14,80),(34,80),(31,89),(38,47),(17,103),(16,91),(40,47),(33,77),(32,80),(15,50),(19,6),(20,6),(11,6),(12,6),(23,6),(18,50),(16,50),(21,6),(22,6),(13,6),(14,6),(24,6),(17,50),(19,50),(21,50),(14,50),(12,50),(17,6),(18,6),(15,6),(16,6),(16,58),(21,18),(22,18),(13,30),(14,30),(24,27),(17,70),(28,50),(38,6),(39,6),(35,6),(40,6),(31,6),(32,6),(42,6),(41,6),(33,6),(34,6),(37,6),(36,6),(16,30),(15,30),(18,30),(17,30),(19,70),(21,70),(12,70),(14,70),(30,5),(29,17),(28,17),(36,30),(37,30),(42,27),(41,27),(16,103),(38,38),(17,100),(40,38),(33,80),(32,89),(39,47),(14,89),(21,77),(35,47),(31,77),(34,89),(18,47),(23,15),(20,15),(15,47),(19,15),(12,15),(11,15),(17,47),(24,15),(22,15),(16,47),(21,15),(14,15),(13,15),(16,15),(18,15),(15,15),(17,15),(21,47),(12,47),(19,47),(14,47),(17,58),(24,18),(22,30),(16,61),(21,30),(14,27),(13,27),(28,47),(40,15),(38,15),(39,15),(35,15),(34,15),(33,15),(37,15),(36,15),(32,15),(31,15),(41,15),(42,15),(14,58),(12,58),(19,58),(21,58),(17,27),(18,27),(16,27),(15,27),(28,5),(30,8),(29,5),(41,18),(42,18),(37,27),(36,27),(35,38),(14,77),(39,38),(21,80),(34,77),(31,80),(40,50),(17,91),(16,100),(38,50),(32,77),(33,89)]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
def ds6 : List (Nat × Nat) := [(28,4),(32,7),(31,7),(34,16),(33,16),(35,36),(13,75),(14,75),(36,36),(37,36),(38,36),(39,36),(16,104),(21,78),(22,78),(40,36),(17,101),(24,87),(41,36),(42,36),(33,76),(34,76),(66,18),(65,18),(65,88),(66,7),(67,7),(65,7),(78,48),(77,48),(76,48),(75,48),(75,58),(78,58),(76,58),(77,58),(69,58),(72,48),(69,48),(68,48),(71,48),(70,48),(70,58),(74,58),(72,58),(71,58),(73,48),(74,48),(31,76),(32,76),(52,16),(51,16),(53,16),(52,58),(52,45),(53,18),(58,58),(62,45),(59,45),(58,45),(61,45),(60,45),(64,58),(61,58),(63,45),(64,45),(60,58),(62,58),(57,45),(56,45),(55,45),(54,45),(57,58),(56,58),(54,58),(55,58),(3,36),(3,43),(3,81),(3,76),(4,36),(5,36),(6,36),(7,36),(6,50),(8,36),(9,36),(7,47),(10,36),(5,37),(8,46),(13,22),(14,54),(44,18),(43,18),(47,58),(49,63),(55,18),(54,18),(69,18),(68,18),(71,18),(70,18),(58,96),(59,2),(61,96),(60,96),(75,105),(76,105),(80,2),(80,19),(81,39),(64,13),(74,10),(11,1),(12,54),(45,18),(46,18),(47,63),(48,63),(13,5),(41,20),(56,18),(57,18),(69,88),(72,18),(69,32),(72,75),(47,96),(48,96),(57,75),(56,75),(46,75),(45,75),(81,58),(86,5),(50,13),(50,53),(16,54),(15,53),(18,44),(17,54),(46,25),(43,25),(45,25),(44,25),(38,46),(16,17),(17,8),(40,49),(54,79),(56,79),(57,79),(55,79),(60,107),(71,98),(70,62),(61,71),(68,1),(83,58),(59,10),(83,29),(85,18),(58,59),(82,83),(83,105),(69,71),(83,62),(43,1),(54,1),(78,49),(45,37),(56,37),(76,13),(16,22),(21,54),(22,22),(47,18),(48,18),(50,58),(48,58),(59,18),(58,18),(61,18),(60,18),(74,18),(73,18),(72,88),(71,88),(69,93),(68,14),(70,93),(71,93),(62,107),(72,98),(63,14),(62,14),(64,105),(60,14),(70,1),(61,10),(15,22),(19,54),(20,10),(47,25),(49,18),(50,63),(49,58),(36,32),(42,32),(22,17),(58,79),(62,18),(74,88),(70,88),(58,20),(62,78),(47,74),(49,78),(49,17),(48,53),(74,29),(70,29),(49,104),(50,105),(49,46),(48,10),(17,22),(24,22),(49,25),(50,18),(45,63),(46,63),(60,79),(62,79),(64,18),(63,18),(76,18),(75,18),(55,93),(54,93),(69,1),(82,18),(58,10),(83,13),(83,18),(73,11),(72,11),(74,96),(71,11),(18,22),(23,13),(48,25),(50,25),(44,63),(43,63),(37,29),(24,8),(61,79),(64,79),(77,18),(78,18),(77,87),(78,87),(44,93),(43,93),(47,41),(84,8),(47,10),(82,13),(64,32),(61,32),(48,86),(50,86),(12,1),(14,22),(21,22),(19,10),(46,58),(45,58),(43,58),(44,58),(14,37),(35,37),(39,46),(21,46),(75,88),(76,88),(77,88),(78,88),(80,18),(79,18),(80,57),(63,13),(73,10),(80,58),(81,5),(80,95),(74,62),(64,71),(44,1),(55,1),(77,49),(46,37),(57,37),(75,13),(71,1),(60,10),(62,46),(72,37)]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
def ds7 : List (Nat × Nat) := [(28,7),(33,4),(34,4),(31,16),(32,16),(40,48),(24,75),(17,92),(42,48),(41,48),(35,48),(13,78),(14,78),(36,48),(37,48),(38,48),(39,48),(22,87),(16,101),(21,87),(32,79),(31,79),(52,61),(53,30),(51,4),(52,36),(52,4),(53,4),(56,36),(57,36),(54,36),(55,36),(55,61),(56,61),(54,61),(57,61),(58,61),(62,36),(58,36),(59,36),(60,36),(61,36),(61,61),(64,61),(62,61),(60,61),(63,36),(64,36),(34,79),(33,79),(66,16),(65,16),(65,30),(67,16),(66,30),(65,76),(74,61),(70,61),(74,45),(73,45),(71,61),(72,61),(77,45),(78,45),(75,45),(76,45),(76,61),(75,61),(77,61),(78,61),(72,45),(69,61),(70,45),(71,45),(69,45),(68,45),(3,79),(3,72),(3,52),(3,48),(10,38),(7,38),(8,37),(5,49),(4,48),(5,48),(6,48),(7,48),(9,37),(6,47),(8,48),(24,25),(17,25),(46,54),(45,54),(50,30),(49,34),(75,30),(76,30),(63,30),(64,30),(62,88),(60,88),(55,96),(54,96),(58,1),(69,13),(82,30),(83,30),(83,10),(71,2),(72,2),(73,2),(74,105),(23,10),(18,25),(43,54),(44,54),(50,34),(48,34),(24,17),(37,20),(78,30),(77,30),(64,88),(61,88),(77,75),(78,75),(44,96),(43,96),(47,1),(47,44),(82,10),(84,17),(61,29),(64,29),(48,83),(50,83),(19,1),(21,25),(14,25),(12,13),(44,61),(45,61),(43,61),(46,61),(21,37),(39,37),(35,49),(14,49),(76,76),(78,76),(77,76),(75,76),(73,1),(63,10),(79,30),(80,60),(80,30),(64,59),(74,71),(80,61),(80,98),(81,8),(55,13),(75,10),(77,46),(57,49),(44,13),(46,49),(60,1),(71,13),(72,49),(62,37),(13,25),(14,66),(47,61),(49,54),(43,30),(44,30),(68,30),(69,30),(70,30),(71,30),(54,30),(55,30),(75,93),(76,93),(74,1),(64,10),(80,31),(81,42),(80,14),(60,105),(61,105),(58,105),(59,14),(11,13),(12,66),(47,54),(48,54),(46,30),(45,30),(13,8),(41,32),(69,76),(72,30),(57,30),(56,30),(57,78),(56,78),(46,78),(45,78),(50,41),(50,10),(81,61),(86,8),(72,78),(69,29),(48,105),(47,105),(15,41),(16,66),(17,66),(18,53),(45,34),(46,34),(44,34),(43,34),(16,5),(38,37),(40,46),(17,17),(57,88),(55,88),(56,88),(54,88),(59,1),(68,13),(83,61),(85,20),(83,20),(69,59),(58,62),(83,93),(83,71),(82,74),(54,13),(76,10),(78,46),(56,49),(43,13),(45,49),(71,107),(60,95),(61,59),(70,71),(22,25),(16,25),(21,66),(48,61),(50,61),(48,30),(47,30),(71,76),(72,76),(74,30),(73,30),(60,30),(61,30),(59,30),(58,30),(60,11),(62,11),(63,11),(64,93),(61,1),(70,13),(71,96),(70,96),(69,96),(68,11),(72,107),(62,95),(20,1),(15,25),(19,66),(49,61),(50,54),(49,30),(47,34),(22,5),(36,29),(42,29),(70,76),(74,76),(62,30),(58,88),(70,20),(74,20),(49,101),(50,93),(48,1),(49,37),(62,87),(58,32),(49,87),(47,86),(48,41),(49,5)]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
def ds8 : List (Nat × Nat) := [(28,16),(31,4),(32,4),(34,7),(33,7),(39,45),(38,45),(21,75),(16,92),(22,75),(40,45),(24,78),(17,104),(42,45),(41,45),(35,45),(14,87),(13,87),(37,45),(36,45),(34,88),(33,88),(67,4),(65,79),(65,4),(66,27),(66,4),(65,27),(69,70),(72,36),(68,36),(69,36),(70,36),(71,36),(74,70),(70,70),(73,36),(74,36),(71,70),(72,70),(77,36),(78,36),(75,36),(76,36),(77,70),(78,70),(76,70),(75,70),(31,88),(32,88),(52,48),(53,7),(53,27),(52,7),(52,70),(51,7),(64,70),(61,70),(64,48),(63,48),(60,70),(62,70),(57,48),(56,48),(55,48),(54,48),(54,70),(55,70),(57,70),(56,70),(62,48),(58,70),(61,48),(60,48),(58,48),(59,48),(3,40),(3,45),(3,84),(3,88),(8,45),(6,38),(9,38),(10,37),(7,50),(8,49),(5,46),(5,45),(4,45),(7,45),(6,45),(21,63),(16,34),(22,34),(47,27),(48,27),(50,70),(48,70),(58,27),(59,27),(60,27),(61,27),(73,27),(74,27),(72,79),(71,79),(64,96),(63,2),(60,2),(62,2),(61,13),(70,10),(68,2),(70,105),(69,105),(71,105),(62,98),(72,95),(19,63),(15,34),(20,13),(47,22),(49,27),(50,66),(49,70),(42,20),(36,20),(22,8),(58,76),(62,27),(74,79),(70,79),(74,32),(70,32),(50,96),(49,92),(48,13),(49,49),(58,29),(62,75),(49,75),(47,83),(49,8),(48,44),(24,34),(17,34),(50,27),(49,22),(45,66),(46,66),(64,27),(63,27),(62,76),(60,76),(76,27),(75,27),(74,93),(73,14),(71,14),(72,14),(54,105),(55,105),(83,1),(83,27),(82,27),(58,13),(69,10),(23,1),(18,34),(50,22),(48,22),(44,66),(43,66),(24,5),(37,32),(64,76),(61,76),(77,27),(78,27),(64,20),(61,20),(50,74),(48,74),(78,78),(77,78),(43,105),(44,105),(82,1),(84,5),(47,13),(47,53),(21,34),(19,13),(14,34),(12,10),(43,70),(44,70),(46,70),(45,70),(39,49),(21,49),(35,46),(14,46),(77,79),(75,79),(78,79),(76,79),(60,13),(71,10),(72,46),(62,49),(63,1),(80,69),(73,13),(79,27),(80,27),(74,59),(80,107),(81,17),(64,62),(80,70),(75,1),(46,46),(57,46),(77,37),(44,10),(55,10),(14,63),(13,34),(43,27),(44,27),(49,66),(47,70),(54,27),(55,27),(71,27),(70,27),(68,27),(69,27),(59,11),(61,93),(58,93),(60,93),(76,96),(75,96),(64,1),(81,51),(74,13),(80,28),(80,11),(12,63),(11,10),(46,27),(45,27),(48,66),(47,66),(41,29),(13,17),(57,27),(56,27),(72,27),(69,79),(69,20),(72,87),(48,93),(47,93),(56,87),(57,87),(45,87),(46,87),(50,1),(86,17),(50,44),(81,70),(18,41),(17,63),(15,44),(16,63),(44,22),(43,22),(45,22),(46,22),(17,5),(40,37),(16,8),(38,49),(55,76),(54,76),(57,76),(56,76),(60,98),(71,95),(70,59),(61,62),(83,32),(85,19),(83,70),(59,13),(68,10),(83,59),(82,86),(83,96),(69,62),(58,71),(76,1),(45,46),(56,46),(78,37),(43,10),(54,10)]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
def ds9 : List (Nat × Nat) := [(28,20),(13,19),(41,4),(24,28),(37,7),(42,16),(36,16),(22,31),(31,78),(32,78),(16,31),(38,62),(17,28),(40,71),(34,87),(33,87),(35,59),(14,59),(39,62),(21,62),(35,57),(77,102),(78,102),(58,4),(62,99),(4,57),(5,57),(58,38),(62,60),(77,69),(78,69),(79,3),(80,36),(80,3),(63,35),(73,26),(40,57),(57,90),(56,90),(74,7),(70,7),(10,57),(7,61),(57,60),(56,60),(59,26),(68,23),(83,38),(83,7),(85,3),(70,38),(74,38),(39,57),(38,57),(69,16),(72,90),(64,16),(61,16),(8,57),(6,70),(9,57),(64,38),(61,38),(60,85),(71,82),(69,38),(72,69),(60,26),(71,23),(13,2),(14,39),(24,2),(17,2),(21,39),(16,2),(22,2),(11,2),(12,39),(23,2),(18,2),(19,39),(15,2),(20,2),(16,39),(15,39),(17,39),(18,39),(12,2),(14,2),(19,2),(21,2),(55,72),(54,72),(69,72),(68,34),(71,72),(70,72),(13,76),(14,90),(44,72),(43,72),(47,94),(49,99),(59,38),(58,60),(60,60),(61,60),(76,69),(75,69),(81,3),(80,38),(80,73),(74,46),(64,49),(75,84),(76,84),(63,34),(64,84),(62,34),(60,34),(24,79),(17,79),(46,90),(45,90),(50,84),(49,88),(54,60),(55,60),(69,49),(58,37),(83,84),(82,84),(83,46),(72,38),(71,38),(74,69),(73,38),(58,81),(59,22),(60,81),(61,81),(73,25),(74,81),(72,25),(71,25),(21,99),(16,88),(22,88),(47,81),(48,81),(50,106),(48,106),(63,38),(64,60),(62,38),(60,38),(70,46),(61,49),(69,69),(71,69),(68,38),(70,69),(72,59),(62,62),(47,38),(49,42),(45,42),(46,42),(50,38),(48,38),(47,42),(48,42),(43,42),(44,42),(50,42),(49,38),(3,92),(3,96),(46,38),(45,38),(44,38),(43,38),(68,3),(69,3),(71,3),(70,3),(76,3),(75,3),(73,3),(74,3),(72,104),(71,104),(33,32),(34,32),(69,104),(72,3),(78,3),(77,3),(74,104),(70,104),(66,3),(65,3),(65,29),(67,3),(66,29),(65,78),(78,104),(77,104),(76,104),(75,104),(58,26),(69,23),(82,3),(83,35),(83,3),(62,85),(72,82),(36,49),(37,46),(47,26),(47,55),(84,3),(82,35),(49,31),(48,67),(6,57),(7,57),(75,38),(77,38),(76,38),(78,38),(46,59),(57,59),(77,71),(75,35),(55,23),(44,23),(43,3),(44,3),(49,11),(50,3),(47,3),(48,3),(45,3),(46,3),(48,11),(50,11),(47,11),(49,3),(3,57),(3,65),(46,11),(44,11),(45,11),(43,11),(54,3),(55,3),(62,101),(60,101),(64,3),(63,3),(58,3),(60,3),(59,3),(61,3),(32,29),(31,29),(56,3),(57,3),(61,101),(64,101),(62,3),(58,101),(52,3),(51,3),(53,3),(52,60),(52,38),(53,32),(54,101),(56,101),(55,101),(57,101),(80,5),(81,54),(80,22),(64,35),(74,26),(61,26),(70,23),(41,37),(42,49),(86,3),(81,38),(50,35),(50,67),(48,26),(49,62),(5,59),(8,62),(57,38),(56,38),(55,38),(54,38),(45,59),(56,59),(78,71),(76,35),(54,23),(43,23)]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
def ds10 : List (Nat × Nat) := [(13,20),(14,57),(75,102),(76,102),(58,99),(59,4),(60,99),(61,99),(47,56),(49,60),(69,21),(68,21),(70,21),(71,21),(44,21),(43,21),(55,21),(54,21),(80,4),(80,23),(81,36),(74,8),(64,17),(24,20),(17,20),(55,90),(54,90),(73,7),(74,99),(72,7),(71,7),(46,60),(45,60),(75,21),(76,21),(69,5),(58,8),(82,21),(83,21),(83,17),(49,29),(50,21),(60,83),(62,83),(63,21),(64,21),(21,57),(16,20),(22,20),(69,90),(68,16),(71,90),(70,90),(63,16),(64,102),(62,16),(60,16),(50,56),(48,56),(74,21),(73,21),(71,86),(72,86),(72,100),(62,103),(48,21),(47,21),(59,21),(61,21),(58,21),(60,21),(70,5),(61,8),(4,39),(5,39),(10,39),(7,43),(8,39),(6,52),(9,39),(3,74),(3,78),(6,39),(7,39),(3,39),(3,47),(5,41),(8,44),(28,2),(35,39),(40,39),(39,39),(38,39),(13,72),(14,72),(24,84),(17,97),(21,81),(16,106),(22,81),(33,14),(34,14),(36,39),(37,39),(32,11),(31,11),(41,39),(42,39),(13,1),(41,22),(57,72),(56,72),(69,34),(72,72),(11,5),(12,57),(46,72),(45,72),(47,99),(48,99),(47,60),(48,60),(69,86),(72,21),(45,21),(46,21),(56,21),(57,21),(86,1),(81,56),(50,17),(50,49),(24,10),(37,25),(77,84),(78,84),(64,34),(61,34),(23,17),(18,20),(44,90),(43,90),(50,88),(48,88),(43,60),(44,60),(78,21),(77,21),(47,8),(47,37),(84,10),(82,17),(48,29),(50,29),(61,83),(64,83),(42,34),(36,34),(22,13),(58,22),(62,81),(74,25),(70,25),(19,57),(15,20),(20,8),(47,76),(49,81),(50,102),(49,106),(50,60),(49,56),(74,86),(70,86),(49,13),(48,49),(47,29),(49,21),(62,21),(58,83),(48,8),(49,44),(32,74),(31,74),(58,56),(62,42),(56,42),(57,42),(64,56),(61,56),(59,42),(58,42),(60,42),(61,42),(54,42),(55,42),(63,42),(64,42),(62,56),(60,56),(51,14),(52,14),(52,56),(53,14),(53,21),(52,42),(56,56),(57,56),(55,56),(54,56),(38,44),(16,13),(40,53),(17,10),(68,5),(59,8),(83,56),(85,21),(83,25),(71,100),(60,103),(16,57),(15,49),(17,57),(18,46),(69,67),(58,55),(83,102),(82,79),(83,64),(70,64),(61,67),(46,29),(45,29),(43,29),(44,29),(56,83),(54,83),(57,83),(55,83),(56,41),(45,41),(54,5),(43,5),(78,53),(76,17),(33,74),(34,74),(78,51),(77,51),(70,56),(74,56),(72,51),(69,56),(76,51),(75,51),(72,56),(71,56),(74,51),(73,51),(69,51),(71,51),(68,51),(70,51),(65,21),(66,21),(66,11),(65,86),(65,11),(67,11),(75,56),(76,56),(78,56),(77,56),(14,41),(35,41),(21,44),(39,44),(80,21),(79,21),(80,54),(73,8),(63,17),(71,5),(60,8),(12,5),(14,20),(19,8),(21,20),(81,1),(80,56),(80,91),(74,64),(64,67),(72,41),(62,44),(45,56),(46,56),(44,56),(43,56),(76,86),(75,86),(78,86),(77,86),(57,41),(46,41),(55,5),(44,5),(77,53),(75,17)]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
def ds11 : List (Nat × Nat) := [(29,4),(30,16),(28,49),(38,4),(16,71),(17,62),(40,4),(21,19),(39,7),(35,7),(14,31),(42,28),(41,31),(19,71),(21,104),(14,104),(12,62),(33,28),(32,31),(37,31),(36,19),(16,87),(18,31),(15,19),(17,87),(34,31),(31,19),(36,17),(37,8),(77,4),(75,4),(76,4),(78,4),(6,71),(7,62),(49,89),(48,107),(62,35),(72,26),(47,95),(84,4),(47,82),(82,85),(69,73),(82,4),(58,82),(83,36),(83,85),(77,103),(55,73),(44,73),(75,85),(57,91),(46,91),(42,5),(41,8),(57,7),(55,7),(54,7),(56,7),(8,61),(5,61),(50,95),(50,82),(81,7),(86,7),(74,73),(64,82),(80,86),(80,49),(81,67),(43,85),(45,103),(54,85),(76,82),(78,100),(56,103),(48,73),(49,91),(61,73),(70,85),(6,53),(7,44),(8,43),(5,43),(1,72),(2,72),(8,50),(5,50),(3,53),(3,85),(6,37),(7,49),(3,37),(3,80),(29,11),(30,2),(28,44),(36,35),(37,26),(42,23),(41,26),(15,35),(16,72),(17,72),(18,26),(21,97),(19,55),(12,67),(14,97),(39,14),(21,35),(14,26),(35,14),(31,35),(34,26),(16,55),(40,11),(38,11),(17,67),(32,26),(33,23),(38,10),(16,53),(17,44),(40,13),(57,25),(54,25),(56,25),(55,25),(16,90),(15,17),(18,8),(17,90),(43,79),(45,79),(46,79),(44,79),(61,107),(70,98),(71,62),(60,71),(69,107),(83,98),(58,95),(82,29),(83,69),(59,46),(83,83),(85,72),(68,37),(83,94),(45,1),(56,1),(76,49),(43,37),(54,37),(78,13),(21,1),(39,1),(35,13),(14,13),(77,22),(76,22),(78,22),(75,22),(19,37),(21,79),(14,79),(12,49),(45,97),(43,97),(44,97),(46,97),(74,107),(64,95),(80,62),(80,97),(81,44),(63,46),(73,37),(80,96),(79,84),(80,84),(57,13),(77,10),(75,46),(55,49),(46,13),(44,49),(62,1),(72,13),(71,49),(60,37),(42,10),(41,13),(48,89),(49,107),(50,100),(50,77),(86,14),(81,14),(61,89),(70,80),(74,89),(64,77),(81,62),(80,44),(80,79),(8,68),(5,68),(56,14),(54,14),(55,14),(57,14),(56,98),(54,80),(78,95),(43,80),(76,77),(45,98),(21,86),(19,53),(12,44),(14,86),(72,8),(62,17),(64,100),(74,91),(80,104),(81,49),(80,67),(39,17),(21,17),(14,8),(35,8),(71,44),(60,53),(63,41),(73,53),(80,78),(79,78),(80,102),(78,29),(75,29),(77,29),(76,29),(46,104),(44,104),(43,104),(45,104),(46,8),(75,41),(44,44),(77,5),(55,44),(57,8),(32,13),(33,10),(45,85),(43,103),(56,85),(78,82),(76,100),(54,103),(31,17),(34,8),(57,31),(77,28),(46,31),(44,67),(75,64),(55,67),(3,71),(3,103),(46,89),(44,107),(57,89),(77,80),(55,107),(75,98),(56,35),(78,26),(45,35),(43,71),(76,62),(54,71),(51,1),(65,1),(66,19),(52,17),(52,62),(67,5),(65,35),(53,26),(53,13),(65,85),(66,17),(52,49),(36,1),(37,13),(47,100),(82,80),(47,77),(84,11),(49,73),(48,91),(69,89),(83,80),(58,77),(83,51),(82,11),(62,19),(72,31),(6,55),(7,67),(78,11),(76,11),(75,11),(77,11),(44,89),(46,107),(55,89),(75,80),(57,107),(77,98),(15,1),(17,105),(16,105),(18,13),(58,100),(83,54),(83,103),(69,91),(82,22),(70,103),(61,91),(16,37),(40,8),(38,5),(17,49),(59,41),(83,101),(85,76),(68,53),(83,76),(71,67),(60,55),(56,32),(55,32),(57,32),(54,32),(44,86),(46,86),(45,86),(43,86),(78,8),(56,17),(76,44),(54,53),(45,17),(43,53),(31,1),(34,13),(75,103),(57,73),(46,73),(77,85),(55,91),(44,91),(32,8),(33,5),(76,67),(45,19),(56,19),(54,55),(43,55),(78,31),(3,55),(3,98),(54,98),(56,80),(76,95),(45,80),(78,77),(43,98),(75,59),(46,26),(55,62),(57,26),(44,62),(77,23),(52,1),(66,1),(65,19),(51,17),(53,31),(65,80),(66,35),(52,67),(52,44),(67,10),(65,17),(53,8)]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
def ds12 : List (Nat × Nat) := [(28,32),(36,4),(42,4),(22,28),(13,31),(41,7),(24,19),(37,16),(34,75),(33,75),(21,71),(39,71),(35,62),(14,62),(32,87),(31,87),(40,59),(17,19),(16,28),(38,71),(38,60),(39,60),(69,4),(72,102),(64,4),(61,4),(6,58),(8,60),(9,58),(69,50),(72,57),(60,35),(71,26),(64,50),(61,50),(71,73),(60,82),(35,60),(58,7),(62,90),(78,99),(77,99),(4,60),(5,60),(77,57),(78,57),(73,35),(63,23),(80,48),(79,6),(80,6),(62,69),(58,50),(40,60),(74,16),(70,16),(56,102),(57,102),(10,59),(7,70),(74,50),(70,50),(56,69),(57,69),(85,5),(83,50),(83,16),(59,35),(68,26),(16,14),(21,42),(22,14),(13,14),(14,42),(24,14),(17,14),(15,14),(19,42),(20,14),(11,14),(12,42),(23,14),(18,14),(21,14),(19,14),(12,14),(14,14),(18,42),(17,42),(16,42),(15,42),(59,25),(58,72),(61,72),(60,72),(74,72),(73,34),(72,34),(71,34),(16,76),(21,90),(22,76),(47,72),(48,72),(50,94),(48,94),(68,50),(69,57),(71,57),(70,57),(72,62),(62,71),(64,69),(60,50),(63,50),(62,50),(61,46),(70,37),(68,22),(69,84),(70,84),(71,84),(54,84),(55,84),(13,79),(14,102),(47,97),(49,90),(43,84),(44,84),(76,57),(75,57),(64,46),(74,37),(81,6),(80,85),(80,50),(61,69),(60,69),(59,50),(58,69),(64,81),(63,22),(62,22),(60,22),(76,81),(75,81),(24,88),(17,88),(50,81),(49,76),(45,102),(46,102),(73,50),(74,57),(72,50),(71,50),(55,69),(54,69),(82,81),(83,37),(83,81),(69,46),(58,49),(47,6),(48,6),(43,6),(44,6),(50,6),(49,2),(47,2),(49,6),(45,6),(46,6),(50,2),(48,2),(3,60),(3,56),(44,2),(43,2),(46,2),(45,2),(59,6),(58,6),(60,6),(61,6),(54,6),(55,6),(63,6),(64,6),(62,92),(60,92),(32,20),(31,20),(58,92),(62,6),(56,6),(57,6),(64,92),(61,92),(52,69),(53,29),(51,6),(52,50),(52,6),(53,6),(56,92),(57,92),(54,92),(55,92),(61,35),(70,26),(74,35),(64,23),(81,66),(80,8),(80,25),(42,46),(41,49),(48,35),(49,71),(50,64),(50,23),(86,6),(81,50),(8,71),(5,62),(54,50),(56,50),(57,50),(55,50),(78,59),(43,26),(56,62),(54,26),(45,62),(76,23),(50,50),(48,50),(49,51),(47,50),(46,51),(45,51),(50,51),(49,50),(48,51),(47,51),(44,51),(43,51),(3,105),(3,104),(43,50),(45,50),(46,50),(44,50),(74,6),(71,101),(73,6),(72,101),(70,6),(71,6),(68,6),(69,6),(75,6),(76,6),(34,29),(33,29),(70,101),(74,101),(72,6),(69,101),(77,6),(78,6),(67,6),(65,87),(65,6),(66,20),(66,6),(65,20),(77,101),(75,101),(76,101),(78,101),(72,73),(62,82),(83,6),(82,6),(83,23),(58,35),(69,26),(37,37),(36,46),(48,64),(49,28),(84,6),(82,23),(47,35),(47,67),(7,60),(6,60),(77,50),(78,50),(75,50),(76,50),(77,59),(44,26),(57,62),(55,26),(46,62),(75,23)]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
def ds13 : List (Nat × Nat) := [(16,32),(21,60),(22,32),(68,4),(69,102),(70,102),(71,102),(64,99),(63,4),(62,4),(60,4),(47,24),(48,24),(58,24),(59,24),(61,24),(60,24),(70,8),(61,17),(48,68),(50,68),(73,24),(72,83),(74,24),(71,83),(62,100),(72,91),(13,32),(14,60),(59,7),(58,90),(61,90),(60,90),(76,99),(75,99),(44,24),(43,24),(55,24),(54,24),(64,5),(74,17),(81,48),(80,7),(80,26),(49,69),(47,68),(71,24),(70,24),(69,24),(68,24),(24,32),(17,32),(74,90),(73,16),(72,16),(71,16),(54,102),(55,102),(50,24),(49,20),(64,24),(63,24),(60,74),(62,74),(45,69),(46,69),(76,24),(75,24),(83,5),(83,24),(82,24),(69,8),(58,17),(6,40),(8,42),(9,40),(4,42),(5,42),(10,41),(7,52),(3,42),(3,38),(8,53),(5,44),(3,87),(3,86),(7,42),(6,42),(28,14),(38,42),(39,42),(35,42),(40,42),(16,94),(21,72),(22,72),(13,84),(14,84),(24,81),(17,106),(32,2),(31,2),(42,42),(41,42),(34,11),(33,11),(37,42),(36,42),(36,22),(42,22),(22,10),(58,25),(62,72),(74,34),(70,34),(15,32),(19,60),(20,17),(47,79),(49,72),(50,99),(49,94),(47,20),(49,24),(58,74),(62,24),(48,17),(49,53),(50,69),(49,68),(70,83),(74,83),(48,46),(49,10),(13,13),(41,25),(69,22),(72,84),(56,84),(57,84),(11,8),(12,60),(47,90),(48,90),(45,84),(46,84),(45,24),(46,24),(56,24),(57,24),(50,46),(50,5),(86,13),(81,68),(48,69),(47,69),(72,24),(69,83),(24,1),(37,34),(64,22),(61,22),(78,81),(77,81),(23,5),(18,32),(50,76),(48,76),(43,102),(44,102),(50,20),(48,20),(64,74),(61,74),(44,69),(43,69),(77,24),(78,24),(84,1),(82,5),(47,17),(47,49),(33,86),(34,86),(69,68),(72,39),(78,39),(77,39),(74,68),(70,68),(68,39),(69,39),(71,39),(70,39),(76,39),(75,39),(73,39),(74,39),(72,68),(71,68),(65,83),(67,2),(66,24),(65,2),(65,24),(66,2),(78,68),(77,68),(75,68),(76,68),(39,53),(21,53),(14,44),(35,44),(71,8),(60,17),(63,5),(73,17),(80,66),(80,24),(79,24),(21,32),(19,17),(12,8),(14,32),(72,44),(62,53),(64,64),(74,55),(81,13),(80,103),(80,68),(43,68),(46,68),(44,68),(45,68),(75,83),(77,83),(78,83),(76,83),(44,8),(77,41),(46,44),(75,5),(57,44),(55,8),(31,86),(32,86),(61,68),(64,68),(62,51),(58,68),(57,51),(56,51),(64,51),(60,68),(63,51),(62,68),(61,51),(60,51),(59,51),(58,51),(55,51),(54,51),(53,11),(52,51),(52,11),(53,24),(51,11),(52,68),(54,68),(57,68),(55,68),(56,68),(17,1),(40,41),(38,53),(16,10),(60,100),(71,91),(83,34),(85,23),(83,68),(68,8),(59,17),(18,37),(17,60),(16,60),(15,46),(61,64),(70,55),(82,88),(83,55),(83,99),(69,64),(58,67),(43,20),(44,20),(46,20),(45,20),(54,74),(55,74),(56,74),(57,74),(43,8),(78,41),(45,44),(76,5),(56,44),(54,8)]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
def ds14 : List (Nat × Nat) := [(30,4),(29,7),(28,46),(16,59),(38,7),(40,7),(17,71),(39,16),(21,31),(35,16),(14,28),(36,31),(37,28),(15,31),(16,75),(18,28),(17,75),(34,28),(31,31),(41,28),(42,19),(21,101),(12,71),(19,59),(14,101),(32,28),(33,19),(36,5),(37,17),(78,7),(76,7),(77,7),(75,7),(6,59),(7,71),(47,73),(47,98),(82,82),(84,7),(58,73),(69,85),(83,82),(82,7),(83,48),(44,85),(46,103),(55,85),(75,82),(77,100),(57,103),(48,95),(49,77),(72,35),(62,23),(42,8),(41,17),(56,16),(54,16),(57,16),(55,16),(8,70),(5,70),(48,85),(49,103),(61,85),(70,82),(50,73),(86,16),(50,98),(81,16),(64,73),(81,64),(74,85),(80,83),(80,46),(56,100),(45,100),(76,73),(54,82),(43,82),(78,91),(6,41),(7,53),(8,52),(5,52),(2,75),(1,74),(6,49),(7,46),(3,49),(3,89),(8,47),(5,47),(3,82),(3,41),(30,14),(29,2),(28,53),(36,23),(37,35),(42,26),(41,35),(16,84),(15,23),(18,35),(17,84),(19,67),(21,106),(12,64),(14,106),(38,2),(16,67),(40,2),(17,64),(32,35),(33,26),(21,23),(35,11),(39,11),(14,35),(34,35),(31,23),(16,41),(38,1),(40,10),(17,53),(56,34),(57,34),(55,34),(54,34),(15,5),(16,102),(17,102),(18,17),(46,88),(44,88),(45,88),(43,88),(58,98),(69,95),(83,107),(83,57),(82,20),(68,49),(59,37),(85,74),(83,97),(83,74),(56,13),(78,10),(76,46),(54,49),(45,13),(43,49),(70,107),(61,95),(60,59),(71,71),(39,13),(21,13),(35,10),(14,10),(78,25),(77,25),(75,25),(76,25),(21,88),(19,49),(14,88),(12,46),(44,106),(46,106),(43,106),(45,106),(62,13),(72,10),(71,46),(60,49),(64,98),(80,106),(74,95),(80,71),(81,53),(73,49),(79,81),(80,81),(63,37),(80,105),(77,1),(44,46),(55,46),(75,37),(46,10),(57,10),(36,13),(37,10),(47,80),(47,91),(84,2),(82,89),(49,85),(48,103),(58,80),(69,77),(82,2),(83,89),(83,39),(62,31),(72,28),(6,67),(7,64),(77,2),(75,2),(78,2),(76,2),(77,107),(75,89),(46,95),(57,95),(44,77),(55,77),(16,93),(15,13),(17,93),(18,10),(69,103),(58,91),(83,100),(83,66),(82,25),(70,100),(61,103),(38,8),(16,49),(40,17),(17,46),(68,41),(59,44),(85,75),(83,79),(83,92),(71,64),(60,67),(57,29),(56,29),(54,29),(55,29),(45,83),(43,83),(46,83),(44,83),(54,41),(43,41),(56,5),(45,5),(76,53),(78,17),(31,13),(34,10),(46,85),(44,103),(57,85),(77,82),(75,100),(55,103),(32,17),(33,8),(56,31),(78,28),(45,31),(43,67),(76,64),(54,67),(3,67),(3,107),(45,89),(43,107),(56,89),(78,80),(54,107),(76,98),(57,35),(77,26),(46,35),(44,71),(75,62),(55,71),(52,64),(67,1),(65,89),(53,17),(51,5),(65,5),(66,13),(52,53),(52,13),(66,23),(65,31),(53,28),(42,1),(41,10),(49,95),(48,77),(50,80),(81,11),(50,91),(86,11),(70,89),(61,77),(64,80),(80,88),(74,77),(81,71),(80,53),(8,65),(5,65),(57,11),(55,11),(56,11),(54,11),(43,89),(45,107),(54,89),(76,80),(56,107),(78,98),(19,41),(14,83),(21,83),(12,53),(62,5),(72,17),(74,103),(80,101),(80,64),(64,91),(81,46),(21,5),(35,17),(39,5),(14,17),(60,41),(71,53),(73,41),(79,87),(80,99),(63,44),(80,87),(77,20),(78,20),(76,20),(75,20),(43,101),(45,101),(44,101),(46,101),(77,8),(57,17),(75,44),(55,53),(46,17),(44,53),(33,1),(32,10),(54,100),(43,100),(78,73),(56,82),(45,82),(76,91),(34,17),(31,5),(55,64),(77,19),(44,64),(46,28),(75,55),(57,28),(3,100),(3,59),(75,107),(77,89),(44,95),(55,95),(46,77),(57,77),(43,59),(54,59),(76,71),(78,35),(56,23),(45,23),(53,35),(65,82),(67,8),(52,46),(52,5),(66,5),(65,13),(53,10),(51,13),(65,23),(66,31),(52,71)]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
def ds15 : List (Nat × Nat) := [(28,29),(37,4),(24,31),(22,19),(36,7),(42,7),(41,16),(13,28),(31,75),(32,75),(38,59),(17,31),(16,19),(40,62),(33,78),(34,78),(39,59),(14,71),(21,59),(35,71),(40,69),(70,4),(74,4),(56,99),(57,99),(7,58),(10,58),(57,57),(56,57),(68,35),(83,4),(59,23),(85,4),(83,47),(74,47),(70,47),(38,69),(39,69),(61,7),(64,7),(72,99),(69,7),(9,59),(6,61),(8,69),(61,47),(64,47),(60,73),(71,85),(72,60),(69,47),(71,35),(60,23),(35,69),(78,90),(77,90),(62,102),(58,16),(5,69),(4,69),(58,47),(62,57),(78,60),(77,60),(63,26),(80,15),(73,23),(80,45),(79,15),(17,11),(24,11),(22,11),(16,11),(21,51),(14,51),(13,11),(18,11),(23,11),(20,11),(15,11),(19,51),(12,51),(11,11),(15,51),(17,51),(16,51),(18,51),(19,11),(14,11),(21,11),(12,11),(60,25),(62,25),(64,72),(63,25),(76,72),(75,72),(17,76),(24,76),(49,79),(50,72),(45,99),(46,99),(54,57),(55,57),(58,46),(83,49),(83,72),(69,37),(82,72),(74,60),(71,47),(73,47),(72,47),(71,22),(72,22),(74,84),(73,22),(60,84),(61,84),(59,34),(58,84),(22,79),(16,79),(21,102),(48,97),(50,97),(48,84),(47,84),(62,47),(60,47),(64,57),(63,47),(70,49),(61,37),(70,60),(71,60),(68,47),(69,60),(62,59),(72,71),(54,81),(55,81),(71,81),(70,81),(68,25),(69,81),(14,99),(13,88),(43,81),(44,81),(49,102),(47,106),(58,57),(60,57),(59,47),(61,57),(75,60),(76,60),(74,49),(80,82),(80,47),(64,37),(81,15),(45,39),(46,39),(48,47),(50,47),(47,47),(49,39),(43,39),(44,39),(49,47),(50,39),(47,39),(48,39),(3,101),(3,93),(44,47),(46,47),(43,47),(45,47),(76,15),(75,15),(72,92),(71,92),(74,15),(73,15),(69,15),(71,15),(68,15),(70,15),(33,20),(34,20),(78,15),(77,15),(70,92),(74,92),(72,15),(69,92),(66,32),(65,32),(65,75),(66,15),(67,15),(65,15),(76,92),(78,92),(75,92),(77,92),(69,35),(83,26),(58,23),(83,15),(82,15),(62,73),(72,85),(36,37),(37,49),(47,64),(82,26),(47,23),(84,15),(49,19),(48,55),(7,69),(6,69),(76,47),(78,47),(77,47),(75,47),(55,35),(75,26),(44,35),(46,71),(77,62),(57,71),(50,15),(49,14),(48,15),(47,15),(44,15),(43,15),(50,14),(48,14),(49,15),(47,14),(46,15),(45,15),(3,68),(3,69),(45,14),(43,14),(44,14),(46,14),(64,15),(60,104),(63,15),(62,104),(61,15),(60,15),(59,15),(58,15),(55,15),(54,15),(31,32),(32,32),(61,104),(64,104),(62,15),(58,104),(57,15),(56,15),(52,47),(53,15),(53,20),(52,15),(52,57),(51,15),(57,104),(55,104),(54,104),(56,104),(70,35),(61,23),(64,26),(80,34),(74,23),(81,63),(80,17),(42,37),(41,46),(49,59),(48,23),(50,26),(81,47),(50,55),(86,15),(5,71),(8,59),(55,47),(57,47),(54,47),(56,47),(54,35),(76,26),(43,35),(45,71),(78,62),(56,71)]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
def ds16 : List (Nat × Nat) := [(17,29),(24,29),(71,4),(72,4),(74,102),(73,4),(54,99),(55,99),(46,57),(45,57),(75,33),(76,33),(58,5),(83,33),(82,33),(69,17),(83,8),(49,32),(50,33),(63,33),(62,86),(64,33),(60,86),(22,29),(16,29),(21,69),(60,7),(62,7),(64,90),(63,7),(71,99),(70,99),(68,7),(69,99),(48,65),(50,65),(71,74),(72,74),(73,33),(74,33),(72,103),(62,91),(48,33),(47,33),(60,33),(61,33),(58,33),(59,33),(61,5),(70,17),(14,69),(13,29),(76,90),(75,90),(60,102),(61,102),(59,16),(58,102),(49,57),(47,65),(68,33),(70,33),(69,33),(71,33),(43,33),(44,33),(54,33),(55,33),(74,5),(81,45),(80,35),(64,8),(80,16),(7,40),(10,40),(9,41),(6,43),(8,51),(5,51),(4,51),(3,83),(3,75),(7,51),(6,51),(3,50),(3,51),(5,53),(8,41),(28,11),(40,51),(38,51),(39,51),(35,51),(17,94),(24,72),(22,84),(16,97),(21,84),(14,81),(13,81),(33,2),(34,2),(36,51),(37,51),(31,14),(32,14),(42,51),(41,51),(37,22),(24,13),(61,25),(64,25),(78,72),(77,72),(18,29),(23,8),(48,79),(50,79),(43,99),(44,99),(43,57),(44,57),(78,33),(77,33),(47,46),(82,8),(47,5),(84,13),(50,32),(48,32),(61,86),(64,86),(22,1),(36,25),(42,25),(70,22),(74,22),(62,84),(58,34),(20,5),(15,29),(19,69),(49,97),(50,90),(49,84),(47,88),(49,65),(50,57),(70,74),(74,74),(49,1),(48,37),(49,33),(47,32),(62,33),(58,86),(49,41),(48,5),(41,34),(13,10),(56,81),(57,81),(72,81),(69,25),(12,69),(11,17),(45,81),(46,81),(48,102),(47,102),(47,57),(48,57),(72,33),(69,74),(46,33),(45,33),(57,33),(56,33),(50,8),(81,65),(50,37),(86,10),(32,83),(31,83),(56,39),(57,39),(61,65),(64,65),(62,39),(58,65),(54,39),(55,39),(62,65),(60,65),(64,39),(63,39),(58,39),(60,39),(59,39),(61,39),(53,33),(52,65),(52,39),(51,2),(53,2),(52,2),(55,65),(54,65),(56,65),(57,65),(16,1),(40,44),(38,41),(17,13),(59,5),(85,22),(83,65),(68,17),(83,22),(71,103),(60,91),(15,37),(17,69),(16,69),(18,49),(58,64),(83,67),(83,90),(69,55),(82,76),(70,67),(61,55),(45,32),(44,32),(46,32),(43,32),(55,86),(57,86),(56,86),(54,86),(76,8),(54,17),(78,44),(56,53),(43,17),(45,53),(34,83),(33,83),(70,65),(74,65),(72,42),(69,65),(77,42),(78,42),(74,42),(71,65),(73,42),(72,65),(70,42),(71,42),(68,42),(69,42),(75,42),(76,42),(65,14),(66,14),(67,14),(65,33),(65,74),(66,33),(76,65),(77,65),(75,65),(78,65),(21,41),(35,53),(39,41),(14,53),(60,5),(71,17),(73,5),(80,63),(79,33),(63,8),(80,33),(19,5),(14,29),(21,29),(12,17),(62,41),(72,53),(74,67),(80,100),(80,65),(64,55),(81,10),(44,65),(43,65),(45,65),(46,65),(78,74),(76,74),(77,74),(75,74),(75,8),(55,17),(77,44),(57,53),(44,17),(46,53)]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
def ds17 : List (Nat × Nat) := [(28,37),(30,7),(29,16),(14,19),(35,4),(39,4),(21,28),(17,59),(40,16),(16,62),(38,16),(41,19),(42,31),(14,92),(12,59),(21,92),(19,62),(33,31),(32,19),(37,19),(36,28),(17,78),(18,19),(15,28),(16,78),(31,28),(34,19),(41,5),(42,17),(54,4),(55,4),(56,4),(57,4),(5,58),(8,58),(81,4),(86,4),(50,85),(50,107),(80,37),(80,74),(81,55),(64,85),(74,82),(78,103),(54,73),(43,73),(76,85),(56,91),(45,91),(49,100),(48,82),(70,73),(61,82),(37,5),(36,8),(76,16),(75,16),(78,16),(77,16),(7,59),(6,62),(49,80),(48,98),(62,26),(72,23),(82,73),(84,16),(47,85),(47,107),(83,45),(83,73),(82,16),(58,85),(69,82),(57,100),(46,100),(75,73),(55,82),(44,82),(77,91),(5,40),(8,40),(7,41),(6,44),(2,78),(1,73),(5,38),(8,38),(3,44),(3,73),(7,37),(6,46),(3,77),(3,46),(28,41),(30,11),(29,14),(41,23),(42,35),(37,23),(36,26),(14,94),(12,55),(19,64),(21,94),(17,81),(18,23),(16,81),(15,26),(14,23),(35,2),(21,26),(39,2),(31,26),(34,23),(17,55),(40,14),(38,14),(16,64),(33,35),(32,23),(14,1),(35,1),(39,10),(21,10),(75,34),(76,34),(78,34),(77,34),(12,37),(14,76),(21,76),(19,46),(46,94),(45,94),(44,94),(43,94),(81,41),(80,59),(80,94),(64,107),(74,98),(80,93),(80,72),(79,72),(73,46),(63,49),(46,1),(57,1),(75,49),(44,37),(55,37),(77,13),(72,1),(62,10),(60,46),(71,37),(17,41),(40,1),(16,44),(38,13),(55,22),(54,22),(56,22),(57,22),(18,5),(17,99),(15,8),(16,99),(44,76),(43,76),(46,76),(45,76),(61,98),(70,95),(71,59),(60,62),(82,32),(83,60),(83,95),(58,107),(69,98),(83,106),(83,86),(85,73),(68,46),(59,49),(78,1),(43,46),(54,46),(76,37),(45,10),(56,10),(41,1),(42,13),(86,2),(81,2),(50,89),(50,103),(48,80),(49,98),(80,41),(81,59),(80,76),(64,89),(74,80),(61,80),(70,77),(5,56),(8,56),(55,2),(54,2),(57,2),(56,2),(78,107),(76,89),(45,95),(56,95),(43,77),(54,77),(12,41),(14,74),(19,44),(21,74),(81,37),(80,55),(80,92),(74,100),(64,103),(72,5),(62,8),(14,5),(35,5),(21,8),(39,8),(80,75),(80,90),(79,75),(73,44),(63,53),(71,41),(60,44),(76,32),(75,32),(77,32),(78,32),(45,92),(46,92),(43,92),(44,92),(55,41),(44,41),(57,5),(46,5),(75,53),(77,17),(32,1),(33,13),(76,103),(56,73),(45,73),(78,85),(54,91),(43,91),(31,8),(34,5),(75,67),(46,19),(57,19),(55,55),(44,55),(77,31),(3,62),(3,91),(55,98),(57,80),(75,95),(46,80),(77,77),(44,98),(76,59),(45,26),(54,62),(56,26),(43,62),(78,23),(53,1),(65,26),(66,8),(52,59),(52,37),(66,28),(65,73),(51,10),(53,23),(65,10),(67,17),(52,8),(37,1),(36,10),(48,100),(49,82),(84,14),(82,77),(47,89),(47,103),(72,19),(62,28),(83,42),(82,14),(83,77),(58,89),(69,80),(7,55),(6,64),(75,14),(76,14),(77,14),(78,14),(57,98),(55,80),(77,95),(44,80),(75,77),(46,98),(18,1),(17,96),(16,96),(15,10),(61,100),(70,91),(82,34),(83,63),(83,91),(69,100),(58,103),(17,37),(40,5),(38,17),(16,46),(60,64),(71,55),(83,88),(83,104),(85,77),(68,44),(59,53),(54,20),(55,20),(57,20),(56,20),(43,74),(44,74),(45,74),(46,74),(45,8),(76,41),(43,44),(78,5),(54,44),(56,8),(34,1),(31,10),(55,100),(44,100),(77,73),(57,82),(46,82),(75,91),(33,17),(32,5),(54,64),(78,19),(43,64),(45,28),(76,55),(56,28),(3,95),(3,64),(76,107),(78,89),(43,95),(54,95),(45,77),(56,77),(44,59),(55,59),(75,71),(77,35),(57,23),(46,23),(52,41),(66,26),(65,8),(53,19),(53,5),(65,28),(67,13),(52,10),(52,55),(66,10),(65,77),(51,8)]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
def sc0 : List Nat := [
  0x51d8ab240,0x6a456b240,0xb5389c240,0x8ea55c240,0x52a6e5240,
  0x693b25240,0x52b361680,0x32b561680,0x50b969680,0x313969680,
  0xb6444b680,0x52994b680,0x46436b680,0x31196b680,0xb5384c680,
  0x8e954c680,0x52b84d680,0x8d1b0d680,0x32b465680,0x44bb25680,
  0x52b359880,0x32b559880,0x713369880,0x70b569880,0x45db0b880,
  0x72954b880,0x31d46b880,0x71136b880,0xb516cc880,0x66b54c880,
  0xb4b45c880,0x46b35c880,0x5296cd880,0x653b0d880,0x50b959a80,
  0x313959a80,0x713361a80,0x70b561a80,0x51d84ba80,0x66454ba80,
  0x8dd44ca80,0x65394ca80,0x8d135ca80,0x44b95ca80,0x71384da80,
  0x4646cda80,0x70b465a80,0x3116e5a80,0xb642994c0,0x32a9594c0,
  0x29db214c0,0x72a3614c0,0x31d8a94c0,0x6a43694c0,0x6a994c4c0,
  0x66a94c4c0,0xb4a85c4c0,0x2a995c4c0,0x72a84d4c0,0x72988d4c0,
  0x7292a54c0,0x64ab254c0,0x2a4559ac0,0x50a959ac0,0x51d2a1ac0,
  0x70a561ac0,0x31d852ac0,0x664352ac0,0x45d88cac0,0x69194cac0,
  0x29195cac0,0x44a95cac0,0x6a444dac0,0x71188dac0,0x70a465ac0,
  0x7112a5ac0,0xb4b899500,0x8ea359500,0xb4a6e1500,0x6ab361500,
  0x8dd2a9500,0x68b969500,0x6a994b500,0x66a94b500,0x29d86b500,
  0x64a96b500,0x6ab84d500,0x66b88d500,0x66b2a5500,0x2a96e5500,
  0xb532a1700,0x2ab561700,0x8ca569700,0x293969700,0xb4b852700,
  0x8e9352700,0xb5188b700,0x46a94b700,0x29196b700,0x44a96b700,
  0x8ea44d700,0x46b88d700,0x2ab465700,0x46b2a5700,0x32b899540,
  0x8cab19540,0x32a6e1540,0x68bb21540,0x70b8a9540,0x2a46e9540,
  0x72a84b540,0x72988b540,0x70a86b540,0x6642ab540,0x6ab84c540,
  0x66b88c540,0x2ab85c540,0x8e929c540,0x52b299940,0x293b19940,
  0x7132a9940,0x50a6e9940,0x3296d2940,0x64bb12940,0x72a44b940,
  0x691b0b940,0x70a46b940,0x7112ab940,0x6ab44c940,0x46a6cc940,
  0x2ab45c940,0x46b29c940]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
def sc1 : List Nat := [
  0xb64283611,0x32a943611,0xb6408b611,0x12a94b611,0x2a416b611,
  0xa436b611,0x30296b611,0x10a96b611,0xb4b884611,0x8ea344611,
  0xb4388c611,0x8ea14c611,0x32b885611,0x8cab05611,0x12b88d611,
  0x8c2b0d611,0x32b0a5611,0x12b2a5611,0x283b25611,0x8bb25611,
  0x29db03811,0x72a343811,0x9db0b811,0x72a14b811,0x31d0ab811,
  0x11d2ab811,0x70a16b811,0x70236b811,0xb4a6c4811,0x6ab344811,
  0xb426cc811,0x6ab14c811,0xb4b09c811,0xb4329c811,0x2ab15c811,
  0xab35c811,0x32a6c5811,0x68bb05811,0x12a6cd811,0x683b0d811,
  0x31d883a11,0x6a4343a11,0x11d88ba11,0x6a414ba11,0x8dd284a11,
  0x68b944a11,0x8dd08ca11,0x68394ca11,0x8ca15ca11,0x8c235ca11,
  0x28395ca11,0x8b95ca11,0x70b885a11,0x2a46c5a11,0x70388da11,
  0xa46cda11,0x70b0a5a11,0x7032a5a11,0x3026e5a11,0x10a6e5a11,
  0xb646c8091,0x8ddb08091,0x31d82b091,0x62436b091,0xb4b81c091,
  0x8e835c091,0x3286e5091,0x60bb25091,0x32b160691,0x12b360691,
  0x303968691,0x10b968691,0xb64203691,0x328943691,0x22416b691,
  0x10896b691,0xb4b804691,0x8e8344691,0xb4380c691,0x8e814c691,
  0x32b805691,0x8c8b05691,0x12b225691,0x203b25691,0x32b158891,
  0x12b358891,0x70b168891,0x703368891,0x21db03891,0x728343891,
  0x11d22b891,0x70816b891,0xb486c4891,0x62b344891,0xb4321c891,
  0x22b15c891,0x3286c5891,0x60bb05891,0x1286cd891,0x603b0d891,
  0x303958a91,0x10b958a91,0x70b160a91,0x703360a91,0x31d803a91,
  0x624343a91,0x11d80ba91,0x62414ba91,0x8dd204a91,0x60b944a91,
  0x8c815ca91,0x20395ca91,0x70b805a91,0x2246c5a91,0x703225a91,
  0x1086e5a91,0xb642980d1,0x32a9580d1,0x29db200d1,0x72a3600d1,
  0x31d8a80d1,0x6a43680d1,0x6a894c0d1,0x62a94c0d1,0xb4a81c0d1,
  0xb4889c0d1,0x2a895c0d1,0x72a80d0d1,0x72888d0d1,0x7282a50d1,
  0x688b250d1,0x60ab250d1,0x11d888ad1,0x6a4148ad1,0x2a4158ad1,
  0xa4358ad1,0x10a958ad1,0x31d0a0ad1,0x11d2a0ad1,0x70a160ad1,
  0x29d804ad1,0x21d884ad1,0x688944ad1,0x60a944ad1,0x9d80cad1,
  0x60294cad1,0x8895cad1,0x20295cad1,0x6a4205ad1,0x70a805ad1,
  0x624285ad1,0x708885ad1,0x70280dad1,0x62408dad1,0x702225ad1,
  0x7080a5ad1,0xb4b898111,0x8ea358111,0xb4a6e0111,0x6ab360111,
  0x8dd2a8111,0x68b968111,0x6a894b111,0x62a94b111,0x29d82b111,
  0x21d8ab111,0x60a96b111,0x6ab80d111,0x62b88d111,0x62b2a5111,
  0x2a86e5111,0x22a6e5111,0xb43888711,0x8ea148711,0xb4b0a0711,
  0xb432a0711,0x2ab160711,0x8ca168711,0x8c2368711,0x283968711,
  0xb4a803711,0xb48883711,0x2a8943711,0x22a943711,0xb4280b711,
  0xa894b711,0x8896b711,0x20296b711,0x8ea205711,0x2ab805711,
  0x8e8285711,0x22b885711,0xab80d711,0x8e808d711,0xab225711,
  0x22b0a5711,0x32b898151,0x8cab18151,0x32a6e0151,0x68bb20151,
  0x70b8a8151,0x2a46e8151,0x72a80b151,0x72888b151,0x6a422b151,
  0x70a82b151,0x6242ab151,0x6ab80c151,0x62b88c151,0x8ea21c151,
  0x2ab81c151,0x8e829c151,0x12a6c8951,0x683b08951,0x12b298951,
  0x283b18951,0x8bb18951,0x7032a8951,0x3026e8951,0x10a6e8951,
  0x72a203951,0x728283951,0x688b03951,0x60ab03951,0x72808b951,
  0x602b0b951,0x70222b951,0x7080ab951,0x6ab204951,0x62b284951,
  0x2a86c4951,0x22a6c4951,0x62b08c951,0xa86cc951,0xab21c951,
  0x22b09c951]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
def sc2 : List Nat := [
  0xb64283419,0x32a943419,0xb6408b419,0x12a94b419,0x2a416b419,
  0xa436b419,0x30296b419,0x10a96b419,0xb4b884419,0x8ea344419,
  0xb4388c419,0x8ea14c419,0x32b885419,0x8cab05419,0x12b88d419,
  0x8c2b0d419,0x32b0a5419,0x12b2a5419,0x283b25419,0x8bb25419,
  0x32b152819,0x12b352819,0x52a343819,0x32a543819,0x52a14b819,
  0x12a54b819,0x50a16b819,0x50236b819,0x30256b819,0x10a56b819,
  0xb53284819,0x2ab544819,0xb5308c819,0xab54c819,0x52b285819,
  0x293b05819,0x52b08d819,0x93b0d819,0x303952a19,0x10b952a19,
  0x2a4543a19,0x50a943a19,0xa454ba19,0x50294ba19,0x8ca544a19,
  0x293944a19,0x8c254ca19,0x9394ca19,0x50b885a19,0x313885a19,
  0x50388da19,0x11388da19,0x50b0a5a19,0x3130a5a19,0x5032a5a19,
  0x1132a5a19,0x52b360099,0x32b560099,0x50b968099,0x313968099,
  0xb6440b099,0x52894b099,0x42436b099,0x22456b099,0x31096b099,
  0xb5380c099,0x8e854c099,0x52b80d099,0x8d0b0d099,0x32b425099,
  0x40bb25099,0x213b25099,0x52b148899,0x12b548899,0x50b168899,
  0x313168899,0x503368899,0x113368899,0x303568899,0x10b568899,
  0x528343899,0x328543899,0x12854b899,0x31016b899,0x11036b899,
  0x10856b899,0xb53204899,0xb4b404899,0x42b344899,0x22b544899,
  0xb4340c899,0x42b14c899,0x52b205899,0x32b405899,0x40bb05899,
  0x213b05899,0x12b40d899,0x403b0d899,0x503948a99,0x113948a99,
  0x50b160a99,0x313160a99,0x503360a99,0x113360a99,0x303560a99,
  0x10b560a99,0x424343a99,0x224543a99,0x508943a99,0x310943a99,
  0x42414ba99,0x11094ba99,0x8d0344a99,0x8c8544a99,0x40b944a99,
  0x213944a99,0x8d014ca99,0x40394ca99,0x50b805a99,0x313805a99,
  0x11380da99,0x113225a99,0x303425a99,0x10b425a99,0x32a5600d9,
  0x2a45680d9,0x50a9680d9,0xb642120d9,0x3289520d9,0xb5088c0d9,
  0x42a94c0d9,0x52888d0d9,0x52a2250d9,0x290b250d9,0x40ab250d9,
  0xb640884d9,0x12a9484d9,0x32a1604d9,0x12a3604d9,0x2a41684d9,
  0xa43684d9,0x3029684d9,0x10a9684d9,0xb4a8044d9,0xb488844d9,
  0x2a89444d9,0x22a9444d9,0xb4280c4d9,0xa894c4d9,0x32a8054d9,
  0x3288854d9,0x12a80d4d9,0x12888d4d9,0x3280a54d9,0x88b254d9,
  0x202b254d9,0xa4548ad9,0x502948ad9,0x50a160ad9,0x302560ad9,
  0x10a560ad9,0x224152ad9,0x108952ad9,0x290944ad9,0x40a944ad9,
  0x9094cad9,0x40294cad9,0x2a4405ad9,0x50a805ad9,0x424285ad9,
  0xa440dad9,0x50280dad9,0x42408dad9,0x11088dad9,0x302425ad9,
  0x10a425ad9,0x5080a5ad9,0x3100a5ad9,0x1102a5ad9,0xb53888119,
  0x8ea548119,0xb532a0119,0x2ab560119,0x8ca568119,0x293968119,
  0xb4b812119,0x8e8352119,0xb5088b119,0x42a94b119,0x29096b119,
  0x40a96b119,0x8ea40d119,0x42b88d119,0x2ab425119,0x42b2a5119,
  0xb43888519,0x8ea148519,0xb4b0a0519,0xb432a0519,0x2ab160519,
  0xab360519,0x8ca168519,0x8c2368519,0x283968519,0x8b968519,
  0xb4a803519,0xb48883519,0x2a8943519,0x22a943519,0xb4280b519,
  0xa894b519,0x8896b519,0x20296b519,0x8ea205519,0x2ab805519,
  0x8e8285519,0x22b885519,0xab80d519,0x8e808d519,0xab225519,
  0x22b0a5519,0x52b2a0159,0x293b20159,0x3138a8159,0x32b812159,
  0x8c8b12159,0x52a80b159,0x2a442b159,0x4242ab159,0x5088ab159,
  0x8ea40c159,0x42b88c159,0x12b888559,0x8c2b08559,0x32b0a0559,
  0x12b2a0559,0x283b20559,0x8bb20559,0x3038a8559,0x10b8a8559,
  0x32a803559,0x328883559,0x12a80b559,0x12888b559,0xa422b559,
  0x30282b559,0x2240ab559,0x8ea204559,0x2ab804559,0x8e8284559,
  0x22b884559,0xab80c559,0x8e808c559,0x52b088959,0x93b08959,
  0x3130a8959,0x5032a8959,0x1132a8959,0x12b212959,0x203b12959,
  0x528283959,0x290b03959,0x40ab03959,0x12a40b959,0x52808b959,
  0x90b0b959,0x402b0b959,0x50222b959,0x30242b959,0x10a42b959,
  0x3100ab959,0x1102ab959,0x2ab404959,0x42b284959,0xab40c959,
  0x42b08c959]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
def sc3 : List Nat := [
  0x29db03421,0x72a343421,0x9db0b421,0x72a14b421,0x31d0ab421,
  0x11d2ab421,0x70a16b421,0x70236b421,0xb4a6c4421,0x6ab344421,
  0xb426cc421,0x6ab14c421,0xb4b09c421,0xb4329c421,0x2ab15c421,
  0xab35c421,0x32a6c5421,0x68bb05421,0x12a6cd421,0x683b0d421,
  0x32b152621,0x12b352621,0x52a343621,0x32a543621,0x52a14b621,
  0x12a54b621,0x50a16b621,0x50236b621,0x30256b621,0x10a56b621,
  0xb53284621,0x2ab544621,0xb5308c621,0xab54c621,0x52b285621,
  0x293b05621,0x52b08d621,0x93b0d621,0x70b152a21,0x703352a21,
  0x51d283a21,0x70a543a21,0x51d08ba21,0x70254ba21,0x693344a21,
  0x68b544a21,0x69314ca21,0x68354ca21,0x29315ca21,0x9335ca21,
  0x28355ca21,0x8b55ca21,0x713285a21,0x50a6c5a21,0x71308da21,
  0x5026cda21,0x52b3580a1,0x32b5580a1,0x7133680a1,0x70b5680a1,
  0x41db0b0a1,0x72854b0a1,0x51d22b0a1,0x31d42b0a1,0x71036b0a1,
  0xb506cc0a1,0x62b54c0a1,0xb5321c0a1,0xb4b41c0a1,0x42b35c0a1,
  0x5286cd0a1,0x613b0d0a1,0x52b1486a1,0x12b5486a1,0x50b1686a1,
  0x3131686a1,0x5033686a1,0x1133686a1,0x3035686a1,0x10b5686a1,
  0x5283436a1,0x3285436a1,0x52814b6a1,0x50816b6a1,0x31016b6a1,
  0x11036b6a1,0xb532046a1,0xb4b4046a1,0x42b3446a1,0x22b5446a1,
  0xb4340c6a1,0x42b14c6a1,0x52b2056a1,0x32b4056a1,0x40bb056a1,
  0x213b056a1,0x12b40d6a1,0x403b0d6a1,0x713148aa1,0x703548aa1,
  0x50b158aa1,0x313158aa1,0x503358aa1,0x113358aa1,0x303558aa1,
  0x10b558aa1,0x51d203aa1,0x31d403aa1,0x710343aa1,0x708543aa1,
  0x11d40baa1,0x71014baa1,0x613344aa1,0x60b544aa1,0x61314caa1,
  0x40b15caa1,0x21315caa1,0x40335caa1,0x713205aa1,0x70b405aa1,
  0x5086c5aa1,0x3106c5aa1,0x70340daa1,0x1106cdaa1,0x52a3580e1,
  0x51d2a80e1,0x70a5680e1,0x21db120e1,0x7283520e1,0x6a854c0e1,
  0xb4a41c0e1,0xb5029c0e1,0x22a55c0e1,0x72a40d0e1,0x690b0d0e1,
  0x9db084e1,0x72a1484e1,0x32a1584e1,0x12a3584e1,0x31d0a84e1,
  0x11d2a84e1,0x70a1684e1,0x7023684e1,0x6a83444e1,0x62a3444e1,
  0x6a814c4e1,0x62a14c4e1,0xb4221c4e1,0xb4809c4e1,0xa835c4e1,
  0x72a2054e1,0x7282854e1,0x688b054e1,0x60ab054e1,0x72808d4e1,
  0x602b0d4e1,0x51d088ae1,0x702548ae1,0x50a158ae1,0x502358ae1,
  0x10a558ae1,0x11d212ae1,0x708152ae1,0x29d404ae1,0x41d284ae1,
  0x60a544ae1,0x9d40cae1,0x41d08cae1,0x69014cae1,0x60254cae1,
  0x29015cae1,0x40a15cae1,0x9035cae1,0x40235cae1,0x8855cae1,
  0x70a405ae1,0x710285ae1,0x70240dae1,0x71008dae1,0xb53298121,
  0x2ab558121,0x693368121,0xb486d2121,0x62b352121,0x62a54b121,
  0x29d42b121,0x41d2ab121,0x68856b121,0x6ab40d121,0x42a6cd121,
  0xb426c8521,0x6ab148521,0xb4b098521,0xb43298521,0x2ab158521,
  0xab358521,0x68b168521,0x683368521,0x6a8343521,0x62a343521,
  0x6a814b521,0x62a14b521,0x9d22b521,0x21d0ab521,0x60236b521,
  0x6ab205521,0x62b285521,0x2a86c5521,0x22a6c5521,0x62b08d521,
  0xa86cd521,0xb53088721,0xab548721,0x293168721,0x93368721,
  0x283568721,0xb43212721,0x22b152721,0xb4a403721,0xb50283721,
  0x2a8543721,0xb4240b721,0xb5008b721,0x42a14b721,0xa854b721,
  0x29016b721,0x40a16b721,0x9036b721,0x40236b721,0x20256b721,
  0x2ab405721,0x42b285721,0xab40d721,0x42b08d721,0x52a6c8161,
  0x693b08161,0x52b298161,0x293b18161,0x7132a8161,0x50a6e8161,
  0x3286d2161,0x60bb12161,0x72a40b161,0x690b0b161,0x70a42b161,
  0x7102ab161,0x6ab40c161,0x42a6cc161,0x2ab41c161,0x42b29c161,
  0x12a6c8561,0x683b08561,0x32b098561,0x12b298561,0x283b18561,
  0x8bb18561,0x70b0a8561,0x7032a8561,0x3026e8561,0x10a6e8561,
  0x72a203561,0x728283561,0x688b03561,0x60ab03561,0x72808b561,
  0x602b0b561,0x70222b561,0x7080ab561,0x6ab204561,0x62b284561,
  0x2a86c4561,0x22a6c4561,0x62b08c561,0xa86cc561,0xab21c561,
  0x22b09c561]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
def sc4 : List Nat := [
  0x31d883429,0x6a4343429,0x11d88b429,0x6a414b429,0x8dd284429,
  0x68b944429,0x8dd08c429,0x68394c429,0x8ca15c429,0x8c235c429,
  0x28395c429,0x8b95c429,0x70b885429,0x2a46c5429,0x70388d429,
  0xa46cd429,0x70b0a5429,0x7032a5429,0x3026e5429,0x10a6e5429,
  0x303952629,0x10b952629,0x2a4543629,0x50a943629,0xa454b629,
  0x50294b629,0x8ca544629,0x293944629,0x8c254c629,0x9394c629,
  0x50b885629,0x313885629,0x50388d629,0x11388d629,0x50b0a5629,
  0x3130a5629,0x5032a5629,0x1132a5629,0x70b152829,0x703352829,
  0x51d283829,0x70a543829,0x51d08b829,0x70254b829,0x693344829,
  0x68b544829,0x69314c829,0x68354c829,0x29315c829,0x9335c829,
  0x28355c829,0x8b55c829,0x713285829,0x50a6c5829,0x71308d829,
  0x5026cd829,0x50b9580a9,0x3139580a9,0x7133600a9,0x70b5600a9,
  0x51d80b0a9,0x62454b0a9,0x8dd40c0a9,0x61394c0a9,0x8d035c0a9,
  0x8c855c0a9,0x40b95c0a9,0x71380d0a9,0x4246cd0a9,0x70b4250a9,
  0x5086e50a9,0x3106e50a9,0x5039486a9,0x1139486a9,0x50b1606a9,
  0x3131606a9,0x5033606a9,0x1133606a9,0x3035606a9,0x10b5606a9,
  0x4243436a9,0x2245436a9,0x5089436a9,0x3109436a9,0x42414b6a9,
  0x11094b6a9,0x8d03446a9,0x8c85446a9,0x40b9446a9,0x2139446a9,
  0x8d014c6a9,0x40394c6a9,0x50b8056a9,0x3138056a9,0x50380d6a9,
  0x5032256a9,0x3034256a9,0x10b4256a9,0x7131488a9,0x7035488a9,
  0x50b1588a9,0x3131588a9,0x5033588a9,0x1133588a9,0x3035588a9,
  0x10b5588a9,0x51d2038a9,0x31d4038a9,0x7103438a9,0x7085438a9,
  0x11d40b8a9,0x71014b8a9,0x6133448a9,0x60b5448a9,0x60354c8a9,
  0x40b15c8a9,0x40335c8a9,0x20355c8a9,0x7132058a9,0x70b4058a9,
  0x5086c58a9,0x3106c58a9,0x70340d8a9,0x1106cd8a9,0x51d8880e9,
  0x6a45480e9,0x2a45580e9,0x50a9580e9,0x51d2a00e9,0x70a5600e9,
  0x31d8120e9,0x6243520e9,0x41d88c0e9,0x69094c0e9,0x29095c0e9,
  0x40a95c0e9,0x6a440d0e9,0x71088d0e9,0x70a4250e9,0x7102a50e9,
  0x11d8884e9,0x6a41484e9,0x2a41584e9,0xa43584e9,0x3029584e9,
  0x10a9584e9,0x31d0a04e9,0x11d2a04e9,0x70a1604e9,0x7023604e9,
  0x29d8044e9,0x21d8844e9,0x6889444e9,0x60a9444e9,0x9d80c4e9,
  0x60294c4e9,0x8895c4e9,0x20295c4e9,0x6a42054e9,0x70a8054e9,
  0x6242854e9,0x7088854e9,0x70280d4e9,0x62408d4e9,0x7022254e9,
  0x7080a54e9,0x8ca558129,0x293958129,0x68b560129,0x8dd212129,
  0x60b952129,0x41d88b129,0x69094b129,0x61388d129,0x693225129,
  0x2906e5129,0x40a6e5129,0x8dd088529,0x683948529,0x8ca158529,
  0x8c2358529,0x283958529,0x8b958529,0x68b160529,0x683360529,
  0x29d803529,0x21d883529,0x688943529,0x60a943529,0x9d80b529,
  0x60294b529,0x68b805529,0x60b885529,0x68380d529,0x60388d529,
  0x60b0a5529,0x886e5529,0x2026e5529,0x8c2548729,0x93948729,
  0x293160729,0x283560729,0x8b560729,0x8c8152729,0x203952729,
  0x290943729,0x40a943729,0x9094b729,0x40294b729,0x8ca405729,
  0x293805729,0x8d0285729,0x8c240d729,0x9380d729,0x8d008d729,
  0x40388d729,0x283425729,0x8b425729,0x40b0a5729,0x2130a5729,
  0x4032a5729,0x50b898169,0x7132a0169,0x50a6e0169,0x70b812169,
  0x2246d2169,0x6a440b169,0x71088b169,0x69380c169,0x8ca41c169,
  0x8d029c169,0x21389c169,0x703888569,0xa46c8569,0x303898569,
  0x10b898569,0x70b0a0569,0x7032a0569,0x3026e0569,0x10a6e0569,
  0x6a4203569,0x70a803569,0x624283569,0x708883569,0x70280b569,
  0x62408b569,0x68b804569,0x60b884569,0x68380c569,0x60388c569,
  0x8c221c569,0x8b81c569,0x8c809c569,0x713088969,0x5026c8969,
  0x50b098969,0x503298969,0x113298969,0x703212969,0x1086d2969,
  0x70a403969,0x710283969,0x70240b969,0x71008b969,0x613284969,
  0x2906c4969,0x40a6c4969,0x68340c969,0x61308c969,0x906cc969,
  0x4026cc969,0x9321c969,0x28341c969,0x8b41c969,0x40b09c969,
  0x40329c969]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
def sc5 : List Nat := [
  0xb646c140a,0x8ddb0140a,0x11d86b40a,0x66416b40a,0xb4385c40a,
  0x8e915c40a,0x1296e540a,0x643b2540a,0x52b16160a,0x12b56160a,
  0x50396960a,0x11396960a,0xb6444360a,0x52994360a,0x46416b60a,
  0x6456b60a,0x11196b60a,0xb5384460a,0x8e954460a,0x52b84560a,
  0x8d1b0560a,0x12b46560a,0x443b2560a,0x53b2560a,0x52b15980a,
  0x12b55980a,0x71316980a,0x70356980a,0x45db0380a,0x72954380a,
  0x51d06b80a,0x11d46b80a,0x71116b80a,0xb516c480a,0x66b54480a,
  0xb5305c80a,0xb4345c80a,0x46b15c80a,0x5296c580a,0x653b0580a,
  0x503959a0a,0x113959a0a,0x713161a0a,0x703561a0a,0x51d843a0a,
  0x664543a0a,0x8dd444a0a,0x653944a0a,0x8d115ca0a,0x8c155ca0a,
  0x44395ca0a,0x713845a0a,0x4646c5a0a,0x703465a0a,0x5016e5a0a,
  0x1116e5a0a,0xb644580ca,0x5299580ca,0x45db200ca,0x7295600ca,
  0x51d8680ca,0x6645680ca,0xb644190ca,0x5289590ca,0x41db210ca,
  0x7285610ca,0x51d8290ca,0x6245690ca,0xb5181c0ca,0xb5085c0ca,
  0x46895c0ca,0x42995c0ca,0x7294250ca,0x7284650ca,0x650b250ca,
  0x611b250ca,0xb640584ca,0x1299584ca,0x5db204ca,0x7291604ca,
  0x11d8684ca,0x6641684ca,0x11d8294ca,0x6241694ca,0x6689444ca,
  0x6299444ca,0xb4181c4ca,0x6895c4ca,0x7298054ca,0x7288454ca,
  0x7280654ca,0x601b254ca,0x464158aca,0x64558aca,0x501958aca,
  0x111958aca,0x51d060aca,0x11d460aca,0x711160aca,0x701560aca,
  0x51d801aca,0x624541aca,0x424159aca,0x110959aca,0x11d421aca,
  0x710161aca,0x45d804aca,0x41d844aca,0x611944aca,0x5095caca,
  0x40195caca,0x664405aca,0x711805aca,0x624445aca,0x701425aca,
  0x710065aca,0xb5385810a,0x8e955810a,0xb516e010a,0x66b56010a,
  0x8dd46810a,0x65396810a,0xb5381910a,0x8e855910a,0xb506e110a,
  0x62b56110a,0x8dd42910a,0x61396910a,0x45d82b10a,0x41d86b10a,
  0x65096b10a,0x61196b10a,0x66b42510a,0x62b46510a,0x4686e510a,
  0x4296e510a,0xb4385850a,0x8e915850a,0xb416e050a,0x66b16050a,
  0x8dd06850a,0x64396850a,0xb4381950a,0x8e815950a,0x66894350a,
  0x62994350a,0x5d82b50a,0x60196b50a,0x66b80550a,0x62b84550a,
  0x62b06550a,0x686e550a,0xb5306070a,0xb4346070a,0x46b16070a,
  0x6b56070a,0x8d116870a,0x8c156870a,0x44396870a,0x5396870a,
  0xb5380170a,0x8e854170a,0xb4342170a,0x42b16170a,0x8d016970a,
  0x40396970a,0xb5180370a,0xb5084370a,0x46894370a,0x5096b70a,
  0x40196b70a,0x8e940570a,0x46b80570a,0x8e844570a,0x6b42570a,
  0x42b06570a,0x52b85814a,0x8d1b1814a,0x5296e014a,0x653b2014a,
  0x71386814a,0x4646e814a,0x52b81914a,0x8d0b1914a,0x5286e114a,
  0x613b2114a,0x71382914a,0x4246e914a,0x66442b14a,0x71182b14a,
  0x62446b14a,0x71086b14a,0x8e941c14a,0x46b81c14a,0x8e845c14a,
  0x42b85c14a,0x12b85854a,0x8c1b1854a,0x1296e054a,0x643b2054a,
  0x70386854a,0x646e854a,0x1286e154a,0x603b2154a,0x72980354a,
  0x72884354a,0x70182b54a,0x62406b54a,0x66b80454a,0x62b84454a,
  0x6b81c54a,0x8e805c54a,0x52b05894a,0x12b45894a,0x443b1894a,
  0x53b1894a,0x71306894a,0x70346894a,0x5016e894a,0x1116e894a,
  0x5286c194a,0x613b0194a,0x12b41994a,0x403b1994a,0x70342994a,
  0x1106e994a,0x72844394a,0x650b0394a,0x611b0394a,0x70142b94a,
  0x71006b94a,0x62b44494a,0x4686c494a,0x4296c494a,0x6b41c94a,
  0x42b05c94a]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
def sc6 : List Nat := [
  0x32b16141a,0x12b36141a,0x30396941a,0x10b96941a,0xb6404b41a,
  0x12994b41a,0x6436b41a,0x30196b41a,0xb4b84441a,0x8e934441a,
  0xb4384c41a,0x8e914c41a,0x12b84d41a,0x8c1b0d41a,0x32b06541a,
  0x4bb2541a,0x52b34181a,0x32b54181a,0x50b16981a,0x31316981a,
  0x50336981a,0x11336981a,0x30356981a,0x10b56981a,0x52934381a,
  0x52914b81a,0x12954b81a,0x31116b81a,0x50136b81a,0x11136b81a,
  0xb4b44481a,0x46b34481a,0xb5304c81a,0xb4344c81a,0x46b14c81a,
  0x6b54c81a,0x32b44581a,0x44bb0581a,0x52b04d81a,0x12b44d81a,
  0x443b0d81a,0x53b0d81a,0x50b941a1a,0x313941a1a,0x50b161a1a,
  0x313161a1a,0x503361a1a,0x113361a1a,0x303561a1a,0x10b561a1a,
  0x464343a1a,0x311943a1a,0x46414ba1a,0x6454ba1a,0x50194ba1a,
  0x11194ba1a,0x8d1344a1a,0x44b944a1a,0x8d114ca1a,0x8c154ca1a,
  0x44394ca1a,0x5394ca1a,0x50b845a1a,0x50384da1a,0x11384da1a,
  0x50b065a1a,0x303465a1a,0x10b465a1a,0x52b16025a,0x12b56025a,
  0x50396825a,0x11396825a,0xb6440325a,0x52894325a,0x42416b25a,
  0x11096b25a,0xb5380425a,0x8e854425a,0x52b80525a,0x8d0b0525a,
  0x12b42525a,0x403b2525a,0xb644480da,0x5299480da,0x5293600da,
  0x3295600da,0x4643680da,0x3119680da,0x5283610da,0x3285610da,
  0x4243690da,0x2245690da,0x5089690da,0x3109690da,0xb5180c0da,
  0xb5084c0da,0x46894c0da,0x42994c0da,0x52980d0da,0x52884d0da,
  0x3284650da,0x448b250da,0x211b250da,0xb640484da,0x1299484da,
  0x3291604da,0x1293604da,0x643684da,0x3019684da,0xb642014da,
  0x3289414da,0x1283614da,0x2241694da,0x1089694da,0xb488444da,
  0x2299444da,0xb4180c4da,0x6894c4da,0x3298054da,0x12980d4da,
  0x12884d4da,0x1292254da,0x3280654da,0x48b254da,0x201b254da,
  0x464148ada,0x64548ada,0x501948ada,0x111948ada,0x311160ada,
  0x501360ada,0x111360ada,0x301560ada,0x424341ada,0x224541ada,
  0x508941ada,0x508161ada,0x110361ada,0x108561ada,0x448944ada,
  0x211944ada,0x5094cada,0x40194cada,0x464205ada,0x224445ada,
  0x310845ada,0x6440dada,0x50180dada,0x42404dada,0x501225ada,
  0x111225ada,0x301425ada,0x508065ada,0x108465ada,0xb5384811a,
  0x8e954811a,0xb4b46011a,0x46b36011a,0x8d136811a,0x44b96811a,
  0xb5322111a,0xb4b42111a,0x42b36111a,0x22b56111a,0x8d036911a,
  0x8c856911a,0x40b96911a,0x21396911a,0xb5180b11a,0xb5084b11a,
  0x46894b11a,0x42994b11a,0x44896b11a,0x21196b11a,0x8e940d11a,
  0x46b80d11a,0x8e844d11a,0x42b84d11a,0x46b22511a,0x22b46511a,
  0xb4384851a,0x8e914851a,0xb4b06051a,0x6b36051a,0x8c136851a,
  0x4b96851a,0xb4b80151a,0x8e834151a,0xb4322151a,0x22b16151a,
  0x8c816951a,0x20396951a,0xb4884351a,0x22994351a,0xb4180b51a,
  0x6894b51a,0x4896b51a,0x20196b51a,0x8e920551a,0x22b84551a,
  0x6b80d51a,0x8e804d51a,0x6b22551a,0x22b06551a,0x52b84815a,
  0x8d1b0815a,0x32b46015a,0x44bb2015a,0x50b86815a,0x31386815a,
  0x52b22115a,0x32b42115a,0x40bb2115a,0x213b2115a,0x50b82915a,
  0x31382915a,0x52980b15a,0x52884b15a,0x46422b15a,0x31182b15a,
  0x22446b15a,0x8e940c15a,0x46b80c15a,0x8e844c15a,0x42b84c15a,
  0x12b84855a,0x8c1b0855a,0x32b06055a,0x4bb2055a,0x30386855a,
  0x10b86855a,0x32b80155a,0x8c8b0155a,0x12b22155a,0x203b2155a,
  0x10b82955a,0x32884355a,0x12980b55a,0x12884b55a,0x6422b55a,
  0x30182b55a,0x22406b55a,0x10886b55a,0x8e920455a,0x22b84455a,
  0x6b80c55a,0x8e804c55a,0x52b04895a,0x12b44895a,0x443b0895a,
  0x53b0895a,0x50b06895a,0x31306895a,0x30346895a,0x10b46895a,
  0x52b20195a,0x40bb0195a,0x213b0195a,0x50322995a,0x11322995a,
  0x10b42995a,0x32940395a,0x448b0395a,0x211b0395a,0x52804b95a,
  0x50b0b95a,0x401b0b95a,0x50122b95a,0x11122b95a,0x50806b95a,
  0x31006b95a,0x10846b95a,0x46b20495a,0x22b44495a,0x6b40c95a,
  0x42b04c95a]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
def sc7 : List Nat := [
  0x32b159422,0x12b359422,0x70b169422,0x703369422,0x5db0b422,
  0x72914b422,0x31d06b422,0x70136b422,0xb416cc422,0x66b14c422,
  0xb4b05c422,0x6b35c422,0x3296c5422,0x64bb05422,0x1296cd422,
  0x643b0d422,0x52b341622,0x32b541622,0x50b169622,0x313169622,
  0x503369622,0x113369622,0x303569622,0x10b569622,0x329543622,
  0x52914b622,0x12954b622,0x31116b622,0x11136b622,0x30156b622,
  0xb4b444622,0x46b344622,0xb5304c622,0xb4344c622,0x46b14c622,
  0x6b54c622,0x32b445622,0x44bb05622,0x52b04d622,0x12b44d622,
  0x443b0d622,0x53b0d622,0x713341a22,0x70b541a22,0x50b159a22,
  0x313159a22,0x503359a22,0x113359a22,0x303559a22,0x10b559a22,
  0x31d443a22,0x711343a22,0x51d04ba22,0x11d44ba22,0x71114ba22,
  0x70154ba22,0x64b544a22,0x65314ca22,0x64354ca22,0x44b15ca22,
  0x44335ca22,0x4b55ca22,0x70b445a22,0x3116c5a22,0x71304da22,
  0x70344da22,0x5016cda22,0x1116cda22,0x52b158262,0x12b558262,
  0x713168262,0x703568262,0x41db03262,0x728543262,0x11d42b262,
  0x71016b262,0xb506c4262,0x62b544262,0xb4341c262,0x42b15c262,
  0x5286c5262,0x613b05262,0x45db080e2,0x7295480e2,0x5293580e2,
  0x3295580e2,0x31d4680e2,0x7113680e2,0x5283590e2,0x3285590e2,
  0x51d2290e2,0x31d4290e2,0x7103690e2,0x7085690e2,0x66854c0e2,
  0x62954c0e2,0xb5121c0e2,0xb4845c0e2,0x46835c0e2,0x72940d0e2,
  0x72844d0e2,0x650b0d0e2,0x611b0d0e2,0x5db084e2,0x7291484e2,
  0x3291584e2,0x1293584e2,0x31d0684e2,0x7013684e2,0x21db014e2,
  0x7283414e2,0x3281594e2,0x11d2294e2,0x7081694e2,0x6293444e2,
  0x66814c4e2,0x62914c4e2,0xb4121c4e2,0xb4805c4e2,0x22915c4e2,
  0x6835c4e2,0x7292054e2,0x648b054e2,0x72804d4e2,0x601b0d4e2,
  0x51d048ae2,0x11d448ae2,0x711148ae2,0x701548ae2,0x311158ae2,
  0x501358ae2,0x111358ae2,0x301558ae2,0x51d201ae2,0x31d401ae2,
  0x708541ae2,0x508159ae2,0x310159ae2,0x108559ae2,0x45d204ae2,
  0x21d444ae2,0x650344ae2,0x5d40cae2,0x41d04cae2,0x60154cae2,
  0x44815cae2,0x21115cae2,0x40135cae2,0x4855cae2,0x20155cae2,
  0x711205ae2,0x708445ae2,0x70140dae2,0x71004dae2,0xb516c8122,
  0x66b548122,0xb4b458122,0x46b358122,0x653368122,0x64b568122,
  0xb53219122,0xb4b419122,0x42b359122,0x22b559122,0x613369122,
  0x60b569122,0x66854b122,0x62954b122,0x45d22b122,0x21d46b122,
  0x61136b122,0x66b40d122,0x62b44d122,0x4686cd122,0x4296cd122,
  0xb416c8522,0x66b148522,0xb4b058522,0x6b358522,0x64b168522,
  0x643368522,0xb486c1522,0x62b341522,0xb43219522,0x22b159522,
  0x60b169522,0x668343522,0x66814b522,0x62914b522,0x5d22b522,
  0x21d06b522,0x64816b522,0x60136b522,0x66b205522,0x2296c5522,
  0x62b04d522,0x686cd522,0xb53048722,0xb43448722,0x46b148722,
  0x6b548722,0x44b168722,0x443368722,0x53368722,0x4b568722,
  0xb53201722,0xb4b401722,0x22b541722,0x40b169722,0x213169722,
  0x203569722,0xb51203722,0xb48443722,0x429343722,0xb4140b722,
  0xb5004b722,0x6854b722,0x44816b722,0x21116b722,0x5036b722,
  0x4856b722,0x20156b722,0x46b205722,0x22b445722,0x6b40d722,
  0x42b04d722,0x5296c8162,0x653b08162,0x32b458162,0x44bb18162,
  0x70b468162,0x3116e8162,0x52b219162,0x32b419162,0x40bb19162,
  0x213b19162,0x713229162,0x70b429162,0x5086e9162,0x3106e9162,
  0x72940b162,0x72844b162,0x650b0b162,0x611b0b162,0x71122b162,
  0x70846b162,0x66b40c162,0x62b44c162,0x4686cc162,0x4296cc162,
  0x46b21c162,0x22b45c162,0x1296c8562,0x643b08562,0x32b058562,
  0x4bb18562,0x70b068562,0x3016e8562,0x3286c1562,0x60bb01562,
  0x12b219562,0x203b19562,0x703229562,0x1086e9562,0x729203562,
  0x648b03562,0x72804b562,0x601b0b562,0x70122b562,0x70806b562,
  0x66b204562,0x2296c4562,0x62b04c562,0x686cc562,0x6b21c562,
  0x22b05c562]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
def sc8 : List Nat := [
  0x30395942a,0x10b95942a,0x70b16142a,0x70336142a,0x31d84342a,
  0x66434342a,0x11d84b42a,0x66414b42a,0x8dd04c42a,0x64394c42a,
  0x8c135c42a,0x4b95c42a,0x70384d42a,0x646cd42a,0x70b06542a,
  0x3016e542a,0x50b94162a,0x31394162a,0x50b16162a,0x31316162a,
  0x50336162a,0x11336162a,0x30356162a,0x10b56162a,0x46434362a,
  0x31194362a,0x46414b62a,0x6454b62a,0x50194b62a,0x11194b62a,
  0x8d134462a,0x44b94462a,0x8d114c62a,0x8c154c62a,0x44394c62a,
  0x5394c62a,0x31384562a,0x50384d62a,0x11384d62a,0x31306562a,
  0x30346562a,0x10b46562a,0x71334182a,0x70b54182a,0x50b15982a,
  0x31315982a,0x50335982a,0x11335982a,0x30355982a,0x10b55982a,
  0x31d44382a,0x71134382a,0x51d04b82a,0x11d44b82a,0x71114b82a,
  0x70154b82a,0x65334482a,0x65314c82a,0x64354c82a,0x44b15c82a,
  0x44335c82a,0x5335c82a,0x70b44582a,0x3116c582a,0x71304d82a,
  0x70344d82a,0x5016cd82a,0x1116cd82a,0x50395826a,0x11395826a,
  0x71316026a,0x70356026a,0x51d80326a,0x62454326a,0x8dd40426a,
  0x61394426a,0x8d015c26a,0x40395c26a,0x71380526a,0x4246c526a,
  0x70342526a,0x1106e526a,0x51d8480ea,0x6645480ea,0x4643580ea,
  0x3119580ea,0x31d4600ea,0x7113600ea,0x4243590ea,0x2245590ea,
  0x5089590ea,0x3109590ea,0x51d2210ea,0x31d4210ea,0x7103610ea,
  0x7085610ea,0x45d80c0ea,0x41d84c0ea,0x65094c0ea,0x61194c0ea,
  0x44895c0ea,0x21195c0ea,0x66440d0ea,0x71180d0ea,0x62444d0ea,
  0x71084d0ea,0x7112250ea,0x7084650ea,0x11d8484ea,0x6641484ea,
  0x643584ea,0x3019584ea,0x31d0604ea,0x7013604ea,0x31d8014ea,
  0x6243414ea,0x2241594ea,0x1089594ea,0x11d2214ea,0x7081614ea,
  0x21d8444ea,0x6489444ea,0x5d80c4ea,0x60194c4ea,0x4895c4ea,
  0x20195c4ea,0x6642054ea,0x7088454ea,0x70180d4ea,0x62404d4ea,
  0x7012254ea,0x7080654ea,0x8dd44812a,0x65394812a,0x8d135812a,
  0x44b95812a,0x65336012a,0x64b56012a,0x8d035912a,0x8c855912a,
  0x40b95912a,0x21395912a,0x61336112a,0x60b56112a,0x45d80b12a,
  0x41d84b12a,0x65094b12a,0x61194b12a,0x65380d12a,0x61384d12a,
  0x60b46512a,0x4486e512a,0x2116e512a,0x8dd04852a,0x64394852a,
  0x8c135852a,0x4b95852a,0x64b16052a,0x64336052a,0x8dd20152a,
  0x60b94152a,0x8c815952a,0x20395952a,0x60336152a,0x21d84352a,
  0x64894352a,0x5d80b52a,0x60194b52a,0x64b80552a,0x64380d52a,
  0x60384d52a,0x64322552a,0x60b06552a,0x486e552a,0x2016e552a,
  0x8d114872a,0x8c154872a,0x44394872a,0x5394872a,0x44b16072a,
  0x44336072a,0x5336072a,0x4b56072a,0x8d034172a,0x8c854172a,
  0x21394172a,0x21316172a,0x40336172a,0x20356172a,0x44894372a,
  0x21194372a,0x5094b72a,0x40194b72a,0x8d120572a,0x8c844572a,
  0x40b84572a,0x8c140d72a,0x5380d72a,0x8d004d72a,0x44322572a,
  0x5322572a,0x4b42572a,0x21306572a,0x20346572a,0x71384816a,
  0x4646c816a,0x50b85816a,0x31385816a,0x70b46016a,0x3116e016a,
  0x50b81916a,0x31381916a,0x71322116a,0x70b42116a,0x5086e116a,
  0x3106e116a,0x66440b16a,0x71180b16a,0x62444b16a,0x71084b16a,
  0x65380c16a,0x61384c16a,0x8d121c16a,0x44b81c16a,0x8c845c16a,
  0x70384856a,0x646c856a,0x30385856a,0x10b85856a,0x70b06056a,
  0x3016e056a,0x70b80156a,0x2246c156a,0x30381956a,0x70322156a,
  0x1086e156a,0x66420356a,0x70884356a,0x70180b56a,0x62404b56a,
  0x60b84456a,0x64380c56a,0x60384c56a,0x8c121c56a,0x4b81c56a,
  0x8c805c56a,0x20385c56a,0x71304896a,0x70344896a,0x5016c896a,
  0x1116c896a,0x50b05896a,0x31305896a,0x30345896a,0x10b45896a,
  0x71320196a,0x5086c196a,0x3106c196a,0x50321996a,0x11321996a,
  0x30341996a,0x71120396a,0x70844396a,0x70140b96a,0x71004b96a,
  0x64b40496a,0x4486c496a,0x2116c496a,0x61304c96a,0x506cc96a,
  0x4016cc96a,0x44321c96a,0x5321c96a,0x40b05c96a,0x21305c96a,
  0x20345c96a]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
def sc9 : List Nat := [
  0xb6409940b,0x12a95940b,0x9db2140b,0x72a16140b,0x11d8a940b,
  0x6a416940b,0x6a994440b,0x66a94440b,0xb4285c40b,0xb4189c40b,
  0xa995c40b,0x72a84540b,0x72988540b,0x7290a540b,0x681b2540b,
  0x642b2540b,0x12a56160b,0xa456960b,0x50296960b,0xb6405260b,
  0x12995260b,0xb5188460b,0x46a94460b,0x52988560b,0x52a06560b,
  0x91b2560b,0x442b2560b,0x52a15980b,0x51d0a980b,0x70256980b,
  0x5db1280b,0x72915280b,0x6a954480b,0xb4245c80b,0xb5109c80b,
  0x6a55c80b,0x72a44580b,0x691b0580b,0x51d881a0b,0x6a4541a0b,
  0xa4559a0b,0x502959a0b,0x51d0a1a0b,0x702561a0b,0x11d852a0b,
  0x664152a0b,0x45d884a0b,0x691944a0b,0x9195ca0b,0x44295ca0b,
  0x6a4445a0b,0x711885a0b,0x702465a0b,0x7110a5a0b,0xb6445808b,
  0x52995808b,0x45db2008b,0x72956008b,0x51d86808b,0x66456808b,
  0xb6441908b,0x52895908b,0x41db2108b,0x72856108b,0x51d82908b,
  0x62456908b,0xb5181c08b,0xb5085c08b,0x46895c08b,0x42995c08b,
  0x72942508b,0x72846508b,0x650b2508b,0x611b2508b,0x52916068b,
  0x12956068b,0x46416868b,0x6456868b,0x50196868b,0x11196868b,
  0xb6440168b,0x52894168b,0x52816168b,0x12856168b,0x42416968b,
  0x11096968b,0xb5180468b,0xb5084468b,0x46894468b,0x42994468b,
  0x52980568b,0x52884568b,0x12942568b,0x50b2568b,0x401b2568b,
  0x52915888b,0x12955888b,0x51d06888b,0x11d46888b,0x71116888b,
  0x70156888b,0x41db0188b,0x72854188b,0x52815988b,0x12855988b,
  0x11d42988b,0x71016988b,0x66854488b,0x62954488b,0xb4141c88b,
  0xb5005c88b,0x42915c88b,0x72940588b,0x72844588b,0x650b0588b,
  0x611b0588b,0x464158a8b,0x64558a8b,0x501958a8b,0x111958a8b,
  0x51d060a8b,0x11d460a8b,0x711160a8b,0x701560a8b,0x51d801a8b,
  0x624541a8b,0x424159a8b,0x110959a8b,0x11d421a8b,0x710161a8b,
  0x45d804a8b,0x41d844a8b,0x650944a8b,0x611944a8b,0x5095ca8b,
  0x40195ca8b,0x664405a8b,0x711805a8b,0x624445a8b,0x710845a8b,
  0x701425a8b,0x710065a8b,0xb5189810b,0x46a95810b,0x6a956010b,
  0x66a56010b,0x45d8a810b,0x69196810b,0xb5089910b,0x42a95910b,
  0x6a856110b,0x62a56110b,0x41d8a910b,0x69096910b,0x66895210b,
  0x62995210b,0x6a942510b,0x66a42510b,0x6a846510b,0x62a46510b,
  0xb4285850b,0xb4189850b,0xa995850b,0x6a95850b,0x6a916050b,
  0x66a16050b,0x9d86850b,0x5d8a850b,0x68196850b,0x64296850b,
  0x6a894150b,0x62a94150b,0xb4281950b,0xa895950b,0x6a816150b,
  0x9d82950b,0x60296950b,0x6a980550b,0x66a80550b,0x6a884550b,
  0x62a84550b,0x66888550b,0x62988550b,0x6a806550b,0x6680a550b,
  0x6290a550b,0xb4246070b,0xb510a070b,0x46a16070b,0x9196870b,
  0x44296870b,0xb5088170b,0x42a94170b,0xb4242170b,0xb500a170b,
  0x42a16170b,0xa856170b,0x9096970b,0x40296970b,0xb4181270b,
  0x6895270b,0x46a80570b,0x46888570b,0x42988570b,0xa942570b,
  0x6a42570b,0xa846570b,0x4680a570b,0x4290a570b,0x52a85814b,
  0x52989814b,0x72a46014b,0x691b2014b,0x6a446814b,0x7118a814b,
  0x52a81914b,0x52889914b,0x72a42114b,0x690b2114b,0x6a442914b,
  0x7108a914b,0x72981214b,0x72885214b,0x46a81c14b,0x42a85c14b,
  0x46889c14b,0x42989c14b,0x12a85854b,0x12989854b,0x72a06054b,
  0x7290a054b,0x681b2054b,0x642b2054b,0x6a406854b,0x70286854b,
  0x6640a854b,0x7018a854b,0x72a80154b,0x72888154b,0x12889954b,
  0x7280a154b,0x602b2154b,0x70282954b,0x6240a954b,0x6a980454b,
  0x66a80454b,0x6a884454b,0x62a84454b,0x66888454b,0x62988454b,
  0xa981c54b,0xa885c54b,0x6889c54b,0x12a45894b,0x91b1894b,
  0x442b1894b,0x70246894b,0x7110a894b,0x72a40194b,0x690b0194b,
  0x12a41994b,0x52809994b,0x90b1994b,0x402b1994b,0x70242994b,
  0x7100a994b,0x72805294b,0x601b1294b,0x6a940494b,0x6a844494b,
  0x62a44494b,0xa941c94b,0x42a05c94b,0xa845c94b,0x46809c94b,
  0x42909c94b]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
def sc10 : List Nat := [
  0xb64281613,0x32a941613,0x32a161613,0x12a361613,0x2a4169613,
  0xa4369613,0x302969613,0x10a969613,0xb4a844613,0x2a9944613,
  0xb4284c613,0xb4188c613,0xa994c613,0x6a94c613,0x32a845613,
  0x329885613,0x12a84d613,0x12988d613,0x1292a5613,0x281b25613,
  0x4ab25613,0x29db01813,0x72a341813,0x32a159813,0x12a359813,
  0x31d0a9813,0x11d2a9813,0x70a169813,0x702369813,0x6a9344813,
  0x66a344813,0x6a914c813,0x66a14c813,0xb4a05c813,0xb4129c813,
  0x2a915c813,0x729285813,0x64ab05813,0x72a04d813,0x72908d813,
  0x681b0d813,0x642b0d813,0x31d881a13,0x6a4341a13,0x2a4159a13,
  0xa4359a13,0x302959a13,0x10a959a13,0x31d0a1a13,0x11d2a1a13,
  0x70a161a13,0x702361a13,0x29d844a13,0x64a944a13,0x9d84ca13,
  0x5d88ca13,0x68194ca13,0x64294ca13,0x28195ca13,0x4a95ca13,
  0x70a845a13,0x664285a13,0x6a404da13,0x70284da13,0x66408da13,
  0x70188da13,0x70a065a13,0x7012a5a13,0xb64098253,0x12a958253,
  0x9db20253,0x72a160253,0x11d8a8253,0x6a4168253,0x6a8944253,
  0x62a944253,0xb4281c253,0xa895c253,0x72a805253,0x728885253,
  0x7280a5253,0x602b25253,0x31d868093,0x664368093,0xb64219093,
  0x328959093,0x21db21093,0x728361093,0x31d829093,0x624369093,
  0x66894c093,0x62994c093,0xb4885c093,0x22995c093,0x72980d093,
  0x72884d093,0x729225093,0x648b25093,0xb64048693,0x129948693,
  0x329160693,0x64368693,0x301968693,0xb64201693,0x328941693,
  0x328161693,0x128361693,0x224169693,0x108969693,0xb48844693,
  0x229944693,0xb4180c693,0x6894c693,0x329805693,0x328845693,
  0x12884d693,0x129225693,0x328065693,0x48b25693,0x201b25693,
  0x5db08893,0x729148893,0x129358893,0x31d068893,0x701368893,
  0x21db01893,0x728341893,0x328159893,0x128359893,0x11d229893,
  0x708169893,0x668344893,0x629344893,0x66814c893,0xb4121c893,
  0xb4805c893,0x22915c893,0x6835c893,0x729205893,0x648b05893,
  0x72804d893,0x601b0d893,0x11d848a93,0x664148a93,0x64358a93,
  0x301958a93,0x31d060a93,0x701360a93,0x31d801a93,0x624341a93,
  0x224159a93,0x108959a93,0x11d221a93,0x708161a93,0x21d844a93,
  0x648944a93,0x5d80ca93,0x60194ca93,0x4895ca93,0x20195ca93,
  0x664205a93,0x708845a93,0x70180da93,0x62404da93,0x701225a93,
  0x708065a93,0x6a9948113,0x66a948113,0xb4a858113,0x2a9958113,
  0x66a360113,0x29d868113,0x64a968113,0xb4a819113,0xb48899113,
  0x2a8959113,0x22a959113,0x6a8361113,0x62a361113,0x29d829113,
  0x21d8a9113,0x688969113,0x60a969113,0x6a980d113,0x66a80d113,
  0x6a884d113,0x62a84d113,0x66888d113,0x62988d113,0x66a225113,
  0x6682a5113,0x6292a5113,0xb42848713,0xb41888713,0x6a948713,
  0xb4a060713,0xb412a0713,0xa9360713,0x281968713,0x4a968713,
  0xb4a801713,0xb48881713,0x2a8941713,0x22a941713,0xb42221713,
  0xb480a1713,0x22a161713,0x88969713,0x202969713,0x2a9805713,
  0x2a8845713,0x22a845713,0x229885713,0x6a80d713,0xa884d713,
  0x6888d713,0x6a225713,0x2a8065713,0x22a065713,0x2290a5713,
  0x682a5713,0x72a848153,0x729888153,0x32a858153,0x7292a0153,
  0x64ab20153,0x70a868153,0x6642a8153,0x32a819153,0x328899153,
  0x72a221153,0x7282a1153,0x688b21153,0x60ab21153,0x6a4229153,
  0x70a829153,0x6242a9153,0x7088a9153,0x6a980c153,0x66a80c153,
  0x6a884c153,0x62a84c153,0x66888c153,0x62988c153,0x2a981c153,
  0x2a885c153,0x22a85c153,0x72a048953,0x681b08953,0x642b08953,
  0x329098953,0x281b18953,0x4ab18953,0x70a068953,0x7012a8953,
  0x72a201953,0x728281953,0x688b01953,0x60ab01953,0x12a219953,
  0x88b19953,0x202b19953,0x702229953,0x7080a9953,0x6a9204953,
  0x66a204953,0x668284953,0x629284953,0x6a804c953,0x62a04c953,
  0x66808c953,0xa921c953,0x6a21c953,0x2a805c953,0x22a05c953,
  0x6829c953]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
def sc11 : List Nat := [
  0x31d88142b,0x6a434142b,0x2a415942b,0xa435942b,0x30295942b,
  0x31d0a142b,0x11d2a142b,0x70236142b,0x29d84442b,0x64a94442b,
  0x9d84c42b,0x5d88c42b,0x68194c42b,0x64294c42b,0x28195c42b,
  0x4a95c42b,0x70a84542b,0x66428542b,0x6a404d42b,0x70284d42b,
  0x66408d42b,0x70188d42b,0x70a06542b,0x7012a542b,0x2a454162b,
  0x50a94162b,0x50236162b,0x30256162b,0x10a56162b,0x6435262b,
  0x30195262b,0x29194462b,0x44a94462b,0x9194c62b,0x44294c62b,
  0x2a444562b,0x50a84562b,0x46428562b,0x31188562b,0xa444d62b,
  0x50284d62b,0x46408d62b,0x30246562b,0x10a46562b,0x3110a562b,
  0x5012a562b,0x1112a562b,0x51d28182b,0x70a54182b,0x50a15982b,
  0x50235982b,0x30255982b,0x31d05282b,0x70135282b,0x29d44482b,
  0x45d28482b,0x69134482b,0x64a54482b,0x9d44c82b,0x45d08c82b,
  0x64254c82b,0x29115c82b,0x44a15c82b,0x9135c82b,0x44235c82b,
  0x28155c82b,0x70a44582b,0x71128582b,0x70244d82b,0x71108d82b,
  0xa455826b,0x50295826b,0x51d0a026b,0x70256026b,0x11d81226b,
  0x62415226b,0x41d88426b,0x69094426b,0x9095c26b,0x40295c26b,
  0x6a440526b,0x71088526b,0x70242526b,0x7100a526b,0x51d8480ab,
  0x6645480ab,0x4643580ab,0x3119580ab,0x31d4600ab,0x7113600ab,
  0x4243590ab,0x2245590ab,0x5089590ab,0x3109590ab,0x51d2210ab,
  0x31d4210ab,0x7103610ab,0x7085610ab,0x45d80c0ab,0x41d84c0ab,
  0x65094c0ab,0x44895c0ab,0x21195c0ab,0x66440d0ab,0x62444d0ab,
  0x71084d0ab,0x7112250ab,0x7084650ab,0x4641486ab,0x645486ab,
  0x5019486ab,0x3111606ab,0x5013606ab,0x3015606ab,0x4243416ab,
  0x2245416ab,0x5089416ab,0x3109416ab,0x5081616ab,0x3101616ab,
  0x1103616ab,0x1085616ab,0x4489446ab,0x2119446ab,0x5094c6ab,
  0x40194c6ab,0x4642056ab,0x2244456ab,0x5088456ab,0x6440d6ab,
  0x11180d6ab,0x42404d6ab,0x5012256ab,0x3014256ab,0x5080656ab,
  0x3100656ab,0x1084656ab,0x51d0488ab,0x11d4488ab,0x7015488ab,
  0x5013588ab,0x1113588ab,0x3015588ab,0x51d2018ab,0x31d4018ab,
  0x7103418ab,0x7085418ab,0x5081598ab,0x3101598ab,0x1103598ab,
  0x1085598ab,0x45d2048ab,0x21d4448ab,0x6485448ab,0x5d40c8ab,
  0x41d04c8ab,0x61114c8ab,0x44815c8ab,0x5035c8ab,0x40135c8ab,
  0x4855c8ab,0x20155c8ab,0x7112058ab,0x7084458ab,0x70140d8ab,
  0x71004d8ab,0x45d88812b,0x69194812b,0x29195812b,0x44a95812b,
  0x29d46012b,0x45d2a012b,0x69136012b,0x64a56012b,0x29095912b,
  0x40a95912b,0x29d42112b,0x41d2a112b,0x69036112b,0x21d85212b,
  0x64895212b,0x69084d12b,0x65088d12b,0x61188d12b,0x64a42512b,
  0x68846512b,0x60a46512b,0x6502a512b,0x6112a512b,0x9d84852b,
  0x5d88852b,0x68194852b,0x64294852b,0x28195852b,0x4a95852b,
  0x29d06052b,0x5d2a052b,0x68136052b,0x29d80152b,0x21d88152b,
  0x68894152b,0x8895952b,0x20295952b,0x9d22152b,0x21d0a152b,
  0x60a16152b,0x64a80552b,0x68884552b,0x64888552b,0x68180d52b,
  0x64280d52b,0x60284d52b,0x60188d52b,0x68122552b,0x64222552b,
  0x68806552b,0x6480a552b,0x6012a552b,0x9194872b,0x44294872b,
  0x29116072b,0x44a16072b,0x44236072b,0x28156072b,0x4a56072b,
  0x29094172b,0x40a94172b,0x29016172b,0x9036172b,0x40236172b,
  0x8856172b,0x20256172b,0x4895272b,0x20195272b,0x29180572b,
  0x44a80572b,0x29084572b,0x44888572b,0x21188572b,0x44280d72b,
  0x9084d72b,0x40284d72b,0x5088d72b,0x40188d72b,0x9122572b,
  0x44222572b,0x28142572b,0x4a42572b,0x29006572b,0x40a06572b,
  0x8846572b,0x20246572b,0x4480a572b,0x2110a572b,0x502a572b,
  0x4012a572b,0x6a444816b,0x71188816b,0x2a445816b,0x50a85816b,
  0x46429816b,0x31189816b,0x70a46016b,0x7112a016b,0x2a441916b,
  0x42429916b,0x31089916b,0x70a42116b,0x7102a116b,0x66421216b,
  0x70885216b,0x69180c16b,0x69084c16b,0x65088c16b,0x29181c16b,
  0x44a81c16b,0x29085c16b,0x40a85c16b,0x44889c16b,0x6a404856b,
  0x70284856b,0x66408856b,0x70188856b,0x2a405856b,0x6429856b,
  0x30189856b,0x70a06056b,0x7012a056b,0x6a420156b,0x62428156b,
  0x70888156b,0xa421956b,0x10a81956b,0x22409956b,0x70222156b,
  0x7080a156b,0x68884456b,0x60a84456b,0x64888456b,0x68180c56b,
  0x64280c56b,0x60284c56b,0x60188c56b,0x28181c56b,0x8885c56b,
  0x20285c56b,0x4889c56b,0x20189c56b,0x70244896b,0x71108896b,
  0x50a05896b,0x30245896b,0x10a45896b,0x50129896b,0x11129896b,
  0x70a40196b,0x71028196b,0x50221996b,0x30241996b,0x50809996b,
  0x31009996b,0x11029996b,0x70121296b,0x70805296b,0x69120496b,
  0x68844496b,0x60a44496b,0x65028496b,0x61128496b,0x68140c96b,
  0x64240c96b,0x69004c96b,0x60244c96b,0x65008c96b,0x9121c96b,
  0x44221c96b,0x28141c96b,0x4a41c96b,0x29005c96b,0x40a05c96b,
  0x8845c96b,0x20245c96b,0x44809c96b,0x21109c96b,0x5029c96b,
  0x40129c96b]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
def sc12 : List Nat := [
  0xb4389940c,0x8ea15940c,0xb426e140c,0x6ab16140c,0x8dd0a940c,
  0x68396940c,0x6a994340c,0x66a94340c,0x9d86b40c,0x5d8ab40c,
  0x64296b40c,0x6ab84540c,0x66b88540c,0x66b0a540c,0xa96e540c,
  0x6a6e540c,0xb5388160c,0x8ea54160c,0xb530a160c,0xab56160c,
  0x8c256960c,0x9396960c,0xb4385260c,0x8e915260c,0xb5188360c,
  0x46a94360c,0x9196b60c,0x44296b60c,0x8ea44560c,0x46b88560c,
  0xab46560c,0x46b0a560c,0xb5309980c,0xab55980c,0x69316980c,
  0xb416d280c,0x66b15280c,0x66a54380c,0x9d46b80c,0x45d0ab80c,
  0x68156b80c,0x6ab44580c,0x46a6c580c,0x8c2559a0c,0x93959a0c,
  0x683561a0c,0x8dd052a0c,0x643952a0c,0x45d883a0c,0x691943a0c,
  0x653885a0c,0x693065a0c,0x916e5a0c,0x4426e5a0c,0xb5385808c,
  0x8e955808c,0xb516e008c,0x66b56008c,0x8dd46808c,0x65396808c,
  0xb5381908c,0x8e855908c,0xb506e108c,0x62b56108c,0x8dd42908c,
  0x61396908c,0x45d82b08c,0x41d86b08c,0x65096b08c,0x61196b08c,
  0x66b42508c,0x62b46508c,0x4686e508c,0x4296e508c,0xb5306068c,
  0xb4346068c,0x46b16068c,0x6b56068c,0x8d116868c,0x8c156868c,
  0x44396868c,0x5396868c,0xb5380168c,0x8e854168c,0xb4342168c,
  0x42b16168c,0x8d016968c,0x40396968c,0xb5180368c,0xb5084368c,
  0x46894368c,0x42994368c,0x5096b68c,0x40196b68c,0x8e940568c,
  0x46b80568c,0x8e844568c,0x42b84568c,0x6b42568c,0x42b06568c,
  0xb5305888c,0xb4345888c,0x46b15888c,0x6b55888c,0x65316888c,
  0x64356888c,0xb506c188c,0x62b54188c,0xb4341988c,0x42b15988c,
  0x61316988c,0x60356988c,0x66854388c,0x62954388c,0x5d42b88c,
  0x41d06b88c,0x65016b88c,0x66b40588c,0x62b44588c,0x4686c588c,
  0x4296c588c,0x8d1158a8c,0x8c1558a8c,0x443958a8c,0x53958a8c,
  0x653160a8c,0x643560a8c,0x8dd401a8c,0x613941a8c,0x8d0159a8c,
  0x403959a8c,0x613161a8c,0x603561a8c,0x45d803a8c,0x41d843a8c,
  0x650943a8c,0x611943a8c,0x653805a8c,0x613845a8c,0x643425a8c,
  0x506e5a8c,0x4016e5a8c,0xb518980cc,0x46a9580cc,0x6a95600cc,
  0x66a5600cc,0x45d8a80cc,0x6919680cc,0xb508990cc,0x42a9590cc,
  0x6a85610cc,0x62a5610cc,0x41d8a90cc,0x6909690cc,0x6689520cc,
  0x6299520cc,0x6a94250cc,0x66a4250cc,0x6a84650cc,0x62a4650cc,
  0xb428584cc,0xb418984cc,0xa99584cc,0x6a9584cc,0x6a91604cc,
  0x66a1604cc,0x9d8684cc,0x5d8a84cc,0x6819684cc,0x6429684cc,
  0x6a89414cc,0x62a9414cc,0xb428194cc,0xa89594cc,0x62a1614cc,
  0x9d8294cc,0x6029694cc,0x6a98054cc,0x66a8054cc,0x6a88454cc,
  0x62a8454cc,0x6688854cc,0x6298854cc,0x62a0654cc,0x6680a54cc,
  0x6290a54cc,0x91958acc,0x442958acc,0x9d460acc,0x45d0a0acc,
  0x691160acc,0x41d881acc,0x690941acc,0x90959acc,0x402959acc,
  0x9d421acc,0x41d0a1acc,0x690161acc,0x602561acc,0x5d812acc,
  0x601952acc,0x691805acc,0x650885acc,0x611885acc,0x681425acc,
  0x642425acc,0x602465acc,0x6500a5acc,0x6110a5acc,0x8ea45814c,
  0x46b89814c,0x6ab46014c,0x46a6e014c,0x69386814c,0x6538a814c,
  0x8ea41914c,0x42b89914c,0x6ab42114c,0x42a6e114c,0x69382914c,
  0x6138a914c,0x66b81214c,0x62b85214c,0x69182b14c,0x69086b14c,
  0x6508ab14c,0x6118ab14c,0x8ea05854c,0xab85854c,0x8e909854c,
  0x6b89854c,0x6ab06054c,0x66b0a054c,0xa96e054c,0x6a6e054c,
  0x68386854c,0x6438a854c,0x6ab80154c,0x62b88154c,0xab81954c,
  0x8e809954c,0x62b0a154c,0xa86e154c,0x6038a954c,0x6a980354c,
  0x66a80354c,0x6a884354c,0x62a84354c,0x66888354c,0x62988354c,
  0x64282b54c,0x60286b54c,0x6018ab54c,0xab45894c,0x46b09894c,
  0x68346894c,0x916e894c,0x4426e894c,0x6ab40194c,0x42a6c194c,
  0xab41994c,0x42b09994c,0x68342994c,0x6130a994c,0x906e994c,
  0x4026e994c,0x62b05294c,0x686d294c,0x66a40394c,0x6a844394c,
  0x62a44394c,0x64242b94c,0x69006b94c,0x60246b94c,0x6500ab94c,
  0x6110ab94c]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
def sc13 : List Nat := [
  0xb4b881614,0x8ea341614,0xb4b0a1614,0xb432a1614,0x2ab161614,
  0xab361614,0x8ca169614,0x8c2369614,0x283969614,0x8b969614,
  0xb4a843614,0x2a9943614,0xb4284b614,0xb4188b614,0xa994b614,
  0x6a94b614,0x28196b614,0x4a96b614,0x2ab845614,0x8e9285614,
  0x8ea04d614,0xab84d614,0x8e908d614,0x6b88d614,0x2ab065614,
  0x6b2a5614,0xb4a6c1814,0x6ab341814,0xb4b099814,0xb43299814,
  0x2ab159814,0xab359814,0x68b169814,0x683369814,0x6a9343814,
  0x66a343814,0x6a914b814,0x66a14b814,0x29d06b814,0x5d2ab814,
  0x64a16b814,0x66b285814,0x2a96c5814,0x6ab04d814,0x66b08d814,
  0xa96cd814,0x6a6cd814,0x8dd281a14,0x68b941a14,0x8ca159a14,
  0x8c2359a14,0x283959a14,0x8b959a14,0x68b161a14,0x683361a14,
  0x29d843a14,0x64a943a14,0x9d84ba14,0x5d88ba14,0x68194ba14,
  0x64294ba14,0x68b845a14,0x64b885a14,0x68384da14,0x64388da14,
  0x6432a5a14,0x2816e5a14,0x4a6e5a14,0xb43898254,0x8ea158254,
  0xb426e0254,0x6ab160254,0x8dd0a8254,0x683968254,0x6a8943254,
  0x62a943254,0x9d82b254,0x60296b254,0x6ab805254,0x62b885254,
  0x62b0a5254,0xa86e5254,0xb4b858094,0x8e9358094,0xb4b819094,
  0x8e8359094,0xb486e1094,0x62b361094,0x8dd229094,0x60b969094,
  0x66894b094,0x62994b094,0x21d86b094,0x64896b094,0x66b80d094,
  0x62b84d094,0x66b225094,0x2296e5094,0xb43848694,0x8e9148694,
  0xb4b060694,0x6b360694,0x8c1368694,0x4b968694,0xb4b801694,
  0x8e8341694,0xb43221694,0x22b161694,0x8c8169694,0x203969694,
  0xb48843694,0x229943694,0xb4180b694,0x6894b694,0x4896b694,
  0x20196b694,0x8e9205694,0x22b845694,0x6b80d694,0x8e804d694,
  0x6b225694,0x22b065694,0xb416c8894,0x66b148894,0xb4b058894,
  0x6b358894,0x643368894,0xb486c1894,0x62b341894,0xb43219894,
  0x22b159894,0x60b169894,0x603369894,0x668343894,0x629343894,
  0x62914b894,0x5d22b894,0x21d06b894,0x64816b894,0x60136b894,
  0x66b205894,0x2296c5894,0x62b04d894,0x686cd894,0x8dd048a94,
  0x643948a94,0x8c1358a94,0x4b958a94,0x64b160a94,0x8dd201a94,
  0x60b941a94,0x8c8159a94,0x203959a94,0x60b161a94,0x603361a94,
  0x21d843a94,0x648943a94,0x5d80ba94,0x60194ba94,0x64b805a94,
  0x60b845a94,0x60384da94,0x643225a94,0x60b065a94,0x486e5a94,
  0x2016e5a94,0x6a99480d4,0x66a9480d4,0xb4a8580d4,0x2a99580d4,
  0x6a93600d4,0x29d8680d4,0x64a9680d4,0xb4a8190d4,0xb488990d4,
  0x2a89590d4,0x22a9590d4,0x6a83610d4,0x62a3610d4,0x29d8290d4,
  0x21d8a90d4,0x6889690d4,0x60a9690d4,0x6a980d0d4,0x66a80d0d4,
  0x6a884d0d4,0x62a84d0d4,0x66888d0d4,0x62988d0d4,0x6a92250d4,
  0x6682a50d4,0x6292a50d4,0x9d848ad4,0x5d888ad4,0x681948ad4,
  0x281958ad4,0x4a958ad4,0x29d060ad4,0x5d2a0ad4,0x642360ad4,
  0x29d801ad4,0x21d881ad4,0x688941ad4,0x60a941ad4,0x88959ad4,
  0x202959ad4,0x9d221ad4,0x21d0a1ad4,0x688161ad4,0x64a805ad4,
  0x688845ad4,0x60a845ad4,0x648885ad4,0x68180dad4,0x60284dad4,
  0x60188dad4,0x681225ad4,0x688065ad4,0x60a065ad4,0x6480a5ad4,
  0x6012a5ad4,0x6ab848154,0x66b888154,0x2ab858154,0x8e9298154,
  0x66b2a0154,0x2a96e0154,0x68b868154,0x8ea219154,0x2ab819154,
  0x8e8299154,0x22b899154,0x6ab221154,0x62b2a1154,0x2a86e1154,
  0x22a6e1154,0x68b829154,0x60b8a9154,0x6a980b154,0x66a80b154,
  0x6a884b154,0x62a84b154,0x66888b154,0x62988b154,0x64a82b154,
  0x68886b154,0x60a86b154,0x6ab048954,0xa96c8954,0x6a6c8954,
  0x2ab058954,0x6b298954,0x64b0a8954,0x2816e8954,0x4a6e8954,
  0x6ab201954,0x62b281954,0x2a86c1954,0x22a6c1954,0xab219954,
  0x22b099954,0x683229954,0x886e9954,0x2026e9954,0x6a9203954,
  0x66a203954,0x668283954,0x629283954,0x6a804b954,0x62a04b954,
  0x62908b954,0x68122b954,0x64222b954,0x68806b954,0x60a06b954,
  0x6012ab954]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
def sc14 : List Nat := [
  0xb4b88141c,0x8ea34141c,0xb4b0a141c,0xb432a141c,0xab36141c,
  0x8ca16941c,0x8c236941c,0x8b96941c,0xb4a84341c,0x2a994341c,
  0xb4284b41c,0xb4188b41c,0xa994b41c,0x6a94b41c,0x28196b41c,
  0x4a96b41c,0x2ab84541c,0x8e928541c,0x8ea04d41c,0xab84d41c,
  0x8e908d41c,0x6b88d41c,0x2ab06541c,0x6b2a541c,0xb5328181c,
  0x2ab54181c,0x29316981c,0x9336981c,0x8b56981c,0xb4b05281c,
  0x6b35281c,0xb4a44381c,0xb5128381c,0x46a34381c,0x2a954381c,
  0xb4244b81c,0xb5108b81c,0xa954b81c,0x29116b81c,0x44a16b81c,
  0x9136b81c,0x44236b81c,0x4a56b81c,0x2ab44581c,0x46b28581c,
  0xab44d81c,0x46b08d81c,0x8ca541a1c,0x293941a1c,0x93361a1c,
  0x283561a1c,0x8b561a1c,0x8c1352a1c,0x4b952a1c,0x291943a1c,
  0x44a943a1c,0x9194ba1c,0x44294ba1c,0x8ca445a1c,0x293845a1c,
  0x8d1285a1c,0x44b885a1c,0x8c244da1c,0x9384da1c,0x8d108da1c,
  0x283465a1c,0x8b465a1c,0x44b0a5a1c,0x4432a5a1c,0x532a5a1c,
  0xb530a025c,0xab56025c,0x8c256825c,0x9396825c,0xb4381225c,
  0x8e815225c,0xb5088325c,0x42a94325c,0x9096b25c,0x40296b25c,
  0x8ea40525c,0x42b88525c,0xab42525c,0x42b0a525c,0xb5384809c,
  0x8e954809c,0xb4b46009c,0x46b36009c,0x8d136809c,0x44b96809c,
  0xb5322109c,0xb4b42109c,0x42b36109c,0x22b56109c,0x8d036909c,
  0x8c856909c,0x40b96909c,0x21396909c,0xb5180b09c,0xb5084b09c,
  0x42994b09c,0x44896b09c,0x21196b09c,0x8e940d09c,0x8e844d09c,
  0x42b84d09c,0x46b22509c,0x22b46509c,0xb5304889c,0xb4344889c,
  0x6b54889c,0x44336889c,0x5336889c,0x4b56889c,0xb5320189c,
  0xb4b40189c,0x42b34189c,0x22b54189c,0x40b16989c,0x21316989c,
  0x40336989c,0x20356989c,0xb5120389c,0xb4844389c,0x22954389c,
  0xb4140b89c,0xb5004b89c,0x46814b89c,0x21116b89c,0x5036b89c,
  0x40136b89c,0x4856b89c,0x20156b89c,0x46b20589c,0x22b44589c,
  0x6b40d89c,0x42b04d89c,0x8d1148a9c,0x8c1548a9c,0x53948a9c,
  0x44b160a9c,0x53360a9c,0x4b560a9c,0x8d0341a9c,0x8c8541a9c,
  0x40b941a9c,0x213941a9c,0x40b161a9c,0x213161a9c,0x403361a9c,
  0x203561a9c,0x448943a9c,0x211943a9c,0x5094ba9c,0x40194ba9c,
  0x8d1205a9c,0x8c8445a9c,0x213845a9c,0x8c140da9c,0x44380da9c,
  0x8d004da9c,0x53225a9c,0x4b425a9c,0x40b065a9c,0x213065a9c,
  0x203465a9c,0xb518880dc,0x46a9480dc,0xb4a4600dc,0xb512a00dc,
  0x46a3600dc,0x2a95600dc,0x2919680dc,0x44a9680dc,0xb4a4210dc,
  0xb502a10dc,0x42a3610dc,0x2909690dc,0x40a9690dc,0xb488520dc,
  0x2299520dc,0x42a84d0dc,0x46888d0dc,0x42988d0dc,0x2a94250dc,
  0x2a84650dc,0x22a4650dc,0x4682a50dc,0x4292a50dc,0xb428484dc,
  0xb418884dc,0xa99484dc,0x6a9484dc,0xb4a0604dc,0xb412a04dc,
  0x6a3604dc,0x2819684dc,0x4a9684dc,0xb4a8014dc,0xb488814dc,
  0x22a9414dc,0xb422214dc,0xb480a14dc,0x2a81614dc,0x889694dc,
  0x2029694dc,0x2a98054dc,0x22a8454dc,0x2298854dc,0xa980d4dc,
  0x6a80d4dc,0xa884d4dc,0x6888d4dc,0xa92254dc,0x6a2254dc,
  0x22a0654dc,0x2290a54dc,0x682a54dc,0x91948adc,0x442948adc,
  0x291160adc,0x44a160adc,0x91360adc,0x281560adc,0x4a560adc,
  0x290941adc,0x40a941adc,0x40a161adc,0x90361adc,0x402361adc,
  0x88561adc,0x202561adc,0x48952adc,0x201952adc,0x291805adc,
  0x44a805adc,0x40a845adc,0x448885adc,0x211885adc,0x9180dadc,
  0x9084dadc,0x40284dadc,0x5088dadc,0x40188dadc,0x91225adc,
  0x442225adc,0x281425adc,0x4a425adc,0x290065adc,0x40a065adc,
  0x88465adc,0x202465adc,0x4480a5adc,0x2110a5adc,0x502a5adc,
  0x4012a5adc,0x8ea44815c,0x46b88815c,0x2ab46015c,0x46b2a015c,
  0x8ca46815c,0x29386815c,0x8d12a815c,0x44b8a815c,0x2ab42115c,
  0x42b2a115c,0x8ca42915c,0x8d02a915c,0x40b8a915c,0x8e921215c,
  0x22b85215c,0x46a80b15c,0x42a84b15c,0x42988b15c,0x29182b15c,
  0x44a82b15c,0x29086b15c,0x40a86b15c,0x2118ab15c,0x8ea04855c,
  0xab84855c,0x8e908855c,0x6b88855c,0x2ab06055c,0x6b2a055c,
  0x8ca06855c,0x8c12a855c,0x4b8a855c,0x8ea20155c,0x8e828155c,
  0x22b88155c,0xab22155c,0x22b0a155c,0x8c222955c,0x28382955c,
  0x8c80a955c,0x2a884355c,0x22a84355c,0x22988355c,0xa980b55c,
  0x6a80b55c,0xa884b55c,0x6888b55c,0x4a82b55c,0x8886b55c,
  0x20286b55c,0x488ab55c,0x2018ab55c,0xab44895c,0x46b08895c,
  0x29306895c,0x28346895c,0x8b46895c,0x4432a895c,0x532a895c,
  0x2ab40195c,0x42b28195c,0x9322995c,0x8b42995c,0x40b0a995c,
  0x2130a995c,0x4032a995c,0x6b21295c,0x22b05295c,0x46a20395c,
  0x2a844395c,0x22a44395c,0x46828395c,0x42928395c,0xa940b95c,
  0x6a40b95c,0x42a04b95c,0xa844b95c,0x42908b95c,0x9122b95c,
  0x44222b95c,0x28142b95c,0x4a42b95c,0x29006b95c,0x40a06b95c,
  0x8846b95c,0x20246b95c,0x4480ab95c,0x2110ab95c,0x502ab95c,
  0x4012ab95c]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
def sc15 : List Nat := [
  0x12b89940d,0x8c2b1940d,0x12a6e140d,0x683b2140d,0x7038a940d,
  0xa46e940d,0x72a84340d,0x72988340d,0x6a406b40d,0x70286b40d,
  0x6640ab40d,0x6ab84440d,0x66b88440d,0x8ea05c40d,0xab85c40d,
  0x8e909c40d,0x52b0a160d,0x93b2160d,0x1138a960d,0x12b85260d,
  0x8c1b1260d,0x52a84360d,0xa446b60d,0x4640ab60d,0x5018ab60d,
  0x8ea44460d,0x46b88460d,0x52a6c180d,0x693b0180d,0x52b09980d,
  0x93b1980d,0x7130a980d,0x5026e980d,0x1296d280d,0x643b1280d,
  0x72a44380d,0x691b0380d,0x70246b80d,0x7110ab80d,0x6ab44480d,
  0x46a6c480d,0xab45c80d,0x46b09c80d,0x503899a0d,0x7130a1a0d,
  0x5026e1a0d,0x703852a0d,0x646d2a0d,0x6a4443a0d,0x711883a0d,
  0x693844a0d,0x8c245ca0d,0x8d109ca0d,0x5389ca0d,0x52b85808d,
  0x8d1b1808d,0x5296e008d,0x653b2008d,0x71386808d,0x4646e808d,
  0x52b81908d,0x8d0b1908d,0x5286e108d,0x613b2108d,0x71382908d,
  0x4246e908d,0x66442b08d,0x71182b08d,0x62446b08d,0x71086b08d,
  0x8e941c08d,0x46b81c08d,0x8e845c08d,0x42b85c08d,0x52b06068d,
  0x12b46068d,0x443b2068d,0x53b2068d,0x50386868d,0x11386868d,
  0x52b80168d,0x8d0b0168d,0x12b42168d,0x403b2168d,0x50382968d,
  0x11382968d,0x52980368d,0x52884368d,0x6442b68d,0x42406b68d,
  0x11086b68d,0x8e940468d,0x46b80468d,0x8e844468d,0x42b84468d,
  0x52b05888d,0x12b45888d,0x443b1888d,0x53b1888d,0x71306888d,
  0x70346888d,0x5016e888d,0x1116e888d,0x5286c188d,0x613b0188d,
  0x12b41988d,0x403b1988d,0x70342988d,0x1106e988d,0x72940388d,
  0x72844388d,0x650b0388d,0x611b0388d,0x70142b88d,0x71006b88d,
  0x66b40488d,0x62b44488d,0x4686c488d,0x4296c488d,0x6b41c88d,
  0x42b05c88d,0x503858a8d,0x113858a8d,0x713060a8d,0x703460a8d,
  0x5016e0a8d,0x1116e0a8d,0x713801a8d,0x4246c1a8d,0x503819a8d,
  0x113819a8d,0x703421a8d,0x1106e1a8d,0x664403a8d,0x711803a8d,
  0x624443a8d,0x710843a8d,0x653804a8d,0x613844a8d,0x8c141ca8d,
  0x8d005ca8d,0x40385ca8d,0x52a8580cd,0x5298980cd,0x72a4600cd,
  0x691b200cd,0x6a44680cd,0x7118a80cd,0x52a8190cd,0x5288990cd,
  0x72a4210cd,0x690b210cd,0x6a44290cd,0x7108a90cd,0x7298120cd,
  0x7288520cd,0x46a81c0cd,0x42a85c0cd,0x46889c0cd,0x42989c0cd,
  0x12a8584cd,0x1298984cd,0x72a0604cd,0x7290a04cd,0x681b204cd,
  0x642b204cd,0x6a40684cd,0x7028684cd,0x6640a84cd,0x7018a84cd,
  0x72a8014cd,0x7288814cd,0x12a8194cd,0x7280a14cd,0x602b214cd,
  0x7028294cd,0x6240a94cd,0x6a98044cd,0x66a8044cd,0x6a88444cd,
  0x62a8444cd,0x6688844cd,0x6298844cd,0xa981c4cd,0x6a81c4cd,
  0xa885c4cd,0xa4458acd,0x464098acd,0x111898acd,0x702460acd,
  0x7110a0acd,0x6a4401acd,0x710881acd,0xa4419acd,0x502819acd,
  0x424099acd,0x110899acd,0x702421acd,0x7100a1acd,0x701812acd,
  0x624052acd,0x691804acd,0x690844acd,0x611884acd,0x9181cacd,
  0x44281cacd,0x9085cacd,0x40285cacd,0x40189cacd,0x8ea45810d,
  0x46b89810d,0x6ab46010d,0x46a6e010d,0x69386810d,0x6538a810d,
  0x8ea41910d,0x42b89910d,0x6ab42110d,0x42a6e110d,0x69382910d,
  0x6138a910d,0x66b81210d,0x62b85210d,0x69182b10d,0x69086b10d,
  0x6508ab10d,0x6118ab10d,0x8ea05850d,0xab85850d,0x8e909850d,
  0x6b89850d,0x6ab06050d,0x66b0a050d,0xa96e050d,0x6a6e050d,
  0x68386850d,0x6438a850d,0x6ab80150d,0x62b88150d,0xab81950d,
  0x8e809950d,0x62b0a150d,0xa86e150d,0x68382950d,0x6a980350d,
  0x66a80350d,0x6a884350d,0x62a84350d,0x66888350d,0x62988350d,
  0x68182b50d,0x64282b50d,0x60286b50d,0xab46070d,0x46b0a070d,
  0x8c246870d,0x8d10a870d,0x4438a870d,0x8ea40170d,0x42b88170d,
  0xab42170d,0x42b0a170d,0x8c242970d,0x9382970d,0x8d00a970d,
  0x4038a970d,0x6b81270d,0x8e805270d,0x46a80370d,0x42a84370d,
  0x46888370d,0x9182b70d,0x44282b70d,0x9086b70d,0x40286b70d,
  0x508ab70d]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
def sc16 : List Nat := [
  0x32b881615,0x8cab01615,0x32b0a1615,0x12b2a1615,0x283b21615,
  0x8bb21615,0x3038a9615,0x10b8a9615,0x32a843615,0x329883615,
  0x12a84b615,0x12988b615,0x2a406b615,0x10a86b615,0x642ab615,
  0x2ab844615,0x8e9284615,0x8ea04c615,0xab84c615,0x8e908c615,
  0x6b88c615,0x32a6c1815,0x68bb01815,0x32b099815,0x12b299815,
  0x283b19815,0x8bb19815,0x70b0a9815,0x7032a9815,0x3026e9815,
  0x10a6e9815,0x729283815,0x64ab03815,0x72a04b815,0x72908b815,
  0x681b0b815,0x642b0b815,0x70a06b815,0x7012ab815,0x66b284815,
  0x2a96c4815,0x6ab04c815,0x66b08c815,0xa96cc815,0x6a6cc815,
  0x2ab05c815,0x6b29c815,0x70b881a15,0x2a46c1a15,0x303899a15,
  0x10b899a15,0x70b0a1a15,0x7032a1a15,0x3026e1a15,0x10a6e1a15,
  0x70a843a15,0x664283a15,0x6a404ba15,0x70284ba15,0x66408ba15,
  0x70188ba15,0x68b844a15,0x64b884a15,0x68384ca15,0x64388ca15,
  0x8ca05ca15,0x28385ca15,0x8c129ca15,0x12b898255,0x8c2b18255,
  0x12a6e0255,0x683b20255,0x7038a8255,0xa46e8255,0x72a803255,
  0x728883255,0x70282b255,0x6240ab255,0x6ab804255,0x62b884255,
  0xab81c255,0x8e809c255,0x3296e0095,0x64bb20095,0x32b819095,
  0x8c8b19095,0x3286e1095,0x60bb21095,0x70b829095,0x2246e9095,
  0x72980b095,0x72884b095,0x66422b095,0x70886b095,0x66b80c095,
  0x62b84c095,0x8e921c095,0x22b85c095,0x12b848695,0x8c1b08695,
  0x32b060695,0x4bb20695,0x303868695,0x32b801695,0x8c8b01695,
  0x12b221695,0x203b21695,0x303829695,0x10b829695,0x329803695,
  0x328843695,0x12980b695,0x6422b695,0x30182b695,0x22406b695,
  0x10886b695,0x8e9204695,0x22b844695,0x6b80c695,0x8e804c695,
  0x1296c8895,0x643b08895,0x32b058895,0x4bb18895,0x70b068895,
  0x3016e8895,0x3286c1895,0x60bb01895,0x12b219895,0x203b19895,
  0x703229895,0x1086e9895,0x729203895,0x648b03895,0x72804b895,
  0x601b0b895,0x70122b895,0x70806b895,0x66b204895,0x2296c4895,
  0x62b04c895,0x686cc895,0x6b21c895,0x22b05c895,0x703848a95,
  0x646c8a95,0x10b858a95,0x70b060a95,0x3016e0a95,0x70b801a95,
  0x2246c1a95,0x303819a95,0x10b819a95,0x703221a95,0x1086e1a95,
  0x664203a95,0x708843a95,0x70180ba95,0x62404ba95,0x64b804a95,
  0x60b844a95,0x64380ca95,0x8c121ca95,0x4b81ca95,0x8c805ca95,
  0x20385ca95,0x72a8480d5,0x7298880d5,0x3298980d5,0x7292a00d5,
  0x64ab200d5,0x70a8680d5,0x6642a80d5,0x32a8190d5,0x3288990d5,
  0x72a2210d5,0x7282a10d5,0x688b210d5,0x60ab210d5,0x6a42290d5,
  0x70a8290d5,0x6242a90d5,0x7088a90d5,0x6a980c0d5,0x66a80c0d5,
  0x6a884c0d5,0x62a84c0d5,0x66888c0d5,0x62988c0d5,0x2a981c0d5,
  0x2a885c0d5,0x22989c0d5,0x6a4048ad5,0x664088ad5,0x701888ad5,
  0x2a4058ad5,0x302858ad5,0x64298ad5,0x70a060ad5,0x7012a0ad5,
  0x6a4201ad5,0x70a801ad5,0x624281ad5,0x708881ad5,0xa4219ad5,
  0x224099ad5,0x108899ad5,0x702221ad5,0x7080a1ad5,0x64a804ad5,
  0x688844ad5,0x60a844ad5,0x648884ad5,0x68180cad5,0x64280cad5,
  0x60188cad5,0x28181cad5,0x4a81cad5,0x8885cad5,0x4889cad5,
  0x20189cad5,0x6ab848115,0x66b888115,0x2ab858115,0x8e9298115,
  0x66b2a0115,0x2a96e0115,0x64b8a8115,0x8ea219115,0x2ab819115,
  0x8e8299115,0x22b899115,0x6ab221115,0x62b2a1115,0x2a86e1115,
  0x22a6e1115,0x68b829115,0x60b8a9115,0x6a980b115,0x66a80b115,
  0x6a884b115,0x62a84b115,0x66888b115,0x62988b115,0x64a82b115,
  0x60a86b115,0x6488ab115,0x8ea048715,0x8e9088715,0x6b888715,
  0x2ab060715,0x6b2a0715,0x8ca068715,0x8b868715,0x8c12a8715,
  0x8ea201715,0x2ab801715,0x8e8281715,0x22b881715,0xab221715,
  0x22b0a1715,0x8c2229715,0x8c80a9715,0x2038a9715,0x2a9803715,
  0x2a8843715,0x22a843715,0x229883715,0xa980b715,0x6a80b715,
  0x6888b715,0x28182b715,0x4a82b715,0x20286b715,0x488ab715,
  0x2018ab715]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
def sc17 : List Nat := [
  0x32a6c1425,0x68bb01425,0x32b099425,0x283b19425,0x8bb19425,
  0x70b0a9425,0x3026e9425,0x10a6e9425,0x729283425,0x64ab03425,
  0x72a04b425,0x72908b425,0x681b0b425,0x642b0b425,0x70a06b425,
  0x7012ab425,0x66b284425,0x2a96c4425,0x6ab04c425,0x66b08c425,
  0xa96cc425,0x6a6cc425,0x2ab05c425,0x6b29c425,0x52b281625,
  0x293b01625,0x50b0a9625,0x3130a9625,0x1132a9625,0x32b052625,
  0x4bb12625,0x32a443625,0x529283625,0x291b03625,0x44ab03625,
  0x52908b625,0x91b0b625,0x442b0b625,0x50a06b625,0x30246b625,
  0x10a46b625,0x3110ab625,0x1112ab625,0x2ab444625,0x46b284625,
  0xab44c625,0x46b08c625,0x713281a25,0x50a6c1a25,0x50b099a25,
  0x313099a25,0x503299a25,0x70b052a25,0x3016d2a25,0x70a443a25,
  0x711283a25,0x70244ba25,0x71108ba25,0x68b444a25,0x653284a25,
  0x2916c4a25,0x44a6c4a25,0x65308ca25,0x916cca25,0x4426cca25,
  0x29305ca25,0x28345ca25,0x8b45ca25,0x44b09ca25,0x44329ca25,
  0x52b098265,0x93b18265,0x7130a8265,0x5026e8265,0x1286d2265,
  0x603b12265,0x72a403265,0x690b03265,0x70242b265,0x7100ab265,
  0x6ab404265,0x42a6c4265,0xab41c265,0x42b09c265,0x5296c80a5,
  0x653b080a5,0x32b4580a5,0x44bb180a5,0x70b4680a5,0x3116e80a5,
  0x52b2190a5,0x32b4190a5,0x40bb190a5,0x213b190a5,0x7132290a5,
  0x70b4290a5,0x5086e90a5,0x3106e90a5,0x72940b0a5,0x650b0b0a5,
  0x611b0b0a5,0x71122b0a5,0x70846b0a5,0x66b40c0a5,0x4686cc0a5,
  0x4296cc0a5,0x46b21c0a5,0x22b45c0a5,0x52b0486a5,0x443b086a5,
  0x53b086a5,0x50b0686a5,0x3130686a5,0x3034686a5,0x52b2016a5,
  0x32b4016a5,0x40bb016a5,0x213b016a5,0x5032296a5,0x1132296a5,
  0x3034296a5,0x10b4296a5,0x5292036a5,0x448b036a5,0x211b036a5,
  0x12844b6a5,0x50b0b6a5,0x401b0b6a5,0x50122b6a5,0x11122b6a5,
  0x30142b6a5,0x50806b6a5,0x31006b6a5,0x46b2046a5,0x22b4446a5,
  0x6b40c6a5,0x42b04c6a5,0x713048aa5,0x5016c8aa5,0x1116c8aa5,
  0x50b058aa5,0x313058aa5,0x10b458aa5,0x713201aa5,0x70b401aa5,
  0x5086c1aa5,0x3106c1aa5,0x503219aa5,0x113219aa5,0x303419aa5,
  0x10b419aa5,0x711203aa5,0x708443aa5,0x70140baa5,0x71004baa5,
  0x653204aa5,0x4486c4aa5,0x2116c4aa5,0x60344caa5,0x506ccaa5,
  0x4016ccaa5,0x44321caa5,0x5321caa5,0x4b41caa5,0x40b05caa5,
  0x21305caa5,0x72a4480e5,0x691b080e5,0x32a4580e5,0x5292980e5,
  0x291b180e5,0x44ab180e5,0x70a4680e5,0x7112a80e5,0x32a4190e5,
  0x290b190e5,0x40ab190e5,0x70a4290e5,0x7102a90e5,0x7292120e5,
  0x648b120e5,0x6a940c0e5,0x66a40c0e5,0x6a844c0e5,0x46a21c0e5,
  0x2a941c0e5,0x2a845c0e5,0x46829c0e5,0x42929c0e5,0x72a0484e5,
  0x7290884e5,0x681b084e5,0x642b084e5,0x32a0584e5,0x281b184e5,
  0x4ab184e5,0x70a0684e5,0x7012a84e5,0x72a2014e5,0x688b014e5,
  0x60ab014e5,0x1282994e5,0x88b194e5,0x202b194e5,0x7022294e5,
  0x7080a94e5,0x6a92044e5,0x66a2044e5,0x6292844e5,0x6a804c4e5,
  0x62a04c4e5,0x66808c4e5,0x62908c4e5,0xa921c4e5,0x6a21c4e5,
  0x2a805c4e5,0x22a05c4e5,0x22909c4e5,0x702448ae5,0x711088ae5,
  0x50a058ae5,0x10a458ae5,0x311098ae5,0x501298ae5,0x111298ae5,
  0x70a401ae5,0x710281ae5,0x502219ae5,0x302419ae5,0x10a419ae5,
  0x508099ae5,0x310099ae5,0x701212ae5,0x708052ae5,0x691204ae5,
  0x64a404ae5,0x688444ae5,0x60a444ae5,0x611284ae5,0x68140cae5,
  0x64240cae5,0x69004cae5,0x65008cae5,0x61108cae5,0x9121cae5,
  0x44221cae5,0x28141cae5,0x4a41cae5,0x29005cae5,0x40a05cae5,
  0x8845cae5,0x20245cae5,0x44809cae5,0x21109cae5,0x5029cae5,
  0x40129cae5,0x6ab448125,0x46a6c8125,0x2ab458125,0x46b298125,
  0x68b468125,0x6532a8125,0x2916e8125,0x44a6e8125,0x2ab419125,
  0x42b299125,0x68b429125,0x2906e9125,0x40a6e9125,0x66b212125,
  0x2296d2125,0x6a940b125,0x66a40b125,0x62a44b125,0x69122b125,
  0x64a42b125,0x60a46b125,0x6502ab125,0x6112ab125,0x6ab048525,
  0x66b088525,0xa96c8525,0x6a6c8525,0x2ab058525,0x6b298525,
  0x68b068525,0x2816e8525,0x4a6e8525,0x6ab201525,0x2a86c1525,
  0x22a6c1525,0xab219525,0x22b099525,0x6032a9525,0x886e9525,
  0x2026e9525,0x6a9203525,0x66a203525,0x668283525,0x6a804b525,
  0x62a04b525,0x66808b525,0x62908b525,0x68122b525,0x64222b525,
  0x68806b525,0x60a06b525,0x6480ab525,0xab448725,0x46b088725,
  0x293068725,0x283468725,0x44b0a8725,0x4432a8725,0x532a8725,
  0x2ab401725,0x42b281725,0x93229725,0x283429725,0x8b429725,
  0x40b0a9725,0x2130a9725,0x6b212725,0x22b052725,0x46a203725,
  0x2a9403725,0x2a8443725,0x22a443725,0x468283725,0xa940b725,
  0x6a40b725,0x42a04b725,0x46808b725,0x42908b725,0x9122b725,
  0x44222b725,0x28142b725,0x4a42b725,0x29006b725,0x40a06b725,
  0x8846b725,0x20246b725,0x4480ab725,0x2110ab725,0x502ab725,
  0x4012ab725]
def surv3Codes : List Nat := sc0 ++ sc1 ++ sc2 ++ sc3 ++ sc4 ++ sc5 ++ sc6 ++ sc7 ++ sc8 ++ sc9 ++ sc10 ++ sc11 ++ sc12 ++ sc13 ++ sc14 ++ sc15 ++ sc16 ++ sc17
def rosRepAut : List (Nat × Nat) := ds0 ++ ds1 ++ ds2 ++ ds3 ++ ds4 ++ ds5 ++ ds6 ++ ds7 ++ ds8 ++ ds9 ++ ds10 ++ ds11 ++ ds12 ++ ds13 ++ ds14 ++ ds15 ++ ds16 ++ ds17
end T0
def autSymsOf (sk : Nat) : List Nat := match sk with | 0 => T0.autSyms | _ => []
def repCertsOf (sk : Nat) : List Nat := match sk with | 0 => T0.repCerts | _ => []
def surv3Of (sk : Nat) : List Nat := match sk with | 0 => T0.surv3Codes | _ => []
def rosRepAutOf (sk : Nat) : List (Nat × Nat) := match sk with | 0 => T0.rosRepAut | _ => []

def q0 : List Nat := []
def q1 : List Nat := []
def q2 : List Nat := []
def q3 : List Nat := []
def q4 : List Nat := []
def q5 : List Nat := []
def q6 : List Nat := []
def q7 : List Nat := []
def q8 : List Nat := []
def q9 : List Nat := [
  0x2b444ad112b444000001bc52980d0da,0x2b444ad112b444000000ec52884d0da,0x46a9b0169c215400004d812980d4da,
  0x22ac86a522a708400004dc12884d4da,0x2b444ad112b444000001c01292254da,0x1d05474151d054a00000e872940d0e2,
  0x2b444ad112b444000000e871084d0ea,0x2b444ad112b444000001b070180d4ea,0x46a9b0169c215400004d07012254ea,
  0x2b88895a21ca880000091465380d12a,0x20a5a95a063548400004e864380d52a,0x1d05474151d054a00002d864322552a,
  0x568cac151a22ca00001e470384856a,0x568cac151a22ca000028070b80156a,0x568cac151a22ca00001d870322156a,
  0x568cac151a22ca000027064380c56a,0x568cac151a22ca000028404b81c56a,0x2b444ad112b4440000030c71320196a,
  0x46a9b0169c215400004f050321996a,0x46a9b0169c215400004ec11321996a,0x2b444ad112b444000002fc64b40496a,
  0xd4e04c896a063400004e405321c96a,0x2829c751113a0c000001e472942508b,0x2829c751113a0c000001d8701425a8b,
  0x2829c751113a0c0000027066a42510b,0x2829c751113a0c0000028c72a80154b,0x2829c751113a0c0000013c72888154b,
  0x1d05474151d054a000014012889954b,0x2b444ad112b4440000028c66a80454b,0x2b444ad112b4440000013c66888454b,
  0x2b444ad112b4440000014006889c54b,0x2829c751113a0c0000028072a40194b,0x2829c751113a0c0000028412a41994b,
  0x2b444ad112b444000002d8643425a8c,0x250ca8e8462668800004e866a4250cc,0xa0e528570a12b800004f4053225a9c,
  0x2c283711a14a19800004f004b425a9c,0x1d05474151d054a00001bc42a84d0dc,0x1d05474151d054a00000ec42988d0dc,
  0x32ac14a8c429d8000050006a80d4dc,0x2c60a8e829d80aa000091806888d4dc,0x16ac22356b0622000043806a2254dc,
  0x568cac151a22ca00002b0713801a8d,0x2b28446c60a16360000438503819a8d,0x1422b4c895521c400004f4113819a8d,
  0x2c283711a14a19800004d0703421a8d,0x1d05474151d054a00002ac653804a8d,0x1d05474151d054a00001c040385ca8d,
  0x1422b4c895521c4000050052a8190cd,0x2b88895a21ca88000009185288990cd,0x1d05474151d054a00001b072a4210cd,
  0x2c283711a14a19800004d842a85c0cd,0x18b0aa232a074a800004dc42989c0cd,0x2829c751113a0c000002b472a8014cd,
  0x2829c751113a0c000001507288814cd,0x1d05474151d054a00002b812a8194cd,0x2b444ad112b444000002b466a8044cd,
  0x2b444ad112b444000001506688844cd,0x2b444ad112b444000002b806a81c4cd,0x2b444ad112b44400000318713201aa5,
  0x1d05474151d054a000030c70b401aa5,0x851d213b08563400004f4503219aa5,0x851d213b08563400004f8113219aa5,
  0x2c283711a14a19800004e410b419aa5,0x2b444ad112b44400000314653204aa5,0xa0e528570a12b800004f805321caa5,
  0x298136a52158c1400004ec04b41caa5,0x2c60a8e829d80aa000091466a40c0e5,0x2829c751113a0c000002b072a2014e5,
  0x2b444ad112b444000002ac66a2044e5,0x32ac14a8c429d800004f406a21c4e5]
def q10 : List Nat := [
  0x282d46a8315644400002dc7294250ca,0x54cc4c8b2a05c600001147298054ca,0x151d053b01563400005107288454ca,
  0x282d46a8315644400002f07280654ca,0x151d053b01563400005143298054da,0x282d46a8315644400002f43280654da,
  0x151d053b015634000050c7088454ea,0x54cc4c8b2a05c600002e87080654ea,0x54cc4c8b2a05c600000ac64b80552a,
  0x54cc4c8b2a05c6000013871384816a,0x1a30506c4c872a4000055c50b81916a,0x1a30506c4c872a4000056c31381916a,
  0x54cc4c8b2a05c600002e470b42116a,0x54cc4c8b2a05c6000013065380c16a,0x1505c54171505c6000012c70384856a,
  0x54cc4c8b2a05c600002ec70b06056a,0x1a30506c4c872a4000056070b80156a,0x1505c54171505c6000014c30381956a,
  0x1505c54171505c6000013464380c56a,0x1505c54171505c6000014420385c56a,0x54cc4c8b2a05c6000021071304896a,
  0x1a30506c4c872a4000054c30341996a,0x54cc4c8b2a05c6000018864b40496a,0x54cc4c8b2a05c6000018040b05c96a,
  0x138687284623436000053c21305c96a,0x54cc4c8b2a05c600001fc72940588b,0x54cc4c8b2a05c600000fc710845a8b,
  0x282d46a8315644400002e0701425a8b,0x151d053b0156340000518710065a8b,0x2a644a9912a644400001f466a42510b,
  0x54cc4c8b2a05c6000010c66a80550b,0x54cc4c8b2a05c6000011c66888550b,0x1956014b88b0a54000045c52a81914b,
  0x2b88895a21ca880000090052889914b,0x54cc4c8b2a05c6000030472a42114b,0x54cc4c8b2a05c600000d042a85c14b,
  0x15819518a53a210000053442989c14b,0x151d053b015634000058872a06054b,0x54cc4c8b2a05c6000010872a80154b,
  0x54cc4c8b2a05c6000011872888154b,0x54cc4c8b2a05c6000011066a80454b,0x54cc4c8b2a05c6000012066888454b,
  0x54cc4c8b2a05c600001f072a40194b,0x1314c213b01a9c4000058042a05c94b,0x2a644a9912a644400000f0653805a8c,
  0x2a644a9912a644400000f4643425a8c,0x2a644a9912a6444000011066a4250cc,0x2a644a9912a6444000010466a8054cc,
  0x2a644a9912a644400000b06688854cc,0x1a30506c4c872a400005a0213845a9c,0x282d46a8315644400000dc40b065a9c,
  0x282d46a8315644400000e0213065a9c,0x1505c54171505c600000cc22a8454dc,0x282d46a8315644400000a02298854dc,
  0x2c4c170855406b6000044022a0654dc,0x54cc4c8b2a05c60000290713048aa5,0x54cc4c8b2a05c6000024c70b401aa5,
  0x1505c54171505c600002c8303419aa5,0x54cc4c8b2a05c6000024040b05caa5,0x18ab22b51d10a200004e821305caa5,
  0x54cc4c8b2a05c600002cc32a4190e5,0x54cc4c8b2a05c6000029866a40c0e5,0x1505c54171505c600002a072a0484e5,
  0x1314c213b01a9c400005a422a05c4e5]
def q11 : List Nat := []
def q12 : List Nat := [
  0x2888b11564a0e5600005a864b544a22,0x2c688b1a22c688000009b804b55ca22,0x23a428e90a3a42600009b86293444e2,
  0x1086b2847417548000066c06835c4e2,0x2560a9582a560a400009b860336152a,0x232b460748ad4a000066c60b06552a,
  0x22a0b213b15119a00005a840336172a,0x2b850ae142b850a00009b840b05c96a,0xc4e8662142363400005a86a816150b,
  0x1ca8172a05ca81200009b86a806550b,0x232b460748ad4a000068442a16170b,0x1111d0cd8a8654200005a842a05c94b,
  0xd0e240cad9a14000005a80532a5a1c,0x1d81176045d811800009b80682a54dc,0x1086b28474175480000684653284a25,
  0x155c899153328800005a86292844e5]
def q13 : List Nat := []
def q14 : List Nat := []
def q15 : List Nat := [
  0x568c15a30568c000004207294250ca,0x1115c22b50568ca00003fc72940d0e2,0x13a0c4e8313a0ca000042070384d42a,
  0x13a0c29d1014ec000003fc71084d0ea,0x152e06ac04855c2000070c70180d4ea,0x5519113a43561800007ac65380d12a,
  0xa74429d10a744a000041464380d52a,0x13a0c4e8313a0ca000042410b85856a,0x1115c44571115c0000040870b80156a,
  0x1a14c46b1086ac800005e464380c56a,0x14eca0a71d054000003f004b81c56a,0x14eca0a71d054000003f464b40496a,
  0xaa1c05d5284cc400005e466a42510b,0x1aa21aa0662629a00006f012a85854b,0xa7600539682a30000082c12989854b,
  0x2829c741513a0c0000042872a80154b,0x1115c22b50568ca00003d472888154b,0x3855aa02d99424000056412889954b,
  0xa74429d10a744a00003d466a80454b,0x2b444ad112b4440000042866888454b,0x20a99622a686a1000006f00a981c54b,
  0x1a2254458c8ae2a000082c0a885c54b,0x298d06223558438000056406889c54b,0x14ec053b014eca000040872a40194b,
  0x2b444688b1115ca00003f012a41994b,0x568c15a30568c000004240a941c94b,0x8ad422b508ad40000041466a4250cc,
  0x8ad415a32b444a000040809384da1c,0x22629ae109414b600007340532a5a1c,0x1d0544e830a744000003f80a980d4dc,
  0x8ad422b508ad40000041806a80d4dc,0x2b444ad112b444000003dc0a884d4dc,0x1115c22b50568ca00003e406888d4dc,
  0x2c60a8e829d80aa00009c80682a54dc,0x2b88895a21ca88000009c8503899a0d,0x895a21ca88ae22000061005389ca0d,
  0x8ad415a32b444a00003f852a8580cd,0x1d05474151d054a00003dc5298980cd,0xa74429d10a744a000041852a8190cd,
  0x13a0c29d1014ec000003e45288990cd,0xa0eca1c4433626000070c72a4210cd,0x2b8426a0a51958000006f012a8584cd,
  0x14ec0558c151da000082c1298984cd,0xa74429d10a744a000042c72a8014cd,0x1115c22b50568ca00003e07288814cd,
  0x1953a2329d881a000000012a8194cd,0xa74429d10a744a00003e066a8044cd,0x1115c22b50568ca000042c6688844cd,
  0x18eaa2265d850a00006f00a981c4cd,0x1563a0b89d0a14000000006a81c4cd,0x1112b44395115c0000082c0a885c4cd,
  0x14eca0a71d0540000041c713281a25,0x44cd761420a9920000734503299a25,0x14eca0a71d054000003e8653284a25,
  0x1d0544e830a744000004085292980e5,0x150e1505653129400007ac66a40c0e5,0xa7602ac60a8e8600006101282994e5]
def q16 : List Nat := []
def q17 : List Nat := [
  0x2568872a22b888002c402552a6e5240,0x2b88895a21ca88802c41b18e954c680,0x1172845ca11728801e008db642994c0,
  0xb56068d811760401c80e129db214c0,0x2045d0cc55c08d2000039472a3614c0,0x44cd60a963055000003607292a54c0,
  0x2c6888ea21d888202c416d64ab254c0,0x1176046c6118e8a00000882a4559ac0,0x2b85095941ca50002c416d51d2a1ac0,
  0x2045d0cc55c08d2000036070a561ac0,0x23a5076142c650202c4025664352ac0,0x13b08853a0a958400000bc8ea359500,
  0x133604cd813360401e008db4a6e1500,0xa728654a13328601c80718dd2a9500,0xaae02a560a728800000882a96e5500,
  0xb56068d811760a01c80718cab19540,0x1a32868ca1a328601e010d2a46e9540,0x1ca8872a21ca88202d01696642ab540,
  0x1d85076141d850002d016950a6e9940,0x1ca88ae2225688002c41ed8dd08ca11,0x1d88876221d888002d01b52a46c5a11,
  0x1d3108152e9684600000207032a5a11,0x1d88876221d888002d025910a6e5a11,0x2c688b1a22c688002d028d22416b691,
  0x216159422e3a422012c2818e814c691,0x1d850b19423a50202c41ed8c8b05691,0x2568872a22b888002c4291203b25691,
  0x19a2252b04ab18200001f42a4158ad1,0x2c688b1a22c688003902b50a4358ad1,0x23a5076142c650202c429109d80cad1,
  0x1835495322a8434000002070a805ad1,0x1ca5072941ca50202d0259624285ad1,0x88ea0ac663548600002747080a5ad1,
  0x2c6818ea05d881402c42958ea358111,0x2c60a8e829d80aa02c41f18dd2a8111,0x1ca42ae10a5642602c426d29d82b111,
  0xbb028a8651ae0000001f42a86e5111,0x2b850ae142b850203902b522a6e5111,0x2b84295909ca42602c41f18cab18151,
  0x1d84276109d842602d01f52a46e8151,0x5662ae204ab18a000005470a82b151,0x2c642b190ac642602d02696242ab151,
  0x1d80ab182a3a0aa02c426d283b18951,0x2c642162651ae0800000547032a8951,0x2b80aae02ab80aa02d026910a6e8951,
  0xa11d28474a11d200003947080ab951,0x2b850ae142b850202d028d0a86cc951,0x236308d8c2363201b0125b646c140a,
  0x111632158c23632018c1e98ddb0140a,0xa7442ac0ca8c5a00005e066416b40a,0x11a2308cac8953800006101296e540a,
  0x23a0a8e82a3a0a802d0285643b2540a,0x14ac8a444da34480000220703561a0a,0x2c650b1942c650002d0201b640584ca,
  0x2acc0a52c270d000005446641684ca,0x2c650b1942c650000009d011d8294ca,0xa0ec2858ca11d200005dc6241694ca,
  0x2a0cc2ec421543a00002207298054ca,0x44cd60a963055000003507280654ca,0x195050ac2d072940000588064558aca,
  0x256429590a5642402d028551d801aca,0x14ec2a871074ca0000610624541aca,0xa8c52a314a8c5400003b0424159aca,
  0x2045d0cc55c08d20000350710161aca,0x2045d0cc55c08d20000348710065aca,0x2c681b1a06c681600009108e955810a,
  0x2505315c29d881400000008e855910a,0x2b888ae222b888202d0201b506e110a,0x1ad488b1488ea600005884296e510a,
  0x28853ac42ac681200000008e915850a,0x1181d46075181d800003888dd06850a,0xb42588b15111d60000008b4381950a,
  0xa8c52a314a8c5400003b48e815950a,0x1181d46075181d8000032405d82b50a,0x1170545c151705600003b00686e550a,
  0xa62529894a625a00003888d0b1914a,0x175406c4c18d5200005445286e114a,0x1ca8872a21ca88202d02054246e914a,
  0x1d85076141d850002d02050646e854a,0x1115c444ad10e5000005dc1286e154a,0x2b888ae222b888200009d0603b2154a,
  0xa0ec2858ca11d200005f062406b54a,0x11ac44650d1705800005e05286c194a,0xa62529894a625a0000324403b1994a,
  0x1115c444ad10e5000005f01106e994a,0xa11d28474a11d2000039071006b94a,0x110e54439510e500000364703369422,
  0x2346808cad90ac000003ec503359a22,0x2c688b1a22c688003902b964354ca22,0x1d81176045d81140000190703568262,
  0x2045d0cc55c08d2000036471016b262,0x204e9563042ae1600002f45286c5262,0xd0d4a6069ca88800005cc1293584e2,
  0x1ca81ae2065681602c41fd21db014e2,0x110e54439510e50000036c7283414e2,0x110e54439510e5000003787081694e2,
  0x2c688b1a22c688003902bd66814c4e2,0x158c1650b0c15a0000027062914c4e2,0xa11d28474a11d2000035c648b054e2,
  0x2045d0cc55c08d20000328708541ae2,0x1115c444ad10e50000060c508159ae2,0x1115c444ad10e500000608108559ae2,
  0xd42331074b42c0000036041d04cae2,0xd6a0a0c4daa4420000360643368522,0x1405d88874851d40000184b486c1522,
  0x1181d46075181d8000033021d06b522,0x2045d0cc55c08d2000038c64816b522,0x28313a0c4e8313a00000c42296c5522,
  0x1115c444ad10e5000005f85086e9162,0x38a9ad030b162800003f84296cc162,0x1ca88ae2225688000009d4203b19562,
  0x1115c444ad10e5000005e41086e9562,0x2045d0cc55c08d2000036c70806b562,0x2c688b1a22c688003902c10686cc562,
  0x1d5085488cd0d4200001ec70336142a,0x2b80a95829ca0a802c41f98dd04c42a,0x19505654159505a01e01014246c526a,
  0x2b190a3a42761a00002a01106e526a,0x2c688b1a22c688003902c50643584ea,0xa0ec2858ca11d200006686243414ea,
  0xa7442ac0ca8c5a00006102241594ea,0x110e54439510e5000003747081614ea,0x2c688b1a22c688003902c905d80c4ea,
  0x44cd60a9630550000034c7080654ea,0x284cc501ac189d800003148d035912a,0x1170545c151705600003a08c855912a,
  0x4aca62a863a50400000008c815952a,0x1ca88ae2225688000009cc60336152a,0x23a88ad4053065800004b80486e552a,
  0x1762a1a30c615600005cc5086e116a,0x1d88176205d881602d02092246c156a,0x1115c444ad10e5000005e81086e156a,
  0x2c688b1a22c688003902cd64380c56a,0x2a8c152b2052d42000057c5086c196a,0x2c688b1a22c688003902d10506cc96a,
  0x194252c29502e560000184b6409940b,0x1d811b18463a11a02c41fd09db2140b,0xa11d28474a11d2000036c72a16140b,
  0x44cd60a963055000003287290a540b,0x284cca133284cc800000c40a4559a0b,0x110e54439510e50000035c51d0a1a0b,
  0xd70260ca81b1a400002f4664152a0b,0x2c213119a94159a00003f806456868b,0x2b850ae142b850203902bd52816168b,
  0x2222b35c0931612000027012856168b,0x2b850ae142b850203902c142416968b,0x2b850ae142b850203902b952980568b,
  0x1322554871422b20000360050b2568b,0x2a6215442e3a50a00005cc62a56110b,0x2c6508e941d850200009d409d82950b,
  0x14ec70aa2206b200003ec66a80550b,0xa0ec2858ca11d2000060c6680a550b,0xa0ec2858ca11d200006086290a550b,
  0x284cc561621a830000036052a81914b,0x2560a9582a560a6000019072981214b,0xa0ec2858ca11d200005f86640a854b,
  0xa11d28474a11d2000036472a80154b,0xa11d28474a11d200003787280a154b,0xa0ec2858ca11d200005e46240a954b,
  0x44cd60a9630550000038c52809994b,0xa62529894a625a0000330090b1994b,0x44cd60a9630550000036c7100a994b,
  0x44cd60a9630550000036472805294b,0xa7442ac0ca8c5a00005dc2a415942b,0x294b09c342acc800005680a435942b,
  0x2c688b1a22c688003902d511d2a142b,0xa7442ac0ca8c5a00005e466428542b,0x44cd60a9630550000034070a06542b,
  0x185290ac655701a00001e40a455826b,0x2b80aae02ab80aa02d002d11d81226b,0x23a1176046c6116000002862415226b,
  0x2b881ae206b8818000019c7100a526b,0x2c60ab182ac60a002d02794243416ab,0x2c60ab182ac60a002d02652245416ab,
  0x21543223a94a19800002705081616ab,0x2c688b1a22c688003902d91103616ab,0x2c688b1a22c688003902dd1085616ab,
  0x454b60d8a3151400001345080656ab,0x46556143632856000033841d2a112b,0x1170545c151705600003a46502a512b,
  0x2c688b1a22c688003902e129d80152b,0x11a2346075162c4000008821d0a152b,0xaa1c2a0aca625400005dc60a16152b,
  0x1322c85560d8838000018464a80552b,0xa0ec2858ca11d200006406480a552b,0xa7442ac0ca8c5a00005f042429916b,
  0x44cd60a9630550000037c7102a116b,0xa7442ac0ca8c5a00006682a405856b,0x2174211565a3608000000006429856b,
  0xa7442ac0ca8c5a000066c62428156b,0x2c688b1a22c688003902e510a81956b,0x1310da540ca7284000061022409956b,
  0x44cd60a963055000003747080a156b,0x46556143632856000035c50a05896b,0x44cd60a9630550000038471028196b,
  0x1115c444ad10e50000063850809996b,0x1ca88ae2225688000009e411029996b,0x1d06274189d062200001ec70805296b,
  0x157010cd520a5a400003f865008c96b,0x23a818ea063a81800009c08ea34141c,0x2c688b1a22c688003902e9b432a141c,
  0x1d888b1a223a88402c42d58ca16941c,0x1d842b190a3a42202c42ad8e928541c,0x1ca0aae02a560a002c42ad8ca541a1c,
  0x1ca88ae2225688000009d8283561a1c,0x1ca42ae10a5642602c4031b4381225c,0x1d84276109d842602d00358e815225c,
  0x2c650b1942c650802d02e9b4a8014dc,0x222c52c455181d60000078b480a14dc,0xa7442ac0ca8c5a000068c2a81614dc,
  0x2c6508e941d850200009d82a98054dc,0xa7442ac0ca8c5a000068822a0654dc,0x2c688b1a22c688003900012290a54dc,
  0x2c6508e941d850200009dc0682a54dc,0x1ca88ae2225688000009dc40a161adc,0x11ac44650d170580000688090361adc,
  0x2b850ae142b85020390001088561adc,0xa7442ac0ca8c5a0000680290065adc,0x11ac44650d17058000067c40a065adc,
  0xa7442ac0ca8c5a000067c0502a5adc,0x2c688b1a22c688003902ed8d02a915c,0x2b850ae142b850203902ed8ca06855c,
  0x1ca50ae1425650802c42d58e828155c,0x2c688b1a22c688003902f128382955c,0x1ca88ae2225688000009e08c80a955c,
  0x2c688b1a22c688003902f504a82b55c,0x2b850ae142b850203902f54032a995c,0x10761063aa308d0000064829006b95c,
  0x1ca81ae2065681800009b040a06b95c,0x2c6428e909d842a00009b00502ab95c,0x1115c444ad10e50000066812a6e140d,
  0x1ca1172845ca11a02d02090a46e940d,0xbb10a5c08550b0000057c6640ab40d,0x1a22568895a225601e01010646d2a0d,
  0x2c6428e909d842402c41f98d0b0168d,0x2b850ae142b850203902c9403b2168d,0x2b850ae142b850203902cd50382968d,
  0x2b850ae142b850203902d142406b68d,0x288530a565380d400005cc6640a84cd,0xd41c94b41510b000001ec72a8014cd,
  0x2c6508e941d850200009cc12a8194cd,0xa11d28474a11d200003747280a14cd,0xa0ec2858ca11d200005e86240a94cd,
  0x2c2c272940c09da00004b8424099acd,0x2045d0cc55c08d2000034c7100a1acd,0x172a06b88195a800002a0624052acd,
  0x2b850ae142b850203902c542a6e110d,0x19a841542d085d000003148ea05850d,0xa8c52a314a8c5400003a08e909850d,
  0x20a5a0ec45ca88600000008e809950d,0x11ac44650d1705800006100a86e150d,0x2b850ae142b850203902e1283b19425,
  0x11ac44650d17058000066c10a6e9425,0x2045d0cc55c08d2000038470a06b425,0x2b842ae10ab842202d02650a96cc425,
  0x2b842ae10ab842202d027906a6cc425,0x11ac44650d1705800005e450a6c1a25,0x1a360310ad5644a0000184503299a25,
  0x2560a7282ab80a400000281286d2265,0x2c642b190ac642602d002d603b12265,0x25099942665099000001ec7100ab265,
  0x454b363098aa1600003f850806b6a5,0x202d50e235c4454000033804ab184e5,0x2045d0cc55c08d2000037c70a0684e5,
  0x2b850ae142b850203902d560ab014e5,0x1162c4688d181d600005dc1282994e5,0xa6252a870a82b60000088088b194e5,
  0x2045d0cc55c08d200003747080a94e5,0x2b850ae142b850203902d962a04c4e5,0x1072968d10ba22a000027066808c4e5,
  0x2b850ae142b850203902dd62908c4e5,0xa8c52a314a8c5400003a450a058ae5,0x2045d0cc55c08d20000340710281ae5,
  0x1115c444ad10e500000640508099ae5,0x2c642b190ac642a000019c708052ae5,0x205590cd51c14a6000013465008cae5,
  0x11ac44650d1705800006682906e9125,0x33626a5061558a000000040a6e9125,0x1ae280ba8d8c2800001e42296d2125,
  0x202d50e235c4454000035c6502ab125,0x11ac44650d1705800005f004a6e8525,0x11ac44650d1705800005dc2a86c1525,
  0x18d505d501b13a000056822a6c1525,0x2b850ae142b850203902e56032a9525,0x2a2c43035518e8600006100886e9525,
  0x2c6508e941d850200009e460a06b525,0xa0ec2858ca11d200006386480ab525]
def q18 : List Nat := [
  0x2a7088ab21a9484000001cb5389c240,0x2c4c88d521d508000e401152a6e5240,0x1d88876221d888002d0039693b25240,
  0x23a5076142c650400008c0b5384c680,0xd71052962b8884000000029db214c0,0x1d888b1a223a88400008b46a43694c0,
  0x19b10a6342175060000030b4b852700,0xa8e82a3a0a8e8600002f068bb21540,0x233508d1a23a88000003ac2a46e9540,
  0x1ca81ae206568100000920b5308c819,0x2c60a8e829d80a402c42d9213b25099,0x2a22352b065688400000a4b640884d9,
  0x2c688b1a22c688003902f90a43684d9,0x2c688b1a22c688003902fd088b254d9,0xc15aa1a319505a00000585080a5ad9,
  0x210ab15c44b56020000270b53888119,0x1322c298b1942c601c80758c8b12159,0x210ab72846a2e00000006c8ea40c159,
  0x183542ea80272920000270b5305c80a,0xb0a52c294b0a500000040b640584ca,0x1505c89d22c4c10000079c601b254ca,
  0xd0a330274b0ac000004f8b5385810a,0x2046b0e544aae0000000008dd46810a,0x2206b222ad422b20000060b506e110a,
  0x2214b11aa4d518a00000008dd42910a,0x233503150d916220000134b5084370a,0x2c0998e909d310400005f88d1b1814a,
  0x1762a842c8ad4200005a4613b2114a,0x1505c89d22c4c1000007248c1b1854a,0x15819518a53a21800005ac0646e854a,
  0x2b0a194b41ca42000005e805db084e2,0x1c40d8991502e5a00002d8b4805c4e2,0x2b80a443b2029d600001c051d048ae2,
  0x474a283b2045d00000050501358ae2,0x1505c89d22c4c10000076c05d40cae2,0x2a6608a961a86880000514b516c8122,
  0x84e5708561685400002d4b4b458122,0x2c41929c15086b000001e0613369122,0x1c05521d8814ec60000438b53048722,
  0x10b1964296540b20000244053368722,0x294e0a0c4ec64220000244b48443722,0x210ea15950b425a00003d85086e9162,
  0x234298d0a634294000048c04bb18562,0x2c688b1a22c6880000099851d0a980b,0x1a22c458b0b42ca01c807d05db1280b,
  0x16ac74c413161200002f4b5109c80b,0x2a2c452962561180000508b6445808b,0x531a419b0a0e54000035051d86808b,
  0x1306c5418d405d60000500b5085c08b,0x2b881ae206b88120000900611b2508b,0x2c688b1a22c68800390005050b2568b,
  0x2521370856b214600004b4b5189810b,0xa81d66c08346c400002c862a46510b,0x190a56429590a520000158b500a170b,
  0x86a5660a852d4a000040806a42570b,0x2306a05d5084e5a000004852a85814b,0x15630547414ec200004406a446814b,
  0x2b50888175d8812000047c690b2114b,0x1560c55831560c600001106a442914b,0x8754650b03a8c600003686a406854b,
  0x2a2c4529625611800005246240a954b,0x295909ca42ae180000334b64098253,0x2b28494345ca0a0000069021db21093,
  0x1d80ab182a3a0a40000908624369093,0x270d09c34270d80000418b4885c093,0x2a6608a961a86880000548b64048693,
  0x2c419423361a8380000338064368693,0x2205d681b2a06320000188048b25693,0x2c681b1a06c68180000964201b25693,
  0x2a21c52b225681400006c429d868113,0x1c0a921c5415638000003462a361113,0x1ca88a8b123429400005b421d8a9113,
  0x15819518a53a2180000534b41888713,0xc68531a14c685a00003c8b480a1713,0x1850d2e0a82a5ca00002bc22a065713,
  0x29684813a5ca0a2000055c688b21153,0x2c688b1a22c6880000099c62a84c153,0x1310d7290822ec6000038c22a85c153,
  0xa744b0a61d1118000009c09d44c82b,0x284e14e1162a0ba000006009135c82b,0x2115a15a30b505200001d451d8480ab,
  0x18b0a2d0b0285da00002c85080656ab,0x1182b94346b2a02000052029d42112b,0x1ab0141996c08b600000dc69036112b,
  0x88ea223a888ea8000014c21d85212b,0x855c10b56162a400007a468846512b,0x13161113361a13000001dc09036172b,
  0x2a621a9886a621400004ac28142572b,0x15819518a53a218000053029006572b,0xc685a0c6991548000045408846572b,
  0x531a6a8314645800005242110a572b,0x8ad422b508ad4800004146a444816b,0xa62c2a88ca81d800004602a445816b,
  0x1505c89d22c4c1000006b069084c16b,0x1505c89d22c4c1000006ac29085c16b,0x23a11899a250ca600004e86a404856b,
  0x346c0d1b0346c200003882a405856b,0x1505c89d22c4c1000006e460188c56b,0x1505c89d22c4c1000006cc08885c56b,
  0x21a1315384b8a84000000004889c56b,0x2142b16344baa02000000020189c56b,0xb4252d094b425801e0091b416d280c,
  0x1510b898a6c4588000053cb5385808c,0x20a530d584a8e8800000008dd46808c,0x1111d11176029d4000002cb506e108c,
  0x1c350ae10a5099800006648dd42908c,0xca988684c3b0a40000260b5084368c,0x15819518a53a2180000554b418984cc,
  0x2c688b1a22c688000009a009d8684cc,0x155c318aa82a34000059c05d8a84cc,0x1911535888346c6000040862a0654cc,
  0x2141d302ad0761a00004a809d421acc,0x2a21c52b225681400007a0681425acc,0x1a305328685654a00007586110a5acc,
  0x1162530569846c600003288ea45814c,0x1aa214c532c458a000050869386814c,0x1505c89d22c4c1000007446138a914c,
  0x32a522569a06c2000008c8ea05854c,0x2c688b1a22c6880039030162a84354c,0x2c688b1a22c6880039030506a6cc815,
  0x1a30568c15a305801e00d10a46e8255,0x2035329ca118c50000059060bb21095,0x2a6608a961a8688000051c2246e9095,
  0x2a21c52b225681400007448c1b08695,0x2a644a9912a644a00001106a4048ad5,0x266c099b0266c600001782a4058ad5,
  0x1505c89d22c4c10000076460188cad5,0x22e55442e88994000072408885cad5,0x252830ac64c7506000000004889cad5,
  0x1c0a988d61380d2000066420189cad5,0x215438550e15430000020c22a6e1115,0x2a21c52b225681400007b860b8a9115,
  0x23215701aa94c4400002cc8ea048715,0x2a21c52b225681400006f808b868715,0x1505c89d22c4c1000007d88c80a9715,
  0xb885a446983544000004c22a843715,0x2a10b518a6545880000000093b18265,0x2761614a54ac180000234690b03265,
  0x20a8b82a2e0a8b4000020c5086e90a5,0x86a5053b15303800005a4053b086a5,0x297020d531421d400002f050b0686a5,
  0x157083150e322a80000248211b036a5,0x1d460518a6b284600004d8681b084e5,0x2a21c52b22568140000730281b184e5,
  0x13225621a8d4c44000028062a04c4e5,0x1a10d8cd09162ca00001f022a05c4e5,0x1505c89d22c4c10000074c68140cae5,
  0x1505c89d22c4c10000075469004cae5,0x1505c89d22c4c10000076061108cae5,0x20a5aa5a804353600004a828141cae5,
  0x1505c89d22c4c10000075029005cae5,0x288534c58622e88000052008845cae5,0x214c5a0c4c58998000044421109cae5,
  0x2a21c52b2256814000070068b468125,0x58531614c5853a00001b82916e8125,0x2a21c52b2256814000076868b429125,
  0x42ab10aac42ab0000039c2906e9125,0x2a21c52b225681400006fc293068725,0x19b028cd40c42b800006e408b429725,
  0x52d46a9814629000005ec2130a9725,0x198a83444c33620000002422a443725]
def q19 : List Nat := []
def q20 : List Nat := [
  0x2a8c889d21ab08400e40156a456b240,0x2c4c88d521d508000e401952a6e5240,0x1d88876221d888002d003d693b25240,
  0x1d888b1a223a88402c405d313969680,0x1ae206568172a600b4069b6444b680,0x2c688b1a22c688000008d452994b680,
  0x1d850b19423a50402c418951d84ba80,0x1d88876221d888002d011971384da80,0x1d88876221d888002d00f14646cda80,
  0x2b85095941ca50002c417551d2a1ac0,0x14a58899a2b460800d804931d852ac0,0x11b1835c41a3282000011c6a444dac0,
  0x2b85095941ca50802c40e98dd2a9500,0x2b850ae142b850600000c86a994b500,0x23a508e9423a50002d017db532a1700,
  0x2b50895321c5484000032846a94b700,0x1d850b19423a50202c41998ea44d700,0xa95829ca0aae0600002dc32a6e1540,
  0x1d460b116234688000011472a84b540,0x23a8176206c6814000092452a14b819,0x23a8176206c6814000092030256b819,
  0x2c688b1a22c68800390315093b0d819,0x1d84276109d842002d0289313968099,0x2c611b1846c611602d021db6440b099,
  0x23a8176206c6814000092c52894b099,0x1d81176045d811602d02c122456b099,0x1ca11ae0465611602c42c9213b25099,
  0x2c688b1a22c6880039031942414ba99,0x2c688b1a22c6880039031d8c8544a99,0x2c688b1a22c68800390321213944a99,
  0x1a22568895a225a00001903289520d9,0x4353815651760a00001d00a4548ad9,0x23a8176206c68140000928502948ad9,
  0x2c611b1846c611002d01a9224152ad9,0x2c688b1a22c688003903250a440dad9,0x2c650b1942c650602d0311302425ad9,
  0x2c611b1846c611600008fc8ea148519,0x23638d5054748a000021c0a894b519,0x223430d584c750600002dc08896b519,
  0x23638d50547484000033020296b519,0xb425688951625a01c80e58c8b12159,0x2c688b1a22c688003903294242ab159,
  0x1d80ab182a3a0a202c423d8c2b08559,0x2c688b1a22c6880039032d8e8284559,0xa7054c895c055a0000190713168262,
  0x1380d4e035380d0000014045db080e2,0x1380d4e035380d000002a47295480e2,0x1380d4e035380d0000029c3295580e2,
  0xa7054c895c055a000021431d4680e2,0x1380d4e035380d0000029431d4290e2,0x1111d6a03634450000029c7085690e2,
  0x1a22568895a225a000029472940d0e2,0x1a22568895a225a000021472844d0e2,0x1380d4e035380d0000028451d048ae2,
  0x1380d4e035380d000002a0701548ae2,0x1380d4e035380d00000298301558ae2,0x1566074a1250caa000009821d444ae2,
  0x1111d6a03634450000029070140dae2,0x2205d88176205da0000018b416c8522,0x1380d4e035380d000001f862914b522,
  0x1380d4e035380d000001d021d06b522,0x1380d4e035380d000001240686cd522,0x198152847432a500000018b53048722,
  0x1380d4e035380d00000204213169722,0x1380d4e035380d0000007cb4140b722,0x1380d4e035380d0000010c06854b722,
  0x1380d4e035380d0000012044816b722,0x1380d4e035380d0000011004856b722,0x1380d4e035380d000001f420156b722,
  0x2850b3620e1a13000002085296c8162,0x1aa3a0c4cc5438000020c5086e9162,0x1380d4e035380d0000025472940b162,
  0xa7054c895c055a000018c72844b162,0x1380d4e035380d0000026470846b162,0xa7054c895c055a00002043016e8562,
  0xa7054c895c055a00001f872804b562,0xa7054c895c055a000011c601b0b562,0x1380d4e035380d0000026870806b562,
  0x1380d4e035380d000001902296c4562,0x2c688b1a22c6880039033151d04b82a,0xaac44e981ca118000011470154b82a,
  0x2c688b1a22c6880039033571304d82a,0x346c2e5423a81a00003085016cd82a,0x2c6428e909d842a02c40e58dd40426a,
  0x1ca81ae2065681002c411561394426a,0x1380d4e035380d0000028851d8480ea,0x1380d4e035380d0000029031d4210ea,
  0x1111d6a0363445000002987085610ea,0x152c454b1152c4a000009862444d0ea,0x1111d6a0363445000002787084650ea,
  0x2c6818ea05d881a02c41b98dd04852a,0x23a8176206c6814000097860194b52a,0x2a8c889d21ab08800004cc0486e552a,
  0x88ea501ada22c0000044c2016e552a,0x1380d4e035380d000003048c154872a,0x252c2a842d846ca000030805394872a,
  0x2c688b1a22c6880039033921316172a,0x1380d4e035380d000001fc40194b72a,0x1380d4e035380d000003088c140d72a,
  0x1380d4e035380d0000020821306572a,0x4aca8294d1a1c400002c471384816a,0x2322a7488ac21a000004ac4646c816a,
  0x1d85076141d850002d030d31385816a,0x2c688b1a22c6880039033d5086e116a,0x23a8806b508b1a0000045462444b16a,
  0x1ca0a72829ca0a202d01e10646c856a,0x23a8806b508b1a0000045062404b56a,0x1380d4e035380d0000027470256980b,
  0xa625650953225801c80e905db1280b,0x2c6118e845d811202c412172915280b,0x2c688b1a22c688003903416a954480b,
  0x42d581175162540000328b6445808b,0x88ea501ada22c0000046c52995808b,0x1a22568895a225a00001b451d86808b,
  0x2b84295909ca42002c41d141db2108b,0x1a22568895a225a00001a072856108b,0x1505c7622254c1000004c462456908b,
  0x1a22568895a225a000024472942508b,0x1a22568895a225a000018472846508b,0xb5442d510b5448000008046416868b,
  0x1111d6a03634450000015406456868b,0x1a22568895a225a000016850196868b,0xa7054c895c055a000016852816168b,
  0x1111d6a03634450000023042416968b,0x1956029d10394a8000008046894468b,0x1380d4e035380d0000023042994468b,
  0x1a22568895a225a0000094401b2568b,0x2322a7488ac21a000004a0464158a8b,0x2c688b1a22c68800390345064558a8b,
  0x1380d4e035380d000002d4501958a8b,0x2c688b1a22c6880039034941d844a8b,0x1111d6a0363445000002c0701425a8b,
  0x1380d4e035380d00000074b4285850b,0x1c54121d881953000004680a995850b,0x23a8176206c6814000098006a95850b,
  0x10a6342175066ca000021c09d86850b,0x1a22568895a225a000016c68196850b,0xa7054c895c055a00001646a816150b,
  0x23a8176206c6814000093860296950b,0x1a22568895a225a000015c6a806550b,0x1380d4e035380d000000d844296870b,
  0x1380d4e035380d00000078b4242170b,0x23a8176206c6814000094042a16170b,0x1c54121d881953000004ac0a856170b,
  0x1380d4e035380d000001a440296970b,0x1d811b18463a11a02c414106895270b,0x1a22568895a225a00002400a942570b,
  0x1380d4e035380d000000dc06a42570b,0x1a22568895a225a00001800a846570b,0x8aa32227486ac0000044052a85814b,
  0x20a5312a64aae0800000006a446814b,0x1380d4e035380d0000024872a42114b,0x2a8c889d21ab08000004cc6a442914b,
  0x1d84280baac60a2000011c72885214b,0x1a22568895a225a00001986a406854b,0x155c054ac14e50000043c70286854b,
  0x1a22568895a225a00000d8602b2154b,0x2c688b1a22c6880039034d6a884454b,0x11b186a8323a42a00001d062a84454b,
  0x2b80a95829ca0a002c41ad31d05282b,0x2c688b1a22c6880039035145d28482b,0x22ec46c6235416000021470244d82b,
  0x185290ac655701a00003080a455826b,0x2568172a06b8814000033050295826b,0x2a84389915aa44a00e405962415226b,
  0x2c611b1846c611a00000c070242526b,0x1564474a8250d12000000051d8480ab,0xd8138ca16845ca00002a031d4210ab,
  0x1111d6a0363445000002cc7085610ab,0x1505c7622254c1000004b862444d0ab,0x1111d6a0363445000002a87084650ab,
  0x25650959425650402d02c54641486ab,0x2322a7488ac21a0000049c0645486ab,0x88ea501ada22c000004885019486ab,
  0x1111d6a0363445000002d45081616ab,0x2c688b1a22c688003903554489446ab,0x1505c7622254c1000004a806440d6ab,
  0x1505c7622254c1000004b042404d6ab,0x1111d6a0363445000002c43014256ab,0x1c055ac1525053000004b45080656ab,
  0x20a53621568654600002dc09d84852b,0xa7054c895c055a00002f468194852b,0x8aa32227486ac0000046060284d52b,
  0xa7054c895c055a00002f868806552b,0x44e9819a9182b600002dc6012a552b,0x23a8176206c6814000098444294872b,
  0x23a8176206c6814000093008856172b,0x23a8176206c6814000093c20256172b,0x25642ae029832a8000020004895272b,
  0x1d80a76029d80a800008a420195272b,0x1380d4e035380d000001b840284d72b,0xa7054c895c055a000031008846572b,
  0x1380d4e035380d000001a820246572b,0x250d116168d423000001004012a572b,0x1c055ac1525053000004446a444816b,
  0x256429590a5642a02d032546429816b,0x1ca11ae0465611802c413570885216b,0x2322a7488ac21a000004486a404856b,
  0x23a8176206c6814000095c70284856b,0x188a90656958438000020006429856b,0x21750213b1ca0a8000020068884456b,
  0x2c688b1a22c6880039035969316980c,0x2b811ae046b811202d00c1b416d280c,0x2c688b1a22c6880039035d09d46b80c,
  0x2c688b1a22c6880039036168156b80c,0x2568872a22b888600008f4b5385808c,0x1a22568895a225a00002cc8e955808c,
  0x2b88895a21ca88802c42118dd46808c,0x2b88895a21ca88802c41bd8dd42908c,0x23a8176206c6814000093461396908c,
  0x1111d6a0363445000001c041d86b08c,0x2a223ad406c688000004484686e508c,0x2540ba428d4a43200000b84296e508c,
  0x2c688b1a22c688003903658c156868c,0x1111d6a0363445000000c805396868c,0x1505c7622254c10000043040196b68c,
  0x2c688b1a22c688003903698c1558a8c,0x1111d6a0363445000000c4053958a8c,0x2870a5418cba8400000300613161a8c,
  0x2c688b1a22c6880039036d4016e5a8c,0x1111d6a03634450000012046a9580cc,0x1a22568895a225a00001f46a85610cc,
  0x1111d6a0363445000001f462a5610cc,0x1111d6a0363445000002046299520cc,0x1a22568895a225a00002506a94250cc,
  0x1a22568895a225a00001886a84650cc,0x1111d6a0363445000001c862a4650cc,0x1111d6a036344500000118442958acc,
  0x1111d6a03634450000030809d421acc,0x1111d6a0363445000001f0602561acc,0x23a0a8e82a3a0a802d0145601952acc,
  0x2c688b1a22c68800390009681425acc,0x1111d6a0363445000001c4602465acc,0x2c688b1a22c688003903718ea45814c,
  0xa7054c895c055a000017c69386814c,0x17158887530650000045042a6e114c,0x2a80bac446c298200000008ea05854c,
  0x2c688b1a22c688003903750a86e154c,0x1380d4e035380d0000016c60286b54c,0x2c688b1a22c688003903796a914b814,
  0x2c688b1a22c6880039037d05d2ab814,0x2c688b1a22c688003903810a96cd814,0x1074c85aa05711a00002a006a6cd814,
  0x2b881ae206b881400008b08ea158254,0x1380d4e035380d0000019860296b254,0x10ae1883a458d1800002000a86e5254,
  0x1162568c16308d600002dcb486e1094,0x88ea501ada22c0000043062994b094,0x23a8176206c6814000096c21d86b094,
  0x1d81176045d811602d02a52296e5094,0x2c6508e941d850402c42998e9148694,0x10acc94a0c3465600002148c8169694,
  0x1505c7622254c10000043c06894b694,0x23a8176206c6814000098804896b694,0x266c8caa140e94000000020196b694,
  0x529c10aac32a5400003288e804d694,0x2c6818ea05d881a02c420d8dd048a94,0x1074c70d4221590000000060194ba94,
  0x2a223ad406c6880000044c0486e5a94,0x2528315384d710800000002016e5a94,0x1a22568895a225a000025c6a99480d4,
  0x1a22568895a225a00002686889690d4,0x1a22568895a225a00001d06a884d0d4,0x1111d6a0363445000001d062a84d0d4,
  0x1d81106b8ac443800001286292a50d4,0x10a6342175066c4000033009d848ad4,0xa7054c895c055a00002f0681948ad4,
  0xa7054c895c055a00002dc688161ad4,0x1111d6a0363445000001cc60284dad4,0x23a8176206c68140000964688065ad4,
  0x1111d6a0363445000001ec6012a5ad4,0x2c688b1a22c688003903858e9298154,0x1380d4e035380d0000017c22a6e1154,
  0xa7054c895c055a00001606a884b154,0x1380d4e035380d0000016062a84b154,0xa7054c895c055a00002d868886b154,
  0x28654b0a62a0e1400002c45026e980d,0x23a8176206c6814000094470246b80d,0x2c688b1a22c6880039038946a6c480d,
  0x23a8176206c6814000095471386808d,0x1d88876221d888802d02414646e808d,0x2a8c889d21ab08000004505286e108d,
  0x1ca88ae2225688802c425d613b2108d,0x2a8c889d21ab08000004944246e908d,0x23a8806b508b1a0000048062446b08d,
  0x1111d6a03634450000009c06442b68d,0x23a8806b508b1a0000047842406b68d,0x2b508a5852885a000000c08e940468d,
  0x23a8176206c681400009608e844468d,0x2c688b1a22c6880039038d613844a8d,0x1111d6a03634450000027052a8580cd,
  0x2046b11aa4a8e8000000006a44680cd,0x1111d6a03634450000025072a4210cd,0x2214b0e544c558a00000006a44290cd,
  0x2b22212b2a505a400001287288520cd,0x1c055ac15250530000043c0a4458acd,0x1111d6a03634450000024c702421acd,
  0x2c60ab182ac60a602d0149624052acd,0x1380d4e035380d000002f88ea05850d,0x1a22568895a225a000019c0a86e150d,
  0x1c055ac15250530000048860286b50d,0x23a8176206c681400009588c246870d,0x1a22568895a225a00002c48c242970d,
  0x2560a7282ab80a602c414d8e805270d,0x1111d6a03634450000017440286b70d,0x2c688b1a22c688003903913026e9815,
  0x2a60cacc42c099200000c872a04b815,0x2c688b1a22c68800390395681b0b815,0x2c688b1a22c688003903997012ab815,
  0x2c6818ea05d881402c40818c2b18255,0x1a30568c15a305801e00fd0a46e8255,0x2a8c889d21ab08000004603286e1095,
  0x1d84276109d842002d02492246e9095,0x2a8c889d21ab080000049072884b095,0x2a8c889d21ab080000048870886b095,
  0x23a8176206c681a02c424d8c1b08695,0x23a8806b508b1a0000047422406b695,0x1ca8172a05ca81a02d02450646c8a95,
  0x23a8806b508b1a0000046c62404ba95,0x1111d6a03634450000025c72a8480d5,0x1a22568895a225a00002047282a10d5,
  0x1a22568895a225a0000120688b210d5,0x1111d6a0363445000001906242a90d5,0x2322a7488ac21a000004406a4048ad5,
  0x2a8c889d21ab0800000434302858ad5,0x2c688b1a22c6880039039d064298ad5,0x23a8176206c68140000968688844ad5,
  0x1380d4e035380d000002f48ea048715,0x2c688b1a22c688003903a18c12a8715,0x1111d6a03634450000016420286b715,
  0x1d881b1a063a81a02c4171093b18265,0x58d142b8620e9000003005026e8265,0x23a1176046c611a00008a870242b265,
  0x2b842ae10ab842202d019d42a6c4265,0x1a22568895a225a00002345296c80a5,0x2a8c889d21ab08000004585086e90a5,
  0x1505c7622254c10000047872940b0a5,0x2a8c889d21ab080000047070846b0a5,0x2568195a065681a00008f8053b086a5,
  0x23a8176206c6814000094c3130686a5,0x23a8176206c68140000974401b0b6a5,0x1111d6a03634450000024830142b6a5,
  0x2a8c889d21ab080000047c50806b6a5,0x23a8176206c68140000948713048aa5,0x155c054ac14e5000004845016c8aa5,
  0x23a8176206c68140000950313058aa5,0x1111d6a03634450000023c70140baa5,0x2989842970c15aa00003084486c4aa5,
  0x1111d6a03634450000025872a4480e5,0x1111d6a03634450000026432a4580e5,0x23a81a0c68294b8000020c5292980e5,
  0x1c055ac152505300000430702448ae5,0x23a8176206c68140000970501298ae5,0x2b062708a8d70200000300708052ae5,
  0x1d2a035310570a400002c4688444ae5,0x2a8c889d21ab08000004b40a96c8525,0x2a8c889d21ab08000004c806a6c8525,
  0x2c688b1a22c688003903a50886e9525,0x2c688b1a22c688003903a92026e9525,0x1a22568895a225a00001586a804b525,
  0x1111d6a03634450000015862a04b525,0x1111d6a0363445000002d868806b525,0x2c688b1a22c688003903ad0532a8725,
  0x1a22568895a225a000023c0a940b725,0x1111d6a03634450000008806a40b725,0x1c055ac15250530000048042a04b725,
  0x1c055ac15250530000045008846b725,0x1c055ac15250530000046c20246b725,0x23a8176206c6814000097c4012ab725]
def q21 : List Nat := []
def q22 : List Nat := []
def q23 : List Nat := []
def q24 : List Nat := []
def q25 : List Nat := []
def q26 : List Nat := []
def q27 : List Nat := [
  0x158c872a22354800000034693b25240,0xa95829ca0aae080000214b4a85c4c0,0x158198d0a6a621200d804131d852ac0,
  0xb5282d4a0b528601e00bdb4a6e1500,0x11958899a0baa0200000008dd2a9500,0x23a508e9423a50002d0191b532a1700,
  0x11ae046b811ae0a00002208ca569700,0x1d811b18463a11202c4055b4b852700,0x2c681b1a06c681002d022db64283419,
  0xd813b1a053b08000000a08c2b0d419,0x23a818ea063a810000090c08bb25419,0x2560a9582a560a202d0225b640884d9,
  0x2c688b1a22c688003903d13280a54d9,0x2c611b1846c611002d02b10a4548ad9,0x4a5a68435194380000a2c302560ad9,
  0x10363ae045ab086000020042408dad9,0xa82b95306b2a04000026cb532a0119,0x872a22b88895a60000128b4b812119,
  0x1ca42ae10a5642000009f0b4b0a0519,0x2c688b1a22c688003903d5b4a803519,0x23a427610ac642202c438d8e808d519,
  0x855c21570855c4000060c053b2560a,0x22e52d09590a500000044b640584ca,0x2b08c94b41ca42000006ac05db204ca,
  0x14ec29ca202ab2000082cb4181c4ca,0x22a19ae1091728200006f0601b254ca,0x2b85095941ca50000008ec064558aca,
  0x15660742325419000004f0b5385810a,0x2109d84276109d40000038b516e010a,0x1170529d82868c600002784686e510a,
  0x2b40cae142b302400006c4b416e050a,0xc61588ba2909c000001480686e550a,0x2154309d3109594000056cb5306070a,
  0x429d61195310d000000c4b5180370a,0x2c4c18c8a9d8882000064c8d1b1814a,0x1982a3131452a36000058c613b2114a,
  0x152235488d52236000005c4246e914a,0x1ca81ae2065681002c42b931d84342a,0x2c4c80a98e162a600006600646cd42a,
  0x2541942b30c685a00000d83016e542a,0x1d11108d7086a54000038431306562a,0x1ca4272909ca42402d017962454326a,
  0x2c642b190ac6420000094c31d0604ea,0x23a0a7602ac60a2000093c62404d4ea,0x1d22209c368853200002e060b56112a,
  0x1a129684a5a1296000089861384d12a,0x23a8175422c05aa00006748dd04852a,0x1c215ac8525213a000067460b06552a,
  0x1ca8172a05ca81a000091c8c154872a,0x332a318569883a00000a004b56072a,0x1c468711a1c4686000077805380d72a,
  0x22a19ad181414b6000051805322572a,0xd0a33428cd0a3400000704646c816a,0x2342946b1086a50000025c31385816a,
  0xd8833620cd883400002043116e016a,0x282a354170172a800008608d121c16a,0x1c429710a5c4290000076c44b81c16a,
  0x2a303162663a504000071409db2140b,0x216152e215850da00000a0b4285c40b,0x16a505a9416a580000658681b2540b,
  0x2074a881765283000000c40a456960b,0x25611958465611202d00a5b6405260b,0xba1462234176220000640091b2560b,
  0x194250cab08b13800007c4442b2560b,0x18d58caa0855ca00000346a856110b,0x182ac09ca5406b200005c0b4285850b,
  0x18a8c2c58828e9000005bc09d82950b,0x204cda62613344600001bc6a806550b,0x86a56a1143315600001a8b510a070b,
  0x2c688b1a22c68800000a340a856170b,0x2c6428e909d842200008b8b4181270b,0x198853156052d4000003cc4680a570b,
  0x2206b06b89421d60000468691b2014b,0x10665acc41a14c0000084404ab25613,0x2568195a065681402d00ddb64098253,
  0x2b84295909ca42002c409509db20253,0x1076142c6508e9200000b4b4281c253,0x276109d84276180000238602b25253,
  0x1aa44ae02a06a9200001ac05db08893,0x1c4458983510e5a00001ecb4121c893,0x1d81176045d811600009fc601b0d893,
  0x266c0a98c285d600007e0b4a858113,0x118c574a80274c000000e46a884d113,0x22e508d70232b60000640b42848713,
  0x22a430ea310b1900000638b4a060713,0x1066541995066540000238b412a0713,0x206552a07542c540000228b42221713,
  0x2260d2e2a18354600001ac0a884d713,0x2c688b1a22c68800000a380682a5713,0xd8988152ec2c24000062860ab21153,
  0x2868c353111a1c0000013c6a4229153,0x1314c62950529ca00003d46242a9153,0x107610ab30b815400002a831d0a142b,
  0x18a8c62a318a8c600000f06a404d42b,0x2c688b1a22c68800000a3030256162b,0x3a540e9503a54a000037446408d62b,
  0x20559a8b11380d6000039c3110a562b,0x2c642b190ac642002d01550a455826b,0x1181d82a2cb5442006c3c13015588ab,
  0x202ab1117517448000048445d2a012b,0xa82b95306b2a02000050c41d2a112b,0x2b10a62544529ca00006006112a512b,
  0xa163113351a1c6000053409d84852b,0x1112b88874ba84200006fc05d2a052b,0xc5438a86697100000058809d22152b,
  0x18aa162a858aa10000058868180d52b,0x2b81160a94570a200006fc60284d52b,0x2a621a9886a6214000059468122552b,
  0x2234356064bb10800000006012a552b,0x250ca0cc550a63a000041004a56072b,0x110e53540ea858400007cc44280d72b,
  0x1c35086b08b42ca00006ac40284d72b,0x222e888ba222e8200004e009122572b,0x454b54b122a19600007fc44222572b,
  0xca1a8833698832000089040a06572b,0x570a2e542029d600006f04012a572b,0x2b08c62950235ca000008846429816b,
  0x3a620e9883a624000051844a81c16b,0x28662a198a86624000073840a85c16b,0x295950d0d854c200005d4b4b0a1614,
  0x2b850ae142b850202d0379b4a843614,0x1076142c6508e92000035cb426e0254,0x2b881ae206b881202d01a50a86e5254,
  0x2b881ae206b881a02d0251b416c8894,0x1850d06275306520000080b4b058894,0x2c688b1a22c688003903d90686cd894,
  0x1d881b1a063a81a02c400109d848ad4,0x1406b80a742acca000078405d2a0ad4,0x206554cca0a15c4000074c09d221ad4,
  0x42ea10ba842ea4000074c68180dad4,0x102ec8a864454b0000078460284dad4,0x14ac852b214ac880000888681225ad4,
  0x22a198a8662a194000072860a065ad4,0x3a8c1622c468d6000084c6012a5ad4,0x1a129684a5a1296000089468b829154,
  0x29423a508e9423800000700a46e940d,0x282e2a0b8a82e2600007f0093b2160d,0x194254c894a625801c80ad8c1b1260d,
  0xb5448686a8711400000d4053b1888d,0x19a841616a871160000068611b0388d,0x2029d06b51406b200007fc681b204cd,
  0x454b6a885172860000774602b214cd,0x10a5c68d10b42c000000886240a94cd,0x350d519a2a2c4400000940a885c4cd,
  0x354c40bb1aa44600003c0464098acd,0x172a06b88195a80000218624052acd,0x1560ca0b89c0a94000088c09181cacd,
  0x2505341ca4c5588000000044281cacd,0x2560a2e2a19505400005a040285cacd,0x13829684365650a000053069382910d,
  0x3855654a1035ca00001b00a86e150d,0x1c2a82a50c1ae2a000003c6a884350d,0x234298d0a63429a00007d809382970d,
  0x1d811b18463a11202c41598e805270d,0x29813a604e9813800002043026e9425,0x2ae174151380d200002543130a9625,
  0x1836205ca8d8c2a00000b004bb12625,0x2a2e0850add8426000011444ab03625,0x1072941ca50729a0000210093b18265,
  0x20aca82b2a0aca600004e0681b084e5,0x1a22c0d19519588000088004ab184e5,0x56a14c1b195050000040c311098ae5,
  0xd813813a6c2986000089409121cae5,0x287116a520c42b200007a844221cae5,0x142c51542e88994000049840a05cae5,
  0x19a22899a133054000080c40129cae5,0x211538454e11536000025440a6e9125,0x546362c45474860000828093229725,
  0x1982a8ea20c0d56000064c40b0a9725,0xa70546561d21420000068468283725]
def q28 : List Nat := [
  0x158c872a22354800000030693b25240,0x1a32845ca0b528a01c807945db0b880,0xa8e82a3a0a8e86000038829db214c0,
  0x1195868d80c7508000018cb4a85c4c0,0xb5282d4a0b528801e0089b4a6e1500,0x1a36045d80b560401c80b58dd2a9500,
  0x1ca50ae1425650000008c8b532a1700,0x1d85076141d850000008d08ca569700,0x2c681b1a06c681002d01d9b6408b419,
  0x5853b1a053b08000000a88cab05419,0x22a0b54464b95080000400283b25419,0x2c688b1a22c688003903dd213b05899,
  0x2560a9582a560a202d00d9b642120d9,0x21a834c584a8e82000038c40ab250d9,0x2888b1156652d080000358202b254d9,
  0xca1a41c36234320000a2c10a560ad9,0x11163ae045ab08600001e8424285ad9,0x23a8176206c68140000a10b432a0519,
  0x2b842ae10ab842202d0341b4280b519,0x2c688b1a22c688003903e18e8285519,0x88ab54386951860000198293b20159,
  0xc4e86a9111625a00006f8b646c140a,0x2888b1156652d0a00006f88ddb0140a,0x198852d58022ec600005a8b4385c40a,
  0x2c60a8c545d284a00007248d1b0560a,0xa625443b0531380000580443b2560a,0x2568172a06b881802c41c545db200ca,
  0x2a05c1632a3a814000000041db210ca,0x8ae24c8941563000000a46245690ca,0x1c05570155c05580000140b5181c0ca,
  0x1422b508ad422b600004fc611b250ca,0x2c08bb0b42c6420000069cb640584ca,0x2c650b1942c650000009cc11d8294ca,
  0x22a0b0e9519b0260000564b4181c4ca,0x565480baac099a0000000601b254ca,0x1d811b18463a11400009bc624541aca,
  0x1915409d85094b0000054cb4385850a,0x2b40cae142b302400006c8b416e050a,0xb0a52c294b0a56000014cb5306070a,
  0x23a1176046c611400009b8b5380170a,0x2b811ae046b811400009b48e854170a,0x15119a222dca42600005a88d1b1814a,
  0x1762a842c8ad420000540613b2114a,0x23a888c8563541600006e44246e914a,0x23a0a8e82a3a0a6000090411d84b42a,
  0x2b190a3a42761a00003ac4246c526a,0x142e864550a7056000008c11d2214ea,0x2888b1156652d0a000073c8dd20152a,
  0x2540baa10d032ba00001642016e552a,0x872a0e156c2838000035c20356172a,0x5313a83310761400006648d120572a,
  0x151195446551192000074844322572a,0x2888b1156652d0a00007d021306572a,0x550b82a66c650800007648d121c16a,
  0xc4e86a9111625a00006c8b64281613,0x2888b1156652d0a00007dc281b25613,0x2c642b190ac642802d00b5b64098253,
  0x295909ca42ae180000140b4281c253,0x276109d842761800002b8602b25253,0x2c6118e845d811202c41d521db01893,
  0x1ca0aae02a560a002c435911d229893,0x1162c621a83529200002dcb4121c893,0xc41d31074c41d40000418b4a060713,
  0xc4e86a9111625a0000690b412a0713,0x102e540d71032b60000514b4a801713,0x216a84cd10a0e58000077cb42221713,
  0x1a80d354603354600001d42a8845713,0x11625acc41a14c000001c42a8065713,0x550b82a66c6508000069c60ab21153,
  0xd0d434350d0d4a00001406a4229153,0x142c5a9981942c400005a86242a9153,0x889d7152152c4400004202a885c153,
  0x222e855910b4256000018411d2a142b,0x2b80a95829ca0a000009c42a454162b,0x2c688b1a22c68800000a3c10a56162b,
  0x545caca110acc200002d846428562b,0xca9855911a10d400003c41112a562b,0x2c642b190ac642002d005111d81226b,
  0x290d460ca858998000005020155c8ab,0x2888b1156652d0a00006d829d06052b,0x23a508e9423a50600009dc29d80152b,
  0x108cd88d0cb528a00005d821d0a152b,0x2a621a9886a6214000059868122552b,0x2234355884b528600000006012a552b,
  0x296220cc56214b000001bc28156072b,0x4a5a883369883000001ac20256172b,0x1886a621a9886a400005ac29180572b,
  0x550b82a66c6508000077844a80572b,0x550b82a66c6508000079844222572b,0x2888b1156652d0a00007c840a06572b,
  0x550b82a66c650800007902110a572b,0xc54354331aa21a00006d44012a572b,0x3a540e9503a54a00000dc46429816b,
  0x550b82a66c6508000077029181c16b,0x3a620e9883a624000051c44a81c16b,0x550b82a66c6508000071440a85c16b,
  0x2109d31075085d80000064b426e140c,0x2888b1156652d0a000072c8dd0a940c,0x350d419959885800002d4b530a160c,
  0x2c688b1a22c688003903e58c256960c,0x23a427610ac642400008ccb4385260c,0x266c94b0ab0a1400001d4b5305888c,
  0x23a428e90a3a42002d030960356988c,0x2c688b1a22c688003903e94686c588c,0x18d570aa0855ca00000506a85610cc,
  0x1915411565094b20000488b428584cc,0x17158caa2a05c200001c06a88454cc,0x2521a0e2a510e5a000066045d0a0acc,
  0x286b0a1ac286b8000048c41d0a1acc,0xb16281334585360000418602561acc,0x2888b1156652d0a000076c691805acc,
  0x550b82a66c650800007886110a5acc,0x2888b1156652d0a000077069382914c,0x216a84cd10a0e5800006b8b432a1614,
  0x2c688b1a22c688003903edb4284b614,0x23a428e90a3a42002d00d1b426e0254,0x216a84cd10a0e5800006b0b4a8580d4,
  0x2888b1156652d0a00006e429d8290d4,0xca836858518e88000000029d060ad4,0x108cd8454c27296000057029d801ad4,
  0x550b82a66c6508000071c21d0a1ad4,0x550b82a66c6508000070860a845ad4,0x2888b1156652d0a00007b0681225ad4,
  0x21a134c4a4a9582000000060a065ad4,0x2142b4ec04a760400000006012a5ad4,0xc68568d8110ec800000842a86e1154,
  0x108e994a0c17628000006c6a884b154,0x550b82a66c65080000734683b2140d,0x872a21ca8872aa000039c8c1b1260d,
  0x1066cb0b09d0a1400001e8443b1888d,0x18a8c063aaa701800001dc613b0188d,0x8762ad4041ad4200004a8691b200cd,
  0x2888b1156652d0a0000750681b204cd,0x550b82a66c650800006ec602b214cd,0x10a5c68d10b42c000000906240a94cd,
  0xd61435850d614800003ac464098acd,0xb162a0b88566240000060624052acd,0xd0e234388d0e2000006e444281cacd,
  0x2560a2e2a19505400005a440285cacd,0x2888b1156652d0a000076068382950d,0x1b1a06c681b1a8000020c8e805270d,
  0x2c6888ea21d888400009d810a6e9425,0x287118550dca0a200003d8681b0b425,0x23a0a8e82a3a0a000009c8293b01625,
  0x118e8ad111a225800000a81132a9625,0x2c688b1a22c688003903f1442b0b625,0x2c4438d115d444800e40291286d2265,
  0x1ca0a72829ca0a402d004d603b12265,0x2c443b110ec443800004ac291b180e5,0x23a427610ac642a02c400944ab180e5,
  0xc4c56a981162c0000040846829c0e5,0xa8c54e83290a3a00003a8281b184e5,0x1d85076141d850600009e460ab014e5,
  0x214c54e980a62ca00000842a805c4e5,0xd6a04c1b1950500000408111298ae5,0x550b82a66c6508000079c44221cae5,
  0x298986a884c153a000061440a05cae5,0x550b82a66c6508000079421109cae5,0xc4e86a9111625a000073440129cae5,
  0x1ca8872a21ca88a02d02f52a86c1525,0x216a84cd10a0e5800006f86032a9525,0x216a84cd10a0e58000072c2026e9525,
  0x1380da54618354000000586a804b525,0x216a84cd10a0e5800007842130a9725,0x2c688b1a22c688003903f546808b725]
def q29 : List Nat := [
  0x2b88895a21ca88002c40456a456b240,0x254c171506b501400e401d52a6e5240,0x2c4c16a5053b01a00d8021693b25240,
  0x2b88895a21ca88002c40f545db0b880,0x2b88895a21ca88000008d872954b880,0x2b88895a21ca88002c415131d46b880,
  0x18a8c60ca98951400001005296cd880,0x19115222743465a000036070a561ac0,0x298c270d08d7022000002031d852ac0,
  0xbaa0a998152e0000000546a444dac0,0x254589516254580000017c70a465ac0,0x23a508e9423a50802d00b1b4a6e1500,
  0x2b850ae142b850600000c46a994b500,0x1ca50ae1425650602c418d29d86b500,0xa8e852b2294e0200002102a96e5500,
  0x1ca50ae1425650002c41818ca569700,0x1d85076141d850602d0129293969700,0x2568872a22b888802c413146a94b700,
  0x25458711a2b460200000f844a96b700,0x1336054c6142e84000006c8ea44d700,0x1d85076141d850802d016532a6e1540,
  0x1d85076141d850802d01092a46e9540,0x1d85076141d850802d006572a84b540,0x11ae0a9c20c5580000034c70a86b540,
  0x2c650b1942c650602d01cdb6408b419,0x2c681b1a06c681002d02712a416b419,0x1434316344baa0600003ec30296b419,
  0x2981395a05ab08000003608c2b0d419,0xd42315c45d888a00003080a454ba19,0x1094b7150623588000039850294ba19,
  0x2568872a22b888002c431d8ca544a19,0x2568872a22b888002c43b1293944a19,0x23a8876222c688400009983130a5a19,
  0x21ac261196c2136006c3b1313168899,0xa82b94346b460400001e832a5600d9,0x2c688b1a22c688003903f92a45680d9,
  0x290a3a2346b508000002e450a9680d9,0x1162c458b1162c801e00d5b642120d9,0x2560a9582a560a202d012d3289520d9,
  0x2c688b1a22c688003903fd52a2250d9,0x2c688b1a22c6880039040140ab250d9,0x2850bb1a06a858a000023450a160ad9,
  0x18ab813a53328a0000198302560ad9,0x14a5815a32b3024000005440a944ad9,0xd61435850d6148000019042408dad9,
  0x2c688b1a22c688003904058ca168519,0x2560a9582a560a200009ac0a894b519,0x22a43705469898200000c08e808d519,
  0x5853b0264b560a0000020293b20159,0x2c688b1a22c688003904090a422b559,0x2521a62546c4c8a006c2918ea204559,
  0x1194345c151ac48000056446416b60a,0x171506b5019536000061006456b60a,0x3a6208bb0189d00138111b5384460a,
  0x2c6118e845d811402c429d8e954460a,0x1ca4272909ca42400009d4053b2560a,0xd0e21614dd40ca00003e0713161a0a,
  0x2c6428e909d842a02c42298dd444a0a,0x84ec2158c851d400005e45016e5a0a,0x256429590a5642a02d01c1b644580ca,
  0x19154225683561a00008005299580ca,0x23a1176046c611402c41c945db200ca,0x1d850b19423a50000006547295600ca,
  0x1d811b18463a11402c426151d8680ca,0x2568172a06b881802c425541db210ca,0x15660a222dca11200007307285610ca,
  0x8a9c4cd1014ec200005246245690ca,0x19154225683561a000081c7284650ca,0x1d08c74231d08ca00001ec464158aca,
  0x29684a5a1296844000019c064558aca,0x19115222743465a000036c501958aca,0x1405d50175405da000035051d060aca,
  0x19115222743465a0000328701560aca,0x1405d50175405da000036041d844aca,0x2221d88876221d000003348e915850a,
  0x2b811ae046b811402d0219b416e050a,0x1ca50ae1425650002c42358dd06850a,0x19115222743465a000038c60196b50a,
  0x19154225683561a00007e80686e550a,0x23a508e9423a50002d0275b5306070a,0x2221d88876221d0000033c8c156870a,
  0x1ca4272909ca424000099005396870a,0x19154225683561a000080840196b70a,0x2540b9502e540b6000017c5296e014a,
  0x226458991626458000036071386814a,0x235ca5070d09c000000204646e814a,0x14a0b8454ea8432000009c5286e114a,
  0x19a220a52e86542000009c613b2114a,0x1506306a8ea223600000544246e914a,0x2b054ac152b0548000023462446b14a,
  0x2565072942b850002c42158c1b1854a,0x1d85076141d850002d02310646e854a,0xb12a062ad846ca00005f062406b54a,
  0x1c15170a15ca0a200007940646cd42a,0x19154225683561a00008043016e542a,0x1ae2b102dd0546000039831316162a,
  0xab1865415510b8000067c46414b62a,0x282e280d69832aa000082006454b62a,0xb50505a958855800003c050194b62a,
  0x332a2254d9a84a00000bc31306562a,0x13941702a65419600000c071316026a,0xcad00a9719a222000002061394426a,
  0xd81331854ba140000029031d4600ea,0x18ab60c54b5448000010051d2210ea,0x445d70d08c6a86000079462444d0ea,
  0x1031d7023626456000067c60194b52a,0x2221d88876221d000003ac40194b72a,0x2c611a8c6290a38000006c05322572a,
  0x226458991626458000039431385816a,0x1d10a8a90e829c6000005471322116a,0xb50505a9588558000036462444b16a,
  0x2c0998c2a5d0a1000004a03016e056a,0x118c5ae028a9582000045462404b56a,0x1ca50ae1425650602c423909db2140b,
  0x2b08c9422dc08da000069872a16140b,0xaae060a941563400007e86a416940b,0x2c688a8b12911aa00000c46a994440b,
  0xb0a506355850d600003c47290a540b,0x23a1176046c611a02c42ed681b2540b,0x19885213943315200003240a456960b,
  0x19885213943315200003a850296960b,0xb1152c454b11580000008b6405260b,0xb56060ab01b1a800000bc46a94460b,
  0x1942521c54388d400003b452a06560b,0xb50505a958855800003a8442b2560b,0x2831309994b0ac2000014851d0a1a0b,
  0x8aa32227486ac000007f8702561a0b,0xaa23642b03315400007b4702465a0b,0x183541598931296000014852915888b,
  0x19885213943315200003b051d06888b,0x290d4a216ab4210000022c70156888b,0x2b811ae046b811202d03d562954488b,
  0x1942521c54388d4000031cb4285850b,0x19154225683561a00007f80a995850b,0x872a6455054e1800007b406a95850b,
  0x171580a753065000007fc6a916050b,0x10a6342175066ca000022c09d86850b,0x142c550b1542c5200003cc68196850b,
  0x54e1a222dc350800007506a816150b,0x2221d88876221d000003a860296950b,0x1942521c54388d400003a86a806550b,
  0x435a8852d1744000006986290a550b,0x220cd8833620cd60000320b4246070b,0x2b22294869c22a2000074046a16070b,
  0x8aa32227486ac0000081844296870b,0xb50505a958855800003a042a16170b,0x11a1c62c2a3a81a00000000a856170b,
  0xd70232b08b942a000080440296970b,0x1d062b016a306a8000035406895270b,0x1162c60caa30a9400000000a846570b,
  0xb0a506355850d600003c04680a570b,0xb0a506355850d600003bc4290a570b,0x1942521c54388d4000036852a85814b,
  0x1942521c54388d4000037072a46014b,0x1a22c688b1a22c800001986a446814b,0x1ca0a8456ab8422000022072885214b,
  0x1942521c54388d4000038872a06054b,0x1942521c54388d4000039c7290a054b,0x1942521c54388d40000330681b2054b,
  0x1942521c54388d400003246a406854b,0x8aa32227486ac000007f470286854b,0x282e280d69832aa00007fc7280a154b,
  0x1330554b114343000000e4602b2154b,0xbaa060d885463800007e86240a954b,0xd8d060ab0474a000001d06a884454b,
  0x2b811ae046b811202d03c562a84454b,0x2c6118e845d811a02c427d31d0a142b,0x1ca50ae1425650602c42a929d84442b,
  0x1d8814e036885a600004546a404d42b,0x1405d50175405da000039870284d42b,0x19115222743465a00003a070a06542b,
  0x282e280d69832aa00007f030256162b,0x2c6428e909d842400008e430195262b,0x1ca42ae10a5642602c43b544a94462b,
  0x171580a753065000008200a444d62b,0x1ca1105a94b12a0000069450284d62b,0x11ac435852a05ca000036046408d62b,
  0x8aa32227486ac000007e030246562b,0x295909ca42ae1000003080a455826b,0x2568172a06b8814000039850295826b,
  0x2a644ac88ac0d16000000051d0a026b,0x2b881ae206b881400008dc70256026b,0x22a436a116a644000e402562415226b,
  0xb54482b2aa621000000d83015588ab,0x2c688b1a22c6880039040d45d2048ab,0x1ca88ae222568800000a2028195852b,
  0x19154225683561a00007e404a95852b,0xc42b42176a2c46000014429d06052b,0x2b881ae206b881a0000a0809d22152b,
  0x1195845ca11ae0a000065460a16152b,0x1405d50175405da000038860284d52b,0x2c6818ea05d881a02c42fd68122552b,
  0x5662ae20583156000052444a16072b,0x19115222743465a000033c28156072b,0x19115222743465a000033804a56072b,
  0x1405d50175405da000039c40284d72b,0x1d80ab182a3a0aa02c43c944222572b,0x146454e9115843200004d440a06572b,
  0x2829ca0a72829c2000019c2a445816b,0x1942521c54388d4000037450a85816b,0x1942521c54388d4000037c70a46016b,
  0x3a6221a95a161200006542a405856b,0x19115222743465a000033470a06056b,0x455946b82222b2000021070222156b,
  0x21750283b1ca0a800001e860a84456b,0x285d40c76141d60000144b426e140c,0x2565072942b850602c42218dd0a940c,
  0x1405d50175405da000033809d86b40c,0x108cd41d310b0ba000055c0a96e540c,0x8b132235487544000066806a6e540c,
  0x23a8876222c688400009ecb530a160c,0x183540a1acc09d200001b08c256960c,0x1c3421614cb0ac600001b009396960c,
  0x2b842ae10ab842400008c48e915260c,0x8aa32227486ac0000081444296b60c,0x23a1176046c611202c40c98dd052a0c,
  0x2c688b1a22c68800390411693065a0c,0xd61481a34172a200006544426e5a0c,0x1ad40ca94286ba0138139b5305888c,
  0x23a428e90a3a42002d02f961316988c,0x1ca88ae222568800000a1c41d06b88c,0xb11581d2822ec6000065446a9580cc,
  0x13829558854a19a00005546a95600cc,0x2a2c416266314a6000063c6a85610cc,0x29518a1a32b8420000055c62a5610cc,
  0x23a42a0c69d80a200001446299520cc,0x2b88195a05ca81802c40056a84650cc,0x190ac223a835298000066862a4650cc,
  0x220cd8833620cd60000390442958acc,0x1405d50175405da000034009d460acc,0x156607485250caa000000045d0a0acc,
  0x1405d50175405da000032841d0a1acc,0x19115222743465a0000350602561acc,0x19115222743465a0000364601952acc,
  0x220cd8833620cd60000380602465acc,0x2c443a988698d0000000008ea45814c,0x2c40b40d8e2a436000009c46a6e014c,
  0x1b1a82a2d3a44a000019469386814c,0x158435610d58432000017c42a6e114c,0x2c688b1a22c688003904158ea05854c,
  0x2a858ad032c2c2200000008e909854c,0x2029d0a565505c2000063c0a96e054c,0x2c688b1a22c6880039041906a6e054c,
  0x2c443a988698d0000005540a86e154c,0x19115222743465a000035860286b54c,0x150cc8684c2665200003108ca169614,
  0x1405d50175405da0000320b4284b614,0x171580a753065000007f00a994b614,0x19154225683561a00007e006a94b614,
  0x266c8c8a940e94000000028196b614,0x1ca88ae222568800000a1804a96b614,0xb8150547582a5000003888ea04d614,
  0xb8150547582a5000003988e908d614,0x220cd8833620cd600003a409d84ba14,0x1074c70d0a21590000000068194ba14,
  0x2528354384d710800000002816e5a14,0x19154225683561a00007ec04a6e5a14,0x2b881ae206b881400008bc8ea158254,
  0x23a428e90a3a42002d0099b426e0254,0x2c6818ea05d881a02c40a98dd0a8254,0x185610a3a6c099200003ec60296b254,
  0x10ae1883a458d1800001e80a86e5254,0x2b850ae142b850202d03ed62914b894,0x1d888b1a223a88a02c437d05d22b894,
  0x1846c318a828e9a00002900686cd894,0xa81d50b160655a0000078b4a8580d4,0x2c688b1a22c6880039000d2a99580d4,
  0x2c688b1a22c6880039041d29d8680d4,0x2322aa1331d850400005bc60a9690d4,0x23638c5454748a00004a06a884d0d4,
  0x8aa32227486ac0000080462a84d0d4,0x2b81195845ca11802c43f16a92250d4,0x2c213a846696a020000000281958ad4,
  0x19115222743465a000038404a958ad4,0x220cd8833620cd6000034829d060ad4,0x2c4c1a998298134000019c09d221ad4,
  0x1405d50175405da000037060284dad4,0x220cd8833620cd60000364681225ad4,0x19115222743465a000038060a065ad4,
  0x1942521c54388d400003602a96e0154,0xaa232a88caa23000001942a86e1154,0x22645899162645800003546a884b154,
  0x1460d51835460d4000037862a84b154,0x1460d51835460d4000037460a86b154,0xba14aca10354c600005240a46e940d,
  0x1ad40654c1715000005f06a406b40d,0x2c2c28cd09d302800007c870286b40d,0x2c688b1a22c68800390421093b2160d,
  0xb42c688b1162ca01c80858c1b1260d,0xb8a8053b1832a200006100a446b60d,0x2b40ca5c0a8899400005644640ab60d,
  0x2c681b1a06c68160000a1c8ea44460d,0x18a623284c2acc000002b47130a1a0d,0x8aa32227486ac000008005026e1a0d,
  0x1ca1172845ca11202d01010646d2a0d,0x23a1176046c611202c43e1693844a0d,0x2c688b1a22c68800390425053b1888d,
  0x2c688b1a22c6880039042971306888d,0x2c688b1a22c6880039042d5016e888d,0x2c688b1a22c688003904314686c488d,
  0x2c688b1a22c688003904354296c488d,0x19b0222a8c3a54800005e452a8580cd,0x8aa32227486ac000007e872a4600cd,
  0x1d88176205d881802d036d6a44680cd,0x1d811b18463a11202c40617288520cd,0x282d4a0b5282d4600002340a4458acd,
  0xb0a506355850d60000364464098acd,0x220cd8833620cd60000370702460acd,0x1406b6a0a614e800000000624052acd,
  0x22a434e884cad0600000008ea05850d,0x2221d88876221d000003a08e909850d,0x446b4252ea223600007300a96e050d,
  0x8aa32227486ac0000081c06a6e050d,0x204e9519a0a82ba00006540a86e150d,0x1086b710a622e80000000060286b50d,
  0x1ca5072941ca50a00009f88c246870d,0x1d811b18463a11202c41618e805270d,0x1405d50175405da00003a040286b70d,
  0x19115222743465a00003242a406b615,0x2c688b1a22c688003904393026e1a15,0x52a321d899425600006546a404ba15,
  0x1ca88ae222568800000a2470284ba15,0x2c6818ea05d881402c40cd8c2b18255,0x1ca8172a05ca81a02d01050a46e8255,
  0x2c642b190ac642602d01a16240ab255,0x2c688b1a22c6880039043d3016e8895,0x2a60cacc0ac099200000c472804b895,
  0x2c688b1a22c68800390441601b0b895,0x2c688b1a22c688602d03bd70122b895,0x8aa32227486ac000007f070a8680d5,
  0x13a21b132058536000021072a2210d5,0x2c688b1a22c6880039044560ab210d5,0x2c688b1a22c688003904496a42290d5,
  0x266c099b0266c600001982a4058ad5,0x220cd8833620cd60000344302858ad5,0x19115222743465a000032c70a060ad5,
  0x1c54186b42a06300000220702221ad5,0x1c54806b52b0620000009c60a844ad5,0x2a0cc14c4d0665600001b08ca068715,
  0x2b81195845ca11602c44418c2229715,0x29813a604e9813800000c43026e9425,0xb8150547582a5000003c472a04b425,
  0x2b421a5c42888b0000065472908b425,0xb50505a958855800003ac681b0b425,0x19115222743465a000039c70a06b425,
  0x1d85076141d850602d02a12a96c4425,0x2870ab0a0ea05c400000c43130a9625,0xb50505a958855800003c452908b625,
  0x1ca42ae10a5642602c441d442b0b625,0x19115222743465a000038850a06b625,0x1ca88ae222568800000a2830246b625,
  0x58ca22b8a10ea000000d83016d2a25,0x220cd8833620cd6000039c70244ba25,0xc4e8099b1982a0000030844a6c4a25,
  0x1d881b1a063a81a02c415d093b18265,0x1d881b1a063a81402c411d7130a8265,0x10b19423a50761a00002e45026e8265,
  0x2b842ae10ab842202d019542a6c4265,0x8aa32227486ac000007ec32a4580e5,0x3855159504a53a000030844ab180e5,
  0x1c055ac1525053200007e870a4680e5,0x2560a9582a560aa02d013d7292120e5,0x19115222743465a000037050a058ae5,
  0x1d22274889d22220000190701212ae5,0x1d2a034350570a4000017c60a444ae5,0x19154225683561a00007f02816e8525,
  0x222e84c1b0c62a600007e804a6e8525,0x1460d51835460d400003c86a804b525,0x2221d88876221d000003b862a04b525,
  0x1405d50175405da00003c462908b525,0x1ca8155c228463a000036068122b525,0x1c35015386888b000007dc60a06b525,
  0x290e208cad5644200001b0293068725,0x1d81176045d811602d03cd093229725,0x2a8c8ad112c21a600004d442a04b725,
  0x1460d51835460d400003ac46808b725,0x1460d51835460d400003d042908b725,0x10ae1729422a0b600000f844222b725,
  0x19115222743465a000039840a06b725]
def q30 : List Nat := [
  0x285d813353305800002645299580ca,0x1d850b19423a50000007107291604ca,0x108cd11175a225400007c87280654ca,
  0x256427290ab84240000710501958aca,0x1066510b55a10d20000264711160aca,0x270d80a753065000007c860196b50a,
  0x1066510b55a10d2000021c3119580ea,0x285d8133533058000021c7113600ea,0x1066510b55a10d2000022c3019584ea,
  0x285d8133533058000022c7013604ea,0x270d80a753065000007d432a161613,0x270d80a753065000007d8302969613,
  0x108cd11175a225400007d8702361a13,0x285d813353305800001a470284da13,0xd423419b19115400005b47012a5a13,
  0x285d813353305800002c406a948713,0x270d80a753065000006f80a9360713,0x1066510b55a10d200001a0281968713,
  0x26650999426652000017422a161713,0x1066510b55a10d200001a4202969713,0x270d80a7530650000072c0a884d713,
  0x2665099942665200001682a8065713,0x26650999426652000017822a065713,0x2665099942665200001702290a5713,
  0x270d80a753065000007840682a5713,0x26650999426652000024c72a848153,0xc55885a16b111800006e432a858153,
  0x226680e2350ae1000007247292a0153,0x108cd11175a2254000075c7282a1153,0x108cd11175a225400007d450236162b,
  0x1085d42175085d8000017450284d62b,0x1066510b55a10d200001dc3110a562b,0x141590a52d9544400004885012a562b,
  0x1085d42175085d8000024468194852b,0x270d80a753065000006f428195852b,0x1085d42175085d8000018468136052b,
  0x1085d42175085d8000017860284d52b,0x1181d8a90cb528000006906012a552b,0x1085d42175085d8000025009194872b,
  0x1085d42175085d8000024c44294872b,0x1066510b55a10d200001c829116072b,0xb162b13059815200006e444236072b,
  0x1066510b55a10d200001e82110a572b,0x1066510b55a10d2000027c7112a016b,0x1066510b55a10d200002c470284856b,
  0x22a4342b84bb10800006387012a056b,0x1085d42175085d8000025c09196b60c,0x270d80a7530650000075c44296b60c,
  0x285d8133533058000027c46a9580cc,0x2665099942665200002a46919680cc,0x270d80a753065000006c40a99584cc,
  0x18a5432b082b192000063806a9584cc,0x270d80a753065000006a46a91604cc,0x2665099942665200002d06819684cc,
  0x35618454d074c0000048862a1614cc,0xd09c85314286b000005b46029694cc,0x16a5303a98a544000069062a0654cc,
  0x2665099942665200002386290a54cc,0x1085d42175085d80000258091958acc,0x1886a0ac65460d40000724442958acc,
  0x1066510b55a10d20000258691160acc,0x1085d42175085d8000026c6110a5acc,0x108cd11175a2254000078460286b54c,
  0x270d80a753065000006d028196b614,0x2665099942665200002546a99480d4,0x26650999426652000018c2a99580d4,
  0x285d8133533058000018c6a93600d4,0x285d813353305800001f86a83610d4,0x285d813353305800001dc62a3610d4,
  0x285d813353305800002006a884d0d4,0x285d813353305800001e862a84d0d4,0x26650999426652000026c6292a50d4,
  0x270d80a753065000006bc681948ad4,0x2c213a9c069898a0000000281958ad4,0x1085d42175085d8000017060284dad4,
  0x1085d42175085d800002386012a5ad4,0x285d813353305800001c852a8580cd,0x108cd11175a225400006f472a0604cd,
  0x1414b0a5659560200000007290a04cd,0x285d813353305800001a07028684cd,0x108cd11175a225400006d07280a14cd,
  0x1085d42175085d8000018c7110a0acd,0x1085d42175085d8000016860286b50d,0x26650999426652000025072a8480d5,
  0x2665099942665200002587292a00d5,0x26650999426652000025c7282a10d5,0x108cd11175a225400006f8302858ad5,
  0x108cd11175a225400006c47012a0ad5,0x108cd11175a2254000072c20286b715,0x1066510b55a10d200001f83110ab625,
  0x285d813353305800002585292980e5,0x1085d42175085d800002a47112a80e5,0x26650999426652000024472a0484e5,
  0x108cd11175a225400006bc7290884e5,0x26650999426652000018432a0584e5,0x1085d42175085d800002d07012a84e5,
  0x1085d42175085d80000254711088ae5,0x1066510b55a10d2000018c311098ae5,0x108cd11175a225400006a4501298ae5,
  0x1066510b55a10d200002002110ab725]
def q31 : List Nat := []
def q32 : List Nat := [
  0x1ca88ae2225688602c40b945db0b880,0x23a508e9423a50802d00edb4a6e1500,0x2b85095941ca50802c40ad8dd2a9500,
  0x254582e541c2a8400001246ab84d500,0x1ca50ae1425650002c41858ca569700,0x1d850b19423a50a00008ac46b2a5700,
  0x2c681b1a06c681002d01ddb6408b419,0x2568172a06b881002c41e58c2b0d419,0x1d88176205d881002d03350a454ba19,
  0x2568872a22b888002c43218ca544a19,0x2c688b1a22c6880039044db4a8044d9,0x2568195a065681a00009e8202b254d9,
  0x465511954465520000230b4280b519,0x2c60a8e829d80a200009a80ab80d519,0x2c642b190ac64280000a5c22b0a5519,
  0xc42b42565aa60a000003c52b2a0159,0x85632158c8563400003785016e5a0a,0x133283508ec099a000056845db200ca,
  0x155c05570155c200004d051d8680ca,0x855c21570855c2000052851d8290ca,0x2540b9594252c2400007bcb640584ca,
  0x1d40cb19423342400006a005db204ca,0x1d08c74c41d842000006b8b416e050a,0x1c08dacc425642000006c08dd06850a,
  0x1d842b190a3a424000098c06b56070a,0x1d85076141d850000008f08c156870a,0xc685444ac354ca00000f852b85814a,
  0x2c4c18c8a9d888200006508d1b1814a,0x2941c08d710a5c0000003c4646e814a,0x23a118d116314a600007040646cd42a,
  0x195446551195442000023006454b62a,0x2066a0e5459a84a000089471180d0ea,0x152c40ac66054b0000087071084d0ea,
  0x1d5012ea8046552000005421d8444ea,0x1c15180a76b80a2000087470180d4ea,0x571115c445711200004bc05d80b52a,
  0x14ac195320a0e5800003302016e552a,0x32ac3284d9505800005b08d004d72a,0x1310d4c435310d200008a071180b16a,
  0x2a10b4297042d5a000089471084b16a,0x2b31095909c08d800006dc09db2140b,0x1086bb1065a36000000584681b2540b,
  0x1d3022c2944a53a00001b00a456960b,0xa62c298b0a62ca01e009db6405260b,0x394a42c6694c400000568091b2560b,
  0x194250cab08b13800006a0442b2560b,0x86ac21ab086ac4000084851d0a1a0b,0x466a88875116380000104702561a0b,
  0x20559a888d3868600006507110a5a0b,0x2c611b1846c61100000a0c51d06888b,0x290e20cc55094ba000003c70156888b,
  0x142c550b1542c500000404b4285850b,0x546342336a21c600006f409d86850b,0x23a0a8e82a3a0a60000a2009d82950b,
  0x86a56a1143315600001b8b510a070b,0x2941c62c2a5681a0000000b500a170b,0x195a05ca81ae280000260b4181270b,
  0x2206b06b89421d60000464691b2014b,0x2b50888175d88120000464690b2114b,0x23350443b08b1a80000214b4a844613,
  0x86ac21ab086aca000083804ab25613,0x282d406a70b544a00001a46a404da13,0xca1a32868ca1a6000089c70284da13,
  0x298830ab30c41da000073870a065a13,0xc41d0ac2e9684000008187012a5a13,0x2c419b1a06c0d180000330b64098253,
  0x15644ac889c1516000000009db20253,0x1856132b40270da00005b8b4a060713,0x210d5421acd41c800005b4b412a0713,
  0x1c2a870aa1c2a88000085870a868153,0xd0d446c6223430000086470a829153,0x1d31076109d08c800006e8b426e140c,
  0x23a5074c0ac40ba00007188dd0a940c,0x1d80a76029d80a00000a540ab56160c,0x2b888ae222b88840000a008c256960c,
  0x23a5076142c650a0000a4c46b0a560c,0x23a1176046c611202c40c58dd052a0c,0x88ab222ac88ab400002580916e5a0c,
  0xd4c480b541ae2400006584426e5a0c,0x1d81176045d81100000a4806b55888c,0xbb028294c2ae100000638b428584cc,
  0x286540ac65580b4000062c09d8684cc,0x23a0a8e82a3a0a600009f409d8294cc,0x184650a334c09d200007f0b4284b614,
  0x23a118e8463a1160000a580ab84d614,0x198852158c52d40000040406b2a5614,0x1ca5072941ca5020000a0409d84ba14,
  0x23a8876222c688a0000a1804a6e5a14,0x23a428e90a3a42002d009db426e0254,0x1ca42ae10a5642002c40f98dd0a8254,
  0xa81d50b160655a00001a4b4a8580d4,0x2b80a2e2a13941800005380a46e940d,0x214c53428d83540000003c6ab84440d,
  0x2568895a22568840000a4052b0a160d,0x194254c894a625801c80a18c1b1260d,0x86a522a7088ab400007f85026e1a0d,
  0x1a22568895a225801e00ed0646d2a0d,0x2565095942565040000a5052b05888d,0x191547488988a9400002245016e888d,
  0x8762ad4041ad420000464691b200cd,0x1474151d054741600004c0690b210cd,0x895aa444c44e9800007f4681b204cd,
  0xd09ca0b50266ca00000f86a40684cd,0x1950522a8c5654200004d07028684cd,0xb50506a8e8654200005287028294cd,
  0x189d8152d52c4400001a80ab85850d,0x202d5501acaa1c400001046ab06050d,0x429d8852d1ac48000037846b0a070d,
  0x10a634298d0a63a00008188d10a870d,0x270d423a5c342a00004a08d00a970d,0x1ca4272909ca42a00008e806b81270d,
  0xa11d28474a11d6000052c681b0b425,0x2a05c7602a354120000528091b0b625,0x1ca42ae10a5642602c400d442b0b625,
  0x1d84276109d842602d03b946b284625,0x2c6811614c8b1a0000086471108ba25,0x1ca0a72829ca0aa02d035544a6c4a25,
  0x2568195a065681400008e052b098265,0x10b19423a50761a00002ec5026e8265,0x1846c0ca951b18a00004a044ab180e5,
  0x1ca119432a8463a00008707112a80e5,0x23468b022c58d1000008947102a90e5,0x1895106c6950cc0000071804ab184e5,
  0xaae04c4a61543400005b070a0684e5,0x222e854170ba22600006147012a84e5,0x2c60ab182ac60a80000a4406b298525,
  0x2a2e088d61a328200007fc04a6e8525,0xaa232a88caa23600002302026e9525,0x2560a7282ab80a602c406d22b052725]
def q33 : List Nat := []
def q34 : List Nat := [
  0x2ae1a214d560c6000060411196b60a,0x10b191622ea644a000063c7295600ca,0x10b191622ea644a00006047285610ca,
  0x2ae1a214d560c600006281299584ca,0x10b191622ea644a000061c06895c4ca,0x2ae1a214d560c6000063c111958aca,
  0x10b191622ea644a0000628701560aca,0x2ae1a214d560c6000061c70182b54a,0x108e91518ea21c4000067c3119580ea,
  0x2729a0a8d505c0000067c7113600ea,0x1850d342702a63800004043019584ea,0x220cd42970d423200004047013604ea,
  0x1076114c4ea0cc200005d412a361613,0x108e91518ea21c40000674302969613,0xba146650a06a9400005500a994c613,
  0x1076114c4ea0cc2000060406a94c613,0x2729a0a8d505c00000674702361a13,0x89538686946452000050468194ca13,
  0x270d2e54204e9000005b828195ca13,0x20acab0a0d9950a00005cc6a9948113,0x108e91518ea21c400005f82a9958113,
  0xd113a2169c285600005b86a8361113,0x1076114c4ea0cc200005fc06a948713,0x108e9423a508e9a00005e00a9360713,
  0x108e91518ea21c400005f4281968713,0x2959a142d52c4800005d430256162b,0xd684708aa3151800004ec09194c62b,
  0x108e91518ea21c400005d069194812b,0x108e91518ea21c400005c829195812b,0x108e91518ea21c400005cc69136012b,
  0x1d11174445d111200005c868194852b,0x108e91518ea21c400005d428195852b,0x108e91518ea21c400005d868136052b,
  0x108e91518ea21c400005c409194872b,0x108e91518ea21c400005c028156072b,0x2959a142d52c4800005fc70284856b,
  0x10b191622ea644a000062c7012a056b,0x2959a142d52c48000060470222156b,0x108e91518ea21c4000064468180c56b,
  0x10b191622ea644a000063428181c56b,0xd684708aa31518000055009196b60c,0x2b888ae222b888200009a06a95600cc,
  0x2ae1a214d560c600006186919680cc,0x1076114c4ea0cc2000065c6a85610cc,0x1ca0a72829ca0a40000a140a99584cc,
  0x2ae1a214d560c6000062c06a9584cc,0x2ae1a214d560c600006206819684cc,0x1a34421ca858d1a0000568091958acc,
  0x2959a142d52c48000067428196b614,0x1076114c4ea0cc2000064c6a99480d4,0x1076114c4ea0cc200006582a99580d4,
  0x1a829503368463600005a86a93600d4,0x18ea74a10b560a00005046a83610d4,0x2b881ae206b881a0000994681948ad4,
  0x2959a142d52c480000670281958ad4,0x2729a0a8d505c000005c872a4600cd,0x2729a0a8d505c000005c012a8584cd,
  0x2729a0a8d505c000005d472a0604cd,0x1076114c4ea0cc200006707290a04cd,0x2729a0a8d505c000005f47028684cd,
  0x1076114c4ea0cc200006747280a14cd,0x108cd684a4c742400005b87028294cd,0x2ae1a214d560c600006380a981c4cd,
  0x2ae1a214d560c6000063406a81c4cd,0x2ae1a214d560c600006300a885c4cd,0x2729a0a8d505c000005f8702460acd,
  0x2959a142d52c4800006587110a0acd,0x2ae1a214d560c6000064009181cacd,0x2568172a06b881600009a469182b10d,
  0x86ac7488a21590000000068182b50d,0x2ae1a214d560c6000060c09182b70d,0x2729a0a8d505c000005c472a8480d5,
  0x2035355c04a8e8600005687292a00d5,0xd8137150632a8200004ec72a2210d5,0xd8137150632a8200005507282a10d5,
  0x1076114c4ea0cc200006506a980c0d5,0x1076114c4ea0cc200006546a884c0d5,0x10b191622ea644a00006402a981c0d5,
  0x10b191622ea644a000060c2a885c0d5,0x272909ca42729600005e0302858ad5,0x23a888ea223a8800000a147012a0ad5,
  0xca836a0a6175000000550702221ad5,0x1a9415433286626000058868180cad5,0x10b191622ea644a000063828181cad5,
  0x10b191622ea644a000063028182b715,0xd4c48c856a660a00005b830246b625,0x117283056a5213600005043110ab625,
  0x2959a142d52c48000065c1112ab625,0x2729a0a8d505c000005d072a4480e5,0x2729a0a8d505c000005cc32a4580e5,
  0x10b191622ea644a00006187112a80e5,0x1076114c4ea0cc200006646a844c0e5,0x1d811b18463a11a00009a42a845c0e5,
  0x254c19530654c1800005c872a0484e5,0x2c611b1846c611600009947290884e5,0x2729a0a8d505c000005d832a0584e5,
  0x10b191622ea644a00006207012a84e5,0xa7440e1559aa0800005047022294e5,0x1076114c4ea0cc200006786a804c4e5,
  0x20751aa160550ba00005880a921c4e5,0x2729a0a8d505c0000064406a21c4e5,0xa82b615865298400000002a805c4e5,
  0x1ab0885d0ab214600005cc702448ae5,0x2959a142d52c48000064c711088ae5,0x206a9a8170350da00005a8311098ae5,
  0x2c60ab182ac60a800009a0111298ae5,0x2959a142d52c48000065009121cae5,0x2959a142d52c48000066469122b125,
  0x2959a142d52c48000067868122b525,0x2959a142d52c48000065409122b725]
def q35 : List Nat := [
  0x25650959425650000006505299580ca,0x2109d09d8502eca00004d47295600ca,0x1982a2158c529c600005787285610ca,
  0x2c688b1a22c6882000082446895c0ca,0xb12a40d7028cd80000810501958aca,0x1d84276109d8424000070c701560aca,
  0x2ae1ae141460da000061c70182b54a,0x172aa0a8d505c0000087c50194b62a,0x2729aca81405d4000079c70180b56a,
  0x1112b0d5308ae2800004f00a995c40b,0x1982a0cc548563800006b812a56160b,0x191150d58488ea600006e850296960b,
  0x8a9c22a708a9c00000848702561a0b,0x1162c2e216850b6000067044295ca0b,0x2c0538a86595608000000046a95810b,
  0x202ea5418caa1c200005b86a956010b,0x2a10b8ea05c468600005b46a856110b,0x172aa0a8d505c000008780a995850b,
  0x2c443898a599506000000006a95850b,0x2c4c81626533444000082c68196850b,0xa760660a8529ca00006c444296870b,
  0x8a9c22a708a9c000008840a856170b,0x172aa0a8d505c0000084412a85854b,0x172a2e0558aa1a00007bc72a06054b,
  0x4a53aa0651760000006407290a054b,0x29595488e16a8600007c070286854b,0x454ba9c0518e8600007187280a154b,
  0x232b5583210d58000063870282954b,0x435aa842d1ac4000007e00a981c54b,0x172aa0a8d505c000008800a885c54b,
  0x2b850ae142b850800006e070236142b,0x2115a42c2cd4c4400004a868194c42b,0x11a1c09994c1534000072004a95c42b,
  0x14159505654159600006a850236162b,0xc4e8468722645600007c010a56162b,0x1aa2105ab0d11a000007e044294c62b,
  0x4ad195828b0ac600007d444a95812b,0x118e88a864c685600006bc04a95852b,0x2b0a1ac286b0a10000071c68136052b,
  0x454b40bb22a19600006b044236072b,0x8a9c22a708a9c0000084004a56072b,0x1d42131d40388d800006e070a06056b,
  0x23a888ea223a88000009f47012a056b,0x172aa0a8d505c0000086c68180c56b,0x19a84223a85711800006e844296b60c,
  0x1916222c4c54cc0000073446a9580cc,0xb82a0558e829c6000059c6a95600cc,0x1982a2158c529c600005046a85610cc,
  0x19a84223a8571180000624442958acc,0x23a888ea223a8800000a040a994b614,0x8a9c22a708a9c0000083406a94b614,
  0x8a9c22a708a9c0000083804a96b614,0x1a0652e850454b6000080c68194ba14,0x2260d113a50a5c800007586a93600d4,
  0xd4e011956b80a200008306a83610d4,0x33152158ea8c1a000060c04a958ad4,0x2b850ae142b8508000084070286b40d,
  0x2a85850d0e5611a00005fc52a8580cd,0xb12a06a8e845c2000057472a4600cd,0x14a436a0a61750000004f072a4210cd,
  0x172aa0a8d505c0000085046a81c0cd,0x2066a0a5654a0b40000720702460acd,0x14a436a0a6175000000558702421acd,
  0xd0e234388d0e2000007b444281cacd,0x2b3026a83150e1400006d868182b50d,0x1c06a81564b8152000084844282b70d,
  0xb12a2c4a8b12a800006c412a84b615,0x172aa0a8d505c0000083c10a86b615,0x266cac8894159200006b470284ba15,
  0x1d310850aec681a00005287292a00d5,0x2a6601622d0b190000069870a8680d5,0x2951881a35d8420000064c7282a10d5,
  0x217420a175ca88800004e070a8290d5,0x172aa0a8d505c000008646a980c0d5,0x2729751108ae2800004a46a884c0d5,
  0x3a62a604d074c0000082c70a060ad5,0x1074ca63404a5aa00007887012a0ad5,0x102e5a620c45592000074c68180cad5,
  0x1854c35c0828e9a000067004a81cad5,0x13305a988454cc000008286a980b115,0x235cac4294ac1a00008546a884b115,
  0x1031da988454cc0000077c0a980b715,0x254c1519a0b815200007bc06a80b715,0x2a0cc74c410a63a000084404a82b715,
  0x2c0cab032ac0ca2000078c72a04b425,0x1850da1332054b2000030872908b425,0xa8c542c2e115a600006b070a06b425,
  0x172aa0a8d505c0000085c7012ab425,0x2c21ab086ac21a4000079052908b625,0x2314aa0b5016a56000053850a06b625,
  0x4ad19582a845ca00006c410a46b625,0xa760660a93a44600007d470244ba25,0x2529894a625298800007685292980e5,
  0x2c6501622d0b19000007e070a4680e5,0x220cd4e910c42b400005b070a4290e5,0x172aa0a8d505c000008606a940c0e5,
  0x2c6501542e0a99000007646a844c0e5,0x250caa1c44429da000076c46829c0e5,0x18b0a3620c266c2000060850a058ae5,
  0x20a5ab1a0453136000067010a458ae5,0x1886a3508c235ca0000780501298ae5,0x172aa0a8d505c0000086868140cae5,
  0x3354a44690ae1000007b404a41cae5,0x131614c5853161400007946a940b125,0x2c0ca14a720751600007d86a804b525,
  0x2306ab13201aa3600004dc0a940b725,0x2306ab0b401aa36000050c06a40b725,0xa0ec0e98ac4190000066046808b725,
  0x2a21c6119539482000084804a42b725]
def q36 : List Nat := []
def q37 : List Nat := []
def q38 : List Nat := []
def qAt_b0 (i : Nat) : List Nat :=
  match i with
  | 0 => q0
  | 1 => q1
  | 2 => q2
  | 3 => q3
  | 4 => q4
  | 5 => q5
  | 6 => q6
  | 7 => q7
  | _ => []

def qAt_b1 (i : Nat) : List Nat :=
  match i with
  | 0 => q8
  | 1 => q9
  | 2 => q10
  | 3 => q11
  | 4 => q12
  | 5 => q13
  | 6 => q14
  | 7 => q15
  | _ => []

def qAt_b2 (i : Nat) : List Nat :=
  match i with
  | 0 => q16
  | 1 => q17
  | 2 => q18
  | 3 => q19
  | 4 => q20
  | 5 => q21
  | 6 => q22
  | 7 => q23
  | _ => []

def qAt_b3 (i : Nat) : List Nat :=
  match i with
  | 0 => q24
  | 1 => q25
  | 2 => q26
  | 3 => q27
  | 4 => q28
  | 5 => q29
  | 6 => q30
  | 7 => q31
  | _ => []

def qAt_b4 (i : Nat) : List Nat :=
  match i with
  | 0 => q32
  | 1 => q33
  | 2 => q34
  | 3 => q35
  | 4 => q36
  | 5 => q37
  | 6 => q38
  | _ => []

def qAt (i : Nat) : List Nat :=
  if i < 39 then
    if i < 16 then
      if i < 8 then
        qAt_b0 (i - 0)
      else
        qAt_b1 (i - 8)
    else
      if i < 24 then
        qAt_b2 (i - 16)
      else
        if i < 32 then
          qAt_b3 (i - 24)
        else
          qAt_b4 (i - 32)
  else []

def p0 : List Nat := [
  0x10acc65580d11380000a6805d80c4ea,0x195a05ca81ae200000a8c0646d2a0d,0x288caa232a88ca20000a6411d81226b,
  0xca131632aa70120b5000a203b25691,0x394a5290d852900000a8021db014e2,0x2b214302760acaa0000a7464ab254c0,
  0x1ca88ae22256880d4040028dd08ca11,0x2c688b1a22c68869c2000e8e954c680,0x23a0a7602ac60a4d40402ab4381225c,
  0x1a22c463a0852b60000a60b4a8014dc]
def p1 : List Nat := [
  0x88d56455053138133000605db1280b,0x182a566509d40ca0000a7c06a6cc815,0x2c6818ea05d8814d40402252a6e5240]
def p2 : List Nat := [
  0x84ec84274474a800000f452a6e5240,0x22a58a1c45322c80000a6c681b0b815,0x3a6286a0d0acc40000a7069316980c,
  0x1c54155c06a8c10d030026693b25240,0xa7054c895c055a0000a848c8b12159,0x2055911d28a943a00002d88dd2a9500,
  0x1ca81ae20656810d40401e8dd40426a,0x1d80a4e982950340000a788dd42908c,0x18ea063a818ea09980016b416d280c]
def p3 : List Nat := [
  0x1c34272829c06a40000a8c0646d2a0d,0x21ad0a8171d22280b5001a293944a19,0xa9582a560a958a0000a8845db0b880,
  0x2560a9582a560a4d420012b642120d9]
def pAt (i : Nat) : List Nat :=
  match i with
  | 0 => p0
  | 1 => p1
  | 2 => p2
  | 3 => p3
  | _ => []

def pMeta (i : Nat) : Nat × Nat × Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (17,36,0x1634458d1163440,27,33,0xec40d8d031d40d)
  | 1 => (18,36,0x1634458d1163440,29,33,0xe540d71032b40b)
  | 2 => (20,36,0x1634458d1163440,28,33,0x16308c7422ec08d)
  | 3 => (29,36,0x1634458d1163440,32,33,0x15c08cac22e508c)
  | _ => (0,0,0,0,0,0)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
def leafMinorJobs0 : List (Nat × RepeatFast.Chart.Packet) := [
(0,⟨[⟨2,1,3,1,[(1,(0,0,0)),(-1,(0,1,2)),(1,(1,1,1)),(-1,(1,2,0)),(-1,(2,0,3)),(1,(2,2,2))]⟩],[(0,0,0),(0,1,2),(1,1,1),(1,2,0),(2,0,3),(2,2,2)]⟩),
(1,⟨[⟨0,3,4,3,[(1,(3,3,3)),(1,(3,4,5)),(1,(3,5,4)),(-1,(4,3,5)),(-1,(4,4,4)),(-1,(4,5,3))]⟩],[(3,3,3),(3,4,5),(3,5,4),(4,3,5),(4,4,4),(4,5,3)]⟩),
(2,⟨[⟨0,3,4,3,[(1,(1,1,1)),(-1,(1,2,5)),(1,(2,2,2)),(-1,(2,3,1)),(1,(3,3,3)),(1,(3,4,5)),(1,(3,5,4)),(-1,(4,1,2)),(-1,(4,4,4)),(-1,(4,5,3))]⟩],[(1,1,1),(1,2,5),(2,2,2),(2,3,1),(3,3,3),(3,4,5),(3,5,4),(4,1,2),(4,4,4),(4,5,3)]⟩),
(3,⟨[⟨0,3,4,3,[(1,(0,0,0)),(-1,(0,1,2)),(-1,(1,0,5)),(1,(1,1,1)),(1,(2,2,2)),(-1,(2,3,0)),(1,(3,3,3)),(1,(3,4,5)),(1,(3,5,4)),(-1,(4,2,1)),(-1,(4,4,4)),(-1,(4,5,3))]⟩],[(0,0,0),(0,1,2),(1,0,5),(1,1,1),(2,2,2),(2,3,0),(3,3,3),(3,4,5),(3,5,4),(4,2,1),(4,4,4),(4,5,3)]⟩),
(4,⟨[⟨0,3,4,3,[(1,(0,0,0)),(-1,(0,1,2)),(-1,(1,0,5)),(1,(1,1,1)),(1,(2,2,2)),(-1,(2,3,1)),(1,(3,3,3)),(1,(3,4,5)),(1,(3,5,4)),(-1,(4,2,0)),(-1,(4,4,4)),(-1,(4,5,3))]⟩],[(0,0,0),(0,1,2),(1,0,5),(1,1,1),(2,2,2),(2,3,1),(3,3,3),(3,4,5),(3,5,4),(4,2,0),(4,4,4),(4,5,3)]⟩),
(5,⟨[⟨0,3,4,3,[(1,(3,3,3)),(1,(3,4,5)),(1,(3,5,4)),(-1,(4,3,5)),(-1,(4,4,4)),(-1,(4,5,3))]⟩],[(3,3,3),(3,4,5),(3,5,4),(4,3,5),(4,4,4),(4,5,3)]⟩),
(6,⟨[⟨1,1,3,1,[(1,(2,2,2)),(-1,(2,3,4)),(-1,(3,2,5)),(1,(3,5,4)),(1,(4,1,5)),(-1,(4,5,2))]⟩],[(2,2,2),(2,3,4),(3,2,5),(3,5,4),(4,1,5),(4,5,2)]⟩),
(7,⟨[⟨2,1,4,1,[(1,(2,2,2)),(-1,(2,3,4)),(-1,(3,2,5)),(1,(3,5,1)),(1,(4,3,5)),(-1,(4,5,2))]⟩],[(0,0,0),(0,1,2),(1,0,3),(1,1,1),(2,2,2),(2,4,0),(3,2,5),(3,3,3),(4,3,5),(4,4,4)]⟩),
(8,⟨[⟨1,1,5,1,[(1,(1,1,1)),(-1,(1,2,3)),(1,(2,2,2)),(-1,(2,3,4)),(1,(3,3,3)),(-1,(3,4,1)),(1,(4,4,4)),(-1,(4,5,2))]⟩],[(1,1,1),(1,2,3),(2,2,2),(2,3,4),(3,3,3),(3,4,1),(4,4,4),(4,5,2)]⟩),
(9,⟨[⟨1,0,3,1,[(1,(2,2,2)),(-1,(2,3,4)),(-1,(3,2,5)),(1,(3,5,4)),(1,(4,0,5)),(-1,(4,5,2))]⟩],[(2,2,2),(2,3,4),(3,2,5),(3,5,4),(4,0,5),(4,5,2)]⟩),
(10,⟨[⟨0,2,4,2,[(1,(2,2,2)),(1,(2,4,5)),(-1,(3,2,5)),(1,(3,5,4)),(-1,(4,4,4)),(-1,(4,5,2))]⟩,⟨0,2,3,2,[(-1,(0,0,0)),(1,(0,1,3)),(-1,(1,1,1)),(1,(1,2,0)),(1,(2,3,4)),(1,(2,4,5)),(-1,(3,2,5)),(-1,(3,3,3)),(1,(4,0,1)),(-1,(4,4,4))]⟩,⟨0,3,4,-2,[(-1,(0,0,0)),(1,(0,1,3)),(-1,(1,1,1)),(1,(1,2,0)),(-1,(2,2,2)),(1,(2,3,4)),(-1,(3,3,3)),(-1,(3,5,4)),(1,(4,0,1)),(1,(4,5,2))]⟩],[]⟩),
(11,⟨[⟨0,0,2,-1,[(-1,(0,0,0)),(1,(2,2,2)),(-1,(3,2,5)),(1,(3,5,0)),(1,(4,0,5)),(-1,(4,5,2))]⟩],[(0,0,0),(2,2,2),(3,2,5),(3,5,0),(4,0,5),(4,5,2)]⟩),
(12,⟨[⟨2,1,4,-1,[(-1,(2,2,2)),(1,(2,3,4)),(1,(3,2,5)),(-1,(3,5,1)),(-1,(4,3,5)),(1,(4,5,2))]⟩],[(2,2,2),(2,3,4),(3,2,5),(3,5,1),(4,3,5),(4,5,2)]⟩),
(13,⟨[⟨2,0,4,-1,[(-1,(2,2,2)),(1,(2,3,4)),(1,(3,2,5)),(-1,(3,5,0)),(-1,(4,3,5)),(1,(4,5,2))]⟩],[(2,2,2),(2,3,4),(3,2,5),(3,5,0),(4,3,5),(4,5,2)]⟩),
(14,⟨[⟨1,0,2,1,[(1,(0,0,0)),(-1,(0,1,2)),(1,(1,1,1)),(-1,(1,2,3)),(1,(3,3,3)),(-1,(3,5,0)),(-1,(4,3,1)),(1,(4,5,2))]⟩],[(0,0,0),(0,1,2),(1,1,1),(1,2,3),(3,3,3),(3,5,0),(4,3,1),(4,5,2)]⟩),
(15,⟨[⟨2,1,5,-1,[(-1,(2,2,2)),(1,(2,3,4)),(1,(3,2,5)),(-1,(3,5,4)),(-1,(4,3,1)),(1,(4,5,2))]⟩],[(2,2,2),(2,3,4),(3,2,5),(3,5,4),(4,3,1),(4,5,2)]⟩),
(16,⟨[⟨0,2,3,3,[(2,(2,3,4)),(1,(2,4,3)),(-2,(3,3,3)),(-1,(3,5,4)),(-1,(4,4,4)),(1,(4,5,3))]⟩],[(2,4,3),(3,5,4),(4,4,4),(4,5,3)]⟩),
(17,⟨[⟨0,2,3,-3,[(-1,(2,2,2)),(-1,(2,3,4)),(-1,(2,4,5)),(1,(3,2,5)),(1,(3,3,3)),(1,(3,5,2)),(1,(4,4,4)),(-1,(4,5,3))]⟩],[(2,2,2),(2,3,4),(2,4,5),(3,2,5),(3,3,3),(3,5,2),(4,4,4),(4,5,3)]⟩),
(18,⟨[⟨0,2,3,5,[(1,(2,2,2)),(3,(2,3,4)),(1,(2,4,5)),(-1,(3,2,5)),(-2,(3,3,3)),(-2,(3,5,4)),(-1,(4,3,2)),(-1,(4,4,4)),(2,(4,5,3))]⟩],[(2,2,2),(2,3,4),(2,4,5),(3,2,5),(4,3,2),(4,4,4)]⟩),
(19,⟨[⟨2,0,1,1,[(-1,(2,3,4)),(1,(2,5,0)),(1,(3,3,3)),(-1,(3,4,1)),(1,(4,4,4)),(-1,(4,5,3))]⟩],[(2,3,4),(2,5,0),(3,3,3),(3,4,1),(4,4,4),(4,5,3)]⟩),
(20,⟨[⟨0,0,4,1,[(1,(0,1,2)),(-1,(1,1,1)),(1,(1,2,3)),(-1,(2,2,2)),(1,(2,5,1)),(-1,(4,5,3))]⟩],[(0,1,2),(1,1,1),(1,2,3),(2,2,2),(2,5,1),(4,5,3)]⟩),
(21,⟨[⟨2,0,3,1,[(1,(0,0,0)),(-1,(0,2,4)),(-1,(2,0,5)),(1,(2,3,4)),(1,(3,2,5)),(-1,(3,3,3))]⟩],[(0,0,0),(0,2,4),(2,0,5),(2,3,4),(3,2,5),(3,3,3)]⟩),
(22,⟨[⟨2,0,1,1,[(1,(0,0,0)),(-1,(0,2,3)),(1,(2,2,2)),(-1,(2,3,4)),(1,(3,3,3)),(-1,(3,4,1)),(-1,(4,0,2)),(1,(4,4,4))]⟩],[(0,0,0),(0,2,3),(2,2,2),(2,3,4),(3,3,3),(3,4,1),(4,0,2),(4,4,4)]⟩),
(23,⟨[⟨1,0,1,-1,[(-1,(0,0,0)),(1,(0,2,3)),(-1,(2,2,2)),(1,(2,5,0)),(1,(4,1,2)),(-1,(4,5,3))]⟩],[(0,0,0),(0,2,3),(2,2,2),(2,5,0),(4,1,2),(4,5,3)]⟩),
(24,⟨[⟨0,0,3,-1,[(-1,(0,2,1)),(1,(1,1,1)),(-1,(1,4,3)),(1,(2,2,2)),(-1,(2,3,4)),(1,(3,3,3)),(-1,(4,1,2)),(1,(4,4,4))]⟩],[(0,2,1),(1,1,1),(1,4,3),(2,2,2),(2,3,4),(3,3,3),(4,1,2),(4,4,4)]⟩),
(25,⟨[⟨2,1,3,1,[(-1,(0,0,0)),(1,(0,2,1)),(1,(2,0,3)),(-1,(2,2,2)),(-1,(3,3,3)),(1,(3,5,2)),(1,(4,3,0)),(-1,(4,5,3))]⟩],[(0,0,0),(0,2,1),(2,0,3),(2,2,2),(3,3,3),(3,5,2),(4,3,0),(4,5,3)]⟩),
(26,⟨[⟨1,1,5,-1,[(1,(0,0,0)),(-1,(0,2,3)),(-1,(2,1,0)),(1,(2,2,2)),(-1,(4,0,2)),(1,(4,5,3))]⟩],[(0,0,0),(0,2,3),(2,1,0),(2,2,2),(4,0,2),(4,5,3)]⟩),
(27,⟨[⟨1,0,1,-1,[(-1,(0,0,0)),(1,(0,2,3)),(-1,(2,2,2)),(1,(2,5,0)),(1,(4,1,2)),(-1,(4,5,3))]⟩],[(0,0,0),(0,2,3),(2,2,2),(2,5,0),(4,1,2),(4,5,3)]⟩),
(28,⟨[⟨2,0,1,-1,[(-1,(0,0,0)),(1,(0,2,3)),(-1,(2,2,2)),(1,(2,5,1)),(1,(4,0,2)),(-1,(4,5,3))]⟩],[(0,0,0),(0,2,3),(2,2,2),(2,5,1),(4,0,2),(4,5,3)]⟩),
(29,⟨[⟨0,1,2,7,[(4,(1,1,1)),(2,(1,2,3)),(1,(1,3,5)),(-3,(2,1,4)),(-2,(2,2,2)),(-2,(2,4,1)),(-1,(3,3,3)),(-1,(3,4,5)),(2,(3,5,2)),(-1,(4,1,3)),(3,(4,4,4)),(-2,(4,5,1))]⟩],[(1,3,5),(2,1,4),(3,3,3),(3,4,5),(4,1,3),(4,4,4)]⟩),
(30,⟨[⟨0,1,4,-2,[(-1,(1,2,3)),(-1,(1,3,4)),(1,(3,3,3)),(-1,(3,4,5)),(1,(4,2,5)),(1,(4,4,4))]⟩],[(1,1,1),(1,2,3),(1,3,4),(2,1,4),(2,4,1),(3,3,3),(3,4,5),(4,2,5)]⟩),
(31,⟨[⟨0,1,2,2,[(1,(1,2,3)),(1,(1,3,4)),(-1,(2,1,4)),(-1,(2,2,2)),(1,(3,1,2)),(-1,(3,3,3))]⟩,⟨0,1,4,-2,[(-1,(1,2,3)),(-1,(1,3,4)),(1,(3,3,3)),(-1,(3,4,5)),(1,(4,2,5)),(1,(4,4,4))]⟩,⟨0,2,4,-2,[(-1,(2,1,4)),(-1,(2,2,2)),(1,(3,1,2)),(-1,(3,4,5)),(1,(4,2,5)),(1,(4,4,4))]⟩],[]⟩),
(32,⟨[⟨0,3,4,-3,[(-1,(0,0,0)),(1,(0,1,3)),(1,(1,0,5)),(-1,(1,1,1)),(-1,(3,3,3)),(-1,(3,4,5)),(-1,(3,5,4)),(1,(4,3,0)),(1,(4,4,4)),(1,(4,5,1))]⟩],[(0,0,0),(0,1,3),(1,0,5),(1,1,1),(3,3,3),(3,4,5),(3,5,4),(4,3,0),(4,4,4),(4,5,1)]⟩),
(33,⟨[⟨1,0,5,-1,[(-1,(0,0,0)),(1,(0,1,3)),(-1,(2,1,4)),(1,(2,3,0)),(-1,(3,3,3)),(1,(3,5,4))]⟩],[(0,0,0),(0,1,3),(2,1,4),(2,3,0),(3,3,3),(3,5,4)]⟩),
(34,⟨[⟨0,0,4,1,[(1,(0,1,3)),(-1,(2,1,4)),(1,(2,3,1)),(-1,(3,3,3)),(1,(3,5,4)),(-1,(4,5,1))]⟩],[(0,1,3),(2,1,4),(2,3,1),(3,3,3),(3,5,4),(4,5,1)]⟩),
(35,⟨[⟨0,0,5,1,[(1,(0,1,3)),(1,(1,1,1)),(-1,(1,2,3)),(-2,(2,1,4)),(1,(2,2,2)),(1,(2,3,5)),(-1,(3,4,5)),(1,(3,5,4)),(1,(4,4,4)),(-1,(4,5,1)),(-1,(5,3,2))]⟩],[(0,1,3),(1,1,1),(1,2,3),(2,2,2),(2,3,5),(3,4,5),(3,5,4),(4,4,4),(4,5,1),(5,3,2)]⟩),
(36,⟨[⟨0,1,4,1,[(1,(1,2,3)),(-1,(2,2,2)),(1,(2,3,1)),(-1,(3,3,3)),(1,(3,5,2)),(-1,(4,5,1))]⟩],[(1,2,3),(2,2,2),(2,3,1),(3,3,3),(3,5,2),(4,5,1)]⟩),
(37,⟨[⟨0,1,4,1,[(1,(1,2,3)),(-1,(2,2,2)),(1,(2,3,1)),(-1,(3,3,3)),(1,(3,5,2)),(-1,(4,5,1))]⟩],[(1,2,3),(2,2,2),(2,3,1),(3,3,3),(3,5,2),(4,5,1)]⟩),
(38,⟨[⟨0,1,4,-1,[(-1,(1,2,3)),(1,(2,2,2)),(-1,(2,3,1)),(1,(3,3,3)),(-1,(3,5,2)),(1,(4,5,1))]⟩],[(1,2,3),(2,2,2),(2,3,1),(3,3,3),(3,5,2),(4,5,1)]⟩),
(39,⟨[⟨2,0,2,1,[(1,(0,0,0)),(-1,(0,1,3)),(-1,(1,0,4)),(1,(1,2,3)),(1,(2,1,4)),(-1,(2,2,2))]⟩],[(0,0,0),(0,1,3),(1,0,4),(1,2,3),(2,1,4),(2,2,2)]⟩)
]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
def leafMinorJobs1 : List (Nat × RepeatFast.Chart.Packet) := [
(40,⟨[⟨1,0,1,-2,[(-1,(0,0,0)),(1,(0,1,2)),(-1,(1,0,5)),(1,(1,2,3)),(1,(2,1,4)),(-1,(2,2,2)),(-1,(3,3,3)),(1,(3,4,5)),(1,(4,3,0)),(-1,(4,4,4))]⟩],[(0,0,0),(0,1,2),(1,1,1),(1,2,3),(2,1,4),(2,2,2),(3,3,3),(3,5,4),(4,3,0),(4,5,1)]⟩),
(41,⟨[⟨1,0,1,3,[(2,(0,0,0)),(-2,(0,1,3)),(1,(1,0,2)),(-2,(1,1,1)),(1,(1,2,3)),(1,(2,1,4)),(-1,(2,2,2)),(1,(3,3,3)),(1,(3,4,5)),(-2,(3,5,0)),(-1,(4,3,5)),(-1,(4,4,4)),(2,(4,5,1))]⟩],[(1,0,2),(1,2,3),(2,1,4),(2,2,2),(3,3,3),(3,4,5),(4,3,5),(4,4,4)]⟩),
(42,⟨[⟨0,0,1,2,[(1,(0,0,0)),(1,(0,1,5)),(-1,(1,0,2)),(-1,(1,2,3)),(-1,(2,1,4)),(1,(2,2,2)),(1,(3,3,3)),(-1,(3,4,5)),(-1,(4,3,0)),(1,(4,4,4))]⟩],[(0,0,0),(1,0,2),(1,1,1),(1,2,3),(2,1,4),(2,2,2),(3,3,3),(3,5,4),(4,3,0),(4,5,1)]⟩),
(43,⟨[⟨1,2,4,-1,[(1,(1,1,1)),(-1,(1,2,3)),(-1,(2,1,4)),(1,(2,5,3)),(1,(4,4,4)),(-1,(4,5,1))]⟩],[(1,1,1),(1,2,3),(2,1,4),(2,5,3),(4,4,4),(4,5,1)]⟩),
(44,⟨[⟨0,3,4,-1,[(-1,(1,1,1)),(1,(1,2,3)),(1,(2,1,4)),(-1,(2,5,3)),(-1,(3,2,4)),(1,(4,5,1))]⟩],[(1,1,1),(1,2,3),(2,1,4),(2,5,3),(3,2,4),(4,5,1)]⟩),
(45,⟨[⟨0,3,4,-1,[(-1,(1,1,1)),(1,(1,2,3)),(1,(2,1,4)),(-1,(2,5,3)),(-1,(3,2,4)),(1,(4,5,1))]⟩],[(1,1,1),(1,2,3),(2,1,4),(2,5,3),(3,2,4),(4,5,1)]⟩),
(46,⟨[⟨1,2,4,1,[(-1,(1,1,1)),(1,(1,2,3)),(1,(2,1,4)),(-1,(2,5,3)),(-1,(4,4,4)),(1,(4,5,1))]⟩],[(1,1,1),(1,2,3),(2,1,4),(2,5,3),(4,4,4),(4,5,1)]⟩),
(47,⟨[⟨0,3,4,-3,[(-1,(0,0,0)),(1,(0,1,2)),(-1,(1,1,1)),(1,(1,2,3)),(-1,(2,2,2)),(1,(2,3,0)),(-1,(3,3,3)),(-1,(3,4,5)),(-1,(3,5,4)),(1,(4,0,5)),(1,(4,4,4)),(1,(4,5,1))]⟩],[(0,0,0),(0,1,2),(1,1,1),(1,2,3),(2,2,2),(2,3,0),(3,3,3),(3,4,5),(3,5,4),(4,0,5),(4,4,4),(4,5,1)]⟩),
(48,⟨[⟨0,0,5,-1,[(-1,(0,1,3)),(1,(1,2,3)),(-1,(1,3,4)),(1,(2,1,4)),(-1,(2,2,2)),(1,(5,3,2))]⟩],[(0,1,3),(1,2,3),(1,3,4),(2,1,4),(2,2,2),(5,3,2)]⟩),
(49,⟨[⟨0,0,5,-1,[(-1,(0,1,3)),(1,(1,2,3)),(-1,(1,3,4)),(1,(2,1,4)),(-1,(2,2,2)),(1,(5,3,2))]⟩],[(0,1,3),(1,2,3),(1,3,4),(2,1,4),(2,2,2),(5,3,2)]⟩),
(50,⟨[⟨0,0,5,-1,[(-1,(0,1,3)),(1,(1,2,3)),(-1,(1,3,4)),(1,(2,1,4)),(-1,(2,2,2)),(1,(5,3,2))]⟩],[(0,1,3),(1,2,3),(1,3,4),(2,1,4),(2,2,2),(5,3,2)]⟩),
(51,⟨[⟨1,0,2,1,[(1,(1,1,1)),(-1,(1,2,3)),(-1,(2,1,4)),(1,(2,4,3)),(-1,(3,4,5)),(1,(3,5,4)),(1,(4,0,5)),(-1,(4,5,1))]⟩],[(1,1,1),(1,2,3),(2,1,4),(2,4,3),(3,4,5),(3,5,4),(4,0,5),(4,5,1)]⟩),
(52,⟨[⟨0,0,5,1,[(1,(0,0,0)),(1,(2,2,2)),(-1,(2,4,0)),(1,(3,4,5)),(-1,(3,5,2)),(-1,(4,0,5)),(1,(4,5,1)),(-1,(5,2,1))]⟩],[(0,1,3),(1,1,1),(1,2,3),(5,2,1)]⟩),
(53,⟨[⟨1,0,2,-1,[(1,(2,2,2)),(-1,(2,4,1)),(1,(3,4,5)),(-1,(3,5,2)),(-1,(4,0,5)),(1,(4,5,1))]⟩],[(1,2,3),(1,3,4),(3,3,3),(3,4,5),(4,0,5),(4,4,4)]⟩),
(54,⟨[⟨0,1,4,-2,[(-1,(1,2,3)),(-1,(1,3,4)),(1,(2,2,2)),(-1,(2,4,1)),(1,(3,3,3)),(-1,(3,5,2)),(1,(4,4,4)),(1,(4,5,1))]⟩],[(1,1,1),(2,1,4),(2,4,1),(4,4,4)]⟩),
(55,⟨[⟨0,1,4,-2,[(-1,(1,2,3)),(-1,(1,3,4)),(1,(3,3,3)),(-1,(3,4,5)),(1,(4,2,5)),(1,(4,4,4))]⟩],[(1,1,1),(1,2,3),(1,3,4),(2,1,4),(2,4,1),(3,3,3),(3,4,5),(4,2,5)]⟩),
(56,⟨[⟨2,0,4,1,[(1,(1,1,1)),(-1,(1,2,3)),(-1,(2,1,4)),(1,(2,4,3)),(-1,(3,4,5)),(1,(3,5,0)),(1,(4,2,5)),(-1,(4,5,1))]⟩],[(1,1,1),(1,2,3),(2,1,4),(2,4,3),(3,4,5),(3,5,0),(4,2,5),(4,5,1)]⟩),
(57,⟨[⟨0,1,4,2,[(1,(1,2,3)),(1,(1,3,4)),(-1,(3,3,3)),(1,(3,4,5)),(-1,(4,2,5)),(-1,(4,4,4))]⟩],[(1,1,1),(1,2,3),(1,3,4),(2,1,4),(2,2,2),(3,3,3),(3,5,2),(4,5,1)]⟩),
(58,⟨[⟨2,0,5,1,[(-1,(2,2,2)),(1,(2,4,1)),(-1,(3,4,5)),(1,(3,5,2)),(1,(4,2,0)),(-1,(4,5,1))]⟩],[(2,2,2),(2,4,1),(3,4,5),(3,5,2),(4,2,0),(4,5,1)]⟩),
(59,⟨[⟨2,0,5,1,[(-1,(2,2,2)),(1,(2,4,1)),(-1,(3,4,5)),(1,(3,5,2)),(1,(4,2,0)),(-1,(4,5,1))]⟩],[(1,2,3),(1,3,4),(3,3,3),(3,4,5),(4,2,0),(4,4,4)]⟩),
(60,⟨[⟨1,2,4,-1,[(1,(1,1,1)),(-1,(1,2,3)),(-1,(2,1,4)),(1,(2,5,3)),(1,(4,4,4)),(-1,(4,5,1))]⟩],[(1,1,1),(1,2,3),(2,1,4),(2,5,3),(4,4,4),(4,5,1)]⟩),
(61,⟨[⟨1,2,4,1,[(-1,(1,1,1)),(1,(1,2,3)),(1,(2,1,4)),(-1,(2,5,3)),(-1,(4,4,4)),(1,(4,5,1))]⟩],[(1,1,1),(1,3,4),(2,1,4),(2,5,3),(3,3,3),(3,4,5),(4,2,5),(4,5,1)]⟩),
(62,⟨[⟨1,2,4,1,[(-1,(1,1,1)),(1,(1,2,3)),(1,(2,1,4)),(-1,(2,5,3)),(-1,(4,4,4)),(1,(4,5,1))]⟩],[(1,2,3),(1,3,5),(3,3,3),(3,4,5)]⟩),
(63,⟨[⟨0,0,5,-1,[(-1,(0,1,3)),(1,(1,2,3)),(-1,(1,3,4)),(1,(2,1,4)),(-1,(2,2,2)),(1,(5,3,2))]⟩],[(0,1,3),(1,2,3),(1,3,4),(2,1,4),(2,2,2),(5,3,2)]⟩),
(64,⟨[⟨1,2,4,-1,[(1,(1,1,1)),(-1,(1,2,3)),(-1,(2,1,4)),(1,(2,5,3)),(1,(4,4,4)),(-1,(4,5,1))]⟩],[(1,2,3),(1,3,5),(3,3,3),(3,4,5)]⟩),
(65,⟨[⟨0,3,4,-1,[(-1,(1,1,1)),(1,(1,2,3)),(1,(2,1,4)),(-1,(2,5,3)),(-1,(3,2,4)),(1,(4,5,1))]⟩],[(1,1,1),(1,2,3),(2,1,4),(2,5,3),(3,2,4),(4,5,1)]⟩),
(66,⟨[⟨1,1,4,-1,[(1,(0,0,0)),(-1,(0,1,2)),(1,(2,2,2)),(-1,(2,5,0)),(-1,(3,2,1)),(1,(3,4,5)),(-1,(4,0,5)),(1,(4,5,1))]⟩],[(0,0,0),(0,1,2),(2,2,2),(2,5,0),(3,2,1),(3,4,5),(4,0,5),(4,5,1)]⟩),
(67,⟨[⟨1,2,4,1,[(-1,(1,1,1)),(1,(1,2,3)),(1,(2,1,4)),(-1,(2,5,3)),(-1,(4,4,4)),(1,(4,5,1))]⟩],[(0,0,0),(0,1,2),(1,1,1),(1,2,3),(2,2,2),(2,5,3),(3,2,0),(3,4,5),(4,0,5),(4,5,1)]⟩),
(68,⟨[⟨0,4,5,1,[(1,(2,2,2)),(-1,(2,5,3)),(-1,(3,2,1)),(1,(3,3,3)),(1,(4,5,1)),(-1,(5,3,2))]⟩],[(2,2,2),(2,5,3),(3,2,1),(3,3,3),(4,5,1),(5,3,2)]⟩),
(69,⟨[⟨0,0,3,-1,[(-1,(0,0,0)),(1,(1,1,1)),(-1,(1,2,3)),(-1,(2,1,4)),(1,(2,5,0)),(1,(3,2,4)),(1,(4,0,3)),(-1,(4,5,1))]⟩],[(0,1,2),(2,1,4),(2,2,2),(3,2,4)]⟩),
(70,⟨[⟨0,0,3,1,[(1,(0,0,0)),(1,(2,2,2)),(-1,(2,5,0)),(-1,(3,2,1)),(-1,(4,0,2)),(1,(4,5,1))]⟩],[(0,0,0),(2,2,2),(2,5,0),(3,2,1),(4,0,2),(4,5,1)]⟩),
(71,⟨[⟨1,2,4,1,[(-1,(1,1,1)),(1,(1,2,3)),(1,(2,1,4)),(-1,(2,5,3)),(-1,(4,4,4)),(1,(4,5,1))]⟩],[(0,0,0),(0,1,5),(1,1,1),(1,2,3),(2,2,2),(2,5,3),(3,2,0),(3,4,5),(4,0,2),(4,5,1)]⟩),
(72,⟨[⟨0,4,5,1,[(1,(2,2,2)),(-1,(2,5,3)),(-1,(3,2,1)),(1,(3,3,3)),(1,(4,5,1)),(-1,(5,3,2))]⟩],[(2,2,2),(2,5,3),(3,2,1),(3,3,3),(4,5,1),(5,3,2)]⟩),
(73,⟨[⟨1,2,4,-1,[(1,(1,1,1)),(-1,(1,2,3)),(-1,(2,1,4)),(1,(2,5,3)),(1,(4,4,4)),(-1,(4,5,1))]⟩],[(1,2,3),(1,3,5),(3,3,3),(3,4,5)]⟩),
(74,⟨[⟨0,0,5,1,[(1,(0,0,0)),(1,(2,2,2)),(-1,(2,5,0)),(-1,(4,0,2)),(1,(4,5,1)),(-1,(5,2,1))]⟩],[(0,1,3),(1,1,1),(1,2,3),(5,2,1)]⟩),
(75,⟨[⟨0,4,5,1,[(-1,(1,1,1)),(1,(1,2,3)),(1,(2,1,4)),(-1,(2,5,3)),(1,(4,5,1)),(-1,(5,2,4))]⟩],[(1,1,1),(1,2,3),(2,1,4),(2,5,3),(4,5,1),(5,2,4)]⟩),
(76,⟨[⟨1,2,4,1,[(-1,(1,1,1)),(1,(1,2,3)),(1,(2,1,4)),(-1,(2,5,3)),(-1,(4,4,4)),(1,(4,5,1))]⟩],[(1,1,1),(1,2,3),(2,1,4),(2,5,3),(4,4,4),(4,5,1)]⟩),
(77,⟨[⟨1,2,5,-1,[(-1,(1,1,1)),(1,(1,4,2)),(1,(2,1,4)),(-1,(2,2,2)),(-1,(4,4,4)),(1,(4,5,1))]⟩],[(1,1,1),(1,4,2),(2,1,4),(2,2,2),(4,4,4),(4,5,1)]⟩),
(78,⟨[⟨0,4,5,-1,[(-1,(1,1,1)),(1,(1,4,2)),(1,(2,1,4)),(-1,(2,2,2)),(-1,(4,4,4)),(1,(5,2,1))]⟩],[(1,1,1),(1,4,2),(2,1,4),(2,2,2),(4,4,4),(5,2,1)]⟩),
(79,⟨[⟨0,0,2,-1,[(-1,(0,0,0)),(1,(2,5,3)),(1,(3,0,1)),(-1,(3,3,3)),(1,(4,3,0)),(-1,(4,5,1))]⟩],[(0,0,0),(2,5,3),(3,0,1),(3,3,3),(4,3,0),(4,5,1)]⟩)
]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
def leafMinorJobs2 : List (Nat × RepeatFast.Chart.Packet) := [
(80,⟨[⟨0,4,5,1,[(1,(1,1,1)),(-1,(1,4,2)),(-1,(2,1,4)),(1,(2,2,2)),(1,(4,4,4)),(-1,(5,2,1))]⟩],[(1,1,1),(1,4,2),(2,1,4),(2,2,2),(4,4,4),(5,2,1)]⟩),
(81,⟨[⟨1,0,2,-1,[(1,(0,0,0)),(-1,(0,1,2)),(1,(1,1,1)),(-1,(1,5,0)),(1,(2,2,2)),(-1,(2,4,3)),(-2,(3,0,1)),(1,(3,3,3)),(1,(3,4,5)),(-1,(4,3,5)),(1,(4,5,1))]⟩],[(0,0,0),(0,1,2),(1,1,1),(1,5,0),(2,2,2),(2,4,3),(3,3,3),(3,4,5),(4,3,5),(4,5,1)]⟩),
(82,⟨[⟨1,0,4,-3,[(-1,(0,0,0)),(1,(0,1,3)),(1,(1,1,1)),(-2,(1,2,3)),(1,(1,5,0)),(-2,(2,1,4)),(2,(2,2,2)),(-2,(3,0,2)),(1,(3,3,3)),(1,(3,4,5)),(-1,(4,3,5)),(2,(4,4,4)),(-1,(4,5,1))]⟩],[(0,0,0),(0,1,3),(1,1,1),(1,5,0),(3,3,3),(3,4,5),(4,3,5),(4,5,1)]⟩),
(83,⟨[⟨1,0,2,1,[(-1,(0,0,0)),(1,(0,1,3)),(-1,(1,1,1)),(1,(1,5,2)),(-1,(2,2,2)),(1,(2,4,0)),(2,(3,0,1)),(-1,(3,3,3)),(-1,(3,4,5)),(1,(4,3,5)),(-1,(4,5,1))]⟩],[(0,0,0),(0,1,3),(1,1,1),(1,5,2),(2,2,2),(2,4,0),(3,3,3),(3,4,5),(4,3,5),(4,5,1)]⟩),
(84,⟨[⟨0,1,2,3,[(1,(1,1,1)),(1,(1,2,3)),(1,(1,5,2)),(-1,(2,1,4)),(-1,(2,2,2)),(-1,(2,4,3)),(1,(4,4,4)),(-1,(4,5,1))]⟩],[(1,1,1),(1,2,3),(1,5,2),(2,1,4),(2,2,2),(2,4,3),(4,4,4),(4,5,1)]⟩),
(85,⟨[⟨0,1,2,-3,[(-1,(0,0,0)),(1,(0,1,3)),(-2,(1,1,1)),(-1,(1,2,3)),(1,(2,1,4)),(2,(2,4,1)),(1,(3,2,0)),(-1,(3,4,5)),(1,(4,0,5)),(-1,(4,4,4))]⟩],[(0,0,0),(0,1,3),(1,2,3),(2,1,4),(3,2,0),(3,4,5),(4,0,5),(4,4,4)]⟩),
(86,⟨[⟨2,0,4,-1,[(-1,(0,0,0)),(1,(0,2,1)),(1,(1,0,2)),(-1,(1,1,1)),(1,(2,1,4)),(-1,(2,2,2))]⟩],[(0,0,0),(0,2,1),(1,0,2),(1,1,1),(2,1,4),(2,2,2)]⟩),
(87,⟨[⟨0,1,5,1,[(1,(1,1,1)),(-1,(2,1,4)),(1,(2,3,5)),(-1,(3,4,5)),(1,(3,5,2)),(1,(4,4,4)),(-1,(4,5,1)),(-1,(5,3,2))]⟩],[(1,1,1),(3,3,3),(3,5,2),(4,1,3),(4,5,1),(5,3,2)]⟩),
(88,⟨[⟨0,3,4,-2,[(-1,(2,1,4)),(1,(2,3,5)),(-1,(3,3,3)),(-1,(3,4,5)),(1,(4,1,3)),(1,(4,4,4))]⟩],[(0,0,0),(0,2,4),(1,0,2),(1,1,1),(2,1,4),(2,2,2),(3,5,0),(4,5,1)]⟩),
(89,⟨[⟨0,3,4,-1,[(-1,(1,1,1)),(1,(1,2,3)),(-1,(2,2,2)),(1,(2,3,1)),(-1,(3,3,3)),(1,(4,1,2))]⟩],[(1,1,1),(1,2,3),(2,2,2),(2,3,1),(3,3,3),(4,1,2)]⟩),
(90,⟨[⟨0,1,4,1,[(1,(1,2,3)),(-1,(2,2,2)),(1,(2,3,1)),(-1,(3,3,3)),(1,(3,5,2)),(-1,(4,5,1))]⟩],[(1,2,3),(2,2,2),(2,3,1),(3,3,3),(3,5,2),(4,5,1)]⟩),
(91,⟨[⟨0,1,4,-1,[(-1,(1,2,3)),(1,(2,2,2)),(-1,(2,3,1)),(1,(3,3,3)),(-1,(3,5,2)),(1,(4,5,1))]⟩],[(1,2,3),(2,2,2),(2,3,1),(3,3,3),(3,5,2),(4,5,1)]⟩),
(92,⟨[⟨2,0,3,-1,[(1,(2,1,4)),(-1,(2,3,1)),(1,(3,3,3)),(-1,(3,5,4)),(-1,(4,1,0)),(1,(4,5,1))]⟩],[(2,1,4),(2,3,1),(3,3,3),(3,5,4),(4,1,0),(4,5,1)]⟩),
(93,⟨[⟨0,3,4,-1,[(-1,(1,1,1)),(1,(1,2,3)),(-1,(2,2,2)),(1,(2,3,1)),(-1,(3,3,3)),(1,(4,1,2))]⟩],[(1,1,1),(1,2,3),(2,2,2),(2,3,1),(3,3,3),(4,1,2)]⟩),
(94,⟨[⟨0,1,4,1,[(1,(1,2,3)),(-1,(2,2,2)),(1,(2,3,1)),(-1,(3,3,3)),(1,(3,5,2)),(-1,(4,5,1))]⟩],[(1,2,3),(2,2,2),(2,3,1),(3,3,3),(3,5,2),(4,5,1)]⟩),
(95,⟨[⟨2,0,4,-1,[(-1,(0,0,0)),(1,(0,2,1)),(1,(1,0,2)),(-1,(1,1,1)),(1,(2,1,4)),(-1,(2,2,2))]⟩],[(0,0,0),(0,2,1),(1,0,2),(1,1,1),(2,1,4),(2,2,2)]⟩),
(96,⟨[⟨1,0,3,-1,[(-1,(0,0,0)),(1,(0,2,1)),(-1,(2,2,2)),(1,(2,4,0)),(-1,(3,4,5)),(1,(3,5,2)),(1,(4,3,5)),(-1,(4,5,1))]⟩],[(0,0,0),(0,2,1),(2,2,2),(2,4,0),(3,4,5),(3,5,2),(4,3,5),(4,5,1)]⟩),
(97,⟨[⟨0,0,3,-1,[(-1,(0,2,1)),(1,(2,2,2)),(-1,(2,4,3)),(1,(3,3,3)),(1,(3,4,5)),(-1,(3,5,2)),(-1,(4,3,5)),(1,(4,5,1))]⟩],[(0,2,1),(2,2,2),(2,4,3),(3,3,3),(3,4,5),(3,5,2),(4,3,5),(4,5,1)]⟩),
(98,⟨[⟨1,2,4,1,[(-1,(1,1,1)),(1,(1,2,3)),(1,(2,1,4)),(-1,(2,5,3)),(-1,(4,4,4)),(1,(4,5,1))]⟩],[(1,1,1),(1,2,3),(2,1,4),(2,5,3),(4,4,4),(4,5,1)]⟩),
(99,⟨[⟨0,0,4,-1,[(-1,(0,2,4)),(-1,(1,1,1)),(1,(1,2,3)),(1,(2,1,4)),(-1,(2,5,3)),(1,(4,5,1))]⟩],[(0,2,4),(1,1,1),(1,2,3),(2,1,4),(2,5,3),(4,5,1)]⟩),
(100,⟨[⟨1,2,4,-1,[(1,(0,0,0)),(-1,(0,2,1)),(-1,(1,0,5)),(1,(1,1,1)),(-1,(3,1,0)),(1,(3,4,5))]⟩],[(0,0,0),(0,2,1),(1,0,5),(1,1,1),(3,1,0),(3,4,5)]⟩),
(101,⟨[⟨1,0,3,1,[(1,(0,0,0)),(-1,(0,2,5)),(-1,(1,1,1)),(1,(1,2,3)),(1,(2,1,4)),(-1,(2,5,0)),(-1,(3,3,3)),(1,(3,4,5)),(-1,(4,4,4)),(1,(4,5,1))]⟩],[(0,0,0),(0,2,5),(1,1,1),(1,2,3),(2,1,4),(2,5,0),(3,3,3),(3,4,5),(4,4,4),(4,5,1)]⟩),
(102,⟨[⟨0,1,5,1,[(1,(1,1,1)),(-1,(2,1,4)),(1,(2,3,5)),(-1,(3,4,5)),(1,(3,5,2)),(1,(4,4,4)),(-1,(4,5,1)),(-1,(5,3,2))]⟩],[(1,1,1),(2,1,4),(2,3,5),(3,4,5),(3,5,2),(4,4,4),(4,5,1),(5,3,2)]⟩),
(103,⟨[⟨0,4,5,1,[(-1,(1,2,3)),(1,(1,3,4)),(-1,(2,1,4)),(1,(2,2,2)),(1,(4,1,3)),(-1,(5,3,2))]⟩],[(1,2,3),(1,3,4),(2,1,4),(2,2,2),(4,1,3),(5,3,2)]⟩),
(104,⟨[⟨2,0,3,1,[(1,(0,0,0)),(-1,(0,2,1)),(1,(2,2,2)),(-1,(2,4,3)),(1,(3,4,5)),(-1,(3,5,2)),(-1,(4,0,5)),(1,(4,5,1))]⟩],[(0,0,0),(0,2,1),(2,2,2),(2,4,3),(3,4,5),(3,5,2),(4,0,5),(4,5,1)]⟩),
(105,⟨[⟨0,0,4,-1,[(-1,(0,2,5)),(1,(2,2,2)),(-1,(2,4,1)),(1,(3,4,5)),(-1,(3,5,2)),(1,(4,5,1))]⟩],[(0,2,5),(1,2,3),(1,3,4),(3,3,3),(3,4,5),(4,4,4)]⟩),
(106,⟨[⟨1,0,1,1,[(1,(0,0,0)),(-1,(0,2,1)),(1,(2,2,2)),(-1,(2,4,0)),(1,(3,4,5)),(-1,(3,5,2)),(-1,(4,1,5)),(1,(4,5,1))]⟩],[(0,0,0),(0,2,1),(2,2,2),(2,4,0),(3,4,5),(3,5,2),(4,1,5),(4,5,1)]⟩),
(107,⟨[⟨1,1,3,2,[(1,(1,2,3)),(-1,(1,3,5)),(1,(2,1,4)),(-1,(2,2,2)),(-1,(3,3,3)),(1,(3,4,5)),(1,(4,1,2)),(-1,(4,4,4))]⟩],[(1,1,1),(1,2,3),(2,1,4),(2,2,2),(3,3,3),(3,5,4),(4,1,2),(4,5,1)]⟩),
(108,⟨[⟨0,1,2,-5,[(-2,(1,1,1)),(-2,(1,2,3)),(-1,(1,3,5)),(2,(2,1,4)),(2,(2,2,2)),(1,(2,4,3)),(1,(3,3,3)),(1,(3,4,5)),(-2,(3,5,2)),(-2,(4,4,4)),(2,(4,5,1))]⟩],[(1,3,5),(2,4,3),(3,3,3),(3,4,5)]⟩),
(109,⟨[⟨0,1,2,-5,[(-2,(1,1,1)),(-2,(1,2,3)),(-1,(1,3,5)),(2,(2,1,4)),(2,(2,2,2)),(1,(2,4,3)),(1,(3,3,3)),(1,(3,4,5)),(-2,(3,5,2)),(-2,(4,4,4)),(2,(4,5,1))]⟩],[(1,3,5),(2,4,3),(3,3,3),(3,4,5)]⟩),
(110,⟨[⟨1,0,5,1,[(1,(0,0,0)),(-1,(0,2,5)),(1,(2,2,2)),(-1,(2,4,0)),(1,(3,4,5)),(-1,(3,5,2))]⟩],[(0,0,0),(0,2,5),(2,2,2),(2,4,0),(3,4,5),(3,5,2)]⟩),
(111,⟨[⟨0,0,4,-1,[(-1,(0,2,5)),(1,(2,2,2)),(-1,(2,4,1)),(1,(3,4,5)),(-1,(3,5,2)),(1,(4,5,1))]⟩],[(0,2,5),(1,2,3),(1,3,4),(3,3,3),(3,4,5),(4,4,4)]⟩),
(112,⟨[⟨1,0,4,-1,[(-1,(0,0,0)),(1,(0,2,5)),(1,(1,1,1)),(-1,(1,2,3)),(-1,(2,1,4)),(1,(2,4,3)),(-1,(3,4,5)),(1,(3,5,0)),(1,(4,4,4)),(-1,(4,5,1))]⟩],[(0,0,0),(0,2,5),(1,1,1),(1,2,3),(2,1,4),(2,4,3),(3,4,5),(3,5,0),(4,4,4),(4,5,1)]⟩),
(113,⟨[⟨0,3,4,-1,[(1,(0,0,0)),(-1,(0,2,1)),(1,(2,2,2)),(-1,(2,5,0)),(-1,(3,0,2)),(1,(4,5,1))]⟩],[(0,0,0),(0,2,1),(2,2,2),(2,5,0),(3,0,2),(4,5,1)]⟩),
(114,⟨[⟨1,2,4,1,[(-1,(1,1,1)),(1,(1,2,3)),(1,(2,1,4)),(-1,(2,5,3)),(-1,(4,4,4)),(1,(4,5,1))]⟩],[(1,1,1),(1,2,3),(2,1,4),(2,5,3),(4,4,4),(4,5,1)]⟩),
(115,⟨[⟨1,0,1,-1,[(-1,(0,0,0)),(1,(0,2,1)),(-1,(2,2,2)),(1,(2,5,0)),(1,(4,1,2)),(-1,(4,5,1))]⟩],[(0,0,0),(0,2,1),(2,2,2),(2,5,0),(4,1,2),(4,5,1)]⟩),
(116,⟨[⟨1,2,4,1,[(-1,(1,1,1)),(1,(1,2,3)),(1,(2,1,4)),(-1,(2,5,3)),(-1,(4,4,4)),(1,(4,5,1))]⟩],[(1,2,3),(1,3,5),(3,3,3),(3,4,5)]⟩),
(117,⟨[⟨1,0,1,1,[(1,(0,0,0)),(-1,(0,2,4)),(-1,(1,1,1)),(1,(1,2,3)),(1,(2,1,4)),(-1,(2,5,0)),(-1,(4,1,3)),(1,(4,5,1))]⟩],[(0,0,0),(0,2,4),(1,1,1),(1,2,3),(2,1,4),(2,5,0),(4,1,3),(4,5,1)]⟩),
(118,⟨[⟨0,0,4,1,[(1,(0,2,4)),(1,(1,1,1)),(-1,(1,2,3)),(-1,(2,1,4)),(1,(2,5,3)),(-1,(4,5,1))]⟩],[(0,2,4),(2,1,4),(2,2,2),(4,1,2)]⟩),
(119,⟨[⟨0,0,4,1,[(1,(0,2,4)),(1,(1,1,1)),(-1,(1,2,3)),(-1,(2,1,4)),(1,(2,5,3)),(-1,(4,5,1))]⟩],[(0,2,4),(1,2,3),(1,3,5),(3,3,3),(3,4,5),(4,4,4)]⟩)
]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
def leafMinorJobs3 : List (Nat × RepeatFast.Chart.Packet) := [
(120,⟨[⟨1,1,2,1,[(1,(0,0,0)),(-1,(0,2,5)),(1,(2,1,4)),(-1,(2,5,0)),(-1,(3,0,1)),(1,(3,4,5)),(-1,(4,4,4)),(1,(4,5,1))]⟩],[(0,0,0),(0,2,5),(2,1,4),(2,5,0),(3,0,1),(3,4,5),(4,4,4),(4,5,1)]⟩),
(121,⟨[⟨1,2,4,1,[(-1,(1,1,1)),(1,(1,2,3)),(1,(2,1,4)),(-1,(2,5,3)),(-1,(4,4,4)),(1,(4,5,1))]⟩],[(2,1,4),(2,2,2),(4,1,2),(4,4,4)]⟩),
(122,⟨[⟨1,2,4,1,[(-1,(1,1,1)),(1,(1,2,3)),(1,(2,1,4)),(-1,(2,5,3)),(-1,(4,4,4)),(1,(4,5,1))]⟩],[(0,0,0),(0,2,5),(1,1,1),(1,2,3),(2,2,2),(2,5,3),(3,0,2),(3,4,5),(4,1,0),(4,5,1)]⟩),
(123,⟨[⟨0,3,4,-1,[(1,(0,0,0)),(-1,(0,2,1)),(1,(2,2,2)),(-1,(2,5,0)),(-1,(3,0,2)),(1,(4,5,1))]⟩],[(0,0,0),(0,2,1),(2,2,2),(2,5,0),(3,0,2),(4,5,1)]⟩),
(124,⟨[⟨2,2,5,-1,[(-1,(0,0,0)),(1,(0,2,1)),(-1,(2,2,2)),(1,(2,5,0)),(1,(4,0,5)),(-1,(4,5,1))]⟩],[(0,0,0),(0,2,1),(2,2,2),(2,5,0),(4,0,5),(4,5,1)]⟩),
(125,⟨[⟨1,2,4,-1,[(1,(1,1,1)),(-1,(1,2,3)),(-1,(2,1,4)),(1,(2,5,3)),(1,(4,4,4)),(-1,(4,5,1))]⟩],[(1,1,1),(1,2,3),(2,1,4),(2,5,3),(4,4,4),(4,5,1)]⟩),
(126,⟨[⟨0,0,4,1,[(1,(0,2,4)),(1,(1,1,1)),(-1,(1,2,3)),(-1,(2,1,4)),(1,(2,5,3)),(-1,(4,5,1))]⟩],[(0,2,4),(1,2,3),(1,3,5),(3,3,3),(3,4,5),(4,4,4)]⟩),
(127,⟨[⟨2,4,5,-1,[(-1,(0,0,0)),(1,(0,2,5)),(1,(1,1,1)),(-1,(1,2,3)),(-1,(2,1,4)),(1,(2,5,0)),(1,(4,0,3)),(-1,(4,5,1))]⟩],[(0,0,0),(0,2,5),(1,1,1),(1,2,3),(2,1,4),(2,5,0),(4,0,3),(4,5,1)]⟩),
(128,⟨[⟨1,2,4,1,[(-1,(1,1,1)),(1,(1,2,3)),(1,(2,1,4)),(-1,(2,5,3)),(-1,(4,4,4)),(1,(4,5,1))]⟩],[(0,0,0),(0,2,5),(1,1,1),(1,2,3),(2,2,2),(2,5,3),(3,1,0),(3,4,5),(4,0,2),(4,5,1)]⟩),
(129,⟨[⟨1,2,4,-1,[(1,(1,1,1)),(-1,(1,2,3)),(-1,(2,1,4)),(1,(2,5,3)),(1,(4,4,4)),(-1,(4,5,1))]⟩],[(1,1,1),(1,2,3),(2,1,4),(2,5,3),(4,4,4),(4,5,1)]⟩),
(130,⟨[⟨1,0,1,1,[(1,(0,0,0)),(-1,(0,2,1)),(1,(2,2,2)),(-1,(2,5,0)),(-1,(4,1,2)),(1,(4,5,1))]⟩],[(0,0,0),(0,2,1),(2,2,2),(2,5,0),(4,1,2),(4,5,1)]⟩),
(131,⟨[⟨0,0,4,-1,[(-1,(0,0,0)),(-1,(1,1,1)),(1,(1,4,0)),(1,(3,0,1)),(-1,(3,4,5)),(1,(4,1,5))]⟩],[(0,0,0),(1,1,1),(1,4,0),(3,0,1),(3,4,5),(4,1,5)]⟩),
(132,⟨[⟨0,0,4,1,[(1,(0,2,1)),(-1,(1,1,1)),(1,(1,4,2)),(1,(2,1,4)),(-1,(2,2,2)),(-1,(4,4,4))]⟩],[(0,2,1),(1,1,1),(1,4,2),(2,1,4),(2,2,2),(4,4,4)]⟩),
(133,⟨[⟨0,0,4,1,[(1,(0,2,1)),(-1,(1,1,1)),(1,(1,4,2)),(1,(2,1,4)),(-1,(2,2,2)),(-1,(4,4,4))]⟩],[(0,2,1),(1,1,1),(1,4,2),(2,1,4),(2,2,2),(4,4,4)]⟩),
(134,⟨[⟨1,2,5,-1,[(-1,(1,1,1)),(1,(1,4,2)),(1,(2,1,4)),(-1,(2,2,2)),(-1,(4,4,4)),(1,(4,5,1))]⟩],[(1,1,1),(1,4,2),(2,1,4),(2,2,2),(4,4,4),(4,5,1)]⟩),
(135,⟨[⟨0,0,4,-1,[(-1,(0,2,4)),(-1,(1,1,1)),(1,(1,2,3)),(1,(2,1,4)),(-1,(2,5,3)),(1,(4,5,1))]⟩],[(0,2,4),(1,1,1),(1,2,3),(2,1,4),(2,5,3),(4,5,1)]⟩),
(136,⟨[⟨2,1,2,-1,[(1,(0,0,0)),(-1,(0,2,5)),(1,(2,2,2)),(-1,(2,4,0)),(-1,(3,0,1)),(1,(3,4,5))]⟩],[(0,0,0),(0,2,5),(2,2,2),(2,4,0),(3,0,1),(3,4,5)]⟩),
(137,⟨[⟨0,1,2,-3,[(-1,(1,1,1)),(-1,(1,2,3)),(-1,(1,5,2)),(1,(2,1,4)),(1,(2,2,2)),(1,(2,4,3)),(-1,(4,4,4)),(1,(4,5,1))]⟩],[(1,1,1),(1,2,3),(1,5,2),(2,1,4),(2,2,2),(2,4,3),(4,4,4),(4,5,1)]⟩),
(138,⟨[⟨2,1,5,-1,[(1,(0,0,0)),(-1,(0,2,1)),(1,(2,2,2)),(-1,(2,4,0)),(-1,(3,0,2)),(1,(3,4,5))]⟩],[(0,0,0),(0,2,1),(2,2,2),(2,4,0),(3,0,2),(3,4,5)]⟩),
(139,⟨[⟨0,1,2,-3,[(-1,(1,1,1)),(-1,(1,2,3)),(-1,(1,5,2)),(1,(2,1,4)),(1,(2,2,2)),(1,(2,4,3)),(-1,(4,4,4)),(1,(4,5,1))]⟩],[(1,1,1),(1,2,3),(1,5,2),(2,1,4),(2,2,2),(2,4,3),(4,4,4),(4,5,1)]⟩),
(140,⟨[⟨0,1,2,-3,[(-1,(0,0,0)),(1,(0,2,5)),(-2,(1,1,1)),(-1,(1,2,3)),(1,(2,1,4)),(2,(2,4,1)),(1,(3,1,0)),(-1,(3,4,5)),(1,(4,0,3)),(-1,(4,4,4))]⟩],[(0,0,0),(0,2,5),(1,2,3),(2,1,4),(3,1,0),(3,4,5),(4,0,3),(4,4,4)]⟩),
(141,⟨[⟨0,4,5,-1,[(1,(0,0,0)),(-1,(0,3,1)),(-1,(1,0,2)),(1,(1,1,1)),(-1,(4,1,0)),(1,(5,3,2))]⟩],[(0,0,0),(0,3,1),(1,0,2),(1,1,1),(4,1,0),(5,3,2)]⟩),
(142,⟨[⟨2,1,5,-2,[(-1,(0,0,0)),(1,(0,3,5)),(1,(1,0,2)),(-2,(1,1,1)),(1,(1,2,3)),(1,(2,1,4)),(-1,(2,2,2)),(-1,(3,3,3)),(1,(3,4,5)),(1,(4,1,0)),(-1,(4,4,4))]⟩],[(0,0,0),(0,3,5),(1,0,2),(1,2,3),(2,1,4),(2,2,2),(3,3,3),(3,5,4),(4,1,0),(4,5,1)]⟩),
(143,⟨[⟨2,0,3,-1,[(-1,(1,1,1)),(1,(1,2,3)),(1,(2,1,4)),(-1,(2,4,0)),(1,(3,4,5)),(-1,(3,5,4)),(-1,(4,2,5)),(1,(4,5,1))]⟩],[(0,0,0),(0,3,1),(1,0,2),(1,1,1),(2,1,4),(2,2,2),(3,3,3),(3,4,5),(4,2,5),(4,4,4)]⟩),
(144,⟨[⟨2,0,1,-1,[(1,(2,2,2)),(-1,(2,4,0)),(1,(3,4,5)),(-1,(3,5,2)),(-1,(4,2,5)),(1,(4,5,1))]⟩],[(0,0,0),(0,3,1),(1,0,4),(1,2,3),(3,3,3),(3,4,5),(4,2,5),(4,4,4)]⟩),
(145,⟨[⟨2,1,3,1,[(1,(2,2,2)),(-1,(2,4,3)),(1,(3,4,5)),(-1,(3,5,2)),(-1,(4,2,5)),(1,(4,5,1))]⟩],[(2,2,2),(2,4,3),(3,4,5),(3,5,2),(4,2,5),(4,5,1)]⟩),
(146,⟨[⟨2,0,2,-1,[(1,(2,2,2)),(-1,(2,4,1)),(1,(3,4,5)),(-1,(3,5,0)),(-1,(4,2,5)),(1,(4,5,1))]⟩],[(0,0,0),(0,3,4),(1,0,2),(1,2,3),(3,3,3),(3,4,5),(4,2,5),(4,4,4)]⟩),
(147,⟨[⟨0,0,2,-1,[(-1,(0,3,1)),(1,(1,1,1)),(-1,(1,2,3)),(1,(2,2,2)),(-1,(3,1,2)),(1,(3,3,3))]⟩],[(0,3,1),(1,1,1),(1,2,3),(2,2,2),(3,1,2),(3,3,3)]⟩),
(148,⟨[⟨0,0,2,-1,[(-1,(0,3,1)),(1,(1,1,1)),(-1,(1,2,3)),(1,(2,2,2)),(-1,(3,1,2)),(1,(3,3,3))]⟩],[(0,3,1),(1,1,1),(1,2,3),(2,2,2),(3,1,2),(3,3,3)]⟩),
(149,⟨[⟨1,0,5,-1,[(-1,(0,0,0)),(1,(0,3,4)),(-1,(2,1,4)),(1,(2,5,3)),(1,(3,1,0)),(-1,(3,3,3))]⟩],[(1,0,2),(1,2,3),(2,2,2),(2,5,3)]⟩),
(150,⟨[⟨0,3,4,1,[(1,(1,1,1)),(-1,(1,2,3)),(-1,(2,1,4)),(1,(2,5,3)),(1,(3,2,4)),(-1,(4,5,1))]⟩],[(1,1,1),(1,2,3),(2,1,4),(2,5,3),(3,2,4),(4,5,1)]⟩),
(151,⟨[⟨0,3,4,1,[(1,(1,1,1)),(-1,(1,2,3)),(-1,(2,1,4)),(1,(2,5,3)),(1,(3,2,4)),(-1,(4,5,1))]⟩],[(2,1,4),(2,2,2),(3,2,4),(4,1,2)]⟩),
(152,⟨[⟨0,1,4,3,[(-1,(0,0,0)),(1,(0,3,4)),(1,(1,0,2)),(1,(1,1,1)),(1,(1,2,3)),(-1,(2,2,2)),(1,(2,5,0)),(-1,(3,3,3)),(1,(3,4,5)),(-1,(4,1,5)),(-1,(4,4,4)),(-1,(4,5,1))]⟩],[(0,0,0),(0,3,4),(1,0,2),(1,1,1),(1,2,3),(2,2,2),(2,5,0),(3,3,3),(3,4,5),(4,1,5),(4,4,4),(4,5,1)]⟩),
(153,⟨[⟨0,4,5,-1,[(-1,(2,2,2)),(1,(2,5,3)),(1,(3,2,1)),(-1,(3,3,3)),(-1,(4,5,1)),(1,(5,3,2))]⟩],[(2,2,2),(2,5,3),(3,2,1),(3,3,3),(4,5,1),(5,3,2)]⟩),
(154,⟨[⟨0,4,5,1,[(1,(2,2,2)),(-1,(2,5,3)),(-1,(3,2,1)),(1,(3,3,3)),(1,(4,5,1)),(-1,(5,3,2))]⟩],[(1,1,1),(1,2,3),(3,2,1),(3,3,3),(4,1,2),(5,3,2)]⟩),
(155,⟨[⟨0,3,4,1,[(1,(1,1,1)),(-1,(1,2,3)),(-1,(2,1,4)),(1,(2,5,3)),(1,(3,2,4)),(-1,(4,5,1))]⟩],[(1,1,1),(1,2,3),(2,1,4),(2,5,3),(3,2,4),(4,5,1)]⟩),
(156,⟨[⟨0,4,5,1,[(1,(2,2,2)),(-1,(2,5,3)),(-1,(3,2,1)),(1,(3,3,3)),(1,(4,5,1)),(-1,(5,3,2))]⟩],[(1,1,1),(1,2,3),(3,2,1),(3,3,3),(4,1,2),(5,3,2)]⟩),
(157,⟨[⟨1,0,2,-1,[(1,(2,2,2)),(-1,(2,4,1)),(1,(3,4,5)),(-1,(3,5,2)),(-1,(4,0,5)),(1,(4,5,1))]⟩],[(2,2,2),(2,4,1),(3,4,5),(3,5,2),(4,0,5),(4,5,1)]⟩),
(158,⟨[⟨0,4,5,-1,[(1,(1,1,1)),(-1,(1,2,3)),(-1,(2,1,4)),(1,(2,5,3)),(-1,(4,5,1)),(1,(5,2,4))]⟩],[(1,1,1),(1,2,3),(2,1,4),(2,5,3),(4,5,1),(5,2,4)]⟩),
(159,⟨[⟨1,2,4,1,[(-1,(1,1,1)),(1,(1,2,3)),(1,(2,1,4)),(-1,(2,5,3)),(-1,(4,4,4)),(1,(4,5,1))]⟩],[(1,1,1),(1,2,3),(2,1,4),(2,5,3),(4,4,4),(4,5,1)]⟩)
]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
def leafMinorJobs4 : List (Nat × RepeatFast.Chart.Packet) := [
(160,⟨[⟨0,4,5,1,[(-1,(1,1,1)),(1,(1,2,3)),(1,(2,1,4)),(-1,(2,5,3)),(1,(4,5,1)),(-1,(5,2,4))]⟩],[(2,1,4),(2,2,2),(4,1,2),(5,2,4)]⟩),
(161,⟨[⟨1,2,4,1,[(-1,(1,1,1)),(1,(1,2,3)),(1,(2,1,4)),(-1,(2,5,3)),(-1,(4,4,4)),(1,(4,5,1))]⟩],[(2,1,4),(2,2,2),(4,1,2),(4,4,4)]⟩),
(162,⟨[⟨0,4,5,1,[(1,(1,1,1)),(-1,(1,4,2)),(-1,(2,1,4)),(1,(2,2,2)),(1,(4,4,4)),(-1,(5,2,1))]⟩],[(1,1,1),(1,2,3),(4,1,3),(5,2,1)]⟩),
(163,⟨[⟨0,4,5,1,[(-1,(1,1,1)),(1,(1,2,3)),(1,(2,1,4)),(-1,(2,5,3)),(1,(4,5,1)),(-1,(5,2,4))]⟩],[(1,1,1),(1,2,3),(2,1,4),(2,5,3),(4,5,1),(5,2,4)]⟩),
(164,⟨[⟨1,2,5,-1,[(-1,(1,1,1)),(1,(1,4,2)),(1,(2,1,4)),(-1,(2,2,2)),(-1,(4,4,4)),(1,(4,5,1))]⟩],[(0,0,0),(0,3,1),(1,1,1),(1,2,3),(2,1,4),(2,5,0),(3,0,4),(3,3,3)]⟩),
(165,⟨[⟨1,2,4,-1,[(1,(1,1,1)),(-1,(1,2,3)),(-1,(2,1,4)),(1,(2,5,3)),(1,(4,4,4)),(-1,(4,5,1))]⟩],[(1,1,1),(1,2,3),(2,1,4),(2,5,3),(4,4,4),(4,5,1)]⟩),
(166,⟨[⟨0,0,2,-1,[(-1,(0,3,1)),(1,(1,1,1)),(-1,(1,2,3)),(1,(2,2,2)),(-1,(3,1,2)),(1,(3,3,3))]⟩],[(0,3,1),(1,1,1),(1,2,3),(2,2,2),(3,1,2),(3,3,3)]⟩),
(167,⟨[⟨0,4,5,1,[(-1,(1,1,1)),(1,(1,2,3)),(1,(2,1,4)),(-1,(2,5,3)),(1,(4,5,1)),(-1,(5,2,4))]⟩],[(1,1,1),(1,2,3),(2,1,4),(2,5,3),(4,5,1),(5,2,4)]⟩),
(168,⟨[⟨1,2,4,1,[(-1,(1,1,1)),(1,(1,2,3)),(1,(2,1,4)),(-1,(2,5,3)),(-1,(4,4,4)),(1,(4,5,1))]⟩],[(0,0,0),(0,3,4),(1,2,3),(1,4,0),(3,3,3),(3,4,5),(4,0,5),(4,4,4)]⟩),
(169,⟨[⟨0,4,5,1,[(1,(1,1,1)),(-1,(1,4,2)),(-1,(2,1,4)),(1,(2,2,2)),(1,(4,4,4)),(-1,(5,2,1))]⟩],[(1,1,1),(1,4,2),(2,1,4),(2,2,2),(4,4,4),(5,2,1)]⟩),
(170,⟨[⟨2,0,4,1,[(1,(0,0,0)),(-1,(0,3,1)),(1,(1,1,1)),(-1,(1,2,3)),(-1,(2,1,4)),(1,(2,2,2)),(-1,(3,0,2)),(1,(3,3,3))]⟩],[(0,0,0),(0,3,1),(1,1,1),(1,2,3),(2,1,4),(2,2,2),(3,0,2),(3,3,3)]⟩),
(171,⟨[⟨1,0,2,-1,[(1,(0,0,0)),(-1,(0,3,5)),(1,(1,1,1)),(-1,(1,5,0)),(1,(2,2,2)),(-1,(2,4,3)),(-2,(3,0,1)),(1,(3,3,3)),(1,(3,4,5)),(-1,(4,1,2)),(1,(4,5,1))]⟩],[(0,0,0),(0,3,5),(1,1,1),(1,5,0),(2,2,2),(2,4,3),(3,3,3),(3,4,5),(4,1,2),(4,5,1)]⟩),
(172,⟨[⟨1,0,2,1,[(-1,(0,0,0)),(1,(0,3,5)),(-1,(1,1,1)),(1,(1,5,2)),(-1,(2,2,2)),(1,(2,4,0)),(2,(3,0,1)),(-1,(3,3,3)),(-1,(3,4,5)),(1,(4,1,3)),(-1,(4,5,1))]⟩],[(0,0,0),(0,3,5),(1,1,1),(1,5,2),(2,2,2),(2,4,0),(3,3,3),(3,4,5),(4,1,3),(4,5,1)]⟩),
(173,⟨[⟨0,1,2,3,[(1,(1,1,1)),(1,(1,2,3)),(1,(1,5,2)),(-1,(2,1,4)),(-1,(2,2,2)),(-1,(2,4,3)),(1,(4,4,4)),(-1,(4,5,1))]⟩],[(1,1,1),(1,2,3),(1,5,2),(2,1,4),(2,2,2),(2,4,3),(4,4,4),(4,5,1)]⟩),
(174,⟨[⟨0,1,2,-3,[(-1,(1,1,1)),(-1,(1,2,3)),(-1,(1,5,2)),(1,(2,1,4)),(1,(2,2,2)),(1,(2,4,3)),(-1,(4,4,4)),(1,(4,5,1))]⟩],[(1,1,1),(1,2,3),(1,5,2),(2,1,4),(2,2,2),(2,4,3),(4,4,4),(4,5,1)]⟩),
(175,⟨[⟨0,1,2,3,[(1,(1,1,1)),(1,(1,2,3)),(1,(1,5,2)),(-1,(2,1,4)),(-1,(2,2,2)),(-1,(2,4,3)),(1,(4,4,4)),(-1,(4,5,1))]⟩],[(1,1,1),(1,2,3),(1,5,2),(2,1,4),(2,2,2),(2,4,3),(4,4,4),(4,5,1)]⟩),
(176,⟨[⟨0,0,4,-1,[(-1,(0,0,0)),(-1,(2,2,2)),(1,(2,4,0)),(1,(3,0,2)),(-1,(3,4,5)),(1,(4,2,5))]⟩],[(0,0,0),(2,2,2),(2,4,0),(3,0,2),(3,4,5),(4,2,5)]⟩),
(177,⟨[⟨1,0,5,-1,[(1,(2,2,2)),(-1,(2,4,1)),(-1,(3,0,2)),(1,(3,4,5)),(-1,(4,2,5)),(1,(4,5,1))]⟩],[(0,0,0),(0,3,4),(1,2,3),(1,5,0),(3,3,3),(3,4,5),(4,2,5),(4,4,4)]⟩),
(178,⟨[⟨0,0,1,1,[(1,(0,0,0)),(-1,(1,5,2)),(1,(2,2,2)),(-1,(2,4,0)),(-1,(3,0,1)),(1,(3,4,5)),(-1,(4,2,5)),(1,(4,5,1))]⟩],[(0,3,4),(1,2,3),(3,3,3),(3,4,5),(4,2,5),(4,4,4)]⟩),
(179,⟨[⟨0,0,2,-1,[(-1,(0,3,1)),(1,(1,1,1)),(-1,(1,2,3)),(1,(2,2,2)),(-1,(3,1,2)),(1,(3,3,3))]⟩],[(0,3,1),(1,1,1),(1,2,3),(2,2,2),(3,1,2),(3,3,3)]⟩),
(180,⟨[⟨1,0,4,-1,[(-1,(0,0,0)),(1,(0,3,4)),(-1,(2,1,4)),(1,(2,4,3)),(1,(3,1,0)),(-1,(3,3,3))]⟩],[(0,0,0),(0,3,4),(2,1,4),(2,4,3),(3,1,0),(3,3,3)]⟩),
(181,⟨[⟨1,3,4,1,[(1,(1,1,1)),(-1,(1,2,3)),(1,(2,2,2)),(-1,(2,4,1)),(-1,(3,1,2)),(1,(3,3,3))]⟩],[(1,1,1),(1,2,3),(2,2,2),(2,4,1),(3,1,2),(3,3,3)]⟩),
(182,⟨[⟨0,3,4,2,[(1,(2,1,4)),(-1,(2,3,5)),(1,(3,3,3)),(1,(3,4,5)),(-1,(4,1,3)),(-1,(4,4,4))]⟩],[(0,0,0),(0,4,1),(1,0,2),(1,2,3),(2,2,2),(2,3,5),(3,3,3),(3,4,5),(3,5,0),(4,5,1)]⟩),
(183,⟨[⟨2,0,4,-1,[(1,(2,1,4)),(-1,(2,3,1)),(1,(3,3,3)),(-1,(3,5,0)),(-1,(4,1,3)),(1,(4,5,1))]⟩],[(2,1,4),(2,3,1),(3,3,3),(3,5,0),(4,1,3),(4,5,1)]⟩),
(184,⟨[⟨1,0,3,-1,[(-1,(0,0,0)),(1,(0,4,2)),(-1,(2,2,2)),(1,(2,3,1)),(-1,(3,4,5)),(1,(3,5,0)),(1,(4,2,5)),(-1,(4,5,1))]⟩],[(1,0,4),(1,1,1),(2,1,4),(2,3,1)]⟩),
(185,⟨[⟨0,1,3,-2,[(1,(0,0,0)),(-1,(0,4,3)),(-1,(1,0,4)),(-1,(1,1,1)),(1,(2,1,4)),(-1,(2,5,0)),(1,(3,3,3)),(1,(3,4,5)),(-1,(4,3,5)),(1,(4,5,1))]⟩],[(1,2,3),(2,1,4),(2,2,2),(3,1,2),(3,3,3),(3,4,5),(4,3,5),(4,4,4)]⟩),
(186,⟨[⟨0,1,3,-2,[(1,(0,0,0)),(-1,(0,4,1)),(-1,(1,0,2)),(-1,(1,2,3)),(1,(2,2,2)),(-1,(2,5,0)),(1,(3,3,3)),(1,(3,4,5)),(-1,(4,3,5)),(1,(4,5,1))]⟩],[(1,2,3),(3,2,4),(3,3,3),(3,4,5),(4,3,5),(4,4,4)]⟩),
(187,⟨[⟨1,0,3,1,[(1,(0,0,0)),(-1,(0,4,2)),(1,(2,2,2)),(-1,(2,5,0)),(-1,(3,2,1)),(1,(3,4,5)),(-1,(4,3,5)),(1,(4,5,1))]⟩],[(0,0,0),(0,4,2),(2,2,2),(2,5,0),(3,2,1),(3,4,5),(4,3,5),(4,5,1)]⟩),
(188,⟨[⟨1,2,5,-1,[(-1,(0,0,0)),(1,(0,4,2)),(1,(2,0,5)),(-1,(2,2,2)),(-1,(3,4,5)),(1,(3,5,0))]⟩],[(0,0,0),(0,4,2),(2,0,5),(2,2,2),(3,4,5),(3,5,0)]⟩),
(189,⟨[⟨0,0,1,1,[(1,(0,0,0)),(-1,(1,1,1)),(-1,(2,0,5)),(1,(2,1,4)),(1,(3,4,5)),(-1,(3,5,0)),(-1,(4,4,4)),(1,(4,5,1))]⟩],[(0,4,3),(1,2,3),(2,1,4),(2,2,2),(4,1,2),(4,4,4)]⟩),
(190,⟨[⟨1,1,3,2,[(1,(1,2,3)),(-1,(1,3,5)),(1,(2,1,4)),(-1,(2,2,2)),(-1,(3,3,3)),(1,(3,4,5)),(1,(4,1,2)),(-1,(4,4,4))]⟩],[(0,0,0),(0,4,3),(1,2,3),(1,3,5),(2,0,1),(2,2,2),(3,4,5),(3,5,0),(4,1,2),(4,5,1)]⟩),
(191,⟨[⟨1,0,2,-1,[(1,(0,0,0)),(-1,(0,4,2)),(1,(1,1,1)),(-1,(1,3,5)),(1,(2,2,2)),(-1,(2,5,0)),(-2,(3,0,1)),(1,(3,3,3)),(1,(3,4,5)),(-1,(4,1,3)),(1,(4,5,1))]⟩],[(0,0,0),(0,4,2),(1,1,1),(1,3,5),(2,2,2),(2,5,0),(3,3,3),(3,4,5),(4,1,3),(4,5,1)]⟩),
(192,⟨[⟨1,1,2,2,[(-1,(0,0,0)),(1,(0,4,3)),(1,(1,1,1)),(-1,(1,2,3)),(-1,(2,2,2)),(1,(2,5,0)),(1,(3,0,2)),(-1,(3,4,5)),(1,(4,1,5)),(-1,(4,5,1))]⟩],[(1,2,3),(1,3,4),(3,3,3),(3,4,5),(4,1,5),(4,4,4)]⟩),
(193,⟨[⟨0,1,2,2,[(1,(1,2,3)),(1,(1,3,4)),(-1,(2,1,4)),(-1,(2,2,2)),(1,(3,1,2)),(-1,(3,3,3))]⟩,⟨0,1,3,2,[(-1,(0,0,0)),(1,(0,4,3)),(1,(1,1,1)),(1,(1,3,4)),(-1,(2,1,4)),(1,(2,5,0)),(-1,(3,3,3)),(-1,(3,4,5)),(1,(4,0,5)),(-1,(4,5,1))]⟩,⟨0,2,3,-2,[(1,(0,0,0)),(-1,(0,4,3)),(-1,(1,1,1)),(1,(1,2,3)),(-1,(2,2,2)),(-1,(2,5,0)),(1,(3,1,2)),(1,(3,4,5)),(-1,(4,0,5)),(1,(4,5,1))]⟩],[]⟩),
(194,⟨[⟨0,1,2,2,[(1,(1,2,3)),(1,(1,3,4)),(-1,(2,1,4)),(-1,(2,2,2)),(1,(3,1,2)),(-1,(3,3,3))]⟩,⟨0,1,4,-2,[(-1,(1,2,3)),(-1,(1,3,4)),(1,(3,3,3)),(-1,(3,4,5)),(1,(4,2,5)),(1,(4,4,4))]⟩,⟨0,2,4,-2,[(-1,(2,1,4)),(-1,(2,2,2)),(1,(3,1,2)),(-1,(3,4,5)),(1,(4,2,5)),(1,(4,4,4))]⟩],[]⟩),
(195,⟨[⟨1,1,3,2,[(1,(1,2,3)),(-1,(1,3,5)),(1,(2,1,4)),(-1,(2,2,2)),(-1,(3,3,3)),(1,(3,4,5)),(1,(4,1,2)),(-1,(4,4,4))]⟩],[(1,1,1),(1,2,3),(3,2,1),(3,3,3)]⟩),
(196,⟨[⟨1,0,3,-1,[(1,(1,1,1)),(-1,(1,2,3)),(-1,(2,0,1)),(1,(2,2,2)),(-1,(3,1,2)),(1,(3,3,3))]⟩],[(1,1,1),(1,2,3),(2,0,1),(2,2,2),(3,1,2),(3,3,3)]⟩),
(197,⟨[⟨1,0,2,1,[(-1,(0,0,0)),(1,(0,4,3)),(-1,(1,1,1)),(1,(1,5,0)),(-1,(2,2,2)),(1,(2,3,5)),(2,(3,0,1)),(-1,(3,3,3)),(-1,(3,4,5)),(1,(4,1,2)),(-1,(4,5,1))]⟩],[(0,0,0),(0,4,3),(1,1,1),(1,5,0),(2,2,2),(2,3,5),(3,3,3),(3,4,5),(4,1,2),(4,5,1)]⟩),
(198,⟨[⟨1,0,2,-1,[(-1,(0,0,0)),(1,(0,4,3)),(-1,(1,1,1)),(1,(1,5,0)),(-1,(2,2,2)),(1,(2,3,5)),(2,(3,2,1)),(-1,(3,3,3)),(-1,(3,4,5)),(1,(4,1,2)),(-1,(4,5,1))]⟩],[(0,0,0),(0,4,3),(1,1,1),(1,5,0),(2,2,2),(2,3,5),(3,3,3),(3,4,5),(4,1,2),(4,5,1)]⟩),
(199,⟨[⟨0,1,2,3,[(1,(1,1,1)),(1,(1,2,3)),(1,(1,3,2)),(-1,(2,1,3)),(-1,(2,2,2)),(-1,(2,3,1))]⟩],[(1,1,1),(1,2,3),(1,3,2),(2,1,3),(2,2,2),(2,3,1)]⟩)
]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
def leafMinorJobs5 : List (Nat × RepeatFast.Chart.Packet) := [
(200,⟨[⟨2,1,4,2,[(1,(1,1,1)),(-1,(1,3,2)),(-1,(2,1,5)),(1,(2,3,1)),(1,(3,4,5)),(-1,(3,5,4)),(-1,(4,4,4)),(1,(4,5,2))]⟩],[(1,1,1),(1,2,3),(2,1,5),(2,3,1),(3,3,3),(3,4,5),(4,2,1),(4,4,4)]⟩),
(201,⟨[⟨0,3,4,3,[(1,(0,0,0)),(-1,(0,1,3)),(-1,(1,0,5)),(1,(1,1,1)),(1,(2,2,2)),(-1,(2,3,1)),(1,(3,3,3)),(1,(3,4,5)),(1,(3,5,4)),(-1,(4,2,0)),(-1,(4,4,4)),(-1,(4,5,2))]⟩],[(0,0,0),(0,1,3),(1,0,5),(1,1,1),(2,2,2),(2,3,1),(3,3,3),(3,4,5),(3,5,4),(4,2,0),(4,4,4),(4,5,2)]⟩),
(202,⟨[⟨0,0,3,-1,[(-1,(0,1,2)),(1,(1,1,1)),(-1,(1,2,3)),(1,(2,2,2)),(-1,(2,3,1)),(1,(3,3,3))]⟩],[(0,1,2),(1,1,1),(1,2,3),(2,2,2),(2,3,1),(3,3,3)]⟩),
(203,⟨[⟨0,0,3,-1,[(-1,(0,1,2)),(1,(1,1,1)),(-1,(1,2,3)),(1,(2,2,2)),(-1,(2,3,1)),(1,(3,3,3))]⟩],[(0,1,2),(1,1,1),(1,2,3),(2,2,2),(2,3,1),(3,3,3)]⟩),
(204,⟨[⟨0,0,4,-1,[(-1,(0,0,0)),(1,(1,0,5)),(-1,(1,2,3)),(-1,(2,3,1)),(1,(2,4,0)),(1,(3,3,3)),(-1,(3,4,5)),(1,(4,2,1))]⟩],[(0,1,3),(1,1,1),(1,2,3),(4,2,1)]⟩),
(205,⟨[⟨0,2,4,3,[(1,(2,2,2)),(1,(2,3,1)),(1,(2,4,3)),(-1,(3,3,3)),(1,(3,5,4)),(-1,(4,2,1)),(-1,(4,4,4)),(-1,(4,5,2))]⟩],[(2,2,2),(2,3,1),(2,4,3),(3,3,3),(3,5,4),(4,2,1),(4,4,4),(4,5,2)]⟩),
(206,⟨[⟨1,0,3,-1,[(-1,(1,0,4)),(1,(1,2,3)),(1,(2,3,1)),(-1,(2,4,3)),(-1,(4,2,1)),(1,(4,4,4))]⟩],[(1,0,4),(1,2,3),(2,3,1),(2,4,3),(4,2,1),(4,4,4)]⟩),
(207,⟨[⟨0,0,2,1,[(1,(0,0,0)),(-1,(1,0,4)),(1,(1,2,3)),(-1,(2,4,3)),(-1,(4,2,0)),(1,(4,4,4))]⟩],[(0,0,0),(1,0,4),(1,2,3),(2,4,3),(4,2,0),(4,4,4)]⟩),
(208,⟨[⟨0,0,3,-1,[(-1,(0,1,2)),(1,(1,1,1)),(-1,(1,2,3)),(1,(2,2,2)),(-1,(2,3,1)),(1,(3,3,3))]⟩],[(0,1,2),(1,1,1),(1,2,3),(2,2,2),(2,3,1),(3,3,3)]⟩),
(209,⟨[⟨0,0,3,-1,[(-1,(0,1,2)),(1,(1,1,1)),(-1,(1,2,3)),(1,(2,2,2)),(-1,(2,3,1)),(1,(3,3,3))]⟩],[(0,1,2),(1,1,1),(1,2,3),(2,2,2),(2,3,1),(3,3,3)]⟩),
(210,⟨[⟨0,0,3,1,[(1,(0,1,2)),(-1,(1,1,1)),(1,(1,2,3)),(-1,(2,2,2)),(1,(2,3,1)),(-1,(3,3,3))]⟩],[(0,1,2),(1,1,1),(1,2,3),(2,2,2),(2,3,1),(3,3,3)]⟩),
(211,⟨[⟨0,0,3,-1,[(-1,(0,1,2)),(1,(1,1,1)),(-1,(1,2,3)),(1,(2,2,2)),(-1,(2,3,1)),(1,(3,3,3))]⟩],[(0,1,2),(1,1,1),(1,2,3),(2,2,2),(2,3,1),(3,3,3)]⟩),
(212,⟨[⟨0,0,3,1,[(1,(0,1,2)),(-1,(1,1,1)),(1,(1,2,3)),(-1,(2,2,2)),(1,(2,3,1)),(-1,(3,3,3))]⟩],[(0,1,2),(1,1,1),(1,2,3),(2,2,2),(2,3,1),(3,3,3)]⟩),
(213,⟨[⟨0,0,3,1,[(1,(0,1,2)),(-1,(1,1,1)),(1,(1,2,3)),(-1,(2,2,2)),(1,(2,3,1)),(-1,(3,3,3))]⟩],[(0,1,2),(1,1,1),(1,2,3),(2,2,2),(2,3,1),(3,3,3)]⟩),
(214,⟨[⟨0,2,4,-3,[(-1,(2,2,2)),(-1,(2,3,1)),(-1,(2,5,4)),(1,(3,2,1)),(-1,(3,4,5)),(1,(4,3,5)),(1,(4,4,4)),(1,(4,5,2))]⟩],[(2,2,2),(2,3,1),(2,5,4),(3,2,1),(3,4,5),(4,3,5),(4,4,4),(4,5,2)]⟩),
(215,⟨[⟨1,3,4,-2,[(1,(0,0,0)),(-1,(0,1,5)),(-1,(1,0,2)),(1,(1,1,1)),(1,(2,2,2)),(-1,(2,3,1)),(-1,(3,2,4)),(1,(3,4,5)),(-1,(4,3,0)),(1,(4,4,4))]⟩],[(0,0,0),(0,1,5),(1,0,2),(1,1,1),(2,3,1),(2,5,3),(3,3,3),(3,4,5),(4,3,0),(4,5,2)]⟩),
(216,⟨[⟨0,0,3,-1,[(-1,(0,1,2)),(1,(1,1,1)),(-1,(1,2,3)),(1,(2,2,2)),(-1,(2,3,1)),(1,(3,3,3))]⟩],[(0,1,2),(1,1,1),(1,2,3),(2,2,2),(2,3,1),(3,3,3)]⟩),
(217,⟨[⟨0,0,3,-1,[(-1,(0,1,2)),(1,(1,1,1)),(-1,(1,2,3)),(1,(2,2,2)),(-1,(2,3,1)),(1,(3,3,3))]⟩],[(0,1,2),(1,1,1),(1,2,3),(2,2,2),(2,3,1),(3,3,3)]⟩),
(218,⟨[⟨0,0,3,1,[(1,(0,1,2)),(-1,(1,1,1)),(1,(1,2,3)),(-1,(2,2,2)),(1,(2,3,1)),(-1,(3,3,3))]⟩],[(0,1,2),(1,1,1),(1,2,3),(2,2,2),(2,3,1),(3,3,3)]⟩),
(219,⟨[⟨0,0,3,1,[(1,(0,1,2)),(-1,(1,1,1)),(1,(1,2,3)),(-1,(2,2,2)),(1,(2,3,1)),(-1,(3,3,3))]⟩],[(0,1,2),(1,1,1),(1,2,3),(2,2,2),(2,3,1),(3,3,3)]⟩),
(220,⟨[⟨0,0,3,1,[(1,(0,1,2)),(-1,(1,1,1)),(1,(1,2,3)),(-1,(2,2,2)),(1,(2,3,1)),(-1,(3,3,3))]⟩],[(0,1,2),(1,1,1),(1,2,3),(2,2,2),(2,3,1),(3,3,3)]⟩),
(221,⟨[⟨0,0,3,1,[(1,(0,1,2)),(-1,(1,1,1)),(1,(1,2,3)),(-1,(2,2,2)),(1,(2,3,1)),(-1,(3,3,3))]⟩],[(0,1,2),(1,1,1),(1,2,3),(2,2,2),(2,3,1),(3,3,3)]⟩),
(222,⟨[⟨0,0,3,1,[(1,(0,1,2)),(-1,(1,1,1)),(1,(1,2,3)),(-1,(2,2,2)),(1,(2,3,1)),(-1,(3,3,3))]⟩],[(0,1,2),(1,1,1),(1,2,3),(2,2,2),(2,3,1),(3,3,3)]⟩),
(223,⟨[⟨0,0,3,1,[(1,(0,1,2)),(-1,(1,1,1)),(1,(1,2,3)),(-1,(2,2,2)),(1,(2,3,1)),(-1,(3,3,3))]⟩],[(0,1,2),(1,1,1),(1,2,3),(2,2,2),(2,3,1),(3,3,3)]⟩),
(224,⟨[⟨0,0,3,1,[(1,(0,1,2)),(-1,(1,1,1)),(1,(1,2,3)),(-1,(2,2,2)),(1,(2,3,1)),(-1,(3,3,3))]⟩],[(0,1,2),(1,1,1),(1,2,3),(2,2,2),(2,3,1),(3,3,3)]⟩),
(225,⟨[⟨0,0,3,1,[(1,(0,1,2)),(-1,(1,1,1)),(1,(1,2,3)),(-1,(2,2,2)),(1,(2,3,1)),(-1,(3,3,3))]⟩],[(0,1,2),(1,1,1),(1,2,3),(2,2,2),(2,3,1),(3,3,3)]⟩),
(226,⟨[⟨0,3,4,3,[(1,(0,0,0)),(-1,(0,1,3)),(1,(1,1,1)),(-1,(1,3,0)),(-1,(2,0,5)),(1,(2,2,2)),(1,(3,3,3)),(1,(3,4,5)),(1,(3,5,4)),(-1,(4,2,1)),(-1,(4,4,4)),(-1,(4,5,2))]⟩],[(0,0,0),(0,1,3),(1,1,1),(1,3,0),(2,0,5),(2,2,2),(3,3,3),(3,4,5),(3,5,4),(4,2,1),(4,4,4),(4,5,2)]⟩),
(227,⟨[⟨0,0,4,1,[(1,(0,1,3)),(-1,(1,1,1)),(1,(1,3,2)),(-1,(3,3,3)),(1,(3,5,1)),(-1,(4,5,2))]⟩],[(0,1,3),(1,1,1),(1,3,2),(3,3,3),(3,5,1),(4,5,2)]⟩),
(228,⟨[⟨0,0,3,1,[(1,(0,1,2)),(-1,(1,1,1)),(1,(1,2,3)),(-1,(2,2,2)),(1,(2,3,1)),(-1,(3,3,3))]⟩],[(0,1,2),(1,1,1),(1,2,3),(2,2,2),(2,3,1),(3,3,3)]⟩),
(229,⟨[⟨0,0,3,1,[(1,(0,1,2)),(-1,(1,1,1)),(1,(1,2,3)),(-1,(2,2,2)),(1,(2,3,1)),(-1,(3,3,3))]⟩],[(0,1,2),(1,1,1),(1,2,3),(2,2,2),(2,3,1),(3,3,3)]⟩),
(230,⟨[⟨0,0,4,1,[(1,(0,0,0)),(1,(1,2,3)),(-1,(1,4,0)),(-1,(2,0,5)),(1,(2,3,1)),(-1,(3,3,3)),(1,(3,4,5)),(-1,(4,2,1))]⟩],[(0,1,3),(1,1,1),(1,2,3),(4,2,1)]⟩),
(231,⟨[⟨0,2,5,-1,[(-1,(1,1,1)),(1,(1,4,2)),(-1,(2,2,2)),(1,(4,2,1)),(-1,(4,4,4)),(1,(5,1,4))]⟩],[(1,1,1),(1,4,2),(2,2,2),(4,2,1),(4,4,4),(5,1,4)]⟩),
(232,⟨[⟨0,2,5,-1,[(-1,(1,1,1)),(1,(1,4,2)),(-1,(2,2,2)),(1,(4,2,1)),(-1,(4,4,4)),(1,(5,1,4))]⟩],[(1,1,1),(1,4,2),(2,2,2),(4,2,1),(4,4,4),(5,1,4)]⟩),
(233,⟨[⟨0,2,4,-2,[(1,(0,0,0)),(-1,(0,1,3)),(1,(1,1,1)),(-1,(1,4,2)),(-1,(2,3,1)),(-1,(2,5,0)),(-1,(3,0,4)),(1,(3,3,3)),(1,(4,4,4)),(1,(4,5,2))]⟩],[(1,2,3),(1,4,2),(2,2,2),(3,3,3),(3,4,5),(4,3,5)]⟩),
(234,⟨[⟨0,3,4,3,[(1,(0,0,0)),(-1,(0,2,1)),(-1,(1,0,5)),(1,(1,1,1)),(-1,(2,1,3)),(1,(2,2,2)),(1,(3,3,3)),(1,(3,4,5)),(1,(3,5,4)),(-1,(4,3,0)),(-1,(4,4,4)),(-1,(4,5,2))]⟩],[(0,0,0),(0,2,1),(1,0,5),(1,1,1),(2,1,3),(2,2,2),(3,3,3),(3,4,5),(3,5,4),(4,3,0),(4,4,4),(4,5,2)]⟩),
(235,⟨[⟨1,0,5,-1,[(-1,(0,0,0)),(1,(0,2,4)),(-1,(2,2,2)),(1,(2,4,0)),(-1,(4,4,4)),(1,(4,5,2))]⟩],[(0,0,0),(0,2,4),(2,2,2),(2,4,0),(4,4,4),(4,5,2)]⟩),
(236,⟨[⟨0,3,4,3,[(-1,(0,0,0)),(1,(0,2,1)),(1,(1,0,4)),(1,(1,1,1)),(-2,(1,2,3)),(1,(2,2,2)),(-2,(2,3,1)),(1,(2,5,0)),(2,(3,3,3)),(1,(3,4,5)),(-1,(4,1,5)),(-1,(4,4,4)),(-1,(4,5,2))]⟩],[(0,0,0),(0,2,1),(1,0,4),(1,1,1),(2,2,2),(2,5,0),(3,4,5),(4,1,5),(4,4,4),(4,5,2)]⟩),
(237,⟨[⟨0,3,4,3,[(1,(0,0,0)),(-1,(0,2,1)),(1,(1,1,1)),(-1,(1,3,0)),(-1,(2,0,3)),(1,(2,2,2)),(1,(3,3,3)),(1,(3,4,5)),(1,(3,5,4)),(-1,(4,1,5)),(-1,(4,4,4)),(-1,(4,5,2))]⟩],[(0,0,0),(0,2,1),(1,1,1),(1,3,0),(2,0,3),(2,2,2),(3,3,3),(3,4,5),(3,5,4),(4,1,5),(4,4,4),(4,5,2)]⟩),
(238,⟨[⟨0,1,5,1,[(1,(1,3,2)),(-1,(3,3,3)),(1,(3,5,4)),(1,(4,1,3)),(-1,(4,5,2)),(-1,(5,1,4))]⟩],[(1,3,2),(3,3,3),(3,5,4),(4,1,3),(4,5,2),(5,1,4)]⟩),
(239,⟨[⟨2,0,2,1,[(-1,(1,1,1)),(1,(1,3,0)),(-1,(3,3,3)),(1,(3,5,1)),(1,(4,1,3)),(-1,(4,5,2))]⟩],[(1,1,1),(1,3,0),(3,3,3),(3,5,1),(4,1,3),(4,5,2)]⟩)
]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
def leafMinorJobs6 : List (Nat × RepeatFast.Chart.Packet) := [
(240,⟨[⟨2,0,2,1,[(-1,(1,1,1)),(1,(1,3,0)),(-1,(3,3,3)),(1,(3,5,1)),(1,(4,1,3)),(-1,(4,5,2))]⟩],[(1,1,1),(1,3,0),(3,3,3),(3,5,1),(4,1,3),(4,5,2)]⟩),
(241,⟨[⟨1,3,4,-1,[(1,(0,0,0)),(-1,(0,2,4)),(1,(1,2,3)),(-1,(1,3,0)),(-1,(4,0,3)),(1,(4,4,4))]⟩],[(0,0,0),(0,2,4),(1,2,3),(1,3,0),(4,0,3),(4,4,4)]⟩),
(242,⟨[⟨1,0,5,1,[(1,(0,0,0)),(-1,(0,2,4)),(1,(2,2,2)),(-1,(2,4,0)),(1,(4,4,4)),(-1,(4,5,2))]⟩],[(0,0,0),(0,2,4),(2,2,2),(2,4,0),(4,4,4),(4,5,2)]⟩),
(243,⟨[⟨2,1,4,1,[(1,(1,1,1)),(-1,(1,3,2)),(1,(3,3,3)),(-1,(3,5,4)),(-1,(4,1,3)),(1,(4,5,2))]⟩],[(1,1,1),(1,3,2),(3,3,3),(3,5,4),(4,1,3),(4,5,2)]⟩),
(244,⟨[⟨1,0,1,-1,[(-1,(0,0,0)),(1,(0,2,4)),(-1,(1,2,3)),(1,(1,4,0)),(1,(4,1,3)),(-1,(4,4,4))]⟩],[(0,0,0),(0,2,4),(1,2,3),(1,4,0),(4,1,3),(4,4,4)]⟩),
(245,⟨[⟨1,0,5,-1,[(-1,(1,0,4)),(1,(1,2,3)),(-1,(2,2,2)),(1,(2,3,4)),(-1,(3,3,3)),(1,(3,5,2))]⟩],[(1,0,4),(1,2,3),(2,2,2),(2,3,4),(3,3,3),(3,5,2)]⟩),
(246,⟨[⟨1,0,5,-1,[(-1,(1,0,4)),(1,(1,2,3)),(-1,(2,2,2)),(1,(2,3,4)),(-1,(3,3,3)),(1,(3,5,2))]⟩],[(1,0,4),(1,2,3),(2,2,2),(2,3,4),(3,3,3),(3,5,2)]⟩),
(247,⟨[⟨0,0,2,1,[(1,(0,0,0)),(-1,(1,0,4)),(1,(1,2,3)),(-1,(2,4,3)),(-1,(4,2,0)),(1,(4,4,4))]⟩],[(0,0,0),(1,0,4),(1,2,3),(2,4,3),(4,2,0),(4,4,4)]⟩),
(248,⟨[⟨1,0,5,-1,[(-1,(1,0,4)),(1,(1,2,3)),(-1,(2,2,2)),(1,(2,3,4)),(-1,(3,3,3)),(1,(3,5,2))]⟩],[(1,0,4),(1,2,3),(2,2,2),(2,3,4),(3,3,3),(3,5,2)]⟩),
(249,⟨[⟨1,0,3,-1,[(-1,(1,0,5)),(1,(1,2,3)),(-1,(2,2,2)),(1,(2,3,4)),(-1,(3,3,3)),(1,(3,4,5)),(1,(4,3,2)),(-1,(4,4,4))]⟩],[(1,0,5),(1,2,3),(2,2,2),(2,3,4),(3,3,3),(3,4,5),(4,3,2),(4,4,4)]⟩),
(250,⟨[⟨1,0,3,1,[(1,(1,0,5)),(-1,(1,2,3)),(1,(2,2,2)),(-1,(2,3,4)),(1,(3,3,3)),(-1,(3,4,5)),(-1,(4,3,2)),(1,(4,4,4))]⟩],[(1,0,5),(1,2,3),(2,2,2),(2,3,4),(3,3,3),(3,4,5),(4,3,2),(4,4,4)]⟩),
(251,⟨[⟨1,0,3,-1,[(-1,(1,0,5)),(1,(1,2,3)),(-1,(2,2,2)),(1,(2,3,4)),(-1,(3,3,3)),(1,(3,4,5)),(1,(4,3,2)),(-1,(4,4,4))]⟩],[(1,0,5),(1,2,3),(2,2,2),(2,3,4),(3,3,3),(3,4,5),(4,3,2),(4,4,4)]⟩),
(252,⟨[⟨2,2,5,1,[(1,(2,2,2)),(-1,(2,5,3)),(-1,(3,2,1)),(1,(3,3,3)),(-1,(4,3,5)),(1,(4,5,1))]⟩],[(2,2,2),(2,5,3),(3,2,1),(3,3,3),(4,3,5),(4,5,1)]⟩),
(253,⟨[⟨2,0,3,1,[(-1,(2,2,2)),(1,(2,5,0)),(1,(3,2,1)),(-1,(3,3,3)),(1,(4,3,2)),(-1,(4,5,1))]⟩],[(2,2,2),(2,5,0),(3,2,1),(3,3,3),(4,3,2),(4,5,1)]⟩),
(254,⟨[⟨2,0,1,1,[(-1,(2,2,2)),(1,(2,5,3)),(1,(3,2,0)),(-1,(3,3,3)),(1,(4,3,2)),(-1,(4,5,1))]⟩],[(2,2,2),(2,5,3),(3,2,0),(3,3,3),(4,3,2),(4,5,1)]⟩),
(255,⟨[⟨2,0,3,1,[(-1,(2,2,2)),(1,(2,5,0)),(1,(3,2,1)),(-1,(3,3,3)),(1,(4,3,2)),(-1,(4,5,1))]⟩],[(2,2,2),(2,5,0),(3,2,1),(3,3,3),(4,3,2),(4,5,1)]⟩),
(256,⟨[⟨2,0,1,1,[(-1,(2,2,2)),(1,(2,5,3)),(1,(3,2,0)),(-1,(3,3,3)),(1,(4,3,2)),(-1,(4,5,1))]⟩],[(2,2,2),(2,5,3),(3,2,0),(3,3,3),(4,3,2),(4,5,1)]⟩),
(257,⟨[⟨0,3,4,3,[(1,(0,0,0)),(-1,(0,1,3)),(1,(1,1,1)),(-1,(1,3,2)),(-1,(2,0,5)),(1,(2,2,2)),(1,(3,3,3)),(1,(3,4,5)),(1,(3,5,4)),(-1,(4,2,0)),(-1,(4,4,4)),(-1,(4,5,1))]⟩],[(0,0,0),(0,1,3),(1,1,1),(1,3,2),(2,0,5),(2,2,2),(3,3,3),(3,4,5),(3,5,4),(4,2,0),(4,4,4),(4,5,1)]⟩),
(258,⟨[⟨1,0,4,1,[(1,(2,0,1)),(-1,(2,2,2)),(-1,(3,4,5)),(1,(3,5,2)),(1,(4,2,5)),(-1,(4,5,1))]⟩],[(2,0,1),(2,2,2),(3,4,5),(3,5,2),(4,2,5),(4,5,1)]⟩),
(259,⟨[⟨0,0,3,-1,[(-1,(0,0,0)),(1,(2,0,1)),(-1,(2,2,2)),(1,(3,5,2)),(1,(4,2,0)),(-1,(4,5,1))]⟩],[(0,0,0),(2,0,1),(2,2,2),(3,5,2),(4,2,0),(4,5,1)]⟩),
(260,⟨[⟨1,0,4,-1,[(1,(0,0,0)),(-1,(0,1,5)),(1,(1,1,1)),(-1,(1,3,2)),(-2,(2,0,1)),(1,(2,2,2)),(1,(2,3,4)),(1,(3,4,5)),(-1,(3,5,4)),(-1,(4,2,0)),(1,(4,5,1))]⟩],[(0,0,0),(0,1,5),(1,1,1),(1,3,2),(2,2,2),(2,3,4),(3,4,5),(3,5,4),(4,2,0),(4,5,1)]⟩),
(261,⟨[⟨1,0,2,1,[(-1,(2,2,2)),(1,(2,4,1)),(-1,(3,4,5)),(1,(3,5,2)),(1,(4,0,5)),(-1,(4,5,1))]⟩],[(2,2,2),(2,4,1),(3,4,5),(3,5,2),(4,0,5),(4,5,1)]⟩),
(262,⟨[⟨1,0,3,1,[(1,(1,2,3)),(-1,(1,3,5)),(-1,(2,2,2)),(1,(2,3,4)),(-1,(3,3,3)),(1,(3,4,5)),(1,(4,0,2)),(-1,(4,4,4))]⟩],[(1,2,3),(1,3,5),(2,2,2),(2,3,4),(3,3,3),(3,4,5),(4,0,2),(4,4,4)]⟩),
(263,⟨[⟨1,0,3,1,[(1,(1,2,3)),(-1,(1,3,5)),(-1,(2,2,2)),(1,(2,3,4)),(-1,(3,3,3)),(1,(3,4,5)),(1,(4,0,2)),(-1,(4,4,4))]⟩],[(1,2,3),(1,3,5),(2,2,2),(2,3,4),(3,3,3),(3,4,5),(4,0,2),(4,4,4)]⟩),
(264,⟨[⟨0,1,2,3,[(1,(0,0,0)),(-1,(0,1,4)),(1,(1,1,1)),(1,(1,2,3)),(1,(1,3,5)),(-1,(2,2,2)),(-1,(2,3,4)),(-1,(2,4,0)),(-1,(3,4,5)),(1,(3,5,2)),(-1,(4,0,3)),(2,(4,4,4)),(-1,(4,5,1))]⟩],[(0,0,0),(0,1,4),(1,1,1),(1,2,3),(1,3,5),(2,2,2),(2,3,4),(2,4,0),(3,4,5),(3,5,2),(4,0,3),(4,5,1)]⟩),
(265,⟨[⟨1,0,5,1,[(1,(0,0,0)),(-1,(0,1,4)),(1,(1,1,1)),(-1,(1,4,0)),(1,(4,4,4)),(-1,(4,5,1))]⟩],[(0,0,0),(0,1,4),(1,1,1),(1,4,0),(4,4,4),(4,5,1)]⟩),
(266,⟨[⟨0,0,2,-1,[(-1,(0,0,0)),(1,(2,5,3)),(1,(3,0,1)),(-1,(3,3,3)),(1,(4,3,0)),(-1,(4,5,1))]⟩],[(0,0,0),(2,5,3),(3,0,1),(3,3,3),(4,3,0),(4,5,1)]⟩),
(267,⟨[⟨1,0,5,1,[(1,(1,2,3)),(-1,(1,5,4)),(-1,(2,2,2)),(1,(2,3,4)),(1,(3,0,2)),(-1,(3,3,3))]⟩],[(1,2,3),(1,5,4),(2,2,2),(2,3,4),(3,0,2),(3,3,3)]⟩),
(268,⟨[⟨0,0,1,-11,[(1,(0,0,0)),(-6,(0,1,2)),(-6,(0,2,1)),(2,(1,0,3)),(6,(1,1,1)),(3,(1,3,2)),(3,(2,2,2)),(-1,(2,3,4)),(-2,(2,4,0)),(3,(3,2,5)),(-2,(3,3,3)),(-1,(3,5,4)),(-3,(4,0,5)),(2,(4,4,4)),(1,(4,5,0))]⟩],[(0,0,0),(1,3,2),(2,2,2),(2,3,4),(3,2,5),(3,5,4),(4,0,5),(4,5,0)]⟩),
(269,⟨[⟨0,0,2,7,[(1,(0,0,0)),(1,(0,1,2)),(5,(0,2,4)),(-2,(1,0,3)),(-1,(1,1,1)),(3,(1,3,5)),(-2,(2,2,2)),(-5,(2,3,4)),(-3,(3,2,5)),(2,(3,3,3)),(1,(3,5,1)),(1,(4,0,2)),(-1,(4,5,0))]⟩],[(0,0,0),(0,1,2),(0,2,4),(1,1,1),(1,3,5),(2,3,4),(3,2,5),(3,5,1),(4,0,2),(4,5,0)]⟩),
(270,⟨[⟨2,1,4,-1,[(-1,(1,1,1)),(1,(1,3,0)),(-1,(3,3,3)),(1,(3,5,4)),(1,(4,1,3)),(-1,(4,5,0))]⟩],[(1,1,1),(1,3,0),(3,3,3),(3,5,4),(4,1,3),(4,5,0)]⟩),
(271,⟨[⟨0,1,3,1,[(-1,(0,0,0)),(1,(0,1,2)),(1,(1,0,3)),(-1,(3,5,2)),(-1,(4,1,3)),(1,(4,5,0))]⟩],[(0,0,0),(0,2,1),(1,0,3),(1,1,1),(1,3,5),(2,3,4),(2,4,0),(3,2,5),(4,1,3),(4,4,4)]⟩),
(272,⟨[⟨0,1,2,-5,[(1,(0,0,0)),(-1,(0,1,2)),(-1,(1,0,3)),(-2,(1,1,1)),(-2,(1,3,2)),(3,(2,2,2)),(1,(2,3,4)),(1,(2,4,0)),(-3,(3,2,5)),(1,(3,3,3)),(2,(3,5,1)),(3,(4,1,5)),(-1,(4,4,4)),(-2,(4,5,0))]⟩],[(0,0,0),(0,1,2),(1,0,3),(2,2,2),(2,3,4),(2,4,0),(3,2,5),(3,3,3),(4,1,5),(4,4,4)]⟩),
(273,⟨[⟨0,1,5,-1,[(-1,(0,0,0)),(1,(0,2,1)),(-1,(1,1,1)),(-1,(3,2,5)),(1,(3,4,0)),(1,(4,1,5)),(-1,(4,4,4)),(1,(5,0,4))]⟩],[(0,0,0),(0,2,1),(1,1,1),(3,2,5),(3,4,0),(4,1,5),(4,4,4),(5,0,4)]⟩),
(274,⟨[⟨0,0,2,3,[(1,(0,0,0)),(1,(0,1,2)),(1,(0,2,3)),(-1,(1,0,3)),(1,(1,3,2)),(-2,(2,2,2)),(-1,(2,3,4)),(1,(3,2,5)),(-1,(3,4,0)),(-1,(4,1,5)),(1,(4,4,4))]⟩],[(0,0,0),(0,1,2),(0,2,3),(1,0,3),(1,3,2),(2,3,4),(3,2,5),(3,4,0),(4,1,5),(4,4,4)]⟩),
(275,⟨[⟨0,3,4,-2,[(1,(0,0,0)),(-1,(0,1,2)),(-1,(1,0,3)),(1,(1,3,5)),(1,(2,2,2)),(-1,(2,3,4)),(-1,(3,2,5)),(-1,(3,4,0)),(1,(4,1,3)),(1,(4,4,4))]⟩],[(0,1,2),(0,2,4),(2,2,2),(2,3,4),(3,3,3),(4,1,3)]⟩),
(276,⟨[⟨0,2,3,-2,[(1,(0,0,0)),(-1,(0,2,1)),(1,(1,1,1)),(-1,(1,4,0)),(-1,(2,0,5)),(-1,(2,3,4)),(1,(3,2,5)),(1,(3,3,3)),(-1,(4,1,3)),(1,(4,4,4))]⟩],[(0,0,0),(0,1,2),(2,0,5),(2,2,2),(2,3,4),(3,2,5),(3,3,3),(3,5,4),(4,1,3),(4,5,0)]⟩),
(277,⟨[⟨1,4,5,-1,[(-1,(0,0,0)),(1,(0,1,2)),(1,(1,0,3)),(-1,(1,4,2)),(-1,(4,1,3)),(1,(4,5,0))]⟩],[(0,0,0),(0,1,2),(1,0,3),(1,4,2),(4,1,3),(4,5,0)]⟩),
(278,⟨[⟨1,2,4,1,[(1,(0,0,0)),(-1,(0,1,2)),(1,(1,1,1)),(-1,(1,4,0)),(-1,(2,0,1)),(1,(2,2,2))]⟩],[(0,0,0),(0,2,3),(1,0,3),(1,4,0)]⟩),
(279,⟨[⟨0,0,5,-1,[(-1,(0,1,2)),(1,(2,2,2)),(-1,(2,3,4)),(-1,(3,2,5)),(1,(3,5,4)),(1,(4,1,5)),(-1,(4,5,0)),(1,(5,3,0))]⟩],[(0,2,3),(1,0,3),(1,1,1),(2,0,1),(2,3,4),(3,2,5),(3,5,4),(4,1,5),(4,5,0),(5,3,0)]⟩)
]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
def leafMinorJobs7 : List (Nat × RepeatFast.Chart.Packet) := [
(280,⟨[⟨0,0,1,1,[(1,(0,2,4)),(-1,(1,0,3)),(1,(2,0,5)),(-1,(2,3,4)),(-1,(3,2,5)),(1,(3,3,3))]⟩],[(0,2,4),(1,0,3),(2,0,5),(2,3,4),(3,2,5),(3,3,3)]⟩),
(281,⟨[⟨0,0,1,-1,[(-1,(0,2,4)),(1,(1,0,3)),(-1,(2,0,5)),(1,(2,3,4)),(1,(3,2,5)),(-1,(3,3,3))]⟩],[(0,2,4),(1,0,3),(2,0,5),(2,3,4),(3,2,5),(3,3,3)]⟩),
(282,⟨[⟨0,0,5,1,[(1,(0,1,2)),(1,(3,3,3)),(-1,(3,5,2)),(-1,(4,1,3)),(1,(4,5,0)),(-1,(5,3,0))]⟩],[(0,1,2),(3,3,3),(3,5,2),(4,1,3),(4,5,0),(5,3,0)]⟩),
(283,⟨[⟨0,0,1,11,[(1,(0,0,0)),(5,(0,1,2)),(5,(0,2,1)),(-4,(1,0,3)),(-5,(1,1,1)),(-2,(1,4,0)),(3,(2,0,5)),(-2,(2,2,2)),(-1,(2,3,4)),(-3,(3,2,5)),(4,(3,3,3)),(-1,(3,5,4)),(-3,(4,3,2)),(2,(4,4,4)),(1,(4,5,0))]⟩],[(0,0,0),(0,1,2),(0,2,1),(1,1,1),(2,0,5),(2,3,4),(3,2,5),(3,5,4),(4,3,2),(4,5,0)]⟩),
(284,⟨[⟨0,0,1,2,[(1,(0,1,2)),(1,(0,2,3)),(-1,(1,0,3)),(-1,(1,1,1)),(1,(2,0,1)),(-1,(2,2,2))]⟩],[(0,1,2),(1,0,3),(1,1,1),(1,4,0),(2,0,1),(2,3,4),(3,3,3),(3,5,2),(4,4,4),(4,5,0)]⟩),
(285,⟨[⟨1,0,1,-2,[(-1,(0,0,0)),(1,(0,1,2)),(-1,(1,0,3)),(1,(1,1,1)),(1,(3,3,3)),(-1,(3,5,1)),(-1,(4,3,2)),(1,(4,5,0))]⟩,⟨1,0,3,2,[(1,(0,0,0)),(-1,(0,2,3)),(1,(1,0,3)),(-1,(1,4,0)),(1,(2,2,2)),(-1,(2,3,4)),(-1,(4,3,2)),(1,(4,4,4))]⟩,⟨0,0,4,-2,[(-1,(0,1,2)),(-1,(0,2,3)),(1,(1,1,1)),(-1,(1,4,0)),(1,(2,2,2)),(-1,(2,3,4)),(1,(3,3,3)),(-1,(3,5,1)),(1,(4,4,4)),(1,(4,5,0))]⟩],[(0,1,2),(4,3,2)]⟩),
(286,⟨[⟨0,0,1,-5,[(-2,(0,0,0)),(-3,(0,2,3)),(4,(1,0,3)),(1,(1,4,0)),(-2,(2,0,5)),(1,(2,2,2)),(1,(2,3,4)),(2,(3,2,5)),(-1,(3,3,3)),(-1,(3,5,2)),(-1,(4,4,4)),(1,(4,5,0))]⟩],[(0,0,0),(0,1,2),(0,2,3),(1,0,3),(1,1,1),(1,4,0),(2,2,2),(2,3,4),(4,3,1),(4,4,4)]⟩),
(287,⟨[⟨2,0,2,1,[(-1,(2,2,2)),(1,(2,3,4)),(1,(3,2,5)),(-1,(3,5,4)),(-1,(4,3,5)),(1,(4,5,0))]⟩],[(0,1,2),(0,2,3),(1,0,3),(1,1,1),(2,0,1),(2,3,4),(3,2,5),(3,5,4),(4,3,5),(4,5,0)]⟩),
(288,⟨[⟨0,0,1,-11,[(-3,(0,0,0)),(-2,(0,1,2)),(-6,(0,2,3)),(8,(1,0,3)),(2,(1,1,1)),(1,(1,4,2)),(-5,(2,0,5)),(1,(2,2,2)),(4,(2,3,4)),(5,(3,2,5)),(-2,(3,3,3)),(-3,(3,5,4)),(-2,(4,3,1)),(-1,(4,4,4)),(3,(4,5,0))]⟩],[(0,0,0),(1,4,2),(2,0,5),(2,2,2),(3,2,5),(3,5,4),(4,4,4),(4,5,0)]⟩),
(289,⟨[⟨0,0,1,2,[(1,(0,1,2)),(1,(0,2,3)),(-1,(1,0,3)),(-1,(1,1,1)),(1,(2,0,1)),(-1,(2,2,2))]⟩,⟨0,0,4,-2,[(-1,(0,0,0)),(-1,(0,2,3)),(1,(1,0,3)),(-1,(1,4,5)),(1,(3,2,5)),(-1,(3,5,4)),(1,(4,4,4)),(1,(4,5,0))]⟩,⟨0,1,4,-2,[(-1,(0,0,0)),(1,(0,1,2)),(-1,(1,1,1)),(-1,(1,4,5)),(1,(2,0,1)),(-1,(2,2,2)),(1,(3,2,5)),(-1,(3,5,4)),(1,(4,4,4)),(1,(4,5,0))]⟩],[]⟩),
(290,⟨[⟨1,2,4,1,[(1,(0,0,0)),(-1,(0,1,2)),(1,(1,1,1)),(-1,(1,4,0)),(-1,(2,0,1)),(1,(2,2,2))]⟩],[(0,0,0),(0,1,2),(1,1,1),(1,4,0),(2,0,1),(2,2,2)]⟩),
(291,⟨[⟨0,0,1,1,[(1,(0,2,4)),(-1,(1,0,3)),(1,(2,0,5)),(-1,(2,3,4)),(-1,(3,2,5)),(1,(3,3,3))]⟩],[(0,2,4),(1,0,3),(2,0,5),(2,3,4),(3,2,5),(3,3,3)]⟩),
(292,⟨[⟨0,0,1,1,[(1,(0,2,4)),(-1,(1,0,3)),(1,(2,0,5)),(-1,(2,3,4)),(-1,(3,2,5)),(1,(3,3,3))]⟩],[(0,2,4),(1,0,3),(2,0,5),(2,3,4),(3,2,5),(3,3,3)]⟩),
(293,⟨[⟨0,0,4,3,[(1,(0,0,0)),(2,(0,1,2)),(-2,(2,2,2)),(1,(2,3,4)),(1,(2,5,3)),(-1,(3,0,4)),(2,(3,2,5)),(-1,(3,3,3)),(-2,(4,1,5)),(-1,(4,5,0))]⟩],[(0,0,0),(0,1,2),(0,2,1),(1,0,3),(1,1,1),(2,2,2),(2,5,3),(4,5,0)]⟩),
(294,⟨[⟨1,0,1,-1,[(1,(0,1,2)),(-1,(0,2,1)),(1,(1,1,1)),(-1,(1,4,2)),(-1,(3,0,4)),(1,(3,2,5)),(-1,(4,1,5)),(1,(4,4,4))]⟩],[(0,1,2),(0,2,1),(1,1,1),(1,4,2),(3,0,4),(3,2,5),(4,1,5),(4,4,4)]⟩),
(295,⟨[⟨1,0,1,-1,[(-1,(0,0,0)),(1,(0,2,3)),(-1,(1,0,3)),(1,(1,4,0)),(1,(3,0,4)),(-1,(3,2,5)),(1,(4,1,5)),(-1,(4,4,4))]⟩],[(0,1,2),(0,2,3),(2,2,2),(2,3,4),(3,0,4),(3,3,3)]⟩),
(296,⟨[⟨0,1,3,1,[(-1,(0,1,2)),(1,(0,2,4)),(1,(1,4,2)),(-1,(3,2,5)),(1,(4,1,5)),(-1,(4,4,4))]⟩],[(0,1,2),(0,2,4),(1,4,2),(3,2,5),(4,1,5),(4,4,4)]⟩),
(297,⟨[⟨1,2,5,-1,[(-1,(1,0,3)),(1,(1,5,4)),(1,(2,0,5)),(-1,(2,3,4)),(-1,(3,2,5)),(1,(3,3,3))]⟩],[(1,0,3),(1,5,4),(2,0,5),(2,3,4),(3,2,5),(3,3,3)]⟩),
(298,⟨[⟨0,0,2,-1,[(-1,(0,1,2)),(1,(2,3,4)),(-1,(3,3,3)),(1,(3,4,2)),(1,(4,1,3)),(-1,(4,4,4))]⟩],[(0,1,2),(2,3,4),(3,3,3),(3,4,2),(4,1,3),(4,4,4)]⟩),
(299,⟨[⟨0,0,4,1,[(1,(0,2,3)),(-1,(2,2,2)),(1,(2,3,4)),(-1,(3,3,3)),(1,(3,4,2)),(-1,(4,4,4))]⟩],[(0,1,2),(1,0,3),(1,1,1),(2,0,1),(2,3,4),(3,3,3),(3,4,2),(4,4,4)]⟩),
(300,⟨[⟨2,0,2,1,[(1,(1,0,3)),(-1,(1,5,4)),(-1,(2,2,2)),(1,(2,3,4)),(1,(3,2,5)),(-1,(3,3,3)),(-1,(4,0,5)),(1,(4,5,0))]⟩],[(0,0,0),(0,2,1),(1,0,3),(1,1,1),(2,1,3),(2,2,2)]⟩),
(301,⟨[⟨2,1,2,1,[(-1,(0,0,0)),(1,(0,2,3)),(-1,(2,2,2)),(1,(2,3,4)),(-1,(3,3,3)),(1,(3,4,0)),(1,(4,0,1)),(-1,(4,4,4))]⟩],[(0,0,0),(0,2,3),(2,2,2),(2,3,4),(3,3,3),(3,4,0),(4,0,1),(4,4,4)]⟩),
(302,⟨[⟨0,0,4,1,[(1,(0,2,3)),(-1,(2,2,2)),(1,(2,3,4)),(-1,(3,3,3)),(1,(3,4,2)),(-1,(4,4,4))]⟩],[(0,2,3),(2,2,2),(2,3,4),(3,3,3),(3,4,2),(4,4,4)]⟩),
(303,⟨[⟨0,0,1,-3,[(-1,(0,1,2)),(-2,(0,2,1)),(1,(1,0,3)),(2,(1,1,1)),(1,(2,2,2)),(-1,(2,4,3)),(-1,(3,1,4)),(1,(3,2,5)),(-1,(4,0,5)),(1,(4,4,4))]⟩],[(0,1,2),(1,0,3),(2,2,2),(2,4,3),(3,1,4),(3,2,5),(4,0,5),(4,4,4)]⟩),
(304,⟨[⟨0,1,4,1,[(1,(0,0,0)),(-1,(0,2,1)),(1,(1,1,1)),(-1,(3,1,0)),(1,(3,2,5)),(-1,(4,0,5))]⟩],[(0,0,0),(0,2,1),(1,1,1),(3,1,0),(3,2,5),(4,0,5)]⟩),
(305,⟨[⟨0,0,3,-2,[(-1,(0,1,2)),(-1,(0,2,3)),(1,(2,2,2)),(-1,(2,3,4)),(1,(3,1,4)),(1,(3,3,3))]⟩,⟨0,1,4,-2,[(-1,(0,0,0)),(1,(0,1,2)),(-1,(1,1,1)),(-1,(1,5,2)),(1,(4,0,1)),(1,(4,5,0))]⟩,⟨2,0,4,2,[(1,(0,0,0)),(-1,(0,2,3)),(1,(1,1,1)),(-1,(1,5,2)),(1,(2,2,2)),(-1,(2,3,4)),(-1,(3,1,4)),(1,(3,3,3)),(-1,(4,0,1)),(1,(4,5,0))]⟩],[(0,0,0),(1,1,1),(3,1,4),(4,0,1)]⟩),
(306,⟨[⟨0,0,4,3,[(2,(0,0,0)),(1,(0,2,3)),(-2,(1,0,3)),(2,(1,5,4)),(-1,(2,3,4)),(1,(2,4,5)),(-1,(3,2,5)),(1,(3,3,3)),(-1,(4,4,4)),(-2,(4,5,0))]⟩],[(0,2,3),(2,3,4),(2,4,5),(3,2,5),(3,3,3),(4,4,4)]⟩),
(307,⟨[⟨0,0,1,7,[(4,(0,0,0)),(2,(0,1,2)),(1,(0,3,1)),(-4,(1,0,3)),(-1,(1,1,1)),(-2,(1,2,0)),(1,(2,2,2)),(-3,(2,3,4)),(2,(2,5,3)),(1,(3,2,5)),(2,(3,3,3)),(-3,(3,4,2)),(-1,(4,1,5)),(3,(4,4,4)),(-2,(4,5,0))]⟩],[(0,3,1),(1,1,1),(2,2,2),(2,3,4),(3,2,5),(3,4,2),(4,1,5),(4,4,4)]⟩),
(308,⟨[⟨0,2,5,1,[(-1,(0,0,0)),(1,(0,1,2)),(1,(1,0,4)),(-1,(1,3,2)),(1,(2,3,0)),(-1,(5,1,4))]⟩],[(0,0,0),(0,1,2),(1,0,4),(1,3,2),(2,3,0),(5,1,4)]⟩),
(309,⟨[⟨1,1,3,-1,[(1,(1,0,4)),(-1,(1,1,1)),(1,(3,3,3)),(-1,(3,5,4)),(-1,(4,0,3)),(1,(4,5,1))]⟩],[(1,0,4),(1,1,1),(3,3,3),(3,5,4),(4,0,3),(4,5,1)]⟩),
(310,⟨[⟨1,1,2,1,[(-1,(1,0,4)),(1,(1,1,1)),(-1,(3,2,5)),(1,(3,5,4)),(1,(4,0,5)),(-1,(4,5,1))]⟩],[(1,0,4),(1,1,1),(3,2,5),(3,5,4),(4,0,5),(4,5,1)]⟩),
(311,⟨[⟨0,3,4,1,[(1,(0,0,0)),(-1,(0,2,3)),(1,(2,2,2)),(-1,(2,3,0)),(1,(3,3,3)),(-1,(4,0,2))]⟩],[(0,0,0),(0,2,3),(2,2,2),(2,3,0),(3,3,3),(4,0,2)]⟩),
(312,⟨[⟨0,0,3,1,[(1,(0,1,2)),(1,(1,0,4)),(-1,(1,1,1)),(-1,(3,5,4)),(-1,(4,0,2)),(1,(4,5,1))]⟩],[(0,1,2),(1,0,4),(1,1,1),(3,5,4),(4,0,2),(4,5,1)]⟩),
(313,⟨[⟨0,2,4,1,[(-1,(0,0,0)),(1,(0,2,1)),(1,(2,0,5)),(-1,(3,2,5)),(1,(3,5,0)),(-1,(4,5,1))]⟩],[(0,0,0),(0,1,2),(2,0,5),(2,2,2),(2,3,0),(3,2,5),(3,3,3),(4,1,3)]⟩),
(314,⟨[⟨0,0,1,1,[(1,(0,2,1)),(-1,(1,0,4)),(1,(2,0,3)),(-1,(2,2,2)),(-1,(3,3,3)),(1,(3,5,4)),(1,(4,3,2)),(-1,(4,5,1))]⟩],[(0,2,1),(1,0,4),(2,0,3),(2,2,2),(3,3,3),(3,5,4),(4,3,2),(4,5,1)]⟩),
(315,⟨[⟨0,0,5,-1,[(1,(0,0,0)),(-1,(0,1,2)),(-1,(0,2,1)),(-1,(1,0,4)),(1,(1,1,1)),(1,(2,2,2)),(-1,(2,3,0)),(1,(5,3,4))]⟩],[(0,0,0),(0,1,2),(0,2,1),(1,0,4),(1,1,1),(2,2,2),(2,3,0),(5,3,4)]⟩),
(316,⟨[⟨0,0,5,-1,[(1,(0,0,0)),(-1,(0,1,2)),(-1,(0,2,1)),(-1,(1,0,4)),(1,(1,1,1)),(1,(2,2,2)),(-1,(2,3,0)),(1,(5,3,4))]⟩],[(0,0,0),(0,1,2),(0,2,1),(1,0,4),(1,1,1),(2,2,2),(2,3,0),(5,3,4)]⟩),
(317,⟨[⟨1,2,5,-1,[(-1,(1,1,1)),(1,(1,4,2)),(1,(2,1,4)),(-1,(2,2,2)),(-1,(4,4,4)),(1,(4,5,1))]⟩],[(1,1,1),(1,4,2),(2,1,4),(2,2,2),(4,4,4),(4,5,1)]⟩),
(318,⟨[⟨1,4,5,-1,[(-1,(0,0,0)),(1,(0,2,4)),(-1,(3,2,5)),(1,(3,5,0)),(1,(4,0,5)),(-1,(4,4,4))]⟩],[(0,0,0),(0,2,4),(3,2,5),(3,5,0),(4,0,5),(4,4,4)]⟩),
(319,⟨[⟨1,2,5,1,[(1,(1,1,1)),(-1,(1,4,2)),(-1,(2,1,4)),(1,(2,2,2)),(1,(4,4,4)),(-1,(4,5,1))]⟩],[(1,1,1),(1,4,2),(2,1,4),(2,2,2),(4,4,4),(4,5,1)]⟩)
]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
def leafMinorJobs8 : List (Nat × RepeatFast.Chart.Packet) := [
(320,⟨[⟨0,1,4,-1,[(1,(0,0,0)),(-1,(0,1,2)),(-1,(1,0,4)),(1,(2,1,4)),(-1,(2,3,0)),(1,(4,3,2))]⟩],[(0,0,0),(0,1,2),(1,0,4),(2,1,4),(2,3,0),(4,3,2)]⟩),
(321,⟨[⟨2,1,2,-1,[(1,(0,0,0)),(-1,(0,2,3)),(1,(2,2,2)),(-1,(2,3,0)),(-1,(3,0,1)),(1,(3,3,3))]⟩],[(0,0,0),(0,2,3),(2,2,2),(2,3,0),(3,0,1),(3,3,3)]⟩),
(322,⟨[⟨0,0,4,5,[(-1,(0,0,0)),(3,(0,1,2)),(3,(0,2,1)),(2,(1,0,4)),(-3,(1,1,1)),(1,(1,3,2)),(-4,(2,2,2)),(1,(2,3,0)),(3,(2,4,3)),(1,(3,2,5)),(-2,(3,3,3)),(1,(3,5,4)),(-1,(4,0,5)),(-3,(4,4,4)),(-1,(4,5,3))]⟩],[(0,0,0),(0,1,2),(0,2,1),(1,0,4),(1,1,1),(2,2,2),(2,3,0),(3,3,3),(3,5,4),(4,5,3)]⟩),
(323,⟨[⟨0,3,5,1,[(-1,(0,0,0)),(1,(0,1,2)),(1,(1,0,4)),(-1,(1,3,5)),(-1,(2,2,2)),(1,(2,3,0)),(1,(3,2,5)),(-1,(5,1,4))]⟩],[(0,0,0),(0,1,2),(1,0,4),(1,3,5),(2,2,2),(2,3,0),(3,2,5),(5,1,4)]⟩),
(324,⟨[⟨1,1,5,-1,[(1,(0,0,0)),(-1,(0,1,2)),(-1,(1,0,4)),(1,(1,3,5)),(1,(2,2,2)),(-1,(2,3,0)),(-1,(3,2,5)),(1,(3,5,4))]⟩],[(0,0,0),(0,1,2),(1,0,4),(1,3,5),(2,2,2),(2,3,0),(3,2,5),(3,5,4)]⟩),
(325,⟨[⟨1,2,4,1,[(1,(1,1,1)),(-1,(1,3,5)),(1,(2,3,0)),(-1,(2,4,3)),(1,(3,2,5)),(-1,(3,5,1)),(-1,(4,1,0)),(1,(4,5,3))]⟩],[(1,1,1),(1,3,5),(2,3,0),(2,4,3),(3,2,5),(3,5,1),(4,1,0),(4,5,3)]⟩),
(326,⟨[⟨1,1,5,-1,[(1,(0,0,0)),(-1,(0,1,2)),(-1,(1,0,4)),(1,(1,3,2)),(-1,(2,3,0)),(1,(2,5,4))]⟩],[(0,0,0),(0,1,2),(1,0,4),(1,3,2),(2,3,0),(2,5,4)]⟩),
(327,⟨[⟨0,3,4,2,[(-1,(2,3,0)),(1,(2,5,4)),(1,(3,3,3)),(1,(3,4,0)),(-1,(4,4,4)),(-1,(4,5,3))]⟩,⟨0,1,3,-2,[(-1,(1,0,4)),(-1,(1,3,5)),(-1,(2,2,2)),(1,(2,5,4)),(1,(3,2,5)),(1,(3,3,3)),(1,(4,0,2)),(-1,(4,5,3))]⟩,⟨0,1,4,2,[(1,(1,0,4)),(1,(1,3,5)),(1,(2,2,2)),(-1,(2,3,0)),(-1,(3,2,5)),(1,(3,4,0)),(-1,(4,0,2)),(-1,(4,4,4))]⟩],[]⟩),
(328,⟨[⟨0,3,4,1,[(1,(0,0,0)),(-1,(0,2,3)),(1,(2,2,2)),(-1,(2,3,0)),(1,(3,3,3)),(-1,(4,0,2))]⟩],[(0,0,0),(0,2,3),(2,2,2),(2,3,0),(3,3,3),(4,0,2)]⟩),
(329,⟨[⟨0,1,2,3,[(1,(0,0,0)),(-1,(0,1,2)),(1,(1,1,1)),(2,(1,3,2)),(-1,(2,2,2)),(-1,(2,3,0)),(-1,(2,5,1)),(1,(3,2,5)),(-1,(3,3,3)),(-1,(4,0,5)),(1,(4,5,3))]⟩],[(0,1,2),(0,2,4),(1,0,4),(1,1,1),(1,3,2),(2,5,1),(3,2,5),(3,3,3),(4,0,5),(4,5,3)]⟩),
(330,⟨[⟨1,1,5,-1,[(1,(0,0,0)),(-1,(0,1,2)),(-1,(1,0,4)),(1,(1,3,2)),(-1,(2,3,0)),(1,(2,5,4))]⟩],[(0,0,0),(0,1,2),(1,0,4),(1,3,2),(2,3,0),(2,5,4)]⟩),
(331,⟨[⟨1,2,4,-1,[(1,(0,0,0)),(-1,(0,2,1)),(-1,(1,0,4)),(1,(1,1,1)),(-1,(4,1,0)),(1,(4,4,4))]⟩],[(0,0,0),(0,2,1),(1,0,4),(1,1,1),(4,1,0),(4,4,4)]⟩),
(332,⟨[⟨0,1,3,1,[(1,(1,1,1)),(1,(2,3,0)),(-1,(2,5,1)),(-1,(3,3,3)),(-1,(4,1,0)),(1,(4,5,3))]⟩],[(0,0,0),(0,1,2),(1,0,4),(3,4,2),(4,1,0),(4,4,4)]⟩),
(333,⟨[⟨1,2,4,1,[(-1,(0,0,0)),(1,(0,2,1)),(1,(1,0,4)),(-1,(1,1,1)),(1,(4,1,0)),(-1,(4,4,4))]⟩],[(0,0,0),(0,2,1),(1,0,4),(1,1,1),(4,1,0),(4,4,4)]⟩),
(334,⟨[⟨0,1,2,2,[(1,(1,0,4)),(1,(1,4,3)),(-1,(2,0,5)),(-1,(2,2,2)),(1,(3,2,5)),(-1,(3,3,3)),(1,(4,3,2)),(-1,(4,4,4))]⟩],[(0,1,2),(0,2,1),(1,1,1),(2,2,2)]⟩),
(335,⟨[⟨0,0,3,5,[(-3,(0,0,0)),(4,(0,1,2)),(4,(0,2,1)),(3,(1,0,4)),(-4,(1,1,1)),(1,(1,4,5)),(-3,(2,2,2)),(3,(2,3,0)),(-1,(3,2,5)),(-2,(3,3,3)),(-2,(3,5,4)),(-1,(4,3,2)),(-1,(4,4,4)),(2,(4,5,3))]⟩],[(0,0,0),(2,0,3),(2,3,0),(3,3,3)]⟩),
(336,⟨[⟨0,2,3,2,[(-1,(0,0,0)),(1,(0,2,3)),(1,(2,0,5)),(1,(2,3,0)),(-1,(3,2,5)),(-1,(3,3,3))]⟩],[(0,0,0),(0,2,3),(1,0,4),(1,4,0),(2,2,2),(3,5,2),(4,4,4),(4,5,3)]⟩),
(337,⟨[⟨0,2,3,2,[(-1,(0,0,0)),(1,(0,2,3)),(1,(2,0,5)),(1,(2,3,0)),(-1,(3,2,5)),(-1,(3,3,3))]⟩],[(0,0,0),(0,2,3),(1,0,4),(1,4,2),(2,2,2),(3,5,0),(4,4,4),(4,5,3)]⟩),
(338,⟨[⟨1,0,5,-2,[(-2,(0,0,0)),(1,(0,1,2)),(1,(0,2,4)),(-1,(1,1,1)),(1,(1,4,0)),(-1,(2,2,2)),(1,(2,3,0)),(-1,(3,3,3)),(1,(3,5,1)),(-1,(4,4,4)),(1,(4,5,3))]⟩],[(0,1,2),(0,2,4),(1,1,1),(1,4,0),(2,0,5),(2,3,0),(3,2,5),(3,5,1),(4,3,2),(4,4,4)]⟩),
(339,⟨[⟨0,0,5,1,[(-1,(0,0,0)),(1,(0,1,2)),(1,(0,2,1)),(1,(1,0,4)),(-1,(1,1,1)),(-1,(2,2,2)),(1,(2,3,0)),(-1,(5,3,4))]⟩],[(0,0,0),(0,1,2),(0,2,1),(1,0,4),(1,1,1),(2,2,2),(2,3,0),(5,3,4)]⟩),
(340,⟨[⟨2,1,3,-1,[(1,(0,0,0)),(-1,(0,2,1)),(1,(3,2,5)),(-1,(3,5,0)),(-1,(4,0,5)),(1,(4,5,3))]⟩],[(0,1,2),(0,2,1),(2,1,3),(2,2,2)]⟩),
(341,⟨[⟨0,0,5,-1,[(1,(0,0,0)),(-1,(0,1,2)),(-1,(0,2,1)),(-1,(1,0,4)),(1,(1,1,1)),(1,(2,2,2)),(-1,(2,3,0)),(1,(5,3,4))]⟩],[(0,0,0),(0,1,2),(0,2,1),(1,0,4),(1,1,1),(2,2,2),(2,3,0),(5,3,4)]⟩),
(342,⟨[⟨0,0,5,-1,[(1,(0,0,0)),(-1,(0,1,2)),(-1,(0,2,1)),(-1,(1,0,4)),(1,(1,1,1)),(1,(2,2,2)),(-1,(2,3,0)),(1,(5,3,4))]⟩],[(0,0,0),(0,1,2),(0,2,1),(1,0,4),(1,1,1),(2,2,2),(2,3,0),(5,3,4)]⟩),
(343,⟨[⟨0,1,5,-1,[(1,(0,0,0)),(-1,(0,1,2)),(-1,(1,0,4)),(1,(2,1,4)),(-1,(2,3,0)),(1,(5,3,2))]⟩],[(0,0,0),(0,1,2),(1,0,4),(2,1,4),(2,3,0),(5,3,2)]⟩),
(344,⟨[⟨2,2,4,1,[(-1,(0,0,0)),(1,(0,1,2)),(-1,(1,1,1)),(1,(1,4,0)),(1,(4,0,1)),(-1,(4,4,4))]⟩],[(0,0,0),(0,1,2),(1,1,1),(1,4,0),(4,0,1),(4,4,4)]⟩),
(345,⟨[⟨2,1,5,-1,[(1,(0,0,0)),(-1,(0,2,3)),(1,(3,2,5)),(-1,(3,5,0)),(-1,(4,0,1)),(1,(4,5,3))]⟩],[(0,0,0),(0,2,3),(3,2,5),(3,5,0),(4,0,1),(4,5,3)]⟩),
(346,⟨[⟨0,1,5,-1,[(1,(0,0,0)),(-1,(0,1,2)),(-1,(1,0,4)),(1,(2,1,4)),(-1,(2,3,0)),(1,(5,3,2))]⟩],[(0,0,0),(0,1,2),(1,0,4),(2,1,4),(2,3,0),(5,3,2)]⟩),
(347,⟨[⟨0,1,3,1,[(-1,(0,0,0)),(1,(0,2,4)),(1,(1,4,0)),(-1,(3,2,5)),(1,(4,0,5)),(-1,(4,4,4))]⟩],[(0,0,0),(0,2,4),(1,4,0),(3,2,5),(4,0,5),(4,4,4)]⟩),
(348,⟨[⟨2,1,2,-1,[(1,(0,0,0)),(-1,(0,2,3)),(1,(2,2,2)),(-1,(2,3,0)),(-1,(3,0,1)),(1,(3,3,3))]⟩],[(0,0,0),(0,2,3),(2,2,2),(2,3,0),(3,0,1),(3,3,3)]⟩),
(349,⟨[⟨2,1,3,-1,[(1,(0,0,0)),(-1,(0,2,1)),(1,(2,2,2)),(-1,(2,3,0)),(-1,(3,0,2)),(1,(3,3,3))]⟩],[(0,0,0),(0,2,1),(2,2,2),(2,3,0),(3,0,2),(3,3,3)]⟩),
(350,⟨[⟨2,1,2,-1,[(1,(0,0,0)),(-1,(0,2,3)),(1,(2,2,2)),(-1,(2,3,0)),(-1,(3,0,1)),(1,(3,3,3))]⟩],[(0,0,0),(0,2,3),(2,2,2),(2,3,0),(3,0,1),(3,3,3)]⟩),
(351,⟨[⟨2,1,2,-1,[(1,(0,0,0)),(-1,(0,2,3)),(1,(2,2,2)),(-1,(2,3,0)),(-1,(3,0,1)),(1,(3,3,3))]⟩],[(0,0,0),(0,2,3),(2,2,2),(2,3,0),(3,0,1),(3,3,3)]⟩),
(352,⟨[⟨2,1,5,-1,[(1,(0,1,2)),(-1,(0,2,4)),(1,(1,0,4)),(-1,(1,1,1)),(-1,(3,0,2)),(1,(3,2,5))]⟩],[(0,1,2),(0,2,4),(1,0,4),(1,1,1),(3,0,2),(3,2,5)]⟩),
(353,⟨[⟨2,1,5,-1,[(1,(0,1,2)),(-1,(0,2,4)),(1,(1,0,4)),(-1,(1,1,1)),(-1,(3,0,2)),(1,(3,2,5))]⟩],[(0,1,2),(0,2,4),(1,0,4),(1,1,1),(3,0,2),(3,2,5)]⟩),
(354,⟨[⟨0,1,4,1,[(1,(0,0,0)),(-1,(0,2,1)),(1,(1,1,1)),(-1,(3,1,0)),(1,(3,2,5)),(-1,(4,0,5))]⟩],[(0,0,0),(0,2,1),(1,1,1),(3,1,0),(3,2,5),(4,0,5)]⟩),
(355,⟨[⟨0,3,5,1,[(1,(0,0,0)),(-1,(0,2,3)),(1,(2,2,2)),(-1,(2,3,0)),(1,(3,3,3)),(-1,(5,0,2))]⟩],[(0,0,0),(0,2,3),(2,2,2),(2,3,0),(3,3,3),(5,0,2)]⟩),
(356,⟨[⟨0,0,5,1,[(-1,(0,0,0)),(1,(0,1,2)),(1,(0,2,1)),(1,(1,0,4)),(-1,(1,1,1)),(-1,(2,2,2)),(1,(2,3,0)),(-1,(5,3,4))]⟩],[(0,0,0),(0,1,2),(0,2,1),(1,0,4),(1,1,1),(2,2,2),(2,3,0),(5,3,4)]⟩),
(357,⟨[⟨1,0,4,1,[(1,(0,0,0)),(-1,(0,2,3)),(1,(2,2,2)),(-1,(2,3,0)),(1,(3,3,3)),(-1,(3,4,2))]⟩],[(0,0,0),(0,2,3),(2,2,2),(2,3,0),(3,3,3),(3,4,2)]⟩),
(358,⟨[⟨1,1,3,1,[(1,(0,0,0)),(-1,(0,2,3)),(1,(1,1,1)),(-1,(1,5,2)),(1,(2,2,2)),(-1,(2,3,0)),(-1,(4,0,1)),(1,(4,5,3))]⟩],[(0,0,0),(0,2,3),(1,1,1),(1,5,2),(2,2,2),(2,3,0),(4,0,1),(4,5,3)]⟩),
(359,⟨[⟨2,1,2,-1,[(1,(0,0,0)),(-1,(0,2,3)),(1,(2,2,2)),(-1,(2,3,0)),(-1,(3,0,1)),(1,(3,3,3))]⟩],[(0,0,0),(0,2,3),(2,2,2),(2,3,0),(3,0,1),(3,3,3)]⟩)
]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
def leafMinorJobs9 : List (Nat × RepeatFast.Chart.Packet) := [
(360,⟨[⟨0,0,1,5,[(2,(0,1,2)),(3,(0,2,4)),(-2,(1,0,4)),(-2,(1,1,1)),(-1,(1,5,0)),(-2,(2,2,2)),(1,(2,3,0)),(1,(2,4,5)),(2,(3,0,1)),(-1,(3,2,5)),(-1,(3,3,3)),(-1,(4,4,4)),(1,(4,5,3))]⟩],[(0,0,0),(0,1,2),(0,2,4),(1,1,1),(2,3,0),(2,4,5),(3,0,1),(3,2,5),(4,3,2),(4,4,4)]⟩),
(361,⟨[⟨0,2,5,1,[(1,(1,1,1)),(-1,(1,5,0)),(1,(2,3,0)),(-1,(4,3,1)),(1,(4,5,3)),(-1,(5,1,3))]⟩],[(0,0,0),(0,1,2),(2,3,0),(3,0,2),(3,3,3),(5,1,3)]⟩),
(362,⟨[⟨0,1,4,-1,[(1,(0,0,0)),(-1,(0,1,2)),(-1,(1,0,4)),(1,(2,2,2)),(-1,(2,3,0)),(1,(3,1,4)),(-1,(3,2,5)),(1,(4,3,5))]⟩],[(0,0,0),(0,1,2),(1,0,4),(2,2,2),(2,3,0),(3,1,4),(3,2,5),(4,3,5)]⟩),
(363,⟨[⟨0,3,5,1,[(1,(0,0,0)),(-1,(0,2,3)),(1,(2,2,2)),(-1,(2,3,0)),(1,(3,3,3)),(-1,(5,0,2))]⟩],[(0,0,0),(0,2,3),(2,2,2),(2,3,0),(3,3,3),(5,0,2)]⟩),
(364,⟨[⟨0,0,4,-1,[(-1,(0,1,2)),(1,(1,1,1)),(-1,(1,2,3)),(1,(2,2,2)),(-1,(2,5,1)),(1,(4,5,3))]⟩],[(0,1,2),(1,1,1),(1,2,3),(2,2,2),(2,5,1),(4,5,3)]⟩),
(365,⟨[⟨0,2,3,1,[(1,(0,0,0)),(-1,(0,1,2)),(1,(1,1,1)),(-1,(1,2,0)),(1,(2,2,2)),(-1,(3,0,1))]⟩],[(0,0,0),(0,1,2),(1,1,1),(1,2,0),(2,2,2),(3,0,1)]⟩),
(366,⟨[⟨0,2,4,-2,[(-1,(1,0,4)),(1,(1,2,0)),(-1,(2,3,0)),(-1,(2,4,3)),(-1,(3,2,5)),(1,(3,3,3)),(1,(4,0,5)),(1,(4,4,4))]⟩],[(0,0,0),(0,5,1),(1,0,4),(1,1,1),(2,3,0),(3,1,4),(3,3,3),(4,5,3)]⟩),
(367,⟨[⟨0,2,3,-1,[(-1,(0,0,0)),(1,(0,5,1)),(-1,(1,1,1)),(1,(1,2,3)),(-1,(2,2,2)),(1,(3,1,0)),(1,(4,0,2)),(-1,(4,5,3))]⟩],[(0,0,0),(0,5,1),(1,1,1),(1,2,3),(2,2,2),(3,1,0),(4,0,2),(4,5,3)]⟩),
(368,⟨[⟨0,0,3,-1,[(1,(0,0,0)),(-1,(0,1,2)),(-1,(0,2,1)),(-1,(1,0,3)),(1,(1,1,1)),(1,(2,2,2)),(-1,(2,3,0)),(1,(3,3,3))]⟩],[(0,0,0),(0,1,2),(0,2,1),(1,0,3),(1,1,1),(2,2,2),(2,3,0),(3,3,3)]⟩),
(369,⟨[⟨0,2,4,-1,[(1,(0,0,0)),(-1,(0,1,2)),(-1,(1,0,3)),(1,(1,3,2)),(-1,(2,3,0)),(1,(4,1,3))]⟩],[(0,0,0),(0,1,2),(1,0,3),(1,3,2),(2,3,0),(4,1,3)]⟩),
(370,⟨[⟨2,1,5,-1,[(-1,(1,1,1)),(1,(1,3,4)),(-1,(3,3,3)),(1,(3,4,5)),(1,(4,1,3)),(-1,(4,4,4))]⟩],[(1,1,1),(1,3,4),(3,3,3),(3,4,5),(4,1,3),(4,4,4)]⟩),
(371,⟨[⟨0,0,3,-1,[(1,(0,0,0)),(-1,(0,1,2)),(-1,(0,2,1)),(-1,(1,0,3)),(1,(1,1,1)),(1,(2,2,2)),(-1,(2,3,0)),(1,(3,3,3))]⟩],[(0,0,0),(0,1,2),(0,2,1),(1,0,3),(1,1,1),(2,2,2),(2,3,0),(3,3,3)]⟩),
(372,⟨[⟨1,2,3,-1,[(1,(0,1,2)),(-1,(0,2,1)),(1,(3,3,3)),(-1,(3,5,2)),(-1,(4,1,3)),(1,(4,5,1))]⟩],[(0,0,0),(0,2,1),(1,1,1),(1,3,4),(2,0,5),(2,3,0),(3,3,3),(3,4,5),(4,1,3),(4,4,4)]⟩),
(373,⟨[⟨0,0,3,-1,[(1,(0,0,0)),(-1,(0,1,2)),(-1,(0,2,1)),(-1,(1,0,3)),(1,(1,1,1)),(1,(2,2,2)),(-1,(2,3,0)),(1,(3,3,3))]⟩],[(0,0,0),(0,1,2),(0,2,1),(1,0,3),(1,1,1),(2,2,2),(2,3,0),(3,3,3)]⟩),
(374,⟨[⟨0,0,3,-1,[(1,(0,0,0)),(-1,(0,1,2)),(-1,(0,2,1)),(-1,(1,0,3)),(1,(1,1,1)),(1,(2,2,2)),(-1,(2,3,0)),(1,(3,3,3))]⟩],[(0,0,0),(0,1,2),(0,2,1),(1,0,3),(1,1,1),(2,2,2),(2,3,0),(3,3,3)]⟩),
(375,⟨[⟨0,0,1,2,[(1,(0,1,2)),(1,(0,2,3)),(-1,(1,0,3)),(-1,(1,1,1)),(1,(2,0,1)),(-1,(2,2,2))]⟩,⟨0,0,2,2,[(1,(0,0,0)),(1,(0,2,3)),(-1,(1,0,3)),(1,(1,3,2)),(-1,(2,2,2)),(-1,(2,3,0))]⟩,⟨0,1,2,-2,[(-1,(0,0,0)),(1,(0,1,2)),(-1,(1,1,1)),(-1,(1,3,2)),(1,(2,0,1)),(1,(2,3,0))]⟩],[]⟩),
(376,⟨[⟨0,0,2,2,[(1,(0,0,0)),(1,(0,2,3)),(-1,(1,0,3)),(1,(1,3,2)),(-1,(2,2,2)),(-1,(2,3,0))]⟩],[(0,1,2),(1,0,3),(1,3,2),(2,0,4),(3,3,3),(3,4,5),(4,1,5),(4,4,4)]⟩),
(377,⟨[⟨0,0,3,5,[(-1,(0,0,0)),(3,(0,1,2)),(3,(0,2,3)),(1,(1,0,3)),(-2,(1,1,1)),(1,(1,3,4)),(-3,(2,2,2)),(3,(2,3,0)),(-4,(3,3,3)),(1,(3,4,5)),(-2,(3,5,0)),(-1,(4,1,5)),(-1,(4,4,4)),(2,(4,5,1))]⟩],[(0,0,0),(1,1,1),(1,3,4),(2,0,1),(2,3,0),(3,4,5),(4,1,5),(4,4,4)]⟩),
(378,⟨[⟨1,0,5,1,[(1,(0,0,0)),(-1,(0,2,3)),(1,(2,2,2)),(-1,(2,3,0)),(1,(3,3,3)),(-1,(3,5,2))]⟩],[(0,0,0),(0,1,2),(1,0,3),(1,1,1),(2,0,1),(2,3,0),(3,3,3),(3,5,2)]⟩),
(379,⟨[⟨1,0,5,1,[(1,(0,0,0)),(-1,(0,2,3)),(1,(2,2,2)),(-1,(2,3,0)),(1,(3,3,3)),(-1,(3,5,2))]⟩],[(0,0,0),(0,2,3),(2,2,2),(2,3,0),(3,3,3),(3,5,2)]⟩),
(380,⟨[⟨0,0,1,2,[(1,(0,1,2)),(1,(0,2,3)),(-1,(1,0,3)),(-1,(1,1,1)),(1,(2,0,1)),(-1,(2,2,2))]⟩],[(0,0,0),(1,3,5),(2,0,1),(2,3,0),(3,4,5),(3,5,4),(4,4,4),(4,5,1)]⟩),
(381,⟨[⟨0,2,4,-1,[(1,(0,0,0)),(-1,(0,1,2)),(-1,(1,0,3)),(1,(1,3,2)),(-1,(2,3,0)),(1,(4,1,3))]⟩],[(0,0,0),(0,1,2),(1,0,3),(1,3,2),(2,3,0),(4,1,3)]⟩),
(382,⟨[⟨2,1,5,1,[(1,(1,1,1)),(-1,(1,3,4)),(1,(3,3,3)),(-1,(3,4,5)),(-1,(4,1,3)),(1,(4,4,4))]⟩],[(1,1,1),(1,3,4),(3,3,3),(3,4,5),(4,1,3),(4,4,4)]⟩),
(383,⟨[⟨1,2,4,1,[(-1,(0,0,0)),(1,(0,2,1)),(-1,(3,4,5)),(1,(3,5,0)),(1,(4,0,5)),(-1,(4,5,1))]⟩],[(0,0,0),(0,2,1),(3,4,5),(3,5,0),(4,0,5),(4,5,1)]⟩),
(384,⟨[⟨0,1,4,2,[(1,(1,0,3)),(1,(1,3,4)),(-1,(3,3,3)),(1,(3,4,5)),(-1,(4,0,5)),(-1,(4,4,4))]⟩],[(0,0,0),(0,2,1),(1,0,3),(2,2,2),(2,3,0),(3,3,3),(3,5,2),(4,5,1)]⟩),
(385,⟨[⟨0,0,3,-1,[(1,(0,0,0)),(-1,(0,1,2)),(-1,(0,2,1)),(-1,(1,0,3)),(1,(1,1,1)),(1,(2,2,2)),(-1,(2,3,0)),(1,(3,3,3))]⟩],[(0,0,0),(0,1,2),(0,2,1),(1,0,3),(1,1,1),(2,2,2),(2,3,0),(3,3,3)]⟩),
(386,⟨[⟨0,3,4,-1,[(-1,(0,0,0)),(1,(0,2,3)),(-1,(2,2,2)),(1,(2,3,0)),(-1,(3,3,3)),(1,(4,0,2))]⟩],[(0,0,0),(0,2,3),(2,2,2),(2,3,0),(3,3,3),(4,0,2)]⟩),
(387,⟨[⟨2,2,4,1,[(-1,(0,0,0)),(1,(0,1,2)),(1,(1,0,3)),(-1,(1,3,4)),(-1,(2,1,3)),(1,(2,3,0))]⟩],[(0,0,0),(0,1,2),(1,0,3),(1,3,4),(2,1,3),(2,3,0)]⟩),
(388,⟨[⟨0,0,1,5,[(1,(0,0,0)),(2,(0,1,2)),(2,(0,2,3)),(-3,(1,0,3)),(-2,(1,1,1)),(-2,(2,2,2)),(-1,(2,3,0)),(3,(2,4,1)),(1,(3,3,3)),(-2,(3,4,5)),(1,(3,5,4)),(2,(4,0,5)),(-1,(4,4,4)),(-1,(4,5,1))]⟩],[(0,2,3),(1,3,2),(2,2,2),(2,4,1),(3,3,3),(3,5,4),(4,4,4),(4,5,1)]⟩),
(389,⟨[⟨0,4,5,1,[(1,(1,1,1)),(-1,(1,3,4)),(1,(2,3,0)),(-1,(2,4,1)),(1,(4,4,4)),(-1,(5,1,0))]⟩],[(1,0,3),(1,1,1),(2,3,0),(2,4,1),(3,3,3),(3,4,5),(4,0,5),(5,1,0)]⟩),
(390,⟨[⟨0,3,4,1,[(1,(0,0,0)),(-1,(0,2,3)),(1,(2,2,2)),(-1,(2,3,0)),(1,(3,3,3)),(-1,(4,0,2))]⟩],[(0,0,0),(0,2,3),(2,2,2),(2,3,0),(3,3,3),(4,0,2)]⟩),
(391,⟨[⟨0,0,4,1,[(1,(0,0,0)),(-1,(1,0,3)),(1,(1,3,4)),(-1,(2,3,0)),(1,(2,4,3)),(-1,(4,4,4))]⟩],[(0,0,0),(1,0,3),(1,3,4),(2,3,0),(2,4,3),(4,4,4)]⟩),
(392,⟨[⟨0,3,4,-1,[(-1,(1,1,1)),(1,(1,3,5)),(-1,(2,3,0)),(1,(2,4,1)),(-1,(3,4,5)),(1,(4,1,0))]⟩],[(0,1,2),(0,2,3),(2,2,2),(2,3,0),(3,3,3),(4,1,0)]⟩),
(393,⟨[⟨2,1,3,1,[(-1,(0,0,0)),(1,(0,2,1)),(-1,(2,2,2)),(1,(2,3,0)),(1,(3,0,2)),(-1,(3,3,3))]⟩],[(0,0,0),(0,2,1),(2,2,2),(2,3,0),(3,0,2),(3,3,3)]⟩),
(394,⟨[⟨2,1,3,1,[(-1,(0,0,0)),(1,(0,2,1)),(-1,(2,2,2)),(1,(2,3,0)),(1,(3,0,2)),(-1,(3,3,3))]⟩],[(0,0,0),(0,2,1),(2,2,2),(2,3,0),(3,0,2),(3,3,3)]⟩),
(395,⟨[⟨2,1,2,-1,[(1,(0,0,0)),(-1,(0,2,3)),(1,(2,2,2)),(-1,(2,3,0)),(-1,(3,0,1)),(1,(3,3,3))]⟩],[(0,0,0),(0,2,3),(2,2,2),(2,3,0),(3,0,1),(3,3,3)]⟩),
(396,⟨[⟨1,1,5,-1,[(1,(0,0,0)),(-1,(0,1,2)),(-1,(1,0,3)),(1,(1,3,2)),(-1,(2,3,0)),(1,(2,5,3))]⟩],[(0,0,0),(0,1,2),(1,0,3),(1,3,2),(2,3,0),(2,5,3)]⟩),
(397,⟨[⟨0,1,3,-3,[(-2,(1,0,3)),(-1,(1,1,1)),(-1,(2,3,0)),(1,(2,5,3)),(2,(3,0,1)),(1,(3,3,3)),(1,(4,1,0)),(-1,(4,5,1))]⟩],[(0,1,2),(0,2,5),(1,3,4),(2,2,2),(2,3,0),(3,4,5),(4,1,0),(4,4,4)]⟩),
(398,⟨[⟨1,3,4,1,[(-1,(0,0,0)),(1,(0,2,5)),(-1,(2,2,2)),(1,(2,3,0)),(1,(3,0,2)),(-1,(3,4,5))]⟩],[(0,0,0),(0,2,5),(2,2,2),(2,3,0),(3,0,2),(3,4,5)]⟩),
(399,⟨[⟨1,2,3,-1,[(1,(0,0,0)),(-1,(0,2,1)),(-1,(1,0,3)),(1,(1,1,1)),(-1,(3,1,0)),(1,(3,3,3))]⟩],[(0,0,0),(0,2,1),(1,0,3),(1,1,1),(3,1,0),(3,3,3)]⟩)
]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
def leafMinorJobs10 : List (Nat × RepeatFast.Chart.Packet) := [
(400,⟨[⟨0,0,2,1,[(1,(0,1,2)),(1,(1,0,3)),(-1,(1,1,1)),(-1,(2,5,3)),(-1,(4,0,2)),(1,(4,5,1))]⟩],[(0,2,5),(1,0,3),(1,3,4),(2,2,2),(3,3,3),(3,4,5),(4,0,2),(4,4,4)]⟩),
(401,⟨[⟨0,3,4,1,[(-1,(1,0,3)),(1,(1,4,0)),(1,(2,0,4)),(-1,(2,3,0)),(1,(3,3,3)),(-1,(4,4,4))]⟩],[(0,1,2),(0,2,1),(1,1,1),(1,4,0),(2,2,2),(2,3,0),(3,4,5),(4,3,5)]⟩),
(402,⟨[⟨0,0,3,-1,[(1,(0,0,0)),(-1,(0,1,2)),(-1,(0,2,1)),(-1,(1,0,3)),(1,(1,1,1)),(1,(2,2,2)),(-1,(2,3,0)),(1,(3,3,3))]⟩],[(0,0,0),(0,1,2),(0,2,1),(1,0,3),(1,1,1),(2,2,2),(2,3,0),(3,3,3)]⟩),
(403,⟨[⟨0,2,4,1,[(1,(1,0,3)),(-1,(1,4,0)),(1,(2,3,0)),(-1,(3,3,3)),(1,(3,4,5)),(-1,(4,0,5))]⟩],[(1,0,3),(1,4,0),(2,3,0),(3,3,3),(3,4,5),(4,0,5)]⟩),
(404,⟨[⟨0,3,4,-1,[(-1,(0,0,0)),(1,(0,2,3)),(-1,(2,2,2)),(1,(2,3,0)),(-1,(3,3,3)),(1,(4,0,2))]⟩],[(0,0,0),(0,2,3),(2,2,2),(2,3,0),(3,3,3),(4,0,2)]⟩),
(405,⟨[⟨1,3,5,2,[(1,(1,1,1)),(-1,(1,4,0)),(-1,(2,1,3)),(1,(2,3,0)),(1,(3,3,3)),(-1,(3,5,4)),(1,(4,4,4)),(-1,(4,5,1))]⟩],[(0,0,0),(0,2,5),(2,2,2),(2,3,0),(3,4,5),(3,5,4),(4,0,2),(4,4,4)]⟩),
(406,⟨[⟨1,0,5,1,[(1,(0,0,0)),(-1,(0,2,3)),(1,(2,2,2)),(-1,(2,3,0)),(1,(3,3,3)),(-1,(3,5,2))]⟩],[(0,0,0),(0,2,3),(2,2,2),(2,3,0),(3,3,3),(3,5,2)]⟩),
(407,⟨[⟨0,1,2,-1,[(1,(0,0,0)),(-1,(0,2,5)),(-1,(1,4,0)),(1,(2,2,2)),(-1,(3,0,2)),(1,(3,4,5))]⟩],[(0,0,0),(0,2,5),(1,4,0),(2,2,2),(3,0,2),(3,4,5)]⟩),
(408,⟨[⟨0,0,2,2,[(1,(0,0,0)),(1,(0,2,5)),(-1,(1,0,3)),(1,(1,4,2)),(-1,(2,2,2)),(-1,(2,3,0)),(1,(3,3,3)),(-1,(3,4,5))]⟩],[(0,1,2),(1,0,3),(1,4,2),(2,3,0),(3,0,4),(3,3,3),(4,1,0),(4,4,4)]⟩),
(409,⟨[⟨0,0,2,-1,[(-1,(0,1,2)),(-1,(1,0,3)),(1,(1,1,1)),(1,(2,5,3)),(1,(4,0,2)),(-1,(4,5,1))]⟩],[(0,1,2),(1,0,3),(1,4,0),(2,3,0),(3,1,4),(3,3,3),(4,0,2),(4,4,4)]⟩),
(410,⟨[⟨0,0,1,2,[(1,(0,1,2)),(1,(0,2,3)),(-1,(1,0,3)),(-1,(1,1,1)),(1,(2,0,1)),(-1,(2,2,2))]⟩],[(0,0,0),(1,1,1),(2,0,1),(2,3,0),(3,1,4),(3,4,5),(4,3,5),(4,4,4)]⟩),
(411,⟨[⟨0,0,1,2,[(1,(0,1,2)),(1,(0,2,3)),(-1,(1,0,3)),(-1,(1,1,1)),(1,(2,0,1)),(-1,(2,2,2))]⟩,⟨0,0,3,2,[(1,(0,1,2)),(1,(0,2,3)),(-1,(2,2,2)),(1,(2,3,0)),(-1,(3,1,0)),(-1,(3,3,3))]⟩,⟨0,1,3,2,[(1,(1,0,3)),(1,(1,1,1)),(-1,(2,0,1)),(1,(2,3,0)),(-1,(3,1,0)),(-1,(3,3,3))]⟩],[]⟩),
(412,⟨[⟨0,2,5,1,[(-1,(0,0,0)),(1,(0,2,3)),(1,(2,3,0)),(1,(3,0,4)),(-1,(3,3,3)),(-1,(5,2,4))]⟩],[(0,0,0),(0,2,3),(2,3,0),(3,0,4),(3,3,3),(5,2,4)]⟩),
(413,⟨[⟨0,0,1,-5,[(-1,(0,0,0)),(-2,(0,1,2)),(-2,(0,2,5)),(2,(1,0,3)),(3,(1,1,1)),(2,(2,2,2)),(1,(2,3,0)),(-3,(2,4,1)),(-1,(3,0,4)),(-1,(3,3,3)),(2,(3,4,5)),(-1,(4,1,3)),(1,(4,4,4))]⟩],[(0,0,0),(1,1,1),(2,3,0),(2,4,1),(3,0,4),(3,3,3),(4,1,3),(4,4,4)]⟩),
(414,⟨[⟨0,1,5,1,[(1,(1,0,3)),(1,(2,2,2)),(-1,(2,4,3)),(-1,(4,0,2)),(1,(4,4,4)),(-1,(5,2,4))]⟩],[(0,0,0),(0,1,2),(1,0,3),(2,2,2),(2,3,0),(3,1,4),(3,3,3),(5,2,4)]⟩),
(415,⟨[⟨1,4,5,-1,[(-1,(0,0,0)),(1,(0,1,2)),(-1,(1,1,1)),(1,(1,5,0)),(1,(2,0,5)),(-1,(2,2,2)),(1,(3,2,1)),(-1,(3,4,5))]⟩],[(0,0,0),(0,1,2),(1,1,1),(1,5,0),(2,0,5),(2,2,2),(3,2,1),(3,4,5)]⟩),
(416,⟨[⟨2,0,1,1,[(1,(0,0,0)),(-1,(0,1,2)),(-1,(1,0,3)),(1,(1,5,2)),(1,(4,1,3)),(-1,(4,5,1))]⟩],[(0,0,0),(0,1,2),(1,0,3),(1,5,2),(4,1,3),(4,5,1)]⟩),
(417,⟨[⟨0,1,3,-3,[(1,(0,0,0)),(-1,(0,3,5)),(-1,(1,0,3)),(-1,(1,1,1)),(-1,(1,5,0)),(1,(3,1,4)),(1,(3,3,3)),(1,(3,4,5)),(-1,(4,4,4)),(1,(4,5,1))]⟩],[(0,0,0),(0,3,5),(1,0,3),(1,1,1),(1,5,0),(3,1,4),(3,3,3),(3,4,5),(4,4,4),(4,5,1)]⟩),
(418,⟨[⟨0,0,1,-3,[(-1,(0,0,0)),(-1,(0,1,2)),(-1,(0,3,4)),(2,(1,0,3)),(1,(1,1,1)),(1,(2,2,2)),(1,(2,3,0)),(-2,(2,4,3)),(-1,(3,2,1)),(1,(3,4,5)),(-1,(4,0,5)),(1,(4,4,4))]⟩],[(0,0,0),(0,1,2),(0,3,4),(1,1,1),(2,2,2),(2,3,0),(3,2,1),(3,4,5),(4,0,5),(4,4,4)]⟩),
(419,⟨[⟨0,1,4,-3,[(1,(0,1,2)),(-1,(0,5,4)),(-1,(1,0,3)),(-2,(1,1,1)),(1,(2,1,3)),(-1,(2,2,2)),(1,(3,2,1)),(-1,(3,4,5)),(1,(4,0,5)),(1,(4,4,4)),(1,(4,5,1))]⟩],[(0,1,2),(0,5,4),(1,0,3),(2,1,3),(2,2,2),(3,2,1),(3,4,5),(4,0,5),(4,4,4),(4,5,1)]⟩),
(420,⟨[⟨0,1,5,1,[(-1,(0,0,0)),(1,(0,2,1)),(1,(1,3,0)),(1,(2,0,4)),(-1,(2,3,1)),(-1,(5,2,4))]⟩],[(0,0,0),(0,2,1),(1,3,0),(2,0,4),(2,3,1),(5,2,4)]⟩),
(421,⟨[⟨1,1,4,-1,[(1,(1,0,3)),(-1,(1,1,1)),(-1,(2,0,5)),(1,(2,3,1)),(-1,(3,3,3)),(1,(3,4,5))]⟩],[(1,0,3),(1,1,1),(2,0,5),(2,3,1),(3,3,3),(3,4,5)]⟩),
(422,⟨[⟨0,1,3,1,[(-1,(0,0,0)),(1,(0,1,2)),(1,(1,0,3)),(-1,(3,5,2)),(-1,(4,1,3)),(1,(4,5,0))]⟩],[(1,0,3),(1,1,1),(1,3,5),(2,0,4),(2,3,1),(3,4,5),(4,1,3),(4,4,4)]⟩),
(423,⟨[⟨0,2,4,-2,[(-1,(1,0,3)),(1,(1,1,1)),(-1,(2,1,4)),(-1,(2,3,1)),(1,(3,3,3)),(-1,(3,4,5)),(1,(4,0,5)),(1,(4,4,4))]⟩],[(0,0,0),(0,1,2),(1,0,3),(1,1,1),(2,3,1),(3,3,3),(3,5,2),(4,5,0)]⟩),
(424,⟨[⟨0,1,2,-7,[(4,(0,0,0)),(-1,(0,1,2)),(-3,(0,2,1)),(-2,(1,0,3)),(-5,(1,3,0)),(1,(2,1,5)),(3,(2,2,2)),(3,(2,3,1)),(2,(3,3,3)),(-1,(3,4,5)),(-1,(3,5,4)),(-2,(4,0,2)),(1,(4,4,4)),(1,(4,5,0))]⟩],[(0,1,2),(0,2,1),(1,1,1),(2,2,2)]⟩),
(425,⟨[⟨0,0,1,3,[(1,(0,0,0)),(1,(0,1,2)),(1,(0,2,3)),(-1,(1,0,3)),(-1,(1,1,1)),(-1,(1,3,0)),(-1,(2,2,2)),(1,(2,3,1))]⟩],[(0,0,0),(0,1,2),(0,2,3),(1,0,3),(1,1,1),(1,3,0),(2,2,2),(2,3,1)]⟩),
(426,⟨[⟨0,0,1,3,[(1,(0,0,0)),(1,(0,1,2)),(1,(0,2,3)),(-1,(1,0,3)),(-1,(1,1,1)),(-1,(1,3,0)),(-1,(2,2,2)),(1,(2,3,1))]⟩],[(0,0,0),(0,1,2),(0,2,3),(1,0,3),(1,1,1),(1,3,0),(2,2,2),(2,3,1)]⟩),
(427,⟨[⟨0,0,1,7,[(1,(0,0,0)),(3,(0,1,2)),(3,(0,2,3)),(-2,(1,0,3)),(-4,(1,1,1)),(-1,(1,3,4)),(1,(2,1,0)),(-3,(2,2,2)),(2,(2,3,1)),(-1,(3,3,3)),(-1,(3,4,5)),(2,(3,5,1)),(1,(4,0,5)),(1,(4,4,4)),(-2,(4,5,0))]⟩],[(0,0,0),(0,1,2),(0,2,3),(1,0,3),(2,1,0),(2,2,2)]⟩),
(428,⟨[⟨0,0,1,-5,[(-1,(0,0,0)),(-1,(0,1,2)),(-3,(0,2,3)),(2,(1,0,3)),(2,(1,1,1)),(1,(1,3,4)),(-1,(2,1,0)),(3,(2,2,2)),(-2,(2,3,1)),(1,(3,3,3)),(1,(3,4,5)),(-2,(3,5,2)),(-1,(4,0,5)),(-1,(4,4,4)),(2,(4,5,0))]⟩],[(0,0,0),(0,1,2),(0,2,3),(1,0,3),(2,1,0),(2,2,2)]⟩),
(429,⟨[⟨0,1,2,5,[(-2,(0,0,0)),(2,(0,1,2)),(1,(1,0,3)),(1,(1,1,1)),(3,(1,3,4)),(-3,(2,1,5)),(-2,(2,3,1)),(-1,(3,3,3)),(3,(3,4,5)),(-2,(3,5,2)),(1,(4,0,1)),(-3,(4,4,4)),(2,(4,5,0))]⟩],[(1,0,3),(1,1,1),(1,3,4),(2,1,5),(3,3,3),(3,4,5),(4,0,1),(4,4,4)]⟩),
(430,⟨[⟨2,1,4,-2,[(-1,(1,1,1)),(1,(1,3,5)),(1,(2,1,0)),(-1,(2,3,1)),(-1,(3,4,5)),(1,(3,5,4)),(1,(4,4,4)),(-1,(4,5,0))]⟩],[(1,0,3),(1,3,5),(3,3,3),(3,4,5),(4,0,1),(4,4,4)]⟩),
(431,⟨[⟨2,1,4,2,[(1,(1,1,1)),(-1,(1,3,5)),(-1,(2,1,0)),(1,(2,3,1)),(1,(3,4,5)),(-1,(3,5,4)),(-1,(4,4,4)),(1,(4,5,0))]⟩],[(0,0,0),(0,2,3),(1,1,1),(1,3,5),(2,1,0),(2,2,2),(3,3,3),(3,4,5),(4,0,2),(4,4,4)]⟩),
(432,⟨[⟨0,1,2,7,[(2,(0,0,0)),(-2,(0,1,2)),(-1,(1,0,3)),(5,(1,1,1)),(3,(1,3,5)),(-3,(2,1,4)),(-4,(2,3,1)),(1,(3,3,3)),(-3,(3,4,5)),(2,(3,5,2)),(-1,(4,0,1)),(3,(4,4,4)),(-2,(4,5,0))]⟩],[(1,0,3),(1,1,1),(1,3,5),(2,1,4),(3,3,3),(3,4,5),(4,0,1),(4,4,4)]⟩),
(433,⟨[⟨0,0,1,-13,[(-6,(0,0,0)),(-5,(0,1,2)),(-2,(0,2,5)),(3,(1,0,3)),(3,(1,1,1)),(7,(1,3,0)),(2,(2,1,4)),(2,(2,2,2)),(-4,(2,3,1)),(-3,(3,3,3)),(2,(3,4,5)),(1,(3,5,1)),(3,(4,0,2)),(-2,(4,4,4)),(-1,(4,5,0))]⟩],[(0,1,2),(1,0,3),(1,1,1),(1,3,0),(3,3,3),(3,5,1),(4,0,2),(4,5,0)]⟩),
(434,⟨[⟨0,0,1,-11,[(-6,(0,0,0)),(-3,(0,1,2)),(-2,(0,2,5)),(3,(1,0,3)),(1,(1,1,1)),(7,(1,3,0)),(2,(2,1,4)),(2,(2,2,2)),(-4,(2,3,1)),(-3,(3,3,3)),(2,(3,4,5)),(1,(3,5,2)),(3,(4,0,1)),(-2,(4,4,4)),(-1,(4,5,0))]⟩],[(0,1,2),(1,0,3),(1,1,1),(1,3,0),(3,3,3),(3,5,2),(4,0,1),(4,5,0)]⟩),
(435,⟨[⟨0,0,1,11,[(2,(0,0,0)),(5,(0,1,2)),(4,(0,2,5)),(-1,(1,0,3)),(-6,(1,1,1)),(-4,(1,3,4)),(1,(2,1,0)),(-4,(2,2,2)),(3,(2,3,1)),(1,(3,3,3)),(-4,(3,4,5)),(3,(3,5,1)),(-1,(4,0,2)),(4,(4,4,4)),(-3,(4,5,0))]⟩],[(0,1,2),(1,0,3),(2,1,0),(2,3,1),(3,3,3),(3,5,1),(4,0,2),(4,5,0)]⟩),
(436,⟨[⟨0,0,3,2,[(1,(0,1,2)),(1,(0,2,1)),(-1,(1,1,1)),(1,(1,3,5)),(-1,(2,2,2)),(1,(2,4,3)),(-1,(3,3,3)),(-1,(3,4,5))]⟩],[(0,0,0),(0,1,2),(0,2,1),(1,0,3),(1,1,1),(2,2,2),(2,4,3),(3,5,4),(4,4,4),(4,5,0)]⟩),
(437,⟨[⟨2,2,4,1,[(-1,(1,0,3)),(1,(1,3,2)),(-1,(2,3,1)),(1,(2,4,3)),(1,(4,0,1)),(-1,(4,4,4))]⟩],[(1,0,3),(1,3,2),(2,3,1),(2,4,3),(4,0,1),(4,4,4)]⟩),
(438,⟨[⟨1,2,3,1,[(1,(1,0,3)),(-1,(1,3,4)),(1,(2,2,2)),(-1,(2,4,3)),(-1,(4,0,2)),(1,(4,4,4))]⟩],[(1,0,3),(1,3,4),(2,2,2),(2,4,3),(4,0,2),(4,4,4)]⟩),
(439,⟨[⟨0,1,2,-7,[(4,(0,0,0)),(-2,(0,1,2)),(-2,(0,2,1)),(-4,(1,0,3)),(-3,(1,3,0)),(2,(2,2,2)),(2,(2,3,1)),(3,(2,4,3)),(1,(3,3,3)),(-2,(3,4,5)),(1,(3,5,4)),(2,(4,1,5)),(-1,(4,4,4)),(-1,(4,5,0))]⟩],[(0,1,2),(0,2,1),(1,1,1),(2,2,2)]⟩)
]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
def leafMinorJobs11 : List (Nat × RepeatFast.Chart.Packet) := [
(440,⟨[⟨1,3,5,1,[(1,(0,0,0)),(-1,(0,1,2)),(-1,(1,0,3)),(1,(1,3,2)),(1,(4,1,3)),(-1,(4,5,0))]⟩],[(0,0,0),(0,1,2),(1,0,3),(1,3,2),(4,1,3),(4,5,0)]⟩),
(441,⟨[⟨0,0,4,-1,[(-1,(0,2,5)),(1,(2,2,2)),(-1,(2,4,0)),(1,(3,4,5)),(-1,(3,5,2)),(1,(4,5,0))]⟩],[(0,2,5),(2,2,2),(2,4,0),(3,4,5),(3,5,2),(4,5,0)]⟩),
(442,⟨[⟨0,0,1,13,[(4,(0,0,0)),(4,(0,1,2)),(5,(0,2,1)),(-5,(1,0,3)),(-6,(1,1,1)),(-2,(1,3,4)),(-5,(2,2,2)),(1,(2,3,1)),(4,(2,5,3)),(1,(3,0,2)),(1,(3,3,3)),(-2,(3,4,5)),(2,(4,1,5)),(2,(4,4,4)),(-4,(4,5,0))]⟩],[(0,2,1),(1,0,3),(2,2,2),(2,3,1),(3,0,2),(3,3,3)]⟩),
(443,⟨[⟨0,0,1,3,[(2,(0,1,2)),(1,(0,2,1)),(-2,(1,1,1)),(-1,(1,3,2)),(-1,(2,2,2)),(1,(2,3,1))]⟩],[(0,2,1),(1,3,2),(2,2,2),(2,3,1)]⟩),
(444,⟨[⟨1,0,3,-1,[(-1,(0,0,0)),(1,(0,1,2)),(1,(1,0,3)),(-1,(1,1,1)),(1,(2,3,1)),(-1,(2,5,3)),(-1,(4,0,2)),(1,(4,5,0))]⟩],[(0,0,0),(0,1,2),(1,0,3),(1,1,1),(2,3,1),(2,5,3),(4,0,2),(4,5,0)]⟩),
(445,⟨[⟨0,0,2,-1,[(-1,(0,0,0)),(1,(1,0,3)),(-1,(1,1,1)),(1,(2,3,1)),(1,(3,1,0)),(-1,(3,3,3))]⟩],[(0,0,0),(1,0,3),(1,1,1),(2,3,1),(3,1,0),(3,3,3)]⟩),
(446,⟨[⟨0,0,1,-5,[(-3,(0,0,0)),(-1,(0,1,2)),(-1,(0,2,5)),(2,(1,0,3)),(3,(1,3,0)),(1,(2,2,2)),(-1,(2,3,1)),(1,(3,1,4)),(-2,(3,3,3)),(1,(3,4,5)),(1,(4,0,1)),(-1,(4,4,4))]⟩],[(0,0,0),(0,1,2),(0,2,5),(1,3,0),(2,2,2),(2,3,1),(3,1,4),(3,4,5),(4,0,1),(4,4,4)]⟩),
(447,⟨[⟨0,0,2,1,[(1,(0,0,0)),(-1,(1,0,3)),(1,(1,1,1)),(-1,(2,3,1)),(-1,(3,1,0)),(1,(3,3,3))]⟩],[(0,1,2),(1,1,1),(1,3,2),(2,3,1)]⟩),
(448,⟨[⟨0,0,2,1,[(1,(0,0,0)),(-1,(1,0,3)),(1,(1,1,1)),(-1,(2,3,1)),(-1,(3,1,0)),(1,(3,3,3))]⟩],[(0,0,0),(1,0,3),(1,1,1),(2,3,1),(3,1,0),(3,3,3)]⟩),
(449,⟨[⟨1,1,4,1,[(-1,(1,0,3)),(1,(1,1,1)),(1,(2,0,5)),(-1,(2,3,1)),(1,(3,3,3)),(-1,(3,4,5))]⟩],[(1,0,3),(1,1,1),(2,0,5),(2,3,1),(3,3,3),(3,4,5)]⟩),
(450,⟨[⟨2,2,5,-1,[(-1,(0,1,2)),(1,(0,2,3)),(-1,(1,0,3)),(1,(1,4,2)),(1,(2,1,4)),(-1,(2,2,2)),(1,(4,0,5)),(-1,(4,4,4))]⟩],[(0,1,2),(0,2,3),(1,1,1),(1,4,2),(2,2,2),(2,3,1),(3,3,3),(3,4,5)]⟩),
(451,⟨[⟨0,0,4,-1,[(-1,(0,1,2)),(-1,(1,0,3)),(1,(1,4,2)),(1,(2,1,5)),(-1,(2,3,1)),(1,(3,3,3)),(-1,(3,4,5)),(1,(4,0,1))]⟩],[(0,1,2),(1,0,3),(1,4,2),(2,1,5),(2,3,1),(3,3,3),(3,4,5),(4,0,1)]⟩),
(452,⟨[⟨2,2,4,1,[(-1,(0,0,0)),(1,(0,1,2)),(-1,(1,1,1)),(1,(1,4,0)),(1,(4,0,1)),(-1,(4,4,4))]⟩],[(0,0,0),(0,1,2),(1,1,1),(1,4,0),(4,0,1),(4,4,4)]⟩),
(453,⟨[⟨0,0,2,-5,[(-2,(0,0,0)),(-3,(0,2,3)),(2,(1,0,3)),(-1,(1,1,1)),(-1,(1,4,0)),(1,(2,1,4)),(3,(2,2,2)),(1,(2,3,1)),(1,(3,3,3)),(2,(3,4,5)),(-3,(3,5,2)),(-2,(4,3,5)),(-1,(4,4,4)),(3,(4,5,0))]⟩],[(0,1,2),(1,1,1),(1,4,0),(2,3,1),(3,4,5),(3,5,2),(4,3,5),(4,5,0)]⟩),
(454,⟨[⟨0,0,1,5,[(1,(0,0,0)),(3,(0,1,2)),(1,(0,2,3)),(-1,(1,0,3)),(-2,(1,1,1)),(-2,(1,4,0)),(-1,(2,1,5)),(-1,(2,2,2)),(2,(2,3,1)),(1,(3,4,5)),(-1,(3,5,4)),(-2,(4,3,2)),(1,(4,4,4)),(1,(4,5,0))]⟩],[(0,0,0),(1,0,3),(1,1,1),(1,4,0),(2,1,5),(2,3,1),(3,3,3),(3,4,5)]⟩),
(455,⟨[⟨0,2,3,1,[(1,(0,0,0)),(-1,(0,1,2)),(-1,(1,0,3)),(1,(1,4,2)),(1,(2,5,3)),(-1,(3,4,5)),(1,(4,1,5)),(-1,(4,5,0))]⟩],[(1,0,3),(1,1,1),(2,3,1),(3,0,4),(3,3,3),(3,4,5),(4,1,5),(4,4,4)]⟩),
(456,⟨[⟨0,0,4,-1,[(-1,(0,0,0)),(-1,(1,1,1)),(1,(1,4,0)),(1,(3,0,1)),(-1,(3,4,5)),(1,(4,1,5))]⟩],[(0,0,0),(1,1,1),(1,4,0),(3,0,1),(3,4,5),(4,1,5)]⟩),
(457,⟨[⟨1,4,5,1,[(1,(0,0,0)),(-1,(0,1,2)),(-1,(1,0,3)),(1,(1,4,2)),(1,(4,1,3)),(-1,(4,5,0))]⟩],[(0,0,0),(0,1,2),(1,0,3),(1,4,2),(4,1,3),(4,5,0)]⟩),
(458,⟨[⟨1,1,5,1,[(1,(0,1,2)),(-1,(0,2,1)),(1,(1,0,3)),(1,(1,1,1)),(-2,(1,4,2)),(1,(2,2,2)),(-1,(2,5,3)),(-1,(3,1,4)),(1,(3,4,5)),(-1,(4,0,5)),(1,(4,4,4))]⟩],[(0,1,2),(0,2,1),(1,0,3),(1,1,1),(2,2,2),(2,5,3),(3,1,4),(3,4,5),(4,0,5),(4,4,4)]⟩),
(459,⟨[⟨0,0,1,-2,[(-1,(0,0,0)),(-1,(0,1,2)),(1,(1,0,3)),(1,(1,4,0)),(1,(3,1,4)),(-1,(3,3,3)),(1,(4,3,2)),(-1,(4,4,4))]⟩],[(0,0,0),(0,1,2),(0,2,5),(1,0,3),(1,1,1),(1,4,0),(2,2,2),(2,3,1),(3,3,3),(3,4,5)]⟩),
(460,⟨[⟨0,0,2,1,[(1,(0,0,0)),(-1,(1,0,3)),(1,(1,1,1)),(-1,(2,3,1)),(-1,(3,1,0)),(1,(3,3,3))]⟩],[(0,0,0),(1,0,3),(1,1,1),(2,3,1),(3,1,0),(3,3,3)]⟩),
(461,⟨[⟨0,0,2,1,[(1,(0,0,0)),(-1,(1,0,3)),(1,(1,1,1)),(-1,(2,3,1)),(-1,(3,1,0)),(1,(3,3,3))]⟩],[(0,0,0),(1,0,3),(1,1,1),(2,3,1),(3,1,0),(3,3,3)]⟩),
(462,⟨[⟨2,3,5,-1,[(1,(0,0,0)),(-1,(0,1,2)),(-1,(1,0,3)),(1,(1,5,2)),(1,(4,1,5)),(-1,(4,5,0))]⟩],[(1,0,3),(1,1,1),(2,3,1),(2,4,3),(3,0,4),(3,3,3),(4,1,5),(4,4,4)]⟩),
(463,⟨[⟨0,1,4,2,[(1,(0,0,0)),(-1,(0,1,2)),(1,(1,1,1)),(1,(1,5,2)),(-1,(4,0,1)),(-1,(4,5,0))]⟩],[(1,1,1),(2,3,1),(2,4,3),(3,1,4),(3,3,3),(4,4,4)]⟩),
(464,⟨[⟨0,0,2,1,[(1,(0,0,0)),(-1,(1,0,3)),(1,(1,1,1)),(-1,(2,3,1)),(-1,(3,1,0)),(1,(3,3,3))]⟩],[(0,0,0),(1,0,3),(1,1,1),(2,3,1),(3,1,0),(3,3,3)]⟩),
(465,⟨[⟨0,3,4,-3,[(-1,(0,0,0)),(1,(0,1,2)),(1,(1,0,3)),(-1,(1,5,2)),(-1,(3,1,4)),(-1,(3,3,3)),(-1,(3,4,5)),(1,(4,3,5)),(1,(4,4,4)),(1,(4,5,0))]⟩],[(0,0,0),(0,1,2),(1,0,3),(1,5,2),(3,1,4),(3,3,3),(3,4,5),(4,3,5),(4,4,4),(4,5,0)]⟩),
(466,⟨[⟨0,0,2,1,[(1,(0,0,0)),(-1,(1,0,3)),(1,(1,1,1)),(-1,(2,3,1)),(-1,(3,1,0)),(1,(3,3,3))]⟩],[(0,0,0),(1,0,3),(1,1,1),(2,3,1),(3,1,0),(3,3,3)]⟩),
(467,⟨[⟨0,1,5,1,[(-1,(0,1,2)),(1,(0,3,4)),(1,(1,1,1)),(1,(2,2,2)),(-1,(2,3,1)),(-1,(5,2,4))]⟩],[(0,1,2),(0,3,4),(1,1,1),(2,2,2),(2,3,1),(5,2,4)]⟩),
(468,⟨[⟨0,1,5,1,[(-1,(0,1,2)),(1,(0,3,4)),(1,(1,1,1)),(1,(2,2,2)),(-1,(2,3,1)),(-1,(5,2,4))]⟩],[(0,0,0),(0,3,4),(1,0,3),(1,1,1),(1,2,0),(2,1,3),(2,3,1),(5,2,4)]⟩),
(469,⟨[⟨0,1,5,1,[(-1,(0,1,2)),(1,(0,3,4)),(1,(1,1,1)),(1,(2,2,2)),(-1,(2,3,1)),(-1,(5,2,4))]⟩],[(0,0,0),(0,3,4),(1,0,3),(1,1,1),(1,2,0),(2,1,3),(2,3,1),(5,2,4)]⟩),
(470,⟨[⟨0,1,4,-1,[(-1,(1,2,5)),(1,(2,2,2)),(-1,(2,4,0)),(1,(3,4,5)),(-1,(3,5,2)),(1,(4,5,0))]⟩],[(1,2,5),(2,2,2),(2,4,0),(3,4,5),(3,5,2),(4,5,0)]⟩),
(471,⟨[⟨0,3,4,-1,[(-1,(1,0,3)),(1,(1,2,5)),(-1,(2,2,2)),(1,(2,4,3)),(-1,(3,4,5)),(1,(4,0,2))]⟩],[(1,0,3),(1,2,5),(2,2,2),(2,4,3),(3,4,5),(4,0,2)]⟩),
(472,⟨[⟨0,2,5,1,[(1,(0,0,0)),(-1,(0,1,2)),(1,(1,1,1)),(-1,(1,2,0)),(1,(2,2,2)),(-1,(5,0,1))]⟩],[(0,0,0),(0,1,2),(1,1,1),(1,2,0),(2,2,2),(5,0,1)]⟩),
(473,⟨[⟨0,4,5,-1,[(-1,(0,0,0)),(1,(0,3,4)),(-1,(2,3,1)),(1,(2,4,0)),(-1,(4,4,4)),(1,(5,0,1))]⟩],[(1,0,3),(1,1,1),(4,1,3),(5,0,1)]⟩),
(474,⟨[⟨0,0,2,-1,[(-1,(0,0,0)),(1,(1,0,3)),(-1,(1,1,1)),(1,(2,3,1)),(1,(3,1,0)),(-1,(3,3,3))]⟩],[(0,0,0),(1,0,3),(1,1,1),(2,3,1),(3,1,0),(3,3,3)]⟩),
(475,⟨[⟨1,1,4,1,[(-1,(1,0,3)),(1,(1,1,1)),(1,(2,0,5)),(-1,(2,3,1)),(1,(3,3,3)),(-1,(3,4,5))]⟩],[(1,0,3),(1,1,1),(2,0,5),(2,3,1),(3,3,3),(3,4,5)]⟩),
(476,⟨[⟨2,0,1,1,[(1,(2,2,2)),(-1,(2,3,1)),(1,(3,3,3)),(-1,(3,5,2)),(-1,(4,2,3)),(1,(4,5,0))]⟩],[(2,2,2),(2,3,1),(3,3,3),(3,5,2),(4,2,3),(4,5,0)]⟩),
(477,⟨[⟨0,1,3,2,[(-1,(0,0,0)),(1,(0,3,5)),(1,(1,0,3)),(1,(1,4,0)),(-1,(3,3,3)),(-1,(3,4,5))]⟩],[(1,1,1),(2,1,3),(2,3,1),(3,3,3)]⟩),
(478,⟨[⟨1,0,1,2,[(1,(0,0,0)),(-1,(0,1,2)),(1,(1,0,3)),(-1,(1,4,0)),(-1,(2,1,4)),(1,(2,2,2)),(-1,(4,2,3)),(1,(4,4,4))]⟩],[(0,0,0),(0,1,2),(2,2,2),(2,3,1),(3,3,3),(3,5,1),(4,2,3),(4,5,0)]⟩),
(479,⟨[⟨1,1,5,1,[(1,(1,1,1)),(-1,(1,4,2)),(1,(2,2,2)),(-1,(2,3,1)),(1,(3,3,3)),(-1,(3,5,4)),(-1,(4,2,3)),(1,(4,4,4))]⟩],[(1,1,1),(1,4,2),(2,2,2),(2,3,1),(3,3,3),(3,5,4),(4,2,3),(4,4,4)]⟩)
]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
def leafMinorJobs12 : List (Nat × RepeatFast.Chart.Packet) := [
(480,⟨[⟨0,0,2,-1,[(-1,(0,0,0)),(1,(1,0,3)),(-1,(1,1,1)),(1,(2,3,1)),(1,(3,1,0)),(-1,(3,3,3))]⟩],[(0,0,0),(1,0,3),(1,1,1),(2,3,1),(3,1,0),(3,3,3)]⟩),
(481,⟨[⟨0,1,3,-2,[(1,(0,0,0)),(-1,(0,3,5)),(-1,(1,0,3)),(-1,(1,4,0)),(1,(3,3,3)),(1,(3,4,5))]⟩,⟨0,0,1,-2,[(-1,(0,0,0)),(-1,(0,1,2)),(1,(1,0,3)),(1,(1,1,1)),(1,(2,2,2)),(-1,(2,5,3)),(-1,(4,2,1)),(1,(4,5,0))]⟩,⟨0,0,3,2,[(1,(0,1,2)),(1,(0,3,5)),(-1,(1,1,1)),(1,(1,4,0)),(-1,(2,2,2)),(1,(2,5,3)),(-1,(3,3,3)),(-1,(3,4,5)),(1,(4,2,1)),(-1,(4,5,0))]⟩],[]⟩),
(482,⟨[⟨2,0,1,-1,[(-1,(0,0,0)),(1,(0,1,2)),(1,(1,0,3)),(-1,(1,1,1)),(-1,(2,2,2)),(1,(2,3,1)),(1,(3,2,1)),(-1,(3,3,3))]⟩],[(0,0,0),(0,1,2),(1,0,3),(1,1,1),(2,2,2),(2,3,1),(3,2,1),(3,3,3)]⟩),
(483,⟨[⟨2,0,1,-1,[(-1,(0,0,0)),(1,(0,1,2)),(1,(1,0,3)),(-1,(1,1,1)),(-1,(2,2,2)),(1,(2,3,1)),(1,(3,2,1)),(-1,(3,3,3))]⟩],[(0,0,0),(0,1,2),(1,0,3),(1,1,1),(2,2,2),(2,3,1),(3,2,1),(3,3,3)]⟩),
(484,⟨[⟨1,2,5,1,[(-1,(1,1,1)),(1,(1,4,0)),(1,(3,2,1)),(-1,(3,4,5)),(1,(4,1,5)),(-1,(4,5,0))]⟩],[(2,3,1),(2,5,3),(3,2,1),(3,3,3)]⟩),
(485,⟨[⟨0,2,3,1,[(1,(0,0,0)),(-1,(0,1,2)),(-1,(1,0,3)),(1,(1,4,2)),(1,(2,5,3)),(-1,(3,4,5)),(1,(4,1,5)),(-1,(4,5,0))]⟩],[(0,0,0),(0,1,2),(1,0,3),(1,4,2),(2,5,3),(3,4,5),(4,1,5),(4,5,0)]⟩),
(486,⟨[⟨2,0,1,-1,[(-1,(0,0,0)),(1,(0,1,2)),(1,(1,0,3)),(-1,(1,1,1)),(-1,(2,2,2)),(1,(2,3,1)),(1,(3,2,1)),(-1,(3,3,3))]⟩],[(0,0,0),(0,1,2),(1,0,3),(1,1,1),(2,2,2),(2,3,1),(3,2,1),(3,3,3)]⟩),
(487,⟨[⟨1,4,5,-1,[(-1,(0,0,0)),(1,(0,1,2)),(1,(1,0,3)),(-1,(1,4,2)),(-1,(4,1,3)),(1,(4,5,0))]⟩],[(0,0,0),(0,1,2),(1,0,3),(1,4,2),(4,1,3),(4,5,0)]⟩),
(488,⟨[⟨0,1,5,1,[(-1,(0,1,2)),(1,(0,3,4)),(1,(1,1,1)),(1,(2,2,2)),(-1,(2,3,1)),(-1,(5,2,4))]⟩],[(0,1,2),(0,3,4),(1,1,1),(2,2,2),(2,3,1),(5,2,4)]⟩),
(489,⟨[⟨2,0,1,1,[(1,(0,0,0)),(-1,(0,1,2)),(-1,(1,0,3)),(1,(1,1,1)),(1,(2,2,2)),(-1,(2,3,1)),(-1,(3,2,1)),(1,(3,3,3))]⟩],[(0,0,0),(0,1,2),(1,0,3),(1,1,1),(2,2,2),(2,3,1),(3,2,1),(3,3,3)]⟩),
(490,⟨[⟨0,0,2,1,[(1,(0,0,0)),(-1,(1,0,3)),(1,(1,5,2)),(-1,(2,2,2)),(1,(4,2,3)),(-1,(4,5,0))]⟩],[(0,0,0),(1,0,3),(1,5,2),(2,2,2),(4,2,3),(4,5,0)]⟩),
(491,⟨[⟨0,0,2,-1,[(-1,(0,0,0)),(1,(1,0,3)),(-1,(1,1,1)),(1,(2,3,1)),(1,(3,1,0)),(-1,(3,3,3))]⟩],[(0,0,0),(1,0,3),(1,1,1),(2,3,1),(3,1,0),(3,3,3)]⟩),
(492,⟨[⟨2,1,5,1,[(1,(0,0,0)),(-1,(0,3,4)),(1,(2,3,1)),(-1,(2,4,0)),(-1,(4,0,5)),(1,(4,4,4))]⟩],[(0,0,0),(0,3,4),(2,3,1),(2,4,0),(4,0,5),(4,4,4)]⟩),
(493,⟨[⟨0,2,5,1,[(1,(0,0,0)),(-1,(0,1,2)),(1,(1,1,1)),(-1,(1,2,0)),(1,(2,2,2)),(-1,(5,0,1))]⟩],[(0,0,0),(0,1,2),(1,1,1),(1,2,0),(2,2,2),(5,0,1)]⟩),
(494,⟨[⟨0,0,5,1,[(1,(0,4,1)),(-1,(1,1,1)),(1,(1,2,5)),(1,(3,1,4)),(-1,(3,4,5)),(-1,(5,2,4))]⟩],[(0,4,1),(1,1,1),(1,2,5),(3,1,4),(3,4,5),(5,2,4)]⟩),
(495,⟨[⟨0,0,3,-5,[(1,(0,0,0)),(-2,(0,1,2)),(-4,(0,4,1)),(-1,(1,0,3)),(4,(1,1,1)),(-3,(1,3,5)),(-2,(2,1,0)),(2,(2,2,2)),(3,(3,3,3)),(3,(3,4,5)),(-1,(3,5,4)),(-2,(4,2,3)),(1,(4,4,4)),(1,(4,5,0))]⟩],[(0,0,0),(1,0,3),(1,1,1),(2,1,0),(2,3,1),(3,3,3)]⟩),
(496,⟨[⟨0,2,3,-3,[(1,(0,0,0)),(-1,(0,4,3)),(-1,(1,0,3)),(1,(1,1,1)),(-1,(2,1,4)),(-2,(2,3,1)),(2,(3,3,3)),(1,(3,5,1)),(1,(4,4,4)),(-1,(4,5,0))]⟩],[(0,1,2),(0,4,3),(1,1,1),(1,3,0),(2,2,2),(3,3,3),(3,4,5),(3,5,1),(4,2,5),(4,5,0)]⟩),
(497,⟨[⟨2,1,4,-2,[(-1,(1,1,1)),(1,(1,3,0)),(1,(2,1,5)),(-1,(2,3,1)),(-1,(3,4,5)),(1,(3,5,4)),(1,(4,4,4)),(-1,(4,5,0))]⟩],[(0,0,0),(0,1,2),(1,0,3),(1,3,0),(2,1,5),(2,2,2),(3,3,3),(3,4,5),(4,2,1),(4,4,4)]⟩),
(498,⟨[⟨2,1,4,-1,[(1,(0,1,2)),(-1,(0,4,3)),(1,(1,0,3)),(-1,(1,1,1)),(-1,(4,0,2)),(1,(4,4,4))]⟩],[(0,1,2),(0,4,3),(1,0,3),(1,1,1),(4,0,2),(4,4,4)]⟩),
(499,⟨[⟨0,1,2,-1,[(1,(0,0,0)),(-1,(0,1,2)),(-1,(1,0,3)),(1,(1,1,1)),(-1,(1,3,0)),(1,(2,2,2)),(-1,(3,2,1)),(1,(3,3,3))]⟩],[(0,0,0),(0,1,2),(1,0,3),(1,1,1),(1,3,0),(2,2,2),(3,2,1),(3,3,3)]⟩),
(500,⟨[⟨1,1,5,-1,[(-1,(0,1,2)),(1,(0,4,3)),(-1,(1,0,3)),(1,(1,5,4)),(1,(4,0,2)),(-1,(4,4,4))]⟩],[(0,1,2),(0,4,3),(1,0,3),(1,5,4),(4,0,2),(4,4,4)]⟩),
(501,⟨[⟨1,0,3,1,[(1,(0,0,0)),(-1,(0,1,2)),(1,(1,1,1)),(-1,(1,2,0)),(1,(2,2,2)),(-1,(2,3,1))]⟩],[(0,0,0),(0,1,2),(1,1,1),(1,2,0),(2,2,2),(2,3,1)]⟩),
(502,⟨[⟨0,1,5,1,[(1,(1,0,3)),(1,(2,2,2)),(-1,(2,4,3)),(-1,(4,0,2)),(1,(4,4,4)),(-1,(5,2,4))]⟩],[(1,0,3),(2,2,2),(2,4,3),(4,0,2),(4,4,4),(5,2,4)]⟩),
(503,⟨[⟨0,1,4,2,[(1,(1,0,3)),(1,(1,3,4)),(-1,(3,3,3)),(1,(3,4,5)),(-1,(4,0,5)),(-1,(4,4,4))]⟩],[(0,0,0),(0,5,3),(1,0,3),(4,5,0)]⟩),
(504,⟨[⟨0,1,3,-1,[(1,(0,0,0)),(-1,(0,1,2)),(-1,(1,0,3)),(1,(3,5,2)),(1,(4,1,3)),(-1,(4,5,0))]⟩],[(1,0,3),(1,1,1),(1,3,5),(2,0,1),(2,3,4),(3,4,5),(4,1,3),(4,4,4)]⟩),
(505,⟨[⟨0,0,1,-1,[(-1,(0,1,2)),(1,(1,3,0)),(1,(2,1,5)),(-1,(2,3,4)),(-1,(3,4,5)),(1,(3,5,2)),(1,(4,4,4)),(-1,(4,5,0))]⟩],[(0,1,2),(1,0,3),(1,1,1),(1,3,0),(3,3,3),(3,5,2),(4,0,1),(4,5,0)]⟩),
(506,⟨[⟨0,0,3,-5,[(2,(0,0,0)),(-3,(0,1,2)),(-4,(0,2,3)),(3,(1,1,1)),(-3,(1,3,0)),(4,(2,2,2)),(-1,(2,3,4)),(-3,(2,4,1)),(4,(3,3,3)),(2,(3,4,5)),(-1,(3,5,2)),(-2,(4,0,5)),(1,(4,4,4)),(1,(4,5,0))]⟩],[(0,0,0),(1,0,3),(1,3,0),(3,3,3)]⟩),
(507,⟨[⟨0,0,2,-2,[(-1,(0,0,0)),(-1,(0,2,3)),(1,(1,0,3)),(-1,(1,3,5)),(1,(2,2,2)),(1,(2,3,4)),(1,(3,4,5)),(-1,(3,5,2)),(-1,(4,4,4)),(1,(4,5,0))]⟩],[(0,0,0),(1,0,3),(1,3,5),(2,4,0),(3,3,3),(3,4,5)]⟩),
(508,⟨[⟨0,0,1,-5,[(-2,(0,0,0)),(-1,(0,1,2)),(-2,(0,2,5)),(3,(1,0,3)),(1,(1,1,1)),(1,(1,3,0)),(2,(2,2,2)),(-2,(2,4,3)),(-1,(3,3,3)),(2,(3,4,5)),(-1,(3,5,1)),(-1,(4,0,2)),(1,(4,5,0))]⟩],[(0,2,5),(1,0,3),(2,2,2),(2,3,4),(3,3,3),(3,4,5),(4,0,2),(4,4,4)]⟩),
(509,⟨[⟨1,3,4,-1,[(1,(1,1,1)),(-1,(1,3,0)),(1,(3,4,5)),(-1,(3,5,1)),(-1,(4,1,5)),(1,(4,5,0))]⟩],[(0,1,2),(0,2,4),(2,2,2),(2,4,3),(3,3,3),(3,4,5),(4,1,5),(4,4,4)]⟩),
(510,⟨[⟨1,1,4,-1,[(-1,(1,1,1)),(1,(1,3,0)),(-1,(2,3,4)),(1,(2,5,1)),(1,(4,4,4)),(-1,(4,5,0))]⟩],[(1,1,1),(1,3,0),(2,3,4),(2,5,1),(4,4,4),(4,5,0)]⟩),
(511,⟨[⟨0,0,3,-2,[(-1,(0,1,2)),(-1,(0,2,3)),(1,(2,2,2)),(-1,(2,3,4)),(1,(3,1,4)),(1,(3,3,3))]⟩],[(0,0,0),(0,1,2),(0,2,3),(1,0,3),(1,3,0),(2,2,2),(2,3,4),(3,1,4)]⟩),
(512,⟨[⟨0,0,1,-2,[(-1,(0,0,0)),(-1,(0,1,2)),(1,(1,0,3)),(1,(1,3,2)),(1,(3,1,0)),(-1,(3,3,3))]⟩],[(0,2,4),(1,3,2),(2,2,2),(2,3,4)]⟩),
(513,⟨[⟨0,1,4,1,[(1,(1,0,3)),(-1,(2,0,5)),(1,(2,3,4)),(-1,(3,3,3)),(1,(3,4,5)),(-1,(4,4,4))]⟩],[(0,0,0),(0,2,3),(1,4,0),(2,0,5),(2,2,2),(3,3,3),(3,4,5),(4,3,2)]⟩),
(514,⟨[⟨1,0,1,-2,[(-1,(0,0,0)),(1,(0,1,2)),(1,(1,1,1)),(-1,(1,4,2)),(1,(3,4,5)),(-1,(3,5,1)),(-1,(4,0,5)),(1,(4,5,0))]⟩],[(2,1,3),(2,3,4),(3,3,3),(3,4,5),(4,0,5),(4,4,4)]⟩),
(515,⟨[⟨0,2,5,-1,[(-1,(0,0,0)),(1,(0,1,2)),(-1,(2,1,5)),(1,(3,4,5)),(-1,(3,5,2)),(-1,(4,4,4)),(1,(4,5,0)),(1,(5,0,4))]⟩],[(1,0,3),(1,1,1),(2,1,5),(3,3,3),(3,4,5),(4,3,1),(4,4,4),(5,0,4)]⟩),
(516,⟨[⟨0,1,4,1,[(1,(1,1,1)),(-1,(2,1,0)),(1,(2,3,4)),(1,(3,4,5)),(-1,(3,5,1)),(-1,(4,3,5)),(-1,(4,4,4)),(1,(4,5,0))]⟩],[(1,1,1),(2,1,0),(2,3,4),(3,4,5),(3,5,1),(4,3,5),(4,4,4),(4,5,0)]⟩),
(517,⟨[⟨0,2,4,1,[(1,(0,0,0)),(-1,(0,1,2)),(-1,(1,0,3)),(1,(1,5,2)),(1,(2,1,3)),(-1,(4,5,0))]⟩],[(0,0,0),(0,1,2),(1,0,3),(1,5,2),(2,1,3),(4,5,0)]⟩),
(518,⟨[⟨2,3,5,1,[(-1,(0,0,0)),(1,(0,1,2)),(1,(1,0,3)),(-1,(1,5,2)),(-1,(4,1,5)),(1,(4,5,0))]⟩],[(0,1,2),(0,2,4),(2,2,2),(2,4,3),(4,1,5),(4,4,4)]⟩),
(519,⟨[⟨1,0,3,-1,[(1,(1,1,1)),(-1,(1,5,4)),(1,(2,3,4)),(-1,(2,4,1)),(-1,(3,1,0)),(1,(3,4,5)),(-1,(4,0,5)),(1,(4,5,0))]⟩],[(1,1,1),(1,5,4),(2,3,4),(2,4,1),(3,1,0),(3,4,5),(4,0,5),(4,5,0)]⟩)
]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
def leafMinorJobs13 : List (Nat × RepeatFast.Chart.Packet) := [
(520,⟨[⟨0,0,4,1,[(1,(0,0,0)),(-1,(1,0,3)),(1,(1,1,1)),(-1,(3,1,0)),(1,(3,3,3)),(-1,(4,3,1))]⟩],[(0,0,0),(1,0,3),(1,1,1),(3,1,0),(3,3,3),(4,3,1)]⟩),
(521,⟨[⟨0,1,3,1,[(1,(1,4,2)),(-1,(2,2,2)),(1,(2,3,4)),(-1,(3,3,3)),(1,(4,2,3)),(-1,(4,4,4))]⟩],[(1,4,2),(2,2,2),(2,3,4),(3,3,3),(4,2,3),(4,4,4)]⟩),
(522,⟨[⟨0,1,3,-1,[(-1,(1,4,2)),(1,(2,2,2)),(-1,(2,3,4)),(1,(3,3,3)),(-1,(4,2,3)),(1,(4,4,4))]⟩],[(1,4,2),(2,2,2),(2,3,4),(3,3,3),(4,2,3),(4,4,4)]⟩),
(523,⟨[⟨0,3,5,1,[(1,(0,0,0)),(-1,(0,3,1)),(-1,(1,0,3)),(1,(1,1,1)),(1,(3,3,3)),(-1,(5,1,0))]⟩],[(0,0,0),(0,3,1),(1,0,3),(1,1,1),(3,3,3),(5,1,0)]⟩),
(524,⟨[⟨0,0,2,-1,[(-1,(0,0,0)),(1,(1,0,3)),(-1,(1,5,2)),(1,(2,2,2)),(-1,(4,2,3)),(1,(4,5,0))]⟩],[(0,0,0),(1,0,3),(1,5,2),(2,2,2),(4,2,3),(4,5,0)]⟩),
(525,⟨[⟨1,2,5,1,[(-1,(0,1,2)),(1,(0,2,3)),(-1,(1,0,3)),(1,(1,1,1)),(1,(4,0,2)),(-1,(4,5,1))]⟩],[(0,1,2),(0,2,3),(1,0,3),(1,1,1),(4,0,2),(4,5,1)]⟩),
(526,⟨[⟨0,3,4,-3,[(-1,(0,0,0)),(1,(0,2,5)),(-1,(1,1,1)),(1,(1,3,0)),(1,(2,1,3)),(-1,(2,2,2)),(-1,(3,3,3)),(-1,(3,4,5)),(-1,(3,5,4)),(1,(4,0,2)),(1,(4,4,4)),(1,(4,5,1))]⟩],[(0,0,0),(0,2,5),(1,1,1),(1,3,0),(2,1,3),(2,2,2),(3,3,3),(3,4,5),(3,5,4),(4,0,2),(4,4,4),(4,5,1)]⟩),
(527,⟨[⟨0,0,1,-17,[(-6,(0,0,0)),(-8,(0,1,2)),(-3,(0,2,4)),(6,(1,0,3)),(6,(1,1,1)),(5,(1,3,2)),(3,(2,2,2)),(-1,(2,3,4)),(-2,(2,4,3)),(-4,(3,3,3)),(-2,(3,4,5)),(6,(3,5,0)),(2,(4,1,5)),(4,(4,4,4)),(-6,(4,5,1))]⟩],[(0,2,4),(1,3,2),(2,2,2),(2,3,4)]⟩),
(528,⟨[⟨0,0,2,2,[(1,(0,1,2)),(1,(0,2,5)),(-1,(2,2,2)),(-1,(2,3,4)),(1,(3,3,3)),(-1,(3,4,5)),(-1,(4,1,3)),(1,(4,4,4))]⟩,⟨0,1,3,2,[(-1,(0,0,0)),(1,(0,2,5)),(1,(1,0,3)),(1,(1,3,2)),(-1,(2,2,2)),(1,(2,4,0)),(-1,(3,3,3)),(-1,(3,4,5))]⟩,⟨0,2,4,2,[(-1,(0,0,0)),(1,(0,1,2)),(1,(1,0,3)),(-1,(1,3,2)),(1,(2,3,4)),(1,(2,4,0)),(-1,(4,1,3)),(-1,(4,4,4))]⟩],[(0,1,2),(1,3,2),(3,3,3),(4,1,3)]⟩),
(529,⟨[⟨0,0,3,2,[(1,(0,1,2)),(1,(0,2,1)),(1,(1,0,3)),(-1,(1,1,1)),(-1,(2,2,2)),(1,(2,3,4)),(-1,(3,0,4)),(-1,(3,3,3))]⟩],[(0,2,1),(1,1,1),(1,3,2),(2,2,2),(2,3,4),(3,4,5),(4,1,5),(4,4,4)]⟩),
(530,⟨[⟨1,0,2,2,[(1,(0,1,2)),(-1,(0,2,4)),(1,(1,0,3)),(-1,(1,1,1)),(-1,(2,2,2)),(1,(2,3,4)),(1,(3,0,1)),(-1,(3,3,3))]⟩],[(1,1,1),(1,3,2),(2,2,2),(2,3,4),(3,0,1),(3,4,5),(4,1,5),(4,4,4)]⟩),
(531,⟨[⟨0,0,1,-2,[(-1,(0,0,0)),(-1,(0,1,2)),(1,(1,0,3)),(1,(1,3,2)),(1,(3,1,0)),(-1,(3,3,3))]⟩],[(0,2,4),(1,3,2),(2,2,2),(2,3,4)]⟩),
(532,⟨[⟨0,1,4,-1,[(-1,(1,0,3)),(1,(2,0,5)),(-1,(2,3,4)),(1,(3,3,3)),(-1,(3,4,5)),(1,(4,4,4))]⟩],[(1,0,3),(2,0,5),(2,3,4),(3,3,3),(3,4,5),(4,4,4)]⟩),
(533,⟨[⟨1,0,2,1,[(1,(0,1,2)),(-1,(0,2,4)),(2,(1,0,3)),(-1,(1,1,1)),(-1,(1,4,2)),(1,(2,3,4)),(-1,(2,5,3)),(-1,(3,3,3)),(1,(3,4,5)),(-1,(4,0,5)),(1,(4,5,1))]⟩],[(0,1,2),(0,2,4),(1,1,1),(1,4,2),(2,3,4),(2,5,3),(3,3,3),(3,4,5),(4,0,5),(4,5,1)]⟩),
(534,⟨[⟨0,1,4,1,[(-1,(0,0,0)),(1,(0,3,1)),(1,(1,0,3)),(-1,(3,3,3)),(1,(3,5,0)),(-1,(4,5,1))]⟩],[(0,0,0),(0,3,1),(1,0,3),(3,3,3),(3,5,0),(4,5,1)]⟩),
(535,⟨[⟨2,1,5,-1,[(-1,(0,1,2)),(1,(0,3,5)),(-1,(3,3,3)),(1,(3,5,2)),(1,(4,1,3)),(-1,(4,5,1))]⟩],[(0,1,2),(0,3,5),(1,1,1),(1,2,4),(2,2,2),(2,3,4)]⟩),
(536,⟨[⟨0,0,2,1,[(1,(0,3,1)),(-1,(2,2,2)),(-1,(3,3,3)),(1,(3,5,2)),(1,(4,2,3)),(-1,(4,5,1))]⟩],[(0,3,1),(2,2,2),(3,3,3),(3,5,2),(4,2,3),(4,5,1)]⟩),
(537,⟨[⟨0,1,3,1,[(1,(1,4,2)),(-1,(2,2,2)),(1,(2,3,4)),(-1,(3,3,3)),(1,(4,2,3)),(-1,(4,4,4))]⟩],[(1,4,2),(2,2,2),(2,3,4),(3,3,3),(4,2,3),(4,4,4)]⟩),
(538,⟨[⟨0,1,3,-2,[(1,(0,0,0)),(-1,(0,3,5)),(-1,(1,0,3)),(-1,(1,4,0)),(1,(3,3,3)),(1,(3,4,5))]⟩],[(1,0,3),(2,0,1),(2,2,2),(3,5,2),(4,2,3),(4,5,1)]⟩),
(539,⟨[⟨0,1,3,3,[(-1,(0,1,2)),(1,(0,3,5)),(1,(1,0,3)),(1,(1,1,1)),(1,(1,4,2)),(-1,(3,0,1)),(-1,(3,3,3)),(-1,(3,4,5))]⟩],[(0,1,2),(0,3,5),(1,0,3),(1,1,1),(1,4,2),(3,0,1),(3,3,3),(3,4,5)]⟩),
(540,⟨[⟨0,1,3,2,[(-1,(0,0,0)),(1,(0,3,5)),(1,(1,0,3)),(1,(1,4,0)),(-1,(3,3,3)),(-1,(3,4,5))]⟩],[(1,0,3),(2,2,2),(2,5,3),(3,2,1),(4,0,2),(4,5,1)]⟩),
(541,⟨[⟨0,0,5,-1,[(-1,(0,1,2)),(-1,(1,0,3)),(1,(1,1,1)),(1,(2,2,2)),(-1,(2,3,4)),(-1,(3,2,1)),(1,(3,3,3)),(1,(5,0,4))]⟩],[(0,1,2),(1,0,3),(1,1,1),(2,2,2),(2,3,4),(3,2,1),(3,3,3),(5,0,4)]⟩),
(542,⟨[⟨0,1,3,1,[(1,(0,0,0)),(-1,(0,3,1)),(1,(1,1,1)),(-1,(2,1,0)),(1,(2,3,4)),(-1,(3,0,4))]⟩],[(0,0,0),(0,3,1),(1,1,1),(2,1,0),(2,3,4),(3,0,4)]⟩),
(543,⟨[⟨0,0,5,-1,[(-1,(0,1,2)),(-1,(1,0,3)),(1,(1,1,1)),(1,(2,2,2)),(-1,(2,3,4)),(-1,(3,2,1)),(1,(3,3,3)),(1,(5,0,4))]⟩],[(0,1,2),(1,0,3),(1,1,1),(2,2,2),(2,3,4),(3,2,1),(3,3,3),(5,0,4)]⟩),
(544,⟨[⟨1,2,3,-1,[(1,(0,0,0)),(-1,(0,4,1)),(1,(2,3,4)),(-1,(2,5,0)),(-1,(3,0,4)),(1,(3,4,5)),(-1,(4,2,5)),(1,(4,5,1))]⟩],[(1,0,3),(1,3,2),(2,2,2),(2,3,4),(3,0,4),(3,3,3)]⟩),
(545,⟨[⟨0,0,1,3,[(1,(0,0,0)),(1,(0,1,2)),(1,(0,4,3)),(-1,(1,0,3)),(-1,(1,1,1)),(-1,(1,3,2)),(1,(2,3,4)),(-1,(2,5,0)),(-1,(4,4,4)),(1,(4,5,1))]⟩],[(0,0,0),(0,1,2),(0,4,3),(1,0,3),(1,1,1),(1,3,2),(2,3,4),(2,5,0),(4,4,4),(4,5,1)]⟩),
(546,⟨[⟨1,0,2,1,[(1,(0,1,2)),(-1,(0,3,4)),(1,(1,0,4)),(-1,(1,1,1)),(-1,(2,2,2)),(1,(2,3,1))]⟩],[(0,1,2),(0,3,4),(1,0,4),(1,1,1),(2,2,2),(2,3,1)]⟩),
(547,⟨[⟨1,0,3,1,[(1,(0,0,0)),(-1,(0,2,5)),(1,(1,2,3)),(-1,(1,4,0)),(-1,(3,3,3)),(1,(3,4,5))]⟩],[(0,0,0),(0,2,5),(1,2,3),(1,4,0),(3,3,3),(3,4,5)]⟩),
(548,⟨[⟨0,0,1,-13,[(3,(0,0,0)),(-8,(0,1,2)),(-8,(0,2,1)),(9,(1,1,1)),(2,(1,2,3)),(2,(1,3,2)),(-3,(2,0,4)),(6,(2,2,2)),(-3,(2,4,0)),(-2,(3,3,3)),(1,(3,4,5)),(1,(3,5,4)),(-1,(4,1,5)),(2,(4,4,4)),(-1,(4,5,1))]⟩],[(0,0,0),(1,1,1),(2,0,4),(2,4,0),(3,4,5),(3,5,4),(4,1,5),(4,5,1)]⟩),
(549,⟨[⟨1,0,2,1,[(-1,(2,2,2)),(1,(2,5,3)),(1,(3,0,1)),(-1,(3,3,3)),(1,(4,3,2)),(-1,(4,5,1))]⟩],[(2,2,2),(2,5,3),(3,0,1),(3,3,3),(4,3,2),(4,5,1)]⟩),
(550,⟨[⟨0,1,2,-2,[(-1,(1,2,3)),(-1,(1,3,4)),(1,(2,0,4)),(1,(2,2,2)),(-1,(3,0,2)),(1,(3,3,3))]⟩,⟨0,1,4,-2,[(-1,(1,2,3)),(-1,(1,3,4)),(1,(3,3,3)),(-1,(3,4,5)),(1,(4,2,5)),(1,(4,4,4))]⟩,⟨0,2,4,2,[(1,(2,0,4)),(1,(2,2,2)),(-1,(3,0,2)),(1,(3,4,5)),(-1,(4,2,5)),(-1,(4,4,4))]⟩],[]⟩),
(551,⟨[⟨0,0,4,-1,[(-1,(0,1,3)),(1,(1,1,1)),(-1,(1,3,4)),(1,(3,3,3)),(-1,(3,4,1)),(1,(4,4,4))]⟩],[(0,2,1),(1,1,1),(1,2,5),(4,1,5)]⟩),
(552,⟨[⟨0,0,3,-1,[(-1,(0,0,0)),(1,(2,0,4)),(-1,(2,5,1)),(1,(3,4,1)),(-1,(4,4,4)),(1,(4,5,0))]⟩],[(0,0,0),(2,0,4),(2,5,1),(3,4,1),(4,4,4),(4,5,0)]⟩),
(553,⟨[⟨0,1,3,-2,[(-1,(1,2,3)),(-1,(1,5,2)),(1,(2,2,2)),(-1,(2,3,1)),(1,(3,3,3)),(1,(3,5,1))]⟩],[(1,1,1),(2,1,4),(2,3,1),(3,4,5),(4,3,5),(4,4,4)]⟩),
(554,⟨[⟨0,1,2,7,[(4,(1,1,1)),(3,(1,5,4)),(-4,(2,1,4)),(-3,(2,3,1)),(2,(3,3,3)),(-1,(3,4,5)),(-1,(3,5,1)),(1,(4,3,5)),(1,(4,4,4)),(-2,(4,5,3))]⟩],[(1,5,4),(2,3,1),(3,4,5),(3,5,1),(4,3,5),(4,4,4)]⟩),
(555,⟨[⟨1,0,4,-1,[(1,(1,1,1)),(-1,(1,2,3)),(-1,(2,0,3)),(1,(2,2,2)),(-1,(3,1,2)),(1,(3,3,3)),(1,(3,4,5)),(-1,(3,5,1)),(-1,(4,3,5)),(1,(4,5,3))]⟩],[(1,1,1),(1,2,3),(2,0,3),(2,2,2),(3,1,2),(3,3,3),(3,4,5),(3,5,1),(4,3,5),(4,5,3)]⟩),
(556,⟨[⟨1,0,4,-1,[(-1,(1,0,3)),(1,(1,1,1)),(1,(2,2,2)),(-1,(2,3,5)),(-1,(3,1,2)),(-1,(3,2,1)),(1,(3,3,3)),(1,(3,4,5))]⟩],[(1,0,3),(1,1,1),(2,2,2),(2,3,5),(3,1,2),(3,2,1),(3,3,3),(3,4,5)]⟩),
(557,⟨[⟨0,0,4,1,[(1,(0,0,0)),(-1,(1,0,5)),(1,(1,2,4)),(-1,(3,2,0)),(1,(3,4,5)),(-1,(4,4,4))]⟩],[(0,1,3),(3,1,2),(3,3,3),(4,3,2)]⟩),
(558,⟨[⟨0,1,3,-5,[(-2,(1,1,1)),(-1,(1,2,4)),(-2,(1,3,2)),(2,(3,1,2)),(2,(3,3,3)),(-1,(3,4,5)),(2,(3,5,1)),(1,(4,2,5)),(1,(4,4,4)),(-2,(4,5,3))]⟩],[(1,2,4),(3,4,5),(4,2,5),(4,4,4)]⟩),
(559,⟨[⟨2,0,3,1,[(-1,(1,1,1)),(1,(1,4,0)),(-1,(2,2,2)),(1,(2,3,5)),(1,(3,1,2)),(1,(3,2,1)),(-1,(3,3,3)),(-1,(3,4,5))]⟩],[(1,1,1),(1,4,0),(2,2,2),(2,3,5),(3,1,2),(3,2,1),(3,3,3),(3,4,5)]⟩)
]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
def leafMinorJobs14 : List (Nat × RepeatFast.Chart.Packet) := [
(560,⟨[⟨1,0,1,1,[(1,(2,0,4)),(-1,(2,3,5)),(-1,(3,1,2)),(1,(3,4,5)),(1,(4,3,2)),(-1,(4,4,4))]⟩],[(2,0,4),(2,3,5),(3,1,2),(3,4,5),(4,3,2),(4,4,4)]⟩),
(561,⟨[⟨2,0,2,-1,[(-1,(0,0,0)),(1,(0,2,3)),(-1,(1,1,1)),(1,(1,4,2)),(-1,(2,2,2)),(1,(2,3,5)),(1,(3,0,1)),(1,(3,1,2)),(-1,(3,3,3)),(-1,(3,4,5))]⟩],[(0,0,0),(0,2,3),(1,1,1),(1,4,2),(2,2,2),(2,3,5),(3,0,1),(3,1,2),(3,3,3),(3,4,5)]⟩),
(562,⟨[⟨2,0,2,-1,[(-1,(2,1,4)),(1,(2,3,5)),(1,(3,1,2)),(-1,(3,4,5)),(-1,(4,3,0)),(1,(4,4,4))]⟩],[(2,1,4),(2,3,5),(3,1,2),(3,4,5),(4,3,0),(4,4,4)]⟩),
(563,⟨[⟨2,0,2,-1,[(-1,(2,1,4)),(1,(2,3,5)),(1,(3,1,2)),(-1,(3,4,5)),(-1,(4,3,0)),(1,(4,4,4))]⟩],[(2,1,4),(2,3,5),(3,1,2),(3,4,5),(4,3,0),(4,4,4)]⟩),
(564,⟨[⟨0,0,2,2,[(1,(0,0,0)),(1,(0,2,5)),(-1,(2,1,3)),(-1,(2,2,2)),(-1,(3,0,4)),(1,(3,1,2)),(1,(3,3,3)),(-1,(3,4,5)),(-1,(4,3,0)),(1,(4,4,4))]⟩],[(0,2,5),(2,1,3),(2,2,2),(2,3,5),(3,1,2),(3,3,3)]⟩),
(565,⟨[⟨0,0,5,1,[(1,(0,1,3)),(-1,(1,1,1)),(1,(1,2,3)),(-1,(2,2,2)),(1,(2,3,1)),(-1,(3,3,3)),(1,(3,5,4)),(1,(4,3,2)),(-1,(4,5,3)),(-1,(5,3,4))]⟩],[(0,0,0),(1,0,4),(1,1,1),(2,2,2),(2,4,0),(3,2,1),(3,4,5),(4,1,5),(4,3,2),(5,3,4)]⟩),
(566,⟨[⟨1,3,4,2,[(-1,(1,1,1)),(1,(1,2,3)),(-1,(2,2,2)),(1,(2,3,1)),(-1,(3,4,5)),(1,(3,5,4)),(1,(4,1,5)),(1,(4,3,2)),(-1,(4,4,4)),(-1,(4,5,3))]⟩],[(1,1,1),(1,2,3),(2,2,2),(2,3,1),(3,3,3),(3,4,5),(4,1,5),(4,3,2)]⟩),
(567,⟨[⟨0,0,3,-2,[(-1,(0,0,0)),(-1,(0,1,4)),(-1,(1,2,3)),(1,(1,4,0)),(1,(2,0,3)),(-1,(2,3,1)),(1,(3,2,1)),(1,(3,3,3)),(-1,(3,4,5)),(1,(3,5,4)),(1,(4,1,5)),(-1,(4,5,3))]⟩],[(0,0,0),(1,1,1),(1,4,0),(2,0,3),(2,2,2),(3,2,1),(3,3,3),(3,4,5),(4,1,5),(4,3,2)]⟩),
(568,⟨[⟨0,0,5,1,[(1,(0,0,0)),(1,(1,2,3)),(-1,(1,4,0)),(-1,(2,0,5)),(1,(2,3,1)),(-1,(3,3,3)),(1,(3,4,5)),(-1,(5,2,1))]⟩],[(0,1,3),(1,1,1),(1,2,3),(5,2,1)]⟩),
(569,⟨[⟨1,2,4,-2,[(-1,(1,2,3)),(1,(1,5,2)),(1,(2,1,3)),(-1,(2,2,2)),(1,(3,4,5)),(-1,(3,5,4)),(-1,(4,1,5)),(1,(4,4,4))]⟩],[(1,1,1),(1,5,2),(2,2,2),(2,3,1),(3,3,3),(3,4,5),(4,1,5),(4,5,3)]⟩),
(570,⟨[⟨0,0,1,5,[(4,(0,0,0)),(1,(0,3,5)),(3,(1,1,1)),(-4,(1,2,3)),(-4,(1,4,0)),(-1,(2,1,3)),(4,(2,2,2)),(-3,(2,3,1)),(2,(3,3,3)),(1,(3,4,5)),(-3,(3,5,4)),(-4,(4,0,2)),(-2,(4,1,5)),(3,(4,4,4)),(3,(4,5,3))]⟩],[(0,0,0),(1,1,1),(1,2,3),(1,4,0),(2,2,2),(2,3,1),(3,3,3),(3,4,5),(4,0,2),(4,1,5)]⟩),
(571,⟨[⟨0,0,1,-5,[(-3,(0,0,0)),(-1,(0,1,2)),(-1,(0,2,4)),(2,(1,0,4)),(3,(1,3,0)),(1,(2,1,3)),(1,(2,2,2)),(-2,(2,3,5)),(-1,(3,3,3)),(1,(3,4,5)),(1,(4,0,5)),(-1,(4,4,4))]⟩],[(0,1,2),(1,3,0),(2,1,3),(2,2,2),(3,2,0),(3,3,3)]⟩),
(572,⟨[⟨0,1,4,2,[(1,(1,0,4)),(1,(1,3,0)),(1,(2,2,2)),(-1,(2,3,5)),(-1,(3,2,0)),(1,(3,4,5)),(-1,(4,0,2)),(-1,(4,4,4))]⟩],[(0,0,0),(0,2,5),(1,3,0),(2,2,2),(2,3,5),(4,0,2)]⟩),
(573,⟨[⟨2,2,3,-1,[(1,(0,0,0)),(-1,(0,1,2)),(1,(1,1,1)),(-1,(1,4,2)),(1,(2,2,2)),(-1,(2,3,5)),(-1,(3,0,1)),(-1,(3,2,0)),(1,(3,3,3)),(1,(3,4,5))]⟩],[(0,0,0),(0,1,2),(1,1,1),(1,4,2),(2,2,2),(2,3,5),(3,0,1),(3,2,0),(3,3,3),(3,4,5)]⟩),
(574,⟨[⟨0,0,3,3,[(1,(0,0,0)),(2,(0,2,3)),(-1,(1,0,4)),(1,(1,5,2)),(-1,(2,2,2)),(1,(2,3,5)),(-1,(3,2,0)),(-1,(3,3,3)),(-1,(3,4,5)),(1,(4,4,4)),(-1,(4,5,3))]⟩],[(0,0,0),(1,0,4),(1,5,2),(2,2,2),(2,3,5),(3,2,0),(3,3,3),(3,4,5),(4,4,4),(4,5,3)]⟩),
(575,⟨[⟨0,1,2,-3,[(2,(0,0,0)),(-2,(0,1,2)),(-2,(1,0,4)),(-1,(1,4,3)),(2,(2,1,4)),(2,(2,2,2)),(-1,(2,3,5)),(-2,(3,2,0)),(1,(3,3,3)),(1,(3,4,5))]⟩],[(1,4,3),(2,3,5),(3,3,3),(3,4,5)]⟩),
(576,⟨[⟨0,0,1,5,[(2,(0,0,0)),(1,(0,1,2)),(2,(0,3,1)),(-1,(1,0,4)),(-2,(1,1,1)),(-2,(1,4,0)),(1,(2,1,4)),(-1,(2,3,5)),(-1,(3,3,3)),(2,(3,4,5)),(-1,(3,5,2)),(-1,(4,0,5)),(1,(4,5,3))]⟩],[(0,1,2),(1,0,4),(2,1,4),(2,3,5),(3,3,3),(3,5,2),(4,0,5),(4,5,3)]⟩),
(577,⟨[⟨1,0,5,1,[(1,(0,0,0)),(-1,(0,4,3)),(1,(2,2,2)),(-1,(2,3,5)),(-1,(3,2,0)),(1,(3,3,3)),(1,(3,4,5)),(-1,(3,5,2))]⟩],[(0,0,0),(0,4,3),(2,2,2),(2,3,5),(3,2,0),(3,3,3),(3,4,5),(3,5,2)]⟩),
(578,⟨[⟨0,2,4,1,[(1,(1,0,4)),(-1,(1,2,5)),(1,(2,2,2)),(-1,(3,0,2)),(1,(3,4,5)),(-1,(4,4,4))]⟩],[(0,0,0),(0,1,2),(2,1,3),(3,0,2),(3,3,3),(4,3,0)]⟩),
(579,⟨[⟨1,4,5,-2,[(-1,(0,0,0)),(1,(0,1,2)),(1,(1,0,4)),(-1,(1,1,1)),(-1,(2,2,2)),(1,(2,3,5)),(1,(3,2,1)),(-1,(3,3,3)),(-1,(3,4,5)),(1,(3,5,0)),(-1,(4,4,4)),(1,(4,5,3))]⟩],[(0,0,0),(0,1,2),(1,0,4),(1,1,1),(2,3,5),(2,4,1),(3,4,5),(3,5,0),(4,3,2),(4,4,4)]⟩),
(580,⟨[⟨0,0,3,1,[(1,(0,2,4)),(-1,(1,0,4)),(1,(1,4,3)),(-1,(2,2,2)),(1,(2,3,5)),(1,(3,0,2)),(-1,(3,3,3)),(-1,(3,4,5))]⟩],[(0,2,4),(1,0,4),(1,4,3),(2,2,2),(2,3,5),(3,0,2),(3,3,3),(3,4,5)]⟩),
(581,⟨[⟨0,0,2,5,[(-1,(0,0,0)),(3,(0,1,2)),(3,(0,2,5)),(1,(1,0,4)),(-2,(1,1,1)),(1,(1,5,0)),(-4,(2,2,2)),(-2,(2,3,5)),(1,(2,4,1)),(-1,(3,1,4)),(1,(3,2,1)),(1,(3,3,3)),(-1,(3,4,5)),(1,(4,3,2)),(-1,(4,5,3))]⟩],[(0,2,5),(2,4,1),(3,2,1),(3,4,5)]⟩),
(582,⟨[⟨0,1,2,-3,[(1,(0,0,0)),(-2,(0,1,2)),(1,(0,4,1)),(-2,(1,0,4)),(-1,(1,3,0)),(2,(2,1,4)),(1,(2,2,2)),(-1,(3,2,1)),(1,(3,3,3)),(-1,(3,4,5)),(1,(3,5,2)),(1,(4,0,5)),(-1,(4,5,3))]⟩],[(0,0,0),(0,4,1),(1,3,0),(2,2,2),(3,2,1),(3,3,3),(3,4,5),(3,5,2),(4,0,5),(4,5,3)]⟩),
(583,⟨[⟨1,1,3,2,[(1,(1,1,1)),(-1,(1,5,2)),(1,(2,2,2)),(-1,(2,3,5)),(1,(3,1,4)),(-1,(3,2,1)),(-1,(3,3,3)),(1,(3,4,5)),(-1,(4,4,4)),(1,(4,5,3))]⟩],[(0,0,0),(0,4,3),(1,0,4),(1,1,1),(3,2,1),(3,3,3),(4,2,0),(4,4,4)]⟩),
(584,⟨[⟨0,0,1,3,[(1,(0,0,0)),(2,(0,1,4)),(-1,(1,0,5)),(-2,(1,1,1)),(-1,(2,2,2)),(1,(2,4,1)),(1,(3,2,1)),(-1,(3,3,3)),(1,(3,4,5)),(-1,(3,5,0)),(1,(4,3,2)),(-2,(4,4,4)),(1,(4,5,3))]⟩],[(0,0,0),(1,0,5),(2,2,2),(2,4,1),(3,2,1),(3,3,3),(3,4,5),(3,5,0),(4,3,2),(4,5,3)]⟩),
(585,⟨[⟨0,0,1,3,[(1,(0,0,0)),(2,(0,1,4)),(-1,(1,0,5)),(-2,(1,1,1)),(-1,(2,3,0)),(1,(2,4,3)),(-1,(3,3,3)),(1,(3,4,5)),(2,(4,3,1)),(-2,(4,4,4))]⟩],[(0,0,0),(1,0,5),(2,3,0),(2,4,3),(3,3,3),(3,4,5)]⟩),
(586,⟨[⟨1,4,5,2,[(1,(0,0,0)),(-1,(0,1,4)),(-1,(1,0,5)),(1,(1,1,1)),(1,(2,2,2)),(-1,(2,3,0)),(-1,(3,2,1)),(1,(3,3,3)),(1,(3,4,5)),(-1,(3,5,2)),(1,(4,4,4)),(-1,(4,5,3))]⟩],[(2,2,2),(2,4,1),(3,2,1),(3,5,2)]⟩),
(587,⟨[⟨1,4,5,2,[(1,(0,0,0)),(-1,(0,1,4)),(-1,(1,0,5)),(1,(1,1,1)),(1,(2,2,2)),(-1,(2,3,0)),(-1,(3,2,1)),(1,(3,3,3)),(1,(3,4,5)),(-1,(3,5,2)),(1,(4,4,4)),(-1,(4,5,3))]⟩],[(0,0,0),(0,1,4),(1,0,5),(1,1,1),(2,2,2),(2,3,0),(3,2,1),(3,5,2),(4,3,5),(4,4,4)]⟩),
(588,⟨[⟨1,0,1,2,[(1,(0,0,0)),(-1,(0,1,4)),(1,(1,0,5)),(-1,(1,1,1)),(-1,(2,3,0)),(1,(2,5,1)),(1,(3,3,3)),(-1,(3,4,5)),(1,(4,4,4)),(-1,(4,5,3))]⟩],[(0,0,0),(0,1,4),(1,0,5),(1,4,0),(3,0,4),(3,4,5)]⟩),
(589,⟨[⟨0,1,3,5,[(-1,(0,1,4)),(1,(0,2,3)),(2,(1,0,5)),(3,(1,1,1)),(-2,(2,0,1)),(2,(2,3,0)),(-2,(3,1,0)),(-1,(3,2,1)),(-1,(3,3,3)),(-1,(3,4,5)),(-1,(4,3,5)),(1,(4,4,4))]⟩],[(0,0,0),(0,1,4),(1,1,1),(2,0,1),(2,3,0),(3,4,5),(4,3,5),(4,4,4)]⟩),
(590,⟨[⟨0,1,3,-5,[(-1,(0,0,0)),(3,(0,1,4)),(-2,(0,2,3)),(-3,(1,1,1)),(-2,(1,5,4)),(-1,(2,2,2)),(1,(2,3,0)),(1,(3,0,2)),(3,(3,2,1)),(1,(3,4,5)),(-1,(4,3,5)),(-1,(4,4,4)),(2,(4,5,3))]⟩],[(1,0,5),(2,2,2),(2,4,1),(3,0,2),(3,2,1),(3,4,5)]⟩),
(591,⟨[⟨0,0,2,5,[(2,(0,0,0)),(1,(0,1,4)),(2,(0,2,5)),(-1,(1,0,5)),(-1,(1,1,1)),(2,(1,5,0)),(-2,(2,2,2)),(-4,(2,3,0)),(1,(2,4,1)),(-1,(3,0,4)),(2,(3,3,3)),(-1,(3,4,5)),(2,(4,3,2)),(-2,(4,5,3))]⟩],[(0,1,4),(1,0,5),(1,1,1),(2,4,1),(3,0,4),(3,4,5)]⟩),
(592,⟨[⟨0,0,1,3,[(1,(0,0,0)),(2,(0,1,4)),(-1,(1,0,5)),(-2,(1,1,1)),(-1,(2,3,0)),(1,(2,4,3)),(-1,(3,3,3)),(1,(3,4,5)),(2,(4,3,1)),(-2,(4,4,4))]⟩],[(0,0,0),(1,0,5),(2,3,0),(2,4,3),(3,3,3),(3,4,5)]⟩),
(593,⟨[⟨1,0,5,1,[(1,(1,0,5)),(-1,(1,1,1)),(-1,(2,3,0)),(1,(2,4,1)),(1,(3,3,3)),(-1,(3,4,5)),(1,(4,1,0)),(-1,(4,5,3))]⟩],[(1,0,5),(1,1,1),(2,3,0),(2,4,1),(3,3,3),(3,4,5),(4,1,0),(4,5,3)]⟩),
(594,⟨[⟨0,2,4,-2,[(1,(0,0,0)),(-1,(0,1,4)),(-1,(2,0,3)),(-1,(2,3,0)),(1,(3,3,3)),(-1,(3,4,5)),(1,(4,1,5)),(1,(4,4,4))]⟩],[(0,0,0),(0,3,1),(1,0,5),(1,1,1),(2,3,0),(4,1,5)]⟩),
(595,⟨[⟨0,0,1,5,[(2,(0,0,0)),(3,(0,3,1)),(-4,(1,0,5)),(-2,(1,1,1)),(1,(1,2,3)),(2,(2,0,4)),(-2,(2,3,0)),(-1,(3,2,1)),(-1,(3,3,3)),(2,(3,4,5)),(2,(4,1,5)),(-2,(4,4,4))]⟩],[(0,0,0),(0,1,4),(0,3,1),(1,1,1),(2,0,4),(2,3,0)]⟩),
(596,⟨[⟨0,2,4,-2,[(1,(0,0,0)),(-1,(0,1,4)),(-1,(2,0,3)),(-1,(2,3,0)),(1,(3,3,3)),(-1,(3,4,5)),(1,(4,1,5)),(1,(4,4,4))]⟩],[(0,0,0),(0,3,1),(1,0,5),(1,1,1),(2,3,0),(4,1,5)]⟩),
(597,⟨[⟨0,0,1,-11,[(-3,(0,0,0)),(-2,(0,1,4)),(-6,(0,3,5)),(8,(1,0,5)),(4,(1,1,1)),(-1,(1,2,3)),(-5,(2,0,1)),(5,(2,3,0)),(1,(3,2,1)),(1,(3,3,3)),(-2,(3,4,5)),(-2,(4,1,0)),(2,(4,4,4))]⟩],[(0,0,0),(1,2,3),(2,0,1),(2,3,0),(3,2,1),(3,3,3)]⟩),
(598,⟨[⟨0,1,5,1,[(-1,(0,0,0)),(1,(0,3,2)),(1,(1,2,3)),(-1,(2,2,2)),(1,(2,3,0)),(1,(3,0,4)),(-1,(3,3,3)),(-1,(5,3,4))]⟩],[(0,0,0),(0,3,2),(1,2,3),(2,2,2),(2,3,0),(3,0,4),(3,3,3),(5,3,4)]⟩),
(599,⟨[⟨0,0,1,-11,[(-6,(0,0,0)),(-2,(0,1,4)),(-3,(0,3,5)),(4,(1,0,5)),(2,(1,1,1)),(5,(1,2,0)),(-2,(2,2,2)),(1,(2,3,0)),(1,(2,4,1)),(-3,(3,2,1)),(2,(3,3,3)),(-1,(3,4,5)),(2,(3,5,4)),(2,(4,0,2)),(-2,(4,5,3))]⟩],[(0,3,5),(1,2,0),(2,3,0),(2,4,1),(3,2,1),(3,4,5)]⟩)
]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
def leafMinorJobs15 : List (Nat × RepeatFast.Chart.Packet) := [
(600,⟨[⟨0,0,2,-5,[(-1,(0,0,0)),(-2,(0,1,4)),(-2,(0,3,2)),(-1,(1,0,5)),(2,(1,1,1)),(-1,(1,4,3)),(2,(2,0,4)),(2,(2,2,2)),(1,(2,3,0)),(-2,(3,2,1)),(1,(3,3,3)),(1,(3,4,5))]⟩],[(0,0,0),(1,0,5),(1,4,3),(2,3,0),(3,3,3),(3,4,5)]⟩),
(601,⟨[⟨0,0,2,3,[(1,(0,1,4)),(2,(0,3,1)),(-2,(1,1,1)),(2,(1,4,0)),(-1,(2,2,2)),(-2,(2,3,0)),(1,(3,1,2)),(-1,(3,4,5)),(1,(4,2,5)),(-1,(4,4,4))]⟩],[(0,1,4),(2,2,2),(3,1,2),(3,4,5),(4,2,5),(4,4,4)]⟩),
(602,⟨[⟨0,0,1,-7,[(-5,(0,0,0)),(-2,(0,3,5)),(5,(1,0,5)),(-2,(1,1,1)),(4,(1,4,0)),(-2,(2,2,2)),(1,(2,3,0)),(1,(2,5,4)),(2,(3,2,1)),(1,(3,3,3)),(-3,(3,4,5)),(2,(4,1,2)),(-1,(4,4,4)),(-1,(4,5,3))]⟩],[(0,0,0),(1,0,5),(2,3,0),(2,5,4),(3,3,3),(3,4,5),(4,4,4),(4,5,3)]⟩),
(603,⟨[⟨0,0,1,-5,[(-2,(0,0,0)),(-1,(0,1,4)),(-2,(0,3,5)),(3,(1,0,5)),(1,(1,1,1)),(1,(1,5,0)),(-1,(2,0,1)),(1,(2,3,0)),(1,(3,3,3)),(-1,(3,4,5)),(1,(4,4,4)),(-1,(4,5,3))]⟩],[(0,1,4),(1,0,5),(1,1,1),(1,5,0),(2,0,1),(2,3,0),(3,3,3),(3,4,5),(4,4,4),(4,5,3)]⟩),
(604,⟨[⟨0,1,4,-2,[(-1,(1,1,1)),(-1,(1,2,4)),(1,(3,2,1)),(-1,(3,4,5)),(1,(4,1,5)),(1,(4,4,4))]⟩],[(0,1,4),(0,4,1),(1,2,4),(3,2,1),(3,4,5),(4,1,5)]⟩),
(605,⟨[⟨0,2,4,-3,[(1,(0,0,0)),(-1,(0,1,4)),(-1,(1,1,1)),(1,(1,5,2)),(-1,(2,0,4)),(-1,(2,2,2)),(-1,(2,3,0)),(1,(3,2,1)),(1,(3,3,3)),(-2,(3,4,5)),(2,(4,1,5)),(2,(4,4,4)),(-1,(4,5,3))]⟩],[(0,0,0),(0,1,4),(1,1,1),(1,5,2),(2,0,4),(2,2,2),(2,3,0),(3,2,1),(3,3,3),(4,5,3)]⟩),
(606,⟨[⟨0,0,2,5,[(4,(0,0,0)),(1,(0,1,4)),(-2,(1,0,5)),(2,(1,1,1)),(-3,(2,1,3)),(2,(2,2,2)),(-4,(2,3,0)),(-2,(3,0,2)),(-2,(3,2,1)),(3,(3,3,3)),(1,(3,4,5)),(1,(4,3,5)),(-1,(4,4,4))]⟩],[(0,0,0),(0,1,4),(0,4,1),(1,0,5),(1,1,1),(2,3,0),(4,3,5),(4,4,4)]⟩),
(607,⟨[⟨0,0,3,2,[(1,(0,1,4)),(1,(0,4,1)),(1,(1,0,5)),(-1,(1,1,1)),(-1,(3,0,4)),(-1,(3,4,5))]⟩],[(0,4,1),(1,0,5),(1,1,1),(3,0,4),(4,1,5),(4,4,4)]⟩),
(608,⟨[⟨0,1,4,3,[(-1,(0,1,4)),(1,(0,5,1)),(1,(1,0,5)),(1,(1,1,1)),(1,(1,2,4)),(1,(2,2,2)),(-1,(2,4,3)),(-1,(3,0,2)),(-2,(3,2,1)),(2,(3,3,3)),(1,(3,4,5)),(-2,(4,3,5)),(-1,(4,5,3))]⟩],[(0,1,4),(0,5,1),(1,0,5),(1,1,1),(1,2,4),(2,2,2),(2,4,3),(3,0,2),(3,4,5),(4,5,3)]⟩),
(609,⟨[⟨0,0,2,-5,[(-2,(0,0,0)),(-1,(0,1,4)),(-2,(0,5,2)),(1,(1,0,5)),(1,(1,1,1)),(-2,(1,2,0)),(2,(2,2,2)),(4,(2,3,0)),(-1,(2,4,1)),(1,(3,0,4)),(-2,(3,3,3)),(1,(3,4,5)),(-2,(4,3,5)),(2,(4,5,3))]⟩],[(0,1,4),(1,0,5),(1,1,1),(2,4,1),(3,0,4),(3,4,5)]⟩),
(610,⟨[⟨0,0,2,-3,[(-1,(0,0,0)),(-1,(0,1,4)),(-1,(0,5,1)),(1,(1,1,1)),(-1,(1,4,0)),(1,(2,0,4)),(2,(2,3,0)),(-1,(3,3,3)),(1,(3,4,5)),(-1,(4,3,5)),(1,(4,5,3))]⟩],[(0,0,0),(0,1,4),(0,5,1),(1,1,1),(1,4,0),(2,0,4),(3,3,3),(3,4,5),(4,3,5),(4,5,3)]⟩),
(611,⟨[⟨0,0,2,-7,[(-2,(0,1,2)),(-5,(0,2,3)),(2,(1,0,3)),(1,(1,1,1)),(-3,(1,3,2)),(1,(2,1,5)),(5,(2,2,2)),(1,(2,3,1)),(2,(3,3,3)),(-1,(3,4,5)),(-1,(3,5,4)),(-2,(4,0,1)),(1,(4,4,4)),(1,(4,5,3))]⟩],[(0,1,2),(1,1,1),(1,3,2),(2,3,1)]⟩),
(612,⟨[⟨0,0,1,-11,[(-9,(0,1,2)),(-2,(0,2,4)),(-1,(1,0,3)),(5,(1,1,1)),(7,(1,5,2)),(4,(2,1,5)),(2,(2,2,2)),(-6,(2,3,1)),(6,(3,3,3)),(-4,(3,4,5)),(-2,(3,5,4)),(1,(4,0,1)),(4,(4,4,4)),(-5,(4,5,3))]⟩],[(0,1,2),(1,0,3),(1,1,1),(1,5,2),(4,0,1),(4,5,3)]⟩),
(613,⟨[⟨0,0,1,-11,[(-3,(0,0,0)),(-3,(0,1,2)),(-5,(0,4,3)),(5,(1,0,3)),(2,(1,1,1)),(4,(1,5,2)),(1,(2,1,5)),(-1,(2,2,2)),(3,(3,2,0)),(1,(3,4,5)),(-4,(3,5,4)),(-2,(4,0,1)),(-2,(4,2,5)),(4,(4,4,4))]⟩],[(0,0,0),(0,1,2),(0,4,3),(1,0,3),(2,1,5),(2,2,2),(3,2,0),(3,4,5)]⟩),
(614,⟨[⟨1,0,4,-1,[(-1,(0,0,0)),(1,(0,1,3)),(-1,(2,1,5)),(1,(2,3,0)),(-1,(3,3,3)),(1,(3,4,5))]⟩],[(0,0,0),(0,1,3),(2,1,5),(2,3,0),(3,3,3),(3,4,5)]⟩),
(615,⟨[⟨2,0,5,-1,[(-1,(0,0,0)),(1,(0,1,3)),(1,(1,0,4)),(-1,(1,5,0)),(1,(2,3,0)),(-1,(2,4,1)),(-1,(3,1,4)),(-1,(3,3,3)),(1,(3,4,5)),(1,(3,5,1))]⟩],[(0,0,0),(0,1,3),(1,0,4),(1,5,0),(2,3,0),(2,4,1),(3,1,4),(3,3,3),(3,4,5),(3,5,1)]⟩),
(616,⟨[⟨0,0,3,3,[(-1,(0,0,0)),(2,(0,1,3)),(2,(0,4,1)),(1,(1,0,4)),(-2,(1,1,1)),(1,(1,3,2)),(-1,(2,2,2)),(1,(2,3,0)),(-2,(3,3,3)),(-1,(3,4,5)),(1,(4,2,5)),(-1,(4,4,4))]⟩],[(0,0,0),(1,0,4),(1,3,2),(2,2,2),(2,3,0),(3,4,5),(4,2,5),(4,4,4)]⟩),
(617,⟨[⟨1,1,4,2,[(-1,(0,0,0)),(1,(0,1,3)),(1,(1,0,4)),(-1,(1,2,3)),(1,(3,1,0)),(-1,(3,4,5)),(1,(4,2,5)),(-1,(4,4,4))]⟩],[(0,1,3),(0,3,5),(3,3,3),(3,4,5)]⟩),
(618,⟨[⟨0,0,3,5,[(1,(0,0,0)),(4,(0,2,5)),(-1,(1,0,5)),(-1,(1,1,1)),(2,(1,4,0)),(-1,(2,2,2)),(1,(2,3,1)),(-1,(3,3,3)),(-3,(3,4,5)),(-1,(3,5,4)),(1,(4,1,2)),(-3,(4,2,0)),(1,(4,4,4)),(1,(4,5,3))]⟩],[(0,0,0),(1,0,5),(1,4,0),(3,4,5)]⟩),
(619,⟨[⟨0,1,4,-2,[(-1,(1,1,1)),(-1,(1,5,0)),(-1,(2,2,2)),(1,(2,3,1)),(1,(3,1,2)),(-1,(3,3,3)),(1,(4,2,0)),(1,(4,5,3))]⟩],[(0,0,0),(0,2,5),(1,0,5),(4,2,0)]⟩),
(620,⟨[⟨0,0,2,5,[(3,(0,1,3)),(2,(0,2,1)),(-2,(1,1,1)),(2,(1,2,4)),(-1,(2,0,5)),(-4,(2,2,2)),(1,(3,0,2)),(-3,(3,3,3)),(2,(3,4,5)),(-1,(4,1,5)),(3,(4,3,2)),(-2,(4,4,4))]⟩],[(0,1,3),(2,0,5),(3,0,2),(3,3,3),(4,1,5),(4,3,2)]⟩),
(621,⟨[⟨0,0,1,-5,[(-3,(0,0,0)),(1,(0,1,2)),(-3,(0,2,4)),(1,(1,0,3)),(4,(1,2,0)),(-1,(2,2,2)),(1,(2,3,5)),(2,(3,0,4)),(-1,(3,3,3)),(-1,(3,4,5)),(-1,(4,1,0)),(1,(4,4,4))]⟩],[(0,0,0),(0,1,2),(0,2,4),(1,0,3),(2,2,2),(2,3,5),(3,3,3),(3,4,5),(4,1,0),(4,4,4)]⟩),
(622,⟨[⟨0,0,1,-5,[(-4,(0,0,0)),(1,(0,1,2)),(-2,(0,2,4)),(2,(1,0,5)),(-1,(1,1,1)),(4,(1,2,0)),(-2,(2,2,2)),(2,(2,4,3)),(2,(3,0,4)),(-1,(3,3,3)),(-2,(3,4,5)),(1,(3,5,2)),(1,(4,3,1)),(-1,(4,5,3))]⟩],[(0,1,2),(1,1,1),(3,3,3),(3,5,2),(4,3,1),(4,5,3)]⟩),
(623,⟨[⟨0,0,1,5,[(3,(0,0,0)),(2,(0,2,5)),(-2,(1,0,3)),(-3,(1,2,0)),(1,(2,2,2)),(-1,(2,3,5)),(-1,(3,0,4)),(2,(3,3,3)),(-1,(3,4,5)),(-1,(4,3,2)),(1,(4,4,4))]⟩],[(0,0,0),(0,1,2),(0,2,5),(1,0,3),(2,2,2),(2,3,5),(3,1,0),(3,3,3)]⟩),
(624,⟨[⟨1,2,4,-2,[(1,(0,0,0)),(-1,(0,2,1)),(1,(1,1,1)),(-1,(1,2,0)),(-1,(3,0,4)),(1,(3,4,5)),(-1,(4,1,5)),(1,(4,4,4))]⟩],[(0,1,2),(0,2,1),(1,1,1),(1,2,0),(2,2,2),(2,4,0)]⟩),
(625,⟨[⟨0,1,3,-5,[(-2,(1,0,3)),(-2,(1,1,1)),(-1,(1,2,4)),(2,(2,1,4)),(-2,(2,3,5)),(2,(3,0,1)),(2,(3,3,3)),(1,(3,4,5)),(1,(4,2,5)),(-1,(4,4,4))]⟩],[(1,2,4),(3,4,5),(4,2,5),(4,4,4)]⟩),
(626,⟨[⟨0,0,3,-5,[(-1,(0,0,0)),(-2,(0,1,2)),(-2,(0,4,1)),(1,(1,1,1)),(-1,(1,2,4)),(1,(2,1,4)),(1,(2,2,2)),(-2,(2,3,5)),(1,(3,0,1)),(1,(3,3,3)),(2,(3,4,5)),(1,(3,5,2)),(1,(4,3,0)),(-1,(4,5,3))]⟩],[(0,0,0),(1,1,1),(1,2,4),(2,1,4),(2,2,2),(3,0,1),(3,3,3),(3,5,2),(4,3,0),(4,5,3)]⟩),
(627,⟨[⟨1,1,4,-1,[(-1,(0,1,2)),(1,(0,2,3)),(-1,(1,2,5)),(1,(1,3,2)),(-1,(3,3,3)),(1,(3,4,5))]⟩],[(0,1,2),(0,2,3),(1,2,5),(1,3,2),(3,3,3),(3,4,5)]⟩),
(628,⟨[⟨0,1,2,3,[(1,(1,1,1)),(1,(1,2,5)),(1,(1,4,2)),(-1,(2,1,3)),(-1,(2,2,2)),(-1,(2,3,1)),(1,(3,3,3)),(-1,(3,4,5))]⟩],[(0,1,2),(0,2,1),(1,1,1),(2,2,2)]⟩),
(629,⟨[⟨0,0,1,-5,[(-1,(0,1,2)),(-4,(0,2,4)),(2,(1,1,1)),(3,(1,2,5)),(-1,(2,1,5)),(1,(2,2,2)),(2,(3,0,4)),(-2,(3,4,5)),(-2,(4,0,1)),(2,(4,4,4))]⟩],[(0,1,2),(1,2,5),(2,1,5),(2,2,2)]⟩),
(630,⟨[⟨0,2,3,2,[(-1,(0,1,2)),(1,(0,3,5)),(1,(1,0,3)),(-1,(1,2,5)),(1,(2,1,4)),(1,(2,2,2)),(-1,(3,0,4)),(-1,(3,3,3))]⟩],[(1,1,1),(1,2,5),(2,1,4),(3,4,5),(4,2,1),(4,4,4)]⟩),
(631,⟨[⟨0,0,1,-5,[(-3,(0,0,0)),(-2,(0,1,2)),(2,(1,2,5)),(3,(1,4,3)),(2,(2,1,4)),(-2,(2,2,2)),(-1,(3,0,4)),(-2,(3,4,5)),(3,(3,5,0)),(4,(4,0,2)),(-1,(4,4,4)),(-3,(4,5,3))]⟩],[(0,3,5),(1,4,3),(3,3,3),(3,4,5)]⟩),
(632,⟨[⟨0,1,2,-5,[(-1,(0,0,0)),(-2,(0,1,2)),(3,(0,3,5)),(-4,(1,2,5)),(-1,(1,5,2)),(2,(2,1,3)),(3,(2,2,2)),(1,(3,0,4)),(1,(3,2,0)),(-3,(3,3,3)),(1,(3,4,5)),(-1,(4,4,4)),(1,(4,5,3))]⟩],[(0,0,0),(0,3,5),(1,5,2),(2,2,2),(3,0,4),(3,2,0),(3,3,3),(3,4,5),(4,4,4),(4,5,3)]⟩),
(633,⟨[⟨0,2,3,-3,[(1,(0,1,2)),(-1,(0,4,3)),(-1,(2,1,5)),(-1,(2,2,2)),(-1,(2,3,1)),(1,(3,2,1)),(1,(3,3,3)),(1,(3,4,5))]⟩],[(1,1,1),(1,2,5),(2,1,5),(3,2,1)]⟩),
(634,⟨[⟨0,1,2,7,[(3,(0,0,0)),(-3,(0,1,4)),(3,(1,1,1)),(2,(1,2,5)),(2,(1,5,2)),(-2,(2,2,2)),(-3,(2,3,0)),(-2,(2,4,3)),(-3,(3,0,1)),(4,(3,3,3)),(-1,(3,4,5)),(-1,(4,3,5)),(3,(4,4,4)),(-2,(4,5,3))]⟩],[(0,0,0),(0,1,4),(1,1,1),(2,3,0),(3,0,1),(3,4,5),(4,3,5),(4,4,4)]⟩),
(635,⟨[⟨1,0,5,-1,[(-1,(0,0,0)),(1,(0,1,4)),(-1,(2,1,5)),(1,(2,3,0)),(-1,(3,3,3)),(1,(3,4,5)),(-1,(4,4,4)),(1,(4,5,3))]⟩],[(0,0,0),(0,1,4),(2,1,5),(2,3,0),(3,3,3),(3,4,5),(4,4,4),(4,5,3)]⟩),
(636,⟨[⟨0,0,3,-5,[(-1,(0,0,0)),(-1,(0,1,4)),(-3,(0,4,1)),(1,(1,1,1)),(-1,(1,2,5)),(-1,(2,0,4)),(1,(2,2,2)),(2,(3,0,1)),(1,(3,3,3)),(1,(3,4,5)),(1,(3,5,0)),(-1,(4,3,2)),(2,(4,4,4)),(-1,(4,5,3))]⟩],[(0,0,0),(0,1,4),(0,4,1),(1,1,1),(1,2,5),(2,0,4),(2,2,2),(3,3,3),(3,4,5),(3,5,0),(4,3,2),(4,5,3)]⟩),
(637,⟨[⟨0,2,3,2,[(-1,(0,0,0)),(1,(0,4,3)),(1,(2,0,5)),(1,(2,3,0)),(-1,(3,3,3)),(-1,(3,4,5))]⟩],[(0,1,4),(0,4,3),(1,1,1),(1,3,2),(2,2,2),(3,3,3),(4,2,1),(4,4,4)]⟩),
(638,⟨[⟨0,0,1,-11,[(3,(0,0,0)),(-8,(0,1,4)),(-6,(0,4,1)),(10,(1,1,1)),(-2,(1,2,5)),(3,(1,5,4)),(1,(2,0,5)),(2,(2,2,2)),(-3,(2,3,0)),(-4,(3,0,1)),(3,(3,3,3)),(1,(3,4,5)),(-2,(4,1,2)),(5,(4,4,4)),(-3,(4,5,3))]⟩],[(0,0,0),(1,5,4),(2,0,5),(2,3,0),(3,3,3),(3,4,5),(4,4,4),(4,5,3)]⟩),
(639,⟨[⟨1,0,5,1,[(1,(0,0,0)),(-1,(0,1,4)),(1,(2,1,5)),(-1,(2,3,0)),(1,(3,3,3)),(-1,(3,4,5)),(1,(4,4,4)),(-1,(4,5,3))]⟩],[(1,1,1),(1,2,5),(2,1,5),(2,2,2),(3,0,1),(3,3,3),(4,3,2),(4,5,3)]⟩)
]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
def leafMinorJobs16 : List (Nat × RepeatFast.Chart.Packet) := [
(640,⟨[⟨0,1,4,3,[(1,(1,0,4)),(1,(1,1,1)),(1,(1,2,5)),(-1,(2,1,3)),(1,(2,3,0)),(-1,(3,0,1)),(-1,(3,2,0)),(1,(3,3,3)),(1,(3,4,5)),(-2,(4,3,5)),(-1,(4,4,4))]⟩],[(1,0,4),(1,1,1),(1,2,5),(2,1,3),(2,3,0),(3,0,1),(3,2,0),(3,3,3),(3,4,5),(4,4,4)]⟩),
(641,⟨[⟨0,0,3,5,[(3,(0,0,0)),(1,(0,1,4)),(1,(0,5,2)),(-1,(1,0,4)),(-1,(1,1,1)),(2,(1,2,5)),(-1,(2,2,2)),(-2,(2,3,0)),(3,(2,4,1)),(-2,(3,0,1)),(-1,(3,2,0)),(1,(3,3,3)),(-3,(3,4,5)),(1,(4,3,5)),(-1,(4,5,3))]⟩],[(0,1,4),(1,0,4),(1,1,1),(3,0,1)]⟩),
(642,⟨[⟨0,1,3,-2,[(-1,(1,2,5)),(-1,(1,3,2)),(1,(2,2,2)),(-1,(2,4,3)),(1,(3,3,3)),(1,(3,4,5))]⟩],[(1,3,2),(2,2,2),(2,3,0),(3,2,0)]⟩),
(643,⟨[⟨1,1,2,-2,[(1,(0,0,0)),(-1,(0,1,4)),(-1,(1,1,1)),(1,(1,2,5)),(1,(2,2,2)),(-1,(2,3,0)),(-1,(3,0,2)),(1,(3,3,3)),(-1,(3,4,5)),(1,(3,5,1)),(1,(4,4,4)),(-1,(4,5,3))]⟩],[(0,0,0),(0,1,4),(2,2,2),(2,3,0),(3,0,2),(3,4,5),(4,3,5),(4,4,4)]⟩),
(644,⟨[⟨0,1,3,5,[(-1,(0,0,0)),(1,(0,1,4)),(-1,(1,1,1)),(2,(1,2,5)),(4,(1,4,3)),(1,(2,0,5)),(-2,(2,2,2)),(1,(2,3,0)),(-3,(3,3,3)),(-3,(3,4,5)),(1,(3,5,1)),(2,(4,3,2)),(-1,(4,4,4)),(-1,(4,5,3))]⟩],[(1,2,5),(2,0,5),(2,2,2),(3,0,2)]⟩),
(645,⟨[⟨0,0,1,7,[(5,(0,0,0)),(2,(0,3,2)),(-4,(1,2,5)),(-3,(1,4,3)),(1,(2,0,5)),(4,(2,2,2)),(-5,(2,3,0)),(-6,(3,0,2)),(3,(3,3,3)),(3,(3,4,5))]⟩],[(0,0,0),(1,4,3),(2,0,5),(2,3,0),(3,3,3),(3,4,5)]⟩),
(646,⟨[⟨0,0,1,11,[(1,(0,0,0)),(8,(0,1,5)),(2,(0,3,2)),(-7,(1,0,5)),(-6,(1,1,1)),(2,(1,2,4)),(-2,(2,2,2)),(1,(2,3,0)),(1,(2,4,3)),(6,(3,0,1)),(-3,(3,3,3)),(-1,(3,4,5)),(-2,(3,5,4)),(-2,(4,1,0)),(2,(4,5,3))]⟩],[(0,0,0),(1,0,5),(2,3,0),(2,4,3),(3,3,3),(3,4,5)]⟩),
(647,⟨[⟨0,0,2,5,[(3,(0,0,0)),(-1,(0,1,5)),(3,(0,3,1)),(-4,(2,3,0)),(-1,(2,4,3)),(-3,(3,0,1)),(1,(3,1,0)),(1,(3,3,3)),(1,(3,4,5))]⟩],[(0,0,0),(0,1,5),(0,3,1),(2,4,3),(3,0,1),(3,1,0),(3,3,3),(3,4,5)]⟩),
(648,⟨[⟨0,0,3,-5,[(2,(0,0,0)),(-3,(0,1,5)),(-4,(0,4,3)),(3,(1,1,1)),(-1,(1,2,4)),(-2,(1,3,2)),(2,(2,2,2)),(-2,(2,3,0)),(-2,(3,0,1)),(4,(3,3,3)),(3,(3,4,5)),(-1,(4,2,1)),(1,(4,4,4))]⟩],[(0,0,0),(0,1,5),(0,4,3),(1,1,1),(1,2,4),(2,0,5),(2,3,0),(3,3,3),(4,2,1),(4,4,4)]⟩),
(649,⟨[⟨0,0,3,5,[(2,(0,0,0)),(2,(0,1,5)),(1,(0,5,2)),(-1,(1,1,1)),(1,(1,2,4)),(-1,(2,2,2)),(-2,(2,3,0)),(3,(2,4,1)),(-2,(3,0,1)),(-1,(3,1,4)),(1,(3,3,3)),(-3,(3,4,5)),(1,(4,3,5)),(-1,(4,5,3))]⟩],[(0,0,0),(0,1,5),(0,5,2),(1,0,3),(1,2,4),(2,2,2),(2,3,0),(3,1,4),(4,3,5),(4,5,3)]⟩),
(650,⟨[⟨0,0,1,11,[(3,(0,0,0)),(6,(0,1,5)),(2,(0,5,4)),(-5,(1,0,5)),(-4,(1,1,1)),(-2,(1,2,4)),(2,(2,2,2)),(-3,(2,3,0)),(1,(2,4,3)),(2,(3,0,1)),(-2,(3,1,2)),(1,(3,3,3)),(-1,(3,4,5)),(2,(4,3,1)),(-2,(4,5,3))]⟩],[(0,0,0),(1,0,5),(2,3,0),(2,4,3),(3,3,3),(3,4,5)]⟩),
(651,⟨[⟨0,0,4,2,[(1,(0,1,3)),(1,(0,3,2)),(-1,(1,1,1)),(1,(1,2,4)),(-1,(2,2,2)),(1,(2,4,3)),(-1,(3,3,3)),(1,(3,5,1)),(-1,(4,4,4)),(-1,(4,5,3))]⟩],[(0,0,0),(2,3,0),(2,4,3),(3,3,3),(3,4,5),(4,0,5)]⟩),
(652,⟨[⟨1,2,3,2,[(1,(0,0,0)),(-1,(0,3,5)),(-1,(1,0,3)),(1,(1,2,4)),(1,(2,2,2)),(-1,(2,3,0)),(1,(3,4,5)),(-1,(3,5,2)),(-1,(4,4,4)),(1,(4,5,3))]⟩],[(0,0,0),(0,1,3),(1,0,3),(1,2,4),(2,1,4),(2,3,0)]⟩),
(653,⟨[⟨0,0,4,5,[(1,(0,0,0)),(1,(0,1,3)),(3,(0,3,1)),(-3,(1,1,1)),(1,(1,2,4)),(2,(1,4,3)),(2,(2,1,4)),(-1,(2,2,2)),(-1,(2,3,0)),(-2,(3,3,3)),(1,(3,4,5)),(1,(3,5,2)),(-1,(4,0,5)),(-3,(4,4,4)),(-1,(4,5,3))]⟩],[(0,3,1),(1,1,1),(1,2,4),(2,1,4),(2,2,2),(3,3,3),(3,5,2),(4,5,3)]⟩),
(654,⟨[⟨0,0,4,-2,[(-1,(0,0,0)),(-1,(0,3,2)),(1,(2,3,0)),(-1,(2,5,4)),(-1,(3,4,5)),(1,(3,5,2)),(1,(4,0,5)),(1,(4,4,4))]⟩],[(0,0,0),(0,1,3),(0,3,2),(1,1,1),(1,4,3),(2,2,2),(2,3,0),(3,2,1),(3,4,5),(4,0,5)]⟩),
(655,⟨[⟨0,2,4,-2,[(-1,(1,0,3)),(1,(1,1,1)),(-1,(2,1,4)),(-1,(2,3,1)),(1,(3,3,3)),(-1,(3,4,5)),(1,(4,0,5)),(1,(4,4,4))]⟩],[(0,1,3),(0,3,5),(1,0,3),(1,1,1),(2,3,1),(4,0,5)]⟩),
(656,⟨[⟨1,0,4,-1,[(-1,(0,0,0)),(1,(0,1,3)),(-1,(2,1,5)),(1,(2,3,0)),(-1,(3,3,3)),(1,(3,4,5))]⟩],[(0,1,3),(0,4,1),(1,0,3),(1,1,1)]⟩),
(657,⟨[⟨1,0,4,-1,[(-1,(0,0,0)),(1,(0,1,3)),(-1,(2,1,5)),(1,(2,3,0)),(-1,(3,3,3)),(1,(3,4,5))]⟩],[(0,0,0),(0,1,3),(2,1,5),(2,3,0),(3,3,3),(3,4,5)]⟩),
(658,⟨[⟨0,2,3,-3,[(1,(1,2,5)),(-1,(1,3,2)),(-2,(2,0,5)),(-1,(2,2,2)),(1,(3,3,3)),(1,(3,4,5)),(1,(3,5,4)),(2,(4,0,2)),(-1,(4,4,4)),(-1,(4,5,3))]⟩],[(1,2,5),(1,3,2),(2,2,2),(3,3,3),(3,4,5),(3,5,4),(4,4,4),(4,5,3)]⟩),
(659,⟨[⟨0,0,1,-13,[(-1,(0,0,0)),(-6,(0,1,3)),(-6,(0,3,1)),(6,(1,1,1)),(4,(1,2,5)),(3,(1,4,3)),(-1,(2,0,5)),(-2,(2,2,2)),(3,(2,3,0)),(3,(3,3,3)),(-3,(3,4,5)),(2,(4,0,2)),(-2,(4,2,0))]⟩],[(0,0,0),(1,4,3),(2,0,5),(2,3,0),(3,3,3),(3,4,5)]⟩),
(660,⟨[⟨0,2,4,3,[(-1,(0,0,0)),(1,(0,4,2)),(2,(2,0,3)),(1,(2,3,0)),(-1,(3,3,3)),(1,(3,5,4)),(-1,(4,0,2)),(-1,(4,4,4)),(-1,(4,5,3))]⟩],[(0,1,3),(0,4,2),(1,1,1),(1,2,5),(2,2,2),(3,3,3),(3,4,5),(4,3,1)]⟩),
(661,⟨[⟨2,2,4,2,[(-1,(0,1,3)),(1,(0,3,2)),(1,(1,1,1)),(-1,(1,2,5)),(1,(2,2,2)),(-1,(2,3,1)),(1,(3,4,5)),(-1,(3,5,4)),(-1,(4,4,4)),(1,(4,5,3))]⟩],[(1,0,3),(1,1,1),(2,1,5),(2,3,1),(3,3,3),(3,4,5),(4,0,2),(4,4,4)]⟩),
(662,⟨[⟨0,0,2,-3,[(-2,(0,1,3)),(-1,(0,3,2)),(-1,(1,2,5)),(1,(1,4,3)),(2,(2,1,5)),(1,(2,2,2)),(1,(3,3,3)),(-1,(3,4,5))]⟩],[(0,3,2),(1,1,1),(1,2,5),(2,1,5),(2,2,2),(2,3,1)]⟩),
(663,⟨[⟨0,0,3,2,[(1,(0,1,3)),(1,(0,4,2)),(-1,(1,1,1)),(1,(1,2,5)),(-1,(2,2,2)),(1,(2,3,1)),(-1,(3,3,3)),(-1,(3,4,5))]⟩],[(0,0,0),(0,1,3),(0,4,2),(3,5,4),(4,0,2),(4,1,0),(4,4,4),(4,5,3)]⟩),
(664,⟨[⟨0,0,2,2,[(1,(0,1,2)),(1,(0,3,1)),(-1,(1,1,1)),(1,(1,2,4)),(-1,(2,2,2)),(-1,(2,3,4))]⟩],[(0,0,0),(0,1,2),(0,3,1),(1,1,1),(1,2,4),(2,0,5),(2,2,2),(2,4,0),(4,3,5),(4,4,4)]⟩),
(665,⟨[⟨0,2,4,-2,[(-1,(1,0,2)),(1,(1,2,0)),(-1,(2,2,2)),(-1,(2,4,0)),(1,(3,4,2)),(-1,(3,5,1)),(1,(4,0,1)),(1,(4,5,2))]⟩],[(0,1,3),(0,3,5),(1,0,2),(1,1,1),(2,2,2),(3,2,5),(3,3,3),(4,0,1)]⟩),
(666,⟨[⟨0,1,2,-3,[(-1,(1,0,2)),(-1,(1,1,1)),(-1,(1,2,3)),(1,(2,0,1)),(2,(2,2,2)),(-1,(3,2,5)),(1,(3,3,3)),(1,(4,1,5)),(-1,(4,3,2))]⟩],[(1,0,2),(1,1,1),(1,2,3),(2,0,1),(3,2,5),(3,3,3),(4,1,5),(4,3,2)]⟩),
(667,⟨[⟨0,0,3,2,[(1,(0,0,0)),(1,(0,2,3)),(-1,(1,2,4)),(1,(1,4,5)),(-1,(2,0,5)),(1,(2,3,4)),(-1,(3,3,3)),(-1,(3,4,0))]⟩],[(0,1,2),(1,1,1),(1,2,4),(2,0,5),(2,3,4),(3,2,5),(3,3,3),(3,5,1),(4,0,2),(4,5,3)]⟩),
(668,⟨[⟨0,0,4,2,[(1,(0,1,3)),(1,(0,3,1)),(-1,(1,1,1)),(1,(1,4,5)),(1,(3,0,4)),(-1,(3,3,3)),(-1,(4,0,5)),(-1,(4,4,4))]⟩],[(0,0,0),(0,1,3),(0,3,1),(1,1,1),(1,2,0),(3,2,5),(3,3,3),(4,0,5)]⟩),
(669,⟨[⟨0,0,2,2,[(1,(0,1,3)),(1,(0,3,2)),(-1,(2,1,5)),(-1,(2,2,2)),(1,(3,2,5)),(-1,(3,3,3))]⟩],[(0,3,2),(1,1,1),(1,5,4),(2,1,5),(2,2,2),(2,3,4),(3,2,5),(3,5,1)]⟩),
(670,⟨[⟨0,2,4,2,[(1,(0,0,0)),(-1,(0,1,2)),(1,(2,1,5)),(1,(2,2,2)),(-1,(4,0,5)),(-1,(4,2,0))]⟩],[(0,1,2),(0,4,3),(2,1,5),(2,2,2),(2,3,4),(3,2,5),(3,3,3),(4,4,4)]⟩),
(671,⟨[⟨0,1,2,-3,[(-2,(1,2,3)),(-1,(1,3,0)),(1,(2,1,0)),(2,(2,2,2)),(1,(3,3,3)),(-1,(3,5,2)),(-1,(4,1,2)),(1,(4,5,3))]⟩],[(1,3,0),(2,1,0),(3,3,3),(3,5,2),(4,1,2),(4,5,3)]⟩),
(672,⟨[⟨0,1,2,2,[(-1,(0,2,1)),(1,(0,5,4)),(1,(1,1,1)),(1,(1,3,2)),(-1,(2,2,2)),(-1,(2,3,4)),(1,(3,2,5)),(-1,(3,5,0)),(-1,(4,1,5)),(1,(4,2,0))]⟩],[(0,0,0),(0,5,4),(1,3,2),(2,0,5),(2,2,2),(2,3,4),(3,2,5),(3,5,0)]⟩),
(673,⟨[⟨0,1,2,5,[(1,(0,0,0)),(-1,(0,1,5)),(1,(1,0,2)),(2,(1,1,1)),(1,(1,2,3)),(1,(1,3,4)),(-2,(2,0,1)),(-1,(2,1,4)),(-1,(2,2,2)),(-1,(2,4,0)),(-1,(3,3,3)),(1,(3,4,5))]⟩],[(0,0,0),(0,4,2),(1,0,2),(2,4,0)]⟩),
(674,⟨[⟨0,1,2,5,[(2,(1,1,1)),(3,(1,2,3)),(-2,(2,2,2)),(-1,(2,3,1)),(-2,(2,5,3)),(-1,(3,2,1)),(1,(3,3,3)),(-2,(4,1,3)),(2,(4,5,2))]⟩],[(1,2,3),(2,3,1),(3,2,1),(3,3,3)]⟩),
(675,⟨[⟨0,0,1,-3,[(-1,(0,0,0)),(-2,(0,1,3)),(1,(1,1,1)),(2,(1,2,3)),(-1,(1,3,5)),(1,(1,4,2)),(2,(2,0,5)),(-2,(2,2,2)),(1,(3,1,2)),(-1,(3,4,5)),(-1,(4,0,1)),(1,(4,3,0))]⟩],[(0,0,0),(1,1,1),(1,3,5),(1,4,2),(3,1,2),(3,4,5),(4,0,1),(4,3,0)]⟩)
]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
def leafMinorJobs : List (Nat × RepeatFast.Chart.Packet) := List.flatten [
  leafMinorJobs0,leafMinorJobs1,leafMinorJobs2,leafMinorJobs3,leafMinorJobs4,leafMinorJobs5,leafMinorJobs6,leafMinorJobs7,leafMinorJobs8,leafMinorJobs9,leafMinorJobs10,leafMinorJobs11,leafMinorJobs12,leafMinorJobs13,leafMinorJobs14,leafMinorJobs15,leafMinorJobs16
]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
def leafTestCases0 : List (RepeatFast.Board × List RepeatFast.Item) := [
([(1085585,[(1,543759),(16,147834),(128,3042),(4096,474380),(32768,910912),(1048576,2040356)]),(336017,[(1,543759),(16,147834),(128,3042),(8192,1621092),(65536,1298952),(262144,2004740)]),(1083658,[(2,131287),(8,218233),(256,283540),(2048,539809),(32768,910912),(1048576,2040356)]),(591138,[(2,131287),(32,1059068),(256,283540),(1024,327177),(65536,1298952),(524288,2009153)]),(150084,[(4,1323303),(64,565498),(512,1410944),(2048,539809),(16384,115993),(131072,2035738)])],[(1,543759),(2,131287),(16,147834),(128,3042),(256,283540),(2048,539809),(32768,910912),(65536,1298952),(1048576,2040356)]),
([(542865,[(1,66127),(16,263482),(128,75756),(2048,171300),(16384,454722),(524288,1028608)]),(168081,[(1,66127),(16,263482),(128,75756),(4096,818176),(32768,584224),(131072,1001798)]),(541985,[(1,66127),(32,108728),(256,396244),(1024,7326),(16384,454722),(524288,1028608)]),(272906,[(2,148567),(8,1277),(512,623553),(2048,171300),(8192,651424),(262144,1003792)]),(102484,[(4,134543),(16,263482),(64,148427),(4096,818176),(32768,584224),(65536,991905)])],[(1,66127),(16,263482),(128,75756),(2048,171300),(4096,818176),(16384,454722),(32768,584224),(524288,1028608)]),
([(561297,[(1,19535),(16,16702),(128,266210),(4096,212744),(32768,516672),(524288,991268)]),(204945,[(1,19535),(16,16702),(128,266210),(8192,835104),(65536,643596),(131072,954688)]),(559370,[(2,279703),(8,71289),(256,136148),(2048,31905),(32768,516672),(524288,991268)]),(282724,[(4,590103),(32,534712),(64,165833),(4096,212744),(16384,116755),(262144,960130)]),(149028,[(4,590103),(32,534712),(512,373704),(1024,277707),(16384,116755),(131072,954688)])],[(1,19535),(4,590103),(16,16702),(32,534712),(128,266210),(4096,212744),(16384,116755),(32768,516672),(131072,954688),(524288,991268)]),
([(1118473,[(1,33895),(8,526584),(256,19410),(4096,441990),(65536,1041428),(1048576,1991200)]),(401673,[(1,33895),(8,526584),(256,19410),(8192,1670660),(131072,1298596),(262144,1938962)]),(657937,[(1,33895),(16,345400),(512,1373122),(2048,15754),(131072,1298596),(524288,1908812)]),(541858,[(2,301831),(32,1212473),(128,138188),(1024,343121),(16384,1303312),(524288,1908812)]),(1083476,[(4,733319),(16,345400),(64,526281),(2048,15754),(32768,512547),(1048576,1991200)])],[(1,33895),(8,526584),(16,345400),(256,19410),(2048,15754),(131072,1298596),(524288,1908812),(1048576,1991200)]),
([(541833,[(1,200775),(8,830),(128,197584),(1024,311120),(16384,321572),(524288,1030178)]),(297097,[(1,200775),(8,830),(128,197584),(2048,556550),(32768,586864),(262144,1008928)]),(541457,[(1,200775),(16,165112),(256,271820),(512,73354),(16384,321572),(524288,1030178)]),(86290,[(2,535055),(16,165112),(256,271820),(4096,695841),(16384,321572),(65536,983745)]),(139876,[(4,18703),(32,839736),(64,99793),(512,73354),(8192,847106),(131072,987281)])],[(1,200775),(8,830),(16,165112),(128,197584),(256,271820),(512,73354),(16384,321572),(524288,1030178)]),
([(561297,[(1,2639),(16,17722),(128,282600),(4096,212262),(32768,516160),(524288,991748)]),(204945,[(1,2639),(16,17722),(128,282600),(8192,834564),(65536,643618),(131072,954692)]),(558369,[(1,2639),(32,88250),(256,152532),(1024,277658),(32768,516160),(524288,991748)]),(156170,[(2,70711),(8,263417),(512,592833),(8192,834564),(16384,117168),(131072,954692)]),(329812,[(4,667911),(16,17722),(64,164809),(2048,32417),(65536,643618),(262144,959624)])],[(1,2639),(16,17722),(128,282600),(8192,834564),(32768,516160),(65536,643618),(131072,954692),(524288,991748)]),
([(1122593,[(1,38943),(32,295674),(256,270146),(8192,687636),(65536,771200),(1048576,1982668)]),(672033,[(1,38943),(32,295674),(256,270146),(16384,1145924),(131072,1287320),(524288,1909380)]),(1118738,[(2,35119),(16,142577),(512,796460),(4096,325953),(65536,771200),(1048576,1982668)]),(298116,[(4,1598031),(128,1769720),(1024,222992),(2048,30995),(32768,233507),(262144,1839976)]),(560200,[(8,1442479),(64,1331700),(1024,222992),(2048,30995),(32768,233507),(524288,1909380)])],[(1,38943),(32,295674),(256,270146),(1024,222992),(2048,30995),(32768,233507),(65536,771200),(524288,1909380),(1048576,1982668)]),
([(1085585,[(1,133199),(16,132474),(128,544672),(4096,343396),(32768,909830),(1048576,2056712)]),(336017,[(1,133199),(16,132474),(128,544672),(8192,1637388),(65536,1167908),(262144,2003778)]),(1082657,[(1,133199),(32,88316),(256,398288),(1024,539794),(32768,909830),(1048576,2056712)]),(592138,[(2,296471),(8,1204345),(256,398288),(2048,31969),(65536,1167908),(524288,2008196)]),(149060,[(4,634919),(64,268665),(512,1409922),(1024,539794),(16384,1173672),(131072,1966361)])],[(1,133199),(16,132474),(128,544672),(256,398288),(1024,539794),(32768,909830),(65536,1167908),(1048576,2056712)]),
([(558225,[(1,12367),(16,24638),(128,279520),(1024,204642),(32768,518668),(524288,989440)]),(198801,[(1,12367),(16,24638),(128,279520),(2048,827140),(65536,652354),(131072,952104)]),(328465,[(1,12367),(16,24638),(256,658912),(512,188040),(65536,652354),(262144,952484)]),(282890,[(2,74839),(8,164473),(256,658912),(4096,605697),(16384,123540),(262144,952484)]),(533092,[(4,313367),(32,394680),(64,67019),(512,188040),(8192,126995),(524288,989440)])],[(1,12367),(16,24638),(128,279520),(256,658912),(512,188040),(65536,652354),(262144,952484),(524288,989440)]),
([(561297,[(1,1583),(16,17530),(128,281572),(4096,212292),(32768,518146),(524288,992008)]),(204945,[(1,1583),(16,17530),(128,281572),(8192,834824),(65536,643648),(131072,956678)]),(330001,[(1,1583),(16,17530),(256,668620),(2048,195746),(65536,643648),(262144,958596)]),(283146,[(2,165975),(8,533817),(512,590817),(4096,212292),(16384,117936),(262144,958596)]),(558180,[(4,397703),(32,19129),(64,70610),(1024,31769),(32768,518146),(524288,992008)])],[(1,1583),(16,17530),(128,281572),(4096,212292),(32768,518146),(65536,643648),(262144,958596),(524288,992008)]),
([(542793,[(1,74263),(8,66362),(64,263636),(2048,171684),(16384,455714),(524288,1028480)]),(168009,[(1,74263),(8,66362),(64,263636),(4096,818848),(32768,583968),(131072,1002630)]),(296073,[(1,74263),(8,66362),(128,670148),(1024,155218),(32768,583968),(262144,1003620)]),(295570,[(2,214031),(16,66681),(128,670148),(512,16137),(32768,583968),(262144,1003620)]),(75044,[(4,395463),(32,317496),(256,558024),(1024,155218),(8192,586369),(65536,983067)])],[(1,74263),(8,66362),(64,263636),(128,670148),(1024,155218),(32768,583968),(262144,1003620)])
]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
def leafTestCases : List (RepeatFast.Board × List RepeatFast.Item) := List.flatten [
  leafTestCases0
]

def leafJobOf (e : Nat × Packet) : Job := (unpackCells (badAt e.1), e.2)
def leafJobs : List Job := leafMinorJobs.map leafJobOf

private theorem leafBad_len : leafBad.length = 676 := by
  rw [leafBad, List.length_map, List.length_range]

private theorem leafBad_eq_range_map : leafBad = (List.range leafBad.length).map badAt := by
  rw [leafBad_len]
  rfl

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem badAt_mem_of_lt (i : Nat) (hi : i < 676) : badAt i ∈ leafBad := by
  have hi' : i < leafBad.length := by rw [leafBad_len]; exact hi
  rw [leafBad_eq_range_map]
  exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi', rfl⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem leafGood_len : leafGood.length = 11 := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem leafMJ_len_0 : leafMinorJobs0.length = 40 := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem leafMJ_len_1 : leafMinorJobs1.length = 40 := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem leafMJ_len_2 : leafMinorJobs2.length = 40 := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem leafMJ_len_3 : leafMinorJobs3.length = 40 := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem leafMJ_len_4 : leafMinorJobs4.length = 40 := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem leafMJ_len_5 : leafMinorJobs5.length = 40 := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem leafMJ_len_6 : leafMinorJobs6.length = 40 := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem leafMJ_len_7 : leafMinorJobs7.length = 40 := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem leafMJ_len_8 : leafMinorJobs8.length = 40 := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem leafMJ_len_9 : leafMinorJobs9.length = 40 := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem leafMJ_len_10 : leafMinorJobs10.length = 40 := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem leafMJ_len_11 : leafMinorJobs11.length = 40 := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem leafMJ_len_12 : leafMinorJobs12.length = 40 := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem leafMJ_len_13 : leafMinorJobs13.length = 40 := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem leafMJ_len_14 : leafMinorJobs14.length = 40 := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem leafMJ_len_15 : leafMinorJobs15.length = 40 := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem leafMJ_len_16 : leafMinorJobs16.length = 36 := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem leafTC_len_0 : leafTestCases0.length = 11 := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem leafMinorJobs_len : leafMinorJobs.length = 676 := by
  simp only [leafMinorJobs, List.length_flatten, List.map_cons, List.map_nil, leafMJ_len_0, leafMJ_len_1, leafMJ_len_2, leafMJ_len_3, leafMJ_len_4, leafMJ_len_5, leafMJ_len_6, leafMJ_len_7, leafMJ_len_8, leafMJ_len_9, leafMJ_len_10, leafMJ_len_11, leafMJ_len_12, leafMJ_len_13, leafMJ_len_14, leafMJ_len_15, leafMJ_len_16]; rfl
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem leafTestCases_len : leafTestCases.length = 11 := by
  simp only [leafTestCases, List.length_flatten, List.map_cons, List.map_nil, leafTC_len_0]; rfl

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem leafMJ_fst_0 : leafMinorJobs0.map Prod.fst = (List.range 40).map (· + 0) := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem leafMJ_fst_1 : leafMinorJobs1.map Prod.fst = (List.range 40).map (· + 40) := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem leafMJ_fst_2 : leafMinorJobs2.map Prod.fst = (List.range 40).map (· + 80) := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem leafMJ_fst_3 : leafMinorJobs3.map Prod.fst = (List.range 40).map (· + 120) := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem leafMJ_fst_4 : leafMinorJobs4.map Prod.fst = (List.range 40).map (· + 160) := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem leafMJ_fst_5 : leafMinorJobs5.map Prod.fst = (List.range 40).map (· + 200) := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem leafMJ_fst_6 : leafMinorJobs6.map Prod.fst = (List.range 40).map (· + 240) := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem leafMJ_fst_7 : leafMinorJobs7.map Prod.fst = (List.range 40).map (· + 280) := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem leafMJ_fst_8 : leafMinorJobs8.map Prod.fst = (List.range 40).map (· + 320) := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem leafMJ_fst_9 : leafMinorJobs9.map Prod.fst = (List.range 40).map (· + 360) := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem leafMJ_fst_10 : leafMinorJobs10.map Prod.fst = (List.range 40).map (· + 400) := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem leafMJ_fst_11 : leafMinorJobs11.map Prod.fst = (List.range 40).map (· + 440) := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem leafMJ_fst_12 : leafMinorJobs12.map Prod.fst = (List.range 40).map (· + 480) := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem leafMJ_fst_13 : leafMinorJobs13.map Prod.fst = (List.range 40).map (· + 520) := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem leafMJ_fst_14 : leafMinorJobs14.map Prod.fst = (List.range 40).map (· + 560) := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem leafMJ_fst_15 : leafMinorJobs15.map Prod.fst = (List.range 40).map (· + 600) := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem leafMJ_fst_16 : leafMinorJobs16.map Prod.fst = (List.range 36).map (· + 640) := by decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem leafMinorJobs_fst : leafMinorJobs.map Prod.fst = List.range leafBad.length := by
  have hlen : leafBad.length = 676 := leafBad_len
  rw [hlen, leafMinorJobs]
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.map_append]
  rw [leafMJ_fst_0]
  rw [leafMJ_fst_1]
  rw [leafMJ_fst_2]
  rw [leafMJ_fst_3]
  rw [leafMJ_fst_4]
  rw [leafMJ_fst_5]
  rw [leafMJ_fst_6]
  rw [leafMJ_fst_7]
  rw [leafMJ_fst_8]
  rw [leafMJ_fst_9]
  rw [leafMJ_fst_10]
  rw [leafMJ_fst_11]
  rw [leafMJ_fst_12]
  rw [leafMJ_fst_13]
  rw [leafMJ_fst_14]
  rw [leafMJ_fst_15]
  rw [leafMJ_fst_16]
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem leafJobs_fst_eq_leafBad :
    leafJobs.map Prod.fst = leafBad.map unpackCells := by
  calc leafJobs.map Prod.fst
      = (leafMinorJobs.map Prod.fst).map (fun i => unpackCells (badAt i)) := by
          simp [leafJobs, leafJobOf, List.map_map, Function.comp_def]
    _ = (List.range leafBad.length).map (fun i => unpackCells (badAt i)) := by
          rw [leafMinorJobs_fst]
    _ = ((List.range leafBad.length).map badAt).map unpackCells := by
          simp [List.map_map, Function.comp_def]
    _ = leafBad.map unpackCells := by
          rw [← leafBad_eq_range_map]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem leafMJ_ok_0 : (leafMinorJobs0.map leafJobOf).all RepeatFast.Chart.passed = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem leafMJ_ok_1 : (leafMinorJobs1.map leafJobOf).all RepeatFast.Chart.passed = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem leafMJ_ok_2 : (leafMinorJobs2.map leafJobOf).all RepeatFast.Chart.passed = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem leafMJ_ok_3 : (leafMinorJobs3.map leafJobOf).all RepeatFast.Chart.passed = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem leafMJ_ok_4 : (leafMinorJobs4.map leafJobOf).all RepeatFast.Chart.passed = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem leafMJ_ok_5 : (leafMinorJobs5.map leafJobOf).all RepeatFast.Chart.passed = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem leafMJ_ok_6 : (leafMinorJobs6.map leafJobOf).all RepeatFast.Chart.passed = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem leafMJ_ok_7 : (leafMinorJobs7.map leafJobOf).all RepeatFast.Chart.passed = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem leafMJ_ok_8 : (leafMinorJobs8.map leafJobOf).all RepeatFast.Chart.passed = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem leafMJ_ok_9 : (leafMinorJobs9.map leafJobOf).all RepeatFast.Chart.passed = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem leafMJ_ok_10 : (leafMinorJobs10.map leafJobOf).all RepeatFast.Chart.passed = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem leafMJ_ok_11 : (leafMinorJobs11.map leafJobOf).all RepeatFast.Chart.passed = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem leafMJ_ok_12 : (leafMinorJobs12.map leafJobOf).all RepeatFast.Chart.passed = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem leafMJ_ok_13 : (leafMinorJobs13.map leafJobOf).all RepeatFast.Chart.passed = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem leafMJ_ok_14 : (leafMinorJobs14.map leafJobOf).all RepeatFast.Chart.passed = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem leafMJ_ok_15 : (leafMinorJobs15.map leafJobOf).all RepeatFast.Chart.passed = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem leafMJ_ok_16 : (leafMinorJobs16.map leafJobOf).all RepeatFast.Chart.passed = true := by decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem leafJobsOk_all : leafJobs.all RepeatFast.Chart.passed = true := by
  rw [leafJobs, leafMinorJobs]
  simp only [List.map_flatten, List.all_flatten, List.map_cons, List.map_nil, List.all_cons, List.all_nil, Bool.and_true]
  simp only [leafMJ_ok_0, Bool.true_and]
  simp only [leafMJ_ok_1, Bool.true_and]
  simp only [leafMJ_ok_2, Bool.true_and]
  simp only [leafMJ_ok_3, Bool.true_and]
  simp only [leafMJ_ok_4, Bool.true_and]
  simp only [leafMJ_ok_5, Bool.true_and]
  simp only [leafMJ_ok_6, Bool.true_and]
  simp only [leafMJ_ok_7, Bool.true_and]
  simp only [leafMJ_ok_8, Bool.true_and]
  simp only [leafMJ_ok_9, Bool.true_and]
  simp only [leafMJ_ok_10, Bool.true_and]
  simp only [leafMJ_ok_11, Bool.true_and]
  simp only [leafMJ_ok_12, Bool.true_and]
  simp only [leafMJ_ok_13, Bool.true_and]
  simp only [leafMJ_ok_14, Bool.true_and]
  simp only [leafMJ_ok_15, Bool.true_and]
  simp only [leafMJ_ok_16]

def leafBundle : Bundle := ⟨leafJobs, leafJobsOk_all⟩

theorem leafBad_eq_blocked : leafBad.map unpackCells = blocked [leafBundle] := by
  simp only [blocked, List.flatMap_cons, List.flatMap_nil, List.append_nil, leafBundle]
  exact leafJobs_fst_eq_leafBad.symm

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
private theorem leafTC_rank_0_0 : ((leafTestCases0.drop 0).take 4).all (fun z => !(RepeatFast.compatible z.1 z.2)) = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
private theorem leafTC_rank_0_4 : ((leafTestCases0.drop 4).take 4).all (fun z => !(RepeatFast.compatible z.1 z.2)) = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
private theorem leafTC_rank_0_8 : ((leafTestCases0.drop 8).take 4).all (fun z => !(RepeatFast.compatible z.1 z.2)) = true := by decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem leafTC_rank_0 : leafTestCases0.all (fun z => !(RepeatFast.compatible z.1 z.2)) = true := by
  have hdd : ∀ {α : Type} (l : List α) a b, (l.drop a).drop b = l.drop (a + b) := fun l a b => by rw [List.drop_drop, Nat.add_comm]
  have step (k : Nat) (h1 : ((leafTestCases0.drop k).take 4).all (fun z => !(RepeatFast.compatible z.1 z.2)) = true)
      (h2 : (leafTestCases0.drop (k + 4)).all (fun z => !(RepeatFast.compatible z.1 z.2)) = true) :
      (leafTestCases0.drop k).all (fun z => !(RepeatFast.compatible z.1 z.2)) = true := by
    rw [← List.take_append_drop 4 (leafTestCases0.drop k), List.all_append, hdd, h1, h2]; rfl
  have ht : (leafTestCases0.drop 12).all (fun z => !(RepeatFast.compatible z.1 z.2)) = true := by
    rw [List.drop_eq_nil_of_le (by rw [leafTC_len_0]; omega)]; rfl
  have ht := step 8 leafTC_rank_0_8 ht
  have ht := step 4 leafTC_rank_0_4 ht
  have ht := step 0 leafTC_rank_0_0 ht
  simpa using ht

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem leafTestsRank_all : leafTestCases.all (fun z => !(RepeatFast.compatible z.1 z.2)) = true := by
  rw [leafTestCases]
  simp only [List.all_flatten, List.all_cons, List.all_nil, Bool.and_true]
  simp only [leafTC_rank_0]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem leafTC_bound_0 : ((leafGood.drop 0).take 11).map RepeatFast.Chart.showEntry = leafTestCases0 := by decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem leafTestsBound_all : leafGood.map RepeatFast.Chart.showEntry = leafTestCases := by
  have hdd : ∀ {α : Type} (l : List α) a b, (l.drop a).drop b = l.drop (a + b) := fun l a b => by rw [List.drop_drop, Nat.add_comm]
  have hcat : ∀ (k n : Nat) (blk rest : List (RepeatFast.Board × List RepeatFast.Item)),
      ((leafGood.drop k).take n).map RepeatFast.Chart.showEntry = blk →
      (leafGood.drop (k + n)).map RepeatFast.Chart.showEntry = rest →
      (leafGood.drop k).map RepeatFast.Chart.showEntry = blk ++ rest := fun k n blk rest h1 h2 => by
    rw [← List.take_append_drop n (leafGood.drop k), List.map_append, hdd, h1, h2]
  have ht : (leafGood.drop 11).map RepeatFast.Chart.showEntry = [] := by
    rw [List.drop_eq_nil_of_le (by rw [leafGood_len])]; rfl
  have ht := hcat 0 11 leafTestCases0 _ leafTC_bound_0 ht
  have htc : leafTestCases = leafTestCases0 := by
    simp [leafTestCases, List.flatten_cons, List.flatten_nil]
  simpa [htc, List.append_assoc] using ht

def leafVerified : Verified := ⟨leafTestCases, leafTestsRank_all⟩

theorem leaf_tests_rejected : ∀ x ∈ leafTestCases, Rejected x := reject leafVerified.property

def z2bit : Bits (ZMod 2) where
  val x := decide (x = 1)
  injective := by
    have h : ∀ i j : ZMod 2, decide (i = 1) = decide (j = 1) → i = j := by decide
    exact fun _ _ e => h _ _ e
  add := by decide
  zero := by decide

theorem leaf_diag_valid : validCode diagCode = true := by decide +kernel
theorem leaf_all_seeds_valid : (List.range 6).all (fun k => validCode (seedAt k)) = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem goodAt_mem_of_lt (i : Nat) (hi : i < 11) : goodAt i ∈ leafGood := by
  have h : (List.range 11).all (fun k => leafGood.contains (goodAt k)) = true := by decide +kernel
  exact List.contains_iff_mem.mp (List.all_eq_true.mp h i (List.mem_range.mpr hi))

-- === Fast packed certificate checkers (122-bit single-Nat, O(1) match trees) ===
def checkRosSurvSub (surv : List Nat) (repCs : List Nat) :
    List Nat → List (Nat × Nat) → Bool
  | [], [] => true
  | r :: rs, (ri, _) :: ds =>
      match certKi (repCs.getD ri 0) with
      | 1 =>
          match surv with
          | s :: ss => r == s && checkRosSurvSub ss repCs rs ds
          | [] => false
      | _ => checkRosSurvSub surv repCs rs ds
  | _, _ => false

def checkL3Ov (sk : Nat) : Bool :=
  let v := ovCode diagCode (seedAt sk)
  (repCertsOf sk).all fun e =>
    match certKi e with
    | 1 => decide (s3SeedAt (certIdx e) < 6) && ovCode diagCode (seedAt (s3SeedAt (certIdx e))) == v
    | _ => true

def checkRepGen (sk : Nat) (e : Nat) : Bool :=
  let rc := certA e; let kind := certKi e; let idx := certIdx e; let w := certW e
  validCode rc && validSym w &&
  match kind with
  | 0 => idx < 676 && containsBadCode [diagCode, seedAt sk, rc] (badAt idx) w
  | 1 => idx < 39 &&
      isoTripleOk diagCode (seedAt sk) rc diagCode (seedAt (s3SeedAt idx)) (s3ICodeAt idx) (certPm e) w
  | _ => false

def checkRosterZipGen (aut : List Nat) (repCs : List Nat) :
    List Nat → List (Nat × Nat) → Bool
  | [], [] => true
  | r :: rs, (ri, ai) :: ds =>
      let w := aut.getD ai 0
      let rep := certA (repCs.getD ri 0)
      ri < repCs.length && ai < aut.length &&
      actCode w r == rep &&
      checkRosterZipGen aut repCs rs ds
  | _, _ => false

def checkL4EntryGen (sk i j kind idx pm w : Nat) : Bool :=
  let a := seedAt sk
  validSym w &&
  match kind with
  | 0 => idx < 676 && containsBadCode [diagCode, a, i, j] (badAt idx) w
  | 1 => idx < 276 &&
      isoQuadOk diagCode a i j
        diagCode (seedAt (s4SeedAt idx)) (s4ICodeAt idx) (s4JCodeAt idx) pm w
  | _ => false

def checkL4WalkGen (sk v i : Nat) : List Nat → List Nat → List Nat → Bool
  | [], [], [] => true
  | j :: js, [], [] => (j == i || !pairOkCode v i j) && checkL4WalkGen sk v i js [] []
  | j :: js, e :: cs, es =>
      if j == certA e then
        checkL4EntryGen sk i j (certKi e) (certIdx e) (certPm e) (certW e) &&
        (if certKi e == 1 then
           match es with
           | ex :: rest => ex == j && checkL4WalkGen sk v i js cs rest
           | [] => false
         else checkL4WalkGen sk v i js cs es)
      else
        (j == i || !pairOkCode v i j) && checkL4WalkGen sk v i js (e :: cs) es
  | _, _, _ => false

def ov4Code (a i j : Nat) : Nat :=
  ovCode diagCode i + ovCode a i + ovCode diagCode j + ovCode a j + ovCode i j
def ov4Ok (u v : Nat) : Bool := decide ((u = 1) ∧ (v ≤ 3) ∧ (v ≤ 1))

def checkL4WalkGenOv4 (ov4Ok : Nat → Bool) (sk v i : Nat) : List Nat → List Nat → List Nat → Bool
  | [], [], [] => true
  | j :: js, [], [] => (j == i || !pairOkCode v i j || !ov4Ok (ov4Code (seedAt sk) i j)) && checkL4WalkGenOv4 ov4Ok sk v i js [] []
  | j :: js, e :: cs, es =>
      if j == certA e then
        (if ov4Ok (ov4Code (seedAt sk) i j) then checkL4EntryGen sk i j (certKi e) (certIdx e) (certPm e) (certW e) else true) &&
        (if certKi e == 1 then
           match es with
           | ex :: rest => ex == j && checkL4WalkGenOv4 ov4Ok sk v i js cs rest
           | [] => false
         else checkL4WalkGenOv4 ov4Ok sk v i js cs es)
      else
        (j == i || !pairOkCode v i j || !ov4Ok (ov4Code (seedAt sk) i j)) && checkL4WalkGenOv4 ov4Ok sk v i js (e :: cs) es
  | _, _, _ => false

def checkL4Core (ov4Ok : Nat → Bool) (s3i : Nat) : Bool :=
  (qAt s3i).all fun e =>
    match certKi e with
    | 1 => if ov4Ok (ov4Code (seedAt (s3SeedAt s3i)) (s3ICodeAt s3i) (certA e)) then decide (certIdx e < 4) else true
    | _ => true

def checkL4Ov (s3i : Nat) : Bool :=
  let v := ovCode diagCode (seedAt (s3SeedAt s3i))
  (qAt s3i).all fun e =>
    match certKi e with
    | 1 => decide (s4SeedAt (certIdx e) < 6) && ovCode diagCode (seedAt (s4SeedAt (certIdx e))) == v
    | _ => true

def checkL5EntryGen (a i j x kind idx pm w : Nat) : Bool :=
  match kind with
  | 0 => idx < 676 && containsBadCode [diagCode, a, i, j, x] (badAt idx) w
  | 1 => notSlimWitness diagCode a i j x
  | 2 => idx < 11 && relabelsGoodCode diagCode a i j x (goodAt idx) pm w
  | _ => false

def checkL5WalkGen (a i j : Nat) : List Nat → List Nat → Bool
  | [], [] => true
  | x :: xs, e :: cs =>
      x == certA e && checkL5EntryGen a i j x (certKi e) (certIdx e) (certPm e) (certW e) && checkL5WalkGen a i j xs cs
  | _, _ => false

def checkL5RowGen (s4i ti pmi wi tj pmj wj : Nat) (cs : List Nat) : Bool :=
  let a := seedAt (s4SeedAt s4i)
  let i := s4ICodeAt s4i
  let j := s4JCodeAt s4i
  isoTripleOk diagCode a i diagCode (seedAt (s3SeedAt ti)) (s3ICodeAt ti) pmi wi &&
  isoTripleOk diagCode a j diagCode (seedAt (s3SeedAt tj)) (s3ICodeAt tj) pmj wj &&
  let ci := RepeatLattice.sortUnique ((ext4At ti).map (actCode (invSym wi)))
  let cj := RepeatLattice.sortUnique ((ext4At tj).map (actCode (invSym wj)))
  checkL5WalkGen a i j (RepeatLattice.interSorted ci cj) cs

def checkRosterZipFast (repLen autLen : Nat) (autAt repA : Nat → Nat) :
    List Nat → List (Nat × Nat) → Bool
  | [], [] => true
  | r :: rs, (ri, ai) :: ds =>
      ri < repLen && ai < autLen &&
      actCode (autAt ai) r == repA ri &&
      checkRosterZipFast repLen autLen autAt repA rs ds
  | _, _ => false

theorem checkRosterZipFast_append (repLen autLen : Nat) (autAt repA : Nat → Nat)
    (rs1 rs2 : List Nat) (ds1 ds2 : List (Nat × Nat))
    (h1 : checkRosterZipFast repLen autLen autAt repA rs1 ds1 = true)
    (h2 : checkRosterZipFast repLen autLen autAt repA rs2 ds2 = true) :
    checkRosterZipFast repLen autLen autAt repA (rs1 ++ rs2) (ds1 ++ ds2) = true := by
  induction rs1 generalizing ds1 with
  | nil =>
    cases ds1 with
    | nil => simpa [checkRosterZipFast] using h2
    | cons _ _ => simp [checkRosterZipFast] at h1
  | cons r rs ih =>
    cases ds1 with
    | nil => simp [checkRosterZipFast] at h1
    | cons d ds' =>
      rcases d with ⟨ri, ai⟩
      simp only [checkRosterZipFast, List.cons_append, Bool.and_eq_true] at h1 ⊢
      exact ⟨h1.1, ih ds' h1.2⟩

theorem checkRosterZipGen_of_fast {aut repCs : List Nat} {autAt repA : Nat → Nat}
    (haut : ∀ i, i < aut.length → autAt i = aut.getD i 0)
    (hrep : ∀ i, i < repCs.length → repA i = certA (repCs.getD i 0))
    {rs : List Nat} {ds : List (Nat × Nat)}
    (h : checkRosterZipFast repCs.length aut.length autAt repA rs ds = true) :
    checkRosterZipGen aut repCs rs ds = true := by
  induction rs generalizing ds with
  | nil => cases ds <;> simp [checkRosterZipFast, checkRosterZipGen] at h ⊢
  | cons r rs ih =>
    cases ds with
    | nil => simp [checkRosterZipFast] at h
    | cons d ds' =>
      rcases d with ⟨ri, ai⟩
      simp only [checkRosterZipFast, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      simp only [checkRosterZipGen, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
      exact ⟨⟨⟨h.1.1.1, h.1.1.2⟩, by rw [← haut ai h.1.1.2, ← hrep ri h.1.1.1]; exact h.1.2⟩, ih h.2⟩

def checkRosSurvSubExactFast (repLen : Nat) (repKi : Nat → Nat) :
    List Nat → List Nat → List (Nat × Nat) → Bool
  | surv, [], [] => surv.isEmpty
  | surv, r :: rs, (ri, _) :: ds =>
      ri < repLen &&
      match repKi ri with
      | 1 =>
          match surv with
          | s :: ss => r == s && checkRosSurvSubExactFast repLen repKi ss rs ds
          | [] => false
      | _ => checkRosSurvSubExactFast repLen repKi surv rs ds
  | _, _, _ => false

theorem checkRosSurvSubExactFast_append (repLen : Nat) (repKi : Nat → Nat)
    (s1 s2 rs1 rs2 : List Nat) (ds1 ds2 : List (Nat × Nat))
    (h1 : checkRosSurvSubExactFast repLen repKi s1 rs1 ds1 = true)
    (h2 : checkRosSurvSubExactFast repLen repKi s2 rs2 ds2 = true) :
    checkRosSurvSubExactFast repLen repKi (s1 ++ s2) (rs1 ++ rs2) (ds1 ++ ds2) = true := by
  induction rs1 generalizing s1 ds1 with
  | nil =>
    cases ds1 with
    | nil =>
      cases s1 with
      | nil => simpa [checkRosSurvSubExactFast] using h2
      | cons _ _ => simp [checkRosSurvSubExactFast] at h1
    | cons _ _ => simp [checkRosSurvSubExactFast] at h1
  | cons r rs ih =>
    cases ds1 with
    | nil => simp [checkRosSurvSubExactFast] at h1
    | cons d ds' =>
      rcases d with ⟨ri, ai⟩
      simp only [checkRosSurvSubExactFast, List.cons_append, Bool.and_eq_true, decide_eq_true_eq] at h1 ⊢
      refine ⟨h1.1, ?_⟩
      have hh := h1.2
      match hm : repKi ri with
      | 1 =>
        rw [hm] at hh
        cases s1 with
        | nil => simp at hh
        | cons s ss =>
          simp only [List.cons_append, Bool.and_eq_true, beq_iff_eq] at hh ⊢
          exact ⟨hh.1, ih ss ds' hh.2⟩
      | 0 | _ + 2 =>
        rw [hm] at hh
        exact ih s1 ds' hh

theorem checkRosSurvSub_of_fast {repCs : List Nat} {repKi : Nat → Nat}
    (hrep : ∀ i, i < repCs.length → repKi i = certKi (repCs.getD i 0))
    {surv rs : List Nat} {ds : List (Nat × Nat)}
    (h : checkRosSurvSubExactFast repCs.length repKi surv rs ds = true) :
    checkRosSurvSub surv repCs rs ds = true := by
  induction rs generalizing surv ds with
  | nil =>
    cases ds with
    | nil => cases surv <;> simp [checkRosSurvSubExactFast, checkRosSurvSub] at h ⊢
    | cons _ _ => simp [checkRosSurvSubExactFast] at h
  | cons r rs ih =>
    cases ds with
    | nil => simp [checkRosSurvSubExactFast] at h
    | cons d ds' =>
      rcases d with ⟨ri, ai⟩
      simp only [checkRosSurvSubExactFast, Bool.and_eq_true, decide_eq_true_eq] at h
      simp only [checkRosSurvSub, ← hrep ri h.1]
      have hh := h.2
      match hm : repKi ri with
      | 1 =>
        rw [hm] at hh
        cases surv with
        | nil => simp at hh
        | cons s ss =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hh ⊢
          exact ⟨hh.1, ih hh.2⟩
      | 0 | _ + 2 =>
        rw [hm] at hh
        exact ih hh

def ros0Branch (y z : Nat) : List Nat :=
  if legalN 0 y z && allowedN 3 0 y z diagCode && allowedN 3 0 y z (seedAt 0) then
    (smartCode (seedAt 0) [1,2,3,4,5] ([0,1,2,3,4,5].erase y) ([0,1,2,3,4,5].erase z)
      (nextN 3 0 y z diagCode) (nextN 3 0 y z (seedAt 0))).map (fun rest => rest ||| cellBits 0 y z)
  else []

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem T0_autLen : T0.autSyms.length = 108 := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem T0_rcLen : T0.repCerts.length = 87 := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem T0_autAt_ok : (List.range 108).all (fun i => T0.autAt i == T0.autSyms.getD i 0) = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem T0_repAt_ok : (List.range 87).all (fun i => T0.repA i == certA (T0.repCerts.getD i 0) && T0.repKi i == certKi (T0.repCerts.getD i 0)) = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ros0_empty_ok : ([(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(2,0),(2,2),(3,0),(3,3),(3,4),(4,0),(4,4),(4,5),(5,0),(5,3),(5,5)] : List (Nat × Nat)).all (fun p => !(legalN 0 p.1 p.2 && allowedN 3 0 p.1 p.2 diagCode && allowedN 3 0 p.1 p.2 (seedAt 0))) = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ros0_eq_branches : rosterCodes (seedAt 0) = ros0Branch 0 0 ++ ros0Branch 1 2 ++ ros0Branch 1 3 ++ ros0Branch 1 4 ++ ros0Branch 1 5 ++ ros0Branch 2 1 ++ ros0Branch 2 3 ++ ros0Branch 2 4 ++ ros0Branch 2 5 ++ ros0Branch 3 1 ++ ros0Branch 3 2 ++ ros0Branch 3 5 ++ ros0Branch 4 1 ++ ros0Branch 4 2 ++ ros0Branch 4 3 ++ ros0Branch 5 1 ++ ros0Branch 5 2 ++ ros0Branch 5 4 := by
  have hk : ovCode diagCode (seedAt 0) = 3 := by decide +kernel
  have hdef : rosterCodes (seedAt 0) = ([0,1,2,3,4,5].flatMap fun y => [0,1,2,3,4,5].flatMap fun z => ros0Branch y z) := by
    unfold rosterCodes; rw [hk]; rfl
  have he : ∀ y z, (y, z) ∈ ([(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(2,0),(2,2),(3,0),(3,3),(3,4),(4,0),(4,4),(4,5),(5,0),(5,3),(5,5)] : List (Nat × Nat)) → ros0Branch y z = [] := fun y z hm => by
    have h0 := List.all_eq_true.mp ros0_empty_ok (y, z) hm
    simp only [Bool.not_eq_true'] at h0; simp [ros0Branch, h0]
  rw [hdef]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [he 0 1 (by simp)]
  rw [he 0 2 (by simp)]
  rw [he 0 3 (by simp)]
  rw [he 0 4 (by simp)]
  rw [he 0 5 (by simp)]
  rw [he 1 0 (by simp)]
  rw [he 1 1 (by simp)]
  rw [he 2 0 (by simp)]
  rw [he 2 2 (by simp)]
  rw [he 3 0 (by simp)]
  rw [he 3 3 (by simp)]
  rw [he 3 4 (by simp)]
  rw [he 4 0 (by simp)]
  rw [he 4 4 (by simp)]
  rw [he 4 5 (by simp)]
  rw [he 5 0 (by simp)]
  rw [he 5 3 (by simp)]
  rw [he 5 5 (by simp)]
  simp only [List.nil_append, List.append_nil, List.append_assoc]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ros0_val_0 : (ros0Branch 0 0).all validCode = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ros0_zip_0 : checkRosterZipFast 87 108 T0.autAt T0.repA (ros0Branch 0 0) T0.ds0 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ros0_sub_0 : checkRosSurvSubExactFast 87 T0.repKi T0.sc0 (ros0Branch 0 0) T0.ds0 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ros0_val_1 : (ros0Branch 1 2).all validCode = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ros0_zip_1 : checkRosterZipFast 87 108 T0.autAt T0.repA (ros0Branch 1 2) T0.ds1 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ros0_sub_1 : checkRosSurvSubExactFast 87 T0.repKi T0.sc1 (ros0Branch 1 2) T0.ds1 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ros0_val_2 : (ros0Branch 1 3).all validCode = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ros0_zip_2 : checkRosterZipFast 87 108 T0.autAt T0.repA (ros0Branch 1 3) T0.ds2 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ros0_sub_2 : checkRosSurvSubExactFast 87 T0.repKi T0.sc2 (ros0Branch 1 3) T0.ds2 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ros0_val_3 : (ros0Branch 1 4).all validCode = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ros0_zip_3 : checkRosterZipFast 87 108 T0.autAt T0.repA (ros0Branch 1 4) T0.ds3 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ros0_sub_3 : checkRosSurvSubExactFast 87 T0.repKi T0.sc3 (ros0Branch 1 4) T0.ds3 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ros0_val_4 : (ros0Branch 1 5).all validCode = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ros0_zip_4 : checkRosterZipFast 87 108 T0.autAt T0.repA (ros0Branch 1 5) T0.ds4 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ros0_sub_4 : checkRosSurvSubExactFast 87 T0.repKi T0.sc4 (ros0Branch 1 5) T0.ds4 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ros0_val_5 : (ros0Branch 2 1).all validCode = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ros0_zip_5 : checkRosterZipFast 87 108 T0.autAt T0.repA (ros0Branch 2 1) T0.ds5 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ros0_sub_5 : checkRosSurvSubExactFast 87 T0.repKi T0.sc5 (ros0Branch 2 1) T0.ds5 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ros0_val_6 : (ros0Branch 2 3).all validCode = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ros0_zip_6 : checkRosterZipFast 87 108 T0.autAt T0.repA (ros0Branch 2 3) T0.ds6 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ros0_sub_6 : checkRosSurvSubExactFast 87 T0.repKi T0.sc6 (ros0Branch 2 3) T0.ds6 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ros0_val_7 : (ros0Branch 2 4).all validCode = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ros0_zip_7 : checkRosterZipFast 87 108 T0.autAt T0.repA (ros0Branch 2 4) T0.ds7 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ros0_sub_7 : checkRosSurvSubExactFast 87 T0.repKi T0.sc7 (ros0Branch 2 4) T0.ds7 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ros0_val_8 : (ros0Branch 2 5).all validCode = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ros0_zip_8 : checkRosterZipFast 87 108 T0.autAt T0.repA (ros0Branch 2 5) T0.ds8 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ros0_sub_8 : checkRosSurvSubExactFast 87 T0.repKi T0.sc8 (ros0Branch 2 5) T0.ds8 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ros0_val_9 : (ros0Branch 3 1).all validCode = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ros0_zip_9 : checkRosterZipFast 87 108 T0.autAt T0.repA (ros0Branch 3 1) T0.ds9 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ros0_sub_9 : checkRosSurvSubExactFast 87 T0.repKi T0.sc9 (ros0Branch 3 1) T0.ds9 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ros0_val_10 : (ros0Branch 3 2).all validCode = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ros0_zip_10 : checkRosterZipFast 87 108 T0.autAt T0.repA (ros0Branch 3 2) T0.ds10 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ros0_sub_10 : checkRosSurvSubExactFast 87 T0.repKi T0.sc10 (ros0Branch 3 2) T0.ds10 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ros0_val_11 : (ros0Branch 3 5).all validCode = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ros0_zip_11 : checkRosterZipFast 87 108 T0.autAt T0.repA (ros0Branch 3 5) T0.ds11 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ros0_sub_11 : checkRosSurvSubExactFast 87 T0.repKi T0.sc11 (ros0Branch 3 5) T0.ds11 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ros0_val_12 : (ros0Branch 4 1).all validCode = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ros0_zip_12 : checkRosterZipFast 87 108 T0.autAt T0.repA (ros0Branch 4 1) T0.ds12 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ros0_sub_12 : checkRosSurvSubExactFast 87 T0.repKi T0.sc12 (ros0Branch 4 1) T0.ds12 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ros0_val_13 : (ros0Branch 4 2).all validCode = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ros0_zip_13 : checkRosterZipFast 87 108 T0.autAt T0.repA (ros0Branch 4 2) T0.ds13 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ros0_sub_13 : checkRosSurvSubExactFast 87 T0.repKi T0.sc13 (ros0Branch 4 2) T0.ds13 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ros0_val_14 : (ros0Branch 4 3).all validCode = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ros0_zip_14 : checkRosterZipFast 87 108 T0.autAt T0.repA (ros0Branch 4 3) T0.ds14 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ros0_sub_14 : checkRosSurvSubExactFast 87 T0.repKi T0.sc14 (ros0Branch 4 3) T0.ds14 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ros0_val_15 : (ros0Branch 5 1).all validCode = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ros0_zip_15 : checkRosterZipFast 87 108 T0.autAt T0.repA (ros0Branch 5 1) T0.ds15 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ros0_sub_15 : checkRosSurvSubExactFast 87 T0.repKi T0.sc15 (ros0Branch 5 1) T0.ds15 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ros0_val_16 : (ros0Branch 5 2).all validCode = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ros0_zip_16 : checkRosterZipFast 87 108 T0.autAt T0.repA (ros0Branch 5 2) T0.ds16 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ros0_sub_16 : checkRosSurvSubExactFast 87 T0.repKi T0.sc16 (ros0Branch 5 2) T0.ds16 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ros0_val_17 : (ros0Branch 5 4).all validCode = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ros0_zip_17 : checkRosterZipFast 87 108 T0.autAt T0.repA (ros0Branch 5 4) T0.ds17 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ros0_sub_17 : checkRosSurvSubExactFast 87 T0.repKi T0.sc17 (ros0Branch 5 4) T0.ds17 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem ros_valid_ok (sk : Nat) (hmem : sk ∈ ([0] : List Nat)) : (rosterCodes (seedAt sk)).all validCode = true := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; rcases hmem with rfl
  rw [ros0_eq_branches]
  simp only [List.all_append, ros0_val_0, ros0_val_1, ros0_val_2, ros0_val_3, ros0_val_4, ros0_val_5, ros0_val_6, ros0_val_7, ros0_val_8, ros0_val_9, ros0_val_10, ros0_val_11, ros0_val_12, ros0_val_13, ros0_val_14, ros0_val_15, ros0_val_16, ros0_val_17, Bool.and_self]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem roster_ok (sk : Nat) (hmem : sk ∈ ([0] : List Nat)) : checkRosterZipGen (autSymsOf sk) (repCertsOf sk) (rosterCodes (seedAt sk)) (rosRepAutOf sk) = true := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; rcases hmem with rfl
  have hfast : checkRosterZipFast T0.repCerts.length T0.autSyms.length T0.autAt T0.repA (rosterCodes (seedAt 0)) T0.rosRepAut = true := by
    rw [T0_rcLen, T0_autLen, ros0_eq_branches, T0.rosRepAut]
    simp only [List.append_assoc]
    have ha := ros0_zip_17
    have ha := checkRosterZipFast_append 87 108 T0.autAt T0.repA _ _ _ _ ros0_zip_16 ha
    have ha := checkRosterZipFast_append 87 108 T0.autAt T0.repA _ _ _ _ ros0_zip_15 ha
    have ha := checkRosterZipFast_append 87 108 T0.autAt T0.repA _ _ _ _ ros0_zip_14 ha
    have ha := checkRosterZipFast_append 87 108 T0.autAt T0.repA _ _ _ _ ros0_zip_13 ha
    have ha := checkRosterZipFast_append 87 108 T0.autAt T0.repA _ _ _ _ ros0_zip_12 ha
    have ha := checkRosterZipFast_append 87 108 T0.autAt T0.repA _ _ _ _ ros0_zip_11 ha
    have ha := checkRosterZipFast_append 87 108 T0.autAt T0.repA _ _ _ _ ros0_zip_10 ha
    have ha := checkRosterZipFast_append 87 108 T0.autAt T0.repA _ _ _ _ ros0_zip_9 ha
    have ha := checkRosterZipFast_append 87 108 T0.autAt T0.repA _ _ _ _ ros0_zip_8 ha
    have ha := checkRosterZipFast_append 87 108 T0.autAt T0.repA _ _ _ _ ros0_zip_7 ha
    have ha := checkRosterZipFast_append 87 108 T0.autAt T0.repA _ _ _ _ ros0_zip_6 ha
    have ha := checkRosterZipFast_append 87 108 T0.autAt T0.repA _ _ _ _ ros0_zip_5 ha
    have ha := checkRosterZipFast_append 87 108 T0.autAt T0.repA _ _ _ _ ros0_zip_4 ha
    have ha := checkRosterZipFast_append 87 108 T0.autAt T0.repA _ _ _ _ ros0_zip_3 ha
    have ha := checkRosterZipFast_append 87 108 T0.autAt T0.repA _ _ _ _ ros0_zip_2 ha
    have ha := checkRosterZipFast_append 87 108 T0.autAt T0.repA _ _ _ _ ros0_zip_1 ha
    have ha := checkRosterZipFast_append 87 108 T0.autAt T0.repA _ _ _ _ ros0_zip_0 ha
    simpa only [List.append_assoc] using ha
  exact checkRosterZipGen_of_fast
    (fun i hi => beq_iff_eq.mp (List.all_eq_true.mp T0_autAt_ok i (List.mem_range.mpr (T0_autLen ▸ hi))))
    (fun i hi => beq_iff_eq.mp ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp T0_repAt_ok i (List.mem_range.mpr (T0_rcLen ▸ hi)))).1)
    hfast
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem rosSurvSub_ok (sk : Nat) (hmem : sk ∈ ([0] : List Nat)) : checkRosSurvSub (surv3Of sk) (repCertsOf sk) (rosterCodes (seedAt sk)) (rosRepAutOf sk) = true := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; rcases hmem with rfl
  have hfast : checkRosSurvSubExactFast T0.repCerts.length T0.repKi T0.surv3Codes (rosterCodes (seedAt 0)) T0.rosRepAut = true := by
    rw [T0_rcLen, T0.surv3Codes, ros0_eq_branches, T0.rosRepAut]
    simp only [List.append_assoc]
    have ha := ros0_sub_17
    have ha := checkRosSurvSubExactFast_append 87 T0.repKi _ _ _ _ _ _ ros0_sub_16 ha
    have ha := checkRosSurvSubExactFast_append 87 T0.repKi _ _ _ _ _ _ ros0_sub_15 ha
    have ha := checkRosSurvSubExactFast_append 87 T0.repKi _ _ _ _ _ _ ros0_sub_14 ha
    have ha := checkRosSurvSubExactFast_append 87 T0.repKi _ _ _ _ _ _ ros0_sub_13 ha
    have ha := checkRosSurvSubExactFast_append 87 T0.repKi _ _ _ _ _ _ ros0_sub_12 ha
    have ha := checkRosSurvSubExactFast_append 87 T0.repKi _ _ _ _ _ _ ros0_sub_11 ha
    have ha := checkRosSurvSubExactFast_append 87 T0.repKi _ _ _ _ _ _ ros0_sub_10 ha
    have ha := checkRosSurvSubExactFast_append 87 T0.repKi _ _ _ _ _ _ ros0_sub_9 ha
    have ha := checkRosSurvSubExactFast_append 87 T0.repKi _ _ _ _ _ _ ros0_sub_8 ha
    have ha := checkRosSurvSubExactFast_append 87 T0.repKi _ _ _ _ _ _ ros0_sub_7 ha
    have ha := checkRosSurvSubExactFast_append 87 T0.repKi _ _ _ _ _ _ ros0_sub_6 ha
    have ha := checkRosSurvSubExactFast_append 87 T0.repKi _ _ _ _ _ _ ros0_sub_5 ha
    have ha := checkRosSurvSubExactFast_append 87 T0.repKi _ _ _ _ _ _ ros0_sub_4 ha
    have ha := checkRosSurvSubExactFast_append 87 T0.repKi _ _ _ _ _ _ ros0_sub_3 ha
    have ha := checkRosSurvSubExactFast_append 87 T0.repKi _ _ _ _ _ _ ros0_sub_2 ha
    have ha := checkRosSurvSubExactFast_append 87 T0.repKi _ _ _ _ _ _ ros0_sub_1 ha
    have ha := checkRosSurvSubExactFast_append 87 T0.repKi _ _ _ _ _ _ ros0_sub_0 ha
    simpa only [List.append_assoc] using ha
  exact checkRosSurvSub_of_fast
    (fun i hi => beq_iff_eq.mp ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp T0_repAt_ok i (List.mem_range.mpr (T0_rcLen ▸ hi)))).2)
    hfast

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
theorem l3_ov_ok (sk : Nat) (hmem : sk ∈ ([0] : List Nat)) : checkL3Ov sk = true := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; rcases hmem with rfl; decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
theorem aut_ok (sk : Nat) (hmem : sk ∈ ([0] : List Nat)) : (autSymsOf sk).all (fun w => validSym w && actCode w diagCode == diagCode && actCode w (seedAt sk) == seedAt sk) = true := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; rcases hmem with rfl; decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
theorem reps_ok (sk : Nat) (hmem : sk ∈ ([0] : List Nat)) : (repCertsOf sk).all (checkRepGen sk) = true := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; rcases hmem with rfl; decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
theorem rep_s3_seed_in (sk : Nat) (hmem : sk ∈ ([0] : List Nat)) : (repCertsOf sk).all (fun e => match certKi e with | 1 => decide (s3SeedAt (certIdx e) ∈ ([0] : List Nat)) | _ => true) = true := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; rcases hmem with rfl; decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
theorem rep_pm_33_36 (sk : Nat) (hmem : sk ∈ ([0] : List Nat)) : (repCertsOf sk).all (fun e => match certKi e with | 1 => decide (certPm e = 33 ∨ certPm e = 36) | _ => true) = true := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; rcases hmem with rfl; decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem s3_seed_lt_6 : (List.range 39).all (fun i => decide (s3SeedAt i < 6)) = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem s4_seed_lt_6 : (List.range 276).all (fun i => decide (s4SeedAt i < 6)) = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem s3_valid : (List.range 39).all (fun i => validCode (s3ICodeAt i)) = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem s4_valid_i : (List.range 276).all (fun i => validCode (s4ICodeAt i)) = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem s4_valid_j : (List.range 276).all (fun i => validCode (s4JCodeAt i)) = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem seed_ov_le_3 : (List.range 6).all (fun k => decide (ovCode diagCode (seedAt k) ≤ 3)) = true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
private theorem l4OvBlk_0 : (List.range 8).all (fun k => let i := k + 0; checkL4Ov i) = true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
private theorem l4OvBlk_1 : (List.range 8).all (fun k => let i := k + 8; checkL4Ov i) = true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
private theorem l4OvBlk_2 : (List.range 8).all (fun k => let i := k + 16; checkL4Ov i) = true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
private theorem l4OvBlk_3 : (List.range 8).all (fun k => let i := k + 24; checkL4Ov i) = true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
private theorem l4OvBlk_4 : (List.range 7).all (fun k => let i := k + 32; checkL4Ov i) = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem l4_ov_i_ok (i : Nat) (h : i < 39) : checkL4Ov i = true := by
  by_cases h0 : i < 8
  · have hm := List.all_eq_true.mp l4OvBlk_0 (i - 0) (List.mem_range.mpr (by omega))
    simpa [show i - 0 + 0 = i by omega] using hm
  by_cases h1 : i < 16
  · have hm := List.all_eq_true.mp l4OvBlk_1 (i - 8) (List.mem_range.mpr (by omega))
    simpa [show i - 8 + 8 = i by omega] using hm
  by_cases h2 : i < 24
  · have hm := List.all_eq_true.mp l4OvBlk_2 (i - 16) (List.mem_range.mpr (by omega))
    simpa [show i - 16 + 16 = i by omega] using hm
  by_cases h3 : i < 32
  · have hm := List.all_eq_true.mp l4OvBlk_3 (i - 24) (List.mem_range.mpr (by omega))
    simpa [show i - 24 + 24 = i by omega] using hm
  have hm := List.all_eq_true.mp l4OvBlk_4 (i - 32) (List.mem_range.mpr (by omega))
  simpa [show i - 32 + 32 = i by omega] using hm

theorem l4_ov_all_ok : (List.range 39).all checkL4Ov = true :=
  List.all_eq_true.mpr (fun i hi => l4_ov_i_ok i (List.mem_range.mp hi))
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem pMeta_ti_lt : (List.range 4).all (fun i => decide ((pMeta i).1 < 39)) = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem pMeta_tj_lt : (List.range 4).all (fun i => decide ((pMeta i).2.2.2.1 < 39)) = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem pMeta_ti_seed_in : (List.range 4).all (fun i => ([0] : List Nat).contains (s3SeedAt (pMeta i).1)) = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem pMeta_tj_seed_in : (List.range 4).all (fun i => ([0] : List Nat).contains (s3SeedAt (pMeta i).2.2.2.1)) = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem pMeta_ti_full : (List.range 4).all (fun i => ([17,18,20,27,28,29,32] : List Nat).contains (pMeta i).1) = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem pMeta_tj_full : (List.range 4).all (fun i => ([17,18,20,27,28,29,32] : List Nat).contains (pMeta i).2.2.2.1) = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem pMeta_ov_eq : (List.range 4).all (fun i =>
    let v := ovCode diagCode (seedAt (s4SeedAt i))
    let m := pMeta i
    ovCode diagCode (seedAt (s3SeedAt m.1)) == v &&
    ovCode diagCode (seedAt (s3SeedAt m.2.2.2.1)) == v) = true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
private theorem qOv4Blk_0 : (List.range 4).all (fun k => let i := k + 0; checkL4WalkGenOv4 (ov4Ok (ovCode diagCode (s3ICodeAt i) + ovCode (seedAt (s3SeedAt i)) (s3ICodeAt i))) (s3SeedAt i) (ovCode diagCode (seedAt (s3SeedAt i))) (s3ICodeAt i) (surv3Of (s3SeedAt i)) (qAt i) (ext4At i)) = true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
private theorem qOv4Blk_1 : (List.range 4).all (fun k => let i := k + 4; checkL4WalkGenOv4 (ov4Ok (ovCode diagCode (s3ICodeAt i) + ovCode (seedAt (s3SeedAt i)) (s3ICodeAt i))) (s3SeedAt i) (ovCode diagCode (seedAt (s3SeedAt i))) (s3ICodeAt i) (surv3Of (s3SeedAt i)) (qAt i) (ext4At i)) = true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
private theorem qOv4Blk_2 : (List.range 4).all (fun k => let i := k + 8; checkL4WalkGenOv4 (ov4Ok (ovCode diagCode (s3ICodeAt i) + ovCode (seedAt (s3SeedAt i)) (s3ICodeAt i))) (s3SeedAt i) (ovCode diagCode (seedAt (s3SeedAt i))) (s3ICodeAt i) (surv3Of (s3SeedAt i)) (qAt i) (ext4At i)) = true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
private theorem qOv4Blk_3 : (List.range 4).all (fun k => let i := k + 12; checkL4WalkGenOv4 (ov4Ok (ovCode diagCode (s3ICodeAt i) + ovCode (seedAt (s3SeedAt i)) (s3ICodeAt i))) (s3SeedAt i) (ovCode diagCode (seedAt (s3SeedAt i))) (s3ICodeAt i) (surv3Of (s3SeedAt i)) (qAt i) (ext4At i)) = true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
private theorem qOv4Blk_4 : (List.range 4).all (fun k => let i := k + 16; checkL4WalkGenOv4 (ov4Ok (ovCode diagCode (s3ICodeAt i) + ovCode (seedAt (s3SeedAt i)) (s3ICodeAt i))) (s3SeedAt i) (ovCode diagCode (seedAt (s3SeedAt i))) (s3ICodeAt i) (surv3Of (s3SeedAt i)) (qAt i) (ext4At i)) = true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
private theorem qOv4Blk_5 : (List.range 4).all (fun k => let i := k + 20; checkL4WalkGenOv4 (ov4Ok (ovCode diagCode (s3ICodeAt i) + ovCode (seedAt (s3SeedAt i)) (s3ICodeAt i))) (s3SeedAt i) (ovCode diagCode (seedAt (s3SeedAt i))) (s3ICodeAt i) (surv3Of (s3SeedAt i)) (qAt i) (ext4At i)) = true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
private theorem qOv4Blk_6 : (List.range 4).all (fun k => let i := k + 24; checkL4WalkGenOv4 (ov4Ok (ovCode diagCode (s3ICodeAt i) + ovCode (seedAt (s3SeedAt i)) (s3ICodeAt i))) (s3SeedAt i) (ovCode diagCode (seedAt (s3SeedAt i))) (s3ICodeAt i) (surv3Of (s3SeedAt i)) (qAt i) (ext4At i)) = true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
private theorem qOv4Blk_7 : (List.range 4).all (fun k => let i := k + 28; checkL4WalkGenOv4 (ov4Ok (ovCode diagCode (s3ICodeAt i) + ovCode (seedAt (s3SeedAt i)) (s3ICodeAt i))) (s3SeedAt i) (ovCode diagCode (seedAt (s3SeedAt i))) (s3ICodeAt i) (surv3Of (s3SeedAt i)) (qAt i) (ext4At i)) = true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
private theorem qOv4Blk_8 : (List.range 4).all (fun k => let i := k + 32; checkL4WalkGenOv4 (ov4Ok (ovCode diagCode (s3ICodeAt i) + ovCode (seedAt (s3SeedAt i)) (s3ICodeAt i))) (s3SeedAt i) (ovCode diagCode (seedAt (s3SeedAt i))) (s3ICodeAt i) (surv3Of (s3SeedAt i)) (qAt i) (ext4At i)) = true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
private theorem qOv4Blk_9 : (List.range 3).all (fun k => let i := k + 36; checkL4WalkGenOv4 (ov4Ok (ovCode diagCode (s3ICodeAt i) + ovCode (seedAt (s3SeedAt i)) (s3ICodeAt i))) (s3SeedAt i) (ovCode diagCode (seedAt (s3SeedAt i))) (s3ICodeAt i) (surv3Of (s3SeedAt i)) (qAt i) (ext4At i)) = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem qAt_ok_ov4 (i : Nat) (h : i < 39) : checkL4WalkGenOv4 (ov4Ok (ovCode diagCode (s3ICodeAt i) + ovCode (seedAt (s3SeedAt i)) (s3ICodeAt i))) (s3SeedAt i) (ovCode diagCode (seedAt (s3SeedAt i))) (s3ICodeAt i) (surv3Of (s3SeedAt i)) (qAt i) (ext4At i) = true := by
  by_cases h0 : i < 4
  · have hm := List.all_eq_true.mp qOv4Blk_0 (i - 0) (List.mem_range.mpr (by omega))
    simpa [show i - 0 + 0 = i by omega] using hm
  by_cases h1 : i < 8
  · have hm := List.all_eq_true.mp qOv4Blk_1 (i - 4) (List.mem_range.mpr (by omega))
    simpa [show i - 4 + 4 = i by omega] using hm
  by_cases h2 : i < 12
  · have hm := List.all_eq_true.mp qOv4Blk_2 (i - 8) (List.mem_range.mpr (by omega))
    simpa [show i - 8 + 8 = i by omega] using hm
  by_cases h3 : i < 16
  · have hm := List.all_eq_true.mp qOv4Blk_3 (i - 12) (List.mem_range.mpr (by omega))
    simpa [show i - 12 + 12 = i by omega] using hm
  by_cases h4 : i < 20
  · have hm := List.all_eq_true.mp qOv4Blk_4 (i - 16) (List.mem_range.mpr (by omega))
    simpa [show i - 16 + 16 = i by omega] using hm
  by_cases h5 : i < 24
  · have hm := List.all_eq_true.mp qOv4Blk_5 (i - 20) (List.mem_range.mpr (by omega))
    simpa [show i - 20 + 20 = i by omega] using hm
  by_cases h6 : i < 28
  · have hm := List.all_eq_true.mp qOv4Blk_6 (i - 24) (List.mem_range.mpr (by omega))
    simpa [show i - 24 + 24 = i by omega] using hm
  by_cases h7 : i < 32
  · have hm := List.all_eq_true.mp qOv4Blk_7 (i - 28) (List.mem_range.mpr (by omega))
    simpa [show i - 28 + 28 = i by omega] using hm
  by_cases h8 : i < 36
  · have hm := List.all_eq_true.mp qOv4Blk_8 (i - 32) (List.mem_range.mpr (by omega))
    simpa [show i - 32 + 32 = i by omega] using hm
  have hm := List.all_eq_true.mp qOv4Blk_9 (i - 36) (List.mem_range.mpr (by omega))
  simpa [show i - 36 + 36 = i by omega] using hm

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
private theorem qCoreBlk_0 : (List.range 4).all (fun k => let i := k + 0; checkL4Core (ov4Ok (ovCode diagCode (s3ICodeAt i) + ovCode (seedAt (s3SeedAt i)) (s3ICodeAt i))) i) = true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
private theorem qCoreBlk_1 : (List.range 4).all (fun k => let i := k + 4; checkL4Core (ov4Ok (ovCode diagCode (s3ICodeAt i) + ovCode (seedAt (s3SeedAt i)) (s3ICodeAt i))) i) = true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
private theorem qCoreBlk_2 : (List.range 4).all (fun k => let i := k + 8; checkL4Core (ov4Ok (ovCode diagCode (s3ICodeAt i) + ovCode (seedAt (s3SeedAt i)) (s3ICodeAt i))) i) = true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
private theorem qCoreBlk_3 : (List.range 4).all (fun k => let i := k + 12; checkL4Core (ov4Ok (ovCode diagCode (s3ICodeAt i) + ovCode (seedAt (s3SeedAt i)) (s3ICodeAt i))) i) = true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
private theorem qCoreBlk_4 : (List.range 4).all (fun k => let i := k + 16; checkL4Core (ov4Ok (ovCode diagCode (s3ICodeAt i) + ovCode (seedAt (s3SeedAt i)) (s3ICodeAt i))) i) = true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
private theorem qCoreBlk_5 : (List.range 4).all (fun k => let i := k + 20; checkL4Core (ov4Ok (ovCode diagCode (s3ICodeAt i) + ovCode (seedAt (s3SeedAt i)) (s3ICodeAt i))) i) = true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
private theorem qCoreBlk_6 : (List.range 4).all (fun k => let i := k + 24; checkL4Core (ov4Ok (ovCode diagCode (s3ICodeAt i) + ovCode (seedAt (s3SeedAt i)) (s3ICodeAt i))) i) = true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
private theorem qCoreBlk_7 : (List.range 4).all (fun k => let i := k + 28; checkL4Core (ov4Ok (ovCode diagCode (s3ICodeAt i) + ovCode (seedAt (s3SeedAt i)) (s3ICodeAt i))) i) = true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
private theorem qCoreBlk_8 : (List.range 4).all (fun k => let i := k + 32; checkL4Core (ov4Ok (ovCode diagCode (s3ICodeAt i) + ovCode (seedAt (s3SeedAt i)) (s3ICodeAt i))) i) = true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
private theorem qCoreBlk_9 : (List.range 3).all (fun k => let i := k + 36; checkL4Core (ov4Ok (ovCode diagCode (s3ICodeAt i) + ovCode (seedAt (s3SeedAt i)) (s3ICodeAt i))) i) = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem qAt_core_ok (i : Nat) (h : i < 39) : checkL4Core (ov4Ok (ovCode diagCode (s3ICodeAt i) + ovCode (seedAt (s3SeedAt i)) (s3ICodeAt i))) i = true := by
  by_cases h0 : i < 4
  · have hm := List.all_eq_true.mp qCoreBlk_0 (i - 0) (List.mem_range.mpr (by omega))
    simpa [show i - 0 + 0 = i by omega] using hm
  by_cases h1 : i < 8
  · have hm := List.all_eq_true.mp qCoreBlk_1 (i - 4) (List.mem_range.mpr (by omega))
    simpa [show i - 4 + 4 = i by omega] using hm
  by_cases h2 : i < 12
  · have hm := List.all_eq_true.mp qCoreBlk_2 (i - 8) (List.mem_range.mpr (by omega))
    simpa [show i - 8 + 8 = i by omega] using hm
  by_cases h3 : i < 16
  · have hm := List.all_eq_true.mp qCoreBlk_3 (i - 12) (List.mem_range.mpr (by omega))
    simpa [show i - 12 + 12 = i by omega] using hm
  by_cases h4 : i < 20
  · have hm := List.all_eq_true.mp qCoreBlk_4 (i - 16) (List.mem_range.mpr (by omega))
    simpa [show i - 16 + 16 = i by omega] using hm
  by_cases h5 : i < 24
  · have hm := List.all_eq_true.mp qCoreBlk_5 (i - 20) (List.mem_range.mpr (by omega))
    simpa [show i - 20 + 20 = i by omega] using hm
  by_cases h6 : i < 28
  · have hm := List.all_eq_true.mp qCoreBlk_6 (i - 24) (List.mem_range.mpr (by omega))
    simpa [show i - 24 + 24 = i by omega] using hm
  by_cases h7 : i < 32
  · have hm := List.all_eq_true.mp qCoreBlk_7 (i - 28) (List.mem_range.mpr (by omega))
    simpa [show i - 28 + 28 = i by omega] using hm
  by_cases h8 : i < 36
  · have hm := List.all_eq_true.mp qCoreBlk_8 (i - 32) (List.mem_range.mpr (by omega))
    simpa [show i - 32 + 32 = i by omega] using hm
  have hm := List.all_eq_true.mp qCoreBlk_9 (i - 36) (List.mem_range.mpr (by omega))
  simpa [show i - 36 + 36 = i by omega] using hm

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
private theorem qFullBlk_0 : (List.range 4).all (fun k => let i := k + 0; let t := ([17,18,20,27,28,29,32]).getD i 0; checkL4WalkGen (s3SeedAt t) (ovCode diagCode (seedAt (s3SeedAt t))) (s3ICodeAt t) (surv3Of (s3SeedAt t)) (qAt t) (ext4At t)) = true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
private theorem qFullBlk_1 : (List.range 3).all (fun k => let i := k + 4; let t := ([17,18,20,27,28,29,32]).getD i 0; checkL4WalkGen (s3SeedAt t) (ovCode diagCode (seedAt (s3SeedAt t))) (s3ICodeAt t) (surv3Of (s3SeedAt t)) (qAt t) (ext4At t)) = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem qAt_full_idx_ok (i : Nat) (h : i < 7) : let t := ([17,18,20,27,28,29,32]).getD i 0; checkL4WalkGen (s3SeedAt t) (ovCode diagCode (seedAt (s3SeedAt t))) (s3ICodeAt t) (surv3Of (s3SeedAt t)) (qAt t) (ext4At t) = true := by
  by_cases h0 : i < 4
  · have hm := List.all_eq_true.mp qFullBlk_0 (i - 0) (List.mem_range.mpr (by omega))
    simpa [show i - 0 + 0 = i by omega] using hm
  have hm := List.all_eq_true.mp qFullBlk_1 (i - 4) (List.mem_range.mpr (by omega))
  simpa [show i - 4 + 4 = i by omega] using hm

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
private theorem pBlk_0 : (List.range 4).all (fun k => let i := k + 0; let m := pMeta i; checkL5RowGen i m.1 m.2.1 m.2.2.1 m.2.2.2.1 m.2.2.2.2.1 m.2.2.2.2.2 (pAt i)) = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem pAt_ok (i : Nat) (h : i < 4) : let m := pMeta i; checkL5RowGen i m.1 m.2.1 m.2.2.1 m.2.2.2.1 m.2.2.2.2.1 m.2.2.2.2.2 (pAt i) = true := by
  have hm := List.all_eq_true.mp pBlk_0 (i - 0) (List.mem_range.mpr (by omega))
  simpa [show i - 0 + 0 = i by omega] using hm

end
end Leaf_S0b_H1_H1_OMA

-- === SECTION 4c: RepeatCrossingsProof (secs 1..9, leaf-local packed) ===
namespace RepeatCrossingsProof
open RepeatLattice RepeatSeeds RepeatCrossingsBridge Leaf_S0b_H1_H1_OMA

/-! ## 1. Sorted list & membership helpers -/

set_option maxRecDepth 8192 in
theorem memSorted_imp_mem {x : Nat} {xs : List Nat} (h : memSorted x xs = true) : x ∈ xs := by
  induction xs with
  | nil => simp [memSorted] at h
  | cons y ys ih =>
    simp only [memSorted] at h
    split at h
    · cases h
    · split at h
      · next he => exact (by simpa using he : x = y) ▸ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih h)

set_option maxRecDepth 8192 in
theorem mem_insertNat (x y : Nat) (xs : List Nat) :
    y ∈ insertNat x xs ↔ y = x ∨ y ∈ xs := by
  induction xs with
  | nil => simp [insertNat]
  | cons z zs ih =>
    simp only [insertNat]
    split
    · simp
    · split
      · next he =>
        have hxz : x = z := by simpa using he
        subst hxz
        constructor
        · intro h; exact Or.inr h
        · rintro (rfl | h)
          · exact List.mem_cons_self
          · exact h
      · simp only [List.mem_cons, ih]; tauto

set_option maxRecDepth 8192 in
theorem mem_sortUnique (x : Nat) (xs : List Nat) : x ∈ sortUnique xs ↔ x ∈ xs := by
  induction xs with
  | nil => simp [sortUnique]
  | cons y ys ih =>
    change x ∈ insertNat y (sortUnique ys) ↔ x ∈ y :: ys
    simp [mem_insertNat, ih]

set_option maxRecDepth 8192 in
theorem mem_interSorted_of_sorted {x : Nat} {xs ys : List Nat}
    (hsx : xs.Pairwise (· < ·)) (hsy : ys.Pairwise (· < ·))
    (hx : x ∈ xs) (hy : x ∈ ys) : x ∈ interSorted xs ys := by
  induction xs generalizing ys with
  | nil => cases hx
  | cons a as iha =>
    induction ys with
    | nil => cases hy
    | cons b bs ihb =>
      simp only [interSorted_cons_cons]
      by_cases hab : a < b
      · rw [if_pos hab]
        rcases List.mem_cons.mp hx with rfl | hx'
        · exfalso
          rcases List.mem_cons.mp hy with rfl | hy'
          · exact Nat.lt_irrefl _ hab
          · have := (List.pairwise_cons.mp hsy).1 x hy'; omega
        · exact iha (List.pairwise_cons.mp hsx).2 hsy hx' hy
      · rw [if_neg hab]
        by_cases hba : b < a
        · rw [if_pos hba]
          rcases List.mem_cons.mp hy with rfl | hy'
          · exfalso
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact Nat.lt_irrefl _ hba
            · have := (List.pairwise_cons.mp hsx).1 x hx'; omega
          · exact ihb (List.pairwise_cons.mp hsy).2 hy'
        · rw [if_neg hba]
          have he : a = b := by omega
          subst he
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact List.mem_cons_self
          · rcases List.mem_cons.mp hy with rfl | hy'
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (iha (List.pairwise_cons.mp hsx).2 (List.pairwise_cons.mp hsy).2 hx' hy')

set_option maxRecDepth 8192 in
theorem insertNat_pairwise_lt (x : Nat) (xs : List Nat) (h : xs.Pairwise (· < ·)) :
    (insertNat x xs).Pairwise (· < ·) := by
  induction xs with
  | nil => simp [insertNat]
  | cons y ys ih =>
    simp only [insertNat]
    split
    · next hxy =>
      rw [List.pairwise_cons]
      refine ⟨?_, h⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact hxy
      · exact Nat.lt_trans hxy ((List.pairwise_cons.mp h).1 z hz')
    · next hxy =>
      split
      · exact h
      · next hne =>
        have hyx : y < x := by
          have : x ≠ y := by simpa using hne
          omega
        rw [List.pairwise_cons]
        refine ⟨?_, ih (List.pairwise_cons.mp h).2⟩
        intro z hz
        rw [mem_insertNat] at hz
        rcases hz with rfl | hz'
        · exact hyx
        · exact (List.pairwise_cons.mp h).1 z hz'

set_option maxRecDepth 8192 in
theorem sortUnique_pairwise_lt (xs : List Nat) : (sortUnique xs).Pairwise (· < ·) := by
  induction xs with
  | nil => simp [sortUnique]
  | cons y ys ih => exact insertNat_pairwise_lt y (sortUnique ys) ih

set_option maxRecDepth 8192 in
theorem mem_interSorted_of_mem (x : Nat) (xs ys : List Nat)
    (hx : x ∈ xs) (hy : x ∈ ys) : x ∈ interSorted (sortUnique xs) (sortUnique ys) :=
  mem_interSorted_of_sorted (sortUnique_pairwise_lt xs) (sortUnique_pairwise_lt ys)
    ((mem_sortUnique x xs).mpr hx) ((mem_sortUnique x ys).mpr hy)

/-! ## 2. `Fin 6` permutation & `S₃ × S₆³` group lemmas -/

set_option maxRecDepth 8192 in
theorem invPerm6_lt {f : Nat → Nat} (v : Nat) : invPerm6 f v < 6 := by
  unfold invPerm6
  split <;> try decide
  split <;> try decide
  split <;> try decide
  split <;> try decide
  split <;> decide

set_option maxRecDepth 8192 in
theorem invPerm6_right {f : Nat → Nat} (hp : isPerm6 f = true) (v : Nat) (hv : v < 6) :
    f (invPerm6 f v) = v := by
  have hlt := isPerm6_lt hp
  have hinj := isPerm6_inj hp
  let g : Fin 6 → Fin 6 := fun i => ⟨f i.val, hlt i.val i.isLt⟩
  have hgi : Function.Injective g := fun a b e =>
    Fin.ext (hinj a.val b.val a.isLt b.isLt (congrArg Fin.val e))
  obtain ⟨⟨kv, hklt⟩, hk⟩ := Finite.injective_iff_surjective.mp hgi ⟨v, hv⟩
  have hfv : f kv = v := congrArg Fin.val hk
  have hsurj : f 0 = v ∨ f 1 = v ∨ f 2 = v ∨ f 3 = v ∨ f 4 = v ∨ f 5 = v := by
    match kv, hklt with
    | 0, _ => exact Or.inl hfv
    | 1, _ => exact Or.inr (Or.inl hfv)
    | 2, _ => exact Or.inr (Or.inr (Or.inl hfv))
    | 3, _ => exact Or.inr (Or.inr (Or.inr (Or.inl hfv)))
    | 4, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hfv))))
    | 5, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hfv))))
  unfold invPerm6
  by_cases e0 : f 0 = v; · simp [e0]
  by_cases e1 : f 1 = v; · simp [e0, e1]
  by_cases e2 : f 2 = v; · simp [e0, e1, e2]
  by_cases e3 : f 3 = v; · simp [e0, e1, e2, e3]
  by_cases e4 : f 4 = v; · simp [e0, e1, e2, e3, e4]
  simp [e0, e1, e2, e3, e4]
  rcases hsurj with h | h | h | h | h | h
  · exact absurd h e0
  · exact absurd h e1
  · exact absurd h e2
  · exact absurd h e3
  · exact absurd h e4
  · exact h

set_option maxRecDepth 8192 in
theorem invPerm6_left {f : Nat → Nat} (hp : isPerm6 f = true) (i : Nat) (hi : i < 6) :
    invPerm6 f (f i) = i :=
  isPerm6_inj hp _ _ (invPerm6_lt _) hi (invPerm6_right hp (f i) (isPerm6_lt hp i hi))

set_option maxRecDepth 8192 in
theorem isPerm6_of_surj {f : Nat → Nat} (hfl : ∀ i, i < 6 → f i < 6)
    (hfs : ∀ v, v < 6 → ∃ i, i < 6 ∧ f i = v) : isPerm6 f = true := by
  let g : Fin 6 → Fin 6 := fun i => ⟨f i.val, hfl i.val i.isLt⟩
  have hgs : Function.Surjective g := fun v => by
    obtain ⟨i, hi, he⟩ := hfs v.val v.isLt
    exact ⟨⟨i, hi⟩, Fin.ext he⟩
  have hgi : Function.Injective g := Finite.injective_iff_surjective.mpr hgs
  have hnd : ∀ i j, i < 6 → j < 6 → i ≠ j → f i ≠ f j := fun i j hi hj hne he =>
    hne (congrArg Fin.val (hgi (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) (Fin.ext he)))
  simp only [isPerm6, allLt6, allNe6, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne]
  exact ⟨⟨⟨⟨⟨⟨hfl 0 (by decide), hfl 1 (by decide)⟩, hfl 2 (by decide)⟩, hfl 3 (by decide)⟩,
    hfl 4 (by decide)⟩, hfl 5 (by decide)⟩,
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨
      hnd 0 1 (by decide) (by decide) (by decide), hnd 0 2 (by decide) (by decide) (by decide)⟩,
      hnd 0 3 (by decide) (by decide) (by decide)⟩, hnd 0 4 (by decide) (by decide) (by decide)⟩,
      hnd 0 5 (by decide) (by decide) (by decide)⟩, hnd 1 2 (by decide) (by decide) (by decide)⟩,
      hnd 1 3 (by decide) (by decide) (by decide)⟩, hnd 1 4 (by decide) (by decide) (by decide)⟩,
      hnd 1 5 (by decide) (by decide) (by decide)⟩, hnd 2 3 (by decide) (by decide) (by decide)⟩,
      hnd 2 4 (by decide) (by decide) (by decide)⟩, hnd 2 5 (by decide) (by decide) (by decide)⟩,
      hnd 3 4 (by decide) (by decide) (by decide)⟩, hnd 3 5 (by decide) (by decide) (by decide)⟩,
      hnd 4 5 (by decide) (by decide) (by decide)⟩⟩

set_option maxRecDepth 8192 in
theorem isPerm6_invPerm6 {f : Nat → Nat} (hp : isPerm6 f = true) :
    isPerm6 (invPerm6 f) = true :=
  isPerm6_of_surj (fun v _ => invPerm6_lt v)
    (fun v hv => ⟨f v, isPerm6_lt hp v hv, invPerm6_left hp v hv⟩)

set_option maxRecDepth 8192 in
theorem isPerm6_comp {f g : Nat → Nat} (hf : isPerm6 f = true) (hg : isPerm6 g = true) :
    isPerm6 (fun i => f (g i)) = true :=
  isPerm6_of_surj (fun i hi => isPerm6_lt hf _ (isPerm6_lt hg i hi))
    (fun v hv => ⟨invPerm6 g (invPerm6 f v), invPerm6_lt _, by
      rw [invPerm6_right hg _ (invPerm6_lt _), invPerm6_right hf _ hv]⟩)

private theorem or_lt_two_pow : ∀ {k a b : Nat}, a < 2 ^ k → b < 2 ^ k → (a ||| b) < 2 ^ k
  | 0, a, b, ha, hb => by
      have ha0 : a = 0 := by simp at ha; exact ha
      have hb0 : b = 0 := by simp at hb; exact hb
      simp [ha0, hb0]
  | k + 1, a, b, ha, hb => by
      have hdiv : (a ||| b) / 2 < 2 ^ k := by
        have e : (a ||| b) / 2 = a / 2 ||| b / 2 := by
          have hd : ∀ x, x >>> 1 = x / 2 := fun x => by simp [Nat.shiftRight_eq_div_pow]
          rw [← hd, ← hd, ← hd, Nat.shiftRight_or_distrib]
        rw [e]
        exact or_lt_two_pow (by rw [Nat.pow_succ] at ha; omega) (by rw [Nat.pow_succ] at hb; omega)
      rw [Nat.pow_succ]; omega

private theorem or_shiftLeft_eq_add : ∀ {k a b : Nat}, a < 2 ^ k → a ||| (b <<< k) = a + b * 2 ^ k
  | 0, a, b, ha => by
      simp only [Nat.pow_zero] at ha
      have ha0 : a = 0 := by omega
      simp [ha0, Nat.shiftLeft_eq]
  | k + 1, a, b, ha => by
      have hm2 : ∀ x, x &&& 1 = x % 2 := fun x => by exact Nat.and_one_is_mod x
      have hd2 : ∀ x, x >>> 1 = x / 2 := fun x => by simpa using Nat.shiftRight_eq_div_pow x 1
      have hbm : (b <<< (k + 1)) &&& 1 = 0 := by
        rw [hm2, Nat.shiftLeft_eq, Nat.pow_succ, ← Nat.mul_assoc]; omega
      have hbd : (b <<< (k + 1)) >>> 1 = b <<< k := by
        rw [hd2, Nat.shiftLeft_eq, Nat.pow_succ, ← Nat.mul_assoc,
            Nat.mul_div_cancel _ (by decide : 0 < 2), ← Nat.shiftLeft_eq]
      have hmod : (a ||| (b <<< (k + 1))) % 2 = (a + b * 2 ^ (k + 1)) % 2 := by
        rw [← hm2, Nat.and_or_distrib_right, hm2, hbm, Nat.or_zero, Nat.pow_succ, ← Nat.mul_assoc]; omega
      have hdiv : (a ||| (b <<< (k + 1))) / 2 = (a + b * 2 ^ (k + 1)) / 2 := by
        rw [← hd2, Nat.shiftRight_or_distrib, hd2, hbd,
            or_shiftLeft_eq_add (by rw [Nat.pow_succ] at ha; omega),
            Nat.pow_succ, ← Nat.mul_assoc]; omega
      omega

private theorem packPerm6_eq {f : Nat → Nat} (hf : ∀ i, i < 6 → f i < 6) :
    packPerm6 f = f 0 + f 1 * 8 + f 2 * 64 + f 3 * 512 + f 4 * 4096 + f 5 * 32768 := by
  have h0 := hf 0 (by decide); have h1 := hf 1 (by decide); have h2 := hf 2 (by decide)
  have h3 := hf 3 (by decide); have h4 := hf 4 (by decide)
  unfold packPerm6
  rw [or_shiftLeft_eq_add (k := 3) (by omega),
      or_shiftLeft_eq_add (k := 6) (by omega),
      or_shiftLeft_eq_add (k := 9) (by omega),
      or_shiftLeft_eq_add (k := 12) (by omega),
      or_shiftLeft_eq_add (k := 15) (by omega)]
  rfl

private theorem packPerm6_lt (f : Nat → Nat) (hf : ∀ i, i < 6 → f i < 6) :
    packPerm6 f < (1 <<< 18) := by
  have := hf 0 (by decide); have := hf 1 (by decide); have := hf 2 (by decide)
  have := hf 3 (by decide); have := hf 4 (by decide); have := hf 5 (by decide)
  rw [packPerm6_eq hf, show (1 <<< 18 : Nat) = 262144 by decide]; omega

private theorem packPerm6_get {f : Nat → Nat} (hf : ∀ i, i < 6 → f i < 6) (i : Nat) (hi : i < 6) :
    (packPerm6 f >>> (3 * i)) &&& 7 = f i := by
  have := hf 0 (by decide); have := hf 1 (by decide); have := hf 2 (by decide)
  have := hf 3 (by decide); have := hf 4 (by decide); have := hf 5 (by decide)
  rw [packPerm6_eq hf, Nat.shiftRight_eq_div_pow, show (7 : Nat) = 2 ^ 3 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod]
  match i, hi with
  | 0, _ => change (_ / 1) % 8 = f 0; omega
  | 1, _ => change (_ / 8) % 8 = f 1; omega
  | 2, _ => change (_ / 64) % 8 = f 2; omega
  | 3, _ => change (_ / 512) % 8 = f 3; omega
  | 4, _ => change (_ / 4096) % 8 = f 4; omega
  | 5, _ => change (_ / 32768) % 8 = f 5; omega

private theorem packSym_eq {m : Nat} {x y z : Nat → Nat}
    (hm : m < 6) (hx : ∀ i, i < 6 → x i < 6)
    (hy : ∀ i, i < 6 → y i < 6) (_hz : ∀ i, i < 6 → z i < 6) :
    packSym m x y z = m + packPerm6 x * 8 + packPerm6 y * 2097152 + packPerm6 z * 549755813888 := by
  have px := packPerm6_lt x hx; have py := packPerm6_lt y hy
  rw [show (1 <<< 18 : Nat) = 262144 by decide] at px py
  unfold packSym
  rw [or_shiftLeft_eq_add (k := 3) (by omega),
      or_shiftLeft_eq_add (k := 21) (by omega),
      or_shiftLeft_eq_add (k := 39) (by omega)]
  rfl

private theorem cellBits_eq {u v e : Nat} (hv : v < 6) (_he : e < 6) :
    cellBits u v e = (v + e * 8) * 64 ^ u := by
  unfold cellBits
  rw [or_shiftLeft_eq_add (k := 3) (by omega), Nat.shiftLeft_eq,
      Nat.pow_mul, show (2 : Nat) ^ 6 = 64 by decide]; rfl

private theorem cellBits_rowY (u v e k : Nat) (hu : u < 6) (hv : v < 6) (he : e < 6) (hk : k < 6) :
    rowY (cellBits u v e) k = if u = k then v else 0 := by
  unfold rowY
  rw [cellBits_eq hv he, Nat.shiftRight_eq_div_pow, show (7 : Nat) = 2 ^ 3 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod]
  match u, hu, k, hk with
  | 0, _, 0, _ => change ((v + e * 8) * 1) / 1 % 8 = v; omega
  | 0, _, 1, _ => change ((v + e * 8) * 1) / 64 % 8 = 0; omega
  | 0, _, 2, _ => change ((v + e * 8) * 1) / 4096 % 8 = 0; omega
  | 0, _, 3, _ => change ((v + e * 8) * 1) / 262144 % 8 = 0; omega
  | 0, _, 4, _ => change ((v + e * 8) * 1) / 16777216 % 8 = 0; omega
  | 0, _, 5, _ => change ((v + e * 8) * 1) / 1073741824 % 8 = 0; omega
  | 1, _, 0, _ => change ((v + e * 8) * 64) / 1 % 8 = 0; omega
  | 1, _, 1, _ => change ((v + e * 8) * 64) / 64 % 8 = v; omega
  | 1, _, 2, _ => change ((v + e * 8) * 64) / 4096 % 8 = 0; omega
  | 1, _, 3, _ => change ((v + e * 8) * 64) / 262144 % 8 = 0; omega
  | 1, _, 4, _ => change ((v + e * 8) * 64) / 16777216 % 8 = 0; omega
  | 1, _, 5, _ => change ((v + e * 8) * 64) / 1073741824 % 8 = 0; omega
  | 2, _, 0, _ => change ((v + e * 8) * 4096) / 1 % 8 = 0; omega
  | 2, _, 1, _ => change ((v + e * 8) * 4096) / 64 % 8 = 0; omega
  | 2, _, 2, _ => change ((v + e * 8) * 4096) / 4096 % 8 = v; omega
  | 2, _, 3, _ => change ((v + e * 8) * 4096) / 262144 % 8 = 0; omega
  | 2, _, 4, _ => change ((v + e * 8) * 4096) / 16777216 % 8 = 0; omega
  | 2, _, 5, _ => change ((v + e * 8) * 4096) / 1073741824 % 8 = 0; omega
  | 3, _, 0, _ => change ((v + e * 8) * 262144) / 1 % 8 = 0; omega
  | 3, _, 1, _ => change ((v + e * 8) * 262144) / 64 % 8 = 0; omega
  | 3, _, 2, _ => change ((v + e * 8) * 262144) / 4096 % 8 = 0; omega
  | 3, _, 3, _ => change ((v + e * 8) * 262144) / 262144 % 8 = v; omega
  | 3, _, 4, _ => change ((v + e * 8) * 262144) / 16777216 % 8 = 0; omega
  | 3, _, 5, _ => change ((v + e * 8) * 262144) / 1073741824 % 8 = 0; omega
  | 4, _, 0, _ => change ((v + e * 8) * 16777216) / 1 % 8 = 0; omega
  | 4, _, 1, _ => change ((v + e * 8) * 16777216) / 64 % 8 = 0; omega
  | 4, _, 2, _ => change ((v + e * 8) * 16777216) / 4096 % 8 = 0; omega
  | 4, _, 3, _ => change ((v + e * 8) * 16777216) / 262144 % 8 = 0; omega
  | 4, _, 4, _ => change ((v + e * 8) * 16777216) / 16777216 % 8 = v; omega
  | 4, _, 5, _ => change ((v + e * 8) * 16777216) / 1073741824 % 8 = 0; omega
  | 5, _, 0, _ => change ((v + e * 8) * 1073741824) / 1 % 8 = 0; omega
  | 5, _, 1, _ => change ((v + e * 8) * 1073741824) / 64 % 8 = 0; omega
  | 5, _, 2, _ => change ((v + e * 8) * 1073741824) / 4096 % 8 = 0; omega
  | 5, _, 3, _ => change ((v + e * 8) * 1073741824) / 262144 % 8 = 0; omega
  | 5, _, 4, _ => change ((v + e * 8) * 1073741824) / 16777216 % 8 = 0; omega
  | 5, _, 5, _ => change ((v + e * 8) * 1073741824) / 1073741824 % 8 = v; omega

private theorem cellBits_rowZ (u v e k : Nat) (hu : u < 6) (hv : v < 6) (he : e < 6) (hk : k < 6) :
    rowZ (cellBits u v e) k = if u = k then e else 0 := by
  unfold rowZ
  rw [cellBits_eq hv he, Nat.shiftRight_eq_div_pow, show (7 : Nat) = 2 ^ 3 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod]
  match u, hu, k, hk with
  | 0, _, 0, _ => change ((v + e * 8) * 1) / 8 % 8 = e; omega
  | 0, _, 1, _ => change ((v + e * 8) * 1) / 512 % 8 = 0; omega
  | 0, _, 2, _ => change ((v + e * 8) * 1) / 32768 % 8 = 0; omega
  | 0, _, 3, _ => change ((v + e * 8) * 1) / 2097152 % 8 = 0; omega
  | 0, _, 4, _ => change ((v + e * 8) * 1) / 134217728 % 8 = 0; omega
  | 0, _, 5, _ => change ((v + e * 8) * 1) / 8589934592 % 8 = 0; omega
  | 1, _, 0, _ => change ((v + e * 8) * 64) / 8 % 8 = 0; omega
  | 1, _, 1, _ => change ((v + e * 8) * 64) / 512 % 8 = e; omega
  | 1, _, 2, _ => change ((v + e * 8) * 64) / 32768 % 8 = 0; omega
  | 1, _, 3, _ => change ((v + e * 8) * 64) / 2097152 % 8 = 0; omega
  | 1, _, 4, _ => change ((v + e * 8) * 64) / 134217728 % 8 = 0; omega
  | 1, _, 5, _ => change ((v + e * 8) * 64) / 8589934592 % 8 = 0; omega
  | 2, _, 0, _ => change ((v + e * 8) * 4096) / 8 % 8 = 0; omega
  | 2, _, 1, _ => change ((v + e * 8) * 4096) / 512 % 8 = 0; omega
  | 2, _, 2, _ => change ((v + e * 8) * 4096) / 32768 % 8 = e; omega
  | 2, _, 3, _ => change ((v + e * 8) * 4096) / 2097152 % 8 = 0; omega
  | 2, _, 4, _ => change ((v + e * 8) * 4096) / 134217728 % 8 = 0; omega
  | 2, _, 5, _ => change ((v + e * 8) * 4096) / 8589934592 % 8 = 0; omega
  | 3, _, 0, _ => change ((v + e * 8) * 262144) / 8 % 8 = 0; omega
  | 3, _, 1, _ => change ((v + e * 8) * 262144) / 512 % 8 = 0; omega
  | 3, _, 2, _ => change ((v + e * 8) * 262144) / 32768 % 8 = 0; omega
  | 3, _, 3, _ => change ((v + e * 8) * 262144) / 2097152 % 8 = e; omega
  | 3, _, 4, _ => change ((v + e * 8) * 262144) / 134217728 % 8 = 0; omega
  | 3, _, 5, _ => change ((v + e * 8) * 262144) / 8589934592 % 8 = 0; omega
  | 4, _, 0, _ => change ((v + e * 8) * 16777216) / 8 % 8 = 0; omega
  | 4, _, 1, _ => change ((v + e * 8) * 16777216) / 512 % 8 = 0; omega
  | 4, _, 2, _ => change ((v + e * 8) * 16777216) / 32768 % 8 = 0; omega
  | 4, _, 3, _ => change ((v + e * 8) * 16777216) / 2097152 % 8 = 0; omega
  | 4, _, 4, _ => change ((v + e * 8) * 16777216) / 134217728 % 8 = e; omega
  | 4, _, 5, _ => change ((v + e * 8) * 16777216) / 8589934592 % 8 = 0; omega
  | 5, _, 0, _ => change ((v + e * 8) * 1073741824) / 8 % 8 = 0; omega
  | 5, _, 1, _ => change ((v + e * 8) * 1073741824) / 512 % 8 = 0; omega
  | 5, _, 2, _ => change ((v + e * 8) * 1073741824) / 32768 % 8 = 0; omega
  | 5, _, 3, _ => change ((v + e * 8) * 1073741824) / 2097152 % 8 = 0; omega
  | 5, _, 4, _ => change ((v + e * 8) * 1073741824) / 134217728 % 8 = 0; omega
  | 5, _, 5, _ => change ((v + e * 8) * 1073741824) / 8589934592 % 8 = e; omega

set_option maxRecDepth 8192 in
theorem symM_packSym (m : Nat) (x y z : Nat → Nat)
    (hm : m < 6) (hx : ∀ i, i < 6 → x i < 6)
    (hy : ∀ i, i < 6 → y i < 6) (hz : ∀ i, i < 6 → z i < 6) :
    symM (packSym m x y z) = m := by
  unfold symM
  rw [packSym_eq hm hx hy hz, show (7 : Nat) = 2 ^ 3 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  change _ % 8 = m; omega

set_option maxRecDepth 8192 in
theorem symX_packSym (m : Nat) (x y z : Nat → Nat)
    (hm : m < 6) (hx : ∀ i, i < 6 → x i < 6)
    (hy : ∀ i, i < 6 → y i < 6) (hz : ∀ i, i < 6 → z i < 6) (i : Nat) (hi : i < 6) :
    symX (packSym m x y z) i = x i := by
  have hpx := packPerm6_lt x hx; rw [show (1 <<< 18 : Nat) = 262144 by decide] at hpx
  have hget := packPerm6_get hx i hi
  rw [Nat.shiftRight_eq_div_pow, show (7 : Nat) = 2 ^ 3 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod] at hget
  unfold symX
  rw [packSym_eq hm hx hy hz, Nat.shiftRight_eq_div_pow, show (7 : Nat) = 2 ^ 3 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod]
  match i, hi with
  | 0, _ => change _ / 8 % 8 = x 0; change _ / 1 % 8 = x 0 at hget; omega
  | 1, _ => change _ / 64 % 8 = x 1; change _ / 8 % 8 = x 1 at hget; omega
  | 2, _ => change _ / 512 % 8 = x 2; change _ / 64 % 8 = x 2 at hget; omega
  | 3, _ => change _ / 4096 % 8 = x 3; change _ / 512 % 8 = x 3 at hget; omega
  | 4, _ => change _ / 32768 % 8 = x 4; change _ / 4096 % 8 = x 4 at hget; omega
  | 5, _ => change _ / 262144 % 8 = x 5; change _ / 32768 % 8 = x 5 at hget; omega

set_option maxRecDepth 8192 in
theorem symY_packSym (m : Nat) (x y z : Nat → Nat)
    (hm : m < 6) (hx : ∀ i, i < 6 → x i < 6)
    (hy : ∀ i, i < 6 → y i < 6) (hz : ∀ i, i < 6 → z i < 6) (i : Nat) (hi : i < 6) :
    symY (packSym m x y z) i = y i := by
  have hpx := packPerm6_lt x hx; have hpy := packPerm6_lt y hy
  rw [show (1 <<< 18 : Nat) = 262144 by decide] at hpx hpy
  have hget := packPerm6_get hy i hi
  rw [Nat.shiftRight_eq_div_pow, show (7 : Nat) = 2 ^ 3 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod] at hget
  unfold symY
  rw [packSym_eq hm hx hy hz, Nat.shiftRight_eq_div_pow, show (7 : Nat) = 2 ^ 3 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod]
  match i, hi with
  | 0, _ => change _ / 2097152 % 8 = y 0; change _ / 1 % 8 = y 0 at hget; omega
  | 1, _ => change _ / 16777216 % 8 = y 1; change _ / 8 % 8 = y 1 at hget; omega
  | 2, _ => change _ / 134217728 % 8 = y 2; change _ / 64 % 8 = y 2 at hget; omega
  | 3, _ => change _ / 1073741824 % 8 = y 3; change _ / 512 % 8 = y 3 at hget; omega
  | 4, _ => change _ / 8589934592 % 8 = y 4; change _ / 4096 % 8 = y 4 at hget; omega
  | 5, _ => change _ / 68719476736 % 8 = y 5; change _ / 32768 % 8 = y 5 at hget; omega

set_option maxRecDepth 8192 in
theorem symZ_packSym (m : Nat) (x y z : Nat → Nat)
    (hm : m < 6) (hx : ∀ i, i < 6 → x i < 6)
    (hy : ∀ i, i < 6 → y i < 6) (hz : ∀ i, i < 6 → z i < 6) (i : Nat) (hi : i < 6) :
    symZ (packSym m x y z) i = z i := by
  have hpx := packPerm6_lt x hx; have hpy := packPerm6_lt y hy; have hpz := packPerm6_lt z hz
  rw [show (1 <<< 18 : Nat) = 262144 by decide] at hpx hpy hpz
  have hget := packPerm6_get hz i hi
  rw [Nat.shiftRight_eq_div_pow, show (7 : Nat) = 2 ^ 3 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod] at hget
  unfold symZ
  rw [packSym_eq hm hx hy hz, Nat.shiftRight_eq_div_pow, show (7 : Nat) = 2 ^ 3 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod]
  match i, hi with
  | 0, _ => change _ / 549755813888 % 8 = z 0; change _ / 1 % 8 = z 0 at hget; omega
  | 1, _ => change _ / 4398046511104 % 8 = z 1; change _ / 8 % 8 = z 1 at hget; omega
  | 2, _ => change _ / 35184372088832 % 8 = z 2; change _ / 64 % 8 = z 2 at hget; omega
  | 3, _ => change _ / 281474976710656 % 8 = z 3; change _ / 512 % 8 = z 3 at hget; omega
  | 4, _ => change _ / 2251799813685248 % 8 = z 4; change _ / 4096 % 8 = z 4 at hget; omega
  | 5, _ => change _ / 18014398509481984 % 8 = z 5; change _ / 32768 % 8 = z 5 at hget; omega

set_option maxRecDepth 8192 in
theorem validSym_packSym (m : Nat) (x y z : Nat → Nat)
    (hm : m < 6) (hx : isPerm6 x = true) (hy : isPerm6 y = true) (hz : isPerm6 z = true) :
    validSym (packSym m x y z) = true := by
  have hxl := isPerm6_lt hx; have hyl := isPerm6_lt hy; have hzl := isPerm6_lt hz
  have px := packPerm6_lt x hxl; have py := packPerm6_lt y hyl; have pz := packPerm6_lt z hzl
  rw [show (1 <<< 18 : Nat) = 262144 by decide] at px py pz
  have hpe : ∀ f g, (∀ i, i < 6 → f i = g i) → isPerm6 f = isPerm6 g := fun f g h => by
    simp only [isPerm6, allLt6, allNe6,
      h 0 (by decide), h 1 (by decide), h 2 (by decide),
      h 3 (by decide), h 4 (by decide), h 5 (by decide)]
  simp only [validSym, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨⟨by rw [packSym_eq hm hxl hyl hzl, show (1 <<< 57 : Nat) = 144115188075855872 by decide]; omega,
    by rw [symM_packSym _ _ _ _ hm hxl hyl hzl]; exact hm⟩,
    by rw [hpe _ _ (symX_packSym _ _ _ _ hm hxl hyl hzl)]; exact hx⟩,
    by rw [hpe _ _ (symY_packSym _ _ _ _ hm hxl hyl hzl)]; exact hy⟩,
    by rw [hpe _ _ (symZ_packSym _ _ _ _ hm hxl hyl hzl)]; exact hz⟩

set_option maxRecDepth 8192 in
theorem validSym_parts {w : Nat} (hw : validSym w = true) :
    symM w < 6 ∧ isPerm6 (symX w) = true ∧ isPerm6 (symY w) = true ∧ isPerm6 (symZ w) = true := by
  simp only [validSym, Bool.and_eq_true, decide_eq_true_eq] at hw
  exact ⟨hw.1.1.1.2, hw.1.1.2, hw.1.2, hw.2⟩

set_option maxRecDepth 8192 in
theorem validSym_invSym {w : Nat} (hw : validSym w = true) : validSym (invSym w) = true := by
  obtain ⟨hm, hx, hy, hz⟩ := validSym_parts hw
  have ix := isPerm6_invPerm6 hx; have iy := isPerm6_invPerm6 hy; have iz := isPerm6_invPerm6 hz
  unfold invSym
  match symM w, hm with
  | 0, _ => exact validSym_packSym 0 _ _ _ (by decide) ix iy iz
  | 1, _ => exact validSym_packSym 1 _ _ _ (by decide) ix iz iy
  | 2, _ => exact validSym_packSym 2 _ _ _ (by decide) iy ix iz
  | 3, _ => exact validSym_packSym 4 _ _ _ (by decide) iz ix iy
  | 4, _ => exact validSym_packSym 3 _ _ _ (by decide) iy iz ix
  | 5, _ => exact validSym_packSym 5 _ _ _ (by decide) iz iy ix

set_option maxRecDepth 8192 in
theorem validSym_compSym {w2 w1 : Nat} (h2 : validSym w2 = true) (h1 : validSym w1 = true) :
    validSym (compSym w2 w1) = true := by
  obtain ⟨hm2, hx2, hy2, hz2⟩ := validSym_parts h2
  obtain ⟨hm1, hx1, hy1, hz1⟩ := validSym_parts h1
  have hmc : ∀ m2 m1, m2 < 6 → m1 < 6 → compAxis m2 m1 < 6 := fun m2 m1 hm2' hm1' => by
    unfold compAxis
    match m2, hm2', m1, hm1' with
    | 0, _, 0, _ | 0, _, 1, _ | 0, _, 2, _ | 0, _, 3, _ | 0, _, 4, _ | 0, _, 5, _
    | 1, _, 0, _ | 1, _, 1, _ | 1, _, 2, _ | 1, _, 3, _ | 1, _, 4, _ | 1, _, 5, _
    | 2, _, 0, _ | 2, _, 1, _ | 2, _, 2, _ | 2, _, 3, _ | 2, _, 4, _ | 2, _, 5, _
    | 3, _, 0, _ | 3, _, 1, _ | 3, _, 2, _ | 3, _, 3, _ | 3, _, 4, _ | 3, _, 5, _
    | 4, _, 0, _ | 4, _, 1, _ | 4, _, 2, _ | 4, _, 3, _ | 4, _, 4, _ | 4, _, 5, _
    | 5, _, 0, _ | 5, _, 1, _ | 5, _, 2, _ | 5, _, 3, _ | 5, _, 4, _ | 5, _, 5, _ => decide
  unfold compSym
  match symM w2, hm2 with
  | 0, _ => exact validSym_packSym _ _ _ _ (hmc 0 _ (by decide) hm1) (isPerm6_comp hx2 hx1) (isPerm6_comp hy2 hy1) (isPerm6_comp hz2 hz1)
  | 1, _ => exact validSym_packSym _ _ _ _ (hmc 1 _ (by decide) hm1) (isPerm6_comp hx2 hx1) (isPerm6_comp hy2 hz1) (isPerm6_comp hz2 hy1)
  | 2, _ => exact validSym_packSym _ _ _ _ (hmc 2 _ (by decide) hm1) (isPerm6_comp hx2 hy1) (isPerm6_comp hy2 hx1) (isPerm6_comp hz2 hz1)
  | 3, _ => exact validSym_packSym _ _ _ _ (hmc 3 _ (by decide) hm1) (isPerm6_comp hx2 hy1) (isPerm6_comp hy2 hz1) (isPerm6_comp hz2 hx1)
  | 4, _ => exact validSym_packSym _ _ _ _ (hmc 4 _ (by decide) hm1) (isPerm6_comp hx2 hz1) (isPerm6_comp hy2 hx1) (isPerm6_comp hz2 hy1)
  | 5, _ => exact validSym_packSym _ _ _ _ (hmc 5 _ (by decide) hm1) (isPerm6_comp hx2 hz1) (isPerm6_comp hy2 hy1) (isPerm6_comp hz2 hx1)

set_option maxRecDepth 8192 in
theorem renCell_lt {w a b d : Nat} (hw : validSym w = true) (ha : a < 6) (hb : b < 6) (hd : d < 6) :
    let t := renCell w a b d
    t.1 < 6 ∧ t.2.1 < 6 ∧ t.2.2 < 6 := by
  obtain ⟨hm, hx, hy, hz⟩ := validSym_parts hw
  unfold renCell
  match symM w, hm with
  | 0, _ | 1, _ => exact ⟨isPerm6_lt hx a ha, isPerm6_lt hy _ (by assumption), isPerm6_lt hz _ (by assumption)⟩
  | 2, _ | 3, _ => exact ⟨isPerm6_lt hx b hb, isPerm6_lt hy _ (by assumption), isPerm6_lt hz _ (by assumption)⟩
  | 4, _ | 5, _ => exact ⟨isPerm6_lt hx d hd, isPerm6_lt hy _ (by assumption), isPerm6_lt hz _ (by assumption)⟩

set_option maxRecDepth 8192 in
theorem renCell_invSym {w : Nat} (hw : validSym w = true) (a b d : Nat)
    (ha : a < 6) (hb : b < 6) (hd : d < 6) :
    let t := renCell w a b d
    renCell (invSym w) t.1 t.2.1 t.2.2 = (a, b, d) := by
  obtain ⟨hm, hx, hy, hz⟩ := validSym_parts hw
  have lx := invPerm6_left hx; have ly := invPerm6_left hy; have lz := invPerm6_left hz
  have ixl := isPerm6_lt (isPerm6_invPerm6 hx)
  have iyl := isPerm6_lt (isPerm6_invPerm6 hy)
  have izl := isPerm6_lt (isPerm6_invPerm6 hz)
  have rxl := isPerm6_lt hx; have ryl := isPerm6_lt hy; have rzl := isPerm6_lt hz
  unfold renCell invSym
  match symM w, hm with
  | 0, _ => simp only [axisN, symM_packSym 0 _ _ _ (by decide) ixl iyl izl,
      symX_packSym 0 _ _ _ (by decide) ixl iyl izl _ (rxl a ha),
      symY_packSym 0 _ _ _ (by decide) ixl iyl izl _ (ryl b hb),
      symZ_packSym 0 _ _ _ (by decide) ixl iyl izl _ (rzl d hd), lx a ha, ly b hb, lz d hd]
  | 1, _ => simp only [axisN, symM_packSym 1 _ _ _ (by decide) ixl izl iyl,
      symX_packSym 1 _ _ _ (by decide) ixl izl iyl _ (rxl a ha),
      symY_packSym 1 _ _ _ (by decide) ixl izl iyl _ (rzl b hb),
      symZ_packSym 1 _ _ _ (by decide) ixl izl iyl _ (ryl d hd), lx a ha, ly d hd, lz b hb]
  | 2, _ => simp only [axisN, symM_packSym 2 _ _ _ (by decide) iyl ixl izl,
      symX_packSym 2 _ _ _ (by decide) iyl ixl izl _ (ryl a ha),
      symY_packSym 2 _ _ _ (by decide) iyl ixl izl _ (rxl b hb),
      symZ_packSym 2 _ _ _ (by decide) iyl ixl izl _ (rzl d hd), lx b hb, ly a ha, lz d hd]
  | 3, _ => simp only [axisN, symM_packSym 4 _ _ _ (by decide) izl ixl iyl,
      symX_packSym 4 _ _ _ (by decide) izl ixl iyl _ (rzl a ha),
      symY_packSym 4 _ _ _ (by decide) izl ixl iyl _ (rxl b hb),
      symZ_packSym 4 _ _ _ (by decide) izl ixl iyl _ (ryl d hd), lx b hb, ly d hd, lz a ha]
  | 4, _ => simp only [axisN, symM_packSym 3 _ _ _ (by decide) iyl izl ixl,
      symX_packSym 3 _ _ _ (by decide) iyl izl ixl _ (ryl a ha),
      symY_packSym 3 _ _ _ (by decide) iyl izl ixl _ (rzl b hb),
      symZ_packSym 3 _ _ _ (by decide) iyl izl ixl _ (rxl d hd), lx d hd, ly a ha, lz b hb]
  | 5, _ => simp only [axisN, symM_packSym 5 _ _ _ (by decide) izl iyl ixl,
      symX_packSym 5 _ _ _ (by decide) izl iyl ixl _ (rzl a ha),
      symY_packSym 5 _ _ _ (by decide) izl iyl ixl _ (ryl b hb),
      symZ_packSym 5 _ _ _ (by decide) izl iyl ixl _ (rxl d hd), lx d hd, ly b hb, lz a ha]

set_option maxRecDepth 8192 in
theorem renCell_compSym {w2 w1 : Nat} (h2 : validSym w2 = true) (h1 : validSym w1 = true)
    (a b d : Nat) (ha : a < 6) (hb : b < 6) (hd : d < 6) :
    let t := renCell w1 a b d
    renCell (compSym w2 w1) a b d = renCell w2 t.1 t.2.1 t.2.2 := by
  obtain ⟨hm2, hx2, hy2, hz2⟩ := validSym_parts h2
  obtain ⟨hm1, hx1, hy1, hz1⟩ := validSym_parts h1
  have hcm : ∀ m2 m1, m2 < 6 → m1 < 6 → compAxis m2 m1 < 6 := fun m2 m1 hm2' hm1' => by
    unfold compAxis
    match m2, hm2', m1, hm1' with
    | 0, _, 0, _ | 0, _, 1, _ | 0, _, 2, _ | 0, _, 3, _ | 0, _, 4, _ | 0, _, 5, _
    | 1, _, 0, _ | 1, _, 1, _ | 1, _, 2, _ | 1, _, 3, _ | 1, _, 4, _ | 1, _, 5, _
    | 2, _, 0, _ | 2, _, 1, _ | 2, _, 2, _ | 2, _, 3, _ | 2, _, 4, _ | 2, _, 5, _
    | 3, _, 0, _ | 3, _, 1, _ | 3, _, 2, _ | 3, _, 3, _ | 3, _, 4, _ | 3, _, 5, _
    | 4, _, 0, _ | 4, _, 1, _ | 4, _, 2, _ | 4, _, 3, _ | 4, _, 4, _ | 4, _, 5, _
    | 5, _, 0, _ | 5, _, 1, _ | 5, _, 2, _ | 5, _, 3, _ | 5, _, 4, _ | 5, _, 5, _ => decide
  have hcomp_step : ∀ (cm : Nat) (hcm' : cm < 6) (fx fy fz : Nat → Nat),
      (∀ i, i < 6 → fx i < 6) → (∀ i, i < 6 → fy i < 6) → (∀ i, i < 6 → fz i < 6) →
      renCell (packSym cm fx fy fz) a b d =
        let (r0, r1, r2) := axisN cm a b d
        (fx r0, fy r1, fz r2) := fun cm hcm' fx fy fz hfx hfy hfz => by
    unfold renCell
    simp only [symM_packSym cm fx fy fz hcm' hfx hfy hfz]
    match cm, hcm' with
    | 0, _ => simp only [axisN, symX_packSym 0 fx fy fz (by decide) hfx hfy hfz _ ha, symY_packSym 0 fx fy fz (by decide) hfx hfy hfz _ hb, symZ_packSym 0 fx fy fz (by decide) hfx hfy hfz _ hd]
    | 1, _ => simp only [axisN, symX_packSym 1 fx fy fz (by decide) hfx hfy hfz _ ha, symY_packSym 1 fx fy fz (by decide) hfx hfy hfz _ hd, symZ_packSym 1 fx fy fz (by decide) hfx hfy hfz _ hb]
    | 2, _ => simp only [axisN, symX_packSym 2 fx fy fz (by decide) hfx hfy hfz _ hb, symY_packSym 2 fx fy fz (by decide) hfx hfy hfz _ ha, symZ_packSym 2 fx fy fz (by decide) hfx hfy hfz _ hd]
    | 3, _ => simp only [axisN, symX_packSym 3 fx fy fz (by decide) hfx hfy hfz _ hb, symY_packSym 3 fx fy fz (by decide) hfx hfy hfz _ hd, symZ_packSym 3 fx fy fz (by decide) hfx hfy hfz _ ha]
    | 4, _ => simp only [axisN, symX_packSym 4 fx fy fz (by decide) hfx hfy hfz _ hd, symY_packSym 4 fx fy fz (by decide) hfx hfy hfz _ ha, symZ_packSym 4 fx fy fz (by decide) hfx hfy hfz _ hb]
    | 5, _ => simp only [axisN, symX_packSym 5 fx fy fz (by decide) hfx hfy hfz _ hd, symY_packSym 5 fx fy fz (by decide) hfx hfy hfz _ hb, symZ_packSym 5 fx fy fz (by decide) hfx hfy hfz _ ha]
  have hp_lt : ∀ k i, i < 6 → pickPerm (symX w1) (symY w1) (symZ w1) k i < 6 := fun k i hi => by
    cases k with
    | zero => exact isPerm6_lt hx1 i hi
    | succ k' => cases k' with
      | zero => exact isPerm6_lt hy1 i hi
      | succ _ => exact isPerm6_lt hz1 i hi
  unfold compSym
  dsimp only
  rw [hcomp_step _ (hcm _ _ hm2 hm1) _ _ _
    (fun i hi => isPerm6_lt hx2 _ (hp_lt _ i hi))
    (fun i hi => isPerm6_lt hy2 _ (hp_lt _ i hi))
    (fun i hi => isPerm6_lt hz2 _ (hp_lt _ i hi))]
  unfold renCell compAxis
  match symM w2, hm2, symM w1, hm1 with
  | 0, _, 0, _ | 0, _, 1, _ | 0, _, 2, _ | 0, _, 3, _ | 0, _, 4, _ | 0, _, 5, _
  | 1, _, 0, _ | 1, _, 1, _ | 1, _, 2, _ | 1, _, 3, _ | 1, _, 4, _ | 1, _, 5, _
  | 2, _, 0, _ | 2, _, 1, _ | 2, _, 2, _ | 2, _, 3, _ | 2, _, 4, _ | 2, _, 5, _
  | 3, _, 0, _ | 3, _, 1, _ | 3, _, 2, _ | 3, _, 3, _ | 3, _, 4, _ | 3, _, 5, _
  | 4, _, 0, _ | 4, _, 1, _ | 4, _, 2, _ | 4, _, 3, _ | 4, _, 4, _ | 4, _, 5, _
  | 5, _, 0, _ | 5, _, 1, _ | 5, _, 2, _ | 5, _, 3, _ | 5, _, 4, _ | 5, _, 5, _ =>
    simp only [axisN, pickPerm]

/-! ## 3. Matching (raw permutation-pair) predicate & `actCode` action laws -/

set_option maxRecDepth 8192 in
def isMatch (c : Nat) : Bool :=
  decide (c < (1 <<< 36)) && isPerm6 (rowY c) && isPerm6 (rowZ c)

set_option maxRecDepth 8192 in
theorem isMatch_of_validCode {c : Nat} (h : validCode c = true) : isMatch c = true := by
  simp only [validCode, isMatch, Bool.and_eq_true] at h ⊢
  exact ⟨⟨h.1.1.1.1.1.1.1.1, h.1.1.1.1.1.1.1.2⟩, h.1.1.1.1.1.1.2⟩

set_option maxRecDepth 8192 in
theorem isMatch_parts {c : Nat} (h : isMatch c = true) :
    c < (1 <<< 36) ∧ isPerm6 (rowY c) = true ∧ isPerm6 (rowZ c) = true := by
  simp only [isMatch, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

set_option maxRecDepth 8192 in
theorem code_ext {c1 c2 : Nat} (h1 : c1 < (1 <<< 36)) (h2 : c2 < (1 <<< 36))
    (hy : ∀ i, i < 6 → rowY c1 i = rowY c2 i) (hz : ∀ i, i < 6 → rowZ c1 i = rowZ c2 i) :
    c1 = c2 := by
  have := hy 0 (by decide); have := hy 1 (by decide); have := hy 2 (by decide)
  have := hy 3 (by decide); have := hy 4 (by decide); have := hy 5 (by decide)
  have := hz 0 (by decide); have := hz 1 (by decide); have := hz 2 (by decide)
  have := hz 3 (by decide); have := hz 4 (by decide); have := hz 5 (by decide)
  have hd : ∀ c i, i < 6 → (c / 64 ^ i) % 64 = rowY c i + 8 * rowZ c i := fun c i hi => by
    unfold rowY rowZ
    rw [Nat.shiftRight_add, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
        show (7 : Nat) = 2 ^ 3 - 1 by decide,
        show 64 ^ i = 2 ^ (6 * i) by rw [show (64 : Nat) = 2 ^ 6 by decide, ← Nat.pow_mul]]
    simp only [Nat.and_two_pow_sub_one_eq_mod]
    set q := c / 2 ^ (6 * i)
    rw [show (2 : Nat) ^ 3 = 8 by decide]
    have hq1 : q / 8 % 8 = (q % 64) / 8 := by omega
    have hq2 : q % 8 = (q % 64) % 8 := by omega
    rw [hq1, hq2]; omega
  have h1' : c1 < 2 ^ 36 := by rwa [show (1 <<< 36 : Nat) = 2 ^ 36 by decide] at h1
  have h2' : c2 < 2 ^ 36 := by rwa [show (1 <<< 36 : Nat) = 2 ^ 36 by decide] at h2
  have e : ∀ i, i < 6 → (c1 / 64 ^ i) % 64 = (c2 / 64 ^ i) % 64 := fun i hi => by
    rw [hd c1 i hi, hd c2 i hi, hy i hi, hz i hi]
  have e0 := e 0 (by decide); have e1 := e 1 (by decide); have e2 := e 2 (by decide)
  have e3 := e 3 (by decide); have e4 := e 4 (by decide); have e5 := e 5 (by decide)
  change c1 / 1 % 64 = c2 / 1 % 64 at e0
  change c1 / 64 % 64 = c2 / 64 % 64 at e1
  change c1 / 4096 % 64 = c2 / 4096 % 64 at e2
  change c1 / 262144 % 64 = c2 / 262144 % 64 at e3
  change c1 / 16777216 % 64 = c2 / 16777216 % 64 at e4
  change c1 / 1073741824 % 64 = c2 / 1073741824 % 64 at e5
  rw [show (2 : Nat) ^ 36 = 68719476736 by decide] at h1' h2'
  omega

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem cellInRow_actCode {w c : Nat} (hw : validSym w = true) (hc : isMatch c = true) (a b d : Nat) :
    cellInRow (actCode w c) a b d = true ↔
      ∃ i, i < 6 ∧ renCell w i (rowY c i) (rowZ c i) = (a, b, d) := by
  obtain ⟨hm, hx, hy, hz⟩ := validSym_parts hw
  obtain ⟨hclt, hpy, hpz⟩ := isMatch_parts hc
  have hlt_r : ∀ i, i < 6 →
      let t := renCell w i (rowY c i) (rowZ c i)
      t.1 < 6 ∧ t.2.1 < 6 ∧ t.2.2 < 6 := fun i hi =>
    renCell_lt hw hi (isPerm6_lt hpy i hi) (isPerm6_lt hpz i hi)
  have hfst_inj : ∀ i j, i < 6 → j < 6 →
      (renCell w i (rowY c i) (rowZ c i)).1 = (renCell w j (rowY c j) (rowZ c j)).1 → i = j := by
    intro i j hi hj heq; unfold renCell at heq
    match hmw : symM w, hm with
    | 0, _ | 1, _ => simp only [hmw, axisN] at heq; exact isPerm6_inj hx i j hi hj heq
    | 2, _ | 3, _ => simp only [hmw, axisN] at heq; exact isPerm6_inj hpy i j hi hj (isPerm6_inj hx _ _ (isPerm6_lt hpy i hi) (isPerm6_lt hpy j hj) heq)
    | 4, _ | 5, _ => simp only [hmw, axisN] at heq; exact isPerm6_inj hpz i j hi hj (isPerm6_inj hx _ _ (isPerm6_lt hpz i hi) (isPerm6_lt hpz j hj) heq)
  have hcb_get : ∀ u v e k, u < 6 → v < 6 → e < 6 → k < 6 →
      (rowY (cellBits u v e) k = if u = k then v else 0) ∧
      (rowZ (cellBits u v e) k = if u = k then e else 0) :=
    fun u v e k hu hv he hk => ⟨cellBits_rowY u v e k hu hv he hk, cellBits_rowZ u v e k hu hv he hk⟩
  have hrowY_or : ∀ u v k, rowY (u ||| v) k = rowY u k ||| rowY v k := fun u v k => by
    unfold rowY; rw [Nat.shiftRight_or_distrib, Nat.and_or_distrib_right]
  have hrowZ_or : ∀ u v k, rowZ (u ||| v) k = rowZ u k ||| rowZ v k := fun u v k => by
    unfold rowZ; rw [Nat.shiftRight_or_distrib, Nat.and_or_distrib_right]
  have hread_i : ∀ i, i < 6 →
      let t := renCell w i (rowY c i) (rowZ c i)
      rowY (actCode w c) t.1 = t.2.1 ∧ rowZ (actCode w c) t.1 = t.2.2 := by
    intro i hi
    let t := renCell w i (rowY c i) (rowZ c i)
    have hneq : ∀ j, j < 6 → j ≠ i → (renCell w j (rowY c j) (rowZ c j)).1 ≠ t.1 :=
      fun j hj hne he => hne (hfst_inj j i hj hi he)
    have hbit : ∀ j, j < 6 →
        let u := renCell w j (rowY c j) (rowZ c j)
        rowY (cellBits u.1 u.2.1 u.2.2) t.1 = (if j = i then t.2.1 else 0) ∧
        rowZ (cellBits u.1 u.2.1 u.2.2) t.1 = (if j = i then t.2.2 else 0) := by
      intro j hj
      have ⟨hu1, hu2, hu3⟩ := hlt_r j hj
      have ⟨hyg, hzg⟩ := hcb_get _ _ _ t.1 hu1 hu2 hu3 (hlt_r i hi).1
      by_cases hji : j = i
      · subst hji; simp [hyg, hzg, t]
      · simp [hji, hneq j hj hji, hyg, hzg]
    have hact_eq : actCode w c =
        cellBits (renCell w 0 (rowY c 0) (rowZ c 0)).1 (renCell w 0 (rowY c 0) (rowZ c 0)).2.1 (renCell w 0 (rowY c 0) (rowZ c 0)).2.2 |||
        cellBits (renCell w 1 (rowY c 1) (rowZ c 1)).1 (renCell w 1 (rowY c 1) (rowZ c 1)).2.1 (renCell w 1 (rowY c 1) (rowZ c 1)).2.2 |||
        cellBits (renCell w 2 (rowY c 2) (rowZ c 2)).1 (renCell w 2 (rowY c 2) (rowZ c 2)).2.1 (renCell w 2 (rowY c 2) (rowZ c 2)).2.2 |||
        cellBits (renCell w 3 (rowY c 3) (rowZ c 3)).1 (renCell w 3 (rowY c 3) (rowZ c 3)).2.1 (renCell w 3 (rowY c 3) (rowZ c 3)).2.2 |||
        cellBits (renCell w 4 (rowY c 4) (rowZ c 4)).1 (renCell w 4 (rowY c 4) (rowZ c 4)).2.1 (renCell w 4 (rowY c 4) (rowZ c 4)).2.2 |||
        cellBits (renCell w 5 (rowY c 5) (rowZ c 5)).1 (renCell w 5 (rowY c 5) (rowZ c 5)).2.1 (renCell w 5 (rowY c 5) (rowZ c 5)).2.2 := rfl
    dsimp only [t]
    rw [hact_eq]
    have hy_all : rowY (
        cellBits (renCell w 0 (rowY c 0) (rowZ c 0)).1 (renCell w 0 (rowY c 0) (rowZ c 0)).2.1 (renCell w 0 (rowY c 0) (rowZ c 0)).2.2 |||
        cellBits (renCell w 1 (rowY c 1) (rowZ c 1)).1 (renCell w 1 (rowY c 1) (rowZ c 1)).2.1 (renCell w 1 (rowY c 1) (rowZ c 1)).2.2 |||
        cellBits (renCell w 2 (rowY c 2) (rowZ c 2)).1 (renCell w 2 (rowY c 2) (rowZ c 2)).2.1 (renCell w 2 (rowY c 2) (rowZ c 2)).2.2 |||
        cellBits (renCell w 3 (rowY c 3) (rowZ c 3)).1 (renCell w 3 (rowY c 3) (rowZ c 3)).2.1 (renCell w 3 (rowY c 3) (rowZ c 3)).2.2 |||
        cellBits (renCell w 4 (rowY c 4) (rowZ c 4)).1 (renCell w 4 (rowY c 4) (rowZ c 4)).2.1 (renCell w 4 (rowY c 4) (rowZ c 4)).2.2 |||
        cellBits (renCell w 5 (rowY c 5) (rowZ c 5)).1 (renCell w 5 (rowY c 5) (rowZ c 5)).2.1 (renCell w 5 (rowY c 5) (rowZ c 5)).2.2) t.1 =
        (if 0 = i then t.2.1 else 0) ||| (if 1 = i then t.2.1 else 0) ||| (if 2 = i then t.2.1 else 0) |||
        (if 3 = i then t.2.1 else 0) ||| (if 4 = i then t.2.1 else 0) ||| (if 5 = i then t.2.1 else 0) := by
      simp only [hrowY_or, (hbit 0 (by decide)).1, (hbit 1 (by decide)).1, (hbit 2 (by decide)).1,
                 (hbit 3 (by decide)).1, (hbit 4 (by decide)).1, (hbit 5 (by decide)).1]
    have hz_all : rowZ (
        cellBits (renCell w 0 (rowY c 0) (rowZ c 0)).1 (renCell w 0 (rowY c 0) (rowZ c 0)).2.1 (renCell w 0 (rowY c 0) (rowZ c 0)).2.2 |||
        cellBits (renCell w 1 (rowY c 1) (rowZ c 1)).1 (renCell w 1 (rowY c 1) (rowZ c 1)).2.1 (renCell w 1 (rowY c 1) (rowZ c 1)).2.2 |||
        cellBits (renCell w 2 (rowY c 2) (rowZ c 2)).1 (renCell w 2 (rowY c 2) (rowZ c 2)).2.1 (renCell w 2 (rowY c 2) (rowZ c 2)).2.2 |||
        cellBits (renCell w 3 (rowY c 3) (rowZ c 3)).1 (renCell w 3 (rowY c 3) (rowZ c 3)).2.1 (renCell w 3 (rowY c 3) (rowZ c 3)).2.2 |||
        cellBits (renCell w 4 (rowY c 4) (rowZ c 4)).1 (renCell w 4 (rowY c 4) (rowZ c 4)).2.1 (renCell w 4 (rowY c 4) (rowZ c 4)).2.2 |||
        cellBits (renCell w 5 (rowY c 5) (rowZ c 5)).1 (renCell w 5 (rowY c 5) (rowZ c 5)).2.1 (renCell w 5 (rowY c 5) (rowZ c 5)).2.2) t.1 =
        (if 0 = i then t.2.2 else 0) ||| (if 1 = i then t.2.2 else 0) ||| (if 2 = i then t.2.2 else 0) |||
        (if 3 = i then t.2.2 else 0) ||| (if 4 = i then t.2.2 else 0) ||| (if 5 = i then t.2.2 else 0) := by
      simp only [hrowZ_or, (hbit 0 (by decide)).2, (hbit 1 (by decide)).2, (hbit 2 (by decide)).2,
                 (hbit 3 (by decide)).2, (hbit 4 (by decide)).2, (hbit 5 (by decide)).2]
    change rowY _ t.1 = t.2.1 ∧ rowZ _ t.1 = t.2.2
    rw [hy_all, hz_all]
    have hi_c : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
    rcases hi_c with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Nat.or_zero, Nat.zero_or]
  constructor
  · intro hin
    simp only [cellInRow, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hin
    have hcover : ∃ i, i < 6 ∧ (renCell w i (rowY c i) (rowZ c i)).1 = a := by
      let g : Fin 6 → Fin 6 := fun i => ⟨(renCell w i.val (rowY c i.val) (rowZ c i.val)).1, (hlt_r i.val i.isLt).1⟩
      have hgi : Function.Injective g := fun x y e =>
        Fin.ext (hfst_inj x.val y.val x.isLt y.isLt (congrArg Fin.val e))
      obtain ⟨k, hk⟩ := Finite.injective_iff_surjective.mp hgi ⟨a, hin.1.1⟩
      exact ⟨k.val, k.isLt, congrArg Fin.val hk⟩
    rcases hcover with ⟨i, hi, ea⟩
    have ⟨ey, ez⟩ := hread_i i hi
    rw [ea] at ey ez
    exact ⟨i, hi, Prod.ext ea (Prod.ext (ey.symm.trans hin.1.2) (ez.symm.trans hin.2))⟩
  · rintro ⟨i, hi, heq⟩
    have ⟨ey, ez⟩ := hread_i i hi
    have ⟨ha, _, _⟩ := hlt_r i hi
    rcases Prod.mk.inj heq with ⟨ea, ebd⟩; rcases Prod.mk.inj ebd with ⟨eb, ed⟩
    simp only [cellInRow, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    exact ⟨⟨ea ▸ ha, ea ▸ eb ▸ ey⟩, ea ▸ ed ▸ ez⟩

set_option maxRecDepth 8192 in
theorem isMatch_actCode {w c : Nat} (hw : validSym w = true) (hc : isMatch c = true) :
    isMatch (actCode w c) = true := by
  obtain ⟨hm, hx, hy, hz⟩ := validSym_parts hw
  obtain ⟨_, hpy, hpz⟩ := isMatch_parts hc
  have hcb_lt : ∀ i, i < 6 →
      let t := renCell w i (rowY c i) (rowZ c i)
      cellBits t.1 t.2.1 t.2.2 < 2 ^ 36 := fun i hi => by
    have ⟨ha, hb, hd⟩ := renCell_lt hw hi (isPerm6_lt hpy i hi) (isPerm6_lt hpz i hi)
    dsimp only
    rw [cellBits_eq hb hd, show (2 : Nat) ^ 36 = 68719476736 by decide]
    match (renCell w i (rowY c i) (rowZ c i)).1, ha with
    | 0, _ => change (_ * 1) < 68719476736; omega
    | 1, _ => change (_ * 64) < 68719476736; omega
    | 2, _ => change (_ * 4096) < 68719476736; omega
    | 3, _ => change (_ * 262144) < 68719476736; omega
    | 4, _ => change (_ * 16777216) < 68719476736; omega
    | 5, _ => change (_ * 1073741824) < 68719476736; omega
  have hlt : actCode w c < (1 <<< 36) := by
    rw [show (1 <<< 36 : Nat) = 2 ^ 36 by decide]
    unfold actCode
    exact or_lt_two_pow
      (or_lt_two_pow
        (or_lt_two_pow
          (or_lt_two_pow
            (or_lt_two_pow (hcb_lt 0 (by decide)) (hcb_lt 1 (by decide)))
            (hcb_lt 2 (by decide)))
          (hcb_lt 3 (by decide)))
        (hcb_lt 4 (by decide)))
      (hcb_lt 5 (by decide))
  have hci := cellInRow_actCode hw hc
  have hval_lt : ∀ i, i < 6 → rowY (actCode w c) i < 6 ∧ rowZ (actCode w c) i < 6 := by
    intro i hi
    have hmem : cellInRow (actCode w c) i (rowY (actCode w c) i) (rowZ (actCode w c) i) = true := by
      simp [cellInRow, hi]
    obtain ⟨k, hk, heq⟩ := (hci _ _ _).mp hmem
    have ⟨_, hb, hd⟩ := renCell_lt hw hk (isPerm6_lt hpy k hk) (isPerm6_lt hpz k hk)
    rcases Prod.mk.inj heq with ⟨_, ebd⟩; rcases Prod.mk.inj ebd with ⟨eb, ed⟩
    exact ⟨eb ▸ hb, ed ▸ hd⟩
  have hsurj_y : ∀ v, v < 6 → ∃ j, j < 6 ∧ rowY (actCode w c) j = v := by
    intro v hv
    let t := invPerm6 (symY w) v; have ht : t < 6 := invPerm6_lt v; have hpt := invPerm6_right hy v hv
    have ⟨i, hi, hvy⟩ : ∃ i, i < 6 ∧ (renCell w i (rowY c i) (rowZ c i)).2.1 = v := by
      match hmw : symM w, hm with
      | 0, _ | 5, _ => exact ⟨invPerm6 (rowY c) t, invPerm6_lt t, by unfold renCell; simp only [hmw, axisN]; rw [invPerm6_right hpy t ht, hpt]⟩
      | 1, _ | 3, _ => exact ⟨invPerm6 (rowZ c) t, invPerm6_lt t, by unfold renCell; simp only [hmw, axisN]; rw [invPerm6_right hpz t ht, hpt]⟩
      | 2, _ | 4, _ => exact ⟨t, ht, by unfold renCell; simp only [hmw, axisN]; exact hpt⟩
    have hm' := (hci _ _ _).mpr ⟨i, hi, rfl⟩
    simp only [cellInRow, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hm'
    exact ⟨_, hm'.1.1, hm'.1.2.trans hvy⟩
  have hsurj_z : ∀ v, v < 6 → ∃ j, j < 6 ∧ rowZ (actCode w c) j = v := by
    intro v hv
    let t := invPerm6 (symZ w) v; have ht : t < 6 := invPerm6_lt v; have hpt := invPerm6_right hz v hv
    have ⟨i, hi, hvz⟩ : ∃ i, i < 6 ∧ (renCell w i (rowY c i) (rowZ c i)).2.2 = v := by
      match hmw : symM w, hm with
      | 0, _ | 2, _ => exact ⟨invPerm6 (rowZ c) t, invPerm6_lt t, by unfold renCell; simp only [hmw, axisN]; rw [invPerm6_right hpz t ht, hpt]⟩
      | 1, _ | 4, _ => exact ⟨invPerm6 (rowY c) t, invPerm6_lt t, by unfold renCell; simp only [hmw, axisN]; rw [invPerm6_right hpy t ht, hpt]⟩
      | 3, _ | 5, _ => exact ⟨t, ht, by unfold renCell; simp only [hmw, axisN]; exact hpt⟩
    have hm' := (hci _ _ _).mpr ⟨i, hi, rfl⟩
    simp only [cellInRow, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hm'
    exact ⟨_, hm'.1.1, hm'.2.trans hvz⟩
  simp only [isMatch, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨hlt, isPerm6_of_surj (fun i hi => (hval_lt i hi).1) hsurj_y⟩,
    isPerm6_of_surj (fun i hi => (hval_lt i hi).2) hsurj_z⟩

set_option maxRecDepth 8192 in
theorem actCode_invSym {w c : Nat} (hw : validSym w = true) (hc : isMatch c = true) :
    actCode (invSym w) (actCode w c) = c := by
  have hiw := validSym_invSym hw
  have hmc1 := isMatch_actCode hw hc
  have hmc2 := isMatch_actCode hiw hmc1
  obtain ⟨hclt, hpy, hpz⟩ := isMatch_parts hc
  have hcell : ∀ i, i < 6 → cellInRow (actCode (invSym w) (actCode w c)) i (rowY c i) (rowZ c i) = true := by
    intro i hi
    have ht_in := (cellInRow_actCode hw hc _ _ _).mpr ⟨i, hi, rfl⟩
    simp only [cellInRow, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ht_in
    exact (cellInRow_actCode hiw hmc1 i (rowY c i) (rowZ c i)).mpr ⟨_, ht_in.1.1, by
      rw [ht_in.1.2, ht_in.2]
      exact renCell_invSym hw i (rowY c i) (rowZ c i) hi (isPerm6_lt hpy i hi) (isPerm6_lt hpz i hi)⟩
  exact code_ext (isMatch_parts hmc2).1 hclt
    (fun i hi => by have h := hcell i hi; simp [cellInRow] at h; exact h.1.2)
    (fun i hi => by have h := hcell i hi; simp [cellInRow] at h; exact h.2)

set_option maxRecDepth 8192 in
theorem actCode_compSym {w2 w1 c : Nat} (h2 : validSym w2 = true) (h1 : validSym w1 = true)
    (hc : isMatch c = true) :
    actCode (compSym w2 w1) c = actCode w2 (actCode w1 c) := by
  have h12 := validSym_compSym h2 h1
  have hm1 := isMatch_actCode h1 hc
  have hml := isMatch_actCode h12 hc
  have hmr := isMatch_actCode h2 hm1
  obtain ⟨_, hpy, hpz⟩ := isMatch_parts hc
  have hiff : ∀ a b d, cellInRow (actCode (compSym w2 w1) c) a b d = true ↔
      cellInRow (actCode w2 (actCode w1 c)) a b d = true := by
    intro a b d
    rw [cellInRow_actCode h12 hc, cellInRow_actCode h2 hm1]
    constructor
    · rintro ⟨i, hi, heq⟩
      have ht_in := (cellInRow_actCode h1 hc _ _ _).mpr ⟨i, hi, rfl⟩
      simp only [cellInRow, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ht_in
      refine ⟨_, ht_in.1.1, ?_⟩
      have hrc := renCell_compSym h2 h1 i (rowY c i) (rowZ c i) hi (isPerm6_lt hpy i hi) (isPerm6_lt hpz i hi)
      dsimp only at hrc
      have hy' : rowY (actCode w1 c) (renCell w1 i (rowY c i) (rowZ c i)).1 = (renCell w1 i (rowY c i) (rowZ c i)).2.1 := ht_in.1.2
      have hz' : rowZ (actCode w1 c) (renCell w1 i (rowY c i) (rowZ c i)).1 = (renCell w1 i (rowY c i) (rowZ c i)).2.2 := ht_in.2
      change renCell w2 (renCell w1 i (rowY c i) (rowZ c i)).1 (rowY (actCode w1 c) (renCell w1 i (rowY c i) (rowZ c i)).1) (rowZ (actCode w1 c) (renCell w1 i (rowY c i) (rowZ c i)).1) = (a, b, d)
      rw [hy', hz', ← hrc]
      exact heq
    · rintro ⟨j, hj, heq⟩
      have hjm : cellInRow (actCode w1 c) j (rowY (actCode w1 c) j) (rowZ (actCode w1 c) j) = true := by
        simp [cellInRow, hj]
      obtain ⟨i, hi, hi_eq⟩ := (cellInRow_actCode h1 hc _ _ _).mp hjm
      refine ⟨i, hi, ?_⟩
      have hrc := renCell_compSym h2 h1 i (rowY c i) (rowZ c i) hi (isPerm6_lt hpy i hi) (isPerm6_lt hpz i hi)
      dsimp only at hrc
      rw [hrc, hi_eq]; exact heq
  exact code_ext (isMatch_parts hml).1 (isMatch_parts hmr).1
    (fun i hi => by
      have h : cellInRow (actCode (compSym w2 w1) c) i (rowY (actCode (compSym w2 w1) c) i) (rowZ (actCode (compSym w2 w1) c) i) = true := by
        simp [cellInRow, hi]
      have h' := (hiff _ _ _).mp h
      simp [cellInRow] at h'; exact h'.1.2.symm)
    (fun i hi => by
      have h : cellInRow (actCode (compSym w2 w1) c) i (rowY (actCode (compSym w2 w1) c) i) (rowZ (actCode (compSym w2 w1) c) i) = true := by
        simp [cellInRow, hi]
      have h' := (hiff _ _ _).mp h
      simp [cellInRow] at h'; exact h'.2.symm)

/-! ## 4. Invariance of `containsBadCode`, `ovCode`, `pairOkCode`, `relabelsGoodCode`, `slim` -/

set_option maxRecDepth 8192 in
theorem containsBadCode_pullback {rows : List Nat} {w1 w2 n : Nat}
    (h1 : validSym w1 = true) (h2 : validSym w2 = true)
    (hm : ∀ r ∈ rows, isMatch r = true)
    (hbad : containsBadCode (rows.map (actCode w1)) n w2 = true) :
    containsBadCode rows n (compSym (invSym w1) w2) = true := by
  have hi1 := validSym_invSym h1
  have hcw := validSym_compSym hi1 h2
  simp only [containsBadCode, Bool.and_eq_true] at hbad ⊢
  have hcell : ∀ a b d, a < 6 → b < 6 → d < 6 →
      cellInRows (rows.map (actCode w1)) (renCell w2 a b d).1 (renCell w2 a b d).2.1 (renCell w2 a b d).2.2 = true →
      cellInRows rows (renCell (compSym (invSym w1) w2) a b d).1
        (renCell (compSym (invSym w1) w2) a b d).2.1 (renCell (compSym (invSym w1) w2) a b d).2.2 = true := by
    intro a b d ha hb hd hin
    simp only [cellInRows, List.any_eq_true, List.mem_map] at hin ⊢
    rcases hin with ⟨_, ⟨r, hr, rfl⟩, hc⟩
    have hmr := hm r hr
    obtain ⟨i, hi, hi_eq⟩ := (cellInRow_actCode h1 hmr _ _ _).mp hc
    refine ⟨r, hr, ?_⟩
    have hrc := renCell_compSym hi1 h2 a b d ha hb hd
    dsimp only at hrc
    rw [hrc]
    rcases Prod.mk.inj hi_eq with ⟨ea, ebd⟩; rcases Prod.mk.inj ebd with ⟨eb, ed⟩
    rw [← ea, ← eb, ← ed]
    change cellInRow r (renCell (invSym w1) (renCell w1 i (rowY r i) (rowZ r i)).1 (renCell w1 i (rowY r i) (rowZ r i)).2.1 (renCell w1 i (rowY r i) (rowZ r i)).2.2).1 (renCell (invSym w1) (renCell w1 i (rowY r i) (rowZ r i)).1 (renCell w1 i (rowY r i) (rowZ r i)).2.1 (renCell w1 i (rowY r i) (rowZ r i)).2.2).2.1 (renCell (invSym w1) (renCell w1 i (rowY r i) (rowZ r i)).1 (renCell w1 i (rowY r i) (rowZ r i)).2.1 (renCell w1 i (rowY r i) (rowZ r i)).2.2).2.2 = true
    have hinv := renCell_invSym h1 i (rowY r i) (rowZ r i) hi (isPerm6_lt (isMatch_parts hmr).2.1 i hi) (isPerm6_lt (isMatch_parts hmr).2.2 i hi)
    rw [hinv]
    simp [cellInRow, hi]
  have hentry : ∀ u i, i < 6 → badEntryOk (rows.map (actCode w1)) w2 n u i = true →
      badEntryOk rows (compSym (invSym w1) w2) n u i = true := by
    intro u i hi he
    unfold badEntryOk at he ⊢
    exact hcell i _ _ hi (by unfold oct6; omega) (by unfold oct6; omega) he
  have hblock : ∀ u, badBlockOk (rows.map (actCode w1)) w2 n u = true →
      badBlockOk rows (compSym (invSym w1) w2) n u = true := by
    intro u hb
    simp only [badBlockOk, Bool.and_eq_true] at hb ⊢
    exact ⟨⟨⟨⟨⟨hentry u 0 (by decide) hb.1.1.1.1.1, hentry u 1 (by decide) hb.1.1.1.1.2⟩,
      hentry u 2 (by decide) hb.1.1.1.2⟩, hentry u 3 (by decide) hb.1.1.2⟩,
      hentry u 4 (by decide) hb.1.2⟩, hentry u 5 (by decide) hb.2⟩
  exact ⟨⟨⟨⟨⟨hcw, hblock 0 hbad.1.1.1.1.2⟩, hblock 1 hbad.1.1.1.2⟩,
    hblock 2 hbad.1.1.2⟩, hblock 3 hbad.1.2⟩, hblock 4 hbad.2⟩

set_option maxRecDepth 8192 in
theorem isoTripleOk_to_map {s0 s1 s2 t0 t1 t2 pm w : Nat}
    (h : isoTripleOk s0 s1 s2 t0 t1 t2 pm w = true) :
    validSym w = true ∧ isPerm3 pm = true ∧
    (∀ r ∈ [t0, t1, t2], r ∈ [actCode w s0, actCode w s1, actCode w s2]) ∧
    (∀ r ∈ [actCode w s0, actCode w s1, actCode w s2], r ∈ [t0, t1, t2]) := by
  simp only [isoTripleOk, Bool.and_eq_true, beq_iff_eq] at h
  have hp := h.1.1.1.2
  have hw := h.1.1.1.1
  have e0 := h.1.1.2; have e1 := h.1.2; have e2 := h.2
  simp only [isPerm3, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hp
  have hp0 := hp.1.1.1.1.1; have hp1 := hp.1.1.1.1.2; have hp2 := hp.1.1.1.2
  have n01 := hp.1.1.2; have n02 := hp.1.2; have n12 := hp.2
  refine ⟨hw, by simp only [isPerm3, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne]; exact hp, ?_, ?_⟩
  · intro r hr
    have hcov : pmAt2 pm 0 = 0 ∨ pmAt2 pm 1 = 0 ∨ pmAt2 pm 2 = 0 := by omega
    have hcov1 : pmAt2 pm 0 = 1 ∨ pmAt2 pm 1 = 1 ∨ pmAt2 pm 2 = 1 := by omega
    have hcov2 : pmAt2 pm 0 = 2 ∨ pmAt2 pm 1 = 2 ∨ pmAt2 pm 2 = 2 := by omega
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
    rcases hr with rfl | rfl | rfl
    · rcases hcov with c | c | c <;> [left; (right; left); (right; right)] <;> simp [e0, e1, e2, c, rowAt3]
    · rcases hcov1 with c | c | c <;> [left; (right; left); (right; right)] <;> simp [e0, e1, e2, c, rowAt3]
    · rcases hcov2 with c | c | c <;> [left; (right; left); (right; right)] <;> simp [e0, e1, e2, c, rowAt3]
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
    rcases hr with rfl | rfl | rfl
    · rw [e0]; match pmAt2 pm 0, hp0 with | 0, _ => left; rfl | 1, _ => right; left; rfl | 2, _ => right; right; rfl
    · rw [e1]; match pmAt2 pm 1, hp1 with | 0, _ => left; rfl | 1, _ => right; left; rfl | 2, _ => right; right; rfl
    · rw [e2]; match pmAt2 pm 2, hp2 with | 0, _ => left; rfl | 1, _ => right; left; rfl | 2, _ => right; right; rfl

set_option maxRecDepth 8192 in
theorem isoQuadOk_to_map {s0 s1 s2 s3 t0 t1 t2 t3 pm w : Nat}
    (h : isoQuadOk s0 s1 s2 s3 t0 t1 t2 t3 pm w = true) :
    validSym w = true ∧ isPerm4 pm = true ∧
    (∀ r ∈ [t0, t1, t2, t3], r ∈ [actCode w s0, actCode w s1, actCode w s2, actCode w s3]) ∧
    (∀ r ∈ [actCode w s0, actCode w s1, actCode w s2, actCode w s3], r ∈ [t0, t1, t2, t3]) := by
  simp only [isoQuadOk, Bool.and_eq_true, beq_iff_eq] at h
  have hp := h.1.1.1.1.2
  have hw := h.1.1.1.1.1
  have e0 := h.1.1.1.2; have e1 := h.1.1.2; have e2 := h.1.2; have e3 := h.2
  simp only [isPerm4, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hp
  have hp0 := hp.1.1.1.1.1.1.1.1.1; have hp1 := hp.1.1.1.1.1.1.1.1.2
  have hp2 := hp.1.1.1.1.1.1.1.2; have hp3 := hp.1.1.1.1.1.1.2
  have n01 := hp.1.1.1.1.1.2; have n02 := hp.1.1.1.1.2; have n03 := hp.1.1.1.2
  have n12 := hp.1.1.2; have n13 := hp.1.2; have n23 := hp.2
  refine ⟨hw, by simp only [isPerm4, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne]; exact hp, ?_, ?_⟩
  · intro r hr
    have hcov : ∀ v, v < 4 → pmAt2 pm 0 = v ∨ pmAt2 pm 1 = v ∨ pmAt2 pm 2 = v ∨ pmAt2 pm 3 = v := by
      intro v hv; omega
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
    rcases hr with rfl | rfl | rfl | rfl
    · rcases hcov 0 (by decide) with c | c | c | c <;> simp [e0, e1, e2, e3, c, rowAt4]
    · rcases hcov 1 (by decide) with c | c | c | c <;> simp [e0, e1, e2, e3, c, rowAt4]
    · rcases hcov 2 (by decide) with c | c | c | c <;> simp [e0, e1, e2, e3, c, rowAt4]
    · rcases hcov 3 (by decide) with c | c | c | c <;> simp [e0, e1, e2, e3, c, rowAt4]
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
    rcases hr with rfl | rfl | rfl | rfl
    · rw [e0]; match pmAt2 pm 0, hp0 with | 0, _ => simp [rowAt4] | 1, _ => simp [rowAt4] | 2, _ => simp [rowAt4] | 3, _ => simp [rowAt4]
    · rw [e1]; match pmAt2 pm 1, hp1 with | 0, _ => simp [rowAt4] | 1, _ => simp [rowAt4] | 2, _ => simp [rowAt4] | 3, _ => simp [rowAt4]
    · rw [e2]; match pmAt2 pm 2, hp2 with | 0, _ => simp [rowAt4] | 1, _ => simp [rowAt4] | 2, _ => simp [rowAt4] | 3, _ => simp [rowAt4]
    · rw [e3]; match pmAt2 pm 3, hp3 with | 0, _ => simp [rowAt4] | 1, _ => simp [rowAt4] | 2, _ => simp [rowAt4] | 3, _ => simp [rowAt4]

/-! ## 5. Exact encoding of `Crossings` rows & bridges to `Crossings.Question` -/

set_option maxRecDepth 8192 in
def encodeRow (r : List Crossings.C) : Nat :=
  r.foldl (fun acc t => acc ||| cellBits t.1.val t.2.1.val t.2.2.val) 0

set_option maxRecDepth 8192 in
theorem encodeRow_diag : encodeRow Crossings.diag = diagCode := by decide +kernel

set_option maxRecDepth 8192 in
theorem encodeRow_bases_eq_seedAt (k : Nat) (hk : k < 6) :
    encodeRow (Crossings.bases.getD k []) = seedAt k := by
  match k, hk with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => decide +kernel

set_option maxRecDepth 8192 in
theorem bases_seed_index (p : List Crossings.C) (hp : p ∈ Crossings.bases) :
    ∃ sk, sk < 6 ∧ encodeRow p = seedAt sk := by
  have hb : Crossings.bases.length = 6 := by decide
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
  have hk' := hk
  rw [hb] at hk
  have he := encodeRow_bases_eq_seedAt k hk
  change encodeRow (Crossings.bases[k]?.getD []) = seedAt k at he
  rw [List.getElem?_eq_getElem hk', Option.getD_some] at he
  exact ⟨k, hk, he⟩

set_option maxRecDepth 8192 in
/-- Checking `Crossings.compatible` + `roster` directly translates to `pairOkCode`. -/
def pairOkRows (v : Nat) (ds es : List Crossings.C) : Bool :=
  Crossings.adjacent v ds es

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem pairOkCode_of_rows (v : Nat) (c1 c2 : Nat) (h1 : isMatch c1 = true) (h2 : isMatch c2 = true)
    (hadj : Crossings.adjacent v (decodeRow c1) (decodeRow c2) = true) :
    pairOkCode v c1 c2 = true := by
  obtain ⟨_, hy1, hz1⟩ := isMatch_parts h1
  obtain ⟨_, hy2, hz2⟩ := isMatch_parts h2
  have hm_lt : ∀ i, i < 6 → rowY c1 i < 6 ∧ rowZ c1 i < 6 ∧ rowY c2 i < 6 ∧ rowZ c2 i < 6 :=
    fun i hi => ⟨isPerm6_lt hy1 i hi, isPerm6_lt hz1 i hi, isPerm6_lt hy2 i hi, isPerm6_lt hz2 i hi⟩
  simp only [Crossings.adjacent, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hadj
  have hcell : ∀ i j (hi : i < 6) (hj : j < 6),
      Crossings.compatibleCell
        (⟨i, hi⟩, toFin6 (rowY c1 i), toFin6 (rowZ c1 i))
        (⟨j, hj⟩, toFin6 (rowY c2 j), toFin6 (rowZ c2 j)) = true := by
    intro i j hi hj
    exact hadj.2 _ (List.mem_map.mpr ⟨⟨i, hi⟩, List.mem_finRange _, rfl⟩)
                 _ (List.mem_map.mpr ⟨⟨j, hj⟩, List.mem_finRange _, rfl⟩)
  -- Check `ovCode c1 c2 = Crossings.amount (decodeRow c1) (decodeRow c2)`
  have hov_step : ∀ i (hi : i < 6),
      ovStep c1 c2 i = if (decodeRow c2).contains (⟨i, hi⟩, toFin6 (rowY c1 i), toFin6 (rowZ c1 i)) then 1 else 0 := by
    intro i hi
    have ⟨h1y, h1z, h2y, h2z⟩ := hm_lt i hi
    unfold ovStep
    by_cases he : rowY c1 i = rowY c2 i ∧ rowZ c1 i = rowZ c2 i
    · have hmem : (⟨i, hi⟩, toFin6 (rowY c1 i), toFin6 (rowZ c1 i)) ∈ decodeRow c2 :=
        List.mem_map.mpr ⟨⟨i, hi⟩, List.mem_finRange _, by simp [he.1, he.2]⟩
      have hc : (decodeRow c2).contains (⟨i, hi⟩, toFin6 (rowY c1 i), toFin6 (rowZ c1 i)) = true :=
        List.contains_iff_mem.mpr hmem
      rw [hc]; simp [he.1, he.2]
    · have hnm : (⟨i, hi⟩, toFin6 (rowY c1 i), toFin6 (rowZ c1 i)) ∉ decodeRow c2 := by
        intro hmem
        simp only [decodeRow, List.mem_map, List.mem_finRange, true_and] at hmem
        rcases hmem with ⟨j, hj⟩
        have hje : j = ⟨i, hi⟩ := Fin.ext (congrArg (fun t => t.1.val) hj)
        subst hje
        have ejy := congrArg (fun t => t.2.1.val) hj
        have ejz := congrArg (fun t => t.2.2.val) hj
        simp only [toFin6, Nat.mod_eq_of_lt h1y, Nat.mod_eq_of_lt h1z, Nat.mod_eq_of_lt h2y, Nat.mod_eq_of_lt h2z] at ejy ejz
        exact he ⟨ejy.symm, ejz.symm⟩
      have hc : (decodeRow c2).contains (⟨i, hi⟩, toFin6 (rowY c1 i), toFin6 (rowZ c1 i)) = false := by
        cases h0 : (decodeRow c2).contains (⟨i, hi⟩, toFin6 (rowY c1 i), toFin6 (rowZ c1 i))
        · rfl
        · exact absurd (List.contains_iff_mem.mp h0) hnm
      rw [hc]; by_cases ey : rowY c1 i = rowY c2 i
      · have ez : rowZ c1 i ≠ rowZ c2 i := fun e => he ⟨ey, e⟩; simp [ey, ez]
      · simp [ey]
  have hov_eq : ovCode c1 c2 = Crossings.amount (decodeRow c1) (decodeRow c2) := by
    have hfr : List.finRange 6 = [0, 1, 2, 3, 4, 5] := by decide
    have hdec1 : decodeRow c1 =
        [(⟨0, by decide⟩, toFin6 (rowY c1 0), toFin6 (rowZ c1 0)),
         (⟨1, by decide⟩, toFin6 (rowY c1 1), toFin6 (rowZ c1 1)),
         (⟨2, by decide⟩, toFin6 (rowY c1 2), toFin6 (rowZ c1 2)),
         (⟨3, by decide⟩, toFin6 (rowY c1 3), toFin6 (rowZ c1 3)),
         (⟨4, by decide⟩, toFin6 (rowY c1 4), toFin6 (rowZ c1 4)),
         (⟨5, by decide⟩, toFin6 (rowY c1 5), toFin6 (rowZ c1 5))] := by
      unfold decodeRow; rw [hfr]; rfl
    have hfilt_len : ∀ {α : Type} (p : α → Bool) (xs : List α), (xs.filter p).length = (xs.map (fun x => if p x then 1 else 0)).sum := fun p xs => by
      induction xs with
      | nil => rfl
      | cons x xs ih => simp only [List.filter_cons, List.map_cons, List.sum_cons]; cases p x <;> simp [ih, Nat.add_comm]
    unfold ovCode Crossings.amount
    rw [hdec1, hfilt_len]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    rw [hov_step 0 (by decide), hov_step 1 (by decide), hov_step 2 (by decide),
        hov_step 3 (by decide), hov_step 4 (by decide), hov_step 5 (by decide)]
    simp only [Nat.add_assoc]
  have hbit_zero : ∀ i, i < 6 →
      (∀ j, j < 6 → ¬(rowY c1 i = rowY c2 j ∧ rowZ c1 i = rowZ c2 j)) →
      ((yzMask c2 >>> (6 * rowY c1 i + rowZ c1 i)) &&& 1) = 0 := by
    intro i hi hno
    have ⟨h1y, h1z, _, _⟩ := hm_lt i hi
    have hdist : ∀ a b s, ((a ||| b) >>> s) &&& 1 = ((a >>> s) &&& 1) ||| ((b >>> s) &&& 1) := by
      intro a b s; rw [Nat.shiftRight_or_distrib, Nat.and_or_distrib_right]
    have h1bit : ∀ j, j < 6 →
        ((1 <<< (6 * rowY c2 j + rowZ c2 j)) >>> (6 * rowY c1 i + rowZ c1 i)) &&& 1 = 0 := by
      intro j hj
      have ⟨_, _, h2y, h2z⟩ := hm_lt j hj
      have hne : 6 * rowY c2 j + rowZ c2 j ≠ 6 * rowY c1 i + rowZ c1 i := by
        intro he; exact hno j hj ⟨by omega, by omega⟩
      rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
      have h := Nat.testBit_two_pow_of_ne hne
      rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not] at h
      clear * - h
      omega
    unfold yzMask
    simp only [hdist, h1bit 0 (by decide), h1bit 1 (by decide), h1bit 2 (by decide),
      h1bit 3 (by decide), h1bit 4 (by decide), h1bit 5 (by decide), Nat.or_zero]
  have hat : ∀ i, i < 6 → pairOkAt c1 c2 (yzMask c2) i = true := by
    intro i hi
    have ⟨h1y, h1z, h2y, h2z⟩ := hm_lt i hi
    unfold pairOkAt
    by_cases he : rowY c1 i = rowY c2 i ∧ rowZ c1 i = rowZ c2 i
    · simp [he.1, he.2]
    · have hne_b : (rowY c1 i == rowY c2 i && rowZ c1 i == rowZ c2 i) = false := by
        by_cases ey : rowY c1 i = rowY c2 i
        · simp [ey, show rowZ c1 i ≠ rowZ c2 i from fun ez => he ⟨ey, ez⟩]
        · simp [ey]
      dsimp only
      rw [hne_b]
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
      have hself := hcell i i hi hi
      simp only [Crossings.compatibleCell, Bool.or_eq_true, Bool.and_eq_true,
        Bool.not_eq_true', beq_iff_eq] at hself
      have hneq_yz : rowY c1 i ≠ rowY c2 i ∧ rowZ c1 i ≠ rowZ c2 i := by
        rcases hself with hsame | ⟨⟨h1, h2⟩, _⟩
        · exfalso
          have e1 := congrArg (fun t => t.2.1.val) hsame
          have e2 := congrArg (fun t => t.2.2.val) hsame
          simp only [toFin6, Nat.mod_eq_of_lt h1y, Nat.mod_eq_of_lt h1z, Nat.mod_eq_of_lt h2y, Nat.mod_eq_of_lt h2z] at e1 e2
          exact he ⟨e1, e2⟩
        · refine ⟨fun ey => ?_, fun ez => ?_⟩
          · rw [show (toFin6 (rowY c1 i) == toFin6 (rowY c2 i)) = true by simp [toFin6, ey]] at h1; simp at h1
          · rw [show (toFin6 (rowZ c1 i) == toFin6 (rowZ c2 i)) = true by simp [toFin6, ez]] at h2; simp at h2
      refine ⟨hneq_yz, hbit_zero i hi fun j hj ⟨ey, ez⟩ => ?_⟩
      have hjc := hcell i j hi hj
      simp only [Crossings.compatibleCell, Bool.or_eq_true, Bool.and_eq_true,
        Bool.not_eq_true', beq_iff_eq] at hjc
      rcases hjc with hsame | ⟨_, h3⟩
      · have e1 : i = j := congrArg (fun t => t.1.val) hsame
        subst e1; exact he ⟨ey, ez⟩
      · rw [show (toFin6 (rowY c1 i) == toFin6 (rowY c2 j)) = true by simp [toFin6, ey],
            show (toFin6 (rowZ c1 i) == toFin6 (rowZ c2 j)) = true by simp [toFin6, ez]] at h3
        simp at h3
  simp only [pairOkCode, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨⟨⟨⟨hov_eq ▸ hadj.1, hat 0 (by decide)⟩, hat 1 (by decide)⟩, hat 2 (by decide)⟩,
    hat 3 (by decide)⟩, hat 4 (by decide)⟩, hat 5 (by decide)⟩

theorem ovCode_eq_amount_of_encodeRow {ds es : List Crossings.C}
    (h1 : isMatch (encodeRow ds) = true) (h2 : isMatch (encodeRow es) = true)
    (hd : decodeRow (encodeRow ds) = ds) (he : decodeRow (encodeRow es) = es) :
    ovCode (encodeRow ds) (encodeRow es) = Crossings.amount ds es := by
  have hfr : List.finRange 6 = [0, 1, 2, 3, 4, 5] := by decide
  obtain ⟨_, hy1, hz1⟩ := isMatch_parts h1
  obtain ⟨_, hy2, hz2⟩ := isMatch_parts h2
  let c1 := encodeRow ds
  let c2 := encodeRow es
  change ovCode c1 c2 = Crossings.amount ds es
  rw [← hd, ← he]
  have hs : ∀ i (hi : i < 6),
      (decodeRow c2).contains (⟨i, hi⟩, toFin6 (rowY c1 i), toFin6 (rowZ c1 i)) =
      (rowY c1 i == rowY c2 i && rowZ c1 i == rowZ c2 i) := by
    intro i hi; apply Bool.eq_iff_iff.mpr; rw [List.contains_iff_mem]
    have h1y := isPerm6_lt hy1 i hi; have h1z := isPerm6_lt hz1 i hi
    have h2y := isPerm6_lt hy2 i hi; have h2z := isPerm6_lt hz2 i hi
    constructor
    · intro hm
      simp only [decodeRow, List.mem_map, List.mem_finRange, true_and] at hm
      rcases hm with ⟨j, hj⟩
      have hje : j = ⟨i, hi⟩ := Fin.ext (congrArg (fun t => t.1.val) hj)
      subst hje
      have ejy := congrArg (fun t => t.2.1.val) hj
      have ejz := congrArg (fun t => t.2.2.val) hj
      dsimp only [c1, c2, toFin6] at ejy ejz
      rw [Nat.mod_eq_of_lt h2y, Nat.mod_eq_of_lt h1y] at ejy
      rw [Nat.mod_eq_of_lt h2z, Nat.mod_eq_of_lt h1z] at ejz
      simp only [Bool.and_eq_true, beq_iff_eq]
      exact ⟨ejy.symm, ejz.symm⟩
    · intro heq
      simp only [Bool.and_eq_true, beq_iff_eq] at heq
      refine List.mem_map.mpr ⟨⟨i, hi⟩, List.mem_finRange _, ?_⟩
      simp [heq.1, heq.2]
  have hdec1 : decodeRow c1 =
      [(⟨0, by decide⟩, toFin6 (rowY c1 0), toFin6 (rowZ c1 0)),
       (⟨1, by decide⟩, toFin6 (rowY c1 1), toFin6 (rowZ c1 1)),
       (⟨2, by decide⟩, toFin6 (rowY c1 2), toFin6 (rowZ c1 2)),
       (⟨3, by decide⟩, toFin6 (rowY c1 3), toFin6 (rowZ c1 3)),
       (⟨4, by decide⟩, toFin6 (rowY c1 4), toFin6 (rowZ c1 4)),
       (⟨5, by decide⟩, toFin6 (rowY c1 5), toFin6 (rowZ c1 5))] := by
    unfold decodeRow; rw [hfr]; rfl
  unfold ovCode ovStep Crossings.amount
  rw [hdec1]
  have hfilt_len : ∀ {α : Type} (p : α → Bool) (xs : List α), (xs.filter p).length = (xs.map (fun x => if p x then 1 else 0)).sum := fun p xs => by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp only [List.filter_cons, List.map_cons, List.sum_cons]; cases p x <;> simp [ih, Nat.add_comm]
  rw [hfilt_len]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  rw [hs 0 (by decide), hs 1 (by decide), hs 2 (by decide), hs 3 (by decide), hs 4 (by decide), hs 5 (by decide)]
  simp only [Nat.add_assoc]

/-! ## 6. Leaf-local packed certificate lookup lemmas for `L3`, `L4`, `L5` -/

theorem mem_triple_class (sk : Nat) (hsk : sk < 6) (hsk_in : sk ∈ ([0] : List Nat)) (r : Nat) (hr : r ∈ rosterCodes (seedAt sk)) :
    (∃ b < 676, ∃ w, containsBadCode [diagCode, seedAt sk, r] (badAt b) w = true) ∨
    (r ∈ surv3Of sk ∧
      ∃ s3i < 39, ∃ pm w,
        s3SeedAt s3i ∈ ([0] : List Nat) ∧
        (pm = 33 ∨ pm = 36) ∧ isoTripleOk diagCode (seedAt sk) r
          diagCode (seedAt (s3SeedAt s3i)) (s3ICodeAt s3i) pm w = true ∧
        ovCode diagCode (seedAt (s3SeedAt s3i)) = ovCode diagCode (seedAt sk)) := by
  have hros := roster_ok sk hsk_in
  have hsub := rosSurvSub_ok sk hsk_in
  have hrep := reps_ok sk hsk_in
  have haut := aut_ok sk hsk_in
  have hov := l3_ov_ok sk hsk_in
  have hs3in := rep_s3_seed_in sk hsk_in
  have hrm_match : isMatch diagCode = true ∧ isMatch (seedAt sk) = true ∧ isMatch r = true :=
    ⟨isMatch_of_validCode leaf_diag_valid,
      isMatch_of_validCode (List.all_eq_true.mp leaf_all_seeds_valid sk (List.mem_range.mpr hsk)),
      isMatch_of_validCode (List.all_eq_true.mp (ros_valid_ok sk hsk_in) r hr)⟩
  have walk : ∀ (surv rs : List Nat) (ds : List (Nat × Nat)),
      checkRosterZipGen (autSymsOf sk) (repCertsOf sk) rs ds = true →
      checkRosSurvSub surv (repCertsOf sk) rs ds = true →
      r ∈ rs →
      ∃ ri ai, ri < (repCertsOf sk).length ∧ ai < (autSymsOf sk).length ∧
        actCode ((autSymsOf sk).getD ai 0) r = certA ((repCertsOf sk).getD ri 0) ∧
        (match certKi ((repCertsOf sk).getD ri 0) with
         | 1 => r ∈ surv
         | _ => True) := by
    intro surv rs ds hz hs hrm
    induction rs generalizing surv ds with
    | nil => cases hrm
    | cons x xs ih =>
      cases ds with
      | nil => simp [checkRosterZipGen] at hz
      | cons d ds' =>
        rcases d with ⟨ri, ai⟩
        simp only [checkRosterZipGen, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hz
        simp only [checkRosSurvSub] at hs
        rcases List.mem_cons.mp hrm with rfl | hmem
        · refine ⟨ri, ai, hz.1.1.1, hz.1.1.2, hz.1.2, ?_⟩
          match hm : certKi ((repCertsOf sk).getD ri 0) with
          | 1 =>
            rw [hm] at hs
            cases surv with
            | nil => simp at hs
            | cons s ss =>
              simp only [Bool.and_eq_true, beq_iff_eq] at hs
              exact hs.1 ▸ List.mem_cons_self
          | 0 | _ + 2 => trivial
        · match hm : certKi ((repCertsOf sk).getD ri 0) with
          | 1 =>
            rw [hm] at hs
            cases surv with
            | nil => simp at hs
            | cons s ss =>
              simp only [Bool.and_eq_true, beq_iff_eq] at hs
              obtain ⟨ri', ai', h1, h2, h3, h4⟩ := ih ss ds' hz.2 hs.2 hmem
              refine ⟨ri', ai', h1, h2, h3, ?_⟩
              match h' : certKi ((repCertsOf sk).getD ri' 0) with
              | 1 => rw [h'] at h4; exact List.mem_cons_of_mem _ h4
              | 0 | _ + 2 => trivial
          | 0 | _ + 2 =>
            rw [hm] at hs
            exact ih surv ds' hz.2 hs hmem
  obtain ⟨ri, ai, hri, hai, hact, hsurv_mem⟩ := walk _ _ _ hros hsub hr
  set e := (repCertsOf sk).getD ri 0
  have hrep_e : e ∈ repCertsOf sk := by
    change (repCertsOf sk).getD ri 0 ∈ repCertsOf sk
    rw [List.getD_eq_getElem _ _ hri]; exact List.getElem_mem hri
  have hok_e := List.all_eq_true.mp hrep _ hrep_e
  have haut_e : (autSymsOf sk).getD ai 0 ∈ autSymsOf sk := by
    rw [List.getD_eq_getElem _ _ hai]; exact List.getElem_mem hai
  have hok_a := List.all_eq_true.mp haut _ haut_e
  simp only [checkRepGen, Bool.and_eq_true] at hok_e
  simp only [Bool.and_eq_true, beq_iff_eq] at hok_a
  match hki : certKi e with
  | 0 =>
    left
    rw [hki] at hok_e
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok_e
    refine ⟨certIdx e, hok_e.2.1, compSym (invSym ((autSymsOf sk).getD ai 0)) (certW e), ?_⟩
    have hmap_eq : [diagCode, seedAt sk, r].map (actCode ((autSymsOf sk).getD ai 0)) =
        [diagCode, seedAt sk, certA e] := by
      simp only [List.map_cons, List.map_nil]
      exact congrArg₂ List.cons hok_a.1.2 (congrArg₂ List.cons hok_a.2 (congrArg (fun z => [z]) hact))
    exact containsBadCode_pullback hok_a.1.1 hok_e.1.2
      (by intro z hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl | rfl
          · exact hrm_match.1
          · exact hrm_match.2.1
          · exact hrm_match.2.2)
      (hmap_eq ▸ hok_e.2.2)
  | 1 =>
    right
    rw [hki] at hok_e hsurv_mem
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok_e
    have hove := List.all_eq_true.mp hov _ hrep_e
    have hsin := List.all_eq_true.mp hs3in _ hrep_e
    have hpm := List.all_eq_true.mp (rep_pm_33_36 sk hsk_in) _ hrep_e
    rw [hki] at hove hsin hpm
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hove
    simp only [decide_eq_true_eq] at hsin hpm
    refine ⟨hsurv_mem, certIdx e, hok_e.2.1, certPm e, compSym (certW e) ((autSymsOf sk).getD ai 0), hsin, hpm, ?_, hove.2⟩
    have hcw := validSym_compSym hok_e.1.2 hok_a.1.1
    have hiso := hok_e.2.2
    simp only [isoTripleOk, Bool.and_eq_true, beq_iff_eq] at hiso ⊢
    refine ⟨⟨⟨⟨hcw, hiso.1.1.1.2⟩, ?_⟩, ?_⟩, ?_⟩
    · rw [actCode_compSym hok_e.1.2 hok_a.1.1 hrm_match.1, hok_a.1.2]; exact hiso.1.1.2
    · rw [actCode_compSym hok_e.1.2 hok_a.1.1 hrm_match.2.1, hok_a.2]; exact hiso.1.2
    · rw [actCode_compSym hok_e.1.2 hok_a.1.1 hrm_match.2.2, hact]; exact hiso.2
  | k + 2 => rw [hki] at hok_e; simp at hok_e

theorem mem_quad_class_full (s3i : Nat) (hs3i : s3i < 39) (hfull : s3i ∈ ([17,18,20,27,28,29,32] : List Nat)) (j : Nat)
    (hj : j ∈ surv3Of (s3SeedAt s3i)) (hne : j ≠ s3ICodeAt s3i)
    (hpok : pairOkCode (ovCode diagCode (seedAt (s3SeedAt s3i))) (s3ICodeAt s3i) j = true) :
    (∃ b < 676, ∃ w, containsBadCode [diagCode, seedAt (s3SeedAt s3i), s3ICodeAt s3i, j] (badAt b) w = true) ∨
    (j ∈ ext4At s3i ∧
      ∃ s4i < 276, ∃ pm w,
        isoQuadOk diagCode (seedAt (s3SeedAt s3i)) (s3ICodeAt s3i) j
          diagCode (seedAt (s4SeedAt s4i)) (s4ICodeAt s4i) (s4JCodeAt s4i) pm w = true ∧
        ovCode diagCode (seedAt (s4SeedAt s4i)) = ovCode diagCode (seedAt (s3SeedAt s3i))) := by
  have hwalk : checkL4WalkGen (s3SeedAt s3i) (ovCode diagCode (seedAt (s3SeedAt s3i)))
      (s3ICodeAt s3i) (surv3Of (s3SeedAt s3i)) (qAt s3i) (ext4At s3i) = true := by
    obtain ⟨pos, hpos, hpeq⟩ := List.getElem_of_mem hfull
    have := qAt_full_idx_ok pos (by simpa using hpos)
    simp only [List.getD_eq_getElem _ _ hpos, hpeq] at this; exact this
  have hov := List.all_eq_true.mp l4_ov_all_ok s3i (List.mem_range.mpr hs3i)
  have walk : ∀ (js : List Nat) (cs : List Nat) (es : List Nat),
      checkL4WalkGen (s3SeedAt s3i) (ovCode diagCode (seedAt (s3SeedAt s3i)))
        (s3ICodeAt s3i) js cs es = true →
      (∀ e ∈ cs, match certKi e with
        | 1 => s4SeedAt (certIdx e) < 6 ∧ ovCode diagCode (seedAt (s4SeedAt (certIdx e))) = ovCode diagCode (seedAt (s3SeedAt s3i))
        | _ => True) →
      j ∈ js →
      (∃ b < 676, ∃ w, containsBadCode [diagCode, seedAt (s3SeedAt s3i), s3ICodeAt s3i, j] (badAt b) w = true) ∨
      (j ∈ es ∧ ∃ s4i < 276, ∃ pm w,
        isoQuadOk diagCode (seedAt (s3SeedAt s3i)) (s3ICodeAt s3i) j
          diagCode (seedAt (s4SeedAt s4i)) (s4ICodeAt s4i) (s4JCodeAt s4i) pm w = true ∧
        ovCode diagCode (seedAt (s4SeedAt s4i)) = ovCode diagCode (seedAt (s3SeedAt s3i))) := by
    intro js cs es hw hcs hjm
    induction js generalizing cs es with
    | nil => cases hjm
    | cons x xs ih =>
      rcases cs with _ | ⟨e, cs'⟩
      · cases es with
        | cons _ _ => simp [checkL4WalkGen] at hw
        | nil =>
          simp only [checkL4WalkGen, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at hw
          rcases List.mem_cons.mp hjm with rfl | hrest
          · rcases hw.1 with rfl | hbad
            · exact absurd rfl hne
            · rw [hpok] at hbad; cases hbad
          · exact ih [] [] hw.2 (by intro _ h; cases h) hrest
      · simp only [checkL4WalkGen] at hw
        split at hw
        · next heq =>
          simp only [Bool.and_eq_true] at hw
          rcases List.mem_cons.mp hjm with rfl | hrest
          · have hxjc : j = certA e := by simpa using heq
            have hentry := hw.1
            simp only [checkL4EntryGen, Bool.and_eq_true] at hentry
            match hki : certKi e with
            | 0 =>
              left; rw [hki] at hentry; simp only [Bool.and_eq_true, decide_eq_true_eq] at hentry
              exact ⟨certIdx e, hentry.2.1, certW e, hentry.2.2⟩
            | 1 =>
              right; rw [hki] at hentry hw; simp only [beq_self_eq_true, ↓reduceIte] at hw
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hentry
              have he_ov := hcs e (List.mem_cons_self)
              rw [hki] at he_ov
              cases es with
              | nil => simp at hw
              | cons ex es' =>
                simp only [Bool.and_eq_true, beq_iff_eq] at hw
                exact ⟨hw.2.1 ▸ List.mem_cons_self, certIdx e, hentry.2.1, certPm e, certW e, hentry.2.2, he_ov.2⟩
            | _ + 2 => rw [hki] at hentry; simp at hentry
          · match hki : certKi e with
            | 1 =>
              rw [hki] at hw; simp only [beq_self_eq_true, ↓reduceIte] at hw
              cases es with
              | nil => simp at hw
              | cons ex es' =>
                simp only [Bool.and_eq_true] at hw
                rcases ih cs' es' hw.2.2 (fun z hz => hcs z (List.mem_cons_of_mem _ hz)) hrest with hl | ⟨hm, hr⟩
                · exact Or.inl hl
                · exact Or.inr ⟨List.mem_cons_of_mem _ hm, hr⟩
            | 0 =>
              rw [hki] at hw; simp only [show (0 == 1) = false by decide, Bool.false_eq_true, ↓reduceIte] at hw
              exact ih cs' es hw.2 (fun z hz => hcs z (List.mem_cons_of_mem _ hz)) hrest
            | k' + 2 =>
              rw [hki] at hw; simp only [show (k' + 2 == 1) = false by simp, Bool.false_eq_true, ↓reduceIte] at hw
              exact ih cs' es hw.2 (fun z hz => hcs z (List.mem_cons_of_mem _ hz)) hrest
        · simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at hw
          rcases List.mem_cons.mp hjm with rfl | hrest
          · rcases hw.1 with rfl | hbad
            · exact absurd rfl hne
            · rw [hpok] at hbad; cases hbad
          · exact ih _ es hw.2 hcs hrest
  exact walk _ _ _ hwalk (by
    intro e he
    have := List.all_eq_true.mp hov e he
    match hm : certKi e with
    | 1 => rw [hm] at this; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at this; exact this
    | 0 | _ + 2 => trivial) hj

theorem mem_quad_class_ov4 (s3i : Nat) (hs3i : s3i < 39) (j : Nat)
    (hj : j ∈ surv3Of (s3SeedAt s3i)) (hne : j ≠ s3ICodeAt s3i)
    (hpok : pairOkCode (ovCode diagCode (seedAt (s3SeedAt s3i))) (s3ICodeAt s3i) j = true)
    (hov4 : ov4Ok (ovCode diagCode (s3ICodeAt s3i) + ovCode (seedAt (s3SeedAt s3i)) (s3ICodeAt s3i)) (ov4Code (seedAt (s3SeedAt s3i)) (s3ICodeAt s3i) j) = true) :
    (∃ b < 676, ∃ w, containsBadCode [diagCode, seedAt (s3SeedAt s3i), s3ICodeAt s3i, j] (badAt b) w = true) ∨
    (j ∈ ext4At s3i ∧
      ∃ s4i < 4, ∃ pm w,
        isoQuadOk diagCode (seedAt (s3SeedAt s3i)) (s3ICodeAt s3i) j
          diagCode (seedAt (s4SeedAt s4i)) (s4ICodeAt s4i) (s4JCodeAt s4i) pm w = true ∧
        ovCode diagCode (seedAt (s4SeedAt s4i)) = ovCode diagCode (seedAt (s3SeedAt s3i))) := by
  have hwalk := qAt_ok_ov4 s3i hs3i
  have hov := List.all_eq_true.mp l4_ov_all_ok s3i (List.mem_range.mpr hs3i)
  have hcore := qAt_core_ok s3i hs3i
  have walk : ∀ (js : List Nat) (cs : List Nat) (es : List Nat),
      checkL4WalkGenOv4 (ov4Ok (ovCode diagCode (s3ICodeAt s3i) + ovCode (seedAt (s3SeedAt s3i)) (s3ICodeAt s3i))) (s3SeedAt s3i) (ovCode diagCode (seedAt (s3SeedAt s3i)))
        (s3ICodeAt s3i) js cs es = true →
      (∀ e ∈ cs, match certKi e with
        | 1 => s4SeedAt (certIdx e) < 6 ∧ ovCode diagCode (seedAt (s4SeedAt (certIdx e))) = ovCode diagCode (seedAt (s3SeedAt s3i)) ∧
               (ov4Ok (ovCode diagCode (s3ICodeAt s3i) + ovCode (seedAt (s3SeedAt s3i)) (s3ICodeAt s3i)) (ov4Code (seedAt (s3SeedAt s3i)) (s3ICodeAt s3i) (certA e)) = true → certIdx e < 4)
        | _ => True) →
      j ∈ js →
      (∃ b < 676, ∃ w, containsBadCode [diagCode, seedAt (s3SeedAt s3i), s3ICodeAt s3i, j] (badAt b) w = true) ∨
      (j ∈ es ∧ ∃ s4i < 4, ∃ pm w,
        isoQuadOk diagCode (seedAt (s3SeedAt s3i)) (s3ICodeAt s3i) j
          diagCode (seedAt (s4SeedAt s4i)) (s4ICodeAt s4i) (s4JCodeAt s4i) pm w = true ∧
        ovCode diagCode (seedAt (s4SeedAt s4i)) = ovCode diagCode (seedAt (s3SeedAt s3i))) := by
    intro js cs es hw hcs hjm
    induction js generalizing cs es with
    | nil => cases hjm
    | cons x xs ih =>
      rcases cs with _ | ⟨e, cs'⟩
      · cases es with
        | cons _ _ => simp [checkL4WalkGenOv4] at hw
        | nil =>
          simp only [checkL4WalkGenOv4, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at hw
          rcases List.mem_cons.mp hjm with rfl | hrest
          · rcases hw.1 with (rfl | hbad) | hno
            · exact absurd rfl hne
            · rw [hpok] at hbad; cases hbad
            · rw [hov4] at hno; cases hno
          · exact ih [] [] hw.2 (by intro _ h; cases h) hrest
      · simp only [checkL4WalkGenOv4] at hw
        split at hw
        · next heq =>
          simp only [Bool.and_eq_true] at hw
          rcases List.mem_cons.mp hjm with rfl | hrest
          · have hxjc : j = certA e := by simpa using heq
            have hentry : checkL4EntryGen (s3SeedAt s3i) (s3ICodeAt s3i) j (certKi e) (certIdx e) (certPm e) (certW e) = true := by
              simpa [hov4] using hw.1
            simp only [checkL4EntryGen, Bool.and_eq_true] at hentry
            match hki : certKi e with
            | 0 =>
              left; rw [hki] at hentry; simp only [Bool.and_eq_true, decide_eq_true_eq] at hentry
              exact ⟨certIdx e, hentry.2.1, certW e, hentry.2.2⟩
            | 1 =>
              right; rw [hki] at hentry hw; simp only [beq_self_eq_true, ↓reduceIte] at hw
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hentry
              have he_ov := hcs e (List.mem_cons_self)
              rw [hki] at he_ov
              cases es with
              | nil => simp at hw
              | cons ex es' =>
                simp only [Bool.and_eq_true, beq_iff_eq] at hw
                exact ⟨hw.2.1 ▸ List.mem_cons_self, certIdx e, he_ov.2.2 (by rwa [← hxjc]), certPm e, certW e, hentry.2.2, he_ov.2.1⟩
            | _ + 2 => rw [hki] at hentry; simp at hentry
          · match hki : certKi e with
            | 1 =>
              rw [hki] at hw; simp only [beq_self_eq_true, ↓reduceIte] at hw
              cases es with
              | nil => simp at hw
              | cons ex es' =>
                simp only [Bool.and_eq_true] at hw
                rcases ih cs' es' hw.2.2 (fun z hz => hcs z (List.mem_cons_of_mem _ hz)) hrest with hl | ⟨hm, hr⟩
                · exact Or.inl hl
                · exact Or.inr ⟨List.mem_cons_of_mem _ hm, hr⟩
            | 0 =>
              rw [hki] at hw; simp only [show (0 == 1) = false by decide, Bool.false_eq_true, ↓reduceIte] at hw
              exact ih cs' es hw.2 (fun z hz => hcs z (List.mem_cons_of_mem _ hz)) hrest
            | k' + 2 =>
              rw [hki] at hw; simp only [show (k' + 2 == 1) = false by simp, Bool.false_eq_true, ↓reduceIte] at hw
              exact ih cs' es hw.2 (fun z hz => hcs z (List.mem_cons_of_mem _ hz)) hrest
        · simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at hw
          rcases List.mem_cons.mp hjm with rfl | hrest
          · rcases hw.1 with (rfl | hbad) | hno
            · exact absurd rfl hne
            · rw [hpok] at hbad; cases hbad
            · rw [hov4] at hno; cases hno
          · exact ih _ es hw.2 hcs hrest
  exact walk _ _ _ hwalk (by
    intro e he
    have h1 := List.all_eq_true.mp hov e he
    have h2 := List.all_eq_true.mp hcore e he
    match hm : certKi e with
    | 1 =>
      rw [hm] at h1 h2
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
      refine ⟨h1.1, h1.2, fun hov_e => ?_⟩
      simpa [hov_e] using h2
    | 0 | _ + 2 => trivial) hj

theorem mem_quint_class (s4i : Nat) (hs4i : s4i < 4) (x : Nat)
    (hx : x ∈ interSorted
      (sortUnique ((ext4At (pMeta s4i).1).map (actCode (invSym (pMeta s4i).2.2.1))))
      (sortUnique ((ext4At (pMeta s4i).2.2.2.1).map (actCode (invSym (pMeta s4i).2.2.2.2.2))))) :
    (∃ b < 676, ∃ w, containsBadCode
      [diagCode, seedAt (s4SeedAt s4i), s4ICodeAt s4i, s4JCodeAt s4i, x] (badAt b) w = true) ∨
    notSlimWitness diagCode (seedAt (s4SeedAt s4i)) (s4ICodeAt s4i) (s4JCodeAt s4i) x = true ∨
    (∃ g < 11, ∃ pm w, relabelsGoodCode
      diagCode (seedAt (s4SeedAt s4i)) (s4ICodeAt s4i) (s4JCodeAt s4i) x (goodAt g) pm w = true) := by
  have hp := pAt_ok s4i hs4i
  rcases hmeta : pMeta s4i with ⟨ti, pmi, wi, tj, pmj, wj⟩
  rw [hmeta] at hp hx
  simp only [checkL5RowGen, Bool.and_eq_true] at hp
  have walk : ∀ (xs : List Nat) (cs : List Nat),
      checkL5WalkGen (seedAt (s4SeedAt s4i)) (s4ICodeAt s4i) (s4JCodeAt s4i) xs cs = true →
      x ∈ xs →
      (∃ b < 676, ∃ w, containsBadCode
        [diagCode, seedAt (s4SeedAt s4i), s4ICodeAt s4i, s4JCodeAt s4i, x] (badAt b) w = true) ∨
      notSlimWitness diagCode (seedAt (s4SeedAt s4i)) (s4ICodeAt s4i) (s4JCodeAt s4i) x = true ∨
      (∃ g < 11, ∃ pm w, relabelsGoodCode
        diagCode (seedAt (s4SeedAt s4i)) (s4ICodeAt s4i) (s4JCodeAt s4i) x (goodAt g) pm w = true) := by
    intro xs cs hw hxm
    induction xs generalizing cs with
    | nil => cases hxm
    | cons y ys ih =>
      cases cs with
      | nil => simp [checkL5WalkGen] at hw
      | cons e cs' =>
        simp only [checkL5WalkGen, Bool.and_eq_true, beq_iff_eq] at hw
        rcases List.mem_cons.mp hxm with rfl | hrest
        · have he := hw.1.2
          simp only [checkL5EntryGen] at he
          match hki : certKi e with
          | 0 => rw [hki] at he; left; simp only [Bool.and_eq_true, decide_eq_true_eq] at he; exact ⟨certIdx e, he.1, certW e, he.2⟩
          | 1 => rw [hki] at he; exact Or.inr (Or.inl he)
          | 2 => rw [hki] at he; right; right; simp only [Bool.and_eq_true, decide_eq_true_eq] at he; exact ⟨certIdx e, he.1, certPm e, certW e, he.2⟩
          | _ + 3 => rw [hki] at he; simp at he
        · exact ih cs' hw.2 hrest
  exact walk _ _ hp.2 hx

/-! ## 7. Full `S₃ × S₆³` invariance of `ovCode`, `pairOkCode`, `relabels`, `slim`, and `roster` -/

set_option maxRecDepth 8192 in
theorem ovCode_eq_count {c1 c2 : Nat} :
    ovCode c1 c2 = ((List.range 6).filter (fun i => rowY c1 i == rowY c2 i && rowZ c1 i == rowZ c2 i)).length := by
  unfold ovCode ovStep
  have h : List.range 6 = [0, 1, 2, 3, 4, 5] := by decide
  rw [h]
  have hfilt_len : ∀ {α : Type} (p : α → Bool) (xs : List α), (xs.filter p).length = (xs.map (fun x => if p x then 1 else 0)).sum := fun p xs => by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp only [List.filter_cons, List.map_cons, List.sum_cons]; cases p x <;> simp [ih, Nat.add_comm]
  rw [hfilt_len]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, Nat.add_assoc]

set_option maxRecDepth 8192 in
theorem ovCode_symm (c1 c2 : Nat) : ovCode c1 c2 = ovCode c2 c1 := by
  rw [ovCode_eq_count, ovCode_eq_count]
  exact congrArg List.length (List.filter_congr fun i _ => by
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, beq_iff_eq]
    exact and_congr eq_comm eq_comm)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem ovCode_actCode {w c1 c2 : Nat} (hw : validSym w = true)
    (h1 : isMatch c1 = true) (h2 : isMatch c2 = true) :
    ovCode (actCode w c1) (actCode w c2) = ovCode c1 c2 := by

  obtain ⟨_, hy1, hz1⟩ := isMatch_parts h1
  obtain ⟨_, hy2, hz2⟩ := isMatch_parts h2
  have hhit : ∀ i, i < 6 →
      let t := renCell w i (rowY c1 i) (rowZ c1 i)
      (rowY (actCode w c1) t.1 == rowY (actCode w c2) t.1 &&
       rowZ (actCode w c1) t.1 == rowZ (actCode w c2) t.1) =
      (rowY c1 i == rowY c2 i && rowZ c1 i == rowZ c2 i) := by
    intro i hi
    let t := renCell w i (rowY c1 i) (rowZ c1 i)
    have hci1 := (cellInRow_actCode hw h1 t.1 t.2.1 t.2.2).mpr ⟨i, hi, rfl⟩
    simp only [cellInRow, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hci1

    have hy1' : rowY (actCode w c1) t.1 = t.2.1 := hci1.1.2
    have hz1' : rowZ (actCode w c1) t.1 = t.2.2 := hci1.2
    change (rowY (actCode w c1) t.1 == rowY (actCode w c2) t.1 && rowZ (actCode w c1) t.1 == rowZ (actCode w c2) t.1) = _
    rw [hy1', hz1']
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨ey, ez⟩
      have hin2 : cellInRow (actCode w c2) t.1 t.2.1 t.2.2 = true := by
        simp only [cellInRow, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        exact ⟨⟨hci1.1.1, ey.symm⟩, ez.symm⟩
      obtain ⟨j, hj, hjeq⟩ := (cellInRow_actCode hw h2 _ _ _).mp hin2
      have hinv1 := renCell_invSym hw i (rowY c1 i) (rowZ c1 i) hi (isPerm6_lt hy1 i hi) (isPerm6_lt hz1 i hi)
      have hinv2 := renCell_invSym hw j (rowY c2 j) (rowZ c2 j) hj (isPerm6_lt hy2 j hj) (isPerm6_lt hz2 j hj)
      rw [hjeq] at hinv2
      rcases Prod.mk.inj (hinv2.symm.trans hinv1) with ⟨eij, ebd⟩
      rcases Prod.mk.inj ebd with ⟨eby, ebz⟩
      subst eij
      exact ⟨eby.symm, ebz.symm⟩
    · rintro ⟨ey, ez⟩
      have hin2 : cellInRow (actCode w c2) t.1 t.2.1 t.2.2 = true :=
        (cellInRow_actCode hw h2 _ _ _).mpr ⟨i, hi, by simp [t, ey, ez]⟩
      simp only [cellInRow, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hin2
      exact ⟨hin2.1.2.symm, hin2.2.symm⟩
  -- Map the 6 indices `0..5` bijectively via `f i := (renCell w i (rowY c1 i) (rowZ c1 i)).1`
  let f (i : Nat) := (renCell w i (rowY c1 i) (rowZ c1 i)).1
  have hfl : ∀ i, i < 6 → f i < 6 := fun i hi =>
    (renCell_lt hw hi (isPerm6_lt hy1 i hi) (isPerm6_lt hz1 i hi)).1
  have hfinj : ∀ i j, i < 6 → j < 6 → f i = f j → i = j := by
    intro i j hi hj heq
    obtain ⟨hm, hx, _, _⟩ := validSym_parts hw
    unfold f renCell at heq
    match hmw : symM w, hm with
    | 0, _ | 1, _ => simp only [hmw, axisN] at heq; exact isPerm6_inj hx i j hi hj heq
    | 2, _ | 3, _ => simp only [hmw, axisN] at heq; exact isPerm6_inj hy1 i j hi hj (isPerm6_inj hx _ _ (isPerm6_lt hy1 i hi) (isPerm6_lt hy1 j hj) heq)
    | 4, _ | 5, _ => simp only [hmw, axisN] at heq; exact isPerm6_inj hz1 i j hi hj (isPerm6_inj hx _ _ (isPerm6_lt hz1 i hi) (isPerm6_lt hz1 j hj) heq)
  let σ : Fin 6 → Fin 6 := fun i => ⟨f i.val, hfl i.val i.isLt⟩
  have inj : Function.Injective σ := fun i j e =>
    Fin.ext (hfinj _ _ i.isLt j.isLt (congrArg Fin.val e))
  have perm : ((List.range 6).map f).Perm (List.range 6) := by
    have nd : ((List.range 6).map f).Nodup :=
      List.Nodup.map_on (fun i hi j hj => hfinj i j (List.mem_range.mp hi) (List.mem_range.mp hj)) List.nodup_range
    apply (List.perm_ext_iff_of_nodup nd List.nodup_range).mpr
    intro z
    constructor
    · intro hz
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz
      exact List.mem_range.mpr (hfl i (List.mem_range.mp hi))
    · intro hz
      obtain ⟨i,hi⟩ := Finite.injective_iff_surjective.mp inj ⟨z,List.mem_range.mp hz⟩
      exact List.mem_map.mpr ⟨i.val,List.mem_range.mpr i.isLt,congrArg Fin.val hi⟩
  rw [ovCode_eq_count, ovCode_eq_count]
  rw [← (perm.filter (fun i => rowY (actCode w c1) i == rowY (actCode w c2) i &&
    rowZ (actCode w c1) i == rowZ (actCode w c2) i)).length_eq, List.filter_map, List.length_map]
  exact congrArg List.length (List.filter_congr fun i hi => hhit i (List.mem_range.mp hi))

private theorem noSharedPair (x y : Bool) :
    (!(x && y)) = true ↔ ¬(x = true ∧ y = true) := by
  cases x <;> cases y <;> decide

set_option maxRecDepth 8192 in
theorem pairOkCode_iff_cells {v c1 c2 : Nat} (h1 : isMatch c1 = true) (h2 : isMatch c2 = true) :
    pairOkCode v c1 c2 = true ↔
      ovCode c1 c2 ≤ v ∧
      ∀ i j, i < 6 → j < 6 →
        let a1 := i; let b1 := rowY c1 i; let d1 := rowZ c1 i
        let a2 := j; let b2 := rowY c2 j; let d2 := rowZ c2 j
        compatCellN a1 b1 d1 a2 b2 d2 = true := by
  obtain ⟨_, hy1, hz1⟩ := isMatch_parts h1
  obtain ⟨_, hy2, hz2⟩ := isMatch_parts h2
  have hbit_iff : ∀ y z, y < 6 → z < 6 →
      ((((yzMask c2 >>> (6 * y + z)) &&& 1) == 0) = true ↔
      ∀ j, j < 6 → ¬(rowY c2 j = y ∧ rowZ c2 j = z)) := by
    intro y z _hy hz
    have test : ∀ mask k : Nat, (((mask >>> k) &&& 1) == 0) = true ↔
        mask.testBit k = false := by
      intro mask k
      rw [beq_iff_eq, Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow,
        Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not]
      omega
    rw [test]
    simp only [yzMask, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_or,
      Nat.testBit_two_pow, Bool.or_eq_false_iff, decide_eq_false_iff_not]
    constructor
    · intro h j hj ⟨ey,ez⟩
      have hit : 6 * rowY c2 j + rowZ c2 j = 6 * y + z := by rw [ey,ez]
      clear * - h j hj hit
      have cases6 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
      rcases h with ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩
      rcases cases6 with rfl | rfl | rfl | rfl | rfl | rfl
      · exact h0 hit
      · exact h1 hit
      · exact h2 hit
      · exact h3 hit
      · exact h4 hit
      · exact h5 hit
    · intro hno
      have hne : ∀ j, j < 6 → 6 * rowY c2 j + rowZ c2 j ≠ 6 * y + z := by
        intro j hj he
        have hl := isPerm6_lt hz2 j hj
        apply hno j hj
        clear * - he hl hz
        constructor <;> omega
      exact ⟨⟨⟨⟨⟨hne 0 (by decide), hne 1 (by decide)⟩, hne 2 (by decide)⟩,
        hne 3 (by decide)⟩, hne 4 (by decide)⟩, hne 5 (by decide)⟩

  constructor
  · intro hp
    simp only [pairOkCode, Bool.and_eq_true, decide_eq_true_eq] at hp
    refine ⟨hp.1.1.1.1.1.1, ?_⟩
    intro i j hi hj
    have hat : pairOkAt c1 c2 (yzMask c2) i = true := by
      match i, hi with
      | 0, _ => exact hp.1.1.1.1.1.2
      | 1, _ => exact hp.1.1.1.1.2
      | 2, _ => exact hp.1.1.1.2
      | 3, _ => exact hp.1.1.2
      | 4, _ => exact hp.1.2
      | 5, _ => exact hp.2
    unfold pairOkAt at hat
    by_cases he : rowY c1 i = rowY c2 i ∧ rowZ c1 i = rowZ c2 i
    · by_cases hij : i = j
      · subst hij; simp [compatCellN, he.1, he.2]
      · have hny : rowY c1 i ≠ rowY c2 j := by
          intro ey; exact hij (isPerm6_inj hy2 i j hi hj (he.1.symm.trans ey))
        have hnz : rowZ c1 i ≠ rowZ c2 j := by
          intro ez; exact hij (isPerm6_inj hz2 i j hi hj (he.2.symm.trans ez))
        simp [compatCellN, hij, hny, hnz]
    · have hne_b : (rowY c1 i == rowY c2 i && rowZ c1 i == rowZ c2 i) = false := by
        by_cases ey : rowY c1 i = rowY c2 i
        · simp [ey, show rowZ c1 i ≠ rowZ c2 i from fun ez => he ⟨ey, ez⟩]
        · simp [ey]
      dsimp only at hat
      rw [hne_b] at hat
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, bne_iff_ne] at hat
      have hno := (hbit_iff (rowY c1 i) (rowZ c1 i) (isPerm6_lt hy1 i hi) (isPerm6_lt hz1 i hi)).mp hat.2
      by_cases hij : i = j
      · subst hij; simp [compatCellN, hat.1.1, hat.1.2]
      · simp only [compatCellN, Bool.or_eq_true, Bool.and_eq_true, noSharedPair, beq_iff_eq]
        exact Or.inr ⟨⟨fun h => hij h.1, fun h => hij h.1⟩,
          fun h => hno j hj ⟨h.1.symm,h.2.symm⟩⟩

  · rintro ⟨hov, hcc⟩
    simp only [pairOkCode, Bool.and_eq_true, decide_eq_true_eq]
    have hat : ∀ i, i < 6 → pairOkAt c1 c2 (yzMask c2) i = true := by
      intro i hi
      unfold pairOkAt
      by_cases he : rowY c1 i = rowY c2 i ∧ rowZ c1 i = rowZ c2 i
      · simp [he.1, he.2]
      · have hne_b : (rowY c1 i == rowY c2 i && rowZ c1 i == rowZ c2 i) = false := by
          by_cases ey : rowY c1 i = rowY c2 i
          · simp [ey, show rowZ c1 i ≠ rowZ c2 i from fun ez => he ⟨ey, ez⟩]
          · simp [ey]
        dsimp only
        rw [hne_b]
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, bne_iff_ne]
        have hs := hcc i i hi hi
        simp only [compatCellN, Bool.or_eq_true, Bool.and_eq_true,
          noSharedPair, beq_iff_eq] at hs
        have hneq_yz : rowY c1 i ≠ rowY c2 i ∧ rowZ c1 i ≠ rowZ c2 i := by
          rcases hs with ⟨⟨_, e1⟩, e2⟩ | ⟨⟨h1, h2⟩, _⟩
          · exact absurd ⟨e1, e2⟩ he
          · exact ⟨fun ey => by simp [ey] at h1, fun ez => by simp [ez] at h2⟩
        refine ⟨hneq_yz, (hbit_iff (rowY c1 i) (rowZ c1 i) (isPerm6_lt hy1 i hi) (isPerm6_lt hz1 i hi)).mpr fun j hj ⟨ey, ez⟩ => ?_⟩
        have hjc := hcc i j hi hj
        simp only [compatCellN, Bool.or_eq_true, Bool.and_eq_true,
          noSharedPair, beq_iff_eq] at hjc
        rcases hjc with ⟨⟨eij, _⟩, _⟩ | ⟨_, h3⟩
        · subst eij; exact he ⟨ey.symm, ez.symm⟩
        · exact h3 ⟨ey.symm,ez.symm⟩
    exact ⟨⟨⟨⟨⟨⟨hov, hat 0 (by decide)⟩, hat 1 (by decide)⟩, hat 2 (by decide)⟩,
      hat 3 (by decide)⟩, hat 4 (by decide)⟩, hat 5 (by decide)⟩

set_option maxRecDepth 8192 in
theorem pairOkCode_actCode {w v c1 c2 : Nat} (hw : validSym w = true)
    (h1 : isMatch c1 = true) (h2 : isMatch c2 = true)
    (hp : pairOkCode v c1 c2 = true) :
    pairOkCode v (actCode w c1) (actCode w c2) = true := by
  have hm1 := isMatch_actCode hw h1
  have hm2 := isMatch_actCode hw h2
  obtain ⟨hov, hcc⟩ := (pairOkCode_iff_cells h1 h2).mp hp
  refine (pairOkCode_iff_cells hm1 hm2).mpr ⟨by rw [ovCode_actCode hw h1 h2]; exact hov, ?_⟩
  intro i j hi hj
  obtain ⟨a, ha, ha_eq⟩ := (cellInRow_actCode hw h1 i (rowY (actCode w c1) i) (rowZ (actCode w c1) i)).mp (by simp [cellInRow, hi])
  obtain ⟨b, hb, hb_eq⟩ := (cellInRow_actCode hw h2 j (rowY (actCode w c2) j) (rowZ (actCode w c2) j)).mp (by simp [cellInRow, hj])
  have hc_ab := hcc a b ha hb
  -- `renCell w` preserves `compatCellN` (injective on each coordinate, permutes axes)
  have ⟨hm, hx, hy, hz⟩ := validSym_parts hw
  have h1y := isPerm6_lt (isMatch_parts h1).2.1 a ha
  have h1z := isPerm6_lt (isMatch_parts h1).2.2 a ha
  have h2y := isPerm6_lt (isMatch_parts h2).2.1 b hb
  have h2z := isPerm6_lt (isMatch_parts h2).2.2 b hb
  have hren_compat : compatCellN
      (renCell w a (rowY c1 a) (rowZ c1 a)).1 (renCell w a (rowY c1 a) (rowZ c1 a)).2.1 (renCell w a (rowY c1 a) (rowZ c1 a)).2.2
      (renCell w b (rowY c2 b) (rowZ c2 b)).1 (renCell w b (rowY c2 b) (rowZ c2 b)).2.1 (renCell w b (rowY c2 b) (rowZ c2 b)).2.2 = true := by
    simp only [compatCellN, Bool.or_eq_true, Bool.and_eq_true, noSharedPair, beq_iff_eq] at hc_ab ⊢
    rcases hc_ab with ⟨⟨e1, e2⟩, e3⟩ | ⟨⟨h12, h13⟩, h23⟩
    · left; rw [e2, e3, e1]; exact ⟨⟨rfl, rfl⟩, rfl⟩
    · right
      unfold renCell
      match symM w, hm with
      | 0, _ =>
        simp only [axisN]
        refine ⟨⟨fun ⟨p, q⟩ => h12 ⟨isPerm6_inj hx _ _ ha hb p, isPerm6_inj hy _ _ h1y h2y q⟩,
                 fun ⟨p, q⟩ => h13 ⟨isPerm6_inj hx _ _ ha hb p, isPerm6_inj hz _ _ h1z h2z q⟩⟩,
                fun ⟨p, q⟩ => h23 ⟨isPerm6_inj hy _ _ h1y h2y p, isPerm6_inj hz _ _ h1z h2z q⟩⟩
      | 1, _ =>
        simp only [axisN]
        refine ⟨⟨fun ⟨p, q⟩ => h13 ⟨isPerm6_inj hx _ _ ha hb p, isPerm6_inj hy _ _ h1z h2z q⟩,
                 fun ⟨p, q⟩ => h12 ⟨isPerm6_inj hx _ _ ha hb p, isPerm6_inj hz _ _ h1y h2y q⟩⟩,
                fun ⟨p, q⟩ => h23 ⟨isPerm6_inj hz _ _ h1y h2y q, isPerm6_inj hy _ _ h1z h2z p⟩⟩
      | 2, _ =>
        simp only [axisN]
        refine ⟨⟨fun ⟨p, q⟩ => h12 ⟨isPerm6_inj hy _ _ ha hb q, isPerm6_inj hx _ _ h1y h2y p⟩,
                 fun ⟨p, q⟩ => h23 ⟨isPerm6_inj hx _ _ h1y h2y p, isPerm6_inj hz _ _ h1z h2z q⟩⟩,
                fun ⟨p, q⟩ => h13 ⟨isPerm6_inj hy _ _ ha hb p, isPerm6_inj hz _ _ h1z h2z q⟩⟩
      | 3, _ =>
        simp only [axisN]
        refine ⟨⟨fun ⟨p, q⟩ => h23 ⟨isPerm6_inj hx _ _ h1y h2y p, isPerm6_inj hy _ _ h1z h2z q⟩,
                 fun ⟨p, q⟩ => h12 ⟨isPerm6_inj hz _ _ ha hb q, isPerm6_inj hx _ _ h1y h2y p⟩⟩,
                fun ⟨p, q⟩ => h13 ⟨isPerm6_inj hz _ _ ha hb q, isPerm6_inj hy _ _ h1z h2z p⟩⟩
      | 4, _ =>
        simp only [axisN]
        refine ⟨⟨fun ⟨p, q⟩ => h13 ⟨isPerm6_inj hy _ _ ha hb q, isPerm6_inj hx _ _ h1z h2z p⟩,
                 fun ⟨p, q⟩ => h23 ⟨isPerm6_inj hz _ _ h1y h2y q, isPerm6_inj hx _ _ h1z h2z p⟩⟩,
                fun ⟨p, q⟩ => h12 ⟨isPerm6_inj hy _ _ ha hb p, isPerm6_inj hz _ _ h1y h2y q⟩⟩
      | 5, _ =>
        simp only [axisN]
        refine ⟨⟨fun ⟨p, q⟩ => h23 ⟨isPerm6_inj hy _ _ h1y h2y q, isPerm6_inj hx _ _ h1z h2z p⟩,
                 fun ⟨p, q⟩ => h13 ⟨isPerm6_inj hz _ _ ha hb q, isPerm6_inj hx _ _ h1z h2z p⟩⟩,
                fun ⟨p, q⟩ => h12 ⟨isPerm6_inj hz _ _ ha hb q, isPerm6_inj hy _ _ h1y h2y p⟩⟩
  rw [ha_eq, hb_eq] at hren_compat
  exact hren_compat

set_option maxRecDepth 8192 in
theorem validCode_of_pairOk_diag {v c : Nat} (hm : isMatch c = true)
    (hp : pairOkCode v diagCode c = true) : validCode c = true := by
  have hd : isMatch diagCode = true := isMatch_of_validCode Leaf_S0b_H1_H1_OMA.leaf_diag_valid
  obtain ⟨_, hcc⟩ := (pairOkCode_iff_cells hd hm).mp hp
  obtain ⟨hclt, hpy, hpz⟩ := isMatch_parts hm
  have hleg : ∀ i, i < 6 → legalN i (rowY c i) (rowZ c i) = true := by
    intro i hi
    have hdiag_i : rowY diagCode i = i ∧ rowZ diagCode i = i := by
      match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => decide
    have hc := hcc i i hi hi
    rw [hdiag_i.1, hdiag_i.2] at hc
    simp only [compatCellN, legalN, Bool.or_eq_true, Bool.and_eq_true,
      noSharedPair, beq_iff_eq, bne_iff_ne] at hc ⊢
    rcases hc with ⟨⟨_, e1⟩, e2⟩ | ⟨⟨h1, h2⟩, h3⟩
    · left; exact ⟨e1, e1.symm.trans e2⟩
    · right
      have hy_lt : rowY c i < 6 := isPerm6_lt hpy i hi
      have hne_yz : rowY c i ≠ rowZ c i := by
        intro eyz
        have hcy := hcc (rowY c i) i hy_lt hi
        have hdiag_y : rowY diagCode (rowY c i) = rowY c i ∧ rowZ diagCode (rowY c i) = rowY c i := by
          match rowY c i, hy_lt with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => decide
        rw [hdiag_y.1, hdiag_y.2, eyz] at hcy
        simp only [compatCellN, Bool.or_eq_true, Bool.and_eq_true, noSharedPair, beq_iff_eq] at hcy
        rcases hcy with ⟨⟨eiy, _⟩, _⟩ | ⟨_, h23⟩
        · exact h1 ⟨trivial, (eyz.trans eiy).symm⟩
        · exact h23 ⟨trivial,trivial⟩

      exact ⟨⟨fun e => h1 ⟨trivial,e⟩, hne_yz⟩, fun e => h2 ⟨trivial,e⟩⟩
  simp only [validCode, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨hclt, hpy⟩, hpz⟩, hleg 0 (by decide)⟩, hleg 1 (by decide)⟩,
    hleg 2 (by decide)⟩, hleg 3 (by decide)⟩, hleg 4 (by decide)⟩, hleg 5 (by decide)⟩

set_option maxRecDepth 8192 in
theorem ne_of_ov_le_3 {c1 c2 : Nat} (_hm : isMatch c1 = true) (hov : ovCode c1 c2 ≤ 3) : c1 ≠ c2 := by
  intro he; subst he
  have h6 : ovCode c1 c1 = 6 := by unfold ovCode ovStep; simp
  omega

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem mem_smartCode_of_valid {p c : Nat} (hc : validCode c = true) (hp : isMatch p = true)
    (a b : Nat) (hpd : pairOkCode a diagCode c = true) (hpp : pairOkCode b p c = true) :
    c ∈ smartCode p [0, 1, 2, 3, 4, 5] [0, 1, 2, 3, 4, 5] [0, 1, 2, 3, 4, 5] a b := by
  have hcm := isMatch_of_validCode hc
  obtain ⟨_, hpy, hpz⟩ := isMatch_parts hcm
  have hhd := (pairOkCode_iff_cells (isMatch_of_validCode Leaf_S0b_H1_H1_OMA.leaf_diag_valid) hcm).mp hpd
  have hhp := (pairOkCode_iff_cells hp hcm).mp hpp
  -- Walk `xs = [0..5]` picking `y = rowY c x`, `z = rowZ c x` at each step!
  have hstep : ∀ (xs ys zs : List Nat) (ka kb : Nat),
      (∀ x ∈ xs, x < 6 ∧ rowY c x ∈ ys ∧ rowZ c x ∈ zs) →
      xs.Nodup →
      ((xs.filter (fun x => cellInRow diagCode x (rowY c x) (rowZ c x))).length ≤ ka) →
      ((xs.filter (fun x => cellInRow p x (rowY c x) (rowZ c x))).length ≤ kb) →
      (xs.foldr (fun x rest => rest ||| cellBits x (rowY c x) (rowZ c x)) 0) ∈ smartCode p xs ys zs ka kb := by
    intro xs
    induction xs with
    | nil => intro ys zs ka kb _ _ _ _; simp [smartCode]
    | cons x xs ih =>
      intro ys zs ka kb hmem hnd hka hkb
      simp only [List.mem_cons, forall_eq_or_imp] at hmem
      rcases hmem with ⟨⟨hx, hyx, hzx⟩, hrest⟩
      have hnd_p := List.nodup_cons.mp hnd
      have hleg : legalN x (rowY c x) (rowZ c x) = true := by
        simp only [validCode, Bool.and_eq_true] at hc
        match x, hx with
        | 0, _ => exact hc.1.1.1.1.1.2
        | 1, _ => exact hc.1.1.1.1.2
        | 2, _ => exact hc.1.1.1.2
        | 3, _ => exact hc.1.1.2
        | 4, _ => exact hc.1.2
        | 5, _ => exact hc.2
      have hal_d : allowedN ka x (rowY c x) (rowZ c x) diagCode = true := by
        have hok_c : ∀ j, j < 6 → compatCellN x (rowY c x) (rowZ c x) j (rowY diagCode j) (rowZ diagCode j) = true := by
          intro j hj
          have h := hhd.2 j x hj hx
          simp only [compatCellN, Bool.or_eq_true, Bool.and_eq_true, noSharedPair, beq_iff_eq] at h ⊢
          rcases h with ⟨⟨e1, e2⟩, e3⟩ | ⟨⟨q1, q2⟩, q3⟩
          · left; exact ⟨⟨e1.symm, e2.symm⟩, e3.symm⟩
          · right; exact ⟨⟨fun ⟨u, v⟩ => q1 ⟨u.symm, v.symm⟩, fun ⟨u, v⟩ => q2 ⟨u.symm, v.symm⟩⟩,
                          fun ⟨u, v⟩ => q3 ⟨u.symm, v.symm⟩⟩
        have hka_pos : (!cellInRow diagCode x (rowY c x) (rowZ c x) || decide (0 < ka)) = true := by
          cases hin : cellInRow diagCode x (rowY c x) (rowZ c x)
          · simp
          · simp only [List.filter_cons, hin, if_true, List.length_cons] at hka
            simp; omega
        simp only [allowedN, Bool.and_eq_true]
        exact ⟨⟨⟨⟨⟨⟨hka_pos, hok_c 0 (by decide)⟩, hok_c 1 (by decide)⟩, hok_c 2 (by decide)⟩,
          hok_c 3 (by decide)⟩, hok_c 4 (by decide)⟩, hok_c 5 (by decide)⟩
      have hal_p : allowedN kb x (rowY c x) (rowZ c x) p = true := by
        have hok_c : ∀ j, j < 6 → compatCellN x (rowY c x) (rowZ c x) j (rowY p j) (rowZ p j) = true := by
          intro j hj
          have h := hhp.2 j x hj hx
          simp only [compatCellN, Bool.or_eq_true, Bool.and_eq_true, noSharedPair, beq_iff_eq] at h ⊢
          rcases h with ⟨⟨e1, e2⟩, e3⟩ | ⟨⟨q1, q2⟩, q3⟩
          · left; exact ⟨⟨e1.symm, e2.symm⟩, e3.symm⟩
          · right; exact ⟨⟨fun ⟨u, v⟩ => q1 ⟨u.symm, v.symm⟩, fun ⟨u, v⟩ => q2 ⟨u.symm, v.symm⟩⟩,
                          fun ⟨u, v⟩ => q3 ⟨u.symm, v.symm⟩⟩
        have hkb_pos : (!cellInRow p x (rowY c x) (rowZ c x) || decide (0 < kb)) = true := by
          cases hin : cellInRow p x (rowY c x) (rowZ c x)
          · simp
          · simp only [List.filter_cons, hin, if_true, List.length_cons] at hkb
            simp; omega
        simp only [allowedN, Bool.and_eq_true]
        exact ⟨⟨⟨⟨⟨⟨hkb_pos, hok_c 0 (by decide)⟩, hok_c 1 (by decide)⟩, hok_c 2 (by decide)⟩,
          hok_c 3 (by decide)⟩, hok_c 4 (by decide)⟩, hok_c 5 (by decide)⟩
      have hrest' : ∀ x' ∈ xs, x' < 6 ∧ rowY c x' ∈ ys.erase (rowY c x) ∧ rowZ c x' ∈ zs.erase (rowZ c x) := by
        intro x' hx'
        have ⟨hx'lt, hy'm, hz'm⟩ := hrest x' hx'
        have hne_xx' : x' ≠ x := fun e => hnd_p.1 (e ▸ hx')
        refine ⟨hx'lt, (List.mem_erase_of_ne (fun e => hne_xx' (isPerm6_inj hpy x' x hx'lt hx e))).mpr hy'm,
          (List.mem_erase_of_ne (fun e => hne_xx' (isPerm6_inj hpz x' x hx'lt hx e))).mpr hz'm⟩
      have hka' : (xs.filter (fun z => cellInRow diagCode z (rowY c z) (rowZ c z))).length ≤ nextN ka x (rowY c x) (rowZ c x) diagCode := by
        unfold nextN; simp only [List.filter_cons] at hka
        cases hin : cellInRow diagCode x (rowY c x) (rowZ c x) <;> simp [hin] at hka ⊢ <;> omega
      have hkb' : (xs.filter (fun z => cellInRow p z (rowY c z) (rowZ c z))).length ≤ nextN kb x (rowY c x) (rowZ c x) p := by
        unfold nextN; simp only [List.filter_cons] at hkb
        cases hin : cellInRow p x (rowY c x) (rowZ c x) <;> simp [hin] at hkb ⊢ <;> omega
      have hrec := ih (ys.erase (rowY c x)) (zs.erase (rowZ c x)) _ _ hrest' hnd_p.2 hka' hkb'
      simp only [smartCode, List.mem_flatMap]
      refine ⟨rowY c x, hyx, rowZ c x, hzx, ?_⟩
      simp only [hleg, hal_d, hal_p, Bool.and_self, if_true, List.mem_map]
      exact ⟨_, hrec, rfl⟩
  have heq_fold : ([0,1,2,3,4,5].foldr (fun x rest => rest ||| cellBits x (rowY c x) (rowZ c x)) 0) = c := by
    have hlt := (isMatch_parts hcm).1
    have hcb_lt : ∀ i, i < 6 → cellBits i (rowY c i) (rowZ c i) < 2 ^ 36 := fun i hi => by
      have hb := isPerm6_lt hpy i hi; have hd := isPerm6_lt hpz i hi
      rw [cellBits_eq hb hd, show (2 : Nat) ^ 36 = 68719476736 by decide]
      match i, hi with
      | 0, _ => change (_ * 1) < 68719476736; omega
      | 1, _ => change (_ * 64) < 68719476736; omega
      | 2, _ => change (_ * 4096) < 68719476736; omega
      | 3, _ => change (_ * 262144) < 68719476736; omega
      | 4, _ => change (_ * 16777216) < 68719476736; omega
      | 5, _ => change (_ * 1073741824) < 68719476736; omega
    have hfl : ([0,1,2,3,4,5].foldr (fun x rest => rest ||| cellBits x (rowY c x) (rowZ c x)) 0) < (1 <<< 36) := by
      rw [show (1 <<< 36 : Nat) = 2 ^ 36 by decide]
      simp only [List.foldr_cons, List.foldr_nil, Nat.zero_or]
      exact or_lt_two_pow (or_lt_two_pow (or_lt_two_pow (or_lt_two_pow
        (or_lt_two_pow (hcb_lt 5 (by decide)) (hcb_lt 4 (by decide))) (hcb_lt 3 (by decide)))
        (hcb_lt 2 (by decide))) (hcb_lt 1 (by decide))) (hcb_lt 0 (by decide))
    have hrowY_or : ∀ a b k, rowY (a ||| b) k = rowY a k ||| rowY b k := fun a b k => by
      unfold rowY; rw [Nat.shiftRight_or_distrib, Nat.and_or_distrib_right]
    have hrowZ_or : ∀ a b k, rowZ (a ||| b) k = rowZ a k ||| rowZ b k := fun a b k => by
      unfold rowZ; rw [Nat.shiftRight_or_distrib, Nat.and_or_distrib_right]
    refine code_ext hfl hlt (fun k hk => ?_) (fun k hk => ?_)
    · simp only [List.foldr_cons, List.foldr_nil, Nat.zero_or, hrowY_or,
        cellBits_rowY 0 _ _ k (by decide) (isPerm6_lt hpy 0 (by decide)) (isPerm6_lt hpz 0 (by decide)) hk,
        cellBits_rowY 1 _ _ k (by decide) (isPerm6_lt hpy 1 (by decide)) (isPerm6_lt hpz 1 (by decide)) hk,
        cellBits_rowY 2 _ _ k (by decide) (isPerm6_lt hpy 2 (by decide)) (isPerm6_lt hpz 2 (by decide)) hk,
        cellBits_rowY 3 _ _ k (by decide) (isPerm6_lt hpy 3 (by decide)) (isPerm6_lt hpz 3 (by decide)) hk,
        cellBits_rowY 4 _ _ k (by decide) (isPerm6_lt hpy 4 (by decide)) (isPerm6_lt hpz 4 (by decide)) hk,
        cellBits_rowY 5 _ _ k (by decide) (isPerm6_lt hpy 5 (by decide)) (isPerm6_lt hpz 5 (by decide)) hk]
      have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    · simp only [List.foldr_cons, List.foldr_nil, Nat.zero_or, hrowZ_or,
        cellBits_rowZ 0 _ _ k (by decide) (isPerm6_lt hpy 0 (by decide)) (isPerm6_lt hpz 0 (by decide)) hk,
        cellBits_rowZ 1 _ _ k (by decide) (isPerm6_lt hpy 1 (by decide)) (isPerm6_lt hpz 1 (by decide)) hk,
        cellBits_rowZ 2 _ _ k (by decide) (isPerm6_lt hpy 2 (by decide)) (isPerm6_lt hpz 2 (by decide)) hk,
        cellBits_rowZ 3 _ _ k (by decide) (isPerm6_lt hpy 3 (by decide)) (isPerm6_lt hpz 3 (by decide)) hk,
        cellBits_rowZ 4 _ _ k (by decide) (isPerm6_lt hpy 4 (by decide)) (isPerm6_lt hpz 4 (by decide)) hk,
        cellBits_rowZ 5 _ _ k (by decide) (isPerm6_lt hpy 5 (by decide)) (isPerm6_lt hpz 5 (by decide)) hk]
      have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  rw [← heq_fold]
  have hov_f : ∀ q, ([0,1,2,3,4,5].filter (fun x => cellInRow q x (rowY c x) (rowZ c x))).length = ovCode q c := by
    intro q
    rw [ovCode_eq_count, show List.range 6 = [0,1,2,3,4,5] by decide]
    exact congrArg List.length (List.filter_congr fun x hx => by
      have hxlt : x < 6 := by simp at hx; omega
      simp [cellInRow, hxlt])
  exact hstep [0,1,2,3,4,5] [0,1,2,3,4,5] [0,1,2,3,4,5] a b
    (fun x hx => by
      have hxlt : x < 6 := by simp at hx; omega
      have hylt := isPerm6_lt hpy x hxlt; have hzlt := isPerm6_lt hpz x hxlt
      exact ⟨hxlt, by simp; omega, by simp; omega⟩)
    (by decide)
    (by rw [hov_f]; exact hhd.1)
    (by rw [hov_f]; exact hhp.1)

set_option maxRecDepth 8192 in
theorem mem_rosterCodes_of_valid {p c : Nat} (hc : validCode c = true) (hp : isMatch p = true)
    (hpd : pairOkCode (ovCode diagCode p) diagCode c = true)
    (hpp : pairOkCode (ovCode diagCode p) p c = true) :
    c ∈ rosterCodes p :=
  mem_smartCode_of_valid hc hp (ovCode diagCode p) (ovCode diagCode p) hpd hpp

/-! ## 8. Complete helper lemmas bridging `Crossings` rows, `contains`, `relabels`, and `slim` -/

private theorem eraseDups_length_le {α : Type} [BEq α] (l : List α) : l.eraseDups.length ≤ l.length := by
  have hgo : ∀ n (xs : List α), xs.length ≤ n → xs.eraseDups.length ≤ xs.length := by
    intro n; induction n with
    | zero => intro xs hxs; cases xs with | nil => simp | cons _ _ => simp at hxs
    | succ n ih =>
      intro xs hxs; cases xs with
      | nil => simp
      | cons a as =>
        rw [List.eraseDups_cons, List.length_cons, List.length_cons]
        have hf : (as.filter fun b => !b == a).length ≤ as.length := List.length_filter_le _ _
        exact Nat.succ_le_succ (Nat.le_trans (ih _ (by simp at hxs; omega)) hf)
  exact hgo l.length l (Nat.le_refl _)

private theorem nodup_eraseDups_local {α : Type} [BEq α] [LawfulBEq α] (l : List α) : l.eraseDups.Nodup := by
  have hgo : ∀ n (xs : List α), xs.length ≤ n → xs.eraseDups.Nodup := by
    intro n; induction n with
    | zero => intro xs hxs; cases xs with | nil => simp | cons _ _ => simp at hxs
    | succ n ih =>
      intro xs hxs; cases xs with
      | nil => simp
      | cons a as =>
        rw [List.eraseDups_cons, List.nodup_cons]
        have hf : (as.filter fun b => !b == a).length ≤ as.length := List.length_filter_le _ _
        refine ⟨?_, ih _ (by simp at hxs; omega)⟩
        intro hmem
        have h' := List.mem_eraseDups.mp hmem
        simp only [List.mem_filter, Bool.not_eq_true'] at h'
        rw [beq_self_eq_true] at h'; cases h'.2
  exact hgo l.length l (Nat.le_refl _)

set_option maxRecDepth 8192 in
theorem mem_decodeRow_iff {c : Nat} (hc : isMatch c = true) (t : Crossings.C) :
    t ∈ decodeRow c ↔ cellInRow c t.1.val t.2.1.val t.2.2.val = true := by
  obtain ⟨_, hpy, hpz⟩ := isMatch_parts hc
  constructor
  · intro ht
    simp only [decodeRow, List.mem_map, List.mem_finRange, true_and] at ht
    rcases ht with ⟨i, rfl⟩
    simp [cellInRow, i.isLt, toFin6, Nat.mod_eq_of_lt (isPerm6_lt hpy i.val i.isLt),
      Nat.mod_eq_of_lt (isPerm6_lt hpz i.val i.isLt)]
  · intro hin
    simp only [cellInRow, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hin
    refine List.mem_map.mpr ⟨⟨t.1.val, t.1.isLt⟩, List.mem_finRange _, ?_⟩
    exact Prod.ext (Fin.ext rfl) (Prod.ext
      (Fin.ext (by simp [toFin6, hin.1.2, Nat.mod_eq_of_lt t.2.1.isLt]))
      (Fin.ext (by simp [toFin6, hin.2, Nat.mod_eq_of_lt t.2.2.isLt])))

private theorem rename_cell (w : Nat) (hw : validSym w = true) (c : Crossings.C) :
    Crossings.rename (toMove (symM w)) (toPermFun (symX w))
        (toPermFun (symY w)) (toPermFun (symZ w)) c =
    (toFin6 (renCell w c.1.val c.2.1.val c.2.2.val).1,
     toFin6 (renCell w c.1.val c.2.1.val c.2.2.val).2.1,
     toFin6 (renCell w c.1.val c.2.1.val c.2.2.val).2.2) := by
  obtain ⟨hm, _, _, _⟩ := validSym_parts hw
  unfold Crossings.rename toMove toPermFun renCell
  match symM w, hm with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => rfl

set_option maxRecDepth 8192 in
theorem cell_mem_of_actCode_eq {w r t_code : Nat} (hw : validSym w = true)
    (hr : isMatch r = true) (ht : isMatch t_code = true)
    (heq : actCode w r = t_code) (c : Crossings.C) (hc : c ∈ decodeRow r) :
    Crossings.rename (toMove (symM w)) (toPermFun (symX w))
      (toPermFun (symY w)) (toPermFun (symZ w)) c ∈ decodeRow t_code := by
  have hcr := (mem_decodeRow_iff hr c).mp hc
  simp only [cellInRow, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcr
  have hin : cellInRow t_code
      (renCell w c.1.val c.2.1.val c.2.2.val).1
      (renCell w c.1.val c.2.1.val c.2.2.val).2.1
      (renCell w c.1.val c.2.1.val c.2.2.val).2.2 = true := by
    rw [← heq]
    exact (cellInRow_actCode hw hr _ _ _).mpr ⟨c.1.val, c.1.isLt, by simp [hcr.1.2, hcr.2]⟩
  have hlt := renCell_lt hw c.1.isLt c.2.1.isLt c.2.2.isLt
  dsimp only at hlt
  rw [rename_cell w hw c]
  apply (mem_decodeRow_iff ht _).mpr
  simpa only [toFin6, Nat.mod_eq_of_lt hlt.1, Nat.mod_eq_of_lt hlt.2.1,
    Nat.mod_eq_of_lt hlt.2.2] using hin

set_option maxRecDepth 8192 in
theorem cell_preimage_of_actCode_eq {w r t_code : Nat} (hw : validSym w = true)
    (hr : isMatch r = true) (ht : isMatch t_code = true)
    (heq : actCode w r = t_code) (c : Crossings.C) (hc : c ∈ decodeRow t_code) :
    ∃ x ∈ decodeRow r,
      Crossings.rename (toMove (symM w)) (toPermFun (symX w))
        (toPermFun (symY w)) (toPermFun (symZ w)) x = c := by
  have hct := (mem_decodeRow_iff ht c).mp hc
  rw [← heq] at hct
  obtain ⟨i, hi, hi_eq⟩ := (cellInRow_actCode hw hr _ _ _).mp hct
  obtain ⟨_, hpy, hpz⟩ := isMatch_parts hr
  let x : Crossings.C := (⟨i, hi⟩, ⟨rowY r i, isPerm6_lt hpy i hi⟩, ⟨rowZ r i, isPerm6_lt hpz i hi⟩)
  refine ⟨x, (mem_decodeRow_iff hr x).mpr (by simp [x, cellInRow, hi]), ?_⟩
  rw [rename_cell w hw x]
  change (toFin6 (renCell w i (rowY r i) (rowZ r i)).1,
    toFin6 (renCell w i (rowY r i) (rowZ r i)).2.1,
    toFin6 (renCell w i (rowY r i) (rowZ r i)).2.2) = c
  rw [hi_eq]
  exact Prod.ext (Fin.ext (Nat.mod_eq_of_lt c.1.isLt))
    (Prod.ext (Fin.ext (Nat.mod_eq_of_lt c.2.1.isLt)) (Fin.ext (Nat.mod_eq_of_lt c.2.2.isLt)))

set_option maxRecDepth 8192 in
theorem cells_len_le_30 (n : Nat) : (Crossings.cells n).length ≤ 30 := by
  have hord : ∀ (xs : List Crossings.C), (Crossings.ordered xs).length = xs.length := by
    intro xs
    have hins : ∀ x ys, (Crossings.insert x ys).length = ys.length + 1 := by
      intro x ys; induction ys with
      | nil => rfl
      | cons y ys ih => unfold Crossings.insert; split <;> simp [ih]
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      change (Crossings.insert x (Crossings.ordered xs)).length = xs.length + 1
      rw [hins, ih]
  unfold Crossings.cells
  rw [hord]
  refine Nat.le_trans (eraseDups_length_le _) ?_
  have hd6 : ∀ u, (Crossings.deckOf (Crossings.unpack n) u).length = 6 := fun u => by
    simp [Crossings.deckOf, List.length_finRange]
  simp only [List.length_flatMap]
  have : List.finRange 5 = [0, 1, 2, 3, 4] := by decide
  rw [this]; simp [hd6]

set_option maxRecDepth 8192 in
theorem cells_ne_nil (n : Nat) : Crossings.cells n ≠ [] := by
  intro he
  have hmem : Crossings.unpack n 0 0 ∈ Crossings.cells n := by
    unfold Crossings.cells
    refine (ordered_mem _ _).mpr (List.mem_eraseDups.mpr ?_)
    exact List.mem_flatMap.mpr ⟨0, List.mem_finRange _, List.mem_map.mpr ⟨0, List.mem_finRange _, rfl⟩⟩
  rw [he] at hmem; cases hmem

set_option maxRecDepth 8192 in
theorem contains_of_containsBadCode_rows {R : Crossings.Rows} {rows : List Nat} {n w : Nat}
    (hrows : ∀ r ∈ rows, isMatch r = true ∧ ∃ u : Crossings.U, R u = decodeRow r)
    (hbad : containsBadCode rows n w = true) :
    Crossings.contains R n := by
  simp only [containsBadCode, Bool.and_eq_true] at hbad
  have hw := hbad.1.1.1.1.1
  obtain ⟨hm, hx, hy, hz⟩ := validSym_parts hw
  refine ⟨cells_len_le_30 n, cells_ne_nil n, toMove (symM w),
    toPermFun (symX w), toPermFun (symY w), toPermFun (symZ w),
    toPermFun_injective hx, toPermFun_injective hy, toPermFun_injective hz, ?_⟩
  intro t ht
  obtain ⟨u, i, htu⟩ := cells_unpack_exists n t ht
  subst htu
  have hentry : badEntryOk rows w n u.val i.val = true := by
    have hblk : badBlockOk rows w n u.val = true := by
      match u.val, u.isLt with
      | 0, _ => exact hbad.1.1.1.1.2
      | 1, _ => exact hbad.1.1.1.2
      | 2, _ => exact hbad.1.1.2
      | 3, _ => exact hbad.1.2
      | 4, _ => exact hbad.2
    simp only [badBlockOk, Bool.and_eq_true] at hblk
    match i.val, i.isLt with
    | 0, _ => exact hblk.1.1.1.1.1
    | 1, _ => exact hblk.1.1.1.1.2
    | 2, _ => exact hblk.1.1.1.2
    | 3, _ => exact hblk.1.1.2
    | 4, _ => exact hblk.1.2
    | 5, _ => exact hblk.2
  simp only [badEntryOk, cellInRows, List.any_eq_true] at hentry
  rcases hentry with ⟨r, hr, hc⟩
  obtain ⟨hmr, ru, hru⟩ := hrows r hr
  let x := n >>> (36 * u.val + 6 * i.val)
  let v := renCell w i.val (oct6 x) (oct6 (x >>> 3))
  have hv : v.1 < 6 ∧ v.2.1 < 6 ∧ v.2.2 < 6 :=
    renCell_lt hw i.isLt (Crossings.oct x).isLt (Crossings.oct (x >>> 3)).isLt
  refine ⟨ru, ?_⟩
  rw [hru, rename_cell w hw]
  apply (mem_decodeRow_iff hmr _).mpr
  change cellInRow r (v.1 % 6) (v.2.1 % 6) (v.2.2 % 6) = true
  rw [Nat.mod_eq_of_lt hv.1, Nat.mod_eq_of_lt hv.2.1, Nat.mod_eq_of_lt hv.2.2]
  exact hc

set_option maxRecDepth 32768 in
private theorem pack_eq_decodeRow_generic {p a b c : List Crossings.C}
    {d cp ca cb cc : Nat} (hd : Crossings.diag = decodeRow d)
    (hp : p = decodeRow cp) (ha : a = decodeRow ca)
    (hb : b = decodeRow cb) (hc : c = decodeRow cc)
    (u : Crossings.U) :
    Crossings.pack p a b c u = decodeRow (rowAt5 d cp ca cb cc u.val) := by
  unfold Crossings.pack
  match u.val, u.isLt with
  | 0, _ => exact hd
  | 1, _ => exact hp
  | 2, _ => exact ha
  | 3, _ => exact hb
  | 4, _ => exact hc

theorem pack_eq_decodeRow {p a b c : List Crossings.C}
    (hp : p = decodeRow (encodeRow p)) (ha : a = decodeRow (encodeRow a))
    (hb : b = decodeRow (encodeRow b)) (hc : c = decodeRow (encodeRow c))
    (u : Crossings.U) :
    Crossings.pack p a b c u = decodeRow (rowAt5 diagCode (encodeRow p) (encodeRow a) (encodeRow b) (encodeRow c) u.val) := by
  exact pack_eq_decodeRow_generic decodeRow_diag.symm hp ha hb hc u

private def selectedCell (b0 b1 b2 b3 b4 : Bool) (i : Crossings.U) : Bool :=
  match i.val with
  | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | _ => b4

private theorem counts_five : ∀ b0 b1 b2 b3 b4 : Bool,
    (if b0 then 1 else 0) + (if b1 then 1 else 0) + (if b2 then 1 else 0) +
    (if b3 then 1 else 0) + (if b4 then 1 else 0) = 5 →
    ∀ i : Crossings.U, selectedCell b0 b1 b2 b3 b4 i = true := by decide +kernel

private theorem counts_four : ∀ b0 b1 b2 b3 b4 : Bool,
    (if b0 then 1 else 0) + (if b1 then 1 else 0) + (if b2 then 1 else 0) +
    (if b3 then 1 else 0) + (if b4 then 1 else 0) = 4 →
    ∃ a : Crossings.U, ∀ i : Crossings.U, i ≠ a → selectedCell b0 b1 b2 b3 b4 i = true :=
  by decide +kernel

private theorem selectedCell_row (r0 r1 r2 r3 r4 x y z : Nat) (i : Crossings.U) :
    selectedCell (cellInRow r0 x y z) (cellInRow r1 x y z) (cellInRow r2 x y z)
      (cellInRow r3 x y z) (cellInRow r4 x y z) i =
    cellInRow (rowAt5 r0 r1 r2 r3 r4 i.val) x y z := by
  unfold selectedCell
  match i.val, i.isLt with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => rfl

private theorem decode_member {r x y z : Nat} (hx : x < 6)
    (h : cellInRow r x y z = true) :
    (⟨x, hx⟩, toFin6 y, toFin6 z) ∈ decodeRow r := by
  simp only [cellInRow, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  refine List.mem_map.mpr ⟨⟨x, hx⟩, List.mem_finRange _, ?_⟩
  rw [← h.1.2, ← h.2]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem not_slim_of_notSlimWitness {r0 r1 r2 r3 r4 : Nat}
    (h : notSlimWitness r0 r1 r2 r3 r4 = true) :
    ¬ Crossings.slim (fun u : Crossings.U => decodeRow (rowAt5 r0 r1 r2 r3 r4 u.val)) := by
  intro ⟨hno5, huniq4⟩
  unfold notSlimWitness at h
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with h5 | h4
  · simp only [has5InRow, Bool.or_eq_true, beq_iff_eq] at h5
    have ⟨i, hi, hc5⟩ : ∃ i, i < 6 ∧ countCell5 r0 r1 r2 r3 r4 i (rowY r0 i) (rowZ r0 i) = 5 := by
      rcases h5 with ((((c | c) | c) | c) | c) | c
      · exact ⟨0, by decide, c⟩
      · exact ⟨1, by decide, c⟩
      · exact ⟨2, by decide, c⟩
      · exact ⟨3, by decide, c⟩
      · exact ⟨4, by decide, c⟩
      · exact ⟨5, by decide, c⟩
    obtain ⟨u, hu⟩ := hno5 (⟨i, hi⟩, toFin6 (rowY r0 i), toFin6 (rowZ r0 i))
    have hd := counts_five (cellInRow r0 i (rowY r0 i) (rowZ r0 i))
      (cellInRow r1 i (rowY r0 i) (rowZ r0 i)) (cellInRow r2 i (rowY r0 i) (rowZ r0 i))
      (cellInRow r3 i (rowY r0 i) (rowZ r0 i)) (cellInRow r4 i (rowY r0 i) (rowZ r0 i)) hc5 u
    rw [selectedCell_row] at hd
    exact hu (decode_member hi hd)
  · let ds := dup4Cells r0 r1 r2 r3 r4 r0 ++ dup4Cells r0 r1 r2 r3 r4 r1
    have hdup (r : Nat) (t : Nat × Nat × Nat) (ht : t ∈ dup4Cells r0 r1 r2 r3 r4 r) :
        t.1 < 6 ∧ countCell5 r0 r1 r2 r3 r4 t.1 t.2.1 t.2.2 = 4 := by
      simp only [dup4Cells, List.mem_flatMap, List.mem_range] at ht
      obtain ⟨i, hi, hm⟩ := ht
      split at hm
      · next hcnt =>
        obtain rfl := List.mem_singleton.mp hm
        exact ⟨hi, beq_iff_eq.mp hcnt⟩
      · cases hm
    have hits (t : Nat × Nat × Nat) (ht : t ∈ ds.eraseDups) :
        t.1 < 6 ∧ ∃ a : Crossings.U, ∀ i : Crossings.U, i ≠ a →
          cellInRow (rowAt5 r0 r1 r2 r3 r4 i.val) t.1 t.2.1 t.2.2 = true := by
      have hcnt : t.1 < 6 ∧ countCell5 r0 r1 r2 r3 r4 t.1 t.2.1 t.2.2 = 4 :=
        (List.mem_append.mp (List.mem_eraseDups.mp ht)).elim (hdup r0 t) (hdup r1 t)
      let test (r : Nat) := cellInRow r t.1 t.2.1 t.2.2
      obtain ⟨a, ha⟩ := counts_four (test r0) (test r1) (test r2) (test r3) (test r4) hcnt.2
      refine ⟨hcnt.1, a, fun i hi => ?_⟩
      rw [← selectedCell_row]
      exact ha i hi
    change 2 ≤ ds.eraseDups.length at h4
    have hn := nodup_eraseDups_local ds
    match he : ds.eraseDups with
    | [] | [_] => rw [he] at h4; simp at h4
    | t :: s :: rest =>
      rw [he] at hn
      have hm : t ∈ ds.eraseDups := by rw [he]; exact List.mem_cons_self
      have hs : s ∈ ds.eraseDups := by rw [he]; exact List.mem_cons_of_mem _ List.mem_cons_self
      obtain ⟨ht, a, ha⟩ := hits t hm
      obtain ⟨hs', b, hb⟩ := hits s hs
      have eq := huniq4 (⟨t.1, ht⟩, toFin6 t.2.1, toFin6 t.2.2)
        (⟨s.1, hs'⟩, toFin6 s.2.1, toFin6 s.2.2)
        ⟨a, fun i hi => decode_member ht (ha i hi)⟩
        ⟨b, fun i hi => decode_member hs' (hb i hi)⟩
      have ex : t.1 = s.1 := congrArg (fun c : Crossings.C => c.1.val) eq
      have common : ∀ a b : Crossings.U, ∃ i : Crossings.U, i ≠ a ∧ i ≠ b := by decide +kernel
      obtain ⟨i, ia, ib⟩ := common a b
      have h1 := ha i ia
      have h2 := hb i ib
      rw [ex] at h1
      simp only [cellInRow, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1 h2
      have ets : t = s := Prod.ext ex (Prod.ext (h1.1.2.symm.trans h2.1.2) (h1.2.symm.trans h2.2))
      exact (List.nodup_cons.mp hn).1 (List.mem_cons.mpr (Or.inl ets))

set_option maxRecDepth 8192 in
theorem slim_rows_iff_of_perm_act {w r0 r1 r2 r3 r4 s0 s1 s2 s3 s4 : Nat}
    (hw : validSym w = true)
    (hr : ∀ u : Crossings.U, isMatch (rowAt5 r0 r1 r2 r3 r4 u.val) = true)
    (hs : ∀ u : Crossings.U, isMatch (rowAt5 s0 s1 s2 s3 s4 u.val) = true)
    (hbi : ∃ p : Crossings.U → Crossings.U, Function.Injective p ∧ (∀ i, ∃ j, p j = i) ∧
      ∀ u : Crossings.U, actCode w (rowAt5 r0 r1 r2 r3 r4 u.val) = rowAt5 s0 s1 s2 s3 s4 (p u).val) :
    Crossings.slim (fun u : Crossings.U => decodeRow (rowAt5 r0 r1 r2 r3 r4 u.val)) ↔
    Crossings.slim (fun u : Crossings.U => decodeRow (rowAt5 s0 s1 s2 s3 s4 u.val)) := by
  obtain ⟨pf, hpinj, hpsurj, hpeq⟩ := hbi
  let f (t : Crossings.C) := Crossings.rename (toMove (symM w)) (toPermFun (symX w)) (toPermFun (symY w)) (toPermFun (symZ w)) t
  let g (t : Crossings.C) := Crossings.rename (toMove (symM (invSym w))) (toPermFun (symX (invSym w))) (toPermFun (symY (invSym w))) (toPermFun (symZ (invSym w))) t
  have hmem_f : ∀ t u, t ∈ decodeRow (rowAt5 r0 r1 r2 r3 r4 u.val) → f t ∈ decodeRow (rowAt5 s0 s1 s2 s3 s4 (pf u).val) :=
    fun t u ht => cell_mem_of_actCode_eq hw (hr u) (hs (pf u)) (hpeq u) t ht
  have hmem_g : ∀ t u, t ∈ decodeRow (rowAt5 s0 s1 s2 s3 s4 (pf u).val) → g t ∈ decodeRow (rowAt5 r0 r1 r2 r3 r4 u.val) :=
    fun t u ht => cell_mem_of_actCode_eq (validSym_invSym hw) (hs (pf u)) (hr u)
      (by rw [← hpeq u, actCode_invSym hw (hr u)]) t ht
  have rename_inj : ∀ w, validSym w = true →
      Function.Injective (Crossings.rename (toMove (symM w)) (toPermFun (symX w))
        (toPermFun (symY w)) (toPermFun (symZ w))) := by
    intro v hv
    obtain ⟨_,hx,hy,hz⟩ := validSym_parts hv
    have axis_inj : ∀ m, Function.Injective (Crossings.axis m) := by
      rintro m ⟨i,j,k⟩ ⟨x,y,z⟩ h
      cases m <;> simp only [Crossings.axis, Prod.mk.injEq] at h ⊢ <;>
        obtain ⟨e, f', g'⟩ := h <;> exact ⟨by assumption, by assumption, by assumption⟩
    intro a b h
    apply axis_inj (toMove (symM v))
    exact Prod.ext (toPermFun_injective hx (congrArg Prod.fst h))
      (Prod.ext (toPermFun_injective hy (congrArg (fun t => t.2.1) h))
        (toPermFun_injective hz (congrArg (fun t => t.2.2) h)))
  have finj : Function.Injective f := rename_inj w hw
  have ginj : Function.Injective g := rename_inj _ (validSym_invSym hw)

  constructor
  · rintro ⟨hno5, huniq4⟩
    refine ⟨fun t => ?_, fun t1 t2 ⟨a1, h1⟩ ⟨a2, h2⟩ => ?_⟩
    · obtain ⟨u, hu⟩ := hno5 (g t)
      exact ⟨pf u, fun ht => hu (hmem_g t u ht)⟩
    · obtain ⟨j1, rfl⟩ := hpsurj a1; obtain ⟨j2, rfl⟩ := hpsurj a2
      have eq_g := huniq4 (g t1) (g t2)
        ⟨j1, fun k hk => hmem_g t1 k (h1 (pf k) (fun e => hk (hpinj e)))⟩
        ⟨j2, fun k hk => hmem_g t2 k (h2 (pf k) (fun e => hk (hpinj e)))⟩
      exact ginj eq_g
  · rintro ⟨hno5, huniq4⟩
    refine ⟨fun t => ?_, fun t1 t2 ⟨a1, h1⟩ ⟨a2, h2⟩ => ?_⟩
    · obtain ⟨v, hv⟩ := hno5 (f t)
      obtain ⟨u, rfl⟩ := hpsurj v
      exact ⟨u, fun ht => hv (hmem_f t u ht)⟩
    · have eq_f := huniq4 (f t1) (f t2)
        ⟨pf a1, fun k hk => by obtain ⟨u, rfl⟩ := hpsurj k; exact hmem_f t1 u (h1 u (fun e => hk (congrArg pf e)))⟩
        ⟨pf a2, fun k hk => by obtain ⟨u, rfl⟩ := hpsurj k; exact hmem_f t2 u (h2 u (fun e => hk (congrArg pf e)))⟩
      exact finj eq_f

set_option maxRecDepth 8192 in
theorem good_all_isMatch : (List.range 11).all (fun g =>
    isMatch (unpackRow (Leaf_S0b_H1_H1_OMA.goodAt g) 0) && isMatch (unpackRow (Leaf_S0b_H1_H1_OMA.goodAt g) 1) &&
    isMatch (unpackRow (Leaf_S0b_H1_H1_OMA.goodAt g) 2) && isMatch (unpackRow (Leaf_S0b_H1_H1_OMA.goodAt g) 3) &&
    isMatch (unpackRow (Leaf_S0b_H1_H1_OMA.goodAt g) 4)) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem check_five_slots (P : Nat → Prop)
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (u : Crossings.U) :
    P u.val := by
  match u.val, u.isLt with
  | 0, _ => exact h0
  | 1, _ => exact h1
  | 2, _ => exact h2
  | 3, _ => exact h3
  | 4, _ => exact h4

private theorem check_five_rows {r0 r1 r2 r3 r4 : Nat}
    (h0 : isMatch r0 = true) (h1 : isMatch r1 = true) (h2 : isMatch r2 = true)
    (h3 : isMatch r3 = true) (h4 : isMatch r4 = true) (u : Crossings.U) :
    isMatch (rowAt5 r0 r1 r2 r3 r4 u.val) = true :=
  check_five_slots (fun i => isMatch (rowAt5 r0 r1 r2 r3 r4 i) = true) h0 h1 h2 h3 h4 u

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem slot_perm {pm : Nat} (hpm : isPerm5 pm = true) :
    ∃ q : Crossings.U → Crossings.U, Function.Injective q ∧ ∀ i, (q i).val = pmAt3 pm i.val := by
  simp only [isPerm5, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hpm
  rcases hpm with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hl0, hl1⟩, hl2⟩, hl3⟩, hl4⟩, hn01⟩, hn02⟩, hn03⟩, hn04⟩, hn12⟩, hn13⟩, hn14⟩, hn23⟩, hn24⟩, hn34⟩
  have hp_lt : ∀ i : Crossings.U, pmAt3 pm i.val < 5 := fun i => by
    rcases (by decide : ∀ x : Crossings.U, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4) i with rfl | rfl | rfl | rfl | rfl
    · exact hl0
    · exact hl1
    · exact hl2
    · exact hl3
    · exact hl4
  have hq_inj : Function.Injective (fun i : Crossings.U => (⟨pmAt3 pm i.val, hp_lt i⟩ : Crossings.U)) := by
    intro i j hij
    have hv : pmAt3 pm i.val = pmAt3 pm j.val := congrArg Fin.val hij
    have hu5 : ∀ x : Crossings.U, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by decide
    rcases hu5 i with rfl | rfl | rfl | rfl | rfl <;> rcases hu5 j with rfl | rfl | rfl | rfl | rfl
    all_goals first
      | rfl
      | exact absurd hv hn01 | exact absurd hv hn02 | exact absurd hv hn03 | exact absurd hv hn04
      | exact absurd hv hn12 | exact absurd hv hn13 | exact absurd hv hn14
      | exact absurd hv hn23 | exact absurd hv hn24 | exact absurd hv hn34
      | exact absurd hv.symm hn01 | exact absurd hv.symm hn02 | exact absurd hv.symm hn03 | exact absurd hv.symm hn04
      | exact absurd hv.symm hn12 | exact absurd hv.symm hn13 | exact absurd hv.symm hn14
      | exact absurd hv.symm hn23 | exact absurd hv.symm hn24 | exact absurd hv.symm hn34
  exact ⟨_, hq_inj, fun _ => rfl⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem unpack_slot (n : Nat) :
    ∀ i j, Crossings.unpack n i j =
      (j, toFin6 (rowY (unpackRow n i.val) j.val), toFin6 (rowZ (unpackRow n i.val) j.val)) := by
  have hmask : ∀ (x s : Nat), s + 3 ≤ 36 → ((x &&& ((1 <<< 36) - 1)) >>> s) &&& 7 = (x >>> s) % 8 := by
    intro x s hs
    rw [show (1 <<< 36 : Nat) - 1 = 2 ^ 36 - 1 by decide,
        Nat.and_two_pow_sub_one_eq_mod,
        show (7 : Nat) = 2 ^ 3 - 1 by decide,
        Nat.and_two_pow_sub_one_eq_mod,
        Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
        show (2 : Nat) ^ 3 = 8 by decide]
    have hpow : 2 ^ 36 = 2 ^ s * (8 * 2 ^ (36 - s - 3)) := by
      rw [show (8 : Nat) = 2 ^ 3 by decide, ← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
    have hdiv : (x % 2 ^ 36) / 2 ^ s = (x / 2 ^ s) % (8 * 2 ^ (36 - s - 3)) := by
      rw [hpow, Nat.mod_mul_right_div_self]
    rw [hdiv, Nat.mul_comm 8, Nat.mod_mul_left_mod]
  intro i j
  have hy : rowY (unpackRow n i.val) j.val = (n >>> (36 * i.val + 6 * j.val)) % 8 := by
    unfold rowY unpackRow
    rw [hmask _ (6 * j.val) (by have := j.isLt; omega), ← Nat.shiftRight_add]
  have hz : rowZ (unpackRow n i.val) j.val = ((n >>> (36 * i.val + 6 * j.val)) >>> 3) % 8 := by
    unfold rowZ unpackRow
    rw [hmask _ (6 * j.val + 3) (by have := j.isLt; omega), Nat.shiftRight_add _ (6 * j.val) 3, ← Nat.shiftRight_add _ (36 * i.val) (6 * j.val)]
  unfold Crossings.unpack toFin6 Crossings.oct
  rw [hy, hz]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem relabels_of_perm_act {p a b c : List Crossings.C} {w12 g pm w r0 r1 r2 r3 : Nat}
    (hg : g < 11)
    (hw12 : validSym w12 = true)
    (hp_eq : p = decodeRow (encodeRow p)) (ha_eq : a = decodeRow (encodeRow a))
    (hb_eq : b = decodeRow (encodeRow b)) (hc_eq : c = decodeRow (encodeRow c))
    (hm_p : isMatch (encodeRow p) = true) (hm_a : isMatch (encodeRow a) = true)
    (hm_b : isMatch (encodeRow b) = true) (hm_c : isMatch (encodeRow c) = true)
    (hperm : ∃ pf : Crossings.U → Crossings.U, Function.Injective pf ∧ (∀ i, ∃ j, pf j = i) ∧
      ∀ u : Crossings.U,
        actCode w12 (rowAt5 diagCode (encodeRow p) (encodeRow a) (encodeRow b) (encodeRow c) u.val) =
        rowAt5 r0 r1 r2 r3 (actCode w12 (encodeRow c)) (pf u).val)
    (hrel : relabelsGoodCode r0 r1 r2 r3 (actCode w12 (encodeRow c)) (Leaf_S0b_H1_H1_OMA.goodAt g) pm w = true) :
    Crossings.relabels (Crossings.pack p a b c) (Leaf_S0b_H1_H1_OMA.goodAt g) := by
  have hm_d : isMatch diagCode = true := isMatch_of_validCode Leaf_S0b_H1_H1_OMA.leaf_diag_valid
  have hg_m := List.all_eq_true.mp good_all_isMatch g (List.mem_range.mpr hg)
  simp only [Bool.and_eq_true] at hg_m
  have hgu : ∀ u : Crossings.U, isMatch (unpackRow (Leaf_S0b_H1_H1_OMA.goodAt g) u.val) = true := fun u => by
    exact check_five_slots (fun i => isMatch (unpackRow (Leaf_S0b_H1_H1_OMA.goodAt g) i) = true)
      hg_m.1.1.1.1 hg_m.1.1.1.2 hg_m.1.1.2 hg_m.1.2 hg_m.2 u
  obtain ⟨pf, hpinj, hpsurj, hpeq⟩ := hperm
  simp only [relabelsGoodCode, Bool.and_eq_true, beq_iff_eq] at hrel
  have hw := hrel.1.1.1.1.1.1
  have hpm := hrel.1.1.1.1.1.2
  obtain ⟨qf, hq_inj, hqval⟩ := slot_perm hpm
  let pe := Equiv.ofBijective pf ⟨hpinj,hpsurj⟩
  let rperm (i : Crossings.U) : Crossings.U := pe.symm (qf i)
  have hr_inj : Function.Injective rperm := pe.symm.injective.comp hq_inj
  have hr_surj : ∀ i, ∃ j, rperm j = i := Finite.injective_iff_surjective.mp hr_inj
  have hinv_pf_right (i : Crossings.U) : pf (rperm i) = qf i := pe.apply_symm_apply _

  let w' := compSym (invSym w12) w
  have hw' : validSym w' = true := validSym_compSym (validSym_invSym hw12) hw
  have hrow_r : ∀ u : Crossings.U,
      isMatch (rowAt5 diagCode (encodeRow p) (encodeRow a) (encodeRow b) (encodeRow c) u.val) = true :=
    check_five_rows hm_d hm_p hm_a hm_b hm_c
  have hact_eq : ∀ i : Crossings.U,
      actCode w' (unpackRow (Leaf_S0b_H1_H1_OMA.goodAt g) i.val) =
      rowAt5 diagCode (encodeRow p) (encodeRow a) (encodeRow b) (encodeRow c) (rperm i).val := by
    intro i
    rw [actCode_compSym (validSym_invSym hw12) hw (hgu i)]
    have h1 : actCode w (unpackRow (Leaf_S0b_H1_H1_OMA.goodAt g) i.val) = rowAt5 r0 r1 r2 r3 (actCode w12 (encodeRow c)) (qf i).val := by
      rw [hqval]
      exact check_five_slots (fun j =>
        actCode w (unpackRow (Leaf_S0b_H1_H1_OMA.goodAt g) j) =
        rowAt5 r0 r1 r2 r3 (actCode w12 (encodeRow c)) (pmAt3 pm j))
        hrel.1.1.1.1.2 hrel.1.1.1.2 hrel.1.1.2 hrel.1.2 hrel.2 i
    rw [h1, ← hinv_pf_right i, ← hpeq (rperm i), actCode_invSym hw12 (hrow_r (rperm i))]
  have hj_eq_all := unpack_slot (Leaf_S0b_H1_H1_OMA.goodAt g)
  have hunpack_eq : ∀ i j, Crossings.unpack (Leaf_S0b_H1_H1_OMA.goodAt g) i j ∈ decodeRow (unpackRow (Leaf_S0b_H1_H1_OMA.goodAt g) i.val) := fun i j =>
    List.mem_map.mpr ⟨j, List.mem_finRange _, (hj_eq_all i j).symm⟩
  obtain ⟨_, hx', hy', hz'⟩ := validSym_parts hw'
  refine ⟨toMove (symM w'), toPermFun (symX w'), toPermFun (symY w'), toPermFun (symZ w'),
    toPermFun_injective hx', toPermFun_injective hy', toPermFun_injective hz',
    rperm, hr_inj, hr_surj, ?_, ?_⟩
  · intro i j
    rw [pack_eq_decodeRow hp_eq ha_eq hb_eq hc_eq (rperm i)]
    exact cell_mem_of_actCode_eq hw' (hgu i) (hrow_r (rperm i)) (hact_eq i) _ (hunpack_eq i j)
  · intro i t ht
    rw [pack_eq_decodeRow hp_eq ha_eq hb_eq hc_eq (rperm i)] at ht
    obtain ⟨x, hx_m, hxeq⟩ := cell_preimage_of_actCode_eq hw' (hgu i) (hrow_r (rperm i)) (hact_eq i) t ht
    simp only [decodeRow, List.mem_map, List.mem_finRange, true_and] at hx_m
    rcases hx_m with ⟨j, rfl⟩
    refine ⟨j, ?_⟩
    rw [hj_eq_all i j]; exact hxeq

set_option maxRecDepth 8192 in
private theorem seed_amount_eq (k : Nat) (hk : k < 6) :
    Crossings.amount Crossings.diag (decodeRow (seedAt k)) = ovCode diagCode (seedAt k) := by
  have h : ∀ i : Fin 6, Crossings.amount Crossings.diag (decodeRow (seedAt i.val)) = ovCode diagCode (seedAt i.val) := by decide +kernel
  exact h ⟨k, hk⟩

set_option maxRecDepth 8192 in
theorem pairOkCode_symm {v c1 c2 : Nat} (h1 : isMatch c1 = true) (h2 : isMatch c2 = true)
    (hp : pairOkCode v c1 c2 = true) : pairOkCode v c2 c1 = true := by
  obtain ⟨hov, hcc⟩ := (pairOkCode_iff_cells h1 h2).mp hp
  refine (pairOkCode_iff_cells h2 h1).mpr ⟨by rw [ovCode_symm]; exact hov, fun i j hi hj => ?_⟩
  have h := hcc j i hj hi
  simp only [compatCellN, Bool.or_eq_true, Bool.and_eq_true, noSharedPair, beq_iff_eq] at h ⊢
  rcases h with ⟨⟨e1, e2⟩, e3⟩ | ⟨⟨q1, q2⟩, q3⟩
  · left; exact ⟨⟨e1.symm, e2.symm⟩, e3.symm⟩
  · right; exact ⟨⟨fun ⟨u, v⟩ => q1 ⟨u.symm, v.symm⟩, fun ⟨u, v⟩ => q2 ⟨u.symm, v.symm⟩⟩,
                  fun ⟨u, v⟩ => q3 ⟨u.symm, v.symm⟩⟩

private theorem roster_cons (t : Crossings.C) (ts : List Crossings.C) :
    encodeRow (t :: ts) = cellBits t.1.val t.2.1.val t.2.2.val ||| encodeRow ts := by
  let bits (u : Crossings.C) := cellBits u.1.val u.2.1.val u.2.2.val
  have go (l : List Crossings.C) (n : Nat) :
      l.foldl (fun x u => x ||| bits u) n = n ||| l.foldl (fun x u => x ||| bits u) 0 := by
    induction l generalizing n with
    | nil => exact (Nat.or_zero n).symm
    | cons u us ih =>
      simp only [List.foldl_cons, Nat.zero_or]
      rw [ih (n ||| bits u), ih (bits u), Nat.or_assoc]
  unfold encodeRow
  rw [List.foldl_cons, Nat.zero_or]
  exact go ts (bits t)

set_option maxRecDepth 8192 in
private theorem roster_decode (r : List Crossings.C) (hfst : r.map Prod.fst = List.finRange 6) :
    r = decodeRow (encodeRow r) := by
  have slot (x : Crossings.I) (t : Crossings.C) (ts : List Crossings.C) :
      rowY (encodeRow (t :: ts)) x.val =
        (if t.1 = x then t.2.1.val else 0) ||| rowY (encodeRow ts) x.val ∧
      rowZ (encodeRow (t :: ts)) x.val =
        (if t.1 = x then t.2.2.val else 0) ||| rowZ (encodeRow ts) x.val := by
    have hy := cellBits_rowY t.1.val t.2.1.val t.2.2.val x.val t.1.isLt t.2.1.isLt t.2.2.isLt x.isLt
    have hz := cellBits_rowZ t.1.val t.2.1.val t.2.2.val x.val t.1.isLt t.2.1.isLt t.2.2.isLt x.isLt
    rw [roster_cons]
    unfold rowY at hy
    unfold rowZ at hz
    unfold rowY rowZ
    rw [Nat.shiftRight_or_distrib, Nat.and_or_distrib_right, hy,
        Nat.shiftRight_or_distrib, Nat.and_or_distrib_right, hz]
    simp [Fin.ext_iff]
  have miss (x : Crossings.I) (l : List Crossings.C) (hne : x ∉ l.map Prod.fst) :
      rowY (encodeRow l) x.val = 0 ∧ rowZ (encodeRow l) x.val = 0 := by
    induction l with
    | nil =>
      change rowY 0 x.val = 0 ∧ rowZ 0 x.val = 0
      unfold rowY rowZ
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
      simp
    | cons t ts ih =>
      have e : t.1 ≠ x := fun h => hne (List.mem_map.mpr ⟨t, List.mem_cons_self, h⟩)
      have ht := ih (fun h => hne (List.mem_cons_of_mem _ h))
      rw [(slot x t ts).1, (slot x t ts).2, if_neg e, if_neg e, Nat.zero_or, Nat.zero_or]
      exact ht
  have hit (t : Crossings.C) (l : List Crossings.C) (hnd : (l.map Prod.fst).Nodup) (hm : t ∈ l) :
      rowY (encodeRow l) t.1.val = t.2.1.val ∧ rowZ (encodeRow l) t.1.val = t.2.2.val := by
    induction l with
    | nil => cases hm
    | cons u us ih =>
      rw [List.map_cons, List.nodup_cons] at hnd
      rw [(slot t.1 u us).1, (slot t.1 u us).2]
      rcases List.mem_cons.mp hm with e | h
      · subst u
        have h := miss t.1 us hnd.1
        simp [h.1, h.2]
      · have e : u.1 ≠ t.1 := fun he => hnd.1 (List.mem_map.mpr ⟨t, h, he.symm⟩)
        rw [if_neg e, if_neg e, Nat.zero_or, Nat.zero_or]
        exact ih hnd.2 h
  have hnd : (r.map Prod.fst).Nodup := by rw [hfst]; decide
  unfold decodeRow
  rw [← hfst, List.map_map]
  symm
  refine Eq.trans ?_ (List.map_id r)
  apply List.map_congr_left
  intro t ht
  have h := hit t r hnd ht
  exact Prod.ext rfl (Prod.ext
    (Fin.ext ((Nat.mod_eq_of_lt (h.1.symm ▸ t.2.1.isLt : rowY (encodeRow r) t.1.val < 6)).trans h.1))
    (Fin.ext ((Nat.mod_eq_of_lt (h.2.symm ▸ t.2.2.isLt : rowZ (encodeRow r) t.1.val < 6)).trans h.2)))

private theorem roster_erase (x : Crossings.I) (xs : List Crossings.I) :
    (xs.erase x).map Fin.val = (xs.map Fin.val).erase x.val := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    by_cases e : y = x
    · subst y; simp
    · have ne : y.val ≠ x.val := fun h => e (Fin.ext h)
      rw [List.erase_cons, if_neg (fun h => e (eq_of_beq h)), List.map_cons,
          List.map_cons, List.erase_cons, if_neg (fun h => ne (eq_of_beq h)), ih]

private theorem next_adjacent {k : Nat} {x : Crossings.C} {xs ys : List Crossings.C}
    (ha : Crossings.allowed k x ys = true)
    (hb : Crossings.adjacent (Crossings.next k x ys) xs ys = true) :
    Crossings.adjacent k (x :: xs) ys = true := by
  simp only [Crossings.allowed, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at ha
  simp only [Crossings.adjacent, Bool.and_eq_true, decide_eq_true_eq] at hb ⊢
  refine ⟨?_, ?_⟩
  · have h := hb.1
    unfold Crossings.next at h
    unfold Crossings.amount at h ⊢
    rw [List.filter_cons]
    by_cases e : ys.contains x = true
    · rw [if_pos e, List.length_cons]
      rw [if_pos e] at h
      have hk : 0 < k := ha.1.resolve_left (fun h0 => Bool.false_ne_true (h0.symm.trans e))
      omega
    · rw [if_neg e]
      rw [if_neg e] at h
      exact h
  · rw [List.all_cons, Bool.and_eq_true]
    exact ⟨ha.2, hb.2⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem roster_link (sk : Nat) (hsk : sk < 6) (hsk_in : sk ∈ ([0] : List Nat)) (r : List Crossings.C)
    (hr : r ∈ Crossings.roster (decodeRow (seedAt sk))) :
    validCode (encodeRow r) = true ∧
    r = decodeRow (encodeRow r) ∧
    encodeRow r ∈ rosterCodes (seedAt sk) ∧
    pairOkCode (ovCode diagCode (seedAt sk)) diagCode (encodeRow r) = true ∧
    pairOkCode (ovCode diagCode (seedAt sk)) (seedAt sk) (encodeRow r) = true := by
  have hp_v : validCode (seedAt sk) = true :=
    List.all_eq_true.mp Leaf_S0b_H1_H1_OMA.leaf_all_seeds_valid sk (List.mem_range.mpr hsk)
  have hp_m : isMatch (seedAt sk) = true := isMatch_of_validCode hp_v
  have hd_m : isMatch diagCode = true := isMatch_of_validCode Leaf_S0b_H1_H1_OMA.leaf_diag_valid
  have hcell_eq : ∀ (x y z : Crossings.I) (c : Nat), isMatch c = true →
      (decodeRow c).contains (x, y, z) = cellInRow c x.val y.val z.val := fun x y z c hc =>
    Bool.eq_iff_iff.mpr (by rw [List.contains_iff_mem, mem_decodeRow_iff hc])
  have hall_eq : ∀ (x y z : Crossings.I) (k c : Nat), isMatch c = true →
      Crossings.allowed k (x, y, z) (decodeRow c) = allowedN k x.val y.val z.val c := by
    intro x y z k c hc
    have hfr : List.finRange 6 = [0,1,2,3,4,5] := by decide
    unfold Crossings.allowed allowedN
    rw [hcell_eq x y z c hc]
    unfold decodeRow
    rw [hfr]
    have hcc : ∀ i : Crossings.I,
        Crossings.compatibleCell (x, y, z) (i, toFin6 (rowY c i.val), toFin6 (rowZ c i.val)) =
        compatCellN x.val y.val z.val i.val (rowY c i.val) (rowZ c i.val) := fun i => by
      have hy := isPerm6_lt (isMatch_parts hc).2.1 i.val i.isLt
      have hz := isPerm6_lt (isMatch_parts hc).2.2 i.val i.isLt
      apply Bool.eq_iff_iff.mpr
      simp only [Crossings.compatibleCell, compatCellN, Bool.or_eq_true, Bool.and_eq_true,
        noSharedPair, beq_iff_eq, Prod.mk.injEq, Fin.ext_iff, toFin6, Nat.mod_eq_of_lt hy,
        Nat.mod_eq_of_lt hz, and_assoc]
    simp only [List.map_cons, List.map_nil, List.all_cons, List.all_nil, Bool.and_true, hcc, Bool.and_assoc]
    all_goals rfl
  have ham_eq := seed_amount_eq sk hsk
  have hgo : ∀ (xs ys zs : List Crossings.I) (a b : Nat) (q : List Crossings.C),
      q ∈ Crossings.smart (decodeRow (seedAt sk)) xs ys zs a b →
      encodeRow q ∈ smartCode (seedAt sk) (xs.map Fin.val) (ys.map Fin.val) (zs.map Fin.val) a b ∧
      q.map Prod.fst = xs ∧ Crossings.adjacent a q Crossings.diag = true ∧
        Crossings.adjacent b q (decodeRow (seedAt sk)) = true := by
    intro xs
    induction xs with
    | nil =>
      intro ys zs a b q hq
      simp only [Crossings.smart, List.mem_singleton] at hq
      subst q
      exact ⟨List.mem_singleton.mpr rfl, rfl, by simp [Crossings.adjacent, Crossings.amount],
        by simp [Crossings.adjacent, Crossings.amount]⟩
    | cons x xs ih =>
      intro ys zs a b q hq
      simp only [Crossings.smart, List.mem_flatMap] at hq
      rcases hq with ⟨y, hy, z, hz, hrest⟩
      split at hrest
      · next hcond =>
        simp only [List.mem_map] at hrest
        rcases hrest with ⟨qs, hqs, rfl⟩
        obtain ⟨hrec, hfst, hd, hp⟩ := ih (ys.erase y) (zs.erase z) _ _ qs hqs
        simp only [Bool.and_eq_true] at hcond
        refine ⟨?_, by rw [List.map_cons, hfst], next_adjacent hcond.1.2 hd, next_adjacent hcond.2 hp⟩
        have hlegal : ∀ x y z : Crossings.I,
            Crossings.legal x y z = legalN x.val y.val z.val := by decide +kernel
        have hc1 := (hlegal x y z).symm.trans hcond.1.1
        have hc2 : allowedN a x.val y.val z.val diagCode = true := by
          rw [← hall_eq x y z a diagCode hd_m, decodeRow_diag]
          exact hcond.1.2
        have hc3 := (hall_eq x y z b (seedAt sk) hp_m).symm.trans hcond.2
        have hn1 : Crossings.next a (x, y, z) Crossings.diag = nextN a x.val y.val z.val diagCode := by
          rw [← decodeRow_diag]; unfold Crossings.next nextN; rw [hcell_eq x y z diagCode hd_m]
        have hn2 : Crossings.next b (x, y, z) (decodeRow (seedAt sk)) = nextN b x.val y.val z.val (seedAt sk) := by
          unfold Crossings.next nextN; rw [hcell_eq x y z (seedAt sk) hp_m]
        rw [List.map_cons, smartCode]
        refine List.mem_flatMap.mpr ⟨y.val, List.mem_map_of_mem (f := Fin.val) hy, List.mem_flatMap.mpr
          ⟨z.val, List.mem_map_of_mem (f := Fin.val) hz, ?_⟩⟩
        simp only [hc1, hc2, hc3, Bool.and_self, if_true]
        refine List.mem_map.mpr ⟨encodeRow qs, ?_, ?_⟩
        · rw [← roster_erase y ys, ← roster_erase z zs, ← hn1, ← hn2]
          exact hrec
        · rw [roster_cons, Nat.or_comm]
      · cases hrest
  unfold Crossings.roster at hr; rw [ham_eq] at hr
  have ⟨hros_raw, hfst, hd, hp⟩ := hgo _ _ _ _ _ r hr
  have hfr_map : (List.finRange 6).map Fin.val = [0,1,2,3,4,5] := by decide
  have hros : encodeRow r ∈ rosterCodes (seedAt sk) := by
    unfold rosterCodes; simpa [hfr_map] using hros_raw
  have hv : validCode (encodeRow r) = true :=
    List.all_eq_true.mp (Leaf_S0b_H1_H1_OMA.ros_valid_ok sk hsk_in) _ hros
  have hr_m := isMatch_of_validCode hv
  have hr_dec := roster_decode r hfst
  refine ⟨hv, hr_dec, hros, pairOkCode_symm hr_m hd_m ?_, pairOkCode_symm hr_m hp_m ?_⟩
  · refine pairOkCode_of_rows _ _ _ hr_m hd_m ?_
    rw [← hr_dec, decodeRow_diag]
    exact hd
  · refine pairOkCode_of_rows _ _ _ hr_m hp_m ?_
    rw [← hr_dec]
    exact hp

set_option maxRecDepth 8192 in
theorem bases_decode_eq (sk : Nat) (hsk : sk < 6) :
    Crossings.bases.getD sk [] = decodeRow (seedAt sk) := by
  match sk, hsk with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => decide +kernel

set_option maxRecDepth 8192 in
theorem pairOkCode_all_in_4 {v w r0 r1 r2 r3 t0 t1 t2 pm : Nat}
    (hw : validSym w = true)
    (hm0 : isMatch r0 = true) (hm1 : isMatch r1 = true) (hm2 : isMatch r2 = true) (hm3 : isMatch r3 = true)
    (h01 : pairOkCode v r0 r1 = true) (h02 : pairOkCode v r0 r2 = true) (h03 : pairOkCode v r0 r3 = true)
    (h12 : pairOkCode v r1 r2 = true) (h13 : pairOkCode v r1 r3 = true) (h23 : pairOkCode v r2 r3 = true)
    (hiso : isoTripleOk r0 r1 r2 t0 t1 t2 pm w = true)
    (x y : Nat) (hx : x ∈ [t0, t1, t2, actCode w r3]) (hy : y ∈ [t0, t1, t2, actCode w r3])
    (hne : x ≠ y) : pairOkCode v x y = true := by
  have hsub := (isoTripleOk_to_map hiso).2.2.1
  have hmem : ∀ z ∈ [t0, t1, t2, actCode w r3],
      z ∈ [actCode w r0, actCode w r1, actCode w r2, actCode w r3] := fun z hz => by
    change z ∈ [t0, t1, t2] ++ [actCode w r3] at hz
    change z ∈ [actCode w r0, actCode w r1, actCode w r2] ++ [actCode w r3]
    exact List.mem_append.mpr ((List.mem_append.mp hz).imp_left (hsub z))
  have hx' := hmem x hx; have hy' := hmem y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx' hy'
  rcases hx' with rfl | rfl | rfl | rfl <;> rcases hy' with rfl | rfl | rfl | rfl
  all_goals first
    | exact absurd rfl hne
    | exact pairOkCode_actCode hw hm0 hm1 h01
    | exact pairOkCode_actCode hw hm0 hm2 h02
    | exact pairOkCode_actCode hw hm0 hm3 h03
    | exact pairOkCode_actCode hw hm1 hm2 h12
    | exact pairOkCode_actCode hw hm1 hm3 h13
    | exact pairOkCode_actCode hw hm2 hm3 h23
    | exact pairOkCode_symm (isMatch_actCode hw hm0) (isMatch_actCode hw hm1) (pairOkCode_actCode hw hm0 hm1 h01)
    | exact pairOkCode_symm (isMatch_actCode hw hm0) (isMatch_actCode hw hm2) (pairOkCode_actCode hw hm0 hm2 h02)
    | exact pairOkCode_symm (isMatch_actCode hw hm0) (isMatch_actCode hw hm3) (pairOkCode_actCode hw hm0 hm3 h03)
    | exact pairOkCode_symm (isMatch_actCode hw hm1) (isMatch_actCode hw hm2) (pairOkCode_actCode hw hm1 hm2 h12)
    | exact pairOkCode_symm (isMatch_actCode hw hm1) (isMatch_actCode hw hm3) (pairOkCode_actCode hw hm1 hm3 h13)
    | exact pairOkCode_symm (isMatch_actCode hw hm2) (isMatch_actCode hw hm3) (pairOkCode_actCode hw hm2 hm3 h23)

set_option maxRecDepth 8192 in
/-- Composing `isoTripleOk` (`pm1, w1`) and `isoQuadOk` (`pm2, w2`) gives a genuine `S₅`
bijection mapping `actCode (compSym w2 w1) [0, p, a, b, c]` onto `[0, p2, a2, b2, c2]`. -/
theorem perm5_of_iso1_iso2 {r0 r1 r2 r3 r4 t0 t1 t2 q0 q1 q2 q3 pm1 w1 pm2 w2 : Nat}
    (hw1 : validSym w1 = true) (hw2 : validSym w2 = true)
    (hm0 : isMatch r0 = true) (hm1 : isMatch r1 = true) (hm2 : isMatch r2 = true) (hm3 : isMatch r3 = true) (_hm4 : isMatch r4 = true)
    (hiso1 : isoTripleOk r0 r1 r2 t0 t1 t2 pm1 w1 = true)
    (hiso2 : isoQuadOk t0 t1 t2 (actCode w1 r3) q0 q1 q2 q3 pm2 w2 = true) :
    ∃ pf : Crossings.U → Crossings.U, Function.Injective pf ∧ (∀ i, ∃ j, pf j = i) ∧
      ∀ u : Crossings.U,
        actCode (compSym w2 w1) (rowAt5 r0 r1 r2 r3 r4 u.val) =
        rowAt5 q0 q1 q2 q3 (actCode (compSym w2 w1) r4) (pf u).val := by
  simp only [isoTripleOk, Bool.and_eq_true, beq_iff_eq] at hiso1
  simp only [isoQuadOk, Bool.and_eq_true, beq_iff_eq] at hiso2
  have hp1 := hiso1.1.1.1.2; have hp2 := hiso2.1.1.1.1.2
  have h1_lt : ∀ k, k < 3 → pmAt2 pm1 k < 3 := by
    simp only [isPerm3, Bool.and_eq_true, decide_eq_true_eq] at hp1
    intro k hk; match k, hk with | 0, _ => exact hp1.1.1.1.1.1 | 1, _ => exact hp1.1.1.1.1.2 | 2, _ => exact hp1.1.1.1.2
  have h2_lt : ∀ k, k < 4 → pmAt2 pm2 k < 4 := by
    simp only [isPerm4, Bool.and_eq_true, decide_eq_true_eq] at hp2
    intro k hk; match k, hk with
    | 0, _ => exact hp2.1.1.1.1.1.1.1.1.1 | 1, _ => exact hp2.1.1.1.1.1.1.1.1.2
    | 2, _ => exact hp2.1.1.1.1.1.1.1.2 | 3, _ => exact hp2.1.1.1.1.1.1.2
  let pf (u : Crossings.U) : Crossings.U :=
    match u.val with
    | 0 => ⟨pmAt2 pm2 (pmAt2 pm1 0), Nat.lt_trans (h2_lt _ (Nat.lt_trans (h1_lt 0 (by decide)) (by decide))) (by decide)⟩
    | 1 => ⟨pmAt2 pm2 (pmAt2 pm1 1), Nat.lt_trans (h2_lt _ (Nat.lt_trans (h1_lt 1 (by decide)) (by decide))) (by decide)⟩
    | 2 => ⟨pmAt2 pm2 (pmAt2 pm1 2), Nat.lt_trans (h2_lt _ (Nat.lt_trans (h1_lt 2 (by decide)) (by decide))) (by decide)⟩
    | 3 => ⟨pmAt2 pm2 3, Nat.lt_trans (h2_lt 3 (by decide)) (by decide)⟩
    | _ => 4
  have hp1_inj : ∀ a b, a < 3 → b < 3 → pmAt2 pm1 a = pmAt2 pm1 b → a = b := by
    simp only [isPerm3, Bool.and_eq_true, bne_iff_ne] at hp1
    intro a b ha hb he; match a, ha, b, hb with
    | 0, _, 0, _ | 1, _, 1, _ | 2, _, 2, _ => rfl
    | 0, _, 1, _ => exact absurd he hp1.1.1.2 | 0, _, 2, _ => exact absurd he hp1.1.2 | 1, _, 2, _ => exact absurd he hp1.2
    | 1, _, 0, _ => exact absurd he.symm hp1.1.1.2 | 2, _, 0, _ => exact absurd he.symm hp1.1.2 | 2, _, 1, _ => exact absurd he.symm hp1.2
  have hp2_inj : ∀ a b, a < 4 → b < 4 → pmAt2 pm2 a = pmAt2 pm2 b → a = b := by
    simp only [isPerm4, Bool.and_eq_true, bne_iff_ne] at hp2
    intro a b ha hb he; match a, ha, b, hb with
    | 0, _, 0, _ | 1, _, 1, _ | 2, _, 2, _ | 3, _, 3, _ => rfl
    | 0, _, 1, _ => exact absurd he hp2.1.1.1.1.1.2 | 0, _, 2, _ => exact absurd he hp2.1.1.1.1.2 | 0, _, 3, _ => exact absurd he hp2.1.1.1.2
    | 1, _, 2, _ => exact absurd he hp2.1.1.2 | 1, _, 3, _ => exact absurd he hp2.1.2 | 2, _, 3, _ => exact absurd he hp2.2
    | 1, _, 0, _ => exact absurd he.symm hp2.1.1.1.1.1.2 | 2, _, 0, _ => exact absurd he.symm hp2.1.1.1.1.2 | 3, _, 0, _ => exact absurd he.symm hp2.1.1.1.2
    | 2, _, 1, _ => exact absurd he.symm hp2.1.1.2 | 3, _, 1, _ => exact absurd he.symm hp2.1.2 | 3, _, 2, _ => exact absurd he.symm hp2.2
  -- Extend the triple permutation by fixing every index from three onwards.
  let g (k : Nat) := if k < 3 then pmAt2 pm1 k else k
  have hg_lt (k : Nat) (hk : k < 4) : g k < 4 := by
    by_cases hk3 : k < 3
    · rw [show g k = pmAt2 pm1 k from if_pos hk3]
      exact Nat.lt_trans (h1_lt k hk3) (by decide)
    · exact (show g k = k from if_neg hk3).symm ▸ hk
  have hg_inj : Function.Injective g := by
    intro a b hab
    unfold g at hab
    split_ifs at hab with ha hb hb
    · exact hp1_inj a b ha hb hab
    · exact False.elim (hb (hab ▸ h1_lt a ha))
    · exact False.elim (ha (hab.symm ▸ h1_lt b hb))
    · exact hab
  have hpf (u : Crossings.U) :
      (pf u).val = if u.val < 4 then pmAt2 pm2 (g u.val) else u.val := by
    fin_cases u <;> rfl
  have hpinj : Function.Injective pf := by
    intro u v huv
    apply Fin.ext
    have hv := congrArg Fin.val huv
    rw [hpf, hpf] at hv
    split_ifs at hv with hu hv' hv'
    · exact hg_inj (hp2_inj _ _ (hg_lt _ hu) (hg_lt _ hv') hv)
    · exact False.elim (hv' (hv ▸ h2_lt _ (hg_lt _ hu)))
    · exact False.elim (hu (hv.symm ▸ h2_lt _ (hg_lt _ hv')))
    · exact hv
  have hpsurj : ∀ i : Crossings.U, ∃ j : Crossings.U, pf j = i :=
    Finite.injective_iff_surjective.mp hpinj
  have hrow_map : ∀ k, k < 3 → actCode w2 (rowAt3 t0 t1 t2 k) = rowAt5 q0 q1 q2 q3 (actCode (compSym w2 w1) r4) (pmAt2 pm2 k) := by
    intro k hk; match k, hk with
    | 0, _ => simp only [rowAt3, hiso2.1.1.1.2]; match pmAt2 pm2 0, h2_lt 0 (by decide) with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
    | 1, _ => simp only [rowAt3, hiso2.1.1.2]; match pmAt2 pm2 1, h2_lt 1 (by decide) with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
    | 2, _ => simp only [rowAt3, hiso2.1.2]; match pmAt2 pm2 2, h2_lt 2 (by decide) with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
  refine ⟨pf, hpinj, hpsurj, fun u => ?_⟩
  fin_cases u
  · change actCode (compSym w2 w1) r0 =
      rowAt5 q0 q1 q2 q3 (actCode (compSym w2 w1) r4) (pmAt2 pm2 (pmAt2 pm1 0))
    rw [actCode_compSym hw2 hw1 hm0, hiso1.1.1.2]
    exact hrow_map _ (h1_lt 0 (by decide))
  · change actCode (compSym w2 w1) r1 =
      rowAt5 q0 q1 q2 q3 (actCode (compSym w2 w1) r4) (pmAt2 pm2 (pmAt2 pm1 1))
    rw [actCode_compSym hw2 hw1 hm1, hiso1.1.2]
    exact hrow_map _ (h1_lt 1 (by decide))
  · change actCode (compSym w2 w1) r2 =
      rowAt5 q0 q1 q2 q3 (actCode (compSym w2 w1) r4) (pmAt2 pm2 (pmAt2 pm1 2))
    rw [actCode_compSym hw2 hw1 hm2, hiso1.2]
    exact hrow_map _ (h1_lt 2 (by decide))
  · change actCode (compSym w2 w1) r3 =
      rowAt5 q0 q1 q2 q3 (actCode (compSym w2 w1) r4) (pmAt2 pm2 3)
    rw [actCode_compSym hw2 hw1 hm3, hiso2.2]
    match pmAt2 pm2 3, h2_lt 3 (by decide) with
    | 0, _ | 1, _ | 2, _ | 3, _ => rfl
  · rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem triple_overlap_transport {d p a b q u pm w : Nat}
    (hw : validSym w = true)
    (hd : isMatch d = true) (hp : isMatch p = true)
    (ha : isMatch a = true) (hb : isMatch b = true)
    (hpm : pm = 33 ∨ pm = 36)
    (hiso : isoTripleOk d p a d q u pm w = true)
    (hov : ovCode d q = ovCode d p) :
    (ovCode d u + ovCode q u = ovCode d a + ovCode p a) ∧
    (ovCode d (actCode w b) + ovCode q (actCode w b) + ovCode u (actCode w b) =
      ovCode d b + ovCode p b + ovCode a b) := by
  have hdp := ovCode_actCode hw hd hp
  have hda := ovCode_actCode hw hd ha
  have hpa := ovCode_actCode hw hp ha
  have hdb := ovCode_actCode hw hd hb
  have hpb := ovCode_actCode hw hp hb
  have hab := ovCode_actCode hw ha hb
  simp only [isoTripleOk, Bool.and_eq_true, beq_iff_eq] at hiso
  suffices h :
      (ovCode d q + (ovCode d u + ovCode q u) = ovCode d p + (ovCode d a + ovCode p a)) ∧
      (ovCode d (actCode w b) + ovCode q (actCode w b) + ovCode u (actCode w b) =
        ovCode d b + ovCode p b + ovCode a b) by
    have hsum := h.1
    rw [hov] at hsum
    exact ⟨Nat.add_left_cancel hsum, h.2⟩
  rcases hpm with rfl | rfl
  · have e0 : actCode w d = q := hiso.1.1.2
    have e1 : actCode w p = d := hiso.1.2
    have e2 : actCode w a = u := hiso.2
    rw [e0, e1] at hdp
    rw [e0, e2] at hda
    rw [e1, e2] at hpa
    rw [e0] at hdb
    rw [e1] at hpb
    rw [e2] at hab
    rw [ovCode_symm q d] at hdp
    constructor
    · rw [hdp, hda, hpa]
      ac_rfl
    · rw [hdb, hpb, hab]
      ac_rfl
  · have e0 : actCode w d = d := hiso.1.1.2
    have e1 : actCode w p = q := hiso.1.2
    have e2 : actCode w a = u := hiso.2
    rw [e0, e1] at hdp
    rw [e0, e2] at hda
    rw [e1, e2] at hpa
    rw [e0] at hdb
    rw [e1] at hpb
    rw [e2] at hab
    constructor
    · rw [hdp, hda, hpa]
    · rw [hdb, hpb, hab]

/-! ## 9. Leaf-restricted main theorem: `question_leaf` -/

private theorem compatible_image_ne {x y v w : Nat}
    (hx : isMatch x = true) (hy : isMatch y = true) (hw : validSym w = true)
    (hv : v ≤ 3) (h : pairOkCode v x y = true) : actCode w x ≠ actCode w y :=
  ne_of_ov_le_3 (isMatch_actCode hw hx) (by
    rw [ovCode_actCode hw hx hy]
    exact ((pairOkCode_iff_cells hx hy).mp h).1.trans hv)

private theorem five_rows_match {a b c d e : Nat}
    (ha : isMatch a = true) (hb : isMatch b = true) (hc : isMatch c = true)
    (hd : isMatch d = true) (he : isMatch e = true) :
    ∀ u : Crossings.U, isMatch (rowAt5 a b c d e u.val) = true := by
  intro u
  fin_cases u
  · exact ha
  · exact hb
  · exact hc
  · exact hd
  · exact he

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem question_leaf :
    ∀ p ∈ Crossings.bases, encodeRow p ∈ ([0] : List Nat).map seedAt →
    ∀ a ∈ Crossings.roster p, ∀ b ∈ Crossings.roster p, ∀ c ∈ Crossings.roster p,
    Crossings.compatible (Crossings.amount Crossings.diag p) a b c →
    Crossings.slim (Crossings.pack p a b c) →
    (hov4 : ov4Ok (ovCode diagCode (encodeRow a) + ovCode (encodeRow p) (encodeRow a)) (ov4Code (encodeRow p) (encodeRow a) (encodeRow b)) = true) →
    (∃ n ∈ leafBad, Crossings.contains (Crossings.pack p a b c) n) ∨
    (∃ n ∈ leafGood, Crossings.relabels (Crossings.pack p a b c) n) := by
  intro p hp hp_in a ha b hb c hc hcompat hslim hov4
  by_contra hnone
  simp only [not_or, not_exists, not_and] at hnone
  rcases hnone with ⟨hno_bad, hno_good⟩
  have hb_len : Crossings.bases.length = 6 := by decide
  obtain ⟨k0, hk0L, hget⟩ := List.getElem_of_mem hp
  have hk0 : k0 < 6 := by rwa [← hb_len]
  have hbase : Crossings.bases.getD k0 [] = p := by
    change (Crossings.bases[k0]?).getD [] = p
    rw [List.getElem?_eq_getElem hk0L, Option.getD_some]
    exact hget
  have hp_enc_raw : encodeRow p = seedAt k0 :=
    (congrArg encodeRow hbase.symm).trans (encodeRow_bases_eq_seedAt k0 hk0)
  rw [hp_enc_raw] at hov4
  have hk0_in : k0 ∈ ([0] : List Nat) := by
    rw [hp_enc_raw] at hp_in
    have h : ∀ i : Fin 6, seedAt i.val ∈ ([0] : List Nat).map seedAt → i.val ∈ ([0] : List Nat) := by decide +kernel
    exact h ⟨k0, hk0⟩ hp_in
  have hp_dec : p = decodeRow (seedAt k0) := hbase.symm.trans (bases_decode_eq k0 hk0)
  rw [hp_dec] at ha hb hc hcompat hslim hno_bad hno_good
  have hdiag_m : isMatch diagCode = true := isMatch_of_validCode leaf_diag_valid
  have hp_v : validCode (seedAt k0) = true :=
    List.all_eq_true.mp leaf_all_seeds_valid k0 (List.mem_range.mpr hk0)
  have hp_m : isMatch (seedAt k0) = true := isMatch_of_validCode hp_v
  have hv_le3 : ovCode diagCode (seedAt k0) ≤ 3 :=
    by simpa using List.all_eq_true.mp seed_ov_le_3 k0 (List.mem_range.mpr hk0)
  have h0p_pok : pairOkCode (ovCode diagCode (seedAt k0)) diagCode (seedAt k0) = true := by
    have hok : (List.range 6).all (fun k => pairOkCode (ovCode diagCode (seedAt k)) diagCode (seedAt k)) = true := by decide +kernel
    exact List.all_eq_true.mp hok k0 (List.mem_range.mpr hk0)
  have ⟨ha_v, ha_dec, ha_ros, h0a, hpa⟩ := roster_link k0 hk0 hk0_in a ha
  have ⟨hb_v, hb_dec, hb_ros, h0b, hpb⟩ := roster_link k0 hk0 hk0_in b hb
  have ⟨hc_v, hc_dec, hc_ros, h0c, hpc⟩ := roster_link k0 hk0 hk0_in c hc
  have ha_m : isMatch (encodeRow a) = true := isMatch_of_validCode ha_v
  have hb_m : isMatch (encodeRow b) = true := isMatch_of_validCode hb_v
  have hc_m : isMatch (encodeRow c) = true := isMatch_of_validCode hc_v
  have hp_enc_eq : encodeRow (decodeRow (seedAt k0)) = seedAt k0 := by
    exact (congrArg encodeRow hp_dec.symm).trans hp_enc_raw
  have hp_dec_enc : decodeRow (seedAt k0) = decodeRow (encodeRow (decodeRow (seedAt k0))) := by
    rw [hp_enc_eq]
  have hbase_mem : ∀ r ∈ [diagCode, seedAt k0, encodeRow a, encodeRow b, encodeRow c],
      isMatch r = true ∧ ∃ u : Crossings.U, Crossings.pack (decodeRow (seedAt k0)) a b c u = decodeRow r := by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact ⟨hdiag_m, 0, decodeRow_diag.symm⟩
    · exact ⟨hp_m, 1, rfl⟩
    · exact ⟨ha_m, 2, ha_dec⟩
    · exact ⟨hb_m, 3, hb_dec⟩
    · exact ⟨hc_m, 4, hc_dec⟩
  have hno_bad5 : ∀ {w bi bw : Nat}, validSym w = true → bi < 676 →
      containsBadCode ([diagCode, seedAt k0, encodeRow a, encodeRow b, encodeRow c].map (actCode w)) (badAt bi) bw = true → False := by
    intro w bi bw hw hbi hb
    have hbw : validSym bw = true := by simp only [containsBadCode, Bool.and_eq_true] at hb; exact hb.1.1.1.1.1
    exact hno_bad (badAt bi) (badAt_mem_of_lt bi hbi)
      (contains_of_containsBadCode_rows hbase_mem (containsBadCode_pullback hw hbw (fun r hr => (hbase_mem r hr).1) hb))
  have hno_bad_id : ∀ {rows : List Nat} {bi bw : Nat}, bi < 676 →
      (∀ r ∈ rows, r ∈ [diagCode, seedAt k0, encodeRow a, encodeRow b, encodeRow c]) →
      containsBadCode rows (badAt bi) bw = true → False := fun {_rows} {bi _bw} hbi hsub hb =>
    hno_bad (badAt bi) (badAt_mem_of_lt bi hbi)
      (contains_of_containsBadCode_rows (fun r hr => hbase_mem r (hsub r hr)) hb)
  have ham_eq := seed_amount_eq k0 hk0
  simp only [Crossings.compatible, Bool.and_eq_true, ham_eq] at hcompat
  have hab : pairOkCode (ovCode diagCode (seedAt k0)) (encodeRow a) (encodeRow b) = true :=
    pairOkCode_of_rows _ _ _ ha_m hb_m (by rw [← ha_dec, ← hb_dec]; exact hcompat.1.1)
  have hac : pairOkCode (ovCode diagCode (seedAt k0)) (encodeRow a) (encodeRow c) = true :=
    pairOkCode_of_rows _ _ _ ha_m hc_m (by rw [← ha_dec, ← hc_dec]; exact hcompat.1.2)
  have hbc : pairOkCode (ovCode diagCode (seedAt k0)) (encodeRow b) (encodeRow c) = true :=
    pairOkCode_of_rows _ _ _ hb_m hc_m (by rw [← hb_dec, ← hc_dec]; exact hcompat.2)
  rcases mem_triple_class k0 hk0 hk0_in (encodeRow a) ha_ros with ⟨bi, hbi, bw, hbad⟩ | ⟨_, s3i, hs3i, pm1, w1, hsk1_in, hpm1, hiso1, hov1⟩
  · exact hno_bad_id (rows := [diagCode, seedAt k0, encodeRow a]) hbi (by intro r hr; clear * - hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; tauto) hbad
  have ⟨hw1, _, hsub1, _⟩ := isoTripleOk_to_map hiso1
  let sk1 := s3SeedAt s3i
  have hsk1 : sk1 < 6 := by simpa [sk1] using List.all_eq_true.mp s3_seed_lt_6 s3i (List.mem_range.mpr hs3i)
  let a1 := s3ICodeAt s3i
  have hp1_m : isMatch (seedAt sk1) = true := isMatch_of_validCode (List.all_eq_true.mp leaf_all_seeds_valid sk1 (List.mem_range.mpr hsk1))
  have ha1_m : isMatch a1 = true := isMatch_of_validCode (List.all_eq_true.mp s3_valid s3i (List.mem_range.mpr hs3i))
  let b1 := actCode w1 (encodeRow b)
  let c1 := actCode w1 (encodeRow c)
  have hb1_m : isMatch b1 = true := isMatch_actCode hw1 hb_m
  have hc1_m : isMatch c1 = true := isMatch_actCode hw1 hc_m
  have hpair_step1 : ∀ x y, x ∈ [diagCode, seedAt sk1, a1, b1] → y ∈ [diagCode, seedAt sk1, a1, b1] → x ≠ y →
      pairOkCode (ovCode diagCode (seedAt sk1)) x y = true := fun x y hx hy hne => by
    unfold sk1; rw [hov1]; exact pairOkCode_all_in_4 hw1 hdiag_m hp_m ha_m hb_m h0p_pok h0a h0b hpa hpb hab hiso1 x y hx hy hne
  have hne_b1 : ∀ x ∈ [diagCode, seedAt sk1, a1], x ≠ b1 := fun x hx he => by
    have hx' := hsub1 x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx'
    rcases hx' with rfl | rfl | rfl
    · exact compatible_image_ne hdiag_m hb_m hw1 hv_le3 h0b he
    · exact compatible_image_ne hp_m hb_m hw1 hv_le3 hpb he
    · exact compatible_image_ne ha_m hb_m hw1 hv_le3 hab he
  have h0b1 := hpair_step1 diagCode b1 (by simp) (by simp) (hne_b1 diagCode (by simp))
  have hpb1 := hpair_step1 (seedAt sk1) b1 (by simp) (by simp) (hne_b1 (seedAt sk1) (by simp))
  have ha1b1 := hpair_step1 a1 b1 (by simp) (by simp) (hne_b1 a1 (by simp))
  have hb1_v : validCode b1 = true := validCode_of_pairOk_diag hb1_m h0b1
  have hb1_ros : b1 ∈ rosterCodes (seedAt sk1) := mem_rosterCodes_of_valid hb1_v hp1_m h0b1 hpb1
  have hno_bad_s3 : ∀ {rows : List Nat} {bi bw : Nat}, bi < 676 →
      (∀ r ∈ rows, r ∈ [diagCode, seedAt sk1, a1, b1]) →
      containsBadCode rows (badAt bi) bw = true → False := fun {rows} {_bi _bw} hbi hsub hb =>
    hno_bad5 hw1 hbi (containsBadCode_mono (rs := rows) (fun r hr => by
      have hr' := hsub r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
      rcases hr' with rfl | rfl | rfl | rfl
      · have := hsub1 diagCode (by simp); clear * - this; simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at this ⊢; tauto
      · have := hsub1 (seedAt sk1) (by simp [sk1]); clear * - this; simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at this ⊢; tauto
      · have := hsub1 a1 (by simp [a1]); clear * - this; simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at this ⊢; tauto
      · simp [b1]) hb)
  rcases mem_triple_class sk1 hsk1 hsk1_in b1 hb1_ros with ⟨bi, hbi, bw, hbad⟩ | ⟨hb1_surv, _⟩
  · exact hno_bad_s3 (rows := [diagCode, seedAt sk1, b1]) hbi (by intro r hr; clear * - hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; tauto) hbad

  have htransport := triple_overlap_transport hw1 hdiag_m hp_m ha_m hb_m hpm1 hiso1 hov1
  have hov3_eq : ovCode diagCode a1 + ovCode (seedAt sk1) a1 =
      ovCode diagCode (encodeRow a) + ovCode (seedAt k0) (encodeRow a) := htransport.1
  have hov4_step1 : ov4Ok (ovCode diagCode a1 + ovCode (seedAt sk1) a1) (ov4Code (seedAt sk1) a1 b1) = true := by
    have hsum_eq : ov4Code (seedAt sk1) a1 b1 = ov4Code (seedAt k0) (encodeRow a) (encodeRow b) := by
      have hbsum : ovCode diagCode b1 + ovCode (seedAt sk1) b1 + ovCode a1 b1 =
          ovCode diagCode (encodeRow b) + ovCode (seedAt k0) (encodeRow b) + ovCode (encodeRow a) (encodeRow b) :=
        htransport.2
      unfold ov4Code
      rw [hov3_eq]
      simp only [Nat.add_assoc] at hbsum ⊢
      rw [hbsum]
    rw [hsum_eq, hov3_eq]; exact hov4
  rcases mem_quad_class_ov4 s3i hs3i b1 hb1_surv (hne_b1 a1 (by simp)).symm ha1b1 hov4_step1 with ⟨bi, hbi, bw, hbad⟩ | ⟨_, s4i, hs4i, pm2, w2, hiso2, hov2⟩
  · exact hno_bad_s3 (rows := [diagCode, seedAt sk1, a1, b1]) hbi (by intro r hr; clear * - hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; tauto) hbad
  have ⟨hw2, _, hsub2, _⟩ := isoQuadOk_to_map hiso2
  let w12 := compSym w2 w1
  have hw12 : validSym w12 = true := validSym_compSym hw2 hw1
  have hs4_total : s4i < 276 := Nat.lt_of_lt_of_le hs4i (by decide)
  let sk2 := s4SeedAt s4i
  have hsk2 : sk2 < 6 := by simpa [sk2] using List.all_eq_true.mp s4_seed_lt_6 s4i (List.mem_range.mpr hs4_total)
  let a2 := s4ICodeAt s4i; let b2 := s4JCodeAt s4i; let c2 := actCode w2 c1
  have hp2_m : isMatch (seedAt sk2) = true := isMatch_of_validCode (List.all_eq_true.mp leaf_all_seeds_valid sk2 (List.mem_range.mpr hsk2))
  have ha2_m : isMatch a2 = true := isMatch_of_validCode (List.all_eq_true.mp s4_valid_i s4i (List.mem_range.mpr hs4_total))
  have hb2_m : isMatch b2 = true := isMatch_of_validCode (List.all_eq_true.mp s4_valid_j s4i (List.mem_range.mpr hs4_total))
  have hc2_m : isMatch c2 = true := isMatch_actCode hw2 hc1_m
  have hc2_eq : c2 = actCode w12 (encodeRow c) := (actCode_compSym hw2 hw1 hc_m).symm
  have hcov_s4 : ∀ r ∈ [diagCode, seedAt sk2, a2, b2],
      r ∈ [actCode w12 diagCode, actCode w12 (seedAt k0), actCode w12 (encodeRow a), actCode w12 (encodeRow b)] := by
    intro r hr
    have hr' := hsub2 r hr
    unfold w12
    rw [actCode_compSym hw2 hw1 hdiag_m, actCode_compSym hw2 hw1 hp_m,
        actCode_compSym hw2 hw1 ha_m, actCode_compSym hw2 hw1 hb_m]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr' ⊢
    have lift (x) (hx : x ∈ [diagCode, seedAt sk1, a1]) :
        actCode w2 x = actCode w2 (actCode w1 diagCode) ∨
        actCode w2 x = actCode w2 (actCode w1 (seedAt k0)) ∨
        actCode w2 x = actCode w2 (actCode w1 (encodeRow a)) ∨
        actCode w2 x = actCode w2 (actCode w1 (encodeRow b)) := by
      have h := hsub1 x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h | h
      · exact .inl (congrArg _ h)
      · exact .inr (.inl (congrArg _ h))
      · exact .inr (.inr (.inl (congrArg _ h)))
    rcases hr' with rfl | rfl | rfl | rfl
    · exact lift diagCode (by simp)
    · exact lift (seedAt sk1) (by simp)
    · exact lift a1 (by simp)
    · exact .inr (.inr (.inr rfl))
  have hpair_s4_c2 : ∀ r ∈ [diagCode, seedAt sk2, a2, b2],
      pairOkCode (ovCode diagCode (seedAt sk2)) r c2 = true ∧ r ≠ c2 := by
    intro r hr; unfold sk2; rw [hov2.trans hov1, hc2_eq]
    have hrm := hcov_s4 r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrm
    rcases hrm with rfl | rfl | rfl | rfl
    · have hp_c := pairOkCode_actCode hw12 hdiag_m hc_m h0c
      exact ⟨hp_c, ne_of_ov_le_3 (isMatch_actCode hw12 hdiag_m) (Nat.le_trans ((pairOkCode_iff_cells (isMatch_actCode hw12 hdiag_m) (isMatch_actCode hw12 hc_m)).mp hp_c).1 hv_le3)⟩
    · have hp_c := pairOkCode_actCode hw12 hp_m hc_m hpc
      exact ⟨hp_c, ne_of_ov_le_3 (isMatch_actCode hw12 hp_m) (Nat.le_trans ((pairOkCode_iff_cells (isMatch_actCode hw12 hp_m) (isMatch_actCode hw12 hc_m)).mp hp_c).1 hv_le3)⟩
    · have hp_c := pairOkCode_actCode hw12 ha_m hc_m hac
      exact ⟨hp_c, ne_of_ov_le_3 (isMatch_actCode hw12 ha_m) (Nat.le_trans ((pairOkCode_iff_cells (isMatch_actCode hw12 ha_m) (isMatch_actCode hw12 hc_m)).mp hp_c).1 hv_le3)⟩
    · have hp_c := pairOkCode_actCode hw12 hb_m hc_m hbc
      exact ⟨hp_c, ne_of_ov_le_3 (isMatch_actCode hw12 hb_m) (Nat.le_trans ((pairOkCode_iff_cells (isMatch_actCode hw12 hb_m) (isMatch_actCode hw12 hc_m)).mp hp_c).1 hv_le3)⟩
  have hno_bad_s4 : ∀ {rows : List Nat} {bi bw : Nat}, bi < 676 →
      (∀ r ∈ rows, r ∈ [diagCode, seedAt sk2, a2, b2, c2]) →
      containsBadCode rows (badAt bi) bw = true → False := fun {rows} {_bi _bw} hbi hsub hb =>
    hno_bad5 hw12 hbi (containsBadCode_mono (rs := rows) (fun r hr => by
      have hr' := hsub r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
      rcases hr' with rfl | rfl | rfl | rfl | rfl
      · have := hcov_s4 diagCode (by simp); clear * - this; simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at this ⊢; tauto
      · have := hcov_s4 (seedAt sk2) (by simp); clear * - this; simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at this ⊢; tauto
      · have := hcov_s4 a2 (by simp); clear * - this; simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at this ⊢; tauto
      · have := hcov_s4 b2 (by simp); clear * - this; simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at this ⊢; tauto
      · simp [hc2_eq]) hb)
  have hmem_ext4 : ∀ {t pmt wt z : Nat}, t < 39 → t ∈ ([17,18,20,27,28,29,32] : List Nat) → s3SeedAt t ∈ ([0] : List Nat) → z ∈ [a2, b2] →
      isoTripleOk diagCode (seedAt sk2) z diagCode (seedAt (s3SeedAt t)) (s3ICodeAt t) pmt wt = true →
      ovCode diagCode (seedAt (s3SeedAt t)) = ovCode diagCode (seedAt sk2) →
      c2 ∈ (ext4At t).map (actCode (invSym wt)) := by
    intro t pmt wt z ht ht_full ht_in hzm hisot hovt
    have ⟨hwt, _, hsubt, _⟩ := isoTripleOk_to_map hisot
    have hst : s3SeedAt t < 6 := by simpa using List.all_eq_true.mp s3_seed_lt_6 t (List.mem_range.mpr ht)
    have hzm_in : z ∈ [diagCode, seedAt sk2, a2, b2] := by simp at hzm; rcases hzm with rfl | rfl <;> simp
    have hzm_m : isMatch z = true := by simp at hzm; rcases hzm with rfl | rfl; exact ha2_m; exact hb2_m
    have hpair_t : ∀ r ∈ [diagCode, seedAt (s3SeedAt t), s3ICodeAt t],
        pairOkCode (ovCode diagCode (seedAt (s3SeedAt t))) r (actCode wt c2) = true ∧ r ≠ actCode wt c2 := by
      intro r hr; rw [hovt]
      have hr' := hsubt r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
      rcases hr' with rfl | rfl | rfl
      · obtain ⟨hp', hne'⟩ := hpair_s4_c2 diagCode (by simp)
        exact ⟨pairOkCode_actCode hwt hdiag_m hc2_m hp', fun e => hne' (by have := congrArg (actCode (invSym wt)) e; rw [actCode_invSym hwt hdiag_m, actCode_invSym hwt hc2_m] at this; exact this)⟩
      · obtain ⟨hp', hne'⟩ := hpair_s4_c2 (seedAt sk2) (by simp)
        exact ⟨pairOkCode_actCode hwt hp2_m hc2_m hp', fun e => hne' (by have := congrArg (actCode (invSym wt)) e; rw [actCode_invSym hwt hp2_m, actCode_invSym hwt hc2_m] at this; exact this)⟩
      · obtain ⟨hp', hne'⟩ := hpair_s4_c2 z hzm_in
        exact ⟨pairOkCode_actCode hwt hzm_m hc2_m hp', fun e => hne' (by have := congrArg (actCode (invSym wt)) e; rw [actCode_invSym hwt hzm_m, actCode_invSym hwt hc2_m] at this; exact this)⟩
    have hc3_m := isMatch_actCode hwt hc2_m
    have hc3_v := validCode_of_pairOk_diag hc3_m (hpair_t diagCode (by simp)).1
    have hst_m := isMatch_of_validCode (List.all_eq_true.mp leaf_all_seeds_valid _ (List.mem_range.mpr hst))
    have hc3_ros := mem_rosterCodes_of_valid hc3_v hst_m (hpair_t diagCode (by simp)).1 (hpair_t (seedAt (s3SeedAt t)) (by simp)).1
    have hno_bad_t : ∀ {rows : List Nat} {bi bw : Nat}, bi < 676 →
        (∀ r ∈ rows, r ∈ [diagCode, seedAt (s3SeedAt t), s3ICodeAt t, actCode wt c2]) →
        containsBadCode rows (badAt bi) bw = true → False := fun {rows} {_bi bw} hbi hsub hb => by
      have hm_sub := containsBadCode_mono (rs := rows) (rs' := [diagCode, seedAt sk2, z, c2].map (actCode wt)) (fun r hr => by
        have hr' := hsub r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
        rcases hr' with rfl | rfl | rfl | rfl
        · have := hsubt diagCode (by simp); clear * - this; simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at this ⊢; tauto
        · have := hsubt (seedAt (s3SeedAt t)) (by simp); clear * - this; simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at this ⊢; tauto
        · have := hsubt (s3ICodeAt t) (by simp); clear * - this; simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at this ⊢; tauto
        · simp) hb
      have hbw : validSym bw = true := by simp only [containsBadCode, Bool.and_eq_true] at hm_sub; exact hm_sub.1.1.1.1.1
      have hpull := containsBadCode_pullback (rows := [diagCode, seedAt sk2, z, c2]) hwt hbw
        (fun r hr => by simp at hr; rcases hr with rfl | rfl | rfl | rfl; exact hdiag_m; exact hp2_m; exact hzm_m; exact hc2_m) hm_sub
      exact hno_bad_s4 hbi (fun r hr => by simp at hr; rcases hr with rfl | rfl | rfl | rfl <;> simp at hzm <;> rcases hzm with rfl | rfl <;> simp) hpull
    rcases mem_triple_class (s3SeedAt t) hst ht_in (actCode wt c2) hc3_ros with ⟨bi, hbi, bw, hbad⟩ | ⟨hc3_surv, _⟩
    · exact absurd hbad (hno_bad_t (rows := [diagCode, seedAt (s3SeedAt t), actCode wt c2]) hbi (by intro r hr; clear * - hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; tauto))
    rcases mem_quad_class_full t ht ht_full (actCode wt c2) hc3_surv (hpair_t (s3ICodeAt t) (by simp)).2.symm (hpair_t (s3ICodeAt t) (by simp)).1 with ⟨bi, hbi, bw, hbad⟩ | ⟨hin_e4, _⟩
    · exact absurd hbad (hno_bad_t (rows := [diagCode, seedAt (s3SeedAt t), s3ICodeAt t, actCode wt c2]) hbi (by intro r hr; clear * - hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; tauto))
    exact List.mem_map.mpr ⟨actCode wt c2, hin_e4, actCode_invSym hwt hc2_m⟩
  have hp5 := pAt_ok s4i hs4i
  have hti : (pMeta s4i).1 < 39 := of_decide_eq_true (List.all_eq_true.mp pMeta_ti_lt s4i (List.mem_range.mpr hs4i))
  have htj : (pMeta s4i).2.2.2.1 < 39 := of_decide_eq_true (List.all_eq_true.mp pMeta_tj_lt s4i (List.mem_range.mpr hs4i))
  have hti_in : s3SeedAt (pMeta s4i).1 ∈ ([0] : List Nat) := List.contains_iff_mem.mp (List.all_eq_true.mp pMeta_ti_seed_in s4i (List.mem_range.mpr hs4i))
  have htj_in : s3SeedAt (pMeta s4i).2.2.2.1 ∈ ([0] : List Nat) := List.contains_iff_mem.mp (List.all_eq_true.mp pMeta_tj_seed_in s4i (List.mem_range.mpr hs4i))
  have hti_full : (pMeta s4i).1 ∈ ([17,18,20,27,28,29,32] : List Nat) := List.contains_iff_mem.mp (List.all_eq_true.mp pMeta_ti_full s4i (List.mem_range.mpr hs4i))
  have htj_full : (pMeta s4i).2.2.2.1 ∈ ([17,18,20,27,28,29,32] : List Nat) := List.contains_iff_mem.mp (List.all_eq_true.mp pMeta_tj_full s4i (List.mem_range.mpr hs4i))
  have hov5 := List.all_eq_true.mp pMeta_ov_eq s4i (List.mem_range.mpr hs4i)
  rcases hmeta : pMeta s4i with ⟨ti, pmi, wi, tj, pmj, wj⟩
  rw [hmeta] at hp5 hti htj hti_in htj_in hti_full htj_full hov5
  simp only [checkL5RowGen, Bool.and_eq_true] at hp5
  simp only [Bool.and_eq_true, beq_iff_eq] at hov5
  have hci := hmem_ext4 hti hti_full hti_in (z := a2) (by simp) hp5.1.1 hov5.1
  have hcj := hmem_ext4 htj htj_full htj_in (z := b2) (by simp) hp5.1.2 hov5.2
  have hc2_inter : c2 ∈ interSorted
      (sortUnique ((ext4At (pMeta s4i).1).map (actCode (invSym (pMeta s4i).2.2.1))))
      (sortUnique ((ext4At (pMeta s4i).2.2.2.1).map (actCode (invSym (pMeta s4i).2.2.2.2.2)))) := by
    rw [hmeta]; exact mem_interSorted_of_mem c2 _ _ hci hcj
  have hperm5 := perm5_of_iso1_iso2 hw1 hw2 hdiag_m hp_m ha_m hb_m hc_m hiso1 hiso2
  rcases mem_quint_class s4i hs4i c2 hc2_inter with ⟨bi, hbi, bw, hbad⟩ | hnslim | ⟨gi, hgi, pm, w, hgood⟩
  · exact hno_bad_s4 (rows := [diagCode, seedAt sk2, a2, b2, c2]) hbi (fun _ hr => hr) hbad
  · have hns_s5 := not_slim_of_notSlimWitness hnslim
    have hslim_orig : Crossings.slim (fun u : Crossings.U =>
        decodeRow (rowAt5 diagCode (seedAt k0) (encodeRow a) (encodeRow b) (encodeRow c) u.val)) := by
      have heq_f : (fun u : Crossings.U => decodeRow (rowAt5 diagCode (seedAt k0) (encodeRow a) (encodeRow b) (encodeRow c) u.val)) =
          Crossings.pack (decodeRow (seedAt k0)) a b c := by
        funext u
        have e := pack_eq_decodeRow hp_dec_enc ha_dec hb_dec hc_dec u
        rw [hp_enc_eq] at e
        exact e.symm
      rw [heq_f]; exact hslim
    have hslim_s5 := (slim_rows_iff_of_perm_act (s4 := c2) hw12
      (five_rows_match hdiag_m hp_m ha_m hb_m hc_m)
      (five_rows_match hdiag_m hp2_m ha2_m hb2_m hc2_m)
      (by rw [hc2_eq]; exact hperm5)).mp hslim_orig
    exact hns_s5 hslim_s5
  · exact hno_good (goodAt gi) (goodAt_mem_of_lt gi hgi)
      (relabels_of_perm_act (r0 := diagCode) (r1 := seedAt sk2) (r2 := a2) (r3 := b2)
        (pm := pm) (w := w) hgi hw12 hp_dec_enc ha_dec hb_dec hc_dec
        (by rw [hp_enc_eq]; exact hp_m) ha_m hb_m hc_m
        (by rw [hp_enc_eq]; exact hperm5) (by rw [hc2_eq] at hgood; exact hgood))

end RepeatCrossingsProof

-- === SECTION 5: Direct Scene-to-Crossings Bridge & OMA.solution (S0b_H1_H1_OMA) ===
namespace OMA.S0b_H1_H1_OMAProof
open Finset hiding diag
open OMA.S_g_gasca_maeztu_7.ClusterCharge.Repeated
open RepeatFast.Chart RepeatFast.Chart.Seed RepeatLattice RepeatSeeds RepeatCrossingsBridge
open scoped Classical
open RepeatCrossingsProof (isMatch isMatch_of_validCode)

private theorem base64_digit_eq (f : Fin 6 → Nat) (hf : ∀ i, f i < 64) (i : Fin 6) :
    ((∑ j : Fin 6, f j * 64 ^ j.val) / 64 ^ i.val) % 64 = f i := by
  have hsum : ∑ j : Fin 6, f j * 64 ^ j.val =
      f 0 + 64 * (f 1 + 64 * (f 2 + 64 * (f 3 + 64 * (f 4 + 64 * f 5)))) := by
    norm_num [Fin.sum_univ_succ]
    ring_nf
    rfl
  rw [hsum]
  have h0 := hf 0; have h1 := hf 1; have h2 := hf 2
  have h3 := hf 3; have h4 := hf 4; have h5 := hf 5
  have cases6 : ∀ j : Fin 6, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by decide
  rcases cases6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> omega

private theorem row_enc_eq_decodeRow (r : Fin 6 → C) (code : Nat)
    (hp1 : ∀ z : Fin 6, ∃ j, (r j).1 = z)
    (henc : ∑ j : Fin 6, ((r j).2.1.val + 8 * (r j).2.2.val) * 64 ^ (r j).1.val = code) :
    ∀ d : C, (∃ j : Fin 6, r j = d) ↔ d ∈ decodeRow code := by
  let σ : Fin 6 → Fin 6 := fun i => Classical.choose (hp1 i)
  have hσ : ∀ i, (r (σ i)).1 = i := fun i => Classical.choose_spec (hp1 i)
  have hσ_inj : Function.Injective σ := fun a b e => by
    have := congrArg (fun j => (r j).1) e; rwa [hσ a, hσ b] at this
  have hσ_surj : Function.Surjective σ := Finite.injective_iff_surjective.mp hσ_inj
  let f : Fin 6 → Nat := fun i => (r (σ i)).2.1.val + 8 * (r (σ i)).2.2.val
  have hf_lt : ∀ i, f i < 64 := fun i => by
    unfold f
    have := (r (σ i)).2.1.isLt; have := (r (σ i)).2.2.isLt; omega
  have henc' : ∑ i : Fin 6, f i * 64 ^ i.val = code := by
    have hbij : Function.Bijective σ := ⟨hσ_inj, hσ_surj⟩
    have := Equiv.sum_comp (Equiv.ofBijective σ hbij)
      (fun j : Fin 6 => ((r j).2.1.val + 8 * (r j).2.2.val) * 64 ^ (r j).1.val)
    rw [henc] at this
    change (∑ i : Fin 6, ((r (σ i)).2.1.val + 8 * (r (σ i)).2.2.val) * 64 ^ (r (σ i)).1.val) = code at this
    simpa only [hσ] using this
  have hdigit : ∀ i : Fin 6, (r (σ i)).2.1.val = rowY code i.val ∧ (r (σ i)).2.2.val = rowZ code i.val := by
    intro i
    have hd := base64_digit_eq f hf_lt i
    rw [henc'] at hd
    have hy := (r (σ i)).2.1.isLt; have hz := (r (σ i)).2.2.isLt
    have he : (code / 64 ^ i.val) % 64 = rowY code i.val + 8 * rowZ code i.val := by
      unfold rowY rowZ
      rw [Nat.shiftRight_add, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
          show (7 : Nat) = 2 ^ 3 - 1 by decide,
          show 64 ^ i.val = 2 ^ (6 * i.val) by rw [show (64 : Nat) = 2 ^ 6 by decide, ← Nat.pow_mul]]
      simp only [Nat.and_two_pow_sub_one_eq_mod]
      rw [show (2 : Nat) ^ 3 = 8 by decide]
      omega
    rw [he] at hd
    have hrow : rowY code i.val < 8 := by
      unfold rowY
      rw [show (7 : Nat) = 2 ^ 3 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.mod_lt _ (by decide)
    unfold f at hd
    omega
  intro d
  constructor
  · rintro ⟨j, rfl⟩
    obtain ⟨i, rfl⟩ := hσ_surj j
    refine List.mem_map.mpr ⟨i, List.mem_finRange _, ?_⟩
    obtain ⟨hy, hz⟩ := hdigit i
    apply Prod.ext
    · exact (hσ i).symm
    · apply Prod.ext
      · apply Fin.ext; simp [toFin6, ← hy, Nat.mod_eq_of_lt (r (σ i)).2.1.isLt]
      · apply Fin.ext; simp [toFin6, ← hz, Nat.mod_eq_of_lt (r (σ i)).2.2.isLt]
  · intro hd
    simp only [decodeRow, List.mem_map, List.mem_finRange, true_and] at hd
    rcases hd with ⟨i, rfl⟩
    obtain ⟨hy, hz⟩ := hdigit i
    refine ⟨σ i, ?_⟩
    apply Prod.ext
    · exact hσ i
    · apply Prod.ext
      · apply Fin.ext; simp [toFin6, ← hy, Nat.mod_eq_of_lt (r (σ i)).2.1.isLt]
      · apply Fin.ext; simp [toFin6, ← hz, Nat.mod_eq_of_lt (r (σ i)).2.2.isLt]

private theorem mapped_of_enc (B : Grid) (u : U) (code : Nat)
    (hp1 : ∀ z : Fin 6, ∃ j, (B u j).1 = z)
    (henc : ∑ j : Fin 6, ((B u j).2.1.val + 8 * (B u j).2.2.val) * 64 ^ (B u j).1.val = code) :
    Mapped B u id .abc (decodeRow code) := by
  intro d
  exact (row_enc_eq_decodeRow (B u) code hp1 henc d).symm

private theorem card_ov_eq_score (B : Grid) (u v : U) :
    (univ.filter fun j : Fin 6 => ∃ l : Fin 6, B u j = B v l).card = score B u v := by
  unfold score
  have hiff : ∀ j : Fin 6, (∃ l : Fin 6, B u j = B v l) ↔ (deckOf B v).contains (B u j) = true := by
    intro j
    rw [List.contains_iff_mem, deck_uses]
    exact ⟨fun ⟨l, hl⟩ => ⟨l, hl.symm⟩, fun ⟨l, hl⟩ => ⟨l, hl.symm⟩⟩
  have hnd : ((List.finRange 6).filter fun j => (deckOf B v).contains (B u j)).Nodup :=
    List.Pairwise.sublist List.filter_sublist (List.nodup_finRange 6)
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset,
    List.mem_filter, List.mem_finRange]
  exact hiff j

private theorem score_eq_amount_of_mapped {B : Grid} {u v : U} {ds es : List C}
    (hp1 : ∀ z : Fin 6, ∃ j, (B u j).1 = z)
    (nd : ds.Nodup) (hu : Mapped B u id .abc ds) (hv : Mapped B v id .abc es) :
    score B u v = amount ds es := by
  have hinj1 : Function.Injective (fun j : Fin 6 => (B u j).1) :=
    Finite.injective_iff_surjective.mpr hp1
  have hinj : Function.Injective (B u) := fun a b e => hinj1 (congrArg Prod.fst e)
  let rs := (List.finRange 6).filter fun j => (deckOf B v).contains (B u j)
  let ls := ds.filter es.contains
  have lnd : ls.Nodup := List.Pairwise.sublist List.filter_sublist nd
  have rnd : rs.Nodup := List.Pairwise.sublist List.filter_sublist (List.nodup_finRange 6)
  have hset : ls.toFinset = (rs.map (B u)).toFinset := by
    ext d
    simp only [ls, rs, List.mem_toFinset, List.mem_filter, List.mem_map, List.mem_finRange,
      true_and, List.contains_iff_mem, deck_uses]
    constructor
    · rintro ⟨hd, he⟩
      obtain ⟨j, hj⟩ := (hu d).mp hd
      obtain ⟨l, hl⟩ := (hv d).mp he
      exact ⟨j, ⟨l, hl.trans hj.symm⟩, hj⟩
    · rintro ⟨j, ⟨l, hl⟩, rfl⟩
      exact ⟨(hu (B u j)).mpr ⟨j, rfl⟩, (hv (B u j)).mpr ⟨l, hl⟩⟩
  have hcard : ls.length = (rs.map (B u)).length := by
    rw [← List.toFinset_card_of_nodup lnd, hset,
        List.toFinset_card_of_nodup (List.Nodup.map hinj rnd)]
  rw [List.length_map] at hcard
  exact hcard.symm

private def chartMove : Crossings.Move → RepeatFast.Chart.Seed.Move
  | .abc => .abc
  | .acb => .acb
  | .bac => .bac
  | .bca => .bca
  | .cab => .cab
  | .cba => .cba

private theorem lift_cells (v : Crossings.Move) (x y z : I → I)
    (ix : Function.Injective x) (iy : Function.Injective y) (iz : Function.Injective z) :
    ∃ m : Motion, m.cell = Crossings.rename v x y z ∧ Function.Injective m.cell ∧
      ∀ d e, shareAxis d e → shareAxis (m.cell d) (m.cell e) := by
  let q := Motion.common id (Function.injective_id : Function.Injective (id : I → I)) (chartMove v)
  let m := (Motion.independent x y z ix iy iz).chain q
  refine ⟨m, ?_, ?_, ?_⟩
  · cases v <;> rfl
  · exact (cart ix iy iz).comp (frame_inj Function.injective_id (chartMove v))
  · intro d e h
    rcases RepeatFast.Chart.Seed.trans id (chartMove v) d e h with hx | hy | hz
    · exact Or.inl (congrArg x hx)
    · exact Or.inr (Or.inl (congrArg y hy))
    · exact Or.inr (Or.inr (congrArg z hz))

private theorem chart_exact (n : Nat) : Crossings.cells n = unpackCells n := by
  have ins : Crossings.insert = RepeatFast.Chart.insert := by
    funext x xs
    induction xs with
    | nil => rfl
    | cons y ys ih =>
      rw [Crossings.insert, RepeatFast.Chart.insert]
      exact congrArg (fun rest : List C =>
        if Crossings.index x ≤ Crossings.index y then x :: y :: ys else y :: rest) ih
  exact congrArg (fun op => List.foldr op []
    (((List.finRange 5).flatMap (RepeatFast.Chart.deckOf (RepeatFast.Chart.unpack n))).eraseDups)) ins

private theorem decodeRow_nodup (c : Nat) : (decodeRow c).Nodup := by
  apply List.pairwise_map.mpr
  apply (List.nodup_finRange 6).imp
  exact fun ne e => ne (congrArg Prod.fst e)

private theorem sameSmart (p : List C) (xs : List I) :
    Crossings.smart p xs = RepeatFast.Chart.Seed.smart p xs := by
  induction xs with
  | nil =>
    funext ys zs i j
    rw [Crossings.smart, RepeatFast.Chart.Seed.smart]
  | cons x xs ih =>
    funext ys zs i j
    rw [Crossings.smart, RepeatFast.Chart.Seed.smart]
    exact congrArg (fun step : List I → List I → Nat → Nat → List (List C) =>
      ys.flatMap fun y => zs.flatMap fun z =>
        let t := (x,y,z)
        if Crossings.legal x y z && Crossings.allowed i t Crossings.diag &&
            Crossings.allowed j t p then
          (step (ys.erase y) (zs.erase z) (Crossings.next i t Crossings.diag)
            (Crossings.next j t p)).map (t :: ·)
        else []) ih

private theorem inRoster {p ds : List C} (h : ds ∈ neighbours p) : ds ∈ Crossings.roster p := by
  unfold Crossings.roster
  rw [sameSmart]
  exact (recognised p ds).mpr h

theorem proved : OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro B H _pov4 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hd0 hs ho0 ho1 ho2
  let sc : Picture.Scene B H := ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩
  let f : Facts B H := combinatorics sc
  let cand : Candidate B (ZMod 2) := to_candidate sc
  let enc := fun r : Fin 6 → C => ∑ j : Fin 6, ((r j).2.1.val + 8 * (r j).2.2.val) * 64 ^ (r j).1.val
  have hmap0_d : Mapped B 0 id .abc (decodeRow diagCode) :=
    mapped_of_enc B 0 diagCode (a1 0).1 hd0
  have hmap0 : Mapped B 0 id .abc diag := by
    rwa [show decodeRow diagCode = diag by exact decodeRow_diag] at hmap0_d
  have hlat := labelLatin (scene_raw sc) (fun _ _ _ e => add_left_cancel e)
    (fun _ _ _ e => add_right_cancel e)
  have hk0 : ∃ k0 ∈ ([0] : List Nat), enc (B 1) = seedAt k0 := by
    exact ⟨0, by decide, hs⟩
  obtain ⟨k0, hk0_in, hs0⟩ := hk0
  have hk0_lt : k0 < 6 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk0_in
    rcases hk0_in with rfl; decide
  have hmap1_d : Mapped B 1 id .abc (decodeRow (seedAt k0)) :=
    mapped_of_enc B 1 (seedAt k0) (a1 1).1 hs0
  let p : List C := Crossings.bases.getD k0 []
  have hp_mem : p ∈ Crossings.bases := by
    have hlen : Crossings.bases.length = 6 := by decide
    have hk' : k0 < Crossings.bases.length := by rw [hlen]; exact hk0_lt
    unfold p; rw [List.getD_eq_getElem _ _ hk']; exact List.getElem_mem hk'
  have hp_eq : decodeRow (seedAt k0) = p := by
    simpa [p] using (RepeatCrossingsProof.bases_decode_eq k0 hk0_lt).symm
  have hmap1 : Mapped B 1 id .abc p := by rwa [hp_eq] at hmap1_d
  have hp_enc : RepeatCrossingsProof.encodeRow p = seedAt k0 :=
    RepeatCrossingsProof.encodeRow_bases_eq_seedAt k0 hk0_lt
  have hmax : ∀ i j, i ≠ j → score B i j ≤ score B 0 1 := by
    have top : score B 0 1 = 3 := by
      rw [score_eq_amount_of_mapped (a1 0).1 (show diag.Nodup by decide) hmap0 hmap1]
      have hk : k0 = 0 := List.mem_singleton.mp hk0_in
      unfold p
      rw [hk]
      decide
    obtain ⟨D,G,raw,anc,bound⟩ := align (scene_raw sc)
    have lat := labelLatin raw (fun _ _ _ e => add_left_cancel e) (fun _ _ _ e => add_right_cancel e)
    intro i j ne
    rw [top]
    exact (bound i j ne).trans (ceiling (to_candidate (raw_scene raw)) anc lat)
  have hdiag : ∀ i, uses B 0 (i,i,i) := fun i =>
    (hmap0 (i,i,i)).mp (List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩)
  let st : Located B (ZMod 2) := ⟨cand, hlat, hdiag, hmax, all_prefixes sc⟩
  have id_inj : Function.Injective (id : I → I) := Function.injective_id
  obtain ⟨a, nha, na, hmap2⟩ := all_mapped st id_inj hmap1 2 (by decide) (by decide)
  obtain ⟨b, nhb, nb, hmap3⟩ := all_mapped st id_inj hmap1 3 (by decide) (by decide)
  obtain ⟨c, nhc, nc, hmap4⟩ := all_mapped st id_inj hmap1 4 (by decide) (by decide)
  have ha := inRoster nha
  have hb := inRoster nhb
  have hc := inRoster nhc
  have all_m : ∀ i : U, Mapped B i id .abc (pack p a b c i) := by
    intro i
    have e : ∀ x : U, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by decide
    rcases e i with rfl | rfl | rfl | rfl | rfl
    · exact hmap0
    · exact hmap1
    · exact hmap2
    · exact hmap3
    · exact hmap4
  have adj : compatible (amount diag p) a b c = true := by
    rw [mapped_count st id_inj (show diag.Nodup by decide) hmap0 hmap1]
    unfold compatible
    rw [Bool.and_eq_true, Bool.and_eq_true]
    exact ⟨⟨near st id_inj na hmap2 hmap3 (by decide), near st id_inj na hmap2 hmap4 (by decide)⟩,
      near st id_inj nb hmap3 hmap4 (by decide)⟩
  have hslim := check_slim st id_inj all_m
  have hsurv := rank_test st id_inj all_m

  have hov_row_eq : ∀ (u v : Crossings.U),
      (univ.filter fun j : Fin 6 => ∃ l : Fin 6, B u j = B v l).card =
      ovCode (RepeatCrossingsProof.encodeRow (pack p a b c u)) (RepeatCrossingsProof.encodeRow (pack p a b c v)) := by
    have hdm : ∀ u : Crossings.U,
        isMatch (RepeatCrossingsProof.encodeRow (pack p a b c u)) = true ∧
        decodeRow (RepeatCrossingsProof.encodeRow (pack p a b c u)) = pack p a b c u ∧
        (pack p a b c u).Nodup := by
      have ⟨ha_v, ha_dec, _, _, _⟩ := RepeatCrossingsProof.roster_link k0 hk0_lt hk0_in a (by rw [hp_eq]; exact ha)
      have ⟨hb_v, hb_dec, _, _, _⟩ := RepeatCrossingsProof.roster_link k0 hk0_lt hk0_in b (by rw [hp_eq]; exact hb)
      have ⟨hc_v, hc_dec, _, _, _⟩ := RepeatCrossingsProof.roster_link k0 hk0_lt hk0_in c (by rw [hp_eq]; exact hc)
      intro u
      have e : ∀ x : U, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by decide
      rcases e u with rfl | rfl | rfl | rfl | rfl
      · change isMatch (RepeatCrossingsProof.encodeRow Crossings.diag) = true ∧
          decodeRow (RepeatCrossingsProof.encodeRow Crossings.diag) = Crossings.diag ∧ Crossings.diag.Nodup
        rw [RepeatCrossingsProof.encodeRow_diag]
        exact ⟨isMatch_of_validCode Leaf_S0b_H1_H1_OMA.leaf_diag_valid, decodeRow_diag, by decide⟩
      · change isMatch (RepeatCrossingsProof.encodeRow p) = true ∧
          decodeRow (RepeatCrossingsProof.encodeRow p) = p ∧ p.Nodup
        rw [hp_enc]
        exact ⟨isMatch_of_validCode (List.all_eq_true.mp Leaf_S0b_H1_H1_OMA.leaf_all_seeds_valid k0
          (List.mem_range.mpr hk0_lt)), hp_eq, by rw [← hp_eq]; exact decodeRow_nodup _⟩
      · exact ⟨isMatch_of_validCode ha_v, ha_dec.symm, na⟩
      · exact ⟨isMatch_of_validCode hb_v, hb_dec.symm, nb⟩
      · exact ⟨isMatch_of_validCode hc_v, hc_dec.symm, nc⟩
    intro u v
    rw [card_ov_eq_score B u v,
        score_eq_amount_of_mapped (a1 u).1 (hdm u).2.2 (all_m u) (all_m v)]
    exact (RepeatCrossingsProof.ovCode_eq_amount_of_encodeRow (hdm u).1 (hdm v).1 (hdm u).2.1 (hdm v).2.1).symm
  have hov4_c : Leaf_S0b_H1_H1_OMA.ov4Ok (ovCode diagCode (RepeatCrossingsProof.encodeRow a) + ovCode (RepeatCrossingsProof.encodeRow p) (RepeatCrossingsProof.encodeRow a)) (Leaf_S0b_H1_H1_OMA.ov4Code (RepeatCrossingsProof.encodeRow p) (RepeatCrossingsProof.encodeRow a) (RepeatCrossingsProof.encodeRow b)) = true := by
    unfold Leaf_S0b_H1_H1_OMA.ov4Ok Leaf_S0b_H1_H1_OMA.ov4Code
    apply decide_eq_true
    rw [← RepeatCrossingsProof.encodeRow_diag]
    change ((ovCode (RepeatCrossingsProof.encodeRow (pack p a b c 0)) (RepeatCrossingsProof.encodeRow (pack p a b c 2)) + ovCode (RepeatCrossingsProof.encodeRow (pack p a b c 1)) (RepeatCrossingsProof.encodeRow (pack p a b c 2))) = 1) ∧ ((ovCode (RepeatCrossingsProof.encodeRow (pack p a b c 0)) (RepeatCrossingsProof.encodeRow (pack p a b c 2)) + ovCode (RepeatCrossingsProof.encodeRow (pack p a b c 1)) (RepeatCrossingsProof.encodeRow (pack p a b c 2)) + ovCode (RepeatCrossingsProof.encodeRow (pack p a b c 0)) (RepeatCrossingsProof.encodeRow (pack p a b c 3)) + ovCode (RepeatCrossingsProof.encodeRow (pack p a b c 1)) (RepeatCrossingsProof.encodeRow (pack p a b c 3)) + ovCode (RepeatCrossingsProof.encodeRow (pack p a b c 2)) (RepeatCrossingsProof.encodeRow (pack p a b c 3))) ≤ 3) ∧ ((ovCode (RepeatCrossingsProof.encodeRow (pack p a b c 0)) (RepeatCrossingsProof.encodeRow (pack p a b c 2)) + ovCode (RepeatCrossingsProof.encodeRow (pack p a b c 1)) (RepeatCrossingsProof.encodeRow (pack p a b c 2)) + ovCode (RepeatCrossingsProof.encodeRow (pack p a b c 0)) (RepeatCrossingsProof.encodeRow (pack p a b c 3)) + ovCode (RepeatCrossingsProof.encodeRow (pack p a b c 1)) (RepeatCrossingsProof.encodeRow (pack p a b c 3)) + ovCode (RepeatCrossingsProof.encodeRow (pack p a b c 2)) (RepeatCrossingsProof.encodeRow (pack p a b c 3))) ≤ 1)
    rw [← hov_row_eq 0 2, ← hov_row_eq 1 2, ← hov_row_eq 0 3, ← hov_row_eq 1 3, ← hov_row_eq 2 3]
    exact ⟨ho0, ho1, ho2⟩
  have hq := RepeatCrossingsProof.question_leaf p hp_mem (by rw [hp_enc]; exact List.mem_map.mpr ⟨k0, hk0_in, rfl⟩)
    a ha b hb c hc adj hslim hov4_c
  rcases hq with ⟨n, hn, fit, ne, v, x, y, z, ix, iy, iz, map⟩ | ⟨n, hn, v, x, y, z, ix, iy, iz, pr, ip, onto, fwd, bwd⟩
  · obtain ⟨m, hm, _, _⟩ := lift_cells v x y z ix iy iz
    rw [chart_exact n] at fit ne map
    have hmem : unpackCells n ∈ blocked [Leaf_S0b_H1_H1_OMA.leafBundle] := by
      rw [← Leaf_S0b_H1_H1_OMA.leafBad_eq_blocked]
      exact List.mem_map.mpr ⟨n, hn, rfl⟩
    exact Motion.obstruction (R := pack p a b c) (xs := unpackCells n)
      Leaf_S0b_H1_H1_OMA.z2bit fit ne m (by rw [hm]; exact map) hmem hsurv
  · obtain ⟨m, hm, one, clash⟩ := lift_cells v x y z ix iy iz
    let rel : Relabelling (pack p a b c) (unpack n) :=
      ⟨m.cell, fun _ _ e => one e, clash, pr, fun _ _ e => ip e, onto,
        by rw [hm]; exact fwd, by rw [hm]; exact bwd⟩
    obtain ⟨sim⟩ := restore id_inj all_m rel
    obtain ⟨pl⟩ := sim.place
    obtain ⟨decoded⟩ := (table (unpack n)).decode pl cand.different
    have hidx : showEntry n ∈ Leaf_S0b_H1_H1_OMA.leafTestCases := by
      rw [← Leaf_S0b_H1_H1_OMA.leafTestsBound_all]
      exact List.mem_map.mpr ⟨n, hn, rfl⟩
    exact exclude (Leaf_S0b_H1_H1_OMA.leaf_tests_rejected _ hidx) decoded f

end OMA.S0b_H1_H1_OMAProof

theorem OMA.solution : OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := OMA.S0b_H1_H1_OMAProof.proved
