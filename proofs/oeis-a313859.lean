import OMAStatements.S_oeis_a313859
import Mathlib

/-!
Proof of the conjectured generating function and recurrence for A313859.

Method: an explicit distance certificate for the periodic graph G of the statement. Every vertex
outside the origin cell lies on one of the rays through the vertices of the growth polygon or in
one of the cones between them (split into a finite corner, two boundary strips and an interior),
and is written as base + k T + j U with a base from a finite list. The certificate gives the
distance of each code as v + lT k + lU j. A Boolean checker, evaluated by the kernel, verifies that
every neighbour of a coded vertex has a code of value at most one more, that every coded vertex
other than the base vertex has a neighbour of value exactly one less, and that codes are
injective. So the ball of radius n is the image of the codes of value at most n, and the number
of vertices at distance n is a sum of explicit quasi-linear counts, which satisfies both
conjectures. The bridge to SimpleGraph.dist: walks in G are exactly walks along the listed
neighbour offsets (both orientations of the edge list E), and G is connected because explicit
paths join the base vertex to its two lattice translates and to a vertex of every class.
The certificate data was produced by a script.
-/

open SimpleGraph renaming fromRel → relG
open Bool renaming and_eq_true → bAnd, or_eq_true → bOr
open List renaming range → lr, range' → lrs, getD_eq_getElem → getE, getD_eq_default → getD0, map_congr_left → lMap, mem_range → inR, sum_map_mul_left → sumML, mem_toFinset → inFS, all_eq_true → lAll, sum_map_add → lAdd, mem_map → inMap, map_cons → lCons, sum_cons → sumC, getElem_mem → elemIn
open Finset renaming mem_biUnion → inBU, disjoint_left → disjL, mem_union → inU, card_biUnion → cardBU, mem_range → inFR, mem_image → inIm, sum_congr → fsC, range → fr
open Nat renaming mul_le_mul_left → mulL, dvd_add_left → dvdL, lt_or_ge → ltGe, le_zero → leZ
open Prod renaming ext → pExt
open Function renaming onFun → onF

alias decT := decide_eq_true_eq
alias pairEq := Prod.mk.injEq
alias aTrue := and_true
alias tAnd := true_and
namespace GalCert

/-- A target code given by affine forms in two free variables `k1 j1`. -/
structure Tgt where
  r : ℕ
  b : ℕ
  ka : ℕ
  kb : ℕ
  kc : ℕ
  ja : ℕ
  jb : ℕ
  jc : ℕ
  e : ℕ

def Tgt.dflt : Tgt := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-- A rule: `s b e` is a target in the same region at base `b` (offsets derived by the checker),
`f t` an explicit target. -/
inductive Rule where
  | s (b e : ℕ)
  | f (t : Tgt)

structure Base (m : ℕ) where
  x : ℤ
  y : ℤ
  i : Fin m
  v : ℕ
  out : List (List Rule)
  pred : List Rule

structure Region (m : ℕ) where
  kd : ℕ
  Tx : ℤ
  Ty : ℤ
  Ux : ℤ
  Uy : ℤ
  tests : List (ℤ × ℤ × ℤ)
  px : ℤ
  py : ℤ
  pc : ℤ
  pM : ℤ
  qx : ℤ
  qy : ℤ
  qc : ℤ
  qM : ℤ
  lT : ℕ
  lU : ℕ
  al : ℕ
  be : ℕ
  bv : List (Base m)

structure Cfg (m : ℕ) where
  adj : Fin m → List (ℤ × ℤ × Fin m)
  x0 : ℤ × ℤ × Fin m
  L : ℕ
  rs : List (Region m)
  csL : List (List (List (Bool × ℕ × ℕ)))
  r0 : ℕ
  b0 : ℕ

variable {m : ℕ} [NeZero m]

def Base.dflt : Base m := ⟨0, 0, 0, 0, [], []⟩
def Region.dflt : Region m := ⟨0, 0, 0, 0, 0, [], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, []⟩
def edflt : ℤ × ℤ × Fin m := (0, 0, 0)

def nbrs (adj : Fin m → List (ℤ × ℤ × Fin m)) (v : ℤ × ℤ × Fin m) : Finset (ℤ × ℤ × Fin m) :=
  ((adj v.2.2).map (λ d ↦ (v.1 + d.1, v.2.1 + d.2.1, d.2.2))).toFinset

def ball (adj : Fin m → List (ℤ × ℤ × Fin m)) (x0 : ℤ × ℤ × Fin m) : ℕ → Finset (ℤ × ℤ × Fin m)
  | 0 => {x0}
  | n + 1 => ball adj x0 n ∪ (ball adj x0 n).biUnion (nbrs adj)

def sh (p d : ℤ × ℤ × Fin m) : ℤ × ℤ × Fin m := (p.1 + d.1, p.2.1 + d.2.1, d.2.2)

namespace Cfg
variable (C : Cfg m)

def rg (r : ℕ) : Region m := C.rs.getD r Region.dflt
def bs (r b : ℕ) : Base m := (C.rg r).bv.getD b Base.dflt

def dec (r b k j : ℕ) : ℤ × ℤ × Fin m :=
  ((C.bs r b).x + (k : ℤ) * (C.rg r).Tx + (j : ℤ) * (C.rg r).Ux,
   (C.bs r b).y + (k : ℤ) * (C.rg r).Ty + (j : ℤ) * (C.rg r).Uy, (C.bs r b).i)

def val (r b k j : ℕ) : ℕ := (C.bs r b).v + (C.rg r).lT * k + (C.rg r).lU * j

def OK (r b k j : ℕ) : Prop :=
  r < C.rs.length ∧ b < (C.rg r).bv.length ∧ (1 ≤ (C.rg r).kd ∨ k = 0) ∧
    (2 ≤ (C.rg r).kd ∨ j = 0)

def ncases (kd : ℕ) : ℕ := if kd = 0 then 1 else if kd = 1 then 2 else 4

/-- Closure/Lipschitz rule check for source base `B` in region `R`, edge `d`, case `(kk, jj)`. -/
def okOut (R : Region m) (B : Base m) (d : ℤ × ℤ × Fin m) (kk jj : ℕ) (t : Tgt) : Bool :=
  let R' := C.rg t.r
  let B' := C.bs t.r t.b
  decide (t.r < C.rs.length) && decide (t.b < R'.bv.length) &&
  (decide (1 ≤ R'.kd) || (t.ka == 0 && t.kb == 0 && t.kc == 0)) &&
  (decide (2 ≤ R'.kd) || (t.ja == 0 && t.jb == 0 && t.jc == 0)) &&
  decide ((t.ka : ℤ) * R'.Tx + (t.ja : ℤ) * R'.Ux = (kk : ℤ) * R.Tx) &&
  decide ((t.kb : ℤ) * R'.Tx + (t.jb : ℤ) * R'.Ux = (jj : ℤ) * R.Ux) &&
  decide (B'.x + (t.kc : ℤ) * R'.Tx + (t.jc : ℤ) * R'.Ux = B.x + d.1 + (kk : ℤ) * R.Tx + (jj : ℤ) * R.Ux) &&
  decide ((t.ka : ℤ) * R'.Ty + (t.ja : ℤ) * R'.Uy = (kk : ℤ) * R.Ty) &&
  decide ((t.kb : ℤ) * R'.Ty + (t.jb : ℤ) * R'.Uy = (jj : ℤ) * R.Uy) &&
  decide (B'.y + (t.kc : ℤ) * R'.Ty + (t.jc : ℤ) * R'.Uy = B.y + d.2.1 + (kk : ℤ) * R.Ty + (jj : ℤ) * R.Uy) &&
  decide (B'.i = d.2.2) &&
  decide (R'.lT * t.ka + R'.lU * t.ja ≤ R.lT * kk) && decide (R'.lT * t.kb + R'.lU * t.jb ≤ R.lU * jj) &&
  decide (B'.v + R'.lT * t.kc + R'.lU * t.jc ≤ B.v + R.lT * kk + R.lU * jj + 1)

/-- Descending rule check: the target code is a neighbour one step closer. -/
def okPred (R : Region m) (B : Base m) (kk jj : ℕ) (t : Tgt) : Bool :=
  let R' := C.rg t.r
  let B' := C.bs t.r t.b
  let d := (C.adj B'.i).getD t.e edflt
  decide (t.r < C.rs.length) && decide (t.b < R'.bv.length) &&
  decide (t.e < (C.adj B'.i).length) &&
  (decide (1 ≤ R'.kd) || (t.ka == 0 && t.kb == 0 && t.kc == 0)) &&
  (decide (2 ≤ R'.kd) || (t.ja == 0 && t.jb == 0 && t.jc == 0)) &&
  decide ((t.ka : ℤ) * R'.Tx + (t.ja : ℤ) * R'.Ux = (kk : ℤ) * R.Tx) &&
  decide ((t.kb : ℤ) * R'.Tx + (t.jb : ℤ) * R'.Ux = (jj : ℤ) * R.Ux) &&
  decide (B'.x + (t.kc : ℤ) * R'.Tx + (t.jc : ℤ) * R'.Ux + d.1 = B.x + (kk : ℤ) * R.Tx + (jj : ℤ) * R.Ux) &&
  decide ((t.ka : ℤ) * R'.Ty + (t.ja : ℤ) * R'.Uy = (kk : ℤ) * R.Ty) &&
  decide ((t.kb : ℤ) * R'.Ty + (t.jb : ℤ) * R'.Uy = (jj : ℤ) * R.Uy) &&
  decide (B'.y + (t.kc : ℤ) * R'.Ty + (t.jc : ℤ) * R'.Uy + d.2.1 = B.y + (kk : ℤ) * R.Ty + (jj : ℤ) * R.Uy) &&
  decide (d.2.2 = B.i) &&
  decide (R'.lT * t.ka + R'.lU * t.ja = R.lT * kk) && decide (R'.lT * t.kb + R'.lU * t.jb = R.lU * jj) &&
  decide (B'.v + R'.lT * t.kc + R'.lU * t.jc + 1 = B.v + R.lT * kk + R.lU * jj)

/-- Zone membership of a base, and invariance of the zone under the region's translations. -/
def okZone (R : Region m) (B : Base m) : Bool :=
  R.tests.all (λ f ↦ decide (f.2.2 ≤ f.1 * B.x + f.2.1 * B.y) &&
    (decide (R.kd = 0) || decide (0 ≤ f.1 * R.Tx + f.2.1 * R.Ty)) &&
    (decide (R.kd ≤ 1) || decide (0 ≤ f.1 * R.Ux + f.2.1 * R.Uy)))

def okCoord (R : Region m) (B : Base m) : Bool :=
  (decide (R.kd = 0) ||
    (decide (R.pc ≤ R.px * B.x + R.py * B.y) && decide (R.px * B.x + R.py * B.y < R.pc + R.pM))) &&
  (decide (R.kd ≤ 1) ||
    (decide (R.qc ≤ R.qx * B.x + R.qy * B.y) && decide (R.qx * B.x + R.qy * B.y < R.qc + R.qM)))

def okRegCoord (R : Region m) : Bool :=
  (decide (R.kd = 0) || (decide (0 < R.pM) && decide (R.px * R.Tx + R.py * R.Ty = R.pM))) &&
  (decide (R.kd ≤ 1) || (decide (R.px * R.Ux + R.py * R.Uy = 0) && decide (0 < R.qM) &&
    decide (R.qx * R.Ux + R.qy * R.Uy = R.qM) && decide (R.qx * R.Tx + R.qy * R.Ty = 0)))

/-- Step costs: a `T` step costs `lT`, a `U` step costs `lU`; `al` `T` steps and `be` `U` steps both cost
`al * lT`, which divides the global period `L`. -/
def okCost (L : ℕ) (R : Region m) : Bool :=
  (decide (R.kd = 0) || (decide (0 < R.lT) && decide (L % R.lT = 0))) &&
  (decide (R.kd ≤ 1) || (decide (0 < R.lU) && decide (0 < R.al) && decide (0 < R.be) &&
    decide (R.al * R.lT = R.be * R.lU) && decide (L % (R.al * R.lT) = 0)))

/-- Strict lexicographic order on base coordinates `(x, y, i)`. -/
def blt (a b : Base m) : Bool :=
  decide (a.x < b.x) || (decide (a.x = b.x) && (decide (a.y < b.y) ||
    (decide (a.y = b.y) && decide (a.i.val < b.i.val))))

/-- The bases of a region are listed in strictly increasing order, hence are distinct. -/
def sortedB : List (Base m) → Bool
  | a :: b :: l => blt a b && sortedB (b :: l)
  | _ => true

/-- Offsets `(kc, jc)` with `kc T + jc U = (dx, dy)` in region `R`, read off by the coordinate functionals. -/
def offs (R : Region m) (dx dy : ℤ) : ℕ × ℕ :=
  (if R.kd = 0 then 0 else ((R.px * dx + R.py * dy) / R.pM).toNat,
   if R.kd ≤ 1 then 0 else ((R.qx * dx + R.qy * dy) / R.qM).toNat)

def expOut (r : ℕ) (R : Region m) (B : Base m) (d : ℤ × ℤ × Fin m) (kk jj : ℕ) : Rule → Tgt
  | .f t => t
  | .s b e =>
    let B' := R.bv.getD b Base.dflt
    let o := offs R (B.x + d.1 + (kk : ℤ) * R.Tx + (jj : ℤ) * R.Ux - B'.x)
      (B.y + d.2.1 + (kk : ℤ) * R.Ty + (jj : ℤ) * R.Uy - B'.y)
    ⟨r, b, kk, 0, o.1, 0, jj, o.2, e⟩

def expPred (r : ℕ) (R : Region m) (B : Base m) (kk jj : ℕ) : Rule → Tgt
  | .f t => t
  | .s b e =>
    let B' := R.bv.getD b Base.dflt
    let d := (C.adj B'.i).getD e edflt
    let o := offs R (B.x + (kk : ℤ) * R.Tx + (jj : ℤ) * R.Ux - B'.x - d.1)
      (B.y + (kk : ℤ) * R.Ty + (jj : ℤ) * R.Uy - B'.y - d.2.1)
    ⟨r, b, kk, 0, o.1, 0, jj, o.2, e⟩

def ci (k j : ℕ) : ℕ := (if k = 0 then 0 else 1) + (if j = 0 then 0 else 2)
def kkOf (c : ℕ) : ℕ := c % 2
def jjOf (c : ℕ) : ℕ := c / 2

def bOk (r b : ℕ) : Bool :=
  let R := C.rg r
  let B := C.bs r b
  okZone R B && okCoord R B && decide (R.kd ≤ 2) &&
  (!decide (B.v = 0) || decide (C.dec r b 0 0 = C.x0)) &&
  (lr (C.adj B.i).length).all (λ e ↦ (lr (ncases R.kd)).all (λ c ↦
    C.okOut R B ((C.adj B.i).getD e edflt) (kkOf c) (jjOf c)
      (expOut r R B ((C.adj B.i).getD e edflt) (kkOf c) (jjOf c) ((B.out.getD e []).getD c (.f Tgt.dflt))))) &&
  (lr (ncases R.kd)).all (λ c ↦
    (decide (kkOf c = 0 ∧ jjOf c = 0 ∧ B.v = 0)) ||
      C.okPred R B (kkOf c) (jjOf c) (C.expPred r R B (kkOf c) (jjOf c) (B.pred.getD c (.f Tgt.dflt))))

def toT (r : ℕ) (s : Bool) (ζ idx : ℕ) : ℤ × ℤ × ℤ :=
  (C.rg (if s then ζ else r)).tests.getD idx (0, 0, 0)

def okCert (ε ζ : ℕ) (l : List (Bool × ℕ × ℕ)) : Bool :=
  decide ((l.map (λ t ↦ (t.2.2 : ℤ) * (C.toT ε t.1 ζ t.2.1).1)).sum = 0) &&
  decide ((l.map (λ t ↦ (t.2.2 : ℤ) * (C.toT ε t.1 ζ t.2.1).2.1)).sum = 0) &&
  decide (0 < (l.map (λ t ↦ (t.2.2 : ℤ) * (C.toT ε t.1 ζ t.2.1).2.2)).sum)

def hasCert (ε ζ : ℕ) : Bool :=
  C.okCert ε ζ ((C.csL.getD ε []).getD ζ [])

def ck : Bool :=
  decide (0 < C.L) &&
  decide (C.r0 < C.rs.length) && decide (C.b0 < (C.rg C.r0).bv.length) &&
  decide ((C.bs C.r0 C.b0).v = 0) && decide (C.dec C.r0 C.b0 0 0 = C.x0) &&
  (lr C.rs.length).all (λ r ↦ okRegCoord (C.rg r) && okCost C.L (C.rg r) && sortedB (C.rg r).bv &&
    (lr (C.rg r).bv.length).all (λ b ↦ C.bOk r b)) &&
  (lr C.rs.length).all (λ ε ↦ (lr C.rs.length).all (λ ζ ↦
    decide (ε ≤ ζ) || C.hasCert ε ζ))

end Cfg
end GalCert
namespace GalCert
namespace Cfg
variable {m : ℕ} [NeZero m] (C : Cfg m)

lemma all_range {p : ℕ → Bool} {n : ℕ} (h : (lr n).all p = true) {i : ℕ} (hi : i < n) :
    p i = true := by
  rw [lAll] at h
  exact h i (List.mem_range.mpr hi)

lemma kk_ci (k j : ℕ) : kkOf (ci k j) = if k = 0 then 0 else 1 := by
  unfold kkOf ci; split_ifs <;> simp_all

lemma jj_ci (k j : ℕ) : jjOf (ci k j) = if j = 0 then 0 else 1 := by
  unfold jjOf ci; split_ifs <;> simp_all

lemma ci_lt {K k j : ℕ} (hK : K ≤ 2) (γ : 1 ≤ K ∨ k = 0) (δ : 2 ≤ K ∨ j = 0) :
    ci k j < ncases K := by
  unfold ci ncases; split_ifs <;> omega

lemma kk_eq (k : ℕ) : ((k : ℤ)) = ((if k = 0 then 0 else 1 : ℕ) : ℤ) * ((k - 1 : ℕ) : ℤ) +
    ((if k = 0 then 0 else 1 : ℕ) : ℤ) := by
  split_ifs with h
  · simp [h]
  · have : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr h
    push_cast [Nat.cast_sub this]; ring

lemma kk_eqN (k : ℕ) : k = (if k = 0 then 0 else 1) * (k - 1) + (if k = 0 then 0 else 1) := by
  split_ifs with h <;> omega

lemma aff_le {vB vB' a b a' b' ka kb kc ja jb jc kk jj K1 J1 : ℕ} (γ : a' * ka + b' * ja ≤ a * kk)
    (δ : a' * kb + b' * jb ≤ b * jj) (h3 : vB' + a' * kc + b' * jc ≤ vB + a * kk + b * jj + 1) :
    vB' + a' * (ka * K1 + kb * J1 + kc) + b' * (ja * K1 + jb * J1 + jc) ≤
      vB + a * (kk * K1 + kk) + b * (jj * J1 + jj) + 1 := by
  have e1 : vB' + a' * (ka * K1 + kb * J1 + kc) + b' * (ja * K1 + jb * J1 + jc) =
      (vB' + a' * kc + b' * jc) + K1 * (a' * ka + b' * ja) + J1 * (a' * kb + b' * jb) := by ring
  have e2 : vB + a * (kk * K1 + kk) + b * (jj * J1 + jj) + 1 =
      (vB + a * kk + b * jj + 1) + K1 * (a * kk) + J1 * (b * jj) := by ring
  rw [e1, e2]
  exact Nat.add_le_add (Nat.add_le_add h3 (mulL _ γ)) (mulL _ δ)

lemma aff_eq {vB vB' a b a' b' ka kb kc ja jb jc kk jj K1 J1 : ℕ} (γ : a' * ka + b' * ja = a * kk)
    (δ : a' * kb + b' * jb = b * jj) (h3 : vB' + a' * kc + b' * jc + 1 = vB + a * kk + b * jj) :
    vB' + a' * (ka * K1 + kb * J1 + kc) + b' * (ja * K1 + jb * J1 + jc) + 1 =
      vB + a * (kk * K1 + kk) + b * (jj * J1 + jj) := by
  have e1 : vB' + a' * (ka * K1 + kb * J1 + kc) + b' * (ja * K1 + jb * J1 + jc) + 1 =
      (vB' + a' * kc + b' * jc + 1) + K1 * (a' * ka + b' * ja) + J1 * (a' * kb + b' * jb) := by ring
  have e2 : vB + a * (kk * K1 + kk) + b * (jj * J1 + jj) =
      (vB + a * kk + b * jj) + K1 * (a * kk) + J1 * (b * jj) := by ring
  rw [e1, e2, γ, δ, h3]

structure Facts (C : Cfg m) : Prop where
  Lpos : 0 < C.L
  r0 : C.r0 < C.rs.length
  b0 : C.b0 < (C.rg C.r0).bv.length
  v0 : (C.bs C.r0 C.b0).v = 0
  d0 : C.dec C.r0 C.b0 0 0 = C.x0
  rg : ∀ r < C.rs.length, okRegCoord (C.rg r) = true
  cost : ∀ r < C.rs.length, okCost C.L (C.rg r) = true
  sorted : ∀ r < C.rs.length, sortedB (C.rg r).bv = true
  base : ∀ r < C.rs.length, ∀ b < (C.rg r).bv.length, C.bOk r b = true
  cert : ∀ ε < C.rs.length, ∀ ζ < C.rs.length, ¬ ε ≤ ζ → C.hasCert ε ζ = true

lemma facts (hc : C.ck = true) : Facts C := by
  unfold ck at hc
  simp only [bAnd, decT] at hc
  obtain ⟨⟨⟨⟨⟨⟨γ, δ⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hc
  refine ⟨γ, δ, h3, h4, h5, ?_, ?_, ?_, ?_, ?_⟩
  · intro r ι
    have := all_range h6 ι
    simp only [bAnd] at this
    exact this.1.1.1
  · intro r ι
    have := all_range h6 ι
    simp only [bAnd] at this
    exact this.1.1.2
  · intro r ι
    have := all_range h6 ι
    simp only [bAnd] at this
    exact this.1.2
  · intro r ι b θ
    have := all_range h6 ι
    simp only [bAnd] at this
    exact all_range this.2 θ
  · intro ε γ' ζ δ' hne
    have := all_range (all_range h7 γ') δ'
    simp only [bOr, decT] at this
    exact this.resolve_left hne

section
variable {C}

lemma okBase_parts {r b : ℕ} (h : C.bOk r b = true) :
    okZone (C.rg r) (C.bs r b) = true ∧ okCoord (C.rg r) (C.bs r b) = true ∧ (C.rg r).kd ≤ 2 ∧
    ((C.bs r b).v = 0 → C.dec r b 0 0 = C.x0) ∧
    (∀ e < (C.adj (C.bs r b).i).length, ∀ c < ncases (C.rg r).kd,
      C.okOut (C.rg r) (C.bs r b) ((C.adj (C.bs r b).i).getD e edflt) (kkOf c) (jjOf c)
        (expOut r (C.rg r) (C.bs r b) ((C.adj (C.bs r b).i).getD e edflt) (kkOf c) (jjOf c)
          (((C.bs r b).out.getD e []).getD c (.f Tgt.dflt))) = true) ∧
    (∀ c < ncases (C.rg r).kd, (kkOf c = 0 ∧ jjOf c = 0 ∧ (C.bs r b).v = 0) ∨
      C.okPred (C.rg r) (C.bs r b) (kkOf c) (jjOf c)
        (C.expPred r (C.rg r) (C.bs r b) (kkOf c) (jjOf c) ((C.bs r b).pred.getD c (.f Tgt.dflt))) = true) ∧
    True := by
  unfold bOk at h
  simp only [bAnd, bOr, decT, Bool.not_eq_true',
    decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨⟨⟨hz, hco⟩, hk⟩, h0⟩, ho⟩, hp⟩ := h
  refine ⟨hz, hco, hk, ?_, ?_, ?_, ?_⟩
  · intro η; rcases h0 with h0 | h0
    · exact absurd η h0
    · exact h0
  · intro e he c hc
    exact all_range (all_range ho he) hc
  · intro c hc
    have := all_range hp hc
    simp only [bOr, decT] at this
    exact this
  · trivial

lemma blt_trans {a b c : Base m} (γ : blt a b = true) (δ : blt b c = true) : blt a c = true := by
  unfold blt at *
  simp only [bOr, bAnd, decT] at *
  omega

lemma blt_ne {a b : Base m} (h : blt a b = true) (hx : a.x = b.x) (hy : a.y = b.y) (hi : a.i = b.i) :
    False := by
  have η : a.i.val = b.i.val := by rw [hi]
  unfold blt at h
  simp only [bOr, bAnd, decT] at h
  omega

lemma sortedB_pairwise : ∀ l : List (Base m), sortedB l = true → l.Pairwise (λ a b ↦ blt a b = true)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: l, h => by
    have h' : blt a b = true ∧ sortedB (b :: l) = true := by simpa [sortedB] using h
    have ih := sortedB_pairwise (b :: l) h'.2
    refine List.Pairwise.cons ?_ ih
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact h'.1
    · exact blt_trans h'.1 (List.rel_of_pairwise_cons ih hc)

lemma out_sound (hc : C.ck = true) {r b k j : ℕ} (η : C.OK r b k j) {e : ℕ}
    (he : e < (C.adj (C.bs r b).i).length) :
    ∃ r' b' k' j', C.OK r' b' k' j' ∧
      C.dec r' b' k' j' = sh (C.dec r b k j) ((C.adj (C.bs r b).i).getD e edflt) ∧
      C.val r' b' k' j' ≤ C.val r b k j + 1 := by
  obtain ⟨ι, θ, κ, μ⟩ := η
  have F := facts C hc
  obtain ⟨-, -, hK, -, ho, -, -⟩ := okBase_parts (F.base r ι b θ)
  have hci := ci_lt hK κ μ
  have h := ho e he (ci k j) hci
  set t := expOut r (C.rg r) (C.bs r b) ((C.adj (C.bs r b).i).getD e edflt) (kkOf (ci k j))
    (jjOf (ci k j)) (((C.bs r b).out.getD e []).getD (ci k j) (.f Tgt.dflt))
  set d := (C.adj (C.bs r b).i).getD e edflt
  rw [kk_ci, jj_ci] at h
  unfold okOut at h
  simp only [bAnd, bOr, decT, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ι', θ'⟩, hK1⟩, hK2⟩, ex1⟩, ex2⟩, ex3⟩, ey1⟩, ey2⟩, ey3⟩, hi⟩, hv1⟩, hv2⟩, hv3⟩ := h
  refine ⟨t.r, t.b, t.ka * (k - 1) + t.kb * (j - 1) + t.kc, t.ja * (k - 1) + t.jb * (j - 1) + t.jc,
    ⟨ι', θ', ?_, ?_⟩, ?_, ?_⟩
  · obtain h | h := hK1
    · exact Or.inl h
    · right; rw [h.1.1, h.1.2, h.2]; simp
  · obtain h | h := hK2
    · exact Or.inl h
    · right; rw [h.1.1, h.1.2, h.2]; simp
  · have ek := kk_eq k
    have ej := kk_eq j
    set kk := (if k = 0 then 0 else 1 : ℕ)
    set jj := (if j = 0 then 0 else 1 : ℕ)
    unfold dec sh
    refine pExt ?_ (pExt ?_ ?_)
    · simp only
      push_cast
      rw [ek, ej]
      linear_combination ex3 + ((k - 1 : ℕ) : ℤ) * ex1 + ((j - 1 : ℕ) : ℤ) * ex2
    · simp only
      push_cast
      rw [ek, ej]
      linear_combination ey3 + ((k - 1 : ℕ) : ℤ) * ey1 + ((j - 1 : ℕ) : ℤ) * ey2
    · exact hi
  · have ek := kk_eqN k
    have ej := kk_eqN j
    set kk := (if k = 0 then 0 else 1 : ℕ)
    set jj := (if j = 0 then 0 else 1 : ℕ)
    unfold val
    have := aff_le (K1 := k - 1) (J1 := j - 1) hv1 hv2 hv3
    rw [← ek, ← ej] at this
    exact this

lemma pred_sound (hc : C.ck = true) {r b k j : ℕ} (η : C.OK r b k j)
    (hpos : 0 < C.val r b k j) :
    ∃ r' b' k' j', C.OK r' b' k' j' ∧ C.val r' b' k' j' + 1 = C.val r b k j ∧
      C.dec r b k j ∈ nbrs C.adj (C.dec r' b' k' j') := by
  obtain ⟨ι, θ, κ, μ⟩ := η
  have F := facts C hc
  obtain ⟨-, -, hK, -, -, hp, -⟩ := okBase_parts (F.base r ι b θ)
  have hci := ci_lt hK κ μ
  have h := hp (ci k j) hci
  set t := C.expPred r (C.rg r) (C.bs r b) (kkOf (ci k j)) (jjOf (ci k j))
    ((C.bs r b).pred.getD (ci k j) (.f Tgt.dflt))
  rw [kk_ci, jj_ci] at h
  rcases h with ⟨γ, δ, h3⟩ | h
  · exfalso
    unfold val at hpos
    split_ifs at γ δ with hk0 hj0 <;> simp_all
  unfold okPred at h
  simp only [bAnd, bOr, decT, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ι', θ'⟩, he⟩, hK1⟩, hK2⟩, ex1⟩, ex2⟩, ex3⟩, ey1⟩, ey2⟩, ey3⟩, hi⟩, hv1⟩, hv2⟩, hv3⟩ := h
  refine ⟨t.r, t.b, t.ka * (k - 1) + t.kb * (j - 1) + t.kc, t.ja * (k - 1) + t.jb * (j - 1) + t.jc,
    ⟨ι', θ', ?_, ?_⟩, ?_, ?_⟩
  · obtain h | h := hK1
    · exact Or.inl h
    · right; rw [h.1.1, h.1.2, h.2]; simp
  · obtain h | h := hK2
    · exact Or.inl h
    · right; rw [h.1.1, h.1.2, h.2]; simp
  · have ek := kk_eqN k
    have ej := kk_eqN j
    set kk := (if k = 0 then 0 else 1 : ℕ)
    set jj := (if j = 0 then 0 else 1 : ℕ)
    unfold val
    have := aff_eq (K1 := k - 1) (J1 := j - 1) hv1 hv2 hv3
    rw [← ek, ← ej] at this
    exact this
  · unfold nbrs
    rw [inFS, inMap]
    refine ⟨(C.adj (C.bs t.r t.b).i).getD t.e edflt, ?_, ?_⟩
    · rw [getE _ _ he]; exact elemIn he
    · have ek := kk_eq k
      have ej := kk_eq j
      set kk := (if k = 0 then 0 else 1 : ℕ)
      set jj := (if j = 0 then 0 else 1 : ℕ)
      unfold dec
      refine pExt ?_ (pExt ?_ ?_)
      · simp only
        push_cast
        rw [ek, ej]
        linear_combination ex3 + ((k - 1 : ℕ) : ℤ) * ex1 + ((j - 1 : ℕ) : ℤ) * ex2
      · simp only
        push_cast
        rw [ek, ej]
        linear_combination ey3 + ((k - 1 : ℕ) : ℤ) * ey1 + ((j - 1 : ℕ) : ℤ) * ey2
      · exact hi

end
end Cfg
end GalCert
namespace GalCert
namespace Cfg
variable {m : ℕ} [NeZero m] {C : Cfg m}

lemma zone_sound (hc : C.ck = true) {r b k j : ℕ} (η : C.OK r b k j) :
    ∀ f ∈ (C.rg r).tests, f.2.2 ≤ f.1 * (C.dec r b k j).1 + f.2.1 * (C.dec r b k j).2.1 := by
  obtain ⟨ι, θ, κ, μ⟩ := η
  have F := facts C hc
  obtain ⟨hz, -, -, -, -, -, -⟩ := okBase_parts (F.base r ι b θ)
  intro f hf
  unfold okZone at hz
  rw [lAll] at hz
  have h := hz f hf
  simp only [bAnd, bOr, decT] at h
  obtain ⟨⟨h0, γ⟩, δ⟩ := h
  have t1 : 0 ≤ (k : ℤ) * (f.1 * (C.rg r).Tx + f.2.1 * (C.rg r).Ty) := by
    rcases γ with γ | γ
    · rcases κ with h | h
      · omega
      · simp [h]
    · exact mul_nonneg (by positivity) γ
  have t2 : 0 ≤ (j : ℤ) * (f.1 * (C.rg r).Ux + f.2.1 * (C.rg r).Uy) := by
    rcases δ with δ | δ
    · rcases μ with h | h
      · omega
      · simp [h]
    · exact mul_nonneg (by positivity) δ
  unfold dec
  linarith

lemma cert_sum (x y : ℤ) (l : List (Bool × ℕ × ℕ)) (tf : Bool → ℕ → ℤ × ℤ × ℤ)
    (h : ∀ t ∈ l, (tf t.1 t.2.1).2.2 ≤ (tf t.1 t.2.1).1 * x + (tf t.1 t.2.1).2.1 * y) :
    (l.map (λ t ↦ (t.2.2 : ℤ) * (tf t.1 t.2.1).2.2)).sum ≤
      x * (l.map (λ t ↦ (t.2.2 : ℤ) * (tf t.1 t.2.1).1)).sum +
      y * (l.map (λ t ↦ (t.2.2 : ℤ) * (tf t.1 t.2.1).2.1)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [lCons, sumC]
    have ha := h a (List.mem_cons_self ..)
    have hl := ih (λ t ht ↦ h t (List.mem_cons_of_mem _ ht))
    have : (a.2.2 : ℤ) * (tf a.1 a.2.1).2.2 ≤ (a.2.2 : ℤ) * ((tf a.1 a.2.1).1 * x + (tf a.1 a.2.1).2.1 * y) :=
      mul_le_mul_of_nonneg_left ha (by positivity)
    nlinarith [this, hl]

lemma getD_test {l : List (ℤ × ℤ × ℤ)} {x y : ℤ}
    (h : ∀ f ∈ l, f.2.2 ≤ f.1 * x + f.2.1 * y) (i : ℕ) :
    (l.getD i (0, 0, 0)).2.2 ≤ (l.getD i (0, 0, 0)).1 * x + (l.getD i (0, 0, 0)).2.1 * y := by
  rcases lt_or_ge i l.length with hi | hi
  · rw [getE _ _ hi]; exact h _ (elemIn hi)
  · rw [getD0 _ _ hi]; simp

lemma zones_lt (hc : C.ck = true) {ε ζ : ℕ} (γ : ε < C.rs.length)
    (δ : ζ < C.rs.length) (hne : ¬ ε ≤ ζ) (x y : ℤ)
    (z1 : ∀ f ∈ (C.rg ε).tests, f.2.2 ≤ f.1 * x + f.2.1 * y)
    (z2 : ∀ f ∈ (C.rg ζ).tests, f.2.2 ≤ f.1 * x + f.2.1 * y) : False := by
  have F := facts C hc
  have hh := F.cert ε γ ζ δ hne
  unfold hasCert okCert at hh
  simp only [bAnd, decT] at hh
  obtain ⟨⟨s1, s2⟩, s3⟩ := hh
  set c2 := (C.csL.getD ε []).getD ζ []
  have := cert_sum x y c2 (λ s i ↦ C.toT ε s ζ i) (by
    intro t _
    unfold toT
    split_ifs
    · exact getD_test z2 _
    · exact getD_test z1 _)
  beta_reduce at this
  rw [s1, s2] at this
  linarith

lemma no_two_zones (hc : C.ck = true) {ε ζ : ℕ} (γ : ε < C.rs.length)
    (δ : ζ < C.rs.length) (hne : ε ≠ ζ) (x y : ℤ)
    (z1 : ∀ f ∈ (C.rg ε).tests, f.2.2 ≤ f.1 * x + f.2.1 * y)
    (z2 : ∀ f ∈ (C.rg ζ).tests, f.2.2 ≤ f.1 * x + f.2.1 * y) : False := by
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact zones_lt (C := C) hc δ γ (not_le.mpr h) x y z2 z1
  · exact zones_lt (C := C) hc γ δ (not_le.mpr h) x y z1 z2

lemma coord_unique {a a' c M : ℤ} {k k' : ℕ} (hM : 0 < M) (ha : c ≤ a) (ha' : a < c + M)
    (θ : c ≤ a') (θ' : a' < c + M) (h : a + k * M = a' + k' * M) : k = k' := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hl | hl
  · have : (k : ℤ) + 1 ≤ k' := by exact_mod_cast hl
    nlinarith
  · have : (k' : ℤ) + 1 ≤ k := by exact_mod_cast hl
    nlinarith

lemma distinct_idx (hc : C.ck = true) {r b b2 : ℕ} (ι : r < C.rs.length)
    (θ : b < (C.rg r).bv.length) (hb2 : b2 < (C.rg r).bv.length)
    (hx : (C.bs r b2).x = (C.bs r b).x) (hy : (C.bs r b2).y = (C.bs r b).y)
    (hi : (C.bs r b2).i = (C.bs r b).i) : b2 = b := by
  have hp := sortedB_pairwise _ ((facts C hc).sorted r ι)
  rw [List.pairwise_iff_getElem] at hp
  unfold bs at hx hy hi
  rw [getE _ _ θ, getE _ _ hb2] at hx hy hi
  rcases Nat.lt_trichotomy b2 b with h | h | h
  · exact (blt_ne (hp b2 b hb2 θ h) hx hy hi).elim
  · exact h
  · exact (blt_ne (hp b b2 θ hb2 h) hx.symm hy.symm hi.symm).elim

lemma dec_inj (hc : C.ck = true) {r b k j r' b' k' j' : ℕ} (η : C.OK r b k j)
    (η' : C.OK r' b' k' j') (h : C.dec r b k j = C.dec r' b' k' j') :
    r = r' ∧ b = b' ∧ k = k' ∧ j = j' := by
  have F := facts C hc
  by_cases ι : r = r'
  · subst ι
    refine ⟨rfl, ?_⟩
    obtain ⟨ι, θ, κ, μ⟩ := η
    obtain ⟨-, θ', κ', μ'⟩ := η'
    obtain ⟨-, hco, hK, -, -, -, -⟩ := okBase_parts (F.base r ι b θ)
    obtain ⟨-, hco', -, -, -, -, -⟩ := okBase_parts (F.base r ι b' θ')
    have hrc := F.rg r ι
    unfold okRegCoord at hrc
    unfold okCoord at hco hco'
    simp only [bAnd, bOr, decT] at hrc hco hco'
    unfold dec at h
    simp only [pairEq] at h
    obtain ⟨hx, hy, hi⟩ := h
    have hkk : k = k' := by
      rcases hrc.1 with h0 | ⟨hM, hT⟩
      · omega
      · rcases hco.1 with h0 | ⟨p1, p2⟩
        · omega
        rcases hco'.1 with h0 | ⟨q1, q2⟩
        · omega
        have hU : (j : ℤ) * ((C.rg r).px * (C.rg r).Ux + (C.rg r).py * (C.rg r).Uy) =
            (j' : ℤ) * ((C.rg r).px * (C.rg r).Ux + (C.rg r).py * (C.rg r).Uy) := by
          rcases hrc.2 with δ | ⟨⟨⟨hU0, -⟩, -⟩, -⟩
          · rw [show j = j' by omega]
          · rw [hU0]; simp
        refine coord_unique hM p1 p2 q1 q2 ?_
        rw [← hT]
        linear_combination (C.rg r).px * hx + (C.rg r).py * hy - hU
    subst hkk
    have hjj : j = j' := by
      rcases hrc.2 with h0 | ⟨⟨⟨hU0, hM⟩, hQ⟩, hT0⟩
      · omega
      · rcases hco.2 with h0 | ⟨p1, p2⟩
        · omega
        rcases hco'.2 with h0 | ⟨q1, q2⟩
        · omega
        refine coord_unique hM p1 p2 q1 q2 ?_
        rw [← hQ]
        linear_combination (C.rg r).qx * hx + (C.rg r).qy * hy
    subst hjj
    refine ⟨?_, rfl, rfl⟩
    exact (distinct_idx hc ι θ θ' (by linarith) (by linarith) hi.symm).symm
  · exfalso
    have z1 := zone_sound hc η
    have z2 := zone_sound hc η'
    rw [← h] at z2
    exact no_two_zones hc η.1 η'.1 ι _ _ z1 z2

lemma cost_parts {L : ℕ} {R : Region m} (h : okCost L R = true) :
    (R.kd = 0 ∨ (0 < R.lT ∧ L % R.lT = 0)) ∧
    (R.kd ≤ 1 ∨ (0 < R.lU ∧ 0 < R.al ∧ 0 < R.be ∧ R.al * R.lT = R.be * R.lU ∧
      L % (R.al * R.lT) = 0)) := by
  unfold okCost at h
  simp only [bAnd, bOr, decT] at h
  tauto

lemma cost_of (hc : C.ck = true) (r : ℕ) : okCost C.L (C.rg r) = true := by
  rcases ltGe r C.rs.length with h | h
  · exact (facts C hc).cost r h
  · have e : C.rg r = Region.dflt := by unfold rg; exact getD0 _ _ h
    rw [e]
    simp [okCost, Region.dflt]

lemma val_zero (hc : C.ck = true) {r b k j : ℕ} (η : C.OK r b k j)
    (h0 : C.val r b k j = 0) : C.dec r b k j = C.x0 := by
  have F := facts C hc
  obtain ⟨ι, θ, κ, μ⟩ := η
  obtain ⟨-, -, -, hz, -, -, -⟩ := okBase_parts (F.base r ι b θ)
  obtain ⟨c1, c2⟩ := cost_parts (cost_of hc r)
  unfold val at h0
  have hv0 : (C.bs r b).v = 0 := by omega
  have hk : k = 0 := by
    rcases κ with h | h
    · rcases c1 with h' | ⟨h', -⟩
      · omega
      · have e : (C.rg r).lT * k = 0 := by omega
        rcases Nat.mul_eq_zero.mp e with h'' | h''
        · omega
        · exact h''
    · exact h
  have hj : j = 0 := by
    rcases μ with h | h
    · rcases c2 with h' | ⟨h', -⟩
      · omega
      · have e : (C.rg r).lU * j = 0 := by omega
        rcases Nat.mul_eq_zero.mp e with h'' | h''
        · omega
        · exact h''
    · exact h
  subst hk hj
  exact hz hv0

lemma mem_nbrs {adj : Fin m → List (ℤ × ℤ × Fin m)} {x y : ℤ × ℤ × Fin m} :
    y ∈ nbrs adj x ↔ ∃ e < (adj x.2.2).length, y = sh x ((adj x.2.2).getD e edflt) := by
  unfold nbrs sh
  rw [inFS, inMap]
  constructor
  · rintro ⟨d, hd, rfl⟩
    obtain ⟨e, he, rfl⟩ := List.getElem_of_mem hd
    exact ⟨e, he, by rw [getE _ _ he]⟩
  · rintro ⟨e, he, rfl⟩
    exact ⟨_, by rw [getE _ _ he]; exact elemIn he, rfl⟩

lemma ball_iff (hc : C.ck = true) (n : ℕ) (x : ℤ × ℤ × Fin m) :
    x ∈ ball C.adj C.x0 n ↔ ∃ r b k j, C.OK r b k j ∧ C.val r b k j ≤ n ∧ C.dec r b k j = x := by
  have F := facts C hc
  induction n generalizing x with
  | zero =>
    simp only [ball, Finset.mem_singleton, leZ]
    constructor
    · rintro rfl
      refine ⟨C.r0, C.b0, 0, 0, ⟨F.r0, F.b0, Or.inr rfl, Or.inr rfl⟩, ?_, F.d0⟩
      unfold val; rw [F.v0]; simp
    · rintro ⟨r, b, k, j, η, h0, rfl⟩
      exact val_zero hc η h0
  | succ n ih =>
    simp only [ball, inU, inBU]
    constructor
    · rintro (h | ⟨z, hz, hxz⟩)
      · obtain ⟨r, b, k, j, η, hle, hd⟩ := (ih x).mp h
        exact ⟨r, b, k, j, η, by omega, hd⟩
      · obtain ⟨r, b, k, j, η, hle, rfl⟩ := (ih z).mp hz
        obtain ⟨e, he, rfl⟩ := mem_nbrs.mp hxz
        have he' : e < (C.adj (C.bs r b).i).length := he
        obtain ⟨r', b', k', j', η', hd', hval⟩ := out_sound hc η he'
        exact ⟨r', b', k', j', η', by omega, hd'⟩
    · rintro ⟨r, b, k, j, η, hle, rfl⟩
      rcases ltGe n (C.val r b k j) with hlt | hge
      · right
        obtain ⟨r', b', k', j', η', hval, hmem⟩ := pred_sound hc η (by omega)
        exact ⟨C.dec r' b' k' j', (ih _).mpr ⟨r', b', k', j', η', by omega, rfl⟩, hmem⟩
      · left
        exact (ih _).mpr ⟨r, b, k, j, η, hge, rfl⟩

end Cfg
end GalCert
namespace GalCert
namespace Cfg
variable {m : ℕ} [NeZero m]

/-- The number of `(k, j)` with `w + M * (k + j) = n`. -/
def gcnt (M w n : ℕ) : ℕ := if w ≤ n ∧ M ∣ (n - w) then (n - w) / M + 1 else 0

/-- The number of codes of value `n` with base `B` in region `R`. -/
def pcB (R : Region m) (B : Base m) (n : ℕ) : ℕ :=
  if R.kd = 0 then (if B.v = n then 1 else 0)
  else if R.kd = 1 then
    (if B.v ≤ n ∧ R.lT ∣ (n - B.v) then 1 else 0)
  else ((lr R.al).map (λ ρ ↦ ((lr R.be).map (λ σ ↦
    gcnt (R.al * R.lT) (B.v + R.lT * ρ + R.lU * σ) n)).sum)).sum

def pCd (C : Cfg m) (r b n : ℕ) : ℕ := pcB (C.rg r) (C.bs r b) n

def A (C : Cfg m) (n : ℕ) : ℕ :=
  ((lr C.rs.length).map (λ r ↦
    ((lr (C.rg r).bv.length).map (λ b ↦ C.pCd r b n)).sum)).sum

/-- The same count, by a single pass over the data. -/
def Af (C : Cfg m) (n : ℕ) : ℕ :=
  (C.rs.map (λ R ↦ (R.bv.map (λ B ↦ pcB R B n)).sum)).sum

lemma map_range_getD {α β : Type} (l : List α) (d : α) (f : α → β) :
    (lr l.length).map (λ i ↦ f (l.getD i d)) = l.map f := by
  apply List.ext_getElem
  · simp
  · intro i γ δ
    have h3 : i < l.length := by simpa using δ
    simp only [List.getElem_map, List.getElem_range]
    rw [getE _ _ h3]

lemma Af_eq (C : Cfg m) (n : ℕ) : C.Af n = C.A n := by
  unfold Af A pCd bs rg
  rw [← map_range_getD C.rs Region.dflt]
  congr 1
  apply lMap
  intro r _
  try dsimp only
  rw [← map_range_getD (C.rs.getD r Region.dflt).bv Base.dflt]

/-- Codes `(r, b, al * p + ρ, be * q + σ)` of value `n`, for one residue pair `(ρ, σ)`. -/
def sub (C : Cfg m) (r b n ρ σ : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  if (C.bs r b).v + (C.rg r).lT * ρ + (C.rg r).lU * σ ≤ n ∧
      (C.rg r).al * (C.rg r).lT ∣ (n - ((C.bs r b).v + (C.rg r).lT * ρ + (C.rg r).lU * σ)) then
    (Finset.HasAntidiagonal.antidiagonal ((n - ((C.bs r b).v + (C.rg r).lT * ρ + (C.rg r).lU * σ)) /
      ((C.rg r).al * (C.rg r).lT)) : Finset (ℕ × ℕ)).image
      (λ p ↦ (r, b, (C.rg r).al * p.1 + ρ, (C.rg r).be * p.2 + σ))
  else ∅

def piece (C : Cfg m) (r b n : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  if (C.rg r).kd = 0 then (if (C.bs r b).v = n then {(r, b, 0, 0)} else ∅)
  else if (C.rg r).kd = 1 then
    (if (C.bs r b).v ≤ n ∧ (C.rg r).lT ∣ (n - (C.bs r b).v) then
      {(r, b, (n - (C.bs r b).v) / (C.rg r).lT, 0)} else ∅)
  else (fr (C.rg r).al).biUnion λ ρ ↦ (fr (C.rg r).be).biUnion λ σ ↦
    C.sub r b n ρ σ

def Sph (C : Cfg m) (n : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  (fr C.rs.length).biUnion λ r ↦
    (fr (C.rg r).bv.length).biUnion λ b ↦ C.piece r b n

/-- The largest value `v + lT ρ + lU σ` of a residue class start. -/
def vtop (C : Cfg m) (r b : ℕ) : ℕ :=
  if (C.rg r).kd ≤ 1 then (C.bs r b).v
  else (C.bs r b).v + (C.rg r).lT * ((C.rg r).al - 1) + (C.rg r).lU * ((C.rg r).be - 1)

variable {C : Cfg m}

lemma val_iff {v L s n : ℕ} (hL : 0 < L) :
    v + L * s = n ↔ v ≤ n ∧ L ∣ (n - v) ∧ s = (n - v) / L := by
  constructor
  · rintro rfl
    refine ⟨by omega, ⟨s, by omega⟩, ?_⟩
    rw [show v + L * s - v = L * s by omega, Nat.mul_div_cancel_left _ hL]
  · rintro ⟨γ, δ, rfl⟩
    rw [Nat.mul_div_cancel' δ]; omega

lemma split_val {lT lU al be v k j : ℕ} (hM : al * lT = be * lU) :
    v + lT * k + lU * j = (v + lT * (k % al) + lU * (j % be)) + al * lT * (k / al + j / be) := by
  have e1 : lT * k = lT * (k % al) + al * lT * (k / al) := by
    conv_lhs => rw [← Nat.mod_add_div k al]
    ring
  have e2 : lU * j = lU * (j % be) + al * lT * (j / be) := by
    conv_lhs => rw [← Nat.mod_add_div j be]
    rw [hM]; ring
  rw [e1, e2]; ring

lemma arith_fwd {v lT lU al be ρ σ p1 p2 n : ℕ} (hM : al * lT = be * lU) (hMp : 0 < al * lT)
    (hw : v + lT * ρ + lU * σ ≤ n ∧ al * lT ∣ n - (v + lT * ρ + lU * σ))
    (hp : p1 + p2 = (n - (v + lT * ρ + lU * σ)) / (al * lT)) :
    v + lT * (al * p1 + ρ) + lU * (be * p2 + σ) = n := by
  have δ : lU * (be * p2) = al * lT * p2 := by rw [hM]; ring
  have e : v + lT * (al * p1 + ρ) + lU * (be * p2 + σ) =
      (v + lT * ρ + lU * σ) + al * lT * (p1 + p2) := by
    calc v + lT * (al * p1 + ρ) + lU * (be * p2 + σ)
        = (v + lT * ρ + lU * σ) + al * lT * p1 + lU * (be * p2) := by ring
      _ = (v + lT * ρ + lU * σ) + al * lT * (p1 + p2) := by rw [δ]; ring
  rw [e]
  exact (val_iff hMp).mpr ⟨hw.1, hw.2, hp⟩

lemma kind2_facts (hc : C.ck = true) {r : ℕ} (h0 : ¬ (C.rg r).kd = 0) (γ : ¬ (C.rg r).kd = 1) :
    0 < (C.rg r).lT ∧ 0 < (C.rg r).al ∧ 0 < (C.rg r).be ∧
      (C.rg r).al * (C.rg r).lT = (C.rg r).be * (C.rg r).lU ∧ C.L % ((C.rg r).al * (C.rg r).lT) = 0 := by
  obtain ⟨c1, c2⟩ := cost_parts (cost_of hc r)
  rcases c1 with h | ⟨hT, -⟩
  · exact absurd h h0
  rcases c2 with h | ⟨-, ha, θ, hM, hL⟩
  · omega
  exact ⟨hT, ha, θ, hM, hL⟩

lemma kind1_facts (hc : C.ck = true) {r : ℕ} (h0 : ¬ (C.rg r).kd = 0) :
    0 < (C.rg r).lT ∧ C.L % (C.rg r).lT = 0 := by
  obtain ⟨c1, -⟩ := cost_parts (cost_of hc r)
  rcases c1 with h | h
  · exact absurd h h0
  · exact h

lemma mem_piece (hc : C.ck = true) {r b n r' b' k j : ℕ} :
    (r', b', k, j) ∈ C.piece r b n ↔ r' = r ∧ b' = b ∧ (1 ≤ (C.rg r).kd ∨ k = 0) ∧
      (2 ≤ (C.rg r).kd ∨ j = 0) ∧ C.val r b k j = n := by
  unfold piece val
  by_cases h0 : (C.rg r).kd = 0
  · rw [if_pos h0]
    split <;> simp [h0] <;> grind
  rw [if_neg h0]
  by_cases δ : (C.rg r).kd = 1
  · obtain ⟨hT, -⟩ := kind1_facts hc h0
    rw [if_pos δ]
    have e := @val_iff (C.bs r b).v (C.rg r).lT k n hT
    split <;> simp [δ] <;> grind
  rw [if_neg δ]
  obtain ⟨hT, hal, hbe, hM, -⟩ := kind2_facts hc h0 δ
  have hMp : 0 < (C.rg r).al * (C.rg r).lT := Nat.mul_pos hal hT
  simp only [inBU, inFR]
  constructor
  · rintro ⟨ρ, hρ, σ, hσ, hmem⟩
    unfold sub at hmem
    split_ifs at hmem with hw
    · rw [inIm] at hmem
      obtain ⟨⟨p1, p2⟩, hp, he⟩ := hmem
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      simp only [pairEq] at he
      obtain ⟨rfl, rfl, rfl, rfl⟩ := he
      exact ⟨rfl, rfl, Or.inl (by omega), Or.inl (by omega), arith_fwd hM hMp hw hp⟩
    · simp at hmem
  · rintro ⟨γ, δ, -, -, η⟩
    rw [γ, δ]
    refine ⟨k % (C.rg r).al, Nat.mod_lt _ hal, j % (C.rg r).be, Nat.mod_lt _ hbe, ?_⟩
    rw [split_val hM] at η
    have θ := (val_iff hMp).mp η
    unfold sub
    rw [if_pos (And.intro θ.1 θ.2.1), inIm]
    refine ⟨(k / (C.rg r).al, j / (C.rg r).be), Finset.HasAntidiagonal.mem_antidiagonal.mpr θ.2.2, ?_⟩
    simp only [Nat.div_add_mod]

lemma mem_Sph (hc : C.ck = true) {n r b k j : ℕ} :
    (r, b, k, j) ∈ C.Sph n ↔ C.OK r b k j ∧ C.val r b k j = n := by
  unfold Sph OK
  simp only [inBU, inFR]
  constructor
  · rintro ⟨r', ι', b', θ', h⟩
    obtain ⟨rfl, rfl, hk, hj, η⟩ := (mem_piece hc).mp h
    exact ⟨⟨ι', θ', hk, hj⟩, η⟩
  · rintro ⟨⟨ι, θ, hk, hj⟩, η⟩
    exact ⟨r, ι, b, θ, (mem_piece hc).mpr ⟨rfl, rfl, hk, hj, η⟩⟩

lemma piece_fst (hc : C.ck = true) {r b n : ℕ} {c : ℕ × ℕ × ℕ × ℕ} (h : c ∈ C.piece r b n) :
    c.1 = r ∧ c.2.1 = b := by
  obtain ⟨r', b', k, j⟩ := c
  have := (mem_piece hc).mp h
  exact ⟨this.1, this.2.1⟩

lemma mem_sub {r b n ρ σ : ℕ} {c : ℕ × ℕ × ℕ × ℕ} (hρ : ρ < (C.rg r).al) (hσ : σ < (C.rg r).be)
    (h : c ∈ C.sub r b n ρ σ) : c.2.2.1 % (C.rg r).al = ρ ∧ c.2.2.2 % (C.rg r).be = σ := by
  unfold sub at h
  split_ifs at h
  · rw [inIm] at h
    obtain ⟨p, -, rfl⟩ := h
    simp only
    constructor
    · rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hρ]
    · rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hσ]
  · simp at h

lemma card_sub {r b n ρ σ : ℕ} (hal : 0 < (C.rg r).al) (hbe : 0 < (C.rg r).be) :
    (C.sub r b n ρ σ).card = gcnt ((C.rg r).al * (C.rg r).lT)
      ((C.bs r b).v + (C.rg r).lT * ρ + (C.rg r).lU * σ) n := by
  unfold sub gcnt
  split_ifs with hw
  · rw [Finset.card_image_of_injective]
    · simp
    · intro p q h
      have γ := congrArg (λ x : ℕ × ℕ × ℕ × ℕ => x.2.2.1) h
      have δ := congrArg (λ x : ℕ × ℕ × ℕ × ℕ => x.2.2.2) h
      simp only at γ δ
      exact pExt (Nat.eq_of_mul_eq_mul_left hal (Nat.add_right_cancel γ))
        (Nat.eq_of_mul_eq_mul_left hbe (Nat.add_right_cancel δ))
  · rfl

lemma lsum_range (f : ℕ → ℕ) (n : ℕ) :
    ((lr n).map f).sum = ∑ i ∈ fr n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, ih]; simp

lemma card_piece (hc : C.ck = true) (r b n : ℕ) : (C.piece r b n).card = C.pCd r b n := by
  unfold piece pCd pcB
  by_cases h0 : (C.rg r).kd = 0
  · rw [if_pos h0, if_pos h0]
    split_ifs <;> simp
  rw [if_neg h0, if_neg h0]
  by_cases δ : (C.rg r).kd = 1
  · rw [if_pos δ, if_pos δ]
    split_ifs <;> simp
  rw [if_neg δ, if_neg δ]
  obtain ⟨-, hal, hbe, -, -⟩ := kind2_facts hc h0 δ
  rw [cardBU, lsum_range]
  · apply fsC rfl
    intro ρ hρ
    rw [inFR] at hρ
    rw [cardBU, lsum_range]
    · apply fsC rfl
      intro σ _
      exact card_sub hal hbe
    · intro s1 hs1 s2 hs2 hne
      rw [onF, disjL]
      intro c γ δ
      have hs1' : s1 < (C.rg r).be := by simpa using hs1
      have hs2' : s2 < (C.rg r).be := by simpa using hs2
      exact hne ((mem_sub hρ hs1' γ).2.symm.trans (mem_sub hρ hs2' δ).2)
  · intro ε hr1 ζ hr2 hne
    rw [onF, disjL]
    intro c γ δ
    have hr1' : ε < (C.rg r).al := by simpa using hr1
    have hr2' : ζ < (C.rg r).al := by simpa using hr2
    simp only [inBU, inFR] at γ δ
    obtain ⟨s1, hs1, γ⟩ := γ
    obtain ⟨s2, hs2, δ⟩ := δ
    exact hne ((mem_sub hr1' hs1 γ).1.symm.trans (mem_sub hr2' hs2 δ).1)

lemma card_Sph (hc : C.ck = true) (n : ℕ) : (C.Sph n).card = C.A n := by
  unfold Sph A
  rw [cardBU, lsum_range]
  · apply fsC rfl
    intro r _
    rw [cardBU, lsum_range]
    · apply fsC rfl
      intro b _
      exact card_piece hc r b n
    · intro b1 _ b2 _ hne
      rw [onF, disjL]
      intro c γ δ
      exact hne ((piece_fst hc γ).2.symm.trans (piece_fst hc δ).2)
  · intro ε _ ζ _ hne
    rw [onF, disjL]
    intro c γ δ
    simp only [inBU] at γ δ
    obtain ⟨b1, -, γ⟩ := γ
    obtain ⟨b2, -, δ⟩ := δ
    exact hne ((piece_fst hc γ).1.symm.trans (piece_fst hc δ).1)

lemma ball_mono (n : ℕ) : ball C.adj C.x0 n ⊆ ball C.adj C.x0 (n + 1) := by
  intro x hx
  simp only [ball, inU]
  exact Or.inl hx

lemma sphere_eq (hc : C.ck = true) (n : ℕ) :
    ball C.adj C.x0 (n + 1) \ ball C.adj C.x0 n =
      (C.Sph (n + 1)).image (λ c ↦ C.dec c.1 c.2.1 c.2.2.1 c.2.2.2) := by
  ext x
  rw [Finset.mem_sdiff, inIm, ball_iff hc, ball_iff hc]
  constructor
  · rintro ⟨⟨r, b, k, j, η, hle, rfl⟩, hn⟩
    refine ⟨(r, b, k, j), (mem_Sph hc).mpr ⟨η, ?_⟩, rfl⟩
    by_contra hne
    exact hn ⟨r, b, k, j, η, by omega, rfl⟩
  · rintro ⟨⟨r, b, k, j⟩, hc', rfl⟩
    obtain ⟨η, hval⟩ := (mem_Sph hc).mp hc'
    refine ⟨⟨r, b, k, j, η, hval.le, rfl⟩, ?_⟩
    rintro ⟨r', b', k', j', η', hle, hd⟩
    obtain ⟨rfl, rfl, rfl, rfl⟩ := dec_inj hc η' η hd
    omega

lemma card_step (hc : C.ck = true) (n : ℕ) :
    ((ball C.adj C.x0 (n + 1)).card : ℤ) - (ball C.adj C.x0 n).card = C.A (n + 1) := by
  have γ := Finset.card_sdiff_add_card_eq_card (ball_mono (C := C) n)
  have δ : (ball C.adj C.x0 (n + 1) \ ball C.adj C.x0 n).card = C.A (n + 1) := by
    rw [sphere_eq hc, Finset.card_image_of_injOn, card_Sph hc]
    rintro ⟨r, b, k, j⟩ γ ⟨r', b', k', j'⟩ δ hd
    obtain ⟨η, -⟩ := (mem_Sph hc).mp γ
    obtain ⟨η', -⟩ := (mem_Sph hc).mp δ
    obtain ⟨rfl, rfl, rfl, rfl⟩ := dec_inj hc η η' hd
    rfl
  omega

lemma gcnt_rec {M w L n : ℕ} (hM : 0 < M) (hML : M ∣ L) (hw : w ≤ n) :
    gcnt M w (n + 2 * L) + gcnt M w n = 2 * gcnt M w (n + L) := by
  obtain ⟨c, rfl⟩ := hML
  unfold gcnt
  have e2 : n + 2 * (M * c) - w = (n - w) + M * (2 * c) := by
    rw [show M * (2 * c) = 2 * (M * c) by ring]; omega
  have e1 : n + M * c - w = (n - w) + M * c := by omega
  rw [e2, e1]
  have d2 : M ∣ (n - w) + M * (2 * c) ↔ M ∣ (n - w) := dvdL (Dvd.intro _ rfl)
  have d1 : M ∣ (n - w) + M * c ↔ M ∣ (n - w) := dvdL (Dvd.intro _ rfl)
  have q2 : ((n - w) + M * (2 * c)) / M = (n - w) / M + 2 * c := Nat.add_mul_div_left _ _ hM
  have q1 : ((n - w) + M * c) / M = (n - w) / M + c := Nat.add_mul_div_left _ _ hM
  have t2 : w ≤ n + 2 * (M * c) := by omega
  have t1 : w ≤ n + M * c := by omega
  simp only [d2, d1, q2, q1, t2, t1, hw, tAnd]
  split_ifs <;> omega

lemma v_le_vtop (r b : ℕ) : (C.bs r b).v ≤ C.vtop r b := by
  unfold vtop; split_ifs <;> omega

lemma pcard_rec (hc : C.ck = true) {r b n : ℕ} (η : C.vtop r b < n) :
    C.pCd r b (n + 2 * C.L) + C.pCd r b n = 2 * C.pCd r b (n + C.L) := by
  have hvn : (C.bs r b).v < n := lt_of_le_of_lt (v_le_vtop r b) η
  unfold pCd pcB
  by_cases h0 : (C.rg r).kd = 0
  · rw [if_pos h0, if_pos h0, if_pos h0]
    split_ifs <;> omega
  rw [if_neg h0, if_neg h0, if_neg h0]
  by_cases δ : (C.rg r).kd = 1
  · rw [if_pos δ, if_pos δ, if_pos δ]
    obtain ⟨hT, hL⟩ := kind1_facts hc h0
    have hd : (C.rg r).lT ∣ C.L := Nat.dvd_of_mod_eq_zero hL
    have e2 : n + 2 * C.L - (C.bs r b).v = (n - (C.bs r b).v) + 2 * C.L := by omega
    have e1 : n + C.L - (C.bs r b).v = (n - (C.bs r b).v) + C.L := by omega
    rw [e2, e1]
    have d2 : (C.rg r).lT ∣ (n - (C.bs r b).v) + 2 * C.L ↔ (C.rg r).lT ∣ (n - (C.bs r b).v) :=
      dvdL (Dvd.dvd.mul_left hd 2)
    have d1 : (C.rg r).lT ∣ (n - (C.bs r b).v) + C.L ↔ (C.rg r).lT ∣ (n - (C.bs r b).v) :=
      dvdL hd
    have t2 : (C.bs r b).v ≤ n + 2 * C.L := by omega
    have t1 : (C.bs r b).v ≤ n + C.L := by omega
    have t0 : (C.bs r b).v ≤ n := by omega
    simp only [d2, d1, t2, t1, t0, tAnd]
    split_ifs <;> omega
  rw [if_neg δ, if_neg δ, if_neg δ]
  obtain ⟨hT, hal, hbe, -, hL⟩ := kind2_facts hc h0 δ
  have hd : (C.rg r).al * (C.rg r).lT ∣ C.L := Nat.dvd_of_mod_eq_zero hL
  have hMp : 0 < (C.rg r).al * (C.rg r).lT := Nat.mul_pos hal hT
  have κ : ¬ (C.rg r).kd ≤ 1 := by omega
  unfold vtop at η
  rw [if_neg κ] at η
  rw [← lAdd, ← sumML]
  congr 1
  apply lMap
  intro ρ hρ
  rw [inR] at hρ
  rw [← lAdd, ← sumML]
  congr 1
  apply lMap
  intro σ hσ
  rw [inR] at hσ
  apply gcnt_rec hMp hd
  have a1 : (C.rg r).lT * ρ ≤ (C.rg r).lT * ((C.rg r).al - 1) := mulL _ (by omega)
  have a2 : (C.rg r).lU * σ ≤ (C.rg r).lU * ((C.rg r).be - 1) := mulL _ (by omega)
  omega

lemma A_rec (hc : C.ck = true) {V : ℕ}
    (hV : ∀ r < C.rs.length, ∀ b < (C.rg r).bv.length, C.vtop r b ≤ V) {n : ℕ}
    (hn : V < n) : C.A (n + 2 * C.L) + C.A n = 2 * C.A (n + C.L) := by
  unfold A
  rw [← lAdd, ← sumML]
  congr 1
  apply lMap
  intro r ι
  rw [inR] at ι
  rw [← lAdd, ← sumML]
  congr 1
  apply lMap
  intro b θ
  rw [inR] at θ
  exact pcard_rec hc (lt_of_le_of_lt (hV r ι b θ) hn)

end Cfg

lemma zero_of_window {g : ℕ → ℤ} {L N : ℕ} (hL0 : 0 < L) (hrec : ∀ n, N ≤ n → g (n + 2 * L) + g n = 2 * g (n + L))
    (hw : ∀ n, N ≤ n → n < N + 2 * L → g n = 0) : ∀ n, N ≤ n → g n = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases ltGe n (N + 2 * L) with h | h
    · exact hw n hn h
    · obtain ⟨n', rfl⟩ : ∃ n', n = n' + 2 * L := ⟨n - 2 * L, by omega⟩
      have γ := hrec n' (by omega)
      rw [ih n' (by omega) (by omega), ih (n' + L) (by omega) (by omega)] at γ
      linarith

open PowerSeries in
noncomputable def polyOf : List ℤ → PowerSeries ℤ
  | [] => 0
  | c :: l => PowerSeries.C c + PowerSeries.X * polyOf l

def conv (a : ℕ → ℤ) : List ℤ → ℕ → ℤ
  | [], _ => 0
  | c :: l, 0 => c * a 0
  | c :: l, n + 1 => c * a (n + 1) + conv a l n

open PowerSeries in
lemma coeff_mul_polyOf (a : ℕ → ℤ) (l : List ℤ) (n : ℕ) :
    coeff n (mk a * polyOf l) = conv a l n := by
  induction l generalizing n with
  | nil => simp [polyOf, conv]
  | cons c l ih =>
    rw [polyOf, mul_add, mul_comm (mk a) (C c), mul_left_comm, map_add, coeff_C_mul, coeff_mk]
    cases n with
    | zero => simp [conv]
    | succ n => rw [coeff_succ_X_mul, ih]; simp [conv]

open PowerSeries in
lemma coeff_polyOf (l : List ℤ) (n : ℕ) : coeff n (polyOf l) = l.getD n 0 := by
  induction l generalizing n with
  | nil => simp [polyOf]
  | cons c l ih =>
    cases n with
    | zero => simp [polyOf]
    | succ n => rw [polyOf, map_add, coeff_C, coeff_succ_X_mul, ih]; simp

open PowerSeries in
lemma gf_of_conv (a : ℕ → ℤ) (dl pl : List ℤ) (h : ∀ n, conv a dl n = pl.getD n 0) :
    mk a * polyOf dl = polyOf pl := by
  ext n
  rw [coeff_mul_polyOf, coeff_polyOf, h]

end GalCert

namespace GalCert
namespace Cfg
variable {m : ℕ} [NeZero m] {C : Cfg m}

def vbound (C : Cfg m) (V : ℕ) : Bool :=
  (lr C.rs.length).all (λ r ↦
    (lr (C.rg r).bv.length).all (λ b ↦ decide (C.vtop r b ≤ V)))

lemma vbound_spec {V : ℕ} (h : C.vbound V = true) :
    ∀ r < C.rs.length, ∀ b < (C.rg r).bv.length, C.vtop r b ≤ V := by
  intro r ι b θ
  have := all_range (all_range h ι) θ
  simpa using this

lemma lin_rec (hc : C.ck = true) {V : ℕ} (hV : C.vbound V = true) (cs : List (ℤ × ℕ))
    (hs : ∀ p ∈ cs, 1 ≤ p.2) (n : ℕ) (hn : V ≤ n) :
    (cs.map λ p ↦ p.1 * (C.A (n + 2 * C.L + p.2) : ℤ)).sum +
      (cs.map λ p ↦ p.1 * (C.A (n + p.2) : ℤ)).sum =
      2 * (cs.map λ p ↦ p.1 * (C.A (n + C.L + p.2) : ℤ)).sum := by
  induction cs with
  | nil => simp
  | cons p cs ih =>
    simp only [lCons, sumC]
    have γ := ih (λ q hq ↦ hs q (List.mem_cons_of_mem _ hq))
    have hp := hs p (List.mem_cons_self ..)
    have δ := A_rec hc (vbound_spec hV) (n := n + p.2) (by omega)
    rw [show n + p.2 + 2 * C.L = n + 2 * C.L + p.2 by omega,
      show n + p.2 + C.L = n + C.L + p.2 by omega] at δ
    have h3 : (C.A (n + 2 * C.L + p.2) : ℤ) + C.A (n + p.2) = 2 * C.A (n + C.L + p.2) := by
      exact_mod_cast δ
    linear_combination γ + p.1 * h3

lemma lin_zero (hc : C.ck = true) {V : ℕ} (hV : C.vbound V = true) (cs : List (ℤ × ℕ))
    (hs : ∀ p ∈ cs, 1 ≤ p.2)
    (hw : ∀ n < V + 2 * C.L, (cs.map λ p ↦ p.1 * (C.A (n + p.2) : ℤ)).sum = 0) :
    ∀ n, (cs.map λ p ↦ p.1 * (C.A (n + p.2) : ℤ)).sum = 0 := by
  have F := facts C hc
  intro n
  rcases ltGe n (V + 2 * C.L) with h | h
  · exact hw n h
  · refine zero_of_window (g := λ n ↦ (cs.map λ p ↦ p.1 * (C.A (n + p.2) : ℤ)).sum)
      (L := C.L) (N := V) F.Lpos (λ n hn ↦ lin_rec hc hV cs hs n hn) (λ n _ δ ↦ hw n δ) n
      (by omega)

end Cfg
end GalCert

namespace GalCert

lemma conv_cs (a : ℕ → ℤ) (l : List ℤ) (k : ℕ) :
    conv a l (k + l.length) = ((lr l.length).map λ i ↦ l.getD i 0 * a (k + l.length - i)).sum := by
  induction l generalizing k with
  | nil => simp [conv]
  | cons c l ih =>
    rw [List.length_cons, show k + (l.length + 1) = (k + l.length) + 1 by omega, conv, ih,
      List.range_succ_eq_map, lCons, sumC, List.map_map]
    simp only [List.getD_cons_zero, Nat.sub_zero, Function.comp_def, List.getD_cons_succ]
    congr 2
    apply lMap
    intro i hi
    rw [inR] at hi
    congr 2
    omega

def csOf (l : List ℤ) (M : ℕ) : List (ℤ × ℕ) := (lr l.length).map λ i ↦ (l.getD i 0, M - i)

lemma csOf_pos (l : List ℤ) (M : ℕ) (hM : l.length ≤ M) : ∀ p ∈ csOf l M, 1 ≤ p.2 := by
  intro p hp
  unfold csOf at hp
  rw [inMap] at hp
  obtain ⟨i, hi, rfl⟩ := hp
  rw [inR] at hi
  simp only
  omega

namespace Cfg
variable {m : ℕ} [NeZero m] {C : Cfg m}

lemma gf_from (hc : C.ck = true) {V : ℕ} (hV : C.vbound V = true) (a : ℕ → ℤ)
    (ha : ∀ n, 1 ≤ n → a n = C.A n) (dl pl : List ℤ) (M : ℕ) (hM : dl.length ≤ M)
    (hP : pl.length ≤ M)
    (hw : ∀ n < V + 2 * C.L, ((csOf dl M).map λ p ↦ p.1 * (C.A (n + p.2) : ℤ)).sum = 0)
    (hsmall : ∀ n < M, conv a dl n = pl.getD n 0) :
    PowerSeries.mk a * polyOf dl = polyOf pl := by
  apply gf_of_conv
  intro n
  rcases ltGe n M with h | h
  · exact hsmall n h
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + M := ⟨n - M, by omega⟩
    rw [getD0 _ _ (by omega),
      show k + M = (k + (M - dl.length)) + dl.length by omega, conv_cs]
    have hz := lin_zero hc hV (csOf dl M) (csOf_pos dl M hM) hw k
    unfold csOf at hz
    rw [List.map_map] at hz
    refine Eq.trans ?_ hz
    congr 1
    apply lMap
    intro i hi
    rw [inR] at hi
    simp only [Function.comp_apply]
    rw [ha _ (by omega), show k + (M - dl.length) + dl.length - i = k + (M - i) by omega]

end Cfg
end GalCert

namespace GalCert
namespace Cfg
variable {m : ℕ} [NeZero m] {C : Cfg m}

lemma A_of_list {N : ℕ} {Av : List ℕ} (hAv : (lr N).map C.Af = Av) {n : ℕ} (hn : n < N) :
    C.A n = Av.getD n 0 := by
  have h3 : n < ((lr N).map C.Af).length := by simpa using hn
  rw [← hAv, ← Af_eq, getE _ _ h3]
  simp

lemma window_of_list {N : ℕ} {Av : List ℕ} (hAv : (lr N).map C.Af = Av) (cs : List (ℤ × ℕ))
    (W : ℕ) (hN : ∀ p ∈ cs, W + p.2 ≤ N)
    (hw : ∀ n < W, (cs.map λ p ↦ p.1 * (Av.getD (n + p.2) 0 : ℤ)).sum = 0) :
    ∀ n < W, (cs.map λ p ↦ p.1 * (C.A (n + p.2) : ℤ)).sum = 0 := by
  intro n hn
  refine Eq.trans ?_ (hw n hn)
  congr 1
  apply lMap
  intro p hp
  have hlt : n + p.2 < N := by have := hN p hp; omega
  rw [A_of_list hAv hlt]

end Cfg
end GalCert

namespace GalCert
namespace Cfg
variable {m : ℕ} [NeZero m] (C : Cfg m)

/-- The global part of `check`. -/
def head : Bool :=
  decide (0 < C.L) &&
  decide (C.r0 < C.rs.length) && decide (C.b0 < (C.rg C.r0).bv.length) &&
  decide ((C.bs C.r0 C.b0).v = 0) && decide (C.dec C.r0 C.b0 0 0 = C.x0)

/-- The part of `check` for one region. -/
def regOk (r : ℕ) : Bool :=
  okRegCoord (C.rg r) && okCost C.L (C.rg r) && sortedB (C.rg r).bv &&
    (lr (C.rg r).bv.length).all (λ b ↦ C.bOk r b)

/-- The zone certificates for one source region. -/
def certRow (ε : ℕ) : Bool :=
  (lr C.rs.length).all (λ ζ ↦ decide (ε ≤ ζ) || C.hasCert ε ζ)

lemma check_eq : C.ck =
    (C.head && (lr C.rs.length).all C.regOk && (lr C.rs.length).all C.certRow) := rfl

/-- `check` from its parts, so that the kernel can evaluate each part in its own declaration. -/
lemma check_of_parts (hh : C.head = true) (ι : ∀ r < C.rs.length, C.regOk r = true)
    (hc : ∀ r < C.rs.length, C.certRow r = true) : C.ck = true := by
  rw [check_eq]
  simp only [bAnd, lAll, inR]
  exact ⟨⟨hh, λ r h ↦ ι r h⟩, λ r h ↦ hc r h⟩

end Cfg
end GalCert


namespace SGBridge

variable {m : ℕ}

/-- The edge relation of a periodic graph given by one cell's directed edges. -/
def Rel (E : List (Fin m × Fin m × ℤ × ℤ)) (u v : ℤ × ℤ × Fin m) : Prop :=
  ∃ e ∈ E, u.2.2 = e.1 ∧ v.2.2 = e.2.1 ∧ v.1 = u.1 + e.2.2.1 ∧ v.2.1 = u.2.1 + e.2.2.2

/-- Both orientations of the edges leaving class `i`, as neighbour offsets. -/
def adjE (E : List (Fin m × Fin m × ℤ × ℤ)) (i : Fin m) : List (ℤ × ℤ × Fin m) :=
  (E.filter (λ e ↦ decide (e.1 = i))).map (λ e ↦ (e.2.2.1, e.2.2.2, e.2.1)) ++
    (E.filter (λ e ↦ decide (e.2.1 = i))).map (λ e ↦ (-e.2.2.1, -e.2.2.2, e.1))

/-- The literal table `adj` has the same entries as `adjE E`. -/
def adjOk (E : List (Fin m × Fin m × ℤ × ℤ)) (adj : Fin m → List (ℤ × ℤ × Fin m)) : Bool :=
  (List.finRange m).all λ i ↦
    (adj i).all (λ d ↦ decide (d ∈ adjE E i)) && (adjE E i).all (λ d ↦ decide (d ∈ adj i))

lemma mem_adj {E : List (Fin m × Fin m × ℤ × ℤ)} {adj : Fin m → List (ℤ × ℤ × Fin m)}
    (h : adjOk E adj = true) (i : Fin m) (d : ℤ × ℤ × Fin m) : d ∈ adj i ↔ d ∈ adjE E i := by
  simp only [adjOk, lAll, bAnd, decT] at h
  obtain ⟨γ, δ⟩ := h i (List.mem_finRange i)
  exact ⟨γ d, δ d⟩

lemma rel_iff (E : List (Fin m × Fin m × ℤ × ℤ)) (u v : ℤ × ℤ × Fin m) :
    (Rel E u v ∨ Rel E v u) ↔ ∃ d ∈ adjE E u.2.2, v = (u.1 + d.1, u.2.1 + d.2.1, d.2.2) := by
  obtain ⟨ux, uy, ui⟩ := u
  obtain ⟨vx, vy, vi⟩ := v
  simp only [Rel, adjE, List.mem_append, inMap, List.mem_filter, decT]
  constructor
  · rintro (⟨⟨a, b, dx, dy⟩, he, γ, δ, h3, h4⟩ | ⟨⟨a, b, dx, dy⟩, he, γ, δ, h3, h4⟩)
    · simp only at γ δ h3 h4
      subst γ δ h3 h4
      exact ⟨_, Or.inl ⟨_, ⟨he, rfl⟩, rfl⟩, rfl⟩
    · simp only at γ δ h3 h4
      subst γ δ
      refine ⟨_, Or.inr ⟨_, ⟨he, rfl⟩, rfl⟩, ?_⟩
      simp only [pairEq, aTrue]
      constructor <;> omega
  · rintro ⟨d, (⟨⟨a, b, dx, dy⟩, ⟨he, γ⟩, rfl⟩ | ⟨⟨a, b, dx, dy⟩, ⟨he, γ⟩, rfl⟩), η⟩
    · simp only at γ
      simp only [pairEq] at η
      obtain ⟨rfl, rfl, rfl⟩ := η
      exact Or.inl ⟨_, he, γ.symm, rfl, rfl, rfl⟩
    · simp only at γ
      simp only [pairEq] at η
      obtain ⟨rfl, rfl, rfl⟩ := η
      refine Or.inr ⟨_, he, rfl, γ.symm, ?_, ?_⟩ <;> simp only <;> omega

variable [NeZero m] {E : List (Fin m × Fin m × ℤ × ℤ)} {adj : Fin m → List (ℤ × ℤ × Fin m)}

lemma adj_iff (h : adjOk E adj = true) (u v : ℤ × ℤ × Fin m) :
    (relG (Rel E)).Adj u v ↔ u ≠ v ∧ v ∈ GalCert.nbrs adj u := by
  rw [SimpleGraph.fromRel_adj, rel_iff]
  simp only [GalCert.nbrs, inFS, inMap]
  constructor
  · rintro ⟨hne, d, hd, rfl⟩
    exact ⟨hne, d, (mem_adj h _ d).mpr hd, rfl⟩
  · rintro ⟨hne, d, hd, rfl⟩
    exact ⟨hne, d, (mem_adj h _ d).mp hd, rfl⟩

lemma mem_ball_zero (x0 : ℤ × ℤ × Fin m) : ∀ n, x0 ∈ GalCert.ball adj x0 n
  | 0 => by simp [GalCert.ball]
  | n + 1 => by
    simp only [GalCert.ball, inU]
    exact Or.inl (mem_ball_zero x0 n)

lemma mem_ball_iff (h : adjOk E adj = true) (x0 : ℤ × ℤ × Fin m) :
    ∀ (n : ℕ) (v : ℤ × ℤ × Fin m), v ∈ GalCert.ball adj x0 n ↔
      ∃ p : (relG (Rel E)).Walk v x0, p.length ≤ n
  | 0, v => by
    simp only [GalCert.ball, Finset.mem_singleton, leZ]
    constructor
    · rintro rfl
      exact ⟨SimpleGraph.Walk.nil, rfl⟩
    · rintro ⟨p, hp⟩
      exact SimpleGraph.Walk.eq_of_length_eq_zero hp
  | n + 1, v => by
    simp only [GalCert.ball, inU, inBU]
    constructor
    · rintro (η | ⟨u, hu, η⟩)
      · obtain ⟨p, hp⟩ := (mem_ball_iff h x0 n v).mp η
        exact ⟨p, by omega⟩
      · obtain ⟨p, hp⟩ := (mem_ball_iff h x0 n u).mp hu
        by_cases hvu : v = u
        · subst hvu
          exact ⟨p, by omega⟩
        · have hadj : (relG (Rel E)).Adj u v := (adj_iff h u v).mpr ⟨Ne.symm hvu, η⟩
          exact ⟨SimpleGraph.Walk.cons hadj.symm p, by simp [SimpleGraph.Walk.length_cons]; omega⟩
    · rintro ⟨p, hp⟩
      cases p with
      | nil => exact Or.inl (mem_ball_zero x0 n)
      | @cons _ w _ hadj q =>
        rw [SimpleGraph.Walk.length_cons] at hp
        have hw : w ∈ GalCert.ball adj x0 n := (mem_ball_iff h x0 n w).mpr ⟨q, by omega⟩
        exact Or.inr ⟨w, hw, ((adj_iff h w v).mp hadj.symm).2⟩

/-- A path given as a list of vertices, each a listed neighbour of the previous one. -/
def pathOk (adj : Fin m → List (ℤ × ℤ × Fin m)) :
    ℤ × ℤ × Fin m → List (ℤ × ℤ × Fin m) → ℤ × ℤ × Fin m → Bool
  | u, [], v => decide (u = v)
  | u, w :: ws, v => decide (w ∈ (adj u.2.2).map (GalCert.sh u)) && pathOk adj w ws v

lemma reach_of_path (h : adjOk E adj = true) :
    ∀ (u : ℤ × ℤ × Fin m) (ws : List (ℤ × ℤ × Fin m)) (v : ℤ × ℤ × Fin m),
      pathOk adj u ws v = true → (relG (Rel E)).Reachable u v
  | u, [], v, hp => by
    simp only [pathOk, decT] at hp
    subst hp
    rfl
  | u, w :: ws, v, hp => by
    simp only [pathOk, bAnd, decT] at hp
    refine SimpleGraph.Reachable.trans ?_ (reach_of_path h w ws v hp.2)
    by_cases hw : u = w
    · subst hw
      rfl
    · refine SimpleGraph.Adj.reachable ((adj_iff h u w).mpr ⟨hw, ?_⟩)
      simp only [GalCert.nbrs, inFS]
      exact hp.1

/-- Translation by a lattice vector is a graph homomorphism. -/
def transl (E : List (Fin m × Fin m × ℤ × ℤ)) (tx ty : ℤ) :
    relG (Rel E) →g relG (Rel E) where
  toFun v := (v.1 + tx, v.2.1 + ty, v.2.2)
  map_rel' := by
    rintro ⟨ux, uy, ui⟩ ⟨vx, vy, vi⟩ hadj
    rw [SimpleGraph.fromRel_adj] at hadj ⊢
    obtain ⟨hne, ι⟩ := hadj
    refine ⟨?_, ?_⟩
    · intro heq
      apply hne
      simp only [pairEq] at heq ⊢
      exact ⟨by omega, by omega, heq.2.2⟩
    · rcases ι with ⟨e, he, γ, δ, h3, h4⟩ | ⟨e, he, γ, δ, h3, h4⟩
      · exact Or.inl ⟨e, he, γ, δ, by simp only at h3 ⊢; omega, by simp only at h4 ⊢; omega⟩
      · exact Or.inr ⟨e, he, γ, δ, by simp only at h3 ⊢; omega, by simp only at h4 ⊢; omega⟩

lemma reach_transl {u v : ℤ × ℤ × Fin m} (ι : (relG (Rel E)).Reachable u v)
    (tx ty : ℤ) :
    (relG (Rel E)).Reachable (u.1 + tx, u.2.1 + ty, u.2.2) (v.1 + tx, v.2.1 + ty, v.2.2) :=
  ι.map (transl E tx ty)

/-- Connectivity from three kinds of reachability facts at the base vertex. -/
lemma connected (i0 : Fin m)
    (hx : (relG (Rel E)).Reachable (0, 0, i0) (1, 0, i0))
    (hy : (relG (Rel E)).Reachable (0, 0, i0) (0, 1, i0))
    (hcls : ∀ i : Fin m, ∃ c : ℤ × ℤ, (relG (Rel E)).Reachable (0, 0, i0) (c.1, c.2, i))
    (v : ℤ × ℤ × Fin m) : (relG (Rel E)).Reachable (0, 0, i0) v := by
  have hX : ∀ x y : ℤ, (relG (Rel E)).Reachable (x, y, i0) (x + 1, y, i0) := by
    intro x y
    simpa [add_comm] using reach_transl hx x y
  have hY : ∀ x y : ℤ, (relG (Rel E)).Reachable (x, y, i0) (x, y + 1, i0) := by
    intro x y
    simpa [add_comm] using reach_transl hy x y
  have hrow : ∀ x : ℤ, (relG (Rel E)).Reachable (0, 0, i0) (x, 0, i0) := by
    intro x
    induction x using Int.induction_on with
    | zero => rfl
    | succ k ih => exact ih.trans (hX k 0)
    | pred k ih =>
      refine ih.trans ?_
      have := (hX (-(k : ℤ) - 1) 0).symm
      simpa using this
  have hall : ∀ x y : ℤ, (relG (Rel E)).Reachable (0, 0, i0) (x, y, i0) := by
    intro x y
    induction y using Int.induction_on with
    | zero => exact hrow x
    | succ k ih => exact ih.trans (hY x k)
    | pred k ih =>
      refine ih.trans ?_
      have := (hY x (-(k : ℤ) - 1)).symm
      simpa using this
  obtain ⟨x, y, i⟩ := v
  obtain ⟨c, hc⟩ := hcls i
  have δ := reach_transl hc (x - c.1) (y - c.2)
  simp only [zero_add, add_sub_cancel] at δ
  exact (hall (x - c.1) (y - c.2)).trans δ

lemma dist_le_iff (h : adjOk E adj = true) {x0 : ℤ × ℤ × Fin m}
    (hconn : ∀ v, (relG (Rel E)).Reachable x0 v) (n : ℕ) (v : ℤ × ℤ × Fin m) :
    (relG (Rel E)).dist x0 v ≤ n ↔ v ∈ GalCert.ball adj x0 n := by
  rw [mem_ball_iff h x0 n v]
  constructor
  · intro hd
    obtain ⟨p, hp⟩ := (hconn v).exists_walk_length_eq_dist
    exact ⟨p.reverse, by rw [SimpleGraph.Walk.length_reverse]; omega⟩
  · rintro ⟨p, hp⟩
    have := SimpleGraph.dist_le p.reverse
    rw [SimpleGraph.Walk.length_reverse] at this
    omega

lemma ncard_zero (h : adjOk E adj = true) {x0 : ℤ × ℤ × Fin m}
    (hconn : ∀ v, (relG (Rel E)).Reachable x0 v) :
    Set.ncard {v | (relG (Rel E)).dist x0 v = 0} = 1 := by
  have e : {v | (relG (Rel E)).dist x0 v = 0} = ↑(GalCert.ball adj x0 0) := by
    ext v
    simp only [Set.mem_setOf_eq, Finset.mem_coe, ← dist_le_iff h hconn 0 v, leZ]
  rw [e, Set.ncard_coe_finset]
  simp [GalCert.ball]

lemma ncard_succ (h : adjOk E adj = true) {x0 : ℤ × ℤ × Fin m}
    (hconn : ∀ v, (relG (Rel E)).Reachable x0 v) (k : ℕ) :
    (Set.ncard {v | (relG (Rel E)).dist x0 v = k + 1} : ℤ) =
      ((GalCert.ball adj x0 (k + 1)).card : ℤ) - (GalCert.ball adj x0 k).card := by
  have e : {v | (relG (Rel E)).dist x0 v = k + 1} =
      ↑(GalCert.ball adj x0 (k + 1) \ GalCert.ball adj x0 k) := by
    ext v
    simp only [Set.mem_setOf_eq, Finset.coe_sdiff, Set.mem_diff, Finset.mem_coe,
      ← dist_le_iff h hconn]
    omega
  have hsub : GalCert.ball adj x0 k ⊆ GalCert.ball adj x0 (k + 1) := by
    intro x hx
    simp only [GalCert.ball, inU]
    exact Or.inl hx
  rw [e, Set.ncard_coe_finset]
  have := Finset.card_sdiff_add_card_eq_card hsub
  omega

end SGBridge


namespace P313859
open OMA.S_oeis_a313859

def adjL : Fin 12 → List (ℤ × ℤ × Fin 12) := ![
  [(-1, 0, 0), (1, 0, 0), (0, 0, 1), (-1, -1, 3), (0, -1, 3)],
  [(0, 0, 0), (-1, 0, 1), (1, 0, 1), (0, 0, 2)],
  [(0, 0, 1), (-1, 0, 2), (1, 0, 2), (-1, 0, 4), (0, 0, 4)],
  [(0, 1, 0), (1, 1, 0), (-1, 0, 3), (1, 0, 3), (0, 0, 5)],
  [(0, 0, 2), (1, 0, 2), (-1, 0, 4), (1, 0, 4), (0, 0, 6), (1, 0, 6)],
  [(0, 0, 3), (-1, 0, 5), (1, 0, 5), (0, 0, 7)],
  [(-1, 0, 4), (0, 0, 4), (-1, 0, 6), (1, 0, 6), (0, 0, 9)],
  [(0, 0, 5), (-1, 0, 7), (1, 0, 7), (0, 0, 8), (1, 0, 8)],
  [(-1, 0, 7), (0, 0, 7), (-1, 0, 8), (1, 0, 8), (-1, 0, 11), (0, 0, 11)],
  [(0, 0, 6), (-1, 0, 9), (1, 0, 9), (-1, 0, 10), (0, 0, 10)],
  [(0, 0, 9), (1, 0, 9), (-1, 0, 10), (1, 0, 10), (0, 0, 11)],
  [(0, 0, 8), (1, 0, 8), (0, 0, 10), (-1, 0, 11), (1, 0, 11)]]

lemma hadj : SGBridge.adjOk E adjL = true := by decide +kernel

/- Vertices with the same displacement use the same rule after translating
the target vertex index. These maps take the block offsets first and the index last. -/
/-- The six affine coefficients of a transition, in 2-bit fields. -/
def stepTo (r b coef : ℕ) : GalCert.Rule :=
  .f ⟨r, b, coef % 4, (coef >>> 2) % 4, (coef >>> 4) % 4, (coef >>> 6) % 4, (coef >>> 8) % 4, (coef >>> 10) % 4, 0⟩

set_option maxHeartbeats 4000000 in
/-- The low 5 bits select a transition pattern. The remaining 5-bit slots
give region numbers and tile indices. Each tile contains 12 vertices. -/
def moveAt (code i : ℕ) : List GalCert.Rule :=
  let ξ := (code >>> 5) % 32
  let v0 := ξ * 12 + i
  let p1 := (code >>> 10) % 32
  let ν := p1 * 12 + i
  let p2 := (code >>> 15) % 32
  let v2 := p2 * 12 + i
  let p3 := (code >>> 20) % 32
  let v3 := p3 * 12 + i
  let p4 := (code >>> 25) % 32
  let v4 := p4 * 12 + i
  let p5 := (code >>> 30) % 32
  let v5 := p5 * 12 + i
  match code % 32 with
  | 0 => [.s v0 0, .s v0 0, .s v0 0, .s v0 0]
  | 1 => [.s v0 0, .s v0 0]
  | 2 => [stepTo ξ ν 0]
  | 3 => [stepTo ξ ν 0, stepTo ξ ν 17]
  | 4 => [.s v0 0]
  | 5 => [stepTo ξ ν 16, stepTo ξ ν 33]
  | 6 => [stepTo ξ ν 1024, stepTo ξ ν 2112]
  | 7 => [stepTo ξ ν 0, stepTo p2 ν 1]
  | 8 => [stepTo ξ ν 16, .s ν 0, stepTo ξ ν 36, .s ν 0]
  | 9 => [stepTo ξ ν 0, stepTo p2 v3 64]
  | 10 => [stepTo ξ ν 16, stepTo ξ ν 33, .s v2 0, .s v2 0]
  | 11 => [stepTo ξ ν 0, stepTo ξ ν 17, .s ν 0, .s ν 0]
  | 12 => [stepTo ξ ν 0, stepTo ξ ν 1088]
  | 13 => [stepTo ξ ν 0, stepTo p2 ν 64]
  | 14 => [stepTo ξ ν 0, stepTo ξ ν 17, .s v2 0, .s v2 0]
  | 15 => [stepTo ξ ν 16, .s v2 0, stepTo ξ ν 36, .s v2 0]
  | 16 => [stepTo ξ ν 0, .s v2 0, stepTo p3 ν 4, .s v2 0]
  | 17 => [stepTo ξ ν 0, .s v2 0, stepTo ξ ν 20, .s v2 0]
  | 18 => [stepTo ξ ν 0, stepTo p2 ν 1, .s ν 0, .s ν 0]
  | 19 => [stepTo ξ ν 0, .s ν 0]
  | 20 => [stepTo ξ ν 0, stepTo p2 v3 1]
  | 21 => [stepTo ξ ν 0, .s v2 0]
  | 22 => [stepTo ξ ν 1024, stepTo ξ ν 2112, .s v2 0, .s v2 0]
  | 23 => [stepTo ξ ν 0, .s ν 0, stepTo ξ ν 20, .s ν 0]
  | 24 => [stepTo ξ ν 0, stepTo p2 v3 1, stepTo p4 ν 4, .s v5 0]
  | 25 => [stepTo ξ ν 0, .s ν 0, stepTo p2 ν 4, .s ν 0]
  | 26 => [stepTo ξ ν 0, stepTo p2 v3 1, stepTo p4 v5 4, .s v5 0]
  | 27 => [stepTo ξ ν 0, stepTo p2 ν 1, stepTo p3 v4 4, .s v5 0]
  | 28 => [stepTo ξ ν 0, .s v2 0, stepTo p3 v2 4, .s v2 0]
  | 29 => [stepTo ξ ν 0, .s v2 0, stepTo p3 v4 4, .s v2 0]
  | 30 => [stepTo ξ ν 0, stepTo p2 ν 64, stepTo p3 ν 4, .s v4 0]
  | _ => []

def changeEdge (e : ℕ) : GalCert.Rule → GalCert.Rule
  | .s b _ => .s b e
  | .f t => .f { t with e := e }

/-- Subtracting a common distance offset leaves just 24 distinct tile profiles.
Each 10-bit entry gives a relative distance in 4 bits, the outgoing edge
leading back in 3 bits and its reverse edge in 3 bits. Index 7 selects an explicit predecessor for a boundary case. -/
noncomputable def tileAt (x y : ℤ) (d0 d1 d2 d3 d4 d5 d6 : ℕ) (offset profile : ℕ)
    (other : List (List GalCert.Rule) := []) : List (GalCert.Base 12) :=
  let patterns : List ℕ := [715896175531095355121729331320325296, 836372006597321160590471246495410219, 713155513828421162629597841429103632, 835194475554864306005382724636138632, 709399163173267874974903456917376132, 707957705655990750278271809922173972, 714596832426711144007199422681449488, 714596832696413887363638699604837504, 713155513557641848968497956003251216, 713155513828666725776778849369195536, 689668049103128316084716567425884185, 835194356712620128780260422005612585, 835072663492938259196019617516545066, 835194475554864306005382724535245864, 715896175531095355121729331320325184, 709398964833158569256337044600311845, 689688212670487919657350972944999466, 709399162902355154333435693107301412, 714596832426711273134532183462249600, 707957705655877413356581891172633620, 707957705385211436616925633790921764, 836372006461921468793632658669234219, 714596832793241289692368781629981824, 689668049103128316084927673876603001]
  let word := patterns.getD profile 0
  (List.finRange 12).map λ i ↦
    let edges := (adjL i).map λ a ↦
      let act :=
        if a.1 = -1 ∧ a.2.1 = -1 then d0 else
        if a.1 = -1 ∧ a.2.1 = 0 then d1 else
        if a.1 = 0 ∧ a.2.1 = -1 then d2 else
        if a.1 = 0 ∧ a.2.1 = 0 then d3 else
        if a.1 = 0 ∧ a.2.1 = 1 then d4 else
        if a.1 = 1 ∧ a.2.1 = 0 then d5 else
        d6
      moveAt act a.2.2.val
    let bits := word >>> (10 * i.val)
    let k := (bits >>> 4) % 8
    let e := (bits >>> 7) % 8
    let pred := if k = 7 then other.getD e [] else (edges.getD k []).map (changeEdge e)
    ⟨x, y, i, offset + bits % 16, edges, pred⟩

set_option maxRecDepth 100000 in
noncomputable def regsData : List (GalCert.Region 12) := [
  ⟨0, 0, 0, 0, 0, [(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0)], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    tileAt 0 0 2434 3362 3458 4 8898 130 10946 0 15 [[.f ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩]]⟩,
  ⟨1, -3, -1, 0, 0, [(1, -3, 0), (-1, 3, 0), (-3, -1, 10)], -3, -1, 10, 10, 0, 0, 0, 0, 12, 0, 0, 0,
    tileAt (-3) (-1) 2437 3948 3461 1 886061 387 887085 7 16⟩,
  ⟨0, 0, 0, 0, 0, [(1, 3, 0), (-1, -3, 0), (3, -1, 1), (-3, 1, -10)], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    tileAt 3 (-1) 3522 354 4546 4 2178 482 3202 8 11⟩,
  ⟨1, 3, -1, 0, 0, [(1, 3, 0), (-1, -3, 0), (3, -1, 20)], 3, -1, 20, 10, 0, 0, 0, 0, 12, 0, 0, 0,
    tileAt 6 (-2) 3526 419 4550 1 591399 515 592423 20 11⟩,
  ⟨0, 0, 0, 0, 0, [(0, 1, 0), (0, -1, 0), (1, 0, 1), (-1, 0, -4)], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    tileAt 1 0 3458 2 4482 4 10946 36 642 1 17 ++
    tileAt 2 0 4482 4 354 36 642 68 194 2 4 ++
    tileAt 3 0 354 36 66 68 194 100 610 3 4 ++
    tileAt 4 0 66 68 482 100 610 162 1634 4 4⟩,
  ⟨1, 4, 0, 0, 0, [(0, 1, 0), (0, -1, 0), (1, 0, 5)], 1, 0, 5, 4, 0, 0, 0, 0, 4, 0, 0, 0,
    tileAt 5 0 3703284 3219 547 1 1635 33 2659 5 4 ++
    tileAt 6 0 547 1 1571 33 2659 65 3683 6 4 ++
    tileAt 7 0 1571 33 2595 65 3683 97 613 7 4 ++
    tileAt 8 0 2595 65 3619 97 613 1 1637 8 4⟩,
  ⟨1, 3, 1, 0, 0, [(-1, 3, 0), (1, -3, 0), (3, 1, 10)], 3, 1, 10, 10, 0, 0, 0, 0, 12, 0, 0, 0,
    tileAt 3 1 623757 643 624781 1 8901 620 10949 8 18⟩,
  ⟨0, 0, 0, 0, 0, [(-1, -3, 0), (1, 3, 0), (-3, 1, 1), (3, -1, -10)], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    tileAt (-3) 1 290 738 1314 4 2754 1698 4802 8 6⟩,
  ⟨1, -6, 2, 0, 0, [(-1, -3, 0), (1, 3, 0), (-3, 1, 20)], -3, 1, 20, 20, 0, 0, 0, 0, 24, 0, 0, 0,
    tileAt (-9) 3 5955 771 6979 1 2758 1701 4806 32 6 ++
    tileAt (-6) 2 853799 1795 854823 33 8902 675 10950 20 6⟩,
  ⟨0, 0, 0, 0, 0, [(0, -1, 0), (0, 1, 0), (-1, 0, 1), (1, 0, -4)], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    tileAt (-4) 0 2914 3394 3938 4 738 36 226 4 5 ++
    tileAt (-3) 0 3938 4 34 36 226 68 1698 3 5 ++
    tileAt (-2) 0 34 36 386 68 1698 100 6850 2 19 ++
    tileAt (-1) 0 386 68 2434 100 6850 2 8898 1 20⟩,
  ⟨1, -4, 0, 0, 0, [(0, -1, 0), (0, 1, 0), (-1, 0, 5)], -1, 0, 5, 4, 0, 0, 0, 0, 4, 0, 0, 0,
    tileAt (-8) 0 2917 97 3941 1 803 33 1827 8 5 ++
    tileAt (-7) 0 3941 1 867 33 1827 65 2851 7 5 ++
    tileAt (-6) 0 867 33 1891 65 2851 97 3875 6 5 ++
    tileAt (-5) 0 1891 65 2915 97 3875 307 819943 5 5⟩,
  ⟨0, 0, 0, 0, 0, [(-1, -3, 1), (1, -3, 1), (1, 3, -1), (-1, 3, -5)], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    tileAt 2 (-1) 1474 4482 3522 4 1154 66 2178 7 12⟩,
  ⟨1, -3, -1, 0, 0, [(-1, -3, 2), (1, -3, 1), (-1, 3, -5)], -1, -3, 2, 6, 0, 0, 0, 0, 12, 0, 0, 0,
    tileAt (-2) (-1) 97 35 129 1 887085 65 888109 6 21 ++
    tileAt (-1) (-2) 1477 129 3525 33 65 451 97 18 1 ++
    tileAt (-1) (-1) 129 1 33 65 888109 97 32775 6 1 ++
    tileAt 0 (-1) 33 65 451 97 32775 129 147 6 1 ++
    tileAt 1 (-1) 451 97 1475 129 147 33141 66709 6 1⟩,
  ⟨1, 3, -1, 0, 0, [(1, -3, 6), (-1, -3, 1), (1, 3, -1)], 1, -3, 6, 6, 0, 0, 0, 0, 12, 0, 0, 0,
    tileAt 5 (-2) 1478 5580 3526 1 590375 99 591399 19 12⟩,
  ⟨2, -3, -1, 3, -1, [(-1, -3, 2), (1, -3, 6)], -1, -3, 2, 6, 1, -3, 6, 6, 12, 12, 1, 1,
    tileAt 0 (-2) 96 66958 128 0 134542 32 168334 18 1 ++
    tileAt 1 (-2) 128 0 160 32 168334 96 2585133432 18 1 ++
    tileAt 2 (-3) 32 160 96 64 96 0 128 30 1 ++
    tileAt 2 (-2) 160 32 64 96 2585133432 128 98393 18 1 ++
    tileAt 3 (-2) 64 96 0 128 98393 160 16810480 18 1 ++
    tileAt 4 (-2) 0 128 32 160 16810480 65969 18973232 18 1⟩,
  ⟨0, 0, 0, 0, 0, [(0, -4, 1), (1, 3, 1), (0, 4, -4), (-1, -3, -1)], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    tileAt 4 (-1) 4546 66 5570 4 3202 546 162 9 13⟩,
  ⟨1, 3, -1, 0, 0, [(0, -4, 5), (1, 3, 1), (-1, -3, -1)], 0, -4, 5, 4, 0, 0, 0, 0, 12, 0, 0, 0,
    tileAt 7 (-2) 4550 99 5574 1 592423 579 593447 21 13⟩,
  ⟨1, 4, 0, 0, 0, [(1, 3, 2), (0, -4, 1), (0, 4, -4)], 1, 3, 2, 4, 0, 0, 0, 0, 4, 0, 0, 0,
    tileAt 5 (-1) 595401 98805 1638825 1 163 33 1187 10 3 ++
    tileAt 6 (-1) 1638825 1 2687081 33 1187 65 2211 11 3 ++
    tileAt 7 (-1) 2687081 33 3736073 65 2211 97 3235 12 3 ++
    tileAt 8 (-1) 3736073 65 588 97 3235 1 165 13 3⟩,
  ⟨2, 3, -1, 4, 0, [(0, -4, 5), (1, 3, 2)], 0, -4, 5, 4, 1, 3, 2, 4, 12, 4, 1, 3,
    tileAt 8 (-2) 5590 98830 33194 0 3639 32 552 22 3 ++
    tileAt 9 (-2) 33194 0 65642 32 552 64 1576 23 3 ++
    tileAt 10 (-2) 65642 32 98826 64 1576 96 2600 24 3 ++
    tileAt 11 (-2) 98826 64 0 96 2600 0 3624 25 3⟩,
  ⟨2, 4, 0, 3, 1, [(1, -3, 1), (0, 4, 1)], 1, -3, 1, 4, 0, 4, 1, 4, 4, 12, 3, 1,
    tileAt 4 1 166034 98513 167058 0 43727 32 66191 9 22 [[.s 5 0, .s 39 3, .s 5 0, .s 39 3], [.s 7 0, .s 41 2, .s 7 0, .s 41 2], [.s 8 1, .s 43 2, .s 8 1, .s 43 2], [.f ⟨6, 11, 0, 0, 0, 0, 0, 0, 1⟩, .s 44 3, .f ⟨6, 11, 0, 1, 1, 0, 0, 0, 1⟩, .s 44 3]] ++
    tileAt 5 1 167058 0 171 32 66191 64 98511 10 7 ++
    tileAt 6 1 171 32 1195 64 98511 96 0 11 7 ++
    tileAt 7 1 1195 64 2219 96 0 0 32 12 7⟩,
  ⟨1, 3, 1, 0, 0, [(2, 6, 3), (-1, 3, 1), (1, -3, -1)], 2, 6, 3, 12, 0, 0, 0, 0, 12, 0, 0, 0,
    tileAt 2 1 622733 10947 623757 1 6853 195 8901 7 0⟩,
  ⟨1, -6, 2, 0, 0, [(-1, 3, 2), (2, 6, 1), (-2, -6, -2)], -1, 3, 2, 12, 0, 0, 0, 0, 24, 0, 0, 0,
    tileAt (-5) 2 854823 1283 5050164 1 10950 716 1740 19 14 ++
    tileAt (-2) 1 7144756 262375 8194356 33 4812 6860 7884 7 14⟩,
  ⟨2, 3, 1, -6, 2, [(2, 6, 3), (-1, 3, 2)], 2, 6, 3, 12, -1, 3, 2, 12, 12, 24, 2, 1,
    tileAt (-4) 2 27397948 164529 25395952 0 32 64 96 19 0 ++
    tileAt (-4) 3 164529 320 0 32 192 96 256 31 0 ++
    tileAt (-3) 2 25395952 0 8683760 64 96 128 160 19 0 ++
    tileAt (-3) 3 0 32 64 96 256 160 320 31 0 ++
    tileAt (-2) 2 8683760 64 362161 128 160 224 0 19 0 ++
    tileAt (-2) 3 64 96 128 160 320 0 32 31 0 ++
    tileAt (-1) 1 262474045 362161 1879706938 192 224 256 288 7 0 ++
    tileAt (-1) 2 362161 128 192 224 0 288 64 19 0 ++
    tileAt 0 1 1879706938 192 3263365147 256 288 320 352 7 0 ++
    tileAt 0 2 192 224 256 288 64 352 128 19 0 ++
    tileAt 1 1 3263365147 256 190415006 320 352 33422 192 7 0 ++
    tileAt 1 2 256 288 320 352 128 192 224 19 0⟩,
  ⟨0, 0, 0, 0, 0, [(0, 4, 1), (-2, -6, 1), (0, -4, -4), (2, 6, -2)], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    tileAt (-4) 1 3394 3874 290 4 706 226 2754 9 8⟩,
  ⟨1, -6, 2, 0, 0, [(0, 4, 5), (-2, -6, 1), (2, 6, -2)], 0, 4, 5, 8, 0, 0, 0, 0, 24, 0, 0, 0,
    tileAt (-10) 3 3907 4931 5955 1 710 259 2758 33 8 ++
    tileAt (-7) 2 852775 8003 853799 33 6854 1283 8902 21 8⟩,
  ⟨1, -4, 0, 0, 0, [(-2, -6, 3), (0, 4, 1), (0, -4, -4)], -2, -6, 3, 8, 0, 0, 0, 0, 4, 0, 0, 0,
    tileAt (-8) 1 3397 97 323 1 8012 33 3999497 13 2 ++
    tileAt (-7) 1 323 1 1347 33 3999497 65 6096137 12 2 ++
    tileAt (-6) 1 1347 33 2371 65 6096137 97 7144105 11 2 ++
    tileAt (-5) 1 2371 65 3395 97 7144105 755 8192713 10 9 [[.s 41 0, .s 3 2], [.s 43 0, .s 5 1], [.f ⟨23, 8, 0, 0, 0, 0, 0, 0, 0⟩, .s 7 1]]⟩,
  ⟨2, -6, 2, -4, 0, [(0, 4, 5), (-2, -6, 3)], 0, 4, 5, 8, -2, -6, 3, 8, 24, 4, 1, 6,
    tileAt (-14) 3 96 128 160 0 224 32 100106 37 2 ++
    tileAt (-13) 3 160 0 192 32 100106 64 165130 36 2 ++
    tileAt (-12) 3 192 32 224 64 165130 128 197290 35 2 ++
    tileAt (-11) 2 808 224 1832 96 128 160 779 25 2 ++
    tileAt (-11) 3 224 64 96 128 197290 779 230102 34 9 [[.s 53 0, .s 53 0, .s 3 2, .s 3 2], [.s 55 0, .s 55 0, .s 5 1, .s 5 1], [.f ⟨24, 8, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨24, 8, 1, 0, 1, 0, 0, 0, 0⟩, .s 7 1, .s 7 1]] ++
    tileAt (-10) 2 1832 96 2856 160 779 192 33038 24 2 ++
    tileAt (-9) 2 2856 160 134959 192 33038 224 67242 23 2 ++
    tileAt (-8) 2 134959 192 823 224 67242 100110 137942 22 9 [[.s 89 0, .s 89 0, .s 39 2, .s 39 2], [.s 91 0, .s 91 0, .s 41 1, .s 41 1], [.f ⟨24, 20, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨24, 20, 1, 0, 1, 0, 0, 0, 0⟩, .s 43 1, .s 43 1]]⟩,
  ⟨2, -4, 0, -3, -1, [(-1, 3, 1), (0, -4, 1)], -1, 3, 1, 4, 0, -4, 1, 4, 4, 12, 3, 1,
    tileAt (-7) (-1) 64 96 96 0 1355 32 2379 11 10 ++
    tileAt (-6) (-1) 96 0 40 32 2379 64 3403 10 10 ++
    tileAt (-5) (-1) 40 32 33167 64 3403 96 327986 9 10 ++
    tileAt (-4) (-1) 33167 64 2440 96 327986 55 329010 8 23 [[.s 37 0, .s 0 0, .s 37 0, .s 0 0], [.s 38 0, .s 1 1, .s 38 0, .s 1 1], [.s 40 0, .s 2 1, .s 40 0, .s 2 1], [.f ⟨1, 6, 0, 0, 0, 0, 0, 0, 0⟩, .s 4 2, .f ⟨1, 6, 0, 1, 1, 0, 0, 0, 0⟩, .s 4 2]]⟩]

/- A separating combination takes one or two inequalities from the first region
and one from the second. The indices come first and missing weights are one. -/
def gap (i j : ℕ) (u : ℕ := 1) (v : ℕ := 1) : List (Bool × ℕ × ℕ) :=
  [(false, i, u), (true, j, v)]

def wedge (i j k : ℕ) (u : ℕ := 1) (v : ℕ := 1) (w : ℕ := 1) : List (Bool × ℕ × ℕ) :=
  [(false, i, u), (false, j, v), (true, k, w)]

/- Row i contains only the certificates separating i from regions j < i.
   For the reverse ordering, swap the hypotheses in no_two_zones. -/
set_option maxRecDepth 100000 in
noncomputable def certsData : List (List (List (Bool × ℕ × ℕ))) :=
  -- Each pair of regions selects one of these separating inequalities.
  -- Row r holds r indices of 6 bits each, starting with column 0 at the low end.
  let choices : List (List (Bool × ℕ × ℕ)) := [gap 1 0, gap 0 0, gap 0 1, gap 1 1, gap 0 2, gap 0 0 1 2, gap 0 0 1 4, gap 0 1 1 4, gap 0 1 1 2, gap 2 2, wedge 0 1 1 2 3 2, wedge 0 1 0 2 3 2, wedge 0 2 1 3, wedge 0 1 0 1 1 6, wedge 0 1 1 1 1 6, gap 1 0 1 4, gap 1 1 1 4, gap 1 1 1 2, gap 1 0 1 2, wedge 0 1 0 3 1 2, wedge 0 1 1 3 1 2, wedge 0 2 2 3 4 5, gap 2 3, wedge 0 2 2 1 3, wedge 0 2 2 1 3 10, wedge 0 2 0 3, wedge 0 1 2 1 1 6, gap 1 2, wedge 0 1 1 1 2 12, wedge 0 1 0 1 2 12, gap 0 2 1 2, gap 0 3, gap 0 2 1 4, wedge 0 1 1 3 2 2, wedge 0 1 0 3 2 2, gap 2 0 1 2, gap 0 3 1 4, wedge 0 1 1 1 3 2, wedge 0 2 1 1 3 10, gap 2 1, wedge 0 2 1 4 3 5, wedge 0 2 1 3 1 10, wedge 0 2 0 1 3 10, wedge 1 2 0 4 3 5, gap 2 0, wedge 1 2 0 3, gap 1 2 1 4, gap 1 3 1 4, wedge 0 1 3 1 2 12, gap 0 3 1 2, wedge 0 1 1 1 2 3, wedge 0 1 0 1 2 3, wedge 0 1 1 2 1 12, wedge 0 1 0 2 1 12, wedge 0 1 0 2 1 3, gap 3 0 1 2, wedge 0 1 0 1 3 2, gap 1 2 1 2, wedge 0 1 0 2 3, wedge 0 2 2 3 1 10, wedge 0 2 3 3 1 10, wedge 0 1 3 2 1 12, gap 2 1 1 2, wedge 0 1 1 2 3]
  let rows : List ℕ := [0, 59, 1382, 91494, 3196391, 372295143, 44721930876, 1469283867370, 98226307111658, 3432066647956332, 399748833856559980, 16393674403852062938, 311541579583204888794, 21193256156964159750298, 1336741256231692800364762, 906702561264636701456480, 4952666859702785736297953376, 355308743365816500537071772334, 22426522658396510324709235898464, 15212023048772809263313611956399, 16806413959718693794267780993810480, 5357983137193192615045119227673776253, 376188329221090910725571665840331325488, 255606724493246915635241589824629056740, 1394052181632656806310908027291618412930276, 100010521403639596626709038399059791359270447, 6312504943365799005582193672386485764171048164, 4282064296720955988672028720655180175296475246]
  rows.zipIdx.map λ p ↦ (lr p.2).map λ k ↦
    choices.getD ((p.1 >>> (6 * k)) % 64) []

noncomputable def cfg : GalCert.Cfg 12 := ⟨adjL, (0, 0, 9), 24, regsData, certsData, 0, 9⟩

/- Split the checks for large regions into blocks of 48 entries. -/
lemma chunks (r : ℕ)
    (h : lr (cfg.rg r).bv.length = (lrs 0 48) ++ (lrs 48 48) ++ (lrs 96 48))
    (h0 : (lrs 0 48).all (cfg.bOk r) = true)
    (γ : (lrs 48 48).all (cfg.bOk r) = true)
    (δ : (lrs 96 48).all (cfg.bOk r) = true)
    : (lr (cfg.rg r).bv.length).all (cfg.bOk r) = true := by
  rw [h]
  simp only [List.all_append, h0, γ, δ, Bool.and_true]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma hc : cfg.ck = true := by
  have both : ∀ r < 28, cfg.regOk r = true ∧ cfg.certRow r = true := by
    intro r ι
    interval_cases r <;> rw [GalCert.Cfg.regOk, bAnd] <;>
      refine ⟨⟨by decide +kernel, ?_⟩, by decide +kernel⟩
    all_goals first | (refine chunks _ ?_  ?_  ?_  ?_ <;> decide +kernel) | decide +kernel
  exact GalCert.Cfg.check_of_parts cfg (by decide +kernel)
    (λ r ι ↦ (both r ι).1) (λ r ι ↦ (both r ι).2)

set_option maxHeartbeats 0 in
lemma hV : cfg.vbound 65 = true := by decide +kernel

/-- The sphere sizes read off the balls of the frame. -/
def aZ : ℕ → ℤ
  | 0 => 1
  | n + 1 => ((GalCert.ball adjL (0, 0, 9) (n + 1)).card : ℤ) - (GalCert.ball adjL (0, 0, 9) n).card

lemma ha (n : ℕ) (hn : 1 ≤ n) : aZ n = (cfg.A n : ℤ) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  exact GalCert.Cfg.card_step hc k

set_option maxRecDepth 100000 in
def Avals : List ℕ := [1,5,10,16,21,25,30,35,39,44,50,55,60,65,70,76,81,85,90,95,99,104,110,115,120,125,130,136,141,145,150,155,159,164,170,175,180,185,190,196,201,205,210,215,219,224,230,235,240,245,250,256,261,265,270,275,279,284,290,295,300,305,310,316,321,325,330,335,339,344,350,355,360,365,370,376,381,385,390,395,399,404,410,415,420,425,430,436,441,445,450,455,459,464,470,475,480,485,490,496,501,505,510,515,519,524,530,535,540,545,550,556,561,565,570,575,579,584,590,595,600,605,610,616,621,625,630]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma hAv : (lr 127).map cfg.Af = Avals := by
  have entry (i : ℕ) (hi : i < 127) : cfg.Af i = Avals.getD i 0 := by
    interval_cases i <;> decide +kernel
  apply List.ext_getElem
  · rw [List.length_map, List.length_range]
    decide +kernel
  · intro i hi hj
    rw [List.getElem_map, List.getElem_range]
    have e := entry i (by simpa using hi)
    rwa [getE _ _ hj] at e

set_option maxHeartbeats 0 in
lemma hrec : ∀ k, (([(1, 13), (-2, 12), (2, 11), (-2, 10), (2, 9), (-2, 8), (2, 7), (-2, 6), (2, 5), (-2, 4), (2, 3), (-2, 2), (1, 1)] : List (ℤ × ℕ)).map λ p ↦ p.1 * (cfg.A (k + p.2) : ℤ)).sum = 0 :=
  GalCert.Cfg.lin_zero hc hV _ (by decide)
    (GalCert.Cfg.window_of_list hAv _ _ (by decide +kernel) (by decide +kernel))

set_option maxHeartbeats 0 in
lemma hgfw : ∀ n < 65 + 2 * cfg.L, ((GalCert.csOf [1, -2, 2, -2, 2, -2, 2, -2, 2, -2, 2, -2, 1] 13).map λ p ↦ p.1 * (cfg.A (n + p.2) : ℤ)).sum = 0 :=
  GalCert.Cfg.window_of_list hAv _ _ (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
lemma hsmall : ∀ n < 13, GalCert.conv aZ [1, -2, 2, -2, 2, -2, 2, -2, 2, -2, 2, -2, 1] n = ([1, 3, 2, 4, 1, 3, 2, 3, 1, 4, 2, 3, 1] : List ℤ).getD n 0 := by
  have e : aZ = λ n ↦ if n = 0 then 1 else if n < 127 then (Avals.getD n 0 : ℤ) else (cfg.A n : ℤ) := by
    funext n
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; rfl
    · have h0 : n ≠ 0 := by omega
      rw [if_neg h0]
      split_ifs with δ
      · rw [ha n h, GalCert.Cfg.A_of_list hAv δ]
      · exact ha n h
  rw [e]
  decide +kernel

lemma hpx : SGBridge.pathOk adjL (0, 0, 9) [(1, 0, 9)] (1, 0, 9) = true := by decide +kernel

lemma hpy : SGBridge.pathOk adjL (0, 0, 9) [(-1, 0, 10), (-1, 0, 11), (-1, 0, 8), (-2, 0, 7), (-2, 0, 5), (-2, 0, 3), (-1, 1, 0), (-1, 1, 1), (-1, 1, 2), (-1, 1, 4), (0, 1, 6), (0, 1, 9)] (0, 1, 9) = true := by decide +kernel

def clsW : Fin 12 → (ℤ × ℤ) × List (ℤ × ℤ × Fin 12) := ![
  ((-1, 0), [(0, 0, 6), (-1, 0, 4), (-1, 0, 2), (-1, 0, 1), (-1, 0, 0)]),
  ((-1, 0), [(0, 0, 6), (-1, 0, 4), (-1, 0, 2), (-1, 0, 1)]),
  ((-1, 0), [(0, 0, 6), (-1, 0, 4), (-1, 0, 2)]),
  ((-2, -1), [(0, 0, 6), (-1, 0, 4), (-1, 0, 2), (-1, 0, 1), (-1, 0, 0), (-2, -1, 3)]),
  ((-1, 0), [(0, 0, 6), (-1, 0, 4)]),
  ((-2, 0), [(-1, 0, 10), (-1, 0, 11), (-1, 0, 8), (-2, 0, 7), (-2, 0, 5)]),
  ((0, 0), [(0, 0, 6)]),
  ((-2, 0), [(-1, 0, 10), (-1, 0, 11), (-1, 0, 8), (-2, 0, 7)]),
  ((-1, 0), [(-1, 0, 10), (-1, 0, 11), (-1, 0, 8)]),
  ((0, 0), []),
  ((-1, 0), [(-1, 0, 10)]),
  ((-1, 0), [(-1, 0, 10), (-1, 0, 11)])]

lemma hpc : ∀ i : Fin 12, SGBridge.pathOk adjL (0, 0, 9) (clsW i).2 ((clsW i).1.1, (clsW i).1.2, i) = true := by
  decide +kernel

lemma hconn : ∀ v, (relG (SGBridge.Rel E)).Reachable (0, 0, 9) v :=
  SGBridge.connected 9 (SGBridge.reach_of_path hadj _ _ _ hpx) (SGBridge.reach_of_path hadj _ _ _ hpy)
    (λ i ↦ ⟨(clsW i).1, SGBridge.reach_of_path hadj _ _ _ (hpc i)⟩)

lemma hbr : ∀ n, (a n : ℤ) = aZ n
  | 0 => by
    have h := SGBridge.ncard_zero hadj hconn
    exact congrArg (λ k : ℕ => (k : ℤ)) h
  | k + 1 => SGBridge.ncard_succ hadj hconn k

end P313859

open P313859 PowerSeries OMA.S_oeis_a313859 in
set_option maxHeartbeats 2500000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a313859.main := by
  refine ⟨?_, ?_⟩
  · have hm : PowerSeries.mk (λ n ↦ (a n : ℚ)) = PowerSeries.map (Int.castRingHom ℚ) (PowerSeries.mk P313859.aZ) := by
      ext n
      rw [PowerSeries.coeff_mk, PowerSeries.coeff_map, PowerSeries.coeff_mk, ← P313859.hbr n]
      simp
    rw [hm]
    have e := GalCert.Cfg.gf_from hc hV aZ ha _ _ 13 (by decide) (by decide) hgfw hsmall
    have f := congrArg (PowerSeries.map (Int.castRingHom ℚ)) e
    simp only [GalCert.polyOf, map_add, map_mul, map_neg, map_zero, PowerSeries.map_X,
      map_one, map_ofNat, map_intCast] at f
    linear_combination f
  · intro n hn
    simp only [hbr]
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 13 := ⟨n - 13, by omega⟩
    have h := hrec k
    simp only [lCons, List.map_nil, sumC, List.sum_nil] at h
    simp (disch := omega) only [Nat.add_sub_assoc, Nat.reduceSub, ha]
    linarith
