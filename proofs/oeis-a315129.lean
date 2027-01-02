import OMAStatements.S_oeis_a315129
import Mathlib

/-!
Proof of the conjectured recurrence and generating function for A315129.

Method: an explicit distance certificate. Every vertex outside the origin cell lies on one of the
rays through the vertices of the growth polygon or in one of the cones between them (split into a
finite corner, two boundary strips and an interior), and is written as base + k T + j U with a base
from a finite list. The certificate gives the distance of each code as v + lT k + lU j, with step
costs lT, lU read off the growth polygon in each region. A Boolean
checker, evaluated by the kernel, verifies that every neighbour of a coded vertex has a code of
value at most one more, that every coded vertex other than the base vertex has a neighbour of value
exactly one less, and that codes are injective. So the ball of radius n is the image of the codes
of value at most n, and the coordination sequence is a sum of explicit quasi-linear counts, which
satisfies both conjectures. The certificate data was produced by a script.
-/

open Bool renaming and_eq_true → bAnd, or_eq_true → bOr
open List renaming range → lr, range' → lrs, getD_eq_getElem → getE, getD_eq_default → getD0, map_congr_left → lMap, mem_range → inR, sum_map_mul_left → sumML, mem_toFinset → inFS, all_eq_true → lAll, sum_map_add → lAdd, mem_map → inMap, map_cons → lCons, sum_cons → sumC, getElem_mem → elemIn
open Finset renaming mem_biUnion → inBU, disjoint_left → disjL, mem_union → inU, card_biUnion → cardBU, mem_range → inFR, mem_image → inIm, sum_congr → fsC, range → fr
open Nat renaming mul_le_mul_left → mulL, dvd_add_left → dvdL, lt_or_ge → ltGe
open Prod renaming ext → pExt
open Function renaming onFun → onF

alias decT := decide_eq_true_eq
alias pairEq := Prod.mk.injEq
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
    simp only [ball, Finset.mem_singleton, Nat.le_zero]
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

/-- Two consecutive blocks of a mapped range, for evaluating `Af` table chunks in separate declarations. -/
lemma rmap_app (f : ℕ → ℕ) (a b c : ℕ) {l1 l2 : List ℕ} (γ : (lrs a b).map f = l1)
    (δ : (lrs (a + b) c).map f = l2) : (lrs a (b + c)).map f = l1 ++ l2 := by
  subst γ δ
  rw [← List.map_append, List.range'_append_1]

end Cfg
end GalCert


namespace P315129
open OMA.S_oeis_a315129

/- Vertices with the same displacement use the same rule after translating
the target vertex index. These maps take the block offsets first and the index last. -/
/-- The six affine coefficients of a transition, in 2-bit fields. -/
def stepTo (r b coef : ℕ) : GalCert.Rule :=
  .f ⟨r, b, coef % 4, (coef >>> 2) % 4, (coef >>> 4) % 4, (coef >>> 6) % 4, (coef >>> 8) % 4, (coef >>> 10) % 4, 0⟩

set_option maxHeartbeats 4000000 in
/-- The low 5 bits select a transition pattern. The remaining 6-bit slots
give region numbers and tile indices. Each tile contains 16 vertices. -/
def moveAt (code i : ℕ) : List GalCert.Rule :=
  let ξ := (code >>> 5) % 64
  let v0 := ξ * 16 + i
  let p1 := (code >>> 11) % 64
  let ν := p1 * 16 + i
  let p2 := (code >>> 17) % 64
  let v2 := p2 * 16 + i
  let p3 := (code >>> 23) % 64
  let v3 := p3 * 16 + i
  let p4 := (code >>> 29) % 64
  let v4 := p4 * 16 + i
  let p5 := (code >>> 35) % 64
  let v5 := p5 * 16 + i
  match code % 32 with
  | 0 => [.s v0 0, .s v0 0, .s v0 0, .s v0 0]
  | 1 => [stepTo ξ ν 0]
  | 2 => [.s v0 0, .s v0 0]
  | 3 => [stepTo ξ ν 0, stepTo ξ ν 17]
  | 4 => [stepTo ξ ν 16, stepTo ξ ν 33]
  | 5 => [.s v0 0]
  | 6 => [stepTo ξ ν 0, stepTo ξ ν 1088]
  | 7 => [stepTo ξ ν 0, stepTo p2 v3 1]
  | 8 => [stepTo ξ ν 0, .s v2 0, stepTo ξ ν 20, .s v2 0]
  | 9 => [stepTo ξ ν 0, stepTo p2 ν 1]
  | 10 => [stepTo ξ ν 0, stepTo ξ ν 17, .s v2 0, .s v2 0]
  | 11 => [stepTo ξ ν 0, stepTo p2 v3 64]
  | 12 => [stepTo ξ ν 16, stepTo ξ ν 33, .s v2 0, .s v2 0]
  | 13 => [stepTo ξ ν 0, stepTo ξ ν 17, .s ν 0, .s ν 0]
  | 14 => [stepTo ξ ν 0, .s ν 0]
  | 15 => [stepTo ξ ν 16, .s v2 0, stepTo ξ ν 36, .s v2 0]
  | 16 => [stepTo ξ ν 0, .s ν 0, stepTo ξ ν 20, .s ν 0]
  | 17 => [stepTo ξ ν 0, stepTo p2 ν 1, .s ν 0, .s ν 0]
  | 18 => [stepTo ξ ν 1024, stepTo ξ ν 2112]
  | 19 => [stepTo ξ ν 0, .s v2 0]
  | 20 => [stepTo ξ ν 16, .s ν 0, stepTo ξ ν 36, .s ν 0]
  | 21 => [stepTo ξ ν 0, stepTo p2 ν 64]
  | 22 => [stepTo ξ ν 16, stepTo ξ ν 33, .s ν 0, .s ν 0]
  | 23 => [stepTo ξ ν 0, stepTo p2 ν 1, stepTo p3 v4 4, .s v5 0]
  | 24 => [stepTo ξ ν 0, .s v2 0, stepTo p3 v4 4, .s v2 0]
  | 25 => [stepTo ξ ν 0, .s v2 0, stepTo p3 ν 4, .s v2 0]
  | 26 => [stepTo ξ ν 0, stepTo p2 ν 1, stepTo p3 ν 4, .s v4 0]
  | _ => []

def changeEdge (e : ℕ) : GalCert.Rule → GalCert.Rule
  | .s b _ => .s b e
  | .f t => .f { t with e := e }

/-- Subtracting a common distance offset leaves just 23 distinct tile profiles.
Each 10-bit entry gives a relative distance in 4 bits, the outgoing edge
leading back in 3 bits and its reverse edge in 3 bits. Index 7 selects an explicit predecessor for a boundary case. -/
def tileAt (x y : ℤ) (d0 d1 d2 d3 d4 d5 d6 : ℕ) (offset profile : ℕ)
    (other : List (List GalCert.Rule) := []) : List (GalCert.Base 16) :=
  let patterns : List ℕ := [621123713348905028779539213851490287162662863888, 575542537812816168052490219710347907121725889591, 916654712187018969457684548294140206070742782085, 624093895214115618856787671091678742644563018913, 920962939763432860630567947592271968345538037891, 914377245858700521407620745799364468507686340739, 481094218663183187147931953632693968077180653587, 779638956868858452142329677192454121086810118198, 621236610871659514013751262454448374768688186384, 779638935090786969301303218992903191897166894214, 916654712187018969457684548294140206071816704133, 624093895214115618856787671091714771442655724705, 829618956761678160430715811217238324421762091170, 575542603147031914946889839565663236156031294519, 829618956761823544742754899727632767190767372419, 622665253723400377536960982671698126639424766993, 575429161171348051833188344771393617663265626133, 481138820153580248394215025069239230715333202996, 575542603147031914946889726228867647284545870902, 914377267636626619936608115802115605282274200708, 914377245858700521407620745799364468508760262787, 481094218663183187147931953632693968077180653619, 575429161171348051833188344771393617663265626229]
  let word := patterns.getD profile 0
  (List.finRange 16).map λ i ↦
    let edges := (adj i).map λ a ↦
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
def regsData : List (GalCert.Region 16) := [
  ⟨0, 0, 0, 0, 0, [(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0)], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    tileAt 0 0 33 4417 385 5 769 129 193 0 17 [[.f ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩]]⟩,
  ⟨1, -1, -1, 0, 0, [(1, -1, 0), (-1, 1, 0), (-1, -1, 2)], -1, -1, 2, 2, 0, 0, 0, 0, 9, 0, 0, 0,
    tileAt (-1) (-1) 2 5126 419 2 4198741 1704329 14 7 18⟩,
  ⟨0, 0, 0, 0, 0, [(1, 2, 0), (-1, -2, 0), (2, -1, 1), (-2, 1, -5)], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    tileAt 2 (-1) 4577 449 2497 5 2177 513 4225 7 7⟩,
  ⟨1, 4, -2, 0, 0, [(1, 2, 0), (-1, -2, 0), (2, -1, 10)], 2, -1, 10, 10, 0, 0, 0, 0, 18, 0, 0, 0,
    tileAt 4 (-2) 10726 4547 6595 2 27396615 547 19268167 16 7 ++
    tileAt 6 (-3) 4594 452 2500 34 2595 4643 611 25 7⟩,
  ⟨0, 0, 0, 0, 0, [(0, 1, 0), (0, -1, 0), (1, 0, 1), (-1, 0, -4)], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    tileAt 1 0 385 1 449 5 193 37 641 1 19 ++
    tileAt 2 0 449 5 65 37 641 69 673 3 20 ++
    tileAt 3 0 65 37 513 69 673 101 2721 5 5 ++
    tileAt 4 0 513 69 2561 101 2721 161 4769 7 5⟩,
  ⟨1, 3, 0, 0, 0, [(0, 1, 0), (0, -1, 0), (1, 0, 5)], 1, 0, 5, 3, 0, 0, 0, 0, 6, 0, 0, 0,
    tileAt 5 0 19139079 268435 579 2 4771 34 676 9 5 ++
    tileAt 6 0 579 2 2627 34 676 66 2724 11 5 ++
    tileAt 7 0 2627 34 4675 66 2724 2 4772 13 5⟩,
  ⟨0, 0, 0, 0, 0, [(-1, 1, 0), (1, -1, 0), (1, 1, 1), (-1, -1, -2)], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    tileAt 1 1 1 769 129 5 801 641 225 4 12⟩,
  ⟨1, 1, 1, 0, 0, [(-1, 1, 0), (1, -1, 0), (1, 1, 4)], 1, 1, 4, 2, 0, 0, 0, 0, 9, 0, 0, 0,
    tileAt 2 2 206 803 2884233 2 804 707 2 13 12⟩,
  ⟨0, 0, 0, 0, 0, [(-1, -2, 0), (1, 2, 0), (-2, 1, 1), (2, -1, -5)], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    tileAt (-2) 1 321 897 2369 5 4929 6977 7009 7 8⟩,
  ⟨1, -4, 2, 0, 0, [(-1, -2, 0), (1, 2, 0), (-2, 1, 10)], -2, 1, 10, 10, 0, 0, 0, 0, 18, 0, 0, 0,
    tileAt (-6) 3 9187 931 11235 2 4932 6980 7026 25 8 ++
    tileAt (-4) 2 4066249 2979 29234119 34 835 2883 870 16 8⟩,
  ⟨0, 0, 0, 0, 0, [(0, -1, 0), (0, 1, 0), (-1, 0, 1), (1, 0, -3)], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    tileAt (-3) 0 1025 4449 3073 5 897 37 257 6 6 ++
    tileAt (-2) 0 3073 5 5121 37 257 69 6977 4 6 ++
    tileAt (-1) 0 5121 37 33 69 6977 1 769 2 21⟩,
  ⟨1, -3, 0, 0, 0, [(0, -1, 0), (0, 1, 0), (-1, 0, 4)], -1, 0, 4, 3, 0, 0, 0, 0, 6, 0, 0, 0,
    tileAt (-6) 0 1028 66 3076 2 963 34 3011 12 6 ++
    tileAt (-5) 0 3076 2 5124 34 3011 66 5059 10 6 ++
    tileAt (-4) 0 5124 34 1027 66 5059 334 3933065 8 6⟩,
  ⟨0, 0, 0, 0, 0, [(-2, -4, 1), (1, -1, 1), (2, 4, -4), (-1, 1, -1)], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    tileAt 0 (-1) 417 33 481 5 1 449 129 6 13⟩,
  ⟨1, -1, -1, 0, 0, [(-2, -4, 5), (1, -1, 1), (-1, 1, -1)], -2, -4, 5, 6, 0, 0, 0, 0, 9, 0, 0, 0,
    tileAt (-1) (-2) 2 36 484 2 35 483 398 15 13⟩,
  ⟨1, 4, -2, 0, 0, [(1, -1, 2), (-2, -4, 1), (2, 4, -4)], 1, -1, 2, 6, 0, 0, 0, 0, 18, 0, 0, 0,
    tileAt 1 (-1) 486 393619 4582 2 2228361 8781895 2230409 6 1 ++
    tileAt 2 (-2) 2534 4582 6630 34 8781895 66 19005959 15 1 ++
    tileAt 3 (-2) 6630 34 10726 66 19005959 99 27396615 15 1 ++
    tileAt 4 (-3) 8678 10726 498 98 99 2 547 24 1⟩,
  ⟨2, -1, -1, 4, -2, [(-2, -4, 5), (1, -1, 2)], -2, -4, 5, 6, 1, -1, 2, 6, 9, 18, 2, 1,
    tileAt 0 (-2) 0 524714 64 0 139168711063 64 464 15 1 ++
    tileAt 1 (-3) 32 64 96 32 64 96 2512 24 1 ++
    tileAt 1 (-2) 64 0 32 64 464 2512 562298968 15 1 ++
    tileAt 2 (-3) 96 32 160 96 2512 160 397768 24 1 ++
    tileAt 3 (-4) 128 160 0 128 160 0 530888 33 1 ++
    tileAt 3 (-3) 160 96 128 160 397768 530888 655464 24 1⟩,
  ⟨0, 0, 0, 0, 0, [(0, -3, 1), (2, 4, 1), (0, 3, -3), (-2, -4, -4)], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    tileAt 3 (-1) 2497 65 4545 5 4225 37 6273 8 9 ++
    tileAt 4 (-1) 4545 5 97 37 6273 577 161 10 10⟩,
  ⟨1, 4, -2, 0, 0, [(0, -3, 4), (2, 4, 1), (-2, -4, -4)], 0, -3, 4, 6, 0, 0, 0, 0, 18, 0, 0, 0,
    tileAt 5 (-2) 6595 99 452 2 19268167 34 36047431 17 9 ++
    tileAt 6 (-2) 452 2 2147 34 36047431 611 44438087 19 10 ++
    tileAt 7 (-3) 2500 2147 4548 66 611 98 2659 26 9 ++
    tileAt 8 (-3) 4548 66 100 98 2659 4707 6755 28 10⟩,
  ⟨1, 3, 0, 0, 0, [(2, 4, 5), (0, -3, 1), (0, 3, -3)], 2, 4, 5, 6, 0, 0, 0, 0, 6, 0, 0, 0,
    tileAt 5 (-1) 2490485 264723 10879531 2 163 34 2211 12 2 ++
    tileAt 6 (-1) 10879531 2 27658795 34 2211 66 4259 14 2 ++
    tileAt 7 (-1) 27658795 34 614 66 4259 2 164 16 2⟩,
  ⟨2, 4, -2, 3, 0, [(0, -3, 4), (2, 4, 5)], 0, -3, 4, 6, 2, 4, 5, 6, 18, 6, 1, 3,
    tileAt 7 (-2) 264298 395818 528938 0 660040 32 262735 21 2 ++
    tileAt 8 (-2) 528938 0 662058 32 262735 96 526927 23 2 ++
    tileAt 9 (-3) 118 662058 131628 64 96 128 0 30 2 ++
    tileAt 9 (-2) 662058 32 64 96 526927 0 660047 25 2 ++
    tileAt 10 (-3) 131628 64 395820 128 0 160 32 32 2 ++
    tileAt 11 (-3) 395820 128 0 160 32 64 96 34 2⟩,
  ⟨0, 0, 0, 0, 0, [(1, -1, 1), (0, 3, 1), (-1, 1, -1), (0, -3, -3)], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    tileAt 2 1 129 193 2177 5 225 673 705 5 14⟩,
  ⟨1, 3, 0, 0, 0, [(1, -1, 2), (0, 3, 1), (0, -3, -3)], 1, -1, 2, 3, 0, 0, 0, 0, 6, 0, 0, 0,
    tileAt 3 1 657543 262803 9048199 2 19792583 34 739 7 4 ++
    tileAt 4 1 9048199 2 17438855 34 739 66 2787 9 4 ++
    tileAt 5 1 17438855 34 163 66 2787 2 4835 11 4⟩,
  ⟨1, 1, 1, 0, 0, [(0, 3, 4), (1, -1, 1), (-1, 1, -1)], 0, 3, 4, 3, 0, 0, 0, 0, 9, 0, 0, 0,
    tileAt 3 2 654 227 3015349 2 228 742 2 14 14⟩,
  ⟨2, 3, 0, 1, 1, [(1, -1, 2), (0, 3, 4)], 1, -1, 2, 3, 0, 3, 4, 3, 6, 9, 3, 2,
    tileAt 4 2 685 262856 2733 0 262863 32 0 16 4 ++
    tileAt 5 2 2733 0 4781 32 0 64 32 18 4 ++
    tileAt 6 2 4781 32 694 64 32 0 64 20 4⟩,
  ⟨0, 0, 0, 0, 0, [(2, 4, 1), (-1, 1, 1), (-2, -4, -4), (1, -1, -1)], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    tileAt 0 1 4417 6977 1 5 11105 193 801 4 11⟩,
  ⟨1, 1, 1, 0, 0, [(2, 4, 5), (-1, 1, 1), (1, -1, -1)], 2, 4, 5, 6, 0, 0, 0, 0, 9, 0, 0, 0,
    tileAt 1 2 782 11107 917705 2 11108 227 2 13 3⟩,
  ⟨1, -4, 2, 0, 0, [(-1, 1, 2), (2, 4, 1), (-2, -4, -4)], -1, 1, 2, 6, 0, 0, 0, 0, 18, 0, 0, 0,
    tileAt (-4) 3 2979 98 2339 2 11122 870 2918 22 11 ++
    tileAt (-3) 2 29234119 2339 3801993 34 870 66 4966 14 15 ++
    tileAt (-2) 2 3801993 34 1179913 66 4966 7014 9062 13 11 ++
    tileAt (-1) 1 46008647 1179913 12194119 98 7014 782 11110 5 15⟩,
  ⟨2, 1, 1, -4, 2, [(2, 4, 5), (-1, 1, 2)], 2, 4, 5, 6, -1, 1, 2, 6, 9, 18, 2, 1,
    tileAt (-3) 3 2344 131912 265032 0 32 64 0 22 3 ++
    tileAt (-3) 4 131912 160 0 32 160 0 32 31 3 ++
    tileAt (-2) 3 265032 0 529224 64 0 128 64 22 3 ++
    tileAt (-1) 2 75890969 529224 662344 96 128 160 96 13 3 ++
    tileAt (-1) 3 529224 64 96 128 64 96 128 22 3 ++
    tileAt 0 2 662344 96 758252314 160 96 131882 160 13 3⟩,
  ⟨0, 0, 0, 0, 0, [(0, 3, 1), (-2, -4, 1), (0, -3, -3), (2, 4, -2)], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    tileAt (-3) 1 4449 5057 321 5 2881 257 4929 9 0⟩,
  ⟨1, -4, 2, 0, 0, [(0, 3, 4), (-2, -4, 1), (2, 4, -2)], 0, 3, 4, 6, 0, 0, 0, 0, 18, 0, 0, 0,
    tileAt (-7) 3 5091 7139 9187 2 2884 291 4932 27 0 ++
    tileAt (-5) 2 4064201 11235 4066249 34 6980 2339 835 18 0⟩,
  ⟨1, -3, 0, 0, 0, [(-2, -4, 3), (0, 3, 1), (0, -3, -3)], -2, -4, 3, 6, 0, 0, 0, 0, 6, 0, 0, 0,
    tileAt (-6) 1 4452 66 355 2 11238 34 20843435 15 0 ++
    tileAt (-5) 1 355 2 2403 34 20843435 66 37620011 13 0 ++
    tileAt (-4) 1 2403 34 4451 66 37620011 910 46009163 11 0⟩,
  ⟨2, -4, 2, -3, 0, [(0, 3, 4), (-2, -4, 3)], 0, 3, 4, 6, -2, -4, 3, 6, 18, 6, 1, 3,
    tileAt (-10) 3 64 96 128 0 160 32 265132 33 0 ++
    tileAt (-9) 3 128 0 160 32 265132 96 526636 31 0 ++
    tileAt (-8) 2 980 160 3028 64 96 128 941 24 0 ++
    tileAt (-8) 3 160 32 64 96 526636 941 658252 29 0 ++
    tileAt (-7) 2 3028 64 398287 128 941 160 131370 22 0 ++
    tileAt (-6) 2 398287 128 976 160 131370 265130 6998 20 0⟩,
  ⟨2, -3, 0, -1, -1, [(-1, 1, 1), (0, -3, 1)], -1, 1, 1, 3, 0, -3, 1, 3, 6, 9, 3, 2,
    tileAt (-4) (-1) 0 64 32 0 4461 32 1442129 13 16 ++
    tileAt (-3) (-1) 32 0 64 32 1442129 64 1444177 11 16 ++
    tileAt (-2) (-1) 64 32 52 64 1444177 48 1446225 9 22 [[.f ⟨1, 5, 0, 0, 0, 0, 0, 0, 0⟩, .s 1 0, .f ⟨1, 5, 0, 1, 1, 0, 0, 0, 0⟩, .s 1 0]]⟩]

/- A separating combination takes one or two inequalities from the first region
and one from the second. The indices come first and missing weights are one. -/
def gap (i j : ℕ) (u : ℕ := 1) (v : ℕ := 1) : List (Bool × ℕ × ℕ) :=
  [(false, i, u), (true, j, v)]

def wedge (i j k : ℕ) (u : ℕ := 1) (v : ℕ := 1) (w : ℕ := 1) : List (Bool × ℕ × ℕ) :=
  [(false, i, u), (false, j, v), (true, k, w)]

/- Row i contains only the certificates separating i from regions j < i.
   For the reverse ordering, swap the hypotheses in no_two_zones. -/
set_option maxRecDepth 100000 in
def certsData : List (List (List (Bool × ℕ × ℕ))) :=
  -- Each pair of regions selects one of these separating inequalities.
  -- Row r holds r indices of 6 bits each, starting with column 0 at the low end.
  let choices : List (List (Bool × ℕ × ℕ)) := [gap 1 0, gap 0 0, gap 0 1, gap 0 2, gap 1 1, wedge 0 1 0 2 1 2, gap 0 0 1 2, gap 0 1 1 2, gap 1 0 1 2, gap 1 1 1 2, wedge 0 1 1 2 1 2, gap 0 0 1 3, gap 0 1 1 3, wedge 0 1 0 1 2 6, wedge 0 1 1 1 2 6, gap 1 0 1 3, gap 1 1 1 3, gap 0 3, gap 2 2, gap 2 0, wedge 0 1 0 1 2 2, wedge 0 1 1, wedge 0 1 0, wedge 0 1 0 2 2, gap 2 1, wedge 0 2 1 2, wedge 0 1 1 1 2 2, wedge 0 2 2 3 1 5, wedge 0 2 2, wedge 0 1 1 2 2, gap 2 3, gap 1 2, wedge 0 2 1 1 3 2, wedge 0 2 1 1 1 2, wedge 0 2 2 1 2 5, wedge 0 2 0 2, wedge 0 1 0 2 1 6, wedge 0 1 1 2 1 6, gap 1 3 1 3, gap 0 3 1 3, wedge 0 1 2 1 2 6, gap 0 2 1 3, wedge 0 1 3 1 2 6, wedge 0 2 1 1 2 5, wedge 0 2 3 1 1 2, wedge 0 2 0 1 2 5, wedge 1 2 0 1 3 5, wedge 1 2 0, gap 1 2 1 3, gap 3 0, wedge 0 2 2 1 1 2, wedge 0 1 2 2 1 6, wedge 0 1 3 2 1 6]
  let rows : List ℕ := [0, 50, 1771, 124651, 6657816, 509974296, 35995649196, 2097579951276, 120639764114349, 8564889065434029, 457521926241139667, 35045167064446548947, 1049286640320812441896, 15216386088929748082984, 989747535805702719176883, 67412830829604506237952296, 77372151880499194239423145, 237761859694673511974871274153, 16559962899299729221369831650992, 1130982097263275299647034130469545, 1298104299769161311977302958362790, 3988982090603931908579388513108447398, 277830074523504572182690556486274601255, 18974730937932923269991713752834186236070, 21778576212288888717353424454303761592362, 66924014090912600527073190881078982706229290, 4661215171576840576205424374684004346249908340, 318343159487519966076524844378118494396058726442, 365383875990035244565132488604202078819806380391, 1122798634676434894327053002623188205374960750854503, 78202213756023010941858742715355293653538081445799206, 5340911948839257925736692464585301313214363699874136423, 6130119303925881035755891635323815017369814025507528816]
  rows.zipIdx.map λ p ↦ (lr p.2).map λ k ↦
    choices.getD ((p.1 >>> (6 * k)) % 64) []

def cfg : GalCert.Cfg 16 := ⟨adj, (0, 0, 14), 18, regsData, certsData, 0, 14⟩

/- Split the checks for large regions into blocks of 48 entries. -/
lemma chunks (r : ℕ)
    (h : lr (cfg.rg r).bv.length = (lrs 0 48) ++ (lrs 48 48))
    (h0 : (lrs 0 48).all (cfg.bOk r) = true)
    (γ : (lrs 48 48).all (cfg.bOk r) = true)
    : (lr (cfg.rg r).bv.length).all (cfg.bOk r) = true := by
  rw [h]
  simp only [List.all_append, h0, γ, Bool.and_true]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma hc : cfg.ck = true := by
  have both : ∀ r < 33, cfg.regOk r = true ∧ cfg.certRow r = true := by
    intro r ι
    interval_cases r <;> rw [GalCert.Cfg.regOk, bAnd] <;>
      refine ⟨⟨by decide +kernel, ?_⟩, by decide +kernel⟩
    all_goals first | (refine chunks _ ?_  ?_  ?_ <;> decide +kernel) | decide +kernel
  exact GalCert.Cfg.check_of_parts cfg (by decide +kernel)
    (λ r ι ↦ (both r ι).1) (λ r ι ↦ (both r ι).2)

set_option maxHeartbeats 0 in
lemma hV : cfg.vbound 51 = true := by decide +kernel

lemma hball : ∀ n, ball n = GalCert.ball cfg.adj cfg.x0 n
  | 0 => rfl
  | n + 1 => by rw [ball, GalCert.ball, hball n]; rfl

lemma ha (n : ℕ) (hn : 1 ≤ n) : a n = (cfg.A n : ℤ) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [a, hball, hball]
  exact GalCert.Cfg.card_step hc k

set_option maxRecDepth 100000 in
def Avals : List ℕ :=
  [1, 6, 10, 12, 18, 22, 30, 30, 38, 44, 50, 54] ++
  ([54, 62, 66, 68, 74, 82, 88, 94, 98, 92, 106, 110] ++
  ([106, 118, 126, 132, 138, 142, 130, 150, 154, 144, 162, 170] ++
  ([176, 182, 186, 168, 194, 198, 182, 206, 214, 220, 226, 230] ++
  ([206, 238, 242, 220, 250, 258, 264, 270, 274, 244, 282, 286] ++
  ([258, 294, 302, 308, 314, 318, 282, 326, 330, 296, 338, 346] ++
  ([352, 358, 362, 320, 370, 374, 334, 382, 390, 396, 402, 406] ++
  ([358, 414, 418, 372, 426, 434, 440, 446, 450, 396, 458, 462] ++
  ([410, 470, 478, 484, 490, 494, 434, 502, 506, 448, 514, 522] ++
  ([528, 534])))))))))

open GalCert.Cfg in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma hAv : (lr 110).map cfg.Af = Avals := by
  rw [List.range_eq_range', Avals]
  refine rmap_app cfg.Af 0 12 98 ?_ ?_
  · decide +kernel
  refine rmap_app cfg.Af 12 12 86 ?_ ?_
  · decide +kernel
  refine rmap_app cfg.Af 24 12 74 ?_ ?_
  · decide +kernel
  refine rmap_app cfg.Af 36 12 62 ?_ ?_
  · decide +kernel
  refine rmap_app cfg.Af 48 12 50 ?_ ?_
  · decide +kernel
  refine rmap_app cfg.Af 60 12 38 ?_ ?_
  · decide +kernel
  refine rmap_app cfg.Af 72 12 26 ?_ ?_
  · decide +kernel
  refine rmap_app cfg.Af 84 12 14 ?_ ?_
  · decide +kernel
  refine rmap_app cfg.Af 96 12 2 ?_ ?_
  · decide +kernel
  decide +kernel

set_option maxHeartbeats 0 in
lemma hrec : ∀ k, (([(1, 22), (-2, 13), (1, 4)] : List (ℤ × ℕ)).map λ p ↦ p.1 * (cfg.A (k + p.2) : ℤ)).sum = 0 :=
  GalCert.Cfg.lin_zero hc hV _ (by decide)
    (GalCert.Cfg.window_of_list hAv _ _ (by decide +kernel) (by decide +kernel))

set_option maxHeartbeats 0 in
lemma hgfw : ∀ n < 51 + 2 * cfg.L, ((GalCert.csOf [1, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 1] 22).map λ p ↦ p.1 * (cfg.A (n + p.2) : ℤ)).sum = 0 :=
  GalCert.Cfg.window_of_list hAv _ _ (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
lemma hsmall : ∀ n < 22, GalCert.conv a [1, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 1] n = ([1, 6, 10, 12, 18, 22, 30, 30, 38, 42, 38, 34, 30, 26, 22, 8, 14, 6, 1, 0, 0, -4] : List ℤ).getD n 0 := by
  have e : a = λ n ↦ if n = 0 then 1 else if n < 110 then (Avals.getD n 0 : ℤ) else (cfg.A n : ℤ) := by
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

end P315129

open PowerSeries OMA.S_oeis_a315129 in
theorem OMA.solution : type_of% @OMA.S_oeis_a315129.main := by
  refine ⟨?_, ?_⟩
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 22 := ⟨n - 22, by omega⟩
    have h := P315129.hrec k
    simp only [lCons, List.map_nil, sumC, List.sum_nil] at h
    simp (disch := omega) only [Nat.add_sub_assoc, Nat.reduceSub, P315129.ha]
    linarith
  · have hD : (X^18 - 2*X^9 + 1 : PowerSeries ℤ) = GalCert.polyOf [1, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 1] := by
      simp only [GalCert.polyOf, map_neg, map_one, map_zero, map_ofNat, map_intCast]; ring
    have hP : (-4*X^21 + X^18 + 6*X^17 + 14*X^16 + 8*X^15 + 22*X^14 + 26*X^13 + 30*X^12 + 34*X^11 + 38*X^10 + 42*X^9 + 38*X^8 + 30*X^7 + 30*X^6 + 22*X^5 + 18*X^4 + 12*X^3 + 10*X^2 + 6*X + 1 : PowerSeries ℤ) = GalCert.polyOf [1, 6, 10, 12, 18, 22, 30, 30, 38, 42, 38, 34, 30, 26, 22, 8, 14, 6, 1, 0, 0, -4] := by
      simp only [GalCert.polyOf, map_neg, map_one, map_zero, map_ofNat, map_intCast]; ring
    rw [hD, hP]
    exact GalCert.Cfg.gf_from P315129.hc P315129.hV a P315129.ha _ _ 22 (by decide) (by decide) P315129.hgfw P315129.hsmall
