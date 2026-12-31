import OMAStatements.S_oeis_a312933
import Mathlib

/-!
Proof of the conjectured recurrence and generating function for A312933.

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
  kind : ℕ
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
  bases : List (Base m)

structure Cfg (m : ℕ) where
  adj : Fin m → List (ℤ × ℤ × Fin m)
  x0 : ℤ × ℤ × Fin m
  L : ℕ
  regs : List (Region m)
  certs : List (List (List (Bool × ℕ × ℕ)))
  r0 : ℕ
  b0 : ℕ

variable {m : ℕ} [NeZero m]

def Base.dflt : Base m := ⟨0, 0, 0, 0, [], []⟩
def Region.dflt : Region m := ⟨0, 0, 0, 0, 0, [], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, []⟩
def edflt : ℤ × ℤ × Fin m := (0, 0, 0)

def nbrs (adj : Fin m → List (ℤ × ℤ × Fin m)) (v : ℤ × ℤ × Fin m) : Finset (ℤ × ℤ × Fin m) :=
  ((adj v.2.2).map (fun d => (v.1 + d.1, v.2.1 + d.2.1, d.2.2))).toFinset

def ball (adj : Fin m → List (ℤ × ℤ × Fin m)) (x0 : ℤ × ℤ × Fin m) : ℕ → Finset (ℤ × ℤ × Fin m)
  | 0 => {x0}
  | n + 1 => ball adj x0 n ∪ (ball adj x0 n).biUnion (nbrs adj)

def sh (p d : ℤ × ℤ × Fin m) : ℤ × ℤ × Fin m := (p.1 + d.1, p.2.1 + d.2.1, d.2.2)

namespace Cfg
variable (C : Cfg m)

def reg (r : ℕ) : Region m := C.regs.getD r Region.dflt
def bas (r b : ℕ) : Base m := (C.reg r).bases.getD b Base.dflt

def dec (r b k j : ℕ) : ℤ × ℤ × Fin m :=
  ((C.bas r b).x + (k : ℤ) * (C.reg r).Tx + (j : ℤ) * (C.reg r).Ux,
   (C.bas r b).y + (k : ℤ) * (C.reg r).Ty + (j : ℤ) * (C.reg r).Uy, (C.bas r b).i)

def val (r b k j : ℕ) : ℕ := (C.bas r b).v + (C.reg r).lT * k + (C.reg r).lU * j

def Valid (r b k j : ℕ) : Prop :=
  r < C.regs.length ∧ b < (C.reg r).bases.length ∧ (1 ≤ (C.reg r).kind ∨ k = 0) ∧
    (2 ≤ (C.reg r).kind ∨ j = 0)

def ncases (kind : ℕ) : ℕ := if kind = 0 then 1 else if kind = 1 then 2 else 4

/-- Closure/Lipschitz rule check for source base `B` in region `R`, edge `d`, case `(kk, jj)`. -/
def okOut (R : Region m) (B : Base m) (d : ℤ × ℤ × Fin m) (kk jj : ℕ) (t : Tgt) : Bool :=
  let R' := C.reg t.r
  let B' := C.bas t.r t.b
  decide (t.r < C.regs.length) && decide (t.b < R'.bases.length) &&
  (decide (1 ≤ R'.kind) || (t.ka == 0 && t.kb == 0 && t.kc == 0)) &&
  (decide (2 ≤ R'.kind) || (t.ja == 0 && t.jb == 0 && t.jc == 0)) &&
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
  let R' := C.reg t.r
  let B' := C.bas t.r t.b
  let d := (C.adj B'.i).getD t.e edflt
  decide (t.r < C.regs.length) && decide (t.b < R'.bases.length) &&
  decide (t.e < (C.adj B'.i).length) &&
  (decide (1 ≤ R'.kind) || (t.ka == 0 && t.kb == 0 && t.kc == 0)) &&
  (decide (2 ≤ R'.kind) || (t.ja == 0 && t.jb == 0 && t.jc == 0)) &&
  decide ((t.ka : ℤ) * R'.Tx + (t.ja : ℤ) * R'.Ux = (kk : ℤ) * R.Tx) &&
  decide ((t.kb : ℤ) * R'.Tx + (t.jb : ℤ) * R'.Ux = (jj : ℤ) * R.Ux) &&
  decide (B'.x + (t.kc : ℤ) * R'.Tx + (t.jc : ℤ) * R'.Ux + d.1 = B.x + (kk : ℤ) * R.Tx + (jj : ℤ) * R.Ux) &&
  decide ((t.ka : ℤ) * R'.Ty + (t.ja : ℤ) * R'.Uy = (kk : ℤ) * R.Ty) &&
  decide ((t.kb : ℤ) * R'.Ty + (t.jb : ℤ) * R'.Uy = (jj : ℤ) * R.Uy) &&
  decide (B'.y + (t.kc : ℤ) * R'.Ty + (t.jc : ℤ) * R'.Uy + d.2.1 = B.y + (kk : ℤ) * R.Ty + (jj : ℤ) * R.Uy) &&
  decide (d.2.2 = B.i) &&
  decide (R'.lT * t.ka + R'.lU * t.ja = R.lT * kk) && decide (R'.lT * t.kb + R'.lU * t.jb = R.lU * jj) &&
  decide (B'.v + R'.lT * t.kc + R'.lU * t.jc + 1 = B.v + R.lT * kk + R.lU * jj)

def tst (f : ℤ × ℤ × ℤ) (x y : ℤ) : Prop := f.2.2 ≤ f.1 * x + f.2.1 * y

/-- Zone membership of a base, and invariance of the zone under the region's translations. -/
def okZone (R : Region m) (B : Base m) : Bool :=
  R.tests.all (fun f => decide (f.2.2 ≤ f.1 * B.x + f.2.1 * B.y) &&
    (decide (R.kind = 0) || decide (0 ≤ f.1 * R.Tx + f.2.1 * R.Ty)) &&
    (decide (R.kind ≤ 1) || decide (0 ≤ f.1 * R.Ux + f.2.1 * R.Uy)))

def okCoord (R : Region m) (B : Base m) : Bool :=
  (decide (R.kind = 0) ||
    (decide (R.pc ≤ R.px * B.x + R.py * B.y) && decide (R.px * B.x + R.py * B.y < R.pc + R.pM))) &&
  (decide (R.kind ≤ 1) ||
    (decide (R.qc ≤ R.qx * B.x + R.qy * B.y) && decide (R.qx * B.x + R.qy * B.y < R.qc + R.qM)))

def okRegCoord (R : Region m) : Bool :=
  (decide (R.kind = 0) || (decide (0 < R.pM) && decide (R.px * R.Tx + R.py * R.Ty = R.pM))) &&
  (decide (R.kind ≤ 1) || (decide (R.px * R.Ux + R.py * R.Uy = 0) && decide (0 < R.qM) &&
    decide (R.qx * R.Ux + R.qy * R.Uy = R.qM) && decide (R.qx * R.Tx + R.qy * R.Ty = 0)))

/-- Step costs: a `T` step costs `lT`, a `U` step costs `lU`; `al` `T` steps and `be` `U` steps both cost
`al * lT`, which divides the global period `L`. -/
def okCost (L : ℕ) (R : Region m) : Bool :=
  (decide (R.kind = 0) || (decide (0 < R.lT) && decide (L % R.lT = 0))) &&
  (decide (R.kind ≤ 1) || (decide (0 < R.lU) && decide (0 < R.al) && decide (0 < R.be) &&
    decide (R.al * R.lT = R.be * R.lU) && decide (L % (R.al * R.lT) = 0)))

/-- Offsets `(kc, jc)` with `kc T + jc U = (dx, dy)` in region `R`, read off by the coordinate functionals. -/
def offs (R : Region m) (dx dy : ℤ) : ℕ × ℕ :=
  (if R.kind = 0 then 0 else ((R.px * dx + R.py * dy) / R.pM).toNat,
   if R.kind ≤ 1 then 0 else ((R.qx * dx + R.qy * dy) / R.qM).toNat)

def expOut (r : ℕ) (R : Region m) (B : Base m) (d : ℤ × ℤ × Fin m) (kk jj : ℕ) : Rule → Tgt
  | .f t => t
  | .s b e =>
    let B' := R.bases.getD b Base.dflt
    let o := offs R (B.x + d.1 + (kk : ℤ) * R.Tx + (jj : ℤ) * R.Ux - B'.x)
      (B.y + d.2.1 + (kk : ℤ) * R.Ty + (jj : ℤ) * R.Uy - B'.y)
    ⟨r, b, kk, 0, o.1, 0, jj, o.2, e⟩

def expPred (r : ℕ) (R : Region m) (B : Base m) (kk jj : ℕ) : Rule → Tgt
  | .f t => t
  | .s b e =>
    let B' := R.bases.getD b Base.dflt
    let d := (C.adj B'.i).getD e edflt
    let o := offs R (B.x + (kk : ℤ) * R.Tx + (jj : ℤ) * R.Ux - B'.x - d.1)
      (B.y + (kk : ℤ) * R.Ty + (jj : ℤ) * R.Uy - B'.y - d.2.1)
    ⟨r, b, kk, 0, o.1, 0, jj, o.2, e⟩

def ci (k j : ℕ) : ℕ := (if k = 0 then 0 else 1) + (if j = 0 then 0 else 2)
def kkOf (c : ℕ) : ℕ := c % 2
def jjOf (c : ℕ) : ℕ := c / 2

def okBase (r b : ℕ) : Bool :=
  let R := C.reg r
  let B := C.bas r b
  okZone R B && okCoord R B && decide (R.kind ≤ 2) &&
  (!decide (B.v = 0) || decide (C.dec r b 0 0 = C.x0)) &&
  (List.range (C.adj B.i).length).all (fun e => (List.range (ncases R.kind)).all (fun c =>
    C.okOut R B ((C.adj B.i).getD e edflt) (kkOf c) (jjOf c)
      (expOut r R B ((C.adj B.i).getD e edflt) (kkOf c) (jjOf c) ((B.out.getD e []).getD c (.f Tgt.dflt))))) &&
  (List.range (ncases R.kind)).all (fun c =>
    (decide (kkOf c = 0 ∧ jjOf c = 0 ∧ B.v = 0)) ||
      C.okPred R B (kkOf c) (jjOf c) (C.expPred r R B (kkOf c) (jjOf c) (B.pred.getD c (.f Tgt.dflt)))) &&
  (List.range R.bases.length).all (fun b2 =>
    decide (b2 = b) || !(decide ((C.bas r b2).x = B.x ∧ (C.bas r b2).y = B.y ∧ (C.bas r b2).i = B.i)))

def testOf (r : ℕ) (s : Bool) (r2 idx : ℕ) : ℤ × ℤ × ℤ :=
  (C.reg (if s then r2 else r)).tests.getD idx (0, 0, 0)

def okCert (r1 r2 : ℕ) (l : List (Bool × ℕ × ℕ)) : Bool :=
  decide ((l.map (fun t => (t.2.2 : ℤ) * (C.testOf r1 t.1 r2 t.2.1).1)).sum = 0) &&
  decide ((l.map (fun t => (t.2.2 : ℤ) * (C.testOf r1 t.1 r2 t.2.1).2.1)).sum = 0) &&
  decide (0 < (l.map (fun t => (t.2.2 : ℤ) * (C.testOf r1 t.1 r2 t.2.1).2.2)).sum)

def hasCert (r1 r2 : ℕ) : Bool :=
  C.okCert r1 r2 ((C.certs.getD r1 []).getD r2 [])

def check : Bool :=
  decide (0 < C.L) &&
  decide (C.r0 < C.regs.length) && decide (C.b0 < (C.reg C.r0).bases.length) &&
  decide ((C.bas C.r0 C.b0).v = 0) && decide (C.dec C.r0 C.b0 0 0 = C.x0) &&
  (List.range C.regs.length).all (fun r => okRegCoord (C.reg r) && okCost C.L (C.reg r) &&
    (List.range (C.reg r).bases.length).all (fun b => C.okBase r b)) &&
  (List.range C.regs.length).all (fun r1 => (List.range C.regs.length).all (fun r2 =>
    decide (r1 = r2) || C.hasCert r1 r2))

end Cfg
end GalCert
namespace GalCert
namespace Cfg
variable {m : ℕ} [NeZero m] (C : Cfg m)

theorem all_range {p : ℕ → Bool} {n : ℕ} (h : (List.range n).all p = true) {i : ℕ} (hi : i < n) :
    p i = true := by
  rw [List.all_eq_true] at h
  exact h i (List.mem_range.mpr hi)

theorem kk_ci (k j : ℕ) : kkOf (ci k j) = if k = 0 then 0 else 1 := by
  unfold kkOf ci; split_ifs <;> simp_all

theorem jj_ci (k j : ℕ) : jjOf (ci k j) = if j = 0 then 0 else 1 := by
  unfold jjOf ci; split_ifs <;> simp_all

theorem ci_lt {K k j : ℕ} (hK : K ≤ 2) (h1 : 1 ≤ K ∨ k = 0) (h2 : 2 ≤ K ∨ j = 0) :
    ci k j < ncases K := by
  unfold ci ncases; split_ifs <;> omega

theorem kk_eq (k : ℕ) : ((k : ℤ)) = ((if k = 0 then 0 else 1 : ℕ) : ℤ) * ((k - 1 : ℕ) : ℤ) +
    ((if k = 0 then 0 else 1 : ℕ) : ℤ) := by
  split_ifs with h
  · simp [h]
  · have : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr h
    push_cast [Nat.cast_sub this]; ring

theorem kk_eqN (k : ℕ) : k = (if k = 0 then 0 else 1) * (k - 1) + (if k = 0 then 0 else 1) := by
  split_ifs with h <;> omega

theorem aff_le {vB vB' a b a' b' ka kb kc ja jb jc kk jj K1 J1 : ℕ} (h1 : a' * ka + b' * ja ≤ a * kk)
    (h2 : a' * kb + b' * jb ≤ b * jj) (h3 : vB' + a' * kc + b' * jc ≤ vB + a * kk + b * jj + 1) :
    vB' + a' * (ka * K1 + kb * J1 + kc) + b' * (ja * K1 + jb * J1 + jc) ≤
      vB + a * (kk * K1 + kk) + b * (jj * J1 + jj) + 1 := by
  have e1 : vB' + a' * (ka * K1 + kb * J1 + kc) + b' * (ja * K1 + jb * J1 + jc) =
      (vB' + a' * kc + b' * jc) + K1 * (a' * ka + b' * ja) + J1 * (a' * kb + b' * jb) := by ring
  have e2 : vB + a * (kk * K1 + kk) + b * (jj * J1 + jj) + 1 =
      (vB + a * kk + b * jj + 1) + K1 * (a * kk) + J1 * (b * jj) := by ring
  rw [e1, e2]
  exact Nat.add_le_add (Nat.add_le_add h3 (Nat.mul_le_mul_left _ h1)) (Nat.mul_le_mul_left _ h2)

theorem aff_eq {vB vB' a b a' b' ka kb kc ja jb jc kk jj K1 J1 : ℕ} (h1 : a' * ka + b' * ja = a * kk)
    (h2 : a' * kb + b' * jb = b * jj) (h3 : vB' + a' * kc + b' * jc + 1 = vB + a * kk + b * jj) :
    vB' + a' * (ka * K1 + kb * J1 + kc) + b' * (ja * K1 + jb * J1 + jc) + 1 =
      vB + a * (kk * K1 + kk) + b * (jj * J1 + jj) := by
  have e1 : vB' + a' * (ka * K1 + kb * J1 + kc) + b' * (ja * K1 + jb * J1 + jc) + 1 =
      (vB' + a' * kc + b' * jc + 1) + K1 * (a' * ka + b' * ja) + J1 * (a' * kb + b' * jb) := by ring
  have e2 : vB + a * (kk * K1 + kk) + b * (jj * J1 + jj) =
      (vB + a * kk + b * jj) + K1 * (a * kk) + J1 * (b * jj) := by ring
  rw [e1, e2, h1, h2, h3]

structure Facts (C : Cfg m) : Prop where
  Lpos : 0 < C.L
  r0 : C.r0 < C.regs.length
  b0 : C.b0 < (C.reg C.r0).bases.length
  v0 : (C.bas C.r0 C.b0).v = 0
  d0 : C.dec C.r0 C.b0 0 0 = C.x0
  reg : ∀ r < C.regs.length, okRegCoord (C.reg r) = true
  cost : ∀ r < C.regs.length, okCost C.L (C.reg r) = true
  base : ∀ r < C.regs.length, ∀ b < (C.reg r).bases.length, C.okBase r b = true
  cert : ∀ r1 < C.regs.length, ∀ r2 < C.regs.length, r1 ≠ r2 → C.hasCert r1 r2 = true

theorem facts (hc : C.check = true) : Facts C := by
  unfold check at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hc
  refine ⟨h1, h2, h3, h4, h5, ?_, ?_, ?_, ?_⟩
  · intro r hr
    have := all_range h6 hr
    simp only [Bool.and_eq_true] at this
    exact this.1.1
  · intro r hr
    have := all_range h6 hr
    simp only [Bool.and_eq_true] at this
    exact this.1.2
  · intro r hr b hb
    have := all_range h6 hr
    simp only [Bool.and_eq_true] at this
    exact all_range this.2 hb
  · intro r1 h1' r2 h2' hne
    have := all_range (all_range h7 h1') h2'
    simp only [Bool.or_eq_true, decide_eq_true_eq] at this
    exact this.resolve_left hne

section
variable {C}

theorem okBase_parts {r b : ℕ} (h : C.okBase r b = true) :
    okZone (C.reg r) (C.bas r b) = true ∧ okCoord (C.reg r) (C.bas r b) = true ∧ (C.reg r).kind ≤ 2 ∧
    ((C.bas r b).v = 0 → C.dec r b 0 0 = C.x0) ∧
    (∀ e < (C.adj (C.bas r b).i).length, ∀ c < ncases (C.reg r).kind,
      C.okOut (C.reg r) (C.bas r b) ((C.adj (C.bas r b).i).getD e edflt) (kkOf c) (jjOf c)
        (expOut r (C.reg r) (C.bas r b) ((C.adj (C.bas r b).i).getD e edflt) (kkOf c) (jjOf c)
          (((C.bas r b).out.getD e []).getD c (.f Tgt.dflt))) = true) ∧
    (∀ c < ncases (C.reg r).kind, (kkOf c = 0 ∧ jjOf c = 0 ∧ (C.bas r b).v = 0) ∨
      C.okPred (C.reg r) (C.bas r b) (kkOf c) (jjOf c)
        (C.expPred r (C.reg r) (C.bas r b) (kkOf c) (jjOf c) ((C.bas r b).pred.getD c (.f Tgt.dflt))) = true) ∧
    (∀ b2 < (C.reg r).bases.length, (C.bas r b2).x = (C.bas r b).x → (C.bas r b2).y = (C.bas r b).y →
      (C.bas r b2).i = (C.bas r b).i → b2 = b) := by
  unfold okBase at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨⟨⟨⟨hz, hco⟩, hk⟩, h0⟩, ho⟩, hp⟩, hd⟩ := h
  refine ⟨hz, hco, hk, ?_, ?_, ?_, ?_⟩
  · intro hv; rcases h0 with h0 | h0
    · exact absurd hv h0
    · exact h0
  · intro e he c hc
    exact all_range (all_range ho he) hc
  · intro c hc
    have := all_range hp hc
    simp only [Bool.or_eq_true, decide_eq_true_eq] at this
    exact this
  · intro b2 hb2 hx hy hi
    have := all_range hd hb2
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at this
    rcases this with h | h
    · exact h
    · exact absurd ⟨hx, hy, hi⟩ h

theorem out_sound (hc : C.check = true) {r b k j : ℕ} (hv : C.Valid r b k j) {e : ℕ}
    (he : e < (C.adj (C.bas r b).i).length) :
    ∃ r' b' k' j', C.Valid r' b' k' j' ∧
      C.dec r' b' k' j' = sh (C.dec r b k j) ((C.adj (C.bas r b).i).getD e edflt) ∧
      C.val r' b' k' j' ≤ C.val r b k j + 1 := by
  obtain ⟨hr, hb, hk1, hj1⟩ := hv
  have F := facts C hc
  obtain ⟨-, -, hK, -, ho, -, -⟩ := okBase_parts (F.base r hr b hb)
  have hci := ci_lt hK hk1 hj1
  have h := ho e he (ci k j) hci
  set t := expOut r (C.reg r) (C.bas r b) ((C.adj (C.bas r b).i).getD e edflt) (kkOf (ci k j))
    (jjOf (ci k j)) (((C.bas r b).out.getD e []).getD (ci k j) (.f Tgt.dflt))
  set d := (C.adj (C.bas r b).i).getD e edflt
  rw [kk_ci, jj_ci] at h
  unfold okOut at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hr', hb'⟩, hK1⟩, hK2⟩, ex1⟩, ex2⟩, ex3⟩, ey1⟩, ey2⟩, ey3⟩, hi⟩, hv1⟩, hv2⟩, hv3⟩ := h
  refine ⟨t.r, t.b, t.ka * (k - 1) + t.kb * (j - 1) + t.kc, t.ja * (k - 1) + t.jb * (j - 1) + t.jc,
    ⟨hr', hb', ?_, ?_⟩, ?_, ?_⟩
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
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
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

theorem pred_sound (hc : C.check = true) {r b k j : ℕ} (hv : C.Valid r b k j)
    (hpos : 0 < C.val r b k j) :
    ∃ r' b' k' j', C.Valid r' b' k' j' ∧ C.val r' b' k' j' + 1 = C.val r b k j ∧
      C.dec r b k j ∈ nbrs C.adj (C.dec r' b' k' j') := by
  obtain ⟨hr, hb, hk1, hj1⟩ := hv
  have F := facts C hc
  obtain ⟨-, -, hK, -, -, hp, -⟩ := okBase_parts (F.base r hr b hb)
  have hci := ci_lt hK hk1 hj1
  have h := hp (ci k j) hci
  set t := C.expPred r (C.reg r) (C.bas r b) (kkOf (ci k j)) (jjOf (ci k j))
    ((C.bas r b).pred.getD (ci k j) (.f Tgt.dflt))
  rw [kk_ci, jj_ci] at h
  rcases h with ⟨h1, h2, h3⟩ | h
  · exfalso
    unfold val at hpos
    split_ifs at h1 h2 with hk0 hj0 <;> simp_all
  unfold okPred at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hr', hb'⟩, he⟩, hK1⟩, hK2⟩, ex1⟩, ex2⟩, ex3⟩, ey1⟩, ey2⟩, ey3⟩, hi⟩, hv1⟩, hv2⟩, hv3⟩ := h
  refine ⟨t.r, t.b, t.ka * (k - 1) + t.kb * (j - 1) + t.kc, t.ja * (k - 1) + t.jb * (j - 1) + t.jc,
    ⟨hr', hb', ?_, ?_⟩, ?_, ?_⟩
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
    rw [List.mem_toFinset, List.mem_map]
    refine ⟨(C.adj (C.bas t.r t.b).i).getD t.e edflt, ?_, ?_⟩
    · rw [List.getD_eq_getElem _ _ he]; exact List.getElem_mem he
    · have ek := kk_eq k
      have ej := kk_eq j
      set kk := (if k = 0 then 0 else 1 : ℕ)
      set jj := (if j = 0 then 0 else 1 : ℕ)
      unfold dec
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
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

theorem zone_sound (hc : C.check = true) {r b k j : ℕ} (hv : C.Valid r b k j) :
    ∀ f ∈ (C.reg r).tests, f.2.2 ≤ f.1 * (C.dec r b k j).1 + f.2.1 * (C.dec r b k j).2.1 := by
  obtain ⟨hr, hb, hk1, hj1⟩ := hv
  have F := facts C hc
  obtain ⟨hz, -, -, -, -, -, -⟩ := okBase_parts (F.base r hr b hb)
  intro f hf
  unfold okZone at hz
  rw [List.all_eq_true] at hz
  have h := hz f hf
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h0, h1⟩, h2⟩ := h
  have t1 : 0 ≤ (k : ℤ) * (f.1 * (C.reg r).Tx + f.2.1 * (C.reg r).Ty) := by
    rcases h1 with h1 | h1
    · rcases hk1 with h | h
      · omega
      · simp [h]
    · exact mul_nonneg (by positivity) h1
  have t2 : 0 ≤ (j : ℤ) * (f.1 * (C.reg r).Ux + f.2.1 * (C.reg r).Uy) := by
    rcases h2 with h2 | h2
    · rcases hj1 with h | h
      · omega
      · simp [h]
    · exact mul_nonneg (by positivity) h2
  unfold dec
  linarith

theorem cert_sum (x y : ℤ) (l : List (Bool × ℕ × ℕ)) (tf : Bool → ℕ → ℤ × ℤ × ℤ)
    (h : ∀ t ∈ l, (tf t.1 t.2.1).2.2 ≤ (tf t.1 t.2.1).1 * x + (tf t.1 t.2.1).2.1 * y) :
    (l.map (fun t => (t.2.2 : ℤ) * (tf t.1 t.2.1).2.2)).sum ≤
      x * (l.map (fun t => (t.2.2 : ℤ) * (tf t.1 t.2.1).1)).sum +
      y * (l.map (fun t => (t.2.2 : ℤ) * (tf t.1 t.2.1).2.1)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    have ha := h a (List.mem_cons_self ..)
    have hl := ih (fun t ht => h t (List.mem_cons_of_mem _ ht))
    have : (a.2.2 : ℤ) * (tf a.1 a.2.1).2.2 ≤ (a.2.2 : ℤ) * ((tf a.1 a.2.1).1 * x + (tf a.1 a.2.1).2.1 * y) :=
      mul_le_mul_of_nonneg_left ha (by positivity)
    nlinarith [this, hl]

theorem getD_test {l : List (ℤ × ℤ × ℤ)} {x y : ℤ}
    (h : ∀ f ∈ l, f.2.2 ≤ f.1 * x + f.2.1 * y) (i : ℕ) :
    (l.getD i (0, 0, 0)).2.2 ≤ (l.getD i (0, 0, 0)).1 * x + (l.getD i (0, 0, 0)).2.1 * y := by
  rcases lt_or_ge i l.length with hi | hi
  · rw [List.getD_eq_getElem _ _ hi]; exact h _ (List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ hi]; simp

theorem no_two_zones (hc : C.check = true) {r1 r2 : ℕ} (h1 : r1 < C.regs.length)
    (h2 : r2 < C.regs.length) (hne : r1 ≠ r2) (x y : ℤ)
    (z1 : ∀ f ∈ (C.reg r1).tests, f.2.2 ≤ f.1 * x + f.2.1 * y)
    (z2 : ∀ f ∈ (C.reg r2).tests, f.2.2 ≤ f.1 * x + f.2.1 * y) : False := by
  have F := facts C hc
  have hh := F.cert r1 h1 r2 h2 hne
  unfold hasCert okCert at hh
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
  obtain ⟨⟨s1, s2⟩, s3⟩ := hh
  set c2 := (C.certs.getD r1 []).getD r2 []
  have := cert_sum x y c2 (fun s i => C.testOf r1 s r2 i) (by
    intro t _
    unfold testOf
    split_ifs
    · exact getD_test z2 _
    · exact getD_test z1 _)
  beta_reduce at this
  rw [s1, s2] at this
  linarith

theorem coord_unique {a a' c M : ℤ} {k k' : ℕ} (hM : 0 < M) (ha : c ≤ a) (ha' : a < c + M)
    (hb : c ≤ a') (hb' : a' < c + M) (h : a + k * M = a' + k' * M) : k = k' := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hl | hl
  · have : (k : ℤ) + 1 ≤ k' := by exact_mod_cast hl
    nlinarith
  · have : (k' : ℤ) + 1 ≤ k := by exact_mod_cast hl
    nlinarith

theorem dec_inj (hc : C.check = true) {r b k j r' b' k' j' : ℕ} (hv : C.Valid r b k j)
    (hv' : C.Valid r' b' k' j') (h : C.dec r b k j = C.dec r' b' k' j') :
    r = r' ∧ b = b' ∧ k = k' ∧ j = j' := by
  have F := facts C hc
  by_cases hr : r = r'
  · subst hr
    refine ⟨rfl, ?_⟩
    obtain ⟨hr, hb, hk1, hj1⟩ := hv
    obtain ⟨-, hb', hk1', hj1'⟩ := hv'
    obtain ⟨-, hco, hK, -, -, -, hd⟩ := okBase_parts (F.base r hr b hb)
    obtain ⟨-, hco', -, -, -, -, -⟩ := okBase_parts (F.base r hr b' hb')
    have hrc := F.reg r hr
    unfold okRegCoord at hrc
    unfold okCoord at hco hco'
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hrc hco hco'
    unfold dec at h
    simp only [Prod.mk.injEq] at h
    obtain ⟨hx, hy, hi⟩ := h
    have hkk : k = k' := by
      rcases hrc.1 with h0 | ⟨hM, hT⟩
      · rcases hk1 with h | h
        · omega
        · rcases hk1' with h' | h'
          · omega
          · omega
      · rcases hco.1 with h0 | ⟨p1, p2⟩
        · omega
        rcases hco'.1 with h0 | ⟨q1, q2⟩
        · omega
        have hU : (j : ℤ) * ((C.reg r).px * (C.reg r).Ux + (C.reg r).py * (C.reg r).Uy) =
            (j' : ℤ) * ((C.reg r).px * (C.reg r).Ux + (C.reg r).py * (C.reg r).Uy) := by
          rcases hrc.2 with h2 | ⟨⟨⟨hU0, -⟩, -⟩, -⟩
          · rcases hj1 with h | h
            · omega
            rcases hj1' with h' | h'
            · omega
            simp [h, h']
          · rw [hU0]; simp
        refine coord_unique hM p1 p2 q1 q2 ?_
        rw [← hT]
        have := congrArg (fun z => (C.reg r).px * z) hx
        have h2 := congrArg (fun z => (C.reg r).py * z) hy
        linear_combination this + h2 - hU
    subst hkk
    have hjj : j = j' := by
      rcases hrc.2 with h0 | ⟨⟨⟨hU0, hM⟩, hQ⟩, hT0⟩
      · rcases hj1 with h | h
        · omega
        · rcases hj1' with h' | h'
          · omega
          · omega
      · rcases hco.2 with h0 | ⟨p1, p2⟩
        · omega
        rcases hco'.2 with h0 | ⟨q1, q2⟩
        · omega
        refine coord_unique hM p1 p2 q1 q2 ?_
        rw [← hQ]
        have := congrArg (fun z => (C.reg r).qx * z) hx
        have h2 := congrArg (fun z => (C.reg r).qy * z) hy
        linear_combination this + h2 - (k : ℤ) * hT0 + (k : ℤ) * hT0
    subst hjj
    refine ⟨?_, rfl, rfl⟩
    exact (hd b' hb' (by linarith) (by linarith) hi.symm).symm
  · exfalso
    have z1 := zone_sound hc hv
    have z2 := zone_sound hc hv'
    rw [← h] at z2
    exact no_two_zones hc hv.1 hv'.1 hr _ _ z1 z2

theorem cost_parts {L : ℕ} {R : Region m} (h : okCost L R = true) :
    (R.kind = 0 ∨ (0 < R.lT ∧ L % R.lT = 0)) ∧
    (R.kind ≤ 1 ∨ (0 < R.lU ∧ 0 < R.al ∧ 0 < R.be ∧ R.al * R.lT = R.be * R.lU ∧
      L % (R.al * R.lT) = 0)) := by
  unfold okCost at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  tauto

theorem cost_of (hc : C.check = true) (r : ℕ) : okCost C.L (C.reg r) = true := by
  rcases Nat.lt_or_ge r C.regs.length with h | h
  · exact (facts C hc).cost r h
  · have e : C.reg r = Region.dflt := by unfold reg; exact List.getD_eq_default _ _ h
    rw [e]
    simp [okCost, Region.dflt]

theorem val_zero (hc : C.check = true) {r b k j : ℕ} (hv : C.Valid r b k j)
    (h0 : C.val r b k j = 0) : C.dec r b k j = C.x0 := by
  have F := facts C hc
  obtain ⟨hr, hb, hk1, hj1⟩ := hv
  obtain ⟨-, -, -, hz, -, -, -⟩ := okBase_parts (F.base r hr b hb)
  obtain ⟨c1, c2⟩ := cost_parts (cost_of hc r)
  unfold val at h0
  have hv0 : (C.bas r b).v = 0 := by omega
  have hk : k = 0 := by
    rcases hk1 with h | h
    · rcases c1 with h' | ⟨h', -⟩
      · omega
      · have e : (C.reg r).lT * k = 0 := by omega
        rcases Nat.mul_eq_zero.mp e with h'' | h''
        · omega
        · exact h''
    · exact h
  have hj : j = 0 := by
    rcases hj1 with h | h
    · rcases c2 with h' | ⟨h', -⟩
      · omega
      · have e : (C.reg r).lU * j = 0 := by omega
        rcases Nat.mul_eq_zero.mp e with h'' | h''
        · omega
        · exact h''
    · exact h
  subst hk hj
  exact hz hv0

theorem mem_nbrs {adj : Fin m → List (ℤ × ℤ × Fin m)} {x y : ℤ × ℤ × Fin m} :
    y ∈ nbrs adj x ↔ ∃ e < (adj x.2.2).length, y = sh x ((adj x.2.2).getD e edflt) := by
  unfold nbrs sh
  rw [List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨d, hd, rfl⟩
    obtain ⟨e, he, rfl⟩ := List.getElem_of_mem hd
    exact ⟨e, he, by rw [List.getD_eq_getElem _ _ he]⟩
  · rintro ⟨e, he, rfl⟩
    exact ⟨_, by rw [List.getD_eq_getElem _ _ he]; exact List.getElem_mem he, rfl⟩

theorem ball_iff (hc : C.check = true) (n : ℕ) (x : ℤ × ℤ × Fin m) :
    x ∈ ball C.adj C.x0 n ↔ ∃ r b k j, C.Valid r b k j ∧ C.val r b k j ≤ n ∧ C.dec r b k j = x := by
  have F := facts C hc
  induction n generalizing x with
  | zero =>
    simp only [ball, Finset.mem_singleton, Nat.le_zero]
    constructor
    · rintro rfl
      refine ⟨C.r0, C.b0, 0, 0, ⟨F.r0, F.b0, Or.inr rfl, Or.inr rfl⟩, ?_, F.d0⟩
      unfold val; rw [F.v0]; simp
    · rintro ⟨r, b, k, j, hv, h0, rfl⟩
      exact val_zero hc hv h0
  | succ n ih =>
    simp only [ball, Finset.mem_union, Finset.mem_biUnion]
    constructor
    · rintro (h | ⟨z, hz, hxz⟩)
      · obtain ⟨r, b, k, j, hv, hle, hd⟩ := (ih x).mp h
        exact ⟨r, b, k, j, hv, by omega, hd⟩
      · obtain ⟨r, b, k, j, hv, hle, rfl⟩ := (ih z).mp hz
        obtain ⟨e, he, rfl⟩ := mem_nbrs.mp hxz
        have he' : e < (C.adj (C.bas r b).i).length := he
        obtain ⟨r', b', k', j', hv', hd', hval⟩ := out_sound hc hv he'
        exact ⟨r', b', k', j', hv', by omega, hd'⟩
    · rintro ⟨r, b, k, j, hv, hle, rfl⟩
      rcases Nat.lt_or_ge n (C.val r b k j) with hlt | hge
      · right
        obtain ⟨r', b', k', j', hv', hval, hmem⟩ := pred_sound hc hv (by omega)
        exact ⟨C.dec r' b' k' j', (ih _).mpr ⟨r', b', k', j', hv', by omega, rfl⟩, hmem⟩
      · left
        exact (ih _).mpr ⟨r, b, k, j, hv, hge, rfl⟩

end Cfg
end GalCert
namespace GalCert
namespace Cfg
variable {m : ℕ} [NeZero m]

/-- The number of `(k, j)` with `w + M * (k + j) = n`. -/
def gcnt (M w n : ℕ) : ℕ := if w ≤ n ∧ M ∣ (n - w) then (n - w) / M + 1 else 0

/-- The number of codes of value `n` with base `B` in region `R`. -/
def pcB (R : Region m) (B : Base m) (n : ℕ) : ℕ :=
  if R.kind = 0 then (if B.v = n then 1 else 0)
  else if R.kind = 1 then
    (if B.v ≤ n ∧ R.lT ∣ (n - B.v) then 1 else 0)
  else ((List.range R.al).map (fun ρ => ((List.range R.be).map (fun σ =>
    gcnt (R.al * R.lT) (B.v + R.lT * ρ + R.lU * σ) n)).sum)).sum

def pcard (C : Cfg m) (r b n : ℕ) : ℕ := pcB (C.reg r) (C.bas r b) n

def A (C : Cfg m) (n : ℕ) : ℕ :=
  ((List.range C.regs.length).map (fun r =>
    ((List.range (C.reg r).bases.length).map (fun b => C.pcard r b n)).sum)).sum

/-- The same count, by a single pass over the data. -/
def Af (C : Cfg m) (n : ℕ) : ℕ :=
  (C.regs.map (fun R => (R.bases.map (fun B => pcB R B n)).sum)).sum

theorem map_range_getD {α β : Type} (l : List α) (d : α) (f : α → β) :
    (List.range l.length).map (fun i => f (l.getD i d)) = l.map f := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    have h3 : i < l.length := by simpa using h2
    simp only [List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem _ _ h3]

theorem Af_eq (C : Cfg m) (n : ℕ) : C.Af n = C.A n := by
  unfold Af A pcard bas reg
  rw [← map_range_getD C.regs Region.dflt]
  congr 1
  apply List.map_congr_left
  intro r _
  try dsimp only
  rw [← map_range_getD (C.regs.getD r Region.dflt).bases Base.dflt]

/-- Codes `(r, b, al * p + ρ, be * q + σ)` of value `n`, for one residue pair `(ρ, σ)`. -/
def sub (C : Cfg m) (r b n ρ σ : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  if (C.bas r b).v + (C.reg r).lT * ρ + (C.reg r).lU * σ ≤ n ∧
      (C.reg r).al * (C.reg r).lT ∣ (n - ((C.bas r b).v + (C.reg r).lT * ρ + (C.reg r).lU * σ)) then
    (Finset.HasAntidiagonal.antidiagonal ((n - ((C.bas r b).v + (C.reg r).lT * ρ + (C.reg r).lU * σ)) /
      ((C.reg r).al * (C.reg r).lT)) : Finset (ℕ × ℕ)).image
      (fun p => (r, b, (C.reg r).al * p.1 + ρ, (C.reg r).be * p.2 + σ))
  else ∅

def piece (C : Cfg m) (r b n : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  if (C.reg r).kind = 0 then (if (C.bas r b).v = n then {(r, b, 0, 0)} else ∅)
  else if (C.reg r).kind = 1 then
    (if (C.bas r b).v ≤ n ∧ (C.reg r).lT ∣ (n - (C.bas r b).v) then
      {(r, b, (n - (C.bas r b).v) / (C.reg r).lT, 0)} else ∅)
  else (Finset.range (C.reg r).al).biUnion fun ρ => (Finset.range (C.reg r).be).biUnion fun σ =>
    C.sub r b n ρ σ

def Sph (C : Cfg m) (n : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  (Finset.range C.regs.length).biUnion fun r =>
    (Finset.range (C.reg r).bases.length).biUnion fun b => C.piece r b n

/-- The largest value `v + lT ρ + lU σ` of a residue class start. -/
def vtop (C : Cfg m) (r b : ℕ) : ℕ :=
  if (C.reg r).kind ≤ 1 then (C.bas r b).v
  else (C.bas r b).v + (C.reg r).lT * ((C.reg r).al - 1) + (C.reg r).lU * ((C.reg r).be - 1)

variable {C : Cfg m}

theorem val_iff {v L s n : ℕ} (hL : 0 < L) :
    v + L * s = n ↔ v ≤ n ∧ L ∣ (n - v) ∧ s = (n - v) / L := by
  constructor
  · rintro rfl
    refine ⟨by omega, ⟨s, by omega⟩, ?_⟩
    rw [show v + L * s - v = L * s by omega, Nat.mul_div_cancel_left _ hL]
  · rintro ⟨h1, h2, rfl⟩
    rw [Nat.mul_div_cancel' h2]; omega

theorem split_val {lT lU al be v k j : ℕ} (hM : al * lT = be * lU) :
    v + lT * k + lU * j = (v + lT * (k % al) + lU * (j % be)) + al * lT * (k / al + j / be) := by
  have e1 : lT * k = lT * (k % al) + al * lT * (k / al) := by
    conv_lhs => rw [← Nat.mod_add_div k al]
    ring
  have e2 : lU * j = lU * (j % be) + al * lT * (j / be) := by
    conv_lhs => rw [← Nat.mod_add_div j be]
    rw [hM]; ring
  rw [e1, e2]; ring

theorem arith_fwd {v lT lU al be ρ σ p1 p2 n : ℕ} (hM : al * lT = be * lU) (hMp : 0 < al * lT)
    (hw : v + lT * ρ + lU * σ ≤ n ∧ al * lT ∣ n - (v + lT * ρ + lU * σ))
    (hp : p1 + p2 = (n - (v + lT * ρ + lU * σ)) / (al * lT)) :
    v + lT * (al * p1 + ρ) + lU * (be * p2 + σ) = n := by
  have h2 : lU * (be * p2) = al * lT * p2 := by rw [hM]; ring
  have e : v + lT * (al * p1 + ρ) + lU * (be * p2 + σ) =
      (v + lT * ρ + lU * σ) + al * lT * (p1 + p2) := by
    calc v + lT * (al * p1 + ρ) + lU * (be * p2 + σ)
        = (v + lT * ρ + lU * σ) + al * lT * p1 + lU * (be * p2) := by ring
      _ = (v + lT * ρ + lU * σ) + al * lT * (p1 + p2) := by rw [h2]; ring
  rw [e]
  exact (val_iff hMp).mpr ⟨hw.1, hw.2, hp⟩

theorem kind2_facts (hc : C.check = true) {r : ℕ} (h0 : ¬ (C.reg r).kind = 0) (h1 : ¬ (C.reg r).kind = 1) :
    0 < (C.reg r).lT ∧ 0 < (C.reg r).al ∧ 0 < (C.reg r).be ∧
      (C.reg r).al * (C.reg r).lT = (C.reg r).be * (C.reg r).lU ∧ C.L % ((C.reg r).al * (C.reg r).lT) = 0 := by
  obtain ⟨c1, c2⟩ := cost_parts (cost_of hc r)
  rcases c1 with h | ⟨hT, -⟩
  · exact absurd h h0
  rcases c2 with h | ⟨-, ha, hb, hM, hL⟩
  · omega
  exact ⟨hT, ha, hb, hM, hL⟩

theorem kind1_facts (hc : C.check = true) {r : ℕ} (h0 : ¬ (C.reg r).kind = 0) :
    0 < (C.reg r).lT ∧ C.L % (C.reg r).lT = 0 := by
  obtain ⟨c1, -⟩ := cost_parts (cost_of hc r)
  rcases c1 with h | h
  · exact absurd h h0
  · exact h

theorem mem_piece (hc : C.check = true) {r b n r' b' k j : ℕ} :
    (r', b', k, j) ∈ C.piece r b n ↔ r' = r ∧ b' = b ∧ (1 ≤ (C.reg r).kind ∨ k = 0) ∧
      (2 ≤ (C.reg r).kind ∨ j = 0) ∧ C.val r b k j = n := by
  unfold piece val
  by_cases h0 : (C.reg r).kind = 0
  · rw [if_pos h0]
    by_cases h1 : (C.bas r b).v = n
    · rw [if_pos h1, Finset.mem_singleton]
      simp only [Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, rfl, rfl, rfl⟩
        exact ⟨rfl, rfl, Or.inr rfl, Or.inr rfl, by simp [h1]⟩
      · rintro ⟨rfl, rfl, hk, hj, hv⟩
        have hk' : k = 0 := by omega
        have hj' : j = 0 := by omega
        exact ⟨rfl, rfl, hk', hj'⟩
    · rw [if_neg h1]
      simp only [Finset.notMem_empty, false_iff]
      rintro ⟨rfl, rfl, hk, hj, hv⟩
      have hk' : k = 0 := by omega
      have hj' : j = 0 := by omega
      subst hk' hj'
      simp at hv
      exact h1 hv
  rw [if_neg h0]
  by_cases h2 : (C.reg r).kind = 1
  · obtain ⟨hT, -⟩ := kind1_facts hc h0
    rw [if_pos h2]
    by_cases h1 : (C.bas r b).v ≤ n ∧ (C.reg r).lT ∣ (n - (C.bas r b).v)
    · rw [if_pos h1, Finset.mem_singleton]
      simp only [Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, rfl, rfl, rfl⟩
        refine ⟨rfl, rfl, Or.inl (by omega), Or.inr rfl, ?_⟩
        rw [mul_zero, add_zero]
        exact (val_iff hT).mpr ⟨h1.1, h1.2, rfl⟩
      · rintro ⟨rfl, rfl, hk, hj, hv⟩
        have hj' : j = 0 := by omega
        subst hj'
        rw [mul_zero, add_zero] at hv
        exact ⟨rfl, rfl, ((val_iff hT).mp hv).2.2, rfl⟩
    · rw [if_neg h1]
      simp only [Finset.notMem_empty, false_iff]
      rintro ⟨rfl, rfl, -, hj, hv⟩
      have hj' : j = 0 := by omega
      subst hj'
      rw [mul_zero, add_zero] at hv
      have := (val_iff hT).mp hv
      exact h1 ⟨this.1, this.2.1⟩
  rw [if_neg h2]
  obtain ⟨hT, hal, hbe, hM, -⟩ := kind2_facts hc h0 h2
  have hMp : 0 < (C.reg r).al * (C.reg r).lT := Nat.mul_pos hal hT
  simp only [Finset.mem_biUnion, Finset.mem_range]
  constructor
  · rintro ⟨ρ, hρ, σ, hσ, hmem⟩
    unfold sub at hmem
    split_ifs at hmem with hw
    · rw [Finset.mem_image] at hmem
      obtain ⟨⟨p1, p2⟩, hp, he⟩ := hmem
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl, rfl⟩ := he
      exact ⟨rfl, rfl, Or.inl (by omega), Or.inl (by omega), arith_fwd hM hMp hw hp⟩
    · simp at hmem
  · rintro ⟨h1, h2, -, -, hv⟩
    rw [h1, h2]
    refine ⟨k % (C.reg r).al, Nat.mod_lt _ hal, j % (C.reg r).be, Nat.mod_lt _ hbe, ?_⟩
    rw [split_val hM] at hv
    have hb := (val_iff hMp).mp hv
    unfold sub
    rw [if_pos (And.intro hb.1 hb.2.1), Finset.mem_image]
    refine ⟨(k / (C.reg r).al, j / (C.reg r).be), Finset.HasAntidiagonal.mem_antidiagonal.mpr hb.2.2, ?_⟩
    simp only [Nat.div_add_mod]

theorem mem_Sph (hc : C.check = true) {n r b k j : ℕ} :
    (r, b, k, j) ∈ C.Sph n ↔ C.Valid r b k j ∧ C.val r b k j = n := by
  unfold Sph Valid
  simp only [Finset.mem_biUnion, Finset.mem_range]
  constructor
  · rintro ⟨r', hr', b', hb', h⟩
    obtain ⟨rfl, rfl, hk, hj, hv⟩ := (mem_piece hc).mp h
    exact ⟨⟨hr', hb', hk, hj⟩, hv⟩
  · rintro ⟨⟨hr, hb, hk, hj⟩, hv⟩
    exact ⟨r, hr, b, hb, (mem_piece hc).mpr ⟨rfl, rfl, hk, hj, hv⟩⟩

theorem piece_fst (hc : C.check = true) {r b n : ℕ} {c : ℕ × ℕ × ℕ × ℕ} (h : c ∈ C.piece r b n) :
    c.1 = r ∧ c.2.1 = b := by
  obtain ⟨r', b', k, j⟩ := c
  have := (mem_piece hc).mp h
  exact ⟨this.1, this.2.1⟩

theorem mem_sub {r b n ρ σ : ℕ} {c : ℕ × ℕ × ℕ × ℕ} (hρ : ρ < (C.reg r).al) (hσ : σ < (C.reg r).be)
    (h : c ∈ C.sub r b n ρ σ) : c.2.2.1 % (C.reg r).al = ρ ∧ c.2.2.2 % (C.reg r).be = σ := by
  unfold sub at h
  split_ifs at h
  · rw [Finset.mem_image] at h
    obtain ⟨p, -, rfl⟩ := h
    simp only
    constructor
    · rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hρ]
    · rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hσ]
  · simp at h

theorem card_sub {r b n ρ σ : ℕ} (hal : 0 < (C.reg r).al) (hbe : 0 < (C.reg r).be) :
    (C.sub r b n ρ σ).card = gcnt ((C.reg r).al * (C.reg r).lT)
      ((C.bas r b).v + (C.reg r).lT * ρ + (C.reg r).lU * σ) n := by
  unfold sub gcnt
  split_ifs with hw
  · rw [Finset.card_image_of_injective]
    · simp
    · intro p q h
      have h1 := congrArg (fun x : ℕ × ℕ × ℕ × ℕ => x.2.2.1) h
      have h2 := congrArg (fun x : ℕ × ℕ × ℕ × ℕ => x.2.2.2) h
      simp only at h1 h2
      exact Prod.ext (Nat.eq_of_mul_eq_mul_left hal (Nat.add_right_cancel h1))
        (Nat.eq_of_mul_eq_mul_left hbe (Nat.add_right_cancel h2))
  · rfl

theorem lsum_range (f : ℕ → ℕ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, ih]; simp

theorem card_piece (hc : C.check = true) (r b n : ℕ) : (C.piece r b n).card = C.pcard r b n := by
  unfold piece pcard pcB
  by_cases h0 : (C.reg r).kind = 0
  · rw [if_pos h0, if_pos h0]
    split_ifs <;> simp
  rw [if_neg h0, if_neg h0]
  by_cases h2 : (C.reg r).kind = 1
  · rw [if_pos h2, if_pos h2]
    split_ifs <;> simp
  rw [if_neg h2, if_neg h2]
  obtain ⟨-, hal, hbe, -, -⟩ := kind2_facts hc h0 h2
  rw [Finset.card_biUnion, lsum_range]
  · apply Finset.sum_congr rfl
    intro ρ hρ
    rw [Finset.mem_range] at hρ
    rw [Finset.card_biUnion, lsum_range]
    · apply Finset.sum_congr rfl
      intro σ _
      exact card_sub hal hbe
    · intro s1 hs1 s2 hs2 hne
      rw [Function.onFun, Finset.disjoint_left]
      intro c h1 h2
      have hs1' : s1 < (C.reg r).be := by simpa using hs1
      have hs2' : s2 < (C.reg r).be := by simpa using hs2
      exact hne ((mem_sub hρ hs1' h1).2.symm.trans (mem_sub hρ hs2' h2).2)
  · intro r1 hr1 r2 hr2 hne
    rw [Function.onFun, Finset.disjoint_left]
    intro c h1 h2
    have hr1' : r1 < (C.reg r).al := by simpa using hr1
    have hr2' : r2 < (C.reg r).al := by simpa using hr2
    simp only [Finset.mem_biUnion, Finset.mem_range] at h1 h2
    obtain ⟨s1, hs1, h1⟩ := h1
    obtain ⟨s2, hs2, h2⟩ := h2
    exact hne ((mem_sub hr1' hs1 h1).1.symm.trans (mem_sub hr2' hs2 h2).1)

theorem card_Sph (hc : C.check = true) (n : ℕ) : (C.Sph n).card = C.A n := by
  unfold Sph A
  rw [Finset.card_biUnion, lsum_range]
  · apply Finset.sum_congr rfl
    intro r _
    rw [Finset.card_biUnion, lsum_range]
    · apply Finset.sum_congr rfl
      intro b _
      exact card_piece hc r b n
    · intro b1 _ b2 _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro c h1 h2
      exact hne ((piece_fst hc h1).2.symm.trans (piece_fst hc h2).2)
  · intro r1 _ r2 _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro c h1 h2
    simp only [Finset.mem_biUnion] at h1 h2
    obtain ⟨b1, -, h1⟩ := h1
    obtain ⟨b2, -, h2⟩ := h2
    exact hne ((piece_fst hc h1).1.symm.trans (piece_fst hc h2).1)

theorem ball_mono (n : ℕ) : ball C.adj C.x0 n ⊆ ball C.adj C.x0 (n + 1) := by
  intro x hx
  simp only [ball, Finset.mem_union]
  exact Or.inl hx

theorem sphere_eq (hc : C.check = true) (n : ℕ) :
    ball C.adj C.x0 (n + 1) \ ball C.adj C.x0 n =
      (C.Sph (n + 1)).image (fun c => C.dec c.1 c.2.1 c.2.2.1 c.2.2.2) := by
  ext x
  rw [Finset.mem_sdiff, Finset.mem_image, ball_iff hc, ball_iff hc]
  constructor
  · rintro ⟨⟨r, b, k, j, hv, hle, rfl⟩, hn⟩
    refine ⟨(r, b, k, j), (mem_Sph hc).mpr ⟨hv, ?_⟩, rfl⟩
    by_contra hne
    exact hn ⟨r, b, k, j, hv, by omega, rfl⟩
  · rintro ⟨⟨r, b, k, j⟩, hc', rfl⟩
    obtain ⟨hv, hval⟩ := (mem_Sph hc).mp hc'
    refine ⟨⟨r, b, k, j, hv, hval.le, rfl⟩, ?_⟩
    rintro ⟨r', b', k', j', hv', hle, hd⟩
    obtain ⟨rfl, rfl, rfl, rfl⟩ := dec_inj hc hv' hv hd
    omega

theorem card_step (hc : C.check = true) (n : ℕ) :
    ((ball C.adj C.x0 (n + 1)).card : ℤ) - (ball C.adj C.x0 n).card = C.A (n + 1) := by
  have h1 := Finset.card_sdiff_add_card_eq_card (ball_mono (C := C) n)
  have h2 : (ball C.adj C.x0 (n + 1) \ ball C.adj C.x0 n).card = C.A (n + 1) := by
    rw [sphere_eq hc, Finset.card_image_of_injOn, card_Sph hc]
    rintro ⟨r, b, k, j⟩ h1 ⟨r', b', k', j'⟩ h2 hd
    obtain ⟨hv, -⟩ := (mem_Sph hc).mp h1
    obtain ⟨hv', -⟩ := (mem_Sph hc).mp h2
    obtain ⟨rfl, rfl, rfl, rfl⟩ := dec_inj hc hv hv' hd
    rfl
  omega

theorem gcnt_rec {M w L n : ℕ} (hM : 0 < M) (hML : M ∣ L) (hw : w ≤ n) :
    gcnt M w (n + 2 * L) + gcnt M w n = 2 * gcnt M w (n + L) := by
  obtain ⟨c, rfl⟩ := hML
  unfold gcnt
  have e2 : n + 2 * (M * c) - w = (n - w) + M * (2 * c) := by
    rw [show M * (2 * c) = 2 * (M * c) by ring]; omega
  have e1 : n + M * c - w = (n - w) + M * c := by omega
  rw [e2, e1]
  have d2 : M ∣ (n - w) + M * (2 * c) ↔ M ∣ (n - w) := Nat.dvd_add_left (Dvd.intro _ rfl)
  have d1 : M ∣ (n - w) + M * c ↔ M ∣ (n - w) := Nat.dvd_add_left (Dvd.intro _ rfl)
  have q2 : ((n - w) + M * (2 * c)) / M = (n - w) / M + 2 * c := Nat.add_mul_div_left _ _ hM
  have q1 : ((n - w) + M * c) / M = (n - w) / M + c := Nat.add_mul_div_left _ _ hM
  have t2 : w ≤ n + 2 * (M * c) := by omega
  have t1 : w ≤ n + M * c := by omega
  simp only [d2, d1, q2, q1, t2, t1, hw, true_and]
  split_ifs <;> omega

theorem v_le_vtop (r b : ℕ) : (C.bas r b).v ≤ C.vtop r b := by
  unfold vtop; split_ifs <;> omega

theorem pcard_rec (hc : C.check = true) {r b n : ℕ} (hv : C.vtop r b < n) :
    C.pcard r b (n + 2 * C.L) + C.pcard r b n = 2 * C.pcard r b (n + C.L) := by
  have hvn : (C.bas r b).v < n := lt_of_le_of_lt (v_le_vtop r b) hv
  unfold pcard pcB
  by_cases h0 : (C.reg r).kind = 0
  · rw [if_pos h0, if_pos h0, if_pos h0]
    split_ifs <;> omega
  rw [if_neg h0, if_neg h0, if_neg h0]
  by_cases h2 : (C.reg r).kind = 1
  · rw [if_pos h2, if_pos h2, if_pos h2]
    obtain ⟨hT, hL⟩ := kind1_facts hc h0
    have hd : (C.reg r).lT ∣ C.L := Nat.dvd_of_mod_eq_zero hL
    have e2 : n + 2 * C.L - (C.bas r b).v = (n - (C.bas r b).v) + 2 * C.L := by omega
    have e1 : n + C.L - (C.bas r b).v = (n - (C.bas r b).v) + C.L := by omega
    rw [e2, e1]
    have d2 : (C.reg r).lT ∣ (n - (C.bas r b).v) + 2 * C.L ↔ (C.reg r).lT ∣ (n - (C.bas r b).v) :=
      Nat.dvd_add_left (Dvd.dvd.mul_left hd 2)
    have d1 : (C.reg r).lT ∣ (n - (C.bas r b).v) + C.L ↔ (C.reg r).lT ∣ (n - (C.bas r b).v) :=
      Nat.dvd_add_left hd
    have t2 : (C.bas r b).v ≤ n + 2 * C.L := by omega
    have t1 : (C.bas r b).v ≤ n + C.L := by omega
    have t0 : (C.bas r b).v ≤ n := by omega
    simp only [d2, d1, t2, t1, t0, true_and]
    split_ifs <;> omega
  rw [if_neg h2, if_neg h2, if_neg h2]
  obtain ⟨hT, hal, hbe, -, hL⟩ := kind2_facts hc h0 h2
  have hd : (C.reg r).al * (C.reg r).lT ∣ C.L := Nat.dvd_of_mod_eq_zero hL
  have hMp : 0 < (C.reg r).al * (C.reg r).lT := Nat.mul_pos hal hT
  have hk1 : ¬ (C.reg r).kind ≤ 1 := by omega
  unfold vtop at hv
  rw [if_neg hk1] at hv
  rw [← List.sum_map_add, ← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro ρ hρ
  rw [List.mem_range] at hρ
  rw [← List.sum_map_add, ← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro σ hσ
  rw [List.mem_range] at hσ
  apply gcnt_rec hMp hd
  have a1 : (C.reg r).lT * ρ ≤ (C.reg r).lT * ((C.reg r).al - 1) := Nat.mul_le_mul_left _ (by omega)
  have a2 : (C.reg r).lU * σ ≤ (C.reg r).lU * ((C.reg r).be - 1) := Nat.mul_le_mul_left _ (by omega)
  omega

theorem A_rec (hc : C.check = true) {V : ℕ}
    (hV : ∀ r < C.regs.length, ∀ b < (C.reg r).bases.length, C.vtop r b ≤ V) {n : ℕ}
    (hn : V < n) : C.A (n + 2 * C.L) + C.A n = 2 * C.A (n + C.L) := by
  unfold A
  rw [← List.sum_map_add, ← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro r hr
  rw [List.mem_range] at hr
  rw [← List.sum_map_add, ← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro b hb
  rw [List.mem_range] at hb
  exact pcard_rec hc (lt_of_le_of_lt (hV r hr b hb) hn)

end Cfg

theorem zero_of_window {g : ℕ → ℤ} {L N : ℕ} (hL0 : 0 < L) (hrec : ∀ n, N ≤ n → g (n + 2 * L) + g n = 2 * g (n + L))
    (hw : ∀ n, N ≤ n → n < N + 2 * L → g n = 0) : ∀ n, N ≤ n → g n = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases Nat.lt_or_ge n (N + 2 * L) with h | h
    · exact hw n hn h
    · obtain ⟨n', rfl⟩ : ∃ n', n = n' + 2 * L := ⟨n - 2 * L, by omega⟩
      have h1 := hrec n' (by omega)
      rw [ih n' (by omega) (by omega), ih (n' + L) (by omega) (by omega)] at h1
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
theorem coeff_mul_polyOf (a : ℕ → ℤ) (l : List ℤ) (n : ℕ) :
    coeff n (mk a * polyOf l) = conv a l n := by
  induction l generalizing n with
  | nil => simp [polyOf, conv]
  | cons c l ih =>
    rw [polyOf, mul_add, mul_comm (mk a) (C c), mul_left_comm, map_add, coeff_C_mul, coeff_mk]
    cases n with
    | zero => simp [conv]
    | succ n => rw [coeff_succ_X_mul, ih]; simp [conv]

open PowerSeries in
theorem coeff_polyOf (l : List ℤ) (n : ℕ) : coeff n (polyOf l) = l.getD n 0 := by
  induction l generalizing n with
  | nil => simp [polyOf]
  | cons c l ih =>
    cases n with
    | zero => simp [polyOf]
    | succ n => rw [polyOf, map_add, coeff_C, coeff_succ_X_mul, ih]; simp

open PowerSeries in
theorem gf_of_conv (a : ℕ → ℤ) (dl pl : List ℤ) (h : ∀ n, conv a dl n = pl.getD n 0) :
    mk a * polyOf dl = polyOf pl := by
  ext n
  rw [coeff_mul_polyOf, coeff_polyOf, h]

end GalCert

namespace GalCert
namespace Cfg
variable {m : ℕ} [NeZero m] {C : Cfg m}

def vbound (C : Cfg m) (V : ℕ) : Bool :=
  (List.range C.regs.length).all (fun r =>
    (List.range (C.reg r).bases.length).all (fun b => decide (C.vtop r b ≤ V)))

theorem vbound_spec {V : ℕ} (h : C.vbound V = true) :
    ∀ r < C.regs.length, ∀ b < (C.reg r).bases.length, C.vtop r b ≤ V := by
  intro r hr b hb
  have := all_range (all_range h hr) hb
  simpa using this

theorem lin_rec (hc : C.check = true) {V : ℕ} (hV : C.vbound V = true) (cs : List (ℤ × ℕ))
    (hs : ∀ p ∈ cs, 1 ≤ p.2) (n : ℕ) (hn : V ≤ n) :
    (cs.map fun p => p.1 * (C.A (n + 2 * C.L + p.2) : ℤ)).sum +
      (cs.map fun p => p.1 * (C.A (n + p.2) : ℤ)).sum =
      2 * (cs.map fun p => p.1 * (C.A (n + C.L + p.2) : ℤ)).sum := by
  induction cs with
  | nil => simp
  | cons p cs ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := ih (fun q hq => hs q (List.mem_cons_of_mem _ hq))
    have hp := hs p (List.mem_cons_self ..)
    have h2 := A_rec hc (vbound_spec hV) (n := n + p.2) (by omega)
    rw [show n + p.2 + 2 * C.L = n + 2 * C.L + p.2 by omega,
      show n + p.2 + C.L = n + C.L + p.2 by omega] at h2
    have h3 : (C.A (n + 2 * C.L + p.2) : ℤ) + C.A (n + p.2) = 2 * C.A (n + C.L + p.2) := by
      exact_mod_cast h2
    linear_combination h1 + p.1 * h3

theorem lin_zero (hc : C.check = true) {V : ℕ} (hV : C.vbound V = true) (cs : List (ℤ × ℕ))
    (hs : ∀ p ∈ cs, 1 ≤ p.2)
    (hw : ∀ n < V + 2 * C.L, (cs.map fun p => p.1 * (C.A (n + p.2) : ℤ)).sum = 0) :
    ∀ n, (cs.map fun p => p.1 * (C.A (n + p.2) : ℤ)).sum = 0 := by
  have F := facts C hc
  intro n
  rcases Nat.lt_or_ge n (V + 2 * C.L) with h | h
  · exact hw n h
  · refine zero_of_window (g := fun n => (cs.map fun p => p.1 * (C.A (n + p.2) : ℤ)).sum)
      (L := C.L) (N := V) F.Lpos (fun n hn => lin_rec hc hV cs hs n hn) (fun n _ h2 => hw n h2) n
      (by omega)

end Cfg
end GalCert

namespace GalCert

theorem conv_cs (a : ℕ → ℤ) (l : List ℤ) (k : ℕ) :
    conv a l (k + l.length) = ((List.range l.length).map fun i => l.getD i 0 * a (k + l.length - i)).sum := by
  induction l generalizing k with
  | nil => simp [conv]
  | cons c l ih =>
    rw [List.length_cons, show k + (l.length + 1) = (k + l.length) + 1 by omega, conv, ih,
      List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
    simp only [List.getD_cons_zero, Nat.sub_zero, Function.comp_def, List.getD_cons_succ]
    congr 2
    apply List.map_congr_left
    intro i hi
    rw [List.mem_range] at hi
    congr 2
    omega

def csOf (l : List ℤ) (M : ℕ) : List (ℤ × ℕ) := (List.range l.length).map fun i => (l.getD i 0, M - i)

theorem csOf_pos (l : List ℤ) (M : ℕ) (hM : l.length ≤ M) : ∀ p ∈ csOf l M, 1 ≤ p.2 := by
  intro p hp
  unfold csOf at hp
  rw [List.mem_map] at hp
  obtain ⟨i, hi, rfl⟩ := hp
  rw [List.mem_range] at hi
  simp only
  omega

namespace Cfg
variable {m : ℕ} [NeZero m] {C : Cfg m}

theorem gf_from (hc : C.check = true) {V : ℕ} (hV : C.vbound V = true) (a : ℕ → ℤ)
    (ha : ∀ n, 1 ≤ n → a n = C.A n) (dl pl : List ℤ) (M : ℕ) (hM : dl.length ≤ M)
    (hP : pl.length ≤ M)
    (hw : ∀ n < V + 2 * C.L, ((csOf dl M).map fun p => p.1 * (C.A (n + p.2) : ℤ)).sum = 0)
    (hsmall : ∀ n < M, conv a dl n = pl.getD n 0) :
    PowerSeries.mk a * polyOf dl = polyOf pl := by
  apply gf_of_conv
  intro n
  rcases Nat.lt_or_ge n M with h | h
  · exact hsmall n h
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + M := ⟨n - M, by omega⟩
    rw [List.getD_eq_default _ _ (by omega),
      show k + M = (k + (M - dl.length)) + dl.length by omega, conv_cs]
    have hz := lin_zero hc hV (csOf dl M) (csOf_pos dl M hM) hw k
    unfold csOf at hz
    rw [List.map_map] at hz
    refine Eq.trans ?_ hz
    congr 1
    apply List.map_congr_left
    intro i hi
    rw [List.mem_range] at hi
    simp only [Function.comp_apply]
    rw [ha _ (by omega), show k + (M - dl.length) + dl.length - i = k + (M - i) by omega]

end Cfg
end GalCert

namespace GalCert
namespace Cfg
variable {m : ℕ} [NeZero m] {C : Cfg m}

theorem A_of_list {N : ℕ} {Av : List ℕ} (hAv : (List.range N).map C.Af = Av) {n : ℕ} (hn : n < N) :
    C.A n = Av.getD n 0 := by
  have h3 : n < ((List.range N).map C.Af).length := by simpa using hn
  rw [← hAv, ← Af_eq, List.getD_eq_getElem _ _ h3]
  simp

theorem window_of_list {N : ℕ} {Av : List ℕ} (hAv : (List.range N).map C.Af = Av) (cs : List (ℤ × ℕ))
    (W : ℕ) (hN : ∀ p ∈ cs, W + p.2 ≤ N)
    (hw : ∀ n < W, (cs.map fun p => p.1 * (Av.getD (n + p.2) 0 : ℤ)).sum = 0) :
    ∀ n < W, (cs.map fun p => p.1 * (C.A (n + p.2) : ℤ)).sum = 0 := by
  intro n hn
  refine Eq.trans ?_ (hw n hn)
  congr 1
  apply List.map_congr_left
  intro p hp
  have hlt : n + p.2 < N := by have := hN p hp; omega
  rw [A_of_list hAv hlt]

end Cfg
end GalCert


namespace P312933
open OMA.S_oeis_a312933

/- A local rule uses the same base and return edge in every case of a ray or cone.
   For an edge following a ray, give the fixed endpoint first and then the target
   when the active coordinate is positive, in the order used by ci.
   At a cone boundary the rule crosses to region r with the indicated shift
   if its named coordinate vanishes. Otherwise it stays at innerBase. -/
private def coneLocal (b e : ℕ) : List GalCert.Rule :=
  List.replicate 4 (.s b e)

private def rayLocal (b e : ℕ) : List GalCert.Rule :=
  List.replicate 2 (.s b e)

private def boundaryK (r b baseShift e innerBase : ℕ) : List GalCert.Rule :=
  [.f ⟨r, b, 0, 0, baseShift, 0, 0, 0, e⟩, .s innerBase e,
   .f ⟨r, b, 0, 1, baseShift + 1, 0, 0, 0, e⟩, .s innerBase e]

private def boundaryJ (r b baseShift e innerBase : ℕ) : List GalCert.Rule :=
  [.f ⟨r, b, 0, 0, baseShift, 0, 0, 0, e⟩, .f ⟨r, b, 1, 0, baseShift + 1, 0, 0, 0, e⟩,
   .s innerBase e, .s innerBase e]

private def fixedTarget (r b e : ℕ) : GalCert.Rule := .f ⟨r, b, 0, 0, 0, 0, 0, 0, e⟩

private def alongK (r b e : ℕ) : List GalCert.Rule :=
  [fixedTarget r b e, .f ⟨r, b, 1, 0, 1, 0, 0, 0, e⟩]

private def alongJ (r b e : ℕ) : List GalCert.Rule :=
  [fixedTarget r b e, .f ⟨r, b, 0, 0, 0, 1, 0, 1, e⟩]

set_option maxRecDepth 100000 in
def regsData : List (GalCert.Region 12) := [
  ⟨0, 0, 0, 0, 0, [(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0)], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   [⟨0, 0, 0, 10, [[fixedTarget 10 0 0], [fixedTarget 10 1 0], [fixedTarget 12 14 0], [fixedTarget 5 0 0]], [fixedTarget 10 1 2]⟩,
    ⟨0, 0, 1, 9, [[fixedTarget 10 1 0], [.s 3 0], [fixedTarget 5 0 0], [fixedTarget 5 1 0]], [.s 3 1]⟩,
    ⟨0, 0, 2, 1, [[fixedTarget 10 2 0], [.s 4 0], [fixedTarget 21 0 0], [fixedTarget 5 2 0]], [.s 4 1]⟩,
    ⟨0, 0, 3, 8, [[fixedTarget 10 3 0], [.s 1 0], [.s 5 0], [fixedTarget 5 3 0]], [.s 5 1]⟩,
    ⟨0, 0, 4, 0, [[fixedTarget 10 4 0], [.s 2 0], [.s 6 0], [fixedTarget 5 4 0]], [fixedTarget 0 0 0]⟩,
    ⟨0, 0, 5, 7, [[fixedTarget 10 5 0], [.s 3 0], [.s 7 0], [fixedTarget 5 5 0]], [.s 7 1]⟩,
    ⟨0, 0, 6, 1, [[fixedTarget 10 6 0], [fixedTarget 10 9 0], [.s 4 0], [.s 9 0], [fixedTarget 5 6 0]], [.s 4 2]⟩,
    ⟨0, 0, 7, 6, [[fixedTarget 10 7 0], [.s 5 0], [.s 8 0], [fixedTarget 5 7 0], [fixedTarget 5 8 0]], [.s 8 2]⟩,
    ⟨0, 0, 8, 5, [[fixedTarget 10 7 0], [fixedTarget 10 8 0], [.s 7 0], [.s 10 0], [fixedTarget 5 8 0]], [.s 10 2]⟩,
    ⟨0, 0, 9, 2, [[fixedTarget 10 9 0], [.s 6 0], [.s 11 0], [fixedTarget 5 6 0], [fixedTarget 5 9 0]], [.s 6 3]⟩,
    ⟨0, 0, 10, 4, [[fixedTarget 10 10 0], [fixedTarget 10 11 0], [.s 8 0], [.s 11 0], [fixedTarget 5 10 0]], [fixedTarget 10 11 3]⟩,
    ⟨0, 0, 11, 3, [[fixedTarget 10 11 0], [.s 9 0], [.s 10 0], [fixedTarget 5 10 0], [fixedTarget 5 11 0]], [.s 9 2]⟩]⟩,
  ⟨0, 0, 0, 0, 0, [(1, -1, 0), (-1, 1, 0), (-1, -1, 1), (1, 1, -2)], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   [⟨-1, -1, 0, 22, [[fixedTarget 28 0 0], [fixedTarget 28 1 0], [fixedTarget 12 2 0], [fixedTarget 12 12 0]], [fixedTarget 28 1 2]⟩,
    ⟨-1, -1, 1, 21, [[fixedTarget 28 1 0], [.s 3 0], [fixedTarget 12 12 0], [fixedTarget 12 13 0]], [.s 3 1]⟩,
    ⟨-1, -1, 2, 11, [[fixedTarget 28 2 0], [.s 4 0], [fixedTarget 10 0 0], [fixedTarget 12 14 0]], [fixedTarget 10 0 2]⟩,
    ⟨-1, -1, 3, 20, [[fixedTarget 28 3 0], [.s 1 0], [.s 5 0], [fixedTarget 12 15 0]], [.s 5 1]⟩,
    ⟨-1, -1, 4, 12, [[fixedTarget 28 4 0], [.s 2 0], [.s 6 0], [fixedTarget 12 16 0]], [.s 2 1]⟩,
    ⟨-1, -1, 5, 19, [[fixedTarget 28 5 0], [.s 3 0], [.s 7 0], [fixedTarget 12 17 0]], [.s 7 1]⟩,
    ⟨-1, -1, 6, 13, [[fixedTarget 28 6 0], [fixedTarget 28 9 0], [.s 4 0], [.s 9 0], [fixedTarget 12 18 0]], [.s 4 2]⟩,
    ⟨-1, -1, 7, 18, [[fixedTarget 28 7 0], [.s 5 0], [.s 8 0], [fixedTarget 12 19 0], [fixedTarget 12 20 0]], [.s 8 2]⟩,
    ⟨-1, -1, 8, 17, [[fixedTarget 28 7 0], [fixedTarget 28 8 0], [.s 7 0], [.s 10 0], [fixedTarget 12 20 0]], [.s 10 2]⟩,
    ⟨-1, -1, 9, 14, [[fixedTarget 28 9 0], [.s 6 0], [.s 11 0], [fixedTarget 12 18 0], [fixedTarget 12 21 0]], [.s 6 3]⟩,
    ⟨-1, -1, 10, 16, [[fixedTarget 28 10 0], [fixedTarget 28 11 0], [.s 8 0], [.s 11 0], [fixedTarget 12 22 0]], [fixedTarget 28 11 3]⟩,
    ⟨-1, -1, 11, 15, [[fixedTarget 28 11 0], [.s 9 0], [.s 10 0], [fixedTarget 12 22 0], [fixedTarget 12 23 0]], [.s 9 2]⟩]⟩,
  ⟨1, -2, -2, 0, 0, [(1, -1, 0), (-1, 1, 0), (-1, -1, 4)], -1, -1, 4, 4, 0, 0, 0, 0, 24, 0, 0, 0,
   [⟨-2, -2, 0, 34, [alongK 30 12 0, alongK 30 13 0, [.f ⟨12, 14, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨12, 14, 1, 0, 2, 0, 0, 0, 0⟩], alongK 12 0 0], alongK 30 13 2⟩,
    ⟨-2, -2, 1, 33, [alongK 30 13 0, rayLocal 3 0, alongK 12 0 0, alongK 12 1 0], rayLocal 3 1⟩,
    ⟨-2, -2, 2, 23, [alongK 30 14 0, rayLocal 4 0, [fixedTarget 28 0 0, .f ⟨30, 0, 1, 0, 0, 0, 0, 0, 0⟩], alongK 12 2 0], [fixedTarget 28 0 2, .f ⟨30, 0, 1, 0, 0, 0, 0, 0, 2⟩]⟩,
    ⟨-2, -2, 3, 32, [alongK 30 15 0, rayLocal 1 0, rayLocal 5 0, alongK 12 3 0], rayLocal 5 1⟩,
    ⟨-2, -2, 4, 24, [alongK 30 16 0, rayLocal 2 0, rayLocal 6 0, alongK 12 4 0], rayLocal 2 1⟩,
    ⟨-2, -2, 5, 31, [alongK 30 17 0, rayLocal 3 0, rayLocal 7 0, alongK 12 5 0], rayLocal 7 1⟩,
    ⟨-2, -2, 6, 25, [alongK 30 18 0, alongK 30 21 0, rayLocal 4 0, rayLocal 9 0, alongK 12 6 0], rayLocal 4 2⟩,
    ⟨-2, -2, 7, 30, [alongK 30 19 0, rayLocal 5 0, rayLocal 8 0, alongK 12 7 0, alongK 12 8 0], rayLocal 8 2⟩,
    ⟨-2, -2, 8, 29, [alongK 30 19 0, alongK 30 20 0, rayLocal 7 0, rayLocal 10 0, alongK 12 8 0], rayLocal 10 2⟩,
    ⟨-2, -2, 9, 26, [alongK 30 21 0, rayLocal 6 0, rayLocal 11 0, alongK 12 6 0, alongK 12 9 0], rayLocal 6 3⟩,
    ⟨-2, -2, 10, 28, [alongK 30 22 0, alongK 30 23 0, rayLocal 8 0, rayLocal 11 0, alongK 12 10 0], alongK 30 23 3⟩,
    ⟨-2, -2, 11, 27, [alongK 30 23 0, rayLocal 9 0, rayLocal 10 0, alongK 12 10 0, alongK 12 11 0], rayLocal 9 2⟩,
    ⟨-3, -3, 0, 46, [alongK 30 0 0, alongK 30 1 0, [.f ⟨12, 2, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨12, 2, 1, 0, 2, 0, 0, 0, 0⟩], [.f ⟨12, 12, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨12, 12, 1, 0, 2, 0, 0, 0, 0⟩]], alongK 30 1 2⟩,
    ⟨-3, -3, 1, 45, [alongK 30 1 0, rayLocal 15 0, [.f ⟨12, 12, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨12, 12, 1, 0, 2, 0, 0, 0, 0⟩], [.f ⟨12, 13, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨12, 13, 1, 0, 2, 0, 0, 0, 0⟩]], rayLocal 15 1⟩,
    ⟨-3, -3, 2, 35, [alongK 30 2 0, rayLocal 16 0, alongK 30 12 0, [.f ⟨12, 14, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨12, 14, 1, 0, 2, 0, 0, 0, 0⟩]], alongK 30 12 2⟩,
    ⟨-3, -3, 3, 44, [alongK 30 3 0, rayLocal 13 0, rayLocal 17 0, [.f ⟨12, 15, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨12, 15, 1, 0, 2, 0, 0, 0, 0⟩]], rayLocal 17 1⟩,
    ⟨-3, -3, 4, 36, [alongK 30 4 0, rayLocal 14 0, rayLocal 18 0, [.f ⟨12, 16, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨12, 16, 1, 0, 2, 0, 0, 0, 0⟩]], rayLocal 14 1⟩,
    ⟨-3, -3, 5, 43, [alongK 30 5 0, rayLocal 15 0, rayLocal 19 0, [.f ⟨12, 17, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨12, 17, 1, 0, 2, 0, 0, 0, 0⟩]], rayLocal 19 1⟩,
    ⟨-3, -3, 6, 37, [alongK 30 6 0, alongK 30 9 0, rayLocal 16 0, rayLocal 21 0, [.f ⟨12, 18, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨12, 18, 1, 0, 2, 0, 0, 0, 0⟩]], rayLocal 16 2⟩,
    ⟨-3, -3, 7, 42, [alongK 30 7 0, rayLocal 17 0, rayLocal 20 0, [.f ⟨12, 19, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨12, 19, 1, 0, 2, 0, 0, 0, 0⟩], [.f ⟨12, 20, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨12, 20, 1, 0, 2, 0, 0, 0, 0⟩]], rayLocal 20 2⟩,
    ⟨-3, -3, 8, 41, [alongK 30 7 0, alongK 30 8 0, rayLocal 19 0, rayLocal 22 0, [.f ⟨12, 20, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨12, 20, 1, 0, 2, 0, 0, 0, 0⟩]], rayLocal 22 2⟩,
    ⟨-3, -3, 9, 38, [alongK 30 9 0, rayLocal 18 0, rayLocal 23 0, [.f ⟨12, 18, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨12, 18, 1, 0, 2, 0, 0, 0, 0⟩], [.f ⟨12, 21, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨12, 21, 1, 0, 2, 0, 0, 0, 0⟩]], rayLocal 18 3⟩,
    ⟨-3, -3, 10, 40, [alongK 30 10 0, alongK 30 11 0, rayLocal 20 0, rayLocal 23 0, [.f ⟨12, 22, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨12, 22, 1, 0, 2, 0, 0, 0, 0⟩]], alongK 30 11 3⟩,
    ⟨-3, -3, 11, 39, [alongK 30 11 0, rayLocal 21 0, rayLocal 22 0, [.f ⟨12, 22, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨12, 22, 1, 0, 2, 0, 0, 0, 0⟩], [.f ⟨12, 23, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨12, 23, 1, 0, 2, 0, 0, 0, 0⟩]], rayLocal 21 2⟩]⟩,
  ⟨0, 0, 0, 0, 0, [(1, 2, 0), (-1, -2, 0), (2, -1, 1), (-2, 1, -5)], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   [⟨2, -1, 0, 22, [[fixedTarget 13 0 0], [fixedTarget 13 1 0], [fixedTarget 14 98 0], [fixedTarget 15 0 0]], [fixedTarget 13 1 2]⟩,
    ⟨2, -1, 1, 21, [[fixedTarget 13 1 0], [.s 3 0], [fixedTarget 15 0 0], [fixedTarget 15 1 0]], [.s 3 1]⟩,
    ⟨2, -1, 2, 11, [[fixedTarget 13 2 0], [.s 4 0], [fixedTarget 5 12 0], [fixedTarget 15 2 0]], [fixedTarget 5 12 2]⟩,
    ⟨2, -1, 3, 20, [[fixedTarget 13 3 0], [.s 1 0], [.s 5 0], [fixedTarget 15 3 0]], [.s 5 1]⟩,
    ⟨2, -1, 4, 12, [[fixedTarget 13 4 0], [.s 2 0], [.s 6 0], [fixedTarget 15 4 0]], [.s 2 1]⟩,
    ⟨2, -1, 5, 19, [[fixedTarget 13 5 0], [.s 3 0], [.s 7 0], [fixedTarget 15 5 0]], [.s 7 1]⟩,
    ⟨2, -1, 6, 13, [[fixedTarget 13 6 0], [fixedTarget 13 9 0], [.s 4 0], [.s 9 0], [fixedTarget 15 6 0]], [.s 4 2]⟩,
    ⟨2, -1, 7, 18, [[fixedTarget 13 7 0], [.s 5 0], [.s 8 0], [fixedTarget 15 7 0], [fixedTarget 15 8 0]], [.s 8 2]⟩,
    ⟨2, -1, 8, 17, [[fixedTarget 13 7 0], [fixedTarget 13 8 0], [.s 7 0], [.s 10 0], [fixedTarget 15 8 0]], [.s 10 2]⟩,
    ⟨2, -1, 9, 14, [[fixedTarget 13 9 0], [.s 6 0], [.s 11 0], [fixedTarget 15 6 0], [fixedTarget 15 9 0]], [.s 6 3]⟩,
    ⟨2, -1, 10, 16, [[fixedTarget 13 10 0], [fixedTarget 13 11 0], [.s 8 0], [.s 11 0], [fixedTarget 15 10 0]], [fixedTarget 13 11 3]⟩,
    ⟨2, -1, 11, 15, [[fixedTarget 13 11 0], [.s 9 0], [.s 10 0], [fixedTarget 15 10 0], [fixedTarget 15 11 0]], [.s 9 2]⟩]⟩,
  ⟨1, 4, -2, 0, 0, [(1, 2, 0), (-1, -2, 0), (2, -1, 10)], 2, -1, 10, 10, 0, 0, 0, 0, 24, 0, 0, 0,
   [⟨4, -2, 0, 34, [alongK 13 12 0, alongK 13 13 0, alongJ 14 134 0, alongK 16 0 0], alongK 13 13 2⟩,
    ⟨4, -2, 1, 33, [alongK 13 13 0, rayLocal 3 0, alongK 16 0 0, alongK 16 1 0], rayLocal 3 1⟩,
    ⟨4, -2, 2, 23, [alongK 13 14 0, rayLocal 4 0, [fixedTarget 17 0 0, .f ⟨18, 24, 1, 0, 0, 0, 0, 0, 0⟩], alongK 16 2 0], [fixedTarget 17 0 2, .f ⟨18, 24, 1, 0, 0, 0, 0, 0, 2⟩]⟩,
    ⟨4, -2, 3, 32, [alongK 13 15 0, rayLocal 1 0, rayLocal 5 0, alongK 16 3 0], rayLocal 5 1⟩,
    ⟨4, -2, 4, 24, [alongK 13 16 0, rayLocal 2 0, rayLocal 6 0, alongK 16 4 0], rayLocal 2 1⟩,
    ⟨4, -2, 5, 31, [alongK 13 17 0, rayLocal 3 0, rayLocal 7 0, alongK 16 5 0], rayLocal 7 1⟩,
    ⟨4, -2, 6, 25, [alongK 13 18 0, alongK 13 21 0, rayLocal 4 0, rayLocal 9 0, alongK 16 6 0], rayLocal 4 2⟩,
    ⟨4, -2, 7, 30, [alongK 13 19 0, rayLocal 5 0, rayLocal 8 0, alongK 16 7 0, alongK 16 8 0], rayLocal 8 2⟩,
    ⟨4, -2, 8, 29, [alongK 13 19 0, alongK 13 20 0, rayLocal 7 0, rayLocal 10 0, alongK 16 8 0], rayLocal 10 2⟩,
    ⟨4, -2, 9, 26, [alongK 13 21 0, rayLocal 6 0, rayLocal 11 0, alongK 16 6 0, alongK 16 9 0], rayLocal 6 3⟩,
    ⟨4, -2, 10, 28, [alongK 13 22 0, alongK 13 23 0, rayLocal 8 0, rayLocal 11 0, alongK 16 10 0], alongK 13 23 3⟩,
    ⟨4, -2, 11, 27, [alongK 13 23 0, rayLocal 9 0, rayLocal 10 0, alongK 16 10 0, alongK 16 11 0], rayLocal 9 2⟩,
    ⟨6, -3, 0, 46, [[.f ⟨13, 0, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨13, 0, 1, 0, 2, 0, 0, 0, 0⟩], [.f ⟨13, 1, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨13, 1, 1, 0, 2, 0, 0, 0, 0⟩], [.f ⟨14, 98, 0, 0, 0, 0, 0, 1, 0⟩, .f ⟨14, 98, 0, 0, 0, 1, 0, 2, 0⟩], alongK 16 12 0], [.f ⟨13, 1, 0, 0, 1, 0, 0, 0, 2⟩, .f ⟨13, 1, 1, 0, 2, 0, 0, 0, 2⟩]⟩,
    ⟨6, -3, 1, 45, [[.f ⟨13, 1, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨13, 1, 1, 0, 2, 0, 0, 0, 0⟩], rayLocal 15 0, alongK 16 12 0, alongK 16 13 0], rayLocal 15 1⟩,
    ⟨6, -3, 2, 35, [[.f ⟨13, 2, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨13, 2, 1, 0, 2, 0, 0, 0, 0⟩], rayLocal 16 0, alongK 18 0 0, alongK 16 14 0], alongK 18 0 2⟩,
    ⟨6, -3, 3, 44, [[.f ⟨13, 3, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨13, 3, 1, 0, 2, 0, 0, 0, 0⟩], rayLocal 13 0, rayLocal 17 0, alongK 16 15 0], rayLocal 17 1⟩,
    ⟨6, -3, 4, 36, [[.f ⟨13, 4, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨13, 4, 1, 0, 2, 0, 0, 0, 0⟩], rayLocal 14 0, rayLocal 18 0, alongK 16 16 0], rayLocal 14 1⟩,
    ⟨6, -3, 5, 43, [[.f ⟨13, 5, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨13, 5, 1, 0, 2, 0, 0, 0, 0⟩], rayLocal 15 0, rayLocal 19 0, alongK 16 17 0], rayLocal 19 1⟩,
    ⟨6, -3, 6, 37, [[.f ⟨13, 6, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨13, 6, 1, 0, 2, 0, 0, 0, 0⟩], [.f ⟨13, 9, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨13, 9, 1, 0, 2, 0, 0, 0, 0⟩], rayLocal 16 0, rayLocal 21 0, alongK 16 18 0], rayLocal 16 2⟩,
    ⟨6, -3, 7, 42, [[.f ⟨13, 7, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨13, 7, 1, 0, 2, 0, 0, 0, 0⟩], rayLocal 17 0, rayLocal 20 0, alongK 16 19 0, alongK 16 20 0], rayLocal 20 2⟩,
    ⟨6, -3, 8, 41, [[.f ⟨13, 7, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨13, 7, 1, 0, 2, 0, 0, 0, 0⟩], [.f ⟨13, 8, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨13, 8, 1, 0, 2, 0, 0, 0, 0⟩], rayLocal 19 0, rayLocal 22 0, alongK 16 20 0], rayLocal 22 2⟩,
    ⟨6, -3, 9, 38, [[.f ⟨13, 9, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨13, 9, 1, 0, 2, 0, 0, 0, 0⟩], rayLocal 18 0, rayLocal 23 0, alongK 16 18 0, alongK 16 21 0], rayLocal 18 3⟩,
    ⟨6, -3, 10, 40, [[.f ⟨13, 10, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨13, 10, 1, 0, 2, 0, 0, 0, 0⟩], [.f ⟨13, 11, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨13, 11, 1, 0, 2, 0, 0, 0, 0⟩], rayLocal 20 0, rayLocal 23 0, alongK 16 22 0], [.f ⟨13, 11, 0, 0, 1, 0, 0, 0, 3⟩, .f ⟨13, 11, 1, 0, 2, 0, 0, 0, 3⟩]⟩,
    ⟨6, -3, 11, 39, [[.f ⟨13, 11, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨13, 11, 1, 0, 2, 0, 0, 0, 0⟩], rayLocal 21 0, rayLocal 22 0, alongK 16 22 0, alongK 16 23 0], rayLocal 21 2⟩]⟩,
  ⟨0, 0, 0, 0, 0, [(0, 1, 0), (0, -1, 0), (1, 0, 1), (-1, 0, -2)], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   [⟨1, 0, 0, 10, [[fixedTarget 0 0 0], [fixedTarget 0 1 0], [fixedTarget 13 2 0], [.s 12 0]], [fixedTarget 0 1 2]⟩,
    ⟨1, 0, 1, 9, [[fixedTarget 0 1 0], [.s 3 0], [.s 12 0], [.s 13 0]], [.s 3 1]⟩,
    ⟨1, 0, 2, 2, [[fixedTarget 0 2 0], [.s 4 0], [fixedTarget 7 0 0], [.s 14 0]], [fixedTarget 0 2 3]⟩,
    ⟨1, 0, 3, 8, [[fixedTarget 0 3 0], [.s 1 0], [.s 5 0], [.s 15 0]], [.s 5 1]⟩,
    ⟨1, 0, 4, 1, [[fixedTarget 0 4 0], [.s 2 0], [.s 6 0], [.s 16 0]], [fixedTarget 0 4 3]⟩,
    ⟨1, 0, 5, 7, [[fixedTarget 0 5 0], [.s 3 0], [.s 7 0], [.s 17 0]], [.s 7 1]⟩,
    ⟨1, 0, 6, 2, [[fixedTarget 0 6 0], [fixedTarget 0 9 0], [.s 4 0], [.s 9 0], [.s 18 0]], [fixedTarget 0 6 4]⟩,
    ⟨1, 0, 7, 6, [[fixedTarget 0 7 0], [.s 5 0], [.s 8 0], [.s 19 0], [.s 20 0]], [.s 8 2]⟩,
    ⟨1, 0, 8, 5, [[fixedTarget 0 7 0], [fixedTarget 0 8 0], [.s 7 0], [.s 10 0], [.s 20 0]], [.s 10 2]⟩,
    ⟨1, 0, 9, 3, [[fixedTarget 0 9 0], [.s 6 0], [.s 11 0], [.s 18 0], [.s 21 0]], [fixedTarget 0 9 4]⟩,
    ⟨1, 0, 10, 4, [[fixedTarget 0 10 0], [fixedTarget 0 11 0], [.s 8 0], [.s 11 0], [.s 22 0]], [fixedTarget 0 11 3]⟩,
    ⟨1, 0, 11, 4, [[fixedTarget 0 11 0], [.s 9 0], [.s 10 0], [.s 22 0], [.s 23 0]], [fixedTarget 0 11 4]⟩,
    ⟨2, 0, 0, 10, [[.s 0 0], [.s 1 0], [fixedTarget 3 2 0], [fixedTarget 6 0 0]], [.s 1 2]⟩,
    ⟨2, 0, 1, 10, [[.s 1 0], [.s 15 0], [fixedTarget 6 0 0], [fixedTarget 6 1 0]], [.s 1 3]⟩,
    ⟨2, 0, 2, 3, [[.s 2 0], [.s 16 0], [fixedTarget 19 0 0], [fixedTarget 6 2 0]], [.s 2 3]⟩,
    ⟨2, 0, 3, 9, [[.s 3 0], [.s 13 0], [.s 17 0], [fixedTarget 6 3 0]], [.s 3 3]⟩,
    ⟨2, 0, 4, 2, [[.s 4 0], [.s 14 0], [.s 18 0], [fixedTarget 6 4 0]], [.s 4 3]⟩,
    ⟨2, 0, 5, 8, [[.s 5 0], [.s 15 0], [.s 19 0], [fixedTarget 6 5 0]], [.s 5 3]⟩,
    ⟨2, 0, 6, 3, [[.s 6 0], [.s 9 0], [.s 16 0], [.s 21 0], [fixedTarget 6 6 0]], [.s 6 4]⟩,
    ⟨2, 0, 7, 7, [[.s 7 0], [.s 17 0], [.s 20 0], [fixedTarget 6 7 0], [fixedTarget 6 8 0]], [.s 7 3]⟩,
    ⟨2, 0, 8, 6, [[.s 7 0], [.s 8 0], [.s 19 0], [.s 22 0], [fixedTarget 6 8 0]], [.s 8 4]⟩,
    ⟨2, 0, 9, 4, [[.s 9 0], [.s 18 0], [.s 23 0], [fixedTarget 6 6 0], [fixedTarget 6 9 0]], [.s 9 4]⟩,
    ⟨2, 0, 10, 5, [[.s 10 0], [.s 11 0], [.s 20 0], [.s 23 0], [fixedTarget 6 10 0]], [.s 10 4]⟩,
    ⟨2, 0, 11, 5, [[.s 11 0], [.s 21 0], [.s 22 0], [fixedTarget 6 10 0], [fixedTarget 6 11 0]], [.s 11 4]⟩]⟩,
  ⟨1, 2, 0, 0, 0, [(0, 1, 0), (0, -1, 0), (1, 0, 3)], 1, 0, 3, 2, 0, 0, 0, 0, 2, 0, 0, 0,
   [⟨3, 0, 0, 11, [[fixedTarget 5 12 0, .s 12 0], [fixedTarget 5 13 0, .s 13 0], [fixedTarget 15 2 0, .f ⟨17, 14, 1, 0, 0, 0, 0, 0, 0⟩], rayLocal 12 0], [fixedTarget 5 12 3, .s 12 3]⟩,
    ⟨3, 0, 1, 11, [[fixedTarget 5 13 0, .s 13 0], rayLocal 3 0, rayLocal 12 0, rayLocal 13 0], [fixedTarget 5 13 3, .s 13 3]⟩,
    ⟨3, 0, 2, 4, [[fixedTarget 5 14 0, .s 14 0], rayLocal 4 0, alongK 19 12 0, rayLocal 14 0], [fixedTarget 5 14 3, .s 14 3]⟩,
    ⟨3, 0, 3, 10, [[fixedTarget 5 15 0, .s 15 0], rayLocal 1 0, rayLocal 5 0, rayLocal 15 0], [fixedTarget 5 15 3, .s 15 3]⟩,
    ⟨3, 0, 4, 3, [[fixedTarget 5 16 0, .s 16 0], rayLocal 2 0, rayLocal 6 0, rayLocal 16 0], [fixedTarget 5 16 3, .s 16 3]⟩,
    ⟨3, 0, 5, 9, [[fixedTarget 5 17 0, .s 17 0], rayLocal 3 0, rayLocal 7 0, rayLocal 17 0], [fixedTarget 5 17 3, .s 17 3]⟩,
    ⟨3, 0, 6, 4, [[fixedTarget 5 18 0, .s 18 0], [fixedTarget 5 21 0, .s 21 0], rayLocal 4 0, rayLocal 9 0, rayLocal 18 0], [fixedTarget 5 18 4, .s 18 4]⟩,
    ⟨3, 0, 7, 8, [[fixedTarget 5 19 0, .s 19 0], rayLocal 5 0, rayLocal 8 0, rayLocal 19 0, rayLocal 20 0], [fixedTarget 5 19 3, .s 19 3]⟩,
    ⟨3, 0, 8, 7, [[fixedTarget 5 19 0, .s 19 0], [fixedTarget 5 20 0, .s 20 0], rayLocal 7 0, rayLocal 10 0, rayLocal 20 0], [fixedTarget 5 20 4, .s 20 4]⟩,
    ⟨3, 0, 9, 5, [[fixedTarget 5 21 0, .s 21 0], rayLocal 6 0, rayLocal 11 0, rayLocal 18 0, rayLocal 21 0], [fixedTarget 5 21 4, .s 21 4]⟩,
    ⟨3, 0, 10, 6, [[fixedTarget 5 22 0, .s 22 0], [fixedTarget 5 23 0, .s 23 0], rayLocal 8 0, rayLocal 11 0, rayLocal 22 0], [fixedTarget 5 22 4, .s 22 4]⟩,
    ⟨3, 0, 11, 6, [[fixedTarget 5 23 0, .s 23 0], rayLocal 9 0, rayLocal 10 0, rayLocal 22 0, rayLocal 23 0], [fixedTarget 5 23 4, .s 23 4]⟩,
    ⟨4, 0, 0, 12, [rayLocal 0 0, rayLocal 1 0, alongK 17 2 0, rayLocal 0 0], rayLocal 0 3⟩,
    ⟨4, 0, 1, 12, [rayLocal 1 0, rayLocal 15 0, rayLocal 0 0, rayLocal 1 0], rayLocal 1 3⟩,
    ⟨4, 0, 2, 5, [rayLocal 2 0, rayLocal 16 0, [.f ⟨19, 0, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨19, 0, 1, 0, 2, 0, 0, 0, 0⟩], rayLocal 2 0], rayLocal 2 3⟩,
    ⟨4, 0, 3, 11, [rayLocal 3 0, rayLocal 13 0, rayLocal 17 0, rayLocal 3 0], rayLocal 3 3⟩,
    ⟨4, 0, 4, 4, [rayLocal 4 0, rayLocal 14 0, rayLocal 18 0, rayLocal 4 0], rayLocal 4 3⟩,
    ⟨4, 0, 5, 10, [rayLocal 5 0, rayLocal 15 0, rayLocal 19 0, rayLocal 5 0], rayLocal 5 3⟩,
    ⟨4, 0, 6, 5, [rayLocal 6 0, rayLocal 9 0, rayLocal 16 0, rayLocal 21 0, rayLocal 6 0], rayLocal 6 4⟩,
    ⟨4, 0, 7, 9, [rayLocal 7 0, rayLocal 17 0, rayLocal 20 0, rayLocal 7 0, rayLocal 8 0], rayLocal 7 3⟩,
    ⟨4, 0, 8, 8, [rayLocal 7 0, rayLocal 8 0, rayLocal 19 0, rayLocal 22 0, rayLocal 8 0], rayLocal 8 4⟩,
    ⟨4, 0, 9, 6, [rayLocal 9 0, rayLocal 18 0, rayLocal 23 0, rayLocal 6 0, rayLocal 9 0], rayLocal 9 4⟩,
    ⟨4, 0, 10, 7, [rayLocal 10 0, rayLocal 11 0, rayLocal 20 0, rayLocal 23 0, rayLocal 10 0], rayLocal 10 4⟩,
    ⟨4, 0, 11, 7, [rayLocal 11 0, rayLocal 21 0, rayLocal 22 0, rayLocal 10 0, rayLocal 11 0], rayLocal 11 4⟩]⟩,
  ⟨1, 1, 1, 0, 0, [(-1, 1, 0), (1, -1, 0), (1, 1, 2)], 1, 1, 2, 2, 0, 0, 0, 0, 12, 0, 0, 0,
   [⟨1, 1, 0, 3, [alongK 21 0 0, alongK 21 1 0, [fixedTarget 5 2 0, .f ⟨19, 2, 0, 0, 0, 1, 0, 0, 0⟩], alongJ 19 0 0], alongK 21 0 3⟩,
    ⟨1, 1, 1, 5, [alongK 21 1 0, rayLocal 3 0, alongJ 19 0 0, alongJ 19 1 0], alongK 21 1 3⟩,
    ⟨1, 1, 2, 13, [alongK 21 2 0, rayLocal 4 0, [.f ⟨21, 0, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨21, 0, 1, 0, 2, 0, 0, 0, 0⟩], alongJ 19 2 0], rayLocal 4 1⟩,
    ⟨1, 1, 3, 6, [alongK 21 3 0, rayLocal 1 0, rayLocal 5 0, alongJ 19 3 0], alongK 21 3 3⟩,
    ⟨1, 1, 4, 12, [alongK 21 4 0, rayLocal 2 0, rayLocal 6 0, alongJ 19 4 0], rayLocal 6 2⟩,
    ⟨1, 1, 5, 7, [alongK 21 5 0, rayLocal 3 0, rayLocal 7 0, alongJ 19 5 0], alongK 21 5 3⟩,
    ⟨1, 1, 6, 11, [alongK 21 6 0, alongK 21 9 0, rayLocal 4 0, rayLocal 9 0, alongJ 19 6 0], alongK 21 9 3⟩,
    ⟨1, 1, 7, 8, [alongK 21 7 0, rayLocal 5 0, rayLocal 8 0, alongJ 19 7 0, alongJ 19 8 0], alongK 21 7 3⟩,
    ⟨1, 1, 8, 8, [alongK 21 7 0, alongK 21 8 0, rayLocal 7 0, rayLocal 10 0, alongJ 19 8 0], alongK 21 7 4⟩,
    ⟨1, 1, 9, 11, [alongK 21 9 0, rayLocal 6 0, rayLocal 11 0, alongJ 19 6 0, alongJ 19 9 0], alongK 21 9 4⟩,
    ⟨1, 1, 10, 9, [alongK 21 10 0, alongK 21 11 0, rayLocal 8 0, rayLocal 11 0, alongJ 19 10 0], alongK 21 10 4⟩,
    ⟨1, 1, 11, 10, [alongK 21 11 0, rayLocal 9 0, rayLocal 10 0, alongJ 19 10 0, alongJ 19 11 0], alongK 21 11 4⟩]⟩,
  ⟨0, 0, 0, 0, 0, [(-1, -2, 0), (1, 2, 0), (-2, 1, 1), (2, -1, -5)], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   [⟨-2, 1, 0, 4, [[fixedTarget 24 0 0], [fixedTarget 24 1 0], [fixedTarget 10 14 0], [fixedTarget 20 0 0]], [fixedTarget 10 14 2]⟩,
    ⟨-2, 1, 1, 4, [[fixedTarget 24 1 0], [.s 3 0], [fixedTarget 20 0 0], [fixedTarget 20 1 0]], [fixedTarget 20 0 1]⟩,
    ⟨-2, 1, 2, 13, [[fixedTarget 24 2 0], [.s 4 0], [fixedTarget 23 0 0], [fixedTarget 20 2 0]], [.s 4 1]⟩,
    ⟨-2, 1, 3, 5, [[fixedTarget 24 3 0], [.s 1 0], [.s 5 0], [fixedTarget 20 3 0]], [.s 1 1]⟩,
    ⟨-2, 1, 4, 12, [[fixedTarget 24 4 0], [.s 2 0], [.s 6 0], [fixedTarget 20 4 0]], [.s 6 2]⟩,
    ⟨-2, 1, 5, 6, [[fixedTarget 24 5 0], [.s 3 0], [.s 7 0], [fixedTarget 20 5 0]], [.s 3 2]⟩,
    ⟨-2, 1, 6, 11, [[fixedTarget 24 6 0], [fixedTarget 24 9 0], [.s 4 0], [.s 9 0], [fixedTarget 20 6 0]], [.s 9 1]⟩,
    ⟨-2, 1, 7, 7, [[fixedTarget 24 7 0], [.s 5 0], [.s 8 0], [fixedTarget 20 7 0], [fixedTarget 20 8 0]], [.s 5 2]⟩,
    ⟨-2, 1, 8, 8, [[fixedTarget 24 7 0], [fixedTarget 24 8 0], [.s 7 0], [.s 10 0], [fixedTarget 20 8 0]], [.s 7 2]⟩,
    ⟨-2, 1, 9, 10, [[fixedTarget 24 9 0], [.s 6 0], [.s 11 0], [fixedTarget 20 6 0], [fixedTarget 20 9 0]], [.s 11 1]⟩,
    ⟨-2, 1, 10, 9, [[fixedTarget 24 10 0], [fixedTarget 24 11 0], [.s 8 0], [.s 11 0], [fixedTarget 20 10 0]], [.s 8 3]⟩,
    ⟨-2, 1, 11, 9, [[fixedTarget 24 11 0], [.s 9 0], [.s 10 0], [fixedTarget 20 10 0], [fixedTarget 20 11 0]], [fixedTarget 20 10 1]⟩]⟩,
  ⟨1, -2, 1, 0, 0, [(-1, -2, 0), (1, 2, 0), (-2, 1, 10)], -2, 1, 10, 5, 0, 0, 0, 0, 12, 0, 0, 0,
   [⟨-4, 2, 0, 16, [alongK 25 0 0, alongK 25 1 0, [fixedTarget 26 14 0, .f ⟨27, 14, 1, 0, 0, 0, 0, 0, 0⟩], alongK 22 0 0], [fixedTarget 26 14 2, .f ⟨27, 14, 1, 0, 0, 0, 0, 0, 2⟩]⟩,
    ⟨-4, 2, 1, 16, [alongK 25 1 0, rayLocal 3 0, alongK 22 0 0, alongK 22 1 0], alongK 22 0 1⟩,
    ⟨-4, 2, 2, 25, [alongK 25 2 0, rayLocal 4 0, [.f ⟨23, 0, 0, 0, 0, 0, 0, 1, 0⟩, .f ⟨23, 0, 0, 0, 0, 1, 0, 2, 0⟩], alongK 22 2 0], rayLocal 4 1⟩,
    ⟨-4, 2, 3, 17, [alongK 25 3 0, rayLocal 1 0, rayLocal 5 0, alongK 22 3 0], rayLocal 1 1⟩,
    ⟨-4, 2, 4, 24, [alongK 25 4 0, rayLocal 2 0, rayLocal 6 0, alongK 22 4 0], rayLocal 6 2⟩,
    ⟨-4, 2, 5, 18, [alongK 25 5 0, rayLocal 3 0, rayLocal 7 0, alongK 22 5 0], rayLocal 3 2⟩,
    ⟨-4, 2, 6, 23, [alongK 25 6 0, alongK 25 9 0, rayLocal 4 0, rayLocal 9 0, alongK 22 6 0], rayLocal 9 1⟩,
    ⟨-4, 2, 7, 19, [alongK 25 7 0, rayLocal 5 0, rayLocal 8 0, alongK 22 7 0, alongK 22 8 0], rayLocal 5 2⟩,
    ⟨-4, 2, 8, 20, [alongK 25 7 0, alongK 25 8 0, rayLocal 7 0, rayLocal 10 0, alongK 22 8 0], rayLocal 7 2⟩,
    ⟨-4, 2, 9, 22, [alongK 25 9 0, rayLocal 6 0, rayLocal 11 0, alongK 22 6 0, alongK 22 9 0], rayLocal 11 1⟩,
    ⟨-4, 2, 10, 21, [alongK 25 10 0, alongK 25 11 0, rayLocal 8 0, rayLocal 11 0, alongK 22 10 0], rayLocal 8 3⟩,
    ⟨-4, 2, 11, 21, [alongK 25 11 0, rayLocal 9 0, rayLocal 10 0, alongK 22 10 0, alongK 22 11 0], alongK 22 10 1⟩]⟩,
  ⟨0, 0, 0, 0, 0, [(0, -1, 0), (0, 1, 0), (-1, 0, 1), (1, 0, -2)], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   [⟨-1, 0, 0, 10, [[.s 12 0], [.s 13 0], [fixedTarget 1 2 0], [fixedTarget 0 0 0]], [.s 13 2]⟩,
    ⟨-1, 0, 1, 9, [[.s 13 0], [.s 3 0], [fixedTarget 0 0 0], [fixedTarget 0 1 0]], [.s 3 1]⟩,
    ⟨-1, 0, 2, 2, [[.s 14 0], [.s 4 0], [fixedTarget 20 0 0], [fixedTarget 0 2 0]], [.s 4 1]⟩,
    ⟨-1, 0, 3, 8, [[.s 15 0], [.s 1 0], [.s 5 0], [fixedTarget 0 3 0]], [.s 5 1]⟩,
    ⟨-1, 0, 4, 1, [[.s 16 0], [.s 2 0], [.s 6 0], [fixedTarget 0 4 0]], [fixedTarget 0 4 0]⟩,
    ⟨-1, 0, 5, 7, [[.s 17 0], [.s 3 0], [.s 7 0], [fixedTarget 0 5 0]], [.s 7 1]⟩,
    ⟨-1, 0, 6, 2, [[.s 18 0], [.s 21 0], [.s 4 0], [.s 9 0], [fixedTarget 0 6 0]], [.s 4 2]⟩,
    ⟨-1, 0, 7, 6, [[.s 19 0], [.s 5 0], [.s 8 0], [fixedTarget 0 7 0], [fixedTarget 0 8 0]], [.s 8 2]⟩,
    ⟨-1, 0, 8, 5, [[.s 19 0], [.s 20 0], [.s 7 0], [.s 10 0], [fixedTarget 0 8 0]], [.s 10 2]⟩,
    ⟨-1, 0, 9, 2, [[.s 21 0], [.s 6 0], [.s 11 0], [fixedTarget 0 6 0], [fixedTarget 0 9 0]], [fixedTarget 0 6 1]⟩,
    ⟨-1, 0, 10, 4, [[.s 22 0], [.s 23 0], [.s 8 0], [.s 11 0], [fixedTarget 0 10 0]], [.s 11 2]⟩,
    ⟨-1, 0, 11, 3, [[.s 23 0], [.s 9 0], [.s 10 0], [fixedTarget 0 10 0], [fixedTarget 0 11 0]], [.s 9 2]⟩,
    ⟨-2, 0, 0, 11, [[fixedTarget 11 0 0], [fixedTarget 11 1 0], [fixedTarget 28 2 0], [.s 0 0]], [fixedTarget 11 1 2]⟩,
    ⟨-2, 0, 1, 9, [[fixedTarget 11 1 0], [.s 15 0], [.s 0 0], [.s 1 0]], [.s 15 1]⟩,
    ⟨-2, 0, 2, 3, [[fixedTarget 11 2 0], [.s 16 0], [fixedTarget 8 0 0], [.s 2 0]], [.s 16 1]⟩,
    ⟨-2, 0, 3, 8, [[fixedTarget 11 3 0], [.s 13 0], [.s 17 0], [.s 3 0]], [.s 17 1]⟩,
    ⟨-2, 0, 4, 2, [[fixedTarget 11 4 0], [.s 14 0], [.s 18 0], [.s 4 0]], [.s 4 0]⟩,
    ⟨-2, 0, 5, 7, [[fixedTarget 11 5 0], [.s 15 0], [.s 19 0], [.s 5 0]], [.s 19 1]⟩,
    ⟨-2, 0, 6, 3, [[fixedTarget 11 6 0], [fixedTarget 11 9 0], [.s 16 0], [.s 21 0], [.s 6 0]], [.s 16 2]⟩,
    ⟨-2, 0, 7, 6, [[fixedTarget 11 7 0], [.s 17 0], [.s 20 0], [.s 7 0], [.s 8 0]], [.s 8 0]⟩,
    ⟨-2, 0, 8, 6, [[fixedTarget 11 7 0], [fixedTarget 11 8 0], [.s 19 0], [.s 22 0], [.s 8 0]], [.s 22 2]⟩,
    ⟨-2, 0, 9, 3, [[fixedTarget 11 9 0], [.s 18 0], [.s 23 0], [.s 6 0], [.s 9 0]], [.s 6 1]⟩,
    ⟨-2, 0, 10, 5, [[fixedTarget 11 10 0], [fixedTarget 11 11 0], [.s 20 0], [.s 23 0], [.s 10 0]], [.s 23 2]⟩,
    ⟨-2, 0, 11, 4, [[fixedTarget 11 11 0], [.s 21 0], [.s 22 0], [.s 10 0], [.s 11 0]], [.s 21 2]⟩]⟩,
  ⟨1, -2, 0, 0, 0, [(0, -1, 0), (0, 1, 0), (-1, 0, 3)], -1, 0, 3, 2, 0, 0, 0, 0, 2, 0, 0, 0,
   [⟨-3, 0, 0, 12, [rayLocal 12 0, rayLocal 13 0, alongK 29 14 0, [fixedTarget 10 12 0, .s 12 0]], rayLocal 13 2⟩,
    ⟨-3, 0, 1, 10, [rayLocal 13 0, rayLocal 3 0, [fixedTarget 10 12 0, .s 12 0], [fixedTarget 10 13 0, .s 13 0]], rayLocal 3 1⟩,
    ⟨-3, 0, 2, 4, [rayLocal 14 0, rayLocal 4 0, [fixedTarget 24 0 0, .f ⟨26, 0, 1, 0, 0, 0, 0, 0, 0⟩], [fixedTarget 10 14 0, .s 14 0]], rayLocal 4 1⟩,
    ⟨-3, 0, 3, 9, [rayLocal 15 0, rayLocal 1 0, rayLocal 5 0, [fixedTarget 10 15 0, .s 15 0]], rayLocal 5 1⟩,
    ⟨-3, 0, 4, 3, [rayLocal 16 0, rayLocal 2 0, rayLocal 6 0, [fixedTarget 10 16 0, .s 16 0]], [fixedTarget 10 16 0, .s 16 0]⟩,
    ⟨-3, 0, 5, 8, [rayLocal 17 0, rayLocal 3 0, rayLocal 7 0, [fixedTarget 10 17 0, .s 17 0]], rayLocal 7 1⟩,
    ⟨-3, 0, 6, 4, [rayLocal 18 0, rayLocal 21 0, rayLocal 4 0, rayLocal 9 0, [fixedTarget 10 18 0, .s 18 0]], rayLocal 4 2⟩,
    ⟨-3, 0, 7, 7, [rayLocal 19 0, rayLocal 5 0, rayLocal 8 0, [fixedTarget 10 19 0, .s 19 0], [fixedTarget 10 20 0, .s 20 0]], [fixedTarget 10 19 0, .s 19 0]⟩,
    ⟨-3, 0, 8, 7, [rayLocal 19 0, rayLocal 20 0, rayLocal 7 0, rayLocal 10 0, [fixedTarget 10 20 0, .s 20 0]], rayLocal 10 2⟩,
    ⟨-3, 0, 9, 4, [rayLocal 21 0, rayLocal 6 0, rayLocal 11 0, [fixedTarget 10 18 0, .s 18 0], [fixedTarget 10 21 0, .s 21 0]], [fixedTarget 10 18 1, .s 18 1]⟩,
    ⟨-3, 0, 10, 6, [rayLocal 22 0, rayLocal 23 0, rayLocal 8 0, rayLocal 11 0, [fixedTarget 10 22 0, .s 22 0]], rayLocal 11 2⟩,
    ⟨-3, 0, 11, 5, [rayLocal 23 0, rayLocal 9 0, rayLocal 10 0, [fixedTarget 10 22 0, .s 22 0], [fixedTarget 10 23 0, .s 23 0]], rayLocal 9 2⟩,
    ⟨-4, 0, 0, 13, [rayLocal 0 0, rayLocal 1 0, alongK 29 2 0, rayLocal 0 0], rayLocal 1 2⟩,
    ⟨-4, 0, 1, 11, [rayLocal 1 0, rayLocal 15 0, rayLocal 0 0, rayLocal 1 0], rayLocal 15 1⟩,
    ⟨-4, 0, 2, 5, [rayLocal 2 0, rayLocal 16 0, alongK 26 12 0, rayLocal 2 0], rayLocal 16 1⟩,
    ⟨-4, 0, 3, 10, [rayLocal 3 0, rayLocal 13 0, rayLocal 17 0, rayLocal 3 0], rayLocal 17 1⟩,
    ⟨-4, 0, 4, 4, [rayLocal 4 0, rayLocal 14 0, rayLocal 18 0, rayLocal 4 0], rayLocal 4 0⟩,
    ⟨-4, 0, 5, 9, [rayLocal 5 0, rayLocal 15 0, rayLocal 19 0, rayLocal 5 0], rayLocal 19 1⟩,
    ⟨-4, 0, 6, 5, [rayLocal 6 0, rayLocal 9 0, rayLocal 16 0, rayLocal 21 0, rayLocal 6 0], rayLocal 16 2⟩,
    ⟨-4, 0, 7, 8, [rayLocal 7 0, rayLocal 17 0, rayLocal 20 0, rayLocal 7 0, rayLocal 8 0], rayLocal 7 0⟩,
    ⟨-4, 0, 8, 8, [rayLocal 7 0, rayLocal 8 0, rayLocal 19 0, rayLocal 22 0, rayLocal 8 0], rayLocal 22 2⟩,
    ⟨-4, 0, 9, 5, [rayLocal 9 0, rayLocal 18 0, rayLocal 23 0, rayLocal 6 0, rayLocal 9 0], rayLocal 6 1⟩,
    ⟨-4, 0, 10, 7, [rayLocal 10 0, rayLocal 11 0, rayLocal 20 0, rayLocal 23 0, rayLocal 10 0], rayLocal 23 2⟩,
    ⟨-4, 0, 11, 6, [rayLocal 11 0, rayLocal 21 0, rayLocal 22 0, rayLocal 10 0, rayLocal 11 0], rayLocal 21 2⟩]⟩,
  ⟨1, -2, -2, 0, 0, [(-2, -4, 3), (2, -2, 1), (-2, 2, -2)], -2, -4, 3, 12, 0, 0, 0, 0, 24, 0, 0, 0,
   [⟨-1, -2, 0, 34, [alongK 2 0 0, alongK 2 1 0, alongK 14 2 0, alongK 14 24 0], alongK 2 1 2⟩,
    ⟨-1, -2, 1, 33, [alongK 2 1 0, rayLocal 3 0, alongK 14 24 0, alongK 14 25 0], rayLocal 3 1⟩,
    ⟨-1, -2, 2, 23, [alongK 2 2 0, rayLocal 4 0, [fixedTarget 1 0 0, .f ⟨2, 12, 1, 0, 0, 0, 0, 0, 0⟩], alongK 14 26 0], [fixedTarget 1 0 2, .f ⟨2, 12, 1, 0, 0, 0, 0, 0, 2⟩]⟩,
    ⟨-1, -2, 3, 32, [alongK 2 3 0, rayLocal 1 0, rayLocal 5 0, alongK 14 27 0], rayLocal 5 1⟩,
    ⟨-1, -2, 4, 24, [alongK 2 4 0, rayLocal 2 0, rayLocal 6 0, alongK 14 28 0], rayLocal 2 1⟩,
    ⟨-1, -2, 5, 31, [alongK 2 5 0, rayLocal 3 0, rayLocal 7 0, alongK 14 29 0], rayLocal 7 1⟩,
    ⟨-1, -2, 6, 25, [alongK 2 6 0, alongK 2 9 0, rayLocal 4 0, rayLocal 9 0, alongK 14 30 0], rayLocal 4 2⟩,
    ⟨-1, -2, 7, 30, [alongK 2 7 0, rayLocal 5 0, rayLocal 8 0, alongK 14 31 0, alongK 14 32 0], rayLocal 8 2⟩,
    ⟨-1, -2, 8, 29, [alongK 2 7 0, alongK 2 8 0, rayLocal 7 0, rayLocal 10 0, alongK 14 32 0], rayLocal 10 2⟩,
    ⟨-1, -2, 9, 26, [alongK 2 9 0, rayLocal 6 0, rayLocal 11 0, alongK 14 30 0, alongK 14 33 0], rayLocal 6 3⟩,
    ⟨-1, -2, 10, 28, [alongK 2 10 0, alongK 2 11 0, rayLocal 8 0, rayLocal 11 0, alongK 14 34 0], alongK 2 11 3⟩,
    ⟨-1, -2, 11, 27, [alongK 2 11 0, rayLocal 9 0, rayLocal 10 0, alongK 14 34 0, alongK 14 35 0], rayLocal 9 2⟩,
    ⟨0, -1, 0, 22, [[fixedTarget 1 0 0, .f ⟨2, 12, 1, 0, 0, 0, 0, 0, 0⟩], [fixedTarget 1 1 0, .f ⟨2, 13, 1, 0, 0, 0, 0, 0, 0⟩], alongK 14 26 0, [fixedTarget 13 0 0, .f ⟨14, 0, 1, 0, 0, 0, 0, 0, 0⟩]], [fixedTarget 1 1 2, .f ⟨2, 13, 1, 0, 0, 0, 0, 0, 2⟩]⟩,
    ⟨0, -1, 1, 21, [[fixedTarget 1 1 0, .f ⟨2, 13, 1, 0, 0, 0, 0, 0, 0⟩], rayLocal 15 0, [fixedTarget 13 0 0, .f ⟨14, 0, 1, 0, 0, 0, 0, 0, 0⟩], [fixedTarget 13 1 0, .f ⟨14, 1, 1, 0, 0, 0, 0, 0, 0⟩]], rayLocal 15 1⟩,
    ⟨0, -1, 2, 11, [[fixedTarget 1 2 0, .f ⟨2, 14, 1, 0, 0, 0, 0, 0, 0⟩], rayLocal 16 0, [fixedTarget 0 0 0, .f ⟨2, 0, 1, 0, 0, 0, 0, 0, 0⟩], [fixedTarget 13 2 0, .f ⟨14, 2, 1, 0, 0, 0, 0, 0, 0⟩]], [fixedTarget 0 0 2, .f ⟨2, 0, 1, 0, 0, 0, 0, 0, 2⟩]⟩,
    ⟨0, -1, 3, 20, [[fixedTarget 1 3 0, .f ⟨2, 15, 1, 0, 0, 0, 0, 0, 0⟩], rayLocal 13 0, rayLocal 17 0, [fixedTarget 13 3 0, .f ⟨14, 3, 1, 0, 0, 0, 0, 0, 0⟩]], rayLocal 17 1⟩,
    ⟨0, -1, 4, 12, [[fixedTarget 1 4 0, .f ⟨2, 16, 1, 0, 0, 0, 0, 0, 0⟩], rayLocal 14 0, rayLocal 18 0, [fixedTarget 13 4 0, .f ⟨14, 4, 1, 0, 0, 0, 0, 0, 0⟩]], rayLocal 14 1⟩,
    ⟨0, -1, 5, 19, [[fixedTarget 1 5 0, .f ⟨2, 17, 1, 0, 0, 0, 0, 0, 0⟩], rayLocal 15 0, rayLocal 19 0, [fixedTarget 13 5 0, .f ⟨14, 5, 1, 0, 0, 0, 0, 0, 0⟩]], rayLocal 19 1⟩,
    ⟨0, -1, 6, 13, [[fixedTarget 1 6 0, .f ⟨2, 18, 1, 0, 0, 0, 0, 0, 0⟩], [fixedTarget 1 9 0, .f ⟨2, 21, 1, 0, 0, 0, 0, 0, 0⟩], rayLocal 16 0, rayLocal 21 0, [fixedTarget 13 6 0, .f ⟨14, 6, 1, 0, 0, 0, 0, 0, 0⟩]], rayLocal 16 2⟩,
    ⟨0, -1, 7, 18, [[fixedTarget 1 7 0, .f ⟨2, 19, 1, 0, 0, 0, 0, 0, 0⟩], rayLocal 17 0, rayLocal 20 0, [fixedTarget 13 7 0, .f ⟨14, 7, 1, 0, 0, 0, 0, 0, 0⟩], [fixedTarget 13 8 0, .f ⟨14, 8, 1, 0, 0, 0, 0, 0, 0⟩]], rayLocal 20 2⟩,
    ⟨0, -1, 8, 17, [[fixedTarget 1 7 0, .f ⟨2, 19, 1, 0, 0, 0, 0, 0, 0⟩], [fixedTarget 1 8 0, .f ⟨2, 20, 1, 0, 0, 0, 0, 0, 0⟩], rayLocal 19 0, rayLocal 22 0, [fixedTarget 13 8 0, .f ⟨14, 8, 1, 0, 0, 0, 0, 0, 0⟩]], rayLocal 22 2⟩,
    ⟨0, -1, 9, 14, [[fixedTarget 1 9 0, .f ⟨2, 21, 1, 0, 0, 0, 0, 0, 0⟩], rayLocal 18 0, rayLocal 23 0, [fixedTarget 13 6 0, .f ⟨14, 6, 1, 0, 0, 0, 0, 0, 0⟩], [fixedTarget 13 9 0, .f ⟨14, 9, 1, 0, 0, 0, 0, 0, 0⟩]], rayLocal 18 3⟩,
    ⟨0, -1, 10, 16, [[fixedTarget 1 10 0, .f ⟨2, 22, 1, 0, 0, 0, 0, 0, 0⟩], [fixedTarget 1 11 0, .f ⟨2, 23, 1, 0, 0, 0, 0, 0, 0⟩], rayLocal 20 0, rayLocal 23 0, [fixedTarget 13 10 0, .f ⟨14, 10, 1, 0, 0, 0, 0, 0, 0⟩]], [fixedTarget 1 11 3, .f ⟨2, 23, 1, 0, 0, 0, 0, 0, 3⟩]⟩,
    ⟨0, -1, 11, 15, [[fixedTarget 1 11 0, .f ⟨2, 23, 1, 0, 0, 0, 0, 0, 0⟩], rayLocal 21 0, rayLocal 22 0, [fixedTarget 13 10 0, .f ⟨14, 10, 1, 0, 0, 0, 0, 0, 0⟩], [fixedTarget 13 11 0, .f ⟨14, 11, 1, 0, 0, 0, 0, 0, 0⟩]], rayLocal 21 2⟩]⟩,
  ⟨1, 4, -2, 0, 0, [(2, -2, 3), (-2, -4, 1), (2, 4, -2)], 2, -2, 3, 12, 0, 0, 0, 0, 24, 0, 0, 0,
   [⟨1, -1, 0, 22, [[fixedTarget 12 12 0, .f ⟨14, 132, 0, 0, 0, 1, 0, 0, 0⟩], [fixedTarget 12 13 0, .f ⟨14, 133, 0, 0, 0, 1, 0, 0, 0⟩], alongJ 14 62 0, [fixedTarget 3 0 0, .f ⟨4, 12, 1, 0, 0, 0, 0, 0, 0⟩]], [fixedTarget 12 13 2, .f ⟨14, 133, 0, 0, 0, 1, 0, 0, 2⟩]⟩,
    ⟨1, -1, 1, 21, [[fixedTarget 12 13 0, .f ⟨14, 133, 0, 0, 0, 1, 0, 0, 0⟩], rayLocal 3 0, [fixedTarget 3 0 0, .f ⟨4, 12, 1, 0, 0, 0, 0, 0, 0⟩], [fixedTarget 3 1 0, .f ⟨4, 13, 1, 0, 0, 0, 0, 0, 0⟩]], rayLocal 3 1⟩,
    ⟨1, -1, 2, 11, [[fixedTarget 12 14 0, .f ⟨14, 134, 0, 0, 0, 1, 0, 0, 0⟩], rayLocal 4 0, [fixedTarget 5 0 0, .f ⟨16, 0, 1, 0, 0, 0, 0, 0, 0⟩], [fixedTarget 3 2 0, .f ⟨4, 14, 1, 0, 0, 0, 0, 0, 0⟩]], [fixedTarget 5 0 2, .f ⟨16, 0, 1, 0, 0, 0, 0, 0, 2⟩]⟩,
    ⟨1, -1, 3, 20, [[fixedTarget 12 15 0, .f ⟨14, 135, 0, 0, 0, 1, 0, 0, 0⟩], rayLocal 1 0, rayLocal 5 0, [fixedTarget 3 3 0, .f ⟨4, 15, 1, 0, 0, 0, 0, 0, 0⟩]], rayLocal 5 1⟩,
    ⟨1, -1, 4, 12, [[fixedTarget 12 16 0, .f ⟨14, 136, 0, 0, 0, 1, 0, 0, 0⟩], rayLocal 2 0, rayLocal 6 0, [fixedTarget 3 4 0, .f ⟨4, 16, 1, 0, 0, 0, 0, 0, 0⟩]], rayLocal 2 1⟩,
    ⟨1, -1, 5, 19, [[fixedTarget 12 17 0, .f ⟨14, 137, 0, 0, 0, 1, 0, 0, 0⟩], rayLocal 3 0, rayLocal 7 0, [fixedTarget 3 5 0, .f ⟨4, 17, 1, 0, 0, 0, 0, 0, 0⟩]], rayLocal 7 1⟩,
    ⟨1, -1, 6, 13, [[fixedTarget 12 18 0, .f ⟨14, 138, 0, 0, 0, 1, 0, 0, 0⟩], [fixedTarget 12 21 0, .f ⟨14, 141, 0, 0, 0, 1, 0, 0, 0⟩], rayLocal 4 0, rayLocal 9 0, [fixedTarget 3 6 0, .f ⟨4, 18, 1, 0, 0, 0, 0, 0, 0⟩]], rayLocal 4 2⟩,
    ⟨1, -1, 7, 18, [[fixedTarget 12 19 0, .f ⟨14, 139, 0, 0, 0, 1, 0, 0, 0⟩], rayLocal 5 0, rayLocal 8 0, [fixedTarget 3 7 0, .f ⟨4, 19, 1, 0, 0, 0, 0, 0, 0⟩], [fixedTarget 3 8 0, .f ⟨4, 20, 1, 0, 0, 0, 0, 0, 0⟩]], rayLocal 8 2⟩,
    ⟨1, -1, 8, 17, [[fixedTarget 12 19 0, .f ⟨14, 139, 0, 0, 0, 1, 0, 0, 0⟩], [fixedTarget 12 20 0, .f ⟨14, 140, 0, 0, 0, 1, 0, 0, 0⟩], rayLocal 7 0, rayLocal 10 0, [fixedTarget 3 8 0, .f ⟨4, 20, 1, 0, 0, 0, 0, 0, 0⟩]], rayLocal 10 2⟩,
    ⟨1, -1, 9, 14, [[fixedTarget 12 21 0, .f ⟨14, 141, 0, 0, 0, 1, 0, 0, 0⟩], rayLocal 6 0, rayLocal 11 0, [fixedTarget 3 6 0, .f ⟨4, 18, 1, 0, 0, 0, 0, 0, 0⟩], [fixedTarget 3 9 0, .f ⟨4, 21, 1, 0, 0, 0, 0, 0, 0⟩]], rayLocal 6 3⟩,
    ⟨1, -1, 10, 16, [[fixedTarget 12 22 0, .f ⟨14, 142, 0, 0, 0, 1, 0, 0, 0⟩], [fixedTarget 12 23 0, .f ⟨14, 143, 0, 0, 0, 1, 0, 0, 0⟩], rayLocal 8 0, rayLocal 11 0, [fixedTarget 3 10 0, .f ⟨4, 22, 1, 0, 0, 0, 0, 0, 0⟩]], [fixedTarget 12 23 3, .f ⟨14, 143, 0, 0, 0, 1, 0, 0, 3⟩]⟩,
    ⟨1, -1, 11, 15, [[fixedTarget 12 23 0, .f ⟨14, 143, 0, 0, 0, 1, 0, 0, 0⟩], rayLocal 9 0, rayLocal 10 0, [fixedTarget 3 10 0, .f ⟨4, 22, 1, 0, 0, 0, 0, 0, 0⟩], [fixedTarget 3 11 0, .f ⟨4, 23, 1, 0, 0, 0, 0, 0, 0⟩]], rayLocal 9 2⟩,
    ⟨3, -2, 0, 34, [alongJ 14 96 0, alongJ 14 97 0, alongJ 14 122 0, alongK 4 0 0], alongJ 14 97 2⟩,
    ⟨3, -2, 1, 33, [alongJ 14 97 0, rayLocal 15 0, alongK 4 0 0, alongK 4 1 0], rayLocal 15 1⟩,
    ⟨3, -2, 2, 23, [alongJ 14 98 0, rayLocal 16 0, [fixedTarget 15 0 0, .f ⟨16, 12, 1, 0, 0, 0, 0, 0, 0⟩], alongK 4 2 0], [fixedTarget 15 0 2, .f ⟨16, 12, 1, 0, 0, 0, 0, 0, 2⟩]⟩,
    ⟨3, -2, 3, 32, [alongJ 14 99 0, rayLocal 13 0, rayLocal 17 0, alongK 4 3 0], rayLocal 17 1⟩,
    ⟨3, -2, 4, 24, [alongJ 14 100 0, rayLocal 14 0, rayLocal 18 0, alongK 4 4 0], rayLocal 14 1⟩,
    ⟨3, -2, 5, 31, [alongJ 14 101 0, rayLocal 15 0, rayLocal 19 0, alongK 4 5 0], rayLocal 19 1⟩,
    ⟨3, -2, 6, 25, [alongJ 14 102 0, alongJ 14 105 0, rayLocal 16 0, rayLocal 21 0, alongK 4 6 0], rayLocal 16 2⟩,
    ⟨3, -2, 7, 30, [alongJ 14 103 0, rayLocal 17 0, rayLocal 20 0, alongK 4 7 0, alongK 4 8 0], rayLocal 20 2⟩,
    ⟨3, -2, 8, 29, [alongJ 14 103 0, alongJ 14 104 0, rayLocal 19 0, rayLocal 22 0, alongK 4 8 0], rayLocal 22 2⟩,
    ⟨3, -2, 9, 26, [alongJ 14 105 0, rayLocal 18 0, rayLocal 23 0, alongK 4 6 0, alongK 4 9 0], rayLocal 18 3⟩,
    ⟨3, -2, 10, 28, [alongJ 14 106 0, alongJ 14 107 0, rayLocal 20 0, rayLocal 23 0, alongK 4 10 0], alongJ 14 107 3⟩,
    ⟨3, -2, 11, 27, [alongJ 14 107 0, rayLocal 21 0, rayLocal 22 0, alongK 4 10 0, alongK 4 11 0], rayLocal 21 2⟩]⟩,
  ⟨2, -2, -2, 4, -2, [(-2, -4, 3), (2, -2, 3)], -2, -4, 3, 12, 2, -2, 3, 12, 24, 24, 1, 1,
   [⟨-1, -3, 0, 46, [boundaryJ 12 12 1 0 132, boundaryJ 12 13 1 0 133, coneLocal 62 0, coneLocal 12 0], boundaryJ 12 13 1 2 133⟩,
    ⟨-1, -3, 1, 45, [boundaryJ 12 13 1 0 133, coneLocal 3 0, coneLocal 12 0, coneLocal 13 0], coneLocal 3 1⟩,
    ⟨-1, -3, 2, 35, [boundaryJ 12 14 1 0 134, coneLocal 4 0, boundaryJ 12 0 0 0 108, coneLocal 14 0], boundaryJ 12 0 0 2 108⟩,
    ⟨-1, -3, 3, 44, [boundaryJ 12 15 1 0 135, coneLocal 1 0, coneLocal 5 0, coneLocal 15 0], coneLocal 5 1⟩,
    ⟨-1, -3, 4, 36, [boundaryJ 12 16 1 0 136, coneLocal 2 0, coneLocal 6 0, coneLocal 16 0], coneLocal 2 1⟩,
    ⟨-1, -3, 5, 43, [boundaryJ 12 17 1 0 137, coneLocal 3 0, coneLocal 7 0, coneLocal 17 0], coneLocal 7 1⟩,
    ⟨-1, -3, 6, 37, [boundaryJ 12 18 1 0 138, boundaryJ 12 21 1 0 141, coneLocal 4 0, coneLocal 9 0, coneLocal 18 0], coneLocal 4 2⟩,
    ⟨-1, -3, 7, 42, [boundaryJ 12 19 1 0 139, coneLocal 5 0, coneLocal 8 0, coneLocal 19 0, coneLocal 20 0], coneLocal 8 2⟩,
    ⟨-1, -3, 8, 41, [boundaryJ 12 19 1 0 139, boundaryJ 12 20 1 0 140, coneLocal 7 0, coneLocal 10 0, coneLocal 20 0], coneLocal 10 2⟩,
    ⟨-1, -3, 9, 38, [boundaryJ 12 21 1 0 141, coneLocal 6 0, coneLocal 11 0, coneLocal 18 0, coneLocal 21 0], coneLocal 6 3⟩,
    ⟨-1, -3, 10, 40, [boundaryJ 12 22 1 0 142, boundaryJ 12 23 1 0 143, coneLocal 8 0, coneLocal 11 0, coneLocal 22 0], boundaryJ 12 23 1 3 143⟩,
    ⟨-1, -3, 11, 39, [boundaryJ 12 23 1 0 143, coneLocal 9 0, coneLocal 10 0, coneLocal 22 0, coneLocal 23 0], coneLocal 9 2⟩,
    ⟨0, -3, 0, 46, [coneLocal 0 0, coneLocal 1 0, coneLocal 98 0, coneLocal 48 0], coneLocal 1 2⟩,
    ⟨0, -3, 1, 45, [coneLocal 1 0, coneLocal 15 0, coneLocal 48 0, coneLocal 49 0], coneLocal 15 1⟩,
    ⟨0, -3, 2, 35, [coneLocal 2 0, coneLocal 16 0, coneLocal 24 0, coneLocal 50 0], coneLocal 24 2⟩,
    ⟨0, -3, 3, 44, [coneLocal 3 0, coneLocal 13 0, coneLocal 17 0, coneLocal 51 0], coneLocal 17 1⟩,
    ⟨0, -3, 4, 36, [coneLocal 4 0, coneLocal 14 0, coneLocal 18 0, coneLocal 52 0], coneLocal 14 1⟩,
    ⟨0, -3, 5, 43, [coneLocal 5 0, coneLocal 15 0, coneLocal 19 0, coneLocal 53 0], coneLocal 19 1⟩,
    ⟨0, -3, 6, 37, [coneLocal 6 0, coneLocal 9 0, coneLocal 16 0, coneLocal 21 0, coneLocal 54 0], coneLocal 16 2⟩,
    ⟨0, -3, 7, 42, [coneLocal 7 0, coneLocal 17 0, coneLocal 20 0, coneLocal 55 0, coneLocal 56 0], coneLocal 20 2⟩,
    ⟨0, -3, 8, 41, [coneLocal 7 0, coneLocal 8 0, coneLocal 19 0, coneLocal 22 0, coneLocal 56 0], coneLocal 22 2⟩,
    ⟨0, -3, 9, 38, [coneLocal 9 0, coneLocal 18 0, coneLocal 23 0, coneLocal 54 0, coneLocal 57 0], coneLocal 18 3⟩,
    ⟨0, -3, 10, 40, [coneLocal 10 0, coneLocal 11 0, coneLocal 20 0, coneLocal 23 0, coneLocal 58 0], coneLocal 11 3⟩,
    ⟨0, -3, 11, 39, [coneLocal 11 0, coneLocal 21 0, coneLocal 22 0, coneLocal 58 0, coneLocal 59 0], coneLocal 21 2⟩,
    ⟨0, -2, 0, 34, [boundaryJ 12 0 0 0 108, boundaryJ 12 1 0 0 109, coneLocal 14 0, coneLocal 60 0], boundaryJ 12 1 0 2 109⟩,
    ⟨0, -2, 1, 33, [boundaryJ 12 1 0 0 109, coneLocal 27 0, coneLocal 60 0, coneLocal 61 0], coneLocal 27 1⟩,
    ⟨0, -2, 2, 23, [boundaryJ 12 2 0 0 110, coneLocal 28 0, boundaryJ 12 12 0 0 132, coneLocal 62 0], boundaryJ 12 12 0 2 132⟩,
    ⟨0, -2, 3, 32, [boundaryJ 12 3 0 0 111, coneLocal 25 0, coneLocal 29 0, coneLocal 63 0], coneLocal 29 1⟩,
    ⟨0, -2, 4, 24, [boundaryJ 12 4 0 0 112, coneLocal 26 0, coneLocal 30 0, coneLocal 64 0], coneLocal 26 1⟩,
    ⟨0, -2, 5, 31, [boundaryJ 12 5 0 0 113, coneLocal 27 0, coneLocal 31 0, coneLocal 65 0], coneLocal 31 1⟩,
    ⟨0, -2, 6, 25, [boundaryJ 12 6 0 0 114, boundaryJ 12 9 0 0 117, coneLocal 28 0, coneLocal 33 0, coneLocal 66 0], coneLocal 28 2⟩,
    ⟨0, -2, 7, 30, [boundaryJ 12 7 0 0 115, coneLocal 29 0, coneLocal 32 0, coneLocal 67 0, coneLocal 68 0], coneLocal 32 2⟩,
    ⟨0, -2, 8, 29, [boundaryJ 12 7 0 0 115, boundaryJ 12 8 0 0 116, coneLocal 31 0, coneLocal 34 0, coneLocal 68 0], coneLocal 34 2⟩,
    ⟨0, -2, 9, 26, [boundaryJ 12 9 0 0 117, coneLocal 30 0, coneLocal 35 0, coneLocal 66 0, coneLocal 69 0], coneLocal 30 3⟩,
    ⟨0, -2, 10, 28, [boundaryJ 12 10 0 0 118, boundaryJ 12 11 0 0 119, coneLocal 32 0, coneLocal 35 0, coneLocal 70 0], boundaryJ 12 11 0 3 119⟩,
    ⟨0, -2, 11, 27, [boundaryJ 12 11 0 0 119, coneLocal 33 0, coneLocal 34 0, coneLocal 70 0, coneLocal 71 0], coneLocal 33 2⟩,
    ⟨1, -4, 0, 58, [coneLocal 96 0, coneLocal 97 0, coneLocal 122 0, coneLocal 72 0], coneLocal 97 2⟩,
    ⟨1, -4, 1, 57, [coneLocal 97 0, coneLocal 39 0, coneLocal 72 0, coneLocal 73 0], coneLocal 39 1⟩,
    ⟨1, -4, 2, 47, [coneLocal 98 0, coneLocal 40 0, coneLocal 48 0, coneLocal 74 0], coneLocal 48 2⟩,
    ⟨1, -4, 3, 56, [coneLocal 99 0, coneLocal 37 0, coneLocal 41 0, coneLocal 75 0], coneLocal 41 1⟩,
    ⟨1, -4, 4, 48, [coneLocal 100 0, coneLocal 38 0, coneLocal 42 0, coneLocal 76 0], coneLocal 38 1⟩,
    ⟨1, -4, 5, 55, [coneLocal 101 0, coneLocal 39 0, coneLocal 43 0, coneLocal 77 0], coneLocal 43 1⟩,
    ⟨1, -4, 6, 49, [coneLocal 102 0, coneLocal 105 0, coneLocal 40 0, coneLocal 45 0, coneLocal 78 0], coneLocal 40 2⟩,
    ⟨1, -4, 7, 54, [coneLocal 103 0, coneLocal 41 0, coneLocal 44 0, coneLocal 79 0, coneLocal 80 0], coneLocal 44 2⟩,
    ⟨1, -4, 8, 53, [coneLocal 103 0, coneLocal 104 0, coneLocal 43 0, coneLocal 46 0, coneLocal 80 0], coneLocal 46 2⟩,
    ⟨1, -4, 9, 50, [coneLocal 105 0, coneLocal 42 0, coneLocal 47 0, coneLocal 78 0, coneLocal 81 0], coneLocal 42 3⟩,
    ⟨1, -4, 10, 52, [coneLocal 106 0, coneLocal 107 0, coneLocal 44 0, coneLocal 47 0, coneLocal 82 0], coneLocal 107 3⟩,
    ⟨1, -4, 11, 51, [coneLocal 107 0, coneLocal 45 0, coneLocal 46 0, coneLocal 82 0, coneLocal 83 0], coneLocal 45 2⟩,
    ⟨1, -3, 0, 46, [coneLocal 12 0, coneLocal 13 0, coneLocal 38 0, coneLocal 84 0], coneLocal 13 2⟩,
    ⟨1, -3, 1, 45, [coneLocal 13 0, coneLocal 51 0, coneLocal 84 0, coneLocal 85 0], coneLocal 51 1⟩,
    ⟨1, -3, 2, 35, [coneLocal 14 0, coneLocal 52 0, coneLocal 60 0, coneLocal 86 0], coneLocal 60 2⟩,
    ⟨1, -3, 3, 44, [coneLocal 15 0, coneLocal 49 0, coneLocal 53 0, coneLocal 87 0], coneLocal 53 1⟩,
    ⟨1, -3, 4, 36, [coneLocal 16 0, coneLocal 50 0, coneLocal 54 0, coneLocal 88 0], coneLocal 50 1⟩,
    ⟨1, -3, 5, 43, [coneLocal 17 0, coneLocal 51 0, coneLocal 55 0, coneLocal 89 0], coneLocal 55 1⟩,
    ⟨1, -3, 6, 37, [coneLocal 18 0, coneLocal 21 0, coneLocal 52 0, coneLocal 57 0, coneLocal 90 0], coneLocal 52 2⟩,
    ⟨1, -3, 7, 42, [coneLocal 19 0, coneLocal 53 0, coneLocal 56 0, coneLocal 91 0, coneLocal 92 0], coneLocal 56 2⟩,
    ⟨1, -3, 8, 41, [coneLocal 19 0, coneLocal 20 0, coneLocal 55 0, coneLocal 58 0, coneLocal 92 0], coneLocal 58 2⟩,
    ⟨1, -3, 9, 38, [coneLocal 21 0, coneLocal 54 0, coneLocal 59 0, coneLocal 90 0, coneLocal 93 0], coneLocal 54 3⟩,
    ⟨1, -3, 10, 40, [coneLocal 22 0, coneLocal 23 0, coneLocal 56 0, coneLocal 59 0, coneLocal 94 0], coneLocal 23 3⟩,
    ⟨1, -3, 11, 39, [coneLocal 23 0, coneLocal 57 0, coneLocal 58 0, coneLocal 94 0, coneLocal 95 0], coneLocal 57 2⟩,
    ⟨1, -2, 0, 34, [coneLocal 24 0, coneLocal 25 0, coneLocal 50 0, coneLocal 96 0], coneLocal 25 2⟩,
    ⟨1, -2, 1, 33, [coneLocal 25 0, coneLocal 63 0, coneLocal 96 0, coneLocal 97 0], coneLocal 63 1⟩,
    ⟨1, -2, 2, 23, [coneLocal 26 0, coneLocal 64 0, boundaryK 13 0 0 0 0, coneLocal 98 0], boundaryK 13 0 0 2 0⟩,
    ⟨1, -2, 3, 32, [coneLocal 27 0, coneLocal 61 0, coneLocal 65 0, coneLocal 99 0], coneLocal 65 1⟩,
    ⟨1, -2, 4, 24, [coneLocal 28 0, coneLocal 62 0, coneLocal 66 0, coneLocal 100 0], coneLocal 62 1⟩,
    ⟨1, -2, 5, 31, [coneLocal 29 0, coneLocal 63 0, coneLocal 67 0, coneLocal 101 0], coneLocal 67 1⟩,
    ⟨1, -2, 6, 25, [coneLocal 30 0, coneLocal 33 0, coneLocal 64 0, coneLocal 69 0, coneLocal 102 0], coneLocal 64 2⟩,
    ⟨1, -2, 7, 30, [coneLocal 31 0, coneLocal 65 0, coneLocal 68 0, coneLocal 103 0, coneLocal 104 0], coneLocal 68 2⟩,
    ⟨1, -2, 8, 29, [coneLocal 31 0, coneLocal 32 0, coneLocal 67 0, coneLocal 70 0, coneLocal 104 0], coneLocal 70 2⟩,
    ⟨1, -2, 9, 26, [coneLocal 33 0, coneLocal 66 0, coneLocal 71 0, coneLocal 102 0, coneLocal 105 0], coneLocal 66 3⟩,
    ⟨1, -2, 10, 28, [coneLocal 34 0, coneLocal 35 0, coneLocal 68 0, coneLocal 71 0, coneLocal 106 0], coneLocal 35 3⟩,
    ⟨1, -2, 11, 27, [coneLocal 35 0, coneLocal 69 0, coneLocal 70 0, coneLocal 106 0, coneLocal 107 0], coneLocal 69 2⟩,
    ⟨2, -4, 0, 58, [coneLocal 36 0, coneLocal 37 0, coneLocal 134 0, coneLocal 108 0], coneLocal 37 2⟩,
    ⟨2, -4, 1, 57, [coneLocal 37 0, coneLocal 75 0, coneLocal 108 0, coneLocal 109 0], coneLocal 75 1⟩,
    ⟨2, -4, 2, 47, [coneLocal 38 0, coneLocal 76 0, coneLocal 84 0, coneLocal 110 0], coneLocal 84 2⟩,
    ⟨2, -4, 3, 56, [coneLocal 39 0, coneLocal 73 0, coneLocal 77 0, coneLocal 111 0], coneLocal 77 1⟩,
    ⟨2, -4, 4, 48, [coneLocal 40 0, coneLocal 74 0, coneLocal 78 0, coneLocal 112 0], coneLocal 74 1⟩,
    ⟨2, -4, 5, 55, [coneLocal 41 0, coneLocal 75 0, coneLocal 79 0, coneLocal 113 0], coneLocal 79 1⟩,
    ⟨2, -4, 6, 49, [coneLocal 42 0, coneLocal 45 0, coneLocal 76 0, coneLocal 81 0, coneLocal 114 0], coneLocal 76 2⟩,
    ⟨2, -4, 7, 54, [coneLocal 43 0, coneLocal 77 0, coneLocal 80 0, coneLocal 115 0, coneLocal 116 0], coneLocal 80 2⟩,
    ⟨2, -4, 8, 53, [coneLocal 43 0, coneLocal 44 0, coneLocal 79 0, coneLocal 82 0, coneLocal 116 0], coneLocal 82 2⟩,
    ⟨2, -4, 9, 50, [coneLocal 45 0, coneLocal 78 0, coneLocal 83 0, coneLocal 114 0, coneLocal 117 0], coneLocal 78 3⟩,
    ⟨2, -4, 10, 52, [coneLocal 46 0, coneLocal 47 0, coneLocal 80 0, coneLocal 83 0, coneLocal 118 0], coneLocal 47 3⟩,
    ⟨2, -4, 11, 51, [coneLocal 47 0, coneLocal 81 0, coneLocal 82 0, coneLocal 118 0, coneLocal 119 0], coneLocal 81 2⟩,
    ⟨2, -3, 0, 46, [coneLocal 48 0, coneLocal 49 0, coneLocal 74 0, coneLocal 120 0], coneLocal 49 2⟩,
    ⟨2, -3, 1, 45, [coneLocal 49 0, coneLocal 87 0, coneLocal 120 0, coneLocal 121 0], coneLocal 87 1⟩,
    ⟨2, -3, 2, 35, [coneLocal 50 0, coneLocal 88 0, coneLocal 96 0, coneLocal 122 0], coneLocal 96 2⟩,
    ⟨2, -3, 3, 44, [coneLocal 51 0, coneLocal 85 0, coneLocal 89 0, coneLocal 123 0], coneLocal 89 1⟩,
    ⟨2, -3, 4, 36, [coneLocal 52 0, coneLocal 86 0, coneLocal 90 0, coneLocal 124 0], coneLocal 86 1⟩,
    ⟨2, -3, 5, 43, [coneLocal 53 0, coneLocal 87 0, coneLocal 91 0, coneLocal 125 0], coneLocal 91 1⟩,
    ⟨2, -3, 6, 37, [coneLocal 54 0, coneLocal 57 0, coneLocal 88 0, coneLocal 93 0, coneLocal 126 0], coneLocal 88 2⟩,
    ⟨2, -3, 7, 42, [coneLocal 55 0, coneLocal 89 0, coneLocal 92 0, coneLocal 127 0, coneLocal 128 0], coneLocal 92 2⟩,
    ⟨2, -3, 8, 41, [coneLocal 55 0, coneLocal 56 0, coneLocal 91 0, coneLocal 94 0, coneLocal 128 0], coneLocal 94 2⟩,
    ⟨2, -3, 9, 38, [coneLocal 57 0, coneLocal 90 0, coneLocal 95 0, coneLocal 126 0, coneLocal 129 0], coneLocal 90 3⟩,
    ⟨2, -3, 10, 40, [coneLocal 58 0, coneLocal 59 0, coneLocal 92 0, coneLocal 95 0, coneLocal 130 0], coneLocal 59 3⟩,
    ⟨2, -3, 11, 39, [coneLocal 59 0, coneLocal 93 0, coneLocal 94 0, coneLocal 130 0, coneLocal 131 0], coneLocal 93 2⟩,
    ⟨2, -2, 0, 34, [coneLocal 60 0, coneLocal 61 0, coneLocal 86 0, boundaryK 13 12 0 0 36], coneLocal 61 2⟩,
    ⟨2, -2, 1, 33, [coneLocal 61 0, coneLocal 99 0, boundaryK 13 12 0 0 36, boundaryK 13 13 0 0 37], coneLocal 99 1⟩,
    ⟨2, -2, 2, 23, [coneLocal 62 0, coneLocal 100 0, [fixedTarget 3 0 0, .s 12 0, .f ⟨4, 12, 0, 1, 0, 0, 0, 0, 0⟩, .s 12 0], boundaryK 13 14 0 0 38], [fixedTarget 3 0 2, .s 12 2, .f ⟨4, 12, 0, 1, 0, 0, 0, 0, 2⟩, .s 12 2]⟩,
    ⟨2, -2, 3, 32, [coneLocal 63 0, coneLocal 97 0, coneLocal 101 0, boundaryK 13 15 0 0 39], coneLocal 101 1⟩,
    ⟨2, -2, 4, 24, [coneLocal 64 0, coneLocal 98 0, coneLocal 102 0, boundaryK 13 16 0 0 40], coneLocal 98 1⟩,
    ⟨2, -2, 5, 31, [coneLocal 65 0, coneLocal 99 0, coneLocal 103 0, boundaryK 13 17 0 0 41], coneLocal 103 1⟩,
    ⟨2, -2, 6, 25, [coneLocal 66 0, coneLocal 69 0, coneLocal 100 0, coneLocal 105 0, boundaryK 13 18 0 0 42], coneLocal 100 2⟩,
    ⟨2, -2, 7, 30, [coneLocal 67 0, coneLocal 101 0, coneLocal 104 0, boundaryK 13 19 0 0 43, boundaryK 13 20 0 0 44], coneLocal 104 2⟩,
    ⟨2, -2, 8, 29, [coneLocal 67 0, coneLocal 68 0, coneLocal 103 0, coneLocal 106 0, boundaryK 13 20 0 0 44], coneLocal 106 2⟩,
    ⟨2, -2, 9, 26, [coneLocal 69 0, coneLocal 102 0, coneLocal 107 0, boundaryK 13 18 0 0 42, boundaryK 13 21 0 0 45], coneLocal 102 3⟩,
    ⟨2, -2, 10, 28, [coneLocal 70 0, coneLocal 71 0, coneLocal 104 0, coneLocal 107 0, boundaryK 13 22 0 0 46], coneLocal 71 3⟩,
    ⟨2, -2, 11, 27, [coneLocal 71 0, coneLocal 105 0, coneLocal 106 0, boundaryK 13 22 0 0 46, boundaryK 13 23 0 0 47], coneLocal 105 2⟩,
    ⟨3, -4, 0, 58, [coneLocal 72 0, coneLocal 73 0, coneLocal 2 0, coneLocal 24 0], coneLocal 73 2⟩,
    ⟨3, -4, 1, 57, [coneLocal 73 0, coneLocal 111 0, coneLocal 24 0, coneLocal 25 0], coneLocal 111 1⟩,
    ⟨3, -4, 2, 47, [coneLocal 74 0, coneLocal 112 0, coneLocal 120 0, coneLocal 26 0], coneLocal 120 2⟩,
    ⟨3, -4, 3, 56, [coneLocal 75 0, coneLocal 109 0, coneLocal 113 0, coneLocal 27 0], coneLocal 113 1⟩,
    ⟨3, -4, 4, 48, [coneLocal 76 0, coneLocal 110 0, coneLocal 114 0, coneLocal 28 0], coneLocal 110 1⟩,
    ⟨3, -4, 5, 55, [coneLocal 77 0, coneLocal 111 0, coneLocal 115 0, coneLocal 29 0], coneLocal 115 1⟩,
    ⟨3, -4, 6, 49, [coneLocal 78 0, coneLocal 81 0, coneLocal 112 0, coneLocal 117 0, coneLocal 30 0], coneLocal 112 2⟩,
    ⟨3, -4, 7, 54, [coneLocal 79 0, coneLocal 113 0, coneLocal 116 0, coneLocal 31 0, coneLocal 32 0], coneLocal 116 2⟩,
    ⟨3, -4, 8, 53, [coneLocal 79 0, coneLocal 80 0, coneLocal 115 0, coneLocal 118 0, coneLocal 32 0], coneLocal 118 2⟩,
    ⟨3, -4, 9, 50, [coneLocal 81 0, coneLocal 114 0, coneLocal 119 0, coneLocal 30 0, coneLocal 33 0], coneLocal 114 3⟩,
    ⟨3, -4, 10, 52, [coneLocal 82 0, coneLocal 83 0, coneLocal 116 0, coneLocal 119 0, coneLocal 34 0], coneLocal 83 3⟩,
    ⟨3, -4, 11, 51, [coneLocal 83 0, coneLocal 117 0, coneLocal 118 0, coneLocal 34 0, coneLocal 35 0], coneLocal 117 2⟩,
    ⟨3, -3, 0, 46, [coneLocal 84 0, coneLocal 85 0, coneLocal 110 0, coneLocal 132 0], coneLocal 85 2⟩,
    ⟨3, -3, 1, 45, [coneLocal 85 0, coneLocal 123 0, coneLocal 132 0, coneLocal 133 0], coneLocal 123 1⟩,
    ⟨3, -3, 2, 35, [coneLocal 86 0, coneLocal 124 0, boundaryK 13 12 0 0 36, coneLocal 134 0], boundaryK 13 12 0 2 36⟩,
    ⟨3, -3, 3, 44, [coneLocal 87 0, coneLocal 121 0, coneLocal 125 0, coneLocal 135 0], coneLocal 125 1⟩,
    ⟨3, -3, 4, 36, [coneLocal 88 0, coneLocal 122 0, coneLocal 126 0, coneLocal 136 0], coneLocal 122 1⟩,
    ⟨3, -3, 5, 43, [coneLocal 89 0, coneLocal 123 0, coneLocal 127 0, coneLocal 137 0], coneLocal 127 1⟩,
    ⟨3, -3, 6, 37, [coneLocal 90 0, coneLocal 93 0, coneLocal 124 0, coneLocal 129 0, coneLocal 138 0], coneLocal 124 2⟩,
    ⟨3, -3, 7, 42, [coneLocal 91 0, coneLocal 125 0, coneLocal 128 0, coneLocal 139 0, coneLocal 140 0], coneLocal 128 2⟩,
    ⟨3, -3, 8, 41, [coneLocal 91 0, coneLocal 92 0, coneLocal 127 0, coneLocal 130 0, coneLocal 140 0], coneLocal 130 2⟩,
    ⟨3, -3, 9, 38, [coneLocal 93 0, coneLocal 126 0, coneLocal 131 0, coneLocal 138 0, coneLocal 141 0], coneLocal 126 3⟩,
    ⟨3, -3, 10, 40, [coneLocal 94 0, coneLocal 95 0, coneLocal 128 0, coneLocal 131 0, coneLocal 142 0], coneLocal 95 3⟩,
    ⟨3, -3, 11, 39, [coneLocal 95 0, coneLocal 129 0, coneLocal 130 0, coneLocal 142 0, coneLocal 143 0], coneLocal 129 2⟩,
    ⟨4, -3, 0, 46, [coneLocal 120 0, coneLocal 121 0, coneLocal 26 0, boundaryK 13 0 1 0 0], coneLocal 121 2⟩,
    ⟨4, -3, 1, 45, [coneLocal 121 0, coneLocal 135 0, boundaryK 13 0 1 0 0, boundaryK 13 1 1 0 1], coneLocal 135 1⟩,
    ⟨4, -3, 2, 35, [coneLocal 122 0, coneLocal 136 0, boundaryK 4 0 0 0 72, boundaryK 13 2 1 0 2], boundaryK 4 0 0 2 72⟩,
    ⟨4, -3, 3, 44, [coneLocal 123 0, coneLocal 133 0, coneLocal 137 0, boundaryK 13 3 1 0 3], coneLocal 137 1⟩,
    ⟨4, -3, 4, 36, [coneLocal 124 0, coneLocal 134 0, coneLocal 138 0, boundaryK 13 4 1 0 4], coneLocal 134 1⟩,
    ⟨4, -3, 5, 43, [coneLocal 125 0, coneLocal 135 0, coneLocal 139 0, boundaryK 13 5 1 0 5], coneLocal 139 1⟩,
    ⟨4, -3, 6, 37, [coneLocal 126 0, coneLocal 129 0, coneLocal 136 0, coneLocal 141 0, boundaryK 13 6 1 0 6], coneLocal 136 2⟩,
    ⟨4, -3, 7, 42, [coneLocal 127 0, coneLocal 137 0, coneLocal 140 0, boundaryK 13 7 1 0 7, boundaryK 13 8 1 0 8], coneLocal 140 2⟩,
    ⟨4, -3, 8, 41, [coneLocal 127 0, coneLocal 128 0, coneLocal 139 0, coneLocal 142 0, boundaryK 13 8 1 0 8], coneLocal 142 2⟩,
    ⟨4, -3, 9, 38, [coneLocal 129 0, coneLocal 138 0, coneLocal 143 0, boundaryK 13 6 1 0 6, boundaryK 13 9 1 0 9], coneLocal 138 3⟩,
    ⟨4, -3, 10, 40, [coneLocal 130 0, coneLocal 131 0, coneLocal 140 0, coneLocal 143 0, boundaryK 13 10 1 0 10], coneLocal 131 3⟩,
    ⟨4, -3, 11, 39, [coneLocal 131 0, coneLocal 141 0, coneLocal 142 0, boundaryK 13 10 1 0 10, boundaryK 13 11 1 0 11], coneLocal 141 2⟩]⟩,
  ⟨0, 0, 0, 0, 0, [(0, -2, 1), (2, 4, 1), (0, 2, -2), (-2, -4, -2)], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   [⟨3, -1, 0, 22, [[fixedTarget 3 0 0], [fixedTarget 3 1 0], [fixedTarget 13 14 0], [fixedTarget 17 0 0]], [fixedTarget 3 1 2]⟩,
    ⟨3, -1, 1, 21, [[fixedTarget 3 1 0], [.s 3 0], [fixedTarget 17 0 0], [fixedTarget 17 1 0]], [.s 3 1]⟩,
    ⟨3, -1, 2, 12, [[fixedTarget 3 2 0], [.s 4 0], [fixedTarget 6 0 0], [fixedTarget 17 2 0]], [fixedTarget 3 2 3]⟩,
    ⟨3, -1, 3, 20, [[fixedTarget 3 3 0], [.s 1 0], [.s 5 0], [fixedTarget 17 3 0]], [.s 5 1]⟩,
    ⟨3, -1, 4, 13, [[fixedTarget 3 4 0], [.s 2 0], [.s 6 0], [fixedTarget 17 4 0]], [fixedTarget 3 4 3]⟩,
    ⟨3, -1, 5, 19, [[fixedTarget 3 5 0], [.s 3 0], [.s 7 0], [fixedTarget 17 5 0]], [.s 7 1]⟩,
    ⟨3, -1, 6, 14, [[fixedTarget 3 6 0], [fixedTarget 3 9 0], [.s 4 0], [.s 9 0], [fixedTarget 17 6 0]], [fixedTarget 3 6 4]⟩,
    ⟨3, -1, 7, 18, [[fixedTarget 3 7 0], [.s 5 0], [.s 8 0], [fixedTarget 17 7 0], [fixedTarget 17 8 0]], [.s 8 2]⟩,
    ⟨3, -1, 8, 17, [[fixedTarget 3 7 0], [fixedTarget 3 8 0], [.s 7 0], [.s 10 0], [fixedTarget 17 8 0]], [.s 10 2]⟩,
    ⟨3, -1, 9, 15, [[fixedTarget 3 9 0], [.s 6 0], [.s 11 0], [fixedTarget 17 6 0], [fixedTarget 17 9 0]], [fixedTarget 3 9 4]⟩,
    ⟨3, -1, 10, 16, [[fixedTarget 3 10 0], [fixedTarget 3 11 0], [.s 8 0], [.s 11 0], [fixedTarget 17 10 0]], [fixedTarget 3 11 3]⟩,
    ⟨3, -1, 11, 16, [[fixedTarget 3 11 0], [.s 9 0], [.s 10 0], [fixedTarget 17 10 0], [fixedTarget 17 11 0]], [fixedTarget 3 11 4]⟩]⟩,
  ⟨1, 4, -2, 0, 0, [(0, -2, 3), (2, 4, 1), (-2, -4, -2)], 0, -2, 3, 4, 0, 0, 0, 0, 24, 0, 0, 0,
   [⟨5, -2, 0, 34, [alongK 4 0 0, alongK 4 1 0, [.f ⟨13, 2, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨13, 2, 1, 0, 2, 0, 0, 0, 0⟩], alongK 18 0 0], alongK 4 1 2⟩,
    ⟨5, -2, 1, 33, [alongK 4 1 0, rayLocal 3 0, alongK 18 0 0, alongK 18 1 0], rayLocal 3 1⟩,
    ⟨5, -2, 2, 24, [alongK 4 2 0, rayLocal 4 0, [fixedTarget 17 12 0, .f ⟨18, 36, 1, 0, 0, 0, 0, 0, 0⟩], alongK 18 2 0], alongK 4 2 3⟩,
    ⟨5, -2, 3, 32, [alongK 4 3 0, rayLocal 1 0, rayLocal 5 0, alongK 18 3 0], rayLocal 5 1⟩,
    ⟨5, -2, 4, 25, [alongK 4 4 0, rayLocal 2 0, rayLocal 6 0, alongK 18 4 0], alongK 4 4 3⟩,
    ⟨5, -2, 5, 31, [alongK 4 5 0, rayLocal 3 0, rayLocal 7 0, alongK 18 5 0], rayLocal 7 1⟩,
    ⟨5, -2, 6, 26, [alongK 4 6 0, alongK 4 9 0, rayLocal 4 0, rayLocal 9 0, alongK 18 6 0], alongK 4 6 4⟩,
    ⟨5, -2, 7, 30, [alongK 4 7 0, rayLocal 5 0, rayLocal 8 0, alongK 18 7 0, alongK 18 8 0], rayLocal 8 2⟩,
    ⟨5, -2, 8, 29, [alongK 4 7 0, alongK 4 8 0, rayLocal 7 0, rayLocal 10 0, alongK 18 8 0], rayLocal 10 2⟩,
    ⟨5, -2, 9, 27, [alongK 4 9 0, rayLocal 6 0, rayLocal 11 0, alongK 18 6 0, alongK 18 9 0], alongK 4 9 4⟩,
    ⟨5, -2, 10, 28, [alongK 4 10 0, alongK 4 11 0, rayLocal 8 0, rayLocal 11 0, alongK 18 10 0], alongK 4 11 3⟩,
    ⟨5, -2, 11, 28, [alongK 4 11 0, rayLocal 9 0, rayLocal 10 0, alongK 18 10 0, alongK 18 11 0], alongK 4 11 4⟩,
    ⟨7, -3, 0, 46, [alongK 4 12 0, alongK 4 13 0, [.f ⟨13, 14, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨13, 14, 1, 0, 2, 0, 0, 0, 0⟩], alongK 18 24 0], alongK 4 13 2⟩,
    ⟨7, -3, 1, 45, [alongK 4 13 0, rayLocal 15 0, alongK 18 24 0, alongK 18 25 0], rayLocal 15 1⟩,
    ⟨7, -3, 2, 36, [alongK 4 14 0, rayLocal 16 0, alongK 18 12 0, alongK 18 26 0], alongK 4 14 3⟩,
    ⟨7, -3, 3, 44, [alongK 4 15 0, rayLocal 13 0, rayLocal 17 0, alongK 18 27 0], rayLocal 17 1⟩,
    ⟨7, -3, 4, 37, [alongK 4 16 0, rayLocal 14 0, rayLocal 18 0, alongK 18 28 0], alongK 4 16 3⟩,
    ⟨7, -3, 5, 43, [alongK 4 17 0, rayLocal 15 0, rayLocal 19 0, alongK 18 29 0], rayLocal 19 1⟩,
    ⟨7, -3, 6, 38, [alongK 4 18 0, alongK 4 21 0, rayLocal 16 0, rayLocal 21 0, alongK 18 30 0], alongK 4 18 4⟩,
    ⟨7, -3, 7, 42, [alongK 4 19 0, rayLocal 17 0, rayLocal 20 0, alongK 18 31 0, alongK 18 32 0], rayLocal 20 2⟩,
    ⟨7, -3, 8, 41, [alongK 4 19 0, alongK 4 20 0, rayLocal 19 0, rayLocal 22 0, alongK 18 32 0], rayLocal 22 2⟩,
    ⟨7, -3, 9, 39, [alongK 4 21 0, rayLocal 18 0, rayLocal 23 0, alongK 18 30 0, alongK 18 33 0], alongK 4 21 4⟩,
    ⟨7, -3, 10, 40, [alongK 4 22 0, alongK 4 23 0, rayLocal 20 0, rayLocal 23 0, alongK 18 34 0], alongK 4 23 3⟩,
    ⟨7, -3, 11, 40, [alongK 4 23 0, rayLocal 21 0, rayLocal 22 0, alongK 18 34 0, alongK 18 35 0], alongK 4 23 4⟩]⟩,
  ⟨1, 2, 0, 0, 0, [(2, 4, 3), (0, -2, 1), (0, 2, -2)], 2, 4, 3, 4, 0, 0, 0, 0, 2, 0, 0, 0,
   [⟨4, -1, 0, 22, [[fixedTarget 15 0 0, .s 12 0], [fixedTarget 15 1 0, .s 13 0], [fixedTarget 4 2 0, .f ⟨18, 2, 0, 0, 0, 1, 0, 0, 0⟩], rayLocal 12 0], [fixedTarget 15 1 2, .s 12 3]⟩,
    ⟨4, -1, 1, 22, [[fixedTarget 15 1 0, .s 13 0], rayLocal 3 0, rayLocal 12 0, rayLocal 13 0], [fixedTarget 15 1 3, .s 13 3]⟩,
    ⟨4, -1, 2, 13, [[fixedTarget 15 2 0, .s 14 0], rayLocal 4 0, alongK 6 12 0, rayLocal 14 0], [fixedTarget 15 2 3, .s 14 3]⟩,
    ⟨4, -1, 3, 21, [[fixedTarget 15 3 0, .s 15 0], rayLocal 1 0, rayLocal 5 0, rayLocal 15 0], [fixedTarget 15 3 3, .s 15 3]⟩,
    ⟨4, -1, 4, 14, [[fixedTarget 15 4 0, .s 16 0], rayLocal 2 0, rayLocal 6 0, rayLocal 16 0], [fixedTarget 15 4 3, .s 16 3]⟩,
    ⟨4, -1, 5, 20, [[fixedTarget 15 5 0, .s 17 0], rayLocal 3 0, rayLocal 7 0, rayLocal 17 0], [fixedTarget 15 5 3, .s 17 3]⟩,
    ⟨4, -1, 6, 15, [[fixedTarget 15 6 0, .s 18 0], [fixedTarget 15 9 0, .s 21 0], rayLocal 4 0, rayLocal 9 0, rayLocal 18 0], [fixedTarget 15 6 4, .s 18 4]⟩,
    ⟨4, -1, 7, 19, [[fixedTarget 15 7 0, .s 19 0], rayLocal 5 0, rayLocal 8 0, rayLocal 19 0, rayLocal 20 0], [fixedTarget 15 7 3, .s 19 3]⟩,
    ⟨4, -1, 8, 18, [[fixedTarget 15 7 0, .s 19 0], [fixedTarget 15 8 0, .s 20 0], rayLocal 7 0, rayLocal 10 0, rayLocal 20 0], [fixedTarget 15 8 4, .s 20 4]⟩,
    ⟨4, -1, 9, 16, [[fixedTarget 15 9 0, .s 21 0], rayLocal 6 0, rayLocal 11 0, rayLocal 18 0, rayLocal 21 0], [fixedTarget 15 9 4, .s 21 4]⟩,
    ⟨4, -1, 10, 17, [[fixedTarget 15 10 0, .s 22 0], [fixedTarget 15 11 0, .s 23 0], rayLocal 8 0, rayLocal 11 0, rayLocal 22 0], [fixedTarget 15 10 4, .s 22 4]⟩,
    ⟨4, -1, 11, 17, [[fixedTarget 15 11 0, .s 23 0], rayLocal 9 0, rayLocal 10 0, rayLocal 22 0, rayLocal 23 0], [fixedTarget 15 11 4, .s 23 4]⟩,
    ⟨5, -1, 0, 23, [rayLocal 0 0, rayLocal 1 0, [fixedTarget 16 2 0, .f ⟨18, 14, 0, 0, 0, 1, 0, 0, 0⟩], rayLocal 0 0], rayLocal 0 3⟩,
    ⟨5, -1, 1, 23, [rayLocal 1 0, rayLocal 15 0, rayLocal 0 0, rayLocal 1 0], rayLocal 1 3⟩,
    ⟨5, -1, 2, 14, [rayLocal 2 0, rayLocal 16 0, [.f ⟨6, 0, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨6, 0, 1, 0, 2, 0, 0, 0, 0⟩], rayLocal 2 0], rayLocal 2 3⟩,
    ⟨5, -1, 3, 22, [rayLocal 3 0, rayLocal 13 0, rayLocal 17 0, rayLocal 3 0], rayLocal 3 3⟩,
    ⟨5, -1, 4, 15, [rayLocal 4 0, rayLocal 14 0, rayLocal 18 0, rayLocal 4 0], rayLocal 4 3⟩,
    ⟨5, -1, 5, 21, [rayLocal 5 0, rayLocal 15 0, rayLocal 19 0, rayLocal 5 0], rayLocal 5 3⟩,
    ⟨5, -1, 6, 16, [rayLocal 6 0, rayLocal 9 0, rayLocal 16 0, rayLocal 21 0, rayLocal 6 0], rayLocal 6 4⟩,
    ⟨5, -1, 7, 20, [rayLocal 7 0, rayLocal 17 0, rayLocal 20 0, rayLocal 7 0, rayLocal 8 0], rayLocal 7 3⟩,
    ⟨5, -1, 8, 19, [rayLocal 7 0, rayLocal 8 0, rayLocal 19 0, rayLocal 22 0, rayLocal 8 0], rayLocal 8 4⟩,
    ⟨5, -1, 9, 17, [rayLocal 9 0, rayLocal 18 0, rayLocal 23 0, rayLocal 6 0, rayLocal 9 0], rayLocal 9 4⟩,
    ⟨5, -1, 10, 18, [rayLocal 10 0, rayLocal 11 0, rayLocal 20 0, rayLocal 23 0, rayLocal 10 0], rayLocal 10 4⟩,
    ⟨5, -1, 11, 18, [rayLocal 11 0, rayLocal 21 0, rayLocal 22 0, rayLocal 10 0, rayLocal 11 0], rayLocal 11 4⟩]⟩,
  ⟨2, 4, -2, 2, 0, [(0, -2, 3), (2, 4, 3)], 0, -2, 3, 4, 2, 4, 3, 4, 24, 2, 1, 12,
   [⟨6, -2, 0, 34, [boundaryJ 16 0 0 0 12, boundaryJ 16 1 0 0 13, boundaryJ 4 14 0 0 26, coneLocal 12 0], [fixedTarget 16 1 2, .f ⟨16, 1, 1, 0, 1, 0, 0, 0, 2⟩, .s 12 3, .s 12 3]⟩,
    ⟨6, -2, 1, 34, [boundaryJ 16 1 0 0 13, coneLocal 3 0, coneLocal 12 0, coneLocal 13 0], boundaryJ 16 1 0 3 13⟩,
    ⟨6, -2, 2, 25, [boundaryJ 16 2 0 0 14, coneLocal 4 0, boundaryK 17 0 1 0 24, coneLocal 14 0], boundaryJ 16 2 0 3 14⟩,
    ⟨6, -2, 3, 33, [boundaryJ 16 3 0 0 15, coneLocal 1 0, coneLocal 5 0, coneLocal 15 0], boundaryJ 16 3 0 3 15⟩,
    ⟨6, -2, 4, 26, [boundaryJ 16 4 0 0 16, coneLocal 2 0, coneLocal 6 0, coneLocal 16 0], boundaryJ 16 4 0 3 16⟩,
    ⟨6, -2, 5, 32, [boundaryJ 16 5 0 0 17, coneLocal 3 0, coneLocal 7 0, coneLocal 17 0], boundaryJ 16 5 0 3 17⟩,
    ⟨6, -2, 6, 27, [boundaryJ 16 6 0 0 18, boundaryJ 16 9 0 0 21, coneLocal 4 0, coneLocal 9 0, coneLocal 18 0], boundaryJ 16 6 0 4 18⟩,
    ⟨6, -2, 7, 31, [boundaryJ 16 7 0 0 19, coneLocal 5 0, coneLocal 8 0, coneLocal 19 0, coneLocal 20 0], boundaryJ 16 7 0 3 19⟩,
    ⟨6, -2, 8, 30, [boundaryJ 16 7 0 0 19, boundaryJ 16 8 0 0 20, coneLocal 7 0, coneLocal 10 0, coneLocal 20 0], boundaryJ 16 8 0 4 20⟩,
    ⟨6, -2, 9, 28, [boundaryJ 16 9 0 0 21, coneLocal 6 0, coneLocal 11 0, coneLocal 18 0, coneLocal 21 0], boundaryJ 16 9 0 4 21⟩,
    ⟨6, -2, 10, 29, [boundaryJ 16 10 0 0 22, boundaryJ 16 11 0 0 23, coneLocal 8 0, coneLocal 11 0, coneLocal 22 0], boundaryJ 16 10 0 4 22⟩,
    ⟨6, -2, 11, 29, [boundaryJ 16 11 0 0 23, coneLocal 9 0, coneLocal 10 0, coneLocal 22 0, coneLocal 23 0], boundaryJ 16 11 0 4 23⟩,
    ⟨7, -2, 0, 35, [coneLocal 0 0, coneLocal 1 0, boundaryJ 16 14 0 0 38, coneLocal 0 0], coneLocal 0 3⟩,
    ⟨7, -2, 1, 35, [coneLocal 1 0, coneLocal 15 0, coneLocal 0 0, coneLocal 1 0], coneLocal 1 3⟩,
    ⟨7, -2, 2, 26, [coneLocal 2 0, coneLocal 16 0, boundaryK 17 12 1 0 36, coneLocal 2 0], coneLocal 2 3⟩,
    ⟨7, -2, 3, 34, [coneLocal 3 0, coneLocal 13 0, coneLocal 17 0, coneLocal 3 0], coneLocal 3 3⟩,
    ⟨7, -2, 4, 27, [coneLocal 4 0, coneLocal 14 0, coneLocal 18 0, coneLocal 4 0], coneLocal 4 3⟩,
    ⟨7, -2, 5, 33, [coneLocal 5 0, coneLocal 15 0, coneLocal 19 0, coneLocal 5 0], coneLocal 5 3⟩,
    ⟨7, -2, 6, 28, [coneLocal 6 0, coneLocal 9 0, coneLocal 16 0, coneLocal 21 0, coneLocal 6 0], coneLocal 6 4⟩,
    ⟨7, -2, 7, 32, [coneLocal 7 0, coneLocal 17 0, coneLocal 20 0, coneLocal 7 0, coneLocal 8 0], coneLocal 7 3⟩,
    ⟨7, -2, 8, 31, [coneLocal 7 0, coneLocal 8 0, coneLocal 19 0, coneLocal 22 0, coneLocal 8 0], coneLocal 8 4⟩,
    ⟨7, -2, 9, 29, [coneLocal 9 0, coneLocal 18 0, coneLocal 23 0, coneLocal 6 0, coneLocal 9 0], coneLocal 9 4⟩,
    ⟨7, -2, 10, 30, [coneLocal 10 0, coneLocal 11 0, coneLocal 20 0, coneLocal 23 0, coneLocal 10 0], coneLocal 10 4⟩,
    ⟨7, -2, 11, 30, [coneLocal 11 0, coneLocal 21 0, coneLocal 22 0, coneLocal 10 0, coneLocal 11 0], coneLocal 11 4⟩,
    ⟨8, -3, 0, 46, [boundaryJ 16 12 0 0 36, boundaryJ 16 13 0 0 37, boundaryJ 4 2 1 0 2, coneLocal 36 0], [fixedTarget 16 13 2, .f ⟨16, 13, 1, 0, 1, 0, 0, 0, 2⟩, .s 36 3, .s 36 3]⟩,
    ⟨8, -3, 1, 46, [boundaryJ 16 13 0 0 37, coneLocal 27 0, coneLocal 36 0, coneLocal 37 0], boundaryJ 16 13 0 3 37⟩,
    ⟨8, -3, 2, 37, [boundaryJ 16 14 0 0 38, coneLocal 28 0, coneLocal 0 0, coneLocal 38 0], boundaryJ 16 14 0 3 38⟩,
    ⟨8, -3, 3, 45, [boundaryJ 16 15 0 0 39, coneLocal 25 0, coneLocal 29 0, coneLocal 39 0], boundaryJ 16 15 0 3 39⟩,
    ⟨8, -3, 4, 38, [boundaryJ 16 16 0 0 40, coneLocal 26 0, coneLocal 30 0, coneLocal 40 0], boundaryJ 16 16 0 3 40⟩,
    ⟨8, -3, 5, 44, [boundaryJ 16 17 0 0 41, coneLocal 27 0, coneLocal 31 0, coneLocal 41 0], boundaryJ 16 17 0 3 41⟩,
    ⟨8, -3, 6, 39, [boundaryJ 16 18 0 0 42, boundaryJ 16 21 0 0 45, coneLocal 28 0, coneLocal 33 0, coneLocal 42 0], boundaryJ 16 18 0 4 42⟩,
    ⟨8, -3, 7, 43, [boundaryJ 16 19 0 0 43, coneLocal 29 0, coneLocal 32 0, coneLocal 43 0, coneLocal 44 0], boundaryJ 16 19 0 3 43⟩,
    ⟨8, -3, 8, 42, [boundaryJ 16 19 0 0 43, boundaryJ 16 20 0 0 44, coneLocal 31 0, coneLocal 34 0, coneLocal 44 0], boundaryJ 16 20 0 4 44⟩,
    ⟨8, -3, 9, 40, [boundaryJ 16 21 0 0 45, coneLocal 30 0, coneLocal 35 0, coneLocal 42 0, coneLocal 45 0], boundaryJ 16 21 0 4 45⟩,
    ⟨8, -3, 10, 41, [boundaryJ 16 22 0 0 46, boundaryJ 16 23 0 0 47, coneLocal 32 0, coneLocal 35 0, coneLocal 46 0], boundaryJ 16 22 0 4 46⟩,
    ⟨8, -3, 11, 41, [boundaryJ 16 23 0 0 47, coneLocal 33 0, coneLocal 34 0, coneLocal 46 0, coneLocal 47 0], boundaryJ 16 23 0 4 47⟩,
    ⟨9, -3, 0, 47, [coneLocal 24 0, coneLocal 25 0, boundaryJ 16 2 1 0 14, coneLocal 24 0], coneLocal 24 3⟩,
    ⟨9, -3, 1, 47, [coneLocal 25 0, coneLocal 39 0, coneLocal 24 0, coneLocal 25 0], coneLocal 25 3⟩,
    ⟨9, -3, 2, 38, [coneLocal 26 0, coneLocal 40 0, coneLocal 12 0, coneLocal 26 0], coneLocal 26 3⟩,
    ⟨9, -3, 3, 46, [coneLocal 27 0, coneLocal 37 0, coneLocal 41 0, coneLocal 27 0], coneLocal 27 3⟩,
    ⟨9, -3, 4, 39, [coneLocal 28 0, coneLocal 38 0, coneLocal 42 0, coneLocal 28 0], coneLocal 28 3⟩,
    ⟨9, -3, 5, 45, [coneLocal 29 0, coneLocal 39 0, coneLocal 43 0, coneLocal 29 0], coneLocal 29 3⟩,
    ⟨9, -3, 6, 40, [coneLocal 30 0, coneLocal 33 0, coneLocal 40 0, coneLocal 45 0, coneLocal 30 0], coneLocal 30 4⟩,
    ⟨9, -3, 7, 44, [coneLocal 31 0, coneLocal 41 0, coneLocal 44 0, coneLocal 31 0, coneLocal 32 0], coneLocal 31 3⟩,
    ⟨9, -3, 8, 43, [coneLocal 31 0, coneLocal 32 0, coneLocal 43 0, coneLocal 46 0, coneLocal 32 0], coneLocal 32 4⟩,
    ⟨9, -3, 9, 41, [coneLocal 33 0, coneLocal 42 0, coneLocal 47 0, coneLocal 30 0, coneLocal 33 0], coneLocal 33 4⟩,
    ⟨9, -3, 10, 42, [coneLocal 34 0, coneLocal 35 0, coneLocal 44 0, coneLocal 47 0, coneLocal 34 0], coneLocal 34 4⟩,
    ⟨9, -3, 11, 42, [coneLocal 35 0, coneLocal 45 0, coneLocal 46 0, coneLocal 34 0, coneLocal 35 0], coneLocal 35 4⟩]⟩,
  ⟨2, 2, 0, 1, 1, [(1, -1, 1), (0, 2, 1)], 1, -1, 1, 2, 0, 2, 1, 2, 2, 12, 6, 1,
   [⟨2, 1, 0, 4, [boundaryK 7 0 0 0 12, boundaryK 7 1 0 0 13, [fixedTarget 5 14 0, .f ⟨6, 14, 1, 0, 0, 0, 0, 0, 0⟩, .s 14 0, .s 14 0], coneLocal 12 0], boundaryK 7 0 0 3 12⟩,
    ⟨2, 1, 1, 6, [boundaryK 7 1 0 0 13, coneLocal 3 0, coneLocal 12 0, coneLocal 13 0], boundaryK 7 1 0 3 13⟩,
    ⟨2, 1, 2, 14, [boundaryK 7 2 0 0 14, coneLocal 4 0, boundaryK 7 0 1 0 12, coneLocal 14 0], boundaryK 7 2 0 3 14⟩,
    ⟨2, 1, 3, 7, [boundaryK 7 3 0 0 15, coneLocal 1 0, coneLocal 5 0, coneLocal 15 0], boundaryK 7 3 0 3 15⟩,
    ⟨2, 1, 4, 13, [boundaryK 7 4 0 0 16, coneLocal 2 0, coneLocal 6 0, coneLocal 16 0], boundaryK 7 4 0 3 16⟩,
    ⟨2, 1, 5, 8, [boundaryK 7 5 0 0 17, coneLocal 3 0, coneLocal 7 0, coneLocal 17 0], boundaryK 7 5 0 3 17⟩,
    ⟨2, 1, 6, 12, [boundaryK 7 6 0 0 18, boundaryK 7 9 0 0 21, coneLocal 4 0, coneLocal 9 0, coneLocal 18 0], boundaryK 7 6 0 4 18⟩,
    ⟨2, 1, 7, 9, [boundaryK 7 7 0 0 19, coneLocal 5 0, coneLocal 8 0, coneLocal 19 0, coneLocal 20 0], boundaryK 7 7 0 3 19⟩,
    ⟨2, 1, 8, 9, [boundaryK 7 7 0 0 19, boundaryK 7 8 0 0 20, coneLocal 7 0, coneLocal 10 0, coneLocal 20 0], boundaryK 7 7 0 4 19⟩,
    ⟨2, 1, 9, 12, [boundaryK 7 9 0 0 21, coneLocal 6 0, coneLocal 11 0, coneLocal 18 0, coneLocal 21 0], boundaryK 7 9 0 4 21⟩,
    ⟨2, 1, 10, 10, [boundaryK 7 10 0 0 22, boundaryK 7 11 0 0 23, coneLocal 8 0, coneLocal 11 0, coneLocal 22 0], boundaryK 7 10 0 4 22⟩,
    ⟨2, 1, 11, 11, [boundaryK 7 11 0 0 23, coneLocal 9 0, coneLocal 10 0, coneLocal 22 0, coneLocal 23 0], boundaryK 7 11 0 4 23⟩,
    ⟨3, 1, 0, 5, [coneLocal 0 0, coneLocal 1 0, boundaryJ 6 2 0 0 2, coneLocal 0 0], coneLocal 0 3⟩,
    ⟨3, 1, 1, 7, [coneLocal 1 0, coneLocal 15 0, coneLocal 0 0, coneLocal 1 0], coneLocal 1 3⟩,
    ⟨3, 1, 2, 15, [coneLocal 2 0, coneLocal 16 0, coneLocal 0 0, coneLocal 2 0], coneLocal 2 3⟩,
    ⟨3, 1, 3, 8, [coneLocal 3 0, coneLocal 13 0, coneLocal 17 0, coneLocal 3 0], coneLocal 3 3⟩,
    ⟨3, 1, 4, 14, [coneLocal 4 0, coneLocal 14 0, coneLocal 18 0, coneLocal 4 0], coneLocal 4 3⟩,
    ⟨3, 1, 5, 9, [coneLocal 5 0, coneLocal 15 0, coneLocal 19 0, coneLocal 5 0], coneLocal 5 3⟩,
    ⟨3, 1, 6, 13, [coneLocal 6 0, coneLocal 9 0, coneLocal 16 0, coneLocal 21 0, coneLocal 6 0], coneLocal 6 4⟩,
    ⟨3, 1, 7, 10, [coneLocal 7 0, coneLocal 17 0, coneLocal 20 0, coneLocal 7 0, coneLocal 8 0], coneLocal 7 3⟩,
    ⟨3, 1, 8, 10, [coneLocal 7 0, coneLocal 8 0, coneLocal 19 0, coneLocal 22 0, coneLocal 8 0], coneLocal 7 4⟩,
    ⟨3, 1, 9, 13, [coneLocal 9 0, coneLocal 18 0, coneLocal 23 0, coneLocal 6 0, coneLocal 9 0], coneLocal 9 4⟩,
    ⟨3, 1, 10, 11, [coneLocal 10 0, coneLocal 11 0, coneLocal 20 0, coneLocal 23 0, coneLocal 10 0], coneLocal 10 4⟩,
    ⟨3, 1, 11, 12, [coneLocal 11 0, coneLocal 21 0, coneLocal 22 0, coneLocal 10 0, coneLocal 11 0], coneLocal 11 4⟩]⟩,
  ⟨0, 0, 0, 0, 0, [(1, 2, 1), (-1, 1, 1), (-1, -2, -1), (1, -1, -2)], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   [⟨-1, 1, 0, 3, [[fixedTarget 8 0 0], [fixedTarget 8 1 0], [fixedTarget 10 2 0], [fixedTarget 21 0 0]], [fixedTarget 10 2 2]⟩,
    ⟨-1, 1, 1, 3, [[fixedTarget 8 1 0], [.s 3 0], [fixedTarget 21 0 0], [fixedTarget 21 1 0]], [fixedTarget 21 0 1]⟩,
    ⟨-1, 1, 2, 13, [[fixedTarget 8 2 0], [.s 4 0], [fixedTarget 23 24 0], [fixedTarget 21 2 0]], [.s 4 1]⟩,
    ⟨-1, 1, 3, 4, [[fixedTarget 8 3 0], [.s 1 0], [.s 5 0], [fixedTarget 21 3 0]], [.s 1 1]⟩,
    ⟨-1, 1, 4, 12, [[fixedTarget 8 4 0], [.s 2 0], [.s 6 0], [fixedTarget 21 4 0]], [.s 6 2]⟩,
    ⟨-1, 1, 5, 5, [[fixedTarget 8 5 0], [.s 3 0], [.s 7 0], [fixedTarget 21 5 0]], [.s 3 2]⟩,
    ⟨-1, 1, 6, 11, [[fixedTarget 8 6 0], [fixedTarget 8 9 0], [.s 4 0], [.s 9 0], [fixedTarget 21 6 0]], [fixedTarget 8 9 3]⟩,
    ⟨-1, 1, 7, 6, [[fixedTarget 8 7 0], [.s 5 0], [.s 8 0], [fixedTarget 21 7 0], [fixedTarget 21 8 0]], [.s 5 2]⟩,
    ⟨-1, 1, 8, 7, [[fixedTarget 8 7 0], [fixedTarget 8 8 0], [.s 7 0], [.s 10 0], [fixedTarget 21 8 0]], [.s 7 2]⟩,
    ⟨-1, 1, 9, 10, [[fixedTarget 8 9 0], [.s 6 0], [.s 11 0], [fixedTarget 21 6 0], [fixedTarget 21 9 0]], [.s 11 1]⟩,
    ⟨-1, 1, 10, 8, [[fixedTarget 8 10 0], [fixedTarget 8 11 0], [.s 8 0], [.s 11 0], [fixedTarget 21 10 0]], [.s 8 3]⟩,
    ⟨-1, 1, 11, 9, [[fixedTarget 8 11 0], [.s 9 0], [.s 10 0], [fixedTarget 21 10 0], [fixedTarget 21 11 0]], [.s 10 3]⟩]⟩,
  ⟨1, 1, 1, 0, 0, [(1, 2, 2), (-1, 1, 1), (1, -1, -2)], 1, 2, 2, 3, 0, 0, 0, 0, 12, 0, 0, 0,
   [⟨0, 1, 0, 2, [[fixedTarget 20 0 0, .s 12 0], [fixedTarget 20 1 0, .s 13 0], [fixedTarget 0 2 0, .f ⟨7, 2, 1, 0, 0, 0, 0, 0, 0⟩], alongK 7 0 0], [fixedTarget 0 2 2, .f ⟨7, 2, 1, 0, 0, 0, 0, 0, 2⟩]⟩,
    ⟨0, 1, 1, 4, [[fixedTarget 20 1 0, .s 13 0], rayLocal 3 0, alongK 7 0 0, alongK 7 1 0], [fixedTarget 20 1 3, .s 13 3]⟩,
    ⟨0, 1, 2, 13, [[fixedTarget 20 2 0, .s 14 0], rayLocal 4 0, rayLocal 12 0, alongK 7 2 0], rayLocal 4 1⟩,
    ⟨0, 1, 3, 5, [[fixedTarget 20 3 0, .s 15 0], rayLocal 1 0, rayLocal 5 0, alongK 7 3 0], [fixedTarget 20 3 3, .s 15 3]⟩,
    ⟨0, 1, 4, 12, [[fixedTarget 20 4 0, .s 16 0], rayLocal 2 0, rayLocal 6 0, alongK 7 4 0], rayLocal 6 2⟩,
    ⟨0, 1, 5, 6, [[fixedTarget 20 5 0, .s 17 0], rayLocal 3 0, rayLocal 7 0, alongK 7 5 0], [fixedTarget 20 5 3, .s 17 3]⟩,
    ⟨0, 1, 6, 11, [[fixedTarget 20 6 0, .s 18 0], [fixedTarget 20 9 0, .s 21 0], rayLocal 4 0, rayLocal 9 0, alongK 7 6 0], [fixedTarget 20 9 3, .s 21 3]⟩,
    ⟨0, 1, 7, 7, [[fixedTarget 20 7 0, .s 19 0], rayLocal 5 0, rayLocal 8 0, alongK 7 7 0, alongK 7 8 0], [fixedTarget 20 7 3, .s 19 3]⟩,
    ⟨0, 1, 8, 7, [[fixedTarget 20 7 0, .s 19 0], [fixedTarget 20 8 0, .s 20 0], rayLocal 7 0, rayLocal 10 0, alongK 7 8 0], [fixedTarget 20 7 4, .s 19 4]⟩,
    ⟨0, 1, 9, 10, [[fixedTarget 20 9 0, .s 21 0], rayLocal 6 0, rayLocal 11 0, alongK 7 6 0, alongK 7 9 0], rayLocal 11 1⟩,
    ⟨0, 1, 10, 8, [[fixedTarget 20 10 0, .s 22 0], [fixedTarget 20 11 0, .s 23 0], rayLocal 8 0, rayLocal 11 0, alongK 7 10 0], rayLocal 8 3⟩,
    ⟨0, 1, 11, 9, [[fixedTarget 20 11 0, .s 23 0], rayLocal 9 0, rayLocal 10 0, alongK 7 10 0, alongK 7 11 0], rayLocal 10 3⟩,
    ⟨0, 2, 0, 14, [alongK 23 24 0, alongK 23 25 0, rayLocal 2 0, rayLocal 0 0], rayLocal 2 2⟩,
    ⟨0, 2, 1, 15, [alongK 23 25 0, rayLocal 15 0, rayLocal 0 0, rayLocal 1 0], rayLocal 0 1⟩,
    ⟨0, 2, 2, 25, [alongK 23 26 0, rayLocal 16 0, [.f ⟨23, 24, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨23, 24, 1, 0, 2, 0, 0, 0, 0⟩], rayLocal 2 0], rayLocal 16 1⟩,
    ⟨0, 2, 3, 16, [alongK 23 27 0, rayLocal 13 0, rayLocal 17 0, rayLocal 3 0], rayLocal 13 1⟩,
    ⟨0, 2, 4, 24, [alongK 23 28 0, rayLocal 14 0, rayLocal 18 0, rayLocal 4 0], rayLocal 18 2⟩,
    ⟨0, 2, 5, 17, [alongK 23 29 0, rayLocal 15 0, rayLocal 19 0, rayLocal 5 0], rayLocal 15 2⟩,
    ⟨0, 2, 6, 23, [alongK 23 30 0, alongK 23 33 0, rayLocal 16 0, rayLocal 21 0, rayLocal 6 0], alongK 23 33 3⟩,
    ⟨0, 2, 7, 18, [alongK 23 31 0, rayLocal 17 0, rayLocal 20 0, rayLocal 7 0, rayLocal 8 0], rayLocal 17 2⟩,
    ⟨0, 2, 8, 19, [alongK 23 31 0, alongK 23 32 0, rayLocal 19 0, rayLocal 22 0, rayLocal 8 0], alongK 23 31 4⟩,
    ⟨0, 2, 9, 22, [alongK 23 33 0, rayLocal 18 0, rayLocal 23 0, rayLocal 6 0, rayLocal 9 0], rayLocal 23 1⟩,
    ⟨0, 2, 10, 20, [alongK 23 34 0, alongK 23 35 0, rayLocal 20 0, rayLocal 23 0, rayLocal 10 0], rayLocal 20 3⟩,
    ⟨0, 2, 11, 21, [alongK 23 35 0, rayLocal 21 0, rayLocal 22 0, rayLocal 10 0, rayLocal 11 0], rayLocal 22 3⟩]⟩,
  ⟨1, -2, 1, 0, 0, [(-1, 1, 3), (1, 2, 1), (-1, -2, -1)], -1, 1, 3, 3, 0, 0, 0, 0, 12, 0, 0, 0,
   [⟨-3, 2, 0, 15, [alongK 9 0 0, alongK 9 1 0, [fixedTarget 24 2 0, .f ⟨25, 2, 1, 0, 0, 0, 0, 0, 0⟩], alongJ 23 0 0], [fixedTarget 24 2 2, .f ⟨25, 2, 1, 0, 0, 0, 0, 0, 2⟩]⟩,
    ⟨-3, 2, 1, 15, [alongK 9 1 0, rayLocal 3 0, alongJ 23 0 0, alongJ 23 1 0], alongJ 23 0 1⟩,
    ⟨-3, 2, 2, 25, [alongK 9 2 0, rayLocal 4 0, [.f ⟨23, 24, 0, 0, 0, 0, 0, 1, 0⟩, .f ⟨23, 24, 0, 0, 0, 1, 0, 2, 0⟩], alongJ 23 2 0], rayLocal 4 1⟩,
    ⟨-3, 2, 3, 16, [alongK 9 3 0, rayLocal 1 0, rayLocal 5 0, alongJ 23 3 0], rayLocal 1 1⟩,
    ⟨-3, 2, 4, 24, [alongK 9 4 0, rayLocal 2 0, rayLocal 6 0, alongJ 23 4 0], rayLocal 6 2⟩,
    ⟨-3, 2, 5, 17, [alongK 9 5 0, rayLocal 3 0, rayLocal 7 0, alongJ 23 5 0], rayLocal 3 2⟩,
    ⟨-3, 2, 6, 23, [alongK 9 6 0, alongK 9 9 0, rayLocal 4 0, rayLocal 9 0, alongJ 23 6 0], alongK 9 9 3⟩,
    ⟨-3, 2, 7, 18, [alongK 9 7 0, rayLocal 5 0, rayLocal 8 0, alongJ 23 7 0, alongJ 23 8 0], rayLocal 5 2⟩,
    ⟨-3, 2, 8, 19, [alongK 9 7 0, alongK 9 8 0, rayLocal 7 0, rayLocal 10 0, alongJ 23 8 0], rayLocal 7 2⟩,
    ⟨-3, 2, 9, 22, [alongK 9 9 0, rayLocal 6 0, rayLocal 11 0, alongJ 23 6 0, alongJ 23 9 0], rayLocal 11 1⟩,
    ⟨-3, 2, 10, 20, [alongK 9 10 0, alongK 9 11 0, rayLocal 8 0, rayLocal 11 0, alongJ 23 10 0], rayLocal 8 3⟩,
    ⟨-3, 2, 11, 21, [alongK 9 11 0, rayLocal 9 0, rayLocal 10 0, alongJ 23 10 0, alongJ 23 11 0], rayLocal 10 3⟩]⟩,
  ⟨2, 1, 1, -2, 1, [(1, 2, 2), (-1, 1, 3)], 1, 2, 2, 3, -1, 1, 3, 3, 12, 12, 1, 1,
   [⟨-2, 2, 0, 14, [boundaryK 22 0 0 0 12, boundaryK 22 1 0 0 13, [fixedTarget 8 2 0, .s 26 0, .f ⟨9, 2, 0, 1, 0, 0, 0, 0, 0⟩, .s 26 0], coneLocal 24 0], [fixedTarget 8 2 2, .s 26 2, .f ⟨9, 2, 0, 1, 0, 0, 0, 0, 2⟩, .s 26 2]⟩,
    ⟨-2, 2, 1, 15, [boundaryK 22 1 0 0 13, coneLocal 3 0, coneLocal 24 0, coneLocal 25 0], coneLocal 24 1⟩,
    ⟨-2, 2, 2, 25, [boundaryK 22 2 0 0 14, coneLocal 4 0, coneLocal 12 0, coneLocal 26 0], coneLocal 4 1⟩,
    ⟨-2, 2, 3, 16, [boundaryK 22 3 0 0 15, coneLocal 1 0, coneLocal 5 0, coneLocal 27 0], coneLocal 1 1⟩,
    ⟨-2, 2, 4, 24, [boundaryK 22 4 0 0 16, coneLocal 2 0, coneLocal 6 0, coneLocal 28 0], coneLocal 6 2⟩,
    ⟨-2, 2, 5, 17, [boundaryK 22 5 0 0 17, coneLocal 3 0, coneLocal 7 0, coneLocal 29 0], coneLocal 3 2⟩,
    ⟨-2, 2, 6, 23, [boundaryK 22 6 0 0 18, boundaryK 22 9 0 0 21, coneLocal 4 0, coneLocal 9 0, coneLocal 30 0], boundaryK 22 9 0 3 21⟩,
    ⟨-2, 2, 7, 18, [boundaryK 22 7 0 0 19, coneLocal 5 0, coneLocal 8 0, coneLocal 31 0, coneLocal 32 0], coneLocal 5 2⟩,
    ⟨-2, 2, 8, 19, [boundaryK 22 7 0 0 19, boundaryK 22 8 0 0 20, coneLocal 7 0, coneLocal 10 0, coneLocal 32 0], boundaryK 22 7 0 4 19⟩,
    ⟨-2, 2, 9, 22, [boundaryK 22 9 0 0 21, coneLocal 6 0, coneLocal 11 0, coneLocal 30 0, coneLocal 33 0], coneLocal 11 1⟩,
    ⟨-2, 2, 10, 20, [boundaryK 22 10 0 0 22, boundaryK 22 11 0 0 23, coneLocal 8 0, coneLocal 11 0, coneLocal 34 0], coneLocal 8 3⟩,
    ⟨-2, 2, 11, 21, [boundaryK 22 11 0 0 23, coneLocal 9 0, coneLocal 10 0, coneLocal 34 0, coneLocal 35 0], coneLocal 10 3⟩,
    ⟨-2, 3, 0, 26, [coneLocal 24 0, coneLocal 25 0, coneLocal 2 0, coneLocal 0 0], coneLocal 2 2⟩,
    ⟨-2, 3, 1, 27, [coneLocal 25 0, coneLocal 15 0, coneLocal 0 0, coneLocal 1 0], coneLocal 0 1⟩,
    ⟨-2, 3, 2, 37, [coneLocal 26 0, coneLocal 16 0, coneLocal 24 0, coneLocal 2 0], coneLocal 16 1⟩,
    ⟨-2, 3, 3, 28, [coneLocal 27 0, coneLocal 13 0, coneLocal 17 0, coneLocal 3 0], coneLocal 13 1⟩,
    ⟨-2, 3, 4, 36, [coneLocal 28 0, coneLocal 14 0, coneLocal 18 0, coneLocal 4 0], coneLocal 18 2⟩,
    ⟨-2, 3, 5, 29, [coneLocal 29 0, coneLocal 15 0, coneLocal 19 0, coneLocal 5 0], coneLocal 15 2⟩,
    ⟨-2, 3, 6, 35, [coneLocal 30 0, coneLocal 33 0, coneLocal 16 0, coneLocal 21 0, coneLocal 6 0], coneLocal 33 3⟩,
    ⟨-2, 3, 7, 30, [coneLocal 31 0, coneLocal 17 0, coneLocal 20 0, coneLocal 7 0, coneLocal 8 0], coneLocal 17 2⟩,
    ⟨-2, 3, 8, 31, [coneLocal 31 0, coneLocal 32 0, coneLocal 19 0, coneLocal 22 0, coneLocal 8 0], coneLocal 31 4⟩,
    ⟨-2, 3, 9, 34, [coneLocal 33 0, coneLocal 18 0, coneLocal 23 0, coneLocal 6 0, coneLocal 9 0], coneLocal 23 1⟩,
    ⟨-2, 3, 10, 32, [coneLocal 34 0, coneLocal 35 0, coneLocal 20 0, coneLocal 23 0, coneLocal 10 0], coneLocal 20 3⟩,
    ⟨-2, 3, 11, 33, [coneLocal 35 0, coneLocal 21 0, coneLocal 22 0, coneLocal 10 0, coneLocal 11 0], coneLocal 22 3⟩,
    ⟨-1, 2, 0, 14, [coneLocal 0 0, coneLocal 1 0, [fixedTarget 20 2 0, .f ⟨21, 14, 1, 0, 0, 0, 0, 0, 0⟩, .f ⟨22, 2, 0, 1, 0, 0, 0, 0, 0⟩, .s 14 0], boundaryJ 21 12 0 0 12], [fixedTarget 20 2 2, .f ⟨21, 14, 1, 0, 0, 0, 0, 0, 2⟩, .f ⟨22, 2, 0, 1, 0, 0, 0, 0, 2⟩, .s 14 2]⟩,
    ⟨-1, 2, 1, 15, [coneLocal 1 0, coneLocal 27 0, boundaryJ 21 12 0 0 12, boundaryJ 21 13 0 0 13], boundaryJ 21 12 0 1 12⟩,
    ⟨-1, 2, 2, 25, [coneLocal 2 0, coneLocal 28 0, coneLocal 0 0, boundaryJ 21 14 0 0 14], coneLocal 28 1⟩,
    ⟨-1, 2, 3, 16, [coneLocal 3 0, coneLocal 25 0, coneLocal 29 0, boundaryJ 21 15 0 0 15], coneLocal 25 1⟩,
    ⟨-1, 2, 4, 24, [coneLocal 4 0, coneLocal 26 0, coneLocal 30 0, boundaryJ 21 16 0 0 16], coneLocal 30 2⟩,
    ⟨-1, 2, 5, 17, [coneLocal 5 0, coneLocal 27 0, coneLocal 31 0, boundaryJ 21 17 0 0 17], coneLocal 27 2⟩,
    ⟨-1, 2, 6, 23, [coneLocal 6 0, coneLocal 9 0, coneLocal 28 0, coneLocal 33 0, boundaryJ 21 18 0 0 18], coneLocal 9 3⟩,
    ⟨-1, 2, 7, 18, [coneLocal 7 0, coneLocal 29 0, coneLocal 32 0, boundaryJ 21 19 0 0 19, boundaryJ 21 20 0 0 20], coneLocal 29 2⟩,
    ⟨-1, 2, 8, 19, [coneLocal 7 0, coneLocal 8 0, coneLocal 31 0, coneLocal 34 0, boundaryJ 21 20 0 0 20], coneLocal 7 4⟩,
    ⟨-1, 2, 9, 22, [coneLocal 9 0, coneLocal 30 0, coneLocal 35 0, boundaryJ 21 18 0 0 18, boundaryJ 21 21 0 0 21], coneLocal 35 1⟩,
    ⟨-1, 2, 10, 20, [coneLocal 10 0, coneLocal 11 0, coneLocal 32 0, coneLocal 35 0, boundaryJ 21 22 0 0 22], coneLocal 32 3⟩,
    ⟨-1, 2, 11, 21, [coneLocal 11 0, coneLocal 33 0, coneLocal 34 0, boundaryJ 21 22 0 0 22, boundaryJ 21 23 0 0 23], coneLocal 34 3⟩]⟩,
  ⟨0, 0, 0, 0, 0, [(0, 2, 1), (-1, -2, 1), (0, -2, -2), (1, 2, -1)], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   [⟨-3, 1, 0, 5, [[fixedTarget 26 12 0], [fixedTarget 26 13 0], [fixedTarget 11 2 0], [fixedTarget 8 0 0]], [fixedTarget 11 2 2]⟩,
    ⟨-3, 1, 1, 5, [[fixedTarget 26 13 0], [.s 3 0], [fixedTarget 8 0 0], [fixedTarget 8 1 0]], [fixedTarget 8 0 1]⟩,
    ⟨-3, 1, 2, 14, [[fixedTarget 26 14 0], [.s 4 0], [fixedTarget 22 0 0], [fixedTarget 8 2 0]], [.s 4 1]⟩,
    ⟨-3, 1, 3, 6, [[fixedTarget 26 15 0], [.s 1 0], [.s 5 0], [fixedTarget 8 3 0]], [.s 1 1]⟩,
    ⟨-3, 1, 4, 13, [[fixedTarget 26 16 0], [.s 2 0], [.s 6 0], [fixedTarget 8 4 0]], [.s 6 2]⟩,
    ⟨-3, 1, 5, 7, [[fixedTarget 26 17 0], [.s 3 0], [.s 7 0], [fixedTarget 8 5 0]], [.s 3 2]⟩,
    ⟨-3, 1, 6, 12, [[fixedTarget 26 18 0], [fixedTarget 26 21 0], [.s 4 0], [.s 9 0], [fixedTarget 8 6 0]], [.s 9 1]⟩,
    ⟨-3, 1, 7, 8, [[fixedTarget 26 19 0], [.s 5 0], [.s 8 0], [fixedTarget 8 7 0], [fixedTarget 8 8 0]], [.s 5 2]⟩,
    ⟨-3, 1, 8, 9, [[fixedTarget 26 19 0], [fixedTarget 26 20 0], [.s 7 0], [.s 10 0], [fixedTarget 8 8 0]], [.s 7 2]⟩,
    ⟨-3, 1, 9, 11, [[fixedTarget 26 21 0], [.s 6 0], [.s 11 0], [fixedTarget 8 6 0], [fixedTarget 8 9 0]], [.s 11 1]⟩,
    ⟨-3, 1, 10, 10, [[fixedTarget 26 22 0], [fixedTarget 26 23 0], [.s 8 0], [.s 11 0], [fixedTarget 8 10 0]], [.s 8 3]⟩,
    ⟨-3, 1, 11, 10, [[fixedTarget 26 23 0], [.s 9 0], [.s 10 0], [fixedTarget 8 10 0], [fixedTarget 8 11 0]], [fixedTarget 8 10 1]⟩]⟩,
  ⟨1, -2, 1, 0, 0, [(0, 2, 3), (-1, -2, 1), (1, 2, -1)], 0, 2, 3, 2, 0, 0, 0, 0, 12, 0, 0, 0,
   [⟨-5, 2, 0, 17, [alongK 27 12 0, alongK 27 13 0, [fixedTarget 26 2 0, .f ⟨27, 2, 1, 0, 0, 0, 0, 0, 0⟩], alongK 9 0 0], [fixedTarget 26 2 2, .f ⟨27, 2, 1, 0, 0, 0, 0, 0, 2⟩]⟩,
    ⟨-5, 2, 1, 17, [alongK 27 13 0, rayLocal 3 0, alongK 9 0 0, alongK 9 1 0], alongK 9 0 1⟩,
    ⟨-5, 2, 2, 26, [alongK 27 14 0, rayLocal 4 0, [.f ⟨22, 0, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨22, 0, 1, 0, 2, 0, 0, 0, 0⟩], alongK 9 2 0], rayLocal 4 1⟩,
    ⟨-5, 2, 3, 18, [alongK 27 15 0, rayLocal 1 0, rayLocal 5 0, alongK 9 3 0], rayLocal 1 1⟩,
    ⟨-5, 2, 4, 25, [alongK 27 16 0, rayLocal 2 0, rayLocal 6 0, alongK 9 4 0], rayLocal 6 2⟩,
    ⟨-5, 2, 5, 19, [alongK 27 17 0, rayLocal 3 0, rayLocal 7 0, alongK 9 5 0], rayLocal 3 2⟩,
    ⟨-5, 2, 6, 24, [alongK 27 18 0, alongK 27 21 0, rayLocal 4 0, rayLocal 9 0, alongK 9 6 0], rayLocal 9 1⟩,
    ⟨-5, 2, 7, 20, [alongK 27 19 0, rayLocal 5 0, rayLocal 8 0, alongK 9 7 0, alongK 9 8 0], rayLocal 5 2⟩,
    ⟨-5, 2, 8, 21, [alongK 27 19 0, alongK 27 20 0, rayLocal 7 0, rayLocal 10 0, alongK 9 8 0], rayLocal 7 2⟩,
    ⟨-5, 2, 9, 23, [alongK 27 21 0, rayLocal 6 0, rayLocal 11 0, alongK 9 6 0, alongK 9 9 0], rayLocal 11 1⟩,
    ⟨-5, 2, 10, 22, [alongK 27 22 0, alongK 27 23 0, rayLocal 8 0, rayLocal 11 0, alongK 9 10 0], rayLocal 8 3⟩,
    ⟨-5, 2, 11, 22, [alongK 27 23 0, rayLocal 9 0, rayLocal 10 0, alongK 9 10 0, alongK 9 11 0], alongK 9 10 1⟩]⟩,
  ⟨1, -2, 0, 0, 0, [(-1, -2, 2), (0, 2, 1), (0, -2, -2)], -1, -2, 2, 2, 0, 0, 0, 0, 2, 0, 0, 0,
   [⟨-5, 1, 0, 7, [rayLocal 12 0, rayLocal 13 0, [.f ⟨11, 2, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨11, 2, 1, 0, 2, 0, 0, 0, 0⟩], rayLocal 12 0], [.f ⟨11, 2, 0, 0, 1, 0, 0, 0, 2⟩, .f ⟨11, 2, 1, 0, 2, 0, 0, 0, 2⟩]⟩,
    ⟨-5, 1, 1, 7, [rayLocal 13 0, rayLocal 3 0, rayLocal 12 0, rayLocal 13 0], rayLocal 12 1⟩,
    ⟨-5, 1, 2, 16, [rayLocal 14 0, rayLocal 4 0, [fixedTarget 25 0 0, .f ⟨27, 0, 0, 0, 0, 1, 0, 0, 0⟩], rayLocal 14 0], rayLocal 4 1⟩,
    ⟨-5, 1, 3, 8, [rayLocal 15 0, rayLocal 1 0, rayLocal 5 0, rayLocal 15 0], rayLocal 1 1⟩,
    ⟨-5, 1, 4, 15, [rayLocal 16 0, rayLocal 2 0, rayLocal 6 0, rayLocal 16 0], rayLocal 6 2⟩,
    ⟨-5, 1, 5, 9, [rayLocal 17 0, rayLocal 3 0, rayLocal 7 0, rayLocal 17 0], rayLocal 3 2⟩,
    ⟨-5, 1, 6, 14, [rayLocal 18 0, rayLocal 21 0, rayLocal 4 0, rayLocal 9 0, rayLocal 18 0], rayLocal 9 1⟩,
    ⟨-5, 1, 7, 10, [rayLocal 19 0, rayLocal 5 0, rayLocal 8 0, rayLocal 19 0, rayLocal 20 0], rayLocal 5 2⟩,
    ⟨-5, 1, 8, 11, [rayLocal 19 0, rayLocal 20 0, rayLocal 7 0, rayLocal 10 0, rayLocal 20 0], rayLocal 7 2⟩,
    ⟨-5, 1, 9, 13, [rayLocal 21 0, rayLocal 6 0, rayLocal 11 0, rayLocal 18 0, rayLocal 21 0], rayLocal 11 1⟩,
    ⟨-5, 1, 10, 12, [rayLocal 22 0, rayLocal 23 0, rayLocal 8 0, rayLocal 11 0, rayLocal 22 0], rayLocal 8 3⟩,
    ⟨-5, 1, 11, 12, [rayLocal 23 0, rayLocal 9 0, rayLocal 10 0, rayLocal 22 0, rayLocal 23 0], rayLocal 22 1⟩,
    ⟨-4, 1, 0, 6, [rayLocal 0 0, rayLocal 1 0, alongK 11 14 0, [fixedTarget 24 0 0, .s 0 0]], alongK 11 14 2⟩,
    ⟨-4, 1, 1, 6, [rayLocal 1 0, rayLocal 15 0, [fixedTarget 24 0 0, .s 0 0], [fixedTarget 24 1 0, .s 1 0]], [fixedTarget 24 0 1, .s 0 1]⟩,
    ⟨-4, 1, 2, 15, [rayLocal 2 0, rayLocal 16 0, [fixedTarget 9 0 0, .f ⟨27, 12, 0, 0, 0, 1, 0, 0, 0⟩], [fixedTarget 24 2 0, .s 2 0]], rayLocal 16 1⟩,
    ⟨-4, 1, 3, 7, [rayLocal 3 0, rayLocal 13 0, rayLocal 17 0, [fixedTarget 24 3 0, .s 3 0]], rayLocal 13 1⟩,
    ⟨-4, 1, 4, 14, [rayLocal 4 0, rayLocal 14 0, rayLocal 18 0, [fixedTarget 24 4 0, .s 4 0]], rayLocal 18 2⟩,
    ⟨-4, 1, 5, 8, [rayLocal 5 0, rayLocal 15 0, rayLocal 19 0, [fixedTarget 24 5 0, .s 5 0]], rayLocal 15 2⟩,
    ⟨-4, 1, 6, 13, [rayLocal 6 0, rayLocal 9 0, rayLocal 16 0, rayLocal 21 0, [fixedTarget 24 6 0, .s 6 0]], rayLocal 21 1⟩,
    ⟨-4, 1, 7, 9, [rayLocal 7 0, rayLocal 17 0, rayLocal 20 0, [fixedTarget 24 7 0, .s 7 0], [fixedTarget 24 8 0, .s 8 0]], rayLocal 17 2⟩,
    ⟨-4, 1, 8, 10, [rayLocal 7 0, rayLocal 8 0, rayLocal 19 0, rayLocal 22 0, [fixedTarget 24 8 0, .s 8 0]], rayLocal 19 2⟩,
    ⟨-4, 1, 9, 12, [rayLocal 9 0, rayLocal 18 0, rayLocal 23 0, [fixedTarget 24 6 0, .s 6 0], [fixedTarget 24 9 0, .s 9 0]], rayLocal 23 1⟩,
    ⟨-4, 1, 10, 11, [rayLocal 10 0, rayLocal 11 0, rayLocal 20 0, rayLocal 23 0, [fixedTarget 24 10 0, .s 10 0]], rayLocal 20 3⟩,
    ⟨-4, 1, 11, 11, [rayLocal 11 0, rayLocal 21 0, rayLocal 22 0, [fixedTarget 24 10 0, .s 10 0], [fixedTarget 24 11 0, .s 11 0]], [fixedTarget 24 10 1, .s 10 1]⟩]⟩,
  ⟨2, -2, 1, -2, 0, [(0, 2, 3), (-1, -2, 2)], 0, 2, 3, 2, -1, -2, 2, 2, 12, 2, 1, 6,
   [⟨-7, 2, 0, 19, [coneLocal 12 0, coneLocal 13 0, boundaryK 26 2 1 0 2, coneLocal 12 0], boundaryK 26 2 1 2 2⟩,
    ⟨-7, 2, 1, 19, [coneLocal 13 0, coneLocal 3 0, coneLocal 12 0, coneLocal 13 0], coneLocal 12 1⟩,
    ⟨-7, 2, 2, 28, [coneLocal 14 0, coneLocal 4 0, boundaryJ 25 0 1 0 0, coneLocal 14 0], coneLocal 4 1⟩,
    ⟨-7, 2, 3, 20, [coneLocal 15 0, coneLocal 1 0, coneLocal 5 0, coneLocal 15 0], coneLocal 1 1⟩,
    ⟨-7, 2, 4, 27, [coneLocal 16 0, coneLocal 2 0, coneLocal 6 0, coneLocal 16 0], coneLocal 6 2⟩,
    ⟨-7, 2, 5, 21, [coneLocal 17 0, coneLocal 3 0, coneLocal 7 0, coneLocal 17 0], coneLocal 3 2⟩,
    ⟨-7, 2, 6, 26, [coneLocal 18 0, coneLocal 21 0, coneLocal 4 0, coneLocal 9 0, coneLocal 18 0], coneLocal 9 1⟩,
    ⟨-7, 2, 7, 22, [coneLocal 19 0, coneLocal 5 0, coneLocal 8 0, coneLocal 19 0, coneLocal 20 0], coneLocal 5 2⟩,
    ⟨-7, 2, 8, 23, [coneLocal 19 0, coneLocal 20 0, coneLocal 7 0, coneLocal 10 0, coneLocal 20 0], coneLocal 7 2⟩,
    ⟨-7, 2, 9, 25, [coneLocal 21 0, coneLocal 6 0, coneLocal 11 0, coneLocal 18 0, coneLocal 21 0], coneLocal 11 1⟩,
    ⟨-7, 2, 10, 24, [coneLocal 22 0, coneLocal 23 0, coneLocal 8 0, coneLocal 11 0, coneLocal 22 0], coneLocal 8 3⟩,
    ⟨-7, 2, 11, 24, [coneLocal 23 0, coneLocal 9 0, coneLocal 10 0, coneLocal 22 0, coneLocal 23 0], coneLocal 22 1⟩,
    ⟨-6, 2, 0, 18, [coneLocal 0 0, coneLocal 1 0, boundaryK 26 14 1 0 14, boundaryJ 25 0 0 0 0], boundaryK 26 14 1 2 14⟩,
    ⟨-6, 2, 1, 18, [coneLocal 1 0, coneLocal 15 0, boundaryJ 25 0 0 0 0, boundaryJ 25 1 0 0 1], boundaryJ 25 0 0 1 0⟩,
    ⟨-6, 2, 2, 27, [coneLocal 2 0, coneLocal 16 0, boundaryJ 9 0 1 0 12, boundaryJ 25 2 0 0 2], coneLocal 16 1⟩,
    ⟨-6, 2, 3, 19, [coneLocal 3 0, coneLocal 13 0, coneLocal 17 0, boundaryJ 25 3 0 0 3], coneLocal 13 1⟩,
    ⟨-6, 2, 4, 26, [coneLocal 4 0, coneLocal 14 0, coneLocal 18 0, boundaryJ 25 4 0 0 4], coneLocal 18 2⟩,
    ⟨-6, 2, 5, 20, [coneLocal 5 0, coneLocal 15 0, coneLocal 19 0, boundaryJ 25 5 0 0 5], coneLocal 15 2⟩,
    ⟨-6, 2, 6, 25, [coneLocal 6 0, coneLocal 9 0, coneLocal 16 0, coneLocal 21 0, boundaryJ 25 6 0 0 6], coneLocal 21 1⟩,
    ⟨-6, 2, 7, 21, [coneLocal 7 0, coneLocal 17 0, coneLocal 20 0, boundaryJ 25 7 0 0 7, boundaryJ 25 8 0 0 8], coneLocal 17 2⟩,
    ⟨-6, 2, 8, 22, [coneLocal 7 0, coneLocal 8 0, coneLocal 19 0, coneLocal 22 0, boundaryJ 25 8 0 0 8], coneLocal 19 2⟩,
    ⟨-6, 2, 9, 24, [coneLocal 9 0, coneLocal 18 0, coneLocal 23 0, boundaryJ 25 6 0 0 6, boundaryJ 25 9 0 0 9], coneLocal 23 1⟩,
    ⟨-6, 2, 10, 23, [coneLocal 10 0, coneLocal 11 0, coneLocal 20 0, coneLocal 23 0, boundaryJ 25 10 0 0 10], coneLocal 20 3⟩,
    ⟨-6, 2, 11, 23, [coneLocal 11 0, coneLocal 21 0, coneLocal 22 0, boundaryJ 25 10 0 0 10, boundaryJ 25 11 0 0 11], boundaryJ 25 10 0 1 10⟩]⟩,
  ⟨0, 0, 0, 0, 0, [(-2, 2, 1), (0, -2, 1), (2, -2, -2), (0, 2, -2)], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   [⟨-2, -1, 0, 22, [[fixedTarget 29 12 0], [fixedTarget 29 13 0], [fixedTarget 2 2 0], [fixedTarget 1 0 0]], [fixedTarget 29 13 2]⟩,
    ⟨-2, -1, 1, 21, [[fixedTarget 29 13 0], [.s 3 0], [fixedTarget 1 0 0], [fixedTarget 1 1 0]], [.s 3 1]⟩,
    ⟨-2, -1, 2, 12, [[fixedTarget 29 14 0], [.s 4 0], [fixedTarget 10 12 0], [fixedTarget 1 2 0]], [fixedTarget 10 12 2]⟩,
    ⟨-2, -1, 3, 20, [[fixedTarget 29 15 0], [.s 1 0], [.s 5 0], [fixedTarget 1 3 0]], [.s 5 1]⟩,
    ⟨-2, -1, 4, 13, [[fixedTarget 29 16 0], [.s 2 0], [.s 6 0], [fixedTarget 1 4 0]], [.s 2 1]⟩,
    ⟨-2, -1, 5, 19, [[fixedTarget 29 17 0], [.s 3 0], [.s 7 0], [fixedTarget 1 5 0]], [.s 7 1]⟩,
    ⟨-2, -1, 6, 14, [[fixedTarget 29 18 0], [fixedTarget 29 21 0], [.s 4 0], [.s 9 0], [fixedTarget 1 6 0]], [.s 4 2]⟩,
    ⟨-2, -1, 7, 18, [[fixedTarget 29 19 0], [.s 5 0], [.s 8 0], [fixedTarget 1 7 0], [fixedTarget 1 8 0]], [.s 8 2]⟩,
    ⟨-2, -1, 8, 17, [[fixedTarget 29 19 0], [fixedTarget 29 20 0], [.s 7 0], [.s 10 0], [fixedTarget 1 8 0]], [.s 10 2]⟩,
    ⟨-2, -1, 9, 14, [[fixedTarget 29 21 0], [.s 6 0], [.s 11 0], [fixedTarget 1 6 0], [fixedTarget 1 9 0]], [fixedTarget 1 6 1]⟩,
    ⟨-2, -1, 10, 16, [[fixedTarget 29 22 0], [fixedTarget 29 23 0], [.s 8 0], [.s 11 0], [fixedTarget 1 10 0]], [.s 11 2]⟩,
    ⟨-2, -1, 11, 15, [[fixedTarget 29 23 0], [.s 9 0], [.s 10 0], [fixedTarget 1 10 0], [fixedTarget 1 11 0]], [.s 9 2]⟩]⟩,
  ⟨1, -2, 0, 0, 0, [(-2, 2, 3), (0, -2, 1), (0, 2, -2)], -2, 2, 3, 4, 0, 0, 0, 0, 2, 0, 0, 0,
   [⟨-4, -1, 0, 24, [rayLocal 12 0, rayLocal 13 0, alongK 31 38 0, rayLocal 12 0], rayLocal 13 2⟩,
    ⟨-4, -1, 1, 22, [rayLocal 13 0, rayLocal 3 0, rayLocal 12 0, rayLocal 13 0], rayLocal 3 1⟩,
    ⟨-4, -1, 2, 14, [rayLocal 14 0, rayLocal 4 0, alongK 11 12 0, rayLocal 14 0], alongK 11 12 2⟩,
    ⟨-4, -1, 3, 21, [rayLocal 15 0, rayLocal 1 0, rayLocal 5 0, rayLocal 15 0], rayLocal 5 1⟩,
    ⟨-4, -1, 4, 15, [rayLocal 16 0, rayLocal 2 0, rayLocal 6 0, rayLocal 16 0], rayLocal 2 1⟩,
    ⟨-4, -1, 5, 20, [rayLocal 17 0, rayLocal 3 0, rayLocal 7 0, rayLocal 17 0], rayLocal 7 1⟩,
    ⟨-4, -1, 6, 16, [rayLocal 18 0, rayLocal 21 0, rayLocal 4 0, rayLocal 9 0, rayLocal 18 0], rayLocal 4 2⟩,
    ⟨-4, -1, 7, 19, [rayLocal 19 0, rayLocal 5 0, rayLocal 8 0, rayLocal 19 0, rayLocal 20 0], rayLocal 19 0⟩,
    ⟨-4, -1, 8, 19, [rayLocal 19 0, rayLocal 20 0, rayLocal 7 0, rayLocal 10 0, rayLocal 20 0], rayLocal 10 2⟩,
    ⟨-4, -1, 9, 16, [rayLocal 21 0, rayLocal 6 0, rayLocal 11 0, rayLocal 18 0, rayLocal 21 0], rayLocal 18 1⟩,
    ⟨-4, -1, 10, 18, [rayLocal 22 0, rayLocal 23 0, rayLocal 8 0, rayLocal 11 0, rayLocal 22 0], rayLocal 11 2⟩,
    ⟨-4, -1, 11, 17, [rayLocal 23 0, rayLocal 9 0, rayLocal 10 0, rayLocal 22 0, rayLocal 23 0], rayLocal 9 2⟩,
    ⟨-3, -1, 0, 23, [rayLocal 0 0, rayLocal 1 0, [fixedTarget 30 14 0, .f ⟨31, 26, 1, 0, 0, 0, 0, 0, 0⟩], [fixedTarget 28 0 0, .s 0 0]], rayLocal 1 2⟩,
    ⟨-3, -1, 1, 21, [rayLocal 1 0, rayLocal 15 0, [fixedTarget 28 0 0, .s 0 0], [fixedTarget 28 1 0, .s 1 0]], rayLocal 15 1⟩,
    ⟨-3, -1, 2, 13, [rayLocal 2 0, rayLocal 16 0, alongK 11 0 0, [fixedTarget 28 2 0, .s 2 0]], alongK 11 0 2⟩,
    ⟨-3, -1, 3, 20, [rayLocal 3 0, rayLocal 13 0, rayLocal 17 0, [fixedTarget 28 3 0, .s 3 0]], rayLocal 17 1⟩,
    ⟨-3, -1, 4, 14, [rayLocal 4 0, rayLocal 14 0, rayLocal 18 0, [fixedTarget 28 4 0, .s 4 0]], rayLocal 14 1⟩,
    ⟨-3, -1, 5, 19, [rayLocal 5 0, rayLocal 15 0, rayLocal 19 0, [fixedTarget 28 5 0, .s 5 0]], rayLocal 19 1⟩,
    ⟨-3, -1, 6, 15, [rayLocal 6 0, rayLocal 9 0, rayLocal 16 0, rayLocal 21 0, [fixedTarget 28 6 0, .s 6 0]], rayLocal 16 2⟩,
    ⟨-3, -1, 7, 18, [rayLocal 7 0, rayLocal 17 0, rayLocal 20 0, [fixedTarget 28 7 0, .s 7 0], [fixedTarget 28 8 0, .s 8 0]], [fixedTarget 28 8 0, .s 7 0]⟩,
    ⟨-3, -1, 8, 18, [rayLocal 7 0, rayLocal 8 0, rayLocal 19 0, rayLocal 22 0, [fixedTarget 28 8 0, .s 8 0]], rayLocal 22 2⟩,
    ⟨-3, -1, 9, 15, [rayLocal 9 0, rayLocal 18 0, rayLocal 23 0, [fixedTarget 28 6 0, .s 6 0], [fixedTarget 28 9 0, .s 9 0]], [fixedTarget 28 6 1, .s 6 1]⟩,
    ⟨-3, -1, 10, 17, [rayLocal 10 0, rayLocal 11 0, rayLocal 20 0, rayLocal 23 0, [fixedTarget 28 10 0, .s 10 0]], rayLocal 23 2⟩,
    ⟨-3, -1, 11, 16, [rayLocal 11 0, rayLocal 21 0, rayLocal 22 0, [fixedTarget 28 10 0, .s 10 0], [fixedTarget 28 11 0, .s 11 0]], rayLocal 21 2⟩]⟩,
  ⟨1, -2, -2, 0, 0, [(0, -2, 3), (-2, 2, 1), (2, -2, -2)], 0, -2, 3, 4, 0, 0, 0, 0, 24, 0, 0, 0,
   [⟨-4, -3, 0, 46, [alongJ 31 12 0, alongJ 31 13 0, [.f ⟨2, 2, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨2, 2, 1, 0, 2, 0, 0, 0, 0⟩], alongK 2 12 0], alongJ 31 13 2⟩,
    ⟨-4, -3, 1, 45, [alongJ 31 13 0, rayLocal 3 0, alongK 2 12 0, alongK 2 13 0], rayLocal 3 1⟩,
    ⟨-4, -3, 2, 36, [alongJ 31 14 0, rayLocal 4 0, alongJ 31 36 0, alongK 2 14 0], alongJ 31 36 2⟩,
    ⟨-4, -3, 3, 44, [alongJ 31 15 0, rayLocal 1 0, rayLocal 5 0, alongK 2 15 0], rayLocal 5 1⟩,
    ⟨-4, -3, 4, 37, [alongJ 31 16 0, rayLocal 2 0, rayLocal 6 0, alongK 2 16 0], rayLocal 2 1⟩,
    ⟨-4, -3, 5, 43, [alongJ 31 17 0, rayLocal 3 0, rayLocal 7 0, alongK 2 17 0], rayLocal 7 1⟩,
    ⟨-4, -3, 6, 38, [alongJ 31 18 0, alongJ 31 21 0, rayLocal 4 0, rayLocal 9 0, alongK 2 18 0], rayLocal 4 2⟩,
    ⟨-4, -3, 7, 42, [alongJ 31 19 0, rayLocal 5 0, rayLocal 8 0, alongK 2 19 0, alongK 2 20 0], rayLocal 8 2⟩,
    ⟨-4, -3, 8, 41, [alongJ 31 19 0, alongJ 31 20 0, rayLocal 7 0, rayLocal 10 0, alongK 2 20 0], rayLocal 10 2⟩,
    ⟨-4, -3, 9, 38, [alongJ 31 21 0, rayLocal 6 0, rayLocal 11 0, alongK 2 18 0, alongK 2 21 0], alongK 2 18 1⟩,
    ⟨-4, -3, 10, 40, [alongJ 31 22 0, alongJ 31 23 0, rayLocal 8 0, rayLocal 11 0, alongK 2 22 0], rayLocal 11 2⟩,
    ⟨-4, -3, 11, 39, [alongJ 31 23 0, rayLocal 9 0, rayLocal 10 0, alongK 2 22 0, alongK 2 23 0], rayLocal 9 2⟩,
    ⟨-3, -2, 0, 34, [alongJ 31 36 0, alongJ 31 37 0, alongK 2 14 0, alongK 2 0 0], alongJ 31 37 2⟩,
    ⟨-3, -2, 1, 33, [alongJ 31 37 0, rayLocal 15 0, alongK 2 0 0, alongK 2 1 0], rayLocal 15 1⟩,
    ⟨-3, -2, 2, 24, [alongJ 31 38 0, rayLocal 16 0, [fixedTarget 29 12 0, .f ⟨31, 12, 0, 0, 0, 1, 0, 0, 0⟩], alongK 2 2 0], [fixedTarget 29 12 2, .f ⟨31, 12, 0, 0, 0, 1, 0, 0, 2⟩]⟩,
    ⟨-3, -2, 3, 32, [alongJ 31 39 0, rayLocal 13 0, rayLocal 17 0, alongK 2 3 0], rayLocal 17 1⟩,
    ⟨-3, -2, 4, 25, [alongJ 31 40 0, rayLocal 14 0, rayLocal 18 0, alongK 2 4 0], rayLocal 14 1⟩,
    ⟨-3, -2, 5, 31, [alongJ 31 41 0, rayLocal 15 0, rayLocal 19 0, alongK 2 5 0], rayLocal 19 1⟩,
    ⟨-3, -2, 6, 26, [alongJ 31 42 0, alongJ 31 45 0, rayLocal 16 0, rayLocal 21 0, alongK 2 6 0], rayLocal 16 2⟩,
    ⟨-3, -2, 7, 30, [alongJ 31 43 0, rayLocal 17 0, rayLocal 20 0, alongK 2 7 0, alongK 2 8 0], rayLocal 20 2⟩,
    ⟨-3, -2, 8, 29, [alongJ 31 43 0, alongJ 31 44 0, rayLocal 19 0, rayLocal 22 0, alongK 2 8 0], rayLocal 22 2⟩,
    ⟨-3, -2, 9, 26, [alongJ 31 45 0, rayLocal 18 0, rayLocal 23 0, alongK 2 6 0, alongK 2 9 0], alongK 2 6 1⟩,
    ⟨-3, -2, 10, 28, [alongJ 31 46 0, alongJ 31 47 0, rayLocal 20 0, rayLocal 23 0, alongK 2 10 0], rayLocal 23 2⟩,
    ⟨-3, -2, 11, 27, [alongJ 31 47 0, rayLocal 21 0, rayLocal 22 0, alongK 2 10 0, alongK 2 11 0], rayLocal 21 2⟩]⟩,
  ⟨2, -2, 0, -2, -2, [(-2, 2, 3), (0, -2, 3)], -2, 2, 3, 4, 0, -2, 3, 4, 2, 24, 12, 1,
   [⟨-6, -3, 0, 48, [coneLocal 12 0, coneLocal 13 0, coneLocal 38 0, coneLocal 12 0], coneLocal 13 2⟩,
    ⟨-6, -3, 1, 46, [coneLocal 13 0, coneLocal 3 0, coneLocal 12 0, coneLocal 13 0], coneLocal 3 1⟩,
    ⟨-6, -3, 2, 38, [coneLocal 14 0, coneLocal 4 0, coneLocal 36 0, coneLocal 14 0], coneLocal 36 2⟩,
    ⟨-6, -3, 3, 45, [coneLocal 15 0, coneLocal 1 0, coneLocal 5 0, coneLocal 15 0], coneLocal 5 1⟩,
    ⟨-6, -3, 4, 39, [coneLocal 16 0, coneLocal 2 0, coneLocal 6 0, coneLocal 16 0], coneLocal 2 1⟩,
    ⟨-6, -3, 5, 44, [coneLocal 17 0, coneLocal 3 0, coneLocal 7 0, coneLocal 17 0], coneLocal 7 1⟩,
    ⟨-6, -3, 6, 40, [coneLocal 18 0, coneLocal 21 0, coneLocal 4 0, coneLocal 9 0, coneLocal 18 0], coneLocal 4 2⟩,
    ⟨-6, -3, 7, 43, [coneLocal 19 0, coneLocal 5 0, coneLocal 8 0, coneLocal 19 0, coneLocal 20 0], coneLocal 19 0⟩,
    ⟨-6, -3, 8, 43, [coneLocal 19 0, coneLocal 20 0, coneLocal 7 0, coneLocal 10 0, coneLocal 20 0], coneLocal 10 2⟩,
    ⟨-6, -3, 9, 40, [coneLocal 21 0, coneLocal 6 0, coneLocal 11 0, coneLocal 18 0, coneLocal 21 0], coneLocal 18 1⟩,
    ⟨-6, -3, 10, 42, [coneLocal 22 0, coneLocal 23 0, coneLocal 8 0, coneLocal 11 0, coneLocal 22 0], coneLocal 11 2⟩,
    ⟨-6, -3, 11, 41, [coneLocal 23 0, coneLocal 9 0, coneLocal 10 0, coneLocal 22 0, coneLocal 23 0], coneLocal 9 2⟩,
    ⟨-5, -3, 0, 47, [coneLocal 0 0, coneLocal 1 0, boundaryK 30 14 1 0 26, boundaryK 30 0 0 0 0], coneLocal 1 2⟩,
    ⟨-5, -3, 1, 45, [coneLocal 1 0, coneLocal 15 0, boundaryK 30 0 0 0 0, boundaryK 30 1 0 0 1], coneLocal 15 1⟩,
    ⟨-5, -3, 2, 37, [coneLocal 2 0, coneLocal 16 0, coneLocal 24 0, boundaryK 30 2 0 0 2], coneLocal 24 2⟩,
    ⟨-5, -3, 3, 44, [coneLocal 3 0, coneLocal 13 0, coneLocal 17 0, boundaryK 30 3 0 0 3], coneLocal 17 1⟩,
    ⟨-5, -3, 4, 38, [coneLocal 4 0, coneLocal 14 0, coneLocal 18 0, boundaryK 30 4 0 0 4], coneLocal 14 1⟩,
    ⟨-5, -3, 5, 43, [coneLocal 5 0, coneLocal 15 0, coneLocal 19 0, boundaryK 30 5 0 0 5], coneLocal 19 1⟩,
    ⟨-5, -3, 6, 39, [coneLocal 6 0, coneLocal 9 0, coneLocal 16 0, coneLocal 21 0, boundaryK 30 6 0 0 6], coneLocal 16 2⟩,
    ⟨-5, -3, 7, 42, [coneLocal 7 0, coneLocal 17 0, coneLocal 20 0, boundaryK 30 7 0 0 7, boundaryK 30 8 0 0 8], boundaryK 30 8 0 0 7⟩,
    ⟨-5, -3, 8, 42, [coneLocal 7 0, coneLocal 8 0, coneLocal 19 0, coneLocal 22 0, boundaryK 30 8 0 0 8], coneLocal 22 2⟩,
    ⟨-5, -3, 9, 39, [coneLocal 9 0, coneLocal 18 0, coneLocal 23 0, boundaryK 30 6 0 0 6, boundaryK 30 9 0 0 9], boundaryK 30 6 0 1 6⟩,
    ⟨-5, -3, 10, 41, [coneLocal 10 0, coneLocal 11 0, coneLocal 20 0, coneLocal 23 0, boundaryK 30 10 0 0 10], coneLocal 23 2⟩,
    ⟨-5, -3, 11, 40, [coneLocal 11 0, coneLocal 21 0, coneLocal 22 0, boundaryK 30 10 0 0 10, boundaryK 30 11 0 0 11], coneLocal 21 2⟩,
    ⟨-5, -2, 0, 36, [coneLocal 36 0, coneLocal 37 0, coneLocal 14 0, coneLocal 36 0], coneLocal 37 2⟩,
    ⟨-5, -2, 1, 34, [coneLocal 37 0, coneLocal 27 0, coneLocal 36 0, coneLocal 37 0], coneLocal 27 1⟩,
    ⟨-5, -2, 2, 26, [coneLocal 38 0, coneLocal 28 0, boundaryJ 29 12 1 0 12, coneLocal 38 0], boundaryJ 29 12 1 2 12⟩,
    ⟨-5, -2, 3, 33, [coneLocal 39 0, coneLocal 25 0, coneLocal 29 0, coneLocal 39 0], coneLocal 29 1⟩,
    ⟨-5, -2, 4, 27, [coneLocal 40 0, coneLocal 26 0, coneLocal 30 0, coneLocal 40 0], coneLocal 26 1⟩,
    ⟨-5, -2, 5, 32, [coneLocal 41 0, coneLocal 27 0, coneLocal 31 0, coneLocal 41 0], coneLocal 31 1⟩,
    ⟨-5, -2, 6, 28, [coneLocal 42 0, coneLocal 45 0, coneLocal 28 0, coneLocal 33 0, coneLocal 42 0], coneLocal 28 2⟩,
    ⟨-5, -2, 7, 31, [coneLocal 43 0, coneLocal 29 0, coneLocal 32 0, coneLocal 43 0, coneLocal 44 0], coneLocal 43 0⟩,
    ⟨-5, -2, 8, 31, [coneLocal 43 0, coneLocal 44 0, coneLocal 31 0, coneLocal 34 0, coneLocal 44 0], coneLocal 34 2⟩,
    ⟨-5, -2, 9, 28, [coneLocal 45 0, coneLocal 30 0, coneLocal 35 0, coneLocal 42 0, coneLocal 45 0], coneLocal 42 1⟩,
    ⟨-5, -2, 10, 30, [coneLocal 46 0, coneLocal 47 0, coneLocal 32 0, coneLocal 35 0, coneLocal 46 0], coneLocal 35 2⟩,
    ⟨-5, -2, 11, 29, [coneLocal 47 0, coneLocal 33 0, coneLocal 34 0, coneLocal 46 0, coneLocal 47 0], coneLocal 33 2⟩,
    ⟨-4, -2, 0, 35, [coneLocal 24 0, coneLocal 25 0, boundaryK 30 2 0 0 2, boundaryK 30 12 0 0 24], coneLocal 25 2⟩,
    ⟨-4, -2, 1, 33, [coneLocal 25 0, coneLocal 39 0, boundaryK 30 12 0 0 24, boundaryK 30 13 0 0 25], coneLocal 39 1⟩,
    ⟨-4, -2, 2, 25, [coneLocal 26 0, coneLocal 40 0, boundaryJ 29 0 0 0 0, boundaryK 30 14 0 0 26], boundaryJ 29 0 0 2 0⟩,
    ⟨-4, -2, 3, 32, [coneLocal 27 0, coneLocal 37 0, coneLocal 41 0, boundaryK 30 15 0 0 27], coneLocal 41 1⟩,
    ⟨-4, -2, 4, 26, [coneLocal 28 0, coneLocal 38 0, coneLocal 42 0, boundaryK 30 16 0 0 28], coneLocal 38 1⟩,
    ⟨-4, -2, 5, 31, [coneLocal 29 0, coneLocal 39 0, coneLocal 43 0, boundaryK 30 17 0 0 29], coneLocal 43 1⟩,
    ⟨-4, -2, 6, 27, [coneLocal 30 0, coneLocal 33 0, coneLocal 40 0, coneLocal 45 0, boundaryK 30 18 0 0 30], coneLocal 40 2⟩,
    ⟨-4, -2, 7, 30, [coneLocal 31 0, coneLocal 41 0, coneLocal 44 0, boundaryK 30 19 0 0 31, boundaryK 30 20 0 0 32], boundaryK 30 20 0 0 31⟩,
    ⟨-4, -2, 8, 30, [coneLocal 31 0, coneLocal 32 0, coneLocal 43 0, coneLocal 46 0, boundaryK 30 20 0 0 32], coneLocal 46 2⟩,
    ⟨-4, -2, 9, 27, [coneLocal 33 0, coneLocal 42 0, coneLocal 47 0, boundaryK 30 18 0 0 30, boundaryK 30 21 0 0 33], boundaryK 30 18 0 1 30⟩,
    ⟨-4, -2, 10, 29, [coneLocal 34 0, coneLocal 35 0, coneLocal 44 0, coneLocal 47 0, boundaryK 30 22 0 0 34], coneLocal 47 2⟩,
    ⟨-4, -2, 11, 28, [coneLocal 35 0, coneLocal 45 0, coneLocal 46 0, boundaryK 30 22 0 0 34, boundaryK 30 23 0 0 35], coneLocal 45 2⟩]⟩]

set_option maxRecDepth 100000 in
def certsData : List (List (List (Bool × ℕ × ℕ))) := [
  [[], [(false, 0, 1), (false, 2, 1), (true, 2, 1)], [(false, 0, 1), (false, 2, 1), (true, 2, 1)], [(false, 1, 2), (false, 2, 1), (true, 2, 1)], [(false, 1, 2), (false, 2, 1), (true, 2, 1)], [(false, 1, 1), (true, 2, 1)], [(false, 1, 1), (true, 2, 1)], [(false, 1, 1), (false, 3, 1), (true, 2, 1)], [(false, 0, 2), (false, 3, 1), (true, 2, 1)], [(false, 0, 2), (false, 3, 1), (true, 2, 1)], [(false, 0, 1), (true, 2, 1)], [(false, 0, 1), (true, 2, 1)], [(false, 0, 2), (false, 2, 4), (true, 0, 1)], [(false, 0, 2), (false, 2, 4), (true, 1, 1)], [(false, 0, 2), (false, 2, 4), (true, 0, 1)], [(false, 2, 2), (true, 0, 1)], [(false, 2, 2), (true, 0, 1)], [(false, 2, 2), (true, 1, 1)], [(false, 2, 2), (true, 0, 1)], [(false, 3, 2), (true, 1, 1)], [(false, 0, 1), (false, 3, 1), (true, 1, 1)], [(false, 0, 1), (false, 3, 1), (true, 1, 1)], [(false, 0, 1), (false, 3, 1), (true, 0, 1)], [(false, 0, 1), (false, 3, 1), (true, 1, 1)], [(false, 3, 2), (true, 0, 1)], [(false, 3, 2), (true, 0, 1)], [(false, 3, 2), (true, 1, 1)], [(false, 3, 2), (true, 0, 1)], [(false, 2, 2), (true, 1, 1)], [(false, 2, 2), (true, 1, 1)], [(false, 2, 2), (true, 0, 1)], [(false, 2, 2), (true, 1, 1)]],
  [[(false, 0, 1), (false, 2, 1), (true, 2, 2)], [], [(false, 3, 1), (true, 2, 1)], [(false, 0, 1), (false, 2, 3), (true, 0, 2)], [(false, 0, 1), (false, 2, 3), (true, 0, 2)], [(false, 0, 1), (false, 2, 1), (true, 0, 2)], [(false, 0, 1), (false, 2, 1), (true, 0, 2)], [(false, 2, 1), (true, 2, 1)], [(false, 0, 1), (false, 2, 3), (true, 1, 2)], [(false, 0, 1), (false, 2, 3), (true, 1, 2)], [(false, 0, 1), (false, 2, 1), (true, 1, 2)], [(false, 0, 1), (false, 2, 1), (true, 1, 2)], [(false, 1, 2), (true, 1, 1)], [(false, 1, 2), (true, 0, 1)], [(false, 1, 2), (true, 1, 1)], [(false, 0, 1), (false, 2, 3), (true, 1, 1)], [(false, 0, 1), (false, 2, 3), (true, 1, 1)], [(false, 0, 1), (false, 2, 3), (true, 0, 1)], [(false, 0, 1), (false, 2, 3), (true, 1, 1)], [(false, 1, 1), (true, 0, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 1), (false, 2, 1), (true, 0, 1)], [(false, 0, 1), (false, 2, 1), (true, 0, 1)], [(false, 0, 1), (false, 2, 1), (true, 1, 1)], [(false, 0, 1), (false, 2, 1), (true, 0, 1)], [(false, 0, 2), (true, 0, 1)], [(false, 0, 2), (true, 0, 1)], [(false, 0, 2), (true, 1, 1)], [(false, 0, 2), (true, 0, 1)]],
  [[(false, 0, 1), (false, 2, 1), (true, 2, 2)], [(false, 2, 1), (true, 3, 1)], [], [(false, 0, 1), (false, 2, 3), (true, 0, 2)], [(false, 0, 1), (false, 2, 3), (true, 0, 2)], [(false, 0, 1), (false, 2, 1), (true, 0, 2)], [(false, 0, 1), (false, 2, 1), (true, 0, 2)], [(false, 2, 1), (true, 2, 1)], [(false, 0, 1), (false, 2, 3), (true, 1, 2)], [(false, 0, 1), (false, 2, 3), (true, 1, 2)], [(false, 0, 1), (false, 2, 1), (true, 1, 2)], [(false, 0, 1), (false, 2, 1), (true, 1, 2)], [(false, 1, 2), (true, 1, 1)], [(false, 1, 2), (true, 0, 1)], [(false, 1, 2), (true, 1, 1)], [(false, 0, 1), (false, 2, 3), (true, 1, 1)], [(false, 0, 1), (false, 2, 3), (true, 1, 1)], [(false, 0, 1), (false, 2, 3), (true, 0, 1)], [(false, 0, 1), (false, 2, 3), (true, 1, 1)], [(false, 1, 1), (true, 0, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 1), (false, 2, 1), (true, 0, 1)], [(false, 0, 1), (false, 2, 1), (true, 0, 1)], [(false, 0, 1), (false, 2, 1), (true, 1, 1)], [(false, 0, 1), (false, 2, 1), (true, 0, 1)], [(false, 0, 2), (true, 0, 1)], [(false, 0, 2), (true, 0, 1)], [(false, 0, 2), (true, 1, 1)], [(false, 0, 2), (true, 0, 1)]],
  [[(false, 0, 1), (false, 2, 2), (true, 1, 5)], [(false, 0, 3), (false, 2, 1), (true, 2, 5)], [(false, 0, 3), (false, 2, 1), (true, 2, 5)], [], [(false, 3, 1), (true, 2, 1)], [(false, 1, 2), (false, 2, 1), (true, 0, 5)], [(false, 1, 2), (false, 2, 1), (true, 0, 5)], [(false, 1, 1), (false, 2, 3), (true, 0, 5)], [(false, 2, 1), (true, 2, 1)], [(false, 2, 1), (true, 2, 1)], [(false, 0, 1), (false, 2, 2), (true, 2, 5)], [(false, 0, 1), (false, 2, 2), (true, 2, 5)], [(false, 0, 2), (true, 0, 1)], [(false, 0, 2), (true, 1, 1)], [(false, 0, 2), (true, 0, 1)], [(false, 1, 2), (true, 1, 1)], [(false, 1, 2), (true, 1, 1)], [(false, 1, 2), (true, 0, 1)], [(false, 1, 2), (true, 1, 1)], [(false, 1, 4), (false, 2, 2), (true, 1, 5)], [(false, 1, 1), (true, 0, 1)], [(false, 1, 1), (true, 0, 1)], [(false, 1, 1), (true, 1, 1)], [(false, 1, 1), (true, 0, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 2), (true, 0, 1), (true, 1, 3)], [(false, 0, 2), (true, 0, 1), (true, 1, 3)], [(false, 0, 4), (false, 3, 2), (true, 0, 5)], [(false, 0, 4), (false, 3, 2), (true, 1, 5)]],
  [[(false, 0, 1), (false, 2, 2), (true, 1, 5)], [(false, 0, 3), (false, 2, 1), (true, 2, 5)], [(false, 0, 3), (false, 2, 1), (true, 2, 5)], [(false, 2, 1), (true, 3, 1)], [], [(false, 0, 1), (false, 2, 2), (true, 3, 5)], [(false, 1, 2), (false, 2, 1), (true, 0, 5)], [(false, 1, 1), (false, 2, 3), (true, 0, 5)], [(false, 2, 1), (true, 2, 1)], [(false, 2, 1), (true, 2, 1)], [(false, 0, 1), (false, 2, 2), (true, 2, 5)], [(false, 0, 1), (false, 2, 2), (true, 2, 5)], [(false, 0, 2), (true, 0, 1)], [(false, 0, 2), (true, 1, 1)], [(false, 0, 2), (true, 0, 1)], [(false, 1, 2), (true, 1, 1)], [(false, 1, 2), (true, 1, 1)], [(false, 1, 2), (true, 0, 1)], [(false, 1, 2), (true, 1, 1)], [(false, 1, 4), (false, 2, 2), (true, 1, 5)], [(false, 1, 1), (true, 0, 1)], [(false, 1, 1), (true, 0, 1)], [(false, 1, 1), (true, 1, 1)], [(false, 1, 1), (true, 0, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 2), (true, 0, 1), (true, 1, 3)], [(false, 0, 2), (true, 0, 1), (true, 1, 3)], [(false, 0, 2), (true, 0, 3), (true, 1, 1)], [(false, 0, 2), (true, 0, 1), (true, 1, 3)]],
  [[(false, 2, 1), (true, 1, 1)], [(false, 0, 1), (false, 2, 1), (true, 2, 1)], [(false, 0, 1), (false, 2, 1), (true, 2, 1)], [(false, 0, 2), (false, 2, 1), (true, 1, 1)], [(false, 0, 2), (false, 2, 1), (true, 1, 1)], [], [(false, 3, 1), (true, 2, 1)], [(false, 1, 1), (false, 2, 1), (true, 0, 1)], [(false, 0, 2), (false, 2, 1), (true, 0, 1)], [(false, 0, 2), (false, 2, 1), (true, 0, 1)], [(false, 2, 1), (true, 2, 1)], [(false, 2, 1), (true, 2, 1)], [(false, 0, 4), (false, 2, 2), (true, 0, 1)], [(false, 0, 4), (false, 2, 2), (true, 1, 1)], [(false, 0, 4), (false, 2, 2), (true, 0, 1)], [(false, 0, 2), (true, 0, 1)], [(false, 0, 2), (true, 0, 1)], [(false, 0, 2), (true, 1, 1)], [(false, 0, 2), (true, 0, 1)], [(false, 1, 2), (true, 1, 1)], [(false, 1, 1), (false, 2, 1), (true, 1, 1)], [(false, 1, 1), (false, 2, 1), (true, 1, 1)], [(false, 1, 1), (false, 2, 1), (true, 0, 1)], [(false, 1, 1), (false, 2, 1), (true, 1, 1)], [(false, 1, 2), (true, 0, 1)], [(false, 1, 2), (true, 0, 1)], [(false, 1, 2), (true, 1, 1)], [(false, 1, 2), (true, 0, 1)], [(false, 0, 2), (true, 1, 1)], [(false, 0, 2), (true, 1, 1)], [(false, 0, 2), (true, 0, 1)], [(false, 0, 2), (true, 1, 1)]],
  [[(false, 2, 1), (true, 1, 1)], [(false, 0, 1), (false, 2, 1), (true, 2, 1)], [(false, 0, 1), (false, 2, 1), (true, 2, 1)], [(false, 0, 2), (false, 2, 1), (true, 1, 1)], [(false, 0, 2), (false, 2, 1), (true, 1, 1)], [(false, 2, 1), (true, 3, 1)], [], [(false, 1, 1), (false, 2, 1), (true, 0, 1)], [(false, 0, 2), (false, 2, 1), (true, 0, 1)], [(false, 0, 2), (false, 2, 1), (true, 0, 1)], [(false, 2, 1), (true, 2, 1)], [(false, 2, 1), (true, 2, 1)], [(false, 0, 4), (false, 2, 2), (true, 0, 1)], [(false, 0, 4), (false, 2, 2), (true, 1, 1)], [(false, 0, 4), (false, 2, 2), (true, 0, 1)], [(false, 0, 2), (true, 0, 1)], [(false, 0, 2), (true, 0, 1)], [(false, 0, 2), (true, 1, 1)], [(false, 0, 2), (true, 0, 1)], [(false, 1, 2), (true, 1, 1)], [(false, 0, 2), (false, 2, 1), (true, 2, 1)], [(false, 1, 1), (false, 2, 1), (true, 1, 1)], [(false, 0, 2), (false, 2, 1), (true, 2, 1)], [(false, 1, 1), (false, 2, 1), (true, 1, 1)], [(false, 1, 2), (true, 0, 1)], [(false, 1, 2), (true, 0, 1)], [(false, 1, 2), (true, 1, 1)], [(false, 1, 2), (true, 0, 1)], [(false, 0, 2), (true, 1, 1)], [(false, 0, 2), (true, 1, 1)], [(false, 0, 2), (true, 0, 1)], [(false, 0, 2), (true, 1, 1)]],
  [[(false, 0, 1), (false, 2, 1), (true, 3, 2)], [(false, 2, 1), (true, 2, 1)], [(false, 2, 1), (true, 2, 1)], [(false, 0, 1), (false, 2, 3), (true, 1, 2)], [(false, 0, 1), (false, 2, 3), (true, 1, 2)], [(false, 0, 1), (false, 2, 1), (true, 1, 2)], [(false, 0, 1), (false, 2, 1), (true, 1, 2)], [], [(false, 0, 1), (false, 2, 3), (true, 0, 2)], [(false, 0, 1), (false, 2, 3), (true, 0, 2)], [(false, 0, 1), (false, 2, 1), (true, 0, 2)], [(false, 0, 1), (false, 2, 1), (true, 0, 2)], [(false, 0, 2), (true, 1, 1)], [(false, 0, 2), (true, 0, 1)], [(false, 0, 2), (true, 1, 1)], [(false, 0, 1), (false, 2, 1), (true, 0, 1)], [(false, 0, 1), (false, 2, 1), (true, 0, 1)], [(false, 0, 1), (false, 2, 1), (true, 1, 1)], [(false, 0, 1), (false, 2, 1), (true, 0, 1)], [(false, 0, 1), (true, 0, 1)], [(false, 1, 1), (true, 1, 1)], [(false, 1, 1), (true, 1, 1)], [(false, 1, 1), (true, 0, 1)], [(false, 1, 1), (true, 1, 1)], [(false, 0, 1), (false, 2, 3), (true, 1, 2)], [(false, 0, 1), (false, 2, 3), (true, 1, 2)], [(false, 0, 1), (false, 2, 3), (true, 0, 2)], [(false, 0, 1), (false, 2, 3), (true, 1, 2)], [(false, 1, 2), (true, 0, 1)], [(false, 1, 2), (true, 0, 1)], [(false, 1, 2), (true, 1, 1)], [(false, 1, 2), (true, 0, 1)]],
  [[(false, 0, 1), (false, 2, 2), (true, 0, 5)], [(false, 1, 1), (false, 2, 3), (true, 0, 5)], [(false, 1, 1), (false, 2, 3), (true, 0, 5)], [(false, 2, 1), (true, 2, 1)], [(false, 2, 1), (true, 2, 1)], [(false, 0, 1), (false, 2, 2), (true, 2, 5)], [(false, 0, 1), (false, 2, 2), (true, 2, 5)], [(false, 0, 3), (false, 2, 1), (true, 2, 5)], [], [(false, 3, 1), (true, 2, 1)], [(false, 1, 2), (false, 2, 1), (true, 0, 5)], [(false, 1, 2), (false, 2, 1), (true, 0, 5)], [(false, 1, 2), (true, 0, 1)], [(false, 1, 2), (true, 1, 1)], [(false, 1, 2), (true, 0, 1)], [(false, 0, 2), (true, 1, 1)], [(false, 0, 2), (true, 1, 1)], [(false, 0, 2), (true, 0, 1)], [(false, 0, 2), (true, 1, 1)], [(false, 0, 2), (true, 0, 2), (true, 1, 3)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 1), (true, 0, 1)], [(false, 1, 1), (true, 1, 1)], [(false, 1, 1), (true, 1, 1)], [(false, 1, 1), (true, 0, 1)], [(false, 1, 1), (true, 1, 1)], [(false, 1, 4), (false, 2, 2), (true, 1, 5)], [(false, 1, 4), (false, 2, 2), (true, 1, 5)], [(false, 1, 4), (false, 2, 2), (true, 0, 5)], [(false, 1, 4), (false, 2, 2), (true, 1, 5)]],
  [[(false, 0, 1), (false, 2, 2), (true, 0, 5)], [(false, 1, 1), (false, 2, 3), (true, 0, 5)], [(false, 1, 1), (false, 2, 3), (true, 0, 5)], [(false, 2, 1), (true, 2, 1)], [(false, 2, 1), (true, 2, 1)], [(false, 0, 1), (false, 2, 2), (true, 2, 5)], [(false, 0, 1), (false, 2, 2), (true, 2, 5)], [(false, 0, 3), (false, 2, 1), (true, 2, 5)], [(false, 2, 1), (true, 3, 1)], [], [(false, 0, 1), (false, 2, 2), (true, 3, 5)], [(false, 1, 2), (false, 2, 1), (true, 0, 5)], [(false, 1, 2), (true, 0, 1)], [(false, 1, 2), (true, 1, 1)], [(false, 1, 2), (true, 0, 1)], [(false, 0, 2), (true, 1, 1)], [(false, 0, 2), (true, 1, 1)], [(false, 0, 2), (true, 0, 1)], [(false, 0, 2), (true, 1, 1)], [(false, 0, 2), (true, 0, 2), (true, 1, 3)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 1), (true, 0, 1)], [(false, 1, 1), (true, 1, 1)], [(false, 1, 1), (true, 1, 1)], [(false, 1, 1), (true, 0, 1)], [(false, 1, 1), (true, 1, 1)], [(false, 1, 4), (false, 2, 2), (true, 1, 5)], [(false, 1, 4), (false, 2, 2), (true, 1, 5)], [(false, 1, 4), (false, 2, 2), (true, 0, 5)], [(false, 1, 4), (false, 2, 2), (true, 1, 5)]],
  [[(false, 2, 1), (true, 0, 1)], [(false, 1, 1), (false, 2, 1), (true, 0, 1)], [(false, 1, 1), (false, 2, 1), (true, 0, 1)], [(false, 0, 2), (false, 2, 1), (true, 0, 1)], [(false, 0, 2), (false, 2, 1), (true, 0, 1)], [(false, 2, 1), (true, 2, 1)], [(false, 2, 1), (true, 2, 1)], [(false, 0, 1), (false, 2, 1), (true, 2, 1)], [(false, 0, 2), (false, 2, 1), (true, 1, 1)], [(false, 0, 2), (false, 2, 1), (true, 1, 1)], [], [(false, 3, 1), (true, 2, 1)], [(false, 1, 2), (false, 2, 2), (true, 1, 1)], [(false, 1, 2), (false, 2, 2), (true, 0, 1)], [(false, 1, 2), (false, 2, 2), (true, 1, 1)], [(false, 1, 2), (true, 0, 1)], [(false, 1, 2), (true, 0, 1)], [(false, 1, 2), (true, 1, 1)], [(false, 1, 2), (true, 0, 1)], [(false, 0, 2), (true, 1, 1)], [(false, 0, 2), (false, 2, 1), (true, 0, 1)], [(false, 0, 2), (false, 2, 1), (true, 0, 1)], [(false, 0, 2), (false, 2, 1), (true, 1, 1)], [(false, 0, 2), (false, 2, 1), (true, 0, 1)], [(false, 0, 2), (true, 0, 1)], [(false, 0, 2), (true, 0, 1)], [(false, 0, 2), (true, 1, 1)], [(false, 0, 2), (true, 0, 1)], [(false, 1, 2), (true, 1, 1)], [(false, 1, 2), (true, 1, 1)], [(false, 1, 2), (true, 0, 1)], [(false, 1, 2), (true, 1, 1)]],
  [[(false, 2, 1), (true, 0, 1)], [(false, 0, 1), (false, 2, 1), (true, 3, 1)], [(false, 1, 1), (false, 2, 1), (true, 0, 1)], [(false, 0, 2), (false, 2, 1), (true, 0, 1)], [(false, 0, 2), (false, 2, 1), (true, 0, 1)], [(false, 2, 1), (true, 2, 1)], [(false, 2, 1), (true, 2, 1)], [(false, 0, 1), (false, 2, 1), (true, 2, 1)], [(false, 0, 2), (false, 2, 1), (true, 1, 1)], [(false, 0, 2), (false, 2, 1), (true, 1, 1)], [(false, 2, 1), (true, 3, 1)], [], [(false, 1, 2), (false, 2, 2), (true, 1, 1)], [(false, 0, 4), (false, 2, 2), (true, 2, 1)], [(false, 1, 2), (false, 2, 2), (true, 1, 1)], [(false, 1, 2), (true, 0, 1)], [(false, 1, 2), (true, 0, 1)], [(false, 1, 2), (true, 1, 1)], [(false, 1, 2), (true, 0, 1)], [(false, 0, 2), (true, 1, 1)], [(false, 0, 2), (false, 2, 1), (true, 0, 1)], [(false, 0, 2), (false, 2, 1), (true, 0, 1)], [(false, 0, 2), (false, 2, 1), (true, 1, 1)], [(false, 0, 2), (false, 2, 1), (true, 0, 1)], [(false, 0, 2), (true, 0, 1)], [(false, 0, 2), (true, 0, 1)], [(false, 0, 2), (true, 1, 1)], [(false, 0, 2), (true, 0, 1)], [(false, 1, 2), (true, 1, 1)], [(false, 1, 2), (true, 1, 1)], [(false, 1, 2), (true, 0, 1)], [(false, 1, 2), (true, 1, 1)]],
  [[(false, 0, 1), (false, 1, 1), (true, 2, 6)], [(false, 1, 1), (true, 1, 2)], [(false, 1, 1), (true, 1, 2)], [(false, 0, 1), (true, 0, 2)], [(false, 0, 1), (true, 0, 2)], [(false, 0, 1), (false, 1, 1), (true, 0, 6)], [(false, 0, 1), (false, 1, 1), (true, 0, 6)], [(false, 1, 1), (true, 0, 2)], [(false, 0, 1), (true, 1, 2)], [(false, 0, 1), (true, 1, 2)], [(false, 0, 1), (false, 1, 1), (true, 1, 6)], [(false, 0, 1), (false, 1, 1), (true, 1, 6)], [], [(false, 0, 1), (true, 2, 1)], [(false, 2, 1), (true, 1, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 1), (false, 1, 1), (true, 1, 3)], [(false, 0, 1), (true, 0, 2)], [(false, 0, 1), (true, 0, 2)], [(false, 0, 1), (true, 1, 2)], [(false, 0, 1), (true, 0, 2)], [(false, 0, 1), (true, 3, 2)], [(false, 0, 1), (true, 2, 2)], [(false, 0, 1), (false, 1, 1), (true, 1, 3)], [(false, 0, 1), (false, 1, 1), (true, 0, 3)], [(false, 1, 1), (true, 0, 1)], [(false, 1, 1), (true, 0, 1)], [(false, 1, 1), (true, 1, 1)], [(false, 1, 1), (true, 0, 1)]],
  [[(false, 0, 1), (false, 1, 1), (true, 2, 6)], [(false, 0, 1), (true, 1, 2)], [(false, 0, 1), (true, 1, 2)], [(false, 1, 1), (true, 0, 2)], [(false, 1, 1), (true, 0, 2)], [(false, 0, 1), (false, 1, 1), (true, 0, 6)], [(false, 0, 1), (false, 1, 1), (true, 0, 6)], [(false, 0, 1), (true, 0, 2)], [(false, 1, 1), (true, 1, 2)], [(false, 1, 1), (true, 1, 2)], [(false, 0, 1), (false, 1, 1), (true, 1, 6)], [(false, 0, 1), (false, 1, 1), (true, 1, 6)], [(false, 0, 1), (true, 2, 1)], [], [(false, 2, 1), (true, 0, 1)], [(false, 1, 1), (true, 1, 1)], [(false, 1, 1), (true, 1, 1)], [(false, 1, 1), (true, 0, 1)], [(false, 1, 1), (true, 1, 1)], [(false, 0, 1), (false, 1, 1), (true, 1, 3)], [(false, 0, 1), (true, 1, 2)], [(false, 0, 1), (true, 1, 2)], [(false, 0, 1), (true, 0, 2)], [(false, 0, 1), (true, 1, 2)], [(false, 0, 1), (false, 1, 1), (true, 0, 3)], [(false, 0, 1), (false, 1, 1), (true, 0, 3)], [(false, 2, 1), (true, 0, 2)], [(false, 2, 1), (true, 1, 2)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 1), (true, 0, 1)]],
  [[(false, 0, 1), (false, 1, 1), (true, 2, 6)], [(false, 1, 1), (true, 1, 2)], [(false, 1, 1), (true, 1, 2)], [(false, 0, 1), (true, 0, 2)], [(false, 0, 1), (true, 0, 2)], [(false, 0, 1), (false, 1, 1), (true, 0, 6)], [(false, 0, 1), (false, 1, 1), (true, 0, 6)], [(false, 1, 1), (true, 0, 2)], [(false, 0, 1), (true, 1, 2)], [(false, 0, 1), (true, 1, 2)], [(false, 0, 1), (false, 1, 1), (true, 1, 6)], [(false, 0, 1), (false, 1, 1), (true, 1, 6)], [(false, 1, 1), (true, 2, 1)], [(false, 0, 1), (true, 2, 1)], [], [(false, 0, 1), (true, 1, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 1), (false, 1, 1), (true, 1, 3)], [(false, 0, 1), (true, 0, 2)], [(false, 0, 1), (true, 0, 2)], [(false, 0, 1), (true, 1, 2)], [(false, 0, 1), (true, 0, 2)], [(false, 0, 1), (true, 3, 2)], [(false, 0, 1), (true, 2, 2)], [(false, 0, 1), (false, 1, 1), (true, 1, 3)], [(false, 0, 1), (false, 1, 1), (true, 0, 3)], [(false, 1, 1), (true, 0, 1)], [(false, 1, 1), (true, 0, 1)], [(false, 1, 1), (true, 1, 1)], [(false, 1, 1), (true, 0, 1)]],
  [[(false, 0, 1), (true, 2, 2)], [(false, 0, 3), (false, 1, 1), (true, 1, 2)], [(false, 0, 3), (false, 1, 1), (true, 1, 2)], [(false, 1, 1), (true, 1, 2)], [(false, 1, 1), (true, 1, 2)], [(false, 0, 1), (true, 0, 2)], [(false, 0, 1), (true, 0, 2)], [(false, 0, 3), (false, 1, 1), (true, 0, 2)], [(false, 1, 1), (true, 0, 2)], [(false, 1, 1), (true, 0, 2)], [(false, 0, 1), (true, 1, 2)], [(false, 0, 1), (true, 1, 2)], [(false, 1, 1), (true, 0, 1)], [(false, 1, 1), (true, 1, 1)], [(false, 1, 1), (true, 0, 1)], [], [(false, 2, 1), (true, 0, 1)], [(false, 3, 1), (true, 0, 1)], [(false, 2, 1), (true, 0, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 3), (false, 1, 1), (true, 1, 2)], [(false, 3, 1), (true, 0, 2)], [(false, 0, 3), (false, 1, 1), (true, 0, 2)], [(false, 3, 1), (true, 0, 2)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 3), (false, 1, 1), (true, 0, 1)], [(false, 0, 3), (false, 1, 1), (true, 0, 1)], [(false, 2, 1), (true, 0, 1)], [(false, 2, 1), (true, 1, 1)]],
  [[(false, 0, 1), (true, 2, 2)], [(false, 0, 3), (false, 1, 1), (true, 1, 2)], [(false, 0, 3), (false, 1, 1), (true, 1, 2)], [(false, 1, 1), (true, 1, 2)], [(false, 1, 1), (true, 1, 2)], [(false, 0, 1), (true, 0, 2)], [(false, 0, 1), (true, 0, 2)], [(false, 0, 3), (false, 1, 1), (true, 0, 2)], [(false, 1, 1), (true, 0, 2)], [(false, 1, 1), (true, 0, 2)], [(false, 0, 1), (true, 1, 2)], [(false, 0, 1), (true, 1, 2)], [(false, 1, 1), (true, 0, 1)], [(false, 1, 1), (true, 1, 1)], [(false, 1, 1), (true, 0, 1)], [(false, 0, 1), (true, 2, 1)], [], [(false, 0, 1), (true, 2, 1)], [(false, 2, 1), (true, 1, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 3), (false, 1, 1), (true, 1, 2)], [(false, 2, 1), (true, 0, 2)], [(false, 0, 3), (false, 1, 1), (true, 0, 2)], [(false, 2, 1), (true, 0, 2)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 1), (true, 3, 1)], [(false, 0, 1), (true, 2, 1)], [(false, 0, 3), (false, 1, 1), (true, 1, 1)], [(false, 0, 3), (false, 1, 1), (true, 0, 1)]],
  [[(false, 1, 1), (true, 2, 2)], [(false, 0, 1), (false, 1, 3), (true, 1, 2)], [(false, 0, 1), (false, 1, 3), (true, 1, 2)], [(false, 0, 1), (true, 1, 2)], [(false, 0, 1), (true, 1, 2)], [(false, 1, 1), (true, 0, 2)], [(false, 1, 1), (true, 0, 2)], [(false, 0, 1), (false, 1, 3), (true, 0, 2)], [(false, 0, 1), (true, 0, 2)], [(false, 0, 1), (true, 0, 2)], [(false, 1, 1), (true, 1, 2)], [(false, 1, 1), (true, 1, 2)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 1), (true, 3, 1)], [(false, 0, 1), (true, 2, 1)], [], [(false, 2, 1), (true, 0, 1)], [(false, 1, 1), (true, 1, 1)], [(false, 0, 1), (true, 2, 2)], [(false, 0, 1), (false, 1, 3), (true, 1, 2)], [(false, 0, 1), (true, 2, 2)], [(false, 0, 1), (false, 1, 3), (true, 1, 2)], [(false, 0, 1), (true, 1, 2)], [(false, 0, 1), (true, 1, 2)], [(false, 0, 1), (true, 0, 2)], [(false, 0, 1), (true, 1, 2)], [(false, 0, 1), (false, 1, 3), (true, 0, 1)], [(false, 0, 1), (false, 1, 3), (true, 0, 1)], [(false, 2, 1), (true, 0, 1)], [(false, 2, 1), (true, 1, 1)]],
  [[(false, 0, 1), (true, 2, 2)], [(false, 0, 3), (false, 1, 1), (true, 1, 2)], [(false, 0, 3), (false, 1, 1), (true, 1, 2)], [(false, 1, 1), (true, 1, 2)], [(false, 1, 1), (true, 1, 2)], [(false, 0, 1), (true, 0, 2)], [(false, 0, 1), (true, 0, 2)], [(false, 0, 3), (false, 1, 1), (true, 0, 2)], [(false, 1, 1), (true, 0, 2)], [(false, 1, 1), (true, 0, 2)], [(false, 0, 1), (true, 1, 2)], [(false, 0, 1), (true, 1, 2)], [(false, 1, 1), (true, 0, 1)], [(false, 1, 1), (true, 1, 1)], [(false, 1, 1), (true, 0, 1)], [(false, 0, 1), (true, 2, 1)], [(false, 1, 1), (true, 2, 1)], [(false, 0, 1), (true, 2, 1)], [], [(false, 0, 1), (true, 1, 1)], [(false, 1, 1), (true, 2, 2)], [(false, 0, 3), (false, 1, 1), (true, 1, 2)], [(false, 1, 1), (true, 2, 2)], [(false, 0, 3), (false, 1, 1), (true, 1, 2)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 1), (true, 3, 1)], [(false, 0, 1), (true, 2, 1)], [(false, 0, 3), (false, 1, 1), (true, 1, 1)], [(false, 0, 3), (false, 1, 1), (true, 0, 1)]],
  [[(false, 1, 1), (true, 3, 2)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 2), (false, 1, 3), (true, 1, 2)], [(false, 0, 2), (false, 1, 3), (true, 1, 2)], [(false, 1, 1), (true, 1, 2)], [(false, 1, 1), (true, 1, 2)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 2), (false, 1, 3), (true, 0, 2)], [(false, 0, 2), (false, 1, 3), (true, 0, 2)], [(false, 1, 1), (true, 0, 2)], [(false, 1, 1), (true, 0, 2)], [(false, 0, 2), (false, 1, 3), (true, 0, 1)], [(false, 0, 2), (false, 1, 3), (true, 1, 1)], [(false, 0, 2), (false, 1, 3), (true, 0, 1)], [(false, 1, 1), (true, 0, 1)], [(false, 1, 1), (true, 0, 1)], [(false, 1, 1), (true, 1, 1)], [(false, 1, 1), (true, 0, 1)], [], [(false, 0, 1), (true, 1, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 2), (false, 1, 3), (true, 1, 2)], [(false, 0, 2), (false, 1, 3), (true, 1, 2)], [(false, 0, 2), (false, 1, 3), (true, 0, 2)], [(false, 0, 2), (false, 1, 3), (true, 1, 2)], [(false, 0, 2), (true, 0, 1)], [(false, 0, 2), (true, 0, 1)], [(false, 0, 2), (true, 1, 1)], [(false, 0, 2), (true, 0, 1)]],
  [[(false, 0, 1), (false, 1, 1), (true, 3, 3)], [(false, 1, 1), (true, 0, 1)], [(false, 1, 1), (true, 0, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 1), (false, 1, 1), (true, 1, 3)], [(false, 0, 1), (false, 1, 1), (true, 1, 3)], [(false, 1, 1), (true, 1, 1)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 1), (false, 1, 1), (true, 0, 3)], [(false, 0, 1), (false, 1, 1), (true, 0, 3)], [(false, 0, 2), (true, 0, 1)], [(false, 0, 2), (true, 1, 1)], [(false, 0, 2), (true, 0, 1)], [(false, 0, 2), (false, 1, 2), (true, 0, 3)], [(false, 0, 2), (false, 1, 2), (true, 0, 3)], [(false, 2, 2), (true, 0, 1)], [(false, 2, 2), (true, 1, 1)], [(false, 1, 1), (true, 0, 1)], [], [(false, 2, 1), (true, 0, 1)], [(false, 3, 1), (true, 0, 1)], [(false, 2, 1), (true, 0, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 2), (false, 1, 2), (true, 1, 3)], [(false, 0, 2), (false, 1, 2), (true, 1, 3)], [(false, 0, 2), (false, 1, 2), (true, 0, 3)], [(false, 0, 2), (false, 1, 2), (true, 1, 3)]],
  [[(false, 0, 1), (false, 1, 1), (true, 3, 3)], [(false, 1, 1), (true, 0, 1)], [(false, 1, 1), (true, 0, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 1), (false, 1, 1), (true, 1, 3)], [(false, 0, 1), (false, 1, 1), (true, 1, 3)], [(false, 1, 1), (true, 1, 1)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 1), (false, 1, 1), (true, 0, 3)], [(false, 0, 1), (false, 1, 1), (true, 0, 3)], [(false, 0, 2), (true, 0, 1)], [(false, 0, 2), (true, 1, 1)], [(false, 0, 2), (true, 0, 1)], [(false, 0, 2), (true, 3, 1)], [(false, 0, 2), (true, 2, 1)], [(false, 0, 2), (false, 1, 2), (true, 1, 3)], [(false, 0, 2), (false, 1, 2), (true, 0, 3)], [(false, 1, 1), (true, 0, 1)], [(false, 0, 1), (true, 2, 1)], [], [(false, 0, 1), (true, 2, 1)], [(false, 2, 1), (true, 1, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 2), (false, 1, 2), (true, 1, 3)], [(false, 0, 2), (false, 1, 2), (true, 1, 3)], [(false, 0, 2), (false, 1, 2), (true, 0, 3)], [(false, 0, 2), (false, 1, 2), (true, 1, 3)]],
  [[(false, 0, 1), (false, 1, 1), (true, 3, 3)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 1), (true, 0, 1)], [(false, 1, 1), (true, 1, 1)], [(false, 1, 1), (true, 1, 1)], [(false, 0, 1), (false, 1, 1), (true, 1, 3)], [(false, 0, 1), (false, 1, 1), (true, 1, 3)], [(false, 0, 1), (true, 1, 1)], [(false, 1, 1), (true, 0, 1)], [(false, 1, 1), (true, 0, 1)], [(false, 0, 1), (false, 1, 1), (true, 0, 3)], [(false, 0, 1), (false, 1, 1), (true, 0, 3)], [(false, 0, 2), (true, 1, 1)], [(false, 0, 2), (true, 0, 1)], [(false, 0, 2), (true, 1, 1)], [(false, 0, 2), (false, 1, 2), (true, 0, 3)], [(false, 0, 2), (false, 1, 2), (true, 0, 3)], [(false, 2, 2), (true, 0, 1)], [(false, 2, 2), (true, 1, 1)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 1), (true, 3, 1)], [(false, 0, 1), (true, 2, 1)], [], [(false, 2, 1), (true, 0, 1)], [(false, 1, 1), (true, 1, 1)], [(false, 1, 1), (true, 1, 1)], [(false, 1, 1), (true, 0, 1)], [(false, 1, 1), (true, 1, 1)], [(false, 0, 2), (true, 2, 1)], [(false, 0, 2), (false, 1, 2), (true, 1, 3)], [(false, 0, 2), (true, 2, 1)], [(false, 0, 2), (false, 1, 2), (true, 1, 3)]],
  [[(false, 0, 1), (false, 1, 1), (true, 3, 3)], [(false, 1, 1), (true, 0, 1)], [(false, 1, 1), (true, 0, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 1), (false, 1, 1), (true, 1, 3)], [(false, 0, 1), (false, 1, 1), (true, 1, 3)], [(false, 1, 1), (true, 1, 1)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 1), (false, 1, 1), (true, 0, 3)], [(false, 0, 1), (false, 1, 1), (true, 0, 3)], [(false, 0, 2), (true, 0, 1)], [(false, 0, 2), (true, 1, 1)], [(false, 0, 2), (true, 0, 1)], [(false, 0, 2), (true, 3, 1)], [(false, 0, 2), (true, 2, 1)], [(false, 0, 2), (false, 1, 2), (true, 1, 3)], [(false, 0, 2), (false, 1, 2), (true, 0, 3)], [(false, 1, 1), (true, 0, 1)], [(false, 0, 1), (true, 2, 1)], [(false, 1, 1), (true, 2, 1)], [(false, 0, 1), (true, 2, 1)], [], [(false, 0, 1), (true, 1, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 1, 2), (true, 2, 1)], [(false, 0, 2), (false, 1, 2), (true, 1, 3)], [(false, 1, 2), (true, 2, 1)], [(false, 0, 2), (false, 1, 2), (true, 1, 3)]],
  [[(false, 0, 1), (true, 3, 2)], [(false, 0, 3), (false, 1, 2), (true, 0, 2)], [(false, 0, 3), (false, 1, 2), (true, 0, 2)], [(false, 1, 1), (true, 0, 1)], [(false, 1, 1), (true, 0, 1)], [(false, 0, 1), (true, 1, 2)], [(false, 0, 1), (true, 1, 2)], [(false, 0, 3), (false, 1, 2), (true, 1, 2)], [(false, 1, 1), (true, 1, 1)], [(false, 1, 1), (true, 1, 1)], [(false, 0, 1), (true, 0, 2)], [(false, 0, 1), (true, 0, 2)], [(false, 3, 2), (true, 0, 1)], [(false, 0, 3), (false, 1, 2), (true, 0, 1)], [(false, 3, 2), (true, 0, 1)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 3), (false, 1, 2), (true, 0, 2)], [(false, 1, 1), (true, 0, 1)], [(false, 1, 1), (true, 0, 1)], [(false, 1, 1), (true, 1, 1)], [(false, 1, 1), (true, 0, 1)], [], [(false, 2, 1), (true, 0, 1)], [(false, 3, 1), (true, 0, 1)], [(false, 2, 1), (true, 0, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 1), (true, 1, 1)]],
  [[(false, 0, 1), (true, 3, 2)], [(false, 0, 3), (false, 1, 2), (true, 0, 2)], [(false, 0, 3), (false, 1, 2), (true, 0, 2)], [(false, 1, 1), (true, 0, 1)], [(false, 1, 1), (true, 0, 1)], [(false, 0, 1), (true, 1, 2)], [(false, 0, 1), (true, 1, 2)], [(false, 0, 3), (false, 1, 2), (true, 1, 2)], [(false, 1, 1), (true, 1, 1)], [(false, 1, 1), (true, 1, 1)], [(false, 0, 1), (true, 0, 2)], [(false, 0, 1), (true, 0, 2)], [(false, 2, 2), (true, 0, 1)], [(false, 0, 3), (false, 1, 2), (true, 0, 1)], [(false, 2, 2), (true, 0, 1)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 3), (false, 1, 2), (true, 0, 2)], [(false, 1, 1), (true, 0, 1)], [(false, 1, 1), (true, 0, 1)], [(false, 1, 1), (true, 1, 1)], [(false, 1, 1), (true, 0, 1)], [(false, 0, 1), (true, 2, 1)], [], [(false, 0, 1), (true, 2, 1)], [(false, 2, 1), (true, 1, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 1), (true, 1, 1)]],
  [[(false, 1, 1), (true, 3, 2)], [(false, 0, 2), (false, 1, 3), (true, 0, 2)], [(false, 0, 2), (false, 1, 3), (true, 0, 2)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 1), (true, 0, 1)], [(false, 1, 1), (true, 1, 2)], [(false, 1, 1), (true, 1, 2)], [(false, 0, 2), (false, 1, 3), (true, 1, 2)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 1, 1), (true, 0, 2)], [(false, 1, 1), (true, 0, 2)], [(false, 0, 2), (false, 1, 3), (true, 1, 1)], [(false, 0, 2), (true, 2, 1)], [(false, 0, 2), (false, 1, 3), (true, 1, 1)], [(false, 0, 2), (true, 1, 1)], [(false, 0, 2), (true, 1, 1)], [(false, 0, 2), (true, 0, 1)], [(false, 0, 2), (true, 1, 1)], [(false, 0, 2), (false, 1, 3), (true, 0, 2)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 1), (true, 3, 1)], [(false, 0, 1), (true, 2, 1)], [], [(false, 2, 1), (true, 0, 1)], [(false, 1, 1), (true, 1, 1)], [(false, 1, 1), (true, 1, 1)], [(false, 1, 1), (true, 0, 1)], [(false, 1, 1), (true, 1, 1)]],
  [[(false, 0, 1), (true, 3, 2)], [(false, 0, 3), (false, 1, 2), (true, 0, 2)], [(false, 0, 3), (false, 1, 2), (true, 0, 2)], [(false, 1, 1), (true, 0, 1)], [(false, 1, 1), (true, 0, 1)], [(false, 0, 1), (true, 1, 2)], [(false, 0, 1), (true, 1, 2)], [(false, 0, 3), (false, 1, 2), (true, 1, 2)], [(false, 1, 1), (true, 1, 1)], [(false, 1, 1), (true, 1, 1)], [(false, 0, 1), (true, 0, 2)], [(false, 0, 1), (true, 0, 2)], [(false, 0, 3), (false, 1, 2), (true, 1, 1)], [(false, 1, 2), (true, 2, 1)], [(false, 0, 3), (false, 1, 2), (true, 1, 1)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 3), (false, 1, 2), (true, 0, 2)], [(false, 1, 1), (true, 0, 1)], [(false, 1, 1), (true, 0, 1)], [(false, 1, 1), (true, 1, 1)], [(false, 1, 1), (true, 0, 1)], [(false, 0, 1), (true, 2, 1)], [(false, 1, 1), (true, 2, 1)], [(false, 0, 1), (true, 2, 1)], [], [(false, 0, 1), (true, 1, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 1), (true, 1, 1)]],
  [[(false, 1, 1), (true, 2, 2)], [(false, 0, 1), (true, 0, 2)], [(false, 0, 1), (true, 0, 2)], [(false, 0, 1), (false, 1, 3), (true, 0, 2)], [(false, 0, 1), (false, 1, 3), (true, 0, 2)], [(false, 1, 1), (true, 0, 2)], [(false, 1, 1), (true, 0, 2)], [(false, 0, 1), (true, 1, 2)], [(false, 0, 1), (false, 1, 3), (true, 1, 2)], [(false, 0, 1), (false, 1, 3), (true, 1, 2)], [(false, 1, 1), (true, 1, 2)], [(false, 1, 1), (true, 1, 2)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 1), (false, 1, 3), (true, 1, 1)], [(false, 3, 1), (true, 0, 1)], [(false, 0, 1), (false, 1, 3), (true, 0, 1)], [(false, 3, 1), (true, 0, 1)], [(false, 0, 1), (true, 0, 2)], [(false, 0, 1), (false, 1, 3), (true, 0, 2)], [(false, 0, 1), (false, 1, 3), (true, 0, 2)], [(false, 2, 1), (true, 0, 2)], [(false, 2, 1), (true, 1, 2)], [(false, 1, 1), (true, 0, 1)], [(false, 1, 1), (true, 0, 1)], [(false, 1, 1), (true, 1, 1)], [(false, 1, 1), (true, 0, 1)], [], [(false, 2, 1), (true, 0, 1)], [(false, 3, 1), (true, 0, 1)], [(false, 2, 1), (true, 0, 1)]],
  [[(false, 1, 1), (true, 2, 2)], [(false, 0, 1), (true, 0, 2)], [(false, 0, 1), (true, 0, 2)], [(false, 0, 1), (false, 1, 3), (true, 0, 2)], [(false, 0, 1), (false, 1, 3), (true, 0, 2)], [(false, 1, 1), (true, 0, 2)], [(false, 1, 1), (true, 0, 2)], [(false, 0, 1), (true, 1, 2)], [(false, 0, 1), (false, 1, 3), (true, 1, 2)], [(false, 0, 1), (false, 1, 3), (true, 1, 2)], [(false, 1, 1), (true, 1, 2)], [(false, 1, 1), (true, 1, 2)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 1), (false, 1, 3), (true, 1, 1)], [(false, 2, 1), (true, 0, 1)], [(false, 0, 1), (false, 1, 3), (true, 0, 1)], [(false, 2, 1), (true, 0, 1)], [(false, 0, 1), (true, 0, 2)], [(false, 0, 1), (false, 1, 3), (true, 0, 2)], [(false, 0, 1), (false, 1, 3), (true, 0, 2)], [(false, 0, 1), (false, 1, 3), (true, 1, 2)], [(false, 0, 1), (false, 1, 3), (true, 0, 2)], [(false, 1, 1), (true, 0, 1)], [(false, 1, 1), (true, 0, 1)], [(false, 1, 1), (true, 1, 1)], [(false, 1, 1), (true, 0, 1)], [(false, 0, 1), (true, 2, 1)], [], [(false, 0, 1), (true, 2, 1)], [(false, 2, 1), (true, 1, 1)]],
  [[(false, 0, 1), (true, 2, 2)], [(false, 1, 1), (true, 0, 2)], [(false, 1, 1), (true, 0, 2)], [(false, 0, 3), (false, 1, 1), (true, 0, 2)], [(false, 0, 3), (false, 1, 1), (true, 0, 2)], [(false, 0, 1), (true, 0, 2)], [(false, 0, 1), (true, 0, 2)], [(false, 1, 1), (true, 1, 2)], [(false, 0, 3), (false, 1, 1), (true, 1, 2)], [(false, 0, 3), (false, 1, 1), (true, 1, 2)], [(false, 0, 1), (true, 1, 2)], [(false, 0, 1), (true, 1, 2)], [(false, 1, 1), (true, 1, 1)], [(false, 1, 1), (true, 0, 1)], [(false, 1, 1), (true, 1, 1)], [(false, 0, 1), (true, 2, 1)], [(false, 0, 3), (false, 1, 1), (true, 1, 1)], [(false, 0, 1), (true, 2, 1)], [(false, 0, 3), (false, 1, 1), (true, 1, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 3), (false, 1, 1), (true, 0, 2)], [(false, 0, 3), (false, 1, 1), (true, 0, 2)], [(false, 2, 1), (true, 0, 2)], [(false, 2, 1), (true, 1, 2)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 1), (true, 3, 1)], [(false, 0, 1), (true, 2, 1)], [], [(false, 2, 1), (true, 0, 1)]],
  [[(false, 1, 1), (true, 2, 2)], [(false, 0, 1), (true, 0, 2)], [(false, 0, 1), (true, 0, 2)], [(false, 0, 1), (false, 1, 3), (true, 0, 2)], [(false, 0, 1), (false, 1, 3), (true, 0, 2)], [(false, 1, 1), (true, 0, 2)], [(false, 1, 1), (true, 0, 2)], [(false, 0, 1), (true, 1, 2)], [(false, 0, 1), (false, 1, 3), (true, 1, 2)], [(false, 0, 1), (false, 1, 3), (true, 1, 2)], [(false, 1, 1), (true, 1, 2)], [(false, 1, 1), (true, 1, 2)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 1, 1), (true, 2, 1)], [(false, 0, 1), (false, 1, 3), (true, 1, 1)], [(false, 1, 1), (true, 2, 1)], [(false, 0, 1), (false, 1, 3), (true, 1, 1)], [(false, 0, 1), (true, 0, 2)], [(false, 0, 1), (false, 1, 3), (true, 0, 2)], [(false, 0, 1), (false, 1, 3), (true, 0, 2)], [(false, 0, 1), (false, 1, 3), (true, 1, 2)], [(false, 0, 1), (false, 1, 3), (true, 0, 2)], [(false, 1, 1), (true, 0, 1)], [(false, 1, 1), (true, 0, 1)], [(false, 1, 1), (true, 1, 1)], [(false, 1, 1), (true, 0, 1)], [(false, 0, 1), (true, 2, 1)], [(false, 1, 1), (true, 2, 1)], [(false, 0, 1), (true, 2, 1)], []]]

def cfg : GalCert.Cfg 12 := ⟨adj, (0, 0, 4), 24, regsData, certsData, 0, 4⟩

set_option maxRecDepth 100000 in
theorem hc : cfg.check = true := by decide +kernel

theorem hV : cfg.vbound 70 = true := by decide +kernel

theorem hball : ∀ n, ball n = GalCert.ball cfg.adj cfg.x0 n
  | 0 => rfl
  | n + 1 => by rw [ball, GalCert.ball, hball n]; rfl

theorem ha (n : ℕ) (hn : 1 ≤ n) : a n = (cfg.A n : ℤ) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [a, hball, hball]
  exact GalCert.Cfg.card_step hc k

set_option maxRecDepth 100000 in
def Avals : List ℕ := [1, 4, 9, 13, 18, 22, 27, 32, 36, 41, 45, 50, 54, 58, 63, 67, 72, 76, 81, 86, 90, 95, 99, 104, 108, 112, 117, 121, 126, 130, 135, 140, 144, 149, 153, 158, 162, 166, 171, 175, 180, 184, 189, 194, 198, 203, 207, 212, 216, 220, 225, 229, 234, 238, 243, 248, 252, 257, 261, 266, 270, 274, 279, 283, 288, 292, 297, 302, 306, 311, 315, 320, 324, 328, 333, 337, 342, 346, 351, 356, 360, 365, 369, 374, 378, 382, 387, 391, 396, 400, 405, 410, 414, 419, 423, 428, 432, 436, 441, 445, 450, 454, 459, 464, 468, 473, 477, 482, 486, 490, 495, 499, 504, 508, 513, 518, 522, 527, 531, 536, 540, 544, 549, 553, 558, 562, 567, 572]

set_option maxRecDepth 100000 in
theorem hAv : (List.range 128).map cfg.Af = Avals := by decide +kernel

theorem hrec : ∀ k, (([(1, 9), (-2, 8), (1, 7), (1, 3), (-2, 2), (1, 1)] : List (ℤ × ℕ)).map fun p => p.1 * (cfg.A (k + p.2) : ℤ)).sum = 0 :=
  GalCert.Cfg.lin_zero hc hV _ (by decide)
    (GalCert.Cfg.window_of_list hAv _ _ (by decide +kernel) (by decide +kernel))

theorem hgfw : ∀ n < 70 + 2 * cfg.L, ((GalCert.csOf [1, -2, 1, 0, 0, 0, 1, -2, 1] 9).map fun p => p.1 * (cfg.A (n + p.2) : ℤ)).sum = 0 :=
  GalCert.Cfg.window_of_list hAv _ _ (by decide +kernel) (by decide +kernel)

theorem hsmall : ∀ n < 9, GalCert.conv a [1, -2, 1, 0, 0, 0, 1, -2, 1] n = ([1, 2, 2, -1, 1, -1, 2, 2, 1] : List ℤ).getD n 0 := by
  have e : a = fun n => if n = 0 then 1 else if n < 128 then (Avals.getD n 0 : ℤ) else (cfg.A n : ℤ) := by
    funext n
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; rfl
    · have h0 : n ≠ 0 := by omega
      rw [if_neg h0]
      split_ifs with h2
      · rw [ha n h, GalCert.Cfg.A_of_list hAv h2]
      · exact ha n h
  rw [e]
  decide +kernel

end P312933

open PowerSeries OMA.S_oeis_a312933 in
theorem OMA.solution : type_of% @OMA.S_oeis_a312933.main := by
  refine ⟨?_, ?_⟩
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 9 := ⟨n - 9, by omega⟩
    have h := P312933.hrec k
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
    rw [show k + 9 - 1 = k + 8 by omega,
      show k + 9 - 2 = k + 7 by omega,
      show k + 9 - 6 = k + 3 by omega,
      show k + 9 - 7 = k + 2 by omega,
      show k + 9 - 8 = k + 1 by omega,
      P312933.ha (k + 9) (by omega),
      P312933.ha (k + 8) (by omega),
      P312933.ha (k + 7) (by omega),
      P312933.ha (k + 3) (by omega),
      P312933.ha (k + 2) (by omega),
      P312933.ha (k + 1) (by omega)]
    linarith
  · have hD : ((X^6 + 1)*(X - 1)^2 : PowerSeries ℤ) = GalCert.polyOf [1, -2, 1, 0, 0, 0, 1, -2, 1] := by
      simp only [GalCert.polyOf, map_neg, map_one, map_zero, map_ofNat, map_intCast]; ring
    have hP : (X^8 + 2*X^7 + 2*X^6 - X^5 + X^4 - X^3 + 2*X^2 + 2*X + 1 : PowerSeries ℤ) = GalCert.polyOf [1, 2, 2, -1, 1, -1, 2, 2, 1] := by
      simp only [GalCert.polyOf, map_neg, map_one, map_zero, map_ofNat, map_intCast]; ring
    rw [hD, hP]
    exact GalCert.Cfg.gf_from P312933.hc P312933.hV a P312933.ha _ _ 9 (by decide) (by decide) P312933.hgfw P312933.hsmall
