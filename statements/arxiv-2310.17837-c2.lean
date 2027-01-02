-- corrects: arxiv-2310.17837
import Mathlib

/-!
BZSV Duality for Some Strongly Tempered Spherical Varieties (Mao, Wan, Zhang), https://arxiv.org/abs/2310.17837
Credit: @Harry-Jing

What the source asks. The paper poses several conjectures. Its conjecture on the degenerate Whittaker period
(Section 1.2) is stated only up to unspecified zeta factors, global constants and ramified factors, and the authors
say that the local term needed for an exact identity is not known to them; it is open. As evidence for the relative
Langlands duality and for that conjecture, the paper compares, for the six models of its Table 1, a relative trace
formula (one of whose two periods is a degenerate Whittaker period) with the Kuznetsov trace formula of SL_2. The
precise local form of the comparison is a conjecture of Section 4 (Models 1-4) and a conjecture of Section 5
(Models 5-6), each in two parts: (1) the fundamental lemma, (2) smooth transfer.

What this edition states. A PARTIAL answer: part (1), the fundamental lemma, of both of these conjectures, for all
six models, over every non-archimedean local field F. For the basic test functions,
I^+ = J^+, I^- = J^-, and I(a) = |a|^((n+1)/2) J(a) for every a in F^x (Models 1-4), and the same with the factor |4|
when the residue characteristic is not 2 (Models 5-6); n = 9, 7, 15, 27, 15, 7 is the dimension of the cubic Jordan
algebra of the model.

Whose result. Mao, Wan and Zhang, the theorems of Sections 4.2 and 5.2 of the paper, part (2) of each; for Models 1, 3
and 4 they quote Mao and Rallis.

What the earlier statement got wrong. It stated one ultrametric estimate used inside the proof for Model 5 (an
invariance of psi under division by x close to 1), not a conjecture or a theorem of the paper.

What is NOT covered. The conjecture on degenerate Whittaker periods, the global comparison of trace formulas, the
unfolding that leads to the local integrals, smooth transfer, the archimedean places, and, for Models 5-6, residue
characteristic 2. The paper's remark that the basic function is fixed by convolution with the unit of the Hecke
algebra is used as in the paper: the local integrals are written directly for the basic function.

Conventions. F is a locally compact ultrametric normed field, O = {x : norm x <= 1}. The measure on F is a Haar
measure with vol(O) = 1, which is the self-dual measure for an unramified psi, and products of copies of F carry the
product measure. The absolute value |x| of the paper is the normalised one; here it is vol(x O), so it does not depend
on the chosen norm. Finite products of copies of F carry the maximum norm, so norm <= 1 means that all coordinates lie
in O. Alternating matrices are given by their entries above the diagonal, numbered from 1 as in the paper. The
norm of the Jordan algebra is the determinant, the Pfaffian (times the extra coordinate in Models 2 and 6), or the
Freudenthal determinant of a hermitian matrix over the split octonions (Zorn vector matrices); the trace is the one for
which the identity element has norm 1 and trace 3. In Models 5 and 6 the coordinate A_i of the root e_i is the
entry (i, 6), respectively (i, 4), as in the paper's identification.
-/

namespace OMA.S_arxiv_2310_17837_c2

open MeasureTheory

/-- The upper triangular unipotent matrix with entry `x`. -/
def upper {F : Type} [CommRing F] (x : F) : Matrix.SpecialLinearGroup (Fin 2) F :=
  ⟨!![1, x; 0, 1], by simp [Matrix.det_fin_two]⟩

/-- Minus the upper triangular unipotent matrix with entry `x`. -/
def negUpper {F : Type} [CommRing F] (x : F) : Matrix.SpecialLinearGroup (Fin 2) F :=
  ⟨!![-1, -x; 0, -1], by simp [Matrix.det_fin_two]⟩

/-- The matrix with rows `(0, -1/a)` and `(a, 0)`. -/
def weyl {F : Type} [CommRing F] (a : Fˣ) : Matrix.SpecialLinearGroup (Fin 2) F :=
  ⟨!![0, -((a⁻¹ : Fˣ) : F); (a : F), 0], by simp [Matrix.det_fin_two]⟩

/-- `psi` is unramified: trivial on `O`, not trivial on `w⁻¹ O` for a uniformizer `w` (an element of largest norm
among the elements of norm less than one). -/
def IsUnramified {F : Type} [NormedField F] (ψ : AddChar F ℂ) : Prop :=
  (∀ x : F, ‖x‖ ≤ 1 → ψ x = 1) ∧
    ∃ w : F, w ≠ 0 ∧ ‖w‖ < 1 ∧ (∀ y : F, ‖y‖ < 1 → ‖y‖ ≤ ‖w‖) ∧ ∃ x : F, ‖x‖ ≤ 1 ∧ ψ (w⁻¹ * x) ≠ 1

/-- The normalised absolute value of `x`: the volume of `x O` (for the Haar measure with `vol O = 1`). -/
noncomputable def nabs {F : Type} [NormedField F] [MeasureSpace F] (x : F) : ℝ :=
  (volume ((fun y : F => x * y) '' {y : F | ‖y‖ ≤ 1})).toReal

/-- The characteristic function of the integral points (all coordinates in `O`). -/
noncomputable def charInt {X : Type} [Norm X] (x : X) : ℂ :=
  Set.indicator {x : X | ‖x‖ ≤ 1} (fun _ => 1) x

/-- The characteristic function of `SL_2(O)` on `SL_2(F)`. -/
noncomputable def charSL {F : Type} [NormedField F] (g : Matrix.SpecialLinearGroup (Fin 2) F) : ℂ :=
  Set.indicator {g : Matrix.SpecialLinearGroup (Fin 2) F | ∀ i j, ‖g.1 i j‖ ≤ 1} (fun _ => 1) g

section Kuznetsov
variable {F : Type} [NormedField F] [MeasureSpace F]

/-- The orbital integral `J(a, f')` of the Kuznetsov trace formula for `SL_2`. -/
noncomputable def orbJ (ψ : AddChar F ℂ) (f' : Matrix.SpecialLinearGroup (Fin 2) F → ℂ) (a : Fˣ) : ℂ :=
  ∫ x : F, ∫ y : F, f' (upper x * weyl a * upper y) * ψ (x + y)

/-- The singular orbital integral `J^+(f')`. -/
noncomputable def orbJPlus (ψ : AddChar F ℂ) (f' : Matrix.SpecialLinearGroup (Fin 2) F → ℂ) : ℂ :=
  ∫ x : F, f' (upper x) * ψ x

/-- The singular orbital integral `J^-(f')`. -/
noncomputable def orbJMinus (ψ : AddChar F ℂ) (f' : Matrix.SpecialLinearGroup (Fin 2) F → ℂ) : ℂ :=
  ∫ x : F, f' (negUpper x) * ψ x

/-- Models 1-4: the orbital integral `I(a, φ)`, the integral over the cubic Jordan algebra `J` (with trace `tr` and
norm `N`) of `φ(a, A) ψ((tr A - N A)/a)`; here `φ` is a function on `Y = F ⊕ J`. -/
noncomputable def orbI {J : Type} [MeasureSpace J] (ψ : AddChar F ℂ) (tr N : J → F) (φ : F × J → ℂ) (a : F) : ℂ :=
  ∫ A : J, φ (a, A) * ψ ((tr A - N A) / a)

/-- The fundamental lemma for a model of type 1-4, with Jordan algebra `J` of (odd) dimension `n`, trace `tr`, norm
`N`, identity element `e`: for `φ` the characteristic function of `Y(O)` and `f'` that of `SL_2(O)`,
`I^+ = φ(0, e) = J^+`, `I^- = φ(0, -e) = J^-`, and `I(a) = |a|^((n+1)/2) J(a)` for all `a` in `F^x`. -/
def FundamentalLemma {J : Type} [NormedAddCommGroup J] [MeasureSpace J] (ψ : AddChar F ℂ) (tr N : J → F) (e : J)
    (n : ℕ) : Prop :=
  charInt ((0 : F), e) = orbJPlus ψ charSL ∧
  charInt ((0 : F), -e) = orbJMinus ψ charSL ∧
  ∀ a : Fˣ, orbI ψ tr N charInt (a : F) = (nabs (a : F) : ℂ) ^ ((n + 1) / 2) * orbJ ψ charSL a

/-- Models 5-6: the orbital integral `I(a, φ, φ')`, the integral over `A` in `J` and `Y` in `Y'` of
`ψ((tr A - N A - ⟨Y, A⟩)/a - ⟨A, A⟩/(2a²)) φ(a, A) φ'(Y)`; `pY` is the pairing `⟨Y, A⟩` and `pA` is `⟨A, A⟩`. -/
noncomputable def orbIFJ {J Y' : Type} [MeasureSpace J] [MeasureSpace Y'] (ψ : AddChar F ℂ) (tr N : J → F)
    (pY : Y' → J → F) (pA : J → F) (φ : F × J → ℂ) (φ' : Y' → ℂ) (a : F) : ℂ :=
  ∫ A : J, ∫ Y : Y', ψ ((tr A - N A - pY Y A) / a - pA A / (2 * a ^ 2)) * φ (a, A) * φ' Y

/-- Models 5-6: the singular orbital integral `I^±(φ, φ')`, the integral over `A` in `J^±` and `Y` in `Y'` of
`φ(0, A) φ'(Y) ψ(2 Y·A)`. The affine space `J^±` is parametrised by its free coordinates `r` through `emb`, and
`dot Y r` is `Y·A`. -/
noncomputable def orbIFJSing {J Y' : Type} [MeasureSpace Y'] (ψ : AddChar F ℂ) (emb : Y' → J)
    (dot : Y' → Y' → F) (φ : F × J → ℂ) (φ' : Y' → ℂ) : ℂ :=
  ∫ r : Y', ∫ Y : Y', φ (0, emb r) * φ' Y * ψ (2 * dot Y r)

/-- The fundamental lemma for a model of type 5-6: `I^+ = J^+`, `I^- = J^-` and `I(a) = |4| |a|^((n+1)/2) J(a)` for
all `a` in `F^x`, for the characteristic functions of `Y(O)`, `Y'(O)` and `SL_2(O)`. The argument `emb s` is the
parametrisation of `J^+` for `s = 1` and of `J^-` for `s = -1`. -/
def FundamentalLemmaFJ {J Y' : Type} [NormedAddCommGroup J] [MeasureSpace J] [NormedAddCommGroup Y'] [MeasureSpace Y']
    (ψ : AddChar F ℂ) (tr N : J → F) (pY : Y' → J → F) (pA : J → F) (emb : F → Y' → J) (dot : Y' → Y' → F)
    (n : ℕ) : Prop :=
  orbIFJSing ψ (emb 1) dot charInt charInt = orbJPlus ψ charSL ∧
  orbIFJSing ψ (emb (-1)) dot charInt charInt = orbJMinus ψ charSL ∧
  ∀ a : Fˣ, orbIFJ ψ tr N pY pA charInt charInt (a : F) =
    (nabs (4 : F) : ℂ) * (nabs (a : F) : ℂ) ^ ((n + 1) / 2) * orbJ ψ charSL a

end Kuznetsov

section Jordan
variable {R : Type} [CommRing R]

/-- Model 1: the Jordan algebra of `3 × 3` matrices (dimension 9). -/
abbrev Mat3 (R : Type) : Type := Fin 3 → Fin 3 → R

/-- The trace of a `3 × 3` matrix. -/
def trMat3 (A : Mat3 R) : R := Matrix.trace (Matrix.of A)

/-- The determinant of a `3 × 3` matrix. -/
def nMat3 (A : Mat3 R) : R := Matrix.det (Matrix.of A)

/-- The identity matrix. -/
def oneMat3 : Mat3 R := fun i j => if i = j then 1 else 0

/-- Alternating `4 × 4` matrices, given by the entries `(a12, a13, a14, a23, a24, a34)`. -/
abbrev Alt4 (R : Type) : Type := R × R × R × R × R × R

/-- The Pfaffian `a12 a34 - a13 a24 + a14 a23` of an alternating `4 × 4` matrix. -/
def pf4 (A : Alt4 R) : R :=
  match A with
  | (a12, a13, a14, a23, a24, a34) => a12 * a34 - a13 * a24 + a14 * a23

/-- Models 2 and 6: the Jordan algebra `Mat_1 ⊕ Alt_4` (dimension 7). -/
abbrev Mix (R : Type) : Type := R × Alt4 R

/-- The trace `x + a14 + a23` on `Mat_1 ⊕ Alt_4`. -/
def trMix (A : Mix R) : R :=
  match A with
  | (x, _, _, a14, a23, _, _) => x + (a14 + a23)

/-- The norm `x Pf(A)` on `Mat_1 ⊕ Alt_4`. -/
def nMix (A : Mix R) : R := A.1 * pf4 A.2

/-- The identity element of `Mat_1 ⊕ Alt_4`. -/
def oneMix : Mix R := (1, 0, 0, 1, 1, 0, 0)

/-- Models 3 and 5: alternating `6 × 6` matrices (dimension 15), given by the entry `a16`, the entries
`(a12, a13, a14, a15)`, the entries `(a26, a36, a46, a56)`, and the inner alternating `4 × 4` matrix
`(a23, a24, a25, a34, a35, a45)`. -/
abbrev Alt6 (R : Type) : Type := R × (Fin 4 → R) × (Fin 4 → R) × Alt4 R

/-- The trace `a16 + a25 + a34` on `Alt_6`. -/
def trAlt6 (A : Alt6 R) : R :=
  match A with
  | (a16, _, _, _, _, a25, a34, _, _) => a16 + (a25 + a34)

/-- The Pfaffian of an alternating `6 × 6` matrix (expansion along the first row). -/
def pf6 (A : Alt6 R) : R :=
  match A with
  | (a16, r, s, a23, a24, a25, a34, a35, a45) =>
    r 0 * pf4 (a34, a35, s 1, a45, s 2, s 3) - r 1 * pf4 (a24, a25, s 0, a45, s 2, s 3)
      + r 2 * pf4 (a23, a25, s 0, a35, s 1, s 3) - r 3 * pf4 (a23, a24, s 0, a34, s 1, s 2)
      + a16 * pf4 (a23, a24, a25, a34, a35, a45)

/-- The identity element of `Alt_6`: `a16 = a25 = a34 = 1`, the other entries are zero. -/
def oneAlt6 : Alt6 R := (1, 0, 0, 0, 0, 1, 1, 0, 0)

/-- The split octonions as Zorn vector matrices `(a, u; v, b)`. -/
abbrev Oct (R : Type) : Type := R × (Fin 3 → R) × (Fin 3 → R) × R

/-- Multiplication of Zorn vector matrices. -/
def octMul (x y : Oct R) : Oct R :=
  match x, y with
  | (a, u, v, b), (a', u', v', b') =>
    (a * a' + dotProduct u v', a • u' + b' • u - crossProduct v v', a' • v + b • v' + crossProduct u u',
      b * b' + dotProduct v u')

/-- The norm `a b - u·v` of a split octonion. -/
def octNorm (x : Oct R) : R :=
  match x with
  | (a, u, v, b) => a * b - dotProduct u v

/-- The trace `a + b` of a split octonion. -/
def octTr (x : Oct R) : R :=
  match x with
  | (a, _, _, b) => a + b

/-- Model 4: `3 × 3` hermitian matrices over the split octonions (dimension 27), given by the diagonal entries
`α, β, γ` and the entries `x` (row 2, column 3), `y` (row 3, column 1), `z` (row 1, column 2). -/
abbrev Herm3 (R : Type) : Type := R × R × R × Oct R × Oct R × Oct R

/-- The trace of a hermitian octonionic matrix. -/
def trHerm3 (A : Herm3 R) : R :=
  match A with
  | (α, β, γ, _, _, _) => α + (β + γ)

/-- The Freudenthal determinant `αβγ - α n(x) - β n(y) - γ n(z) + tr((xy)z)`. -/
def nHerm3 (A : Herm3 R) : R :=
  match A with
  | (α, β, γ, x, y, z) =>
    α * β * γ - α * octNorm x - β * octNorm y - γ * octNorm z + octTr (octMul (octMul x y) z)

/-- The identity matrix. -/
def oneHerm3 : Herm3 R := (1, 1, 1, 0, 0, 0)

/-- Model 5: `⟨Y, A⟩ = Y_2 A_2 + Y_3 A_3 + Y_4 A_4 + Y_5 A_5`, with `A_i = a_{i6}` and `Y = (Y_2, Y_3, Y_4, Y_5)`. -/
def pairY5 (Y : Fin 4 → R) (A : Alt6 R) : R := ∑ i, Y i * A.2.2.1 i

/-- Model 5: `⟨A, A⟩ = A_2 A_5 + A_3 A_4`. -/
def pairA5 (A : Alt6 R) : R := A.2.2.1 0 * A.2.2.1 3 + A.2.2.1 1 * A.2.2.1 2

/-- Model 5: the element of `J^+` (`s = 1`) or `J^-` (`s = -1`) with free coordinates `r = (a12, a13, a14, a15)`. -/
def emb5 (s : R) (r : Fin 4 → R) : Alt6 R := (s, r, 0, 0, 0, s, s, 0, 0)

/-- Model 5: `Y·A = (a12 - Y_5)(a15 - Y_2) + (a13 - Y_4)(a14 - Y_3)`. -/
def dot5 (Y r : Fin 4 → R) : R := (r 0 - Y 3) * (r 3 - Y 0) + (r 1 - Y 2) * (r 2 - Y 1)

/-- Model 6: `⟨Y, A⟩ = Y_2 A_2 + Y_3 A_3`, with `A_i = a_{i4}` and `Y = (Y_2, Y_3)`. -/
def pairY6 (Y : Fin 2 → R) (A : Mix R) : R :=
  match A with
  | (_, _, _, _, _, a24, a34) => Y 0 * a24 + Y 1 * a34

/-- Model 6: `⟨A, A⟩ = A_2 A_3`. -/
def pairA6 (A : Mix R) : R :=
  match A with
  | (_, _, _, _, _, a24, a34) => a24 * a34

/-- Model 6: the element of `J^+` (`s = 1`) or `J^-` (`s = -1`) with free coordinates `r = (a12, a13)`. -/
def emb6 (s : R) (r : Fin 2 → R) : Mix R := (s, r 0, r 1, s, s, 0, 0)

/-- Model 6: `Y·A = (a12 - Y_3)(a13 - Y_2)`. -/
def dot6 (Y r : Fin 2 → R) : R := (r 0 - Y 1) * (r 1 - Y 0)

end Jordan

/-- The fundamental lemma for the six models, over every non-archimedean local field. -/
theorem main : ∀ {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F] [LocallyCompactSpace F]
    [MeasureSpace F] [BorelSpace F] [(volume : Measure F).IsAddHaarMeasure],
    volume {x : F | ‖x‖ ≤ 1} = 1 → ∀ ψ : AddChar F ℂ, IsUnramified ψ →
    (FundamentalLemma ψ trMat3 nMat3 oneMat3 9 ∧
      FundamentalLemma ψ trMix nMix oneMix 7 ∧
      FundamentalLemma ψ trAlt6 pf6 oneAlt6 15 ∧
      FundamentalLemma ψ trHerm3 nHerm3 oneHerm3 27) ∧
    (‖(2 : F)‖ = 1 →
      FundamentalLemmaFJ ψ trAlt6 pf6 pairY5 pairA5 emb5 dot5 15 ∧
      FundamentalLemmaFJ ψ trMix nMix pairY6 pairA6 emb6 dot6 7) := by sorry

end OMA.S_arxiv_2310_17837_c2
