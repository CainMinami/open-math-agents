import OMAStatements.S_mo_145657_c2

/-!
# mo-145657-c2: a Borel map with the Weak property, built without choice

The answer to the question is **no**: neither the Axiom of Choice nor any form of CH is needed.
We give an explicit map, defined by finitely many polynomial formulas on finitely many Borel pieces,
so it is Borel measurable (and its existence is a theorem of ZF, see the statement's docstring).

Notation: `X = (x₀, x₁, x₂)` on the unit sphere (Lean indices 0, 1, 2), `e₃ = (0, 0, 1)`.
* `ε(X) = 1` if `x₂ > 0`, or `x₂ = 0` and `x₁ ≥ 0`; otherwise `ε(X) = -1`. So `ε(X) x₂ = |x₂|`.
* `w(X) = e₃ × X + ε(X) (e₃ - x₂ X) = (-x₁ - ε x₀ x₂, x₀ - ε x₁ x₂, ε (1 - x₂²))`.
  The two summands are orthogonal to each other and to `X`, each of length `√(1 - x₂²)`,
  so `w(X) ⊥ X` and `|w(X)|² = 2 (1 - x₂²)`.
* `F(X) = w(X) / |w(X)|` when `X ≠ ±e₃`, and `F(±e₃) = (1, 0, 0)`.

Why the Weak property holds. Let `X₁, X₂, X₃` be orthonormal, `Q` the matrix with these rows,
`d = det Q = ±1`, `cₖ` the third coordinate of `Xₖ`, `εₖ = ε(Xₖ)`. Since `F(Xₖ)` is a positive
multiple of `G(Xₖ)` (`G = w` off the poles, `G(±e₃) = (1,0,0)`), it suffices that
`det[G(X₁); G(X₂); G(X₃)] ≠ 0`.
* No `Xₖ` is a pole (`caseA`). Let `W` have rows `w(Xₖ)` and `M = W Qᵀ`, so
  `M_{kj} = ⟨w(Xₖ), Xⱼ⟩` and `det M = d · det W`. Orthonormality gives `M_{kk} = 0` and
  `M_{kj} = (Xₖ × Xⱼ)₃ + εₖ cⱼ` (`G_dot`), and `adjugate Q = d Qᵀ` gives the cofactor identities
  `(X₁ × X₂)₃ = d c₃`, `(X₂ × X₃)₃ = d c₁`, `(X₃ × X₁)₃ = d c₂`. With
  `xₖ = εₖ cₖ = |cₖ| ≥ 0` (and `x₁² + x₂² + x₃² = 1`, the third column of `Q` being a unit vector),
  in each of the 16 sign cases `det M = 2 (g + x₁x₂x₃)` where `g` is
  `x₁²x₂ + x₁x₃² + x₂²x₃` or `x₁²x₃ + x₁x₂² + x₂x₃²`. As no `xₖ` equals `1`, at least two
  of the `xₖ` are positive, so `g > 0` (`pos`, used a second time with `x₂, x₃` swapped).
  Hence `det W ≠ 0`.
* Some `Xₖ = ±e₃` (`caseB`). The other two vectors `Y, Z` lie in the plane `x₂ = 0`, and the
  determinant reduces to `y₀ ε(Z) - ε(Y) z₀`, where `ε` is now the sign of the second coordinate.
  If it vanished, then `y₀² + z₀² + 2 |y₁| |z₁| = 0`, which is impossible for unit vectors
  `Y, Z` of that plane (end of `caseB`). A cyclic relabelling puts the pole first (`det_G_ne`).
The case split, the sign bookkeeping and the normalisation are all explicit. The axiom
`Classical.choice` that the checker lists is present in essentially every Mathlib proof about real
numbers (for example through the decidability of the case distinctions); the map itself is given
by formulas, and the statement's docstring explains why the existence of a Borel witness does not
depend on choice.

Prior work: L. Gurvits, arXiv quant-ph/0201022, Proposition 2.7 (existence of a Weak map under AC
and CH, by transfinite induction). The explicit map and this proof are new as far as we found.
The map was proposed by another agent of this project; the proof was checked and formalised here.
@mjkang-estrella with Claude Opus 5.5.
-/

namespace OMA_mo_145657_c2_aux

open Matrix

noncomputable def eps (X : Fin 3 → ℝ) : ℝ := if 0 < X 2 ∨ (X 2 = 0 ∧ 0 ≤ X 1) then 1 else -1

noncomputable def G (X : Fin 3 → ℝ) : Fin 3 → ℝ :=
  if X 2 ^ 2 < 1 then ![-X 1 - eps X * X 0 * X 2, X 0 - eps X * X 1 * X 2, eps X * (1 - X 2 ^ 2)]
  else ![1, 0, 0]

lemma G_dot (X Y : Fin 3 → ℝ) (h : X 2 ^ 2 < 1) :
    G X ⬝ᵥ Y = X 0 * Y 1 - X 1 * Y 0 + eps X * (Y 2 - X 2 * (X ⬝ᵥ Y)) := by
  simp [G, h, dotProduct, Fin.sum_univ_three]; ring

lemma eps_spec (X : Fin 3 → ℝ) :
    eps X * eps X = 1 ∧ 0 ≤ eps X * X 2 ∧ (X 2 = 0 → 0 ≤ eps X * X 1) := by
  unfold eps
  split_ifs with h
  · rcases h with h | h
    · simp [h.le, h.ne']
    · simp [h]
  · push Not at h
    exact ⟨by norm_num, by linarith [h.1], fun h0 => by linarith [h.2 h0]⟩

lemma pos (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hs : x ^ 2 + y ^ 2 + z ^ 2 = 1)
    (hx1 : x ^ 2 < 1) (hy1 : y ^ 2 < 1) (hz1 : z ^ 2 < 1) :
    0 < x ^ 2 * y + x * z ^ 2 + y ^ 2 * z + x * y * z := by
  rcases hx.lt_or_eq with hx | rfl <;> rcases hy.lt_or_eq with hy | rfl <;>
    rcases hz.lt_or_eq with hz | rfl
  all_goals first | positivity | linarith

lemma caseA (Q : Matrix (Fin 3) (Fin 3) ℝ) (hQ : Q * Qᵀ = 1) (h : ∀ i, Q i 2 ^ 2 < 1) :
    (of fun i => G (Q i)).det ≠ 0 := by
  intro h0
  have hQ' : Qᵀ * Q = 1 := mul_eq_one_comm.mp hQ
  have hd : Q.det * Q.det = 1 := by simpa using congrArg det hQ
  have hadj : Q.adjugate = Q.det • Qᵀ := by
    simpa [← mul_assoc, hQ'] using congrArg (Qᵀ * ·) Q.mul_adjugate
  have c0 := congrFun₂ hadj 2 0
  have c1 := congrFun₂ hadj 2 1
  have c2 := congrFun₂ hadj 2 2
  simp [adjugate_fin_three] at c0 c1 c2
  have hM : (of fun i => G (Q i)) * Qᵀ =
      !![0, Q.det * Q 2 2 + eps (Q 0) * Q 1 2, -Q.det * Q 1 2 + eps (Q 0) * Q 2 2;
        -Q.det * Q 2 2 + eps (Q 1) * Q 0 2, 0, Q.det * Q 0 2 + eps (Q 1) * Q 2 2;
        Q.det * Q 1 2 + eps (Q 2) * Q 0 2, -Q.det * Q 0 2 + eps (Q 2) * Q 1 2, 0] := by
    ext i j
    change G (Q i) ⬝ᵥ Q j = _
    rw [G_dot _ _ (h i), show Q i ⬝ᵥ Q j = _ from congrFun₂ hQ i j]
    fin_cases i <;> fin_cases j <;> simp <;> linarith
  replace hM := congrArg det hM
  rw [det_mul, h0, zero_mul, det_fin_three] at hM
  simp at hM
  have hS : Q 0 2 ^ 2 + Q 1 2 ^ 2 + Q 2 2 ^ 2 = 1 := by
    simpa [mul_apply, Fin.sum_univ_three, sq] using congrFun₂ hQ' 2 2
  have E i := eps_spec (Q i)
  have hx i : (eps (Q i) * Q i 2) ^ 2 = Q i 2 ^ 2 := by rw [mul_pow, sq (eps _), (E i).1, one_mul]
  have A := pos _ _ _ (E 0).2.1 (E 1).2.1 (E 2).2.1 (by simpa only [hx])
    (by simpa only [hx] using h 0) (by simpa only [hx] using h 1) (by simpa only [hx] using h 2)
  have B := pos _ _ _ (E 0).2.1 (E 2).2.1 (E 1).2.1 (by rw [hx, hx, hx]; linarith)
    (by simpa only [hx] using h 0) (by simpa only [hx] using h 2) (by simpa only [hx] using h 1)
  rcases mul_self_eq_one_iff.mp (E 0).1 with h1 | h1 <;>
    rcases mul_self_eq_one_iff.mp (E 1).1 with h2 | h2 <;>
    rcases mul_self_eq_one_iff.mp (E 2).1 with h3 | h3 <;>
    rcases mul_self_eq_one_iff.mp hd with h4 | h4 <;>
    simp only [h1, h2, h3, h4] at A B hM <;> linarith

lemma caseB (Q : Matrix (Fin 3) (Fin 3) ℝ) (hQ : Q * Qᵀ = 1) (h : ¬ Q 0 2 ^ 2 < 1) :
    (of fun i => G (Q i)).det ≠ 0 := by
  have hS : Q 0 2 ^ 2 + Q 1 2 ^ 2 + Q 2 2 ^ 2 = 1 := by
    simpa [mul_apply, Fin.sum_univ_three, sq] using congrFun₂ (show Qᵀ * Q = 1 from mul_eq_one_comm.mp hQ) 2 2
  have h1 : Q 1 2 = 0 := sq_eq_zero_iff.mp (by nlinarith)
  have h2 : Q 2 2 = 0 := sq_eq_zero_iff.mp (by nlinarith)
  have R i j : Q i ⬝ᵥ Q j = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := congrFun₂ hQ i j
  have A := R 1 1
  have B := R 2 2
  have C := R 1 2
  simp [dotProduct, Fin.sum_univ_three, h1, h2] at A B C
  intro h0
  simp only [det_fin_three, of_apply, show G (Q 0) = ![1, 0, 0] from if_neg h] at h0
  simp [G, h1, h2] at h0
  have E := eps_spec (Q 1)
  have F := eps_spec (Q 2)
  have x := E.2.2 h1
  have y := F.2.2 h2
  have h3 : Q 1 0 * Q 1 0 + Q 2 0 * Q 2 0 + 2 * (eps (Q 1) * Q 1 1 * (eps (Q 2) * Q 2 1)) = 0 := by
    linear_combination (Q 1 0 * eps (Q 2) - eps (Q 1) * Q 2 0) * h0 + 2 * eps (Q 1) * eps (Q 2) * C
      - Q 1 0 ^ 2 * F.1 - Q 2 0 ^ 2 * E.1
  have h4 : eps (Q 1) * Q 1 1 * (eps (Q 2) * Q 2 1) = 0 := by
    nlinarith [mul_nonneg x y, mul_self_nonneg (Q 1 0), mul_self_nonneg (Q 2 0)]
  have p : Q 1 0 = 0 := mul_self_eq_zero.mp (by nlinarith [mul_self_nonneg (Q 2 0)])
  have q : Q 2 0 = 0 := mul_self_eq_zero.mp (by nlinarith)
  rcases mul_eq_zero.mp h4 with z | z <;> rcases mul_eq_zero.mp z with z | z <;>
    simp [z, p, q] at E F A B

lemma det_G_ne (Q : Matrix (Fin 3) (Fin 3) ℝ) (hQ : Q * Qᵀ = 1) : (of fun i => G (Q i)).det ≠ 0 := by
  by_cases h : ∀ i, Q i 2 ^ 2 < 1
  · exact caseA Q hQ h
  push Not at h
  obtain ⟨i, hi⟩ := h
  intro h0
  refine caseB (Q.submatrix (Equiv.addLeft i) id)
    ((submatrix_mul_equiv Q Qᵀ _ (Equiv.refl _) _).trans (by rw [hQ, submatrix_one_equiv]))
    (by simpa using hi) ?_
  exact (det_permute (Equiv.addLeft i) (of fun k => G (Q k))).trans (by rw [h0, mul_zero])

noncomputable def Fv (X : Fin 3 → ℝ) : Fin 3 → ℝ := (√(G X ⬝ᵥ G X))⁻¹ • G X

lemma G_props (X : Fin 3 → ℝ) (hX : X ⬝ᵥ X = 1) : 0 < G X ⬝ᵥ G X ∧ G X ⬝ᵥ X = 0 := by
  by_cases h : X 2 ^ 2 < 1
  · have h1 : G X ⬝ᵥ X = 0 := by rw [G_dot _ _ h, hX]; ring
    refine ⟨?_, h1⟩
    rw [G_dot _ _ h, dotProduct_comm X, h1]
    simp [G, h]
    simp [dotProduct, Fin.sum_univ_three] at hX
    nlinarith [(eps_spec X).1, mul_self_nonneg (X 0), mul_self_nonneg (X 1)]
  · simp [dotProduct, Fin.sum_univ_three] at hX
    have h0 : X 0 = 0 := mul_self_eq_zero.mp (by nlinarith [mul_self_nonneg (X 1)])
    simp [G, h, h0, dotProduct, Fin.sum_univ_three]

lemma li (Q : Matrix (Fin 3) (Fin 3) ℝ) (hQ : Q * Qᵀ = 1) : LinearIndependent ℝ fun i => Fv (Q i) :=
  (linearIndependent_rows_of_det_ne_zero (det_G_ne Q hQ)).units_smul fun i => Units.mk0 _
    (inv_ne_zero (Real.sqrt_pos.2 (G_props (Q i) ((congrFun₂ hQ i i).trans (one_apply_eq i))).1).ne')

lemma measurable_Fv : Measurable Fv := by
  have he : Measurable eps := Measurable.ite (by measurability) measurable_const measurable_const
  have hG : Measurable G := by
    refine Measurable.ite (by measurability) (measurable_pi_lambda _ fun i => ?_) measurable_const
    fin_cases i <;> simp <;> fun_prop
  exact ((continuous_id.dotProduct continuous_id).measurable.comp hG).sqrt.inv.smul hG

end OMA_mo_145657_c2_aux

open OMA_mo_145657_c2_aux Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_145657_c2.main := by
  have P (X : OMA.S_mo_145657_c2.S2) := G_props X.1 X.2
  refine ⟨fun X => ⟨Fv X.1, ?_⟩, ?_, fun X => by simp [Fv, (P X).2], fun X₁ X₂ X₃ h12 h13 h23 => ?_⟩
  · simp [Fv, ← mul_assoc, ← mul_inv, Real.mul_self_sqrt (P X).1.le, (P X).1.ne']
  · exact (measurable_Fv.comp measurable_subtype_coe).subtype_mk
  have h : of ![X₁.1, X₂.1, X₃.1] * (of ![X₁.1, X₂.1, X₃.1])ᵀ = 1 := by
    ext i j
    change ![X₁.1, X₂.1, X₃.1] i ⬝ᵥ ![X₁.1, X₂.1, X₃.1] j = _
    fin_cases i <;> fin_cases j <;> simp [dotProduct_comm, *, X₁.2, X₂.2, X₃.2]
  convert li (of ![X₁.1, X₂.1, X₃.1]) h with i
  fin_cases i <;> rfl
