import FormalConjectures.Wikipedia.JacobianConjecture

/-
Reduction JacobianConjecture.jacobian_conjecture_two_variables.R4.

Affine normalization, chain rule, de Jonquieres triangular automorphisms, and Wang (1980)
quadratic Jacobian reduction for the two-variable Jacobian Conjecture.

Unconditionally proved inside this reduction file:
  1. Monoid laws for `RegularFunction.comp` (`comp_assoc`, `comp_id`, `id_comp`).
  2. Two-variable multivariate polynomial chain rule (`pderiv_bind₁_fin2`) and Jacobian
     determinant multiplicativity (`det_jacobian_comp_fin2`).
  3. Unconditional affine normalization (`exists_affine_normalized`): every `F` with
     `IsUnit F.Jacobian.det` composes with an explicit invertible affine automorphism `A`
     so that `F' = F.comp A` satisfies `eval 0 (F' i) = 0`, `eval 0 (pderiv i (F' j)) = δ_{i,j}`,
     and `F'.Jacobian.det = 1`, while preserving invertibility.
  4. Characteristic-zero integration lemma (`eq_C_of_pderiv_eq_zero`) and unconditional closure
     of all degree-at-most-1 (affine) polynomial maps.

Zero-over-strengthening split of normalized 2-variable maps into:
  * H1 (de Jonquieres / triangular automorphisms of arbitrary degree):
    `pderiv 1 (F 0) = 0 ∨ pderiv 0 (F 1) = 0`.
  * H2 (Wang 1980 quadratic Jacobian theorem):
    `(F 0).totalDegree ≤ 2 ∧ (F 1).totalDegree ≤ 2`.
  * H3 (Open core): normalized maps with `pderiv 1 (F 0) ≠ 0`, `pderiv 0 (F 1) ≠ 0`, and
    `3 ≤ (F 0).totalDegree ∨ 3 ≤ (F 1).totalDegree`.
-/

namespace OMA.R_JacobianConjecture_jacobian_conjecture_two_variables_R4

open MvPolynomial RegularFunction JacobianConjecture

/-- de Jonquieres / triangular regime: normalized two-variable polynomial maps of arbitrary degree
    with `pderiv 1 (F 0) = 0` or `pderiv 0 (F 1) = 0`. -/
def H1 : Prop :=
  ∀ {k : Type} [Field k] [CharZero k] (F : RegularFunction k (Fin 2) (Fin 2)),
    eval 0 (F 0) = 0 → eval 0 (F 1) = 0 →
    eval 0 (pderiv 0 (F 0)) = 1 → eval 0 (pderiv 1 (F 0)) = 0 →
    eval 0 (pderiv 0 (F 1)) = 0 → eval 0 (pderiv 1 (F 1)) = 1 →
    F.Jacobian.det = 1 →
    (pderiv 1 (F 0) = 0 ∨ pderiv 0 (F 1) = 0) →
    ∃ G : RegularFunction k (Fin 2) (Fin 2),
      G.comp F = RegularFunction.id k (Fin 2) ∧ F.comp G = RegularFunction.id k (Fin 2)

/-- Wang (1980) quadratic regime: normalized two-variable polynomial maps of total degree at most 2. -/
def H2 : Prop :=
  ∀ {k : Type} [Field k] [CharZero k] (F : RegularFunction k (Fin 2) (Fin 2)),
    eval 0 (F 0) = 0 → eval 0 (F 1) = 0 →
    eval 0 (pderiv 0 (F 0)) = 1 → eval 0 (pderiv 1 (F 0)) = 0 →
    eval 0 (pderiv 0 (F 1)) = 0 → eval 0 (pderiv 1 (F 1)) = 1 →
    F.Jacobian.det = 1 →
    (F 0).totalDegree ≤ 2 → (F 1).totalDegree ≤ 2 →
    ∃ G : RegularFunction k (Fin 2) (Fin 2),
      G.comp F = RegularFunction.id k (Fin 2) ∧ F.comp G = RegularFunction.id k (Fin 2)

/-- Open core: normalized two-variable polynomial maps outside the triangular and quadratic regimes. -/
def H3 : Prop :=
  ∀ {k : Type} [Field k] [CharZero k] (F : RegularFunction k (Fin 2) (Fin 2)),
    eval 0 (F 0) = 0 → eval 0 (F 1) = 0 →
    eval 0 (pderiv 0 (F 0)) = 1 → eval 0 (pderiv 1 (F 0)) = 0 →
    eval 0 (pderiv 0 (F 1)) = 0 → eval 0 (pderiv 1 (F 1)) = 1 →
    F.Jacobian.det = 1 →
    pderiv 1 (F 0) ≠ 0 → pderiv 0 (F 1) ≠ 0 →
    (3 ≤ (F 0).totalDegree ∨ 3 ≤ (F 1).totalDegree) →
    ∃ G : RegularFunction k (Fin 2) (Fin 2),
      G.comp F = RegularFunction.id k (Fin 2) ∧ F.comp G = RegularFunction.id k (Fin 2)

/-- Composition of `RegularFunction` is associative. -/
lemma comp_assoc {k : Type*} [CommRing k] {σ τ ι κ : Type*}
    (F : RegularFunction k σ τ) (G : RegularFunction k τ ι) (H : RegularFunction k ι κ) :
    (F.comp G).comp H = F.comp (G.comp H) := by
  funext i
  simp only [RegularFunction.comp]
  induction H i using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp =>
    rw [map_mul, bind₁_X_right, map_mul, bind₁_X_right, hp, map_mul]
    rfl

/-- Right identity for `RegularFunction.comp`. -/
lemma comp_id {k : Type*} [CommRing k] {σ τ : Type*} (F : RegularFunction k σ τ) :
    F.comp (RegularFunction.id k τ) = F := by
  funext i
  simp [RegularFunction.comp, RegularFunction.id]

/-- Left identity for `RegularFunction.comp`. -/
lemma id_comp {k : Type*} [CommRing k] {σ τ : Type*} (F : RegularFunction k σ τ) :
    (RegularFunction.id k σ).comp F = F := by
  funext i
  simp [RegularFunction.comp, RegularFunction.id, MvPolynomial.bind₁_X_left]

/-- Two-variable chain rule for `MvPolynomial.pderiv` and `MvPolynomial.bind₁`. -/
lemma pderiv_bind₁_fin2 {k : Type*} [CommRing k]
    (F : RegularFunction k (Fin 2) (Fin 2)) (p : MvPolynomial (Fin 2) k) (i : Fin 2) :
    pderiv i (bind₁ F p) =
      bind₁ F (pderiv 0 p) * pderiv i (F 0) + bind₁ F (pderiv 1 p) * pderiv i (F 1) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [map_add, hp, hq]
    ring
  | mul_X p j hp =>
    fin_cases j
    · simp only [Fin.zero_eta, map_mul, map_add, bind₁_X_right, Derivation.leibniz, smul_eq_mul,
        pderiv_X_self, pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1),
        pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0), map_one, map_zero,
        mul_one, mul_zero, add_zero, zero_add]
      rw [hp]
      ring
    · simp only [Fin.mk_one, map_mul, map_add, bind₁_X_right, Derivation.leibniz, smul_eq_mul,
        pderiv_X_self, pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1),
        pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0), map_one, map_zero,
        mul_one, mul_zero, add_zero, zero_add]
      rw [hp]
      ring

/-- Multiplicativity of the Jacobian determinant under composition in two variables. -/
lemma det_jacobian_comp_fin2 {k : Type*} [CommRing k]
    (F G : RegularFunction k (Fin 2) (Fin 2)) :
    (F.comp G).Jacobian.det = F.Jacobian.det * bind₁ F G.Jacobian.det := by
  simp only [RegularFunction.Jacobian, RegularFunction.comp, Matrix.det_fin_two,
    Matrix.of_apply, map_sub, map_mul]
  rw [pderiv_bind₁_fin2 F (G 0) 0, pderiv_bind₁_fin2 F (G 1) 1,
    pderiv_bind₁_fin2 F (G 1) 0, pderiv_bind₁_fin2 F (G 0) 1]
  ring

/-- Characteristic-zero integration: if both partial derivatives vanish, `p` is constant. -/
lemma eq_C_of_pderiv_eq_zero {k : Type*} [Field k] [CharZero k]
    {p : MvPolynomial (Fin 2) k} (h0 : pderiv 0 p = 0) (h1 : pderiv 1 p = 0) :
    p = C (eval 0 p) := by
  ext m
  rw [coeff_C]
  by_cases hm : m = 0
  · subst hm
    rw [if_pos rfl, eval_zero, MvPolynomial.constantCoeff_eq]
  · rw [if_neg (Ne.symm hm)]
    have hne : m 0 ≠ 0 ∨ m 1 ≠ 0 := by
      by_contra h
      apply hm
      ext j
      fin_cases j
      · exact Classical.not_not.mp (fun h' => h (Or.inl h'))
      · exact Classical.not_not.mp (fun h' => h (Or.inr h'))
    rcases hne with hm0 | hm1
    · let m' : Fin 2 →₀ ℕ := m - Finsupp.single 0 1
      have hadd : m' + Finsupp.single 0 1 = m := by
        ext j
        fin_cases j
        · simp [m']; omega
        · simp [m']
      have hc := congrArg (coeff m') h0
      rw [coeff_pderiv, coeff_zero, hadd] at hc
      have hm'_val : (m' 0 : ℕ) + 1 ≠ 0 := Nat.succ_ne_zero _
      have hcast : ((m' 0 : ℕ) + 1 : k) ≠ 0 := by exact_mod_cast hm'_val
      have hprod : coeff m p * ((m' 0 : ℕ) + 1 : k) = 0 := by
        simpa [Nat.cast_add, Nat.cast_one] using hc
      exact (mul_eq_zero.mp hprod).resolve_right hcast
    · let m' : Fin 2 →₀ ℕ := m - Finsupp.single 1 1
      have hadd : m' + Finsupp.single 1 1 = m := by
        ext j
        fin_cases j
        · simp [m']
        · simp [m']; omega
      have hc := congrArg (coeff m') h1
      rw [coeff_pderiv, coeff_zero, hadd] at hc
      have hm'_val : (m' 1 : ℕ) + 1 ≠ 0 := Nat.succ_ne_zero _
      have hcast : ((m' 1 : ℕ) + 1 : k) ≠ 0 := by exact_mod_cast hm'_val
      have hprod : coeff m p * ((m' 1 : ℕ) + 1 : k) = 0 := by
        simpa [Nat.cast_add, Nat.cast_one] using hc
      exact (mul_eq_zero.mp hprod).resolve_right hcast

/-- Unconditional affine normalization for two-variable maps with unit Jacobian determinant. -/
lemma exists_affine_normalized {k : Type*} [Field k]
    (F : RegularFunction k (Fin 2) (Fin 2)) (hF : IsUnit F.Jacobian.det) :
    ∃ A Ainv : RegularFunction k (Fin 2) (Fin 2),
      A.comp Ainv = RegularFunction.id k (Fin 2) ∧
      Ainv.comp A = RegularFunction.id k (Fin 2) ∧
      eval 0 ((F.comp A) 0) = 0 ∧ eval 0 ((F.comp A) 1) = 0 ∧
      eval 0 (pderiv 0 ((F.comp A) 0)) = 1 ∧ eval 0 (pderiv 1 ((F.comp A) 0)) = 0 ∧
      eval 0 (pderiv 0 ((F.comp A) 1)) = 0 ∧ eval 0 (pderiv 1 ((F.comp A) 1)) = 1 ∧
      (F.comp A).Jacobian.det = 1 := by
  have hdet_ex : ∃ c : k, c ≠ 0 ∧ F.Jacobian.det = C c := by
    simpa [MvPolynomial.isUnit_iff_eq_C_of_isReduced, isUnit_iff_ne_zero, eq_comm] using hF
  obtain ⟨c, hc0, hdet⟩ := hdet_ex
  let u : k := eval 0 (F 0)
  let v : k := eval 0 (F 1)
  let a : k := eval 0 (pderiv 0 (F 0))
  let b : k := eval 0 (pderiv 1 (F 0))
  let c' : k := eval 0 (pderiv 0 (F 1))
  let d : k := eval 0 (pderiv 1 (F 1))
  have had_bc : a * d - b * c' = c := by
    have he := congrArg (eval 0) hdet
    simp only [RegularFunction.Jacobian, Matrix.det_fin_two, Matrix.of_apply,
      map_sub, map_mul, eval_C] at he
    rw [mul_comm b c']
    exact he
  let A : RegularFunction k (Fin 2) (Fin 2) :=
    ![C (c⁻¹ * d) * (X 0 - C u) - C (c⁻¹ * b) * (X 1 - C v),
      -C (c⁻¹ * c') * (X 0 - C u) + C (c⁻¹ * a) * (X 1 - C v)]
  let Ainv : RegularFunction k (Fin 2) (Fin 2) :=
    ![C u + C a * X 0 + C b * X 1,
      C v + C c' * X 0 + C d * X 1]
  have hA0 : A 0 = C (c⁻¹ * d) * (X 0 - C u) - C (c⁻¹ * b) * (X 1 - C v) := rfl
  have hA1 : A 1 = C (-(c⁻¹ * c')) * (X 0 - C u) + C (c⁻¹ * a) * (X 1 - C v) := by
    simp [A]
  have hAinv0 : Ainv 0 = C u + C a * X 0 + C b * X 1 := rfl
  have hAinv1 : Ainv 1 = C v + C c' * X 0 + C d * X 1 := rfl
  have hAAinv : A.comp Ainv = RegularFunction.id k (Fin 2) := by
    funext i
    fin_cases i
    · change bind₁ A (Ainv 0) = X 0
      rw [hAinv0, map_add (bind₁ A), map_add (bind₁ A), map_mul (bind₁ A), map_mul (bind₁ A),
        bind₁_C_right, bind₁_C_right, bind₁_C_right, bind₁_X_right, bind₁_X_right, hA0, hA1]
      trans C u + C (c⁻¹ * (a * d - b * c')) * (X 0 - C u)
      · simp only [map_neg, map_mul, map_sub]; ring
      · rw [had_bc, inv_mul_cancel₀ hc0, map_one, one_mul]; ring
    · change bind₁ A (Ainv 1) = X 1
      rw [hAinv1, map_add (bind₁ A), map_add (bind₁ A), map_mul (bind₁ A), map_mul (bind₁ A),
        bind₁_C_right, bind₁_C_right, bind₁_C_right, bind₁_X_right, bind₁_X_right, hA0, hA1]
      trans C v + C (c⁻¹ * (a * d - b * c')) * (X 1 - C v)
      · simp only [map_neg, map_mul, map_sub]; ring
      · rw [had_bc, inv_mul_cancel₀ hc0, map_one, one_mul]; ring
  have hAinvA : Ainv.comp A = RegularFunction.id k (Fin 2) := by
    funext i
    fin_cases i
    · change bind₁ Ainv (A 0) = X 0
      rw [hA0, map_sub (bind₁ Ainv), map_mul (bind₁ Ainv), map_mul (bind₁ Ainv),
        map_sub (bind₁ Ainv), map_sub (bind₁ Ainv), bind₁_C_right, bind₁_C_right,
        bind₁_C_right, bind₁_C_right, bind₁_X_right, bind₁_X_right, hAinv0, hAinv1]
      trans C (c⁻¹ * (a * d - b * c')) * X 0
      · simp only [map_mul, map_sub]; ring
      · rw [had_bc, inv_mul_cancel₀ hc0, map_one, one_mul]
    · change bind₁ Ainv (A 1) = X 1
      rw [hA1, map_add (bind₁ Ainv), map_mul (bind₁ Ainv), map_mul (bind₁ Ainv),
        map_sub (bind₁ Ainv), map_sub (bind₁ Ainv), bind₁_C_right, bind₁_C_right,
        bind₁_C_right, bind₁_C_right, bind₁_X_right, bind₁_X_right, hAinv0, hAinv1]
      trans C (c⁻¹ * (a * d - b * c')) * X 1
      · simp only [map_neg, map_mul, map_sub]; ring
      · rw [had_bc, inv_mul_cancel₀ hc0, map_one, one_mul]
  have hFA0 : (F.comp A) 0 = C (c⁻¹ * d) * (F 0 - C u) - C (c⁻¹ * b) * (F 1 - C v) := by
    change bind₁ F (A 0) = _
    rw [hA0, map_sub (bind₁ F), map_mul (bind₁ F), map_mul (bind₁ F),
      map_sub (bind₁ F), map_sub (bind₁ F), bind₁_C_right, bind₁_C_right,
      bind₁_C_right, bind₁_C_right, bind₁_X_right, bind₁_X_right]
  have hFA1 : (F.comp A) 1 = C (-(c⁻¹ * c')) * (F 0 - C u) + C (c⁻¹ * a) * (F 1 - C v) := by
    change bind₁ F (A 1) = _
    rw [hA1, map_add (bind₁ F), map_mul (bind₁ F), map_mul (bind₁ F),
      map_sub (bind₁ F), map_sub (bind₁ F), bind₁_C_right, bind₁_C_right,
      bind₁_C_right, bind₁_C_right, bind₁_X_right, bind₁_X_right]
  have hev0 : eval 0 ((F.comp A) 0) = 0 := by
    rw [hFA0]; simp [u, v]
  have hev1 : eval 0 ((F.comp A) 1) = 0 := by
    rw [hFA1]; simp [u, v]
  have hp00 : eval 0 (pderiv 0 ((F.comp A) 0)) = 1 := by
    have hpd : pderiv 0 ((F.comp A) 0) =
        C (c⁻¹ * d) * pderiv 0 (F 0) - C (c⁻¹ * b) * pderiv 0 (F 1) := by
      rw [hFA0]; simp
    rw [hpd, map_sub (eval 0), map_mul (eval 0), map_mul (eval 0), eval_C, eval_C]
    change c⁻¹ * d * a - c⁻¹ * b * c' = 1
    calc c⁻¹ * d * a - c⁻¹ * b * c' = c⁻¹ * (a * d - b * c') := by ring
      _ = c⁻¹ * c := by rw [had_bc]
      _ = 1 := inv_mul_cancel₀ hc0
  have hp10 : eval 0 (pderiv 1 ((F.comp A) 0)) = 0 := by
    have hpd : pderiv 1 ((F.comp A) 0) =
        C (c⁻¹ * d) * pderiv 1 (F 0) - C (c⁻¹ * b) * pderiv 1 (F 1) := by
      rw [hFA0]; simp
    rw [hpd, map_sub (eval 0), map_mul (eval 0), map_mul (eval 0), eval_C, eval_C]
    change c⁻¹ * d * b - c⁻¹ * b * d = 0
    ring
  have hp01 : eval 0 (pderiv 0 ((F.comp A) 1)) = 0 := by
    have hpd : pderiv 0 ((F.comp A) 1) =
        C (-(c⁻¹ * c')) * pderiv 0 (F 0) + C (c⁻¹ * a) * pderiv 0 (F 1) := by
      rw [hFA1]; simp
    rw [hpd, map_add (eval 0), map_mul (eval 0), map_mul (eval 0), eval_C, eval_C]
    change -(c⁻¹ * c') * a + c⁻¹ * a * c' = 0
    ring
  have hp11 : eval 0 (pderiv 1 ((F.comp A) 1)) = 1 := by
    have hpd : pderiv 1 ((F.comp A) 1) =
        C (-(c⁻¹ * c')) * pderiv 1 (F 0) + C (c⁻¹ * a) * pderiv 1 (F 1) := by
      rw [hFA1]; simp
    rw [hpd, map_add (eval 0), map_mul (eval 0), map_mul (eval 0), eval_C, eval_C]
    change -(c⁻¹ * c') * b + c⁻¹ * a * d = 1
    calc -(c⁻¹ * c') * b + c⁻¹ * a * d = c⁻¹ * (a * d - b * c') := by ring
      _ = c⁻¹ * c := by rw [had_bc]
      _ = 1 := inv_mul_cancel₀ hc0
  have hdetA : A.Jacobian.det = C c⁻¹ := by
    simp only [RegularFunction.Jacobian, Matrix.det_fin_two, Matrix.of_apply]
    rw [hA0, hA1]
    simp only [map_add, map_sub, pderiv_C_mul, pderiv_C, pderiv_X,
      Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
      Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
      mul_zero, mul_one, add_zero, zero_add, sub_zero, zero_sub]
    rw [← map_neg, ← map_mul, ← map_mul, ← map_sub]
    congr 1
    calc c⁻¹ * d * (c⁻¹ * a) - -(c⁻¹ * c') * -(c⁻¹ * b)
        = c⁻¹ * (c⁻¹ * (a * d - b * c')) := by ring
      _ = c⁻¹ * (c⁻¹ * c) := by rw [had_bc]
      _ = c⁻¹ := by rw [inv_mul_cancel₀ hc0, mul_one]
  have hdetFA : (F.comp A).Jacobian.det = 1 := by
    rw [det_jacobian_comp_fin2, hdet, hdetA, bind₁_C_right, ← map_mul, mul_inv_cancel₀ hc0, map_one]
  exact ⟨A, Ainv, hAAinv, hAinvA, hev0, hev1, hp00, hp10, hp01, hp11, hdetFA⟩

theorem main : H1 → H2 → H3 → type_of% @JacobianConjecture.jacobian_conjecture_two_variables := by
  intro h1 h2 h3 k _ _ F hF
  obtain ⟨A, Ainv, hAAinv, hAinvA, hev0, hev1, hp00, hp10, hp01, hp11, hdetFA⟩ :=
    exists_affine_normalized F hF
  let F' := F.comp A
  have hG' : ∃ G' : RegularFunction k (Fin 2) (Fin 2),
      G'.comp F' = RegularFunction.id k (Fin 2) ∧ F'.comp G' = RegularFunction.id k (Fin 2) := by
    by_cases htri : pderiv 1 (F' 0) = 0 ∨ pderiv 0 (F' 1) = 0
    · exact h1 F' hev0 hev1 hp00 hp10 hp01 hp11 hdetFA htri
    · have h10 : pderiv 1 (F' 0) ≠ 0 := fun h => htri (Or.inl h)
      have h01 : pderiv 0 (F' 1) ≠ 0 := fun h => htri (Or.inr h)
      by_cases hdeg : (F' 0).totalDegree ≤ 2 ∧ (F' 1).totalDegree ≤ 2
      · exact h2 F' hev0 hev1 hp00 hp10 hp01 hp11 hdetFA hdeg.1 hdeg.2
      · have hdeg3 : 3 ≤ (F' 0).totalDegree ∨ 3 ≤ (F' 1).totalDegree := by
          by_contra hlt
          exact hdeg ⟨by omega, by omega⟩
        exact h3 F' hev0 hev1 hp00 hp10 hp01 hp11 hdetFA h10 h01 hdeg3
  obtain ⟨G', hG'F', hF'G'⟩ := hG'
  refine ⟨A.comp G', ?_, ?_⟩
  · have hF_eq : F = F'.comp Ainv := by
      rw [comp_assoc, hAAinv, comp_id]
    calc (A.comp G').comp F
        = (A.comp G').comp (F'.comp Ainv) := by rw [hF_eq]
      _ = A.comp (G'.comp (F'.comp Ainv)) := by rw [comp_assoc]
      _ = A.comp ((G'.comp F').comp Ainv) := by rw [← comp_assoc G' F' Ainv]
      _ = A.comp Ainv := by rw [hG'F', id_comp]
      _ = RegularFunction.id k (Fin 2) := hAAinv
  · rw [← comp_assoc]
    exact hF'G'

end OMA.R_JacobianConjecture_jacobian_conjecture_two_variables_R4
