import OMAStatements.S_mo_376703_c2

open OMA.S_mo_376703_c2 IntermediateField Polynomial
open scoped ComplexConjugate

private theorem lower {K : Type} [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K]
    (ι : K →ₐ[ℚ] ℂ) {x : K} (hi : IsIntegral ℤ x) (hx : x ≠ 0)
    {B : ℝ} (hb : 1 ≤ B) (hu : ∀ σ : K →ₐ[ℚ] ℂ, ‖σ x‖ ≤ B)
    {p : ℕ} (hd : Module.finrank ℚ K ≤ p) :
    1 ≤ ‖ι x‖ * B ^ (p - 1) := by
  classical
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_norm ℚ hi)
  have hm0 : m ≠ 0 := by
    intro e
    apply (Algebra.norm_ne_zero_iff (R := ℚ)).mpr hx
    rw [← hm, e, map_zero]
  have he := Algebra.norm_eq_prod_embeddings ℚ ℂ x
  rw [← hm] at he
  let s := (Finset.univ : Finset (K →ₐ[ℚ] ℂ)).erase ι
  calc
    (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm0
    _ = ‖∏ σ : K →ₐ[ℚ] ℂ, σ x‖ := by rw [← he]; simp
    _ = ‖ι x‖ * ∏ σ ∈ s, ‖σ x‖ := by
      rw [norm_prod]
      exact (Finset.mul_prod_erase _ (fun σ : K →ₐ[ℚ] ℂ => ‖σ x‖) (Finset.mem_univ ι)).symm
    _ ≤ ‖ι x‖ * ∏ _σ ∈ s, B := by
      exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod
        (fun _ _ => norm_nonneg _) (fun σ _ => hu σ)) (norm_nonneg _)
    _ ≤ _ := by
      rw [Finset.prod_const]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      apply pow_le_pow_right₀ hb
      simp only [s, Finset.card_erase_of_mem (Finset.mem_univ ι), Finset.card_univ, AlgHom.card]
      omega

private theorem sep {K : Type} [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K]
    {p n : ℕ} [Fact p.Prime] (ι : K →ₐ[ℚ] ℂ) (z : K)
    (hz : z ^ p = 1) (he : ι z = root p) (hd : Module.finrank ℚ K ≤ p)
    (g h : MvPolynomial (Fin n) (ZMod p)) (hne : bias g ≠ bias h) :
    1 / ((2 * (p : ℝ) ^ n) * (2 * ((p : ℝ) ^ n) ^ 2) ^ (p - 1)) ≤
        |bias g - bias h| := by
  have hp := (Fact.out : p.Prime).pos
  have zi : IsIntegral ℤ z :=
    ⟨X ^ p - C 1, monic_X_pow_sub_C _ hp.ne', by simp [hz]⟩
  let S := fun (f : MvPolynomial (Fin n) (ZMod p)) (w : K) =>
    ∑ x : Fin n → ZMod p, w ^ (MvPolynomial.eval x f).val
  let D := fun f => S f z * S f (z ^ (p - 1))
  have si (f) (w : K) (hw : IsIntegral ℤ w) : IsIntegral ℤ (S f w) :=
    IsIntegral.sum _ fun _ _ => hw.pow _
  have di (f) : IsIntegral ℤ (D f) := (si f z zi).mul (si f _ (zi.pow _))
  have unit (σ : K →ₐ[ℚ] ℂ) : ‖σ z‖ = 1 :=
    Complex.norm_eq_one_of_pow_eq_one (by rw [← map_pow, hz, map_one]) hp.ne'
  let N := (p : ℝ) ^ n
  have sb (σ : K →ₐ[ℚ] ℂ) (f) : ‖σ (S f z)‖ ≤ N := by
    unfold S
    rw [map_sum]
    refine (norm_sum_le _ _).trans ?_
    simp [norm_pow, unit, ZMod.card, N]
  have de (σ : K →ₐ[ℚ] ℂ) (f) : σ (D f) = (↑(‖σ (S f z)‖ ^ 2) : ℂ) := by
    have e : σ z * σ (z ^ (p - 1)) = 1 := by
      rw [← map_mul, ← pow_succ', Nat.sub_add_cancel hp, hz, map_one]
    have c : σ (z ^ (p - 1)) = conj (σ z) := by
      apply mul_left_cancel₀ (show σ z ≠ 0 from by
        intro a
        simp [a] at e)
      rw [e, Complex.mul_conj, Complex.normSq_eq_norm_sq, unit]
      simp
    unfold D
    rw [map_mul, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    congr 1
    simp only [S, map_sum, map_pow, map_pow σ z, ← c]
  have be (f) : ‖ι (S f z)‖ = bias f := by simp [S, bias, he]
  have eq : ι (D g - D h) = (↑(bias g ^ 2 - bias h ^ 2) : ℂ) := by
    rw [map_sub, de, de, be, be, Complex.ofReal_sub]
  have bg : 0 ≤ bias g := norm_nonneg _
  have bh : 0 ≤ bias h := norm_nonneg _
  have nz : D g - D h ≠ 0 := by
    intro a
    rw [a, map_zero, eq_comm, Complex.ofReal_eq_zero] at eq
    exact hne (by nlinarith)
  have hn : 1 ≤ N := one_le_pow₀ (by exact_mod_cast hp)
  have u (σ : K →ₐ[ℚ] ℂ) (f) : ‖σ (D f)‖ ≤ N ^ 2 := by
    rw [de, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (sb σ f) _
  have l := lower ι ((di g).sub (di h)) nz (B := 2 * N ^ 2) (by nlinarith)
    (fun σ => by
      rw [map_sub, two_mul]
      exact (norm_sub_le _ _).trans (add_le_add (u σ g) (u σ h))) hd
  rw [eq, Complex.norm_real, Real.norm_eq_abs, sq_sub_sq, abs_mul,
    abs_of_nonneg (add_nonneg bg bh)] at l
  apply (div_le_iff₀ (by positivity)).mpr
  have sum : bias g + bias h ≤ 2 * N := by
    rw [two_mul, ← be, ← be]
    exact add_le_add (sb ι g) (sb ι h)
  refine l.trans ?_
  change _ ≤ _ * (2 * N * (2 * N ^ 2) ^ (p - 1))
  rw [← mul_assoc, mul_comm (bias g + bias h)]
  gcongr

theorem OMA.solution : type_of% @OMA.S_mo_376703_c2.main := by
  intro p n inst _ g h hne
  have hp := (Fact.out : p.Prime).ne_zero
  have hr : root p ^ p = 1 := (Complex.isPrimitiveRoot_exp p hp).pow_eq_one
  have hm := monic_X_pow_sub_C (1 : ℚ) hp
  have ha : aeval (root p) (X ^ p - C (1 : ℚ)) = 0 := by simp [hr]
  have hi : IsIntegral ℚ (root p) := ⟨_, hm, ha⟩
  let := adjoin.finiteDimensional hi
  let z : ℚ⟮root p⟯ := ⟨root p, mem_adjoin_simple_self _ _⟩
  apply sep (ℚ⟮root p⟯).val z _ rfl _ g h hne
  · apply (ℚ⟮root p⟯).val.injective
    rw [map_pow, map_one]
    exact hr
  · rw [adjoin.finrank hi]
    exact (natDegree_le_natDegree (minpoly.min ℚ (root p) hm ha)).trans (le_of_eq natDegree_X_pow_sub_C)
