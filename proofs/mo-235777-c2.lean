import OMAStatements.S_mo_235777_c2

open scoped ComplexConjugate
open Complex Polynomial OMA.S_mo_235777_c2

private lemma shiftB (n : ℕ) (z : ℂ) :
    B n (1 + z) = B n z + n * z^(n-1) := by
  simpa [B, eval₂_comp, nsmul_eq_mul, eval₂_mul, eval₂_pow] using
    congrArg (Polynomial.eval₂ (Rat.castHom ℂ) z) (bernoulli_comp_one_add_X n)

private lemma reflectB (n : ℕ) (z : ℂ) :
    B n (1 - z) = (-1 : ℂ)^n * B n z := by
  simpa [B, eval₂_comp, eval₂_sub, eval₂_mul, eval₂_pow] using
    congrArg (Polynomial.eval₂ (Rat.castHom ℂ) z) (bernoulli_comp_one_sub_X n)

private lemma antipodalB (n : ℕ) (z : ℂ) :
    B n (-z) + n * (-z)^(n-1) = (-1 : ℂ)^n * B n z := by
  rw [← shiftB, ← sub_eq_add_neg, reflectB]

private lemma atI (n : ℕ) :
    conj (B n I) + n * (-I)^(n-1) = (-1 : ℂ)^n * B n I := by
  have h : conj (B n I) = B n (-I) := by
    unfold B
    rw [hom_eval₂, conj_I, Subsingleton.elim ((starRingEnd ℂ).comp (Rat.castHom ℂ)) (Rat.castHom ℂ)]
  rw [h, antipodalB]

theorem OMA.solution : type_of% @OMA.S_mo_235777_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n m z hm hz
    have h := norm_sub_le ((-1 : ℂ)^n * B n z) (B n (-z))
    have he := eq_sub_of_add_eq' (antipodalB n z)
    rw [← he] at h
    simpa [norm_mul, norm_pow, Complex.norm_eq_one_of_pow_eq_one hz hm.ne'] using h
  · intro k
    have hp : (-I)^(2*k) = (-1 : ℂ)^k := by rw [pow_mul, neg_sq, I_sq]
    have hs : (-1 : ℂ)^(2*k) = 1 := by simp [pow_mul]
    constructor
    · have h := atI (2*k+1)
      rw [Nat.add_sub_cancel, hp, pow_succ (-1 : ℂ), hs] at h
      have hr := congrArg Complex.re h
      simp [← Complex.ofReal_neg, ← Complex.ofReal_one, ← Complex.ofReal_pow] at hr
      rw [pow_succ]
      linarith
    · have h := atI (2*k+2)
      rw [show 2*k+2-1 = 2*k+1 by omega, pow_succ (-I), hp, pow_add (-1 : ℂ), hs] at h
      have hi := congrArg Complex.im h
      simp [← Complex.ofReal_neg, ← Complex.ofReal_one, ← Complex.ofReal_pow] at hi
      rw [pow_succ]
      linarith
  · intro n z hz hn
    have hu : z * conj z = 1 := by
      rw [Complex.mul_conj', Complex.norm_eq_one_of_pow_eq_one hz (by decide)]
      simp
    have hq : z^2 + z + 1 = 0 := by
      apply (mul_eq_zero.mp (show (z-1)*(z^2+z+1) = 0 by linear_combination hz)).resolve_left
      exact sub_ne_zero.mpr hn
    have hc : 1 + z = -conj z := by
      apply mul_left_cancel₀ (show z ≠ 0 by intro e; simp [e] at hz)
      rw [mul_neg, hu]
      linear_combination hq
    have h := shiftB n z
    rw [hc] at h
    rw [← reflectB, sub_eq_add_neg (1 : ℂ) (conj z), shiftB, h]
    ring
