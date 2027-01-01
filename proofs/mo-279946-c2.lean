import OMAStatements.S_mo_279946_c2

open Polynomial OMA.S_mo_279946_c2
open scoped Classical

private lemma special : (![1, 0] : Fin 2 → ℤ) ∈ samples 2 1 := by
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_Icc.mpr ⟨fun i => by fin_cases i <;> norm_num, fun i => by fin_cases i <;> norm_num⟩, ?_⟩
  have e : poly (![1, 0] : Fin 2 → ℤ) = X ^ 2 + C (1 : ℤ) := by
    simp [poly, Fin.sum_univ_two]
  rw [e]
  have hm : (X ^ 2 + C (1 : ℤ)).Monic := monic_X_pow_add_C _ (by decide)
  rw [hm.irreducible_iff_roots_eq_zero_of_degree_le_three
    (by rw [natDegree_X_pow_add_C]) (by rw [natDegree_X_pow_add_C]; decide)]
  apply Multiset.eq_zero_of_forall_notMem
  intro x hx
  have h := (mem_roots hm.ne_zero).mp hx
  simp [IsRoot] at h
  nlinarith [sq_nonneg x]

private lemma bounds (a : Fin 2 → ℤ) (ha : a ∈ samples 2 1) :
    (a 0 : ℝ)^2 = 1 ∧ (a 1 : ℝ)^2 ≤ 1 := by
  obtain ⟨hb, hi⟩ := Finset.mem_filter.mp ha
  obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hb
  have hn : a 0 ≠ 0 := by
    intro h
    have e : poly a = X * (X + C (a 1)) := by
      simp [poly, Fin.sum_univ_two, h]
      ring
    rcases hi.isUnit_or_isUnit e with h' | h'
    · exact not_isUnit_of_natDegree_pos _ (by simp) h'
    · exact not_isUnit_of_natDegree_pos _ (by rw [natDegree_X_add_C]; decide) h'
  have b (i : Fin 2) : -1 ≤ a i ∧ a i ≤ 1 := by simpa using And.intro (hl i) (hu i)
  have b0 := b 0
  have b1 := b 1
  constructor
  · rcases (show a 0 = -1 ∨ a 0 = 1 by omega) with h | h <;> norm_num [h]
  · rcases (show a 1 = -1 ∨ a 1 = 0 ∨ a 1 = 1 by omega) with h | h | h <;> norm_num [h]

private lemma equation (z : Fin 2 → ℂ) (t : ℝ) (ht : gramRoot z t) :
    (2 - t) * (Complex.normSq (z 0) + Complex.normSq (z 1) - t) =
      Complex.normSq (z 0 + z 1) := by
  simp [gramRoot, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.vandermonde_apply] at ht
  apply Complex.ofReal_injective
  push_cast
  simp only [Complex.normSq_eq_conj_mul_self, map_add]
  linear_combination ht

private lemma estimate (a : Fin 2 → ℤ) (ha : a ∈ samples 2 1)
    (z : Fin 2 → ℂ) (s : ℝ)
    (hf : (poly a).map (Int.castRingHom ℂ) = ∏ i, (X - C (z i)))
    (hs : 0 ≤ s) (he : gramRoot z (s^2)) :
    1 ≤ s ∧ (a 1 = 0 → 1 < s) := by
  have h0 := congrArg (Polynomial.eval (0 : ℂ)) hf
  have h1 := congrArg (Polynomial.eval (1 : ℂ)) hf
  simp [poly, Fin.sum_univ_two] at h0 h1
  have hp : z 0 * z 1 = (a 0 : ℂ) := by linear_combination -h0
  have hu : z 0 + z 1 = -(a 1 : ℂ) := by linear_combination h1 - h0
  obtain ⟨hb, hc⟩ := bounds a ha
  have hprod := congrArg Complex.normSq hp
  rw [map_mul] at hprod
  have ns (x : ℤ) : Complex.normSq (x : ℂ) = (x : ℝ)^2 := by
    simp [Complex.normSq_apply, sq]
  rw [ns, hb] at hprod
  have hsum : 2 ≤ Complex.normSq (z 0) + Complex.normSq (z 1) := by
    nlinarith [sq_nonneg (Complex.normSq (z 0) - Complex.normSq (z 1)),
      Complex.normSq_nonneg (z 0), Complex.normSq_nonneg (z 1)]
  have eq := equation z _ he
  rw [hu, Complex.normSq_neg, ns] at eq
  constructor
  · by_contra! h
    have ht : s^2 < 1 := by nlinarith
    nlinarith [mul_pos (show 0 < 1 - s^2 by linarith)
      (show 0 < Complex.normSq (z 0) + Complex.normSq (z 1) - s^2 by linarith)]
  · intro hz
    rw [hz, Int.cast_zero, zero_pow (by decide : 2 ≠ 0)] at eq
    by_contra! h
    have ht : s^2 ≤ 1 := by nlinarith
    exact (mul_pos (by linarith : 0 < 2 - s^2) (by linarith :
      0 < Complex.normSq (z 0) + Complex.normSq (z 1) - s^2)).ne' eq

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_279946_c2.main) := by
  intro h
  obtain ⟨z, s, hspec, havg⟩ := h 2 1 (by decide) (by decide) ⟨_, special⟩
  have hbound (a) (ha : a ∈ samples 2 1) : 1 ≤ s a ∧ (a 1 = 0 → 1 < s a) := by
    obtain ⟨hf, hs, he⟩ := hspec a ha
    exact estimate a ha (z a) (s a) hf hs he.1
  have hlt : (∑ _a ∈ samples 2 1, (1 : ℝ)) < ∑ a ∈ samples 2 1, s a :=
    Finset.sum_lt_sum (fun a ha => (hbound a ha).1) ⟨_, special, (hbound _ special).2 rfl⟩
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hlt
  have hp : 0 < (samples 2 1).card := Finset.card_pos.mpr ⟨_, special⟩
  exact (one_lt_div (by exact_mod_cast hp : 0 < ((samples 2 1).card : ℝ))).mpr hlt |>.ne' havg
