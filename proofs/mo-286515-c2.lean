import OMAStatements.S_mo_286515_c2

namespace OMA.S_mo_286515_c2
open Polynomial Finset

private theorem gap (z : ℂ) (b : ℝ) (hr : b ≤ ‖z‖)
    (hne : z ≠ (b : ℂ)) : b - 1 < ‖z - 1‖ := by
  by_contra! h
  have he : ‖z‖ = b := le_antisymm (by
    have t := norm_sub_norm_le z 1
    rw [norm_one] at t
    linarith) hr
  have sq (w : ℂ) : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have hz := sq z
  rw [he] at hz
  have hs := sq (z - 1)
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero] at hs
  have hsq := pow_le_pow_left₀ (norm_nonneg _) h 2
  have hre : z.re = b := by nlinarith [Complex.re_le_norm z]
  apply hne
  apply Complex.ext
  · exact hre
  · rw [Complex.ofReal_im]
    rw [hre] at hz
    nlinarith

private theorem compareSum (s : Finset ℕ) (n : ℕ) (hs : ∀ i ∈ s, i < n)
    (b r : ℝ) (hb : 0 < b) (hr : b ≤ r) (hp : 0 < b ^ n - ∑ i ∈ s, b ^ i) :
    b ^ n - ∑ i ∈ s, b ^ i ≤ r ^ n - ∑ i ∈ s, r ^ i := by
  have hc : b ^ n * (∑ i ∈ s, r ^ i) ≤ r ^ n * (∑ i ∈ s, b ^ i) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine sum_le_sum fun i hi => ?_
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (hs i hi).le
    rw [hd, pow_add, pow_add]
    calc
      _ = b ^ i * r ^ i * b ^ d := by ring
      _ ≤ b ^ i * r ^ i * r ^ d := by
        have := hb.trans_le hr
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb.le hr _) (by positivity)
      _ = _ := by ring
  apply le_of_mul_le_mul_left _ (pow_pos hb n)
  calc
    _ ≤ r ^ n * (b ^ n - ∑ i ∈ s, b ^ i) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb.le hr n) hp.le
    _ ≤ _ := by linarith

private theorem classify (p : ℤ[X]) (n : ℕ) (s : Finset ℕ) (hn : 0 < n)
    (hs : ∀ i ∈ s, i < n)
    (shape : p = (X - 1) * (X ^ n - ∑ i ∈ s, X ^ i) - 1)
    (h2 : 0 < aeval (2 : ℝ) p) : DefinesPerron p := by
  constructor
  · rw [shape]
    have hdeg : (∑ i ∈ s, (X : ℤ[X]) ^ i).natDegree ≤ n - 1 := by
      apply natDegree_sum_le_of_forall_le
      intro i hi
      rw [natDegree_X_pow]
      have := hs i hi
      omega
    have hm : ((X : ℤ[X]) ^ n - ∑ i ∈ s, X ^ i).Monic := by
      apply monic_X_pow_sub
      exact lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast (show
        (∑ i ∈ s, (X : ℤ[X]) ^ i).natDegree < n by omega))
    have hx : (X - 1 : ℤ[X]).Monic := by simpa using monic_X_sub_C (1 : ℤ)
    apply (hx.mul hm).sub_of_left
    rw [degree_one, degree_eq_natDegree (hx.mul hm).ne_zero, hx.natDegree_mul hm]
    have hd : (X - 1 : ℤ[X]).natDegree = 1 := by simpa using natDegree_X_sub_C (1 : ℤ)
    rw [hd]
    exact_mod_cast Nat.add_pos_left Nat.one_pos _
  have h1 : aeval (1 : ℝ) p < 0 := by rw [shape]; simp
  obtain ⟨b, ⟨hb, hb2⟩, hroot⟩ := intermediate_value_Ioo (show (1 : ℝ) ≤ 2 by norm_num)
    (p.continuous_aeval.continuousOn) (show (0 : ℝ) ∈ Set.Ioo _ _ from ⟨h1, h2⟩)
  change aeval b p = 0 at hroot
  rw [shape] at hroot ⊢
  simp only [map_sub, map_one, map_mul, map_pow, aeval_X, map_sum] at hroot ⊢
  refine ⟨b, hb, hb2, ?_, ?_⟩
  · exact_mod_cast hroot
  intro z hz hne
  by_contra! hr
  have hp : 0 < b ^ n - ∑ i ∈ s, b ^ i := by
    by_contra! h
    linarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hb.le) h]
  have bound : b ^ n - ∑ i ∈ s, b ^ i ≤ ‖z ^ n - ∑ i ∈ s, z ^ i‖ := by
    apply (compareSum s n hs b ‖z‖ (by linarith) hr hp).trans
    apply le_trans _ (norm_sub_norm_le _ _)
    rw [norm_pow]
    exact sub_le_sub_left (by simpa only [norm_pow] using
      (norm_sum_le s (fun i => z ^ i))) _
  have ht := mul_lt_mul_of_pos_right (gap z b hr hne) hp
  have hu := mul_le_mul_of_nonneg_left bound (norm_nonneg (z - 1))
  rw [← norm_mul, sub_eq_zero.mp hz, norm_one] at hu
  linarith

end OMA.S_mo_286515_c2

open OMA.S_mo_286515_c2
open Polynomial Finset

theorem OMA.solution : type_of% @OMA.S_mo_286515_c2.main := by
  refine ⟨fun k => ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · apply classify (F k) (k + 2) ((range (k + 2)).erase 0) (by omega)
    · exact fun i hi => mem_range.mp (mem_of_mem_erase hi)
    · have he := sum_erase_add (range (k + 2)) (fun i => (X : ℤ[X]) ^ i)
        (show 0 ∈ range (k + 2) by simp)
      rw [pow_zero] at he
      have hg := mul_geom_sum (X : ℤ[X]) (k + 2)
      rw [← he] at hg
      unfold F
      rw [show k + 3 = (k + 2) + 1 by omega, pow_succ]
      linear_combination hg
    · simp only [F, map_sub, map_add, map_mul, map_pow, map_ofNat, aeval_X, map_one]
      ring_nf
      norm_num
  · apply classify (G k) (k + 3) {k + 2} (by omega)
    · simp
    · simp only [G, sum_singleton]
      ring
    · simp only [G, map_sub, map_add, map_mul, map_pow, map_ofNat, aeval_X, map_one]
      have h : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
      ring_nf
      linarith
  · apply classify OMA.S_mo_286515_c2.C 5 {4, 3, 1} (by decide)
    · simp
    · norm_num [OMA.S_mo_286515_c2.C]; ring
    · norm_num [OMA.S_mo_286515_c2.C, map_ofNat]
  · apply classify D 4 {3, 2} (by decide)
    · simp
    · norm_num [D]; ring
    · norm_num [D, map_ofNat]
  · apply classify E 5 {4, 2} (by decide)
    · simp
    · norm_num [E]; ring
    · norm_num [E, map_ofNat]
