import OMAStatements.S_mo_423520_c2
import Mathlib

namespace K3Inf
open OMA.S_mo_423520_c2

lemma swap_mem (p : Fin 6 → ℂ) (h : p ∈ Surface) : swapTS p ∈ Surface := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · simp [swapTS]
    linear_combination (disc p) ^ 2 * h1
  · simp [swapTS, disc, aux]
    linear_combination (4 * (p 4 - p 5) ^ 2 - (3 * p 0 - 5 * p 1) ^ 2) ^ 2 * h2
  · simp [swapTS, disc, aux]
    linear_combination (4 * (p 4 - p 5) ^ 2 - (3 * p 0 - 5 * p 1) ^ 2) ^ 2 * h3

lemma flip_mem (p : Fin 6 → ℂ) (h : p ∈ Surface) : flipS p ∈ Surface := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, ?_⟩ <;> simp [flipS] <;> assumption

lemma flipS_flipS (p : Fin 6 → ℂ) : flipS (flipS p) = p := by
  funext i; fin_cases i <;> simp [flipS]

lemma swap_swap (p : Fin 6 → ℂ) : swapTS (swapTS p) = disc p ^ 4 • p := by
  funext i
  fin_cases i <;> simp [swapTS, disc, aux] <;> ring

lemma flip_smul (c : ℂ) (p : Fin 6 → ℂ) : flipS (c • p) = c • flipS p := by
  funext i; fin_cases i <;> simp [flipS]

lemma sigma_smul (c : ℂ) (p : Fin 6 → ℂ) : sigma (c • p) = c ^ 3 • sigma p := by
  funext i
  fin_cases i <;> simp [sigma, flipS, swapTS, disc, aux] <;> ring

def Q (K : ℂ) : Fin 6 → ℂ :=
  ![(K + 1) * (K + 5), 0, -4 * K, (K + 1) * (K + 5), K ^ 2 - 5, -4 * K]

lemma sigma_Q (K : ℂ) : sigma (Q K) = (-(K + 5) ^ 4 / 5) • Q (5 * K) := by
  funext i
  fin_cases i <;> simp [sigma, flipS, swapTS, disc, aux, Q] <;> ring

lemma disc_Q (K : ℂ) : disc (Q K) = -((K + 5) ^ 3 * (5 * K + 1)) := by
  simp [disc, Q]; ring

lemma disc_smul (c : ℂ) (p : Fin 6 → ℂ) : disc (c • p) = c ^ 2 * disc p := by
  simp [disc]; ring

lemma pos_ne (n a b : ℕ) (hb : 0 < b) : ((a : ℂ) * 5 ^ n + b) ≠ 0 := by
  have : a * 5 ^ n + b ≠ 0 := by omega
  exact_mod_cast this

lemma orbit (n : ℕ) : ∃ c : ℂ, c ≠ 0 ∧ sigma^[n] base = c • Q (5 ^ n) := by
  induction n with
  | zero =>
    refine ⟨1 / 4, by norm_num, ?_⟩
    funext i
    fin_cases i <;> simp [base, Q] <;> norm_num
  | succ n ih =>
    obtain ⟨c, hc, h⟩ := ih
    have h5 : ((5 : ℂ) ^ n + 5) ≠ 0 := by simpa using pos_ne n 1 5 (by norm_num)
    refine ⟨c ^ 3 * (-(5 ^ n + 5) ^ 4 / 5), ?_, ?_⟩
    · exact mul_ne_zero (pow_ne_zero _ hc)
        (div_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ h5)) (by norm_num))
    · rw [Function.iterate_succ_apply', h, sigma_smul, sigma_Q, smul_smul]
      congr 2
      ring

lemma Q_sep (m n : ℕ) (c : ℂ) (h : Q (5 ^ m) = c • Q (5 ^ n)) : m = n := by
  have h0 := congrFun h 0
  have h4 := congrFun h 4
  have h5 := congrFun h 5
  simp [Q] at h0 h4 h5
  have a1 : ((5 : ℂ) ^ m + 5) ≠ 0 := by simpa using pos_ne m 1 5 (by norm_num)
  have a2 : ((5 : ℂ) ^ n + 5) ≠ 0 := by simpa using pos_ne n 1 5 (by norm_num)
  have key : ((5 : ℂ) ^ m + 5) * (5 ^ n + 5) * (5 ^ m - 5 ^ n) = 0 := by
    have e : ((5 : ℂ) ^ m - 1) * (5 ^ m + 5) * ((5 ^ n + 1) * (5 ^ n + 5)) =
        ((5 : ℂ) ^ n - 1) * (5 ^ n + 5) * ((5 ^ m + 1) * (5 ^ m + 5)) := by
      have u : ((5 : ℂ) ^ m - 1) * (5 ^ m + 5) = c * ((5 ^ n - 1) * (5 ^ n + 5)) := by
        linear_combination h4 + h5
      rw [u, h0]; ring
    linear_combination e / 2
  have e : (5 : ℂ) ^ m = 5 ^ n :=
    sub_eq_zero.mp ((mul_eq_zero.mp key).resolve_left (mul_ne_zero a1 a2))
  have e' : 5 ^ m = 5 ^ n := by exact_mod_cast e
  exact Nat.pow_right_injective (le_refl 2 |>.trans (by norm_num)) e'

end K3Inf

open K3Inf OMA.S_mo_423520_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_423520_c2.main := by
  refine ⟨fun p hp => ⟨flip_mem _ (swap_mem _ hp), swap_mem _ (flip_mem _ hp)⟩,
    fun p => ⟨?_, ?_⟩, ?_, fun n => ?_, fun m n hmn c h => hmn ?_⟩
  · unfold tau sigma; rw [flipS_flipS, swap_swap]
  · unfold tau sigma; rw [swap_swap, flip_smul, flipS_flipS]
  · refine ⟨?_, ?_, ?_⟩ <;> simp [base] <;> norm_num
  · obtain ⟨c, hc, h⟩ := orbit n
    have a1 : ((5 : ℂ) ^ n + 5) ≠ 0 := by simpa using pos_ne n 1 5 (by norm_num)
    have a2 : (5 * (5 : ℂ) ^ n + 1) ≠ 0 := by simpa using pos_ne n 5 1 (by norm_num)
    have hd : disc (sigma^[n] base) ≠ 0 := by
      rw [h, disc_smul, disc_Q]
      exact mul_ne_zero (pow_ne_zero _ hc)
        (neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ a1) a2))
    refine ⟨fun h0 => hd ?_, hd⟩
    rw [h0]; simp [disc]
  · obtain ⟨a, ha, h1⟩ := orbit m
    obtain ⟨b, hb, h2⟩ := orbit n
    rw [h1, h2] at h
    apply Q_sep m n (a⁻¹ * (c * b))
    rw [mul_smul, mul_smul, ← h, smul_smul, inv_mul_cancel₀ ha, one_smul]
