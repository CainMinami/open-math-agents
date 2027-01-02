import OMAStatements.S_oeis_a285974
import Mathlib

namespace OMA.P285974

open OMA.S_oeis_a285974 Filter Finset

/-! ## Thue-Morse facts -/

theorem tm_le (i : ℕ) : tm i = 0 ∨ tm i = 1 := by
  unfold tm; omega

theorem tm_rec (n : ℕ) : tm n = (n % 2 + tm (n / 2)) % 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | h
  · simp [tm]
  · unfold tm
    rw [Nat.digits_def' one_lt_two h, List.sum_cons]
    omega

theorem tm_even (j : ℕ) : tm (2 * j) = tm j := by
  rw [tm_rec, show 2 * j / 2 = j by omega]
  have := tm_le j
  omega

theorem tm_odd (j : ℕ) : tm (2 * j + 1) = 1 - tm j := by
  rw [tm_rec, show (2 * j + 1) / 2 = j by omega]
  have := tm_le j
  omega

/-! ## Counting the letters 1 (`Z`) and the occurrences of 10 (`O`) -/

def Z (m : ℕ) : ℕ := ∑ i ∈ range m, tm i

def O (m : ℕ) : ℕ := ∑ i ∈ range m, tm i * (1 - tm (i + 1))

theorem Z_even (k : ℕ) : Z (2 * k) = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold Z at *
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, tm_even, tm_odd]
    have := tm_le k
    omega

theorem O_rec (m : ℕ) : O (2 * m) + O m + tm m = m := by
  induction m with
  | zero => simp [O, tm]
  | succ m ih =>
    have e : tm (2 * m + 1 + 1) = tm (m + 1) := tm_even (m + 1)
    unfold O at *
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, sum_range_succ (n := m), e, tm_even, tm_odd]
    rcases tm_le m with h | h <;> rcases tm_le (m + 1) with h' | h' <;> simp [h, h'] at * <;> omega

theorem Z_sq (m : ℕ) : (2 * (Z m : ℝ) - m) ^ 2 ≤ 64 * m := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' m
  · simp [Z_even]
  · have e : Z (2 * k + 1) = k + tm k := by
      rw [Z, sum_range_succ, tm_even]
      exact congrArg (· + tm k) (Z_even k)
    rw [e]
    rcases tm_le k with h | h <;> rw [h] <;> push_cast <;> ring_nf <;>
      linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]

theorem O_sq (m : ℕ) : (3 * (O m : ℝ) - m) ^ 2 ≤ 64 * m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.lt_or_ge m 2 with hm | hm
    · interval_cases m <;> norm_num [O, tm]
    obtain ⟨d, hd, e⟩ : ∃ d ≤ 3, 3 * O m + 3 * O (m / 2) + d = m + m / 2 := by
      obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' m
      all_goals
        have := O_rec k
        have := tm_le k
      · rw [show 2 * k / 2 = k by omega]
        exact ⟨3 * tm k, by omega, by omega⟩
      · rw [show (2 * k + 1) / 2 = k by omega]
        have e : O (2 * k + 1) = O (2 * k) + tm k := by
          rw [O, sum_range_succ, tm_even, tm_odd]
          rcases tm_le k with h | h <;> simp [h, O]
        exact ⟨1, by omega, by omega⟩
    have h := ih (m / 2) (by omega)
    have e' : 3 * (O m : ℝ) + 3 * O (m / 2) + d = m + (m / 2 : ℕ) := by exact_mod_cast e
    have h1 : (d : ℝ) ≤ 3 := by exact_mod_cast hd
    have h2 : 2 * ((m / 2 : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.mul_div_le m 2
    have h3 : (2 : ℝ) ≤ m := by exact_mod_cast hm
    rw [show 3 * (O m : ℝ) - m = -(3 * O (m / 2) - (m / 2 : ℕ)) - d by linarith]
    nlinarith [sq_nonneg (3 * (O (m / 2) : ℝ) - (m / 2 : ℕ) - 4 * d),
      mul_le_mul h1 h1 d.cast_nonneg zero_le_three]

theorem tend (f : ℕ → ℕ) (c : ℝ) (hc : c ≠ 0) (h : ∀ m : ℕ, (c * f m - m) ^ 2 ≤ 64 * m) :
    Tendsto (fun m : ℕ => (f m : ℝ) / m) atTop (nhds c⁻¹) := by
  have h1 : Tendsto (fun m : ℕ => c * (f m / m) - 1) atTop (nhds 0) := by
    have h2 := (tendsto_const_div_atTop_nhds_zero_nat (64 : ℝ)).sqrt
    rw [Real.sqrt_zero] at h2
    refine squeeze_zero_norm' ?_ h2
    filter_upwards [eventually_gt_atTop 0] with m hm
    have : (0 : ℝ) < m := by exact_mod_cast hm
    apply Real.abs_le_sqrt
    rw [show c * (f m / m) - 1 = (c * f m - m) / m by field_simp, div_pow,
      div_le_div_iff₀ (by positivity) this]
    nlinarith [mul_le_mul_of_nonneg_right (h m) this.le]
  simpa [hc] using (h1.add_const 1).div_const c

/-! ## The scan: `g` maps the start of one token of the transform to the start of the next -/

def g (s : ℕ) : ℕ := s + 1 + tm s * (1 - tm (s + 1))

theorem key (j : ℕ) : ∀ s ℓ, (rep10 ((List.range' s (ℓ + 2 * j + 2)).map tm)).getD j 0 = tm (g^[j] s) := by
  induction j with
  | zero =>
    intro s ℓ
    rcases tm_le s with h | h <;> rcases tm_le (s + 1) with h' | h' <;>
      simp [List.range'_succ, rep10, h, h']
  | succ j ih =>
    intro s ℓ
    have h1 := ih (s + 2) ℓ
    have h2 := ih (s + 1) (ℓ + 1)
    rw [show ℓ + 1 + 2 * j + 2 = ℓ + 2 * j + 2 + 1 by ring, List.range'_succ] at h2
    rw [show ℓ + 2 * (j + 1) + 2 = ℓ + 2 * j + 2 + 1 + 1 by ring, List.range'_succ, List.range'_succ,
      Function.iterate_succ_apply]
    rcases tm_le s with h | h <;> rcases tm_le (s + 1) with h' | h' <;> simp_all [rep10, g]

theorem inv (N : ℕ) : Z (g^[N] 0) = Nat.count (fun j => tm (g^[j] 0) = 1) N ∧ g^[N] 0 = N + O (g^[N] 0) := by
  induction N with
  | zero => simp [Z, O]
  | succ N ih =>
    rw [Function.iterate_succ_apply', Nat.count_succ, ← ih.1]
    have h2 := ih.2
    generalize g^[N] 0 = m at h2 ⊢
    rcases tm_le m with h | h <;> rcases tm_le (m + 1) with h' | h' <;>
      simp [g, Z, O, sum_range_succ, h, h'] at h2 ⊢ <;> omega

theorem final_aux : Tendsto (fun n : ℕ => (a n : ℝ) / n) atTop (nhds (4 / 3)) := by
  have hA (i) : A285972 (i + 1) = tm (g^[i] 0) := by
    rw [A285972, tmWord, List.range_eq_range', show 2 * (i + 1) + 4 = 4 + 2 * i + 2 by ring]
    exact key i 0 4
  have hinf : {j | tm (g^[j] 0) = 1}.Infinite := fun h => by
    have h1 := Nat.count_le_card h
    generalize h.toFinset.card = c at h1
    have h2 : Z (2 * (c + 1)) ≤ Z (g^[2 * (c + 1)] 0) :=
      sum_le_sum_of_subset (range_mono (by have := (inv (2 * (c + 1))).2; omega))
    rw [Z_even, (inv _).1] at h2
    have := h1 (2 * (c + 1))
    omega
  have ha (k) : a (k + 1) = Nat.nth (fun j => tm (g^[j] 0) = 1) k + 1 := by
    unfold a
    convert Nat.nth_count (p := fun i => 1 ≤ i ∧ A285972 i = 1)
      (n := Nat.nth (fun j => tm (g^[j] 0) = 1) k + 1) ⟨by omega, (hA _).trans (Nat.nth_mem_of_infinite hinf k)⟩
    simp [Nat.count_succ', hA, Nat.count_nth_of_infinite hinf]
  rw [← tendsto_add_atTop_iff_nat 1]
  have hm : Tendsto (fun k => g^[Nat.nth (fun j => tm (g^[j] 0) = 1) k + 1] 0) atTop atTop :=
    tendsto_atTop_mono (fun k => by
      change k ≤ _
      have := (inv (Nat.nth (fun j => tm (g^[j] 0) = 1) k + 1)).2
      have : k ≤ Nat.nth (fun j => tm (g^[j] 0) = 1) k := (Nat.nth_strictMono hinf).id_le k
      omega) tendsto_id
  have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub (tend O 3 three_ne_zero O_sq)).div
    (tend Z 2 two_ne_zero Z_sq) (by norm_num)
  convert h.comp hm using 2 with k
  · have h1 := (inv (Nat.nth (fun j => tm (g^[j] 0) = 1) k + 1)).1
    rw [Nat.count_nth_succ (fun h => absurd h hinf)] at h1
    have h2 := (inv (Nat.nth (fun j => tm (g^[j] 0) = 1) k + 1)).2
    simp only [Function.comp, Pi.div_apply, ha]
    generalize g^[Nat.nth (fun j => tm (g^[j] 0) = 1) k + 1] 0 = p at h1 h2 ⊢
    have : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    rw [h1, one_sub_div this, div_div_div_cancel_right₀ this,
      sub_eq_of_eq_add (show (p : ℝ) = (Nat.nth (fun j => tm (g^[j] 0) = 1) k + 1 : ℕ) + O p by exact_mod_cast h2)]
  · norm_num

end OMA.P285974

theorem OMA.solution : type_of% @OMA.S_oeis_a285974.main := OMA.P285974.final_aux
