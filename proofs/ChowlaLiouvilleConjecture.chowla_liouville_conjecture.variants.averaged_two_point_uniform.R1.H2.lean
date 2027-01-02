import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R1

/-!
# Finite Fourier bound for the shift correlations

Averaging short shifts moves the boundary by at most a quadratic error.
The smoothed sum is bounded by finite Cauchy–Schwarz. Its convolution
energy is estimated by Parseval on the cyclic group of size twice the
window length, with zero padding for the sign sequence.

For the Fourier approach to the averaged Chowla theorem, see Matomäki,
Radziwiłł and Tao, *An averaged form of Chowla's conjecture* (2015),
Lemma 1.4 and Section 4. https://arxiv.org/abs/1503.05121
-/

section

open Finset ZMod

private theorem sum_zmod {n : ℕ} [NeZero n] {β : Type*} [AddCommMonoid β] (F : ZMod n → β) :
    ∑ z, F z = ∑ r ∈ range n, F r :=
  sum_nbij' ZMod.val Nat.cast (by simp [val_lt]) (by simp) (by simp)
    (fun _ h => val_natCast_of_lt (mem_range.1 h)) (by simp)

private theorem parseval {Q : ℕ} [NeZero Q] (f : ZMod Q → ℂ) :
    ∑ k, ‖𝓕 f k‖ ^ 2 = Q * ∑ j, ‖f j‖ ^ 2 := by
  apply Complex.ofReal_injective
  push_cast [← Complex.mul_conj', dft_apply, smul_eq_mul, map_sum, map_mul,
    ← AddChar.map_neg_eq_conj, sum_mul_sum]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  simp_rw [mul_mul_mul_comm _ (f i), ← AddChar.map_add_eq_mul, neg_neg, ← neg_mul, ← add_mul,
    mul_comm (_ + _), ← sum_mul, AddChar.sum_mulShift _ (isPrimitive_stdAddChar Q), neg_add_eq_zero]
  simp

theorem OMA.solution : OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R1.H2 := by
  intro f g hf hg N m b e hm _ he hS
  have : NeZero (2*m) := ⟨by omega⟩
  have hm2 : m ≤ 2*m := by omega
  let c (h : ℕ) : ℝ := ∑ x ∈ range N, f (x+1) * g (b+x+h+1)
  choose a ha habs using fun h => show ∃ a : ℝ, |a| ≤ 1 ∧ |c h| = a * c h from
    (abs_choice (c h)).elim (fun e => ⟨1, by simp [e]⟩) fun e => ⟨-1, by simp [e]⟩
  let B (x : ℕ) : ℝ := ∑ h ∈ range m, a h * g (b+x+h+1)
  have hE : ∑ x ∈ range N, ∑ y ∈ range m, B (x+y) ^ 2 ≤ e * (m:ℝ)^3 * N := by
    let A (z : ZMod (2*m)) : ℂ := if z.val < m then a z.val else 0
    let G (x : ℕ) (z : ZMod (2*m)) : ℂ := g (b+x+z.val+1)
    have hG (k : ZMod (2*m)) : ∑ x ∈ range N, ‖𝓕 (G x) k‖^2 ≤ e * (m:ℝ)^2 * N := by
      refine le_of_eq_of_le (sum_congr rfl fun x _ => ?_) (hS ((-k).val / (2*m)))
      rw [dft_apply, sum_zmod]
      congr 2
      refine sum_congr rfl fun r hr => ?_
      rw [← mul_neg, ← natCast_zmod_val (-k), ← Nat.cast_mul, stdAddChar_apply, toCircle_natCast,
        smul_eq_mul, mul_comm (Complex.exp _)]
      simp only [G, val_natCast_of_lt (mem_range.1 hr)]
      congr 2
      rw [natCast_zmod_val]
      push_cast
      ring
    have hconv (x : ℕ) (k : ZMod (2*m)) :
        𝓕 (fun y => ∑ h, A h * G x (y+h)) k = 𝓕 A (-k) * 𝓕 (G x) k := by
      simp only [dft_apply, smul_eq_mul]
      rw [sum_mul_sum]
      simp only [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun h _ => Fintype.sum_equiv (Equiv.addRight h) _ _ fun y => ?_
      simp only [Equiv.coe_addRight]
      rw [mul_mul_mul_comm, ← AddChar.map_add_eq_mul]
      ring_nf
    have hA0 : ∀ h ∈ range (2*m), h ∉ range m → A h = 0 := fun h hh hn => by
      simp [A, val_natCast_of_lt (mem_range.1 hh), mt mem_range.2 hn]
    have hA : ∑ h, ‖A h‖^2 ≤ (m:ℝ) := by
      rw [sum_zmod, ← sum_subset (range_mono hm2)]
      · refine (sum_le_card_nsmul _ _ 1 fun h _ => pow_le_one₀ (norm_nonneg _) ?_).trans_eq (by simp)
        dsimp only [A]
        split_ifs <;> simp [ha]
      · intro h hh hn
        simp [hA0 h hh hn]
    have hcorr (x : ℕ) : ∀ y ∈ range m, ∑ h : ZMod (2*m), A h * G x (y+h) = (B (x+y) : ℂ) := by
      intro y hy
      have := mem_range.1 hy
      rw [sum_zmod, ← sum_subset (range_mono hm2)]
      · push_cast [B]
        refine sum_congr rfl fun h hh => ?_
        have := mem_range.1 hh
        simp only [A, G, ← Nat.cast_add, val_natCast_of_lt (by omega : h < 2*m),
          val_natCast_of_lt (by omega : y+h < 2*m), if_pos this, add_assoc]
      · intro h hh hn
        simp [hA0 h hh hn]
    have henergy : ∑ x ∈ range N, ∑ y, ‖∑ h, A h * G x (y+h)‖^2 ≤
        e * (m:ℝ)^2 * N * ∑ h, ‖A h‖^2 := by
      refine le_of_mul_le_mul_left ?_ (Nat.cast_pos.2 (by omega) : (0:ℝ) < (2*m : ℕ))
      rw [mul_sum, mul_left_comm, ← parseval A, ← Equiv.sum_comp (Equiv.neg (ZMod (2*m))), mul_sum]
      simp only [← parseval, hconv, norm_mul, mul_pow, Equiv.neg_apply]
      rw [sum_comm]
      refine sum_le_sum fun k _ => ?_
      rw [← mul_sum, mul_comm (e * (m:ℝ)^2 * N)]
      exact mul_le_mul_of_nonneg_left (hG k) (sq_nonneg _)
    refine (sum_le_sum fun x _ => ?_).trans
      ((henergy.trans (mul_le_mul_of_nonneg_left hA (by positivity))).trans_eq (by ring))
    rw [sum_zmod]
    refine (sum_le_sum fun y hy => ?_).trans
      (sum_le_sum_of_subset_of_nonneg (range_mono hm2) fun _ _ _ => sq_nonneg _)
    rw [hcorr x y hy, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  let F (x : ℕ) : ℝ := f (x+1) * B x
  have hF (x : ℕ) : |F x| ≤ m := by
    simp only [F, abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) (hf _)).trans
      ((abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ 1 fun h _ => ?_).trans_eq (by simp)))
    rw [abs_mul]
    exact mul_le_one₀ (ha _) (abs_nonneg _) (hg _)
  have hShift (y : ℕ) : ∑ h ∈ range m, |c h| ≤ ∑ x ∈ range N, F (x+y) + m * (2*y) := by
    have h0 : ∑ h ∈ range m, |c h| = ∑ x ∈ range N, F x := by
      simp only [habs, c, F, B, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    have h := (sum_range_add F N y).symm.trans (by rw [add_comm, sum_range_add])
    have h1 := sum_le_sum fun x (_ : x ∈ range y) => (abs_le.1 (hF x)).2
    have h2 := sum_le_sum fun x (_ : x ∈ range y) => (abs_le.1 (hF (N+x))).1
    simp [add_comm] at h h1 h2 ⊢
    linarith
  have hCS : ∑ x ∈ range N, ∑ y ∈ range m, F (x+y) ≤ Real.sqrt e * m * N * m := by
    simp only [F]
    rw [← sum_product'] at hE ⊢
    have hN : ∑ p ∈ range N ×ˢ range m, f (p.1+p.2+1) ^ 2 ≤ (N:ℝ)*m :=
      (sum_le_card_nsmul _ _ 1 fun p _ => (sq_le_one_iff_abs_le_one _).2 (hf _)).trans_eq (by simp)
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ((sum_mul_sq_le_sq_mul_sq _ _ _).trans
      ((mul_le_mul hN hE (by positivity) (by positivity)).trans_eq ?_))
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt he]
    ring
  have hsq (n : ℕ) : ∑ y ∈ range n, 2*(y:ℝ) ≤ n^2 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ]
      push_cast
      linarith
  have := sum_le_sum (s := range m) fun y _ => hShift y
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum, sum_comm] at this
  refine le_of_mul_le_mul_left (this.trans ?_) (Nat.cast_pos.2 hm)
  rw [mul_add]
  exact add_le_add (hCS.trans_eq (mul_comm _ _)) (mul_le_mul_of_nonneg_left (hsq m) (Nat.cast_nonneg _))

end
