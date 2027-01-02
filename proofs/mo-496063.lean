import OMAStatements.S_mo_496063
import Mathlib

open OMA.S_mo_496063 BigOperators in
theorem OMA.solution : type_of% @OMA.S_mo_496063.main := by
  intro G _ _ s hs _ hsymm hgen β hβ ⟨c, _, hc, _, N, hgrowth⟩
  have avg (f : G → ℝ) (x : G) : average s f x = 𝔼 a ∈ s, f (x * a) :=
    (Finset.expect_eq_sum_div_card ..).symm
  -- facts about the word length
  have le_of (w : List G) (hw : ∀ a ∈ w, a ∈ s) : wordLength s w.prod ≤ w.length :=
    Nat.sInf_le ⟨w, hw, rfl, rfl⟩
  have geo (x : G) : wordLength s x ∈ {n | ∃ w : List G, (∀ a ∈ w, a ∈ s) ∧ w.prod = x ∧ w.length = n} :=
    Nat.sInf_mem (have ⟨w, hw, h⟩ := hgen x; ⟨_, w, hw, h, rfl⟩)
  have mul (x y : G) : wordLength s (x * y) ≤ wordLength s x + wordLength s y := by
    obtain ⟨u, hu, rfl, h⟩ := geo x
    obtain ⟨v, hv, rfl, h'⟩ := geo y
    simpa [h, h'] using le_of (u ++ v) (List.forall_mem_append.2 ⟨hu, hv⟩)
  have inv (x : G) : wordLength s x⁻¹ ≤ wordLength s x := by
    obtain ⟨u, hu, rfl, h⟩ := geo x
    simpa [← List.prod_inv_reverse, h] using
      le_of (u.map (·⁻¹)).reverse (by simp; exact fun a ha => inv_inv a ▸ hsymm _ (hu _ ha))
  -- the mean distance is subadditive under left translation
  have tr (k : ℕ) (x y : G) : meanDistance s k (x * y) ≤ wordLength s x + meanDistance s k y := by
    induction k generalizing y with
    | zero =>
      simp only [meanDistance]
      exact mod_cast mul x y
    | succ k ih =>
      simpa only [meanDistance, avg, ← mul_assoc, Finset.expect_add_distrib, Finset.expect_const hs] using
        Finset.expect_le_expect (s := s) fun a _ => ih (y * a)
  refine ⟨2 * (N + (5 / c) ^ β⁻¹ + 1), by positivity, 1, fun r hr => iSup_le fun j => ENNReal.ofReal_le_ofReal ?_⟩
  have hr' : (1 : ℝ) ≤ r := mod_cast hr
  let n : ℕ := N + ⌈(5 / c * r) ^ β⁻¹⌉₊
  have h5 : 5 / c * r ≤ (n : ℝ) ^ β :=
    (Real.rpow_inv_le_iff_of_pos (by positivity) (by positivity) hβ).1
      ((Nat.le_ceil _).trans (Nat.cast_le.2 (Nat.le_add_left _ _)))
  rw [div_mul_eq_mul_div, div_le_iff₀' hc] at h5
  obtain ⟨m, hm, hmax⟩ := Set.exists_max_image _ (meanDistance s · 1) (Set.finite_le_nat n) ⟨0, n.zero_le⟩
  replace hm : m ≤ n := hm
  have hM : 4 * (r : ℝ) < meanDistance s m 1 := by
    linarith [(hgrowth n (Nat.le_add_right _ _)).1, hmax n n.le_refl]
  -- the walk killed on leaving the ball
  have hrec (k : ℕ) (z : G) : truncatedTime s r (k + 1) z =
      if wordLength s z < r then 1 + 𝔼 a ∈ s, truncatedTime s r k (z * a) else 0 := by
    simp only [truncatedTime, avg]
  have hT (k : ℕ) (x : G) : 0 ≤ truncatedTime s r k x ∧ truncatedTime s r k x ≤ k := by
    induction k generalizing x with
    | zero => simp [truncatedTime]
    | succ k ih =>
      have h1 := Finset.expect_nonneg (s := s) fun a _ => (ih (x * a)).1
      have h2 := Finset.expect_le hs fun a (_ : a ∈ s) => (ih (x * a)).2
      rw [hrec, Nat.cast_succ]
      split <;> constructor <;> linarith [Nat.cast_nonneg (α := ℝ) k]
  have h2 (x z : G) (hx : wordLength s x ≤ r) (hz : wordLength s z ≤ r) :
      (wordLength s (x⁻¹ * z) : ℝ) ≤ 2 * r :=
    mod_cast (mul x⁻¹ z).trans (by have := inv x; omega)
  have E (x : G) (hx : wordLength s x ≤ r) (k : ℕ) (hk : k ≤ m) (z : G) (hz : wordLength s z ≤ r) :
      meanDistance s k (x⁻¹ * z) ≤
        2 * r + (1 - (truncatedTime s r (k + 1) z - truncatedTime s r k z)) * meanDistance s m 1 := by
    induction k generalizing z with
    | zero =>
      simp [truncatedTime, meanDistance, average]
      split <;> linarith [h2 x z hx hz]
    | succ k ih =>
      rw [hrec (k + 1), hrec k]
      split
      · have h1 := Finset.expect_le_expect (s := s) fun a ha => ih (by omega) (z * a)
          ((mul z a).trans (by have : wordLength s a ≤ 1 := by simpa using le_of [a] (by simpa using ha)
                               omega))
        simp only [← mul_assoc, Finset.expect_add_distrib, Finset.expect_const hs, ← Finset.expect_mul,
          Finset.expect_sub_distrib] at h1
        simp only [meanDistance, avg]
        linarith
      · have := tr (k + 1) (x⁻¹ * z) 1
        rw [mul_one] at this
        linarith [h2 x z hx hz, hmax (k + 1) (hk.trans hm)]
  have key (k : ℕ) (x : G) : truncatedTime s r k x ≤ 2 * truncatedTime s r m x := by
    induction k generalizing x with
    | zero => exact mul_nonneg zero_le_two (hT m x).1
    | succ k ih =>
      have h1 := Finset.expect_le_expect (s := s) fun a _ => ih (x * a)
      rw [← Finset.mul_expect] at h1
      rw [hrec]
      split
      · next h =>
        have h3 := E x h.le m le_rfl x h.le
        rw [inv_mul_cancel, hrec m, if_pos h] at h3
        have : 1 + 𝔼 a ∈ s, truncatedTime s r m (x * a) - truncatedTime s r m x ≤ 1 / 2 := by
          by_contra! h4
          nlinarith [mul_pos (sub_pos.2 h4) (show 0 < meanDistance s m 1 by linarith)]
        linarith
      · linarith [(hT m x).1]
  have h6 := Nat.ceil_lt_add_one (show 0 ≤ (5 / c * r) ^ β⁻¹ by positivity)
  have h7 := Real.mul_rpow (z := β⁻¹) (show 0 ≤ 5 / c by positivity) (Nat.cast_nonneg r)
  have h8 := le_mul_of_one_le_right (show (0 : ℝ) ≤ N + 1 by positivity)
    (Real.one_le_rpow hr' (inv_nonneg.2 hβ.le))
  have h9 : (m : ℝ) ≤ N + ⌈(5 / c * r) ^ β⁻¹⌉₊ := mod_cast hm
  simp only [one_div]
  linarith [key j 1, (hT m 1).2]
