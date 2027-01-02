import OMAStatements.S_mo_234932_c2
import Mathlib

open OMA.S_mo_234932_c2

namespace CE

def ρ : ℕ → ℕ
  | 0 => 0
  | k + 1 => if ρ k ≤ 2 * k then (k + 1) ^ 2 else ρ k + 1

lemma ρ_lt (k : ℕ) : ρ k < ρ (k + 1) := by
  show ρ k < (if ρ k ≤ 2 * k then (k + 1) ^ 2 else ρ k + 1)
  split_ifs with h
  · nlinarith
  · omega

lemma ρ_trig {k : ℕ} (h : ρ k ≤ 2 * k) : ρ (k + 1) = (k + 1) ^ 2 := by
  show (if ρ k ≤ 2 * k then (k + 1) ^ 2 else ρ k + 1) = _
  rw [if_pos h]

lemma trigger (N : ℕ) : ∃ k ≥ N, ρ k ≤ 2 * k := by
  by_contra hc
  push_neg at hc
  have key : ∀ j, ρ (N + j) = ρ N + j := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      have h1 := hc (N + j) (by omega)
      show (if ρ (N + j) ≤ 2 * (N + j) then (N + j + 1) ^ 2 else ρ (N + j) + 1) = _
      rw [if_neg (by omega), ih]; ring
  have := hc (N + ρ N) (by omega)
  rw [key] at this
  omega

noncomputable def π (k : ℕ) : ℝ := (1 / 2 : ℝ) ^ ρ k
noncomputable def w (k : ℕ) : ℝ := (1 / 2 : ℝ) ^ (ρ (k + 1) - ρ k)

lemma w_nonneg (k : ℕ) : 0 ≤ w k := by unfold w; positivity

lemma w_le (k : ℕ) : w k ≤ 1 / 2 := by
  unfold w
  have : 1 ≤ ρ (k + 1) - ρ k := by have := ρ_lt k; omega
  calc (1 / 2 : ℝ) ^ (ρ (k + 1) - ρ k) ≤ (1 / 2 : ℝ) ^ 1 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) this
    _ = 1 / 2 := by norm_num

lemma π_mul_w (k : ℕ) : π k * w k = π (k + 1) := by
  unfold π w
  rw [← pow_add, Nat.add_sub_cancel' (le_of_lt (ρ_lt k))]

lemma π_zero : π 0 = 1 := by simp [π, ρ]

noncomputable def W (x : SeqSpace) : SeqSpace := fun i =>
  if 2 ≤ i ∧ 2 ^ Nat.log 2 i = i then ((w (Nat.log 2 i - 1) : ℝ) : ℂ) * x (i / 2) else 0

lemma W_pow (x : SeqSpace) (k : ℕ) : W x (2 ^ (k + 1)) = (w k : ℂ) * x (2 ^ k) := by
  have h1 : Nat.log 2 (2 ^ (k + 1)) = k + 1 := Nat.log_pow (by norm_num) _
  have h2 : 2 ^ (k + 1) / 2 = 2 ^ k := by rw [pow_succ]; simp
  have h3 : 2 ≤ 2 ^ (k + 1) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  unfold W
  rw [if_pos ⟨h3, by rw [h1]⟩, h1, h2]
  simp

lemma W_other (x : SeqSpace) (i : ℕ) (h : ∀ k, i ≠ 2 ^ (k + 1)) : W x i = 0 := by
  unfold W
  rw [if_neg]
  rintro ⟨h2, hp⟩
  by_cases h0 : Nat.log 2 i = 0
  · rw [h0] at hp; simp at hp; omega
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h0
    exact h k (by rw [← hp, hk])

lemma W_cases (x : SeqSpace) (i : ℕ) :
    W x i = 0 ∨ ∃ k, i = 2 ^ (k + 1) ∧ W x i = (w k : ℂ) * x (2 ^ k) := by
  by_cases h : ∃ k, i = 2 ^ (k + 1)
  · obtain ⟨k, rfl⟩ := h
    exact Or.inr ⟨k, rfl, W_pow x k⟩
  · push_neg at h
    exact Or.inl (W_other x i h)

lemma W_add (x y : SeqSpace) : W (x + y) = W x + W y := by
  funext i; simp only [W, Pi.add_apply]; split_ifs <;> ring

lemma W_smul (a : ℂ) (x : SeqSpace) : W (a • x) = a • W x := by
  funext i; simp only [W, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring

noncomputable def T (x : SeqSpace) : SeqSpace := x - W x

lemma norm_w (k : ℕ) : ‖((w k : ℝ) : ℂ)‖ = w k := by
  rw [Complex.norm_real, Real.norm_of_nonneg (w_nonneg k)]

lemma W_norm_le (x : SeqSpace) (i : ℕ) : ‖W x i‖ ≤ (1 / 2) * ‖x (i / 2)‖ := by
  rcases W_cases x i with h | ⟨k, rfl, h⟩
  · rw [h, norm_zero]; positivity
  · rw [h, norm_mul, norm_w]
    have h2 : 2 ^ (k + 1) / 2 = 2 ^ k := by rw [pow_succ]; simp
    rw [h2]
    exact mul_le_mul_of_nonneg_right (w_le k) (norm_nonneg _)

lemma T_norm_le (x : SeqSpace) (i : ℕ) : ‖T x i‖ ≤ ‖x i‖ + ‖W x i‖ := by
  simp only [T, Pi.sub_apply]; exact norm_sub_le _ _

lemma contRapid : ContinuousOnRapid T := by
  intro p
  refine ⟨2 * p, 2, by norm_num, ?_⟩
  intro x _ C hC hx j
  have h1 : ((j : ℝ) + 1) ^ p * ‖x j‖ ≤ C := by
    have hp : ((j : ℝ) + 1) ^ p ≤ ((j : ℝ) + 1) ^ (2 * p) :=
      pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)]) (by omega)
    calc ((j : ℝ) + 1) ^ p * ‖x j‖ ≤ ((j : ℝ) + 1) ^ (2 * p) * ‖x j‖ :=
          mul_le_mul_of_nonneg_right hp (norm_nonneg _)
      _ ≤ C := hx j
  have h2 : ((j : ℝ) + 1) ^ p * ‖W x j‖ ≤ C := by
    rcases W_cases x j with h | ⟨k, rfl, h⟩
    · rw [h, norm_zero, mul_zero]; exact hC
    · rw [h, norm_mul, norm_w]
      have hk := hx (2 ^ k)
      push_cast at hk ⊢
      have hb : (2 : ℝ) ^ (k + 1) + 1 ≤ ((2 : ℝ) ^ k + 1) ^ 2 := by
        have : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
        rw [pow_succ]; nlinarith
      have hb' : ((2 : ℝ) ^ (k + 1) + 1) ^ p ≤ ((2 : ℝ) ^ k + 1) ^ (2 * p) := by
        rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) hb p
      have hw := w_le k
      have hw0 := w_nonneg k
      calc ((2 : ℝ) ^ (k + 1) + 1) ^ p * (w k * ‖x (2 ^ k)‖)
          ≤ ((2 : ℝ) ^ (k + 1) + 1) ^ p * ‖x (2 ^ k)‖ := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            nlinarith [norm_nonneg (x (2 ^ k))]
        _ ≤ ((2 : ℝ) ^ k + 1) ^ (2 * p) * ‖x (2 ^ k)‖ :=
            mul_le_mul_of_nonneg_right hb' (norm_nonneg _)
        _ ≤ C := hk
  calc ((j : ℝ) + 1) ^ p * ‖T x j‖ ≤ ((j : ℝ) + 1) ^ p * (‖x j‖ + ‖W x j‖) :=
        mul_le_mul_of_nonneg_left (T_norm_le x j) (by positivity)
    _ ≤ 2 * C := by nlinarith

lemma contDual : ContinuousOnDual T := by
  intro p
  refine ⟨p, 2, by norm_num, ?_⟩
  intro x C hC hx j
  have h2 : ‖W x j‖ ≤ C * ((j : ℝ) + 1) ^ p := by
    rcases W_cases x j with h | ⟨k, rfl, h⟩
    · rw [h, norm_zero]; positivity
    · rw [h, norm_mul, norm_w]
      have hk := hx (2 ^ k)
      push_cast at hk ⊢
      have hb : ((2 : ℝ) ^ k + 1) ^ p ≤ ((2 : ℝ) ^ (k + 1) + 1) ^ p := by
        apply pow_le_pow_left₀ (by positivity)
        have : (2 : ℝ) ^ k ≤ 2 ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
        linarith
      have hw := w_le k
      have hw0 := w_nonneg k
      calc w k * ‖x (2 ^ k)‖ ≤ ‖x (2 ^ k)‖ := by nlinarith [norm_nonneg (x (2 ^ k))]
        _ ≤ C * ((2 : ℝ) ^ k + 1) ^ p := hk
        _ ≤ C * ((2 : ℝ) ^ (k + 1) + 1) ^ p := mul_le_mul_of_nonneg_left hb hC
  calc ‖T x j‖ ≤ ‖x j‖ + ‖W x j‖ := T_norm_le x j
    _ ≤ 2 * C * ((j : ℝ) + 1) ^ p := by have := hx j; linarith

lemma linT : LinearOnDual T := by
  refine ⟨fun x y _ _ => ?_, fun a x _ => ?_⟩
  · simp only [T, W_add]; abel
  · simp only [T, W_smul, smul_sub]

lemma sum_div2 (f : ℕ → ℝ) (N : ℕ) :
    ∑ i ∈ Finset.range (2 * N), f (i / 2) = 2 * ∑ j ∈ Finset.range N, f j := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ]
    have h1 : (2 * N + 1) / 2 = N := by omega
    have h2 : 2 * N / 2 = N := by omega
    rw [h1, h2]; ring

lemma W_sq_sum (x : HilbertSeq) (s : Finset ℕ) :
    ∑ i ∈ s, ‖W (⇑x) i‖ ^ 2 ≤ (1 / 2) * ‖x‖ ^ 2 := by
  set N := s.sup id + 1
  have hs : s ⊆ Finset.range (2 * N) := by
    intro i hi
    have : i ≤ s.sup id := Finset.le_sup (f := id) hi
    simp only [Finset.mem_range]; omega
  have hx : ∑ j ∈ Finset.range N, ‖x j‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    have := lp.sum_rpow_le_norm_rpow (p := 2) (by norm_num) x (Finset.range N)
    simpa [Real.rpow_two] using this
  calc ∑ i ∈ s, ‖W (⇑x) i‖ ^ 2 ≤ ∑ i ∈ Finset.range (2 * N), ‖W (⇑x) i‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)
    _ ≤ ∑ i ∈ Finset.range (2 * N), (1 / 4) * ‖x (i / 2)‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        have := W_norm_le (⇑x) i
        have h0 := norm_nonneg (W (⇑x) i)
        nlinarith
    _ = (1 / 2) * ∑ j ∈ Finset.range N, ‖x j‖ ^ 2 := by
        rw [sum_div2 (fun j => (1 / 4) * ‖x j‖ ^ 2) N, ← Finset.mul_sum]; ring
    _ ≤ (1 / 2) * ‖x‖ ^ 2 := by linarith

lemma memW (x : HilbertSeq) : Memℓp (W ⇑x) 2 := by
  apply memℓp_gen' (C := (1 / 2) * ‖x‖ ^ 2)
  intro s
  simpa [Real.rpow_two] using W_sq_sum x s

noncomputable def Wl (x : HilbertSeq) : HilbertSeq := ⟨W ⇑x, memW x⟩

lemma Wl_coe (x : HilbertSeq) : ⇑(Wl x) = W ⇑x := rfl

lemma Wl_norm (x : HilbertSeq) : ‖Wl x‖ ≤ (3 / 4) * ‖x‖ := by
  apply lp.norm_le_of_forall_sum_le (p := 2) (by norm_num) (by positivity)
  intro s
  have := W_sq_sum x s
  have h0 : 0 ≤ ‖x‖ ^ 2 := by positivity
  rw [Wl_coe]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  nlinarith

noncomputable def Wlin : HilbertSeq →ₗ[ℂ] HilbertSeq where
  toFun := Wl
  map_add' x y := by
    apply lp.ext
    rw [Wl_coe, lp.coeFn_add, lp.coeFn_add, W_add]; rfl
  map_smul' a x := by
    apply lp.ext
    rw [Wl_coe, lp.coeFn_smul, lp.coeFn_smul, W_smul]; rfl

noncomputable def Wop : HilbertSeq →L[ℂ] HilbertSeq := Wlin.mkContinuous (3 / 4) Wl_norm

lemma Wop_norm : ‖Wop‖ < 1 := by
  have : ‖Wop‖ ≤ 3 / 4 := LinearMap.mkContinuous_norm_le _ (by norm_num) _
  linarith

lemma isoT : IsoOnHilbert T := by
  refine ⟨1 - Wop, ?_, ?_⟩
  · have := (Units.oneSub Wop Wop_norm).isUnit
    rwa [Units.val_oneSub] at this
  · intro x
    funext i
    simp only [T, Pi.sub_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply,
      lp.coeFn_sub]
    rfl

lemma e_apply (j i : ℕ) : e j i = if i = j then 1 else 0 := rfl

lemma W_e_pow (k : ℕ) : W (e (2 ^ k)) = ((w k : ℝ) : ℂ) • e (2 ^ (k + 1)) := by
  funext i
  by_cases h : ∃ m, i = 2 ^ (m + 1)
  · obtain ⟨m, rfl⟩ := h
    rw [W_pow, Pi.smul_apply, e_apply, e_apply, smul_eq_mul]
    by_cases hmk : m = k
    · subst hmk; simp
    · have h1 : 2 ^ m ≠ 2 ^ k := fun h => hmk (Nat.pow_right_injective le_rfl h)
      have h2 : 2 ^ (m + 1) ≠ 2 ^ (k + 1) := fun h => hmk (by
        have := Nat.pow_right_injective le_rfl h; omega)
      simp [h1, h2]
  · push_neg at h
    rw [W_other _ _ h, Pi.smul_apply, e_apply, if_neg (h k)]; simp

lemma T_e_pow (k : ℕ) : T (e (2 ^ k)) = e (2 ^ k) - ((w k : ℝ) : ℂ) • e (2 ^ (k + 1)) := by
  rw [T, W_e_pow]

lemma W_at_one (y : SeqSpace) : W y 1 = 0 := by
  apply W_other
  intro k h
  have : 2 ≤ 2 ^ (k + 1) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

lemma S_at_one (a : SeqSpace) (m : ℕ) :
    (∑ j ∈ Finset.range m, a j • T (e j)) 1 = if 1 < m then a 1 else 0 := by
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, T, Pi.sub_apply, W_at_one, sub_zero, e_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  simp [Finset.mem_range]

lemma S_at_pow (a : SeqSpace) (m k : ℕ) :
    (∑ j ∈ Finset.range m, a j • T (e j)) (2 ^ (k + 1)) =
      (if 2 ^ (k + 1) < m then a (2 ^ (k + 1)) else 0) -
        (w k : ℂ) * (if 2 ^ k < m then a (2 ^ k) else 0) := by
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, T, Pi.sub_apply, W_pow, e_apply, smul_eq_mul, mul_sub]
  rw [Finset.sum_sub_distrib]
  simp only [mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq, Finset.sum_ite_eq]
  simp only [Finset.mem_range]
  split_ifs <;> ring

lemma eq_of_small {z : ℂ} (h : ∀ ε : ℝ, 0 < ε → ‖z‖ ≤ ε) : z = 0 := by
  by_contra hz
  have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have := h (‖z‖ / 2) (by linarith)
  linarith

lemma two_pow_ne_one (k : ℕ) : 2 ^ (k + 1) ≠ 1 := by
  have : 2 ≤ 2 ^ (k + 1) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

lemma rapid_e1 : Rapid (e 1) := by
  intro p
  refine ⟨2 ^ p, fun j => ?_⟩
  rw [e_apply]
  split_ifs with h
  · subst h; norm_num
  · simp

lemma span_approx (p : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ n, ((2 : ℝ) ^ (n + 1) + 1) ^ p * π (n + 1) ≤ ε := by
  obtain ⟨n0, hn0⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨k, hk, hρ⟩ := trigger (p + n0 + 1)
  refine ⟨k, ?_⟩
  unfold π
  rw [ρ_trig hρ]
  have hA : (k + 2) * p + n0 ≤ (k + 1) ^ 2 := by nlinarith
  have hb : (2 : ℝ) ^ (k + 1) + 1 ≤ 2 ^ (k + 2) := by
    have : (1 : ℝ) ≤ 2 ^ (k + 1) := one_le_pow₀ (by norm_num)
    rw [pow_succ 2 (k + 1)]; linarith
  have hb' : ((2 : ℝ) ^ (k + 1) + 1) ^ p ≤ 2 ^ ((k + 2) * p) := by
    rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) hb p
  have hc : (1 / 2 : ℝ) ^ ((k + 1) ^ 2) ≤ (1 / 2 : ℝ) ^ ((k + 2) * p) * (1 / 2) ^ n0 := by
    rw [← pow_add]; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hA
  have hd : (2 : ℝ) ^ ((k + 2) * p) * (1 / 2 : ℝ) ^ ((k + 2) * p) = 1 := by
    rw [← mul_pow]; norm_num
  calc ((2 : ℝ) ^ (k + 1) + 1) ^ p * (1 / 2) ^ ((k + 1) ^ 2)
      ≤ 2 ^ ((k + 2) * p) * ((1 / 2 : ℝ) ^ ((k + 2) * p) * (1 / 2) ^ n0) := by
        apply mul_le_mul hb' hc (by positivity) (by positivity)
    _ = (1 / 2) ^ n0 := by rw [← mul_assoc, hd, one_mul]
    _ ≤ ε := le_of_lt hn0

lemma e1_in_span : InClosedSpan (fun j => T (e j)) (e 1) := by
  refine ⟨rapid_e1, fun p ε hε => ?_⟩
  obtain ⟨n, hn⟩ := span_approx p ε hε
  set f : ℕ → SeqSpace := fun k => ((π k : ℝ) : ℂ) • e (2 ^ k) with hf
  refine ⟨∑ k ∈ Finset.range (n + 1), ((π k : ℝ) : ℂ) • T (e (2 ^ k)), ?_, ?_⟩
  · apply Submodule.sum_mem
    intro k _
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨2 ^ k, rfl⟩)
  · have hz : ∑ k ∈ Finset.range (n + 1), ((π k : ℝ) : ℂ) • T (e (2 ^ k)) =
        f 0 - f (n + 1) := by
      rw [← Finset.sum_range_sub']
      apply Finset.sum_congr rfl
      intro k _
      rw [T_e_pow, smul_sub, smul_smul, ← Complex.ofReal_mul, π_mul_w]
    rw [hz]
    have hf0 : f 0 = e 1 := by simp [hf, π_zero]
    rw [hf0, sub_sub_cancel]
    intro j
    simp only [hf, Pi.smul_apply, e_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    split_ifs with h
    · subst h
      rw [Complex.norm_real, Real.norm_of_nonneg (by unfold π; positivity)]
      push_cast
      exact hn
    · simp; exact hε.le

theorem disproof_aux : ¬ Basic (fun j => T (e j)) := by
  rintro ⟨_, hB⟩
  obtain ⟨a, ha, _⟩ := hB (e 1) e1_in_span
  -- coefficient at 1
  have ha1 : a 1 = 1 := by
    have : 1 - a 1 = 0 := by
      apply eq_of_small
      intro ε hε
      obtain ⟨N, hN⟩ := ha 0 ε hε
      have := hN (max N 2) (le_max_left _ _) 1
      rw [Pi.sub_apply, S_at_one, if_pos (by omega), e_apply, if_pos rfl] at this
      simpa using this
    linear_combination -this
  have hstep : ∀ k, a (2 ^ (k + 1)) = (w k : ℂ) * a (2 ^ k) := by
    intro k
    have : -(a (2 ^ (k + 1)) - (w k : ℂ) * a (2 ^ k)) = 0 := by
      apply eq_of_small
      intro ε hε
      obtain ⟨N, hN⟩ := ha 0 ε hε
      have := hN (max N (2 ^ (k + 1) + 1)) (le_max_left _ _) (2 ^ (k + 1))
      have hlt1 : 2 ^ (k + 1) < max N (2 ^ (k + 1) + 1) := by omega
      have hlt2 : 2 ^ k < max N (2 ^ (k + 1) + 1) := by
        have : 2 ^ k < 2 ^ (k + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
        omega
      rw [Pi.sub_apply, S_at_pow, if_pos hlt1, if_pos hlt2, e_apply,
        if_neg (two_pow_ne_one k)] at this
      simpa using this
    linear_combination -this
  have hcoef : ∀ k, a (2 ^ k) = ((π k : ℝ) : ℂ) := by
    intro k
    induction k with
    | zero => simp [ha1, π_zero]
    | succ k ih => rw [hstep, ih, ← Complex.ofReal_mul, mul_comm, π_mul_w]
  obtain ⟨N, hN⟩ := ha 2 (1 / 2) (by norm_num)
  obtain ⟨k, hk, hρ⟩ := trigger (N + 1)
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hm : N ≤ 2 ^ k' + 1 := by
    have : k' < 2 ^ k' := Nat.lt_two_pow_self
    omega
  have := hN (2 ^ k' + 1) hm (2 ^ (k' + 1))
  have hlt1 : ¬ 2 ^ (k' + 1) < 2 ^ k' + 1 := by
    have : 1 ≤ 2 ^ k' := Nat.one_le_two_pow
    rw [pow_succ]; omega
  rw [Pi.sub_apply, S_at_pow, if_neg hlt1, if_pos (by omega), e_apply,
    if_neg (two_pow_ne_one k'), hcoef, ← Complex.ofReal_mul, mul_comm (w k') (π k'),
    π_mul_w] at this
  simp only [zero_sub, sub_neg_eq_add, zero_add, Complex.norm_real] at this
  rw [Real.norm_of_nonneg (by unfold π; positivity)] at this
  push_cast at this
  have hπ : (1 / 4 : ℝ) ^ (k' + 1) ≤ π (k' + 1) := by
    unfold π
    have : (1 / 4 : ℝ) ^ (k' + 1) = (1 / 2) ^ (2 * (k' + 1)) := by
      rw [pow_mul]; norm_num
    rw [this]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hρ
  have h4 : (4 : ℝ) ^ (k' + 1) ≤ ((2 : ℝ) ^ (k' + 1) + 1) ^ 2 := by
    have : (4 : ℝ) ^ (k' + 1) = ((2 : ℝ) ^ (k' + 1)) ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [this]
    have : (0 : ℝ) ≤ 2 ^ (k' + 1) := by positivity
    nlinarith
  have h5 : (4 : ℝ) ^ (k' + 1) * (1 / 4) ^ (k' + 1) = 1 := by
    rw [← mul_pow]; norm_num
  have h6 : (0 : ℝ) ≤ (1 / 4) ^ (k' + 1) := by positivity
  nlinarith [mul_le_mul h4 hπ h6 (by positivity)]

end CE

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_234932_c2.main) := by
  intro h
  exact CE.disproof_aux (h CE.T CE.linT CE.contRapid CE.contDual CE.isoT)
