import OMAStatements.S_mse_2003625
import Mathlib
open Finset Real Nat

/-
Adapted from the formal proof by @Genbox (PR #44144), using the statement
formalized by @marcusbuffett (PR #42997).
Cubic-threshold construction and proof simplifications contributed by @rebelosa
with Codex. Direct harmonic estimate via the maximal active index by @sashaMSU.
The original contributors retain credit for their work.
-/
open Filter Asymptotics

namespace Construction
noncomputable def threshold (j : ℕ) : ℕ := 2 ^ ((j + 1) ^ 3)
noncomputable def step (j : ℕ) (x : ℝ) : ℝ :=
  if (threshold j : ℝ) ≤ x then ((j + 1 : ℕ) * threshold j : ℕ) else 0
noncomputable def perturbation (x : ℝ) : ℝ :=
  ∑ j ∈ range (⌊x⌋₊ + 1), step j x
noncomputable def g (x : ℝ) : ℝ := x + perturbation x

lemma step_nonneg (j : ℕ) (x : ℝ) : 0 ≤ step j x := by
  unfold step
  split <;> positivity

lemma step_monotone (j : ℕ) : Monotone (step j) := by
  intro x y hxy
  unfold step
  split_ifs <;> first | exact le_rfl | positivity | linarith

lemma perturbation_monotone : Monotone perturbation := by
  intro x y hxy
  unfold perturbation
  calc
    _ ≤ ∑ j ∈ range (⌊x⌋₊ + 1), step j y :=
      sum_le_sum (fun j _ => step_monotone j hxy)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.add_le_add_right (Nat.floor_mono hxy) 1))
      (fun j _ _ => step_nonneg j y)

lemma g_strictMono : StrictMono g :=
  strictMono_id.add_monotone perturbation_monotone

lemma threshold_gt (j : ℕ) : j < threshold j := by
  have h : j ≤ (j + 1) ^ 3 :=
    (le_succ j).trans (le_self_pow (by omega) (by decide))
  exact Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide) h)

lemma spike_lower (j : ℕ) :
    ((j + 1 : ℕ) : ℝ) * (threshold j : ℝ) ≤ perturbation (threshold j : ℝ) := by
  have hj : j ∈ range (threshold j + 1) := mem_range.mpr (by have := threshold_gt j; omega)
  simpa [perturbation, step] using single_le_sum (fun k _ => step_nonneg k (threshold j)) hj

lemma not_bigO : ¬ g =O[atTop] (fun x : ℝ => x) := by
  intro hg
  obtain ⟨C, hC⟩ := isBigO_iff.mp hg
  obtain ⟨b, hb⟩ := eventually_atTop.mp hC
  obtain ⟨j, hj⟩ := exists_nat_gt (max b C)
  obtain ⟨hjb, hjC⟩ := max_lt_iff.mp hj
  have hx0 : (0 : ℝ) < threshold j := by dsimp [threshold]; positivity
  have hjx : (j : ℝ) < threshold j := by exact_mod_cast threshold_gt j
  have hbound := hb (threshold j : ℝ) (le_of_lt (lt_trans hjb hjx))
  simp only [norm_eq_abs, abs_of_pos hx0] at hbound
  have hupper := (le_abs_self (g (threshold j : ℝ))).trans hbound
  have hspike := spike_lower j
  dsimp [g] at hupper
  push_cast at hspike
  nlinarith [mul_pos (sub_pos.mpr hjC) hx0]

lemma idx_succ (x : ℝ) (hx : 0 ≤ x) :
    OMA.S_mse_2003625.idx (fun n => n + 1) x = range ⌊x⌋₊ := by
  ext n
  simp only [OMA.S_mse_2003625.idx, mem_filter, mem_range]
  rw [← le_floor_iff hx]
  omega

lemma one_step_sum_bound (x : ℝ) (hx : 0 ≤ x) (j : ℕ) :
    (∑ n ∈ range ⌊x⌋₊, step j (x / (n + 1 : ℕ))) ≤ x * (j + 1) := by
  let t : ℝ := threshold j
  have ht : 0 < t := by dsimp [t, threshold]; positivity
  let F := (range ⌊x⌋₊).filter (fun n => t ≤ x / (n + 1 : ℕ))
  have hsub : F ⊆ range ⌊x / t⌋₊ := by
    intro n hn
    apply mem_range.mpr
    apply Nat.le_floor
    rw [le_div_iff₀ ht, mul_comm, ← le_div_iff₀ (by positivity : (0 : ℝ) < (n + 1 : ℕ))]
    exact (mem_filter.mp hn).2
  have hcard : F.card ≤ ⌊x / t⌋₊ := by simpa using card_le_card hsub
  have hcount : (F.card : ℝ) ≤ x / t :=
    (cast_le.mpr hcard).trans (floor_le (div_nonneg hx ht.le))
  calc
    _ = (F.card : ℝ) * t * (j + 1) := by
      simp [step, F, t, sum_ite, cast_mul, mul_comm, mul_left_comm, mul_assoc]
    _ ≤ x * (j + 1) := mul_le_mul_of_nonneg_right
      ((le_div_iff₀ ht).mp hcount) (by positivity)

noncomputable def H (x : ℝ) : ℝ :=
  ∑ n ∈ range ⌊x⌋₊, (1 : ℝ) / (n + 1 : ℕ)

noncomputable def error (x : ℝ) : ℝ :=
  ∑ n ∈ range ⌊x⌋₊, perturbation (x / (n + 1 : ℕ))

lemma error_littleO : error =o[atTop] (fun x => x * H x) := by
  apply isLittleO_iff.mpr
  intro ε hε
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨K,hK⟩ := exists_nat_gt (1 / (ε * Real.log 2))
  filter_upwards [eventually_ge_atTop (threshold K : ℝ)] with x hx
  have hx0 : 0 ≤ x := le_trans (by positivity) hx
  let A := (range (⌊x⌋₊+1)).filter fun j => (threshold j : ℝ) ≤ x
  have hKmem : K ∈ A := mem_filter.mpr
    ⟨mem_range.mpr (Nat.lt_succ_of_le ((threshold_gt K).le.trans (Nat.le_floor hx))),hx⟩
  let m := A.max' ⟨K,hKmem⟩
  have hkm : K ≤ m := le_max' A K hKmem
  have hm := (mem_filter.mp (A.max'_mem ⟨K,hKmem⟩)).2
  have hscale : 1 ≤ ((m : ℝ)+1) * (ε * Real.log 2) :=
    ((div_lt_iff₀ (mul_pos hε hl)).mp hK).le.trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ_of_le hkm) (by positivity))
  have hlog : ((m : ℝ)+1)^3 * Real.log 2 ≤ H x := by
    refine le_trans ?_ (show Real.log x ≤ H x by
      simpa [H, harmonic, one_div] using log_le_harmonic_floor x hx0)
    simpa [threshold, Real.log_pow, m] using
      log_le_log (by unfold threshold; positivity : (0 : ℝ) < threshold m) hm
  have h : 0 ≤ error x := sum_nonneg fun n _ => sum_nonneg fun j _ => step_nonneg j _
  rw [norm_eq_abs, abs_of_nonneg h, norm_eq_abs]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_abs_self _) hε.le)
  calc
    error x ≤ ∑ n ∈ range ⌊x⌋₊, ∑ j ∈ range (m+1), step j (x / (n+1 : ℕ)) := by
      refine sum_le_sum fun n _ => ?_
      let y := x / (n+1 : ℕ)
      have hy : y ≤ x := div_le_self hx0 (by exact_mod_cast Nat.le_add_left 1 n)
      let B := (range (⌊y⌋₊+1)).filter fun j => (threshold j : ℝ) ≤ y
      have hb : B ⊆ range (m+1) := by
        intro j hj
        obtain ⟨a,b⟩ := mem_filter.mp hj
        exact mem_range.mpr (Nat.lt_succ_of_le (le_max' A j (mem_filter.mpr
          ⟨range_mono (Nat.succ_le_succ (Nat.floor_mono hy)) a,b.trans hy⟩)))
      calc
        perturbation y = ∑ j ∈ B, step j y := by
          unfold B perturbation
          rw [sum_filter]
          refine sum_congr rfl fun j _ => ?_
          unfold step
          split_ifs <;> rfl
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg hb (fun _ _ _ => step_nonneg _ _)
    _ ≤ ∑ _j ∈ range (m+1), x * (m+1 : ℝ) := by
      rw [sum_comm]
      exact sum_le_sum fun j hj => (one_step_sum_bound x hx0 j).trans
        (mul_le_mul_of_nonneg_left (by exact_mod_cast mem_range.mp hj) hx0)
    _ ≤ ε * (x * H x) := by
      rw [sum_const, card_range, nsmul_eq_mul]
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left hscale (by positivity : 0 ≤ x*((m:ℝ)+1)^2),
        mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ x*ε)]

lemma sum_equivalent :
    ((fun x : ℝ => ∑ n ∈ OMA.S_mse_2003625.idx (fun n => n + 1) x, g (x / ((n + 1 : ℕ) : ℝ))) ~[atTop]
      (fun x : ℝ => x * ∑ n ∈ OMA.S_mse_2003625.idx (fun n => n + 1) x, 1 / ((n + 1 : ℕ) : ℝ))) := by
  have he : (fun x : ℝ => x * H x + error x) ~[atTop] (fun x => x * H x) :=
    (Asymptotics.IsEquivalent.refl).add_isLittleO error_littleO
  apply (he.congr_left ?_).congr_right ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    rw [idx_succ x hx]
    simp [g, H, error, sum_add_distrib, Finset.mul_sum, div_eq_mul_inv]
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    rw [idx_succ x hx]
    rfl

end Construction

theorem OMA.disproof : ¬ (type_of% @OMA.S_mse_2003625.main) := by
  intro h
  have hbad := h (fun n => n + 1) (by intro a b hab; exact Nat.add_lt_add_right hab 1) (by omega) Construction.g Construction.g_strictMono Construction.sum_equivalent
  exact Construction.not_bigO hbad


