import OMAStatements.S_oeis_a175368_c2

namespace OMA.S_oeis_a175368_c2

open Filter Finset PowerSeries
open scoped PowerSeries.WithPiTopology Topology

private lemma cube_bound (n : ℕ) : n ≤ n ^ 3 :=
  Nat.le_self_pow (by decide) n

private lemma in_square (p : ℤ × ℤ) (n : ℕ) (h : pairWeight p ≤ n) :
    p ∈ square n := by
  have h₁ := cube_bound p.1.natAbs
  have h₂ := cube_bound p.2.natAbs
  unfold pairWeight at h
  simp only [square, mem_product, mem_Icc]
  omega

private lemma mem_solutions (n : ℕ) (p : (ℤ × ℤ) × (ℤ × ℤ)) :
    p ∈ solutions n ↔ weight p = n := by
  rw [solutions, mem_filter, mem_product]
  refine ⟨And.right, fun h => ⟨⟨in_square _ _ ?_, in_square _ _ ?_⟩, h⟩⟩ <;>
    unfold weight at h <;> omega

private lemma signed_sum {R : Type*} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] {x t : R}
    (h : HasSum (fun j : ℕ => x ^ ((j + 1) ^ 3)) t) :
    HasSum (fun i : ℤ => x ^ (i.natAbs ^ 3)) (1 + 2 * t) := by
  have h₀ := (hasSum_nat_add_iff (f := fun j : ℕ => x ^ (j ^ 3)) 1).mp h
  rw [show 1 + 2 * t = (t + 1) + t by ring]
  apply HasSum.of_nat_of_neg_add_one
  · simpa using h₀
  · simpa only [Int.natAbs_neg, ← Nat.cast_add_one, Int.natAbs_natCast] using h

/-- 固定次数后，只有该次数的有限个原像对系数有贡献。 -/
private lemma monomial_sum {ι : Type*} (d : ι → ℕ) (F : ℕ → Finset ι)
    (hf : ∀ n i, i ∈ F n ↔ d i = n) :
    HasSum (fun i => (X : PowerSeries ℚ) ^ d i)
      (PowerSeries.mk fun n => ((F n).card : ℚ)) := by
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]
  intro n
  simp only [coeff_mk, coeff_X_pow]
  have h : (∑ i ∈ F n, if n = d i then (1 : ℚ) else 0) = ((F n).card : ℚ) := by
    calc
      _ = ∑ _i ∈ F n, (1 : ℚ) := sum_congr rfl fun i hi => if_pos ((hf n i).mp hi).symm
      _ = _ := by simp
  rw [← h]
  exact hasSum_sum_of_ne_finset_zero fun i hi => if_neg fun e => hi ((hf n i).mpr e.symm)

private lemma sparse {x : ℂ} (hx : ‖x‖ < 1) :
    Summable (fun j : ℕ => x ^ ((j + 1) ^ 3)) := by
  have hi : Function.Injective (fun j : ℕ => (j + 1) ^ 3) := by
    intro i j e
    exact Nat.add_right_cancel (Nat.pow_left_injective (by decide : 3 ≠ 0) e)
  exact (summable_geometric_of_norm_lt_one hx).comp_injective hi

private lemma formal_identity :
    ∃ T : PowerSeries ℚ,
      HasSum (fun j : ℕ => (X : PowerSeries ℚ) ^ ((j + 1) ^ 3)) T ∧
      PowerSeries.mk (fun n => (a n : ℚ)) = (1 + 2 * T) ^ 4 := by
  have ht := monomial_sum (fun j : ℕ => (j + 1) ^ 3)
    (fun n => (range n).filter fun j => (j + 1) ^ 3 = n) (by
      intro n j
      simp only [mem_filter, mem_range]
      exact ⟨And.right, fun e => ⟨by have := cube_bound (j + 1); omega, e⟩⟩)
  refine ⟨_, ht, ?_⟩
  have h₁ := signed_sum ht
  have h₂ := monomial_sum pairWeight
    (fun n => (square n).filter fun p => pairWeight p = n) (by
      intro n p
      rw [mem_filter]
      exact ⟨And.right, fun e => ⟨in_square p n e.le, e⟩⟩)
  have h₄ := monomial_sum weight solutions mem_solutions
  simp only [weight, pow_add] at h₄
  have e₄ := h₂.mul_eq h₂ h₄
  simp only [pairWeight, pow_add] at h₂ e₄
  have e₂ := h₁.mul_eq h₁ h₂
  unfold a
  rw [← e₄, ← e₂]
  ring

private lemma fiber_sum (z : ℂ) (n : ℕ) :
    (∑' p : weight ⁻¹' ({n} : Set ℕ), z ^ weight p.val) = (a n : ℂ) * z ^ n := by
  have he : weight ⁻¹' ({n} : Set ℕ) = (solutions n : Set _) := by
    ext p
    exact (mem_solutions n p).symm
  rw [he, Finset.tsum_subtype' (solutions n) (fun p => z ^ weight p)]
  calc
    _ = ∑ _p ∈ solutions n, z ^ n := sum_congr rfl fun p hp =>
      congrArg (fun k : ℕ => z ^ k) ((mem_solutions n p).mp hp)
    _ = _ := by simp [a]

private lemma square_sum {ι : Type} {f : ι → ℂ} {t : ℂ} (h : HasSum f t) :
    HasSum (fun p : ι × ι => f p.1 * f p.2) (t * t) :=
  h.mul h (summable_mul_of_summable_norm (f := f) (g := f) h.summable.norm h.summable.norm)

private lemma analytic_sum {z s : ℂ}
    (hs : HasSum (fun j : ℕ => z ^ ((j + 1) ^ 3)) s) :
    HasSum (fun n : ℕ => (a n : ℂ) * z ^ n) ((1 + 2 * s) ^ 4) := by
  have h₁ := signed_sum hs
  have h₄ := square_sum (square_sum h₁)
  have h : HasSum (fun p => z ^ weight p) ((1 + 2 * s) ^ 4) := by
    rw [show (1 + 2 * s) ^ 4 = (1 + 2 * s) * (1 + 2 * s) *
      ((1 + 2 * s) * (1 + 2 * s)) by ring]
    simp only [weight, pairWeight, pow_add]
    exact h₄
  -- 绝对收敛允许将四元组按立方和重新分组。
  have hf := h.tsum_fiberwise weight
  simp_rw [fiber_sum] at hf
  exact hf

private lemma inside_disk {z w : ℂ}
    (h : Tendsto (fun N => ∑ n ∈ range N, (a n : ℂ) * z ^ n) atTop (𝓝 w)) : ‖z‖ < 1 := by
  by_contra! hz
  have hzero : Tendsto (fun n : ℕ => (a n : ℂ) * z ^ n) atTop (𝓝 0) := by
    simpa only [Function.comp_def, sum_range_succ, add_sub_cancel_left, sub_self] using
      (h.comp (tendsto_add_atTop_nat 1)).sub h
  have ht := hzero.norm
  rw [norm_zero] at ht
  obtain ⟨k, hk⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds zero_lt_one))
  -- 每个立方数都有一个坐标轴上的解，故圆上及圆外的通项不趋于零。
  have hpos : 1 ≤ a (k ^ 3) := by
    apply Finset.card_pos.mpr
    refine ⟨(((k : ℤ), 0), (0, 0)), (mem_solutions _ _).mpr ?_⟩
    simp [weight, pairWeight]
  have hlt := hk (k ^ 3) (cube_bound k)
  rw [norm_mul, norm_pow, Complex.norm_natCast] at hlt
  exact (not_lt_of_ge (one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr hpos)
    (one_le_pow₀ hz))) hlt

end OMA.S_oeis_a175368_c2

open OMA.S_oeis_a175368_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a175368_c2.main := by
  refine ⟨formal_identity, ?_⟩
  intro z
  constructor
  · intro hz
    have hs := (sparse hz).hasSum
    exact ⟨_, hs, analytic_sum hs⟩
  · rintro hz ⟨w, hw⟩
    exact (not_lt_of_ge hz) (inside_disk hw)
