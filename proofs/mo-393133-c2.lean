import OMAStatements.S_mo_393133_c2
import Mathlib

open Metric OMA.S_mo_393133_c2

namespace W4_mo_393133

/-- One half of `D_α`: `sup_{b ∈ B} d_A(b)^α = (max_{b ∈ B} d_A(b))^α`, bounded by `D(A,B)^α`. -/
theorem half_le {X : Type} [MetricSpace X] [CompactSpace X] {α : ℝ} (hα : 0 < α)
    {A B : Set X} (hA : A.Nonempty) (hB : B.Nonempty) :
    (⨆ b : B, infDist (b : X) A ^ α) ≤ hausdorffDist A B ^ α := by
  have : Nonempty B := hB.to_subtype
  have fin : hausdorffEDist B A ≠ ⊤ :=
    hausdorffEDist_ne_top_of_nonempty_of_bounded hB hA isBounded_of_compactSpace
      isBounded_of_compactSpace
  refine ciSup_le fun b => Real.rpow_le_rpow infDist_nonneg ?_ hα.le
  rw [hausdorffDist_comm]
  exact infDist_le_hausdorffDist_of_mem b.2 fin

theorem bdd_half {X : Type} [MetricSpace X] [CompactSpace X] {α : ℝ} (hα : 0 < α)
    {A B : Set X} (hA : A.Nonempty) :
    BddAbove (Set.range fun b : B => infDist (b : X) A ^ α) := by
  rcases B.eq_empty_or_nonempty with rfl | hB
  · exact ⟨0, by rintro _ ⟨⟨b, hb⟩, -⟩; exact absurd hb (Set.notMem_empty b)⟩
  have : Nonempty B := hB.to_subtype
  have fin : hausdorffEDist B A ≠ ⊤ :=
    hausdorffEDist_ne_top_of_nonempty_of_bounded hB hA isBounded_of_compactSpace
      isBounded_of_compactSpace
  refine ⟨hausdorffDist A B ^ α, ?_⟩
  rintro _ ⟨b, rfl⟩
  refine Real.rpow_le_rpow infDist_nonneg ?_ hα.le
  rw [hausdorffDist_comm]
  exact infDist_le_hausdorffDist_of_mem b.2 fin

/-- `D_α(A,B) = D(A,B)^α` for nonempty closed sets of a compact space. -/
theorem snowD_eq {X : Type} [MetricSpace X] [CompactSpace X] {α : ℝ} (hα : 0 < α)
    {A B : Set X} (hAc : IsClosed A) (hBc : IsClosed B) (hA : A.Nonempty) (hB : B.Nonempty) :
    snowD α A B = hausdorffDist A B ^ α := by
  refine le_antisymm (max_le (half_le hα hA hB) ?_) ?_
  · rw [hausdorffDist_comm]; exact half_le hα hB hA
  obtain ⟨b₀, hb₀, hbmax⟩ :=
    hBc.isCompact.exists_isMaxOn hB (continuous_infDist_pt (s := A)).continuousOn
  obtain ⟨a₀, ha₀, hamax⟩ :=
    hAc.isCompact.exists_isMaxOn hA (continuous_infDist_pt (s := B)).continuousOn
  have hM : hausdorffDist A B ≤ max (infDist b₀ A) (infDist a₀ B) :=
    hausdorffDist_le_of_infDist (le_max_of_le_left infDist_nonneg)
      (fun x hx => le_max_of_le_right (hamax hx)) (fun x hx => le_max_of_le_left (hbmax hx))
  have h1 : infDist b₀ A ^ α ≤ ⨆ b : B, infDist (b : X) A ^ α :=
    le_ciSup (f := fun b : B => infDist (b : X) A ^ α) (bdd_half hα hA) ⟨b₀, hb₀⟩
  have h2 : infDist a₀ B ^ α ≤ ⨆ a : A, infDist (a : X) B ^ α :=
    le_ciSup (f := fun a : A => infDist (a : X) B ^ α) (bdd_half hα hB) ⟨a₀, ha₀⟩
  calc hausdorffDist A B ^ α ≤ max (infDist b₀ A) (infDist a₀ B) ^ α :=
        Real.rpow_le_rpow hausdorffDist_nonneg hM hα.le
    _ ≤ snowD α A B := by
        rcases le_total (infDist b₀ A) (infDist a₀ B) with h | h
        · rw [max_eq_right h]; exact le_max_of_le_right h2
        · rw [max_eq_left h]; exact le_max_of_le_left h1

theorem snowD_singleton {α : ℝ} (x y : Set.Icc (0 : ℝ) 2) :
    snowD α {x} {y} = dist x y ^ α := by
  unfold snowD
  rw [ciSup_unique, ciSup_unique]
  simp [infDist_singleton, dist_comm]

end W4_mo_393133

open W4_mo_393133

theorem OMA.solution : type_of% @OMA.S_mo_393133_c2.main := by
  refine ⟨?_, ?_⟩
  · intro X _ _ α hα hα1 A B C hA hB hC hAn hBn hCn
    rw [snowD_eq hα hA hC hAn hCn, snowD_eq hα hA hB hAn hBn, snowD_eq hα hB hC hBn hCn]
    have fin : hausdorffEDist A B ≠ ⊤ :=
      hausdorffEDist_ne_top_of_nonempty_of_bounded hAn hBn isBounded_of_compactSpace
        isBounded_of_compactSpace
    calc hausdorffDist A C ^ α ≤ (hausdorffDist A B + hausdorffDist B C) ^ α :=
          Real.rpow_le_rpow hausdorffDist_nonneg (hausdorffDist_triangle fin) hα.le
      _ ≤ hausdorffDist A B ^ α + hausdorffDist B C ^ α :=
          Real.rpow_add_le_add_rpow hausdorffDist_nonneg hausdorffDist_nonneg hα.le hα1
  · intro α hα
    let p0 : Set.Icc (0 : ℝ) 2 := ⟨0, by norm_num, by norm_num⟩
    let p1 : Set.Icc (0 : ℝ) 2 := ⟨1, by norm_num, by norm_num⟩
    let p2 : Set.Icc (0 : ℝ) 2 := ⟨2, by norm_num, by norm_num⟩
    refine ⟨{p0}, {p1}, {p2}, isClosed_singleton, isClosed_singleton, isClosed_singleton,
      Set.singleton_nonempty _, Set.singleton_nonempty _, Set.singleton_nonempty _, ?_⟩
    rw [snowD_singleton, snowD_singleton, snowD_singleton]
    have d01 : dist p0 p1 = 1 := by
      rw [Subtype.dist_eq]; simp [p0, p1, Real.dist_eq]
    have d12 : dist p1 p2 = 1 := by
      rw [Subtype.dist_eq]; norm_num [p1, p2, Real.dist_eq]
    have d02 : dist p0 p2 = 2 := by
      rw [Subtype.dist_eq]; norm_num [p0, p2, Real.dist_eq]
    rw [d01, d12, d02, Real.one_rpow]
    have : (2 : ℝ) ^ (1 : ℝ) < 2 ^ α := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hα
    rw [Real.rpow_one] at this
    linarith
