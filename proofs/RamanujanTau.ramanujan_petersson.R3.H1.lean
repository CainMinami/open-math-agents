-- Credit: @CainMinami
import OMAReductions.R_RamanujanTau_ramanujan_petersson_R3

/-
Mordell prime-power recurrence for Ramanujan's tau function

This file proves `OMA.R_RamanujanTau_ramanujan_petersson_R3.H1`:
for every prime `p` and every `k : ℕ`,
`τ (p ^ (k + 2)) = τ p * τ (p ^ (k + 1)) - (p : ℤ) ^ 11 * τ (p ^ k)`.

The proof follows Mordell (1917): we identify the q-expansion of Mathlib's
`CuspForm.discriminant` with `RamanujanTau.τ`, construct the weight-12 level-1
Hecke operator `T_p` on `CuspForm 𝒮ℒ 12` using explicit `S`/`T` coset
permutations, use `CuspForm.discriminantEquiv` to show `dim S_12(SL_2(ℤ)) = 1`,
and equate the resulting q-expansion coefficients.
-/

namespace RamanujanTauMordell

open UpperHalfPlane ModularForm ModularGroup MatrixGroups Complex Filter Function
open scoped Real Topology ModularForm Manifold

/- Part 1: Identifying the q-expansion of `ModularForm.discriminant` with `RamanujanTau.τ` -/

noncomputable def deltaPoly (R : Type*) [CommRing R] (N : ℕ) : Polynomial R :=
  Polynomial.X * ∏ i ∈ Finset.range N, (1 - Polynomial.X ^ (i + 1)) ^ 24

private lemma coeff_mul_one_sub_X_pow_eq {n m : ℕ} (hm : n < m) (F : PowerSeries ℤ) :
    ∀ j ≤ n, PowerSeries.coeff j (F * (1 - PowerSeries.X ^ m)) = PowerSeries.coeff j F := by
  intro j hj
  rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_mul, sub_eq_self]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  have hsum : p.1 + p.2 = j := by simpa using hp
  have hne : p.2 ≠ m := by omega
  simp [PowerSeries.coeff_X_pow, hne]

private lemma coeff_mul_one_sub_X_pow_pow_eq {n m : ℕ} (hm : n < m) (k : ℕ) :
    ∀ (F : PowerSeries ℤ) (j : ℕ), j ≤ n →
      PowerSeries.coeff j (F * (1 - PowerSeries.X ^ m) ^ k) = PowerSeries.coeff j F := by
  induction k with
  | zero => intro F j _; simp
  | succ k ih =>
    intro F j hj
    rw [pow_succ, ← mul_assoc, coeff_mul_one_sub_X_pow_eq hm _ j hj, ih F j hj]

private lemma coeff_mul_finset_prod_eq {n : ℕ} (s : Finset ℕ+)
    (hs : ∀ m ∈ s, n < (m : ℕ)) :
    ∀ (F : PowerSeries ℤ) (j : ℕ), j ≤ n →
      PowerSeries.coeff j (F * ∏ m ∈ s, (1 - PowerSeries.X ^ (m : ℕ)) ^ 24) =
        PowerSeries.coeff j F := by
  classical
  induction s using Finset.induction with
  | empty => intro F j _; simp
  | @insert a s ha ih =>
    intro F j hj
    rw [Finset.prod_insert ha, ← mul_assoc]
    rw [ih (fun m hm ↦ hs m (Finset.mem_insert_of_mem hm)) _ j hj]
    exact coeff_mul_one_sub_X_pow_pow_eq (hs a (Finset.mem_insert_self a s)) 24 F j hj

section PowerSeriesTop

open PowerSeries PowerSeries.WithPiTopology

private lemma tau_eq_deltaPoly_coeff (n : ℕ) :
    RamanujanTau.τ n = (deltaPoly ℤ n).coeff n := by
  classical
  let f : ℕ+ → PowerSeries ℤ := fun m ↦ (1 - PowerSeries.X ^ (m : ℕ)) ^ 24
  have hcont : Continuous (fun g : PowerSeries ℤ ↦ PowerSeries.coeff n (PowerSeries.X * g)) :=
    (PowerSeries.WithPiTopology.continuous_coeff ℤ n).comp (continuous_const_mul PowerSeries.X)
  have htend := (hcont.tendsto _).comp RamanujanTau.multipliable.hasProd
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : Finset ℕ+, ∀ s, s₀ ⊆ s →
      PowerSeries.coeff n (PowerSeries.X * ∏ m ∈ s, f m) = RamanujanTau.τ n := by
    simpa [RamanujanTau.τ, RamanujanTau.Δ, f] using htend
  let emb : ℕ ↪ ℕ+ := ⟨fun i ↦ ⟨i + 1, Nat.succ_pos i⟩,
    fun a b h ↦ Nat.succ_injective (congrArg Subtype.val h)⟩
  let sSmall : Finset ℕ+ := (Finset.range n).map emb
  let s : Finset ℕ+ := s₀ ∪ sSmall
  have hs_eq : RamanujanTau.τ n = PowerSeries.coeff n (PowerSeries.X * ∏ m ∈ s, f m) :=
    (hs₀ s Finset.subset_union_left).symm
  have hsplit : ∏ m ∈ s, f m = (∏ m ∈ sSmall, f m) * ∏ m ∈ s \ sSmall, f m := by
    rw [← Finset.prod_union Finset.disjoint_sdiff]
    congr 1
    exact (Finset.union_sdiff_of_subset Finset.subset_union_right).symm
  rw [hs_eq, hsplit, ← mul_assoc]
  have hbig : ∀ m ∈ s \ sSmall, n < (m : ℕ) := by
    intro m hm
    have hnot : m ∉ sSmall := (Finset.mem_sdiff.mp hm).2
    have hmpos : 0 < (m : ℕ) := m.pos
    by_contra hle
    push Not at hle
    apply hnot
    rw [Finset.mem_map]
    refine ⟨(m : ℕ) - 1, Finset.mem_range.mpr (by omega), ?_⟩
    apply Subtype.ext
    change (m : ℕ) - 1 + 1 = (m : ℕ)
    omega
  rw [coeff_mul_finset_prod_eq (s \ sSmall) hbig _ n le_rfl]
  have hsmall : (PowerSeries.X * ∏ m ∈ sSmall, f m) =
      ((deltaPoly ℤ n : Polynomial ℤ) : PowerSeries ℤ) := by
    rw [← Polynomial.coeToPowerSeries.ringHom_apply]
    simp only [deltaPoly, sSmall, emb, f, Finset.prod_map,
      map_mul, map_prod, map_pow, map_sub, map_one, Polynomial.coeToPowerSeries.ringHom_apply,
      Polynomial.coe_X]
    rfl
  rw [hsmall, Polynomial.coeff_coe]

end PowerSeriesTop

private lemma deltaPoly_coeff_intCast (N n : ℕ) :
    ((deltaPoly ℤ N).coeff n : ℂ) = (deltaPoly ℂ N).coeff n := by
  have hmap : Polynomial.map (Int.castRingHom ℂ) (deltaPoly ℤ N) = deltaPoly ℂ N := by
    simp [deltaPoly, Polynomial.map_mul, Polynomial.map_prod, Polynomial.map_pow,
      Polynomial.map_sub, Polynomial.map_one, Polynomial.map_X]
  rw [← hmap, Polynomial.coeff_map, eq_intCast]

private lemma norm_finset_prod_one_add_sub_one_le (a : ℕ → ℂ) (N : ℕ) :
    ‖(∏ i ∈ Finset.range N, (1 + a i)) - 1‖ ≤ (∏ i ∈ Finset.range N, (1 + ‖a i‖)) - 1 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    set P : ℂ := ∏ i ∈ Finset.range N, (1 + a i)
    set Q : ℝ := ∏ i ∈ Finset.range N, (1 + ‖a i‖)
    have h1 : P * (1 + a N) - 1 = (P - 1) * (1 + a N) + a N := by ring
    rw [h1]
    have h2 : ‖(P - 1) * (1 + a N) + a N‖ ≤ ‖P - 1‖ * (1 + ‖a N‖) + ‖a N‖ := by
      calc ‖(P - 1) * (1 + a N) + a N‖
          ≤ ‖(P - 1) * (1 + a N)‖ + ‖a N‖ := norm_add_le _ _
        _ = ‖P - 1‖ * ‖1 + a N‖ + ‖a N‖ := by rw [norm_mul]
        _ ≤ ‖P - 1‖ * (1 + ‖a N‖) + ‖a N‖ := by
            gcongr
            simpa using norm_add_le (1 : ℂ) (a N)
    have h3 : ‖P - 1‖ * (1 + ‖a N‖) + ‖a N‖ ≤ (Q - 1) * (1 + ‖a N‖) + ‖a N‖ := by
      gcongr
    linarith

private lemma finset_prod_one_add_le_exp_sum (r : ℕ → ℝ) (hr : ∀ i, 0 ≤ r i) (N : ℕ) :
    ∏ i ∈ Finset.range N, (1 + r i) ≤ Real.exp (∑ i ∈ Finset.range N, r i) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.prod_range_succ, Finset.sum_range_succ, Real.exp_add]
    have hstep : 1 + r N ≤ Real.exp (r N) := by linarith [Real.add_one_le_exp (r N)]
    exact mul_le_mul ih hstep (by linarith [hr N]) (Real.exp_pos _).le

private lemma exp_sub_one_le_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp x - 1 ≤ 2 * x := by
  have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have hpos : 0 < 1 - x := by linarith
  have h2 : Real.exp x ≤ (1 - x)⁻¹ := by
    rw [← inv_inv (Real.exp x), ← Real.exp_neg]
    exact inv_anti₀ hpos h1
  have h3 : (1 - x)⁻¹ - 1 ≤ 2 * x := by
    rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀ hpos]
    nlinarith
  linarith

private lemma multipliable_tail_one_sub_pow (n : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    Multipliable fun i : ℕ ↦ 1 - q ^ (i + n + 1) := by
  have hsum : Summable fun i : ℕ ↦ ‖-q ^ (i + n + 1)‖ := by
    have h0 : Summable fun i : ℕ ↦ ‖q‖ ^ (i + (n + 1)) :=
      (summable_nat_add_iff (n + 1)).mpr (summable_geometric_of_lt_one (norm_nonneg q) hq)
    simpa [norm_neg, norm_pow, Nat.add_assoc] using h0
  have h1 := multipliable_one_add_of_summable hsum
  simpa [sub_eq_add_neg] using h1

private lemma tprod_eq_prod_range_mul_tprod_shift {f : ℕ → ℂ} (n : ℕ)
    (hf : Multipliable f) (hf_shift : Multipliable fun i : ℕ ↦ f (i + n)) :
    ∏' i : ℕ, f i = (∏ i ∈ Finset.range n, f i) * ∏' i : ℕ, f (i + n) := by
  have hshift : Tendsto (fun N : ℕ ↦ n + N) atTop atTop := by
    simpa only [add_comm] using tendsto_add_atTop_nat n
  have htend_lhs : Tendsto (fun N : ℕ ↦ ∏ i ∈ Finset.range (n + N), f i)
      atTop (nhds (∏' i : ℕ, f i)) :=
    hf.hasProd.tendsto_prod_nat.comp hshift
  have htend_rhs : Tendsto
      (fun N : ℕ ↦ (∏ i ∈ Finset.range n, f i) * ∏ i ∈ Finset.range N, f (i + n))
      atTop (nhds ((∏ i ∈ Finset.range n, f i) * ∏' i : ℕ, f (i + n))) :=
    tendsto_const_nhds.mul hf_shift.hasProd.tendsto_prod_nat
  have heq : (fun N : ℕ ↦ ∏ i ∈ Finset.range (n + N), f i) =
      (fun N : ℕ ↦ (∏ i ∈ Finset.range n, f i) * ∏ i ∈ Finset.range N, f (i + n)) := by
    ext N
    rw [Finset.prod_range_add]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [add_comm]
  rw [heq] at htend_lhs
  exact tendsto_nhds_unique htend_lhs htend_rhs

private lemma norm_tail_tprod_sub_one_le (n : ℕ) {q : ℂ} (hq : ‖q‖ ≤ 1 / 4) :
    ‖(∏' i : ℕ, (1 - q ^ (i + n + 1))) - 1‖ ≤ 4 * ‖q‖ ^ (n + 1) := by
  have hq1 : ‖q‖ < 1 := by linarith
  have hmult : Multipliable fun i : ℕ ↦ 1 - q ^ (i + n + 1) :=
    multipliable_tail_one_sub_pow n hq1
  have htend : Tendsto (fun N : ℕ ↦ ‖(∏ i ∈ Finset.range N, (1 - q ^ (i + n + 1))) - 1‖)
      atTop (nhds ‖(∏' i : ℕ, (1 - q ^ (i + n + 1))) - 1‖) := by
    exact ((continuous_norm.comp (continuous_sub_right 1)).tendsto _).comp
      hmult.hasProd.tendsto_prod_nat
  refine le_of_tendsto htend (Eventually.of_forall fun N ↦ ?_)
  have hstep1 : ‖(∏ i ∈ Finset.range N, (1 - q ^ (i + n + 1))) - 1‖ ≤
      (∏ i ∈ Finset.range N, (1 + ‖q‖ ^ (i + n + 1))) - 1 := by
    simpa [sub_eq_add_neg, norm_neg, norm_pow] using
      norm_finset_prod_one_add_sub_one_le (fun i ↦ -q ^ (i + n + 1)) N
  have hstep2 : ∏ i ∈ Finset.range N, (1 + ‖q‖ ^ (i + n + 1)) ≤
      Real.exp (∑ i ∈ Finset.range N, ‖q‖ ^ (i + n + 1)) :=
    finset_prod_one_add_le_exp_sum (fun i ↦ ‖q‖ ^ (i + n + 1)) (fun _ ↦ by positivity) N
  have hsum : ∑ i ∈ Finset.range N, ‖q‖ ^ (i + n + 1) ≤ 2 * ‖q‖ ^ (n + 1) := by
    have hfactor : ∑ i ∈ Finset.range N, ‖q‖ ^ (i + n + 1) =
        ‖q‖ ^ (n + 1) * ∑ i ∈ Finset.range N, ‖q‖ ^ i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← pow_add, add_comm (n + 1) i, add_assoc]
    rw [hfactor]
    have hgeom : ∑ i ∈ Finset.range N, ‖q‖ ^ i ≤ 2 := by
      have hle : ∑ i ∈ Finset.range N, ‖q‖ ^ i ≤ ∑ i ∈ Finset.range N, (1 / 2 : ℝ) ^ i := by
        refine Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg q) (by linarith) i
      have hsum2 : ∑ i ∈ Finset.range N, (1 / 2 : ℝ) ^ i = 2 * (1 - (1 / 2 : ℝ) ^ N) := by
        rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
        ring
      have hpow_nonneg : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ N := by positivity
      linarith
    have hqpow : 0 ≤ ‖q‖ ^ (n + 1) := by positivity
    nlinarith
  have hsum_nonneg : 0 ≤ ∑ i ∈ Finset.range N, ‖q‖ ^ (i + n + 1) :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  have hsum_half : ∑ i ∈ Finset.range N, ‖q‖ ^ (i + n + 1) ≤ 1 / 2 := by
    have hqp : ‖q‖ ^ (n + 1) ≤ 1 / 4 := by
      calc ‖q‖ ^ (n + 1) ≤ (1 / 4 : ℝ) ^ (n + 1) :=
            pow_le_pow_left₀ (norm_nonneg q) hq (n + 1)
        _ ≤ (1 / 4 : ℝ) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        _ = 1 / 4 := pow_one _
    linarith
  have hexp := exp_sub_one_le_two_mul hsum_nonneg hsum_half
  linarith

private lemma norm_tail_tprod_pow24_sub_one_le (n : ℕ) {q : ℂ} (hq : ‖q‖ ≤ 1 / 4) :
    ‖(∏' i : ℕ, (1 - q ^ (i + n + 1)) ^ 24) - 1‖ ≤ (4 * 24 * (2 : ℝ) ^ 23) * ‖q‖ ^ (n + 1) := by
  have hq1 : ‖q‖ < 1 := by linarith
  have hmult : Multipliable fun i : ℕ ↦ 1 - q ^ (i + n + 1) :=
    multipliable_tail_one_sub_pow n hq1
  rw [hmult.tprod_pow 24]
  set u : ℂ := ∏' i : ℕ, (1 - q ^ (i + n + 1))
  have hu_sub : ‖u - 1‖ ≤ 4 * ‖q‖ ^ (n + 1) := norm_tail_tprod_sub_one_le n hq
  have hu_norm : ‖u‖ ≤ 2 := by
    have hqp : ‖q‖ ^ (n + 1) ≤ 1 / 4 := by
      calc ‖q‖ ^ (n + 1) ≤ (1 / 4 : ℝ) ^ (n + 1) :=
            pow_le_pow_left₀ (norm_nonneg q) hq (n + 1)
        _ ≤ (1 / 4 : ℝ) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        _ = 1 / 4 := pow_one _
    have htri : ‖u‖ ≤ ‖u - 1‖ + ‖(1 : ℂ)‖ := by
      simpa using norm_add_le (u - 1) 1
    simp only [norm_one] at htri
    linarith
  have hgeom : u ^ 24 - 1 = (u - 1) * ∑ j ∈ Finset.range 24, u ^ j := by
    rw [mul_comm, geom_sum_mul]
  rw [hgeom, norm_mul]
  have hsum_le : ‖∑ j ∈ Finset.range 24, u ^ j‖ ≤ 24 * (2 : ℝ) ^ 23 := by
    calc ‖∑ j ∈ Finset.range 24, u ^ j‖
        ≤ ∑ j ∈ Finset.range 24, ‖u ^ j‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ Finset.range 24, (2 : ℝ) ^ 23 := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          rw [norm_pow]
          have hj23 : j ≤ 23 := by have := Finset.mem_range.mp hj; omega
          calc ‖u‖ ^ j ≤ (2 : ℝ) ^ j := pow_le_pow_left₀ (norm_nonneg u) hu_norm j
            _ ≤ (2 : ℝ) ^ 23 := pow_le_pow_right₀ (by norm_num) hj23
      _ = 24 * (2 : ℝ) ^ 23 := by simp
  calc ‖u - 1‖ * ‖∑ j ∈ Finset.range 24, u ^ j‖
      ≤ (4 * ‖q‖ ^ (n + 1)) * (24 * (2 : ℝ) ^ 23) :=
        mul_le_mul hu_sub hsum_le (norm_nonneg _) (by positivity)
    _ = (4 * 24 * (2 : ℝ) ^ 23) * ‖q‖ ^ (n + 1) := by ring

private lemma cuspFunction_discriminant_sub_deltaPoly_bound (n : ℕ) :
    ∃ C : ℝ, ∀ q : ℂ, ‖q‖ ≤ 1 / 4 →
      ‖cuspFunction 1 ModularForm.discriminant q - (deltaPoly ℂ n).eval q‖ ≤
        C * ‖q‖ ^ (n + 1) := by
  let P := deltaPoly ℂ n
  let B : ℝ := ∑ j ∈ Finset.range (P.natDegree + 1), ‖P.coeff j‖
  refine ⟨B * (4 * 24 * (2 : ℝ) ^ 23), fun q hq ↦ ?_⟩
  have hq1 : ‖q‖ < 1 := by linarith
  have hball : q ∈ Metric.ball (0 : ℂ) 1 := by simpa [Metric.mem_ball, dist_zero_right] using hq1
  rw [ModularForm.discriminant_cuspFunction_eqOn hball]
  have hmult : Multipliable fun i : ℕ ↦ (1 - q ^ (i + 1)) ^ 24 :=
    (ModularForm.multipliable_one_sub_pow hq1).pow 24
  have hmult_shift : Multipliable fun i : ℕ ↦ (1 - q ^ (i + n + 1)) ^ 24 :=
    (multipliable_tail_one_sub_pow n hq1).pow 24
  have hsplit : ∏' i : ℕ, (1 - q ^ (i + 1)) ^ 24 =
      (∏ i ∈ Finset.range n, (1 - q ^ (i + 1)) ^ 24) *
        ∏' i : ℕ, (1 - q ^ (i + n + 1)) ^ 24 :=
    tprod_eq_prod_range_mul_tprod_shift n hmult hmult_shift
  have hPeval : P.eval q = q * ∏ i ∈ Finset.range n, (1 - q ^ (i + 1)) ^ 24 := by
    simp [P, deltaPoly, Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_pow,
      Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X]
  dsimp only
  rw [hsplit, ← mul_assoc, ← hPeval]
  have hsub : P.eval q * (∏' i : ℕ, (1 - q ^ (i + n + 1)) ^ 24) - P.eval q =
      P.eval q * ((∏' i : ℕ, (1 - q ^ (i + n + 1)) ^ 24) - 1) := by ring
  rw [hsub, norm_mul]
  have hPbound : ‖P.eval q‖ ≤ B := by
    rw [Polynomial.eval_eq_sum_range]
    calc ‖∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j * q ^ j‖
        ≤ ∑ j ∈ Finset.range (P.natDegree + 1), ‖P.coeff j * q ^ j‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range (P.natDegree + 1), ‖P.coeff j‖ := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [norm_mul, norm_pow]
          have hpow : ‖q‖ ^ j ≤ 1 := pow_le_one₀ (norm_nonneg q) (by linarith)
          exact mul_le_of_le_one_right (norm_nonneg _) hpow
  have hBnonneg : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have htail := norm_tail_tprod_pow24_sub_one_le n hq
  calc ‖P.eval q‖ * ‖(∏' i : ℕ, (1 - q ^ (i + n + 1)) ^ 24) - 1‖
      ≤ B * ((4 * 24 * (2 : ℝ) ^ 23) * ‖q‖ ^ (n + 1)) :=
        mul_le_mul hPbound htail (norm_nonneg _) hBnonneg
    _ = (B * (4 * 24 * (2 : ℝ) ^ 23)) * ‖q‖ ^ (n + 1) := by ring

private lemma coeff_eq_zero_of_hasSum_pow_bound {n : ℕ} {d : ℕ → ℂ} {g : ℂ → ℂ}
    (hsum : ∀ q : ℂ, ‖q‖ < 1 → HasSum (fun k ↦ d k * q ^ k) (g q))
    (hbound : ∃ C : ℝ, ∀ q : ℂ, ‖q‖ ≤ 1 / 4 → ‖g q‖ ≤ C * ‖q‖ ^ (n + 1)) :
    ∀ k ≤ n, d k = 0 := by
  obtain ⟨C, hC⟩ := hbound
  have hhalf_summable : Summable (fun k : ℕ ↦ d k * (1 / 2 : ℂ) ^ k) :=
    (hsum (1 / 2 : ℂ) (by norm_num)).summable
  have hhalf_tendsto : Tendsto (fun k : ℕ ↦ ‖d k * (1 / 2 : ℂ) ^ k‖) atTop (nhds 0) := by
    have h := (continuous_norm.tendsto (0 : ℂ)).comp hhalf_summable.tendsto_atTop_zero
    simpa only [Function.comp_def, norm_zero] using h
  obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.mp hhalf_tendsto 1 one_pos
  let M : ℝ := 1 + ∑ j ∈ Finset.range K₀, ‖d j * (1 / 2 : ℂ) ^ j‖
  have hM_nonneg : 0 ≤ M := by
    have : 0 ≤ ∑ j ∈ Finset.range K₀, ‖d j * (1 / 2 : ℂ) ^ j‖ :=
      Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    linarith
  have hM : ∀ k : ℕ, ‖d k‖ * (1 / 2 : ℝ) ^ k ≤ M := by
    intro k
    have hnorm_eq : ‖d k‖ * (1 / 2 : ℝ) ^ k = ‖d k * (1 / 2 : ℂ) ^ k‖ := by
      rw [norm_mul, norm_pow]; norm_num
    rw [hnorm_eq]
    by_cases hk : k < K₀
    · have hle : ‖d k * (1 / 2 : ℂ) ^ k‖ ≤ ∑ j ∈ Finset.range K₀, ‖d j * (1 / 2 : ℂ) ^ j‖ :=
        Finset.single_le_sum (f := fun j ↦ ‖d j * (1 / 2 : ℂ) ^ j‖)
          (fun _ _ ↦ norm_nonneg _) (Finset.mem_range.mpr hk)
      linarith
    · have hlt : ‖d k * (1 / 2 : ℂ) ^ k‖ < 1 := by
        simpa [Real.dist_eq] using hK₀ k (Nat.le_of_not_lt hk)
      have : 0 ≤ ∑ j ∈ Finset.range K₀, ‖d j * (1 / 2 : ℂ) ^ j‖ :=
        Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      linarith
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hkn
    by_contra hdk_ne
    have hdk_pos : 0 < ‖d k‖ := norm_pos_iff.mpr hdk_ne
    let K : ℝ := |C| + M * 2 ^ (k + 2)
    have hK_nonneg : 0 ≤ K := by positivity
    let t : ℝ := min (1 / 4) (‖d k‖ / (2 * (K + 1)))
    have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
    have ht_le_quarter : t ≤ 1 / 4 := min_le_left _ _
    have ht_le_frac : t ≤ ‖d k‖ / (2 * (K + 1)) := min_le_right _ _
    have hq_norm : ‖(t : ℂ)‖ = t := by
      rw [Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
    have hq_lt1 : ‖(t : ℂ)‖ < 1 := by linarith
    have hq_sum : HasSum (fun j ↦ d j * (t : ℂ) ^ j) (g (t : ℂ)) := hsum (t : ℂ) hq_lt1
    have hsplit : (∑ j ∈ Finset.range (k + 1), d j * (t : ℂ) ^ j) +
        ∑' i : ℕ, d (i + (k + 1)) * (t : ℂ) ^ (i + (k + 1)) = g (t : ℂ) := by
      rw [hq_sum.summable.sum_add_tsum_nat_add (k + 1), hq_sum.tsum_eq]
    have hfin : ∑ j ∈ Finset.range (k + 1), d j * (t : ℂ) ^ j = d k * (t : ℂ) ^ k := by
      rw [Finset.sum_range_succ]
      have hzero : ∑ j ∈ Finset.range k, d j * (t : ℂ) ^ j = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        rw [ih j (Finset.mem_range.mp hj) (by have := Finset.mem_range.mp hj; omega), zero_mul]
      rw [hzero, zero_add]
    rw [hfin] at hsplit
    have hdk_eq : d k * (t : ℂ) ^ k =
        g (t : ℂ) - ∑' i : ℕ, d (i + (k + 1)) * (t : ℂ) ^ (i + (k + 1)) :=
      eq_sub_of_add_eq hsplit
    have hg_le : ‖g (t : ℂ)‖ ≤ |C| * t ^ (k + 1) := by
      have h1 := hC (t : ℂ) (by linarith)
      rw [hq_norm] at h1
      have hpow : t ^ (n + 1) ≤ t ^ (k + 1) :=
        pow_le_pow_of_le_one ht_pos.le (by linarith) (by omega)
      calc ‖g (t : ℂ)‖ ≤ C * t ^ (n + 1) := h1
        _ ≤ |C| * t ^ (n + 1) := mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
        _ ≤ |C| * t ^ (k + 1) := mul_le_mul_of_nonneg_left hpow (abs_nonneg C)
    have htail_le : ‖∑' i : ℕ, d (i + (k + 1)) * (t : ℂ) ^ (i + (k + 1))‖ ≤
        (M * 2 ^ (k + 2)) * t ^ (k + 1) := by
      have hterm : ∀ i : ℕ, ‖d (i + (k + 1)) * (t : ℂ) ^ (i + (k + 1))‖ ≤
          (M * 2 ^ (k + 1) * t ^ (k + 1)) * (1 / 2 : ℝ) ^ i := by
        intro i
        rw [norm_mul, norm_pow, hq_norm]
        have hMi := hM (i + (k + 1))
        have h2t : 2 * t ≤ 1 / 2 := by linarith
        have hpow_split : t ^ (i + (k + 1)) =
            (1 / 2 : ℝ) ^ (i + (k + 1)) * (2 * t) ^ (i + (k + 1)) := by
          rw [← mul_pow]; ring_nf
        rw [hpow_split, ← mul_assoc]
        have hstepA : ‖d (i + (k + 1))‖ * (1 / 2 : ℝ) ^ (i + (k + 1)) * (2 * t) ^ (i + (k + 1)) ≤
            M * (2 * t) ^ (i + (k + 1)) :=
          mul_le_mul_of_nonneg_right hMi (by positivity)
        have hstepB : (2 * t) ^ (i + (k + 1)) = (2 * t) ^ (k + 1) * (2 * t) ^ i := by
          rw [← pow_add, add_comm]
        have hstepC : (2 * t) ^ i ≤ (1 / 2 : ℝ) ^ i :=
          pow_le_pow_left₀ (by positivity) h2t i
        have hstepD : (2 * t) ^ (k + 1) = 2 ^ (k + 1) * t ^ (k + 1) := mul_pow 2 t (k + 1)
        calc ‖d (i + (k + 1))‖ * (1 / 2 : ℝ) ^ (i + (k + 1)) * (2 * t) ^ (i + (k + 1))
            ≤ M * (2 * t) ^ (i + (k + 1)) := hstepA
          _ = M * ((2 * t) ^ (k + 1) * (2 * t) ^ i) := by rw [hstepB]
          _ ≤ M * ((2 * t) ^ (k + 1) * (1 / 2 : ℝ) ^ i) := by
              gcongr
          _ = (M * 2 ^ (k + 1) * t ^ (k + 1)) * (1 / 2 : ℝ) ^ i := by rw [hstepD]; ring
      have hsum_rhs : Summable (fun i : ℕ ↦ (M * 2 ^ (k + 1) * t ^ (k + 1)) * (1 / 2 : ℝ) ^ i) :=
        (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
      have hnorm_tsum : ‖∑' i : ℕ, d (i + (k + 1)) * (t : ℂ) ^ (i + (k + 1))‖ ≤
          ∑' i : ℕ, ‖d (i + (k + 1)) * (t : ℂ) ^ (i + (k + 1))‖ :=
        norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm hsum_rhs)
      have htsum_le : ∑' i : ℕ, ‖d (i + (k + 1)) * (t : ℂ) ^ (i + (k + 1))‖ ≤
          ∑' i : ℕ, (M * 2 ^ (k + 1) * t ^ (k + 1)) * (1 / 2 : ℝ) ^ i :=
        Summable.tsum_le_tsum hterm
          (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm hsum_rhs) hsum_rhs
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at htsum_le
      have hcalc : (M * 2 ^ (k + 1) * t ^ (k + 1)) * (1 - (1 / 2 : ℝ))⁻¹ =
          (M * 2 ^ (k + 2)) * t ^ (k + 1) := by
        rw [pow_succ]; norm_num; ring
      linarith
    have hnorm_dk : ‖d k‖ * t ^ k ≤ K * t ^ (k + 1) := by
      have h1 : ‖d k‖ * t ^ k = ‖d k * (t : ℂ) ^ k‖ := by
        rw [norm_mul, norm_pow, hq_norm]
      rw [h1, hdk_eq]
      have h2 : ‖g (t : ℂ) - ∑' i : ℕ, d (i + (k + 1)) * (t : ℂ) ^ (i + (k + 1))‖ ≤
          ‖g (t : ℂ)‖ + ‖∑' i : ℕ, d (i + (k + 1)) * (t : ℂ) ^ (i + (k + 1))‖ :=
        norm_sub_le _ _
      have h3 : |C| * t ^ (k + 1) + (M * 2 ^ (k + 2)) * t ^ (k + 1) = K * t ^ (k + 1) := by
        dsimp [K]; ring
      linarith
    have hdk_le : ‖d k‖ ≤ K * t := by
      rw [pow_succ] at hnorm_dk
      have htk_pos : 0 < t ^ k := pow_pos ht_pos k
      nlinarith
    have hcontra : K * t < ‖d k‖ := by
      have h1 : K * t ≤ K * (‖d k‖ / (2 * (K + 1))) :=
        mul_le_mul_of_nonneg_left ht_le_frac hK_nonneg
      have h2 : K * (‖d k‖ / (2 * (K + 1))) < ‖d k‖ := by
        rw [mul_div_assoc', div_lt_iff₀ (by linarith : (0 : ℝ) < 2 * (K + 1))]
        nlinarith
      linarith
    linarith

private lemma qExpansion_discriminant_coeff (n : ℕ) :
    (qExpansion 1 ModularForm.discriminant).coeff n = (RamanujanTau.τ n : ℂ) := by
  rw [tau_eq_deltaPoly_coeff n, deltaPoly_coeff_intCast n n]
  let P := deltaPoly ℂ n
  let d : ℕ → ℂ := fun k ↦ (qExpansion 1 ModularForm.discriminant).coeff k - P.coeff k
  let g : ℂ → ℂ := fun q ↦ cuspFunction 1 ModularForm.discriminant q - P.eval q
  have hsum : ∀ q : ℂ, ‖q‖ < 1 → HasSum (fun k ↦ d k * q ^ k) (g q) := by
    intro q hq
    have h1 : HasSum (fun k ↦ (qExpansion 1 ModularForm.discriminant).coeff k * q ^ k)
        (cuspFunction 1 ModularForm.discriminant q) := by
      simpa [smul_eq_mul] using UpperHalfPlane.hasSum_qExpansion_of_norm_lt
        (f := ModularForm.discriminant) one_pos
        (SlashInvariantFormClass.periodic_comp_ofComplex CuspForm.discriminant one_mem_strictPeriods_SL)
        CuspForm.discriminant.holo'
        (ModularFormClass.bdd_at_infty CuspForm.discriminant) hq
    have h2 : HasSum (fun k ↦ P.coeff k * q ^ k) (P.eval q) := by
      rw [Polynomial.eval_eq_sum_range]
      refine hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_
      have hgt : P.natDegree < k := by
        simp only [Finset.mem_range, not_lt] at hk
        omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, zero_mul]
    simpa [d, g, sub_mul] using h1.sub h2
  have hzero := coeff_eq_zero_of_hasSum_pow_bound hsum
    (cuspFunction_discriminant_sub_deltaPoly_bound n) n le_rfl
  exact sub_eq_zero.mp hzero

/- Part 2: Every weight-12 level-1 cusp form is a scalar multiple of `CuspForm.discriminant` -/

private lemma cuspForm_weight12_eq_smul_discriminant (f : CuspForm 𝒮ℒ 12) :
    ∃ c : ℂ, f = c • CuspForm.discriminant := by
  obtain ⟨c, hc⟩ := ModularFormClass.levelOne_weight_zero_const
    (CuspForm.discriminantEquiv f)
  refine ⟨c, CuspForm.ext fun z ↦ ?_⟩
  have hz : f z / ModularForm.discriminant z = c := congrFun hc z
  simpa [CuspForm.coe_discriminant] using
    (div_eq_iff (ModularForm.discriminant_ne_zero z)).mp hz

/- Part 3: The weight-12 level-1 Hecke operator `T_p` -/

section Hecke

variable (p : ℕ) [hp : Fact p.Prime]

private lemma p_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.pos
private lemma p_ne_zero_real : (p : ℝ) ≠ 0 := (p_pos p).ne'
private lemma p_ne_zero_complex : (p : ℂ) ≠ 0 := by exact_mod_cast hp.out.ne_zero

private noncomputable def matInf : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![(p : ℝ), 0; 0, 1] (by
    simp [Matrix.det_fin_two, p_ne_zero_real p])

private noncomputable def matFin (b : ZMod p) : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, (b.val : ℝ); 0, (p : ℝ)] (by
    simp [Matrix.det_fin_two, p_ne_zero_real p])

private lemma matInf_det : (matInf p).det.val = (p : ℝ) := by
  simp [matInf, Matrix.det_fin_two]

private lemma matFin_det (b : ZMod p) : (matFin p b).det.val = (p : ℝ) := by
  simp [matFin, Matrix.det_fin_two]

private lemma matInf_apply_10 : (matInf p) 1 0 = 0 := rfl
private lemma matFin_apply_10 (b : ZMod p) : (matFin p b) 1 0 = 0 := rfl

private lemma coe_SL_apply (γ : SL(2, ℤ)) (i j : Fin 2) :
    ((γ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) i j = ((γ.1 i j : ℤ) : ℝ) := rfl

private noncomputable def heckeFun (f : ℍ → ℂ) : ℍ → ℂ :=
  (f ∣[(12 : ℤ)] matInf p) + ∑ b : ZMod p, (f ∣[(12 : ℤ)] matFin p b)

private lemma slash_SL_left (f : CuspForm 𝒮ℒ 12) (γ : SL(2, ℤ)) (M : GL (Fin 2) ℝ) :
    (f : ℍ → ℂ) ∣[(12 : ℤ)] ((γ : GL (Fin 2) ℝ) * M) = (f : ℍ → ℂ) ∣[(12 : ℤ)] M := by
  rw [SlashAction.slash_mul, ← CuspForm.toFun_eq_coe, f.slash_action_eq' (γ : GL (Fin 2) ℝ) ⟨γ, rfl⟩]

private lemma matInf_mul_T :
    ∃ γ : SL(2, ℤ), matInf p * (ModularGroup.T : GL (Fin 2) ℝ) =
      (γ : GL (Fin 2) ℝ) * matInf p := by
  let γ : SL(2, ℤ) := ⟨!![1, (p : ℤ); 0, 1], by simp [Matrix.det_fin_two]⟩
  refine ⟨γ, ?_⟩
  apply Units.ext
  ext i j
  rw [Units.val_mul, Units.val_mul, Matrix.mul_apply, Matrix.mul_apply,
    Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [coe_SL_apply]
  fin_cases i <;> fin_cases j <;>
    simp [matInf, ModularGroup.T, γ]

private lemma matFin_mul_T (b : ZMod p) :
    ∃ γ : SL(2, ℤ), matFin p b * (ModularGroup.T : GL (Fin 2) ℝ) =
      (γ : GL (Fin 2) ℝ) * matFin p (b + 1) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  let q : ℕ := (b.val + 1) / p
  let γ : SL(2, ℤ) := ⟨!![1, (q : ℤ); 0, 1], by simp [Matrix.det_fin_two]⟩
  refine ⟨γ, ?_⟩
  have hval : (b + 1).val = (b.val + 1) % p := by
    rw [ZMod.val_add, ZMod.val_one_eq_one_mod]
    simp [Nat.add_mod]
  have hdiv : (b.val : ℝ) + 1 = ((b + 1).val : ℝ) + (q : ℝ) * (p : ℝ) := by
    have hnat : p * q + (b.val + 1) % p = b.val + 1 := Nat.div_add_mod (b.val + 1) p
    have hreal : (p : ℝ) * (q : ℝ) + ((b.val + 1) % p : ℕ) = (b.val : ℝ) + 1 := by
      exact_mod_cast hnat
    rw [hval]
    linarith
  apply Units.ext
  ext i j
  rw [Units.val_mul, Units.val_mul, Matrix.mul_apply, Matrix.mul_apply,
    Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [coe_SL_apply]
  fin_cases i <;> fin_cases j <;>
    simp [matFin, ModularGroup.T, γ, -ZMod.natCast_val]
  linarith

private lemma heckeFun_T_invariant (f : CuspForm 𝒮ℒ 12) :
    heckeFun p f ∣[(12 : ℤ)] ModularGroup.T = heckeFun p f := by
  rw [heckeFun, SlashAction.add_slash, SlashAction.sum_slash]
  congr 1
  · rw [ModularForm.SL_slash, ← SlashAction.slash_mul]
    obtain ⟨γ, hγ⟩ := matInf_mul_T p
    rw [hγ, slash_SL_left]
  · refine Fintype.sum_equiv (Equiv.addRight (1 : ZMod p)) _ _ fun b ↦ ?_
    rw [ModularForm.SL_slash, ← SlashAction.slash_mul]
    obtain ⟨γ, hγ⟩ := matFin_mul_T p b
    rw [hγ, slash_SL_left]
    rfl

private lemma matInf_mul_S :
    matInf p * (ModularGroup.S : GL (Fin 2) ℝ) =
      (ModularGroup.S : GL (Fin 2) ℝ) * matFin p 0 := by
  apply Units.ext
  ext i j
  rw [Units.val_mul, Units.val_mul, Matrix.mul_apply, Matrix.mul_apply,
    Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [coe_SL_apply]
  fin_cases i <;> fin_cases j <;>
    simp [matInf, matFin, ModularGroup.S]

private lemma matFin_zero_mul_S :
    matFin p 0 * (ModularGroup.S : GL (Fin 2) ℝ) =
      (ModularGroup.S : GL (Fin 2) ℝ) * matInf p := by
  apply Units.ext
  ext i j
  rw [Units.val_mul, Units.val_mul, Matrix.mul_apply, Matrix.mul_apply,
    Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [coe_SL_apply]
  fin_cases i <;> fin_cases j <;>
    simp [matInf, matFin, ModularGroup.S]

private lemma matFin_nonzero_mul_S {b : ZMod p} (hb : b ≠ 0) :
    ∃ γ : SL(2, ℤ), matFin p b * (ModularGroup.S : GL (Fin 2) ℝ) =
      (γ : GL (Fin 2) ℝ) * matFin p (-b⁻¹) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hdvd : p ∣ b.val * (-b⁻¹).val + 1 := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, mul_neg, mul_inv_cancel₀ hb, neg_add_cancel]
  let k : ℕ := (b.val * (-b⁻¹).val + 1) / p
  have hk : p * k = b.val * (-b⁻¹).val + 1 := Nat.mul_div_cancel' hdvd
  have hk_int : (p : ℤ) * (k : ℤ) = (b.val : ℤ) * ((-b⁻¹).val : ℤ) + 1 := by exact_mod_cast hk
  have hk_real : (p : ℝ) * (k : ℝ) = (b.val : ℝ) * ((-b⁻¹).val : ℝ) + 1 := by exact_mod_cast hk
  have hdet : Matrix.det !![(b.val : ℤ), -(k : ℤ); (p : ℤ), -((-b⁻¹).val : ℤ)] = 1 := by
    simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linarith
  let γ : SL(2, ℤ) := ⟨!![(b.val : ℤ), -(k : ℤ); (p : ℤ), -((-b⁻¹).val : ℤ)], hdet⟩
  refine ⟨γ, ?_⟩
  apply Units.ext
  ext i j
  rw [Units.val_mul, Units.val_mul, Matrix.mul_apply, Matrix.mul_apply,
    Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [coe_SL_apply]
  fin_cases i <;> fin_cases j <;>
    simp [matFin, ModularGroup.S, γ, -ZMod.natCast_val] <;> linarith

private lemma heckeFun_S_invariant (f : CuspForm 𝒮ℒ 12) :
    heckeFun p f ∣[(12 : ℤ)] ModularGroup.S = heckeFun p f := by
  classical
  rw [heckeFun, SlashAction.add_slash, SlashAction.sum_slash]
  have hsplit_lhs : ∑ b : ZMod p, ((f : ℍ → ℂ) ∣[(12 : ℤ)] matFin p b) ∣[(12 : ℤ)] ModularGroup.S =
      ((f : ℍ → ℂ) ∣[(12 : ℤ)] matFin p 0) ∣[(12 : ℤ)] ModularGroup.S +
      ∑ b ∈ Finset.univ.erase (0 : ZMod p),
        ((f : ℍ → ℂ) ∣[(12 : ℤ)] matFin p b) ∣[(12 : ℤ)] ModularGroup.S :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))).symm
  have hsplit_rhs : ∑ b : ZMod p, ((f : ℍ → ℂ) ∣[(12 : ℤ)] matFin p b) =
      ((f : ℍ → ℂ) ∣[(12 : ℤ)] matFin p 0) +
      ∑ b ∈ Finset.univ.erase (0 : ZMod p), ((f : ℍ → ℂ) ∣[(12 : ℤ)] matFin p b) :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))).symm
  rw [hsplit_lhs, hsplit_rhs]
  have hinf : ((f : ℍ → ℂ) ∣[(12 : ℤ)] matInf p) ∣[(12 : ℤ)] ModularGroup.S =
      (f : ℍ → ℂ) ∣[(12 : ℤ)] matFin p 0 := by
    rw [ModularForm.SL_slash, ← SlashAction.slash_mul, matInf_mul_S, slash_SL_left]
  have hzero : ((f : ℍ → ℂ) ∣[(12 : ℤ)] matFin p 0) ∣[(12 : ℤ)] ModularGroup.S =
      (f : ℍ → ℂ) ∣[(12 : ℤ)] matInf p := by
    rw [ModularForm.SL_slash, ← SlashAction.slash_mul, matFin_zero_mul_S, slash_SL_left]
  have hrest : ∑ b ∈ Finset.univ.erase (0 : ZMod p),
        ((f : ℍ → ℂ) ∣[(12 : ℤ)] matFin p b) ∣[(12 : ℤ)] ModularGroup.S =
      ∑ b ∈ Finset.univ.erase (0 : ZMod p), ((f : ℍ → ℂ) ∣[(12 : ℤ)] matFin p b) := by
    refine Finset.sum_nbij (fun b : ZMod p ↦ -b⁻¹) ?_ ?_ ?_ ?_
    · intro b hb
      have hb0 : b ≠ 0 := (Finset.mem_erase.mp hb).1
      exact Finset.mem_erase.mpr ⟨neg_ne_zero.mpr (inv_ne_zero hb0), Finset.mem_univ _⟩
    · intro b₁ _ b₂ _ h
      have h1 : b₁⁻¹ = b₂⁻¹ := neg_inj.mp h
      exact inv_injective h1
    · intro b hb
      have hb0 : b ≠ 0 := (Finset.mem_erase.mp hb).1
      refine ⟨-b⁻¹, Finset.mem_erase.mpr ⟨neg_ne_zero.mpr (inv_ne_zero hb0), Finset.mem_univ _⟩, ?_⟩
      simp [inv_neg, neg_neg, inv_inv]
    · intro b hb
      have hb0 : b ≠ 0 := (Finset.mem_erase.mp hb).1
      rw [ModularForm.SL_slash, ← SlashAction.slash_mul]
      obtain ⟨γ, hγ⟩ := matFin_nonzero_mul_S p hb0
      rw [hγ, slash_SL_left]
  rw [hinf, hzero, hrest]
  abel

private lemma mdifferentiable_finset_sum {ι : Type*} (s : Finset ι) (g : ι → ℍ → ℂ)
    (hg : ∀ i ∈ s, MDiff (g i)) : MDiff (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [Finset.sum_empty]
    change MDiff (fun _ : ℍ ↦ (0 : ℂ))
    exact mdifferentiable_const
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private noncomputable def heckeCuspForm (f : CuspForm 𝒮ℒ 12) : CuspForm 𝒮ℒ 12 where
  toFun := heckeFun p f
  slash_action_eq' := by
    rintro _ ⟨γ, rfl⟩
    exact SlashInvariantForm.slash_action_generators_SL2Z
      (heckeFun_S_invariant p f) (heckeFun_T_invariant p f) γ
  holo' := by
    refine (f.holo'.slash 12 (matInf p)).add ?_
    exact mdifferentiable_finset_sum Finset.univ (fun b ↦ (f : ℍ → ℂ) ∣[(12 : ℤ)] matFin p b)
      fun b _ ↦ f.holo'.slash 12 (matFin p b)
  zero_at_cusps' := by
    intro c hc
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isZeroAt_iff_forall_SL2Z hc]
    intro γ _
    rw [SlashInvariantForm.slash_action_generators_SL2Z
      (heckeFun_S_invariant p f) (heckeFun_T_invariant p f) γ]
    have hzero : IsZeroAtImInfty (f : ℍ → ℂ) := CuspFormClass.zero_at_infty f
    have h1 : IsZeroAtImInfty ((f : ℍ → ℂ) ∣[(12 : ℤ)] matInf p) :=
      hzero.slash 12 (matInf_apply_10 p)
    have h2 : IsZeroAtImInfty (∑ b : ZMod p, (f : ℍ → ℂ) ∣[(12 : ℤ)] matFin p b) := by
      have hfun : (∑ b : ZMod p, (f : ℍ → ℂ) ∣[(12 : ℤ)] matFin p b) =
          fun τ : ℍ ↦ ∑ b : ZMod p, ((f : ℍ → ℂ) ∣[(12 : ℤ)] matFin p b) τ :=
        funext fun τ ↦ Finset.sum_apply τ _ _
      rw [hfun]
      have hsum : Tendsto (fun τ : ℍ ↦ ∑ b : ZMod p, ((f : ℍ → ℂ) ∣[(12 : ℤ)] matFin p b) τ)
          atImInfty (nhds (∑ _b : ZMod p, (0 : ℂ))) :=
        tendsto_finsetSum Finset.univ fun b _ ↦ hzero.slash 12 (matFin_apply_10 p b)
      simpa [IsZeroAtImInfty, ZeroAtFilter] using hsum
    simpa [heckeFun, IsZeroAtImInfty, ZeroAtFilter] using h1.add h2

/- Part 4: q-expansion of `heckeCuspForm` and proof of Mordell's recurrence -/

private lemma slash_matInf_apply (f : ℍ → ℂ) (τ : ℍ) :
    (f ∣[(12 : ℤ)] matInf p) τ = (p : ℂ) ^ 11 * f (matInf p • τ) := by
  rw [ModularForm.slash_apply, UpperHalfPlane.σ]
  have hdet : 0 < (matInf p).det.val := by rw [matInf_det]; exact p_pos p
  have hdenom : UpperHalfPlane.denom (matInf p) τ = 1 := by
    simp [UpperHalfPlane.denom, matInf]
  rw [if_pos hdet, ContinuousAlgEquiv.refl_apply, hdenom, one_zpow, mul_one,
    matInf_det, abs_of_pos (p_pos p), Complex.ofReal_natCast]
  norm_num
  ring

private lemma slash_matFin_apply (f : ℍ → ℂ) (b : ZMod p) (τ : ℍ) :
    (f ∣[(12 : ℤ)] matFin p b) τ = (p : ℂ)⁻¹ * f (matFin p b • τ) := by
  rw [ModularForm.slash_apply, UpperHalfPlane.σ]
  have hdet : 0 < (matFin p b).det.val := by rw [matFin_det]; exact p_pos p
  have hdenom : UpperHalfPlane.denom (matFin p b) τ = (p : ℂ) := by
    simp [UpperHalfPlane.denom, matFin]
  rw [if_pos hdet, ContinuousAlgEquiv.refl_apply, hdenom, matFin_det,
    abs_of_pos (p_pos p), Complex.ofReal_natCast]
  have hp0 : (p : ℂ) ≠ 0 := p_ne_zero_complex p
  have hzpow : ((p : ℂ) ^ (11 : ℤ)) * ((p : ℂ) ^ (-12 : ℤ)) = (p : ℂ)⁻¹ := by
    rw [← zpow_add₀ hp0]
    norm_num
  rw [show (12 : ℤ) - 1 = 11 by norm_num, mul_assoc, hzpow, mul_comm]

private lemma qParam_matInf_smul (τ : ℍ) :
    Periodic.qParam 1 (matInf p • τ : ℍ) = Periodic.qParam 1 τ ^ p := by
  have hdet : 0 < (matInf p).det.val := by rw [matInf_det]; exact p_pos p
  have hcoe : ((matInf p • τ : ℍ) : ℂ) = (p : ℂ) * τ := by
    rw [UpperHalfPlane.coe_smul_of_det_pos hdet]
    simp [UpperHalfPlane.num, UpperHalfPlane.denom, matInf]
  rw [Periodic.qParam, Periodic.qParam, hcoe, ← Complex.exp_nat_mul]
  congr 1
  simp [div_one]
  ring

private lemma qParam_matFin_smul (b : ZMod p) (τ : ℍ) :
    Periodic.qParam 1 (matFin p b • τ : ℍ) =
      Complex.exp (2 * π * Complex.I / p) ^ b.val * Complex.exp (2 * π * Complex.I * τ / p) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hdet : 0 < (matFin p b).det.val := by rw [matFin_det]; exact p_pos p
  have hcoe : ((matFin p b • τ : ℍ) : ℂ) = ((τ : ℂ) + (b.val : ℂ)) / (p : ℂ) := by
    rw [UpperHalfPlane.coe_smul_of_det_pos hdet]
    simp [UpperHalfPlane.num, UpperHalfPlane.denom, matFin, -ZMod.natCast_val]
  rw [Periodic.qParam, hcoe, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  simp only [Complex.ofReal_one, div_one]
  ring

private lemma root_of_unity_sum (r : ℕ) :
    (p : ℂ)⁻¹ * ∑ b : ZMod p, (Complex.exp (2 * π * Complex.I / p) ^ r) ^ b.val =
      if p ∣ r then 1 else 0 := by
  set ζ : ℂ := Complex.exp (2 * π * Complex.I / p)
  have hζp : ζ ^ p = 1 := by
    rw [← Complex.exp_nat_mul]
    have hp0 : (p : ℂ) ≠ 0 := p_ne_zero_complex p
    have : (p : ℂ) * (2 * π * Complex.I / p) = 2 * π * Complex.I := by field_simp
    rw [this, Complex.exp_two_pi_mul_I]
  have hsum_range : ∑ b : ZMod p, (ζ ^ r) ^ b.val = ∑ k ∈ Finset.range p, (ζ ^ r) ^ k := by
    have : NeZero p := ⟨hp.out.ne_zero⟩
    refine Finset.sum_nbij (fun b : ZMod p ↦ b.val) ?_ ?_ ?_ ?_
    · intro b _; exact Finset.mem_range.mpr (ZMod.val_lt b)
    · intro b₁ _ b₂ _ h; exact (ZMod.val_injective p) h
    · intro k hk
      refine ⟨(k : ZMod p), Finset.mem_univ _, ?_⟩
      exact ZMod.val_natCast_of_lt (Finset.mem_range.mp hk)
    · intro _ _; rfl
  rw [hsum_range]
  split_ifs with hdvd
  · obtain ⟨m, rfl⟩ := hdvd
    have hζr : ζ ^ (p * m) = 1 := by rw [pow_mul, hζp, one_pow]
    simp [hζr, p_ne_zero_complex p]
  · have hζr_ne : ζ ^ r ≠ 1 := by
      intro heq
      rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at heq
      obtain ⟨k, hk⟩ := heq
      have h2pi : (2 * π * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hp0 : (p : ℂ) ≠ 0 := p_ne_zero_complex p
      have hr : (r : ℂ) = (k : ℂ) * (p : ℂ) := by
        have h1 : (r : ℂ) * (2 * π * Complex.I / p) = (k : ℂ) * (2 * π * Complex.I) := hk
        have h2 : ((r : ℂ) / p) * (2 * π * Complex.I) = (k : ℂ) * (2 * π * Complex.I) := by
          linear_combination h1
        have h3 : (r : ℂ) / p = (k : ℂ) := mul_right_cancel₀ h2pi h2
        exact (div_eq_iff hp0).mp h3
      have hr_int : (r : ℤ) = k * (p : ℤ) := by exact_mod_cast hr
      have hdvd_int : (p : ℤ) ∣ (r : ℤ) := ⟨k, by linarith⟩
      exact hdvd (Int.ofNat_dvd.mp hdvd_int)
    rw [geom_sum_eq hζr_ne, ← pow_mul, mul_comm r p, pow_mul, hζp, one_pow, sub_self,
      zero_div, mul_zero]

private lemma qExpansion_heckeCuspForm_coeff (f : CuspForm 𝒮ℒ 12) (m : ℕ) :
    (qExpansion 1 (heckeCuspForm p f : ℍ → ℂ)).coeff m =
      (qExpansion 1 (f : ℍ → ℂ)).coeff (p * m) +
        if p ∣ m then (p : ℂ) ^ 11 * (qExpansion 1 (f : ℍ → ℂ)).coeff (m / p) else 0 := by
  let a : ℕ → ℂ := fun n ↦ (qExpansion 1 (f : ℍ → ℂ)).coeff n
  let c : ℕ → ℂ := fun n ↦ a (p * n) + if p ∣ n then (p : ℂ) ^ 11 * a (n / p) else 0
  symm
  refine ModularFormClass.qExpansion_coeff_unique one_pos one_mem_strictPeriods_SL
    (f := heckeCuspForm p f) (c := c) (fun τ ↦ ?_) m
  have hinj : Function.Injective (fun n : ℕ ↦ p * n) :=
    mul_right_injective₀ hp.out.ne_zero
  -- Term 1: ((f : ℍ → ℂ) ∣[12] matInf p) τ
  have hterm1 : HasSum
      (fun n : ℕ ↦ (if p ∣ n then (p : ℂ) ^ 11 * a (n / p) else 0) * Periodic.qParam 1 τ ^ n)
      (((f : ℍ → ℂ) ∣[(12 : ℤ)] matInf p) τ) := by
    have hbase := ModularForm.hasSum_qExpansion (f := f) one_pos one_mem_strictPeriods_SL
      (matInf p • τ)
    have hmul : HasSum
        (fun n : ℕ ↦ (p : ℂ) ^ 11 * (a n * Periodic.qParam 1 τ ^ (p * n)))
        (((f : ℍ → ℂ) ∣[(12 : ℤ)] matInf p) τ) := by
      rw [slash_matInf_apply]
      simpa [qParam_matInf_smul p τ, pow_mul] using hbase.mul_left ((p : ℂ) ^ 11)
    rw [← hinj.hasSum_iff]
    · convert hmul using 1
      ext n
      have hd : p ∣ p * n := dvd_mul_right p n
      simp [hd, Nat.mul_div_cancel_left n hp.out.pos, mul_assoc]
    · intro n hn
      have hnd : ¬ p ∣ n := by
        intro ⟨k, hk⟩
        exact hn ⟨k, hk.symm⟩
      simp [hnd]
  -- Term 2: (∑ b : ZMod p, ((f : ℍ → ℂ) ∣[12] matFin p b)) τ
  have hterm2 : HasSum
      (fun n : ℕ ↦ a (p * n) * Periodic.qParam 1 τ ^ n)
      ((∑ b : ZMod p, ((f : ℍ → ℂ) ∣[(12 : ℤ)] matFin p b)) τ) := by
    set ζ : ℂ := Complex.exp (2 * π * Complex.I / p)
    set w : ℂ := Complex.exp (2 * π * Complex.I * τ / p)
    have hwp : w ^ p = Periodic.qParam 1 τ := by
      rw [← Complex.exp_nat_mul, Periodic.qParam]
      congr 1
      have hp0 : (p : ℂ) ≠ 0 := p_ne_zero_complex p
      simp only [Complex.ofReal_one, div_one]
      field_simp
    have hb_sum : ∀ b : ZMod p, HasSum
        (fun r : ℕ ↦ a r * (ζ ^ r) ^ b.val * w ^ r) (f (matFin p b • τ)) := by
      intro b
      have hbase := ModularForm.hasSum_qExpansion (f := f) one_pos one_mem_strictPeriods_SL
        (matFin p b • τ)
      convert hbase using 1
      ext r
      dsimp only [a, ζ, w]
      rw [qParam_matFin_smul p b τ, mul_pow, ← pow_mul, ← pow_mul, mul_comm r b.val, mul_assoc]
    have hfin_sum := hasSum_sum (s := (Finset.univ : Finset (ZMod p)))
      (fun b _ ↦ hb_sum b)
    have hscaled : HasSum
        (fun r : ℕ ↦ ((p : ℂ)⁻¹ * ∑ b : ZMod p, (ζ ^ r) ^ b.val) * (a r * w ^ r))
        ((∑ b : ZMod p, ((f : ℍ → ℂ) ∣[(12 : ℤ)] matFin p b)) τ) := by
      have hval_eq : (∑ b : ZMod p, ((f : ℍ → ℂ) ∣[(12 : ℤ)] matFin p b)) τ =
          (p : ℂ)⁻¹ * ∑ b : ZMod p, f (matFin p b • τ) := by
        simp [Finset.sum_apply, slash_matFin_apply, Finset.mul_sum]
      rw [hval_eq]
      have hfun_eq : (fun r : ℕ ↦ (p : ℂ)⁻¹ * ∑ b : ZMod p, a r * (ζ ^ r) ^ b.val * w ^ r) =
          (fun r : ℕ ↦ ((p : ℂ)⁻¹ * ∑ b : ZMod p, (ζ ^ r) ^ b.val) * (a r * w ^ r)) := by
        ext r
        rw [← Finset.sum_mul, ← Finset.mul_sum]
        ring
      rw [← hfun_eq]
      exact hfin_sum.mul_left ((p : ℂ)⁻¹)
    have hsimp : HasSum
        (fun r : ℕ ↦ (if p ∣ r then a r * w ^ r else 0))
        ((∑ b : ZMod p, ((f : ℍ → ℂ) ∣[(12 : ℤ)] matFin p b)) τ) := by
      have hfun_eq : (fun r : ℕ ↦ ((p : ℂ)⁻¹ * ∑ b : ZMod p, (ζ ^ r) ^ b.val) * (a r * w ^ r)) =
          (fun r : ℕ ↦ if p ∣ r then a r * w ^ r else 0) := by
        ext r
        rw [root_of_unity_sum p r]
        split_ifs <;> ring
      rw [← hfun_eq]
      exact hscaled
    have hcomp : HasSum
        ((fun r : ℕ ↦ if p ∣ r then a r * w ^ r else 0) ∘ fun n : ℕ ↦ p * n)
        ((∑ b : ZMod p, ((f : ℍ → ℂ) ∣[(12 : ℤ)] matFin p b)) τ) :=
      (hinj.hasSum_iff (f := fun r : ℕ ↦ if p ∣ r then a r * w ^ r else 0) fun r hr ↦ by
        have hnd : ¬ p ∣ r := by
          intro ⟨k, hk⟩
          exact hr ⟨k, hk.symm⟩
        simp [hnd]).mpr hsimp
    have hfun_eq : ((fun r : ℕ ↦ if p ∣ r then a r * w ^ r else 0) ∘ fun n : ℕ ↦ p * n) =
        (fun n : ℕ ↦ a (p * n) * Periodic.qParam 1 τ ^ n) := by
      ext n
      have hd : p ∣ p * n := dvd_mul_right p n
      simp [hd, pow_mul, hwp]
    rw [← hfun_eq]
    exact hcomp
  have htotal := hterm1.add hterm2
  have hfun_eq : (fun n : ℕ ↦
      (if p ∣ n then (p : ℂ) ^ 11 * a (n / p) else 0) * Periodic.qParam 1 τ ^ n +
      a (p * n) * Periodic.qParam 1 τ ^ n) =
      (fun n : ℕ ↦ c n • Periodic.qParam 1 τ ^ n) := by
    ext n
    simp only [c, smul_eq_mul]
    ring
  rw [← hfun_eq]
  exact htotal

private lemma tau_hecke_relation (m : ℕ) :
    RamanujanTau.τ (p * m) +
      (if p ∣ m then (p : ℤ) ^ 11 * RamanujanTau.τ (m / p) else 0) =
      RamanujanTau.τ p * RamanujanTau.τ m := by
  obtain ⟨c, hc⟩ := cuspForm_weight12_eq_smul_discriminant
    (heckeCuspForm p CuspForm.discriminant)
  have hq : ∀ n : ℕ,
      (RamanujanTau.τ (p * n) : ℂ) +
        (if p ∣ n then (p : ℂ) ^ 11 * (RamanujanTau.τ (n / p) : ℂ) else 0) =
      c * (RamanujanTau.τ n : ℂ) := by
    intro n
    have h1 := qExpansion_heckeCuspForm_coeff p CuspForm.discriminant n
    have h2 : qExpansion 1 (heckeCuspForm p CuspForm.discriminant : ℍ → ℂ) =
        c • qExpansion 1 (CuspForm.discriminant : ℍ → ℂ) := by
      rw [hc]
      exact ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL c CuspForm.discriminant
    have h3 : (qExpansion 1 (heckeCuspForm p CuspForm.discriminant : ℍ → ℂ)).coeff n =
        c * (qExpansion 1 (CuspForm.discriminant : ℍ → ℂ)).coeff n := by
      rw [h2, map_smul, smul_eq_mul]
    rw [h3] at h1
    simp only [CuspForm.coe_discriminant, qExpansion_discriminant_coeff] at h1
    exact h1.symm
  have hc_val : c = (RamanujanTau.τ p : ℂ) := by
    have h1 := hq 1
    have hnd : ¬ p ∣ 1 := Nat.Prime.not_dvd_one hp.out
    simp [hnd, RamanujanTau.τ_one] at h1
    exact h1.symm
  have hm := hq m
  rw [hc_val] at hm
  apply Int.cast_injective (α := ℂ)
  push_cast
  split_ifs at hm ⊢ <;> simpa using hm

end Hecke

end RamanujanTauMordell

theorem OMA.solution : OMA.R_RamanujanTau_ramanujan_petersson_R3.H1 := by
  intro p hp k
  have hp' : Nat.Prime p := Nat.prime_iff.mpr hp
  have : Fact p.Prime := ⟨hp'⟩
  have hrel := RamanujanTauMordell.tau_hecke_relation p (p ^ (k + 1))
  have hdvd : p ∣ p ^ (k + 1) := dvd_pow_self p (Nat.succ_ne_zero k)
  have hmul : p * p ^ (k + 1) = p ^ (k + 2) := by
    rw [← pow_succ']
  have hdiv : p ^ (k + 1) / p = p ^ k := by
    rw [pow_succ', Nat.mul_div_cancel_left _ hp'.pos]
  rw [if_pos hdvd, hmul, hdiv] at hrel
  linarith
