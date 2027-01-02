import OMAStatements.S_mo_290501_c2
import Mathlib

-- Upstream: lefttosolve statements/mo-290501-c2.lean (declaration OMA.S_mo_290501_c2.main)

-- Credit: @TataSatyaPratheek
-- Proof. In ℤ⟦X⟧ with the coefficientwise topology, Mathlib's pentagonal number theorem gives
-- ∏_{n ≥ 1} (1 - Xⁿ) = P := Σ_{i ∈ ℤ} (-1)^i X^{pentagonal i}, and its partition generating
-- function G = Σ p(n) Xⁿ is the product ∏_{n ≥ 1} (1 + Σ_{j ≥ 1} X^{nj}). Factor by factor,
-- (1 - Xⁿ)(1 + Σ_{j ≥ 1} X^{nj}) = (1 - Xⁿ) Σ_{j ≥ 0} (Xⁿ)^j = 1, so P·G = 1. Taking the
-- coefficient of X^k in Σ_i (-1)^i X^{pentagonal i}·G = 1 gives Σ_{i ∈ ℤ} (-1)^i p(k - g_i) = 1_{k=0},
-- since g_i = pentagonal i = i(3i - 1)/2; the terms with |i| > k vanish because then g_i > k.

namespace W74mo290501

open OMA.S_mo_290501_c2 PowerSeries PowerSeries.WithPiTopology

/-- The generating function `Σ p(n) Xⁿ`. -/
noncomputable abbrev G : ℤ⟦X⟧ := Nat.Partition.genFun (fun _ _ => (1 : ℤ))

theorem coeff_G (n : ℕ) : coeff n G = (Fintype.card (Nat.Partition n) : ℤ) := by
  simp [G, Nat.Partition.coeff_genFun, Finsupp.prod]

theorem factor (i : ℕ) : ((1 : ℤ⟦X⟧) - X ^ (i + 1)) *
    (1 + ∑' j : ℕ, (fun _ _ => (1 : ℤ)) (i + 1) (j + 1) • (X : ℤ⟦X⟧) ^ ((i + 1) * (j + 1))) = 1 := by
  have h0 : constantCoeff ((X : ℤ⟦X⟧) ^ (i + 1)) = 0 := by simp
  have hs := summable_pow_of_constantCoeff_eq_zero h0
  have e : (1 : ℤ⟦X⟧) + ∑' j : ℕ, (fun _ _ => (1 : ℤ)) (i + 1) (j + 1) •
      (X : ℤ⟦X⟧) ^ ((i + 1) * (j + 1)) = ∑' j : ℕ, ((X : ℤ⟦X⟧) ^ (i + 1)) ^ j := by
    rw [hs.tsum_eq_zero_add]
    simp only [one_smul, pow_zero, pow_mul]
  rw [e, one_sub_mul_tsum_pow_of_constantCoeff_eq_zero h0]

theorem PG : pentagonalSeries ℤ * G = 1 := by
  have h := (hasProd_one_sub_X_pow ℤ).mul (Nat.Partition.hasProd_genFun (fun _ _ => (1 : ℤ)))
  have hfun : (fun i : ℕ => ((1 : ℤ⟦X⟧) - X ^ (i + 1)) *
      (1 + ∑' j : ℕ, (fun _ _ => (1 : ℤ)) (i + 1) (j + 1) • (X : ℤ⟦X⟧) ^ ((i + 1) * (j + 1)))) =
      fun _ => 1 := funext factor
  have h' : HasProd (fun _ : ℕ => (1 : ℤ⟦X⟧)) (pentagonalSeries ℤ * G) := by
    rw [← hfun]
    exact h
  exact h'.unique hasProd_one

theorem g_eq (i : ℤ) : g i = (pentagonal i : ℤ) := by
  rw [natCast_pentagonal]
  unfold g
  congr 1
  ring

theorem aux (k : ℕ) (i : ℤ) :
    coeff k (X ^ pentagonal i * G) = (p ((k : ℤ) - (pentagonal i : ℤ)) : ℤ) := by
  rw [coeff_X_pow_mul']
  unfold p
  split_ifs with h1 h2 h2
  · omega
  · have e : ((k : ℤ) - (pentagonal i : ℤ)).toNat = k - pentagonal i := by omega
    rw [coeff_G, e]
  · simp
  · omega

theorem term_eq (k : ℕ) (i : ℤ) :
    coeff k ((Int.negOnePow i : ℤ⟦X⟧) * X ^ pentagonal i * G) =
      (-1 : ℤ) ^ i.natAbs * (p ((k : ℤ) - g i) : ℤ) := by
  rw [Int.coe_negOnePow, mul_assoc, g_eq]
  rcases Nat.even_or_odd i.natAbs with h | h
  · rw [h.neg_one_pow, h.neg_one_pow, one_mul, one_mul]
    exact aux k i
  · rw [h.neg_one_pow, h.neg_one_pow, neg_one_mul, neg_one_mul, map_neg, aux k i]

end W74mo290501

open W74mo290501 OMA.S_mo_290501_c2 PowerSeries PowerSeries.WithPiTopology in
theorem OMA.solution : type_of% @OMA.S_mo_290501_c2.main := by
  intro k
  have hS := ((hasSum_pentagonalSeries ℤ).mul_right G).map (coeff k) (continuous_coeff ℤ k)
  rw [PG, coeff_one] at hS
  have hsupp : ∀ i ∉ Finset.Icc (-(k : ℤ)) k,
      (⇑(coeff k) ∘ fun i : ℤ => (Int.negOnePow i : ℤ⟦X⟧) * X ^ pentagonal i * G) i = 0 := by
    intro i hi
    rw [Function.comp_apply, term_eq]
    have hpk : (k : ℤ) - g i < 0 := by
      rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hi
      have h2 := two_mul_natCast_pentagonal i
      rw [g_eq]
      rcases hi with h | h
      · nlinarith [mul_nonneg (show (0 : ℤ) ≤ -i by omega) (show (0 : ℤ) ≤ -i - 1 by omega)]
      · nlinarith [mul_nonneg (show (0 : ℤ) ≤ i by omega) (show (0 : ℤ) ≤ i - 1 by omega)]
    simp [p, hpk]
  have hfin := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℤ) hsupp
  rw [hS.unique hfin]
  exact Finset.sum_congr rfl (fun i _ => (term_eq k i).symm)
