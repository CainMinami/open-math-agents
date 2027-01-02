import OMAStatements.S_oeis_a030229_c2

-- Upstream: lefttosolve statements/oeis-a030229-c2.lean (declaration OMA.S_oeis_a030229_c2.main)
-- Credit: @TataSatyaPratheek
-- M N is lower unitriangular (j+1 | i+1 forces j <= i), so det M N = 1.
-- The vector w(k) = μ(k+1) satisfies M w = e_1, since (M w)(n) = Σ_{d | n} μ(d) = [n = 1]
-- (every divisor of n <= N is an index). Hence the first column of (M N)⁻¹ is w, and
-- (M N)⁻¹(a, 1) = μ(a) = (-1)^Ω(a) = (-1)^#primeFactors(a) = 1 for squarefree a with an
-- even number of prime factors.

namespace OMA.P_oeis_a030229_c2

open ArithmeticFunction Matrix OMA.S_oeis_a030229_c2
open scoped ArithmeticFunction.Moebius

theorem detM (N : ℕ) : (M N).det = 1 := by
  rw [det_of_isLowerTriangular]
  · exact Finset.prod_eq_one fun i _ => by simp [M]
  · intro i j hij
    have hlt : (i : ℕ) < j := hij
    simp only [M]
    rw [if_neg]
    intro h
    have := Nat.le_of_dvd (by omega) h
    omega

theorem divsum (N n : ℕ) (hn : 0 < n) (hnN : n ≤ N) :
    ∑ k : Fin N, (if (k : ℕ) + 1 ∣ n then ((μ ((k : ℕ) + 1) : ℤ) : ℚ) else 0)
      = if n = 1 then 1 else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun k => if k + 1 ∣ n then ((μ (k + 1) : ℤ) : ℚ) else 0)]
  have hshift := Finset.sum_range_succ' (fun d => if d ∣ n then ((μ d : ℤ) : ℚ) else 0) N
  have h0 : (if (0 : ℕ) ∣ n then ((μ 0 : ℤ) : ℚ) else 0) = 0 := by
    rw [if_neg]; rw [Nat.zero_dvd]; omega
  rw [h0, add_zero] at hshift
  rw [← hshift, ← Finset.sum_filter]
  have hf : (Finset.range (N + 1)).filter (· ∣ n) = n.divisors := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_range, Nat.mem_divisors]
    constructor
    · rintro ⟨_, h⟩; exact ⟨h, by omega⟩
    · rintro ⟨h, _⟩; exact ⟨by have := Nat.le_of_dvd hn h; omega, h⟩
  rw [hf]
  have := congrArg (fun f : ArithmeticFunction ℚ => f n) (coe_zeta_mul_coe_moebius (R := ℚ))
  simp only [coe_zeta_mul_apply, intCoe_apply, ArithmeticFunction.one_apply] at this
  exact this

theorem col (N : ℕ) (i : Fin N) (h0 : 0 < N) :
    (M N)⁻¹ i ⟨0, h0⟩ = ((μ ((i : ℕ) + 1) : ℤ) : ℚ) := by
  set w : Fin N → ℚ := fun k => ((μ ((k : ℕ) + 1) : ℤ) : ℚ) with hwdef
  have hw : M N *ᵥ w = Pi.single ⟨0, h0⟩ 1 := by
    funext r
    simp only [mulVec, dotProduct, M, hwdef, ite_mul, one_mul, zero_mul]
    rw [divsum N ((r : ℕ) + 1) (by omega) (by omega), Pi.single_apply]
    by_cases hr : (r : ℕ) = 0
    · rw [if_pos (by omega), if_pos (Fin.ext hr)]
    · rw [if_neg (by omega), if_neg (fun h => hr (by rw [h]))]
  have hunit : IsUnit (M N).det := by rw [detM]; exact isUnit_one
  have key : (M N)⁻¹ *ᵥ (M N *ᵥ w) = w := by
    rw [mulVec_mulVec, nonsing_inv_mul _ hunit, one_mulVec]
  rw [hw, mulVec_single_one] at key
  exact congrFun key i

theorem mu_one (a : ℕ) (ha : a ∈ A030229) : μ a = 1 := by
  obtain ⟨hpos, hsq, hev⟩ := ha
  rw [moebius_apply_of_squarefree hsq, cardFactors_apply]
  have hnd := (Nat.squarefree_iff_nodup_primeFactorsList (by omega)).mp hsq
  rw [← List.toFinset_card_of_nodup hnd, Nat.toFinset_factors]
  exact hev.neg_one_pow

end OMA.P_oeis_a030229_c2

open OMA.P_oeis_a030229_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a030229_c2.main := by
  intro N a ha hN
  have hpos := ha.1
  rw [col N ⟨a - 1, by omega⟩ (by omega)]
  have : a - 1 + 1 = a := by omega
  simp only [this, mu_one a ha, Int.cast_one]
