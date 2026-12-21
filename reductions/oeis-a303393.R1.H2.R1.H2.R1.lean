import OMAReductions.R_oeis_a303393_R1_H2_R1

-- Reduction oeis-a303393.R1.H2.R1.H2.R1 of step oeis-a303393.R1.H2.R1.H2
-- Credit: @para1lel

/-!
For a residual m, consider the divisor sum of the nonprincipal character mod 4
at 4m+1. One prime 3 mod 4 of odd valuation annihilates this sum. After
complementary pairing (H1) and exchanging the order of summation, the only
analytic input needed is H2, a strict excess of weighted congruence counts
at moduli 1 mod 4 over those at moduli 3 mod 4. Both characters and moduli
are independent of the two exponents. Positivity of this discrepancy is open.
-/
namespace OMA.R_oeis_a303393_R1_H2_R1_H2_R1
open ArithmeticFunction Finset
open scoped ArithmeticFunction.zeta

/-- Complementary divisor pairing. A square at the midpoint is counted once. -/
def H1 : Prop :=
  ∀ N : ℕ, N % 4 = 1 →
    (∑ d ∈ N.divisors, ZMod.χ₄ d) =
      ∑ d ∈ N.divisors, ZMod.χ₄ d *
        (if d^2 < N then 2 else if d^2 = N then 1 else 0)

/-- A single strict discrepancy between the 1 and 3 mod 4 classes of
small moduli. The inner sum involves only congruences, cutoffs and two
power sequences, with neither a primality nor a factorization test. -/
def H2 : Prop :=
  ∀ n : ℕ, 300 < n → ¬ 5 ∣ 4*n+1 →
    let L := range (Nat.log 5 n + 1)
    0 < ∑ d ∈ Icc 1 (Nat.sqrt (4*n+1)), ZMod.χ₄ d *
      ∑ ij ∈ L ×ˢ L,
        let s := 4*(5^ij.1+5^ij.2)
        if s ≡ 4*n+1 [MOD d] then
          (if d^2+s < 4*n+1 then 2 else if d^2+s = 4*n+1 then 1 else 0)
        else 0

theorem divisorSumZero {N q : ℕ} (nz : N ≠ 0) (hp : q.Prime) (mod : q%4 = 3)
    (odd : Odd (padicValNat q N)) : (∑ d ∈ N.divisors, ZMod.χ₄ d) = 0 := by
  let χ : ArithmeticFunction ℤ := ⟨fun n => ZMod.χ₄ n, by decide⟩
  let F : ArithmeticFunction ℤ := (↑ζ) * χ
  have hχ : χ.IsMultiplicative := by
    constructor
    · change ZMod.χ₄ ((1:ℕ) : ZMod 4) = 1
      simp
    intro u v _
    change ZMod.χ₄ ((↑(u*v:ℕ)):ZMod 4) = ZMod.χ₄ u * ZMod.χ₄ v
    rw [Nat.cast_mul,map_mul]
  have hf : F.IsMultiplicative := isMultiplicative_zeta.natCast.mul hχ
  have eq (n : ℕ) : F n = ∑ d ∈ n.divisors, ZMod.χ₄ d := coe_zeta_mul_apply
  have pe : F (q ^ N.factorization q) = 0 := by
    rw [eq,Nat.sum_divisors_prime_pow hp,Nat.factorization_def _ hp]
    simp only [Nat.cast_pow,map_pow,ZMod.χ₄_nat_three_mod_four mod]
    have h := geom_sum_mul (-1:ℤ) (padicValNat q N + 1)
    rw [pow_succ,odd.neg_one_pow] at h
    linarith
  have mul := hf.map_mul_of_coprime ((Nat.coprime_ordCompl hp nz).pow_left (N.factorization q))
  rw [Nat.ordProj_mul_ordCompl_eq_self,pe,zero_mul] at mul
  exact (eq N).symm.trans mul

/-- Expand one entry of the shifted divisor sum in the common range of
moduli. Infeasible shifts contribute zero, including at the square boundary. -/
theorem expandEntry (half : H1) (n s : ℕ) :
    (∑ d ∈ Icc 1 (Nat.sqrt (4*n+1)), ZMod.χ₄ d *
       (if 4*s ≡ 4*n+1 [MOD d] then
         (if d^2+4*s < 4*n+1 then 2 else if d^2+4*s = 4*n+1 then 1 else 0)
        else 0)) =
    (if s ≤ n then ∑ d ∈ (4*(n-s)+1).divisors, ZMod.χ₄ d else (0:ℤ)) := by
  split_ifs with h
  · let N := 4*(n-s)+1
    have eql : 4*n+1 - 4*s = N := by unfold N;omega
    have nle : N ≤ 4*n+1 := by unfold N;omega
    have dvd (d : ℕ) : (4*s ≡ 4*n+1 [MOD d]) ↔ d ∣ N := by
      rw [Nat.modEq_iff_dvd' (by omega : 4*s ≤ 4*n+1),eql]
    rw [half N (by unfold N;omega)]
    let f := fun d : ℕ => ZMod.χ₄ d * (if d^2<N then (2:ℤ) else if d^2=N then 1 else 0)
    let A := Icc 1 (Nat.sqrt (4*n+1))
    have sub : A.filter (fun d => d ∣ N) ⊆ N.divisors := by
      intro d hd
      exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2,by unfold N;omega⟩
    calc
      _ = ∑ d ∈ A.filter (fun d => d ∣ N), f d := by
        rw [sum_filter]
        refine sum_congr rfl fun d _ => ?_
        simp only [dvd]
        unfold f
        split
        · congr 1; split_ifs <;> omega
        · simp
      _ = _ := by
        apply sum_subset sub
        intro d hd hnot
        have nd := (Nat.mem_divisors.mp hd).1
        have gt : N < d^2 := by
          by_contra! le
          exact hnot (mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,
            Nat.le_sqrt.mpr (by simpa [sq] using le.trans nle)⟩,nd⟩)
        simp [f,gt.not_gt,gt.ne']
  · apply sum_eq_zero
    intro d _
    have hi : 4*n+1 < d^2+4*s := by omega
    simp [hi.not_gt,hi.ne']

theorem main : H1 → H2 → OMA.R_oeis_a303393_R1_H2_R1.H2 := by
  intro half pos n hn hn5
  by_contra missing
  have h := pos n hn hn5
  dsimp only at h
  simp_rw [mul_sum] at h
  rw [sum_comm] at h
  apply h.ne'
  apply sum_eq_zero
  intro ij _
  rw [expandEntry half]
  split
  · rename_i hs
    by_contra nz
    apply missing
    refine ⟨ij.1,ij.2, n-(5^ij.1+5^ij.2),by omega,?_⟩
    intro q hq mod
    by_contra ne
    exact nz (divisorSumZero (by omega) (Nat.prime_of_mem_primeFactors hq) mod
      (Nat.not_even_iff_odd.mp ne))
  · rfl
end OMA.R_oeis_a303393_R1_H2_R1_H2_R1
