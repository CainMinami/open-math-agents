import OMAReductions.R_oeis_a395792_R2
import Mathlib

/-!
Step oeis-a395792.R2.H2 of the reduction by @edzhuang.
Source: https://oeis.org/A395792
Credit: Sudharsan Rajendiran (sequence), Aied Sulaiman (density conjecture).

An exceptional term has odd divisor sum. The prime-power expansion then
forces every odd prime to occur to even order.
-/

open OMA.S_oeis_a395792

private theorem even_geometric_pairs {p : ℕ} (hp : Odd p) (m : ℕ) :
    Even (∑ i ∈ Finset.range (2 * m), p ^ i) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, add_assoc]
    exact ih.add (hp.pow.add_odd hp.pow)

private theorem divisor_sum_shape :
    ∀ k : ℕ, ¬ 2 ∣ sigma k → ∃ t : ℕ, k = t * t ∨ k = 2 * (t * t) := by
  apply Nat.recOnPrimeCoprime
  · intro _
    exact ⟨0, Or.inl rfl⟩
  · intro p n hp h
    obtain ⟨m, hm | hm⟩ := Nat.even_or_odd' n
    · exact ⟨p ^ m, Or.inl (by rw [hm, two_mul, pow_add])⟩
    rcases hp.eq_two_or_odd with htwo | hodd
    · exact ⟨p ^ m, Or.inr (by rw [hm, pow_succ, two_mul, pow_add, htwo, mul_comm])⟩
    exfalso
    apply h
    unfold sigma
    rw [← ArithmeticFunction.sigma_one_apply,
      ArithmeticFunction.sigma_one_apply_prime_pow hp, hm, ← even_iff_two_dvd]
    rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega]
    exact even_geometric_pairs (Nat.odd_iff.mpr hodd) _
  · intro a b _ _ hab ha hb h
    have hmul : sigma (a * b) = sigma a * sigma b := hab.sum_divisors_mul
    rw [hmul] at h
    obtain ⟨x, hx⟩ := ha (fun d => h (dvd_mul_of_dvd_left d _))
    obtain ⟨y, hy⟩ := hb (fun d => h (dvd_mul_of_dvd_right d _))
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact ⟨x * y, Or.inl (by ring)⟩
    · exact ⟨x * y, Or.inr (by ring)⟩
    · exact ⟨x * y, Or.inr (by ring)⟩
    · exact ⟨2 * x * y, Or.inl (by ring)⟩

theorem OMA.solution : OMA.R_oeis_a395792_R2.H2 := by
  intro N
  let S := Set.Iic N.sqrt
  let A := (fun t : ℕ => t * t) '' S
  let B := (fun t : ℕ => 2 * (t * t)) '' S
  have fs : S.Finite := Set.finite_Iic _
  have sub : {k : ℕ | k ≤ N ∧ InSeq k ∧ Nat.gcd k (sigma k) ≠ 2} ⊆ A ∪ B := by
    rintro k ⟨hk, ⟨_, hp, hg⟩, hne⟩
    have he : 2 ∣ k := Nat.dvd_of_mod_eq_zero (by
      rcases hp.eq_two_or_odd with h | h <;> omega)
    have ho := hg.eq_two_or_odd.resolve_left hne
    have hs : ¬ 2 ∣ sigma k := by
      intro hd
      have := Nat.mod_eq_zero_of_dvd (Nat.dvd_gcd he hd)
      omega
    obtain ⟨t, ht | ht⟩ := divisor_sum_shape k hs
    · exact Or.inl ⟨t, Nat.le_sqrt.mpr (by omega), ht.symm⟩
    · exact Or.inr ⟨t, Nat.le_sqrt.mpr (by omega), ht.symm⟩
  calc
    _ ≤ (A ∪ B).ncard := Set.ncard_le_ncard sub ((fs.image _).union (fs.image _))
    _ ≤ A.ncard + B.ncard := Set.ncard_union_le _ _
    _ ≤ S.ncard + S.ncard := add_le_add (Set.ncard_image_le fs) (Set.ncard_image_le fs)
    _ = _ := by rw [two_mul, show S.ncard = N.sqrt + 1 from Set.ncard_Iic_nat _]
