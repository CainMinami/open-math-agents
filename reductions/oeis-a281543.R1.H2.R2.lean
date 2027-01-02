import OMAReductions.R_oeis_a281543_R1

-- Credit: @djinyus
-- Source: https://oeis.org/A281543
-- A two-class sieve for primitive partitions, with the ramified prime removed.

namespace OMA.R_oeis_a281543_R1_H2_R2

open OMA.S_oeis_a281543 Finset

/-- Pointwise criterion. Only split primes below the sum and not dividing it matter. -/
def H1 : Prop :=
  ∀ x y : ℕ, 0 < x → 0 < y → 5 ≤ x + y →
    (((x ^ 2 + y ^ 2).Prime ∨ (2 ∣ x ^ 2 + y ^ 2 ∧ ((x ^ 2 + y ^ 2) / 2).Prime)) ↔
    x.Coprime y ∧ ∀ p : ℕ, p.Prime → p < x + y → p % 4 = 1 → ¬ p ∣ x + y →
      ¬ p ∣ x ^ 2 + y ^ 2)

/-- Noncoverage of the reduced residues in the lower half-interval by the two
classes 2x = n ± rn for each split prime, where r is a square root of -1. -/
def H2 : Prop :=
  ∀ n : ℕ, 10000 < n → ∃ x : ℕ, 1 ≤ x ∧ 2 * x ≤ n ∧ x.Coprime n ∧
    ∀ p : ℕ, p.Prime → p < n → p % 4 = 1 → ¬ p ∣ n →
      ∃ r : ZMod p, r ^ 2 = -1 ∧
        2 * (x : ZMod p) - n ≠ r * n ∧ 2 * (x : ZMod p) - n ≠ -(r * n)

theorem primitive_four {x y : ℕ} (h : x.Coprime y) : ¬ 4 ∣ x ^ 2 + y ^ 2 := by
  intro hd
  have even_sq (z : ℕ) : z ^ 2 % 4 = 0 ∧ 2 ∣ z ∨ z ^ 2 % 4 = 1 := by
    rw [Nat.pow_mod z 2 4]
    have hz := Nat.mod_lt z (by decide : 0 < 4)
    interval_cases h : z % 4 <;> norm_num <;> omega
  have he := Nat.dvd_iff_mod_eq_zero.mp hd
  rw [Nat.add_mod] at he
  have hx := even_sq x
  have hy := even_sq y
  have g : 2 ∣ x.gcd y := Nat.dvd_gcd (by omega) (by omega)
  rw [h.gcd_eq_one] at g
  omega

theorem primitive_sum {x y p : ℕ} (h : x.Coprime y) (hp : p.Prime)
    (hne : p ≠ 2) (hd : p ∣ x ^ 2 + y ^ 2) : ¬ p ∣ x + y := by
  intro hs
  have : Fact p.Prime := ⟨hp⟩
  have h2 : (2 : ZMod p) ≠ 0 := by
    have nd : ¬ p ∣ 2 := by
      intro e
      exact hne (((Nat.dvd_prime Nat.prime_two).mp e).resolve_left hp.ne_one)
    simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp nd
  have a := (ZMod.natCast_eq_zero_iff _ _).mpr hs
  have b := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at a b
  have hx : (x : ZMod p) = 0 := by
    have hsq : (2 : ZMod p) * (x : ZMod p) ^ 2 = 0 := by
      linear_combination ((x : ZMod p) - y) * a + b
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hsq).resolve_left h2)
  have dx := (ZMod.natCast_eq_zero_iff x p).mp hx
  have g := Nat.dvd_gcd dx ((Nat.dvd_add_iff_right dx).mpr hs)
  rw [h.gcd_eq_one] at g
  exact hp.not_dvd_one g

theorem local_test : H1 := by
  intro x y hx hy hn
  let M := x ^ 2 + y ^ 2
  have big : 2 * (x + y) < M := by
    unfold M
    have h : 2 * x * y ≤ x ^ 2 + y ^ 2 := by
      exact_mod_cast (show 2 * (x : ℤ) * y ≤ (x : ℤ) ^ 2 + (y : ℤ) ^ 2 by
        nlinarith [sq_nonneg ((x : ℤ) - y)])
    nlinarith [Nat.mul_le_mul_right (x + y) hn]
  have small : M < (x + y) ^ 2 := by unfold M; nlinarith
  constructor
  · intro h
    have avoid (p : ℕ) (hp : p.Prime) (hlt : p < x + y) (hd : p ∣ M) : p = 2 := by
      rcases h with q | ⟨he,q⟩
      · have := ((Nat.dvd_prime q).mp hd).resolve_left hp.ne_one
        change p = M at this
        omega
      · have hm : M = 2 * (M / 2) := (Nat.mul_div_cancel' he).symm
        rw [hm] at hd
        rcases hp.dvd_mul.mp hd with d | d
        · exact ((Nat.dvd_prime Nat.prime_two).mp d).resolve_left hp.ne_one
        · have := ((Nat.dvd_prime q).mp d).resolve_left hp.ne_one
          change p = M / 2 at this
          omega
    refine ⟨?_, fun p hp hlt h4 _ hd => by have := avoid p hp hlt hd; omega⟩
    by_contra nc
    let p := (x.gcd y).minFac
    have hp : p.Prime := Nat.minFac_prime nc
    have dx : p ∣ x := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left _ _)
    have dy : p ∣ y := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right _ _)
    have d : p ^ 2 ∣ M := dvd_add (pow_dvd_pow_of_dvd dx _) (pow_dvd_pow_of_dvd dy _)
    have e := avoid p hp (by have := Nat.le_of_dvd hx dx; omega)
      (dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) d)
    rw [e] at d
    change 4 ∣ M at d
    rcases h with q | ⟨_,q⟩
    · have h2 := (Nat.dvd_prime q).mp d
      change 4 = 1 ∨ 4 = M at h2
      omega
    · have h2 : 2 ∣ M / 2 := by omega
      have hh := (Nat.dvd_prime q).mp h2
      change 2 = 1 ∨ 2 = M / 2 at hh
      omega
  · rintro ⟨hc, hs⟩
    have test (m : ℕ) (hm : m ∣ M) (ho : ¬ 2 ∣ m) (hl : 1 < m) : m.Prime := by
      by_contra np
      let p := m.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have : Fact p.Prime := ⟨hp⟩
      have dp : p ∣ m := Nat.minFac_dvd _
      have d := dp.trans hm
      have ne : p ≠ 2 := by intro e; exact ho (e ▸ dp)
      have lt : p < x + y := by
        have hpp : p ^ 2 ≤ m := Nat.minFac_sq_le_self (by omega) np
        have hm' := Nat.le_of_dvd (by omega : 0 < M) hm
        nlinarith
      have hr := ZMod.exists_sq_eq_neg_one_iff.mp (ZMod.isSquare_neg_one_of_dvd d
        (ZMod.isSquare_neg_one_of_eq_sq_add_sq_of_coprime rfl hc))
      have odd := hp.eq_two_or_odd.resolve_left ne
      exact hs p hp lt (by omega) (primitive_sum hc hp ne d) d
    by_cases he : 2 ∣ M
    · have h4 : ¬ 4 ∣ M := primitive_four hc
      exact Or.inr ⟨he, test (M / 2) (Nat.div_dvd_of_dvd he) (by omega) (by omega)⟩
    · exact Or.inl (test M dvd_rfl he (by omega))

theorem two_classes (x y p : ℕ) (hp : p.Prime) (h4 : p % 4 = 1) :
    (¬ p ∣ x ^ 2 + y ^ 2) ↔
      ∃ r : ZMod p, r ^ 2 = -1 ∧
        2 * (x : ZMod p) - (↑(x + y : ℕ)) ≠ r * ↑(x + y : ℕ) ∧
        2 * (x : ZMod p) - (↑(x + y : ℕ)) ≠ -(r * ↑(x + y : ℕ)) := by
  have : Fact p.Prime := ⟨hp⟩
  have h2 : (2 : ZMod p) ≠ 0 := by
    have nd : ¬ p ∣ 2 := by
      intro e
      have := ((Nat.dvd_prime Nat.prime_two).mp e).resolve_left hp.ne_one
      omega
    simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp nd
  have roots (r : ZMod p) (hr : r ^ 2 = -1) :
      p ∣ x ^ 2 + y ^ 2 ↔
        2 * (x : ZMod p) - ↑(x + y : ℕ) = r * ↑(x + y : ℕ) ∨
        2 * (x : ZMod p) - ↑(x + y : ℕ) = -(r * ↑(x + y : ℕ)) := by
    rw [← ZMod.natCast_eq_zero_iff, ← sq_eq_sq_iff_eq_or_eq_neg, mul_pow r, hr]
    push_cast
    constructor
    · intro hd
      linear_combination 2 * hd
    · intro hd
      exact (mul_eq_zero.mp (show (2 : ZMod p) * ((x : ZMod p) ^ 2 + (y : ZMod p) ^ 2) = 0
        from by linear_combination hd)).resolve_left h2
  constructor
  · intro hn
    obtain ⟨r, hr⟩ := ZMod.exists_sq_eq_neg_one_iff (p := p) |>.mpr (by omega)
    have h : r ^ 2 = -1 := by rw [pow_two]; exact hr.symm
    exact ⟨r, h, not_or.mp (mt (roots r h).mpr hn)⟩
  · rintro ⟨r, hr, h⟩
    exact mt (roots r hr).mp (not_or.mpr h)

theorem main : H1 → H2 → OMA.R_oeis_a281543_R1.H2 := by
  intro test cover n hn
  obtain ⟨x, hx, hhalf, hc, hr⟩ := cover n hn
  let y := n - x
  have he : x + y = n := by unfold y; omega
  have cop : x.Coprime y := Nat.coprime_add_self_right.mp (by rwa [add_comm, he])
  apply Finset.card_pos.mpr
  refine ⟨(x, y), mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨hx, by omega⟩,
    mem_Icc.mpr ⟨by omega, by omega⟩⟩, ?_⟩⟩
  refine ⟨by omega, he, (test x y hx (by omega) (by omega)).mpr ⟨cop, ?_⟩⟩
  intro p hp hlt h4 nd
  apply (two_classes x y p hp h4).mpr
  rw [he] at hlt nd ⊢
  exact hr p hp hlt h4 nd

theorem necessary (h : OMA.R_oeis_a281543_R1.H2) : H2 := by
  intro n hn
  obtain ⟨⟨x, y⟩, hf⟩ := Finset.card_pos.mp (h n hn)
  obtain ⟨hb, hxy, he, good⟩ := mem_filter.mp hf
  obtain ⟨hx, hy⟩ := mem_product.mp hb
  have hx' : 1 ≤ x := (mem_Icc.mp hx).1
  have hy' : 1 ≤ y := (mem_Icc.mp hy).1
  change x ≤ y at hxy
  change x + y = n at he
  subst n
  obtain ⟨cop, ht⟩ := (local_test x y hx' hy' (by omega)).mp good
  refine ⟨x, hx', by omega, ?_, fun p hp hlt h4 nd =>
    (two_classes x y p hp h4).mp (ht p hp hlt h4 nd)⟩
  rw [add_comm]
  exact Nat.coprime_add_self_right.mpr cop

end OMA.R_oeis_a281543_R1_H2_R2
