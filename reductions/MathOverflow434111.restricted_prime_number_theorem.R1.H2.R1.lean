import OMAReductions.R_MathOverflow434111_restricted_prime_number_theorem_R1

/-!
Sieve each prefix sum at its own cube root. The exact correction to the
rough count is a count of prime pairs in the region p ≤ q < p² whose
product occurs as a prefix sum. Squares are included, cubes excluded.
-/

-- Reduction MathOverflow434111.restricted_prime_number_theorem.R1.H2.R1 of step MathOverflow434111.restricted_prime_number_theorem.R1.H2
-- Credit: @winsid96

namespace OMA.R_MathOverflow434111_restricted_prime_number_theorem_R1_H2_R1

open Filter MathOverflow434111
open scoped Topology

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/25819cc3c45f622f677773c564da0d9889a7be3a/reductions/oeis-a219864.R1.H2.R1.lean#L20-L40 (via LTS Wiki)
private theorem semiprime_of_rough_composite {m : ℕ} (hm : 1 < m) (hc : ¬m.Prime)
    (hrough : m < m.minFac ^ 3) :
    ∃ s : ℕ, s.Prime ∧ m.minFac ≤ s ∧ m = m.minFac * s := by
  let s := m / m.minFac
  have hfac : m = m.minFac * s := (Nat.mul_div_cancel' (Nat.minFac_dvd m)).symm
  have hrs : m.minFac ≤ s := Nat.minFac_le_div (by omega) hc
  have hrp : m.minFac.Prime := Nat.minFac_prime (by omega)
  refine ⟨s, ?_, hrs, hfac⟩
  by_contra hsp
  have hs2 := hrp.two_le.trans hrs
  have hsd : s ∣ m := ⟨m.minFac, by simpa [Nat.mul_comm] using hfac⟩
  have hsmall : m.minFac ≤ s.minFac :=
    Nat.minFac_le_of_dvd (Nat.minFac_prime (show s ≠ 1 by omega)).two_le
      ((Nat.minFac_dvd s).trans hsd)
  have hsq : m.minFac ^ 2 ≤ s :=
    (Nat.pow_le_pow_left hsmall 2).trans (Nat.minFac_sq_le_self (by omega) hsp)
  have hcube : m.minFac ^ 3 ≤ m := calc
    m.minFac ^ 3 = m.minFac * m.minFac ^ 2 := by rw [pow_succ']
    _ ≤ m.minFac * s := Nat.mul_le_mul_left _ hsq
    _ = m := hfac.symm
  exact (not_le_of_gt hrough) hcube

private theorem prefix_strict : StrictMono S := by
  apply strictMono_nat_of_lt_succ
  intro n
  unfold S
  rw [Finset.sum_range_succ]
  exact Nat.lt_add_of_pos_right (Nat.prime_nth_prime n).pos

private theorem prefix_large {k : ℕ} (hk : 1 ≤ k) : 1 < S k := by
  have hs : S 1 = 2 := by simp [S, Nat.nth_prime_zero_eq_two]
  exact lt_of_lt_of_le (by rw [hs]; decide : 1 < S 1) (prefix_strict.monotone hk)

private theorem first_factor {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hle : p ≤ q) :
    (p*q).minFac = p := by
  have hgt : 1 < p*q := hp.one_lt.trans_le (Nat.le_mul_of_pos_right _ hq.pos)
  have hd := Nat.minFac_prime (show p*q ≠ 1 by omega)
  have hupper := Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right p q)
  rcases hd.dvd_mul.mp (Nat.minFac_dvd (p*q)) with h | h
  · exact (Nat.prime_dvd_prime_iff_eq hd hp).mp h
  · exact le_antisymm hupper (hle.trans ((Nat.prime_dvd_prime_iff_eq hd hq).mp h).symm.le)

private theorem rough_prime {m : ℕ} (h : m.Prime) : m < m.minFac ^ 3 := by
  rw [h.minFac_eq]
  exact (pow_one m).symm.trans_lt (pow_lt_pow_right₀ h.one_lt (by decide : 1 < 3))

private theorem pair_count (n : ℕ) :
    (((Finset.Icc 1 n).filter fun k => S k < (S k).minFac ^ 3).filter fun k => ¬ (S k).Prime).card =
      (((Finset.Icc 2 (S n).sqrt) ×ˢ (Finset.Icc 2 (S n))).filter fun z =>
        z.1.Prime ∧ z.2.Prime ∧ z.1 ≤ z.2 ∧ z.2 < z.1 ^ 2 ∧
          z.1 * z.2 ∈ (Finset.Icc 1 n).image S).card := by
  let f := fun k => ((S k).minFac, S k / (S k).minFac)
  have recover (k : ℕ) : (f k).1 * (f k).2 = S k := Nat.mul_div_cancel' (Nat.minFac_dvd _)
  refine Finset.card_bij (fun k _ => f k) ?_ ?_ ?_
  · intro k hk
    obtain ⟨hk', hcomp⟩ := Finset.mem_filter.mp hk
    obtain ⟨hkin, hrough⟩ := Finset.mem_filter.mp hk'
    obtain ⟨hkl, hkn⟩ := Finset.mem_Icc.mp hkin
    have hm := prefix_large hkl
    have hp := Nat.minFac_prime (show S k ≠ 1 by omega)
    obtain ⟨q, hq, hle, he⟩ := semiprime_of_rough_composite hm hcomp hrough
    have hq' : S k / (S k).minFac = q :=
      Nat.eq_of_mul_eq_mul_left hp.pos ((recover k).trans he)
    have hlt : q < (S k).minFac ^ 2 := by
      apply (mul_lt_mul_iff_right₀ hp.pos).mp
      rw [← he, ← pow_succ']
      exact hrough
    have hbound := prefix_strict.monotone hkn
    have hu : (S k).minFac * q ≤ S n := he.symm.trans_le hbound
    have hps := Nat.le_sqrt.mpr ((Nat.mul_le_mul_left _ hle).trans hu)
    have hqs := (Nat.le_mul_of_pos_left q hp.pos).trans hu
    change ((S k).minFac, S k / (S k).minFac) ∈ _
    rw [hq']
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨hp.two_le, hps⟩, Finset.mem_Icc.mpr ⟨hq.two_le, hqs⟩⟩,
      hp, hq, hle, hlt, Finset.mem_image.mpr ⟨k, hkin, he⟩⟩
  · intro i _ j _ he
    apply prefix_strict.injective
    rw [← recover i, ← recover j, he]
  · rintro ⟨p, q⟩ hz
    obtain ⟨_, hp, hq, hle, hlt, him⟩ := Finset.mem_filter.mp hz
    obtain ⟨k, hk, he⟩ := Finset.mem_image.mp him
    change S k = p * q at he
    have hf : (S k).minFac = p := by rw [he, first_factor hp hq hle]
    have hrough : S k < (S k).minFac ^ 3 := by
      rw [hf, he, pow_succ']
      exact Nat.mul_lt_mul_of_pos_left hlt hp.pos
    have hc : ¬ (S k).Prime := by
      rw [he]
      exact Nat.not_prime_mul hp.ne_one hq.ne_one
    refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hk, hrough⟩, hc⟩, ?_⟩
    refine Prod.ext hf ?_
    exact Nat.eq_of_mul_eq_mul_left hp.pos (by
      change p * (f k).2 = p * q
      exact (congrArg (fun a => a * (f k).2) hf.symm).trans ((recover k).trans he))

theorem rough_identity (n : ℕ) :
    ((Finset.Icc 1 n).filter fun k => S k < (S k).minFac ^ 3).card =
      piRestricted n + (((Finset.Icc 2 (S n).sqrt) ×ˢ (Finset.Icc 2 (S n))).filter fun z =>
        z.1.Prime ∧ z.2.Prime ∧ z.1 ≤ z.2 ∧ z.2 < z.1 ^ 2 ∧
          z.1 * z.2 ∈ (Finset.Icc 1 n).image S).card := by
  let T := ((Finset.Icc 1 n).filter fun k => S k < (S k).minFac ^ 3)
  have h := T.card_filter_add_card_filter_not (fun k => (S k).Prime)
  have he : (T.filter fun k => (S k).Prime) =
      ((Finset.Icc 1 n).filter fun k => (S k).Prime) := by
    ext k
    simp only [T, Finset.mem_filter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, rough_prime h.2⟩, h.2⟩⟩
  rw [he] at h
  rw [← pair_count]
  exact h.symm

/-- Lower estimate for the survivors of the cube-root sieve. -/
def H1 : Prop :=
  ∃ a : ℕ → ℝ, Tendsto a atTop (𝓝 (1 + Real.log 2)) ∧
    ∀ᶠ n : ℕ in atTop, a n ≤
      (((Finset.Icc 1 n).filter fun k => S k < (S k).minFac ^ 3).card : ℝ) / ((n : ℝ) / (2 * Real.log n))

/-- Upper estimate for products of two primes in the indicated region. -/
def H2 : Prop :=
  ∃ b : ℕ → ℝ, Tendsto b atTop (𝓝 (Real.log 2)) ∧
    ∀ᶠ n : ℕ in atTop,
      ((((Finset.Icc 2 (S n).sqrt) ×ˢ (Finset.Icc 2 (S n))).filter fun z =>
        z.1.Prime ∧ z.2.Prime ∧ z.1 ≤ z.2 ∧ z.2 < z.1 ^ 2 ∧
          z.1 * z.2 ∈ (Finset.Icc 1 n).image S).card : ℝ) /
        ((n : ℝ) / (2 * Real.log n)) ≤ b n

theorem main : H1 → H2 → OMA.R_MathOverflow434111_restricted_prime_number_theorem_R1.H2 := by
  rintro ⟨a, ha, hA⟩ ⟨b, hb, hB⟩
  refine ⟨fun n => a n - b n, ?_, ?_⟩
  · simpa only [add_sub_cancel_right] using ha.sub hb
  · filter_upwards [hA, hB] with n h₁ h₂
    rw [rough_identity, Nat.cast_add, add_div] at h₁
    exact sub_le_iff_le_add.mpr (h₁.trans (add_le_add le_rfl h₂))

end OMA.R_MathOverflow434111_restricted_prime_number_theorem_R1_H2_R1
