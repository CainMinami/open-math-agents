import OMAStatements.S_mo_358880_c2
import Mathlib

open OMA.S_mo_358880_c2 Filter

namespace ShiftGeo

theorem primeCount_eq (x : ℕ) : primeCount x = Nat.primeCounting x := by
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range, primeCount]

theorem primeCount_tendsto : Tendsto (fun x => (primeCount x : ℝ)) atTop atTop := by
  simp only [primeCount_eq]
  exact tendsto_natCast_atTop_atTop.comp Nat.tendsto_primeCounting

theorem hit_zero (a k : ℕ) (ha : 1 ≤ a) (hk : 2 ≤ k) (p : ℕ) :
    HitPrime a k 0 p ↔ p ∈ (a * k).primeFactors := by
  rw [Nat.mem_primeFactors]
  constructor
  · rintro ⟨hp, i, hi, hd⟩
    refine ⟨hp, ?_, by positivity⟩
    rw [add_zero] at hd
    have hd' : p ∣ a * k ^ i := by exact_mod_cast hd
    rcases (Nat.Prime.dvd_mul hp).mp hd' with h | h
    · exact Dvd.dvd.mul_right h k
    · exact Dvd.dvd.mul_left (hp.dvd_of_dvd_pow h) a
  · rintro ⟨hp, hd, -⟩
    refine ⟨hp, 1, le_rfl, ?_⟩
    rw [add_zero, pow_one]
    exact_mod_cast hd

theorem hitCount_zero_le (a k : ℕ) (ha : 1 ≤ a) (hk : 2 ≤ k) (x : ℕ) :
    hitCount a k 0 x ≤ (a * k).primeFactors.card := by
  classical
  unfold hitCount
  apply Finset.card_le_card
  intro p hp
  rw [Finset.mem_filter] at hp
  exact (hit_zero a k ha hk p).mp (by convert hp.2)

theorem hit_neg (a k : ℕ) (p : ℕ) (hp : p.Prime) (hpk : ¬ p ∣ k) :
    HitPrime a k (-(a : ℤ)) p := by
  refine ⟨hp, p - 1, ?_, ?_⟩
  · have := hp.two_le; omega
  · have hcop : IsCoprime (k : ℤ) p := by
      rw [Int.isCoprime_iff_gcd_eq_one]
      have : Nat.Coprime k p := (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpk))
      exact_mod_cast this
    have h := (Int.ModEq.pow_card_sub_one_eq_one hp hcop)
    have h2 : (p : ℤ) ∣ (k : ℤ) ^ (p - 1) - 1 := (Int.ModEq.dvd h.symm)
    have : (a : ℤ) * (k : ℤ) ^ (p - 1) + -(a : ℤ) = a * ((k : ℤ) ^ (p - 1) - 1) := by ring
    rw [this]
    exact Dvd.dvd.mul_left h2 _

theorem count_neg (a k : ℕ) (hk : 2 ≤ k) (x : ℕ) :
    primeCount x ≤ hitCount a k (-(a : ℤ)) x + k.primeFactors.card := by
  classical
  unfold primeCount hitCount
  refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
  intro p hp
  rw [Finset.mem_filter] at hp
  rw [Finset.mem_union]
  by_cases hpk : p ∣ k
  · right
    exact Nat.mem_primeFactors.mpr ⟨hp.2, hpk, by omega⟩
  · left
    rw [Finset.mem_filter]
    exact ⟨hp.1, by convert hit_neg a k p hp.2 hpk⟩

end ShiftGeo

theorem OMA.solution : type_of% @OMA.S_mo_358880_c2.main := by
  intro a k ha hk
  refine ⟨ShiftGeo.hit_zero a k ha hk, ?_, fun p hp hpk => ShiftGeo.hit_neg a k p hp hpk, ?_⟩
  · rintro ⟨c, hc, hev⟩
    have ht := (ShiftGeo.primeCount_tendsto.const_mul_atTop hc).eventually_gt_atTop
      ((a * k).primeFactors.card : ℝ)
    obtain ⟨x, hx1, hx2⟩ := (hev.and ht).exists
    have := ShiftGeo.hitCount_zero_le a k ha hk x
    have : (hitCount a k 0 x : ℝ) ≤ (a * k).primeFactors.card := by exact_mod_cast this
    linarith
  · refine ⟨1 / 2, by norm_num, ?_⟩
    have ht := ShiftGeo.primeCount_tendsto.eventually_ge_atTop (2 * (k.primeFactors.card : ℝ))
    filter_upwards [ht] with x hx
    have h := ShiftGeo.count_neg a k hk x
    have h' : (primeCount x : ℝ) ≤ hitCount a k (-(a : ℤ)) x + k.primeFactors.card := by
      exact_mod_cast h
    linarith
