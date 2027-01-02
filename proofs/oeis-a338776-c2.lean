import OMAStatements.S_oeis_a338776_c2
import Mathlib

/-
Route. For n >= 2 the prime 2 is at most sqrt(2n), so an element p of GB(2n) is odd with 2n - p
odd; 2n - p is prime, since otherwise its least prime factor r has r^2 <= 2n - p and r divides
p (p - 2n) (the observation of the earlier edition's proof). Conversely an odd prime p <= n with
2n - p prime and p^2 > 2n lies in GB(2n). So GB(2n) is the set of decompositions counted by
A002375 with p^2 > 2n, which gives the inequality, and equality exactly when no decomposition has
its smaller prime below sqrt(2n); the even prime 2 only occurs in 4 = 2 + 2.
The first conjunct (the earlier edition's claim) is proved by parent_part, whose proof is the proof
by @adamwoodland-personal (pull request 85340, the merged proof of oeis-a338776), copied with the
namespace changed: for x in GB(2n) the complement |x - 2n| is prime, since otherwise its least
prime factor is at most sqrt(2n) and divides x * (x - 2n); part 2 follows from part 1, with
4 = 2 + 2.
-/

namespace OMA.P_oeis_a338776_c2

open OMA.S_oeis_a338776_c2

/-- The earlier edition's claim; proof by @adamwoodland-personal, pull request 85340. -/
theorem parent_part :
    (∀ n : ℕ, 3 ≤ n → 0 < a n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n) ∧
      ((∀ n : ℕ, 3 ≤ n → 0 < a n) →
        ∀ m : ℕ, 4 ≤ m → Even m → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = m) := by
  refine (fun h => ⟨h, fun H m hm ⟨k, hk⟩ => if h3 : 3 ≤ k then hk ▸ two_mul k ▸ h k h3 (H k h3)
    else ⟨2, 2, by decide, by decide, by omega⟩⟩) fun n hn ha => ?_
  simp [a, GB, Finset.Nonempty] at ha
  obtain ⟨x, hI, hp, hq⟩ := ha
  exact ⟨x, (x-2*n:ℤ).natAbs, hp, by_contra fun hr => hq _
    (Nat.le_sqrt'.2 (by have := Nat.minFac_sq_le_self (by omega) hr; omega))
    (Nat.minFac_prime (by omega))
    ((Int.natCast_dvd.2 (Nat.minFac_dvd _)).mul_left _), by omega⟩

theorem two_le_sqrt {n : ℕ} (hn : 2 ≤ n) : 2 ≤ Nat.sqrt (2 * n) := Nat.le_sqrt.mpr (by omega)

theorem gb_fwd {n p : ℕ} (hn : 2 ≤ n) (hp : p ∈ GB (2 * n)) :
    p ≤ n ∧ p.Prime ∧ p ≠ 2 ∧ (2 * n - p).Prime ∧ 2 * n - p ≠ 2 ∧ 2 * n < p ^ 2 := by
  simp only [GB, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hp
  obtain ⟨⟨hlo, hhi⟩, hpr, hno⟩ := hp
  have hhi' : p ≤ n := by omega
  have hs2 := two_le_sqrt hn
  have hsq : 2 * n < p ^ 2 := Nat.sqrt_lt'.mp (by omega)
  have h2 := hno 2 (by omega) Nat.prime_two
  have hodd : ¬ (2 : ℤ) ∣ (p : ℤ) := fun h => h2 (Dvd.dvd.mul_right h _)
  have hodd2 : ¬ (2 : ℤ) ∣ ((p : ℤ) - ((2 * n : ℕ) : ℤ)) := fun h => h2 (Dvd.dvd.mul_left h _)
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact hodd (by norm_num)
  have hq2 : 2 * n - p ≠ 2 := by
    intro h
    apply hodd2
    refine ⟨-1, ?_⟩
    push_cast
    omega
  refine ⟨hhi', hpr, hp2, ?_, hq2, hsq⟩
  by_contra hc
  have hpos : 0 < 2 * n - p := by omega
  have hne1 : 2 * n - p ≠ 1 := by
    intro h
    apply hodd2
    refine ⟨-1, ?_⟩
    push_cast
    omega
  set r := (2 * n - p).minFac with hr
  have hrp : r.Prime := Nat.minFac_prime hne1
  have hrsq : r ^ 2 ≤ 2 * n - p := Nat.minFac_sq_le_self hpos hc
  have hrs : r ≤ Nat.sqrt (2 * n) := Nat.le_sqrt'.mpr (by omega)
  apply hno r (by omega) hrp
  have hd : (r : ℤ) ∣ ((2 * n - p : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.minFac_dvd _)
  have e : ((2 * n - p : ℕ) : ℤ) = -((p : ℤ) - ((2 * n : ℕ) : ℤ)) := by push_cast; omega
  rw [e, dvd_neg] at hd
  exact Dvd.dvd.mul_left hd _

theorem gb_bwd {n p : ℕ} (hn : 2 ≤ n) (hpn : p ≤ n) (hpr : p.Prime) (hq : (2 * n - p).Prime)
    (hsq : 2 * n < p ^ 2) : p ∈ GB (2 * n) := by
  have hs : Nat.sqrt (2 * n) < p := Nat.sqrt_lt'.mpr hsq
  simp only [GB, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
  refine ⟨⟨by omega, by omega⟩, hpr, fun q hq1 hqp hd => ?_⟩
  have hd' : (q : ℤ) ∣ (p : ℤ) ∨ (q : ℤ) ∣ ((p : ℤ) - ((2 * n : ℕ) : ℤ)) :=
    (Nat.prime_iff_prime_int.mp hqp).dvd_or_dvd hd
  rcases hd' with h | h
  · have h' : q ∣ p := Int.natCast_dvd_natCast.mp h
    rcases (Nat.dvd_prime hpr).mp h' with h1 | h1
    · exact hqp.one_lt.ne' h1
    · omega
  · have e : ((p : ℤ) - ((2 * n : ℕ) : ℤ)) = -((2 * n - p : ℕ) : ℤ) := by push_cast; omega
    rw [e, dvd_neg] at h
    have h' : q ∣ 2 * n - p := Int.natCast_dvd_natCast.mp h
    rcases (Nat.dvd_prime hq).mp h' with h1 | h1
    · exact hqp.one_lt.ne' h1
    · omega

theorem gb_small {n : ℕ} (hn : n ≤ 1) : GB (2 * n) = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro p hp
  simp only [GB, Finset.mem_filter, Finset.mem_Icc] at hp
  have : n ≤ Nat.sqrt (2 * n) := Nat.le_sqrt.mpr (by interval_cases n <;> norm_num)
  omega

theorem sub_A {n : ℕ} (hn : 2 ≤ n) : GB (2 * n) ⊆
    (Finset.Icc 1 n).filter fun p => p.Prime ∧ p ≠ 2 ∧ (2 * n - p).Prime ∧ 2 * n - p ≠ 2 := by
  intro p hp
  obtain ⟨h1, h2, h3, h4, h5, _⟩ := gb_fwd hn hp
  simp only [Finset.mem_filter, Finset.mem_Icc]
  exact ⟨⟨h2.one_lt.le, h1⟩, h2, h3, h4, h5⟩

theorem le_part (n : ℕ) : a n ≤ A002375 n := by
  rcases Nat.lt_or_ge n 2 with h | h
  · simp [a, gb_small (show n ≤ 1 by omega)]
  · exact Finset.card_le_card (sub_A h)

theorem odd_sq {p n : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : p ^ 2 ≠ 2 * n := by
  intro h
  have ho : Odd p := hp.odd_of_ne_two hp2
  have : Odd (p ^ 2) := ho.pow
  rw [h] at this
  exact (Nat.not_even_iff_odd.mpr this) (even_two_mul n)

theorem eq_part (n : ℕ) (hn : 2 ≤ n) :
    a n = A002375 n ↔ ∀ p : ℕ, p ≤ 2 * n → p.Prime → (2 * n - p).Prime → 2 * n ≤ p ^ 2 := by
  constructor
  · intro he p hp hpr hq
    by_contra hlt
    push Not at hlt
    have heq := Finset.eq_of_subset_of_card_le (sub_A hn) (by unfold a A002375 at he; omega)
    -- the smaller part s of the decomposition
    have key : ∀ s, s ≤ n → s.Prime → (2 * n - s).Prime → s ^ 2 < 2 * n → False := by
      intro s hsn hs hqs hs2
      by_cases hs2' : s = 2
      · subst hs2'
        have : 2 * n - 2 = 2 * (n - 1) := by omega
        rw [this] at hqs
        have := (Nat.prime_mul_iff.mp hqs)
        rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have : n - 1 = 1 := h2
          have : n = 2 := by omega
          subst this
          norm_num at hs2
        · norm_num at h2
      · have hodd : Odd s := hs.odd_of_ne_two hs2'
        have hq2 : 2 * n - s ≠ 2 := by
          intro h
          obtain ⟨t, ht⟩ := hodd
          omega
        have hmem : s ∈ (Finset.Icc 1 n).filter
            (fun p => p.Prime ∧ p ≠ 2 ∧ (2 * n - p).Prime ∧ 2 * n - p ≠ 2) := by
          simp only [Finset.mem_filter, Finset.mem_Icc]
          exact ⟨⟨hs.one_lt.le, hsn⟩, hs, hs2', hqs, hq2⟩
        rw [← heq] at hmem
        obtain ⟨_, _, _, _, _, hlast⟩ := gb_fwd hn hmem
        omega
    rcases le_or_gt p n with hpn | hpn
    · exact key p hpn hpr hq hlt
    · have hsub : 2 * n - (2 * n - p) = p := by omega
      have hle : (2 * n - p) ^ 2 < 2 * n := by
        have : 2 * n - p ≤ p := by omega
        calc (2 * n - p) ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left this 2
          _ < 2 * n := hlt
      exact key (2 * n - p) (by omega) hq (by rw [hsub]; exact hpr) hle
  · intro hall
    unfold a A002375
    congr 1
    apply Finset.Subset.antisymm (sub_A hn)
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Icc] at hp
    obtain ⟨⟨_, hpn⟩, hpr, hp2, hq, _⟩ := hp
    have h1 := hall p (by omega) hpr hq
    have h2 := odd_sq (n := n) hpr hp2
    exact gb_bwd hn hpn hpr hq (by omega)

end OMA.P_oeis_a338776_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a338776_c2.main :=
  ⟨OMA.P_oeis_a338776_c2.parent_part, OMA.P_oeis_a338776_c2.le_part,
    fun n hn => OMA.P_oeis_a338776_c2.eq_part n hn⟩
