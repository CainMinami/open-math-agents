import OMAStatements.S_oeis_a000704_c2
import Mathlib

/-!
Route.

Part (i), the enumeration, is this edition's. A permutation squares to the identity exactly when
every cycle in its cycle type has length 2 (the order is the lcm of the cycle type, and every
cycle has length at least 2), so it is determined up to counting by its number k of
transpositions; its sign is (-1)^k. Grouping the even involutions by k/2 = j and applying Mathlib's
count of permutations of a given cycle type, the fibre of j has n!/((n-4j)! 2^(2j) (2j)!) =
C(n,4j) (4j-1)!! members, which is `matchings n (2 * j)`.

Part (ii), the recurrence, is the proof of the earlier edition on main (proofs/oeis-a000704.lean),
repeated here word for word up to the change of namespace. Credit: the authors of that proof.
-/

namespace OMA.P_oeis_a000704_c2

open Finset Equiv OMA.S_oeis_a000704_c2

lemma invol_iff {n : ℕ} (σ : Perm (Fin n)) :
    σ ^ 2 = 1 ↔ σ.cycleType = Multiset.replicate σ.cycleType.card 2 := by
  rw [Multiset.eq_replicate_card, ← orderOf_dvd_iff_pow_eq_one, ← Perm.lcm_cycleType,
    Multiset.lcm_dvd]
  constructor
  · intro h b hb
    have h2 := Perm.two_le_of_mem_cycleType hb
    have := Nat.le_of_dvd (by norm_num) (h b hb)
    omega
  · intro h b hb; rw [h b hb]

lemma matchings_mul (n k : ℕ) (hk : 2 * k ≤ n) :
    matchings n k * ((n - 2 * k).factorial * 2 ^ k * k.factorial) = n.factorial := by
  unfold matchings
  have hf : (2 * k).factorial = 2 ^ k * k.factorial * (2 * k - 1).doubleFactorial := by
    rcases k with _ | k
    · simp
    · rw [show 2 * (k + 1) = (2 * k + 1) + 1 by ring, Nat.factorial_eq_mul_doubleFactorial,
        show 2 * k + 1 + 1 = 2 * (k + 1) by ring, Nat.doubleFactorial_two_mul,
        show 2 * (k + 1) - 1 = 2 * k + 1 by omega]
  have h := Nat.choose_mul_factorial_mul_factorial hk
  rw [hf] at h
  rw [← h]; ring

lemma card_fiber (n j : ℕ) (hj : 4 * j ≤ n) :
    #{σ : Perm (Fin n) | σ.cycleType = Multiset.replicate (2 * j) 2} = matchings n (2 * j) := by
  rw [Perm.card_of_cycleType, Fintype.card_fin]
  have hs : (Multiset.replicate (2 * j) 2).sum = 2 * (2 * j) := by simp [mul_comm]
  rw [if_pos ⟨by rw [hs]; omega, fun x hx => by rw [Multiset.eq_of_mem_replicate hx]⟩, hs,
    Multiset.prod_replicate]
  have hp : ∏ m ∈ (Multiset.replicate (2 * j) 2).toFinset,
      (Multiset.count m (Multiset.replicate (2 * j) 2)).factorial = (2 * j).factorial := by
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simp
    · rw [Multiset.toFinset_replicate, if_neg (by omega), Finset.prod_singleton,
        Multiset.count_replicate_self]
  rw [hp]
  symm
  apply Nat.eq_div_of_mul_eq_left (by positivity)
  rw [matchings_mul n (2 * j) (by omega)]

theorem N_eq (n : ℕ) : N n = a n := by
  classical
  have hmaps : ((({σ : Perm (Fin n) | σ ^ 2 = 1 ∧ Perm.sign σ = 1} : Finset _) : Set (Perm (Fin n)))).MapsTo
      (fun σ => σ.cycleType.card / 2) (range (n / 4 + 1)) := by
    intro σ hσ
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hσ
    simp only [coe_range, Set.mem_Iio]
    have hsum := Perm.sum_cycleType σ
    have hle : #σ.support ≤ n := by
      simpa using Finset.card_le_univ σ.support
    rw [(invol_iff σ).mp hσ.1, Multiset.sum_replicate, smul_eq_mul] at hsum
    omega
  rw [N, card_eq_sum_card_fiberwise hmaps, a]
  refine sum_congr rfl fun j hj => ?_
  have hj' : 4 * j ≤ n := by rw [mem_range] at hj; omega
  rw [← card_fiber n j hj']
  congr 1
  ext σ
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    have hct := (invol_iff σ).mp h1
    have hsg := Perm.sign_of_cycleType σ
    rw [h2, hct, Multiset.sum_replicate, Multiset.card_replicate, smul_eq_mul] at hsg
    have hev : Even σ.cycleType.card := by
      by_contra hodd
      rw [Nat.not_even_iff_odd] at hodd
      have : Odd (σ.cycleType.card * 2 + σ.cycleType.card) := by
        rcases hodd with ⟨r, hr⟩; exact ⟨3 * r + 1, by omega⟩
      rw [this.neg_one_pow] at hsg
      exact absurd hsg (by decide)
    rw [hct]
    congr 1
    rcases hev with ⟨r, hr⟩
    omega
  · intro h
    have hcard : σ.cycleType.card = 2 * j := by rw [h, Multiset.card_replicate]
    refine ⟨⟨(invol_iff σ).mpr (by rw [hcard]; exact h), ?_⟩, by rw [hcard]; omega⟩
    rw [Perm.sign_of_cycleType, h, Multiset.sum_replicate, Multiset.card_replicate, smul_eq_mul]
    rw [show 2 * j * 2 + 2 * j = 2 * (3 * j) by ring, pow_mul]; simp

end OMA.P_oeis_a000704_c2

namespace A000704

open Finset OMA.S_oeis_a000704_c2

lemma matchings_zero (n : ℕ) : matchings n 0 = 1 := by
  simp [matchings]

lemma matchings_eq_zero {n k : ℕ} (h : n < 2 * k) : matchings n k = 0 := by
  unfold matchings
  rw [Nat.choose_eq_zero_of_lt h, zero_mul]

/-- Termwise recurrence: the last label is fixed or matched with one of the others. -/
lemma matchings_step (n k : ℕ) :
    matchings (n + 2) (k + 1) = matchings (n + 1) (k + 1) + (n + 1) * matchings n k := by
  unfold matchings
  have h1 : 2 * (k + 1) = (2 * k + 1) + 1 := by ring
  have h2 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
  have hd : (2 * k + 1).doubleFactorial = (2 * k + 1) * (2 * k - 1).doubleFactorial := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      have h3 : 2 * (j + 1) + 1 = (2 * j + 1) + 2 := by ring
      have h4 : 2 * (j + 1) - 1 = 2 * j + 1 := by omega
      rw [h3, h4, Nat.doubleFactorial_add_two]
  have hp : (n + 2).choose (2 * k + 1 + 1) =
      (n + 1).choose (2 * k + 1) + (n + 1).choose (2 * k + 1 + 1) :=
    Nat.choose_succ_succ' (n + 1) (2 * k + 1)
  have hc : (n + 1) * n.choose (2 * k) = (n + 1).choose (2 * k + 1) * (2 * k + 1) :=
    Nat.add_one_mul_choose_eq n (2 * k)
  rw [h2, h1, hp, hd]
  have hc' : (n + 1) * (n.choose (2 * k) * (2 * k - 1).doubleFactorial) =
      (n + 1).choose (2 * k + 1) * (2 * k + 1) * (2 * k - 1).doubleFactorial := by
    rw [← mul_assoc, hc]
  rw [hc']
  ring

/-- Sum over even numbers of transpositions, with a free upper bound. -/
def Ae (n N : ℕ) : ℕ := ∑ j ∈ range N, matchings n (2 * j)

/-- Sum over odd numbers of transpositions, with a free upper bound. -/
def De (n N : ℕ) : ℕ := ∑ j ∈ range N, matchings n (2 * j + 1)

lemma Ae_step (n N : ℕ) :
    Ae (n + 2) (N + 1) = Ae (n + 1) (N + 1) + (n + 1) * De n N := by
  unfold Ae De
  rw [sum_range_succ', sum_range_succ', mul_sum]
  have h : ∀ j, matchings (n + 2) (2 * (j + 1)) =
      matchings (n + 1) (2 * (j + 1)) + (n + 1) * matchings n (2 * j + 1) := by
    intro j
    have h0 : 2 * (j + 1) = 2 * j + 1 + 1 := by ring
    rw [h0]
    exact matchings_step n (2 * j + 1)
  simp only [h, sum_add_distrib, Nat.mul_zero, matchings_zero]
  ring

lemma De_step (n N : ℕ) : De (n + 2) N = De (n + 1) N + (n + 1) * Ae n N := by
  unfold Ae De
  rw [mul_sum, ← sum_add_distrib]
  exact sum_congr rfl (fun j _ => matchings_step n (2 * j))

lemma Ae_eq (n N : ℕ) (h : n + 1 ≤ N) : Ae n N = a n := by
  unfold Ae a
  symm
  apply sum_subset
  · intro x hx
    rw [mem_range] at hx ⊢
    omega
  · intro x _ hx
    rw [mem_range] at hx
    apply matchings_eq_zero
    omega

/-- The companion sequence: involutions with an odd number of transpositions. -/
def d (n : ℕ) : ℕ := De n (n + 1)

lemma De_eq (n N : ℕ) (h : n + 1 ≤ N) : De n N = d n := by
  unfold d De
  symm
  apply sum_subset
  · intro x hx
    rw [mem_range] at hx ⊢
    omega
  · intro x _ hx
    rw [mem_range] at hx
    apply matchings_eq_zero
    omega

lemma a_rec (n : ℕ) : a (n + 2) = a (n + 1) + (n + 1) * d n := by
  have h := Ae_step n (n + 3)
  rw [Ae_eq (n + 2) (n + 3 + 1) (by omega), Ae_eq (n + 1) (n + 3 + 1) (by omega),
    De_eq n (n + 3) (by omega)] at h
  exact h

lemma d_rec (n : ℕ) : d (n + 2) = d (n + 1) + (n + 1) * a n := by
  have h := De_step n (n + 3)
  rw [De_eq (n + 2) (n + 3) (by omega), De_eq (n + 1) (n + 3) (by omega),
    Ae_eq n (n + 3) (by omega)] at h
  exact h

end A000704

open OMA.S_oeis_a000704_c2 in
theorem A000704.rec_part : ∀ n : ℕ, 5 ≤ n →
    (a n : ℤ) - 3 * a (n - 1) + 3 * a (n - 2) - a (n - 3) -
      ((n : ℤ) - 1) * ((n : ℤ) - 3) * a (n - 4) +
        ((n : ℤ) - 3) * ((n : ℤ) - 4) * a (n - 5) = 0 := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
  have e1 : m + 5 - 1 = m + 4 := by omega
  have e2 : m + 5 - 2 = m + 3 := by omega
  have e3 : m + 5 - 3 = m + 2 := by omega
  have e4 : m + 5 - 4 = m + 1 := by omega
  have e5 : m + 5 - 5 = m := by omega
  rw [e1, e2, e3, e4, e5]
  have h5 : (OMA.S_oeis_a000704_c2.a (m + 5) : ℤ) =
      OMA.S_oeis_a000704_c2.a (m + 4) + ((m : ℤ) + 4) * A000704.d (m + 3) := by
    have := A000704.a_rec (m + 3)
    exact_mod_cast this
  have h4 : (OMA.S_oeis_a000704_c2.a (m + 4) : ℤ) =
      OMA.S_oeis_a000704_c2.a (m + 3) + ((m : ℤ) + 3) * A000704.d (m + 2) := by
    have := A000704.a_rec (m + 2)
    exact_mod_cast this
  have h3 : (OMA.S_oeis_a000704_c2.a (m + 3) : ℤ) =
      OMA.S_oeis_a000704_c2.a (m + 2) + ((m : ℤ) + 2) * A000704.d (m + 1) := by
    have := A000704.a_rec (m + 1)
    exact_mod_cast this
  have g3 : (A000704.d (m + 3) : ℤ) =
      A000704.d (m + 2) + ((m : ℤ) + 2) * OMA.S_oeis_a000704_c2.a (m + 1) := by
    have := A000704.d_rec (m + 1)
    exact_mod_cast this
  have g2 : (A000704.d (m + 2) : ℤ) =
      A000704.d (m + 1) + ((m : ℤ) + 1) * OMA.S_oeis_a000704_c2.a m := by
    have := A000704.d_rec m
    exact_mod_cast this
  push_cast
  linear_combination h5 - 2 * h4 + h3 + ((m : ℤ) + 4) * g3 - ((m : ℤ) + 2) * g2

theorem OMA.solution : type_of% @OMA.S_oeis_a000704_c2.main :=
  ⟨OMA.P_oeis_a000704_c2.N_eq, A000704.rec_part⟩
