import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R1_H3_R1_H2_R3

-- Reduction Erdos1052.erdos_1052.R1.H2.R3.H2.R1.H3.R1.H2.R3.H4.R1 of step Erdos1052.erdos_1052.R1.H2.R3.H2.R1.H3.R1.H2.R3.H4
-- Credit: @Qwert-ly

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R1_H3_R1_H2_R3_H4_R1

/-!
Bounded support by complete square transfers.

Write X(p) for the entire block p^v_p(n). For an even exponent at an odd
prime, either X(p)+1 has an odd part that is not a prime power (H2), it
delivers a strict part of a block (H3), or it delivers a complete block.
The latter transfers are injective. Two consecutive transfers amongst
squares would give x^2 + 3 = (2z)^2 with x > 1.

With o, b, m the three counts below, the proof gives the pointwise bound
  card (primeFactors n) <= 1 + 3 o + 2 b + 2 m.
There is no bound on exponents, edge multiplicities or indegrees in the
counting lemma. In H3 we count senders, even if several hit the same base.

Uses the balance equation and Subbarao-Warren fixed-cardinality theorem
from the ancestor reduction by @adammcarter. The target step is by @DPS0340.
-/

open scoped Classical
open Finset

/-- Odd exponents at odd primes, including exponent one. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 11 ≤ n.factorization 2 →
    ((n.primeFactors.erase 2).filter fun p => Odd (n.factorization p)).card ≤ K

/-- Square blocks with no single odd prime power as their output. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 11 ≤ n.factorization 2 →
    ((n.primeFactors.erase 2).filter fun p => Even (n.factorization p) ∧
      ¬ ∃ q ∈ n.primeFactors.erase 2, ∃ j : ℕ, 0 < j ∧
        p ^ n.factorization p + 1 = 2 * q ^ j).card ≤ K

/-- Square blocks delivering a positive but incomplete power of a single prime. -/
def H3 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 11 ≤ n.factorization 2 →
    ((n.primeFactors.erase 2).filter fun p => Even (n.factorization p) ∧
      ∃ q ∈ n.primeFactors.erase 2, ∃ j : ℕ, 0 < j ∧ j < n.factorization q ∧
        p ^ n.factorization p + 1 = 2 * q ^ j).card ≤ K

lemma entire_inj {n p r : ℕ} (hp : p ∈ n.primeFactors) (hr : r ∈ n.primeFactors)
    (he : p ^ n.factorization p = r ^ n.factorization r) : p = r := by
  have pos : ∀ t ∈ n.primeFactors, 0 < n.factorization t := by
    intro t ht
    exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by
      rw [Nat.support_factorization]
      exact ht))
  have e := Nat.primeFactors_prime_pow (pos p hp).ne' (Nat.prime_of_mem_primeFactors hp)
  rw [he, Nat.primeFactors_prime_pow (pos r hr).ne' (Nat.prime_of_mem_primeFactors hr)] at e
  exact (Finset.singleton_inj.mp e).symm

lemma supply_le {n p q j : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors) (hq : q ∈ n.primeFactors)
    (he : p ^ n.factorization p + 1 = 2 * q ^ j) : j ≤ n.factorization q := by
  have hd := Finset.dvd_prod_of_mem (fun r => 1 + r ^ n.factorization r) hp
  rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn, add_comm 1, he] at hd
  exact ((Nat.prime_of_mem_primeFactors hq).pow_dvd_iff_le_factorization hn.2.ne').mp
    (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hd)

lemma no_two {n p q r : ℕ} (hp : p ∈ n.primeFactors)
    (ep : Even (n.factorization p)) (er : Even (n.factorization r))
    (h : p ^ n.factorization p + 1 = 2 * q ^ n.factorization q)
    (g : q ^ n.factorization q + 1 = 2 * r ^ n.factorization r) : False := by
  obtain ⟨a, ha⟩ := ep
  obtain ⟨b, hb⟩ := er
  have ht : 1 < p ^ n.factorization p := by
    have hpos : 1 ≤ n.factorization p :=
      (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd
        (Nat.mem_primeFactors.mp hp).2.2 (Nat.dvd_of_mem_primeFactors hp)
    exact (Nat.prime_of_mem_primeFactors hp).one_lt.trans_le
      (by simpa using Nat.pow_le_pow_right (Nat.pos_of_mem_primeFactors hp) hpos)
  rw [ha, pow_add] at h ht
  rw [hb, pow_add] at g
  have he : (p ^ a)^2 + 3 = (2 * r ^ b)^2 := by nlinarith only [h, g]
  have hlt : p ^ a < 2 * r ^ b := by
    by_contra! he'
    have := Nat.mul_le_mul he' he'
    nlinarith only [this, he]
  have hge : 2 ≤ p ^ a := by
    by_contra! he'
    have := Nat.mul_le_mul (show p ^ a ≤ 1 by omega) (show p ^ a ≤ 1 by omega)
    omega
  have hm := Nat.mul_le_mul (Nat.succ_le_of_lt hlt) (Nat.succ_le_of_lt hlt)
  nlinarith only [hm, he, hge]

lemma senders_le {n : ℕ} {S T : Finset ℕ} (hs : S ⊆ n.primeFactors)
    (h : ∀ p ∈ S, ∃ q ∈ T, p ^ n.factorization p + 1 = 2 * q ^ n.factorization q) :
    S.card ≤ T.card := by
  choose! f hf he using h
  apply Finset.card_le_card_of_injOn f (fun p hp => hf p hp)
  intro p hp r hr hpr
  have e := he p hp
  rw [hpr] at e
  exact entire_inj (hs hp) (hs hr) (Nat.add_right_cancel (e.trans (he r hr).symm))

/-- Charge every remaining even block to a complete receiver. The two sets of
    senders are counted separately so that receivers counted twice are explicit. -/
lemma support_bound {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    let S := n.primeFactors.erase 2
    let O := S.filter fun p => Odd (n.factorization p)
    let B := S.filter fun p => Even (n.factorization p) ∧
      ¬ ∃ q ∈ S, ∃ j : ℕ, 0 < j ∧ p ^ n.factorization p + 1 = 2 * q ^ j
    let M := S.filter fun p => Even (n.factorization p) ∧
      ∃ q ∈ S, ∃ j : ℕ, 0 < j ∧ j < n.factorization q ∧
        p ^ n.factorization p + 1 = 2 * q ^ j
    n.primeFactors.card ≤ 1 + 3 * O.card + 2 * B.card + 2 * M.card := by
  intro S O B M
  let X := S.filter fun p => Even (n.factorization p) ∧
    ∃ q ∈ O, p ^ n.factorization p + 1 = 2 * q ^ n.factorization q
  let Y := S.filter fun p => Even (n.factorization p) ∧
    ∃ q ∈ S, Even (n.factorization q) ∧
      p ^ n.factorization p + 1 = 2 * q ^ n.factorization q
  have sub : S ⊆ n.primeFactors := Finset.erase_subset _ _
  have cover : S ⊆ O ∪ (B ∪ M ∪ X) ∪ Y := by
    intro p hp
    by_cases ep : Even (n.factorization p)
    · by_cases hex : ∃ q ∈ S, ∃ j : ℕ, 0 < j ∧ p ^ n.factorization p + 1 = 2 * q ^ j
      · obtain ⟨q, hq, j, hj, he⟩ := hex
        rcases (supply_le hn (sub hp) (sub hq) he).lt_or_eq with ht | ht
        · have hm : p ∈ M := mem_filter.mpr ⟨hp, ep, q, hq, j, hj, ht, he⟩
          exact mem_union_left _ (mem_union_right _ (mem_union_left _ (mem_union_right _ hm)))
        · rw [ht] at he
          by_cases eq : Even (n.factorization q)
          · exact mem_union_right _ (show p ∈ Y from mem_filter.mpr ⟨hp, ep, q, hq, eq, he⟩)
          · have ho : q ∈ O := mem_filter.mpr ⟨hq, Nat.not_even_iff_odd.mp eq⟩
            exact mem_union_left _ (mem_union_right _ (mem_union_right _
              (show p ∈ X from mem_filter.mpr ⟨hp, ep, q, ho, he⟩)))
      · have hb : p ∈ B := mem_filter.mpr ⟨hp, ep, hex⟩
        exact mem_union_left _ (mem_union_right _ (mem_union_left _ (mem_union_left _ hb)))
    · exact mem_union_left _ (mem_union_left _
        (show p ∈ O from mem_filter.mpr ⟨hp, Nat.not_even_iff_odd.mp ep⟩))
  have xle : X.card ≤ O.card := by
    apply senders_le (n := n) ((filter_subset _ _).trans sub)
    intro p hp
    exact (mem_filter.mp hp).2.2
  have yle : Y.card ≤ (B ∪ M ∪ X).card := by
    apply senders_le (n := n) ((filter_subset _ _).trans sub)
    intro p hp
    obtain ⟨hps, ep, q, hqs, eq, he⟩ := mem_filter.mp hp
    refine ⟨q, ?_, he⟩
    rcases mem_union.mp (cover hqs) with h | h
    · rcases mem_union.mp h with ho | hgood
      · exact (Nat.not_even_iff_odd.mpr (mem_filter.mp ho).2 eq).elim
      · exact hgood
    · obtain ⟨_, _, r, _, er, hg⟩ := mem_filter.mp h
      exact (no_two (sub hps) ep er he hg).elim
  have hc := card_le_card cover
  have hus : n.primeFactors ⊆ insert 2 S := by
    intro p hp
    by_cases h : p = 2
    · exact mem_insert.mpr (Or.inl h)
    · exact mem_insert.mpr (Or.inr (mem_erase.mpr ⟨h, hp⟩))
  have ht := (card_le_card hus).trans (card_insert_le _ _)
  have h1 := card_union_le B M
  have h2 := card_union_le (B ∪ M) X
  have h3 := card_union_le O (B ∪ M ∪ X)
  have h4 := card_union_le (O ∪ (B ∪ M ∪ X)) Y
  omega

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R1_H3_R1_H2_R3.H4 := by
  rintro ⟨o, ho⟩ ⟨b, hb⟩ ⟨m, hm⟩
  let K := 1 + 3 * o + 2 * b + 2 * m
  have hf : {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ 11 ≤ n.factorization 2}.Finite := by
    refine ((Set.finite_Iic K).biUnion fun k _ =>
      OMA.R_Erdos1052_erdos_1052_R1.finite_card_primeFactors k).subset ?_
    rintro n ⟨hn, ha⟩
    have h := support_bound hn
    dsimp only at h
    have hk : n.primeFactors.card ≤ K := by
      apply h.trans
      exact Nat.add_le_add
        (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left 3 (ho n hn ha)) 1)
          (Nat.mul_le_mul_left 2 (hb n hn ha))) (Nat.mul_le_mul_left 2 (hm n hn ha))
    exact Set.mem_biUnion (x := n.primeFactors.card) (Set.mem_Iic.mpr hk) ⟨hn, rfl⟩
  obtain ⟨A, hA⟩ := (hf.image (padicValNat 2)).bddAbove
  refine ⟨max 10 A, ?_⟩
  intro n hn _ _ _ _ _
  by_cases ha : 11 ≤ n.factorization 2
  · exact (hA ⟨n, ⟨hn, ha⟩, rfl⟩).trans (le_max_right _ _)
  · rw [Nat.factorization_def n Nat.prime_two] at ha
    omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R1_H3_R1_H2_R3_H4_R1
