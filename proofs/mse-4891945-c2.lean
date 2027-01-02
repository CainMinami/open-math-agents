import OMAStatements.S_mse_4891945_c2
import Mathlib

namespace OMA.S_mse_4891945_c2

lemma elig_mul (m n g : ℕ) (h : m.Coprime n) :
    eligible (m * n) g = eligible m g * eligible n g := by
  unfold eligible
  rw [← Nat.card_prod]
  let e := ZMod.chineseRemainder h
  have key : ∀ a : ZMod (m * n), (IsUnit a ∧ IsUnit (a + g)) ↔
      ((IsUnit (e.toEquiv a).1 ∧ IsUnit ((e.toEquiv a).1 + g)) ∧
        (IsUnit (e.toEquiv a).2 ∧ IsUnit ((e.toEquiv a).2 + g))) := by
    intro a
    have h1 : IsUnit a ↔ IsUnit (e a) := (isUnit_map_iff e a).symm
    have h2 : IsUnit (a + g) ↔ IsUnit (e (a + g)) := (isUnit_map_iff e _).symm
    rw [h1, h2, map_add, map_natCast, Prod.isUnit_iff, Prod.isUnit_iff]
    simp only [Prod.fst_add, Prod.snd_add, Prod.fst_natCast, Prod.snd_natCast]
    exact ⟨fun ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ => ⟨⟨a1, b1⟩, ⟨a2, b2⟩⟩,
      fun ⟨⟨a1, b1⟩, ⟨a2, b2⟩⟩ => ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩⟩
  exact Nat.card_congr ((Equiv.subtypeEquiv e.toEquiv key).trans Equiv.subtypeProdEquivProd)

lemma elig_one (g : ℕ) : eligible 1 g = 1 := by
  unfold eligible
  have : ∀ a : ZMod 1, IsUnit a ∧ IsUnit (a + g) :=
    fun a => ⟨isUnit_of_subsingleton _, isUnit_of_subsingleton _⟩
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv this), Nat.card_zmod]

lemma elig_prime (p g : ℕ) (hp : p.Prime) :
    eligible p g = if p ∣ g then p - 1 else p - 2 := by
  have := Fact.mk hp
  unfold eligible
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp only [isUnit_iff_ne_zero]
  split_ifs with hg
  · have hz : (g : ZMod p) = 0 := (CharP.cast_eq_zero_iff (ZMod p) p g).mpr hg
    simp only [hz, add_zero, and_self]
    rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      ZMod.card]
  · have hz : (g : ZMod p) ≠ 0 := fun h => hg ((CharP.cast_eq_zero_iff (ZMod p) p g).mp h)
    have hset : (Finset.univ.filter fun a : ZMod p => a ≠ 0 ∧ a + g ≠ 0) =
        Finset.univ \ {0, -(g : ZMod p)} := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
        Finset.mem_insert, Finset.mem_singleton, not_or, ne_eq, add_eq_zero_iff_eq_neg]
    rw [hset, Finset.card_univ_sdiff, ZMod.card, Finset.card_pair]
    intro h
    exact hz (neg_eq_zero.mp h.symm)

lemma elig_prod (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) (g : ℕ) :
    eligible (∏ p ∈ s, p) g = ∏ p ∈ s, eligible p g := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact elig_one g
  | insert q s hq ih =>
    rw [Finset.prod_insert hq, Finset.prod_insert hq]
    have hq' : q.Prime := hs q (Finset.mem_insert_self q s)
    have hs' : ∀ p ∈ s, p.Prime := fun p hp => hs p (Finset.mem_insert_of_mem hp)
    rw [elig_mul q _ g _, ih hs']
    apply Nat.Coprime.prod_right
    intro p hp
    exact (Nat.coprime_primes hq' (hs' p hp)).mpr (fun h => hq (h ▸ hp))

end OMA.S_mse_4891945_c2

open OMA.S_mse_4891945_c2 in
theorem OMA.solution : type_of% @OMA.S_mse_4891945_c2.main := by
  intro s hs g hg
  rw [elig_prod s hs g, elig_prod s hs 2]
  have hpos : ∀ p ∈ s, 0 < eligible p 2 := by
    intro p hp
    have hp' := hs p hp
    rw [elig_prime p 2 hp']
    have := hp'.two_le
    split_ifs with h
    · omega
    · have : p ≠ 2 := by rintro rfl; exact h dvd_rfl
      omega
  refine ⟨Finset.prod_pos hpos, ?_⟩
  push_cast
  rw [← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  have hp' := hs p hp
  have h2 := hp'.two_le
  rw [elig_prime p g hp', elig_prime p 2 hp']
  by_cases hp2 : p = 2
  · subst hp2
    have : 2 ∣ g := even_iff_two_dvd.mp hg
    simp [this]
  · have hn2 : ¬ p ∣ 2 := fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp' Nat.prime_two).mp h)
    have h3 : 3 ≤ p := by omega
    by_cases hpg : p ∣ g
    · rw [if_pos hpg, if_neg hn2, if_pos ⟨hp2, hpg⟩, Nat.cast_sub (by omega : 1 ≤ p),
        Nat.cast_sub (by omega : 2 ≤ p)]
      norm_num
    · rw [if_neg hpg, if_neg hn2, if_neg (fun h => hpg h.2)]
      exact div_self (Nat.cast_ne_zero.mpr (by omega))
