import OMAStatements.S_oeis_a348264_c2
-- Upstream: lefttosolve statements/oeis-a348264-c2.lean (declaration OMA.S_oeis_a348264_c2.main)
-- Credit: @TataSatyaPratheek
-- Idea: if 3‖n, 7‖n, 13‖n then the unitary subsets {3,7} and {13} both give value 12, so A348173 n < n and n is
-- not a fixed point; the odd numbers 273(546t+1) have positive density, so the exceptions are not density zero.
import Mathlib

namespace OMA.A348264c2

open OMA.S_oeis_a348264_c2

theorem partialSum_eq (m : ℕ) : partialSum m = if m % 4 = 0 then 1 else 0 := by
  induction m with
  | zero => simp [partialSum, A219977]
  | succ m ih =>
    simp only [partialSum] at ih ⊢
    rw [Finset.sum_range_succ, ih]
    unfold A219977
    split_ifs <;> omega

theorem fac1 (p m : ℕ) (hp : p.Prime) (hm : ¬ p ∣ m) : (p * m).factorization p = 1 := by
  have hm0 : m ≠ 0 := by rintro rfl; exact hm (dvd_zero p)
  rw [Nat.factorization_mul hp.ne_zero hm0, Finsupp.add_apply, hp.factorization_self,
    Nat.factorization_eq_zero_of_not_dvd hm]

theorem key (n : ℕ) (hn : n ≠ 0) (s1 s2 : Finset ℕ) (h1 : s1 ⊆ n.primeFactors)
    (h2 : s2 ⊆ n.primeFactors) (hne : s1 ≠ s2) (heq : unitaryPhi n s1 = unitaryPhi n s2)
    (hpos : 0 < unitaryPhi n s1) : A348173 n < n := by
  have hsum : ∑ s ∈ n.primeFactors.powerset, unitaryPhi n s = n := by
    unfold unitaryPhi
    rw [← Finset.prod_one_add]
    calc ∏ p ∈ n.primeFactors, (1 + (p ^ n.factorization p - 1))
        = ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
          refine Finset.prod_congr rfl (fun p hp => ?_)
          have := Nat.one_le_pow (n.factorization p) p (Nat.prime_of_mem_primeFactors hp).pos
          omega
      _ = n := (Nat.prod_primeFactors_pow_factorization hn).symm
  have m1 : s1 ∈ n.primeFactors.powerset := Finset.mem_powerset.mpr h1
  have m2 : s2 ∈ n.primeFactors.powerset := Finset.mem_powerset.mpr h2
  have himg : n.primeFactors.powerset.image (unitaryPhi n) =
      (n.primeFactors.powerset.erase s1).image (unitaryPhi n) := by
    apply le_antisymm
    · intro v hv
      rw [Finset.mem_image] at hv ⊢
      obtain ⟨s, hs, rfl⟩ := hv
      by_cases hss : s = s1
      · subst hss
        exact ⟨s2, Finset.mem_erase.mpr ⟨fun h => hne h.symm, m2⟩, heq.symm⟩
      · exact ⟨s, Finset.mem_erase.mpr ⟨hss, hs⟩, rfl⟩
    · exact Finset.image_subset_image (Finset.erase_subset _ _)
  have hle : ∑ v ∈ (n.primeFactors.powerset.erase s1).image (unitaryPhi n), v ≤
      ∑ s ∈ n.primeFactors.powerset.erase s1, unitaryPhi n s :=
    Finset.sum_image_le_of_nonneg (f := fun v : ℕ => v) (fun _ _ => Nat.zero_le _)
  have hadd := Finset.sum_erase_add _ (unitaryPhi n) m1
  unfold A348173
  rw [himg]
  omega

theorem notAgrees (t : ℕ) : ¬ Agrees (273 + 149058 * t) := by
  rintro ⟨k, hk, hkp⟩
  rw [partialSum_eq, if_neg (by omega)] at hkp
  have k0 : k = 0 := by exact_mod_cast hkp
  subst k0
  have hfix := hk.1
  simp only [Set.mem_setOf_eq, Function.iterate_zero, id] at hfix
  set n := 273 + 149058 * t with hn
  have h3 : n.factorization 3 = 1 := by
    rw [show n = 3 * (91 + 49686 * t) by omega]
    exact fac1 3 _ Nat.prime_three (by omega)
  have h7 : n.factorization 7 = 1 := by
    rw [show n = 7 * (39 + 21294 * t) by omega]
    exact fac1 7 _ (by norm_num) (by omega)
  have h13 : n.factorization 13 = 1 := by
    rw [show n = 13 * (21 + 11466 * t) by omega]
    exact fac1 13 _ (by norm_num) (by omega)
  have hv1 : unitaryPhi n {3, 7} = 12 := by
    unfold unitaryPhi
    rw [Finset.prod_pair (by norm_num), h3, h7]
    norm_num
  have hv2 : unitaryPhi n {13} = 12 := by
    unfold unitaryPhi
    rw [Finset.prod_singleton, h13]
    norm_num
  have hlt := key n (by omega) {3, 7} {13}
    (by
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact Nat.mem_primeFactors.mpr ⟨Nat.prime_three, by omega, by omega⟩
      · exact Nat.mem_primeFactors.mpr ⟨by norm_num, by omega, by omega⟩)
    (by
      intro p hp
      simp only [Finset.mem_singleton] at hp
      subst hp
      exact Nat.mem_primeFactors.mpr ⟨by norm_num, by omega, by omega⟩)
    (by
      intro h
      have : (3 : ℕ) ∈ ({13} : Finset ℕ) := h ▸ by simp
      simp at this)
    (by rw [hv1, hv2]) (by rw [hv1]; norm_num)
  omega

end OMA.A348264c2

open Classical in
open OMA.S_oeis_a348264_c2 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a348264_c2.main) := by
  intro h
  obtain ⟨B, hB⟩ := h 300000 (by norm_num)
  have h1 := hB (273 + 149058 * B) (by omega)
  have hcard : ((Finset.range (B + 1)).image (fun t => 273 + 149058 * t)).card = B + 1 := by
    rw [Finset.card_image_of_injective _ (fun a b (hab : 273 + 149058 * a = 273 + 149058 * b) => by omega),
      Finset.card_range]
  have hsub : (Finset.range (B + 1)).image (fun t => 273 + 149058 * t) ⊆
      (Finset.Icc 1 (273 + 149058 * B)).filter fun n => ¬ Agrees n := by
    intro x hx
    simp only [Finset.mem_image, Finset.mem_range] at hx
    obtain ⟨t, ht, rfl⟩ := hx
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨by omega, by nlinarith⟩, OMA.A348264c2.notAgrees t⟩
  have h2 := Finset.card_le_card hsub
  omega
