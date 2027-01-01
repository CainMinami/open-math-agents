import OMAReductions.R_oeis_a178785_R2
import Mathlib

open OMA.S_oeis_a178785 Finset
open scoped ArithmeticFunction.sigma

namespace ExponentBalance

lemma choices (e : ℕ) (he : e ≤ 12) :
    (∀ i : ℕ, (Nat.digits 12 e).getD i 0 ≤ (Nat.digits 12 12).getD i 0) ↔
      e = 0 ∨ e = 12 := by
  constructor
  · intro h
    have h' := h 0
    interval_cases e <;> first | omega | exact (by revert h'; decide)
  · rintro (rfl | rfl) i
    · simp
    · exact le_rfl

lemma small {u v : ℕ} (hu : u ≤ v) (hv : v ≤ 11) (i : ℕ) :
    (Nat.digits 12 u).getD i 0 ≤ (Nat.digits 12 v).getD i 0 := by
  by_cases h : u = 0
  · simp [h]
  rw [Nat.digits_of_lt _ _ h (by omega), Nat.digits_of_lt _ _ (by omega) (by omega)]
  cases i <;> simp [hu]


lemma endpoints {L d : ℕ} (ho : Odd L) (hL : ∀ p : ℕ, L.factorization p ≤ 11)
    (hd : d ∣ 2^12 * L) :
    kDiv 11 d (2^12 * L) ↔ d ∣ L ∨ 2^12 ∣ d := by
  have hl : L ≠ 0 := (show L ≠ 0 by obtain ⟨k,hk⟩ := ho; omega)
  have hn : 2^12 * L ≠ 0 := by positivity
  have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero hn hd
  have hle := (Nat.factorization_le_iff_dvd hd0 hn).mpr hd
  have h2 : ¬ 2 ∣ L := Nat.prime_two.coprime_iff_not_dvd.mp (Nat.coprime_two_left.mpr ho)
  have hzz : (2^12 * L).factorization 2 = 12 := by
    rw [Nat.factorization_mul (by decide) hl, Finsupp.add_apply,
      Nat.factorization_pow_self Nat.prime_two, Nat.factorization_eq_zero_of_not_dvd h2, add_zero]
  have cap : d.factorization 2 ≤ 12 := (hle 2).trans hzz.le
  constructor
  · intro h
    have h' := h 2 Nat.prime_two
    rw [hzz] at h'
    rcases (choices _ cap).mp h' with e | e
    · have cop : Nat.Coprime 2 d := Nat.prime_two.coprime_iff_not_dvd.mpr (by
        rw [Nat.prime_two.dvd_iff_one_le_factorization hd0, e]
        decide)
      exact Or.inl ((cop.symm.pow_right 12).dvd_of_dvd_mul_left hd)
    · exact Or.inr ((Nat.prime_two.pow_dvd_iff_le_factorization hd0).mpr e.ge)
  · intro h p hp i
    by_cases he : p = 2
    · subst p
      rw [hzz]
      apply (choices _ cap).mpr _ i
      rcases h with h | h
      · exact Or.inl (Nat.factorization_eq_zero_of_not_dvd (fun t => h2 (t.trans h)))
      · exact Or.inr (le_antisymm cap ((Nat.prime_two.pow_dvd_iff_le_factorization hd0).mp h))
    · apply small (hle p)
      rw [Nat.factorization_mul (by decide) hl, Finsupp.add_apply,
        Nat.prime_two.factorization_pow, Finsupp.single_eq_of_ne he, zero_add]
      exact hL p

open Classical in
lemma divisor_sum {L : ℕ} (ho : Odd L) (hL : ∀ p : ℕ, L.factorization p ≤ 11) :
    (∑ d ∈ (2^12 * L).divisors with kDiv 11 d (2^12 * L), d) =
      4097 * ∑ d ∈ L.divisors, d := by
  have hl := (show L ≠ 0 by obtain ⟨k,hk⟩ := ho; omega)
  have hn : 2^12 * L ≠ 0 := by positivity
  let f := fun d : ℕ => 2^12 * d
  have hf : Function.Injective f := fun _ _ h => Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2^12) h
  have hs : (2^12 * L).divisors.filter (fun d => kDiv 11 d (2^12 * L)) =
      L.divisors ∪ L.divisors.image f := by
    ext d
    simp only [mem_filter, Nat.mem_divisors, hn, hl, ne_eq, not_false_eq_true, and_true,
      mem_union, mem_image]
    constructor
    · rintro ⟨hd,h⟩
      rcases (endpoints ho hL hd).mp h with h | ⟨a,rfl⟩
      · exact Or.inl h
      · exact Or.inr ⟨a,Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2^12) hd,rfl⟩
    · rintro (h | ⟨a,ha,rfl⟩)
      · have hd := dvd_mul_of_dvd_right h (2^12)
        exact ⟨hd,(endpoints ho hL hd).mpr (Or.inl h)⟩
      · have hd := Nat.mul_dvd_mul_left (2^12) ha
        exact ⟨hd,(endpoints ho hL hd).mpr (Or.inr (dvd_mul_right _ _))⟩
  have dis : Disjoint L.divisors (L.divisors.image f) := by
    rw [Finset.disjoint_left]
    intro d hd hm
    obtain ⟨a,_,rfl⟩ := mem_image.mp hm
    exact (Nat.prime_two.coprime_iff_not_dvd.mp (Nat.coprime_two_left.mpr ho))
      ((show 2 ∣ 2^12 * a from dvd_mul_of_dvd_left (by decide) _).trans (Nat.mem_divisors.mp hd).1)
  rw [hs, sum_union dis, sum_image hf.injOn]
  change (∑ d ∈ L.divisors, d) + (∑ d ∈ L.divisors, 2^12 * d) = _
  rw [← Finset.mul_sum]
  ring


end ExponentBalance

open Classical in
theorem OMA.solution : OMA.R_oeis_a178785_R2.H1 := by
  intro L ho hc h
  let M := 2^12 * L
  let S := M.divisors.filter (fun d => kDiv 11 d M)
  have hm : 0 < M := h.1
  have hmem : M ∈ S := mem_filter.mpr
    ⟨Nat.mem_divisors.mpr ⟨dvd_refl _, hm.ne'⟩,fun _ _ _ => le_rfl⟩
  have he : S.erase M = M.divisors.filter (fun d => d < M ∧ kDiv 11 d M) := by
    ext d
    simp only [S, mem_erase, mem_filter]
    constructor
    · rintro ⟨hne, hd, hdiv⟩
      exact ⟨hd,lt_of_le_of_ne (Nat.le_of_dvd hm (Nat.mem_divisors.mp hd).1) hne,hdiv⟩
    · rintro ⟨hd, hlt, hdiv⟩
      exact ⟨hlt.ne,hd,hdiv⟩
  have hs : ∑ d ∈ S.erase M, d = M := by
    rw [he]
    exact h.2
  rw [← ExponentBalance.divisor_sum ho hc]
  change (∑ d ∈ S, d) = _
  rw [← sum_erase_add S (fun d => d) hmem, hs]
  unfold M
  ring
