import OMAStatements.S_mo_243621_c2
import Mathlib

namespace OMA_Helpers
open IsLocalRing Polynomial
open IsDiscreteValuationRing hiding maximalIdeal

lemma rou_eq_one {B : Type} [CommRing B] [IsDomain B] [IsLocalRing B] [CharZero B]
    {p : ℕ} (hp : p.Prime) (hpm : (p : B) ∈ maximalIdeal B) {z : B} {n : ℕ} (hn : 0 < n)
    (hz : z ^ n = 1) (h : (p : B) ^ 2 ∣ z - 1) : z = 1 := by
  by_contra hne
  have hpu : ¬ IsUnit (p : B) := by
    rwa [← mem_nonunits_iff, ← mem_maximalIdeal]
  have hfin : IsOfFinOrder z := isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, hz⟩
  have hm0 : 0 < orderOf z := hfin.orderOf_pos
  have hm1 : orderOf z ≠ 1 := fun h1 => hne (orderOf_eq_one_iff.mp h1)
  set q := (orderOf z).minFac with hq
  have hqp : q.Prime := Nat.minFac_prime hm1
  obtain ⟨k, hk⟩ : q ∣ orderOf z := Nat.minFac_dvd _
  have hk0 : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · rw [h0] at hk; omega
    · exact h0
  set y := z ^ k with hy
  have hyq : y ^ q = 1 := by
    rw [hy, ← pow_mul, mul_comm, ← hk, pow_orderOf_eq_one]
  have hy1 : y ≠ 1 := by
    intro h1
    have h2 := orderOf_dvd_of_pow_eq_one h1
    have h3 := Nat.le_of_dvd hk0 h2
    have h4 := hqp.two_le
    nlinarith
  have hyd : (p : B) ^ 2 ∣ y - 1 := h.trans (by simpa using sub_dvd_pow_sub_pow z 1 k)
  have hs : ∑ i ∈ Finset.range q, y ^ i = 0 := by
    have := geom_sum_mul y q
    rw [hyq, sub_self] at this
    exact (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr hy1)
  have hd : (p : B) ^ 2 ∣ ∑ i ∈ Finset.range q, (y ^ i - 1) :=
    Finset.dvd_sum fun i _ => hyd.trans (by simpa using sub_dvd_pow_sub_pow y 1 i)
  rw [Finset.sum_sub_distrib, hs] at hd
  have hd' : (p : B) ^ 2 ∣ (q : B) := by simpa using hd
  by_cases hpq : p = q
  · rw [← hpq] at hd'
    obtain ⟨c, hc⟩ := hd'
    have hp0 : (p : B) ≠ 0 := by exact_mod_cast hp.ne_zero
    apply hpu
    refine IsUnit.of_mul_eq_one c (mul_left_cancel₀ hp0 ?_)
    rw [mul_one, ← mul_assoc, ← pow_two]; exact hc.symm
  · have hco : IsCoprime (p : B) (q : B) := by
      have := (Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes hp hqp).mpr hpq))
      simpa using this.map (Int.castRingHom B)
    exact hpu (hco.isUnit_of_dvd' dvd_rfl ((dvd_pow_self _ two_ne_zero).trans hd'))

lemma val_iff {A : Type} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] (a : A) (t : ℕ) :
    a ∈ maximalIdeal A ^ t ↔ (t : ℕ∞) ≤ addVal A a := by
  obtain ⟨w, hw⟩ := exists_irreducible A
  rw [hw.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton,
    ← addVal_le_iff_dvd, hw.addVal_pow]

lemma teich {B : Type} [CommRing B] [IsDomain B] [IsLocalRing B]
    [IsAdicComplete (maximalIdeal B) B] [Finite (B ⧸ maximalIdeal B)]
    (b : B) (hb : b ∉ maximalIdeal B) :
    ∃ z : B, ∃ n : ℕ, 0 < n ∧ z ^ n = 1 ∧ z - b ∈ maximalIdeal B := by
  letI : Field (B ⧸ maximalIdeal B) := Ideal.Quotient.field _
  letI := Fintype.ofFinite (B ⧸ maximalIdeal B)
  set c := Fintype.card (B ⧸ maximalIdeal B) with hc
  have hc1 : 1 < c := Fintype.one_lt_card
  have hb0 : Ideal.Quotient.mk (maximalIdeal B) b ≠ 0 := by
    rwa [Ne, Ideal.Quotient.eq_zero_iff_mem]
  have hcard : ((c : ℕ) : B ⧸ maximalIdeal B) = 0 := FiniteField.cast_card_eq_zero _
  obtain ⟨z, hz, hzb⟩ := HenselianRing.is_henselian (I := maximalIdeal B)
    (X ^ (c - 1) - C (1 : B)) (monic_X_pow_sub_C _ (by omega)) b
    (by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      simp [FiniteField.pow_card_sub_one_eq_one _ hb0, hc])
    (by
      have h1 : ((c - 1 : ℕ) : B ⧸ maximalIdeal B) = -1 := by
        rw [Nat.cast_sub hc1.le, hcard]; simp
      simp only [derivative_sub, derivative_X_pow, derivative_C, sub_zero, eval_mul, eval_pow,
        eval_X, eval_C, map_mul, map_pow, map_natCast, h1, eval_natCast]
      exact (isUnit_one.neg).mul ((isUnit_iff_ne_zero.mpr hb0).pow _))
  refine ⟨z, c - 1, by omega, ?_, hzb⟩
  simpa [IsRoot, sub_eq_zero] using hz

lemma exists_trace {A B : Type} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CommRing B] [IsDomain B] [IsDiscreteValuationRing B] [Algebra A B] [Module.Finite A B]
    [Module.Free A B] (h1 : 1 < Module.finrank A B)
    (hm : (maximalIdeal A).map (algebraMap A B) = maximalIdeal B) :
    ∃ b : B, b ∉ maximalIdeal B ∧ ∀ z : B, z - b ∈ maximalIdeal B →
      Algebra.trace A B z ∈ maximalIdeal A := by
  letI : Field (A ⧸ maximalIdeal A) := Ideal.Quotient.field _
  have hf := finrank_quotient_map (R := A) (S := B)
  have : Module.Finite (A ⧸ maximalIdeal A) (B ⧸ (maximalIdeal A).map (algebraMap A B)) :=
    Module.Finite.of_restrictScalars_finite A _ _
  have hk := LinearMap.ker_ne_bot_of_finrank_lt
    (f := Algebra.trace (A ⧸ maximalIdeal A) (B ⧸ (maximalIdeal A).map (algebraMap A B)))
    (by rw [Module.finrank_self]; exact hf ▸ h1)
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
  refine ⟨b, ?_, fun z hz => ?_⟩
  · rw [← hm, ← Ideal.Quotient.eq_zero_iff_mem]; exact hx0
  · rw [← hm, ← Ideal.Quotient.eq] at hz
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← Algebra.trace_quotient_mk, hz]
    exact hx

end OMA_Helpers

open OMA_Helpers OMA.S_mo_243621_c2 IsLocalRing Polynomial
open IsDiscreteValuationRing hiding maximalIdeal

theorem OMA.solution : type_of% @OMA.S_mo_243621_c2.main := by
  intro A B _ _ _ _ _ _ _ _ _ _ _ _ p l hp hl hlp hpA hinj hrank hm
  classical
  haveI : Module.IsTorsionFree A B := by
    rw [Module.isTorsionFree_iff_algebraMap_injective]; exact hinj
  haveI : Module.Free A B := inferInstance
  haveI : CharZero B := charZero_of_injective_algebraMap hinj
  have hpB : (p : B) ∈ maximalIdeal B := by
    rw [← hm]; simpa using Ideal.mem_map_of_mem (algebraMap A B) hpA
  haveI hfA : Finite (A ⧸ maximalIdeal A) := ‹Finite (ResidueField A)›
  haveI hfB : Finite (B ⧸ maximalIdeal B) := by
    rw [← hm]
    have : Module.Finite (A ⧸ maximalIdeal A) (B ⧸ (maximalIdeal A).map (algebraMap A B)) :=
      Module.Finite.of_restrictScalars_finite A _ _
    exact Module.finite_of_finite (A ⧸ maximalIdeal A)
  haveI : Finite (ResidueField B) := hfB
  have hp0 : (p : B) ≠ 0 := by exact_mod_cast hp.ne_zero
  haveI hfp : Finite (B ⧸ Ideal.span {((p : B) ^ 2)}) := by
    rw [IsLocalRing.finite_quotient_iff]
    obtain ⟨w, hw⟩ := exists_irreducible B
    obtain ⟨n, hn⟩ := associated_pow_irreducible (pow_ne_zero 2 hp0) hw
    refine ⟨n, ?_⟩
    rw [hw.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.span_singleton_le_span_singleton]
    exact hn.dvd
  have hM : 0 < bound B p := Nat.card_pos
  have hroot : ∀ z : B, (∃ n : ℕ, 0 < n ∧ z ^ n = 1) → z ^ bound B p = 1 := by
    rintro z ⟨n, hn, hz⟩
    refine rou_eq_one hp hpB hn (by rw [← pow_mul, mul_comm, pow_mul, hz, one_pow]) ?_
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq]
    have hu : IsUnit (Ideal.Quotient.mk (Ideal.span {((p : B) ^ 2)}) z) :=
      (IsUnit.of_pow_eq_one hz hn.ne').map _
    obtain ⟨u, hu⟩ := hu
    rw [map_pow, ← hu, map_one, ← Units.val_pow_eq_pow_val, bound, pow_card_eq_one', Units.val_one]
  have hmem : ∀ z : B, z ∈ (X ^ bound B p - C (1 : B)).roots.toFinset ↔
      ∃ n : ℕ, 0 < n ∧ z ^ n = 1 := by
    intro z
    rw [Multiset.mem_toFinset, mem_roots (X_pow_sub_C_ne_zero hM _)]
    constructor
    · intro h; exact ⟨_, hM, by simpa [IsRoot, sub_eq_zero] using h⟩
    · intro h; simpa [IsRoot, sub_eq_zero] using hroot z h
  have hcut : ∃ z : B, (∃ n : ℕ, 0 < n ∧ z ^ n = 1) ∧
      cutoff A B p = addVal A (Algebra.trace A B z) := by
    obtain ⟨z, hz, h⟩ := Finset.exists_mem_eq_sup (X ^ bound B p - C (1 : B)).roots.toFinset
      ⟨1, (hmem 1).mpr ⟨1, one_pos, one_pow _⟩⟩ (fun x => addVal A (Algebra.trace A B x))
    refine ⟨z, (hmem z).mp hz, ?_⟩
    rw [← h, cutoff]
  have hle : ∀ z : B, (∃ n : ℕ, 0 < n ∧ z ^ n = 1) →
      addVal A (Algebra.trace A B z) ≤ cutoff A B p := by
    intro z hz
    have := Finset.le_sup (f := fun x => addVal A (Algebra.trace A B x)) ((hmem z).mpr hz)
    refine this.trans (le_of_eq ?_)
    rw [cutoff]
  obtain ⟨z0, hz0, hc0⟩ := hcut
  refine ⟨hM, ?_, ?_, ?_⟩
  · obtain ⟨b, hb, hbt⟩ := exists_trace (A := A) (B := B) (hrank ▸ hl.one_lt) hm
    obtain ⟨z, n, hn, hz, hzb⟩ := teich b hb
    refine le_trans ?_ (hle z ⟨n, hn, hz⟩)
    have := (val_iff (Algebra.trace A B z) 1).mp (by simpa using hbt z hzb)
    simpa using this
  · intro t
    constructor
    · rintro ⟨z, n, hn, hz, ht⟩
      exact ((val_iff _ _).mp ht).trans (hle z ⟨n, hn, hz⟩)
    · intro ht
      obtain ⟨n, hn, hz⟩ := hz0
      exact ⟨z0, n, hn, hz, (val_iff _ _).mpr (hc0 ▸ ht)⟩
  · constructor
    · intro h
      obtain ⟨n, hn, hz⟩ := hz0
      exact ⟨z0, n, hn, hz, addVal_eq_top_iff.mp (hc0 ▸ h)⟩
    · rintro ⟨z, n, hn, hz, ht⟩
      have := hle z ⟨n, hn, hz⟩
      rw [ht, addVal_zero] at this
      exact top_le_iff.mp this
