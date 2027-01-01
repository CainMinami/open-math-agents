import OMAStatements.S_mo_243621_c2
import Mathlib
open IsLocalRing Polynomial OMA.S_mo_243621_c2

open IsDiscreteValuationRing (addVal)

/- The residue trace and Hensel argument is adapted from the proof of mo-243621. -/
private theorem firstLevel : ∀ (A B : Type) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CommRing B] [IsDomain B] [IsDiscreteValuationRing B] [Algebra A B] [Module.Finite A B]
    [CharZero A]
    [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
    [IsAdicComplete (IsLocalRing.maximalIdeal B) B]
    [Finite (IsLocalRing.ResidueField A)] (p l : ℕ),
    p.Prime → l.Prime → l ≠ p → (p : A) ∈ IsLocalRing.maximalIdeal A →
    Function.Injective (algebraMap A B) → Module.finrank A B = l →
    (IsLocalRing.maximalIdeal A).map (algebraMap A B) = IsLocalRing.maximalIdeal B →
    ∃ ζ : B, ∃ n : ℕ, 0 < n ∧ ζ ^ n = 1 ∧
      Algebra.trace A B ζ ∈ IsLocalRing.maximalIdeal A := by
  intro A B _ _ _ _ _ _ _ _ _ _ hcB hfin p l _ hl _ _ hinj hrank hmax
  classical
  have : Module.IsTorsionFree A B := Module.isTorsionFree_iff_algebraMap_injective.mpr hinj
  have : Module.Free A B := inferInstance
  have hIm : ((maximalIdeal A).map (algebraMap A B)).IsMaximal := by
    rw [hmax]; exact maximalIdeal.isMaximal B
  have : IsAdicComplete ((maximalIdeal A).map (algebraMap A B)) B := by
    rw [hmax]; exact hcB
  let : Field (A ⧸ maximalIdeal A) := Ideal.Quotient.field _
  let : Field (B ⧸ (maximalIdeal A).map (algebraMap A B)) := Ideal.Quotient.field _
  have hfr : Module.finrank (A ⧸ maximalIdeal A)
      (B ⧸ (maximalIdeal A).map (algebraMap A B)) = l := by
    rw [IsLocalRing.finrank_quotient_map, hrank]
  have : Module.Finite (A ⧸ maximalIdeal A) (B ⧸ (maximalIdeal A).map (algebraMap A B)) :=
    Module.Finite.of_restrictScalars_finite A _ _
  have hker : LinearMap.ker (Algebra.trace (A ⧸ maximalIdeal A)
      (B ⧸ (maximalIdeal A).map (algebraMap A B))) ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    rw [Module.finrank_self, hfr]
    exact hl.one_lt
  obtain ⟨xb, hxb, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have : Finite (A ⧸ maximalIdeal A) := hfin
  have : Finite (B ⧸ (maximalIdeal A).map (algebraMap A B)) :=
    Module.finite_of_finite (A ⧸ maximalIdeal A)
  have := Fintype.ofFinite (B ⧸ (maximalIdeal A).map (algebraMap A B))
  have hpow := FiniteField.pow_card_sub_one_eq_one xb hx0
  have hcard : 1 < Fintype.card (B ⧸ (maximalIdeal A).map (algebraMap A B)) :=
    Fintype.one_lt_card
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective xb
  obtain ⟨N, hN⟩ : ∃ N, N = Fintype.card (B ⧸ (maximalIdeal A).map (algebraMap A B)) - 1 :=
    ⟨_, rfl⟩
  rw [← hN] at hpow
  have hNpos : 0 < N := by omega
  have hNk : ((N : ℕ) : B ⧸ (maximalIdeal A).map (algebraMap A B)) = -1 := by
    have h0 := FiniteField.cast_card_eq_zero (B ⧸ (maximalIdeal A).map (algebraMap A B))
    rw [hN, Nat.cast_sub hcard.le, h0]
    simp
  have hmonic : (X ^ N - C (1 : B)).Monic := monic_X_pow_sub_C 1 hNpos.ne'
  have h1 : (X ^ N - C (1 : B)).eval x ∈ (maximalIdeal A).map (algebraMap A B) := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    simp [hpow]
  have h2 : IsUnit (Ideal.Quotient.mk ((maximalIdeal A).map (algebraMap A B))
      ((derivative (X ^ N - C (1 : B))).eval x)) := by
    rw [isUnit_iff_ne_zero]
    simp only [derivative_sub, derivative_X_pow, derivative_C, sub_zero, eval_mul,
      eval_pow, eval_X, eval_natCast, map_mul, map_pow, map_natCast]
    exact mul_ne_zero (by rw [hNk]; simp) (pow_ne_zero _ hx0)
  obtain ⟨ζ, hroot, hζ⟩ := HenselianRing.is_henselian (R := B)
    (I := (maximalIdeal A).map (algebraMap A B)) _ hmonic x h1 h2
  refine ⟨ζ, N, hNpos, ?_, ?_⟩
  · have : ζ ^ N - 1 = 0 := by simpa [IsRoot.def] using hroot
    exact sub_eq_zero.mp this
  · have hq := Algebra.trace_quotient_mk (R := A) (S := B) ζ
    rw [Ideal.Quotient.eq.mpr hζ, LinearMap.mem_ker.mp hxb] at hq
    exact Ideal.Quotient.eq_zero_iff_mem.mp hq.symm

section
variable {B : Type} [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
    {p : ℕ}

private theorem principal_trivial (hp : p.Prime) (hm : (p : B) ∈ maximalIdeal B)
    (hne : (p : B) ≠ 0) (x : B)
    (hx : Ideal.Quotient.mk (Ideal.span {((p : B) ^ 2)}) x = 1)
    (n : ℕ) (hn : 0 < n) (h : x ^ n = 1) : x = 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h1 : n = 1
    · simpa [h1] using h
    obtain ⟨r, hr, hd⟩ := Nat.exists_prime_and_dvd h1
    apply ih (n / r) (Nat.div_lt_self hn hr.one_lt) (Nat.div_pos (Nat.le_of_dvd hn hd) hr.pos)
    let y := x ^ (n / r)
    change y = 1
    by_contra hy
    have hy' : y ^ r = 1 := by rw [show y = x ^ (n / r) from rfl, ← pow_mul, Nat.div_mul_cancel hd, h]
    have hz : ∑ i ∈ Finset.range r, y ^ i = 0 := by
      apply (mul_eq_zero.mp _).resolve_right (sub_ne_zero.mpr hy)
      rw [geom_sum_mul, hy', sub_self]
    have hd2 : (p : B) ^ 2 ∣ (r : B) := by
      rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
      let q := Ideal.Quotient.mk (Ideal.span {((p : B) ^ 2)})
      have hyq : q y = 1 := by
        change q x = 1 at hx
        unfold y
        rw [map_pow, hx, one_pow]
      change q (r : B) = 0
      calc
        _ = ∑ _i ∈ Finset.range r, (1 : B ⧸ Ideal.span {((p : B) ^ 2)}) := by simp
        _ = q (∑ i ∈ Finset.range r, y ^ i) := by
          rw [map_sum]
          apply Finset.sum_congr rfl
          intro i _
          rw [map_pow, hyq, one_pow]
        _ = 0 := by rw [hz, map_zero]
    obtain ⟨a, ha⟩ := hd2
    have hp0 := (residue_eq_zero_iff _).mpr hm
    have hr0 : (r : ResidueField B) = 0 := by
      rw [← map_natCast (residue B), ha, map_mul, map_pow, hp0]
      simp
    rw [map_natCast] at hp0
    have he := (CharP.ringChar_of_prime_eq_zero hr hr0).symm.trans
      (CharP.ringChar_of_prime_eq_zero hp hp0)
    rw [he, sq, mul_assoc] at ha
    have hu : (p : B) * a = 1 := mul_left_cancel₀ hne (ha.symm.trans (mul_one _).symm)
    exact (show ¬ IsUnit (p : B) from hm) ⟨⟨_, a, hu, (mul_comm _ _).trans hu⟩, rfl⟩

private theorem kills (hp : p.Prime) (hm : (p : B) ∈ maximalIdeal B)
    (hne : (p : B) ≠ 0) (x : B) (n : ℕ) (hn : 0 < n) (h : x ^ n = 1) :
    x ^ bound B p = 1 := by
  let I : Ideal B := Ideal.span {((p : B) ^ 2)}
  let q := Ideal.Quotient.mk I
  apply principal_trivial hp hm hne _ _ n hn
  · rw [← pow_mul, mul_comm, pow_mul, h, one_pow]
  · change q (x ^ bound B p) = 1
    rw [map_pow]
    have hq : q x ^ n = 1 := by rw [← map_pow, h, map_one]
    let u := Units.ofPowEqOne (q x) n hq hn.ne'
    have hu : u ^ Nat.card (B ⧸ I)ˣ = 1 := pow_card_eq_one'
    have he := congrArg Units.val hu
    rw [Units.val_pow_eq_pow_val, Units.val_one] at he
    exact he

private theorem bound_pos (hne : (p : B) ≠ 0) [Finite (B ⧸ maximalIdeal B)] :
    0 < bound B p := by
  let I : Ideal B := Ideal.span {((p : B) ^ 2)}
  have hI : I ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp (pow_ne_zero _ hne)
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible B
  obtain ⟨k, hk⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible hI hπ
  have : Finite (B ⧸ I) := by
    rw [hk, ← Ideal.span_singleton_pow, ← hπ.maximalIdeal_eq]
    exact Ideal.finite_quotient_pow (IsNoetherian.noetherian _) k
  exact Nat.card_pos (α := (B ⧸ I)ˣ)

end

theorem OMA.solution : type_of% @OMA.S_mo_243621_c2.main := by
  intro A B _ _ _ _ _ _ _ _ _ _ _ hfin p l hp hl hlp ha hinj hrank hmax
  classical
  have hm : (p : B) ∈ maximalIdeal B := by
    rw [← hmax, ← map_natCast (algebraMap A B)]
    exact Ideal.mem_map_of_mem _ ha
  have hne : (p : B) ≠ 0 := by
    rw [← map_natCast (algebraMap A B), ← map_zero (algebraMap A B)]
    exact hinj.ne (Nat.cast_ne_zero.mpr hp.ne_zero)
  have : Finite (B ⧸ maximalIdeal B) := by
    rw [← hmax]
    have : Finite (A ⧸ maximalIdeal A) := hfin
    have : Module.Finite (A ⧸ maximalIdeal A) (B ⧸ (maximalIdeal A).map (algebraMap A B)) :=
      Module.Finite.of_restrictScalars_finite A _ _
    exact Module.finite_of_finite (A ⧸ maximalIdeal A)
  have hb := bound_pos hne
  let S := (X ^ bound B p - C (1 : B)).roots.toFinset
  let v := fun x : B => addVal A (Algebra.trace A B x)
  have hs (x : B) : x ∈ S ↔ x ^ bound B p = 1 := by
    have hn := (monic_X_pow_sub_C (1 : B) hb.ne').ne_zero
    unfold S
    rw [Multiset.mem_toFinset, mem_roots hn, IsRoot.def, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero]
  have hle (x : B) (n : ℕ) (hn : 0 < n) (hx : x ^ n = 1) :
      v x ≤ cutoff A B p :=
    Finset.le_sup (f := v) ((hs x).mpr (kills hp hm hne x n hn hx))
  obtain ⟨z, hz, he⟩ := Finset.exists_mem_eq_sup S ⟨1, (hs 1).mpr (one_pow _)⟩ v
  change cutoff A B p = v z at he
  have hmemb (x : B) (t : ℕ) : Algebra.trace A B x ∈ maximalIdeal A ^ t ↔
      (t : ℕ∞) ≤ v x := by
    obtain ⟨a, ha'⟩ := IsDiscreteValuationRing.exists_irreducible A
    rw [ha'.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton,
      ← IsDiscreteValuationRing.addVal_le_iff_dvd, ha'.addVal_pow]
  refine ⟨hb, ?_, ?_, ?_⟩
  · obtain ⟨x, n, hn, hx, ht⟩ := firstLevel A B p l hp hl hlp ha hinj hrank hmax
    have h1 := (hmemb x 1).mp (by simpa using ht)
    simpa using h1.trans (hle x n hn hx)
  · intro t
    constructor
    · rintro ⟨x, n, hn, hx, ht⟩
      exact ((hmemb x t).mp ht).trans (hle x n hn hx)
    · intro ht
      exact ⟨z, _, hb, (hs z).mp hz, (hmemb z t).mpr (he ▸ ht)⟩
  · constructor
    · intro ht
      exact ⟨z, _, hb, (hs z).mp hz, IsDiscreteValuationRing.addVal_eq_top_iff.mp
        (he.symm.trans ht)⟩
    · rintro ⟨x, n, hn, hx, ht⟩
      apply top_unique
      have hv : v x = ⊤ := IsDiscreteValuationRing.addVal_eq_top_iff.mpr ht
      exact hv ▸ hle x n hn hx
