import OMAStatements.S_mo_448562
import Mathlib
open OMA.S_mo_448562

open Polynomial NumberField

namespace OMA
noncomputable abbrev f3 : ℤ[X] := X ^ 2 + C 3

theorem f3_map : f3.map (Int.castRingHom ℚ) = X ^ 2 + 3 := by
  simp [f3]

theorem aeval_f3 {L : Type} [Field L] {_i : Algebra ℚ L} (x : L) :
    aeval x (f3.map (Int.castRingHom ℚ)) = x ^ 2 + 3 := by
  rw [f3_map, map_add, map_pow, aeval_X, map_ofNat]

theorem exists_root : ∃ β : SF f3, β ^ 2 + 3 = 0 := by
  have hs := SplittingField.splits (f3.map (Int.castRingHom ℚ))
  obtain ⟨x, hx⟩ := hs.exists_eval_eq_zero (by
    rw [Polynomial.degree_map, f3_map]
    have : (X ^ 2 + 3 : ℚ[X]).degree = 2 := by compute_degree!
    rw [this]; decide)
  refine ⟨x, ?_⟩
  rw [eval_map_algebraMap, aeval_f3] at hx
  exact hx

theorem omega_int {K : Type} [Field K] [CharZero K] (β : K) (hβ : β ^ 2 + 3 = 0) :
    IsIntegral ℤ ((β - 1) / 2) := by
  refine ⟨X ^ 2 + X + 1, by monicity!, ?_⟩
  simp only [eval₂_add, eval₂_pow, eval₂_X, eval₂_one]
  field_simp
  linear_combination hβ

theorem finrank_le (β : SF f3) (hβ : β ^ 2 + 3 = 0) :
    Module.finrank ℚ (SF f3) ≤ 2 := by
  have h : Algebra.adjoin ℚ {β} = ⊤ := by
    apply top_unique
    refine (SplittingField.adjoin_rootSet (f3.map (Int.castRingHom ℚ))).ge.trans ?_
    refine Algebra.adjoin_le ?_
    intro x hx
    rw [mem_rootSet', aeval_f3] at hx
    have e : x ^ 2 = β ^ 2 := by linear_combination hx.2 - hβ
    have m : β ∈ Algebra.adjoin ℚ {β} := Algebra.subset_adjoin (by simp)
    rcases eq_or_eq_neg_of_sq_eq_sq x β e with rfl | rfl
    · exact m
    · exact neg_mem m
  have z : aeval β (X ^ 2 + 3 : ℚ[X]) = 0 := by rw [map_add,map_pow,aeval_X,map_ofNat,hβ]
  have i : IsIntegral ℚ β := ⟨X ^ 2 + 3, by monicity!, z⟩
  rw [(PowerBasis.ofAdjoinEqTop i h).finrank, PowerBasis.ofAdjoinEqTop_dim]
  refine (natDegree_le_natDegree (minpoly.degree_le_of_ne_zero ℚ β (by exact (show (X ^ 2 + 3 : ℚ[X]).Monic by monicity!).ne_zero) z)).trans ?_
  compute_degree!

noncomputable def om {K : Type} [Field K] [CharZero K] (β : K) (hβ : β ^ 2 + 3 = 0) : 𝓞 K :=
  ⟨(β - 1) / 2, omega_int β hβ⟩

theorem om_coe {K : Type} [Field K] [CharZero K] (β : K) (hβ : β ^ 2 + 3 = 0) :
    ((om β hβ : 𝓞 K) : K) = (β - 1) / 2 := rfl

theorem om_rel {K : Type} [Field K] [CharZero K] (β : K) (hβ : β ^ 2 + 3 = 0) :
    om β hβ ^ 2 + om β hβ + 1 = 0 := by
  apply RingOfIntegers.ext
  simp only [RingOfIntegers.coe_eq_algebraMap, map_add, map_pow, map_one, map_zero]
  change ((β-1)/2)^2 + (β-1)/2 + 1 = 0
  field_simp
  linear_combination hβ

theorem aeval_f3z {L : Type} [Field L] {_i : Algebra ℤ L} (x : L) : aeval x f3 = x ^ 2 + 3 := by
  unfold f3
  rw [map_add, map_pow, aeval_X, aeval_C, map_ofNat]

theorem unram {K : Type} [Field K] [NumberField K] (hK : Module.finrank ℚ K ≤ 2)
    (β : K) (hβ : β ^ 2 + 3 = 0) : Unramified K 2 := by
  intro P hP h2P h2P2
  have h2P' : (2 : 𝓞 K) ∈ P := by exact_mod_cast h2P
  have h2P2' : (2 : 𝓞 K) ∈ P ^ 2 := by exact_mod_cast h2P2
  have hω := om_rel β hβ
  have hPbot : P ≠ ⊥ := by
    intro h
    rw [h, Ideal.mem_bot] at h2P'
    exact two_ne_zero h2P'
  have h3 : 3 ≤ Ideal.absNorm P := by
    classical
    have hne0 : Ideal.absNorm P ≠ 0 := by
      rw [Ne, Ideal.absNorm_eq_zero_iff]; exact hPbot
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply] at hne0 ⊢
    haveI : Finite (𝓞 K ⧸ P) := Nat.finite_of_card_ne_zero hne0
    haveI := Fintype.ofFinite (𝓞 K ⧸ P)
    haveI := hP
    rw [Nat.card_eq_fintype_card]
    have hw : (Ideal.Quotient.mk P (om β hβ)) ^ 2 + Ideal.Quotient.mk P (om β hβ) + 1
        = 0 := by
      simpa using congrArg (Ideal.Quotient.mk P) hω
    have h2q : (2 : 𝓞 K ⧸ P) = 0 := by
      have := Ideal.Quotient.eq_zero_iff_mem.mpr h2P'
      rw [map_ofNat] at this
      exact this
    have hA : (0 : 𝓞 K ⧸ P) ≠ 1 := zero_ne_one
    have hB : (0 : 𝓞 K ⧸ P) ≠ Ideal.Quotient.mk P (om β hβ) := by
      intro h; rw [← h] at hw
      simp at hw
    have hC : (1 : 𝓞 K ⧸ P) ≠ Ideal.Quotient.mk P (om β hβ) := by
      intro h; rw [← h] at hw
      exact one_ne_zero (by linear_combination hw - h2q)
    have hcard : ({0, 1, Ideal.Quotient.mk P (om β hβ)} : Finset (𝓞 K ⧸ P)).card = 3 :=
      Finset.card_eq_three.mpr ⟨_, _, _, hA, hB, hC, rfl⟩
    rw [← hcard]; exact Finset.card_le_univ _
  have hle : Ideal.span {(2 : 𝓞 K)} ≤ P ^ 2 := by rwa [Ideal.span_singleton_le_iff_mem]
  have hdvd := Ideal.absNorm_dvd_absNorm_of_le hle
  rw [map_pow, Ideal.absNorm_span_singleton] at hdvd
  have h2alg : (2 : 𝓞 K) = algebraMap ℤ (𝓞 K) 2 := by simp
  rw [h2alg, Algebra.norm_algebraMap, RingOfIntegers.rank, Int.natAbs_pow] at hdvd
  have hpow : 2 ^ Module.finrank ℚ K ≤ 4 := Nat.pow_le_pow_right (by norm_num) hK
  have hle2 := Nat.le_of_dvd (by positivity) hdvd
  have h22 : (2 : ℤ).natAbs = 2 := rfl
  rw [h22] at hle2
  nlinarith

end OMA

open OMA

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_448562.main) := by
  intro h
  obtain ⟨β0, hβ0⟩ := exists_root
  haveI : NumberField (SF f3) := ⟨⟩
  have hunr := unram (finrank_le β0 hβ0) β0 hβ0
  have hmon : f3.Monic := by unfold f3; monicity!
  have hdeg : f3.natDegree = 2 := by unfold f3; compute_degree!
  have hirr : Irreducible f3 := by
    rw [hmon.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)]
    refine Multiset.eq_zero_of_forall_notMem fun x hx => ?_
    rw [mem_roots hmon.ne_zero, IsRoot.def] at hx
    simp [f3] at hx
    nlinarith [sq_nonneg x]
  have key := (h f3 hmon hirr (by omega) 2 Nat.prime_two hunr).mp
    ⟨1, by simp [f3]; decide⟩
  obtain ⟨P, σ, ⟨hP, h2P, hfrob⟩, β, hβ, hσβ⟩ := key
  have hβ2 : β ^ 2 + 3 = 0 := by
    rw [aeval_f3z] at hβ
    exact hβ
  obtain ⟨y, hy, hyP⟩ := hfrob (om β hβ2)
  have hσω : σ ((om β hβ2 : 𝓞 (SF f3)) : SF f3) =
      ((om β hβ2 : 𝓞 (SF f3)) : SF f3) := by
    rw [om_coe, map_div₀, map_sub, map_one, map_ofNat, hσβ]
  have hyω : y = om β hβ2 := RingOfIntegers.ext (hy.trans hσω)
  rw [hyω] at hyP
  have hω := om_rel β hβ2
  have h2P' : (2 : 𝓞 (SF f3)) ∈ P := by exact_mod_cast h2P
  have h1 : (1 : 𝓞 (SF f3)) ∈ P := by
    have e : (1 : 𝓞 (SF f3)) = (om β hβ2 - om β hβ2 ^ 2)
        - 2 * om β hβ2 + (om β hβ2 ^ 2 + om β hβ2 + 1) := by ring
    rw [e, hω, add_zero]
    exact P.sub_mem hyP (P.mul_mem_right (om β hβ2) h2P')
  exact hP.ne_top ((Ideal.eq_top_iff_one P).mpr h1)
