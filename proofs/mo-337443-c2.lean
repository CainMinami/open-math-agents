import OMAStatements.S_mo_337443_c2
import Mathlib

/-!
Part 1: over `ℚ[ε]` let `f p = p̄(ε)`, where `p̄` is the reduction of `p` modulo `ε`; it sends `ε` to `0` and `x` to `ε`. If
`f y = 0` then the constant and linear coefficients of `y` lie in `(ε)`, so `x = a + y q` is impossible. Part 2: a surjective
endomorphism of a noetherian ring is injective.
-/

namespace Coord337443

open MvPowerSeries

abbrev Dual : Type := DualNumber ℚ

noncomputable abbrev e1 : Fin 1 →₀ ℕ := Finsupp.single 0 1

lemma coeff_one_mul' {R : Type} [CommRing R] (p q : MvPowerSeries (Fin 1) R) :
    coeff e1 (p * q) = coeff 0 p * coeff e1 q + coeff e1 p * coeff 0 q := by
  classical
  rw [coeff_mul, Finsupp.antidiagonal_single, Finset.sum_map, Finset.Nat.antidiagonal_succ]
  simp

/-- `p ↦ p̄(ε)`. -/
noncomputable def evalEps : MvPowerSeries (Fin 1) Dual →+* Dual where
  toFun p := TrivSqZeroExt.inl (coeff 0 p).fst + TrivSqZeroExt.inr (coeff e1 p).fst
  map_one' := by
    have h : coeff e1 (1 : MvPowerSeries (Fin 1) Dual) = 0 := by
      classical
      rw [coeff_one, if_neg (by simp)]
    rw [h]; simp
  map_zero' := by simp
  map_add' p q := by
    ext <;> simp
  map_mul' p q := by
    have h0 : coeff 0 (p * q) = coeff 0 p * coeff 0 q := by simp
    rw [coeff_one_mul', h0]
    ext <;> simp [mul_comm]

lemma evalEps_surj : Function.Surjective evalEps := by
  intro a
  refine ⟨C (TrivSqZeroExt.inl a.fst) + C (TrivSqZeroExt.inl a.snd) * X 0, ?_⟩
  classical
  have h1 : coeff e1 (C (σ := Fin 1) (TrivSqZeroExt.inl a.fst : Dual)) = 0 := by
    rw [coeff_C, if_neg (by simp)]
  have h2 : coeff e1 (C (σ := Fin 1) (TrivSqZeroExt.inl a.snd : Dual)) = 0 := by
    rw [coeff_C, if_neg (by simp)]
  have h3 : coeff e1 (X (R := Dual) (0 : Fin 1)) = 1 := by rw [coeff_X, if_pos rfl]
  change TrivSqZeroExt.inl _ + TrivSqZeroExt.inr _ = a
  rw [map_add, map_add, coeff_one_mul', h1, h2, h3]
  ext <;> simp

lemma evalEps_zero {y : MvPowerSeries (Fin 1) Dual} (h : evalEps y = 0) :
    (coeff 0 y).fst = 0 ∧ (coeff e1 y).fst = 0 := by
  have h' : (TrivSqZeroExt.inl (coeff 0 y).fst + TrivSqZeroExt.inr (coeff e1 y).fst : Dual) = 0 := h
  exact ⟨by simpa using congrArg TrivSqZeroExt.fst h', by simpa using congrArg TrivSqZeroExt.snd h'⟩

lemma no_coordinate (e : MvPowerSeries (Fin 1) Dual ≃ₐ[Dual] MvPowerSeries (Fin 1) Dual)
    (h : evalEps (e (X 0)) = 0) : False := by
  classical
  obtain ⟨h0, h1⟩ := evalEps_zero h
  obtain ⟨p, hp⟩ := e.surjective (X 0)
  obtain ⟨q, hq⟩ : (X 0 : MvPowerSeries (Fin 1) Dual) ∣ p - C (coeff 0 p) := by
    rw [X_dvd_iff]
    intro m hm
    have hm0 : m = 0 := by
      refine Finsupp.ext fun i => ?_
      rw [Subsingleton.elim i 0, hm]; rfl
    subst hm0
    simp
  have hp2 : p = algebraMap Dual _ (coeff 0 p) + X 0 * q := by
    rw [← hq]; exact (add_sub_cancel _ _).symm
  have h3 : (X 0 : MvPowerSeries (Fin 1) Dual) = C (coeff 0 p) + e (X 0) * e q := by
    have h7 := congrArg e hp2
    rw [map_add, map_mul, e.commutes, hp] at h7
    exact h7
  have h4 := congrArg (fun z => (coeff e1 z).fst) h3
  have h5 : coeff e1 (X (R := Dual) (0 : Fin 1)) = 1 := by rw [coeff_X, if_pos rfl]
  have h6 : coeff e1 (C (σ := Fin 1) (coeff 0 p)) = 0 := by rw [coeff_C, if_neg (by simp)]
  simp only [map_add, h5, h6, coeff_one_mul', TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_mul, h0, h1] at h4
  simp at h4

lemma C_surj : Function.Surjective (C (σ := Fin 0) (R := Dual)) := by
  classical
  intro p
  refine ⟨coeff 0 p, ?_⟩
  ext1 n
  rw [Subsingleton.elim n 0]
  simp

lemma C_inj : Function.Injective (C (σ := Fin 0) (R := Dual)) := by
  intro a b h
  have := congrArg (constantCoeff) h
  simpa using this

instance : Module.Finite ℚ Dual := inferInstanceAs (Module.Finite ℚ (ℚ × ℚ))

instance : IsArtinianRing Dual := IsArtinianRing.of_finite ℚ Dual

lemma noeth_inj {R : Type} [CommRing R] [IsNoetherianRing R] (f : R →+* R) (hf : Function.Surjective f) :
    Function.Injective f := by
  let K : ℕ →o Ideal R :=
    { toFun := fun n => RingHom.ker (f ^ n)
      monotone' := monotone_nat_of_le_succ fun n x hx => by
        rw [RingHom.mem_ker] at hx ⊢
        rw [pow_succ', RingHom.mul_def, RingHom.comp_apply, hx, map_zero] }
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr ‹IsNoetherianRing R› K
  rw [injective_iff_map_eq_zero]
  intro a ha
  have hs : Function.Surjective (f ^ n) := by
    rw [RingHom.coe_pow]; exact hf.iterate n
  obtain ⟨b, rfl⟩ := hs a
  have hb : b ∈ K (n + 1) := by
    change b ∈ RingHom.ker (f ^ (n + 1))
    rw [RingHom.mem_ker, pow_succ', RingHom.mul_def, RingHom.comp_apply, ha]
  rw [← hn (n + 1) (Nat.le_succ n)] at hb
  exact hb

end Coord337443

open Coord337443 in
theorem OMA.solution : type_of% @OMA.S_mo_337443_c2.main := by
  constructor
  · refine ⟨Dual, inferInstance, inferInstance, inferInstance, inferInstance,
      (MvPowerSeries.C (σ := Fin 0) (R := Dual)).comp evalEps, C_surj.comp evalEps_surj, ?_⟩
    rintro ⟨e, he⟩
    exact no_coordinate e (C_inj (by rw [map_zero]; exact he))
  · intro A _ _ n f hf
    have hinj : Function.Injective f := noeth_inj f.toRingHom hf
    let g := AlgEquiv.ofBijective f ⟨hinj, hf⟩
    have hg : ∀ x, f (g.symm x) = x := fun x => g.apply_symm_apply x
    exact ⟨g.symm, fun i => ⟨hg _, fun y hy => hinj (hy.trans (hg _).symm)⟩⟩
