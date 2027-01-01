import OMAStatements.S_mo_41505_c2

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Manifold ContDiff

namespace OMA.S_mo_41505_c2

variable {K : Type} [RCLike K]

private theorem mono_maps {X Y : Mfd K} (f : Maps X Y) :
    Mono (C := Mfd K) (X := X) (Y := Y) f ↔ Function.Injective f := by
  constructor
  · intro hf x y h
    let a : Maps X X := ⟨fun _ => x, contMDiff_const⟩
    let b : Maps X X := ⟨fun _ => y, contMDiff_const⟩
    have e : a = b := hf.right_cancellation (Z := X) a b
      (ContMDiffMap.ext fun _ => h)
    exact congrArg (fun g : Maps X X => g x) e
  · intro hi
    constructor
    intro Z a b h
    apply ContMDiffMap.ext
    intro z
    apply hi
    exact congrArg (fun g : Maps Z Y => g z) h

private theorem results (K : Type) [RCLike K] [SecondCountableTopology K] :
    ManifoldResults K := by
  constructor
  · intro X Y f
    refine ⟨mono_maps f, fun hc => ?_⟩
    rw [mono_maps]
    exact ⟨fun h => ⟨h.isEmbedding.injective, h.isImmersion⟩,
      fun h => ⟨h.2, (f.contMDiff.continuous.isClosedEmbedding h.1).isEmbedding⟩⟩
  · let c : K → K × K := fun t => (t ^ 2, t ^ 3)
    have hs : ContDiff K ∞ c := (contDiff_id.pow 2).prodMk (contDiff_id.pow 3)
    let f : Maps (euclidean K K) (euclidean K (K × K)) :=
      ⟨c, contMDiff_iff_contDiff.mpr hs⟩
    refine ⟨f, fun _ => rfl, (mono_maps f).mpr ?_, ?_⟩
    · change Function.Injective c
      intro x y h
      have h₂ : x ^ 2 = y ^ 2 := congrArg Prod.fst h
      have h₃ : x ^ 3 = y ^ 3 := congrArg Prod.snd h
      by_cases hy : y = 0
      · simpa [hy] using h₂
      rw [pow_succ, pow_succ y, h₂] at h₃
      exact mul_left_cancel₀ (pow_ne_zero 2 hy) h₃
    · change ¬ Function.Injective (mfderiv 𝓘(K, K) 𝓘(K, K × K) c 0)
      rw [mfderiv_eq_fderiv]
      have hd : HasDerivAt c 0 0 := by
        change HasDerivAt c (0, 0) 0
        simpa [c] using
          (hasDerivAt_pow 2 (0 : K)).prodMk (hasDerivAt_pow 3 (0 : K))
      intro hi
      apply one_ne_zero (α := K)
      apply hi
      exact hd.deriv.trans (map_zero (fderiv K c 0)).symm

end OMA.S_mo_41505_c2

open OMA.S_mo_41505_c2

theorem OMA.solution : type_of% @OMA.S_mo_41505_c2.main := by
  refine ⟨?_, results ℝ, results ℂ⟩
  intro X Y f
  refine ⟨(pullback.isIso_diagonal_iff f).symm, fun _ => inferInstance, ?_⟩
  exact ⟨fun h => ⟨inferInstance, AlgebraicGeometry.IsImmersion.isImmersion_iff_exists.mp h⟩,
    fun h => AlgebraicGeometry.IsImmersion.isImmersion_iff_exists.mpr h.2⟩
