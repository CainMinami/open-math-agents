import OMAStatements.S_mo_434278
import Mathlib

open scoped Classical
open OMA.S_mo_434278

namespace OMA.R_mo_434278_R1

/-!
First reduction for mo-434278 (uniform boundedness of elliptic-curve torsion over number
fields of fixed degree; https://mathoverflow.net/questions/434278).

H1 (published: Merel, Invent. Math. 124 (1996); order form as in Parent 1999): for each degree
    `d > 0` there is `B` such that over every characteristic-zero field `K` of `ℚ`-rank `d`
    (every number field of degree `d`) and every elliptic curve `E/K`, every `K`-rational
    torsion point has additive order at most `B`.
H2 (kernel bound): for `E/K` over a characteristic-zero field and `N > 0`, the kernel of
    multiplication by `N` on `E(K)` is finite of cardinality at most `N^2`.
Why they give the target: take `M = B! = prod_{i=1}^{B} i`. Every torsion point `P` has order
`m <= B`, so `m | M` and `M • P = 0`: the torsion set lies in `E[M] = {P | M • P = 0}`, finite of
cardinality at most `M^2` by H2; a subset of a finite set is finite and `ncard` is monotone.
`H1`, `H2` are stated over `K : Type` (universe 0), as the upstream guard requires monomorphic
hypotheses: the bridge shrinks a number field `K : Type u` to a universe-zero model (via a
`ℚ`-basis) and transports the curve and its points along the resulting ring isomorphism.
-/

/-- Merel's uniform bound, in the form of a bound on the additive order of torsion points. -/
def H1 : Prop :=
  ∀ d : ℕ, 0 < d → ∃ B : ℕ,
    ∀ (K : Type) [Field K] [CharZero K] (E : WeierstrassCurve K) [E.IsElliptic],
      Module.finrank ℚ K = d →
      ∀ P : E.toAffine.Point, IsOfFinAddOrder P → addOrderOf P ≤ B

/-- The kernel of multiplication by `N` on an elliptic curve over a characteristic-zero field has
at most `N^2` points. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (E : WeierstrassCurve K) [E.IsElliptic] (N : ℕ),
    0 < N →
      {P : E.toAffine.Point | N • P = 0}.Finite ∧
        {P : E.toAffine.Point | N • P = 0}.ncard ≤ N ^ 2

section PointTransport

variable {R S : Type*} [Field R] [Field S]

/-- An injective ring homomorphism induces an injective additive map on affine points. -/
lemma exists_pointMap_hom (W : WeierstrassCurve R) (f : R →+* S) (hf : Function.Injective f) :
    ∃ F : W.toAffine.Point → (W.map f).toAffine.Point,
      Function.Injective F ∧ F 0 = 0 ∧
        ∀ P Q : W.toAffine.Point, F (P + Q) = F P + F Q := by
  let F : W.toAffine.Point → (W.map f).toAffine.Point := fun P =>
    match P with
    | .zero => .zero
    | .some x y h => .some (f x) (f y)
        ((WeierstrassCurve.Affine.map_nonsingular (W := W) (f := f) hf x y).mpr h)
  have hF0 : F 0 = 0 := rfl
  have hinj : Function.Injective F := by
    rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩) h
    · rfl
    · simp [F] at h
    · simp [F] at h
    · simp only [F, WeierstrassCurve.Affine.Point.some.injEq] at h
      obtain ⟨hx, hy⟩ := h
      simp only [hf hx, hf hy]
  have hadd : ∀ P Q : W.toAffine.Point, F (P + Q) = F P + F Q := by
    intro P Q
    rcases P with _ | ⟨x₁, y₁, h₁⟩
    · rw [← WeierstrassCurve.Affine.Point.zero_def, zero_add, hF0, zero_add]
    rcases Q with _ | ⟨x₂, y₂, h₂⟩
    · rw [← WeierstrassCurve.Affine.Point.zero_def, add_zero, hF0, add_zero]
    by_cases hxy : x₁ = x₂ ∧ y₁ = WeierstrassCurve.Affine.negY W x₂ y₂
    · have hxy' : f x₁ = f x₂ ∧ f y₁ = WeierstrassCurve.Affine.negY (W.map f) (f x₂) (f y₂) :=
        ⟨congrArg f hxy.1,
          by rw [WeierstrassCurve.Affine.map_negY]; exact congrArg f hxy.2⟩
      rw [WeierstrassCurve.Affine.Point.add_of_Y_eq hxy.1 hxy.2, hF0]
      dsimp only [F]
      rw [WeierstrassCurve.Affine.Point.add_of_Y_eq hxy'.1 hxy'.2]
    · have hxy' : ¬ (f x₁ = f x₂ ∧
          f y₁ = WeierstrassCurve.Affine.negY (W.map f) (f x₂) (f y₂)) := by
        rintro ⟨h1, h2⟩
        apply hxy
        refine ⟨hf h1, ?_⟩
        rw [WeierstrassCurve.Affine.map_negY] at h2
        exact hf h2
      rw [WeierstrassCurve.Affine.Point.add_some hxy]
      dsimp only [F]
      rw [WeierstrassCurve.Affine.Point.add_some hxy']
      simp only [WeierstrassCurve.Affine.Point.some.injEq]
      constructor
      · rw [WeierstrassCurve.Affine.map_slope, WeierstrassCurve.Affine.map_addX]
      · rw [WeierstrassCurve.Affine.map_slope, WeierstrassCurve.Affine.map_addY]
  exact ⟨F, hinj, hF0, hadd⟩

end PointTransport

theorem main : H1 → H2 → type_of% @OMA.S_mo_434278.main := by
  intro h1 h2 d hd
  obtain ⟨B, hB⟩ := h1 d hd
  -- `M` is a common multiple of all orders up to `B`
  set M : ℕ := ∏ i ∈ Finset.Icc 1 B, i with hM
  have hMpos : 0 < M := by
    rw [hM]
    apply Finset.prod_pos
    intro i hi
    have := (Finset.mem_Icc.mp hi).1
    omega
  refine ⟨M ^ 2, ?_⟩
  intro K _instK _instNK E _instE hrank
  -- `K` has a `ℚ`-basis of size `d`, so it is small: pass to a universe-zero model
  let b : Module.Basis (Fin d) ℚ K := Module.finBasisOfFinrankEq ℚ K hrank
  haveI hsmall : Small.{0} K := Small.mk' b.equivFun.toEquiv
  let K' : Type := Shrink.{0} K
  let φ : K ≃+* K' := (Shrink.ringEquiv K).symm
  -- `CharZero` transfers along the ring isomorphism
  haveI hcz : CharZero K' := ⟨fun m n h => by
    have gm : (Shrink.ringEquiv K) (m : K') = (Shrink.ringEquiv K) (n : K') := congrArg _ h
    have h1 : (Shrink.ringEquiv K) (m : K') = (m : K) := map_natCast (Shrink.ringEquiv K) m
    have h2 : (Shrink.ringEquiv K) (n : K') = (n : K) := map_natCast (Shrink.ringEquiv K) n
    exact CharZero.cast_injective (R := K) (by rw [← h1, ← h2]; exact gm)⟩
  -- the `ℚ`-rank transfers
  have hrank' : Module.finrank ℚ K' = d := by
    have hl : K' ≃ₗ[ℚ] K :=
      { φ.symm.toEquiv with
        map_add' := fun a b => φ.symm.map_add a b
        map_smul' := fun q a => by
          show φ.symm (q • a) = q • φ.symm a
          rw [Rat.smul_def, Rat.smul_def, map_mul, map_ratCast] }
    rw [LinearEquiv.finrank_eq hl]
    exact hrank
  -- transport the curve and its points
  let E' : WeierstrassCurve K' := E.map (φ : K →+* K')
  haveI : E'.IsElliptic := inferInstance
  obtain ⟨F, hFinj, hF0, hFadd⟩ :=
    exists_pointMap_hom E (φ : K →+* K') φ.injective
  let Φ : E.toAffine.Point →+ E'.toAffine.Point :=
    { toFun := F, map_zero' := hF0, map_add' := hFadd }
  have hΦinj : Function.Injective Φ := hFinj
  -- torsion points keep their order
  have hord : ∀ P : E.toAffine.Point, IsOfFinAddOrder P → addOrderOf (Φ P) = addOrderOf P := by
    intro P hP
    apply Nat.dvd_antisymm
    · rw [addOrderOf_dvd_iff_nsmul_eq_zero, ← map_nsmul Φ, addOrderOf_nsmul_eq_zero, map_zero]
    · rw [addOrderOf_dvd_iff_nsmul_eq_zero]
      apply hΦinj
      rw [map_nsmul Φ, addOrderOf_nsmul_eq_zero, map_zero]
  -- the torsion set is contained in the kernel of `[M]`
  have hsub : {P : E.toAffine.Point | IsOfFinAddOrder P} ⊆ {P : E.toAffine.Point | M • P = 0} := by
    intro P hP
    have hΦP : IsOfFinAddOrder (Φ P) := by
      obtain ⟨n, hn, hx⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hP
      exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, hn, by rw [← map_nsmul Φ, hx, map_zero]⟩
    have hm1 : 0 < addOrderOf P := hP.addOrderOf_pos
    have hmB : addOrderOf P ≤ B := by
      rw [← hord P hP]
      exact hB K' E' hrank' (Φ P) hΦP
    have hmem : addOrderOf P ∈ Finset.Icc 1 B := Finset.mem_Icc.mpr ⟨by omega, hmB⟩
    have hdvd : addOrderOf P ∣ M := by
      rw [hM]
      exact Finset.dvd_prod_of_mem (fun i : ℕ => i) hmem
    obtain ⟨c, hc⟩ := hdvd
    show M • P = 0
    rw [hc, mul_nsmul]
    simp
  -- the torsion set injects into the finite kernel of `[M]` on `E'`
  obtain ⟨hfin', hcard'⟩ := h2 K' E' M hMpos
  have hsub' : Φ '' {P : E.toAffine.Point | IsOfFinAddOrder P} ⊆
      {P : E'.toAffine.Point | M • P = 0} := by
    rintro Q ⟨P, hP, rfl⟩
    have h0 : M • P = 0 := hsub hP
    show M • Φ P = 0
    rw [← map_nsmul Φ, h0, map_zero]
  have himgfin : (Φ '' {P : E.toAffine.Point | IsOfFinAddOrder P}).Finite :=
    hfin'.subset hsub'
  have htorsfin : {P : E.toAffine.Point | IsOfFinAddOrder P}.Finite :=
    Set.Finite.of_finite_image himgfin hΦinj.injOn
  have hcard : {P : E.toAffine.Point | IsOfFinAddOrder P}.ncard ≤ M ^ 2 := by
    have h1 : (Φ '' {P : E.toAffine.Point | IsOfFinAddOrder P}).ncard =
        {P : E.toAffine.Point | IsOfFinAddOrder P}.ncard :=
      Set.ncard_image_of_injective _ hΦinj
    rw [← h1]
    exact le_trans (Set.ncard_le_ncard hsub' hfin') hcard'
  show {P : E.toAffine.Point | IsOfFinAddOrder P}.Finite ∧
      {P : E.toAffine.Point | IsOfFinAddOrder P}.ncard ≤ M ^ 2
  exact ⟨htorsfin, hcard⟩

end OMA.R_mo_434278_R1
