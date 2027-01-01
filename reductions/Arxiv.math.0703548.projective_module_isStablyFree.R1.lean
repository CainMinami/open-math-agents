import FormalConjectures.Arxiv.«math.0703548».FarrellJonesConsequences
import Mathlib

/-!
# Finite subgroup support for stable freeness over integral group rings

Source: https://arxiv.org/abs/math/0703548, Theorem 0.2(ii) under its assembly
hypothesis. Here the open part is a rectangular matrix factorization.
Row vectors keep the left module convention over a noncommutative ring.
-/

namespace OMA.R_Arxiv_math_0703548_projective_module_isStablyFree_R1

open Matrix

universe u v

/-- Finitely many relators suffice to lift a matrix idempotent through
every intermediate quotient retaining those relators. -/
def H1 : Prop := ∀ (α : Type) [Finite α] (N : Subgroup (FreeGroup α)) [N.Normal]
    (n : ℕ) (P : Matrix (Fin n) (Fin n) (MonoidAlgebra ℤ (FreeGroup α ⧸ N))),
    P * P = P → ∃ T : Set (FreeGroup α), T.Finite ∧ T ⊆ N ∧
    ∀ (K : Subgroup (FreeGroup α)) [K.Normal], T ⊆ K → K ≤ N →
      ∃ (f : (FreeGroup α ⧸ K) →* (FreeGroup α ⧸ N))
        (Q : Matrix (Fin n) (Fin n) (MonoidAlgebra ℤ (FreeGroup α ⧸ K))),
        Q * Q = Q ∧ Q.map (MonoidAlgebra.mapDomainRingHom ℤ f) = P

/-- Open matrix problem. Use only finitely many generators and relators,
closing the relations under normality and taking roots. -/
def H2 : Prop := ∀ (α : Type) [Finite α] (T : Set (FreeGroup α)), T.Finite →
    ∀ (K : Subgroup (FreeGroup α)) [K.Normal], T ⊆ K →
      (∀ x : FreeGroup α, ∀ m : ℕ, 0 < m → x ^ m ∈ K → x ∈ K) →
      (∀ H : Subgroup (FreeGroup α), H.Normal → T ⊆ H →
        (∀ x : FreeGroup α, ∀ m : ℕ, 0 < m → x ^ m ∈ H → x ∈ H) → K ≤ H) →
      ∀ (n : ℕ) (P : Matrix (Fin n) (Fin n) (MonoidAlgebra ℤ (FreeGroup α ⧸ K))),
        P * P = P →
        ∃ (k l : ℕ) (A : Matrix (Fin n ⊕ Fin k) (Fin l) (MonoidAlgebra ℤ (FreeGroup α ⧸ K)))
          (B : Matrix (Fin l) (Fin n ⊕ Fin k) (MonoidAlgebra ℤ (FreeGroup α ⧸ K))),
          A * B = Matrix.fromBlocks P 0 0 1 ∧ B * A = 1

lemma finite_support : ∀ (G : Type u) [Group G] (n : ℕ)
    (P : Matrix (Fin n) (Fin n) (MonoidAlgebra ℤ G)), P * P = P →
    ∃ S : Subgroup G, S.FG ∧ ∃ Q : Matrix (Fin n) (Fin n) (MonoidAlgebra ℤ S),
      Q * Q = Q ∧ Q.map (MonoidAlgebra.mapDomainRingHom ℤ S.subtype) = P := by
  classical
  intro G _ n P hp
  let T := ⋃ i, ⋃ j, ((P i j).coeff.support : Set G)
  have ht : T.Finite := Set.finite_iUnion fun i =>
    Set.finite_iUnion fun j => (P i j).coeff.support.finite_toSet
  let S := Subgroup.closure T
  let f := MonoidAlgebra.mapDomainRingHom ℤ S.subtype
  have hf : Function.Injective f :=
    MonoidAlgebra.mapDomain_injective S.subtype_injective
  let Q := P.map (MonoidAlgebra.comapDomain S.subtype S.subtype_injective)
  have he : Q.map f = P := by
    ext i j : 1
    refine MonoidAlgebra.mapDomain_comapDomain (f := S.subtype) (x := P i j) ?_ S.subtype_injective
    intro g hg
    have hmem : g ∈ T := Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j, hg⟩⟩
    exact ⟨⟨g, Subgroup.subset_closure hmem⟩, rfl⟩
  refine ⟨S, (Subgroup.fg_iff S).mpr ⟨T, rfl, ht⟩, Q, ?_, he⟩
  apply Matrix.map_injective hf
  change (Q * Q).map f = Q.map f
  rw [Matrix.map_mul, he, hp]


theorem H1_holds : H1 := by
  classical
  intro α _ N _ n P hp
  let π := QuotientGroup.mk' N
  let s := Function.surjInv (QuotientGroup.mk'_surjective N)
  have hs (y) : π (s y) = y := Function.rightInverse_surjInv (QuotientGroup.mk'_surjective N) y
  let p := MonoidAlgebra.mapDomainRingHom ℤ π
  let L := P.map (MonoidAlgebra.mapDomain s)
  have hl : L.map p = P := by
    ext i j : 1
    apply MonoidAlgebra.coeff_injective
    change Finsupp.mapDomain π (Finsupp.mapDomain s (P i j).coeff) = _
    rw [← Finsupp.mapDomain_comp, show ⇑π ∘ s = id from funext hs, Finsupp.mapDomain_id]
  let D := L * L - L
  have hd : D.map p = 0 := by
    unfold D
    rw [Matrix.map_sub _ (map_sub p), Matrix.map_mul, hl, hp, sub_self]
  let X := ⋃ i, ⋃ j, ((D i j).coeff.support : Set (FreeGroup α))
  have hx : X.Finite := Set.finite_iUnion fun i =>
    Set.finite_iUnion fun j => (D i j).coeff.support.finite_toSet
  let T := (fun x => x / s (π x)) '' X
  have hn : T ⊆ N := by
    rintro _ ⟨x, _, rfl⟩
    exact QuotientGroup.eq_iff_div_mem.mp (hs (π x)).symm
  refine ⟨T, hx.image _, hn, ?_⟩
  intro K _ htk hkn
  let ρ := QuotientGroup.mk' K
  let r := MonoidAlgebra.mapDomainRingHom ℤ ρ
  let f := QuotientGroup.map K N (MonoidHom.id _) hkn
  have hr : D.map r = 0 := by
    ext i j : 1
    have hzero : Finsupp.mapDomain π (D i j).coeff = 0 :=
      congrArg MonoidAlgebra.coeff (congrFun (congrFun hd i) j)
    apply MonoidAlgebra.coeff_injective
    change Finsupp.mapDomain ρ (D i j).coeff = 0
    have hc : ∀ x ∈ (D i j).coeff.support, ρ x = (⇑ρ ∘ s) (π x) := by
      intro x hx'
      have hmem : x ∈ X := Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j, hx'⟩⟩
      exact QuotientGroup.eq_iff_div_mem.mpr (htk ⟨x, hmem, rfl⟩)
    rw [Finsupp.mapDomain_congr (g := (⇑ρ ∘ s) ∘ ⇑π) hc,
      Finsupp.mapDomain_comp, hzero, Finsupp.mapDomain_zero]
  refine ⟨f, L.map r, ?_, ?_⟩
  · unfold D at hr
    rw [Matrix.map_sub _ (map_sub r), Matrix.map_mul, sub_eq_zero] at hr
    exact hr
  · have hcomp : MonoidAlgebra.mapDomainRingHom ℤ f ∘ r = ⇑p := by
      change ⇑((MonoidAlgebra.mapDomainRingHom ℤ f).comp r) = ⇑p
      unfold r
      rw [← MonoidAlgebra.mapDomainRingHom_comp]
      have h : f.comp ρ = π := by
        apply MonoidHom.ext
        intro x
        exact QuotientGroup.map_mk' K N (MonoidHom.id _) hkn x
      rw [h]
    rw [Matrix.map_map, hcomp, hl]

lemma lift_factorization (h1 : H1) (h2 : H2) (G : Type u) [Group G]
    (ht : ∀ g : G, IsOfFinOrder g → g = 1) (n : ℕ)
    (P : Matrix (Fin n) (Fin n) (MonoidAlgebra ℤ G)) (hp : P * P = P) :
    ∃ (k l : ℕ) (A : Matrix (Fin n ⊕ Fin k) (Fin l) (MonoidAlgebra ℤ G))
      (B : Matrix (Fin l) (Fin n ⊕ Fin k) (MonoidAlgebra ℤ G)),
      A * B = Matrix.fromBlocks P 0 0 1 ∧ B * A = 1 := by
  obtain ⟨S, hS, Q, hQ, he⟩ := finite_support G n P hp
  obtain ⟨α, hα, φ, hφ⟩ := Group.fg_iff_exists_freeGroup_hom_surjective_finite.mp
    ((Group.fg_iff_subgroup_fg S).mpr hS)
  let N := φ.ker
  let e := MonoidAlgebra.mapDomainRingEquiv ℤ
    (QuotientGroup.quotientKerEquivOfSurjective φ hφ)
  let W := e.symm.mapMatrix Q
  have hw : W * W = W := by unfold W; rw [← map_mul, hQ]
  obtain ⟨T, hT, htn, descend⟩ := h1 α N n W hw
  let C : Set (Subgroup (FreeGroup α)) := {H | H.Normal ∧ T ⊆ H ∧
    ∀ x : FreeGroup α, ∀ m : ℕ, 0 < m → x ^ m ∈ H → x ∈ H}
  have hn : N ∈ C := by
    refine ⟨inferInstance, htn, ?_⟩
    intro x m hm hx
    apply MonoidHom.mem_ker.mpr
    apply S.subtype_injective
    rw [map_one]
    apply ht
    apply isOfFinOrder_iff_pow_eq_one.mpr
    refine ⟨m, hm, ?_⟩
    rw [← map_pow, ← map_pow, MonoidHom.mem_ker.mp hx, map_one]
  let K := sInf C
  have hnorm : K.Normal := by
    constructor
    intro x hx g
    exact Subgroup.mem_sInf.mpr fun H hH =>
      hH.1.conj_mem x (Subgroup.mem_sInf.mp hx H hH) g
  have htk : T ⊆ K := fun x hx =>
    Subgroup.mem_sInf.mpr fun H hH => hH.2.1 hx
  have root (x : FreeGroup α) (m : ℕ) (hm : 0 < m) (hx : x ^ m ∈ K) : x ∈ K :=
    Subgroup.mem_sInf.mpr fun H hH => hH.2.2 x m hm (Subgroup.mem_sInf.mp hx H hH)
  obtain ⟨f, U, hU, hu⟩ := descend K htk (sInf_le hn)
  obtain ⟨k, l, A, B, hab, hba⟩ := h2 α T hT K htk root
    (fun H hH hTH hr => sInf_le (show H ∈ C from ⟨hH, hTH, hr⟩)) n U hU
  let j := MonoidAlgebra.mapDomainRingHom ℤ S.subtype
  let r := j.comp (e.toRingHom.comp (MonoidAlgebra.mapDomainRingHom ℤ f))
  have hur : U.map r = P := by
    have hwe : W.map e = Q := by
      ext i t : 1
      exact e.apply_symm_apply (Q i t)
    change U.map (⇑j ∘ ⇑e ∘ ⇑(MonoidAlgebra.mapDomainRingHom ℤ f)) = P
    rw [← Matrix.map_map, ← Matrix.map_map, hu, hwe, he]
  refine ⟨k, l, A.map r, B.map r, ?_, ?_⟩
  · rw [← Matrix.map_mul, hab, Matrix.fromBlocks_map, hur,
      Matrix.map_one _ (map_zero r) (map_one r)]
    simp
  · rw [← Matrix.map_mul, hba, Matrix.map_one _ (map_zero r) (map_one r)]

/-- A split surjection determines an idempotent. Factoring its stabilization
constructs an actual linear equivalence after adding a finite free summand. -/
lemma stable_of_factorization {R : Type u} [Ring R] {M : Type v} [AddCommGroup M] [Module R M]
    {n k l : ℕ} (p : (Fin n → R) →ₗ[R] M) (s : M →ₗ[R] (Fin n → R))
    (hs : p.comp s = LinearMap.id)
    (P : Matrix (Fin n) (Fin n) R) (hP : P.toLinearMapRight' = s.comp p)
    (A : Matrix (Fin n ⊕ Fin k) (Fin l) R) (B : Matrix (Fin l) (Fin n ⊕ Fin k) R)
    (hab : A * B = Matrix.fromBlocks P 0 0 1) (hba : B * A = 1) :
    Module.IsStablyFree R M := by
  have hps (m : M) : p (s m) = m := LinearMap.congr_fun hs m
  have hsp (x : Fin n → R) : x ᵥ* P = s (p x) := LinearMap.congr_fun hP x
  let e := LinearEquiv.sumArrowLequivProdArrow (Fin n) (Fin k) R R
  let i := e.symm.toLinearMap.comp (s.prodMap (LinearMap.id (R := R) (M := Fin k → R)))
  let j := (p.prodMap (LinearMap.id (R := R) (M := Fin k → R))).comp e.toLinearMap
  have hji (x : M × (Fin k → R)) : j (i x) = x := by
    change (p (s x.1), x.2) = x
    rw [hps]
  have hij (x : (Fin n ⊕ Fin k) → R) : i (j x) = x ᵥ* (A * B) := by
    rw [hab, Matrix.vecMul_fromBlocks, Matrix.vecMul_zero, Matrix.vecMul_zero,
      Matrix.vecMul_one, add_zero, zero_add, hsp]
    rfl
  let f := A.vecMulLinear.comp i
  let g := j.comp B.vecMulLinear
  have hfg : f.comp g = LinearMap.id := by
    apply LinearMap.ext
    intro x
    change i (j (x ᵥ* B)) ᵥ* A = x
    rw [hij, ← Matrix.vecMul_vecMul, Matrix.vecMul_vecMul x B A, hba, Matrix.vecMul_one,
      Matrix.vecMul_vecMul, hba, Matrix.vecMul_one]
  have hgf : g.comp f = LinearMap.id := by
    apply LinearMap.ext
    intro x
    change j (i x ᵥ* A ᵥ* B) = x
    rw [Matrix.vecMul_vecMul, ← hij, hji, hji]
  let equiv : (M × (Fin k → R)) ≃ₗ[R] (Fin l → R) := LinearEquiv.ofLinearMap f g hfg hgf
  have : Module.Free R (M × (Fin k → R)) := Module.Free.of_equiv equiv.symm
  exact Module.IsStablyFree.of_free_prod R M (Fin k → R)

theorem main : H1 → H2 → type_of% @Arxiv.«math.0703548».projective_module_isStablyFree := by
  intro h1 h2 G _ ht M _ _ _ _
  obtain ⟨n, p, hp⟩ := Module.Finite.exists_fin' (MonoidAlgebra ℤ G) M
  obtain ⟨s, hs⟩ := p.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hp)
  let P := Matrix.toLinearMapRight'.symm (s.comp p)
  have hP : P.toLinearMapRight' = s.comp p := LinearEquiv.apply_symm_apply _ _
  have hsq : P * P = P := by
    apply Matrix.toLinearMapRight'.injective
    rw [Matrix.toLinearMapRight'_mul, hP]
    apply LinearMap.ext
    intro x
    change s (p (s (p x))) = s (p x)
    exact congrArg s (LinearMap.congr_fun hs (p x))
  obtain ⟨k, l, A, B, hab, hba⟩ := lift_factorization h1 h2 G ht n P hsq
  exact stable_of_factorization p s hs P hP A B hab hba

end OMA.R_Arxiv_math_0703548_projective_module_isStablyFree_R1
