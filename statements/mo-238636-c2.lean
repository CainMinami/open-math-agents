-- corrects: mo-238636
import Mathlib

/-!
Isomorphisms between extension group and 𝔲-cohomology, https://mathoverflow.net/questions/238636
Credit: @pankajarm
This is a partial answer, in cohomological degree n = 1 (the earlier edition treated only n = 0). Let 𝔭 = 𝔩 ⊕ 𝔲 be a
subalgebra of 𝔤 with 𝔲 an ideal of 𝔭, F a 𝔭-module killed by 𝔲 (for instance L(𝔩, μ)), and M_𝔭(F) = U(𝔤) ⊗_{U(𝔭)} F the
parabolic Verma module. For every extension 0 → N → E → M_𝔭(F) → 0 of 𝔤-modules with E semisimple over 𝔩 (automatic in
the parabolic category 𝒪^𝔭) there is a unique 𝔩-map Θ : F → H¹(𝔲, N) given by v ↦ [y ↦ y · s(v)] for every 𝔩-section s
of E over F, and the extension splits if and only if Θ = 0. So an extension is
non-split exactly when its class in Hom_𝔩(F, H¹(𝔲, N)) is non-zero (injectivity at 0 of the comparison map).
Neither finite dimension nor semisimplicity of 𝔤, nor a regular block, is used. Surjectivity in degree 1, additivity for
the Baer sum and the degrees n ≥ 2 are not covered. For all n and regular blocks the isomorphism is quoted in the answer
by CatO Minor from Boe and Hunziker's paper on BGG resolutions.
-/

namespace OMA.S_mo_238636_c2

open scoped TensorProduct

section Cohomology

variable {K P : Type} [Field K] [LieRing P] [LieAlgebra K P] (u : LieIdeal K P)
  (N : Type) [AddCommGroup N] [Module K N] [LieRingModule P N] [LieModule K P N]

/-- 1-cocycles `c : 𝔲 → N`, `c [x, y] = x · c y - y · c x`, with the natural action of `𝔭`. -/
def Z1 : LieSubmodule K P (u →ₗ[K] N) where
  carrier := {c | ∀ x y : u, c ⁅x, y⁆ = ⁅(x : P), c y⁆ - ⁅(y : P), c x⁆}
  zero_mem' := by intro x y; simp
  add_mem' := by
    intro a b ha hb x y
    simp only [LinearMap.add_apply, ha x y, hb x y, lie_add]; abel
  smul_mem' := by
    intro t a ha x y
    simp only [LinearMap.smul_apply, ha x y, lie_smul, smul_sub]
  lie_mem := by
    intro p c hc x y
    have h1 : ⁅p, ⁅x, y⁆⁆ = ⁅⁅p, x⁆, y⁆ + ⁅x, ⁅p, y⁆⁆ := by
      apply Subtype.ext; simp
    simp only [LieHom.lie_apply, h1, map_add, hc x y, hc ⁅p, x⁆ y, hc x ⁅p, y⁆, lie_sub,
      LieSubmodule.coe_bracket, lie_lie]
    abel

/-- The coboundary `n ↦ (y ↦ y · n)`. -/
def d0 : N →ₗ⁅K, P⁆ (u →ₗ[K] N) where
  toFun n :=
    { toFun := fun y => ⁅(y : P), n⁆
      map_add' := by intro a b; simp
      map_smul' := by intro a b; simp }
  map_add' := by intro a b; ext y; simp
  map_smul' := by intro a b; ext y; simp
  map_lie' := by intro p n; ext y; simp [LieHom.lie_apply]

/-- 1-coboundaries inside the 1-cocycles. -/
def B1 : LieSubmodule K P (Z1 u N) := (d0 u N).range.comap (Z1 u N).incl

/-- `H¹(𝔲, N)`, a module over `𝔭` and hence over the Levi factor. -/
abbrev H1 : Type := Z1 u N ⧸ B1 u N

end Cohomology

section Verma

variable {K G : Type} [Field K] [LieRing G] [LieAlgebra K G] (p : LieSubalgebra K G)
  (F : Type) [AddCommGroup F] [Module K F] [LieRingModule p F] [LieModule K p F]

/-- The relations `x ⊗ v = 1 ⊗ x · v` for `x ∈ 𝔭`. -/
def relations : Submodule (UniversalEnvelopingAlgebra K G) (UniversalEnvelopingAlgebra K G ⊗[K] F) :=
  Submodule.span _ (Set.range fun xv : p × F =>
    UniversalEnvelopingAlgebra.ι K (xv.1 : G) ⊗ₜ[K] xv.2 - 1 ⊗ₜ[K] ⁅xv.1, xv.2⁆)

/-- The parabolic Verma module `U(𝔤) ⊗_{U(𝔭)} F`. -/
abbrev Verma : Type := (UniversalEnvelopingAlgebra K G ⊗[K] F) ⧸ relations p F

local instance (A : Type) [Ring A] : LieRing A := LieRing.ofAssociativeRing

/-- `𝔤` acts through `U(𝔤)`. -/
instance : LieRingModule G (Verma p F) where
  bracket x m := UniversalEnvelopingAlgebra.ι K x • m
  add_lie x y m := by change _ • m = _ • m + _ • m; rw [map_add, add_smul]
  lie_add x m n := smul_add _ _ _
  leibniz_lie x y m := by
    change _ • _ • m = _ • m + _ • _ • m
    rw [LieHom.map_lie, LieRing.of_associative_ring_bracket, sub_smul, mul_smul, mul_smul]; abel

instance : LieModule K G (Verma p F) where
  smul_lie t x m := by change _ • m = t • _ • m; rw [map_smul, smul_assoc]
  lie_smul t x m := by change _ • t • m = t • _ • m; rw [smul_comm]

/-- The inclusion `v ↦ 1 ⊗ v` of `F` in `M_𝔭(F)`. -/
def gen (v : F) : Verma p F := Submodule.Quotient.mk (1 ⊗ₜ[K] v)

end Verma

theorem main :
    ∀ {K G : Type} [Field K] [LieRing G] [LieAlgebra K G] (p : LieSubalgebra K G)
      (l : LieSubalgebra K p) (u : LieIdeal K p), IsCompl l.toSubmodule u.toSubmodule →
    ∀ (F : Type) [AddCommGroup F] [Module K F] [LieRingModule p F] [LieModule K p F],
      (∀ y ∈ u, ∀ v : F, ⁅y, v⁆ = 0) →
    ∀ (N E : Type) [AddCommGroup N] [Module K N] [LieRingModule G N] [LieModule K G N]
      [AddCommGroup E] [Module K E] [LieRingModule G E] [LieModule K G E]
      (i : N →ₗ⁅K, G⁆ E) (π : E →ₗ⁅K, G⁆ Verma p F),
      Function.Injective i → Function.Surjective π → Function.Exact i π →
      ComplementedLattice (LieSubmodule K l E) →
      (∃ s : F →ₗ⁅K, l⁆ E, ∀ v, π (s v) = gen p F v) ∧
      ∃! Θ : F →ₗ⁅K, l⁆ H1 u N,
        (∀ s : F →ₗ⁅K, l⁆ E, (∀ v, π (s v) = gen p F v) → ∀ v, ∃ c : Z1 u N,
          (∀ y : u, i ((c : u →ₗ[K] N) y) = ⁅((y : p) : G), s v⁆) ∧
            Θ v = LieSubmodule.Quotient.mk c) ∧
        ((∃ r : Verma p F →ₗ⁅K, G⁆ E, ∀ m, π (r m) = m) ↔ Θ = 0) := by sorry

end OMA.S_mo_238636_c2
