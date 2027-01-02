-- corrects: mo-360355-c2
import Mathlib

/-!
Critical points of polarized endomorphisms of algebraic varieties
https://mathoverflow.net/questions/360355

The original question asks, for a holomorphic endomorphism `f : ℂℙⁿ → ℂℙⁿ` of degree `d ≥ 2` and an
irreducible algebraic subset `X ⊆ ℂℙⁿ` with `f(X) = X` and restriction `g = f|_X : X → X`:
1. Whether the least algebraic subset `V ⊆ X` such that `g : X \ g⁻¹(V) → X \ V` is a covering map
   must always have codimension one in `X`;
2. Whether there exist such `X` and an algebraic set `V ⊆ X` of codimension at least two in `X`
   such that `g : X \ g⁻¹(V) → X \ V` is a covering map;
3. Whether there exists such `X` for which `g : X → X` is everywhere a local biholomorphism.
In the post-edit addendum on MathOverflow, after a comment noted invariant smooth elliptic curves
in `ℂℙ²`, the question asks for higher-dimensional examples, in particular algebraic sets of
dimension `2` (smooth or singular) in `ℂℙⁿ` with `n ≥ 3`.

How this edition fixes `mo-360355-c2` and `mo-360355`:
- `mo-360355-c2` only formalized the background Jacobian statement for the ambient space `X = ℂℙⁿ`
  and did not treat restrictions to proper invariant subvarieties.
- `mo-360355` omitted any positive-dimension requirement on `X` (allowing a 0-dimensional fixed
  point) and formalized only the pre-edit version of Question 1.
- Here we formalize the full answer to all three questions in the post-edit generality (`n ≥ 3`
  and algebraic dimension at least `2`):
  1. Positive answer to Question 3: there exist `n ≥ 3`, `d ≥ 2`, a holomorphic endomorphism
     `f : ℂℙⁿ → ℂℙⁿ` of degree `d`, and a proper irreducible algebraic subset `X ⊂ ℂℙⁿ` of Krull
     dimension at least `2` that is an embedded 2-dimensional complex submanifold with `f(X) = X`,
     such that `g = f|_X` is everywhere a local biholomorphism and a covering map, with least
     covering deletion set `∅`.
  2. Positive answer to Question 2 and non-degenerate refutation of Question 1: there exist
     `n ≥ 3`, `d ≥ 2`, a holomorphic endomorphism `f : ℂℙⁿ → ℂℙⁿ` of degree `d`, a proper
     irreducible algebraic subset `X ⊂ ℂℙⁿ` of Krull dimension at least `2` with `f(X) = X`, and
     a nonempty projective algebraic subset `V ⊆ X` of Krull dimension `0` that is the least
     covering deletion set for `g = f|_X`, so `V` has codimension at least `2` in `X`
     (`algebraicDimension V + 2 ≤ algebraicDimension X`) and in particular does not have
     codimension `1` (`algebraicDimension V + 1 ≠ algebraicDimension X`).
-/

namespace OMA.S_mo_360355_c3

open Set

abbrev Coordinates (n : ℕ) := Fin (n + 1) → ℂ

abbrev ProjectiveSpace (n : ℕ) := Projectivization ℂ (Coordinates n)

/-- The complex topology on `ℂℙⁿ` induced from `ℂⁿ⁺¹ \ {0}`. -/
noncomputable instance (n : ℕ) : TopologicalSpace (ProjectiveSpace n) :=
  TopologicalSpace.coinduced
    (Projectivization.mk' ℂ : {v : Coordinates n // v ≠ 0} → ProjectiveSpace n)
    inferInstance

abbrev CoordinatePolynomial (n : ℕ) := MvPolynomial (Fin (n + 1)) ℂ

/-- A subset of `ℂℙⁿ` is projective algebraic if it is the common zero locus of a family of
homogeneous polynomials. -/
def IsProjectiveAlgebraic {n : ℕ} (X : Set (ProjectiveSpace n)) : Prop :=
  ∃ S : Set (CoordinatePolynomial n),
    (∀ p ∈ S, ∃ k : ℕ, p.IsHomogeneous k) ∧
    ∀ (v : Coordinates n) (hv : v ≠ 0),
      Projectivization.mk ℂ v hv ∈ X ↔ ∀ p ∈ S, MvPolynomial.eval v p = 0

/-- An irreducible projective algebraic set is nonempty and cannot be covered by two projective
algebraic sets without being contained in one of them. -/
def IsIrreducibleAlgebraic {n : ℕ} (X : Set (ProjectiveSpace n)) : Prop :=
  IsProjectiveAlgebraic X ∧ X.Nonempty ∧
    ∀ A B : Set (ProjectiveSpace n),
      IsProjectiveAlgebraic A → IsProjectiveAlgebraic B →
      X ⊆ A ∪ B → X ⊆ A ∨ X ⊆ B

/-- The algebraic (Krull) dimension of `X ⊆ ℂℙⁿ`, measured by chains of irreducible algebraic
subsets of `X`. The empty set has dimension `⊥`. -/
noncomputable def algebraicDimension {n : ℕ} (X : Set (ProjectiveSpace n)) : WithBot ℕ∞ :=
  Order.krullDim {Y : Set (ProjectiveSpace n) // Y ⊆ X ∧ IsIrreducibleAlgebraic Y}

/-- A holomorphic endomorphism `f : ℂℙⁿ → ℂℙⁿ` of degree `d`, given by `n + 1` homogeneous
polynomials of degree `d` with no common zero in `ℂⁿ⁺¹ \ {0}`. -/
def IsEndomorphismOfDegree {n : ℕ} (f : ProjectiveSpace n → ProjectiveSpace n) (d : ℕ) : Prop :=
  ∃ F : Fin (n + 1) → CoordinatePolynomial n,
    (∀ i, (F i).IsHomogeneous d) ∧
    ∀ (v : Coordinates n) (hv : v ≠ 0),
      ∃ hw : (fun i => MvPolynomial.eval v (F i)) ≠ 0,
        f (Projectivization.mk ℂ v hv) =
          Projectivization.mk ℂ (fun i => MvPolynomial.eval v (F i)) hw

/-- The family of projective algebraic subsets `V ⊆ X` such that
`g : X \ g⁻¹(V) → X \ V` is a topological covering map. -/
def CoveringDeletions {n : ℕ} {X : Set (ProjectiveSpace n)} (g : X → X) :
    Set (Set (ProjectiveSpace n)) :=
  {V | V ⊆ X ∧ IsProjectiveAlgebraic V ∧
    IsCoveringMap ((Subtype.val ⁻¹' V)ᶜ.restrictPreimage g)}

/-- The `i`-th standard affine chart `ℂⁿ → ℂℙⁿ`, placing `1` in coordinate `i`. -/
noncomputable def affineEmbed {n : ℕ} (i : Fin (n + 1)) (z : Fin n → ℂ) : ProjectiveSpace n :=
  Projectivization.mk ℂ (Fin.insertNth i 1 z) (fun h => by
    have h0 := congrFun h i
    simp at h0)

/-- A local holomorphic `k`-dimensional submanifold chart of `X ⊆ ℂℙⁿ` centered at `p ∈ X`. -/
structure SubmanifoldChart {n : ℕ} (X : Set (ProjectiveSpace n)) (k : ℕ) (p : X) where
  idx : Fin (n + 1)
  domain : Set (Fin k → ℂ)
  isOpen_domain : IsOpen domain
  zero_mem : (0 : Fin k → ℂ) ∈ domain
  φ : (Fin k → ℂ) → (Fin n → ℂ)
  differentiableOn : DifferentiableOn ℂ φ domain
  immersion : ∀ z ∈ domain, Function.Injective (fderiv ℂ φ z)
  mapsTo : ∀ z ∈ domain, affineEmbed idx (φ z) ∈ X
  map_zero : affineEmbed idx (φ 0) = p.1
  target : Set X
  isOpen_target : IsOpen target
  toHomeomorph : domain ≃ₜ target
  toHomeomorph_apply : ∀ z : domain, (toHomeomorph z : X).1 = affineEmbed idx (φ z.1)

/-- `g : X → X` is a local biholomorphism on the `k`-dimensional embedded complex submanifold
`X ⊆ ℂℙⁿ`: near every point `p ∈ X`, `g` is given in holomorphic submanifold charts by a
holomorphic map with a holomorphic two-sided inverse. -/
def IsLocalBiholomorphism {n : ℕ} (X : Set (ProjectiveSpace n)) (k : ℕ) (g : X → X) : Prop :=
  ∀ p : X,
    ∃ (c₁ : SubmanifoldChart X k p) (c₂ : SubmanifoldChart X k (g p))
      (U V : Set (Fin k → ℂ)) (h hInv : (Fin k → ℂ) → (Fin k → ℂ))
      (hU_sub : U ⊆ c₁.domain),
      IsOpen U ∧ (0 : Fin k → ℂ) ∈ U ∧
      IsOpen V ∧ (0 : Fin k → ℂ) ∈ V ∧ V ⊆ c₂.domain ∧
      DifferentiableOn ℂ h U ∧ DifferentiableOn ℂ hInv V ∧
      Set.MapsTo h U V ∧ Set.MapsTo hInv V U ∧
      Set.LeftInvOn hInv h U ∧ Set.RightInvOn hInv h V ∧
      ∀ z (hz : z ∈ U),
        (g ⟨affineEmbed c₁.idx (c₁.φ z), c₁.mapsTo z (hU_sub hz)⟩).1 =
          affineEmbed c₂.idx (c₂.φ (h z))

theorem main :
    (∃ (n d : ℕ), 3 ≤ n ∧ 2 ≤ d ∧
      ∃ (f : ProjectiveSpace n → ProjectiveSpace n),
        IsEndomorphismOfDegree f d ∧
        ∃ (X : Set (ProjectiveSpace n)),
          IsIrreducibleAlgebraic X ∧
          X ≠ Set.univ ∧
          (2 : WithBot ℕ∞) ≤ algebraicDimension X ∧
          ∃ (hinv : f '' X = X),
            let g : X → X := fun x => ⟨f x, by simpa only [hinv] using mem_image_of_mem f x.property⟩
            IsLocalBiholomorphism X 2 g ∧
            IsCoveringMap g ∧
            IsLeast (CoveringDeletions g) ∅) ∧
    (∃ (n d : ℕ), 3 ≤ n ∧ 2 ≤ d ∧
      ∃ (f : ProjectiveSpace n → ProjectiveSpace n),
        IsEndomorphismOfDegree f d ∧
        ∃ (X : Set (ProjectiveSpace n)),
          IsIrreducibleAlgebraic X ∧
          X ≠ Set.univ ∧
          (2 : WithBot ℕ∞) ≤ algebraicDimension X ∧
          ∃ (hinv : f '' X = X),
            let g : X → X := fun x => ⟨f x, by simpa only [hinv] using mem_image_of_mem f x.property⟩
            ∃ (V : Set (ProjectiveSpace n)),
              V.Nonempty ∧
              algebraicDimension V = 0 ∧
              IsLeast (CoveringDeletions g) V ∧
              algebraicDimension V + 2 ≤ algebraicDimension X ∧
              algebraicDimension V + 1 ≠ algebraicDimension X) := by
  sorry

end OMA.S_mo_360355_c3
