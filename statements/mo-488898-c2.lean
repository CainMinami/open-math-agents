-- corrects: mo-488898
import Mathlib

/-!
# Recovering line bundles from a classical generator of D^b(X)

Source: https://mathoverflow.net/questions/488898
Credit: @yhay81 (corrected edition of mo-488898)

The parent formalization `mo-488898` hardcoded `m = 4` (`Fin 4`, corresponding to four line
bundles `𝒪_X(i)` for `i = 0, 1, 2, 3`), whereas the Euler-characteristic divisibility
obstruction for recovering a line bundle `L i` from a direct-sum classical generator `⨁ L`
without passing to direct summands holds for every `m ≥ 2` (and fails at `m = 1`, where
`L 0 ≅ ⨁ L`).

This statement states that for any pretriangulated category `C` with finite biproducts, any
field `K`, any bounded cohomological `FibreData` on `C`, and any `m : ℕ`:
1. If `2 ≤ m` and `L : Fin m → C` has fibre cohomology of dimension `1` in degree `0` for each
   `L i` and dimension `m` in degree `0` for `⨁ L`, then no `L i` lies in `FromCones (⨁ L)`
   (the closure of `⨁ L` under isomorphisms, shifts, and distinguished triangles), although
   every `L i` is a direct summand of `⨁ L`.
2. Sharpness at `m = 1`: for any `L : Fin 1 → C`, `L 0` lies in `FromCones (⨁ L)`.

Not covered: explicit construction of `D^b(X)` or the generic-fibre functor for a specific
smooth projective variety `X`.
-/

namespace OMA.S_mo_488898_c2
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe u v w

/-- Finite constructions from a generator `F` without passage to direct summands. -/
inductive FromCones {C : Type u} [Category.{v} C] [HasShift C ℤ]
    [HasZeroObject C] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive]
    [Pretriangulated C] (F : C) : C → Prop
  | generator : FromCones F F
  | ofIso {X Y : C} : FromCones F X → (X ≅ Y) → FromCones F Y
  | shift {X : C} (n : ℤ) : FromCones F X → FromCones F ((shiftFunctor C n).obj X)
  | cone (T : Triangle C) : T ∈ distTriang C → FromCones F T.obj₁ →
      FromCones F T.obj₂ → FromCones F T.obj₃

/-- Generic fibre data, with the long exact sequence in cohomological grading. -/
structure FibreData (C : Type u) [Category.{v} C] [HasShift C ℤ]
    [HasZeroObject C] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive]
    [Pretriangulated C] (K : Type w) [Field K] where
  H : C → ℤ → ModuleCat.{w} K
  finite (X : C) (n : ℤ) : FiniteDimensional K (H X n)
  bounded (X : C) : (Function.support (fun n : ℤ => Module.finrank K (H X n))).Finite
  iso_dim {X Y : C} (e : X ≅ Y) (n : ℤ) :
    Module.finrank K (H X n) = Module.finrank K (H Y n)
  shift_dim (X : C) (k n : ℤ) : Module.finrank K (H ((shiftFunctor C k).obj X) n) =
    Module.finrank K (H X (n + k))
  triangle (T : Triangle C) (hT : T ∈ distTriang C) :
    ∃ (f : ∀ n : ℤ, H T.obj₁ n →ₗ[K] H T.obj₂ n)
      (g : ∀ n : ℤ, H T.obj₂ n →ₗ[K] H T.obj₃ n)
      (h : ∀ n : ℤ, H T.obj₃ n →ₗ[K] H T.obj₁ (n + 1)),
      (∀ n, Function.Exact (f n) (g n)) ∧ (∀ n, Function.Exact (g n) (h n)) ∧
        (∀ n, Function.Exact (h n) (f (n + 1)))

theorem main :
    (∀ {C : Type u} [Category.{v} C] [HasShift C ℤ]
      [HasZeroObject C] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive]
      [Pretriangulated C] [HasFiniteBiproducts C]
      {K : Type w} [Field K] (D : FibreData C K) (m : ℕ) (_ : 2 ≤ m) (L : Fin m → C),
      (∀ i n, Module.finrank K (D.H (L i) n) = if n = 0 then 1 else 0) →
      (∀ n, Module.finrank K (D.H (⨁ L) n) = if n = 0 then m else 0) →
      ∀ i : Fin m, ¬ FromCones (⨁ L) (L i) ∧
        ∃ (s : L i ⟶ ⨁ L) (r : (⨁ L) ⟶ L i), s ≫ r = 𝟙 (L i)) ∧
    (∀ {C : Type u} [Category.{v} C] [HasShift C ℤ]
      [HasZeroObject C] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive]
      [Pretriangulated C] [HasFiniteBiproducts C]
      (L : Fin 1 → C), FromCones (⨁ L) (L 0)) := by
  sorry

end OMA.S_mo_488898_c2
