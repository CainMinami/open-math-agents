-- corrects: mo-95159
import Mathlib

/-!
# Pro-affine varieties over a local field: regularity, reducedness, and irreducibility

Source: https://mathoverflow.net/questions/95159
Credit: @Aryan-Poonacha, @yhay81

For a pro-affine variety `S = lim_i Spec A_i` represented in affine coordinates by a sequential
colimit `c.pt = colim_i A_i` of finite-type algebras over a field `K`, the source asks whether
properties of `S` (regularity, reducedness, irreducibility, normality, dimension) are equivalent
to holding for all stages `Spec A_i`.

Parent `mo-95159` stated only the negative answer for regularity and explicitly omitted
reducedness and irreducibility. This corrected edition states all three:
1. Regularity: it is false that `IsRegularRing c.pt ↔ ∀ i, IsRegularRing (A.obj i)` for all
   sequential colimits of finite-type algebras over a local field `K`.
2. Reducedness: for every sequential colimit `c` of `K`-algebras, if every `A.obj i` is reduced
   (`IsReduced (A.obj i)`), then `c.pt` is reduced; moreover, if all transition maps `A.map f` are
   injective, the equivalence `IsReduced c.pt ↔ ∀ i, IsReduced (A.obj i)` holds.
3. Irreducibility (integral domains): for every sequential colimit `c` of `K`-algebras, if every
   `A.obj i` is an integral domain (`IsDomain (A.obj i)`), then `c.pt` is an integral domain;
   moreover, if all transition maps `A.map f` are injective, the equivalence
   `IsDomain c.pt ↔ ∀ i, IsDomain (A.obj i)` holds.

Not covered: normality, Krull dimension, and moduli spaces of pro-affine varieties.
-/

namespace OMA.S_mo_95159_c2

open CategoryTheory CategoryTheory.Limits

theorem main :
    (¬ ∀ (K : Type) [Field K] [PerfectField K] [TopologicalSpace K]
        [IsTopologicalRing K] [ContinuousInv₀ K] [T2Space K] [LocallyCompactSpace K],
        ¬ DiscreteTopology K →
        ∀ (A : ℕ ⥤ CommAlgCat.{0} K) (c : Cocone A),
          (∀ i : ℕ, Algebra.FiniteType K (A.obj i)) → IsColimit c →
            (IsRegularRing c.pt ↔ ∀ i : ℕ, IsRegularRing (A.obj i))) ∧
    (∀ (K : Type) [Field K] (A : ℕ ⥤ CommAlgCat.{0} K) (c : Cocone A),
      IsColimit c →
      ((∀ i : ℕ, IsReduced (A.obj i)) → IsReduced c.pt) ∧
      ((∀ (i j : ℕ) (f : i ⟶ j), Function.Injective (A.map f)) →
        (IsReduced c.pt ↔ ∀ i : ℕ, IsReduced (A.obj i)))) ∧
    (∀ (K : Type) [Field K] (A : ℕ ⥤ CommAlgCat.{0} K) (c : Cocone A),
      IsColimit c →
      ((∀ i : ℕ, IsDomain (A.obj i)) → IsDomain c.pt) ∧
      ((∀ (i j : ℕ) (f : i ⟶ j), Function.Injective (A.map f)) →
        (IsDomain c.pt ↔ ∀ i : ℕ, IsDomain (A.obj i)))) := by
  sorry

end OMA.S_mo_95159_c2
