-- corrects: mo-321788
import Mathlib

/-!
# Hopf monoids from comonoidal structures and closed monoidal module categories

Source: https://mathoverflow.net/questions/321788 (2019-01-26).
Credit: @pankajarm

The site's problem text for `mo-321788` (content/rewrites) reads:

  Let $\mathcal V$ be a closed braided monoidal category and $\mathcal V\text{-}\mathbf{Cat}$ the monoidal bicategory of small $\mathcal V$-enriched categories. Let $\mathcal C$ be a pseudo-comonoid in $\mathcal V\text{-}\mathbf{Cat}$ (the dual notion of a small monoidal $\mathcal V$-category). By B. Day, "On closed categories of functors", Ch. 5, this gives a promonoidal structure on $\mathcal C$, so that the functor category $[\mathcal C,\mathcal V]$ is closed monoidal. Day's Example 5.1 states that if $\mathcal C$ has a single object $\bullet$, then $\mathcal C(\bullet,\bullet)$ is a Hopf monoid.

  That $\mathcal C(\bullet,\bullet)$ is a bimonoid is clear. **Where does the antipode come from?**

  **Apparent counterexample**: for any bimonoid $B$ in $\mathcal V$, the one-object $\mathcal V$-category with $\mathcal C(\bullet,\bullet)=B$ seems to be a pseudo-comonoid via the comonoid structure of $B$; the claim would then make every bimonoid a Hopf monoid.

  **Question**: if the claim is indeed a mistake, what additional structure or property must $\mathcal C$ have (besides being a pseudo-comonoid) so that, when $\mathcal C$ has a single object,
  (a) $H:=\mathcal C(\bullet,\bullet)$ is a Hopf monoid in $\mathcal V$, and
  (b) $[\mathcal C,\mathcal V]$ is the usual closed monoidal category of $H$-modules?

  **What counts as an answer**: a construction of the antipode from the stated hypotheses, or confirmation that the counterexample works together with a correct extra condition giving (a) and (b), with proof.

The parent statement `mo-321788` (statement PR #170330 `@AndrewG179`, created 2026-12-01, merged
2026-12-05; proof PR #204997 `@faddat`, created & merged 2026-12-06; closed batch PR #195018
`@Interne52105110`, created 2026-12-05, closed 2026-12-08; merged batch PRs #195133 `@xor2k`
and #197729 `@rongou`, created 2026-12-05, merged 2026-12-11 and 2026-12-16 with
`proofs/mo-321788.lean` rejected in both as already proved; open proof PR #202519
`@DanielZagaynov`, 2026-12-06; flagged in `content/community_review.json` and review issue
#201829) formalized only the asker's elementary premise that `(N, +, 0)` with diagonal
comultiplication has no antipode, omitting both general braided monoidal categories / bimonoids
and the exact additional condition needed on a one-object comonoid `C` so that (a) `H = C(*, *)`
is a Hopf monoid and (b) `[C, V]` is the usual closed monoidal category of `H`-modules.

This corrected edition formalizes the following answer to MathOverflow 321788. It starts from
the bimonoid `B = C(*, *)` that a one-object strict comonoid `C` in `V-Cat` gives (the asker's
own test case), and works with left `B`-modules directly; the passage from a general
one-object pseudo-comonoid to `B`, and the identification of `[C, V]` with `B`-modules, are not
formalized. Part (b) is proved here only for `V = Mod_R`, `R` a commutative ring, and only for
the closed structure right adjoint to `- tensor_Delta M` (built from `S`; the other side needs
an inverse antipode). For a general closed braided `V`, part (b) is not proved here; Ce Shen's
CatLib theorems named under Earlier work address it for bimonads. Part (a) for a general braided
`V`, the criterion that `B` has an antipode iff its fusion maps are invertible, is not part of
this theorem: it is already in Lean (see Earlier work). The theorem's two items:
1. **Day internal hom comparison over any commutative ring (part (b) for `V = Mod_R`)**:
   For EVERY commutative ring `R` and EVERY `R`-bialgebra `B`:
   - `B` admits a two-sided `R`-linear antipode `S : B ->_l[R] B` (making `B` a Hopf algebra)
     IF AND ONLY IF for every pair of left `B`-modules `M, N`, the canonical forgetful comparison
     map `dayToLinear R B M N : DayHom R B M N -> (M ->_l[R] N)` (`f |-> (m |-> f (1 tensor m))`)
     from Day's internal hom `Hom_B(B tensor_Delta M, N)` to the underlying `R`-linear hom
     `M ->_l[R] N` is BIJECTIVE, that is, the forgetful functor preserves this internal hom.
   - Whenever `S` is an antipode of `B`, equipping `M ->_l[R] N` with the antipode-twisted action
     `(h . g)(m) = sum h_(1) . g(S(h_(2)) . m)` makes `M ->_l[R] N` a left `B`-module satisfying
     the closed monoidal tensor-hom adjunction `(L tensor_Delta M ->_B N) ~= (L ->_B (M ->_R N))`
     given by the canonical currying map `f |-> (l |-> (m |-> f (l tensor m)))` for all left
     `B`-modules `L, M, N`.
2. **The asker's counterexample, confirmed (in `Mod_Z`)**:
   The monoid `Z`-bialgebra `MonoidAlgebra Z (Multiplicative N)` (with group-like
   comultiplication `Delta(X^n) = X^n tensor X^n`, `eps(X^n) = 1`) is a `Z`-bialgebra (hence a
   one-object comonoid in `Mod_Z-Cat`) that admits NO `Z`-linear antipode, so by item 1 its Day
   comparison is not bijective for some pair of modules; not every bimonoid is Hopf, as the asker
   suspected.
Not part of this theorem:
- Uniqueness of the antipode is not part of this theorem. In a braided monoidal category it is
  the case `f` = identity of Mathlib's `HopfObj.hom_antipode`
  (`Mathlib/CategoryTheory/Monoidal/Hopf_.lean`), applied to two Hopf structures on one bimonoid.
  For Hopf algebras over a commutative semiring, current Mathlib states it directly:
  `HopfAlgebra.eq_antipode_of_convMul_id_eq_one` and
  `HopfAlgebra.eq_antipode_of_id_convMul_eq_one`
  (`Mathlib/RingTheory/HopfAlgebra/Convolution.lean`).
- (See Earlier work.) The equivalences of having an antipode with invertibility of the left
  fusion map `(B <| comul) >> alpha.inv >> (mul |> B)`, of the right fusion map
  `(comul |> B) >> alpha.hom >> (B <| mul)`, and of the module fusion map
  `(comul |> M) >> alpha.hom >> (B <| act)` for every left `B`-module `M`; the formulas
  recovering the antipode from the inverse fusion maps; and, in `Type`, that the shear map
  `(a, b) |-> (a, a * b)` of a monoid is bijective iff the monoid is a group, which fails for
  `(N, +)`.
The proof file keeps its own lemmas for these as helpers, which are not claimed.

Earlier work:
- MathOverflow 321788 comment (0 answers, 2019-01-26 to 2019-01-28): `Alexander Campbell`
  (#802743, 2019-01-28) noted that in 1970 (Mac Lane, Milnor-Moore) the term Hopf monoid meant
  bimonoid (without requiring an antipode).
- Upstream parent `mo-321788` (`statements/mo-321788.lean` PR #170330 `@AndrewG179`, merged
  2026-12-05; `proofs/mo-321788.lean` PR #204997 `@faddat`, merged 2026-12-06; closed batch PR
  #195018 `@Interne52105110`, created 2026-12-05, closed 2026-12-08; merged batch PRs #195133
  `@xor2k` and #197729 `@rongou`, created 2026-12-05, merged 2026-12-11 and 2026-12-16 with
  `proofs/mo-321788.lean` rejected in both as already proved; open proof PR #202519
  `@DanielZagaynov`, 2026-12-06) formalized only the `(N, +)` premise without an antipode.
- Published literature: both the fusion (Galois) map criterion for Hopf monoids and the
  characterization of Hopf algebras via closedness of the module category (with the forgetful
  functor preserving internal homs) are known results; see Ross Street, Quantum Groups:
  A Path to Current Algebra (Cambridge University Press, 2007), and A. Bruguieres, S. Lack
  and A. Virelizier, Hopf monads on monoidal categories, Adv. Math. 227 (2011) 745-800.
- Review issue #201829 (`@CydeWeys`, 2026-12-06, confirmed by `@jswiergo` 2026-12-06 and
  `@mradon1337` 2026-12-07, closed 2026-12-27; recorded in `content/community_review.json`)
  contained prose review discussion only and no Lean proof of the Hopf fusion equivalence or
  closed monoidal module category characterization.
- The equivalence between an antipode and invertibility of the fusion maps is not part of this
  theorem. It is already proved in Lean in Ce Shen's CatLib (`CatLib.Bimonad.Galois.fusion_iff`,
  in any monoidal category; its mirror follows by reversing the tensor product; `Galois.op_iso`
  gives invertibility of the fusion map for every coaction and action; both in
  `CatLib/CategoryTheory/Monoidal/Bimonad/Augmentation/` at head `fe7761edef38`). The proof file
  uses its own lemmas for these facts and claims no priority for them. PaperLib's
  `HopfMonad/Basic.lean` (google-deepmind/formal-papers, `829bf655c573`) treats fusion operators
  of bimonads and does not state the antipode criterion.
- Public Lean of parts of this edition (found before filing; this proof does not use that code):
  Ce Shen's CatLib (github.com/shencebebetterme/CatLib, commit d6cf225ee554, files dated
  2026-12-18 to 2026-12-21; no licence file) formalizes Bruguieres, Lack and Virelizier's Hopf
  monads. `CatLib.Bimonad.Galois.fusion_iff` (`Bimonad/Augmentation/RecoverAntipode.lean`,
  2026-12-21) proves, for any object with monoid and comonoid structures in any monoidal
  category, that the fusion map `(comul |> H) >> alpha.hom >> (H <| mul)` (the right fusion map
  named above) is an isomorphism iff a two-sided antipode exists.
  `CatLib.Bimonad.leftFusion_iff` (`Bimonad/Fusion.lean`, 2026-12-18) relates invertible fusion
  to invertible fusion operators on every algebra.
  `CatLib.Bimonad.left_closed_iff` (`Bimonad/Closed.lean`, 2026-12-18, Bruguieres-Lack-Virelizier
  Theorem 3.6) proves that the closed structure lifts along the forgetful functor iff left
  fusion is invertible, and `CatLib.Bimonad.LaxCentralBialgebra.left_criterion`
  (`Bimonad/Augmentation/CentralAntipode.lean`, Proposition 5.4(a)) links left fusion to an
  antipode for lax central bialgebras (braided bialgebras enter through `ofBraided` in
  `Bimonad/Augmentation/Representation.lean`); together they bear on part (b) for general `V`.
  The Tau Ceti project (github.com/TauCetiProject/TauCeti, Apache-2.0, commit 571c0ae0966a,
  `TauCeti/Algebra/Category/HopfModuleCat/Closed.lean`) proves that the category of all left
  modules over a Hopf algebra over a field with bijective antipode is closed, with internal hom
  `Hom_k(M, N)` under the action `(h . f)(m) = sum h_(2) . f(S^{-1}(h_(1)) . m)` (Y. Qi, Compos.
  Math. 150 (2014), Lemma 2.3), right adjoint to `M tensor -`: the other-sided analogue of the
  adjunction in item 1, with no converse.
- Mathlib (the pinned version, `0df444a360ea`): the proof of item 2 goes through group-like
  elements. `MonoidAlgebra.isGroupLikeElem_single_one`
  (`Mathlib/RingTheory/Bialgebra/MonoidAlgebra.lean`) makes `X` group-like, and `IsGroupLikeElem.mul_antipode_cancel`
  (`Mathlib/RingTheory/HopfAlgebra/GroupLike.lean`) gives `X * S(X) = 1` for any antipode `S`,
  which is impossible in `Z[N]`; the same file's `IsGroupLikeElem.isUnit` (line 47) states that a
  group-like element of a Hopf algebra is a unit. For a group `G` and a commutative ring `k`,
  pinned Mathlib already has the closed monoidal structure on `Rep k G`, with internal hom
  `Hom_k(A, B)` under the action `g . f = g f g^{-1}` (`Rep.ihom`, `Rep.tensorHomEquiv` and the
  `MonoidalClosed (Rep k G)` instance in `Mathlib/RepresentationTheory/Rep/Basic.lean`), and an
  equivalence of `Rep k G` with modules over the group algebra
  (`Rep.equivalenceModuleMonoidAlgebra` in `Mathlib/RepresentationTheory/Rep/Iso.lean`). This is
  the group-algebra case of the adjunction in item 1, up to the side of the tensor factor, and no
  priority is claimed for that case. `Mathlib/CategoryTheory/Monoidal/DayConvolution/Closed.lean`
  treats internal homs for Day convolution on functor categories. A search of pinned Mathlib
  (`RingTheory`, `CategoryTheory`, `Algebra/Category`, `RepresentationTheory`) found neither the
  closed structure for modules over a general Hopf algebra nor the criterion of item 1, that a
  bialgebra has an antipode iff its Day comparison is bijective.
- We claim only this Lean 4 formulation and proof.
-/

namespace OMA.S_mo_321788_c2

open CategoryTheory MonoidalCategory BraidedCategory

/-- A two-sided `R`-linear antipode for an `R`-bialgebra `B`. -/
def IsLinearAntipode (R B : Type) [CommRing R] [Ring B] [Bialgebra R B]
    (S : B →ₗ[R] B) : Prop :=
  LinearMap.mul' R B ∘ₗ S.rTensor B ∘ₗ Coalgebra.comul = Algebra.linearMap R B ∘ₗ Coalgebra.counit ∧
  LinearMap.mul' R B ∘ₗ S.lTensor B ∘ₗ Coalgebra.comul = Algebra.linearMap R B ∘ₗ Coalgebra.counit

/-- `B` is a Hopf algebra over `R` iff it admits a two-sided `R`-linear antipode. -/
def HasLinearAntipode (R B : Type) [CommRing R] [Ring B] [Bialgebra R B] : Prop :=
  ∃ S : B →ₗ[R] B, IsLinearAntipode R B S

/-- Diagonal left `B`-action on the tensor product `M ⊗[R] N` of two left `B`-modules via
`Coalgebra.comul`: `h · (m ⊗ n) = ∑ h_(1) · m ⊗ h_(2) · n`. -/
noncomputable def diagAction (R B M N : Type) [CommRing R] [Ring B] [Bialgebra R B]
    [AddCommGroup M] [Module R M] [Module B M] [IsScalarTower R B M]
    [AddCommGroup N] [Module R N] [Module B N] [IsScalarTower R B N]
    (h : B) : TensorProduct R M N →ₗ[R] TensorProduct R M N :=
  TensorProduct.lift
    (LinearMap.mk₂ R
      (fun a b =>
        TensorProduct.map (DistribSMul.toLinearMap R M a) (DistribSMul.toLinearMap R N b))
      (fun a₁ a₂ b => by
        apply TensorProduct.ext'
        intro m n
        simp [DistribSMul.toLinearMap_apply, add_smul, TensorProduct.add_tmul])
      (fun r a b => by
        apply TensorProduct.ext'
        intro m n
        simp [DistribSMul.toLinearMap_apply, smul_assoc, TensorProduct.smul_tmul])
      (fun a b₁ b₂ => by
        apply TensorProduct.ext'
        intro m n
        simp [DistribSMul.toLinearMap_apply, add_smul, TensorProduct.tmul_add])
      (fun r a b => by
        apply TensorProduct.ext'
        intro m n
        simp [DistribSMul.toLinearMap_apply, smul_assoc, TensorProduct.tmul_smul]))
    (Coalgebra.comul (R := R) h)

/-- Day's internal hom `[M, N]_Day = Hom_B(B ⊗_Δ M, N)` between left `B`-modules. -/
def DayHom (R B M N : Type) [CommRing R] [Ring B] [Bialgebra R B]
    [AddCommGroup M] [Module R M] [Module B M] [IsScalarTower R B M]
    [AddCommGroup N] [Module R N] [Module B N] [IsScalarTower R B N] : Type :=
  {f : TensorProduct R B M →ₗ[R] N //
    ∀ (h : B) (x : TensorProduct R B M), f (diagAction R B B M h x) = h • f x}

/-- Canonical forgetful comparison map `[M, N]_Day -> (M ->_l[R] N)`, `f |-> (m |-> f (1 ⊗ m))`. -/
noncomputable def dayToLinear (R B M N : Type) [CommRing R] [Ring B] [Bialgebra R B]
    [AddCommGroup M] [Module R M] [Module B M] [IsScalarTower R B M]
    [AddCommGroup N] [Module R N] [Module B N] [IsScalarTower R B N]
    (f : DayHom R B M N) : M →ₗ[R] N :=
  f.1.comp (TensorProduct.mk R B M 1)

/-- Antipode-twisted left `B`-action on `M →ₗ[R] N`: `(h · g)(m) = ∑ h_(1) · g(S(h_(2)) · m)`. -/
noncomputable def hopfHomAct (R B M N : Type) [CommRing R] [Ring B] [Bialgebra R B]
    [AddCommGroup M] [Module R M] [Module B M] [IsScalarTower R B M]
    [AddCommGroup N] [Module R N] [Module B N] [IsScalarTower R B N]
    (S : B →ₗ[R] B) (h : B) (g : M →ₗ[R] N) : M →ₗ[R] N :=
  TensorProduct.lift
    (LinearMap.mk₂ R
      (fun a b =>
        (DistribSMul.toLinearMap R N a).comp
          (g.comp (DistribSMul.toLinearMap R M (S b))))
      (fun a₁ a₂ b => by
        ext m
        simp [DistribSMul.toLinearMap_apply, add_smul])
      (fun r a b => by
        ext m
        simp [DistribSMul.toLinearMap_apply, smul_assoc])
      (fun a b₁ b₂ => by
        ext m
        simp [DistribSMul.toLinearMap_apply, map_add, add_smul])
      (fun r a b => by
        ext m
        simp [DistribSMul.toLinearMap_apply, map_smul, smul_assoc]))
    (Coalgebra.comul (R := R) h)

/-- Answer to MathOverflow 321788 ((b) only for `V = Mod_R`): closed monoidal Day-hom
characterization of Hopf algebras among `R`-bialgebras and their `H`-modules, and the
bimonoid-without-antipode counterexample in `Mod_Z`. -/
theorem main :
    (∀ (R B : Type) [CommRing R] [Ring B] [Bialgebra R B],
      (HasLinearAntipode R B ↔
        ∀ (M N : Type) [AddCommGroup M] [Module R M] [Module B M] [IsScalarTower R B M]
          [AddCommGroup N] [Module R N] [Module B N] [IsScalarTower R B N],
          Function.Bijective (dayToLinear R B M N)) ∧
      (∀ S : B →ₗ[R] B, IsLinearAntipode R B S →
        ∀ (L M N : Type)
          [AddCommGroup L] [Module R L] [Module B L] [IsScalarTower R B L]
          [AddCommGroup M] [Module R M] [Module B M] [IsScalarTower R B M]
          [AddCommGroup N] [Module R N] [Module B N] [IsScalarTower R B N],
          (∀ g : M →ₗ[R] N, hopfHomAct R B M N S 1 g = g) ∧
          (∀ (a b : B) (g : M →ₗ[R] N),
            hopfHomAct R B M N S (a * b) g =
              hopfHomAct R B M N S a (hopfHomAct R B M N S b g)) ∧
          ∃ e :
            {f : TensorProduct R L M →ₗ[R] N //
                ∀ (h : B) (x : TensorProduct R L M), f (diagAction R B L M h x) = h • f x} ≃
              {φ : L →ₗ[R] (M →ₗ[R] N) //
                ∀ (h : B) (l : L), φ (h • l) = hopfHomAct R B M N S h (φ l)},
            ∀ f l m, (e f).1 l m = f.1 (TensorProduct.tmul R l m))) ∧
    (¬ HasLinearAntipode ℤ (MonoidAlgebra ℤ (Multiplicative ℕ))) := by
  sorry

end OMA.S_mo_321788_c2
