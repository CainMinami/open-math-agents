-- corrects: arxiv-2407.17965
import Mathlib

/-!
tau-tilting finiteness and g-tameness: Incidence algebras of posets and concealed algebras,
https://arxiv.org/abs/2407.17965
Authors: Erlend D. Børve, Jacob Fjeld Grevstad, Endre S. Rundsveen.

Question: "We conjecture that any incidence algebra of a finite poset is wild if and only if it is not g-tame".

Background result, on the side "wild" of the conjecture only. Modules over the incidence algebra of a finite poset P are
the functors from P to vector spaces. `main` proves: if P has five pairwise incomparable elements with a common upper
bound t, then the classification of pairs of linear operators (M; x, y), that is of modules over the free algebra
k<x, y>, embeds in the classification of these functors, over every field k. In detail, `rep a t x y` is a functor made of
subspaces of M x M, and
(1) the morphisms from rep(M; x, y) to rep(M'; x', y') are exactly the maps (m, n) -> (f m, f n) for a unique linear f with
    f x = x' f and f y = y' f (so the assignment is fully faithful);
(2) rep(M; x, y) and rep(M'; x', y') are isomorphic if and only if the two pairs are similar.
So every such incidence algebra is (strictly) wild, and the conjecture predicts that it is not g-tame. That prediction is
not proved here, and g-vectors and g-tameness are not formalised; exactness of the assignment is not stated. The
conjecture stays open; the paper proves it for simply connected posets.
The construction is the classical one for the five subspace problem (Gelfand and Ponomarev, Brenner), extended by zero.
The parent stated only that convex hulls in a poset keep a unique maximal or minimal element.
Credit: @pankajarm
-/

namespace OMA.S_arxiv_2407_17965_c2

open CategoryTheory

variable {K : Type} [Field K] {P : Type} [PartialOrder P] {M M' : Type} [AddCommGroup M] [Module K M]
  [AddCommGroup M'] [Module K M']

/-- The five subspaces of `M × M`: the two axes, the diagonal, and the graphs of `x` and `y`. -/
def five (x y : Module.End K M) : Fin 5 → Submodule K (M × M) :=
  ![LinearMap.ker (LinearMap.snd K M M), LinearMap.ker (LinearMap.fst K M M),
    LinearMap.ker (LinearMap.snd K M M - LinearMap.fst K M M),
    LinearMap.ker (LinearMap.snd K M M - x ∘ₗ LinearMap.fst K M M),
    LinearMap.ker (LinearMap.snd K M M - y ∘ₗ LinearMap.fst K M M)]

open Classical in
/-- The space at `p`: zero unless `p ≤ t`; everything if `p` is above two of the `a i`; the `i`-th subspace if `p`
is above `a i` only; zero if `p` is above none. -/
noncomputable def space (a : Fin 5 → P) (t : P) (x y : Module.End K M) (p : P) : Submodule K (M × M) :=
  if p ≤ t then (if ∃ i j, i ≠ j ∧ a i ≤ p ∧ a j ≤ p then ⊤ else ⨆ i, ⨆ _ : a i ≤ p, five x y i) else ⊥

open Classical in
/-- The functor from `P` to vector spaces with the spaces above; its maps are inclusions below `t` and zero elsewhere. -/
noncomputable def rep (a : Fin 5 → P) (t : P) (x y : Module.End K M) : P ⥤ ModuleCat.{0} K where
  obj p := ModuleCat.of K (space a t x y p)
  map {p q} h := ModuleCat.ofHom (LinearMap.codRestrict (space a t x y q)
    (if q ≤ t then (space a t x y p).subtype else 0) (by
      intro w
      split_ifs with hq
      · have h := leOfHom h
        obtain ⟨w, hw⟩ := w
        change w ∈ space a t x y q
        unfold space at hw ⊢
        rw [if_pos (h.trans hq)] at hw
        rw [if_pos hq]
        by_cases h1 : ∃ i j, i ≠ j ∧ a i ≤ q ∧ a j ≤ q
        · rw [if_pos h1]; trivial
        · rw [if_neg h1]
          rw [if_neg (fun ⟨i, j, h2, h3, h4⟩ => h1 ⟨i, j, h2, h3.trans h, h4.trans h⟩)] at hw
          have hle : (⨆ i, ⨆ _ : a i ≤ p, five x y i) ≤ ⨆ i, ⨆ _ : a i ≤ q, five x y i :=
            iSup_mono fun i => iSup_mono' fun hi => ⟨hi.trans h, le_rfl⟩
          exact hle hw
      · exact Submodule.zero_mem _))
  map_id p := by
    refine ModuleCat.hom_ext (LinearMap.ext fun w => Subtype.ext ?_)
    change (if p ≤ t then (space a t x y p).subtype else 0) w = w.1
    split_ifs with hp
    · rfl
    · have hw := w.2
      have he : space a t x y p = ⊥ := if_neg hp
      have hw : w.1 ∈ (⊥ : Submodule K (M × M)) := he ▸ hw
      exact ((Submodule.mem_bot K).1 hw).symm
  map_comp {p q r} f g := by
    refine ModuleCat.hom_ext (LinearMap.ext fun w => Subtype.ext ?_)
    change (if r ≤ t then (space a t x y p).subtype else 0) w = (if r ≤ t then (space a t x y q).subtype else 0)
      (LinearMap.codRestrict (space a t x y q) (if q ≤ t then (space a t x y p).subtype else 0) _ w)
    by_cases hr : r ≤ t
    · have hq : q ≤ t := (leOfHom g).trans hr
      rw [if_pos hr, if_pos hr]
      change w.1 = (if q ≤ t then (space a t x y p).subtype else 0) w
      rw [if_pos hq]; rfl
    · rw [if_neg hr, if_neg hr]; rfl

/-- `f` intertwines the two pairs of operators. -/
def Intertwines (x y : Module.End K M) (x' y' : Module.End K M') (f : M →ₗ[K] M') : Prop :=
  (∀ m, f (x m) = x' (f m)) ∧ ∀ m, f (y m) = y' (f m)

/-- The morphism `η` is `(m, n) ↦ (f m, f n)` on all the spaces. -/
def InducedBy {a : Fin 5 → P} {t : P} {x y : Module.End K M} {x' y' : Module.End K M'}
    (η : rep a t x y ⟶ rep a t x' y') (f : M →ₗ[K] M') : Prop :=
  ∀ (p : P) (w : space a t x y p), ((η.app p).hom w : space a t x' y' p).1 = (f w.1.1, f w.1.2)

theorem main : ∀ (K P : Type) [Field K] [PartialOrder P] [Finite P] (a : Fin 5 → P) (t : P),
    (∀ i j, a i ≤ a j → i = j) → (∀ i, a i ≤ t) →
    ∀ (M M' : Type) [AddCommGroup M] [Module K M] [AddCommGroup M'] [Module K M']
      (x y : Module.End K M) (x' y' : Module.End K M'),
      (∀ η : rep a t x y ⟶ rep a t x' y', ∃! f : M →ₗ[K] M', Intertwines x y x' y' f ∧ InducedBy η f) ∧
      (∀ f : M →ₗ[K] M', Intertwines x y x' y' f → ∃ η : rep a t x y ⟶ rep a t x' y', InducedBy η f) ∧
      (Nonempty (rep a t x y ≅ rep a t x' y') ↔ ∃ e : M ≃ₗ[K] M', Intertwines x y x' y' e.toLinearMap) := by sorry

end OMA.S_arxiv_2407_17965_c2
