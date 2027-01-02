-- corrects: mo-290603-c2
import Mathlib

/-!
Orthogonal basis for decomposition of induced representation of derangements

Original source:
https://mathoverflow.net/questions/290603/orthogonal-basis-for-decomposition-of-induced-representation-of-derangements

Let `V n ⊆ ℂ[S_n]` be the complex span of the derangements (permutations of
`Fin n` with no fixed points), viewed as a `ℂ[S_n]`-module under the conjugation
action `g · σ = g σ g⁻¹` extended linearly. Then `V n` decomposes as the direct
sum of cycle-type summands `V_μ`, each spanned by the derangements of cycle type
`μ`. The source asks whether one can choose bases of the irreducible
`S_n`-submodules adapted to this cycle-type decomposition so that basis elements
coming from different cycle types are also mutually orthogonal in the
group-algebra sense (via elements `e_i ∈ ℂ[S_n]` generating the basis lines with
`e_i e_j = 0` for `i ≠ j`, as in arXiv:1610.10088 and arXiv:1307.6147).

The prior edition `mo-290603-c2` formulated only the universal claim for all `n`
under the strong requirement that each `e_i ∈ ℂ[S_n]` acts as the exact
coordinate projector onto `ℂ b_i` on the entire module `V n`. That extra
condition is stronger than group-algebra orthogonality of generators (its
disproof did not use `e_i e_j = 0`), did not address direct group-algebra
multiplication of the basis elements inside `ℂ[S_n]`, and did not characterize
which `n` admit such a basis.

This edition embeds `V n` directly inside `ℂ[S_n]` and gives the complete
characterization for all `n : ℕ` across both generator orthogonality and direct
group-algebra multiplication of basis elements:
1. `HasStrongGeneratorOrthogonalBasis n ↔ n ≤ 3`: a cycle-type-adapted
   irreducible basis with orthogonal idempotent coordinate projectors
   `e_i ∈ ℂ[S_n]` acting on `V n` exists if and only if `n ≤ 3`.
2. `HasWeakGeneratorOrthogonalBasis n ↔ n ≤ 3`: even dropping the coordinate
   projector condition, idempotency, and the cycle-type restriction on
   irreducible blocks, requiring only `e_i e_j = 0` for `i ≠ j` with each `e_i`
   having `b_i` in its image on `V n` or acting nontrivially on `b_i`, a basis
   exists if and only if `n ≤ 3`.
3. `HasCrossCycleGeneratorOrthogonalBasis n ↔ n ≤ 3`: requiring `e_i e_j = 0`
   only for basis elements from different cycle-type summands still holds if and
   only if `n ≤ 3`.
4. `HasCrossCycleMulOrthogonalBasis n ↔ n ≤ 3`: under direct multiplication of
   basis elements inside `ℂ[S_n]`, a cycle-type-adapted irreducible basis with
   `b_i * b_j = 0` across different cycle types exists if and only if `n ≤ 3`.
5. `HasMulOrthogonalBasis n ↔ n ≤ 2`: under direct multiplication of all
   distinct basis elements inside `ℂ[S_n]` (`b_i * b_j = 0` for `i ≠ j`), a
   cycle-type-adapted irreducible basis exists if and only if `n ≤ 2` (failing
   already at `n = 3` on the trivial and sign summands of `V_{(3)}`).
-/

namespace OMA.S_mo_290603_c3

noncomputable section

abbrev G (n : ℕ) := Equiv.Perm (Fin n)

/-- A permutation of `Fin n` is a derangement if it has no fixed points. -/
def isDerangement {n : ℕ} (σ : G n) : Prop :=
  ∀ a : Fin n, σ a ≠ a

/-- `V n` is the complex span of the derangements inside the group algebra `ℂ[S_n]`. -/
def V (n : ℕ) : Submodule ℂ (MonoidAlgebra ℂ (G n)) :=
  Submodule.span ℂ ((fun σ : G n => MonoidAlgebra.single σ (1 : ℂ)) '' {σ | isDerangement σ})

/-- The cycle-type summand `V_μ ⊆ V n` spanned by derangements conjugate to `d`. -/
def VClass {n : ℕ} (d : G n) : Submodule ℂ (MonoidAlgebra ℂ (G n)) :=
  Submodule.span ℂ
    ((fun σ : G n => MonoidAlgebra.single σ (1 : ℂ)) '' {σ | isDerangement σ ∧ IsConj σ d})

/-- Conjugation action of `g ∈ S_n` on `ℂ[S_n]`, extending `g · σ = g σ g⁻¹` linearly. -/
def conjAct {n : ℕ} (g : G n) (v : MonoidAlgebra ℂ (G n)) : MonoidAlgebra ℂ (G n) :=
  MonoidAlgebra.single g (1 : ℂ) * v * MonoidAlgebra.single g⁻¹ (1 : ℂ)

/-- Conjugation action of `g ∈ S_n` restricted to `V n`. -/
def conjActV {n : ℕ} (g : G n) (v : V n) : V n :=
  ⟨conjAct g v.1, by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ v.2
    · rintro _ ⟨σ, hσ, rfl⟩
      refine Submodule.subset_span ⟨g * σ * g⁻¹, ?_, ?_⟩
      · intro a ha
        apply hσ (g⁻¹ a)
        have h := congrArg (fun x => g⁻¹ x) ha
        simpa [Equiv.Perm.mul_apply] using h
      · simp [conjAct, MonoidAlgebra.single_mul_single]
    · simp [conjAct]
    · intro x y _ _ hx hy
      simpa [conjAct, mul_add, add_mul] using Submodule.add_mem _ hx hy
    · intro c x _ hx
      simpa [conjAct, mul_smul_comm, smul_mul_assoc] using Submodule.smul_mem _ c hx⟩

/-- Conjugation action of `e ∈ ℂ[S_n]` on `V n`, extending `conjActV` linearly. -/
def conjApplyV {n : ℕ} (e : MonoidAlgebra ℂ (G n)) (v : V n) : V n :=
  ∑ g : G n, e.coeff g • conjActV g v

/-- A submodule of `V n` is `S_n`-stable under conjugation. -/
def IsStable {n : ℕ} (W : Submodule ℂ (V n)) : Prop :=
  ∀ g : G n, ∀ v ∈ W, conjActV g v ∈ W

/-- A submodule of `V n` is a nonzero irreducible `S_n`-subrepresentation. -/
def IsIrreducible {n : ℕ} (W : Submodule ℂ (V n)) : Prop :=
  W ≠ ⊥ ∧ IsStable W ∧ ∀ U : Submodule ℂ (V n), U ≤ W → IsStable U → U = ⊥ ∨ U = W

/-- A submodule of `V n` is an irreducible `S_n`-subrepresentation contained in
a single cycle-type summand `VClass d`. -/
def IsCycleIrreducible {n : ℕ} (W : Submodule ℂ (V n)) : Prop :=
  IsIrreducible W ∧ ∃ d : G n, isDerangement d ∧ ∀ v ∈ W, (v : MonoidAlgebra ℂ (G n)) ∈ VClass d

/-- Cycle-type-adapted irreducible basis with orthogonal idempotent coordinate
projectors `e_i ∈ ℂ[S_n]` on `V n`. -/
def HasStrongGeneratorOrthogonalBasis (n : ℕ) : Prop :=
  ∃ (ι κ : Type) (b : Module.Basis ι ℂ (V n)) (block : ι → κ)
    (e : ι → MonoidAlgebra ℂ (G n)),
    (∀ k, IsCycleIrreducible (Submodule.span ℂ (b '' {i | block i = k}))) ∧
    (∀ i, e i * e i = e i) ∧
    (∀ i j, i ≠ j → e i * e j = 0) ∧
    (∀ i (v : V n), conjApplyV (e i) v = b.repr v i • b i)

/-- Arbitrary irreducible-block basis with mutually orthogonal group-algebra
elements `e_i ∈ ℂ[S_n]` (`e_i e_j = 0` for `i ≠ j`) that each either hit `b_i`
in their image on `V n` or act nontrivially on `b_i`. -/
def HasWeakGeneratorOrthogonalBasis (n : ℕ) : Prop :=
  ∃ (ι κ : Type) (b : Module.Basis ι ℂ (V n)) (block : ι → κ)
    (e : ι → MonoidAlgebra ℂ (G n)),
    (∀ k, IsIrreducible (Submodule.span ℂ (b '' {i | block i = k}))) ∧
    (∀ i j, i ≠ j → e i * e j = 0) ∧
    (∀ i, (∃ v : V n, conjApplyV (e i) v = b i) ∨ conjApplyV (e i) (b i) ≠ 0)

/-- Cycle-type-adapted irreducible basis with group-algebra elements `e_i ∈ ℂ[S_n]`
that are mutually orthogonal (`e_i e_j = 0`) across different cycle types. -/
def HasCrossCycleGeneratorOrthogonalBasis (n : ℕ) : Prop :=
  ∃ (ι κ : Type) (b : Module.Basis ι ℂ (V n)) (block : ι → κ)
    (rep : κ → G n) (e : ι → MonoidAlgebra ℂ (G n)),
    (∀ k, isDerangement (rep k) ∧
      IsIrreducible (Submodule.span ℂ (b '' {i | block i = k})) ∧
      ∀ v ∈ Submodule.span ℂ (b '' {i | block i = k}),
        (v : MonoidAlgebra ℂ (G n)) ∈ VClass (rep k)) ∧
    (∀ i j, ¬ IsConj (rep (block i)) (rep (block j)) → e i * e j = 0) ∧
    (∀ i, (∃ v : V n, conjApplyV (e i) v = b i) ∨ conjApplyV (e i) (b i) ≠ 0)

/-- Cycle-type-adapted irreducible basis whose elements from different cycle
types have product `0` in `ℂ[S_n]`. -/
def HasCrossCycleMulOrthogonalBasis (n : ℕ) : Prop :=
  ∃ (ι κ : Type) (b : Module.Basis ι ℂ (V n)) (block : ι → κ) (rep : κ → G n),
    (∀ k, isDerangement (rep k) ∧
      IsIrreducible (Submodule.span ℂ (b '' {i | block i = k})) ∧
      ∀ v ∈ Submodule.span ℂ (b '' {i | block i = k}),
        (v : MonoidAlgebra ℂ (G n)) ∈ VClass (rep k)) ∧
    (∀ i j, ¬ IsConj (rep (block i)) (rep (block j)) →
      (b i : MonoidAlgebra ℂ (G n)) * (b j : MonoidAlgebra ℂ (G n)) = 0)

/-- Cycle-type-adapted irreducible basis whose distinct basis elements all have
product `0` in `ℂ[S_n]`. -/
def HasMulOrthogonalBasis (n : ℕ) : Prop :=
  ∃ (ι κ : Type) (b : Module.Basis ι ℂ (V n)) (block : ι → κ),
    (∀ k, IsCycleIrreducible (Submodule.span ℂ (b '' {i | block i = k}))) ∧
    (∀ i j, i ≠ j → (b i : MonoidAlgebra ℂ (G n)) * (b j : MonoidAlgebra ℂ (G n)) = 0)

theorem main :
    (∀ n : ℕ, HasStrongGeneratorOrthogonalBasis n ↔ n ≤ 3) ∧
    (∀ n : ℕ, HasWeakGeneratorOrthogonalBasis n ↔ n ≤ 3) ∧
    (∀ n : ℕ, HasCrossCycleGeneratorOrthogonalBasis n ↔ n ≤ 3) ∧
    (∀ n : ℕ, HasCrossCycleMulOrthogonalBasis n ↔ n ≤ 3) ∧
    (∀ n : ℕ, HasMulOrthogonalBasis n ↔ n ≤ 2) := by
  sorry

end

end OMA.S_mo_290603_c3
