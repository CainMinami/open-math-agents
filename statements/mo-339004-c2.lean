-- corrects: mo-339004
import Mathlib

/-!
For the augmented Chevalley–Eilenberg complex over a field, use the exactness
given in the question. Fix only an ordered basis of the Lie algebra.
Enumerate wedges tensored with words by natural number codes. Scan their
boundary columns, retaining each column independent of its predecessors.
On a cycle, solve in these columns and take the same finite combination of
the original tensors. The coefficients are unique. One can stop at the
first finite prefix spanning the cycle. No kernel bases or splittings are input.
The recursion subtracts the already lifted boundary before this operation.
-/
open scoped TensorProduct
namespace OMA.S_mo_339004_c2
noncomputable section

abbrev CE (K G : Type) [Field K] [LieRing G] [LieAlgebra K G] : ℕ → Type
  | 0 => K
  | n + 1 => (⋀[K]^n G) ⊗[K] UniversalEnvelopingAlgebra K G

instance (K G : Type) [Field K] [LieRing G] [LieAlgebra K G]
    (n : ℕ) : AddCommGroup (CE K G n) := by
  cases n <;> infer_instance

instance (K G : Type) [Field K] [LieRing G] [LieAlgebra K G]
    (n : ℕ) : Module K (CE K G n) := by
  cases n <;> infer_instance

variable {K G : Type} [Field K] [LieRing G] [LieAlgebra K G] {m : ℕ}

def word (b : Module.Basis (Fin m) K G) (l : List (Fin m)) :
    UniversalEnvelopingAlgebra K G :=
  (l.map fun i => UniversalEnvelopingAlgebra.ι K (b i)).prod

def gen (b : Module.Basis (Fin m) K G) (n i : ℕ) : CE K G (n+1) :=
  match (Encodable.decode i : Option ((Fin n → Fin m) × List (Fin m))) with
  | none => 0
  | some (a,l) => exteriorPower.ιMulti K n (b ∘ a) ⊗ₜ[K] word b l

variable {V W : Type} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

def Pivot (f : V →ₗ[K] W) (v : ℕ → V) (i : ℕ) : Prop :=
  f (v i) ∉ Submodule.span K ((f ∘ v) '' Set.Iio i)

def cols (f : V →ₗ[K] W) (v : ℕ → V) (i : {j // Pivot f v j}) : V := v i

def back (f : V →ₗ[K] W) (v : ℕ → V) (y : W) : V :=
  Finsupp.linearCombination K (cols f v)
    (Function.invFun (Finsupp.linearCombination K (f ∘ cols f v)) y)

def delta (b : Module.Basis (Fin m) K G)
    (d : ∀ n, CE K G (n+1) →ₗ[K] CE K G n) :
    ∀ n, CE K G n → CE K G (n+1)
  | 0 => fun t => t • (exteriorPower.ιMulti K 0 (Fin.elim0 : Fin 0 → G) ⊗ₜ[K]
      (1 : UniversalEnvelopingAlgebra K G))
  | n+1 => fun x => back (d (n+1)) (gen b (n+1)) (x - delta b d n (d n x))

theorem main : ∀ (K G : Type) [Field K] [LieRing G] [LieAlgebra K G]
    [FiniteDimensional K G]
    (d : ∀ n, CE K G (n+1) →ₗ[K] CE K G n)
    (ε : UniversalEnvelopingAlgebra K G →ₐ[K] K),
    (∀ x : G, ε (UniversalEnvelopingAlgebra.ι K x) = 0) →
    (∀ u : UniversalEnvelopingAlgebra K G,
      d 0 (exteriorPower.ιMulti K 0 (Fin.elim0 : Fin 0 → G) ⊗ₜ[K] u) = ε u) →
    (∀ (n : ℕ) (x : Fin (n+2) → G) (u : UniversalEnvelopingAlgebra K G),
      d (n+2) (exteriorPower.ιMulti K (n+2) x ⊗ₜ[K] u) =
        (∑ i : Fin (n+2), (-1 : K)^i.val •
          (exteriorPower.ιMulti K (n+1) (x ∘ i.succAbove) ⊗ₜ[K]
            (u * UniversalEnvelopingAlgebra.ι K (x i)))) +
        ∑ i : Fin (n+2), ∑ j : Fin (n+1),
          if i < i.succAbove j then
            (-1 : K)^(i.val + (i.succAbove j).val) •
              (exteriorPower.ιMulti K (n+1)
                (Fin.cons ⁅x i, x (i.succAbove j)⁆ (x ∘ i.succAbove ∘ j.succAbove)) ⊗ₜ[K] u)
          else 0) →
    (∀ (x : G) (u : UniversalEnvelopingAlgebra K G),
      d 1 (exteriorPower.ιMulti K 1 (fun _ => x) ⊗ₜ[K] u) =
        exteriorPower.ιMulti K 0 (Fin.elim0 : Fin 0 → G) ⊗ₜ[K]
          (u * UniversalEnvelopingAlgebra.ι K x)) →
    (∀ n, LinearMap.range (d (n+1)) = LinearMap.ker (d n)) →
    ∀ (r : ℕ) (b : Module.Basis (Fin r) K G),
      (∀ n, LinearIndependent K (d n ∘ cols (d n) (gen b n))) ∧
      (∀ n, ∀ y ∈ LinearMap.range (d n),
        ∃! c, Finsupp.linearCombination K (d n ∘ cols (d n) (gen b n)) c = y) ∧
      (∀ n, IsLinearMap K (delta b d n)) ∧
      (∀ t, d 0 (delta b d 0 t) = t) ∧
      ∀ n x, d (n+1) (delta b d (n+1) x) + delta b d n (d n x) = x := by
  sorry

end
end OMA.S_mo_339004_c2
