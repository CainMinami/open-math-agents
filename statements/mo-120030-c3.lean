-- corrects: mo-120030-c2
import Mathlib
/-!
https://mathoverflow.net/questions/120030

The degree-k symmetric quotient is defined by permutation relations in the
tensor power, with its universal property for symmetric multilinear maps.
The pairing on its pure generators is evaluation on symmetric multilinear
forms. For a finite free lattice this is the duality between a symmetric
power and the corresponding divided power of the dual lattice. Identifying
the slot lattice with the coordinate dual gives the usual polynomial
interpretation, with the transpose in the change of coordinates.

The coefficient calculation in mo-120030-c2 is supplemented by the
identification with homogeneous polynomial functions, the binary quadratic
example, and the full classification of when S n k is equivariantly
isomorphic to its dual over GL_n(Z): an equivariant isomorphism exists if
and only if n ≤ 1 or k = 0, so the integral group action distinguishes S n k
from its contragredient whenever n ≥ 2 and k ≥ 1. The evaluation map to the
double dual is equivariant for all n and k.
-/
namespace OMA.S_mo_120030_c3
abbrev Word (n k : ℕ) := Fin k → Fin n
abbrev V (n : ℕ) := Fin n → ℤ
abbrev T (n k : ℕ) := MultilinearMap ℤ (fun _ : Fin k => V n) ℤ
/-- The multiplicities of the letters in a tensor word give the exponent vector of its monomial. -/
def weight {n k} (w : Word n k) := fun j => (Finset.univ.filter (fun i => w i = j)).card
def weights (n k) := Finset.univ.image (@weight n k)
abbrev A (n k) := ↥(weights n k)
def wt {n k} (w : Word n k) : A n k := ⟨weight w, Finset.mem_image.mpr ⟨w, Finset.mem_univ _, rfl⟩⟩
def fiber {n k} (a : A n k) := Finset.univ.filter (fun w : Word n k => wt w = a)
noncomputable def expand {n k} (c : Word n k → ℤ) : T n k := ∑ w, c w • (MultilinearMap.mkPiAlgebra ℤ (Fin k) ℤ).compLinearMap (fun i => LinearMap.proj (w i))
def fiberSum {n k} (c : Word n k → ℤ) (a : A n k) : ℤ := ∑ w ∈ fiber a, c w
def Symm {n k} (F : T n k) := ∀ (e : Equiv.Perm (Fin k)) v, F (v ∘ e) = F v

noncomputable section
variable {n k : ℕ}
abbrev AutV (n : ℕ) := V n ≃ₗ[ℤ] V n
abbrev Forms (n k : ℕ) := A n k → ℤ
def basis (j : Fin n) : V n := fun l => if j = l then 1 else 0
def coeff (F : T n k) (w : Word n k) := F (basis ∘ w)
def S (n k : ℕ) : Submodule ℤ (T n k) where
  carrier := {F | Symm F}
  zero_mem' := by intro e v; rfl
  add_mem' := by
    intro F G h j e v
    exact congrArg₂ (· + ·) (h e v) (j e v)
  smul_mem' := by
    intro r F h e v
    exact congrArg (r • ·) (h e v)
def diag (F : S n k) := fiberSum (coeff F.val)
def tr (g : AutV n) : AutV n :=
  ((dotProductEquiv ℤ (Fin n)).trans g.dualMap).trans (dotProductEquiv ℤ (Fin n)).symm
def subst (g : AutV n) (F : T n k) := F.compLinearMap (fun _ => g.toLinearMap)


open scoped TensorProduct

/-- Relations for the degree-k symmetric quotient of the tensor power. -/
def symRel (k : ℕ) (M : Type*) [AddCommGroup M] [Module ℤ M] :
    Submodule ℤ (⨂[ℤ] _ : Fin k, M) :=
  Submodule.span ℤ {t | ∃ (e : Equiv.Perm (Fin k)) (x : Fin k → M),
    t = PiTensorProduct.tprod ℤ (x ∘ e) - PiTensorProduct.tprod ℤ x}

abbrev SymQuot (k : ℕ) (M : Type*) [AddCommGroup M] [Module ℤ M] :=
  (⨂[ℤ] _ : Fin k, M) ⧸ symRel k M

def symGen (k : ℕ) (M : Type*) [AddCommGroup M] [Module ℤ M] :
    MultilinearMap ℤ (fun _ : Fin k => M) (SymQuot k M) :=
  (symRel k M).mkQ.compMultilinearMap (PiTensorProduct.tprod ℤ)

def evalForm (b : Forms n k) (x : V n) : ℤ :=
  ∑ a : A n k, b a * ∏ j, x j ^ a.val j

universe u v

theorem main :
    (∀ (k : ℕ) (M : Type u) [AddCommGroup M] [Module ℤ M]
      (W : Type v) [AddCommGroup W] [Module ℤ W]
      (F : MultilinearMap ℤ (fun _ : Fin k => M) W),
      (∀ (e : Equiv.Perm (Fin k)) x, F (x ∘ e) = F x) ↔
        ∃! L : SymQuot k M →ₗ[ℤ] W, ∀ x, L (symGen k M x) = F x) ∧
    (∀ (a b c : ℤ),
      (∃ F : S 2 2, ∀ x : V 2,
        F.val (fun _ => x) = a * x 0 ^ 2 + b * x 0 * x 1 + c * x 1 ^ 2) ↔
      (2 : ℤ) ∣ b) ∧
    ∀ n k : ℕ,
    ∃ (ρ : Representation ℤ (AutV n) (S n k))
      (C : SymQuot k (V n) ≃ₗ[ℤ] Forms n k)
      (P : Forms n k ≃ₗ[ℤ] Module.Dual ℤ (S n k))
      (D : S n k ≃ₗ[ℤ] Module.Dual ℤ (Module.Dual ℤ (S n k))),
    (∀ g F, (ρ g F).val = subst g⁻¹ F.val) ∧
    (∀ x F, P (C (symGen k (V n) x)) F = F.val x) ∧
    (∀ x z, evalForm (C (symGen k (V n) x)) z =
      ∏ i, ∑ j, x i j * z j) ∧
    (∀ g x, P (C (symGen k (V n) (fun i => g (x i)))) =
      ρ.dual g (P (C (symGen k (V n) x)))) ∧
    (∀ a : Fin n → ℕ, a ∈ weights n k ↔ ∑ j, a j = k) ∧
    Function.Injective (@evalForm n k) ∧
    (∀ F L, D F L = L F) ∧
    (∀ g F, D (ρ g F) = ρ.dual.dual g (D F)) ∧
    Function.Surjective (@fiberSum n k) ∧
    (∀ c F, P (fiberSum c) F = ∑ w, c w * coeff F.val w) ∧
    (∀ g (H : T n k), P (fiberSum (coeff (subst (tr g) H))) =
      ρ.dual g (P (fiberSum (coeff H)))) ∧
    (∀ g F, P (diag (ρ (tr g)⁻¹ F)) = ρ.dual g (P (diag F))) ∧
    (∀ (H : T n k) (x : V n), H (fun _ => x) =
      ∑ a : A n k, fiberSum (coeff H) a * ∏ j, x j ^ a.val j) ∧
    Function.Injective (@diag n k) ∧
    (∀ b : Forms n k, (∃ F : S n k, diag F = b) ↔
      ∀ a, ((fiber a).card : ℤ) ∣ b a) ∧
    (∀ f : V n → ℤ,
      (∃ F : S n k, ∀ x, f x = F.val (fun _ => x)) ↔
        ∃ b : Forms n k, (∀ x, f x = evalForm b x) ∧
          ∀ a, ((fiber a).card : ℤ) ∣ b a) ∧
    ((∃ E : S n k ≃ₗ[ℤ] Module.Dual ℤ (S n k),
        ∀ g F, E (ρ g F) = ρ.dual g (E F)) ↔
      n ≤ 1 ∨ k = 0) := by sorry

end
end OMA.S_mo_120030_c3
