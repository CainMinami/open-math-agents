-- corrects: mo-120030
import Mathlib
/-! # Representation-theoretic foundations for facts about binary forms and their duals
https://mathoverflow.net/questions/120030 -/
namespace OMA.S_mo_120030_c2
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

/-! Symmetric multilinear forms are the divided power lattice of the dual
of the input module. Its integral dual is the symmetric quotient on the
input module. Coordinate identification of the two input lattices introduces
the inverse transpose twist in the diagonal inclusion. -/
theorem main : ∀ n k : ℕ,
    ∃ (ρ : Representation ℤ (AutV n) (S n k))
      (P : Forms n k ≃ₗ[ℤ] Module.Dual ℤ (S n k))
      (D : S n k ≃ₗ[ℤ] Module.Dual ℤ (Module.Dual ℤ (S n k))),
    (∀ g F, (ρ g F).val = subst g⁻¹ F.val) ∧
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
      ∀ a, ((fiber a).card : ℤ) ∣ b a) := by sorry

end
end OMA.S_mo_120030_c2
