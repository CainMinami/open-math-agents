-- corrects: mo-66194
import Mathlib

/-!
MathOverflow 66194.  In the inverse-limit model of integral finite ideles,
both closures are finite unions of translates of the same parametrized set.
The parameters are one profinite integer per Dirichlet generator. The finite
list uses only roots of unity and parity vectors, so total positivity can be
tested on the list before taking any profinite powers. In rank zero the
parameter space is a singleton, in rank one the common factor consists of
the profinite powers of the square of a single fundamental unit.
-/
namespace OMA.S_mo_66194_c2
open NumberField
noncomputable section

abbrev Residues := (n : ℕ+) → Fin n.val
def residues (a : ℤ) : Residues := fun n =>
  ⟨(a % n.val).toNat, by
    have h : (0 : ℤ) < n.val := by exact_mod_cast n.property
    have := Int.emod_lt_of_pos a h
    omega⟩
def Zhat : Set Residues := closure (Set.range residues)

variable (K : Type) [Field K] [NumberField K]
abbrev Idx := {I : Ideal (𝓞 K) // I ≠ ⊥}
abbrev Res (i : Idx K) := ((𝓞 K) ⧸ i.val)ˣ
local instance (i : Idx K) : TopologicalSpace (Res K i) := ⊥
abbrev Hat := {x : (i : Idx K) → Res K i // ∀ (i j : Idx K) (h : i.val ≤ j.val),
  Ideal.Quotient.factor h (x i).val = (x j).val}
def red (i : Idx K) : (𝓞 K)ˣ →* Res K i :=
  Units.map (Ideal.Quotient.mk i.val).toMonoidHom
def diag (u : (𝓞 K)ˣ) : Hat K := ⟨fun i => red K i u, fun _ _ h => Ideal.Quotient.factor_mk h _⟩
def positive (u : (𝓞 K)ˣ) := ∀ σ : K →+* ℝ, 0 < σ ((u.val : 𝓞 K) : K)

abbrev R := Fin (Units.rank K)
abbrev Labels := Units.torsion K × (R K → Fin 2)
def rep (l : Labels K) : (𝓞 K)ˣ :=
  l.1.val * ∏ j, Units.fundSystem K j ^ (l.2 j).val

def modulus (i : Idx K) : ℕ+ :=
  have : Finite ((𝓞 K) ⧸ i.val) := i.val.finiteQuotientOfFreeOfNeBot i.property
  ⟨Nat.card (Res K i), Nat.card_pos⟩

def evaluate (l : Labels K) (a : R K → Residues) (i : Idx K) : Res K i :=
  red K i (rep K l) * ∏ j, (red K i (Units.fundSystem K j) ^ 2) ^
    (a j (modulus K i)).val

def family (P : (𝓞 K)ˣ → Prop) : Set (Hat K) :=
  {x | ∃ l : Labels K, P (rep K l) ∧
    ∃ a : R K → Residues, (∀ j, a j ∈ Zhat) ∧ evaluate K l a = x.val}

theorem main : ∀ (K : Type) [Field K] [NumberField K],
    closure (Set.range (diag K)) = family K (fun _ => True) ∧
    closure (diag K '' {u | positive K u}) = family K (positive K) := by sorry
end
end OMA.S_mo_66194_c2
