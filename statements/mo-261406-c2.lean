-- corrects: mo-261406
import Mathlib

/-!
Allen Knutson's question https://mathoverflow.net/questions/261406

Use the simple-root basis of E₈ with central vertex 0 and arms
1, 2–3, 4–5–6–7. The quadratic form is half the squared norm.
We rule out even the signed root action required of a Coxeter root
system. Simple generators preserve positivity off their own pair,
and each root reflection must act by its lattice reflection.
This allows arbitrary rank and does not require a basis of simple roots.
-/
namespace OMA.S_mo_261406_c2

abbrev E := Fin 8 → ℤ
abbrev V := E × ℤ × ℤ × ℤ × ℤ

def qE (u : E) : ℤ :=
  (∑ i, u i ^ 2) - u 0 * (u 1 + u 2 + u 4) - u 2 * u 3 -
    u 4 * u 5 - u 5 * u 6 - u 6 * u 7

def q : V → ℤ
  | (u,a,b,c,d) => qE u + a*b + c*d

def reflect (r x : V) : V := x - (q (r + x) - q r - q x) • r

abbrev Root := {x : V // q x = 1}

/-- Necessary Coxeter root data, retaining only the sign and reflection axioms. -/
def CoxeterRealization : Prop :=
  ∃ (I : Type) (M : CoxeterMatrix I) (ρ : M.Group →* Equiv.Perm Root)
    (α : I → Root) (P : V → Prop),
    (∀ r : Root, P (-r.val) ↔ ¬ P r.val) ∧
    (∀ (i : I) (x : Root), x.val ≠ (α i).val → x.val ≠ -(α i).val →
      (P (ρ (M.toCoxeterSystem.simple i) x).val ↔ P x.val)) ∧
    (∀ r : Root, ∃ w : M.Group, M.toCoxeterSystem.IsReflection w ∧
      ∀ x : Root, (ρ w x).val = reflect r.val x.val)

/-- Choose u,c,d freely. For a nonzero residual take any signed divisor.
For zero residual take either coordinate axis. -/
def factors (n : ℤ) : Set (ℤ × ℤ) :=
  if n = 0 then Set.range (fun t : ℤ => (0,t)) ∪ Set.range (fun t : ℤ => (t,0))
  else (fun a : ℤ => (a,n / a)) '' {a | a ∣ n}

def parametrized : Set V :=
  ⋃ (u : E) (c : ℤ) (d : ℤ), (fun p : ℤ × ℤ => (u,p.1,p.2,c,d)) '' factors (1 - qE u - c*d)

theorem main : ¬ CoxeterRealization ∧ {x : V | q x = 1} = parametrized := by sorry

end OMA.S_mo_261406_c2
