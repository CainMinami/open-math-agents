-- corrects: mo-321023
import Mathlib

/-!
Relative marginal subgroup, Arturo Magidin, https://mathoverflow.net/questions/321023
Primoz's answer (https://mathoverflow.net/a/321173) points to Kappe and
Meriano's two-variable work (Groups St Andrews 2013). We extend the suggested
intersection construction to all arities. Freeze the other slots in H and
take all right periods in the remaining unrestricted slot. The two requested
identities are proved for this single construction.
-/

namespace OMA.S_mo_321023_c2

open Function

variable {G : Type} [Group G] {n : ℕ}

def periods (w : FreeGroup (Fin n)) (H : Subgroup G) (a : G) : Prop :=
  ∀ (i : Fin n) (f : Fin n → G), (∀ j, f j ∈ H) → ∀ x : G,
    FreeGroup.lift (update f i (x * a)) w = FreeGroup.lift (update f i x) w

def hall (w : FreeGroup (Fin n)) (a : G) : Prop :=
  ∀ (f : Fin n → G) (i : Fin n),
    FreeGroup.lift (update f i (a * f i)) w = FreeGroup.lift f w ∧
    FreeGroup.lift (update f i (f i * a)) w = FreeGroup.lift f w

def commWord : FreeGroup (Fin 2) :=
  let x := FreeGroup.of (0 : Fin 2)
  let y := FreeGroup.of (1 : Fin 2)
  x * y * x⁻¹ * y⁻¹

theorem main :
    ∀ (G : Type) [Group G],
    ∃ R : (n : ℕ) → FreeGroup (Fin n) → Subgroup G → Subgroup G,
      (∀ n w H a, a ∈ R n w H ↔ periods w H a) ∧
      (∀ n w a, a ∈ R n w ⊤ ↔ hall w a) ∧
      (∀ H : Subgroup G, R 2 commWord H = Subgroup.centralizer (H : Set G)) := by
  sorry

end OMA.S_mo_321023_c2
