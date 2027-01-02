-- corrects: mo-378744
import Mathlib

/-!
MathOverflow 378744, lightweight question. Following Martin Rubey's comment,
naturality means equivariance under every simultaneous relabeling of the four
symbols. Fin 4 indexes labels 1 through 4 via Fin.succ. The extra label 0 stays fixed.
-/
namespace OMA.S_mo_378744_c2

def relabel (σ : Equiv.Perm (Fin 4)) : Fin 5 → Fin 5 :=
  Fin.cases 0 (fun i => (σ i).succ)

theorem main :
    ∃ e : (Fin 4 × Fin 4) ≃ {s : Finset (Fin 5) // Even s.card},
      ∀ (σ : Equiv.Perm (Fin 4)) (p : Fin 4 × Fin 4),
        (e (σ p.1, σ p.2)).val = (e p).val.image (relabel σ) := by sorry

end OMA.S_mo_378744_c2
