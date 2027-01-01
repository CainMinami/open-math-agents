-- corrects: mo-408829
import Mathlib

/-!
The greedy bound cannot be strictly improved across all degrees for any fixed
uniformity k ≥ 2. It is also sharp with both parameters arbitrarily large.
This leaves room for improvements in restricted parameter ranges.
-/
namespace OMA.S_mo_408829_c2

def Sharp (k D : ℕ) : Prop :=
  ∃ (V : Type) (_ft : Fintype V) (_de : DecidableEq V) (H : Finset (Finset V)),
    (∀ e ∈ H, e.card = k) ∧
    (∀ v : V, (H.filter (fun e => v ∈ e)).card = D) ∧
    ∀ n : ℕ, (∃ c : Finset V → Fin n,
      ∀ e ∈ H, ∀ f ∈ H, e ≠ f → (e ∩ f).Nonempty → c e ≠ c f) ↔
      k * (D - 1) + 1 ≤ n

theorem main : (∀ k : ℕ, 2 ≤ k → Sharp k 2) ∧
    (∀ p : ℕ, p.Prime → Sharp (p + 1) (p + 1)) := by sorry

end OMA.S_mo_408829_c2
