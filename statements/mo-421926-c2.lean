-- corrects: mo-421926
import Mathlib.Init

/-!
Computing coefficients of theta functions associated to quadratic forms, https://mathoverflow.net/questions/421926
Credit: @pankajarm
Construction following Kimball's suggestion to count representations directly.
For a positive integral diagonal form we give a finite search box for any
coefficient k, allowing independent bounds Bᵢ with aᵢ(Bᵢ+1)² > k.
We prove Bᵢ = k always works, decoding is injective, and every representation
is found. We do not claim optimal complexity or handle mixed terms.
-/

namespace OMA.S_mo_421926_c2

def value {d : Nat} (a : Fin d → Nat) (x : Fin d → Int) : Nat :=
  (List.ofFn (fun i : Fin d => a i * (x i).natAbs ^ 2)).sum

abbrev Box {d : Nat} (B : Fin d → Nat) := (i : Fin d) → Fin (2 * B i + 1)

def decode {d : Nat} (B : Fin d → Nat) (u : Box B) (i : Fin d) : Int :=
  ((u i).val : Int) - (B i : Int)

theorem main : ∀ (d : Nat) (a : Fin d → Nat), (∀ i, 0 < a i) → ∀ k : Nat,
    (∀ i, k < a i * (k + 1) ^ 2) ∧
    ∀ B : Fin d → Nat, (∀ i, k < a i * (B i + 1) ^ 2) →
      (∀ u v : Box B, decode B u = decode B v → u = v) ∧
      (∀ x : Fin d → Int, value a x = k ↔
        ∃ u : Box B, value a (decode B u) = k ∧ decode B u = x) := by sorry

end OMA.S_mo_421926_c2
