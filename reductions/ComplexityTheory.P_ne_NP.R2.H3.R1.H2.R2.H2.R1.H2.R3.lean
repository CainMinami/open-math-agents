import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R2_H2_R1
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R2.H3.R1.H2.R2.H2.R1.H2.R3 of step ComplexityTheory.P_ne_NP.R2.H3.R1.H2.R2.H2.R1.H2
-- Credit: @Zauberio

/-!
# Transition-Only (Init- and Pad-Free) Streaming Collision Reduction (`R2.H3.R1.H2.R2.H2.R1.H2.R3`)

Eliminates both the initializer `init` and the zero prefix `pad = List.replicate (31 * 2^r) false`
from super-linear-space (`2 ≤ k`) streaming collision finding (`R2.H3.R1.H2.R2.H2.R1.H2`):
- `H1`: Pure transition-function streaming collision conjecture from any bounded starting state `s₀`.
- `H2`: Prefix-padding space-inheritance and collision-lifting lemma for `List.foldl`.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R2_H2_R1_H2_R3

open ComplexityTheory

/-- Pure transition-function (init- and pad-free) streaming collision conjecture for `2 ≤ k`:
for every polytime transition `step` and `N`, there exist `n ≥ N` and `r` (`2 * r ≤ n`,
`32 * 2^r ≤ 2^n`) such that from every starting state `s₀` keeping `≤ 2^r`-bit runs within
`(n + 1)^k + k` bits, some small-circuit `2^r`-bit string `x` collides with a distinct `y`. -/
def H1 : Prop :=
  let eval : (List Bool × List Bool) → Bool := fun input =>
    let bits := input.1
    let addr := input.2
    let w := 4 * (addr.length + 1)
    let read := fun start : ℕ =>
      ((bits.drop start).take w).foldl (fun j b => 2 * j + cond b 1 0) 0
    let wires := (List.range (bits.length / (2 * w))).foldl (fun (wires : List Bool) g =>
      let a := (wires[read (2 * w * g)]?).getD false
      let b := (wires[read (2 * w * g + w)]?).getD false
      wires ++ [!(a && b)]) (false :: true :: addr)
    if bits.length % (2 * w) = 0 then wires.getLastD false else false
  ∀ (step : List Bool × Bool → List Bool) (k : ℕ),
    2 ≤ k → IsPolyTime step →
    ∀ N : ℕ, ∃ n r : ℕ, N ≤ n ∧ r + r ≤ n ∧ 32 * 2 ^ r ≤ 2 ^ n ∧
      ∀ s₀ : List Bool,
        (∀ t : List Bool, t.length ≤ 2 ^ r →
          (t.foldl (fun s b => step (s, b)) s₀).length ≤ (n + 1) ^ k + k) →
        ∃ x y : List Bool, x.length = 2 ^ r ∧ y.length = 2 ^ r ∧ x ≠ y ∧
          (∃ c : List Bool, c.length ≤ (r + 1) * n ^ 3 ∧ ∀ a : List Bool, a.length = r →
            eval (c, a) = (x[a.foldl (fun j b => 2 * j + cond b 1 0) 0]?).getD false) ∧
          x.foldl (fun s b => step (s, b)) s₀ = y.foldl (fun s b => step (s, b)) s₀

/-- Prefix-padding space-inheritance and collision-lifting lemma for `List.foldl`. -/
def H2 : Prop :=
  ∀ (init : List Bool → List Bool) (step : List Bool × Bool → List Bool) (k n r : ℕ),
    32 * 2 ^ r ≤ 2 ^ n →
    (∀ t : List Bool, t.length ≤ 2 ^ n →
      (t.foldl (fun s b => step (s, b)) (init (List.replicate n false))).length ≤ (n + 1) ^ k + k) →
    let pad := List.replicate (31 * 2 ^ r) false
    let s₀ := pad.foldl (fun s b => step (s, b)) (init (List.replicate n false))
    (∀ t : List Bool, t.length ≤ 2 ^ r →
      (t.foldl (fun s b => step (s, b)) s₀).length ≤ (n + 1) ^ k + k) ∧
    (∀ x y : List Bool,
      x.foldl (fun s b => step (s, b)) s₀ = y.foldl (fun s b => step (s, b)) s₀ →
      (pad ++ x).foldl (fun s b => step (s, b)) (init (List.replicate n false)) =
      (pad ++ y).foldl (fun s b => step (s, b)) (init (List.replicate n false)))

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R2_H2_R1.H2 := by
  intro hStepOnly hLift
  dsimp only [OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R2_H2_R1.H2]
  intro init step k hk _ hstep hbound N
  obtain ⟨n, r, hnN, hrr, h32, hcoll⟩ := hStepOnly step k hk hstep N
  obtain ⟨hs₀, hlift⟩ := hLift init step k n r h32 (hbound n)
  obtain ⟨x, y, hxlen, hylen, hne, hcirc, heq⟩ := hcoll _ hs₀
  exact ⟨n, r, hnN, hrr, x, y, hxlen, hylen, hne, hcirc, hlift x y heq⟩

end OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R2_H2_R1_H2_R3
