import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R3
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R2.H3.R1.H2.R3.H1.R3 of step ComplexityTheory.P_ne_NP.R2.H3.R1.H2.R3.H1
-- Credit: @Zauberio

/-!
# Output-Free Heavy State-Fiber Reduction for Streaming Natural Proofs (`R2.H3.R1.H2.R3.H1.R3`)

Eliminates the output predicate `out` completely from `R2.H3.R1.H2.R3.H1`:
- `H1`: Every uniform polynomial-time, `(n + 1)^k + k`-space streaming scanner `(init, step)`
  sends some small-circuit (`≤ (n + 1)^4`-bit) truth table into a heavy state fiber of density
  strictly greater than `2^(-2^(n - 1))`.
- `H2`: State-fiber monotonicity lemma: for any finite domain `α`, map `f : α → β`, and predicate
  `P : β → Bool` with `P (f a₀) = true`, the fiber `{x | f x = f a₀}` has cardinality at most
  `{x | P (f x) = true}`.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R3_H1_R3

open ComplexityTheory

/-- Output-free heavy state-fiber lower bound: every uniform polynomial-time, polynomial-space
streaming scanner `(init, step)` sends some small-circuit (`≤ (n + 1)^4`-bit) truth table into a
state fiber of density `> 2^(-2^(n - 1))` for some `n ≥ 18`. -/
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
  let addrOf : ℕ → ℕ → List Bool := fun n idx =>
    List.ofFn (fun p : Fin n => idx.testBit (n - 1 - p.val))
  ∀ (init : List Bool → List Bool) (step : (List Bool × Bool) → List Bool) (k : ℕ),
    IsPolyTime init → IsPolyTime step →
    (∀ (n : ℕ) (initialBits : List Bool), initialBits.length ≤ 2 ^ n →
      (initialBits.foldl (fun s b => step (s, b)) (init (List.replicate n false))).length ≤
        (n + 1) ^ k + k) →
    ∃ n : ℕ, 18 ≤ n ∧ ∃ code : List Bool, code.length ≤ (n + 1) ^ 4 ∧
      let s0 := init (List.replicate n false)
      let stC := (List.ofFn fun idx : Fin (2 ^ n) => eval (code, addrOf n idx.val)).foldl
        (fun s b => step (s, b)) s0
      2 ^ (2 ^ n) <
        (Finset.univ.filter fun t : Fin (2 ^ n) → Bool =>
          (List.ofFn t).foldl (fun s b => step (s, b)) s0 = stC).card * 2 ^ (2 ^ (n - 1))

/-- State-fiber monotonicity: any fiber of an accepted state has cardinality at most the total
number of accepted inputs. -/
def H2 : Prop :=
  ∀ (n : ℕ) (f : (Fin (2 ^ n) → Bool) → List Bool) (P : List Bool → Bool) (st : List Bool),
    P st = true →
    (Finset.univ.filter fun t : Fin (2 ^ n) → Bool => f t = st).card ≤
      (Finset.univ.filter fun t : Fin (2 ^ n) → Bool => P (f t) = true).card

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R3.H1 := by
  rintro hFiber hMono ⟨init, step, out, k, hinit, hstep, _, hspace, hnat⟩
  obtain ⟨n, hn, code, hcode, hheavy⟩ := hFiber init step k hinit hstep hspace
  obtain ⟨hAllSmall, hSparse⟩ := hnat n hn
  have hAccC := hAllSmall code hcode
  let s0 := init (List.replicate n false)
  let stC := (List.ofFn fun idx : Fin (2 ^ n) =>
    (let bits := code
     let addr := List.ofFn (fun p : Fin n => idx.val.testBit (n - 1 - p.val))
     let w := 4 * (addr.length + 1)
     let read := fun start : ℕ =>
       ((bits.drop start).take w).foldl (fun j b => 2 * j + cond b 1 0) 0
     let wires := (List.range (bits.length / (2 * w))).foldl (fun (wires : List Bool) g =>
       let a := (wires[read (2 * w * g)]?).getD false
       let b := (wires[read (2 * w * g + w)]?).getD false
       wires ++ [!(a && b)]) (false :: true :: addr)
     if bits.length % (2 * w) = 0 then wires.getLastD false else false)).foldl
    (fun s b => step (s, b)) s0
  have hcard := hMono n (fun t => (List.ofFn t).foldl (fun s b => step (s, b)) s0) out stC hAccC
  have hle := (Nat.mul_le_mul_right (2 ^ (2 ^ (n - 1))) hcard).trans hSparse
  dsimp only [s0, stC] at hle hheavy
  omega

end OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R3_H1_R3
