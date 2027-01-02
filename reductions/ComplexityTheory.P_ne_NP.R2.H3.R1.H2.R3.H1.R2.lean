import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R3
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R2.H3.R1.H2.R3.H1.R2 of step ComplexityTheory.P_ne_NP.R2.H3.R1.H2.R3.H1
-- Credit: @Zauberio

/-!
# Razborov-Rudich Small-Circuit PRF Reduction for Streaming Natural Proofs (`R2.H3.R1.H2.R3.H1.R2`)

Reduces the one-sided streaming natural-property lower bound (`R2.H3.R1.H2.R3.H1`) to:
- `H1`: Existence of a keyed family of small (`≤ (n + 1)^4`-bit) NAND circuits whose truth tables
  are `< 1 / 2`-indistinguishable from uniform `2^n`-bit truth tables against every uniform
  poly-time, poly-space single-pass streaming distinguisher.
- `H2`: Density threshold lemma: for all `n ≥ 18`, any set of cardinality `A` satisfying
  `A * 2^(2^(n - 1)) ≤ 2^(2^n)` has density `(A : ℚ) / 2^(2^n) ≤ 1 / 2`.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R3_H1_R2

open ComplexityTheory

/-- Existence of a keyed small-circuit (`≤ (n + 1)^4`-bit) pseudorandom function family fooling
every uniform polynomial-time, polynomial-space streaming distinguisher with advantage `< 1 / 2`. -/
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
  ∃ F : ∀ n : ℕ, (Fin (n ^ 2) → Bool) → List Bool,
    (∀ n ≥ 18, ∀ s : Fin (n ^ 2) → Bool, (F n s).length ≤ (n + 1) ^ 4) ∧
    ∀ (init : List Bool → List Bool) (step : (List Bool × Bool) → List Bool)
      (out : List Bool → Bool) (k : ℕ),
      IsPolyTime init → IsPolyTime step → IsPolyTime out →
      (∀ (n : ℕ) (initialBits : List Bool), initialBits.length ≤ 2 ^ n →
        (initialBits.foldl (fun s b => step (s, b)) (init (List.replicate n false))).length ≤
          (n + 1) ^ k + k) →
      ∃ n : ℕ, 18 ≤ n ∧
        ((Finset.univ.filter fun s : Fin (n ^ 2) → Bool =>
          out ((List.ofFn fun idx : Fin (2 ^ n) => eval (F n s, addrOf n idx.val)).foldl
            (fun st b => step (st, b)) (init (List.replicate n false))) = true).card : ℚ) /
          (2 : ℚ) ^ (n ^ 2) <
        ((Finset.univ.filter fun t : Fin (2 ^ n) → Bool =>
          out ((List.ofFn t).foldl (fun st b => step (st, b))
            (init (List.replicate n false))) = true).card : ℚ) / (2 : ℚ) ^ (2 ^ n) + 1 / 2

/-- Density threshold lemma: for `n ≥ 18`, `A * 2^(2^(n - 1)) ≤ 2^(2^n)` implies
`(A : ℚ) / 2^(2^n) ≤ 1 / 2`. -/
def H2 : Prop :=
  ∀ (n A : ℕ), 18 ≤ n → A * 2 ^ (2 ^ (n - 1)) ≤ 2 ^ (2 ^ n) →
    (A : ℚ) / (2 : ℚ) ^ (2 ^ n) ≤ 1 / 2

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R3.H1 := by
  rintro ⟨F, hFlen, hFsec⟩ hDens ⟨init, step, out, k, hinit, hstep, hout, hspace, hnat⟩
  obtain ⟨n, hn, hadv⟩ := hFsec init step out k hinit hstep hout hspace
  obtain ⟨hAllSmall, hSparse⟩ := hnat n hn
  have hL :
      (Finset.univ.filter fun s : Fin (n ^ 2) → Bool =>
        out ((List.ofFn fun idx : Fin (2 ^ n) =>
          (let bits := F n s
           let addr := List.ofFn (fun p : Fin n => idx.val.testBit (n - 1 - p.val))
           let w := 4 * (addr.length + 1)
           let read := fun start : ℕ =>
             ((bits.drop start).take w).foldl (fun j b => 2 * j + cond b 1 0) 0
           let wires := (List.range (bits.length / (2 * w))).foldl (fun (wires : List Bool) g =>
             let a := (wires[read (2 * w * g)]?).getD false
             let b := (wires[read (2 * w * g + w)]?).getD false
             wires ++ [!(a && b)]) (false :: true :: addr)
           if bits.length % (2 * w) = 0 then wires.getLastD false else false)).foldl
          (fun st b => step (st, b)) (init (List.replicate n false))) = true).card = 2 ^ (n ^ 2) := by
    have hfilt : (Finset.univ.filter fun s : Fin (n ^ 2) → Bool =>
        out ((List.ofFn fun idx : Fin (2 ^ n) =>
          (let bits := F n s
           let addr := List.ofFn (fun p : Fin n => idx.val.testBit (n - 1 - p.val))
           let w := 4 * (addr.length + 1)
           let read := fun start : ℕ =>
             ((bits.drop start).take w).foldl (fun j b => 2 * j + cond b 1 0) 0
           let wires := (List.range (bits.length / (2 * w))).foldl (fun (wires : List Bool) g =>
             let a := (wires[read (2 * w * g)]?).getD false
             let b := (wires[read (2 * w * g + w)]?).getD false
             wires ++ [!(a && b)]) (false :: true :: addr)
           if bits.length % (2 * w) = 0 then wires.getLastD false else false)).foldl
          (fun st b => step (st, b)) (init (List.replicate n false))) = true) = Finset.univ := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact hAllSmall (F n s) (hFlen n hn s)
    rw [hfilt, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have h2pow_ne : ((2 : ℚ) ^ (n ^ 2)) ≠ 0 := by positivity
  have hL1 : ((2 ^ (n ^ 2) : ℕ) : ℚ) / (2 : ℚ) ^ (n ^ 2) = 1 := by
    push_cast; exact div_self h2pow_ne
  dsimp only at hadv
  rw [hL, hL1] at hadv
  have hR := hDens n _ hn hSparse
  linarith

end OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R3_H1_R2
