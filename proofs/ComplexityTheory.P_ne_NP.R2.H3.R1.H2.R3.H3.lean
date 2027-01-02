import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R3
import Mathlib

-- Step ComplexityTheory.P_ne_NP.R2.H3.R1.H2.R3.H3: hypothesis H3 of reduction ComplexityTheory.P_ne_NP.R2.H3.R1.H2.R3
-- Credit: @Zauberio

/-!
# Counting Bound on Short-Code Truth Tables (`R2.H3.R1.H2.R3.H3`)

Proves `OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R3.H3`:
for any `n : ℕ` and any `S : Finset (Fin (2 ^ n) → Bool)` whose elements are each computable
by a NAND-circuit bitstring `code` of length `≤ (n + 1) ^ 4`,
`S.card ≤ 2 ^ ((n + 1) ^ 4 + 1)`.

Proof: every element of `S` lies in the image of the finite disjoint union
`Σ m ∈ Finset.range ((n + 1) ^ 4 + 1), (Fin m → Bool)`, whose cardinality is
`∑ m ∈ range (B + 1), 2 ^ m = 2 ^ (B + 1) - 1 ≤ 2 ^ (B + 1)`.
-/

namespace OMA.Proof_R2_H3_R1_H2_R3_H3

open Finset

private lemma sum_two_pow_le (B : ℕ) :
    (∑ m ∈ range (B + 1), 2 ^ m) ≤ 2 ^ (B + 1) := by
  induction B with
  | zero => simp
  | succ B ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

theorem h3_main : OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R3.H3 := by
  intro n S hS
  let eval : (List Bool × List Bool) → Bool := fun input =>
    let bits := input.1
    let addr := input.2
    let w := 4 * (addr.length + 1)
    let read := fun start : ℕ =>
      ((bits.drop start).take w).foldl (fun j b => 2*j + cond b 1 0) 0
    let wires := (List.range (bits.length / (2*w))).foldl (fun (wires : List Bool) g =>
      let a := (wires[read (2*w*g)]?).getD false
      let b := (wires[read (2*w*g+w)]?).getD false
      wires ++ [!(a && b)]) (false :: true :: addr)
    if bits.length % (2*w) = 0 then wires.getLastD false else false
  let addrOf : ℕ → ℕ → List Bool := fun n idx =>
    List.ofFn (fun p : Fin n => idx.testBit (n - 1 - p.val))
  let B := (n + 1) ^ 4
  let dom : Finset ((m : ℕ) × (Fin m → Bool)) :=
    (range (B + 1)).sigma (fun m => (univ : Finset (Fin m → Bool)))
  let render : ((m : ℕ) × (Fin m → Bool)) → (Fin (2 ^ n) → Bool) :=
    fun p idx => eval (List.ofFn p.2, addrOf n idx.val)
  have hsub : S ⊆ dom.image render := by
    intro t ht
    rcases hS t ht with ⟨code, hcode, hmatch⟩
    rw [Finset.mem_image]
    refine ⟨⟨code.length, fun j => code[j.val]⟩, ?_, ?_⟩
    · rw [Finset.mem_sigma]
      exact ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hcode), Finset.mem_univ _⟩
    · funext idx
      have hlist : List.ofFn (fun j : Fin code.length => code[j.val]) = code := by
        apply List.ext_getElem
        · simp
        · intro i hi1 hi2
          simp
      dsimp only [render]
      rw [hlist]
      exact hmatch idx
  calc
    S.card ≤ (dom.image render).card := Finset.card_le_card hsub
    _ ≤ dom.card := Finset.card_image_le
    _ = ∑ m ∈ range (B + 1), (univ : Finset (Fin m → Bool)).card := Finset.card_sigma _ _
    _ = ∑ m ∈ range (B + 1), 2 ^ m := by
      apply Finset.sum_congr rfl
      intro m _
      simp
    _ ≤ 2 ^ (B + 1) := sum_two_pow_le B

end OMA.Proof_R2_H3_R1_H2_R3_H3

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R3.H3 :=
  OMA.Proof_R2_H3_R1_H2_R3_H3.h3_main
