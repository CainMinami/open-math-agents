import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R1_H2_R4
import Mathlib

-- Step ComplexityTheory.P_ne_NP.R4.H1.R1.H2.R4.H3: hypothesis H3 of reduction ComplexityTheory.P_ne_NP.R4.H1.R1.H2.R4
-- Credit: @Zauberio

/-!
# Counting and 1-Bit Fallback Averaging for Hard-Core Predicates (`R4.H1.R1.H2.R4.H3`)

Proves `OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R1_H2_R4.H3`:
for an injective function `f : List Bool → List Bool`, predicate `B : List Bool → Bool`,
and any inverter `invert` succeeding on a set `S ⊆ (Fin n → Bool)` with `|S| / 2^n ≥ 1 / n^k`
(`n ≥ 2`), let `P b` be the set of inputs on which the verification-guided predictor with
fallback bit `b` correctly predicts `B`. Injectivity ensures `P true ∩ P false = S`, while
every non-inverted input falls into either `P true` or `P false` (`P true ∪ P false = univ`).
Hence `|P true| + |P false| = 2^n + |S|`, so some `b ∈ {false, true}` achieves
`|P b| / 2^n ≥ 1/2 + (1/n^k)/2 ≥ 1/2 + 1/n^(k+1)`.
-/

namespace OMA.Proof_R4_H1_R1_H2_R4_H3

theorem h3_main : OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R1_H2_R4.H3 := by
  intro f B invert hinj k n hn r hinv
  let S : Finset (Fin n → Bool) := Finset.univ.filter fun x : Fin n → Bool =>
    let y := f (List.ofFn x)
    f (invert (n, y, r)) = y
  let P : Bool → Finset (Fin n → Bool) := fun b => Finset.univ.filter fun x : Fin n → Bool =>
    let y := f (List.ofFn x)
    let x' := invert (n, y, r)
    (if decide (f x' = y) then B x' else b) = B (List.ofFn x)
  have hunion : P true ∪ P false = Finset.univ := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, P]
    by_cases hfx : f (invert (n, f (List.ofFn x), r)) = f (List.ofFn x)
    · left
      have hx : invert (n, f (List.ofFn x), r) = List.ofFn x := hinj hfx
      simp [hx]
    · simp only [hfx, decide_false, Bool.false_eq_true, ↓reduceIte]
      cases B (List.ofFn x) <;> simp
  have hinter : P true ∩ P false = S := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and, P, S]
    constructor
    · rintro ⟨ht, hf⟩
      by_contra hne
      simp only [hne, decide_false, Bool.false_eq_true, ↓reduceIte] at ht hf
      exact Bool.noConfusion (ht.trans hf.symm)
    · intro hfx
      have hx : invert (n, f (List.ofFn x), r) = List.ofFn x := hinj hfx
      simp [hx]
  have hsum_card : (P true).card + (P false).card = 2 ^ n + S.card := by
    have h := Finset.card_union_add_card_inter (P true) (P false)
    rw [hunion, hinter] at h
    have huniv : (Finset.univ : Finset (Fin n → Bool)).card = 2 ^ n := by
      simp [Fintype.card_pi, Fintype.card_bool]
    rw [huniv] at h
    omega
  have hex : ∃ b : Bool, 2 ^ n + S.card ≤ 2 * (P b).card := by
    by_cases hle : (P true).card ≤ (P false).card
    · exact ⟨false, by omega⟩
    · exact ⟨true, by omega⟩
  obtain ⟨b, hb⟩ := hex
  refine ⟨b, ?_⟩
  have h2pos : (0 : ℚ) < (2 : ℚ) ^ n := by positivity
  have hn_pos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast (by omega : 0 < n)
  have hnk_pos : (0 : ℚ) < (n : ℚ) ^ k := pow_pos hn_pos k
  have h2_le_n : (2 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  have hstep : 1 / (n : ℚ) ^ (k + 1) ≤ (1 / (n : ℚ) ^ k) / 2 := by
    rw [pow_succ, div_div, one_div_le_one_div (by positivity) (by positivity)]
    nlinarith
  have hrat : ((2 ^ n + S.card : ℕ) : ℚ) ≤ 2 * ((P b).card : ℚ) := by exact_mod_cast hb
  push_cast at hrat
  have hdiv : 1 / 2 + ((S.card : ℚ) / (2 : ℚ) ^ n) / 2 ≤ ((P b).card : ℚ) / (2 : ℚ) ^ n := by
    rw [le_div_iff₀ h2pos]
    have h1 : (1 / 2 + ((S.card : ℚ) / (2 : ℚ) ^ n) / 2) * (2 : ℚ) ^ n =
        ((2 : ℚ) ^ n + (S.card : ℚ)) / 2 := by
      field_simp
    rw [h1]
    linarith
  have hinv' : (1 / (n : ℚ) ^ k) / 2 ≤ ((S.card : ℚ) / (2 : ℚ) ^ n) / 2 := by
    linarith
  change 1 / 2 + 1 / (n : ℚ) ^ (k + 1) ≤ ((P b).card : ℚ) / (2 : ℚ) ^ n
  linarith

end OMA.Proof_R4_H1_R1_H2_R4_H3

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R1_H2_R4.H3 :=
  OMA.Proof_R4_H1_R1_H2_R4_H3.h3_main
