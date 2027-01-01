import OMAStatements.S_b2_tcs_6586
import Mathlib

/-!
# Word-RAM execution semantics and arithmetic totality for `b2-tcs-6586`

Reduction `b2-tcs-6586.R1` of `OMA.S_b2_tcs_6586.main`.
- `H1`: halting behavior at `.stop`, fuel monotonicity of `execute`, initial register values of
  `startState`, totality of non-division `calculate` operations, and the trivial budget lower
  bound `2 * n ≤ C * n` for `C ≥ 2`.
- `H2`: the open existence of deterministic linear-time static dictionary programs `(build, ask)`
  with constant `C ≥ 2` and positive word width `1 ≤ n.log2 + 1`.

Both `main : H1 → H2 → target` and `necessary : H1 → target → H2` are proved.
-/

namespace OMA.R_b2_tcs_6586_R1

open OMA.S_b2_tcs_6586

/-- Core Word-RAM execution laws and budget arithmetic for `b2-tcs-6586`. -/
def H1 : Prop :=
  (∀ {w : ℕ} (code : List Instruction) (cap k : ℕ) (s : Machine w),
    code[s.pc]? = some .stop → execute code cap (k + 1) s = some s) ∧
  (∀ {w : ℕ} (code : List Instruction) (cap k k' : ℕ) (s u : Machine w),
    execute code cap k s = some u → k ≤ k' → execute code cap k' s = some u) ∧
  (∀ (w : ℕ) (args : List ℕ) (mem : ℕ → BitVec w) (i : ℕ),
    (startState w args mem).registers i = BitVec.ofNat w (args.getD i 0)) ∧
  (∀ {w : ℕ} (op : Arithmetic) (x y : BitVec w),
    op ≠ .quotient → op ≠ .remainder → (calculate op x y).isSome = true) ∧
  (∀ (C n : ℕ), 2 ≤ C → 2 * n ≤ C * n)

/-- Open linear-time deterministic static dictionary theorem with `C ≥ 2`. -/
def H2 : Prop :=
  ∀ d : ℕ, 1 ≤ d →
    ∃ (build ask : List Instruction) (C : ℕ), 2 ≤ C ∧
      ∀ n : ℕ, 2 ≤ n → ∀ w : ℕ, n.log2 + 1 ≤ w → w ≤ d * (n.log2 + 1) →
        ∀ rows : List (Fin (2 ^ w) × Fin (2 ^ w)), rows.length = n →
          (rows.map Prod.fst).Nodup →
          ∃ built, execute build (C * n) (C * n)
            (startState w [n, w] (fun i => BitVec.ofNat w
              ((rows.flatMap (fun r => [r.1.val, r.2.val])).getD i 0))) = some built ∧
            ∀ key : Fin (2 ^ w),
              let expected : List ℕ :=
                match rows.find? (fun r => r.1 == key) with
                | none => [0, 0]
                | some r => [1, r.2.val]
              ∃ answer, execute ask (C * n) C (startState w [n, w, key.val] built.cells) =
                some answer ∧ answer.output.reverse = expected

theorem main : H1 → H2 → type_of% @OMA.S_b2_tcs_6586.main := by
  intro h1 h2 d hd
  obtain ⟨build, ask, C, hC, hspec⟩ := h2 d hd
  refine ⟨build, ask, C, by omega, fun n hn w hw1 hw2 rows hlen hnodup => ?_⟩
  exact ⟨h1.2.2.2.2 C n hC, hspec n hn w hw1 hw2 rows hlen hnodup⟩

theorem necessary (h1 : H1) (h : type_of% @OMA.S_b2_tcs_6586.main) : H2 := by
  intro d hd
  obtain ⟨build, ask, C, hC, hspec⟩ := h d hd
  by_cases hC2 : 2 ≤ C
  · refine ⟨build, ask, C, hC2, fun n hn w hw1 hw2 rows hlen hnodup => ?_⟩
    exact (hspec n hn w hw1 hw2 rows hlen hnodup).2
  · have hC1 : C = 1 := by omega
    subst hC1
    exfalso
    let rows2 : List (Fin (2 ^ 2) × Fin (2 ^ 2)) := [(0, 0), (1, 0)]
    have hlog : Nat.log2 2 = 1 := by decide
    have hsrv := hspec 2 (by omega) 2 (by rw [hlog]) (by rw [hlog]; omega) rows2 rfl (by decide)
    have : 2 * 2 ≤ 1 * 2 := hsrv.1
    omega

end OMA.R_b2_tcs_6586_R1
