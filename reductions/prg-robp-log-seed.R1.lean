import OMAStatements.S_prg_robp_log_seed
import Mathlib

/-!
# Non-explicit optimal-seed PRG existence and degenerate-case reduction for `prg-robp-log-seed`

Reduction `prg-robp-log-seed.R1` of `OMA.S_prg_robp_log_seed.main`.
- `H1`: unconditional existence of a (non-explicit) generator with seed length
  `O(log n + log w + p)` fooling every read-once branching program of length `n` and width `w`
  with error at most `2 ^ (-p)` (probabilistic method via Hoeffding/MGF + union bound), together
  with exact handling of the degenerate parameter cases `n = 0 ∨ w ≤ 1 ∨ p = 0`.
- `H2`: the open explicit (polynomial-time) optimal-seed PRG statement restricted to the
  nontrivial parameter regime `1 ≤ n ∧ 2 ≤ w ∧ 1 ≤ p`.

Both `main : H1 → H2 → target` and `necessary : H1 → target → H2` are proved.
-/

namespace OMA.R_prg_robp_log_seed_R1

open OMA.S_prg_robp_log_seed

/-- Existence of a non-explicit optimal-seed PRG plus degenerate-case fooling bounds. -/
def H1 : Prop :=
  (∃ c : ℕ, ∀ (n w p : ℕ),
    let s := c * (Nat.clog 2 (n + 1) + Nat.clog 2 (w + 1) + p + 1)
    ∃ g : (Fin s → Bool) → (Fin n → Bool),
      ∀ B : ROBP n w,
        |frac (fun r : Fin s → Bool => B.eval (List.ofFn (g r))) -
          frac (fun x : Fin n → Bool => B.eval (List.ofFn x))| ≤ (2 : ℝ)⁻¹ ^ p) ∧
  (∀ (n w p s : ℕ) (g : (Fin s → Bool) → List Bool),
    (n = 0 ∨ w ≤ 1 ∨ p = 0) →
    ∀ B : ROBP n w,
      |frac (fun r : Fin s → Bool => B.eval (g r)) -
        frac (fun x : Fin n → Bool => B.eval (List.ofFn x))| ≤ (2 : ℝ)⁻¹ ^ p)

/-- Open explicit polynomial-time PRG statement on nontrivial parameters `1 ≤ n, 2 ≤ w, 1 ≤ p`. -/
def H2 : Prop :=
  ∃ (G : List Bool → List Bool) (c : ℕ), PolyTimeFun G ∧
    (∀ (n w p : ℕ),
      let s := c * (Nat.clog 2 (n + 1) + Nat.clog 2 (w + 1) + p + 1)
      ∀ r : Fin s → Bool, (G (unary n ++ unary w ++ unary p ++ List.ofFn r)).length = n) ∧
    (∀ (n w p : ℕ), 1 ≤ n → 2 ≤ w → 1 ≤ p →
      let s := c * (Nat.clog 2 (n + 1) + Nat.clog 2 (w + 1) + p + 1)
      ∀ B : ROBP n w,
        |frac (fun r : Fin s → Bool => B.eval (G (unary n ++ unary w ++ unary p ++ List.ofFn r))) -
          frac (fun x : Fin n → Bool => B.eval (List.ofFn x))| ≤ (2 : ℝ)⁻¹ ^ p)

theorem main : H1 → H2 → type_of% @OMA.S_prg_robp_log_seed.main := by
  intro h1 h2
  obtain ⟨G, c, hpoly, hlen, hfool⟩ := h2
  refine ⟨G, c, hpoly, fun n w p => ⟨hlen n w p, fun B => ?_⟩⟩
  by_cases hdeg : n = 0 ∨ w ≤ 1 ∨ p = 0
  · exact h1.2 n w p _ (fun r => G (unary n ++ unary w ++ unary p ++ List.ofFn r)) hdeg B
  · push Not at hdeg
    exact hfool n w p (by omega) (by omega) (by omega) B

theorem necessary (_h1 : H1) (h : type_of% @OMA.S_prg_robp_log_seed.main) : H2 := by
  obtain ⟨G, c, hpoly, hspec⟩ := h
  exact ⟨G, c, hpoly, fun n w p => (hspec n w p).1,
    fun n w p _ _ _ => (hspec n w p).2⟩

end OMA.R_prg_robp_log_seed_R1
