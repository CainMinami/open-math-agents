-- corrects: arxiv-1912.10971
import Mathlib

/-!
# Scalability, boundary propagation, and strict contraction of the 1D parallel Schwarz method

Source: https://arxiv.org/abs/1912.10971
Gabriele Ciaramella, Muhammad Hassan, and Benjamin Stamm,
On the Scalability of the Parallel Schwarz Method in One-Dimension,
Section 1 (Theorem 1), Section 2 (Lemma 1, Definition of V^n, Lemma 2), and
Section 3 (Lemmas 3, 4, 5, and proof of Theorem 1(b)).
Credit: @yhay81.

Why this corrected edition exists: the parent statement `statements/arxiv-1912.10971.lean`
(flagged on 2026-12-13, PR #173416) formalizes only the first-contraction threshold of
Theorem 1(a) (that `‖T^k‖ = ‖T^k 1_N‖ ≤ 1` and `‖T^k‖ < 1 ↔ ⌈N/2⌉ ≤ k`), omitting the
resulting geometric decay and spectral radius bound `ρ(T) < 1`, the exact boundary
propagation and palindromic symmetry of Lemma 2, the monotone profile of Lemmas 4 and 5,
and the strict monotonic decay of Theorem 1(b) (`‖T^{k+1}‖ < ‖T^k‖` for even `N` and
`‖T^{k+2}‖ < ‖T^k‖` for odd `N`, for all `k ≥ ⌈N/2⌉`).

This corrected edition preserves all parent definitions (`Trace`, `previous`, `advance`,
`power`, `ones`) and the parent theorem verbatim as its first conjunct, and then states:
1. Theorem 1(a) geometric decay and spectral radius bound for all `N = n + 2 ≥ 2` and all
   `0 < r < 1`: setting `m = ⌈N/2⌉ = (n + 3) / 2` and `ρ₀ = ‖T^m 1_N‖ < 1`, we have
   `‖T^k 1_N‖ ≤ ρ₀^{⌊k/m⌋}`, `‖T^k 1_N‖ → 0` as `k → ∞`, and every complex eigenvalue `μ`
   of the complexified operator `advanceC r` satisfies `‖μ‖^m ≤ ρ₀` (hence `‖μ‖ < 1`).
2. Lemma 2 (`lem:4`): for all `N ≥ 2`, `0 < r < 1`, and `k : ℕ`, `T^k 1_N` satisfies the
   exact palindromic symmetry `w_j = P w_{N+1-j}` and entrywise bounds `0 ≤ w ≤ 1`, and for
   all `k ≥ 1` has `w_{j, b} < 1 ↔ j < k ∨ N - k ≤ j` (so `T^k 1_N ∈ V^k` for `1 ≤ k ≤ m`).
3. Lemmas 4 and 5 (corrected) and Theorem 1(b) in the non-triple-overlap regime
   `0 < r ≤ 1/2` (where `δ ≤ ℓ/2`, ensuring `b_{j-1} ≤ a_{j+1}` so subdomains `Ω_{j-1}`
   and `Ω_{j+1}` do not overlap):
   - monotone profile for all `k ≥ 1`, with the strict `<` slip of Lemma 5 (`cor:2`) at
     the center for odd `N` corrected to `≤`;
   - strict monotonic decay for all `k ≥ ⌈N/2⌉`: `‖T^{k+1} 1_N‖ < ‖T^k 1_N‖` when `N` is
     even, and `‖T^{k+2} 1_N‖ < ‖T^k 1_N‖` when `N` is odd (matching `‖T^k‖` by Lemma 1).
4. Explicit witnesses documenting both slips in the paper's auxiliary statements:
   - at `N = 4, r = 19/20 > 1/2, k = 2`, `(T^2 1_4)_{1, 1} < (T^2 1_4)_{1, 0}`, refuting
     the unstated-`r ≤ 1/2` ordering `(w_j)_1 ≤ (w_j)_2` used in Section 3;
   - at `N = 3, r = 1/3, k = 2`, `(T^2 1_3)_{2, 0} = (T^2 1_3)_{1, 0}`, refuting the
     strict inequality `w_{⌊N/2⌋+2} < w_{⌈N/2⌉}` stated in Lemma 5 (`cor:2`).

Not covered: strict step-by-step decay of Theorem 1(b) for the triple-overlap parameter
range `1/2 < r < 1`, the unproved conservative estimate `ρ(T) ≤ (1 - (δ/L)^⌈N/2⌉)^{1/⌈N/2⌉}`
mentioned as a remark after Theorem 1, and higher-dimensional extensions.
-/

namespace OMA.S_arxiv_1912_10971_c2

noncomputable section

abbrev Trace (n : ℕ) := Fin (n + 2) × Bool → ℝ

abbrev TraceC (n : ℕ) := Fin (n + 2) × Bool → ℂ

def previous {n : ℕ} (i : Fin (n + 2)) : Fin (n + 2) :=
  ⟨i.val - 1, by omega⟩

def advance {n : ℕ} (r : ℝ) (v : Trace n) : Trace n := fun (i, second) =>
  if i.val = 0 then
    if second then (1 - r) * v (⟨1, by omega⟩, false) else 0
  else if h : i.val + 1 < n + 2 then
    if second then r * v (previous i, true) + (1 - r) * v (⟨i.val + 1, h⟩, false)
    else (1 - r) * v (previous i, true) + r * v (⟨i.val + 1, h⟩, false)
  else
    if second then 0 else (1 - r) * v (previous i, true)

def advanceC {n : ℕ} (r : ℝ) (v : TraceC n) : TraceC n := fun (i, second) =>
  if i.val = 0 then
    if second then ((1 - r : ℝ) : ℂ) * v (⟨1, by omega⟩, false) else 0
  else if h : i.val + 1 < n + 2 then
    if second then (r : ℂ) * v (previous i, true) + ((1 - r : ℝ) : ℂ) * v (⟨i.val + 1, h⟩, false)
    else ((1 - r : ℝ) : ℂ) * v (previous i, true) + (r : ℂ) * v (⟨i.val + 1, h⟩, false)
  else
    if second then 0 else ((1 - r : ℝ) : ℂ) * v (previous i, true)

def power {n : ℕ} (r : ℝ) (v : Trace n) : ℕ → Trace n
  | 0 => v
  | k + 1 => advance r (power r v k)

def ones (n : ℕ) : Trace n := fun _ => 1

theorem main :
    -- (0) Parent Theorem 1(a) first-contraction statement verbatim
    (∀ (n : ℕ) (r : ℝ), 0 < r → r < 1 → ∀ k : ℕ,
      let s := ‖power r (ones n) k‖
      IsGreatest {a : ℝ | ∃ v : Trace n, ‖v‖ ≤ 1 ∧ a = ‖power r v k‖} s ∧
      s ≤ 1 ∧ (s < 1 ↔ (n + 3) / 2 ≤ k)) ∧
    -- (1) Geometric decay and complex spectral radius bound for all 0 < r < 1
    (∀ (n : ℕ) (r : ℝ), 0 < r → r < 1 →
      let m := (n + 3) / 2
      let ρ0 := ‖power r (ones n) m‖
      ρ0 < 1 ∧
      (∀ k : ℕ, ‖power r (ones n) k‖ ≤ ρ0 ^ (k / m)) ∧
      Filter.Tendsto (fun k : ℕ => ‖power r (ones n) k‖) Filter.atTop (nhds 0) ∧
      (∀ (μ : ℂ) (v : TraceC n), v ≠ 0 → advanceC r v = μ • v → ‖μ‖ ^ m ≤ ρ0 ∧ ‖μ‖ < 1)) ∧
    -- (2) Lemma 2 - palindromic symmetry, bounds, and exact V^k support for all 0 < r < 1
    (∀ (n : ℕ) (r : ℝ), 0 < r → r < 1 → ∀ k : ℕ,
      (∀ (i : Fin (n + 2)) (b : Bool),
        power r (ones n) k (i, b) = power r (ones n) k (⟨n + 1 - i.val, by omega⟩, !b)) ∧
      (∀ (i : Fin (n + 2)) (b : Bool),
        0 ≤ power r (ones n) k (i, b) ∧ power r (ones n) k (i, b) ≤ 1) ∧
      (1 ≤ k → ∀ (i : Fin (n + 2)) (b : Bool),
        power r (ones n) k (i, b) < 1 ↔ i.val < k ∨ n + 2 - k ≤ i.val)) ∧
    -- (3) Corrected Lemmas 4-5 and Theorem 1(b) for the non-triple-overlap regime 0 < r <= 1/2
    (∀ (n : ℕ) (r : ℝ), 0 < r → r ≤ 1 / 2 →
      let fl := (n + 2) / 2
      let m := (n + 3) / 2
      (∀ k : ℕ, 1 ≤ k →
        (∀ i : Fin (n + 2), i.val < fl →
          power r (ones n) k (i, false) ≤ power r (ones n) k (i, true)) ∧
        (∀ (i : Fin (n + 2)) (h : i.val + 1 < fl), i.val < k →
          power r (ones n) k (i, false) < power r (ones n) k (⟨i.val + 1, by omega⟩, false) ∧
          power r (ones n) k (i, true) < power r (ones n) k (⟨i.val + 1, by omega⟩, true)) ∧
        (Odd (n + 2) → ∀ h : fl < n + 2,
          power r (ones n) k (⟨fl - 1, by omega⟩, false) ≤ power r (ones n) k (⟨fl, h⟩, false) ∧
          power r (ones n) k (⟨fl - 1, by omega⟩, true) ≤ power r (ones n) k (⟨fl, h⟩, true))) ∧
      (∀ k : ℕ, m ≤ k →
        (Even (n + 2) → ‖power r (ones n) (k + 1)‖ < ‖power r (ones n) k‖) ∧
        (Odd (n + 2) → ‖power r (ones n) (k + 2)‖ < ‖power r (ones n) k‖))) ∧
    -- (4) Witnesses documenting both slips in the auxiliary lemmas
    (power (19 / 20 : ℝ) (ones 2) 2 (⟨1, by omega⟩, true) <
        power (19 / 20 : ℝ) (ones 2) 2 (⟨1, by omega⟩, false) ∧
      power (1 / 3 : ℝ) (ones 1) 2 (⟨2, by omega⟩, false) =
        power (1 / 3 : ℝ) (ones 1) 2 (⟨1, by omega⟩, false)) := by
  sorry

end

end OMA.S_arxiv_1912_10971_c2
