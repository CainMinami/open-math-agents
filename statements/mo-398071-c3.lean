-- corrects: mo-398071-c2
import Mathlib

/-!
Source: https://mathoverflow.net/questions/398071

This edition fixes the omissions in `mo-398071-c2`.
The previous edition `mo-398071-c2` defined the `U(n)` Weyl character setup
(`Lattice`, `Weight`, `Laurent`, `shift`, `alternant`, `denom`) for all `n > 0`
and arbitrary integer weights, which we reuse here, but it only extracted
multiplicities as signed integer (`ℤ`) coefficients from `alternant (shift a) * s b`,
without establishing non-negativity, a Littlewood-Richardson-type combinatorial rule,
determinant-shift reduction to non-negative partitions, or properties adapted to the
special case `λ₁ ≥ ... ≥ λₙ ≥ 0 ≥ μ₁ ≥ ... ≥ μₙ`.

Here we state the full Littlewood-Richardson rule for `U(n)` with arbitrary integer
highest weights via `λ`-dominant Gelfand-Tsetlin patterns:
1. Existence and uniqueness of generalized Schur characters `s : Weight n → Laurent n`
   via Weyl's character formula, together with the Gelfand-Tsetlin character formula.
2. Positive (`ℕ`-valued) tensor-product decomposition `s λ * s μ = ∑ ν, c_{λ,μ}^ν • s ν`
   where `c_{λ,μ}^ν = lrMult hn λ μ ν` counts `λ`-dominant Gelfand-Tsetlin patterns of
   top row `μ` and weight `ν - λ`, with uniqueness over `ℤ`.
3. Determinant-shift invariance `c_{λ+p, μ+q}^{ν+p+q} = c_{λ,μ}^ν` reducing arbitrary
   integer weights to classical non-negative partitions.
4. Symmetry, contragredient duality `c_{λ,μ}^ν = c_{ν,μ*}^λ`, and for the special case
   `λ₁ ≥ ... ≥ λₙ ≥ 0 ≥ μ₁ ≥ ... ≥ μₙ`, exact componentwise bounds `μᵢ ≤ νᵢ ≤ λᵢ`,
   weight-sum conservation, and single-shift reduction to non-negative partitions.
-/

namespace OMA.S_mo_398071_c3

abbrev Lattice (n : ℕ) := Fin n → ℤ
abbrev Weight (n : ℕ) := {a : Lattice n // Antitone a}
abbrev Laurent (n : ℕ) := AddMonoidAlgebra ℤ (Lattice n)

variable {n : ℕ}

def shift (a : Weight n) : Lattice n := fun i => a.val i - (i.val : ℤ)

noncomputable def alternant (b : Lattice n) : Laurent n :=
  ∑ σ : Equiv.Perm (Fin n), AddMonoidAlgebra.single (b ∘ σ) (Equiv.Perm.sign σ : ℤ)

noncomputable def denom (n : ℕ) : Laurent n :=
  alternant (fun i : Fin n => -(i.val : ℤ))

/-- Shift a dominant weight by a constant integer `p` (tensoring with `det^p`). -/
def shiftWeight (a : Weight n) (p : ℤ) : Weight n :=
  ⟨fun i => a.val i + p, fun _ _ h => Int.add_le_add_right (a.property h) p⟩

/-- Contragredient (dual) dominant weight `(-a_{n-1}, ..., -a_0)` corresponding to `V_a*`. -/
def dualWeight (a : Weight n) : Weight n :=
  ⟨fun i => -a.val i.rev, fun _ _ h => Int.neg_le_neg (a.property (Fin.rev_le_rev.mpr h))⟩

/-- Gelfand-Tsetlin pattern of size `n > 0` with top row `μ`.
Row `k` (`0 ≤ k < n`) holds `k + 1` interlacing entries at `i ≤ k`, and `0` for `k < i`. -/
structure GTPattern (hn : 0 < n) (μ : Weight n) where
  entry : Fin n → Fin n → ℤ
  top : ∀ i : Fin n, entry ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ i = μ.val i
  interlace : ∀ (k : Fin n) (hk : k.val + 1 < n) (i : Fin n) (_hi : i.val ≤ k.val),
    entry k i ≤ entry ⟨k.val + 1, hk⟩ i ∧
    entry ⟨k.val + 1, hk⟩ ⟨i.val + 1, by omega⟩ ≤ entry k i
  zero_above : ∀ (k i : Fin n), k.val < i.val → entry k i = 0

/-- Weight of a Gelfand-Tsetlin pattern: successive differences of row sums. -/
def gtWeight {hn : 0 < n} {μ : Weight n} (x : GTPattern hn μ) : Lattice n :=
  fun k =>
    (∑ i : Fin n, x.entry k i) -
    if hk : 0 < k.val then ∑ i : Fin n, x.entry ⟨k.val - 1, by omega⟩ i else 0

/-- Partial sum `∑_{r < m} (x_{k, r} - x_{k-1, r})` in the Littlewood-Richardson inequalities. -/
def partialDiff {hn : 0 < n} {μ : Weight n} (x : GTPattern hn μ)
    (k : Fin n) (hk : 0 < k.val) (m : ℕ) (hm : m ≤ k.val) : ℤ :=
  ∑ r : Fin m, (x.entry k ⟨r.val, by omega⟩ - x.entry ⟨k.val - 1, by omega⟩ ⟨r.val, by omega⟩)

/-- A Gelfand-Tsetlin pattern `x` is `λ`-dominant (the Littlewood-Richardson lattice-word
condition in Gelfand-Tsetlin coordinates) if every prefix slack is non-negative. -/
def IsDominant {hn : 0 < n} {μ : Weight n} (lam : Weight n) (x : GTPattern hn μ) : Prop :=
  ∀ (k : Fin n) (hk : 0 < k.val) (i : Fin n) (hi : i.val < k.val),
    lam.val k + partialDiff x k hk (i.val + 1) (by omega) ≤
    lam.val ⟨k.val - 1, by omega⟩ +
      if h1 : 1 < k.val then
        partialDiff x ⟨k.val - 1, by omega⟩ (by dsimp; omega) i.val (by dsimp; omega)
      else 0

/-- Positive combinatorial Littlewood-Richardson multiplicity `c_{λ,μ}^ν` for `U(n)`:
the number of `λ`-dominant Gelfand-Tsetlin patterns of top row `μ` and weight `ν - λ`. -/
noncomputable def lrMult (hn : 0 < n) (lam mu nu : Weight n) : ℕ :=
  Nat.card {x : GTPattern hn mu // IsDominant lam x ∧ ∀ i : Fin n, lam.val i + gtWeight x i = nu.val i}

theorem main : ∀ (n : ℕ) (hn : 0 < n),
    (∀ μ : Weight n, Finite (GTPattern hn μ)) ∧
    ∃ s : Weight n → Laurent n,
      (∀ a, denom n * s a = alternant (shift a)) ∧
      (∀ t : Weight n → Laurent n, (∀ a, denom n * t a = alternant (shift a)) → t = s) ∧
      (∀ a, s a = ∑ᶠ x : GTPattern hn a, AddMonoidAlgebra.single (gtWeight x) (1 : ℤ)) ∧
      (∀ lam mu : Weight n, ∃ c : Weight n →₀ ℕ,
        s lam * s mu = c.sum (fun nu m => (m : ℤ) • s nu) ∧
        (∀ nu, c nu = lrMult hn lam mu nu) ∧
        (∀ d : Weight n →₀ ℤ, s lam * s mu = d.sum (fun nu m => m • s nu) →
          ∀ nu, d nu = (c nu : ℤ))) ∧
      (∀ lam mu nu : Weight n, ∀ p q : ℤ,
        lrMult hn (shiftWeight lam p) (shiftWeight mu q) (shiftWeight nu (p + q)) =
          lrMult hn lam mu nu) ∧
      (∀ lam mu nu : Weight n, lrMult hn lam mu nu = lrMult hn mu lam nu) ∧
      (∀ lam mu nu : Weight n, lrMult hn lam mu nu = lrMult hn nu (dualWeight mu) lam) ∧
      (∀ lam mu nu : Weight n,
        (∀ i, 0 ≤ lam.val i) → (∀ i, mu.val i ≤ 0) → 0 < lrMult hn lam mu nu →
          (∀ i, mu.val i ≤ nu.val i ∧ nu.val i ≤ lam.val i) ∧
          (∑ i, nu.val i = ∑ i, lam.val i + ∑ i, mu.val i) ∧
          (∀ i, 0 ≤ (shiftWeight mu (-mu.val ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩)).val i) ∧
          (∀ i, 0 ≤ (shiftWeight nu (-mu.val ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩)).val i) ∧
          lrMult hn lam mu nu =
            lrMult hn lam
              (shiftWeight mu (-mu.val ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩))
              (shiftWeight nu (-mu.val ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩))) := by
  sorry

end OMA.S_mo_398071_c3
