import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R2
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R4.H1.R2.H1.R3 of step ComplexityTheory.P_ne_NP.R4.H1.R2.H1
-- Credit: @Zauberio

/-!
A weak uniform keyed length-compressing collision-resistant hash function (CRHF) yields a
weak uniform one-way function (`ComplexityTheory.P_ne_NP.R4.H1.R2.H1`):
given `h : List Bool → List Bool` with `(h z).length = z.length / 3`, define
`f z = [decide (z.length % 3 = 1), decide (z.length % 3 = 2)] ++ z.take (z.length / 3) ++ h z`.
The 2-bit length-mod-3 tag together with the key prefix ensures that any preimage `z'`
with `f z' = f z` has the exact same length `n`, key `s = z.take (n / 3)`, and digest
`h z' = h z`. Given a randomized inverter `invert (n, y, r)` with coin polynomial `coins`,
the uniform collision finder `coll (n, s, r_coll)` uses `coins_coll = X + coins` to sample
an independent message `x0 = r_coll.take (n - n / 3)` and inverter coins `r = r_coll.drop n`,
runs `z' := invert (n, f (s ++ x0), r)`, and outputs `x0 ++ z'.drop (n / 3)`.
Since at most `2^(2*(n/3))` inputs per coin string `r` can be fixed points of `invert (n, f ·, r)`,
any inverter failing with probability `< 1 / n^(d + 1)` yields a uniform collision finder
succeeding with probability `> 1 - 1 / n^d` for large `n`.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R3

open Turing

/-- Existence of a weak uniform keyed length-compressing collision-resistant hash function `h`
(key `s` of length `n / 3`, message `x` of length `n - n / 3`, digest of length `n / 3`)
against uniform probabilistic polynomial-time collision finders. -/
def H1 : Prop :=
  let enc := fun p : ℕ × List Bool × List Bool =>
    List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++ p.2.2.map some
  ∃ (h : List Bool → List Bool) (d : ℕ),
    Nonempty (TM2ComputableInPolyTime id id h) ∧
    (∀ z : List Bool, (h z).length = z.length / 3) ∧
    ∀ (coll : ℕ × List Bool × List Bool → List Bool) (coins : Polynomial ℕ),
      Nonempty (TM2ComputableInPolyTime enc id coll) →
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        (((Finset.univ.filter fun u : (Fin (n / 3) → Bool) × (Fin (coins.eval n) → Bool) =>
          let out := coll (n, List.ofFn u.1, List.ofFn u.2)
          let x1 := out.take (n - n / 3)
          let x2 := (out.drop (n - n / 3)).take (n - n / 3)
          x1.length = n - n / 3 ∧ x2.length = n - n / 3 ∧
          x1 ≠ x2 ∧ h (List.ofFn u.1 ++ x1) = h (List.ofFn u.1 ++ x2)).card : ℚ) /
          (2 : ℚ) ^ (n / 3 + coins.eval n)) ≤ 1 - 1 / (n : ℚ) ^ d

/-- Polynomial-time closure of the length-tagged, key-preserving wrapper `f` built from `h`. -/
def H2 : Prop :=
  ∀ h : List Bool → List Bool,
    Nonempty (TM2ComputableInPolyTime id id h) →
    Nonempty (TM2ComputableInPolyTime id id
      (fun z : List Bool =>
        [decide (z.length % 3 = 1), decide (z.length % 3 = 2)] ++ z.take (z.length / 3) ++ h z))

/-- Polynomial-time closure of the randomized collision finder constructed from `h` and an
inverter for the wrapped function `f`. -/
def H3 : Prop :=
  let enc := fun p : ℕ × List Bool × List Bool =>
    List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++ p.2.2.map some
  ∀ (h : List Bool → List Bool) (invert : ℕ × List Bool × List Bool → List Bool),
    Nonempty (TM2ComputableInPolyTime id id h) →
    Nonempty (TM2ComputableInPolyTime enc id invert) →
    Nonempty (TM2ComputableInPolyTime enc id
      (fun p : ℕ × List Bool × List Bool =>
        let n := p.1
        let s := p.2.1
        let x0 := p.2.2.take (n - n / 3)
        let r := p.2.2.drop n
        let z := s ++ x0
        let y := [decide (z.length % 3 = 1), decide (z.length % 3 = 2)] ++
          z.take (z.length / 3) ++ h z
        x0 ++ (invert (n, y, r)).drop (n / 3)))

/-- Randomized counting and measure-transfer bound: if the uniform collision finder built
from `invert` finds collisions on at most a `1 - 1 / n^d` fraction of `(s, r_coll)`, then
`invert` fails to invert `f` on at least a `1 / n^(d + 1)` fraction of `(x, r)` for large `n`. -/
def H4 : Prop :=
  ∀ (h : List Bool → List Bool),
    (∀ z : List Bool, (h z).length = z.length / 3) →
    ∀ (invert : ℕ × List Bool × List Bool → List Bool) (coins : Polynomial ℕ) (d : ℕ),
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        let f := fun z : List Bool =>
          [decide (z.length % 3 = 1), decide (z.length % 3 = 2)] ++ z.take (z.length / 3) ++ h z
        let coll := fun p : ℕ × List Bool × List Bool =>
          let x0 := p.2.2.take (p.1 - p.1 / 3)
          let r := p.2.2.drop p.1
          x0 ++ (invert (p.1, f (p.2.1 ++ x0), r)).drop (p.1 / 3)
        (((Finset.univ.filter fun u : (Fin (n / 3) → Bool) × (Fin ((Polynomial.X + coins).eval n) → Bool) =>
          let out := coll (n, List.ofFn u.1, List.ofFn u.2)
          let x1 := out.take (n - n / 3)
          let x2 := (out.drop (n - n / 3)).take (n - n / 3)
          x1.length = n - n / 3 ∧ x2.length = n - n / 3 ∧
          x1 ≠ x2 ∧ h (List.ofFn u.1 ++ x1) = h (List.ofFn u.1 ++ x2)).card : ℚ) /
          (2 : ℚ) ^ (n / 3 + (Polynomial.X + coins).eval n)) ≤ 1 - 1 / (n : ℚ) ^ d →
        1 / (n : ℚ) ^ (d + 1) ≤
          (((Finset.univ.filter fun z : (Fin n → Bool) × (Fin (coins.eval n) → Bool) =>
            let y := f (List.ofFn z.1)
            f (invert (n, y, List.ofFn z.2)) ≠ y).card : ℚ) /
            (2 : ℚ) ^ (n + coins.eval n))

theorem main : H1 → H2 → H3 → H4 → OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R2.H1 := by
  rintro ⟨h, d, hh, hlen, hcr⟩ hpoly_f hpoly_coll hbound
  let f : List Bool → List Bool := fun z =>
    [decide (z.length % 3 = 1), decide (z.length % 3 = 2)] ++ z.take (z.length / 3) ++ h z
  refine ⟨f, d + 1, hpoly_f h hh, fun invert coins hi => ?_⟩
  let coll : ℕ × List Bool × List Bool → List Bool := fun p =>
    let n := p.1
    let s := p.2.1
    let x0 := p.2.2.take (n - n / 3)
    let r := p.2.2.drop n
    let z := s ++ x0
    let y := [decide (z.length % 3 = 1), decide (z.length % 3 = 2)] ++
      z.take (z.length / 3) ++ h z
    x0 ++ (invert (n, y, r)).drop (n / 3)
  have hcoll : Nonempty (TM2ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool =>
        List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++ p.2.2.map some)
      id coll) := hpoly_coll h invert hh hi
  obtain ⟨N₁, hcr_le⟩ := hcr coll (Polynomial.X + coins) hcoll
  obtain ⟨N₂, h4_imp⟩ := hbound h hlen invert coins d
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  exact h4_imp n (le_trans (le_max_right _ _) hn) (hcr_le n (le_trans (le_max_left _ _) hn))

end OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R3
