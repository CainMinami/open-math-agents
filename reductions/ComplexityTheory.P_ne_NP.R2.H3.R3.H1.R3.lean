import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R3
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R2.H3.R3.H1.R3 of step ComplexityTheory.P_ne_NP.R2.H3.R3.H1
-- Credit: @Zauberio

/-!
Zero-overhead Schaefer reduction from Padded Dense NAE-3-SAT to Padded Dense 3-SAT
(`ComplexityTheory.P_ne_NP.R2.H3.R3.H1`):

For `k = t^4` variables and `M = 2 * k`, a dense 3-clause mask has length `M^3`, where entry
`(i * M + j) * M + l` encodes the clause `(lit i ∨ lit j ∨ lit l)`.
Flipping every literal `x ↦ neg(x)` (swapping adjacent polarities `2v ↔ 2v + 1`) across all
three coordinates is realized by three consecutive block-swaps of block sizes `1`, `M`, and `M^2`:
  `negMask = swapBlocks (M * M) (swapBlocks M (swapBlocks 1 mask))`
and taking the bitwise OR `symMask = zipWith (· || ·) mask negMask` yields a 3-SAT mask of the
exact same variable count `t^4` and length `(2 * t^4)^3` whose satisfying assignments are
precisely the NAE-3-SAT satisfying assignments of `mask`.

The reduction splits into four independent obligations:
* `H1`: Hard core — no polynomial-time procedure decides padded dense NAE-3-SAT on `t^4` variables
  with unary pad `2^(4*t^3 + 12)`.
* `H2`: Polynomial-time (`TM2`) closure under the `symInput` mask-symmetrizing preprocessor.
* `H3`: Exact length preservation and coordinatewise formula for `swapBlocks` and `symMask`.
* `H4`: Exact semantic equivalence between symmetrized dense 3-SAT and dense NAE-3-SAT.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R3_H1_R3

open ComplexityTheory

/-- Hard core: no ordinary polynomial-time procedure decides padded dense NAE-3-SAT on `t^4`
variables with unary pad `2^(4*t^3 + 12)`. -/
def H1 : Prop :=
  let naeSat := fun (k : Nat) (mask : List Bool) =>
    ∃ w : Nat → Bool, ∀ i j l : Fin (2 * k),
      (mask[(i.val * (2 * k) + j.val) * (2 * k) + l.val]?).getD false = true →
      (((w (i.val / 2) ^^ decide (i.val % 2 = 1)) ||
        (w (j.val / 2) ^^ decide (j.val % 2 = 1)) ||
        (w (l.val / 2) ^^ decide (l.val % 2 = 1))) = true) ∧
      ((!(w (i.val / 2) ^^ decide (i.val % 2 = 1)) ||
        !(w (j.val / 2) ^^ decide (j.val % 2 = 1)) ||
        !(w (l.val / 2) ^^ decide (l.val % 2 = 1))) = true)
  ¬ ∃ test : ((List Bool × List Bool) × List Bool) → Bool, IsPolyTime test ∧
    ∀ t : Nat, 0 < t → ∀ mask : List Bool, mask.length = (2 * t ^ 4) ^ 3 →
      (test ((List.replicate t false, List.replicate (2 ^ (4 * t ^ 3 + 12)) false), mask) = true ↔
        naeSat (t ^ 4) mask)

/-- Polynomial-time closure under the mask-symmetrizing preprocessor `symInput`. -/
def H2 : Prop :=
  let swapBlocks : ℕ → List Bool → List Bool := fun B xs =>
    ((fun st : List Bool × List Bool =>
      if st.1.isEmpty then st
      else
        let c1 := st.1.take B
        let r1 := st.1.drop B
        let c2 := r1.take B
        let r2 := r1.drop B
        (r2, st.2 ++ c2 ++ c1))^[xs.length] (xs, [])).2
  let symMask : ℕ → List Bool → List Bool := fun t mask =>
    let M := 2 * t ^ 4
    let neg := swapBlocks (M * M) (swapBlocks M (swapBlocks 1 mask))
    List.zipWith (· || ·) mask neg
  ∀ test : ((List Bool × List Bool) × List Bool) → Bool, IsPolyTime test →
    IsPolyTime (fun p : ((List Bool × List Bool) × List Bool) =>
      test (p.1, symMask p.1.1.length p.2))

/-- Exact length preservation and coordinatewise negation-OR formula for `symMask`. -/
def H3 : Prop :=
  let swapBlocks : ℕ → List Bool → List Bool := fun B xs =>
    ((fun st : List Bool × List Bool =>
      if st.1.isEmpty then st
      else
        let c1 := st.1.take B
        let r1 := st.1.drop B
        let c2 := r1.take B
        let r2 := r1.drop B
        (r2, st.2 ++ c2 ++ c1))^[xs.length] (xs, [])).2
  let symMask : ℕ → List Bool → List Bool := fun t mask =>
    let M := 2 * t ^ 4
    let neg := swapBlocks (M * M) (swapBlocks M (swapBlocks 1 mask))
    List.zipWith (· || ·) mask neg
  let negLit : ℕ → ℕ := fun x => if x % 2 = 0 then x + 1 else x - 1
  ∀ t : Nat, 0 < t → ∀ mask : List Bool, mask.length = (2 * t ^ 4) ^ 3 →
    (symMask t mask).length = (2 * t ^ 4) ^ 3 ∧
    ∀ i j l : Fin (2 * t ^ 4),
      let M := 2 * t ^ 4
      ((symMask t mask)[(i.val * M + j.val) * M + l.val]?).getD false =
        ((mask[(i.val * M + j.val) * M + l.val]?).getD false ||
         (mask[(negLit i.val * M + negLit j.val) * M + negLit l.val]?).getD false)

/-- Semantic equivalence: a symmetrized 3-SAT mask is satisfiable iff the original mask is
NAE-3-SAT satisfiable. -/
def H4 : Prop :=
  let sat := fun (k : Nat) (mask : List Bool) =>
    ∃ w : Nat → Bool, ∀ i j l : Fin (2 * k),
      (mask[(i.val * (2 * k) + j.val) * (2 * k) + l.val]?).getD false = true →
      ((w (i.val / 2) ^^ decide (i.val % 2 = 1)) ||
       (w (j.val / 2) ^^ decide (j.val % 2 = 1)) ||
       (w (l.val / 2) ^^ decide (l.val % 2 = 1))) = true
  let naeSat := fun (k : Nat) (mask : List Bool) =>
    ∃ w : Nat → Bool, ∀ i j l : Fin (2 * k),
      (mask[(i.val * (2 * k) + j.val) * (2 * k) + l.val]?).getD false = true →
      (((w (i.val / 2) ^^ decide (i.val % 2 = 1)) ||
        (w (j.val / 2) ^^ decide (j.val % 2 = 1)) ||
        (w (l.val / 2) ^^ decide (l.val % 2 = 1))) = true) ∧
      ((!(w (i.val / 2) ^^ decide (i.val % 2 = 1)) ||
        !(w (j.val / 2) ^^ decide (j.val % 2 = 1)) ||
        !(w (l.val / 2) ^^ decide (l.val % 2 = 1))) = true)
  let negLit : ℕ → ℕ := fun x => if x % 2 = 0 then x + 1 else x - 1
  ∀ (k : Nat) (mask sym : List Bool),
    (∀ i j l : Fin (2 * k),
      let M := 2 * k
      (sym[(i.val * M + j.val) * M + l.val]?).getD false =
        ((mask[(i.val * M + j.val) * M + l.val]?).getD false ||
         (mask[(negLit i.val * M + negLit j.val) * M + negLit l.val]?).getD false)) →
    (sat k sym ↔ naeSat k mask)

theorem main : H1 → H2 → H3 → H4 → OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R3.H1 := by
  intro h1 h2 h3 h4 hsat
  rcases hsat with ⟨test, htest, hcorr⟩
  let swapBlocks : ℕ → List Bool → List Bool := fun B xs =>
    ((fun st : List Bool × List Bool =>
      if st.1.isEmpty then st
      else
        let c1 := st.1.take B
        let r1 := st.1.drop B
        let c2 := r1.take B
        let r2 := r1.drop B
        (r2, st.2 ++ c2 ++ c1))^[xs.length] (xs, [])).2
  let symMask : ℕ → List Bool → List Bool := fun t mask =>
    let M := 2 * t ^ 4
    let neg := swapBlocks (M * M) (swapBlocks M (swapBlocks 1 mask))
    List.zipWith (· || ·) mask neg
  apply h1
  refine ⟨fun p => test (p.1, symMask p.1.1.length p.2), h2 test htest, ?_⟩
  intro t ht mask hmask
  obtain ⟨hlen, hcoord⟩ := h3 t ht mask hmask
  have hrep : (List.replicate t false).length = t := List.length_replicate
  dsimp only
  rw [hrep]
  exact (hcorr t ht (symMask t mask) hlen).trans (h4 (t ^ 4) mask (symMask t mask) hcoord)

end OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R3_H1_R3
