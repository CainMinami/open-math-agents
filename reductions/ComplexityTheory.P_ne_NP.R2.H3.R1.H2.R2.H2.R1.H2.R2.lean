import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R2_H2_R1
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R2.H3.R1.H2.R2.H2.R1.H2.R2 of step ComplexityTheory.P_ne_NP.R2.H3.R1.H2.R2.H2.R1.H2
-- Credit: @Zauberio

/-!
# Heavy-Fiber Half-Dimension (`r = n / 2`) Streaming Collision Reduction (`R2.H3.R1.H2.R2.H2.R1.H2.R2`)

Reduces super-linear-space (`2 ≤ k`) streaming collision finding (`R2.H3.R1.H2.R2.H2.R1.H2`) to:
- `H1`: Heavy-fiber conjecture at maximal address width `r = n / 2`: every uniform poly-time,
  `(n + 1)^k + k`-space streaming scanner (`2 ≤ k`) maps some small-circuit `2^(n / 2)`-bit string
  `x` into a state fiber of cardinality at least `2^(2^(n / 2 - 1))`.
- `H2`: Heavy-fiber distinct-element extraction lemma: for `r ≥ 2`, any `Finset` of `2^r`-bit
  strings of cardinality `≥ 2^(2^(r - 1))` contains an element whose `List.ofFn` differs from `x`.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R2_H2_R1_H2_R2

open ComplexityTheory

/-- Heavy-fiber conjecture at `r = n / 2`: every super-linear-space (`2 ≤ k`) streaming scanner
maps some small-circuit `2^(n / 2)`-bit string `x` into a state fiber of cardinality at least
`2^(2^(n / 2 - 1))`. -/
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
  ∀ (init : List Bool → List Bool) (step : List Bool × Bool → List Bool) (k : ℕ),
    2 ≤ k → IsPolyTime init → IsPolyTime step →
    let scan := fun (n : ℕ) (t : List Bool) =>
      t.foldl (fun s b => step (s, b)) (init (List.replicate n false))
    (∀ n t, t.length ≤ 2 ^ n → (scan n t).length ≤ (n + 1) ^ k + k) →
    ∀ N : ℕ, ∃ n : ℕ, max N 4 ≤ n ∧
      let r := n / 2
      ∃ x : List Bool, x.length = 2 ^ r ∧
        (∃ c : List Bool, c.length ≤ (r + 1) * n ^ 3 ∧ ∀ a : List Bool, a.length = r →
          eval (c, a) = (x[a.foldl (fun j b => 2 * j + cond b 1 0) 0]?).getD false) ∧
        let pad := List.replicate (31 * 2 ^ r) false
        2 ^ (2 ^ (r - 1)) ≤
          (Finset.univ.filter fun y : Fin (2 ^ r) → Bool =>
            scan n (pad ++ List.ofFn y) = scan n (pad ++ x)).card

/-- Heavy-fiber distinct-element extraction: for `2 ≤ r`, any set `S` of `2^r`-bit strings of size
`≥ 2^(2^(r - 1))` contains some `y ∈ S` with `List.ofFn y ≠ x`. -/
def H2 : Prop :=
  ∀ (r : ℕ) (S : Finset (Fin (2 ^ r) → Bool)) (x : List Bool),
    2 ≤ r → 2 ^ (2 ^ (r - 1)) ≤ S.card → ∃ y ∈ S, List.ofFn y ≠ x

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R2_H2_R1.H2 := by
  intro hHeavy hExtract
  dsimp only [OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R2_H2_R1.H2]
  intro init step k hk hinit hstep hbound N
  obtain ⟨n, hn, x, hxlen, hcirc, hcard⟩ := hHeavy init step k hk hinit hstep hbound N
  set r := n / 2
  have hnN : N ≤ n := le_trans (le_max_left N 4) hn
  have hr2 : 2 ≤ r := by
    have : 4 ≤ n := le_trans (le_max_right N 4) hn
    omega
  have hrr : r + r ≤ n := by omega
  obtain ⟨y, hy, hne⟩ := hExtract r _ x hr2 hcard
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
  exact ⟨n, r, hnN, hrr, x, List.ofFn y, hxlen, List.length_ofFn, hne.symm, hcirc, hy.symm⟩

end OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R2_H2_R1_H2_R2
