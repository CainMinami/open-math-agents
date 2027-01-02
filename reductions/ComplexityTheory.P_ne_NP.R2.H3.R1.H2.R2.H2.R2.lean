import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R2
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R2.H3.R1.H2.R2.H2.R2 of step ComplexityTheory.P_ne_NP.R2.H3.R1.H2.R2.H2
-- Credit: @Zauberio

/-!
# Sharp Information-Theoretic Threshold Closure (`k ≤ 2`) via Shannon-Mux NAND Synthesis (`R2.H3.R1.H2.R2.H2.R2`)

Closes the entire sub-cubic regime **`k ≤ 2`** (covering constant-space `k = 0`, linear-space
`k = 1`, and quadratic-space `k = 2`, `(n + 1)^2 + 2` state bits) of
`ComplexityTheory.P_ne_NP.R2.H3.R1.H2.R2.H2` unconditionally, reducing the open streaming
collision problem cleanly to **`3 ≤ k`** (the exact exponent where the state budget `(n + 1)^k`
overtakes the `(r + 1) * n^3` NAND circuit budget):

* `H1`: Hard core — streaming collisions for super-quadratic state budgets (`3 ≤ k`).
* `H2`: Universal Shannon-multiplexer NAND circuit synthesis — every `2^r`-bit truth table
  (`1 ≤ r`) is realized by a NAND circuit bitstring of length `≤ 32 * 2^r * (r + 1)`
  (`4 * (2^r - 1)` NAND gates, 4 gates per internal mux node).
* `H3`: Bounded-length state pigeonhole — any map `f : (Fin (2^m) → Bool) → List Bool` whose
  outputs have length `≤ L` with `L + 1 ≤ 2^m` must have a collision `f t₁ = f t₂` (`t₁ ≠ t₂`).
* `H4`: Explicit parameter & budget choice — for every `N`, there exist `n ≥ N` and `r ≥ 1` with
  `r + r ≤ n`, `32 * 2^r ≤ 2^n`, `((n + 1)^2 + 2) + 1 ≤ 2^r`, and `32 * 2^r * (r + 1) ≤ (r + 1) * n^3`.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R2_H2_R2

open ComplexityTheory

private lemma budget_le_k2 (n k : ℕ) (hk : k ≤ 2) :
    (n + 1) ^ k + k ≤ (n + 1) ^ 2 + 2 := by
  have h1 : (n + 1) ^ k ≤ (n + 1) ^ 2 := Nat.pow_le_pow_right (by omega) hk
  omega

/-- Hard core: super-quadratic-space (`3 ≤ k`) streaming algorithms collide on two `2^r`-bit
strings where the first has a NAND circuit of length `≤ (r + 1) * n^3`. -/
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
    3 ≤ k → IsPolyTime init → IsPolyTime step →
    let scan := fun (n : ℕ) (t : List Bool) =>
      t.foldl (fun s b => step (s, b)) (init (List.replicate n false))
    (∀ n t, t.length ≤ 2 ^ n → (scan n t).length ≤ (n + 1) ^ k + k) →
    ∀ N : ℕ, ∃ n r : ℕ, N ≤ n ∧ r + r ≤ n ∧
      ∃ x y : List Bool, x.length = 2 ^ r ∧ y.length = 2 ^ r ∧ x ≠ y ∧
        (∃ c : List Bool, c.length ≤ (r + 1) * n ^ 3 ∧ ∀ a : List Bool, a.length = r →
          eval (c, a) = (x[a.foldl (fun j b => 2 * j + cond b 1 0) 0]?).getD false) ∧
        let pad := List.replicate (31 * 2 ^ r) false
        scan n (pad ++ x) = scan n (pad ++ y)

/-- Universal Shannon-multiplexer NAND circuit synthesis: every `2^r`-bit truth table (`1 ≤ r`)
has a NAND circuit bitstring of length `≤ 32 * 2^r * (r + 1)`. -/
def H2 : Prop :=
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
  ∀ (r : ℕ) (x : List Bool), 1 ≤ r → x.length = 2 ^ r →
    ∃ c : List Bool, c.length ≤ 32 * 2 ^ r * (r + 1) ∧
      ∀ a : List Bool, a.length = r →
        eval (c, a) = (x[a.foldl (fun j b => 2 * j + cond b 1 0) 0]?).getD false

/-- Bounded-length state pigeonhole: any function from `2^m`-bit tables into bitstrings of length
`≤ L` collides whenever `L + 1 ≤ 2^m`. -/
def H3 : Prop :=
  ∀ (L m : ℕ) (f : (Fin (2 ^ m) → Bool) → List Bool),
    L + 1 ≤ 2 ^ m → (∀ t, (f t).length ≤ L) →
    ∃ t₁ t₂ : Fin (2 ^ m) → Bool, t₁ ≠ t₂ ∧ f t₁ = f t₂

/-- Explicit parameter choice for closing `k ≤ 2`: guarantees both pigeonhole overflow over
`(n + 1)^2 + 2` state bits and Shannon-mux synthesis fit within `(r + 1) * n^3` bits. -/
def H4 : Prop :=
  ∀ N : ℕ, ∃ n r : ℕ,
    N ≤ n ∧ 1 ≤ r ∧ r + r ≤ n ∧ 32 * 2 ^ r ≤ 2 ^ n ∧
    ((n + 1) ^ 2 + 2) + 1 ≤ 2 ^ r ∧ 32 * 2 ^ r * (r + 1) ≤ (r + 1) * n ^ 3

theorem main : H1 → H2 → H3 → H4 → OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R2.H2 := by
  intro h1 h2 h3 h4
  dsimp only [OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R2.H2]
  intro init step k hinit hstep hbound N
  by_cases hk : 3 ≤ k
  · exact h1 init step k hk hinit hstep hbound N
  · have hk2 : k ≤ 2 := by omega
    obtain ⟨n, r, hnN, hr1, h2r, hpad_fit, hstate_fit, hcirc_fit⟩ := h4 N
    let scan := fun (m : ℕ) (t : List Bool) =>
      t.foldl (fun s b => step (s, b)) (init (List.replicate m false))
    let pad := List.replicate (31 * 2 ^ r) false
    let f : (Fin (2 ^ r) → Bool) → List Bool := fun t => scan n (pad ++ List.ofFn t)
    have hf_len : ∀ t : Fin (2 ^ r) → Bool, (f t).length ≤ (n + 1) ^ 2 + 2 := by
      intro t
      have htlen : (pad ++ List.ofFn t).length ≤ 2 ^ n := by
        simp only [pad, List.length_append, List.length_replicate, List.length_ofFn]
        omega
      exact le_trans (hbound n (pad ++ List.ofFn t) htlen) (budget_le_k2 n k hk2)
    obtain ⟨t₁, t₂, hne, hcol⟩ := h3 ((n + 1) ^ 2 + 2) r f hstate_fit hf_len
    have hxy_ne : List.ofFn t₁ ≠ List.ofFn t₂ := fun heq => hne (List.ofFn_injective heq)
    obtain ⟨c, hclen, hceval⟩ := h2 r (List.ofFn t₁) hr1 List.length_ofFn
    exact ⟨n, r, hnN, h2r, List.ofFn t₁, List.ofFn t₂,
      List.length_ofFn, List.length_ofFn, hxy_ne,
      ⟨c, le_trans hclen hcirc_fit, hceval⟩, hcol⟩

end OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R2_H2_R2
