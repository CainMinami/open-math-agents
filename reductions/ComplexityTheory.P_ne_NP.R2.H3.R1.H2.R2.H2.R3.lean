import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R2
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R2.H3.R1.H2.R2.H2.R3 of step ComplexityTheory.P_ne_NP.R2.H3.R1.H2.R2.H2
-- Credit: @Zauberio

/-!
# Streaming-to-Compression Reduction (`R2.H3.R1.H2.R2.H2.R3`)

Eliminates the streaming architecture (`init`, `step`, `foldl`, and the `31 * 2^r` zero-padding
prefix) from `ComplexityTheory.P_ne_NP.R2.H3.R1.H2.R2.H2`, reducing it to a clean non-streaming
collision principle for arbitrary polynomial-time compressing functions
`H : List Bool × List Bool → List Bool`:

Given any streaming pair `(init, step)` with space exponent `k`, define the clipped zero-padded
scan:
  `clippedPadScan init step k (u, x) :=`
    `let B := (u.length + 1)^k + k`
    `(List.replicate (31 * x.length) false ++ x).foldl (fun s b => (step (s, b)).take B) ((init u).take B)`

* `H1`: Hard core — every `IsPolyTime` compressing map `H : List Bool × List Bool → List Bool`
  whose outputs satisfy `(H (u, x)).length ≤ (u.length + 1)^k + k` admits, for every `N`,
  parameters `n ≥ N` and `r` (`r + r ≤ n`) and distinct `2^r`-bit strings `x ≠ y` (with `x`
  having a NAND circuit of length `≤ (r + 1) * n^3`) colliding under `H (List.replicate n false, ·)`.
* `H2`: Polynomial-time (`TM2`) closure — `clippedPadScan init step k` is `IsPolyTime` whenever
  `init` and `step` are `IsPolyTime`.
* `H3`: Exact output-length bound & no-clipping invariance — `(clippedPadScan init step k (u, x)).length ≤ (u.length + 1)^k + k`
  unconditionally, and whenever `10 ≤ n`, `r + r ≤ n`, `x.length = 2^r`, and `scan` stays within
  `(n + 1)^k + k` bits on all prefixes of length `≤ 2^n`, clipping never triggers so
  `clippedPadScan init step k (List.replicate n false, x) = scan n (List.replicate (31 * 2^r) false ++ x)`.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R2_H2_R3

open ComplexityTheory

/-- Hard core: every polynomial-time compressing function `H : List Bool × List Bool → List Bool`
with output length `≤ (u.length + 1)^k + k` collides on two distinct `2^r`-bit strings `x ≠ y`
where `x` has a NAND circuit of length `≤ (r + 1) * n^3`. -/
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
  ∀ (H : List Bool × List Bool → List Bool) (k : ℕ),
    IsPolyTime H →
    (∀ u x : List Bool, (H (u, x)).length ≤ (u.length + 1) ^ k + k) →
    ∀ N : ℕ, ∃ n r : ℕ, N ≤ n ∧ r + r ≤ n ∧
      ∃ x y : List Bool, x.length = 2 ^ r ∧ y.length = 2 ^ r ∧ x ≠ y ∧
        (∃ c : List Bool, c.length ≤ (r + 1) * n ^ 3 ∧ ∀ a : List Bool, a.length = r →
          eval (c, a) = (x[a.foldl (fun j b => 2 * j + cond b 1 0) 0]?).getD false) ∧
        H (List.replicate n false, x) = H (List.replicate n false, y)

/-- Polynomial-time closure of the clipped zero-padded streaming simulation. -/
def H2 : Prop :=
  ∀ (init : List Bool → List Bool) (step : List Bool × Bool → List Bool) (k : ℕ),
    IsPolyTime init → IsPolyTime step →
    IsPolyTime (fun p : List Bool × List Bool =>
      let B := (p.1.length + 1) ^ k + k
      (List.replicate (31 * p.2.length) false ++ p.2).foldl
        (fun s b => (step (s, b)).take B) ((init p.1).take B))

/-- Output length bound and exact no-clipping invariance for `n ≥ 10` and `r + r ≤ n`. -/
def H3 : Prop :=
  ∀ (init : List Bool → List Bool) (step : List Bool × Bool → List Bool) (k : ℕ),
    (∀ u x : List Bool,
      let B := (u.length + 1) ^ k + k
      ((List.replicate (31 * x.length) false ++ x).foldl
        (fun s b => (step (s, b)).take B) ((init u).take B)).length ≤ B) ∧
    ((∀ n (t : List Bool), t.length ≤ 2 ^ n →
        (t.foldl (fun s b => step (s, b)) (init (List.replicate n false))).length ≤ (n + 1) ^ k + k) →
      ∀ n r : ℕ, 10 ≤ n → r + r ≤ n → ∀ x : List Bool, x.length = 2 ^ r →
        let B := ((List.replicate n false).length + 1) ^ k + k
        (List.replicate (31 * x.length) false ++ x).foldl
          (fun s b => (step (s, b)).take B) ((init (List.replicate n false)).take B) =
        (List.replicate (31 * 2 ^ r) false ++ x).foldl
          (fun s b => step (s, b)) (init (List.replicate n false)))

theorem main : H1 → H2 → H3 → OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R2.H2 := by
  intro h1 h2 h3
  dsimp only [OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R2.H2]
  intro init step k hinit hstep hbound N
  let H : List Bool × List Bool → List Bool := fun p =>
    let B := (p.1.length + 1) ^ k + k
    (List.replicate (31 * p.2.length) false ++ p.2).foldl
      (fun s b => (step (s, b)).take B) ((init p.1).take B)
  have hH_poly : IsPolyTime H := h2 init step k hinit hstep
  obtain ⟨hH_len, hH_eq⟩ := h3 init step k
  obtain ⟨n, r, hn, h2r, x, y, hx, hy, hxy, heasy, hcol⟩ :=
    h1 H k hH_poly hH_len (max N 10)
  have hnN : N ≤ n := le_trans (le_max_left N 10) hn
  have hn10 : 10 ≤ n := le_trans (le_max_right N 10) hn
  have hscan_x := hH_eq hbound n r hn10 h2r x hx
  have hscan_y := hH_eq hbound n r hn10 h2r y hy
  refine ⟨n, r, hnN, h2r, x, y, hx, hy, hxy, heasy, ?_⟩
  exact hscan_x.symm.trans (hcol.trans hscan_y)

end OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R2_H2_R3
