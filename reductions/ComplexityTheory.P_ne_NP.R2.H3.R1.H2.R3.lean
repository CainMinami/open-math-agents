import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R1
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R2.H3.R1.H2.R3 of step ComplexityTheory.P_ne_NP.R2.H3.R1.H2
-- Credit: @Zauberio

/-!
Natural-property / counting-distinguisher reduction for streaming MCSP
(`ComplexityTheory.P_ne_NP.R2.H3.R1.H2`):

Any uniform polynomial-time, polynomial-space single-pass streaming algorithm recognizing
`MCSP[(n+1)^4]` on `2^n`-bit truth tables must:
1. Accept the exact `2^n`-bit truth table of every NAND-circuit code of length `≤ (n+1)^4`, and
2. Accept at most `2^((n+1)^4 + 1)` truth tables in total (pure counting over all codes of length
   `≤ (n+1)^4`), which for every `n ≥ 18` is an exponentially small `≤ 2^(-2^(n-1))` fraction of
   all `2^(2^n)` truth tables.

Thus exact streaming `MCSP[(n+1)^4]` reduces to:
* `H1`: One-sided streaming natural-property / distinguisher lower bound (no uniform poly-time,
  bounded-space streaming algorithm accepts all `code.length ≤ (n+1)^4` truth tables while
  accepting at most a `2^(-2^(n-1))` fraction of `2^n`-bit truth tables for all `n ≥ 18`).
* `H2`: Big-endian `n`-bit binary address bijection (`addrOf` and `foldl` integer value).
* `H3`: Exact finite counting bound: any `Finset` of `2^n`-bit truth tables each computed by a
  code of length `≤ (n+1)^4` has cardinality at most `2^((n+1)^4 + 1)`.
* `H4`: Asymptotic sparsity threshold: for all `n ≥ 18`,
  `2^((n+1)^4 + 1) * 2^(2^(n-1)) ≤ 2^(2^n)`.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R3

open ComplexityTheory

/-- One-sided streaming natural-property / distinguisher lower bound:
no uniform poly-time, poly-space streaming algorithm accepts all truth tables of NAND codes
of length `≤ (n+1)^4` while having acceptance density `≤ 2^(-2^(n-1))` for all `n ≥ 18`. -/
def H1 : Prop :=
  let eval : (List Bool × List Bool) → Bool := fun input =>
    let bits := input.1
    let addr := input.2
    let w := 4 * (addr.length + 1)
    let read := fun start : ℕ =>
      ((bits.drop start).take w).foldl (fun j b => 2*j + cond b 1 0) 0
    let wires := (List.range (bits.length / (2*w))).foldl (fun (wires : List Bool) g =>
      let a := (wires[read (2*w*g)]?).getD false
      let b := (wires[read (2*w*g+w)]?).getD false
      wires ++ [!(a && b)]) (false :: true :: addr)
    if bits.length % (2*w) = 0 then wires.getLastD false else false
  let addrOf : ℕ → ℕ → List Bool := fun n idx =>
    List.ofFn (fun p : Fin n => idx.testBit (n - 1 - p.val))
  ¬ (∃ (init : List Bool → List Bool)
      (step : (List Bool × Bool) → List Bool) (out : List Bool → Bool) (k : ℕ),
      IsPolyTime init ∧ IsPolyTime step ∧ IsPolyTime out ∧
      (∀ (n : ℕ) (initialBits : List Bool), initialBits.length ≤ 2 ^ n →
        (initialBits.foldl (fun s b => step (s, b)) (init (List.replicate n false))).length ≤
          (n + 1) ^ k + k) ∧
      ∀ n : ℕ, 18 ≤ n →
        (∀ code : List Bool, code.length ≤ (n + 1) ^ 4 →
          out ((List.ofFn (fun idx : Fin (2 ^ n) => eval (code, addrOf n idx.val))).foldl
            (fun s b => step (s, b)) (init (List.replicate n false))) = true) ∧
        (Finset.univ.filter (fun t : Fin (2 ^ n) → Bool =>
          out ((List.ofFn t).foldl (fun s b => step (s, b))
            (init (List.replicate n false))) = true)).card *
            2 ^ (2 ^ (n - 1)) ≤ 2 ^ (2 ^ n))

/-- Big-endian `n`-bit binary address bijection between `List Bool` of length `n` and `Fin (2 ^ n)`. -/
def H2 : Prop :=
  let addrOf : ℕ → ℕ → List Bool := fun n idx =>
    List.ofFn (fun p : Fin n => idx.testBit (n - 1 - p.val))
  let valOf : List Bool → ℕ := fun addr =>
    addr.foldl (fun j b => 2 * j + cond b 1 0) 0
  (∀ (n : ℕ) (addr : List Bool), addr.length = n → valOf addr < 2 ^ n) ∧
  (∀ (n : ℕ) (addr : List Bool), addr.length = n → addrOf n (valOf addr) = addr) ∧
  (∀ (n idx : ℕ), idx < 2 ^ n → valOf (addrOf n idx) = idx)

/-- Counting bound: any `Finset` of `2^n`-bit truth tables computable by codes of length
`≤ (n+1)^4` has cardinality at most `2^((n+1)^4 + 1)`. -/
def H3 : Prop :=
  let eval : (List Bool × List Bool) → Bool := fun input =>
    let bits := input.1
    let addr := input.2
    let w := 4 * (addr.length + 1)
    let read := fun start : ℕ =>
      ((bits.drop start).take w).foldl (fun j b => 2*j + cond b 1 0) 0
    let wires := (List.range (bits.length / (2*w))).foldl (fun (wires : List Bool) g =>
      let a := (wires[read (2*w*g)]?).getD false
      let b := (wires[read (2*w*g+w)]?).getD false
      wires ++ [!(a && b)]) (false :: true :: addr)
    if bits.length % (2*w) = 0 then wires.getLastD false else false
  let addrOf : ℕ → ℕ → List Bool := fun n idx =>
    List.ofFn (fun p : Fin n => idx.testBit (n - 1 - p.val))
  ∀ (n : ℕ) (S : Finset (Fin (2 ^ n) → Bool)),
    (∀ t ∈ S, ∃ code : List Bool, code.length ≤ (n + 1) ^ 4 ∧
      ∀ idx : Fin (2 ^ n), eval (code, addrOf n idx.val) = t idx) →
    S.card ≤ 2 ^ ((n + 1) ^ 4 + 1)

/-- Asymptotic exponential sparsity threshold: for all `n ≥ 18`, the total count of codes of
length `≤ (n+1)^4` is at most a `2^(-2^(n-1))` fraction of `2^(2^n)`. -/
def H4 : Prop :=
  ∀ n : ℕ, 18 ≤ n →
    2 ^ ((n + 1) ^ 4 + 1) * 2 ^ (2 ^ (n - 1)) ≤ 2 ^ (2 ^ n)

theorem main : H1 → H2 → H3 → H4 → OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R1.H2 := by
  intro h1 h2 h3 h4 hdec
  rcases h2 with ⟨hval_lt, haddr_val, hval_addr⟩
  rcases hdec with ⟨init, step, out, k, hinit, hstep, hout, hspace, hcorr⟩
  apply h1
  refine ⟨init, step, out, k, hinit, hstep, hout, hspace, ?_⟩
  intro n hn
  constructor
  · intro code hcode
    let t : Fin (2 ^ n) → Bool := fun idx =>
      (let bits := code
       let addr := List.ofFn (fun p : Fin n => idx.val.testBit (n - 1 - p.val))
       let w := 4 * (addr.length + 1)
       let read := fun start : ℕ =>
         ((bits.drop start).take w).foldl (fun j b => 2*j + cond b 1 0) 0
       let wires := (List.range (bits.length / (2*w))).foldl (fun (wires : List Bool) g =>
         let a := (wires[read (2*w*g)]?).getD false
         let b := (wires[read (2*w*g+w)]?).getD false
         wires ++ [!(a && b)]) (false :: true :: addr)
       if bits.length % (2*w) = 0 then wires.getLastD false else false)
    have hlen : (List.ofFn t).length = 2 ^ n := List.length_ofFn
    refine (hcorr n (List.ofFn t) hlen).mpr ⟨code, hcode, ?_⟩
    intro addr haddr
    have hlt : addr.foldl (fun j b => 2 * j + cond b 1 0) 0 < 2 ^ n :=
      hval_lt n addr haddr
    have hget : ((List.ofFn t)[addr.foldl (fun j b => 2 * j + cond b 1 0) 0]?).getD false =
        t ⟨addr.foldl (fun j b => 2 * j + cond b 1 0) 0, hlt⟩ := by
      rw [List.getElem?_eq_getElem (by rw [hlen]; exact hlt)]
      simp
    rw [hget]
    have hback : List.ofFn (fun p : Fin n =>
        (addr.foldl (fun j b => 2 * j + cond b 1 0) 0).testBit (n - 1 - p.val)) = addr :=
      haddr_val n addr haddr
    dsimp only [t]
    rw [hback]
  · let S : Finset (Fin (2 ^ n) → Bool) :=
      Finset.univ.filter (fun t : Fin (2 ^ n) → Bool =>
        out ((List.ofFn t).foldl (fun s b => step (s, b))
          (init (List.replicate n false))) = true)
    have hcard : S.card ≤ 2 ^ ((n + 1) ^ 4 + 1) := by
      apply h3 n S
      intro t ht
      have hacc : out ((List.ofFn t).foldl (fun s b => step (s, b))
          (init (List.replicate n false))) = true :=
        (Finset.mem_filter.mp ht).2
      rcases (hcorr n (List.ofFn t) List.length_ofFn).mp hacc with ⟨code, hcode, hmatch⟩
      refine ⟨code, hcode, ?_⟩
      intro idx
      let addr := List.ofFn (fun p : Fin n => idx.val.testBit (n - 1 - p.val))
      have haddr_len : addr.length = n := List.length_ofFn
      have heq := hmatch addr haddr_len
      have hv : addr.foldl (fun j b => 2 * j + cond b 1 0) 0 = idx.val :=
        hval_addr n idx.val idx.isLt
      rw [hv, List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact idx.isLt)] at heq
      simpa [addr] using heq
    exact (Nat.mul_le_mul_right (2 ^ (2 ^ (n - 1))) hcard).trans (h4 n hn)

end OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R3
