import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R1
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R2.H3.R1.H2.R1.H2.R2 of step ComplexityTheory.P_ne_NP.R2.H3.R1.H2.R1.H2
-- Credit: @Zauberio

/-!
# Layered-Circuit Streaming Natural-Property / Counting-Distinguisher Reduction (`R2.H3.R1.H2.R1.H2.R2`)

Unlike `R1` (which unrolls the layered scanner into a single exponential-size `2^(2n)`-gate
circuit), this reduction preserves the polynomial-width (`m = 2 * budget n k + 1`) layered
`MultiCircuit` streaming architecture and relaxes exact `MCSP[(n + 1)^4]` recognition to an
asymmetric natural-property / counting-distinguisher lower bound:

* `H1`: Hard core — no polynomial-width, polynomial-gate-count layered `MultiCircuit` scanner
  `(start, upd, read)` can, for all `n ≥ 18`, accept every `2^n`-bit truth table computable by
  a NAND circuit of length `≤ (n + 1)^4` while having total acceptance count at most
  `2^(2^n) / 2^(2^(n - 1))` (an exponentially sparse `2^(-2^(n - 1))` fraction of all truth
  tables).
* `H2`: Big-endian binary address bijection between `n`-bit `List Bool` addresses and
  `{idx : ℕ | idx < 2^n}`.
* `H3`: Short-code cardinality bound — any set `S : Finset (Fin (2^n) → Bool)` of truth tables
  realizable by NAND codes of length `≤ (n + 1)^4` satisfies `S.card ≤ 2^((n + 1)^4 + 1)`.
* `H4`: Explicit asymptotic sparsity threshold `2^((n + 1)^4 + 1) * 2^(2^(n - 1)) ≤ 2^(2^n)`
  for all `n ≥ 18`.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R1_H2_R2

open ComplexityTheory Finset

/-- Hard core: no polynomial-width, polynomial-gate-count layered `MultiCircuit` scanner can
accept all `MCSP[(n + 1)^4]` truth tables for `n ≥ 18` while accepting at most a `2^(-2^(n - 1))`
fraction of all `2^n`-bit truth tables. -/
def H1 : Prop :=
  let MultiCircuit := List ((Bool → Bool → Bool) × ℕ × ℕ) × List ℕ
  let valid := fun (n : ℕ) (c : MultiCircuit) =>
    (∀ output ∈ c.2, output < n + c.1.length) ∧
    ∀ i (hi : i < c.1.length),
      let g := c.1[i]
      g.2.1 < n + i ∧ g.2.2 < n + i
  let run := fun (c : MultiCircuit) (x : List Bool) =>
    let wires := c.1.foldl (fun w g =>
      w ++ [g.1 (w[g.2.1]?.getD false) (w[g.2.2]?.getD false)]) x
    c.2.map (fun i => wires[i]?.getD false)
  let budget := fun (n k : ℕ) => (n + 1) ^ k + k
  let eval := fun (input : List Bool × List Bool) =>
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
  ¬ (∃ k d : ℕ, ∀ n : ℕ, 18 ≤ n → ∃ start : List Bool, ∃ upd read : MultiCircuit,
    let m := 2 * budget n k + 1
    start.length = m ∧ valid (m + 1) upd ∧ upd.2.length = m ∧ upd.1.length ≤ budget n d ∧
    valid m read ∧ read.2.length = 1 ∧ read.1.length ≤ budget n d ∧
    (∀ table : List Bool, table.length = 2 ^ n →
      (∃ code : List Bool, code.length ≤ (n + 1) ^ 4 ∧
        ∀ addr : List Bool, addr.length = n →
          eval (code, addr) = table[addr.foldl (fun j b => 2 * j + cond b 1 0) 0]?.getD false) →
      run read (table.foldl (fun s b => run upd (s ++ [b])) start) = [true]) ∧
    (Finset.univ.filter fun t : Fin (2 ^ n) → Bool =>
      run read ((List.ofFn t).foldl (fun s b => run upd (s ++ [b])) start) = [true]).card *
        2 ^ (2 ^ (n - 1)) ≤ 2 ^ (2 ^ n))

/-- Big-endian binary address bijection between `n`-bit `List Bool` and `{idx | idx < 2 ^ n}`. -/
def H2 : Prop :=
  let addrOf : ℕ → ℕ → List Bool := fun n idx =>
    List.ofFn (fun p : Fin n => idx.testBit (n - 1 - p.val))
  let valOf : List Bool → ℕ := fun addr =>
    addr.foldl (fun j b => 2 * j + cond b 1 0) 0
  (∀ n (addr : List Bool), addr.length = n → valOf addr < 2 ^ n) ∧
  (∀ n (addr : List Bool), addr.length = n → addrOf n (valOf addr) = addr) ∧
  (∀ n idx, idx < 2 ^ n → valOf (addrOf n idx) = idx)

/-- Counting bound: at most `2 ^ ((n + 1) ^ 4 + 1)` truth tables on `Fin (2 ^ n)` are realizable
by NAND-circuit codes of length `≤ (n + 1) ^ 4`. -/
def H3 : Prop :=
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
  let addrOf : ℕ → ℕ → List Bool := fun n idx =>
    List.ofFn (fun p : Fin n => idx.testBit (n - 1 - p.val))
  ∀ (n : ℕ) (S : Finset (Fin (2 ^ n) → Bool)),
    (∀ t ∈ S, ∃ code : List Bool, code.length ≤ (n + 1) ^ 4 ∧
      ∀ idx : Fin (2 ^ n), eval (code, addrOf n idx.val) = t idx) →
    S.card ≤ 2 ^ ((n + 1) ^ 4 + 1)

/-- Explicit asymptotic sparsity threshold for `n ≥ 18`. -/
def H4 : Prop :=
  ∀ n : ℕ, 18 ≤ n → 2 ^ ((n + 1) ^ 4 + 1) * 2 ^ (2 ^ (n - 1)) ≤ 2 ^ (2 ^ n)

theorem main : H1 → H2 → H3 → H4 → OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4
  rintro ⟨k, d, scanner⟩
  apply h1
  refine ⟨k, d, fun n hn => ?_⟩
  obtain ⟨start, upd, read, hstart, huv, huw, huc, hrv, hrw, hrc, hok⟩ := scanner n
  refine ⟨start, upd, read, hstart, huv, huw, huc, hrv, hrw, hrc, ?_, ?_⟩
  · intro table hlen hcode
    exact (hok table hlen).mpr hcode
  · let run := fun (c : List ((Bool → Bool → Bool) × ℕ × ℕ) × List ℕ) (x : List Bool) =>
      let wires := c.1.foldl (fun w g =>
        w ++ [g.1 (w[g.2.1]?.getD false) (w[g.2.2]?.getD false)]) x
      c.2.map (fun i => wires[i]?.getD false)
    let eval : (List Bool × List Bool) → Bool := fun input =>
      let bits := input.1
      let addr := input.2
      let w := 4 * (addr.length + 1)
      let readBits := fun start : ℕ =>
        ((bits.drop start).take w).foldl (fun j b => 2 * j + cond b 1 0) 0
      let wires := (List.range (bits.length / (2 * w))).foldl (fun (wires : List Bool) g =>
        let a := (wires[readBits (2 * w * g)]?).getD false
        let b := (wires[readBits (2 * w * g + w)]?).getD false
        wires ++ [!(a && b)]) (false :: true :: addr)
      if bits.length % (2 * w) = 0 then wires.getLastD false else false
    let addrOf : ℕ → ℕ → List Bool := fun m idx =>
      List.ofFn (fun p : Fin m => idx.testBit (m - 1 - p.val))
    let S : Finset (Fin (2 ^ n) → Bool) :=
      Finset.univ.filter fun t : Fin (2 ^ n) → Bool =>
        run read ((List.ofFn t).foldl (fun s b => run upd (s ++ [b])) start) = [true]
    have hS_easy : ∀ t ∈ S, ∃ code : List Bool, code.length ≤ (n + 1) ^ 4 ∧
        ∀ idx : Fin (2 ^ n), eval (code, addrOf n idx.val) = t idx := by
      intro t ht
      have hacc : run read ((List.ofFn t).foldl (fun s b => run upd (s ++ [b])) start) = [true] :=
        (Finset.mem_filter.mp ht).2
      have hlen : (List.ofFn t).length = 2 ^ n := List.length_ofFn
      obtain ⟨code, hclen, hmatch⟩ := (hok (List.ofFn t) hlen).mp hacc
      refine ⟨code, hclen, fun idx => ?_⟩
      have haddr_len : (addrOf n idx.val).length = n := List.length_ofFn
      have haddr_val : (addrOf n idx.val).foldl (fun j b => 2 * j + cond b 1 0) 0 = idx.val :=
        h2.2.2 n idx.val idx.isLt
      have hm := hmatch (addrOf n idx.val) haddr_len
      rw [haddr_val] at hm
      have hget : (List.ofFn t)[idx.val]?.getD false = t idx := by
        rw [List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact idx.isLt)]
        simp
      exact hm.trans hget
    have hcard : S.card ≤ 2 ^ ((n + 1) ^ 4 + 1) := h3 n S hS_easy
    calc
      S.card * 2 ^ (2 ^ (n - 1)) ≤ 2 ^ ((n + 1) ^ 4 + 1) * 2 ^ (2 ^ (n - 1)) :=
        Nat.mul_le_mul_right _ hcard
      _ ≤ 2 ^ (2 ^ n) := h4 n hn

end OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R1_H2_R2
