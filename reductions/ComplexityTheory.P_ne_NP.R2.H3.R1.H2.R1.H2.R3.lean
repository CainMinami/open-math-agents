import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R1
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R2.H3.R1.H2.R1.H2.R3 of step ComplexityTheory.P_ne_NP.R2.H3.R1.H2.R1.H2
-- Credit: @Zauberio

/-!
# Universal Pure-NAND Basis Compilation for Layered `MultiCircuit` Scanners (`R2.H3.R1.H2.R1.H2.R3`)

Reduces the arbitrary-16-gate layered `MultiCircuit` lower bound
`ComplexityTheory.P_ne_NP.R2.H3.R1.H2.R1.H2` to the **pure 2-input NAND** layered circuit model
(`NandCircuit := List (ℕ × ℕ) × List ℕ`, where every gate computes `fun a b => !(a && b)`):

* `H1`: Hard core — no polynomial-width, polynomial-size pure-NAND layered circuit scanner
  `(start, upd, read)` decides `MCSP[(n + 1)^4]`.
* `H2`: Universal pure-NAND basis compiler — every valid arbitrary-gate `MultiCircuit` `c` on
  `n ≥ 1` inputs compiles to a valid pure-NAND circuit `c'` of size `≤ 3 + 5 * c.1.length`
  (3 constant-generation gates from wire `0`, plus a uniform 5-gate NAND gadget for each of the
  16 binary Boolean operations) with `c'.2.length = c.2.length` and `runNand c' x = run c x`
  for every `x` of length `n`.
* `H3`: Polynomial budget closure — `∀ d, ∃ d', ∀ n, 3 + 5 * ((n + 1)^d + d) ≤ (n + 1)^d' + d'`.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R1_H2_R3

open ComplexityTheory

private lemma foldl_step_eq {m : ℕ}
    (f₁ f₂ : List Bool → List Bool)
    (hlen : ∀ x, x.length = m + 1 → (f₁ x).length = m)
    (heq : ∀ x, x.length = m + 1 → f₂ x = f₁ x) :
    ∀ (table start : List Bool), start.length = m →
      (table.foldl (fun s b => f₂ (s ++ [b])) start).length = m ∧
      table.foldl (fun s b => f₂ (s ++ [b])) start =
        table.foldl (fun s b => f₁ (s ++ [b])) start := by
  intro table
  induction table with
  | nil =>
    intro start hs
    exact ⟨hs, rfl⟩
  | cons b rest ih =>
    intro start hs
    simp only [List.foldl_cons]
    have hsb : (start ++ [b]).length = m + 1 := by simp [hs]
    rw [heq (start ++ [b]) hsb]
    exact ih (f₁ (start ++ [b])) (hlen (start ++ [b]) hsb)

/-- Hard core: no polynomial-width, polynomial-size pure-NAND layered circuit scanner decides
`MCSP[(n + 1)^4]`. -/
def H1 : Prop :=
  let NandCircuit := List (ℕ × ℕ) × List ℕ
  let validNand := fun (n : ℕ) (c : NandCircuit) =>
    (∀ output ∈ c.2, output < n + c.1.length) ∧
    ∀ i (hi : i < c.1.length),
      let g := c.1[i]
      g.1 < n + i ∧ g.2 < n + i
  let runNand := fun (c : NandCircuit) (x : List Bool) =>
    let wires := c.1.foldl (fun w g =>
      w ++ [!((w[g.1]?.getD false) && (w[g.2]?.getD false))]) x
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
  ¬ (∃ k d : ℕ, ∀ n : ℕ, ∃ start : List Bool, ∃ upd read : NandCircuit,
    let m := 2 * budget n k + 1
    start.length = m ∧ validNand (m + 1) upd ∧ upd.2.length = m ∧ upd.1.length ≤ budget n d ∧
    validNand m read ∧ read.2.length = 1 ∧ read.1.length ≤ budget n d ∧
    ∀ table : List Bool, table.length = 2 ^ n →
      (runNand read (table.foldl (fun s b => runNand upd (s ++ [b])) start) = [true] ↔
        ∃ code : List Bool, code.length ≤ (n + 1) ^ 4 ∧
          ∀ addr : List Bool, addr.length = n →
            eval (code, addr) = table[addr.foldl (fun j b => 2 * j + cond b 1 0) 0]?.getD false))

/-- Universal pure-NAND basis compiler: every valid arbitrary-gate `MultiCircuit` on `n ≥ 1`
inputs compiles to an equivalent valid pure-NAND circuit of size `≤ 3 + 5 * c.1.length`. -/
def H2 : Prop :=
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
  let NandCircuit := List (ℕ × ℕ) × List ℕ
  let validNand := fun (n : ℕ) (c : NandCircuit) =>
    (∀ output ∈ c.2, output < n + c.1.length) ∧
    ∀ i (hi : i < c.1.length),
      let g := c.1[i]
      g.1 < n + i ∧ g.2 < n + i
  let runNand := fun (c : NandCircuit) (x : List Bool) =>
    let wires := c.1.foldl (fun w g =>
      w ++ [!((w[g.1]?.getD false) && (w[g.2]?.getD false))]) x
    c.2.map (fun i => wires[i]?.getD false)
  ∀ (n : ℕ) (c : MultiCircuit), 1 ≤ n → valid n c →
    ∃ c' : NandCircuit,
      validNand n c' ∧ c'.2.length = c.2.length ∧ c'.1.length ≤ 3 + 5 * c.1.length ∧
      ∀ x : List Bool, x.length = n → runNand c' x = run c x

/-- Polynomial budget closure for the `3 + 5 * size` NAND compilation overhead. -/
def H3 : Prop :=
  ∀ d : ℕ, ∃ d' : ℕ, ∀ n : ℕ, 3 + 5 * ((n + 1) ^ d + d) ≤ (n + 1) ^ d' + d'

theorem main : H1 → H2 → H3 → OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R1.H2 := by
  intro h1 h2 h3
  rintro ⟨k, d, scanner⟩
  obtain ⟨d', hd'⟩ := h3 d
  apply h1
  refine ⟨k, d', fun n => ?_⟩
  obtain ⟨start, upd, read, hstart, huv, huw, huc, hrv, hrw, hrc, hok⟩ := scanner n
  let budget := fun (a b : ℕ) => (a + 1) ^ b + b
  let m := 2 * budget n k + 1
  have hm1 : 1 ≤ m := by dsimp only [m]; omega
  have hm2 : 1 ≤ m + 1 := by omega
  obtain ⟨upd', huv', huw', huc', hueq⟩ := h2 (m + 1) upd hm2 huv
  obtain ⟨read', hrv', hrw', hrc', hreq⟩ := h2 m read hm1 hrv
  have huc_budget : upd'.1.length ≤ budget n d' := by
    have h1' : 3 + 5 * upd.1.length ≤ 3 + 5 * ((n + 1) ^ d + d) := by
      have : upd.1.length ≤ (n + 1) ^ d + d := huc
      omega
    exact le_trans huc' (le_trans h1' (hd' n))
  have hrc_budget : read'.1.length ≤ budget n d' := by
    have h1' : 3 + 5 * read.1.length ≤ 3 + 5 * ((n + 1) ^ d + d) := by
      have : read.1.length ≤ (n + 1) ^ d + d := hrc
      omega
    exact le_trans hrc' (le_trans h1' (hd' n))
  refine ⟨start, upd', read', hstart, huv', huw'.trans huw, huc_budget,
    hrv', hrw'.trans hrw, hrc_budget, fun table htable => ?_⟩
  let run := fun (c : List ((Bool → Bool → Bool) × ℕ × ℕ) × List ℕ) (x : List Bool) =>
    let wires := c.1.foldl (fun w g =>
      w ++ [g.1 (w[g.2.1]?.getD false) (w[g.2.2]?.getD false)]) x
    c.2.map (fun i => wires[i]?.getD false)
  let runNand := fun (c : List (ℕ × ℕ) × List ℕ) (x : List Bool) =>
    let wires := c.1.foldl (fun w g =>
      w ++ [!((w[g.1]?.getD false) && (w[g.2]?.getD false))]) x
    c.2.map (fun i => wires[i]?.getD false)
  have hupd_len : ∀ x : List Bool, x.length = m + 1 → (run upd x).length = m := by
    intro x _
    simp [run, huw]
    rfl
  obtain ⟨hstate_len, hstate_eq⟩ :=
    foldl_step_eq (run upd) (runNand upd') hupd_len hueq table start hstart
  have hread_eq :
      runNand read' (table.foldl (fun s b => runNand upd' (s ++ [b])) start) =
      run read (table.foldl (fun s b => run upd (s ++ [b])) start) :=
    (hreq _ hstate_len).trans (congrArg (run read) hstate_eq)
  change (runNand read' (table.foldl (fun s b => runNand upd' (s ++ [b])) start) = [true]) ↔ _
  rw [hread_eq]
  exact hok table htable

end OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R1_H2_R3
