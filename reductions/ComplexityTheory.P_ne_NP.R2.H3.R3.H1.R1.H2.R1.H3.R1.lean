import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R3_H1_R1_H2_R1
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R2.H3.R3.H1.R1.H2.R1.H3.R1 of step ComplexityTheory.P_ne_NP.R2.H3.R3.H1.R1.H2.R1.H3

/-!
Lovasz (1973) zero-gate projection reduction from sparse 3-uniform hypergraph 2-coloring
(`3-Hyp-2-COL`) to 3-coloring (`ComplexityTheory.P_ne_NP.R2.H3.R3.H1.R1.H2.R1.H3`):
for `v > 0`, let `V = v^4` vertices and `M = 2 * v^4` hyperedges, encoded as a one-hot
incidence bitstring `y` of length `L = 3 * M * V = 6 * v^8`. On `N = (2 * v)^4 = 16 * v^4`
vertices (using `1 + V + 3 * M = 1 + 7 * v^4 ≤ N`), vertex `0` is a global palette vertex
adjacent to all `V` variable vertices `1 + a`, each hyperedge `e < M` has a triangle
`t_{e,0}, t_{e,1}, t_{e,2}` at `1 + V + 3 * e + r`, and each incidence edge `(1 + a, t_{e,r})`
is directly the single input bit `y[(e * 3 + r) * V + a]`. Thus the adjacency matrix is a
pure projection of `y`, and for every one-hot hypergraph `y`, the embedded graph is
3-colorable iff `y` is 2-colorable. Composing any 3-coloring circuit on `(2*v)^4` vertices
of size `≤ 2^(D * (2*v)^3)` with the abstract projection rewiring lemma (`H2`) gives a
`3-Hyp-2-COL` circuit of size `≤ 2^((8 * D + 2) * v^3)`, contradicting `H1`.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R3_H1_R1_H2_R1_H3_R1

private def triColor (ba bb bc : Bool) (r : ℕ) : Fin 3 :=
  if ba ≠ bb then
    if r = 0 then (if ba then 0 else 1)
    else if r = 1 then (if bb then 0 else 1)
    else 2
  else
    if r = 0 then (if ba then 0 else 1)
    else if r = 1 then 2
    else (if bc then 0 else 1)

private lemma triColor_distinct :
    ∀ ba bb bc : Bool, ¬ (ba = bb ∧ bb = bc) →
      ∀ r1 r2 : ℕ, r1 < 3 → r2 < 3 → r1 < r2 →
        triColor ba bb bc r1 ≠ triColor ba bb bc r2 := by
  intro ba bb bc hnm r1 r2 hr1 hr2 hlt
  have hr1_cases : r1 = 0 ∨ r1 = 1 := by omega
  have hr2_cases : r2 = 1 ∨ r2 = 2 := by omega
  rcases hr1_cases with rfl | rfl <;> rcases hr2_cases with rfl | rfl
  · revert hnm; cases ba <;> cases bb <;> cases bc <;> decide
  · revert hnm; cases ba <;> cases bb <;> cases bc <;> decide
  · omega
  · revert hnm; cases ba <;> cases bb <;> cases bc <;> decide

private lemma triColor_avoid :
    ∀ ba bb bc : Bool, ¬ (ba = bb ∧ bb = bc) →
      (if ba then (1 : Fin 3) else 0) ≠ triColor ba bb bc 0 ∧
      (if bb then (1 : Fin 3) else 0) ≠ triColor ba bb bc 1 ∧
      (if bc then (1 : Fin 3) else 0) ≠ triColor ba bb bc 2 := by
  intro ba bb bc
  cases ba <;> cases bb <;> cases bc <;> decide

private def specIJ (V M : ℕ) (i j : ℕ) : Option (Fin (3 * M * V) ⊕ Bool) :=
  if i = 0 ∧ 1 ≤ j ∧ j < 1 + V then
    some (Sum.inr true)
  else if 1 + V ≤ i ∧ i < 1 + V + 3 * M ∧ 1 + V ≤ j ∧ j < 1 + V + 3 * M ∧
      (i - (1 + V)) / 3 = (j - (1 + V)) / 3 ∧ i < j then
    some (Sum.inr true)
  else if hinc : 1 ≤ i ∧ i < 1 + V ∧ 1 + V ≤ j ∧ j < 1 + V + 3 * M then
    let a := i - 1
    let k := j - (1 + V)
    have hk : k * V + a < 3 * M * V := by
      have hk_lt : k < 3 * M := by omega
      have ha_lt : a < V := by omega
      have hmul : (k + 1) * V ≤ (3 * M) * V := Nat.mul_le_mul_right V hk_lt
      nlinarith
    some (Sum.inl ⟨k * V + a, hk⟩)
  else
    none

/-- Sub-exponential circuit lower bound for sparse one-hot 3-uniform hypergraph 2-coloring on
`V = v^4` vertices and `M = 2 * v^4` hyperedges. -/
def H1 : Prop :=
  let Circuit := List ((Bool → Bool → Bool) × ℕ × ℕ) × ℕ
  let valid := fun (n : ℕ) (c : Circuit) =>
    c.2 < n + c.1.length ∧ ∀ i (hi : i < c.1.length),
      let g := c.1[i]
      g.2.1 < n + i ∧ g.2.2 < n + i
  let run := fun (c : Circuit) (x : List Bool) =>
    let wires := c.1.foldl (fun (w : List Bool) g =>
      w ++ [g.1 (w[g.2.1]?.getD false) (w[g.2.2]?.getD false)]) x
    wires[c.2]?.getD false
  let oneHot := fun (V M : ℕ) (y : List Bool) =>
    ∀ e < M, ∀ r < 3, ∃ a < V, ∀ a' < V,
      (y[(e * 3 + r) * V + a']?.getD false = true ↔ a' = a)
  let hyp2col := fun (V M : ℕ) (y : List Bool) =>
    ∃ f : Fin V → Bool, ∀ e < M, ∀ a b c : Fin V,
      y[(e * 3 + 0) * V + a.val]?.getD false = true →
      y[(e * 3 + 1) * V + b.val]?.getD false = true →
      y[(e * 3 + 2) * V + c.val]?.getD false = true →
      ¬ (f a = f b ∧ f b = f c)
  ∀ D : ℕ, ∃ v : ℕ, 0 < v ∧
    ¬ ∃ d' : Circuit, valid (3 * (2 * v ^ 4) * v ^ 4) d' ∧ d'.1.length ≤ 2 ^ (D * v ^ 3) ∧
      ∀ y : List Bool, y.length = 3 * (2 * v ^ 4) * v ^ 4 →
        oneHot (v ^ 4) (2 * v ^ 4) y →
        (run d' y = true ↔ hyp2col (v ^ 4) (2 * v ^ 4) y)

/-- Abstract circuit projection rewiring lemma: composing a valid `m`-input circuit `d` with
any bit-projection `spec : Fin m → Option (Fin n ⊕ Bool)` (`0 < n`) yields a valid `n`-input
circuit `d'` with at most two additional gates. -/
def H2 : Prop :=
  let Circuit := List ((Bool → Bool → Bool) × ℕ × ℕ) × ℕ
  let valid := fun (n : ℕ) (c : Circuit) =>
    c.2 < n + c.1.length ∧ ∀ i (hi : i < c.1.length),
      let g := c.1[i]
      g.2.1 < n + i ∧ g.2.2 < n + i
  let run := fun (c : Circuit) (x : List Bool) =>
    let wires := c.1.foldl (fun (w : List Bool) g =>
      w ++ [g.1 (w[g.2.1]?.getD false) (w[g.2.2]?.getD false)]) x
    wires[c.2]?.getD false
  ∀ (n m : ℕ), 0 < n →
    ∀ (spec : Fin m → Option (Fin n ⊕ Bool)) (d : Circuit), valid m d →
      ∃ d' : Circuit, valid n d' ∧ d'.1.length ≤ d.1.length + 2 ∧
        ∀ y : List Bool, y.length = n →
          run d' y = run d (List.ofFn fun i =>
            match spec i with
            | some (Sum.inl j) => y[j.val]?.getD false
            | some (Sum.inr b) => b
            | none => false)

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R3_H1_R1_H2_R1.H3 := by
  intro h1 h2 D
  obtain ⟨v, hv, hlower⟩ := h1 (8 * D + 2)
  refine ⟨2 * v, by omega, ?_⟩
  rintro ⟨d, hd_valid, hd_size, hd_dec⟩
  let V : ℕ := v ^ 4
  let M : ℕ := 2 * v ^ 4
  let L : ℕ := 3 * M * V
  let N : ℕ := (2 * v) ^ 4
  have hV_pos : 0 < V := by positivity
  have hL_pos : 0 < L := by positivity
  have hN_eq : N = 16 * V := by dsimp only [N, V]; ring
  have hused_lt : 1 + V + 3 * M ≤ N := by
    dsimp only [M]; omega
  let spec : Fin (N ^ 2) → Option (Fin L ⊕ Bool) := fun idx =>
    specIJ V M (idx.val / N) (idx.val % N)
  obtain ⟨d', hd'_valid, hd'_size, hd'_run⟩ := h2 L (N ^ 2) hL_pos spec d hd_valid
  refine hlower ⟨d', hd'_valid, ?_, ?_⟩
  · have hexp : D * (2 * v) ^ 3 + 2 ≤ (8 * D + 2) * v ^ 3 := by
      have hv3 : 1 ≤ v ^ 3 := Nat.one_le_iff_ne_zero.mpr (by positivity)
      calc D * (2 * v) ^ 3 + 2
          ≤ D * (2 * v) ^ 3 + 2 * v ^ 3 := by omega
        _ = (8 * D + 2) * v ^ 3 := by ring
    have hpow : 2 ^ (D * (2 * v) ^ 3) + 2 ≤ 2 ^ (D * (2 * v) ^ 3 + 2) := by
      rw [pow_add]
      have hpos : 0 < 2 ^ (D * (2 * v) ^ 3) := by positivity
      omega
    exact le_trans (le_trans hd'_size (by omega))
      (le_trans hpow (Nat.pow_le_pow_right (by decide : 0 < 2) hexp))
  · intro y hy_len hy_oh
    let emb : List Bool := List.ofFn fun idx : Fin (N ^ 2) =>
      match spec idx with
      | some (Sum.inl j) => y[j.val]?.getD false
      | some (Sum.inr b) => b
      | none => false
    have hemb_len : emb.length = N ^ 2 := List.length_ofFn
    have hidx_lt : ∀ i j : Fin N, i.val * N + j.val < N ^ 2 := by
      intro i j
      have hi : i.val + 1 ≤ N := i.isLt
      have hj : j.val < N := j.isLt
      nlinarith
    have hspec_div : ∀ i j : Fin N, (i.val * N + j.val) / N = i.val := by
      intro i j
      have hN_pos : 0 < N := by omega
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hN_pos, Nat.div_eq_of_lt j.isLt,
        Nat.zero_add]
    have hspec_mod : ∀ i j : Fin N, (i.val * N + j.val) % N = j.val := by
      intro i j
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]
    have hemb_at : ∀ i j : Fin N,
        emb[i.val * N + j.val]?.getD false =
          match specIJ V M i.val j.val with
          | some (Sum.inl q) => y[q.val]?.getD false
          | some (Sum.inr b) => b
          | none => false := by
      intro i j
      have hlt : i.val * N + j.val < emb.length := by rw [hemb_len]; exact hidx_lt i j
      rw [List.getElem?_eq_getElem hlt]
      simp only [emb, List.getElem_ofFn, Option.getD_some, spec, hspec_div, hspec_mod]
      cases specIJ V M i.val j.val with
      | none => rfl
      | some s => cases s <;> rfl
    rw [hd'_run y hy_len, hd_dec emb hemb_len]
    constructor
    · rintro ⟨col, hcol⟩
      let c0 : Fin 3 := col ⟨0, by omega⟩
      let c1 : Fin 3 := ⟨(c0.val + 1) % 3, Nat.mod_lt _ (by decide)⟩
      refine ⟨fun a => decide (col ⟨1 + a.val, by omega⟩ = c1), ?_⟩
      intro e he a b c hya hyb hyc ⟨hfab, hfbc⟩
      have hpal : ∀ x : Fin V, col ⟨1 + x.val, by omega⟩ ≠ c0 := by
        intro x
        have hedge : emb[0 * N + (1 + x.val)]?.getD false = true := by
          have := hemb_at ⟨0, by omega⟩ ⟨1 + x.val, by omega⟩
          rw [this]
          unfold specIJ
          have h1 : (0 : ℕ) = 0 ∧ 1 ≤ 1 + x.val ∧ 1 + x.val < 1 + V := by omega
          rw [if_pos h1]
        exact (hcol ⟨0, by omega⟩ ⟨1 + x.val, by omega⟩ hedge).symm
      have hsame : ∀ x y' : Fin V,
          decide (col ⟨1 + x.val, by omega⟩ = c1) = decide (col ⟨1 + y'.val, by omega⟩ = c1) →
          col ⟨1 + x.val, by omega⟩ = col ⟨1 + y'.val, by omega⟩ := by
        intro x y' heq
        have hx0 := hpal x
        have hy0 := hpal y'
        by_cases hx1 : col ⟨1 + x.val, by omega⟩ = c1
        · have hy1 : col ⟨1 + y'.val, by omega⟩ = c1 := by
            have : decide (col ⟨1 + y'.val, by omega⟩ = c1) = true := by rw [← heq]; simp [hx1]
            exact of_decide_eq_true this
          exact hx1.trans hy1.symm
        · have hy1 : col ⟨1 + y'.val, by omega⟩ ≠ c1 := by
            intro h
            have : decide (col ⟨1 + x.val, by omega⟩ = c1) = true := by rw [heq]; simp [h]
            exact hx1 (of_decide_eq_true this)
          apply Fin.ext
          have hxc0 : (col ⟨1 + x.val, by omega⟩).val ≠ c0.val := fun h => hx0 (Fin.ext h)
          have hyc0 : (col ⟨1 + y'.val, by omega⟩).val ≠ c0.val := fun h => hy0 (Fin.ext h)
          have hxc1 : (col ⟨1 + x.val, by omega⟩).val ≠ c1.val := fun h => hx1 (Fin.ext h)
          have hyc1 : (col ⟨1 + y'.val, by omega⟩).val ≠ c1.val := fun h => hy1 (Fin.ext h)
          have hlt0 := c0.isLt
          have hltx := (col ⟨1 + x.val, by omega⟩).isLt
          have hlty := (col ⟨1 + y'.val, by omega⟩).isLt
          dsimp only [c1] at hxc1 hyc1
          omega
      have hab : col ⟨1 + a.val, by omega⟩ = col ⟨1 + b.val, by omega⟩ := hsame a b hfab
      have hbc : col ⟨1 + b.val, by omega⟩ = col ⟨1 + c.val, by omega⟩ := hsame b c hfbc
      let t0 : Fin N := ⟨1 + V + 3 * e + 0, by omega⟩
      let t1 : Fin N := ⟨1 + V + 3 * e + 1, by omega⟩
      let t2 : Fin N := ⟨1 + V + 3 * e + 2, by omega⟩
      have hinc_edge : ∀ (x : Fin V) (r : ℕ) (hr : r < 3),
          y[(e * 3 + r) * V + x.val]?.getD false = true →
          col ⟨1 + x.val, by omega⟩ ≠ col ⟨1 + V + 3 * e + r, by omega⟩ := by
        intro x r hr hbit
        apply hcol ⟨1 + x.val, by omega⟩ ⟨1 + V + 3 * e + r, by omega⟩
        rw [hemb_at ⟨1 + x.val, by omega⟩ ⟨1 + V + 3 * e + r, by omega⟩]
        unfold specIJ
        have hnot1 : ¬ (1 + x.val = 0 ∧ 1 ≤ 1 + V + 3 * e + r ∧ 1 + V + 3 * e + r < 1 + V) := by
          omega
        have hnot2 : ¬ (1 + V ≤ 1 + x.val ∧ 1 + x.val < 1 + V + 3 * M ∧
            1 + V ≤ 1 + V + 3 * e + r ∧ 1 + V + 3 * e + r < 1 + V + 3 * M ∧
            (1 + x.val - (1 + V)) / 3 = (1 + V + 3 * e + r - (1 + V)) / 3 ∧
            1 + x.val < 1 + V + 3 * e + r) := by omega
        have h3 : 1 ≤ 1 + x.val ∧ 1 + x.val < 1 + V ∧
            1 + V ≤ 1 + V + 3 * e + r ∧ 1 + V + 3 * e + r < 1 + V + 3 * M := by omega
        rw [if_neg hnot1, if_neg hnot2, dif_pos h3]
        have h1 : 1 + V + 3 * e + r - (1 + V) = e * 3 + r := by omega
        have h2 : 1 + x.val - 1 = x.val := by omega
        simpa [h1, h2] using hbit
      have htri_edge : ∀ (r1 r2 : ℕ) (hr1 : r1 < 3) (hr2 : r2 < 3), r1 < r2 →
          col ⟨1 + V + 3 * e + r1, by omega⟩ ≠ col ⟨1 + V + 3 * e + r2, by omega⟩ := by
        intro r1 r2 hr1 hr2 hlt
        apply hcol ⟨1 + V + 3 * e + r1, by omega⟩ ⟨1 + V + 3 * e + r2, by omega⟩
        rw [hemb_at ⟨1 + V + 3 * e + r1, by omega⟩ ⟨1 + V + 3 * e + r2, by omega⟩]
        unfold specIJ
        have hnot1 : ¬ (1 + V + 3 * e + r1 = 0 ∧ 1 ≤ 1 + V + 3 * e + r2 ∧
            1 + V + 3 * e + r2 < 1 + V) := by omega
        have h2 : 1 + V ≤ 1 + V + 3 * e + r1 ∧ 1 + V + 3 * e + r1 < 1 + V + 3 * M ∧
            1 + V ≤ 1 + V + 3 * e + r2 ∧ 1 + V + 3 * e + r2 < 1 + V + 3 * M ∧
            (1 + V + 3 * e + r1 - (1 + V)) / 3 = (1 + V + 3 * e + r2 - (1 + V)) / 3 ∧
            1 + V + 3 * e + r1 < 1 + V + 3 * e + r2 := by omega
        rw [if_neg hnot1, if_pos h2]
      have hne0 : col ⟨1 + a.val, by omega⟩ ≠ col t0 := hinc_edge a 0 (by omega) hya
      have hne1 : col ⟨1 + a.val, by omega⟩ ≠ col t1 := by
        rw [hab]; exact hinc_edge b 1 (by omega) hyb
      have hne2 : col ⟨1 + a.val, by omega⟩ ≠ col t2 := by
        rw [hab, hbc]; exact hinc_edge c 2 (by omega) hyc
      have h01 : col t0 ≠ col t1 := htri_edge 0 1 (by omega) (by omega) (by omega)
      have h02 : col t0 ≠ col t2 := htri_edge 0 2 (by omega) (by omega) (by omega)
      have h12 : col t1 ≠ col t2 := htri_edge 1 2 (by omega) (by omega) (by omega)
      have hv_a := (col ⟨1 + a.val, by omega⟩).isLt
      have hv_0 := (col t0).isLt
      have hv_1 := (col t1).isLt
      have hv_2 := (col t2).isLt
      have hne0' : (col ⟨1 + a.val, by omega⟩).val ≠ (col t0).val := fun h => hne0 (Fin.ext h)
      have hne1' : (col ⟨1 + a.val, by omega⟩).val ≠ (col t1).val := fun h => hne1 (Fin.ext h)
      have hne2' : (col ⟨1 + a.val, by omega⟩).val ≠ (col t2).val := fun h => hne2 (Fin.ext h)
      have h01' : (col t0).val ≠ (col t1).val := fun h => h01 (Fin.ext h)
      have h02' : (col t0).val ≠ (col t2).val := fun h => h02 (Fin.ext h)
      have h12' : (col t1).val ≠ (col t2).val := fun h => h12 (Fin.ext h)
      omega
    · rintro ⟨f, hf⟩
      classical
      let pick : (e : ℕ) → (r : ℕ) → Fin V := fun e r =>
        if h : e < M ∧ r < 3 then
          ⟨Classical.choose (hy_oh e h.1 r h.2), (Classical.choose_spec (hy_oh e h.1 r h.2)).1⟩
        else ⟨0, hV_pos⟩
      have hpick_iff : ∀ e < M, ∀ r < 3, ∀ a' < V,
          y[(e * 3 + r) * V + a']?.getD false = true ↔ a' = (pick e r).val := by
        intro e he r hr a' ha'
        dsimp only [pick]
        rw [dif_pos ⟨he, hr⟩]
        exact (Classical.choose_spec (hy_oh e he r hr)).2 a' ha'
      let col : Fin N → Fin 3 := fun idx =>
        if idx.val = 0 then 2
        else if hvar : 1 ≤ idx.val ∧ idx.val < 1 + V then
          if f ⟨idx.val - 1, by omega⟩ then 1 else 0
        else if 1 + V ≤ idx.val ∧ idx.val < 1 + V + 3 * M then
          let e := (idx.val - (1 + V)) / 3
          let r := (idx.val - (1 + V)) % 3
          triColor (f (pick e 0)) (f (pick e 1)) (f (pick e 2)) r
        else 0
      refine ⟨col, fun i j hedge => ?_⟩
      rw [hemb_at i j] at hedge
      unfold specIJ at hedge
      split_ifs at hedge with h1 h2 h3
      · dsimp only [col]
        rw [if_pos h1.1, if_neg (by omega), dif_pos ⟨h1.2.1, h1.2.2⟩]
        cases f ⟨j.val - 1, by omega⟩ <;> decide
      · obtain ⟨hi1, hi2, hj1, hj2, he_eq, hij⟩ := h2
        let e := (i.val - (1 + V)) / 3
        let r1 := (i.val - (1 + V)) % 3
        let r2 := (j.val - (1 + V)) % 3
        have he_lt : e < M := by dsimp only [e]; omega
        have hnm : ¬ (f (pick e 0) = f (pick e 1) ∧ f (pick e 1) = f (pick e 2)) :=
          hf e he_lt (pick e 0) (pick e 1) (pick e 2)
            ((hpick_iff e he_lt 0 (by omega) (pick e 0).val (pick e 0).isLt).mpr rfl)
            ((hpick_iff e he_lt 1 (by omega) (pick e 1).val (pick e 1).isLt).mpr rfl)
            ((hpick_iff e he_lt 2 (by omega) (pick e 2).val (pick e 2).isLt).mpr rfl)
        have hcoli : col i = triColor (f (pick e 0)) (f (pick e 1)) (f (pick e 2)) r1 := by
          dsimp only [col]
          rw [if_neg (by omega), dif_neg (by omega), if_pos ⟨hi1, hi2⟩]
        have hcolj : col j = triColor (f (pick e 0)) (f (pick e 1)) (f (pick e 2)) r2 := by
          dsimp only [col]
          rw [if_neg (by omega), dif_neg (by omega), if_pos ⟨hj1, hj2⟩]
          rw [← he_eq]
        rw [hcoli, hcolj]
        exact triColor_distinct _ _ _ hnm r1 r2 (by omega) (by omega) (by omega)
      · obtain ⟨hi1, hi2, hj1, hj2⟩ := h3
        let a := i.val - 1
        let k := j.val - (1 + V)
        let e := k / 3
        let r := k % 3
        have he_lt : e < M := by dsimp only [e, k]; omega
        have hr_lt : r < 3 := by dsimp only [r]; omega
        have ha_lt : a < V := by dsimp only [a]; omega
        have hk_eq : k = e * 3 + r := by dsimp only [e, r]; omega
        have hbit : y[(e * 3 + r) * V + a]?.getD false = true := by
          simpa [k, a, hk_eq] using hedge
        have ha_eq : a = (pick e r).val := (hpick_iff e he_lt r hr_lt a ha_lt).mp hbit
        have hfa : f ⟨a, ha_lt⟩ = f (pick e r) := by
          congr 1; exact Fin.ext ha_eq
        have hnm : ¬ (f (pick e 0) = f (pick e 1) ∧ f (pick e 1) = f (pick e 2)) :=
          hf e he_lt (pick e 0) (pick e 1) (pick e 2)
            ((hpick_iff e he_lt 0 (by omega) (pick e 0).val (pick e 0).isLt).mpr rfl)
            ((hpick_iff e he_lt 1 (by omega) (pick e 1).val (pick e 1).isLt).mpr rfl)
            ((hpick_iff e he_lt 2 (by omega) (pick e 2).val (pick e 2).isLt).mpr rfl)
        have hcoli : col i = (if f (pick e r) then (1 : Fin 3) else 0) := by
          dsimp only [col]
          rw [if_neg (by omega), dif_pos ⟨hi1, hi2⟩]
          simpa [a] using congrArg (fun b => if b then (1 : Fin 3) else 0) hfa
        have hcolj : col j = triColor (f (pick e 0)) (f (pick e 1)) (f (pick e 2)) r := by
          dsimp only [col]
          rw [if_neg (by omega), dif_neg (by omega), if_pos ⟨hj1, hj2⟩]
        rw [hcoli, hcolj]
        have hav := triColor_avoid (f (pick e 0)) (f (pick e 1)) (f (pick e 2)) hnm
        have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 := by omega
        rcases hr_cases with hr0 | hr1 | hr2
        · rw [hr0]; exact hav.1
        · rw [hr1]; exact hav.2.1
        · rw [hr2]; exact hav.2.2

end OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R3_H1_R1_H2_R1_H3_R1
