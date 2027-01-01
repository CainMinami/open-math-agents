import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1 of step ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1

/-!
# Berman-Karpinski-Scott (2003) Reduction `Search (3, B2)-SAT <=_p Search Subcubic 3-Edge-Coloring`

Reduces `OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1`
(Search Subcubic 3-Edge-Coloring is not in `P`) to Search `(3, B2)`-SAT (`∉ P`) via a linear-size
subcubic gadget compiler (`123 * n + 27 * m` vertices, `172 * n + 42 * m` edges):

1. **Inverter / Tap Gadget `H = Petersen \ P_3`** (7 vertices `0..6`, 8 internal edges, ports
   `A = (1, 2)`, `B = (0, 4)`, tap vertex `3`): every proper 3-edge-coloring satisfies
   `(a1 = a2) ↔ (b1 ≠ b2)` and forces the unique missing color at tap vertex `3` whenever an input
   or output pair receives distinct colors.
2. **Variable Chains** (`123` vertices, `172` edges per variable `v < n`): 17 chained copies of `H`
   with start edges at fixed global indices `172 * v` and `172 * v + 1`, two positive literal tap
   blocks (`H_0..H_3`, `H_4..H_7`), a parity inverter (`H_8`), and two negative literal tap blocks
   (`H_9..H_12`, `H_13..H_16`).
3. **Clause Gadgets** (`27` vertices, `42` edges per clause `ci < m`): a `C_6` clause ring with
   opposite ports `P_0 = (0, 3)`, `P_1 = (1, 4)`, `P_2 = (2, 5)` connected to the three literal
   tap pairs via three connector copies of `H`. Every proper 3-edge-coloring forbids `(F, F, F)` on
   `C_6`, while any satisfying assignment extends cleanly by activating a single true witness literal
   per clause.

Both completeness (`bks_3b2_complete`) and soundness (`bks_3b2_sound`) are proved inline, cleanly isolating:
* `H1`: Search `(3, B2)`-SAT is not in `P`.
* `H2`: Polynomial-time computability of the `(3, B2)`-SAT to Subcubic 3-Edge-Coloring compiler.
* `H3`: Polynomial-time closure of composing a Subcubic 3-Edge-Coloring solver with the compiler and
  variable-start equality extraction `decide (col[172 * v]?.getD 3 = col[172 * v + 1]?.getD 3)`.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

open ComplexityTheory BitstringEncoding

private lemma range_filter_eq_zip_filter (edges : List (ℕ × ℕ)) (col : List ℕ)
    (hlen : col.length = edges.length) (v c : ℕ) :
    ((List.range edges.length).filter fun i =>
      decide (col[i]?.getD 3 = c) &&
        match edges[i]? with | none => false | some e => decide (v = e.1) || decide (v = e.2)).length =
    ((edges.zip col).filter fun ec =>
      decide (ec.2 = c) && (decide (v = ec.1.1) || decide (v = ec.1.2))).length := by
  have hmap :
      ((List.range edges.length).map fun i => (edges[i]?.getD (0, 0), col[i]?.getD 3)) =
        edges.zip col := by
    apply List.ext_getElem
    · simp [hlen]
    · intro i h1 h2
      have hi1 : i < edges.length := by simp at h1; exact h1
      have hi2 : i < col.length := by omega
      simp [List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2]
  rw [← hmap, List.filter_map, List.length_map]
  congr 1
  apply List.filter_congr
  intro i hi
  rw [List.mem_range] at hi
  simp only [Function.comp_apply, List.getElem?_eq_getElem hi, Option.getD_some]

private lemma zip_filter_append {α β : Type*} (l1 l2 : List α) (c1 c2 : List β)
    (h1 : l1.length = c1.length) (p : α × β → Bool) :
    (((l1 ++ l2).zip (c1 ++ c2)).filter p).length =
      ((l1.zip c1).filter p).length + ((l2.zip c2).filter p).length := by
  rw [List.zip_append h1, List.filter_append, List.length_append]

private lemma zip_flatMap_filter_length {α β γ : Type*} (xs : List α)
    (f : α → List β) (g : α → List γ) (hfg : ∀ x ∈ xs, (f x).length = (g x).length)
    (p : β × γ → Bool) :
    (((xs.flatMap f).zip (xs.flatMap g)).filter p).length =
      (xs.map fun x => ((f x).zip (g x)).filter p |>.length).sum := by
  induction xs with
  | nil => simp
  | cons a t ih =>
    rw [List.flatMap_cons, List.flatMap_cons, List.map_cons, List.sum_cons]
    have ha : (f a).length = (g a).length := hfg a (List.mem_cons_self ..)
    rw [zip_filter_append (f a) (t.flatMap f) (g a) (t.flatMap g) ha p]
    rw [ih (fun x hx => hfg x (List.mem_cons_of_mem a hx))]

private lemma list_sum_single_nonzero {α : Type*} (l : List α) (f : α → ℕ)
    (x : α) (hx : x ∈ l) (hnd : l.Nodup) (hzero : ∀ y ∈ l, y ≠ x → f y = 0) :
    (l.map f).sum = f x := by
  induction l with
  | nil => cases hx
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hx with rfl | hxt
    · have hrest : (t.map f).sum = 0 := by
        apply List.sum_eq_zero
        intro z hz
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
        exact hzero y (List.mem_cons_of_mem x hy) (fun h => hnd.1 (h ▸ hy))
      omega
    · have ha0 : f a = 0 := hzero a (List.mem_cons_self ..) (fun h => hnd.1 (h ▸ hxt))
      rw [ha0, zero_add]
      exact ih hxt hnd.2 (fun y hy hne => hzero y (List.mem_cons_of_mem a hy) hne)

private lemma list_sum_two_nonzero (l : List ℕ) (f : ℕ → ℕ) (x1 x2 : ℕ)
    (hx1 : x1 ∈ l) (hx2 : x2 ∈ l) (hne : x1 ≠ x2) (hnd : l.Nodup)
    (hzero : ∀ y ∈ l, y ≠ x1 → y ≠ x2 → f y = 0) :
    (l.map f).sum = f x1 + f x2 := by
  let g : ℕ → ℕ := fun y => if y = x1 then 0 else f y
  have hfg : ∀ xs : List ℕ, xs.Nodup → x1 ∈ xs → (xs.map f).sum = f x1 + (xs.map g).sum := by
    intro xs hxs hx1s
    induction xs with
    | nil => cases hx1s
    | cons a t ih =>
      rw [List.nodup_cons] at hxs
      simp only [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp hx1s with rfl | hmt
      · have ht : t.map f = t.map g := by
          apply List.map_congr_left
          intro y hy
          have hyne : y ≠ x1 := fun h => hxs.1 (h ▸ hy)
          simp [g, hyne]
        simp [g, ht]
      · have hane : a ≠ x1 := fun h => hxs.1 (h ▸ hmt)
        have hga : g a = f a := by simp [g, hane]
        have ih' := ih hxs.2 hmt
        rw [hga, ih']
        omega
  rw [hfg l hnd hx1]
  congr 1
  have hg := list_sum_single_nonzero l g x2 hx2 hnd (fun y hy hne2 => by
    dsimp only [g]; split_ifs with hy1
    · rfl
    · exact hzero y hy hy1 hne2)
  rw [hg]
  simp [g, hne.symm]

private lemma filter_length_eq_zero_of_forall {α : Type*} (l : List α) (p : α → Bool)
    (h : ∀ x ∈ l, p x = false) : (l.filter p).length = 0 := by
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro x hx
  simp [h x hx]

private lemma filter_zip_zero_of_ne (es : List (ℕ × ℕ)) (cs : List ℕ) (u c : ℕ)
    (h : ∀ e ∈ es, u ≠ e.1 ∧ u ≠ e.2) :
    ((es.zip cs).filter fun ec => decide (ec.2 = c) && (decide (u = ec.1.1) || decide (u = ec.1.2))).length = 0 := by
  apply filter_length_eq_zero_of_forall
  intro ec hec
  have ⟨h1, h2⟩ := h ec.1 (List.of_mem_zip hec).1
  simp only [Bool.and_eq_false_iff, Bool.or_eq_false_iff, decide_eq_false_iff_not]
  exact Or.inr ⟨h1, h2⟩

private lemma filter_length_eq_of_zip {α β : Type*} (l1 : List α) (l2 : List β)
    (p1 : α → Bool) (p2 : β → Bool) (hlen : l1.length = l2.length)
    (h : ∀ i (h1 : i < l1.length) (h2 : i < l2.length), p1 l1[i] = p2 l2[i]) :
    (l1.filter p1).length = (l2.filter p2).length := by
  induction l1 generalizing l2 with
  | nil =>
    cases l2 with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons a t ih =>
    cases l2 with
    | nil => simp at hlen
    | cons b u =>
      have h0 := h 0 (by simp) (by simp)
      simp only [List.getElem_cons_zero] at h0
      simp only [List.filter_cons, h0]
      have ht := ih u (by simpa using hlen) (fun i h1 h2 => by
        have hi := h (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2)
        simp only [List.getElem_cons_succ] at hi
        exact hi)
      split_ifs <;> simp [ht]

private lemma flatMap_length_const {α β : Type*} (xs : List α) (f : α → List β) (L : ℕ)
    (hf : ∀ x ∈ xs, (f x).length = L) :
    (xs.flatMap f).length = xs.length * L := by
  induction xs with
  | nil => simp
  | cons a t ih =>
    rw [List.flatMap_cons, List.length_append, hf a (List.mem_cons_self ..),
      ih (fun x hx => hf x (List.mem_cons_of_mem a hx)), List.length_cons, Nat.succ_mul]
    omega

private lemma getElem?_flatMap_const {α β : Type*} (xs : List α) (f : α → List β) (L : ℕ)
    (hf : ∀ x ∈ xs, (f x).length = L) (k r : ℕ) (hk : k < xs.length) (hr : r < L) :
    (xs.flatMap f)[k * L + r]? = (f xs[k])[r]? := by
  induction xs generalizing k with
  | nil => simp at hk
  | cons a t ih =>
    cases k with
    | zero =>
      have ha : (f a).length = L := hf a (List.mem_cons_self ..)
      simp only [Nat.zero_mul, Nat.zero_add, List.flatMap_cons, List.getElem_cons_zero]
      rw [List.getElem?_append_left (by omega)]
    | succ k' =>
      have ha : (f a).length = L := hf a (List.mem_cons_self ..)
      have hk' : k' < t.length := by simp at hk; omega
      have hge : (f a).length ≤ (k' + 1) * L + r := by
        rw [ha, Nat.succ_mul]
        exact Nat.le_trans (Nat.le_add_left L (k' * L)) (Nat.le_add_right _ r)
      rw [List.flatMap_cons, List.getElem?_append_right hge]
      have hsub : (k' + 1) * L + r - (f a).length = k' * L + r := by
        rw [ha, Nat.succ_mul]; omega
      rw [hsub, List.getElem_cons_succ]
      exact ih (fun x hx => hf x (List.mem_cons_of_mem a hx)) k' hk'

private lemma validSub3EC_ne_of_share (N : ℕ) (edges : List (ℕ × ℕ)) (col : List ℕ)
    (hvalid : ∀ v < N, ∀ c < 3,
      ((List.range edges.length).filter fun i =>
        decide (col[i]?.getD 3 = c) &&
          match edges[i]? with | none => false | some e => decide (v = e.1) || decide (v = e.2)).length ≤ 1)
    (hcol : ∀ i < edges.length, col[i]?.getD 3 < 3)
    (i j : ℕ) (hi : i < edges.length) (hj : j < edges.length) (hij : i ≠ j)
    (v : ℕ) (hv : v < N)
    (hvi : v = edges[i].1 ∨ v = edges[i].2) (hvj : v = edges[j].1 ∨ v = edges[j].2) :
    col[i]?.getD 3 ≠ col[j]?.getD 3 := by
  intro heq
  set c := col[i]?.getD 3
  have hc : c < 3 := hcol i hi
  let p : ℕ → Bool := fun k =>
    decide (col[k]?.getD 3 = c) &&
      match edges[k]? with | none => false | some e => decide (v = e.1) || decide (v = e.2)
  have hle : ((List.range edges.length).filter p).length ≤ 1 := hvalid v hv c hc
  have himem : i ∈ (List.range edges.length).filter p := by
    rw [List.mem_filter, List.mem_range]
    refine ⟨hi, ?_⟩
    simp only [p, c, decide_true, Bool.true_and, List.getElem?_eq_getElem hi]
    rcases hvi with h | h <;> simp [h]
  have hjmem : j ∈ (List.range edges.length).filter p := by
    rw [List.mem_filter, List.mem_range]
    refine ⟨hj, ?_⟩
    simp only [p, c, heq.symm, decide_true, Bool.true_and, List.getElem?_eq_getElem hj]
    rcases hvj with h | h <;> simp [h]
  have hcard : ({i, j} : Finset ℕ).card ≤ ((List.range edges.length).filter p).toFinset.card :=
    Finset.card_le_card (by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> exact List.mem_toFinset.mpr (by assumption))
  rw [Finset.card_pair hij] at hcard
  have hle2 := List.toFinset_card_le ((List.range edges.length).filter p)
  omega

private lemma fin3_third_eq (x y z : Fin 3) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    z = -(x + y) := by
  revert x y z; decide

private lemma h_fin3_sound (e0 e1 e2 e3 e4 e5 e6 e7 : Fin 3)
    (h0 : e0 ≠ e1) (h1 : e0 ≠ e2) (h2 : e3 ≠ e4) (h3 : e5 ≠ e6) (h4 : e3 ≠ e7)
    (h5a : e1 ≠ e4) (h5b : e1 ≠ e5) (h5c : e4 ≠ e5)
    (h6a : e2 ≠ e6) (h6b : e2 ≠ e7) (h6c : e6 ≠ e7) :
    let a1 := -(e0 + e2)
    let a2 := -(e3 + e4)
    let b1 := -(e0 + e1)
    let b2 := -(e3 + e7)
    let tp := -(e5 + e6)
    ((a1 = a2) ↔ (b1 ≠ b2)) ∧
    (a1 ≠ a2 → tp = -(a1 + a2)) ∧
    (b1 ≠ b2 → tp = -(b1 + b2)) := by
  revert e0 e1 e2 e3 e4 e5 e6 e7; decide

private lemma c6_fin3_sound (c0 c1 c2 c3 c4 c5 : Fin 3)
    (h0 : c5 ≠ c0) (h1 : c0 ≠ c1) (h2 : c1 ≠ c2)
    (h3 : c2 ≠ c3) (h4 : c3 ≠ c4) (h5 : c4 ≠ c5) :
    -(c5 + c0) = -(c2 + c3) ∨ -(c0 + c1) = -(c3 + c4) ∨ -(c1 + c2) = -(c4 + c5) := by
  revert c0 c1 c2 c3 c4 c5; decide

private lemma h_sound_at (N : ℕ) (edges : List (ℕ × ℕ)) (col : List ℕ)
    (hvalid : ∀ v < N, ∀ c < 3,
      ((List.range edges.length).filter fun i =>
        decide (col[i]?.getD 3 = c) &&
          match edges[i]? with | none => false | some e => decide (v = e.1) || decide (v = e.2)).length ≤ 1)
    (hcol : ∀ i < edges.length, col[i]?.getD 3 < 3)
    (h base ia1 ia2 ib1 ib2 : ℕ)
    (hh : h + 6 < N) (hbase : base + 7 < edges.length)
    (hia1 : ia1 < edges.length) (hia2 : ia2 < edges.length)
    (hib1 : ib1 < edges.length) (hib2 : ib2 < edges.length)
    (hne_a1 : ia1 ≠ base ∧ ia1 ≠ base + 2)
    (hne_a2 : ia2 ≠ base + 3 ∧ ia2 ≠ base + 4)
    (hne_b1 : ib1 ≠ base ∧ ib1 ≠ base + 1)
    (hne_b2 : ib2 ≠ base + 3 ∧ ib2 ≠ base + 7)
    (he0 : edges[base]? = some (h, h + 1))
    (he1 : edges[base + 1]? = some (h, h + 5))
    (he2 : edges[base + 2]? = some (h + 1, h + 6))
    (he3 : edges[base + 3]? = some (h + 2, h + 4))
    (he4 : edges[base + 4]? = some (h + 2, h + 5))
    (he5 : edges[base + 5]? = some (h + 3, h + 5))
    (he6 : edges[base + 6]? = some (h + 3, h + 6))
    (he7 : edges[base + 7]? = some (h + 4, h + 6))
    (hta1 : h + 1 = edges[ia1].1 ∨ h + 1 = edges[ia1].2)
    (hta2 : h + 2 = edges[ia2].1 ∨ h + 2 = edges[ia2].2)
    (htb1 : h = edges[ib1].1 ∨ h = edges[ib1].2)
    (htb2 : h + 4 = edges[ib2].1 ∨ h + 4 = edges[ib2].2) :
    let fc := fun i (hi : i < edges.length) => (⟨col[i]?.getD 3, hcol i hi⟩ : Fin 3)
    let a1 := fc ia1 hia1
    let a2 := fc ia2 hia2
    let b1 := fc ib1 hib1
    let b2 := fc ib2 hib2
    let tp := -(fc (base + 5) (by omega) + fc (base + 6) (by omega))
    ((a1 = a2) ↔ (b1 ≠ b2)) ∧
    (a1 ≠ a2 → tp = -(a1 + a2)) ∧
    (b1 ≠ b2 → tp = -(b1 + b2)) := by
  have g0 : edges[base]'(by omega) = (h, h + 1) := by
    have := List.getElem?_eq_getElem (l := edges) (i := base) (by omega); rw [he0] at this; exact Option.some.inj this.symm
  have g1 : edges[base + 1]'(by omega) = (h, h + 5) := by
    have := List.getElem?_eq_getElem (l := edges) (i := base + 1) (by omega); rw [he1] at this; exact Option.some.inj this.symm
  have g2 : edges[base + 2]'(by omega) = (h + 1, h + 6) := by
    have := List.getElem?_eq_getElem (l := edges) (i := base + 2) (by omega); rw [he2] at this; exact Option.some.inj this.symm
  have g3 : edges[base + 3]'(by omega) = (h + 2, h + 4) := by
    have := List.getElem?_eq_getElem (l := edges) (i := base + 3) (by omega); rw [he3] at this; exact Option.some.inj this.symm
  have g4 : edges[base + 4]'(by omega) = (h + 2, h + 5) := by
    have := List.getElem?_eq_getElem (l := edges) (i := base + 4) (by omega); rw [he4] at this; exact Option.some.inj this.symm
  have g5 : edges[base + 5]'(by omega) = (h + 3, h + 5) := by
    have := List.getElem?_eq_getElem (l := edges) (i := base + 5) (by omega); rw [he5] at this; exact Option.some.inj this.symm
  have g6 : edges[base + 6]'(by omega) = (h + 3, h + 6) := by
    have := List.getElem?_eq_getElem (l := edges) (i := base + 6) (by omega); rw [he6] at this; exact Option.some.inj this.symm
  have g7 : edges[base + 7]'(by omega) = (h + 4, h + 6) := by
    have := List.getElem?_eq_getElem (l := edges) (i := base + 7) (by omega); rw [he7] at this; exact Option.some.inj this.symm
  let fc : (i : ℕ) → i < edges.length → Fin 3 := fun i hi => ⟨col[i]?.getD 3, hcol i hi⟩
  have fne : ∀ (i j : ℕ) (hi : i < edges.length) (hj : j < edges.length),
      i ≠ j → ∀ v < N, (v = edges[i].1 ∨ v = edges[i].2) → (v = edges[j].1 ∨ v = edges[j].2) →
      fc i hi ≠ fc j hj := by
    intro i j hi hj hij v hv hvi hvj hfeq
    exact validSub3EC_ne_of_share N edges col hvalid hcol i j hi hj hij v hv hvi hvj (congrArg Fin.val hfeq)
  set e0 := fc base (by omega)
  set e1 := fc (base + 1) (by omega)
  set e2 := fc (base + 2) (by omega)
  set e3 := fc (base + 3) (by omega)
  set e4 := fc (base + 4) (by omega)
  set e5 := fc (base + 5) (by omega)
  set e6 := fc (base + 6) (by omega)
  set e7 := fc (base + 7) (by omega)
  have h01 : e0 ≠ e1 := fne base (base + 1) (by omega) (by omega) (by omega) h (by omega) (by simp [g0]) (by simp [g1])
  have h02 : e0 ≠ e2 := fne base (base + 2) (by omega) (by omega) (by omega) (h + 1) (by omega) (by simp [g0]) (by simp [g2])
  have h34 : e3 ≠ e4 := fne (base + 3) (base + 4) (by omega) (by omega) (by omega) (h + 2) (by omega) (by simp [g3]) (by simp [g4])
  have h56 : e5 ≠ e6 := fne (base + 5) (base + 6) (by omega) (by omega) (by omega) (h + 3) (by omega) (by simp [g5]) (by simp [g6])
  have h37 : e3 ≠ e7 := fne (base + 3) (base + 7) (by omega) (by omega) (by omega) (h + 4) (by omega) (by simp [g3]) (by simp [g7])
  have h14 : e1 ≠ e4 := fne (base + 1) (base + 4) (by omega) (by omega) (by omega) (h + 5) (by omega) (by simp [g1]) (by simp [g4])
  have h15 : e1 ≠ e5 := fne (base + 1) (base + 5) (by omega) (by omega) (by omega) (h + 5) (by omega) (by simp [g1]) (by simp [g5])
  have h45 : e4 ≠ e5 := fne (base + 4) (base + 5) (by omega) (by omega) (by omega) (h + 5) (by omega) (by simp [g4]) (by simp [g5])
  have h26 : e2 ≠ e6 := fne (base + 2) (base + 6) (by omega) (by omega) (by omega) (h + 6) (by omega) (by simp [g2]) (by simp [g6])
  have h27 : e2 ≠ e7 := fne (base + 2) (base + 7) (by omega) (by omega) (by omega) (h + 6) (by omega) (by simp [g2]) (by simp [g7])
  have h67 : e6 ≠ e7 := fne (base + 6) (base + 7) (by omega) (by omega) (by omega) (h + 6) (by omega) (by simp [g6]) (by simp [g7])
  have ha1 : fc ia1 hia1 = -(e0 + e2) := fin3_third_eq e0 e2 (fc ia1 hia1) h02
    (fne base ia1 (by omega) hia1 hne_a1.1.symm (h + 1) (by omega) (by simp [g0]) hta1)
    (fne (base + 2) ia1 (by omega) hia1 hne_a1.2.symm (h + 1) (by omega) (by simp [g2]) hta1)
  have ha2 : fc ia2 hia2 = -(e3 + e4) := fin3_third_eq e3 e4 (fc ia2 hia2) h34
    (fne (base + 3) ia2 (by omega) hia2 hne_a2.1.symm (h + 2) (by omega) (by simp [g3]) hta2)
    (fne (base + 4) ia2 (by omega) hia2 hne_a2.2.symm (h + 2) (by omega) (by simp [g4]) hta2)
  have hb1 : fc ib1 hib1 = -(e0 + e1) := fin3_third_eq e0 e1 (fc ib1 hib1) h01
    (fne base ib1 (by omega) hib1 hne_b1.1.symm h (by omega) (by simp [g0]) htb1)
    (fne (base + 1) ib1 (by omega) hib1 hne_b1.2.symm h (by omega) (by simp [g1]) htb1)
  have hb2 : fc ib2 hib2 = -(e3 + e7) := fin3_third_eq e3 e7 (fc ib2 hib2) h37
    (fne (base + 3) ib2 (by omega) hib2 hne_b2.1.symm (h + 4) (by omega) (by simp [g3]) htb2)
    (fne (base + 7) ib2 (by omega) hib2 hne_b2.2.symm (h + 4) (by omega) (by simp [g7]) htb2)
  change ((fc ia1 hia1 = fc ia2 hia2) ↔ (fc ib1 hib1 ≠ fc ib2 hib2)) ∧
    (fc ia1 hia1 ≠ fc ia2 hia2 → -(e5 + e6) = -(fc ia1 hia1 + fc ia2 hia2)) ∧
    (fc ib1 hib1 ≠ fc ib2 hib2 → -(e5 + e6) = -(fc ib1 hib1 + fc ib2 hib2))
  rw [ha1, ha2, hb1, hb2]
  exact h_fin3_sound e0 e1 e2 e3 e4 e5 e6 e7 h01 h02 h34 h56 h37 h14 h15 h45 h26 h27 h67

private lemma hE_mem_bounds (h : ℕ) (e : ℕ × ℕ)
    (he : e ∈ [(h, h + 1), (h, h + 5), (h + 1, h + 6), (h + 2, h + 4),
               (h + 2, h + 5), (h + 3, h + 5), (h + 3, h + 6), (h + 4, h + 6)]) :
    h ≤ e.1 ∧ e.1 ≤ h + 6 ∧ h ≤ e.2 ∧ e.2 ≤ h + 6 ∧ e.1 ≠ e.2 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private lemma c6E_mem_bounds (bc : ℕ) (e : ℕ × ℕ)
    (he : e ∈ [(bc, bc + 1), (bc + 1, bc + 2), (bc + 2, bc + 3),
               (bc + 3, bc + 4), (bc + 4, bc + 5), (bc + 5, bc)]) :
    bc ≤ e.1 ∧ e.1 ≤ bc + 5 ∧ bc ≤ e.2 ∧ e.2 ≤ bc + 5 ∧ e.1 ≠ e.2 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private lemma h_local_complete :
    let hE := [(0, 1), (0, 5), (1, 6), (2, 4), (2, 5), (3, 5), (3, 6), (4, 6)]
    let hCols : Fin 7 → List ℕ := fun m => match m.val with
      | 0 => [1, 2, 2, 2, 1, 0, 1, 0]
      | 1 => [1, 2, 2, 2, 0, 1, 0, 1]
      | 2 => [2, 0, 1, 1, 2, 1, 2, 0]
      | 3 => [2, 1, 0, 1, 0, 2, 1, 2]
      | 4 => [1, 2, 0, 2, 1, 0, 2, 1]
      | 5 => [0, 2, 1, 1, 0, 1, 0, 2]
      | _ => [1, 2, 0, 0, 1, 0, 1, 2]
    let hIn : Fin 7 → ℕ × ℕ := fun m => match m.val with
      | 0 => (0, 0) | 1 => (0, 1) | 2 => (0, 0) | 3 => (1, 2)
      | 4 => (2, 0) | 5 => (2, 2) | _ => (2, 2)
    let hOut : Fin 7 → ℕ × ℕ := fun m => match m.val with
      | 0 => (0, 1) | 1 => (0, 0) | 2 => (1, 2) | 3 => (0, 0)
      | 4 => (0, 0) | 5 => (1, 0) | _ => (0, 1)
    let tapM : Fin 7 → ℕ := fun m => match m.val with
      | 0 => 2 | 1 => 2 | 2 => 0 | 3 => 0 | 4 => 1 | 5 => 2 | _ => 2
    let loc := fun m : Fin 7 =>
      [((10, 1), (hIn m).1), ((11, 2), (hIn m).2)] ++ hE.zip (hCols m) ++
      [((0, 12), (hOut m).1), ((4, 13), (hOut m).2)]
    (∀ m : Fin 7, ∀ d : Fin 7, ∀ c : Fin 3,
      ((loc m).filter fun ec => decide (ec.2 = c.val) && (decide (d.val = ec.1.1) || decide (d.val = ec.1.2))).length ≤ 1) ∧
    (∀ m : Fin 7,
      ((loc m).filter fun ec => decide (ec.2 = tapM m) && (decide (3 = ec.1.1) || decide (3 = ec.1.2))).length = 0) := by
  decide

private lemma c6_local_complete :
    let c6E := [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0)]
    let c6C : Fin 3 → List ℕ := fun rs => match rs.val with
      | 0 => [2, 0, 2, 1, 2, 1]
      | 1 => [1, 2, 0, 2, 1, 2]
      | _ => [0, 2, 1, 2, 1, 2]
    let pOut : Fin 3 → List ((ℕ × ℕ) × ℕ) := fun rs => match rs.val with
      | 0 => [((10, 0), 0), ((13, 3), 0), ((11, 1), 1), ((14, 4), 0), ((12, 2), 1), ((15, 5), 0)]
      | 1 => [((10, 0), 0), ((13, 3), 1), ((11, 1), 0), ((14, 4), 0), ((12, 2), 1), ((15, 5), 0)]
      | _ => [((10, 0), 1), ((13, 3), 0), ((11, 1), 1), ((14, 4), 0), ((12, 2), 0), ((15, 5), 0)]
    ∀ rs : Fin 3, ∀ d : Fin 6, ∀ c : Fin 3,
      (((c6E.zip (c6C rs) ++ pOut rs).filter fun ec =>
        decide (ec.2 = c.val) && (decide (d.val = ec.1.1) || decide (d.val = ec.1.2))).length ≤ 1) := by
  decide

private lemma edge_pred_congr {u1 u2 a1 b1 a2 b2 c1 c2 : ℕ}
    (ha : u1 = a1 ↔ u2 = a2) (hb : u1 = b1 ↔ u2 = b2) :
    (decide (c1 = c2) && (decide (u1 = a1) || decide (u1 = b1))) =
    (decide (c1 = c2) && (decide (u2 = a2) || decide (u2 = b2))) := by
  simp only [ha, hb]

private lemma h_zip_shift_len (h x1 x2 y1 y2 d c a1 a2 b1 b2 : ℕ) (cs : List ℕ) (hcs : cs.length = 8)
    (hd : d < 7) (hx1 : x1 ≠ h + d) (hx2 : x2 ≠ h + d) (hy1 : y1 ≠ h + d) (hy2 : y2 ≠ h + d) :
    (([((x1, h + 1), a1), ((x2, h + 2), a2)] ++
      [(h, h + 1), (h, h + 5), (h + 1, h + 6), (h + 2, h + 4),
       (h + 2, h + 5), (h + 3, h + 5), (h + 3, h + 6), (h + 4, h + 6)].zip cs ++
      [((h, y1), b1), ((h + 4, y2), b2)]).filter fun (ec : (ℕ × ℕ) × ℕ) =>
        decide (ec.2 = c) && (decide (h + d = ec.1.1) || decide (h + d = ec.1.2))).length =
    (([((10, 1), a1), ((11, 2), a2)] ++
      [(0, 1), (0, 5), (1, 6), (2, 4), (2, 5), (3, 5), (3, 6), (4, 6)].zip cs ++
      [((0, 12), b1), ((4, 13), b2)]).filter fun (ec : (ℕ × ℕ) × ℕ) =>
        decide (ec.2 = c) && (decide (d = ec.1.1) || decide (d = ec.1.2))).length := by
  rcases cs with _ | ⟨c0, _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, _ | ⟨c4, _ | ⟨c5, _ | ⟨c6, _ | ⟨c7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at hcs
  apply filter_length_eq_of_zip
  · rfl
  · intro i hi1 _
    have hi12 : i < 12 := hi1
    interval_cases i <;>
      (simp only [List.zip_cons_cons, List.zip_nil_right, List.cons_append, List.nil_append,
        List.getElem_cons_zero, List.getElem_cons_succ];
       exact edge_pred_congr (by omega) (by omega))

private lemma c6_zip_shift_len (bc y0 y1 y2 y3 y4 y5 d c p0 p1 p2 p3 p4 p5 : ℕ) (cs : List ℕ) (hcs : cs.length = 6)
    (hd : d < 6) (hy0 : y0 ≠ bc + d) (hy1 : y1 ≠ bc + d) (hy2 : y2 ≠ bc + d)
    (hy3 : y3 ≠ bc + d) (hy4 : y4 ≠ bc + d) (hy5 : y5 ≠ bc + d) :
    (([(bc, bc + 1), (bc + 1, bc + 2), (bc + 2, bc + 3),
       (bc + 3, bc + 4), (bc + 4, bc + 5), (bc + 5, bc)].zip cs ++
      [((y0, bc), p0), ((y3, bc + 3), p3), ((y1, bc + 1), p1),
       ((y4, bc + 4), p4), ((y2, bc + 2), p2), ((y5, bc + 5), p5)]).filter fun (ec : (ℕ × ℕ) × ℕ) =>
        decide (ec.2 = c) && (decide (bc + d = ec.1.1) || decide (bc + d = ec.1.2))).length =
    (([(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0)].zip cs ++
      [((10, 0), p0), ((13, 3), p3), ((11, 1), p1),
       ((14, 4), p4), ((12, 2), p2), ((15, 5), p5)]).filter fun (ec : (ℕ × ℕ) × ℕ) =>
        decide (ec.2 = c) && (decide (d = ec.1.1) || decide (d = ec.1.2))).length := by
  rcases cs with _ | ⟨c0, _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, _ | ⟨c4, _ | ⟨c5, _ | _⟩⟩⟩⟩⟩⟩ <;> simp at hcs
  apply filter_length_eq_of_zip
  · rfl
  · intro i hi1 _
    have hi12 : i < 12 := hi1
    interval_cases i <;>
      (simp only [List.zip_cons_cons, List.zip_nil_right, List.cons_append, List.nil_append,
        List.getElem_cons_zero, List.getElem_cons_succ];
       exact edge_pred_congr (by omega) (by omega))

private lemma h_shifted_complete (m : Fin 7) (h x1 x2 y1 y2 d c : ℕ)
    (hd : d < 7) (hc : c < 3)
    (hx1 : x1 ≠ h + d) (hx2 : x2 ≠ h + d) (hy1 : y1 ≠ h + d) (hy2 : y2 ≠ h + d) :
    let hE := [(h, h + 1), (h, h + 5), (h + 1, h + 6), (h + 2, h + 4),
               (h + 2, h + 5), (h + 3, h + 5), (h + 3, h + 6), (h + 4, h + 6)]
    let hCols : Fin 7 → List ℕ := fun m => match m.val with
      | 0 => [1, 2, 2, 2, 1, 0, 1, 0]
      | 1 => [1, 2, 2, 2, 0, 1, 0, 1]
      | 2 => [2, 0, 1, 1, 2, 1, 2, 0]
      | 3 => [2, 1, 0, 1, 0, 2, 1, 2]
      | 4 => [1, 2, 0, 2, 1, 0, 2, 1]
      | 5 => [0, 2, 1, 1, 0, 1, 0, 2]
      | _ => [1, 2, 0, 0, 1, 0, 1, 2]
    let hIn : Fin 7 → ℕ × ℕ := fun m => match m.val with
      | 0 => (0, 0) | 1 => (0, 1) | 2 => (0, 0) | 3 => (1, 2)
      | 4 => (2, 0) | 5 => (2, 2) | _ => (2, 2)
    let hOut : Fin 7 → ℕ × ℕ := fun m => match m.val with
      | 0 => (0, 1) | 1 => (0, 0) | 2 => (1, 2) | 3 => (0, 0)
      | 4 => (0, 0) | 5 => (1, 0) | _ => (0, 1)
    let tapM : Fin 7 → ℕ := fun m => match m.val with
      | 0 => 2 | 1 => 2 | 2 => 0 | 3 => 0 | 4 => 1 | 5 => 2 | _ => 2
    let sh := [((x1, h + 1), (hIn m).1), ((x2, h + 2), (hIn m).2)] ++ hE.zip (hCols m) ++
              [((h, y1), (hOut m).1), ((h + 4, y2), (hOut m).2)]
    ((sh.filter fun ec => decide (ec.2 = c) && (decide (h + d = ec.1.1) || decide (h + d = ec.1.2))).length ≤ 1) ∧
    (d = 3 → c = tapM m →
      (sh.filter fun ec => decide (ec.2 = c) && (decide (h + d = ec.1.1) || decide (h + d = ec.1.2))).length = 0) := by
  have ⟨h1, h2⟩ := h_local_complete
  have hlen : (match m.val with
      | 0 => [1, 2, 2, 2, 1, 0, 1, 0] | 1 => [1, 2, 2, 2, 0, 1, 0, 1]
      | 2 => [2, 0, 1, 1, 2, 1, 2, 0] | 3 => [2, 1, 0, 1, 0, 2, 1, 2]
      | 4 => [1, 2, 0, 2, 1, 0, 2, 1] | 5 => [0, 2, 1, 1, 0, 1, 0, 2]
      | _ => [1, 2, 0, 0, 1, 0, 1, 2]).length = 8 := by fin_cases m <;> rfl
  refine ⟨?_, ?_⟩
  · rw [h_zip_shift_len h x1 x2 y1 y2 d c _ _ _ _ _ hlen hd hx1 hx2 hy1 hy2]
    exact h1 m ⟨d, hd⟩ ⟨c, hc⟩
  · intro rfl rfl
    rw [h_zip_shift_len h x1 x2 y1 y2 3 _ _ _ _ _ _ hlen hd hx1 hx2 hy1 hy2]
    exact h2 m

private lemma c6_shifted_complete (rs : Fin 3) (bc y0 y1 y2 y3 y4 y5 d c : ℕ)
    (hd : d < 6) (hc : c < 3)
    (hy0 : y0 ≠ bc + d) (hy1 : y1 ≠ bc + d) (hy2 : y2 ≠ bc + d)
    (hy3 : y3 ≠ bc + d) (hy4 : y4 ≠ bc + d) (hy5 : y5 ≠ bc + d) :
    let c6E := [(bc, bc + 1), (bc + 1, bc + 2), (bc + 2, bc + 3),
                (bc + 3, bc + 4), (bc + 4, bc + 5), (bc + 5, bc)]
    let c6C : Fin 3 → List ℕ := fun rs => match rs.val with
      | 0 => [2, 0, 2, 1, 2, 1]
      | 1 => [1, 2, 0, 2, 1, 2]
      | _ => [0, 2, 1, 2, 1, 2]
    let pOut : Fin 3 → List ((ℕ × ℕ) × ℕ) := fun rs => match rs.val with
      | 0 => [((y0, bc), 0), ((y3, bc + 3), 0), ((y1, bc + 1), 1), ((y4, bc + 4), 0), ((y2, bc + 2), 1), ((y5, bc + 5), 0)]
      | 1 => [((y0, bc), 0), ((y3, bc + 3), 1), ((y1, bc + 1), 0), ((y4, bc + 4), 0), ((y2, bc + 2), 1), ((y5, bc + 5), 0)]
      | _ => [((y0, bc), 1), ((y3, bc + 3), 0), ((y1, bc + 1), 1), ((y4, bc + 4), 0), ((y2, bc + 2), 0), ((y5, bc + 5), 0)]
    ((c6E.zip (c6C rs) ++ pOut rs).filter fun ec =>
      decide (ec.2 = c) && (decide (bc + d = ec.1.1) || decide (bc + d = ec.1.2))).length ≤ 1 := by
  have h1 := c6_local_complete rs ⟨d, hd⟩ ⟨c, hc⟩
  fin_cases rs
  · simpa only [c6_zip_shift_len bc y0 y1 y2 y3 y4 y5 d c 0 1 1 0 0 0 [2, 0, 2, 1, 2, 1] rfl hd hy0 hy1 hy2 hy3 hy4 hy5] using h1
  · simpa only [c6_zip_shift_len bc y0 y1 y2 y3 y4 y5 d c 0 0 1 1 0 0 [1, 2, 0, 2, 1, 2] rfl hd hy0 hy1 hy2 hy3 hy4 hy5] using h1
  · simpa only [c6_zip_shift_len bc y0 y1 y2 y3 y4 y5 d c 1 1 0 0 0 0 [0, 2, 1, 2, 1, 2] rfl hd hy0 hy1 hy2 hy3 hy4 hy5] using h1

private lemma var_modes_ok :
    let hIn : Fin 7 → ℕ × ℕ := fun m => match m.val with
      | 0 => (0, 0) | 1 => (0, 1) | 2 => (0, 0) | 3 => (1, 2)
      | 4 => (2, 0) | 5 => (2, 2) | _ => (2, 2)
    let hOut : Fin 7 → ℕ × ℕ := fun m => match m.val with
      | 0 => (0, 1) | 1 => (0, 0) | 2 => (1, 2) | 3 => (0, 0)
      | 4 => (0, 0) | 5 => (1, 0) | _ => (0, 1)
    let tapM : Fin 7 → ℕ := fun m => match m.val with
      | 0 => 2 | 1 => 2 | 2 => 0 | 3 => 0 | 4 => 1 | 5 => 2 | _ => 2
    let blkM : Bool → Bool → ℕ → Fin 7 := fun isT act j =>
      if !isT then (if j % 2 = 0 then 1 else 0)
      else if act then (if j = 0 then 0 else if j = 1 then 1 else if j = 2 then 2 else 3)
      else (if j % 2 = 0 then 0 else 1)
    let vM : Bool → Bool → Bool → ℕ → Fin 7 := fun val b0 b1 k =>
      if k < 4 then blkM val b0 k
      else if k < 8 then blkM val b1 (k - 4)
      else if k = 8 then (if val then 0 else 1)
      else if k < 13 then blkM (!val) b0 (k - 9)
      else blkM (!val) b1 (k - 13)
    (∀ val b0 b1 : Bool, hIn (vM val b0 b1 0) = if val then (0, 0) else (0, 1)) ∧
    (∀ val b0 b1 : Bool, ∀ k : Fin 16, hOut (vM val b0 b1 k.val) = hIn (vM val b0 b1 (k.val + 1))) ∧
    (∀ val b0 b1 : Bool, ∀ s : Fin 4,
      let blk := if s.val < 2 then 4 * s.val else 4 * s.val + 1
      let act := match s.val with | 0 => val && b0 | 1 => val && b1 | 2 => (!val) && b0 | _ => (!val) && b1
      tapM (vM val b0 b1 (blk + 1)) = 2 ∧
      tapM (vM val b0 b1 (blk + 2)) = if act then 0 else 2) := by
  decide

private lemma tap_inj_and_bounds (n l1 l2 : ℕ) (h1 : l1 < 4 * n) (_h2 : l2 < 4 * n) :
    let b1 := if l1 % 4 < 2 then 4 * (l1 % 4) else 4 * (l1 % 4) + 1
    let b2 := if l2 % 4 < 2 then 4 * (l2 % 4) else 4 * (l2 % 4) + 1
    123 * (l1 / 4) + 7 * b1 + 12 < 123 * n ∧
    123 * (l1 / 4) + 7 * b1 + 19 < 123 * n ∧
    (123 * (l1 / 4) + 7 * b1 + 12 = 123 * (l2 / 4) + 7 * b2 + 12 ↔ l1 = l2) ∧
    (123 * (l1 / 4) + 7 * b1 + 19 = 123 * (l2 / 4) + 7 * b2 + 19 ↔ l1 = l2) ∧
    123 * (l1 / 4) + 7 * b1 + 12 ≠ 123 * (l2 / 4) + 7 * b2 + 19 := by
  dsimp only
  have hs1 : l1 % 4 = 0 ∨ l1 % 4 = 1 ∨ l1 % 4 = 2 ∨ l1 % 4 = 3 := by omega
  have hs2 : l2 % 4 = 0 ∨ l2 % 4 = 1 ∨ l2 % 4 = 2 ∨ l2 % 4 = 3 := by omega
  rcases hs1 with h1' | h1' | h1' | h1' <;> rcases hs2 with h2' | h2' | h2' | h2' <;>
    simp only [h1', h2'] <;> norm_num <;> omega

private lemma nodup_flatMap_triple_unique (clauses : List (ℕ × ℕ × ℕ))
    (hnd : (clauses.flatMap fun c => [c.1, c.2.1, c.2.2]).Nodup)
    (ci1 ci2 r1 r2 : ℕ) (hci1 : ci1 < clauses.length) (hci2 : ci2 < clauses.length)
    (hr1 : r1 < 3) (hr2 : r2 < 3)
    (heq : ([clauses[ci1].1, clauses[ci1].2.1, clauses[ci1].2.2][r1]?) =
           ([clauses[ci2].1, clauses[ci2].2.1, clauses[ci2].2.2][r2]?)) :
    ci1 = ci2 ∧ r1 = r2 := by
  let f : (ℕ × ℕ × ℕ) → List ℕ := fun c => [c.1, c.2.1, c.2.2]
  have hf : ∀ c ∈ clauses, (f c).length = 3 := fun _ _ => rfl
  have hlen : (clauses.flatMap f).length = clauses.length * 3 := flatMap_length_const clauses f 3 hf
  have hidx1 : ci1 * 3 + r1 < (clauses.flatMap f).length := by omega
  have hidx2 : ci2 * 3 + r2 < (clauses.flatMap f).length := by omega
  have hg1 : (clauses.flatMap f)[ci1 * 3 + r1]? = (f clauses[ci1])[r1]? :=
    getElem?_flatMap_const clauses f 3 hf ci1 r1 hci1 hr1
  have hg2 : (clauses.flatMap f)[ci2 * 3 + r2]? = (f clauses[ci2])[r2]? :=
    getElem?_flatMap_const clauses f 3 hf ci2 r2 hci2 hr2
  have hsome : (clauses.flatMap f)[ci1 * 3 + r1] = (clauses.flatMap f)[ci2 * 3 + r2] := by
    have hq : (clauses.flatMap f)[ci1 * 3 + r1]? = (clauses.flatMap f)[ci2 * 3 + r2]? := by
      rw [hg1, hg2]; exact heq
    rw [List.getElem?_eq_getElem hidx1, List.getElem?_eq_getElem hidx2] at hq
    exact Option.some.inj hq
  have hind := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd)
    (a₁ := ⟨ci1 * 3 + r1, hidx1⟩) (a₂ := ⟨ci2 * 3 + r2, hidx2⟩) hsome)
  dsimp only at hind
  omega

private lemma filter_tap_pair_len (t1 t2 w1 w2 c1 c2 u c : ℕ)
    (hw1 : u ≠ w1) (hw2 : u ≠ w2) :
    (u = t1 → u ≠ t2 →
      ([((t1, w1), c1), ((t2, w2), c2)].filter fun ec =>
        decide (ec.2 = c) && (decide (u = ec.1.1) || decide (u = ec.1.2))).length =
        if c = c1 then 1 else 0) ∧
    (u = t2 → u ≠ t1 →
      ([((t1, w1), c1), ((t2, w2), c2)].filter fun ec =>
        decide (ec.2 = c) && (decide (u = ec.1.1) || decide (u = ec.1.2))).length =
        if c = c2 then 1 else 0) := by
  constructor
  · intro h1 h2; subst h1
    simp only [List.filter_cons, List.filter_nil, decide_true, Bool.true_or, Bool.and_true,
      h2, hw2, decide_false, Bool.or_self, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    by_cases hc1 : c = c1
    · rw [if_pos hc1, hc1]; simp
    · rw [if_neg hc1]; have hne : c1 ≠ c := Ne.symm hc1; simp [hne]
  · intro h2 h1; subst h2
    simp only [List.filter_cons, List.filter_nil, decide_true, Bool.true_or, Bool.and_true,
      h1, hw1, decide_false, Bool.or_self, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    by_cases hc2 : c = c2
    · rw [if_pos hc2, hc2]; simp
    · rw [if_neg hc2]; have hne : c2 ≠ c := Ne.symm hc2; simp [hne]

private lemma clE_local_complete (bc : ℕ) (rs : Fin 3) (t10 t20 t11 t21 t12 t22 j c : ℕ)
    (hj : j < 27) (hc : c < 3)
    (ht10 : t10 < bc) (ht20 : t20 < bc) (ht11 : t11 < bc)
    (ht21 : t21 < bc) (ht12 : t12 < bc) (ht22 : t22 < bc) :
    let hE := fun h : ℕ =>
      [(h, h + 1), (h, h + 5), (h + 1, h + 6), (h + 2, h + 4),
       (h + 2, h + 5), (h + 3, h + 5), (h + 3, h + 6), (h + 4, h + 6)]
    let connE := fun (r t1 t2 : ℕ) =>
      let h := bc + 6 + 7 * r
      (t1, h + 1) :: (t2, h + 2) :: (hE h ++ [(h, bc + r), (h + 4, bc + r + 3)])
    let c6E := [(bc, bc + 1), (bc + 1, bc + 2), (bc + 2, bc + 3),
                (bc + 3, bc + 4), (bc + 4, bc + 5), (bc + 5, bc)]
    let hCols : Fin 7 → List ℕ := fun mo => match mo.val with
      | 0 => [1, 2, 2, 2, 1, 0, 1, 0] | 1 => [1, 2, 2, 2, 0, 1, 0, 1]
      | 2 => [2, 0, 1, 1, 2, 1, 2, 0] | 3 => [2, 1, 0, 1, 0, 2, 1, 2]
      | 4 => [1, 2, 0, 2, 1, 0, 2, 1] | 5 => [0, 2, 1, 1, 0, 1, 0, 2]
      | _ => [1, 2, 0, 0, 1, 0, 1, 2]
    let hIn : Fin 7 → ℕ × ℕ := fun mo => match mo.val with
      | 0 => (0, 0) | 1 => (0, 1) | 2 => (0, 0) | 3 => (1, 2)
      | 4 => (2, 0) | 5 => (2, 2) | _ => (2, 2)
    let hOut : Fin 7 → ℕ × ℕ := fun mo => match mo.val with
      | 0 => (0, 1) | 1 => (0, 0) | 2 => (1, 2) | 3 => (0, 0)
      | 4 => (0, 0) | 5 => (1, 0) | _ => (0, 1)
    let c6C : Fin 3 → List ℕ := fun rs => match rs.val with
      | 0 => [2, 0, 2, 1, 2, 1] | 1 => [1, 2, 0, 2, 1, 2] | _ => [0, 2, 1, 2, 1, 2]
    let connM : Fin 3 → ℕ → Fin 7 := fun rs r =>
      if r = rs.val then 4 else if rs.val = 1 ∧ r = 0 then 6 else 5
    let connC : ℕ → List ℕ := fun r =>
      let mo := connM rs r
      [(hIn mo).1, (hIn mo).2] ++ hCols mo ++ [(hOut mo).1, (hOut mo).2]
    let es := c6E ++ connE 0 t10 t20 ++ connE 1 t11 t21 ++ connE 2 t12 t22
    let cs := c6C rs ++ connC 0 ++ connC 1 ++ connC 2
    ((es.zip cs).filter fun ec =>
      decide (ec.2 = c) && (decide (bc + j = ec.1.1) || decide (bc + j = ec.1.2))).length ≤ 1 := by
  dsimp only
  set u := bc + j
  let pred : (ℕ × ℕ) × ℕ → Bool := fun ec => decide (ec.2 = c) && (decide (u = ec.1.1) || decide (u = ec.1.2))
  let hE : ℕ → List (ℕ × ℕ) := fun h =>
    [(h, h + 1), (h, h + 5), (h + 1, h + 6), (h + 2, h + 4),
     (h + 2, h + 5), (h + 3, h + 5), (h + 3, h + 6), (h + 4, h + 6)]
  let connE : ℕ → ℕ → ℕ → List (ℕ × ℕ) := fun r t1 t2 =>
    let h := bc + 6 + 7 * r
    (t1, h + 1) :: (t2, h + 2) :: (hE h ++ [(h, bc + r), (h + 4, bc + r + 3)])
  let hCols : Fin 7 → List ℕ := fun mo => match mo.val with
    | 0 => [1, 2, 2, 2, 1, 0, 1, 0] | 1 => [1, 2, 2, 2, 0, 1, 0, 1]
    | 2 => [2, 0, 1, 1, 2, 1, 2, 0] | 3 => [2, 1, 0, 1, 0, 2, 1, 2]
    | 4 => [1, 2, 0, 2, 1, 0, 2, 1] | 5 => [0, 2, 1, 1, 0, 1, 0, 2]
    | _ => [1, 2, 0, 0, 1, 0, 1, 2]
  let hIn : Fin 7 → ℕ × ℕ := fun mo => match mo.val with
    | 0 => (0, 0) | 1 => (0, 1) | 2 => (0, 0) | 3 => (1, 2)
    | 4 => (2, 0) | 5 => (2, 2) | _ => (2, 2)
  let hOut : Fin 7 → ℕ × ℕ := fun mo => match mo.val with
    | 0 => (0, 1) | 1 => (0, 0) | 2 => (1, 2) | 3 => (0, 0)
    | 4 => (0, 0) | 5 => (1, 0) | _ => (0, 1)
  let c6C : Fin 3 → List ℕ := fun rs => match rs.val with
    | 0 => [2, 0, 2, 1, 2, 1] | 1 => [1, 2, 0, 2, 1, 2] | _ => [0, 2, 1, 2, 1, 2]
  let connM : Fin 3 → ℕ → Fin 7 := fun rs r =>
    if r = rs.val then 4 else if rs.val = 1 ∧ r = 0 then 6 else 5
  let connC : ℕ → List ℕ := fun r =>
    let mo := connM rs r
    [(hIn mo).1, (hIn mo).2] ++ hCols mo ++ [(hOut mo).1, (hOut mo).2]
  have hhCols_len : ∀ mo : Fin 7, (hCols mo).length = 8 := by intro mo; fin_cases mo <;> rfl
  have hc6C_len : (c6C rs).length = 6 := by fin_cases rs <;> rfl
  have hconnE_len : ∀ r t1 t2, (connE r t1 t2).length = 12 := fun _ _ _ => by simp [connE, hE]
  have hconnC_len : ∀ r, (connC r).length = 12 := fun _ => by simp [connC, hhCols_len]
  have hc6_len_eq : ([(bc, bc + 1), (bc + 1, bc + 2), (bc + 2, bc + 3),
      (bc + 3, bc + 4), (bc + 4, bc + 5), (bc + 5, bc)]).length = (c6C rs).length := by simp [hc6C_len]
  change (((( [(bc, bc + 1), (bc + 1, bc + 2), (bc + 2, bc + 3),
               (bc + 3, bc + 4), (bc + 4, bc + 5), (bc + 5, bc)] ++
      connE 0 t10 t20 ++ connE 1 t11 t21 ++ connE 2 t12 t22).zip
      (c6C rs ++ connC 0 ++ connC 1 ++ connC 2)).filter pred).length) ≤ 1
  rw [zip_filter_append _ _ _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, hc6C_len, hconnE_len, hconnC_len]),
      zip_filter_append _ _ _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, hc6C_len, hconnE_len, hconnC_len]),
      zip_filter_append _ _ _ _ hc6_len_eq]
  by_cases hj6 : j < 6
  · have hconn_out_only : ∀ r t1 t2, r < 3 → t1 < bc → t2 < bc →
        (((connE r t1 t2).zip (connC r)).filter pred).length =
        (([((bc + 6 + 7 * r, bc + r), (hOut (connM rs r)).1),
           ((bc + 6 + 7 * r + 4, bc + r + 3), (hOut (connM rs r)).2)]).filter pred).length := by
      intro r t1 t2 hr ht1 ht2
      have h1 : connE r t1 t2 =
          ((t1, bc + 6 + 7 * r + 1) :: (t2, bc + 6 + 7 * r + 2) :: hE (bc + 6 + 7 * r)) ++
          [(bc + 6 + 7 * r, bc + r), (bc + 6 + 7 * r + 4, bc + r + 3)] := rfl
      have h2 : connC r =
          ([(hIn (connM rs r)).1, (hIn (connM rs r)).2] ++ hCols (connM rs r)) ++
          [(hOut (connM rs r)).1, (hOut (connM rs r)).2] := rfl
      rw [h1, h2, zip_filter_append _ _ _ _ (by simp [hE, hhCols_len])]
      have hz : ((((t1, bc + 6 + 7 * r + 1) :: (t2, bc + 6 + 7 * r + 2) :: hE (bc + 6 + 7 * r)).zip
          ([(hIn (connM rs r)).1, (hIn (connM rs r)).2] ++ hCols (connM rs r))).filter pred).length = 0 :=
        filter_zip_zero_of_ne _ _ u c (fun e he => by
          simp only [List.mem_cons] at he
          rcases he with rfl | rfl | he'
          · omega
          · omega
          · have := hE_mem_bounds (bc + 6 + 7 * r) e he'; omega)
      rw [hz, zero_add]; rfl
    rw [hconn_out_only 0 t10 t20 (by omega) ht10 ht20,
        hconn_out_only 1 t11 t21 (by omega) ht11 ht21,
        hconn_out_only 2 t12 t22 (by omega) ht12 ht22]
    have hc6_main := c6_shifted_complete rs bc
      (bc + 6) (bc + 13) (bc + 20) (bc + 10) (bc + 17) (bc + 24) j c
      hj6 hc (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have hrearr :
        (([(bc, bc + 1), (bc + 1, bc + 2), (bc + 2, bc + 3),
           (bc + 3, bc + 4), (bc + 4, bc + 5), (bc + 5, bc)].zip (c6C rs)).filter pred).length +
        (([((bc + 6, bc), (hOut (connM rs 0)).1), ((bc + 10, bc + 3), (hOut (connM rs 0)).2)]).filter pred).length +
        (([((bc + 13, bc + 1), (hOut (connM rs 1)).1), ((bc + 17, bc + 4), (hOut (connM rs 1)).2)]).filter pred).length +
        (([((bc + 20, bc + 2), (hOut (connM rs 2)).1), ((bc + 24, bc + 5), (hOut (connM rs 2)).2)]).filter pred).length =
        (([(bc, bc + 1), (bc + 1, bc + 2), (bc + 2, bc + 3),
           (bc + 3, bc + 4), (bc + 4, bc + 5), (bc + 5, bc)].zip (c6C rs) ++
          (match rs.val with
            | 0 => [((bc + 6, bc), 0), ((bc + 10, bc + 3), 0), ((bc + 13, bc + 1), 1),
                    ((bc + 17, bc + 4), 0), ((bc + 20, bc + 2), 1), ((bc + 24, bc + 5), 0)]
            | 1 => [((bc + 6, bc), 0), ((bc + 10, bc + 3), 1), ((bc + 13, bc + 1), 0),
                    ((bc + 17, bc + 4), 0), ((bc + 20, bc + 2), 1), ((bc + 24, bc + 5), 0)]
            | _ => [((bc + 6, bc), 1), ((bc + 10, bc + 3), 0), ((bc + 13, bc + 1), 1),
                    ((bc + 17, bc + 4), 0), ((bc + 20, bc + 2), 0), ((bc + 24, bc + 5), 0)])).filter pred).length := by
      rw [List.filter_append, List.length_append]
      have hrs : rs.val = 0 ∨ rs.val = 1 ∨ rs.val = 2 := by omega
      rcases hrs with hrs0 | hrs1 | hrs2
      · have h0 : hOut (connM rs 0) = (0, 0) := by simp [connM, hOut, hrs0]
        have h1 : hOut (connM rs 1) = (1, 0) := by simp [connM, hOut, hrs0]
        have h2 : hOut (connM rs 2) = (1, 0) := by simp [connM, hOut, hrs0]
        simp only [hrs0, h0, h1, h2, ← List.length_append, ← List.filter_append, List.append_assoc]; rfl
      · have h0 : hOut (connM rs 0) = (0, 1) := by simp [connM, hOut, hrs1]
        have h1 : hOut (connM rs 1) = (0, 0) := by simp [connM, hOut, hrs1]
        have h2 : hOut (connM rs 2) = (1, 0) := by simp [connM, hOut, hrs1]
        simp only [hrs1, h0, h1, h2, ← List.length_append, ← List.filter_append, List.append_assoc]; rfl
      · have h0 : hOut (connM rs 0) = (1, 0) := by simp [connM, hOut, hrs2]
        have h1 : hOut (connM rs 1) = (1, 0) := by simp [connM, hOut, hrs2]
        have h2 : hOut (connM rs 2) = (0, 0) := by simp [connM, hOut, hrs2]
        simp only [hrs2, h0, h1, h2, ← List.length_append, ← List.filter_append, List.append_assoc]; rfl
    rw [show bc + 6 + 7 * 0 = bc + 6 by omega, show bc + 6 + 7 * 1 = bc + 13 by omega,
        show bc + 6 + 7 * 2 = bc + 20 by omega, show bc + 6 + 4 = bc + 10 by omega,
        show bc + 13 + 4 = bc + 17 by omega, show bc + 20 + 4 = bc + 24 by omega,
        show bc + 0 = bc by omega, show bc + 0 + 3 = bc + 3 by omega,
        show bc + 1 + 3 = bc + 4 by omega, show bc + 2 + 3 = bc + 5 by omega]
    rw [hrearr]; exact hc6_main
  · set r := (j - 6) / 7; set d := (j - 6) % 7
    have hr3 : r < 3 := by omega
    have hd7 : d < 7 := by omega
    have hu_h : u = (bc + 6 + 7 * r) + d := by omega
    have hc6_z : (([(bc, bc + 1), (bc + 1, bc + 2), (bc + 2, bc + 3),
         (bc + 3, bc + 4), (bc + 4, bc + 5), (bc + 5, bc)].zip (c6C rs)).filter pred).length = 0 :=
      filter_zip_zero_of_ne _ _ u c (fun e he => by have := c6E_mem_bounds bc e he; omega)
    have hconn_z : ∀ r' t1 t2, r' < 3 → r' ≠ r → t1 < bc → t2 < bc →
        (((connE r' t1 t2).zip (connC r')).filter pred).length = 0 := by
      intro r' t1 t2 hr' hne ht1 ht2
      exact filter_zip_zero_of_ne _ _ u c (fun e he => by
        simp only [connE, List.mem_cons] at he
        rcases he with rfl | rfl | he'
        · omega
        · omega
        · rcases List.mem_append.mp he' with hh | ho
          · have := hE_mem_bounds (bc + 6 + 7 * r') e hh; omega
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho; rcases ho with rfl | rfl <;> omega)
    have hconn_main : ∀ t1 t2, t1 < bc → t2 < bc → (((connE r t1 t2).zip (connC r)).filter pred).length ≤ 1 := by
      intro t1 t2 ht1 ht2
      have hzp : (connE r t1 t2).zip (connC r) =
          [((t1, (bc + 6 + 7 * r) + 1), (hIn (connM rs r)).1),
           ((t2, (bc + 6 + 7 * r) + 2), (hIn (connM rs r)).2)] ++
          (hE (bc + 6 + 7 * r)).zip (hCols (connM rs r)) ++
          [((bc + 6 + 7 * r, bc + r), (hOut (connM rs r)).1),
           ((bc + 6 + 7 * r + 4, bc + r + 3), (hOut (connM rs r)).2)] := by
        dsimp only [connE, connC]
        simp only [List.cons_append, List.nil_append, List.zip_cons_cons]
        rw [List.zip_append (by simp [hE, hhCols_len])]; rfl
      rw [hzp]
      have hsh := (h_shifted_complete (connM rs r) (bc + 6 + 7 * r) t1 t2 (bc + r) (bc + r + 3) d c
        hd7 hc (by omega) (by omega) (by omega) (by omega)).1
      have h_u : pred = fun ec => decide (ec.2 = c) &&
          (decide ((bc + 6 + 7 * r) + d = ec.1.1) || decide ((bc + 6 + 7 * r) + d = ec.1.2)) := by
        funext ec; simp [pred, hu_h]
      rw [h_u]; exact hsh
    rw [hc6_z, zero_add]
    have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases hr_cases with hr0 | hr1 | hr2
    · rw [hconn_z 1 t11 t21 (by omega) (by omega) ht11 ht21, hconn_z 2 t12 t22 (by omega) (by omega) ht12 ht22, add_zero, add_zero]
      simpa [hr0] using hconn_main t10 t20 ht10 ht20
    · rw [hconn_z 0 t10 t20 (by omega) (by omega) ht10 ht20, hconn_z 2 t12 t22 (by omega) (by omega) ht12 ht22, zero_add, add_zero]
      simpa [hr1] using hconn_main t11 t21 ht11 ht21
    · rw [hconn_z 0 t10 t20 (by omega) (by omega) ht10 ht20, hconn_z 1 t11 t21 (by omega) (by omega) ht11 ht21, zero_add, zero_add]
      simpa [hr2] using hconn_main t12 t22 ht12 ht22

private lemma filter_pair_le_one (e1 e2 : ℕ × ℕ) (c1 c2 u c : ℕ)
    (h : (u ≠ e1.1 ∧ u ≠ e1.2) ∨ (u ≠ e2.1 ∧ u ≠ e2.2)) :
    (([ (e1, c1), (e2, c2) ]).filter fun ec =>
      decide (ec.2 = c) && (decide (u = ec.1.1) || decide (u = ec.1.2))).length ≤ 1 := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp only [List.filter_cons, List.filter_nil, h1, h2, decide_false, Bool.or_self, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> simp
  · simp only [List.filter_cons, List.filter_nil, h1, h2, decide_false, Bool.or_self, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> simp

private lemma varE_local_complete (v : ℕ) (val b0 b1 : Bool) (k d c : ℕ)
    (hk17 : k < 17) (hd7 : d < 7) (hc : c < 3) :
    let hE := fun h : ℕ =>
      [(h, h + 1), (h, h + 5), (h + 1, h + 6), (h + 2, h + 4),
       (h + 2, h + 5), (h + 3, h + 5), (h + 3, h + 6), (h + 4, h + 6)]
    let bv := 123 * v
    let varE := (bv, bv + 3) :: (bv + 1, bv + 4) ::
      (List.range 17).flatMap (fun k' =>
        let h := bv + 2 + 7 * k'
        hE h ++ if k' < 16 then [(h, h + 8), (h + 4, h + 9)]
                else [(h, bv + 121), (h + 4, bv + 122)])
    let hCols : Fin 7 → List ℕ := fun mo => match mo.val with
      | 0 => [1, 2, 2, 2, 1, 0, 1, 0] | 1 => [1, 2, 2, 2, 0, 1, 0, 1]
      | 2 => [2, 0, 1, 1, 2, 1, 2, 0] | 3 => [2, 1, 0, 1, 0, 2, 1, 2]
      | 4 => [1, 2, 0, 2, 1, 0, 2, 1] | 5 => [0, 2, 1, 1, 0, 1, 0, 2]
      | _ => [1, 2, 0, 0, 1, 0, 1, 2]
    let hOut : Fin 7 → ℕ × ℕ := fun mo => match mo.val with
      | 0 => (0, 1) | 1 => (0, 0) | 2 => (1, 2) | 3 => (0, 0)
      | 4 => (0, 0) | 5 => (1, 0) | _ => (0, 1)
    let tapM : Fin 7 → ℕ := fun mo => match mo.val with
      | 0 => 2 | 1 => 2 | 2 => 0 | 3 => 0 | 4 => 1 | 5 => 2 | _ => 2
    let blkM : Bool → Bool → ℕ → Fin 7 := fun isT act j =>
      if !isT then (if j % 2 = 0 then 1 else 0)
      else if act then (if j = 0 then 0 else if j = 1 then 1 else if j = 2 then 2 else 3)
      else (if j % 2 = 0 then 0 else 1)
    let vM : ℕ → Fin 7 := fun k' =>
      if k' < 4 then blkM val b0 k'
      else if k' < 8 then blkM val b1 (k' - 4)
      else if k' = 8 then (if val then 0 else 1)
      else if k' < 13 then blkM (!val) b0 (k' - 9)
      else blkM (!val) b1 (k' - 13)
    let varC := (if val then [0, 0] else [0, 1]) ++
      (List.range 17).flatMap (fun k' => hCols (vM k') ++ [(hOut (vM k')).1, (hOut (vM k')).2])
    let u := bv + 2 + 7 * k + d
    ((varE.zip varC).filter fun ec => decide (ec.2 = c) && (decide (u = ec.1.1) || decide (u = ec.1.2))).length ≤ 1 ∧
    (d = 3 → c = tapM (vM k) →
      ((varE.zip varC).filter fun ec => decide (ec.2 = c) && (decide (u = ec.1.1) || decide (u = ec.1.2))).length = 0) := by
  dsimp only
  set bv := 123 * v
  set h := bv + 2 + 7 * k
  set u := h + d
  let hE : ℕ → List (ℕ × ℕ) := fun h' =>
    [(h', h' + 1), (h', h' + 5), (h' + 1, h' + 6), (h' + 2, h' + 4),
     (h' + 2, h' + 5), (h' + 3, h' + 5), (h' + 3, h' + 6), (h' + 4, h' + 6)]
  let hCols : Fin 7 → List ℕ := fun mo => match mo.val with
    | 0 => [1, 2, 2, 2, 1, 0, 1, 0] | 1 => [1, 2, 2, 2, 0, 1, 0, 1]
    | 2 => [2, 0, 1, 1, 2, 1, 2, 0] | 3 => [2, 1, 0, 1, 0, 2, 1, 2]
    | 4 => [1, 2, 0, 2, 1, 0, 2, 1] | 5 => [0, 2, 1, 1, 0, 1, 0, 2]
    | _ => [1, 2, 0, 0, 1, 0, 1, 2]
  let hIn : Fin 7 → ℕ × ℕ := fun mo => match mo.val with
    | 0 => (0, 0) | 1 => (0, 1) | 2 => (0, 0) | 3 => (1, 2)
    | 4 => (2, 0) | 5 => (2, 2) | _ => (2, 2)
  let hOut : Fin 7 → ℕ × ℕ := fun mo => match mo.val with
    | 0 => (0, 1) | 1 => (0, 0) | 2 => (1, 2) | 3 => (0, 0)
    | 4 => (0, 0) | 5 => (1, 0) | _ => (0, 1)
  let blkM : Bool → Bool → ℕ → Fin 7 := fun isT act j =>
    if !isT then (if j % 2 = 0 then 1 else 0)
    else if act then (if j = 0 then 0 else if j = 1 then 1 else if j = 2 then 2 else 3)
    else (if j % 2 = 0 then 0 else 1)
  let vM : ℕ → Fin 7 := fun k' =>
    if k' < 4 then blkM val b0 k'
    else if k' < 8 then blkM val b1 (k' - 4)
    else if k' = 8 then (if val then 0 else 1)
    else if k' < 13 then blkM (!val) b0 (k' - 9)
    else blkM (!val) b1 (k' - 13)
  let vSegE : ℕ → List (ℕ × ℕ) := fun k' =>
    let h' := bv + 2 + 7 * k'
    hE h' ++ if k' < 16 then [(h', h' + 8), (h' + 4, h' + 9)] else [(h', bv + 121), (h' + 4, bv + 122)]
  let vSegC : ℕ → List ℕ := fun k' => hCols (vM k') ++ [(hOut (vM k')).1, (hOut (vM k')).2]
  let pred : (ℕ × ℕ) × ℕ → Bool := fun ec => decide (ec.2 = c) && (decide (u = ec.1.1) || decide (u = ec.1.2))
  have hhCols_len : ∀ mo : Fin 7, (hCols mo).length = 8 := by intro mo; fin_cases mo <;> rfl
  have hst_len : ([(bv, bv + 3), (bv + 1, bv + 4)]).length = (if val then [0, 0] else [0, 1]).length := by
    cases val <;> rfl
  have hsplit :
      ((((bv, bv + 3) :: (bv + 1, bv + 4) :: (List.range 17).flatMap vSegE).zip
        ((if val then [0, 0] else [0, 1]) ++ (List.range 17).flatMap vSegC)).filter pred).length =
      (([(bv, bv + 3), (bv + 1, bv + 4)].zip (if val then [0, 0] else [0, 1])).filter pred).length +
      ((List.range 17).map fun k' => ((vSegE k').zip (vSegC k')).filter pred |>.length).sum := by
    change ((([(bv, bv + 3), (bv + 1, bv + 4)] ++ (List.range 17).flatMap vSegE).zip
      ((if val then [0, 0] else [0, 1]) ++ (List.range 17).flatMap vSegC)).filter pred).length = _
    rw [zip_filter_append _ _ _ _ hst_len,
        zip_flatMap_filter_length (List.range 17) vSegE vSegC
          (fun k' _ => by dsimp only [vSegE, vSegC, hE]; split_ifs <;> simp [hhCols_len])]
  have hseg_eq : ∀ k', k' < 17 → k' ≠ k → k' + 1 ≠ k →
      (((vSegE k').zip (vSegC k')).filter pred).length = 0 := by
    intro k' hk' hne1 hne2
    exact filter_zip_zero_of_ne _ _ u c (fun e he => by
      rcases List.mem_append.mp he with hh | ho
      · have := hE_mem_bounds (bv + 2 + 7 * k') e hh; omega
      · split_ifs at ho <;> (simp only [List.mem_cons, List.not_mem_nil, or_false] at ho; rcases ho with rfl | rfl <;> omega))
  change (((((bv, bv + 3) :: (bv + 1, bv + 4) :: (List.range 17).flatMap vSegE).zip
      ((if val then [0, 0] else [0, 1]) ++ (List.range 17).flatMap vSegC)).filter pred).length ≤ 1) ∧
    (d = 3 → _ → ((((bv, bv + 3) :: (bv + 1, bv + 4) :: (List.range 17).flatMap vSegE).zip
      ((if val then [0, 0] else [0, 1]) ++ (List.range 17).flatMap vSegC)).filter pred).length = 0)
  rw [hsplit]
  by_cases hk0 : k = 0
  · subst hk0
    have hother : ∀ k' ∈ List.range 17, k' ≠ 0 → (((vSegE k').zip (vSegC k')).filter pred).length = 0 :=
      fun k' hk' hne => hseg_eq k' (List.mem_range.mp hk') (by omega) (by omega)
    rw [list_sum_single_nonzero (List.range 17) _ 0 (by decide) List.nodup_range hother]
    have hin0 : (if val then [0, 0] else [0, 1]) = [(hIn (vM 0)).1, (hIn (vM 0)).2] := by
      dsimp only [vM, blkM, hIn]; cases val <;> cases b0 <;> rfl
    rw [hin0]
    have hsh := h_shifted_complete (vM 0) h bv (bv + 1) (h + 8) (h + 9) d c
      hd7 hc (by omega) (by omega) (by omega) (by omega)
    have hh_eq : h = bv + 2 := by omega
    have h3 : bv + 3 = h + 1 := by omega
    have h4 : bv + 4 = h + 2 := by omega
    have hcomb :
        (([(bv, bv + 3), (bv + 1, bv + 4)].zip [(hIn (vM 0)).1, (hIn (vM 0)).2]).filter pred).length +
        (((vSegE 0).zip (vSegC 0)).filter pred).length =
        (([((bv, h + 1), (hIn (vM 0)).1), ((bv + 1, h + 2), (hIn (vM 0)).2)] ++
          (hE h).zip (hCols (vM 0)) ++
          [((h, h + 8), (hOut (vM 0)).1), ((h + 4, h + 9), (hOut (vM 0)).2)]).filter pred).length := by
      dsimp only [vSegE, vSegC]
      simp only [Nat.zero_lt_succ, ↓reduceIte, Nat.mul_zero, Nat.add_zero]
      rw [zip_filter_append _ _ _ _ (by simp [hE, hhCols_len])]
      simp only [List.filter_append, List.length_append, List.zip_cons_cons, List.zip_nil_right, hh_eq, h3, h4]
      omega
    rw [hcomb]; exact hsh
  · have hstz : (([(bv, bv + 3), (bv + 1, bv + 4)].zip (if val then [0, 0] else [0, 1])).filter pred).length = 0 :=
      filter_zip_zero_of_ne _ _ u c (fun e he => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl <;> omega)
    rw [hstz, zero_add]
    set kp := k - 1
    have hkp16 : kp < 16 := by omega
    have hkp_succ : kp + 1 = k := by omega
    rw [list_sum_two_nonzero (List.range 17) _ kp k
      (List.mem_range.mpr (by omega)) (List.mem_range.mpr hk17) (by omega) List.nodup_range
      (fun k' hk' hne1 hne2 => hseg_eq k' (List.mem_range.mp hk') hne2 (by omega))]
    have hkp_out :
        (((vSegE kp).zip (vSegC kp)).filter pred).length =
        (([((bv + 2 + 7 * kp, h + 1), (hIn (vM k)).1),
           ((bv + 2 + 7 * kp + 4, h + 2), (hIn (vM k)).2)]).filter pred).length := by
      dsimp only [vSegE, vSegC]
      simp only [hkp16, ↓reduceIte]
      rw [zip_filter_append _ _ _ _ (by simp [hE, hhCols_len])]
      have hhz : (((hE (bv + 2 + 7 * kp)).zip (hCols (vM kp))).filter pred).length = 0 :=
        filter_zip_zero_of_ne _ _ u c (fun e he => by have := hE_mem_bounds (bv + 2 + 7 * kp) e he; omega)
      rw [hhz, zero_add]
      have hstep : hOut (vM kp) = hIn (vM k) := by
        rw [← hkp_succ]; exact var_modes_ok.2.1 val b0 b1 ⟨kp, hkp16⟩
      have heq1 : bv + 2 + 7 * kp + 8 = h + 1 := by omega
      have heq2 : bv + 2 + 7 * kp + 9 = h + 2 := by omega
      simp [List.zip_cons_cons, hstep, heq1, heq2]
    rw [hkp_out]
    set y1 := if k < 16 then h + 8 else bv + 121
    set y2 := if k < 16 then h + 9 else bv + 122
    have hsh := h_shifted_complete (vM k) h
      (bv + 2 + 7 * kp) (bv + 2 + 7 * kp + 4) y1 y2 d c
      hd7 hc (by omega) (by omega) (by dsimp only [y1]; split_ifs <;> omega) (by dsimp only [y2]; split_ifs <;> omega)
    have hcomb :
        (([((bv + 2 + 7 * kp, h + 1), (hIn (vM k)).1),
           ((bv + 2 + 7 * kp + 4, h + 2), (hIn (vM k)).2)]).filter pred).length +
        (((vSegE k).zip (vSegC k)).filter pred).length =
        (([((bv + 2 + 7 * kp, h + 1), (hIn (vM k)).1),
           ((bv + 2 + 7 * kp + 4, h + 2), (hIn (vM k)).2)] ++
          (hE h).zip (hCols (vM k)) ++
          [((h, y1), (hOut (vM k)).1), ((h + 4, y2), (hOut (vM k)).2)]).filter pred).length := by
      dsimp only [vSegE, vSegC, y1, y2]
      split_ifs <;>
      · rw [zip_filter_append _ _ _ _ (by simp [hE, hhCols_len])]
        simp only [List.filter_append, List.length_append, List.zip_cons_cons, List.zip_nil_right, h]
        omega
    rw [hcomb]; exact hsh

private lemma bks_3b2_complete (p : List Bool × List (ℕ × ℕ × ℕ)) :
    let n := p.1.length
    let m := p.2.length
    let valid3B2 := fun (n : ℕ) (clauses : List (ℕ × ℕ × ℕ)) (a : List Bool) =>
      let lits := clauses.flatMap fun c => [c.1, c.2.1, c.2.2]
      (∀ l ∈ lits, l < 4 * n) ∧ lits.Nodup ∧ a.length = n ∧
      ∀ c ∈ clauses,
        let eval := fun l : ℕ =>
          if l % 4 < 2 then a[l / 4]?.getD false else !(a[l / 4]?.getD false)
        eval c.1 = true ∨ eval c.2.1 = true ∨ eval c.2.2 = true
    let validSub3EC := fun (N : ℕ) (edges : List (ℕ × ℕ)) (col : List ℕ) =>
      (∀ e ∈ edges, e.1 < N ∧ e.2 < N ∧ e.1 ≠ e.2) ∧
      col.length = edges.length ∧
      (∀ i < edges.length, col[i]?.getD 3 < 3) ∧
      ∀ v < N, ∀ c < 3,
        ((List.range edges.length).filter fun i =>
          decide (col[i]?.getD 3 = c) &&
            match edges[i]? with | none => false | some e => decide (v = e.1) || decide (v = e.2)).length ≤ 1
    let hE := fun h : ℕ =>
      [(h, h + 1), (h, h + 5), (h + 1, h + 6), (h + 2, h + 4),
       (h + 2, h + 5), (h + 3, h + 5), (h + 3, h + 6), (h + 4, h + 6)]
    let varE := fun v : ℕ =>
      let bv := 123 * v
      (bv, bv + 3) :: (bv + 1, bv + 4) ::
        (List.range 17).flatMap (fun k =>
          let h := bv + 2 + 7 * k
          hE h ++ if k < 16 then [(h, h + 8), (h + 4, h + 9)]
                  else [(h, bv + 121), (h + 4, bv + 122)])
    let tap := fun l : ℕ =>
      if l < 4 * n then
        let s := l % 4
        let blk := if s < 2 then 4 * s else 4 * s + 1
        (123 * (l / 4) + 7 * blk + 12, 123 * (l / 4) + 7 * blk + 19)
      else (0, 1)
    let connE := fun (bc r l : ℕ) =>
      let h := bc + 6 + 7 * r
      let t := tap l
      (t.1, h + 1) :: (t.2, h + 2) :: (hE h ++ [(h, bc + r), (h + 4, bc + r + 3)])
    let clE := fun (ci : ℕ) (c : ℕ × ℕ × ℕ) =>
      let bc := 123 * n + 27 * ci
      [(bc, bc + 1), (bc + 1, bc + 2), (bc + 2, bc + 3),
       (bc + 3, bc + 4), (bc + 4, bc + 5), (bc + 5, bc)] ++
      connE bc 0 c.1 ++ connE bc 1 c.2.1 ++ connE bc 2 c.2.2
    let enc := (List.replicate (123 * n + 27 * m) false,
      (List.range n).flatMap varE ++
        (List.range m).flatMap (fun ci => clE ci (p.2[ci]?.getD (0, 0, 0))))
    (∃ a : List Bool, valid3B2 n p.2 a) → ∃ col : List ℕ, validSub3EC enc.1.length enc.2 col := by
  dsimp only
  rw [List.length_replicate]
  rintro ⟨a, hlits_lt, hnd, hal, hsat⟩
  set n := p.1.length
  set m := p.2.length
  set N := 123 * n + 27 * m
  let hE : ℕ → List (ℕ × ℕ) := fun h =>
    [(h, h + 1), (h, h + 5), (h + 1, h + 6), (h + 2, h + 4),
     (h + 2, h + 5), (h + 3, h + 5), (h + 3, h + 6), (h + 4, h + 6)]
  let varE : ℕ → List (ℕ × ℕ) := fun v =>
    let bv := 123 * v
    (bv, bv + 3) :: (bv + 1, bv + 4) ::
      (List.range 17).flatMap (fun k =>
        let h := bv + 2 + 7 * k
        hE h ++ if k < 16 then [(h, h + 8), (h + 4, h + 9)]
                else [(h, bv + 121), (h + 4, bv + 122)])
  let tap : ℕ → ℕ × ℕ := fun l =>
    if l < 4 * n then
      let s := l % 4
      let blk := if s < 2 then 4 * s else 4 * s + 1
      (123 * (l / 4) + 7 * blk + 12, 123 * (l / 4) + 7 * blk + 19)
    else (0, 1)
  let connE : ℕ → ℕ → ℕ → List (ℕ × ℕ) := fun bc r l =>
    let h := bc + 6 + 7 * r
    let t := tap l
    (t.1, h + 1) :: (t.2, h + 2) :: (hE h ++ [(h, bc + r), (h + 4, bc + r + 3)])
  let clE : ℕ → ℕ × ℕ × ℕ → List (ℕ × ℕ) := fun ci c =>
    let bc := 123 * n + 27 * ci
    [(bc, bc + 1), (bc + 1, bc + 2), (bc + 2, bc + 3),
     (bc + 3, bc + 4), (bc + 4, bc + 5), (bc + 5, bc)] ++
    connE bc 0 c.1 ++ connE bc 1 c.2.1 ++ connE bc 2 c.2.2
  let varPart := (List.range n).flatMap varE
  let clPart := (List.range m).flatMap (fun ci => clE ci (p.2[ci]?.getD (0, 0, 0)))
  let edges := varPart ++ clPart
  let eval : ℕ → Bool := fun l =>
    if l % 4 < 2 then a[l / 4]?.getD false else !(a[l / 4]?.getD false)
  let chosenR : (ℕ × ℕ × ℕ) → Fin 3 := fun c =>
    if eval c.1 then 0 else if eval c.2.1 then 1 else 2
  let chosenLit : (ℕ × ℕ × ℕ) → ℕ := fun c =>
    match (chosenR c).val with | 0 => c.1 | 1 => c.2.1 | _ => c.2.2
  let isChosen : ℕ → Bool := fun l => p.2.any fun c => decide (chosenLit c = l)
  let hCols : Fin 7 → List ℕ := fun mo => match mo.val with
    | 0 => [1, 2, 2, 2, 1, 0, 1, 0] | 1 => [1, 2, 2, 2, 0, 1, 0, 1]
    | 2 => [2, 0, 1, 1, 2, 1, 2, 0] | 3 => [2, 1, 0, 1, 0, 2, 1, 2]
    | 4 => [1, 2, 0, 2, 1, 0, 2, 1] | 5 => [0, 2, 1, 1, 0, 1, 0, 2]
    | _ => [1, 2, 0, 0, 1, 0, 1, 2]
  let hIn : Fin 7 → ℕ × ℕ := fun mo => match mo.val with
    | 0 => (0, 0) | 1 => (0, 1) | 2 => (0, 0) | 3 => (1, 2)
    | 4 => (2, 0) | 5 => (2, 2) | _ => (2, 2)
  let hOut : Fin 7 → ℕ × ℕ := fun mo => match mo.val with
    | 0 => (0, 1) | 1 => (0, 0) | 2 => (1, 2) | 3 => (0, 0)
    | 4 => (0, 0) | 5 => (1, 0) | _ => (0, 1)
  let tapM : Fin 7 → ℕ := fun mo => match mo.val with
    | 0 => 2 | 1 => 2 | 2 => 0 | 3 => 0 | 4 => 1 | 5 => 2 | _ => 2
  let blkM : Bool → Bool → ℕ → Fin 7 := fun isT act j =>
    if !isT then (if j % 2 = 0 then 1 else 0)
    else if act then (if j = 0 then 0 else if j = 1 then 1 else if j = 2 then 2 else 3)
    else (if j % 2 = 0 then 0 else 1)
  let vM : Bool → Bool → Bool → ℕ → Fin 7 := fun val b0 b1 k =>
    if k < 4 then blkM val b0 k
    else if k < 8 then blkM val b1 (k - 4)
    else if k = 8 then (if val then 0 else 1)
    else if k < 13 then blkM (!val) b0 (k - 9)
    else blkM (!val) b1 (k - 13)
  let varVal : ℕ → Bool := fun v => a[v]?.getD false
  let varB0 : ℕ → Bool := fun v => if varVal v then isChosen (4 * v) else isChosen (4 * v + 2)
  let varB1 : ℕ → Bool := fun v => if varVal v then isChosen (4 * v + 1) else isChosen (4 * v + 3)
  let varMode : ℕ → ℕ → Fin 7 := fun v k => vM (varVal v) (varB0 v) (varB1 v) k
  let varC : ℕ → List ℕ := fun v =>
    (if varVal v then [0, 0] else [0, 1]) ++
    (List.range 17).flatMap (fun k => hCols (varMode v k) ++ [(hOut (varMode v k)).1, (hOut (varMode v k)).2])
  let c6C : Fin 3 → List ℕ := fun rs => match rs.val with
    | 0 => [2, 0, 2, 1, 2, 1] | 1 => [1, 2, 0, 2, 1, 2] | _ => [0, 2, 1, 2, 1, 2]
  let connM : Fin 3 → ℕ → Fin 7 := fun rs r =>
    if r = rs.val then 4 else if rs.val = 1 ∧ r = 0 then 6 else 5
  let connC : Fin 3 → ℕ → List ℕ := fun rs r =>
    let mo := connM rs r
    [(hIn mo).1, (hIn mo).2] ++ hCols mo ++ [(hOut mo).1, (hOut mo).2]
  let clC : (ℕ × ℕ × ℕ) → List ℕ := fun c =>
    let rs := chosenR c
    c6C rs ++ connC rs 0 ++ connC rs 1 ++ connC rs 2
  let varColPart := (List.range n).flatMap varC
  let clColPart := (List.range m).flatMap (fun ci => clC (p.2[ci]?.getD (0, 0, 0)))
  let col := varColPart ++ clColPart
  have hhCols_len : ∀ mo : Fin 7, (hCols mo).length = 8 := by intro mo; fin_cases mo <;> rfl
  have hhCols_lt : ∀ mo : Fin 7, ∀ c ∈ hCols mo, c < 3 := by intro mo; fin_cases mo <;> decide
  have hhIn_lt : ∀ mo : Fin 7, (hIn mo).1 < 3 ∧ (hIn mo).2 < 3 := by intro mo; fin_cases mo <;> decide
  have hhOut_lt : ∀ mo : Fin 7, (hOut mo).1 < 3 ∧ (hOut mo).2 < 3 := by intro mo; fin_cases mo <;> decide
  have hc6C_len : ∀ rs : Fin 3, (c6C rs).length = 6 := by intro rs; fin_cases rs <;> rfl
  have hc6C_lt : ∀ rs : Fin 3, ∀ c ∈ c6C rs, c < 3 := by intro rs; fin_cases rs <;> decide
  have hvarE_len : ∀ v, (varE v).length = 172 := by
    intro v
    have h17 := flatMap_length_const (List.range 17)
      (fun k => let h := 123 * v + 2 + 7 * k
        hE h ++ if k < 16 then [(h, h + 8), (h + 4, h + 9)] else [(h, 123 * v + 121), (h + 4, 123 * v + 122)]) 10
      (fun k _ => by dsimp only [hE]; split_ifs <;> simp)
    show ((123 * v, 123 * v + 3) :: (123 * v + 1, 123 * v + 4) :: _).length = 172
    simpa using h17
  have hclE_len : ∀ ci c, (clE ci c).length = 42 := fun _ _ => by simp [clE, connE, hE]
  have hvarC_len : ∀ v, (varC v).length = 172 := by
    intro v
    have h17 := flatMap_length_const (List.range 17)
      (fun k => hCols (varMode v k) ++ [(hOut (varMode v k)).1, (hOut (varMode v k)).2]) 10
      (fun k _ => by simp [hhCols_len])
    have hst : (if varVal v then [0, 0] else [0, 1]).length = 2 := by split_ifs <;> rfl
    simp only [varC, List.length_append, hst, h17, List.length_range]
  have hclC_len : ∀ c, (clC c).length = 42 := fun _ => by simp [clC, connC, hc6C_len, hhCols_len]
  have hvarCol_len : varColPart.length = varPart.length := by
    rw [flatMap_length_const (List.range n) varC 172 (fun v _ => hvarC_len v),
        flatMap_length_const (List.range n) varE 172 (fun v _ => hvarE_len v)]
  have hclCol_len : clColPart.length = clPart.length := by
    rw [flatMap_length_const (List.range m) (fun ci => clC (p.2[ci]?.getD (0, 0, 0))) 42 (fun _ _ => hclC_len _),
        flatMap_length_const (List.range m) (fun ci => clE ci (p.2[ci]?.getD (0, 0, 0))) 42 (fun ci _ => hclE_len ci _)]
  have hcol_len : col.length = edges.length := by simp [col, edges, hvarCol_len, hclCol_len]
  have htap_lt : ∀ l < 4 * n, (tap l).1 < 123 * n ∧ (tap l).2 < 123 * n := by
    intro l hl
    have ⟨h1, h2, _⟩ := tap_inj_and_bounds n l l hl hl
    simp only [tap, hl, ↓reduceIte]; exact ⟨h1, h2⟩
  have hcl_lits_lt : ∀ ci < m,
      let c := p.2[ci]?.getD (0, 0, 0)
      c.1 < 4 * n ∧ c.2.1 < 4 * n ∧ c.2.2 < 4 * n := by
    intro ci hci
    have hget : p.2[ci]?.getD (0, 0, 0) = p.2[ci] := by simp [List.getElem?_eq_getElem hci]
    rw [hget]
    refine ⟨hlits_lt _ ?_, hlits_lt _ ?_, hlits_lt _ ?_⟩ <;>
      exact List.mem_flatMap.mpr ⟨p.2[ci], List.getElem_mem hci, by simp⟩
  have hvarE_bounds : ∀ v, ∀ e ∈ varE v, 123 * v ≤ e.1 ∧ e.1 < 123 * v + 123 ∧ 123 * v ≤ e.2 ∧ e.2 < 123 * v + 123 ∧ e.1 ≠ e.2 := by
    intro v e he
    simp only [varE, List.mem_cons] at he
    rcases he with rfl | rfl | he'
    · omega
    · omega
    · obtain ⟨k, hk, hk'⟩ := List.mem_flatMap.mp he'
      rw [List.mem_range] at hk
      rcases List.mem_append.mp hk' with hh | ho
      · have := hE_mem_bounds (123 * v + 2 + 7 * k) e hh; omega
      · split_ifs at ho <;> (simp only [List.mem_cons, List.not_mem_nil, or_false] at ho; rcases ho with rfl | rfl <;> omega)
  have hconnE_bounds : ∀ bc r l, 123 * n ≤ bc → r < 3 → l < 4 * n →
      ∀ e ∈ connE bc r l, (e.1 < 123 * n ∨ (bc ≤ e.1 ∧ e.1 < bc + 27)) ∧
        (bc ≤ e.2 ∧ e.2 < bc + 27) ∧ e.1 ≠ e.2 := by
    intro bc r l hbc hr hl e he
    have ⟨ht1, ht2⟩ := htap_lt l hl
    simp only [connE, List.mem_cons] at he
    rcases he with rfl | rfl | he'
    · omega
    · omega
    · rcases List.mem_append.mp he' with hh | ho
      · have := hE_mem_bounds (bc + 6 + 7 * r) e hh; omega
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with rfl | rfl <;> omega
  -- 1. All edges valid
  have hedges_valid : ∀ e ∈ edges, e.1 < N ∧ e.2 < N ∧ e.1 ≠ e.2 := by
    intro e he
    rcases List.mem_append.mp he with hev | hec
    · obtain ⟨v, hv, hev'⟩ := List.mem_flatMap.mp hev
      rw [List.mem_range] at hv
      have := hvarE_bounds v e hev'; omega
    · obtain ⟨ci, hci, hec'⟩ := List.mem_flatMap.mp hec
      rw [List.mem_range] at hci
      have ⟨hl0, hl1, hl2⟩ := hcl_lits_lt ci hci
      simp only [clE, List.mem_append] at hec'
      rcases hec' with ((hc6 | hc0) | hc1) | hc2
      · have := c6E_mem_bounds (123 * n + 27 * ci) e hc6; omega
      · have := hconnE_bounds (123 * n + 27 * ci) 0 _ (by omega) (by omega) hl0 e hc0; omega
      · have := hconnE_bounds (123 * n + 27 * ci) 1 _ (by omega) (by omega) hl1 e hc1; omega
      · have := hconnE_bounds (123 * n + 27 * ci) 2 _ (by omega) (by omega) hl2 e hc2; omega
  -- 2. All colors < 3
  have hcol_lt : ∀ i < edges.length, col[i]?.getD 3 < 3 := by
    have hall : ∀ c ∈ col, c < 3 := by
      intro c hc
      rcases List.mem_append.mp hc with hcv | hcc
      · obtain ⟨v, _, hcv'⟩ := List.mem_flatMap.mp hcv
        rcases List.mem_append.mp hcv' with hst | hk
        · split_ifs at hst <;> simp at hst <;> omega
        · obtain ⟨k, _, hk'⟩ := List.mem_flatMap.mp hk
          rcases List.mem_append.mp hk' with hh | ho
          · exact hhCols_lt _ c hh
          · have := hhOut_lt (varMode v k); simp at ho; rcases ho with rfl | rfl <;> omega
      · obtain ⟨ci, _, hcc'⟩ := List.mem_flatMap.mp hcc
        have hconnC_lt : ∀ rs r, ∀ x ∈ connC rs r, x < 3 := by
          intro rs r x hx
          rcases List.mem_append.mp hx with h1 | h2
          · rcases List.mem_append.mp h1 with h1a | h1b
            · have := hhIn_lt (connM rs r); simp at h1a; rcases h1a with rfl | rfl <;> omega
            · exact hhCols_lt _ x h1b
          · have := hhOut_lt (connM rs r); simp at h2; rcases h2 with rfl | rfl <;> omega
        simp only [clC, List.mem_append] at hcc'
        rcases hcc' with ((h0 | h1) | h2) | h3
        · exact hc6C_lt _ c h0
        · exact hconnC_lt _ 0 c h1
        · exact hconnC_lt _ 1 c h2
        · exact hconnC_lt _ 2 c h3
    intro i hi
    have hi' : i < col.length := by omega
    rw [List.getElem?_eq_getElem hi', Option.getD_some]
    exact hall _ (List.getElem_mem hi')
  -- 3. Valid coloring at every vertex u < N and color c < 3
  refine ⟨col, hedges_valid, hcol_len, hcol_lt, ?_⟩
  intro u hu c hc
  rw [range_filter_eq_zip_filter edges col hcol_len u c]
  let pred : (ℕ × ℕ) × ℕ → Bool := fun ec =>
    decide (ec.2 = c) && (decide (u = ec.1.1) || decide (u = ec.1.2))
  rw [zip_filter_append varPart clPart varColPart clColPart hvarCol_len.symm pred]
  rw [zip_flatMap_filter_length (List.range n) varE varC (fun v _ => by rw [hvarE_len, hvarC_len]) pred]
  rw [zip_flatMap_filter_length (List.range m)
        (fun ci => clE ci (p.2[ci]?.getD (0, 0, 0)))
        (fun ci => clC (p.2[ci]?.getD (0, 0, 0)))
        (fun ci _ => by rw [hclE_len, hclC_len]) pred]
  by_cases hu_ge : 123 * n ≤ u
  · -- Case 1: u is a clause vertex (u >= 123*n)
    set ci := (u - 123 * n) / 27
    set j := (u - 123 * n) % 27
    have hci : ci < m := by omega
    have hj : j < 27 := by omega
    have hu_eq : u = 123 * n + 27 * ci + j := by omega
    have hvar_zero : ((List.range n).map fun v => ((varE v).zip (varC v)).filter pred |>.length).sum = 0 := by
      apply List.sum_eq_zero; intro z hz
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hz; rw [List.mem_range] at hv
      exact filter_zip_zero_of_ne _ _ u c (fun e he => by have := hvarE_bounds v e he; omega)
    have hcl_other_zero : ∀ ci' ∈ List.range m, ci' ≠ ci →
        (((clE ci' (p.2[ci']?.getD (0, 0, 0))).zip (clC (p.2[ci']?.getD (0, 0, 0)))).filter pred).length = 0 := by
      intro ci' hci' hne; rw [List.mem_range] at hci'
      have ⟨hl0, hl1, hl2⟩ := hcl_lits_lt ci' hci'
      exact filter_zip_zero_of_ne _ _ u c (fun e he => by
        simp only [clE, List.mem_append] at he
        rcases he with ((hc6 | hc0) | hc1) | hc2
        · have := c6E_mem_bounds (123 * n + 27 * ci') e hc6; omega
        · have := hconnE_bounds (123 * n + 27 * ci') 0 _ (by omega) (by omega) hl0 e hc0; omega
        · have := hconnE_bounds (123 * n + 27 * ci') 1 _ (by omega) (by omega) hl1 e hc1; omega
        · have := hconnE_bounds (123 * n + 27 * ci') 2 _ (by omega) (by omega) hl2 e hc2; omega)
    rw [hvar_zero, zero_add,
      list_sum_single_nonzero (List.range m) _ ci (List.mem_range.mpr hci) List.nodup_range hcl_other_zero]
    set bc := 123 * n + 27 * ci
    set cl := p.2[ci]?.getD (0, 0, 0)
    set rs := chosenR cl
    have ⟨hl0, hl1, hl2⟩ := hcl_lits_lt ci hci
    have ⟨ht10, ht20⟩ := htap_lt cl.1 hl0
    have ⟨ht11, ht21⟩ := htap_lt cl.2.1 hl1
    have ⟨ht12, ht22⟩ := htap_lt cl.2.2 hl2
    have hloc := clE_local_complete bc rs (tap cl.1).1 (tap cl.1).2 (tap cl.2.1).1 (tap cl.2.1).2
      (tap cl.2.2).1 (tap cl.2.2).2 j c hj hc (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    change (((clE ci cl).zip (clC cl)).filter fun ec => decide (ec.2 = c) && (decide (u = ec.1.1) || decide (u = ec.1.2))).length ≤ 1
    rw [hu_eq]
    exact hloc
  · -- Case 2: u is a variable vertex (u < 123*n)
    have hu_lt : u < 123 * n := by omega
    set v := u / 123
    set j := u % 123
    have hv : v < n := by omega
    have hj : j < 123 := by omega
    have hu_eq : u = 123 * v + j := by omega
    have hvar_other_zero : ∀ v' ∈ List.range n, v' ≠ v →
        (((varE v').zip (varC v')).filter pred).length = 0 := by
      intro v' hv' hne
      exact filter_zip_zero_of_ne _ _ u c (fun e he => by have := hvarE_bounds v' e he; omega)
    rw [list_sum_single_nonzero (List.range n) _ v (List.mem_range.mpr hv) List.nodup_range hvar_other_zero]
    set bv := 123 * v
    let vSegE : ℕ → List (ℕ × ℕ) := fun k =>
      let h := bv + 2 + 7 * k
      hE h ++ if k < 16 then [(h, h + 8), (h + 4, h + 9)] else [(h, bv + 121), (h + 4, bv + 122)]
    let vSegC : ℕ → List ℕ := fun k =>
      hCols (varMode v k) ++ [(hOut (varMode v k)).1, (hOut (varMode v k)).2]
    have hvar_split :
        (((varE v).zip (varC v)).filter pred).length =
        (([(bv, bv + 3), (bv + 1, bv + 4)].zip (if varVal v then [0, 0] else [0, 1])).filter pred).length +
        ((List.range 17).map fun k => ((vSegE k).zip (vSegC k)).filter pred |>.length).sum := by
      dsimp only [varE, varC]
      have hst_len : ([(bv, bv + 3), (bv + 1, bv + 4)]).length = (if varVal v then [0, 0] else [0, 1]).length := by
        split_ifs <;> rfl
      have hve : (bv, bv + 3) :: (bv + 1, bv + 4) :: (List.range 17).flatMap vSegE =
          [(bv, bv + 3), (bv + 1, bv + 4)] ++ (List.range 17).flatMap vSegE := rfl
      rw [hve, zip_filter_append _ _ _ _ hst_len,
          zip_flatMap_filter_length (List.range 17) vSegE vSegC
            (fun k _ => by dsimp only [vSegE, vSegC, hE]; split_ifs <;> simp [hhCols_len])]
    have hpair_zero : ∀ l' w1 w2 c1 c2, u ≠ (tap l').1 → u ≠ (tap l').2 → 123 * n ≤ w1 → 123 * n ≤ w2 →
        (([((tap l').1, w1), ((tap l').2, w2)].zip [c1, c2]).filter pred).length = 0 := by
      intro l' w1 w2 c1 c2 h1 h2 hw1 hw2
      exact filter_zip_zero_of_ne _ _ u c (fun e he => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl <;> omega)
    have hcl_tap_only : ∀ ci < m,
        let cl := p.2[ci]?.getD (0, 0, 0)
        let rs := chosenR cl
        let bc := 123 * n + 27 * ci
        (((clE ci cl).zip (clC cl)).filter pred).length =
        (([((tap cl.1).1, bc + 7), ((tap cl.1).2, bc + 8)].zip [(hIn (connM rs 0)).1, (hIn (connM rs 0)).2]).filter pred).length +
        (([((tap cl.2.1).1, bc + 14), ((tap cl.2.1).2, bc + 15)].zip [(hIn (connM rs 1)).1, (hIn (connM rs 1)).2]).filter pred).length +
        (([((tap cl.2.2).1, bc + 21), ((tap cl.2.2).2, bc + 22)].zip [(hIn (connM rs 2)).1, (hIn (connM rs 2)).2]).filter pred).length := by
      intro ci hci
      set cl := p.2[ci]?.getD (0, 0, 0); set rs := chosenR cl; set bc := 123 * n + 27 * ci
      have hconnE_len : ∀ bc' r l, (connE bc' r l).length = 12 := fun _ _ _ => by simp [connE, hE]
      have hconnC_len : ∀ rs' r, (connC rs' r).length = 12 := fun _ _ => by simp [connC, hhCols_len]
      have hc6_len_eq : ([(bc, bc + 1), (bc + 1, bc + 2), (bc + 2, bc + 3),
          (bc + 3, bc + 4), (bc + 4, bc + 5), (bc + 5, bc)]).length = (c6C rs).length := by simp [hc6C_len]
      dsimp only [clE, clC]
      rw [zip_filter_append _ _ _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, hc6C_len, hconnE_len, hconnC_len]),
          zip_filter_append _ _ _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, hc6C_len, hconnE_len, hconnC_len]),
          zip_filter_append _ _ _ _ hc6_len_eq]
      have hc6_z : (([(bc, bc + 1), (bc + 1, bc + 2), (bc + 2, bc + 3),
           (bc + 3, bc + 4), (bc + 4, bc + 5), (bc + 5, bc)].zip (c6C rs)).filter pred).length = 0 :=
        filter_zip_zero_of_ne _ _ u c (fun e he => by have := c6E_mem_bounds bc e he; omega)
      have hconn_tap : ∀ r l,
          (((connE bc r l).zip (connC rs r)).filter pred).length =
          (([((tap l).1, bc + 6 + 7 * r + 1), ((tap l).2, bc + 6 + 7 * r + 2)].zip
            [(hIn (connM rs r)).1, (hIn (connM rs r)).2]).filter pred).length := by
        intro r l
        have h1 : connE bc r l = [((tap l).1, bc + 6 + 7 * r + 1), ((tap l).2, bc + 6 + 7 * r + 2)] ++
            (hE (bc + 6 + 7 * r) ++ [(bc + 6 + 7 * r, bc + r), (bc + 6 + 7 * r + 4, bc + r + 3)]) := rfl
        have h2 : connC rs r = [(hIn (connM rs r)).1, (hIn (connM rs r)).2] ++
            (hCols (connM rs r) ++ [(hOut (connM rs r)).1, (hOut (connM rs r)).2]) := by
          dsimp only [connC]; rw [List.append_assoc]
        rw [h1, h2, zip_filter_append _ _ _ _ (by simp)]
        have hz : (((hE (bc + 6 + 7 * r) ++ [(bc + 6 + 7 * r, bc + r), (bc + 6 + 7 * r + 4, bc + r + 3)]).zip
            (hCols (connM rs r) ++ [(hOut (connM rs r)).1, (hOut (connM rs r)).2])).filter pred).length = 0 :=
          filter_zip_zero_of_ne _ _ u c (fun e he => by
            rcases List.mem_append.mp he with hh | ho
            · have := hE_mem_bounds (bc + 6 + 7 * r) e hh; omega
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho; rcases ho with rfl | rfl <;> omega)
        rw [hz, add_zero]
      rw [hc6_z, zero_add, hconn_tap 0 cl.1, hconn_tap 1 cl.2.1, hconn_tap 2 cl.2.2]
    have hcl_zero_if_not_tap : (∀ l < 4 * n, u ≠ (tap l).1 ∧ u ≠ (tap l).2) →
        ((List.range m).map fun ci =>
          ((clE ci (p.2[ci]?.getD (0, 0, 0))).zip (clC (p.2[ci]?.getD (0, 0, 0)))).filter pred |>.length).sum = 0 := by
      intro hnot
      apply List.sum_eq_zero; intro z hz
      obtain ⟨ci, hci, rfl⟩ := List.mem_map.mp hz; rw [List.mem_range] at hci
      rw [hcl_tap_only ci hci]
      have ⟨hl0, hl1, hl2⟩ := hcl_lits_lt ci hci
      set cl' := p.2[ci]?.getD (0, 0, 0)
      rw [hpair_zero cl'.1 _ _ _ _ (hnot _ hl0).1 (hnot _ hl0).2 (by omega) (by omega),
          hpair_zero cl'.2.1 _ _ _ _ (hnot _ hl1).1 (hnot _ hl1).2 (by omega) (by omega),
          hpair_zero cl'.2.2 _ _ _ _ (hnot _ hl2).1 (hnot _ hl2).2 (by omega) (by omega)]
      rfl
    have htap_ne_of_ne : ∀ l l', l < 4 * n → l' < 4 * n → l' ≠ l →
        (u = (tap l).1 ∨ u = (tap l).2) → u ≠ (tap l').1 ∧ u ≠ (tap l').2 := by
      intro l l' hl hl' hnel hlu
      have ⟨_, _, hinj1, hinj2, hdisj⟩ := tap_inj_and_bounds n l' l hl' hl
      have ⟨_, _, _, _, hdisj2⟩ := tap_inj_and_bounds n l l' hl hl'
      simp only [tap, hl, hl', ↓reduceIte] at hlu ⊢
      rcases hlu with hlu1 | hlu2
      · exact ⟨fun heq => hnel (hinj1.mp (by omega)), fun heq => hdisj2 (by omega)⟩
      · exact ⟨fun heq => hdisj (by omega), fun heq => hnel (hinj2.mp (by omega))⟩
    by_cases hj_st : j < 2
    · -- u = bv or bv + 1
      have hclz := hcl_zero_if_not_tap (fun l hl => by
        simp only [tap, hl, ↓reduceIte]
        have hs : l % 4 = 0 ∨ l % 4 = 1 ∨ l % 4 = 2 ∨ l % 4 = 3 := by omega
        rcases hs with h | h | h | h <;> simp only [h] <;> norm_num <;> omega)
      rw [hclz, add_zero, hvar_split]
      have hsegz : ((List.range 17).map fun k => ((vSegE k).zip (vSegC k)).filter pred |>.length).sum = 0 := by
        apply List.sum_eq_zero; intro z hz
        obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hz; rw [List.mem_range] at hk
        exact filter_zip_zero_of_ne _ _ u c (fun e he => by
          rcases List.mem_append.mp he with hh | ho
          · have := hE_mem_bounds (bv + 2 + 7 * k) e hh; omega
          · split_ifs at ho <;> (simp only [List.mem_cons, List.not_mem_nil, or_false] at ho; rcases ho with rfl | rfl <;> omega))
      rw [hsegz, add_zero]
      cases varVal v <;> simp only [↓reduceIte, Bool.false_eq_true, List.zip_cons_cons, List.zip_nil_right] <;>
        exact filter_pair_le_one _ _ _ _ u c (by omega)
    · by_cases hj_end : 121 ≤ j
      · -- u = bv + 121 or bv + 122
        have hclz := hcl_zero_if_not_tap (fun l hl => by
          simp only [tap, hl, ↓reduceIte]
          have hs : l % 4 = 0 ∨ l % 4 = 1 ∨ l % 4 = 2 ∨ l % 4 = 3 := by omega
          rcases hs with h | h | h | h <;> simp only [h] <;> norm_num <;> omega)
        rw [hclz, add_zero, hvar_split]
        have hstz : (([(bv, bv + 3), (bv + 1, bv + 4)].zip (if varVal v then [0, 0] else [0, 1])).filter pred).length = 0 :=
          filter_zip_zero_of_ne _ _ u c (fun e he => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl <;> omega)
        have hother : ∀ k ∈ List.range 17, k ≠ 16 → (((vSegE k).zip (vSegC k)).filter pred).length = 0 := by
          intro k hk hne; rw [List.mem_range] at hk
          exact filter_zip_zero_of_ne _ _ u c (fun e he => by
            rcases List.mem_append.mp he with hh | ho
            · have := hE_mem_bounds (bv + 2 + 7 * k) e hh; omega
            · have hk16 : k < 16 := by omega
              simp only [hk16, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at ho
              rcases ho with rfl | rfl <;> omega)
        rw [hstz, zero_add, list_sum_single_nonzero (List.range 17) _ 16 (by decide) List.nodup_range hother]
        dsimp only [vSegE, vSegC]
        simp only [lt_self_iff_false, ↓reduceIte]
        rw [zip_filter_append _ _ _ _ (by simp [hE, hhCols_len])]
        have hhz : (((hE (bv + 2 + 7 * 16)).zip (hCols (varMode v 16))).filter pred).length = 0 :=
          filter_zip_zero_of_ne _ _ u c (fun e he => by have := hE_mem_bounds (bv + 2 + 7 * 16) e he; omega)
        rw [hhz, zero_add]
        simp only [List.zip_cons_cons, List.zip_nil_right]
        exact filter_pair_le_one _ _ _ _ u c (by omega)
      · -- u = bv + 2 + 7*k + d is inside H_k (k < 17, d < 7)!
        set k := (j - 2) / 7
        set d := (j - 2) % 7
        have hk17 : k < 17 := by omega
        have hd7 : d < 7 := by omega
        set h := bv + 2 + 7 * k
        have hu_h : u = h + d := by omega
        have hvar_cnt :
            (((varE v).zip (varC v)).filter pred).length ≤ 1 ∧
            (d = 3 → c = tapM (varMode v k) → (((varE v).zip (varC v)).filter pred).length = 0) := by
          have hloc := varE_local_complete v (varVal v) (varB0 v) (varB1 v) k d c hk17 hd7 hc
          simpa only [pred, hu_h, h, bv] using hloc
        -- Now check if u is a tap vertex of some literal l < 4*n!
        by_cases htap_ex : ∃ l < 4 * n, u = (tap l).1 ∨ u = (tap l).2
        · obtain ⟨l, hl, hlu⟩ := htap_ex
          have hlv : l / 4 = v := by
            simp only [tap, hl, ↓reduceIte] at hlu
            have hs : l % 4 = 0 ∨ l % 4 = 1 ∨ l % 4 = 2 ∨ l % 4 = 3 := by omega
            rcases hs with h' | h' | h' | h' <;> simp only [h'] at hlu <;> norm_num at hlu <;> rcases hlu with hlu | hlu <;> omega
          set s := l % 4
          have hs4 : s < 4 := by omega
          set blk := if s < 2 then 4 * s else 4 * s + 1
          have hd3 : d = 3 := by
            simp only [tap, hl, ↓reduceIte] at hlu
            have hs : l % 4 = 0 ∨ l % 4 = 1 ∨ l % 4 = 2 ∨ l % 4 = 3 := by omega
            rcases hs with h' | h' | h' | h' <;> simp only [h'] at hlu <;> norm_num at hlu <;> rcases hlu with hlu | hlu <;> omega
          have hk_tap : (u = (tap l).1 ∧ k = blk + 1) ∨ (u = (tap l).2 ∧ k = blk + 2) := by
            rcases hlu with hlu1 | hlu2
            · left; refine ⟨hlu1, ?_⟩
              simp only [tap, hl, ↓reduceIte] at hlu1
              have hs : l % 4 = 0 ∨ l % 4 = 1 ∨ l % 4 = 2 ∨ l % 4 = 3 := by omega
              rcases hs with h' | h' | h' | h' <;> simp only [blk, s, h'] at hlu1 ⊢ <;> norm_num at hlu1 ⊢ <;> omega
            · right; refine ⟨hlu2, ?_⟩
              simp only [tap, hl, ↓reduceIte] at hlu2
              have hs : l % 4 = 0 ∨ l % 4 = 1 ∨ l % 4 = 2 ∨ l % 4 = 3 := by omega
              rcases hs with h' | h' | h' | h' <;> simp only [blk, s, h'] at hlu2 ⊢ <;> norm_num at hlu2 ⊢ <;> omega
          by_cases hocc : ∃ ci < m, let cl := p.2[ci]?.getD (0, 0, 0); cl.1 = l ∨ cl.2.1 = l ∨ cl.2.2 = l
          · obtain ⟨ci, hci, hci_l⟩ := hocc
            have hcl_other : ∀ ci' ∈ List.range m, ci' ≠ ci →
                (((clE ci' (p.2[ci']?.getD (0, 0, 0))).zip (clC (p.2[ci']?.getD (0, 0, 0)))).filter pred).length = 0 := by
              intro ci' hci' hne; rw [List.mem_range] at hci'
              rw [hcl_tap_only ci' hci']
              have ⟨hl0', hl1', hl2'⟩ := hcl_lits_lt ci' hci'
              have hlit_ne : ∀ r', r' < 3 → [p.2[ci'].1, p.2[ci'].2.1, p.2[ci'].2.2][r']? ≠ some l := by
                intro r' hr' heq'
                have hci_get : p.2[ci]?.getD (0, 0, 0) = p.2[ci] := by simp [List.getElem?_eq_getElem hci]
                rw [hci_get] at hci_l
                have hr_ex : ∃ r < 3, [p.2[ci].1, p.2[ci].2.1, p.2[ci].2.2][r]? = some l := by
                  rcases hci_l with h0 | h1 | h2
                  · exact ⟨0, by omega, by simp [h0]⟩
                  · exact ⟨1, by omega, by simp [h1]⟩
                  · exact ⟨2, by omega, by simp [h2]⟩
                obtain ⟨r, hr, hreq⟩ := hr_ex
                exact hne (nodup_flatMap_triple_unique p.2 hnd ci' ci r' r hci' hci hr' hr (by rw [heq', hreq])).1
              set cl' := p.2[ci']?.getD (0, 0, 0)
              have hgci' : cl' = p.2[ci'] := by simp [cl', List.getElem?_eq_getElem hci']
              have hne0 : cl'.1 ≠ l := by rw [hgci']; intro h'; exact hlit_ne 0 (by omega) (by simp [h'])
              have hne1 : cl'.2.1 ≠ l := by rw [hgci']; intro h'; exact hlit_ne 1 (by omega) (by simp [h'])
              have hne2 : cl'.2.2 ≠ l := by rw [hgci']; intro h'; exact hlit_ne 2 (by omega) (by simp [h'])
              have ⟨a0, b0⟩ := htap_ne_of_ne l cl'.1 hl hl0' hne0 hlu
              have ⟨a1, b1⟩ := htap_ne_of_ne l cl'.2.1 hl hl1' hne1 hlu
              have ⟨a2, b2⟩ := htap_ne_of_ne l cl'.2.2 hl hl2' hne2 hlu
              rw [hpair_zero cl'.1 _ _ _ _ a0 b0 (by omega) (by omega),
                  hpair_zero cl'.2.1 _ _ _ _ a1 b1 (by omega) (by omega),
                  hpair_zero cl'.2.2 _ _ _ _ a2 b2 (by omega) (by omega)]
            rw [list_sum_single_nonzero (List.range m) _ ci (List.mem_range.mpr hci) List.nodup_range hcl_other,
                hcl_tap_only ci hci]
            set cl := p.2[ci]?.getD (0, 0, 0); set rs := chosenR cl
            have hgci : cl = p.2[ci] := by simp [cl, List.getElem?_eq_getElem hci]
            have ⟨hl0, hl1, hl2⟩ := hcl_lits_lt ci hci
            have hcl_nd : cl.1 ≠ cl.2.1 ∧ cl.1 ≠ cl.2.2 ∧ cl.2.1 ≠ cl.2.2 := by
              rw [hgci]; refine ⟨?_, ?_, ?_⟩
              · intro h'; have := (nodup_flatMap_triple_unique p.2 hnd ci ci 0 1 hci hci (by omega) (by omega) (by simp [h'])).2; omega
              · intro h'; have := (nodup_flatMap_triple_unique p.2 hnd ci ci 0 2 hci hci (by omega) (by omega) (by simp [h'])).2; omega
              · intro h'; have := (nodup_flatMap_triple_unique p.2 hnd ci ci 1 2 hci hci (by omega) (by omega) (by simp [h'])).2; omega
            have hisChosen_iff : isChosen l = decide (chosenLit cl = l) := by
              by_cases hch : chosenLit cl = l
              · simp only [hch, decide_true]
                exact List.any_eq_true.mpr ⟨cl, by rw [hgci]; exact List.getElem_mem hci, by simp [hch]⟩
              · simp only [hch, decide_false]; rw [Bool.eq_false_iff]; intro htrue
                obtain ⟨c', hc'm, hc'eq⟩ := List.any_eq_true.mp htrue
                simp only [decide_eq_true_eq] at hc'eq
                obtain ⟨ci', hci', rfl⟩ := List.mem_iff_getElem.mp hc'm
                have hr'_ex : ∃ r' < 3, [p.2[ci'].1, p.2[ci'].2.1, p.2[ci'].2.2][r']? = some l := by
                  dsimp only [chosenLit] at hc'eq
                  generalize hrr : (chosenR p.2[ci']).val = rv at hc'eq
                  rcases (show rv = 0 ∨ rv = 1 ∨ rv = 2 by omega) with rfl | rfl | rfl
                  · change p.2[ci'].1 = l at hc'eq; exact ⟨0, by omega, by rw [← hc'eq]; rfl⟩
                  · change p.2[ci'].2.1 = l at hc'eq; exact ⟨1, by omega, by rw [← hc'eq]; rfl⟩
                  · change p.2[ci'].2.2 = l at hc'eq; exact ⟨2, by omega, by rw [← hc'eq]; rfl⟩
                have hr_ex : ∃ r < 3, [p.2[ci].1, p.2[ci].2.1, p.2[ci].2.2][r]? = some l := by
                  have hci_l' : p.2[ci].1 = l ∨ p.2[ci].2.1 = l ∨ p.2[ci].2.2 = l := by simpa only [hgci] using hci_l
                  rcases hci_l' with h0 | h1 | h2
                  · exact ⟨0, by omega, by simp [h0]⟩
                  · exact ⟨1, by omega, by simp [h1]⟩
                  · exact ⟨2, by omega, by simp [h2]⟩
                obtain ⟨r', hr', hreq'⟩ := hr'_ex; obtain ⟨r, hr, hreq⟩ := hr_ex
                have heq_ci := (nodup_flatMap_triple_unique p.2 hnd ci' ci r' r hci' hci hr' hr (by rw [hreq', hreq])).1
                subst heq_ci
                rw [← hgci] at hc'eq; exact hch hc'eq
            have hchosen_eval : chosenLit cl = l → eval l = true := by
              intro hch
              have hsat_cl := hsat cl (by rw [hgci]; exact List.getElem_mem hci)
              dsimp only [chosenLit, chosenR] at hch
              split_ifs at hch with h1 h2
              · simpa [← hch] using h1
              · simpa [← hch] using h2
              · rcases hsat_cl with hs1 | hs2 | hs3
                · exact absurd hs1 h1
                · exact absurd hs2 h2
                · simpa [eval, ← hch] using hs3
            have htap_both :
                tapM (varMode v (blk + 1)) = 2 ∧
                tapM (varMode v (blk + 2)) =
                  if (if s = 0 then varVal v && varB0 v
                      else if s = 1 then varVal v && varB1 v
                      else if s = 2 then (!varVal v) && varB0 v
                      else (!varVal v) && varB1 v)
                  then 0 else 2 := by
              dsimp only [varMode, blk]
              generalize varVal v = val; generalize varB0 v = b0; generalize varB1 v = b1
              have hs_cases : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by omega
              rcases hs_cases with hs0 | hs1 | hs2 | hs3
              · rw [hs0]; cases val <;> cases b0 <;> cases b1 <;> decide
              · rw [hs1]; cases val <;> cases b0 <;> cases b1 <;> decide
              · rw [hs2]; cases val <;> cases b0 <;> cases b1 <;> decide
              · rw [hs3]; cases val <;> cases b0 <;> cases b1 <;> decide
            have htap1_m := htap_both.1
            have htap2_m := htap_both.2
            have hact_eq : (if s = 0 then varVal v && varB0 v
                            else if s = 1 then varVal v && varB1 v
                            else if s = 2 then (!varVal v) && varB0 v
                            else (!varVal v) && varB1 v) =
                decide (chosenLit cl = l) := by
              have heval_l : eval l = if s < 2 then varVal v else !varVal v := by simp [eval, varVal, hlv, s]
              have hch_ev : decide (chosenLit cl = l) = true → eval l = true := fun h' => hchosen_eval (of_decide_eq_true h')
              have hs_cases : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by omega
              rcases hs_cases with hs0 | hs1 | hs2 | hs3
              · rw [hs0]; simp only [↓reduceIte, varB0, show 4 * v = l by omega, hisChosen_iff]
                cases hvv : varVal v <;> simp only [Bool.false_and, Bool.true_and, ↓reduceIte]
                · cases hdc : decide (chosenLit cl = l)
                  · rfl
                  · have := hch_ev hdc; simp [heval_l, hs0, hvv] at this
              · rw [hs1]; simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, varB1, show 4 * v + 1 = l by omega, hisChosen_iff]
                cases hvv : varVal v <;> simp only [Bool.false_and, Bool.true_and, ↓reduceIte]
                · cases hdc : decide (chosenLit cl = l)
                  · rfl
                  · have := hch_ev hdc; simp [heval_l, hs1, hvv] at this
              · rw [hs2]; simp only [show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, varB0, show 4 * v + 2 = l by omega, hisChosen_iff]
                cases hvv : varVal v <;> simp only [Bool.not_true, Bool.not_false, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
                · cases hdc : decide (chosenLit cl = l)
                  · rfl
                  · have := hch_ev hdc; simp [heval_l, hs2, hvv] at this
              · rw [hs3]; simp only [show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide, ↓reduceIte, varB1, show 4 * v + 3 = l by omega, hisChosen_iff]
                cases hvv : varVal v <;> simp only [Bool.not_true, Bool.not_false, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
                · cases hdc : decide (chosenLit cl = l)
                  · rfl
                  · have := hch_ev hdc; simp [heval_l, hs3, hvv] at this
            have hmatch_slot : ∀ (r w1 w2 : ℕ), r < 3 → 123 * n ≤ w1 → 123 * n ≤ w2 →
                (chosenLit cl = l ↔ r = rs.val) →
                (((varE v).zip (varC v)).filter pred).length +
                  (([((tap l).1, w1), ((tap l).2, w2)].zip
                    [(hIn (connM rs r)).1, (hIn (connM rs r)).2]).filter pred).length ≤ 1 := by
              intro r w1 w2 hr3 hw1 hw2 hch_iff
              have htap_ne : (tap l).1 ≠ (tap l).2 := by
                have ⟨_, _, _, _, hd⟩ := tap_inj_and_bounds n l l hl hl
                simp only [tap, hl, ↓reduceIte]; exact hd
              have hft := filter_tap_pair_len (tap l).1 (tap l).2 w1 w2
                (hIn (connM rs r)).1 (hIn (connM rs r)).2 u c (by omega) (by omega)
              rcases hk_tap with ⟨hu1, hk1⟩ | ⟨hu2, hk2⟩
              · have hin1 : (hIn (connM rs r)).1 = 2 := by dsimp only [connM, hIn]; split_ifs <;> rfl
                have htm : tapM (varMode v k) = 2 := by rw [hk1]; exact htap1_m
                have hpair_eq := hft.1 hu1 (by rw [hu1]; exact htap_ne)
                change (((varE v).zip (varC v)).filter pred).length +
                  ([(((tap l).1, w1), (hIn (connM rs r)).1), (((tap l).2, w2), (hIn (connM rs r)).2)].filter pred).length ≤ 1
                rw [hpair_eq, hin1]
                by_cases hc2 : c = 2
                · rw [if_pos hc2]; have hz := hvar_cnt.2 hd3 (hc2.trans htm.symm); omega
                · rw [if_neg hc2, add_zero]; exact hvar_cnt.1
              · have hin2 : (hIn (connM rs r)).2 = if decide (chosenLit cl = l) then 0 else 2 := by
                  have hdec : decide (chosenLit cl = l) = decide (r = rs.val) := decide_eq_decide.mpr hch_iff
                  rw [hdec]
                  dsimp only [connM, hIn]
                  by_cases hrr : r = rs.val
                  · simp only [hrr, decide_true, ↓reduceIte]; rfl
                  · simp only [hrr, decide_false, Bool.false_eq_true, ↓reduceIte]
                    split_ifs <;> rfl
                have htm : tapM (varMode v k) = if decide (chosenLit cl = l) then 0 else 2 := by
                  rw [hk2, ← hact_eq]; exact htap2_m
                have hpair_eq := hft.2 hu2 (by rw [hu2]; exact htap_ne.symm)
                change (((varE v).zip (varC v)).filter pred).length +
                  ([(((tap l).1, w1), (hIn (connM rs r)).1), (((tap l).2, w2), (hIn (connM rs r)).2)].filter pred).length ≤ 1
                rw [hpair_eq, hin2, ← htm]
                by_cases hct : c = tapM (varMode v k)
                · rw [if_pos hct]; have hz := hvar_cnt.2 hd3 hct; omega
                · rw [if_neg hct, add_zero]; exact hvar_cnt.1
            rcases hci_l with hl_eq0 | hl_eq1 | hl_eq2
            · have hne1 : cl.2.1 ≠ l := by rw [← hl_eq0]; exact hcl_nd.1.symm
              have hne2 : cl.2.2 ≠ l := by rw [← hl_eq0]; exact hcl_nd.2.1.symm
              have ⟨a1, b1⟩ := htap_ne_of_ne l cl.2.1 hl hl1 hne1 hlu
              have ⟨a2, b2⟩ := htap_ne_of_ne l cl.2.2 hl hl2 hne2 hlu
              rw [hl_eq0, hpair_zero _ _ _ _ _ a1 b1 (by omega) (by omega),
                  hpair_zero _ _ _ _ _ a2 b2 (by omega) (by omega), add_zero, add_zero]
              exact hmatch_slot 0 _ _ (by omega) (by omega) (by omega) (by
                dsimp only [chosenLit, rs]
                have hrv : (chosenR cl).val = 0 ∨ (chosenR cl).val = 1 ∨ (chosenR cl).val = 2 := by omega
                rcases hrv with h' | h' | h' <;> simp [h', hl_eq0, hne1, hne2])
            · have hne0 : cl.1 ≠ l := by rw [← hl_eq1]; exact hcl_nd.1
              have hne2 : cl.2.2 ≠ l := by rw [← hl_eq1]; exact hcl_nd.2.2.symm
              have ⟨a0, b0⟩ := htap_ne_of_ne l cl.1 hl hl0 hne0 hlu
              have ⟨a2, b2⟩ := htap_ne_of_ne l cl.2.2 hl hl2 hne2 hlu
              rw [hl_eq1, hpair_zero _ _ _ _ _ a0 b0 (by omega) (by omega),
                  hpair_zero _ _ _ _ _ a2 b2 (by omega) (by omega), zero_add, add_zero]
              exact hmatch_slot 1 _ _ (by omega) (by omega) (by omega) (by
                dsimp only [chosenLit, rs]
                have hrv : (chosenR cl).val = 0 ∨ (chosenR cl).val = 1 ∨ (chosenR cl).val = 2 := by omega
                rcases hrv with h' | h' | h' <;> simp [h', hl_eq1, hne0, hne2])
            · have hne0 : cl.1 ≠ l := by rw [← hl_eq2]; exact hcl_nd.2.1
              have hne1 : cl.2.1 ≠ l := by rw [← hl_eq2]; exact hcl_nd.2.2
              have ⟨a0, b0⟩ := htap_ne_of_ne l cl.1 hl hl0 hne0 hlu
              have ⟨a1, b1⟩ := htap_ne_of_ne l cl.2.1 hl hl1 hne1 hlu
              rw [hl_eq2, hpair_zero _ _ _ _ _ a0 b0 (by omega) (by omega),
                  hpair_zero _ _ _ _ _ a1 b1 (by omega) (by omega), zero_add, zero_add]
              exact hmatch_slot 2 _ _ (by omega) (by omega) (by omega) (by
                dsimp only [chosenLit, rs]
                have hrv : (chosenR cl).val = 0 ∨ (chosenR cl).val = 1 ∨ (chosenR cl).val = 2 := by omega
                rcases hrv with h' | h' | h' <;> simp [h', hl_eq2, hne0, hne1])
          · -- l does not occur in any clause
            have hclz : ((List.range m).map fun ci =>
                ((clE ci (p.2[ci]?.getD (0, 0, 0))).zip (clC (p.2[ci]?.getD (0, 0, 0)))).filter pred |>.length).sum = 0 := by
              apply List.sum_eq_zero; intro z hz
              obtain ⟨ci, hci, rfl⟩ := List.mem_map.mp hz; rw [List.mem_range] at hci
              rw [hcl_tap_only ci hci]
              have ⟨hl0, hl1, hl2⟩ := hcl_lits_lt ci hci
              set cl' := p.2[ci]?.getD (0, 0, 0)
              have ⟨a0, b0⟩ := htap_ne_of_ne l cl'.1 hl hl0 (fun h' => hocc ⟨ci, hci, Or.inl h'⟩) hlu
              have ⟨a1, b1⟩ := htap_ne_of_ne l cl'.2.1 hl hl1 (fun h' => hocc ⟨ci, hci, Or.inr (Or.inl h')⟩) hlu
              have ⟨a2, b2⟩ := htap_ne_of_ne l cl'.2.2 hl hl2 (fun h' => hocc ⟨ci, hci, Or.inr (Or.inr h')⟩) hlu
              rw [hpair_zero cl'.1 _ _ _ _ a0 b0 (by omega) (by omega),
                  hpair_zero cl'.2.1 _ _ _ _ a1 b1 (by omega) (by omega),
                  hpair_zero cl'.2.2 _ _ _ _ a2 b2 (by omega) (by omega)]
              rfl
            rw [hclz, add_zero]; exact hvar_cnt.1
        · have hclz := hcl_zero_if_not_tap (fun l hl => ⟨fun h' => htap_ex ⟨l, hl, Or.inl h'⟩, fun h' => htap_ex ⟨l, hl, Or.inr h'⟩⟩)
          rw [hclz, add_zero]; exact hvar_cnt.1

private lemma bks_3b2_sound (p : List Bool × List (ℕ × ℕ × ℕ)) :
    let n := p.1.length
    let m := p.2.length
    let valid3B2 := fun (n : ℕ) (clauses : List (ℕ × ℕ × ℕ)) (a : List Bool) =>
      let lits := clauses.flatMap fun c => [c.1, c.2.1, c.2.2]
      (∀ l ∈ lits, l < 4 * n) ∧ lits.Nodup ∧ a.length = n ∧
      ∀ c ∈ clauses,
        let eval := fun l : ℕ =>
          if l % 4 < 2 then a[l / 4]?.getD false else !(a[l / 4]?.getD false)
        eval c.1 = true ∨ eval c.2.1 = true ∨ eval c.2.2 = true
    let validSub3EC := fun (N : ℕ) (edges : List (ℕ × ℕ)) (col : List ℕ) =>
      (∀ e ∈ edges, e.1 < N ∧ e.2 < N ∧ e.1 ≠ e.2) ∧
      col.length = edges.length ∧
      (∀ i < edges.length, col[i]?.getD 3 < 3) ∧
      ∀ v < N, ∀ c < 3,
        ((List.range edges.length).filter fun i =>
          decide (col[i]?.getD 3 = c) &&
            match edges[i]? with | none => false | some e => decide (v = e.1) || decide (v = e.2)).length ≤ 1
    let hE := fun h : ℕ =>
      [(h, h + 1), (h, h + 5), (h + 1, h + 6), (h + 2, h + 4),
       (h + 2, h + 5), (h + 3, h + 5), (h + 3, h + 6), (h + 4, h + 6)]
    let varE := fun v : ℕ =>
      let bv := 123 * v
      (bv, bv + 3) :: (bv + 1, bv + 4) ::
        (List.range 17).flatMap (fun k =>
          let h := bv + 2 + 7 * k
          hE h ++ if k < 16 then [(h, h + 8), (h + 4, h + 9)]
                  else [(h, bv + 121), (h + 4, bv + 122)])
    let tap := fun l : ℕ =>
      if l < 4 * n then
        let s := l % 4
        let blk := if s < 2 then 4 * s else 4 * s + 1
        (123 * (l / 4) + 7 * blk + 12, 123 * (l / 4) + 7 * blk + 19)
      else (0, 1)
    let connE := fun (bc r l : ℕ) =>
      let h := bc + 6 + 7 * r
      let t := tap l
      (t.1, h + 1) :: (t.2, h + 2) :: (hE h ++ [(h, bc + r), (h + 4, bc + r + 3)])
    let clE := fun (ci : ℕ) (c : ℕ × ℕ × ℕ) =>
      let bc := 123 * n + 27 * ci
      [(bc, bc + 1), (bc + 1, bc + 2), (bc + 2, bc + 3),
       (bc + 3, bc + 4), (bc + 4, bc + 5), (bc + 5, bc)] ++
      connE bc 0 c.1 ++ connE bc 1 c.2.1 ++ connE bc 2 c.2.2
    let enc := (List.replicate (123 * n + 27 * m) false,
      (List.range n).flatMap varE ++
        (List.range m).flatMap (fun ci => clE ci (p.2[ci]?.getD (0, 0, 0))))
    (∃ a : List Bool, valid3B2 n p.2 a) → ∀ col : List ℕ, validSub3EC enc.1.length enc.2 col →
      valid3B2 n p.2 ((List.range n).map fun v =>
        decide (col[172 * v]?.getD 3 = col[172 * v + 1]?.getD 3)) := by
  dsimp only
  rw [List.length_replicate]
  rintro ⟨a0, hlits_lt, hnd, _, _⟩ col ⟨_, _, hcol, hvalid⟩
  set n := p.1.length
  set m := p.2.length
  set N := 123 * n + 27 * m
  let hE : ℕ → List (ℕ × ℕ) := fun h =>
    [(h, h + 1), (h, h + 5), (h + 1, h + 6), (h + 2, h + 4),
     (h + 2, h + 5), (h + 3, h + 5), (h + 3, h + 6), (h + 4, h + 6)]
  let varE : ℕ → List (ℕ × ℕ) := fun v =>
    let bv := 123 * v
    (bv, bv + 3) :: (bv + 1, bv + 4) ::
      (List.range 17).flatMap (fun k =>
        let h := bv + 2 + 7 * k
        hE h ++ if k < 16 then [(h, h + 8), (h + 4, h + 9)]
                else [(h, bv + 121), (h + 4, bv + 122)])
  let tap : ℕ → ℕ × ℕ := fun l =>
    if l < 4 * n then
      let s := l % 4
      let blk := if s < 2 then 4 * s else 4 * s + 1
      (123 * (l / 4) + 7 * blk + 12, 123 * (l / 4) + 7 * blk + 19)
    else (0, 1)
  let connE : ℕ → ℕ → ℕ → List (ℕ × ℕ) := fun bc r l =>
    let h := bc + 6 + 7 * r
    let t := tap l
    (t.1, h + 1) :: (t.2, h + 2) :: (hE h ++ [(h, bc + r), (h + 4, bc + r + 3)])
  let clE : ℕ → ℕ × ℕ × ℕ → List (ℕ × ℕ) := fun ci c =>
    let bc := 123 * n + 27 * ci
    [(bc, bc + 1), (bc + 1, bc + 2), (bc + 2, bc + 3),
     (bc + 3, bc + 4), (bc + 4, bc + 5), (bc + 5, bc)] ++
    connE bc 0 c.1 ++ connE bc 1 c.2.1 ++ connE bc 2 c.2.2
  let varPart := (List.range n).flatMap varE
  let clPart := (List.range m).flatMap (fun ci => clE ci (p.2[ci]?.getD (0, 0, 0)))
  let edges := varPart ++ clPart
  have hvarE_len : ∀ v, (varE v).length = 172 := by
    intro v
    have h17 := flatMap_length_const (List.range 17)
      (fun k => let h := 123 * v + 2 + 7 * k
        hE h ++ if k < 16 then [(h, h + 8), (h + 4, h + 9)] else [(h, 123 * v + 121), (h + 4, 123 * v + 122)]) 10
      (fun k _ => by dsimp only [hE]; split_ifs <;> simp)
    show ((123 * v, 123 * v + 3) :: (123 * v + 1, 123 * v + 4) :: _).length = 172
    simpa using h17
  have hclE_len : ∀ ci c, (clE ci c).length = 42 := fun _ _ => by simp [clE, connE, hE]
  have hvarPart_len : varPart.length = n * 172 := by
    simpa [varPart] using flatMap_length_const (List.range n) varE 172 (fun v _ => hvarE_len v)
  have hclPart_len : clPart.length = m * 42 := by
    simpa [clPart] using flatMap_length_const (List.range m) (fun ci => clE ci (p.2[ci]?.getD (0, 0, 0))) 42
      (fun ci _ => hclE_len ci _)
  have hedges_len : edges.length = n * 172 + m * 42 := by simp [edges, hvarPart_len, hclPart_len]
  have hvar_get : ∀ v < n, ∀ r < 172, edges[v * 172 + r]? = (varE v)[r]? := by
    intro v hv r hr
    rw [List.getElem?_append_left (by rw [hvarPart_len]; nlinarith)]
    have hg := getElem?_flatMap_const (List.range n) varE 172 (fun u _ => hvarE_len u) v r (by simpa using hv) hr
    simpa [List.getElem_range (by simpa using hv)] using hg
  have hcl_get : ∀ ci < m, ∀ r < 42, edges[n * 172 + (ci * 42 + r)]? = (clE ci (p.2[ci]?.getD (0, 0, 0)))[r]? := by
    intro ci hci r hr
    rw [List.getElem?_append_right (by rw [hvarPart_len]; omega)]
    have hsub : n * 172 + (ci * 42 + r) - varPart.length = ci * 42 + r := by rw [hvarPart_len]; omega
    rw [hsub]
    have hg := getElem?_flatMap_const (List.range m) (fun ci => clE ci (p.2[ci]?.getD (0, 0, 0))) 42
      (fun u _ => hclE_len u _) ci r (by simpa using hci) hr
    simpa [List.getElem_range (by simpa using hci)] using hg
  have hvarE_h_get : ∀ v k r, k < 17 → r < 10 →
      (varE v)[2 + (k * 10 + r)]? =
        (let h := 123 * v + 2 + 7 * k
         hE h ++ if k < 16 then [(h, h + 8), (h + 4, h + 9)]
                 else [(h, 123 * v + 121), (h + 4, 123 * v + 122)])[r]? := by
    intro v k r hk hr
    show ((123 * v, 123 * v + 3) :: (123 * v + 1, 123 * v + 4) :: _)[2 + (k * 10 + r)]? = _
    simp only [Nat.add_comm 2, List.getElem?_cons_succ]
    have hg := getElem?_flatMap_const (List.range 17)
      (fun k => let h := 123 * v + 2 + 7 * k
        hE h ++ if k < 16 then [(h, h + 8), (h + 4, h + 9)] else [(h, 123 * v + 121), (h + 4, 123 * v + 122)]) 10
      (fun k _ => by dsimp only [hE]; split_ifs <;> simp) k r (by simpa using hk) hr
    simpa [List.getElem_range (by simpa using hk)] using hg
  let a : List Bool := (List.range n).map fun v =>
    decide (col[172 * v]?.getD 3 = col[172 * v + 1]?.getD 3)
  refine ⟨hlits_lt, hnd, by simp, ?_⟩
  intro c hc_mem
  obtain ⟨ci, hci, rfl⟩ := List.mem_iff_getElem.mp hc_mem
  have hcol_e : ∀ i < edges.length, col[i]?.getD 3 < 3 := hcol
  have hvalid_e : ∀ v < N, ∀ c < 3,
      ((List.range edges.length).filter fun i =>
        decide (col[i]?.getD 3 = c) &&
          match edges[i]? with | none => false | some e => decide (v = e.1) || decide (v = e.2)).length ≤ 1 := hvalid
  clear hcol hvalid
  generalize hedges_eq : edges = E at hcol_e hvalid_e hedges_len hvar_get hcl_get
  clear hedges_eq hvarPart_len hclPart_len edges varPart clPart hvarE_len hclE_len
  let fc : (i : ℕ) → i < E.length → Fin 3 := fun i hi => ⟨col[i]?.getD 3, hcol_e i hi⟩
  have fne : ∀ (i j : ℕ) (hi : i < E.length) (hj : j < E.length),
      i ≠ j → ∀ v < N, (v = E[i].1 ∨ v = E[i].2) → (v = E[j].1 ∨ v = E[j].2) →
      fc i hi ≠ fc j hj := by
    intro i j hi hj hij v hv hvi hvj hfeq
    exact validSub3EC_ne_of_share N E col hvalid_e hcol_e i j hi hj hij v hv hvi hvj (congrArg Fin.val hfeq)
  have get_eq : ∀ {i e}, (hi : i < E.length) → E[i]? = some e → E[i] = e := by
    intro i e hi hq; rw [List.getElem?_eq_getElem hi] at hq; exact Option.some.inj hq
  -- Step 1: Variable chain soundness
  let inIdx : ℕ → ℕ → ℕ := fun v k => if k = 0 then v * 172 else v * 172 + 2 + (k - 1) * 10 + 8
  have hin_lt : ∀ v < n, ∀ k ≤ 17, inIdx v k + 1 < E.length := by
    intro v hv k hk; dsimp only [inIdx]; split_ifs <;> (rw [hedges_len]; omega)
  have hvar_h_sound : ∀ (v : ℕ) (hv : v < n) (k : ℕ) (hk : k < 17),
      let base := v * 172 + 2 + k * 10
      let a1 := fc (inIdx v k) (by have := hin_lt v hv k (by omega); omega)
      let a2 := fc (inIdx v k + 1) (hin_lt v hv k (by omega))
      let b1 := fc (inIdx v (k + 1)) (by have := hin_lt v hv (k + 1) (by omega); omega)
      let b2 := fc (inIdx v (k + 1) + 1) (hin_lt v hv (k + 1) (by omega))
      let tp := -(fc (base + 5) (by rw [hedges_len]; omega) + fc (base + 6) (by rw [hedges_len]; omega))
      ((a1 = a2) ↔ (b1 ≠ b2)) ∧
      (a1 ≠ a2 → tp = -(a1 + a2)) ∧
      (b1 ≠ b2 → tp = -(b1 + b2)) := by
    intro v hv k hk
    set h := 123 * v + 2 + 7 * k
    set base := v * 172 + 2 + k * 10
    have hbase_lt : base + 7 < E.length := by rw [hedges_len]; omega
    have hget_r : ∀ r < 10, E[base + r]? =
        (hE h ++ if k < 16 then [(h, h + 8), (h + 4, h + 9)] else [(h, 123 * v + 121), (h + 4, 123 * v + 122)])[r]? := by
      intro r hr
      have heq : base + r = v * 172 + (2 + (k * 10 + r)) := by omega
      rw [heq, hvar_get v hv (2 + (k * 10 + r)) (by omega), hvarE_h_get v k r hk hr]
    have hget_in : E[inIdx v k]? = some (if k = 0 then (123 * v, h + 1) else (h - 7, h + 1)) ∧
                   E[inIdx v k + 1]? = some (if k = 0 then (123 * v + 1, h + 2) else (h - 3, h + 2)) := by
      by_cases hk0 : k = 0
      · subst hk0
        have h1 : E[v * 172]? = (varE v)[0]? := by simpa only [Nat.add_zero] using hvar_get v hv 0 (by omega)
        have h2 : E[v * 172 + 1]? = (varE v)[1]? := hvar_get v hv 1 (by omega)
        simp only [inIdx, ↓reduceIte, h, Nat.mul_zero, Nat.add_zero]
        simpa [varE] using And.intro h1 h2
      · have hkp : k - 1 < 16 := by omega
        have h1 := (hvar_get v hv (2 + ((k - 1) * 10 + 8)) (by omega)).trans
          (hvarE_h_get v (k - 1) 8 (by omega) (by omega))
        have h2 := (hvar_get v hv (2 + ((k - 1) * 10 + 9)) (by omega)).trans
          (hvarE_h_get v (k - 1) 9 (by omega) (by omega))
        simp only [inIdx, hk0, ↓reduceIte]
        have ha1 : v * 172 + 2 + (k - 1) * 10 + 8 = v * 172 + (2 + ((k - 1) * 10 + 8)) := by omega
        have ha2 : v * 172 + 2 + (k - 1) * 10 + 8 + 1 = v * 172 + (2 + ((k - 1) * 10 + 9)) := by omega
        rw [ha2, ha1, h1, h2]
        simp only [hkp, ↓reduceIte, hE]
        have hx1 : 123 * v + 2 + 7 * (k - 1) = h - 7 := by omega
        have hx2 : 123 * v + 2 + 7 * (k - 1) + 8 = h + 1 := by omega
        have hx3 : 123 * v + 2 + 7 * (k - 1) + 4 = h - 3 := by omega
        have hx4 : 123 * v + 2 + 7 * (k - 1) + 9 = h + 2 := by omega
        rw [hx2, hx3, hx4, hx1]; simp
    have hget_out : E[inIdx v (k + 1)]? = some (h, if k < 16 then h + 8 else 123 * v + 121) ∧
                    E[inIdx v (k + 1) + 1]? = some (h + 4, if k < 16 then h + 9 else 123 * v + 122) := by
      have ho1 := hget_r 8 (by omega)
      have ho2 := hget_r 9 (by omega)
      have he1 : inIdx v (k + 1) = base + 8 := by simp [inIdx, base]
      rw [he1, ho1, show base + 8 + 1 = base + 9 by omega, ho2]
      split_ifs <;> simp [hE]
    have hin1_lt : inIdx v k < E.length := by have := hin_lt v hv k (by omega); omega
    have hin2_lt : inIdx v k + 1 < E.length := hin_lt v hv k (by omega)
    have hout1_lt : inIdx v (k + 1) < E.length := by have := hin_lt v hv (k + 1) (by omega); omega
    have hout2_lt : inIdx v (k + 1) + 1 < E.length := hin_lt v hv (k + 1) (by omega)
    exact h_sound_at N E col hvalid_e hcol_e h base (inIdx v k) (inIdx v k + 1) (inIdx v (k + 1)) (inIdx v (k + 1) + 1)
      (by omega) hbase_lt hin1_lt hin2_lt hout1_lt hout2_lt
      (by simp only [inIdx, base]; split_ifs <;> omega)
      (by simp only [inIdx, base]; split_ifs <;> omega)
      (by simp only [inIdx, base]; split_ifs <;> omega)
      (by simp only [inIdx, base]; split_ifs <;> omega)
      (by simpa [hE] using hget_r 0 (by omega))
      (by simpa [hE] using hget_r 1 (by omega))
      (by simpa [hE] using hget_r 2 (by omega))
      (by simpa [hE] using hget_r 3 (by omega))
      (by simpa [hE] using hget_r 4 (by omega))
      (by simpa [hE] using hget_r 5 (by omega))
      (by simpa [hE] using hget_r 6 (by omega))
      (by simpa [hE] using hget_r 7 (by omega))
      (Or.inr (by rw [get_eq hin1_lt hget_in.1]; split_ifs <;> rfl))
      (Or.inr (by rw [get_eq hin2_lt hget_in.2]; split_ifs <;> rfl))
      (Or.inl (by rw [get_eq hout1_lt hget_out.1]))
      (Or.inl (by rw [get_eq hout2_lt hget_out.2]))
  -- Step 2: Parity propagation along variable chain
  have hvar_parity : ∀ (v : ℕ) (hv : v < n) (k : ℕ) (hk : k ≤ 17),
      (fc (inIdx v k) (by have := hin_lt v hv k (by omega); omega) =
       fc (inIdx v k + 1) (hin_lt v hv k (by omega))) ↔
      ((if k % 2 = 0 then a[v]?.getD false else !(a[v]?.getD false)) = true) := by
    intro v hv k
    induction k with
    | zero =>
      intro _
      have ha_v : a[v]?.getD false = decide (col[172 * v]?.getD 3 = col[172 * v + 1]?.getD 3) := by
        simp [a, List.getElem?_eq_getElem (show v < (List.range n).length by simpa using hv),
              List.getElem_range (by simpa using hv)]
      rw [if_pos (by decide : 0 % 2 = 0), ha_v, decide_eq_true_eq]
      change (⟨col[v * 172]?.getD 3, _⟩ : Fin 3) = ⟨col[v * 172 + 1]?.getD 3, _⟩ ↔ _
      rw [Fin.ext_iff]; dsimp only; rw [Nat.mul_comm v 172]
    | succ k ih =>
      intro hk17
      have hstep := (hvar_h_sound v hv k (by omega)).1
      have ih' := ih (by omega)
      have hmod : (k + 1) % 2 = 0 ↔ ¬(k % 2 = 0) := by omega
      constructor
      · intro h
        have hna := fun ha => (hstep.mp ha) h
        have hnf : ¬ ((if k % 2 = 0 then a[v]?.getD false else !(a[v]?.getD false)) = true) :=
          fun ht => hna (ih'.mpr ht)
        by_cases hka : k % 2 = 0
        · have hka1 : ¬((k + 1) % 2 = 0) := fun hc => hmod.mp hc hka
          cases hav : a[v]?.getD false <;>
            simp only [hka, hka1, hav, ↓reduceIte, Bool.not_false, Bool.not_true] at hnf ⊢
          exact absurd trivial hnf
        · have hka1 : (k + 1) % 2 = 0 := hmod.mpr hka
          cases hav : a[v]?.getD false <;>
            simp only [hka, hka1, hav, ↓reduceIte, Bool.not_false, Bool.not_true] at hnf ⊢
          exact absurd trivial hnf
      · intro h
        have hnf : ¬ ((if k % 2 = 0 then a[v]?.getD false else !(a[v]?.getD false)) = true) := by
          by_cases hka : k % 2 = 0
          · have hka1 : ¬((k + 1) % 2 = 0) := fun hc => hmod.mp hc hka
            cases hav : a[v]?.getD false <;>
              simp only [hka, hka1, hav, ↓reduceIte, Bool.not_false, Bool.not_true] at h ⊢
            · exact Bool.false_ne_true
            · exact absurd h Bool.false_ne_true
          · have hka1 : (k + 1) % 2 = 0 := hmod.mpr hka
            cases hav : a[v]?.getD false <;>
              simp only [hka, hka1, hav, ↓reduceIte, Bool.not_false, Bool.not_true] at h ⊢
            · exact absurd h Bool.false_ne_true
            · exact Bool.false_ne_true
        have hna := fun ha => hnf (ih'.mp ha)
        by_contra hne
        exact hna (hstep.mpr hne)
  -- Step 3: False literal forces connector output to have distinct colors
  have hfalse_conn : ∀ (r l : ℕ) (hr3 : r < 3) (hl : l < 4 * n),
      (if l % 4 < 2 then a[l / 4]?.getD false else !(a[l / 4]?.getD false)) = false →
      (∀ k < 12, E[n * 172 + ci * 42 + 6 + 12 * r + k]? = (connE (123 * n + 27 * ci) r l)[k]?) →
      fc (n * 172 + ci * 42 + 6 + 12 * r + 10) (by rw [hedges_len]; omega) ≠
      fc (n * 172 + ci * 42 + 6 + 12 * r + 11) (by rw [hedges_len]; omega) := by
    intro r l hr3 hl heval_f hck
    set bc := 123 * n + 27 * ci
    set cbase := n * 172 + ci * 42 + 6 + 12 * r
    have hce0 : E[cbase]? = some ((tap l).1, bc + 6 + 7 * r + 1) := by
      have h0 := hck 0 (by decide)
      rw [Nat.add_zero] at h0
      exact h0
    have hce1 : E[cbase + 1]? = some ((tap l).2, bc + 6 + 7 * r + 2) := hck 1 (by decide)
    have hceh : ∀ j < 8, E[cbase + 2 + j]? = (hE (bc + 6 + 7 * r))[j]? := by
      intro j hj
      have hk := hck (2 + j) (by omega)
      have hidx : cbase + 2 + j = n * 172 + ci * 42 + 6 + 12 * r + (2 + j) := by dsimp only [cbase]; omega
      rw [hidx, hk]
      dsimp only [connE]
      rw [Nat.add_comm 2 j, List.getElem?_cons_succ, List.getElem?_cons_succ,
          List.getElem?_append_left (show j < (hE (bc + 6 + 7 * r)).length from hj)]
    have hce10 : E[cbase + 10]? = some (bc + 6 + 7 * r, bc + r) := hck 10 (by decide)
    have hce11 : E[cbase + 11]? = some (bc + 6 + 7 * r + 4, bc + r + 3) := hck 11 (by decide)
    set v := l / 4; set s := l % 4; set blk := if s < 2 then 4 * s else 4 * s + 1
    have hv : v < n := by omega
    have hblk15 : blk + 2 < 17 := by dsimp only [blk]; split_ifs <;> omega
    have hbridge_ne :
        fc (inIdx v (blk + 2)) (by have := hin_lt v hv (blk + 2) (by omega); omega) ≠
        fc (inIdx v (blk + 2) + 1) (hin_lt v hv (blk + 2) (by omega)) := by
      intro heq
      have hp := (hvar_parity v hv (blk + 2) (by omega)).mp heq
      have hpar : (blk + 2) % 2 = 0 ↔ s < 2 := by
        have hs : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by omega
        rcases hs with h' | h' | h' | h' <;> simp [blk, h']
      by_cases hs2 : s < 2
      · have hm0 : (blk + 2) % 2 = 0 := hpar.mpr hs2
        rw [if_pos hm0] at hp
        rw [if_pos hs2] at heval_f
        exact Bool.false_ne_true (heval_f.symm.trans hp)
      · have hm0 : ¬ ((blk + 2) % 2 = 0) := fun h' => hs2 (hpar.mp h')
        rw [if_neg hm0] at hp
        rw [if_neg hs2] at heval_f
        exact Bool.false_ne_true (heval_f.symm.trans hp)
    have htp1 := (hvar_h_sound v hv (blk + 1) (by omega)).2.2 hbridge_ne
    have htp2 := (hvar_h_sound v hv (blk + 2) (by omega)).2.1 hbridge_ne
    set b1 := v * 172 + 2 + (blk + 1) * 10
    set b2 := v * 172 + 2 + (blk + 2) * 10
    have hget_t1_5 : E[b1 + 5]? = some ((tap l).1, 123 * v + 2 + 7 * (blk + 1) + 5) := by
      have heq : b1 + 5 = v * 172 + (2 + ((blk + 1) * 10 + 5)) := by omega
      rw [heq, hvar_get v hv _ (by omega), hvarE_h_get v (blk + 1) 5 (by omega) (by omega),
          List.getElem?_append_left (by simp [hE])]
      dsimp only [hE, List.getElem?_cons_succ, List.getElem?_cons_zero]
      simp only [tap, hl, ↓reduceIte]; congr 2; dsimp only [v, s, blk]; split_ifs <;> omega
    have hget_t1_6 : E[b1 + 6]? = some ((tap l).1, 123 * v + 2 + 7 * (blk + 1) + 6) := by
      have heq : b1 + 6 = v * 172 + (2 + ((blk + 1) * 10 + 6)) := by omega
      rw [heq, hvar_get v hv _ (by omega), hvarE_h_get v (blk + 1) 6 (by omega) (by omega),
          List.getElem?_append_left (by simp [hE])]
      dsimp only [hE, List.getElem?_cons_succ, List.getElem?_cons_zero]
      simp only [tap, hl, ↓reduceIte]; congr 2; dsimp only [v, s, blk]; split_ifs <;> omega
    have hget_t2_5 : E[b2 + 5]? = some ((tap l).2, 123 * v + 2 + 7 * (blk + 2) + 5) := by
      have heq : b2 + 5 = v * 172 + (2 + ((blk + 2) * 10 + 5)) := by omega
      rw [heq, hvar_get v hv _ (by omega), hvarE_h_get v (blk + 2) 5 (by omega) (by omega),
          List.getElem?_append_left (by simp [hE])]
      dsimp only [hE, List.getElem?_cons_succ, List.getElem?_cons_zero]
      simp only [tap, hl, ↓reduceIte]; congr 2; dsimp only [v, s, blk]; split_ifs <;> omega
    have hget_t2_6 : E[b2 + 6]? = some ((tap l).2, 123 * v + 2 + 7 * (blk + 2) + 6) := by
      have heq : b2 + 6 = v * 172 + (2 + ((blk + 2) * 10 + 6)) := by omega
      rw [heq, hvar_get v hv _ (by omega), hvarE_h_get v (blk + 2) 6 (by omega) (by omega),
          List.getElem?_append_left (by simp [hE])]
      dsimp only [hE, List.getElem?_cons_succ, List.getElem?_cons_zero]
      simp only [tap, hl, ↓reduceIte]; congr 2; dsimp only [v, s, blk]; split_ifs <;> omega
    have ⟨ht1_lt, ht2_lt, _⟩ := tap_inj_and_bounds n l l hl hl
    have ht1_N : (tap l).1 < N := by simp only [tap, hl, ↓reduceIte]; omega
    have ht2_N : (tap l).2 < N := by simp only [tap, hl, ↓reduceIte]; omega
    have hbounds : cbase + 11 < E.length ∧ b1 + 6 < E.length ∧ b2 + 6 < E.length := by
      rw [hedges_len]
      have h1 : n * 172 + ci * 42 + 6 + 12 * r + 11 < n * 172 + m * 42 := by
        have h1a : (ci + 1) * 42 ≤ m * 42 := Nat.mul_le_mul_right 42 hci
        have h1b : ci * 42 + 42 = (ci + 1) * 42 := by rw [Nat.add_mul, Nat.one_mul]
        have h1c : 12 * r ≤ 24 := Nat.mul_le_mul_left 12 (Nat.le_of_lt_succ hr3)
        have h1d : 6 + 12 * r + 11 < 42 := Nat.lt_of_le_of_lt
          (Nat.add_le_add_right (Nat.add_le_add_left h1c 6) 11) (by decide : 6 + 24 + 11 < 42)
        have h1e : n * 172 + ci * 42 + 6 + 12 * r + 11 = n * 172 + (ci * 42 + (6 + 12 * r + 11)) := by
          simp only [Nat.add_assoc]
        rw [h1e]
        exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.add_lt_add_left h1d (ci * 42)) (n * 172))
          (Nat.add_le_add_left (h1b ▸ h1a) (n * 172))
      have h2 : v * 172 + 2 + (blk + 2) * 10 + 6 < n * 172 + m * 42 := by
        have h2a : (v + 1) * 172 ≤ n * 172 := Nat.mul_le_mul_right 172 hv
        have h2b : v * 172 + 172 = (v + 1) * 172 := by rw [Nat.add_mul, Nat.one_mul]
        have h2c : (blk + 2) * 10 ≤ 160 := Nat.mul_le_mul_right 10 (Nat.le_of_lt_succ hblk15)
        have h2d : v * 172 + 2 + (blk + 2) * 10 + 6 < v * 172 + 172 := by
          rw [Nat.add_assoc, Nat.add_assoc]
          exact Nat.add_lt_add_left (Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.add_le_add_right h2c 6) 2) (by decide)) _
        exact Nat.lt_of_lt_of_le h2d (Nat.le_trans (h2b ▸ h2a) (Nat.le_add_right _ _))
      have h3 : v * 172 + 2 + (blk + 1) * 10 + 6 < n * 172 + m * 42 :=
        Nat.lt_trans (Nat.add_lt_add_right (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (by decide)) _) _) h2
      exact ⟨h1, h3, h2⟩
    have hcb0_lt : cbase < E.length := Nat.lt_of_le_of_lt (Nat.le_add_right cbase 11) hbounds.1
    have hcb1_lt : cbase + 1 < E.length := Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide : 1 ≤ 11) cbase) hbounds.1
    have hcb_b_lt : cbase + 2 + 7 < E.length := Nat.lt_of_le_of_lt (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (by decide : 9 ≤ 11) cbase) hbounds.1
    have hcb10_lt : cbase + 10 < E.length := Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide : 10 ≤ 11) cbase) hbounds.1
    have hcb11_lt : cbase + 11 < E.length := hbounds.1
    have hb1_5_lt : b1 + 5 < E.length := Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide : 5 ≤ 6) b1) hbounds.2.1
    have hb1_6_lt : b1 + 6 < E.length := hbounds.2.1
    have hb2_5_lt : b2 + 5 < E.length := Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide : 5 ≤ 6) b2) hbounds.2.2
    have hb2_6_lt : b2 + 6 < E.length := hbounds.2.2
    have hce0' : E[cbase]? = some ((tap l).1, bc + 6 + 7 * r + 1) := hce0
    have hce1' : E[cbase + 1]? = some ((tap l).2, bc + 6 + 7 * r + 2) := hce1
    have hce10' : E[cbase + 10]? = some (bc + 6 + 7 * r, bc + r) := hce10
    have hce11' : E[cbase + 11]? = some (bc + 6 + 7 * r + 4, bc + r + 3) := hce11
    have hcol_c0 : fc cbase hcb0_lt = -(fc (b1 + 5) hb1_5_lt + fc (b1 + 6) hb1_6_lt) :=
      fin3_third_eq _ _ _
        (fne (b1 + 5) (b1 + 6) hb1_5_lt hb1_6_lt (by omega) (tap l).1 ht1_N
          (Or.inl (by rw [get_eq hb1_5_lt hget_t1_5])) (Or.inl (by rw [get_eq hb1_6_lt hget_t1_6])))
        (fne (b1 + 5) cbase hb1_5_lt hcb0_lt (by omega) (tap l).1 ht1_N
          (Or.inl (by rw [get_eq hb1_5_lt hget_t1_5])) (Or.inl (by rw [get_eq hcb0_lt hce0'])))
        (fne (b1 + 6) cbase hb1_6_lt hcb0_lt (by omega) (tap l).1 ht1_N
          (Or.inl (by rw [get_eq hb1_6_lt hget_t1_6])) (Or.inl (by rw [get_eq hcb0_lt hce0'])))
    have hcol_c1 : fc (cbase + 1) hcb1_lt = -(fc (b2 + 5) hb2_5_lt + fc (b2 + 6) hb2_6_lt) :=
      fin3_third_eq _ _ _
        (fne (b2 + 5) (b2 + 6) hb2_5_lt hb2_6_lt (by omega) (tap l).2 ht2_N
          (Or.inl (by rw [get_eq hb2_5_lt hget_t2_5])) (Or.inl (by rw [get_eq hb2_6_lt hget_t2_6])))
        (fne (b2 + 5) (cbase + 1) hb2_5_lt hcb1_lt (by omega) (tap l).2 ht2_N
          (Or.inl (by rw [get_eq hb2_5_lt hget_t2_5])) (Or.inl (by rw [get_eq hcb1_lt hce1'])))
        (fne (b2 + 6) (cbase + 1) hb2_6_lt hcb1_lt (by omega) (tap l).2 ht2_N
          (Or.inl (by rw [get_eq hb2_6_lt hget_t2_6])) (Or.inl (by rw [get_eq hcb1_lt hce1'])))
    have htap_eq : fc cbase hcb0_lt = fc (cbase + 1) hcb1_lt := by rw [hcol_c0, hcol_c1, htp1, htp2]
    have hconn_s := (h_sound_at N E col hvalid_e hcol_e (bc + 6 + 7 * r) (cbase + 2)
      cbase (cbase + 1) (cbase + 10) (cbase + 11)
      (by omega) hcb_b_lt hcb0_lt hcb1_lt hcb10_lt hcb11_lt
      (by omega) (by omega) (by omega) (by omega)
      (by simpa [hE] using hceh 0 (by omega)) (by simpa [hE] using hceh 1 (by omega))
      (by simpa [hE] using hceh 2 (by omega)) (by simpa [hE] using hceh 3 (by omega))
      (by simpa [hE] using hceh 4 (by omega)) (by simpa [hE] using hceh 5 (by omega))
      (by simpa [hE] using hceh 6 (by omega)) (by simpa [hE] using hceh 7 (by omega))
      (Or.inr (by rw [get_eq hcb0_lt hce0'])) (Or.inr (by rw [get_eq hcb1_lt hce1']))
      (Or.inl (by rw [get_eq hcb10_lt hce10'])) (Or.inl (by rw [get_eq hcb11_lt hce11']))).1
    exact hconn_s.mp htap_eq
  -- Step 4: Clause C_6 contradiction
  by_contra hnot_sat
  push Not at hnot_sat
  have hf0 : (if p.2[ci].1 % 4 < 2 then a[p.2[ci].1 / 4]?.getD false else !(a[p.2[ci].1 / 4]?.getD false)) = false :=
    Bool.eq_false_iff.mpr hnot_sat.1
  have hf1 : (if p.2[ci].2.1 % 4 < 2 then a[p.2[ci].2.1 / 4]?.getD false else !(a[p.2[ci].2.1 / 4]?.getD false)) = false :=
    Bool.eq_false_iff.mpr hnot_sat.2.1
  have hf2 : (if p.2[ci].2.2 % 4 < 2 then a[p.2[ci].2.2 / 4]?.getD false else !(a[p.2[ci].2.2 / 4]?.getD false)) = false :=
    Bool.eq_false_iff.mpr hnot_sat.2.2
  have hl0 : p.2[ci].1 < 4 * n := hlits_lt _ (List.mem_flatMap.mpr ⟨p.2[ci], List.getElem_mem hci, by simp⟩)
  have hl1 : p.2[ci].2.1 < 4 * n := hlits_lt _ (List.mem_flatMap.mpr ⟨p.2[ci], List.getElem_mem hci, by simp⟩)
  have hl2 : p.2[ci].2.2 < 4 * n := hlits_lt _ (List.mem_flatMap.mpr ⟨p.2[ci], List.getElem_mem hci, by simp⟩)
  set bc := 123 * n + 27 * ci
  set cb := n * 172 + ci * 42
  have hcb41 : cb + 41 < E.length := by
    rw [hedges_len]
    have h1 : (ci + 1) * 42 ≤ m * 42 := Nat.mul_le_mul_right 42 hci
    have h2 : ci * 42 + 42 = (ci + 1) * 42 := by rw [Nat.add_mul, Nat.one_mul]
    have h3 : cb + 41 < n * 172 + (ci * 42 + 42) := by
      dsimp only [cb]; rw [Nat.add_assoc]
      exact Nat.add_lt_add_left (Nat.add_lt_add_left (by decide : 41 < 42) _) _
    exact Nat.lt_of_lt_of_le h3 (Nat.add_le_add_left (h2 ▸ h1) _)
  have hcb_lt : ∀ r ≤ 41, cb + r < E.length := fun r hr =>
    Nat.lt_of_le_of_lt (Nat.add_le_add_left hr cb) hcb41
  have hcb0_lt : cb < E.length := Nat.lt_of_le_of_lt (Nat.le_add_right cb 41) hcb41
  have hbc5 : bc + 5 < N := by
    dsimp only [bc, N]
    have h1 : (ci + 1) * 27 ≤ m * 27 := Nat.mul_le_mul_right 27 hci
    have h2 : 27 * (ci + 1) = 27 * ci + 27 := by rw [Nat.mul_add, Nat.mul_one]
    have h3 : 27 * (ci + 1) ≤ 27 * m := by rw [Nat.mul_comm 27, Nat.mul_comm 27 m]; exact h1
    rw [Nat.add_assoc]
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.add_lt_add_left (by decide : 5 < 27) _) _) (Nat.add_le_add_left (h2 ▸ h3) _)
  have hbc_lt : ∀ r ≤ 5, bc + r < N := fun r hr =>
    Nat.lt_of_le_of_lt (Nat.add_le_add_left hr bc) hbc5
  have hbc0_lt : bc < N := Nat.lt_of_le_of_lt (Nat.le_add_right bc 5) hbc5
  have hcl_get' : ∀ r < 42, E[cb + r]? = (clE ci p.2[ci])[r]? := by
    intro r hr
    simpa only [cb, Nat.add_assoc, List.getElem?_eq_getElem hci, Option.getD_some] using hcl_get ci hci r hr
  have hl0' : (connE (123 * n + 27 * ci) 0 p.2[ci].1).length = 12 := rfl
  have hl1' : (connE (123 * n + 27 * ci) 1 p.2[ci].2.1).length = 12 := rfl
  have hc6_len : ([(123 * n + 27 * ci, 123 * n + 27 * ci + 1), (123 * n + 27 * ci + 1, 123 * n + 27 * ci + 2),
      (123 * n + 27 * ci + 2, 123 * n + 27 * ci + 3), (123 * n + 27 * ci + 3, 123 * n + 27 * ci + 4),
      (123 * n + 27 * ci + 4, 123 * n + 27 * ci + 5), (123 * n + 27 * ci + 5, 123 * n + 27 * ci)] : List (ℕ × ℕ)).length = 6 := rfl
  have hcl_conn0 : ∀ k < 12, E[n * 172 + ci * 42 + 6 + 12 * 0 + k]? = (connE bc 0 p.2[ci].1)[k]? := by
    intro k hk
    have hg := hcl_get' (6 + k) (by omega)
    have hidx : n * 172 + ci * 42 + 6 + 12 * 0 + k = cb + (6 + k) := by dsimp only [cb]; omega
    rw [hidx, hg]; dsimp only [clE]
    rw [List.append_assoc, List.append_assoc,
        List.getElem?_append_right (show 6 ≤ 6 + k by omega),
        hc6_len, show 6 + k - 6 = k by omega,
        List.getElem?_append_left (show k < (connE (123 * n + 27 * ci) 0 p.2[ci].1).length from hk)]
  have hcl_conn1 : ∀ k < 12, E[n * 172 + ci * 42 + 6 + 12 * 1 + k]? = (connE bc 1 p.2[ci].2.1)[k]? := by
    intro k hk
    have hg := hcl_get' (18 + k) (by omega)
    have hidx : n * 172 + ci * 42 + 6 + 12 * 1 + k = cb + (18 + k) := by dsimp only [cb]; omega
    rw [hidx, hg]; dsimp only [clE]
    rw [List.append_assoc, List.append_assoc,
        List.getElem?_append_right (show 6 ≤ 18 + k by omega),
        hc6_len, show 18 + k - 6 = 12 + k by omega,
        List.getElem?_append_right (show (connE (123 * n + 27 * ci) 0 p.2[ci].1).length ≤ 12 + k by rw [hl0']; omega),
        hl0', show 12 + k - 12 = k by omega,
        List.getElem?_append_left (show k < (connE (123 * n + 27 * ci) 1 p.2[ci].2.1).length from hk)]
  have hcl_conn2 : ∀ k < 12, E[n * 172 + ci * 42 + 6 + 12 * 2 + k]? = (connE bc 2 p.2[ci].2.2)[k]? := by
    intro k hk
    have hg := hcl_get' (30 + k) (by omega)
    have hidx : n * 172 + ci * 42 + 6 + 12 * 2 + k = cb + (30 + k) := by dsimp only [cb]; omega
    rw [hidx, hg]; dsimp only [clE]
    rw [List.append_assoc, List.append_assoc,
        List.getElem?_append_right (show 6 ≤ 30 + k by omega),
        hc6_len, show 30 + k - 6 = 24 + k by omega,
        List.getElem?_append_right (show (connE (123 * n + 27 * ci) 0 p.2[ci].1).length ≤ 24 + k by rw [hl0']; omega),
        hl0', show 24 + k - 12 = 12 + k by omega,
        List.getElem?_append_right (show (connE (123 * n + 27 * ci) 1 p.2[ci].2.1).length ≤ 12 + k by rw [hl1']; omega),
        hl1', show 12 + k - 12 = k by omega]
  have hp0_ne : fc (cb + 16) (hcb_lt 16 (by decide)) ≠ fc (cb + 17) (hcb_lt 17 (by decide)) :=
    hfalse_conn 0 p.2[ci].1 (by decide) hl0 hf0 hcl_conn0
  have hp1_ne : fc (cb + 28) (hcb_lt 28 (by decide)) ≠ fc (cb + 29) (hcb_lt 29 (by decide)) :=
    hfalse_conn 1 p.2[ci].2.1 (by decide) hl1 hf1 hcl_conn1
  have hp2_ne : fc (cb + 40) (hcb_lt 40 (by decide)) ≠ fc (cb + 41) (hcb_lt 41 (by decide)) :=
    hfalse_conn 2 p.2[ci].2.2 (by decide) hl2 hf2 hcl_conn2
  have hc0 : E[cb]'hcb0_lt = (bc, bc + 1) := get_eq _ (by have h0 := hcl_get' 0 (by decide); rw [Nat.add_zero] at h0; exact h0)
  have hc1 : E[cb + 1]'(hcb_lt 1 (by decide)) = (bc + 1, bc + 2) := get_eq _ (hcl_get' 1 (by decide))
  have hc2 : E[cb + 2]'(hcb_lt 2 (by decide)) = (bc + 2, bc + 3) := get_eq _ (hcl_get' 2 (by decide))
  have hc3 : E[cb + 3]'(hcb_lt 3 (by decide)) = (bc + 3, bc + 4) := get_eq _ (hcl_get' 3 (by decide))
  have hc4 : E[cb + 4]'(hcb_lt 4 (by decide)) = (bc + 4, bc + 5) := get_eq _ (hcl_get' 4 (by decide))
  have hc5 : E[cb + 5]'(hcb_lt 5 (by decide)) = (bc + 5, bc) := get_eq _ (hcl_get' 5 (by decide))
  have hp0a : E[cb + 16]'(hcb_lt 16 (by decide)) = (bc + 6, bc) := get_eq _ (hcl_conn0 10 (by decide))
  have hp0b : E[cb + 17]'(hcb_lt 17 (by decide)) = (bc + 10, bc + 3) := get_eq _ (hcl_conn0 11 (by decide))
  have hp1a : E[cb + 28]'(hcb_lt 28 (by decide)) = (bc + 13, bc + 1) := get_eq _ (hcl_conn1 10 (by decide))
  have hp1b : E[cb + 29]'(hcb_lt 29 (by decide)) = (bc + 17, bc + 4) := get_eq _ (hcl_conn1 11 (by decide))
  have hp2a : E[cb + 40]'(hcb_lt 40 (by decide)) = (bc + 20, bc + 2) := get_eq _ (hcl_conn2 10 (by decide))
  have hp2b : E[cb + 41]'(hcb_lt 41 (by decide)) = (bc + 24, bc + 5) := get_eq _ (hcl_conn2 11 (by decide))
  set k0 := fc cb hcb0_lt
  set k1 := fc (cb + 1) (hcb_lt 1 (by decide))
  set k2 := fc (cb + 2) (hcb_lt 2 (by decide))
  set k3 := fc (cb + 3) (hcb_lt 3 (by decide))
  set k4 := fc (cb + 4) (hcb_lt 4 (by decide))
  set k5 := fc (cb + 5) (hcb_lt 5 (by decide))
  have h50 : k5 ≠ k0 := fne (cb + 5) cb (hcb_lt 5 (by decide)) hcb0_lt (by omega) bc hbc0_lt (Or.inr (by rw [hc5])) (Or.inl (by rw [hc0]))
  have h01 : k0 ≠ k1 := fne cb (cb + 1) hcb0_lt (hcb_lt 1 (by decide)) (by omega) (bc + 1) (hbc_lt 1 (by decide)) (Or.inr (by rw [hc0])) (Or.inl (by rw [hc1]))
  have h12 : k1 ≠ k2 := fne (cb + 1) (cb + 2) (hcb_lt 1 (by decide)) (hcb_lt 2 (by decide)) (by omega) (bc + 2) (hbc_lt 2 (by decide)) (Or.inr (by rw [hc1])) (Or.inl (by rw [hc2]))
  have h23 : k2 ≠ k3 := fne (cb + 2) (cb + 3) (hcb_lt 2 (by decide)) (hcb_lt 3 (by decide)) (by omega) (bc + 3) (hbc_lt 3 (by decide)) (Or.inr (by rw [hc2])) (Or.inl (by rw [hc3]))
  have h34 : k3 ≠ k4 := fne (cb + 3) (cb + 4) (hcb_lt 3 (by decide)) (hcb_lt 4 (by decide)) (by omega) (bc + 4) (hbc_lt 4 (by decide)) (Or.inr (by rw [hc3])) (Or.inl (by rw [hc4]))
  have h45 : k4 ≠ k5 := fne (cb + 4) (cb + 5) (hcb_lt 4 (by decide)) (hcb_lt 5 (by decide)) (by omega) (bc + 5) (hbc_lt 5 (by decide)) (Or.inr (by rw [hc4])) (Or.inl (by rw [hc5]))
  have eq0a : fc (cb + 16) (hcb_lt 16 (by decide)) = -(k5 + k0) := fin3_third_eq k5 k0 _ h50
    (fne (cb + 5) (cb + 16) (hcb_lt 5 (by decide)) (hcb_lt 16 (by decide)) (by omega) bc hbc0_lt (Or.inr (by rw [hc5])) (Or.inr (by rw [hp0a])))
    (fne cb (cb + 16) hcb0_lt (hcb_lt 16 (by decide)) (by omega) bc hbc0_lt (Or.inl (by rw [hc0])) (Or.inr (by rw [hp0a])))
  have eq0b : fc (cb + 17) (hcb_lt 17 (by decide)) = -(k2 + k3) := fin3_third_eq k2 k3 _ h23
    (fne (cb + 2) (cb + 17) (hcb_lt 2 (by decide)) (hcb_lt 17 (by decide)) (by omega) (bc + 3) (hbc_lt 3 (by decide)) (Or.inr (by rw [hc2])) (Or.inr (by rw [hp0b])))
    (fne (cb + 3) (cb + 17) (hcb_lt 3 (by decide)) (hcb_lt 17 (by decide)) (by omega) (bc + 3) (hbc_lt 3 (by decide)) (Or.inl (by rw [hc3])) (Or.inr (by rw [hp0b])))
  have eq1a : fc (cb + 28) (hcb_lt 28 (by decide)) = -(k0 + k1) := fin3_third_eq k0 k1 _ h01
    (fne cb (cb + 28) hcb0_lt (hcb_lt 28 (by decide)) (by omega) (bc + 1) (hbc_lt 1 (by decide)) (Or.inr (by rw [hc0])) (Or.inr (by rw [hp1a])))
    (fne (cb + 1) (cb + 28) (hcb_lt 1 (by decide)) (hcb_lt 28 (by decide)) (by omega) (bc + 1) (hbc_lt 1 (by decide)) (Or.inl (by rw [hc1])) (Or.inr (by rw [hp1a])))
  have eq1b : fc (cb + 29) (hcb_lt 29 (by decide)) = -(k3 + k4) := fin3_third_eq k3 k4 _ h34
    (fne (cb + 3) (cb + 29) (hcb_lt 3 (by decide)) (hcb_lt 29 (by decide)) (by omega) (bc + 4) (hbc_lt 4 (by decide)) (Or.inr (by rw [hc3])) (Or.inr (by rw [hp1b])))
    (fne (cb + 4) (cb + 29) (hcb_lt 4 (by decide)) (hcb_lt 29 (by decide)) (by omega) (bc + 4) (hbc_lt 4 (by decide)) (Or.inl (by rw [hc4])) (Or.inr (by rw [hp1b])))
  have eq2a : fc (cb + 40) (hcb_lt 40 (by decide)) = -(k1 + k2) := fin3_third_eq k1 k2 _ h12
    (fne (cb + 1) (cb + 40) (hcb_lt 1 (by decide)) (hcb_lt 40 (by decide)) (by omega) (bc + 2) (hbc_lt 2 (by decide)) (Or.inr (by rw [hc1])) (Or.inr (by rw [hp2a])))
    (fne (cb + 2) (cb + 40) (hcb_lt 2 (by decide)) (hcb_lt 40 (by decide)) (by omega) (bc + 2) (hbc_lt 2 (by decide)) (Or.inl (by rw [hc2])) (Or.inr (by rw [hp2a])))
  have eq2b : fc (cb + 41) (hcb_lt 41 (by decide)) = -(k4 + k5) := fin3_third_eq k4 k5 _ h45
    (fne (cb + 4) (cb + 41) (hcb_lt 4 (by decide)) (hcb_lt 41 (by decide)) (by omega) (bc + 5) (hbc_lt 5 (by decide)) (Or.inr (by rw [hc4])) (Or.inr (by rw [hp2b])))
    (fne (cb + 5) (cb + 41) (hcb_lt 5 (by decide)) (hcb_lt 41 (by decide)) (by omega) (bc + 5) (hbc_lt 5 (by decide)) (Or.inl (by rw [hc5])) (Or.inr (by rw [hp2b])))
  rw [eq0a, eq0b] at hp0_ne
  rw [eq1a, eq1b] at hp1_ne
  rw [eq2a, eq2b] at hp2_ne
  rcases c6_fin3_sound k0 k1 k2 k3 k4 k5 h50 h01 h12 h23 h34 h45 with h | h | h
  · exact hp0_ne h
  · exact hp1_ne h
  · exact hp2_ne h

/-- Search `(3, B2)`-SAT (3-SAT where every variable occurs at most twice positively and at most
twice negatively, encoded via distinct literal indices `l < 4 * n` with `v = l / 4` and sign
`l % 4 < 2`) is not solvable in polynomial time. -/
def H1 : Prop :=
  let valid3B2 := fun (n : ℕ) (clauses : List (ℕ × ℕ × ℕ)) (a : List Bool) =>
    let lits := clauses.flatMap fun c => [c.1, c.2.1, c.2.2]
    (∀ l ∈ lits, l < 4 * n) ∧ lits.Nodup ∧ a.length = n ∧
    ∀ c ∈ clauses,
      let eval := fun l : ℕ =>
        if l % 4 < 2 then a[l / 4]?.getD false else !(a[l / 4]?.getD false)
      eval c.1 = true ∨ eval c.2.1 = true ∨ eval c.2.2 = true
  ¬ ∃ F : List Bool × List (ℕ × ℕ × ℕ) → List Bool, IsPolyTime F ∧
    ∀ p : List Bool × List (ℕ × ℕ × ℕ),
      (∃ a : List Bool, valid3B2 p.1.length p.2 a) → valid3B2 p.1.length p.2 (F p)

/-- Polynomial-time computability of the Berman-Karpinski-Scott `(3, B2)`-SAT to Subcubic
3-Edge-Coloring gadget compiler (`123 * n + 27 * m` vertices, `172 * n + 42 * m` edges). -/
def H2 : Prop :=
  IsPolyTime (fun p : List Bool × List (ℕ × ℕ × ℕ) =>
    let n := p.1.length
    let m := p.2.length
    let hE := fun h : ℕ =>
      [(h, h + 1), (h, h + 5), (h + 1, h + 6), (h + 2, h + 4),
       (h + 2, h + 5), (h + 3, h + 5), (h + 3, h + 6), (h + 4, h + 6)]
    let varE := fun v : ℕ =>
      let bv := 123 * v
      (bv, bv + 3) :: (bv + 1, bv + 4) ::
        (List.range 17).flatMap (fun k =>
          let h := bv + 2 + 7 * k
          hE h ++ if k < 16 then [(h, h + 8), (h + 4, h + 9)]
                  else [(h, bv + 121), (h + 4, bv + 122)])
    let tap := fun l : ℕ =>
      if l < 4 * n then
        let s := l % 4
        let blk := if s < 2 then 4 * s else 4 * s + 1
        (123 * (l / 4) + 7 * blk + 12, 123 * (l / 4) + 7 * blk + 19)
      else (0, 1)
    let connE := fun (bc r l : ℕ) =>
      let h := bc + 6 + 7 * r
      let t := tap l
      (t.1, h + 1) :: (t.2, h + 2) :: (hE h ++ [(h, bc + r), (h + 4, bc + r + 3)])
    let clE := fun (ci : ℕ) (c : ℕ × ℕ × ℕ) =>
      let bc := 123 * n + 27 * ci
      [(bc, bc + 1), (bc + 1, bc + 2), (bc + 2, bc + 3),
       (bc + 3, bc + 4), (bc + 4, bc + 5), (bc + 5, bc)] ++
      connE bc 0 c.1 ++ connE bc 1 c.2.1 ++ connE bc 2 c.2.2
    (List.replicate (123 * n + 27 * m) false,
     (List.range n).flatMap varE ++
       (List.range m).flatMap (fun ci => clE ci (p.2[ci]?.getD (0, 0, 0)))))

/-- Polynomial-time closure of composing a Subcubic 3-Edge-Coloring solver with a compiler and
extracting each variable truth value from its two start-edge colors at `172 * v` and `172 * v + 1`. -/
def H3 : Prop :=
  ∀ (F : List Bool × List (ℕ × ℕ) → List ℕ)
    (enc : List Bool × List (ℕ × ℕ × ℕ) → List Bool × List (ℕ × ℕ)),
    IsPolyTime F → IsPolyTime enc →
    IsPolyTime (fun p : List Bool × List (ℕ × ℕ × ℕ) =>
      let col := F (enc p)
      (List.range p.1.length).map fun v =>
        decide (col[172 * v]?.getD 3 = col[172 * v + 1]?.getD 3))

theorem main : H1 → H2 → H3 → OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 h3
  rintro ⟨F, hF, hF_spec⟩
  let enc : List Bool × List (ℕ × ℕ × ℕ) → List Bool × List (ℕ × ℕ) := fun p =>
    let n := p.1.length
    let m := p.2.length
    let hE := fun h : ℕ =>
      [(h, h + 1), (h, h + 5), (h + 1, h + 6), (h + 2, h + 4),
       (h + 2, h + 5), (h + 3, h + 5), (h + 3, h + 6), (h + 4, h + 6)]
    let varE := fun v : ℕ =>
      let bv := 123 * v
      (bv, bv + 3) :: (bv + 1, bv + 4) ::
        (List.range 17).flatMap (fun k =>
          let h := bv + 2 + 7 * k
          hE h ++ if k < 16 then [(h, h + 8), (h + 4, h + 9)]
                  else [(h, bv + 121), (h + 4, bv + 122)])
    let tap := fun l : ℕ =>
      if l < 4 * n then
        let s := l % 4
        let blk := if s < 2 then 4 * s else 4 * s + 1
        (123 * (l / 4) + 7 * blk + 12, 123 * (l / 4) + 7 * blk + 19)
      else (0, 1)
    let connE := fun (bc r l : ℕ) =>
      let h := bc + 6 + 7 * r
      let t := tap l
      (t.1, h + 1) :: (t.2, h + 2) :: (hE h ++ [(h, bc + r), (h + 4, bc + r + 3)])
    let clE := fun (ci : ℕ) (c : ℕ × ℕ × ℕ) =>
      let bc := 123 * n + 27 * ci
      [(bc, bc + 1), (bc + 1, bc + 2), (bc + 2, bc + 3),
       (bc + 3, bc + 4), (bc + 4, bc + 5), (bc + 5, bc)] ++
      connE bc 0 c.1 ++ connE bc 1 c.2.1 ++ connE bc 2 c.2.2
    (List.replicate (123 * n + 27 * m) false,
     (List.range n).flatMap varE ++
       (List.range m).flatMap (fun ci => clE ci (p.2[ci]?.getD (0, 0, 0))))
  apply h1
  refine ⟨fun p =>
      let col := F (enc p)
      (List.range p.1.length).map fun v =>
        decide (col[172 * v]?.getD 3 = col[172 * v + 1]?.getD 3),
    h3 F enc hF h2, fun p hp => ?_⟩
  exact bks_3b2_sound p hp (F (enc p)) (hF_spec (enc p) (bks_3b2_complete p hp))

end OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
