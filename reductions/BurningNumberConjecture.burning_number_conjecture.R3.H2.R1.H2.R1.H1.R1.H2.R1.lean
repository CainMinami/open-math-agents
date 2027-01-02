import OMAReductions.R_BurningNumberConjecture_burning_number_conjecture_R3_H2_R1_H2_R1_H1_R1

/-!
# Double-spider coordinate reduction of `BurningNumberConjecture...R3.H2.R1.H2.R1.H1.R1.H2`

This reduction eliminates all `SimpleGraph` / `IsTree` / `Walk` / `ncard` / `dist` machinery
from generalized double spiders (trees with exactly two branch vertices `u ≠ v`, arbitrary spine
length `D = T.dist u v ≥ 1`, no twin leaves, `300 < k`, `k ≤ #leaves`,
`#leaves + (k - 1)^2 + 1 < |V| ≤ k^2`).

Every vertex is placed in explicit double-spider coordinates:
* `Sum.inl j` (`j : Fin (D + 1)`): spine vertex at distance `j` from `u` and `D - j` from `v`;
* `Sum.inr (Sum.inl ⟨i, d⟩)`: depth `d + 1` on leg `i` attached to `u`;
* `Sum.inr (Sum.inr ⟨j, d⟩)`: depth `d + 1` on leg `j` attached to `v`.

The remaining pure-arithmetic problem is split at `D = k`:
* `H1`: short spine (`1 ≤ D < k`);
* `H2`: long spine (`k ≤ D`).
-/

namespace OMA.R_BurningNumberConjecture_burning_number_conjecture_R3_H2_R1_H2_R1_H1_R1_H2_R1

open SimpleGraph BurningNumberConjecture Finset
open scoped Classical

private def DS :=
  fun (D : ℕ) (lu lv : List ℕ) =>
    Fin (D + 1) ⊕ (Σ i : Fin lu.length, Fin (lu.get i)) ⊕
      (Σ j : Fin lv.length, Fin (lv.get j))

private def dsDist (D : ℕ) (lu lv : List ℕ) (x y : DS D lu lv) : ℕ :=
  match x, y with
  | .inl a, .inl b => Nat.dist a.1 b.1
  | .inl a, .inr (.inl ⟨_, d⟩) => a.1 + (d.1 + 1)
  | .inl a, .inr (.inr ⟨_, d⟩) => (D - a.1) + (d.1 + 1)
  | .inr (.inl ⟨_, d⟩), .inl b => (d.1 + 1) + b.1
  | .inr (.inr ⟨_, d⟩), .inl b => (d.1 + 1) + (D - b.1)
  | .inr (.inl ⟨i₁, d₁⟩), .inr (.inl ⟨i₂, d₂⟩) =>
      if i₁ = i₂ then Nat.dist d₁.1 d₂.1 else (d₁.1 + 1) + (d₂.1 + 1)
  | .inr (.inr ⟨j₁, d₁⟩), .inr (.inr ⟨j₂, d₂⟩) =>
      if j₁ = j₂ then Nat.dist d₁.1 d₂.1 else (d₁.1 + 1) + (d₂.1 + 1)
  | .inr (.inl ⟨_, d₁⟩), .inr (.inr ⟨_, d₂⟩) => (d₁.1 + 1) + D + (d₂.1 + 1)
  | .inr (.inr ⟨_, d₁⟩), .inr (.inl ⟨_, d₂⟩) => (d₁.1 + 1) + D + (d₂.1 + 1)

section TreeToDoubleSpider

private lemma path_getVert_inj {V : Type*} {T : SimpleGraph V} {c v : V} {p : T.Walk c v}
    (hp : p.IsPath) {i j : ℕ} (hi : i ≤ p.length) (hj : j ≤ p.length)
    (heq : p.getVert i = p.getVert j) : i = j := by
  induction p generalizing i j with
  | nil => simp at hi hj; omega
  | cons h q ih =>
    have ⟨hq, hnotmem⟩ := (Walk.cons_isPath_iff h q).mp hp
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j' =>
        simp only [Walk.getVert_zero, Walk.getVert_cons_succ] at heq
        exact (hnotmem (heq ▸ Walk.getVert_mem_support q j')).elim
    | succ i' =>
      cases j with
      | zero =>
        simp only [Walk.getVert_zero, Walk.getVert_cons_succ] at heq
        exact (hnotmem (heq.symm ▸ Walk.getVert_mem_support q i')).elim
      | succ j' =>
        simp only [Walk.getVert_cons_succ] at heq
        simp only [Walk.length_cons] at hi hj
        exact congrArg Nat.succ (ih hq (by omega) (by omega) heq)

private lemma deg_le_two_step {V : Type*} [Fintype V] {T : SimpleGraph V} {w a b c : V}
    (hdeg : (T.neighborSet w).ncard ≤ 2)
    (ha : T.Adj w a) (hb : T.Adj w b) (hc : T.Adj w c)
    (hab : a ≠ b) : c = a ∨ c = b := by
  by_contra h
  push Not at h
  have hsub : ({a, b, c} : Set V) ⊆ T.neighborSet w := by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hc
  have hfin : (T.neighborSet w).Finite := Set.toFinite _
  have hcard : ({a, b, c} : Set V).ncard = 3 := by
    have h1 : a ∉ ({b, c} : Set V) := by
      simp [hab, h.1.symm]
    have h2 : b ∉ ({c} : Set V) := by
      simp [h.2.symm]
    rw [Set.ncard_insert_of_notMem h1 (Set.toFinite _),
        Set.ncard_insert_of_notMem h2 (Set.toFinite _),
        Set.ncard_singleton]
  have hle : ({a, b, c} : Set V).ncard ≤ (T.neighborSet w).ncard :=
    Set.ncard_le_ncard hsub hfin
  omega

/-- If two paths starting at `c` agree at index `1` (same `snd`), and every vertex other than
`u` and `v` has degree `≤ 2`, then as long as `p₁` does not hit `u` or `v` strictly between `0`
and `d`, the two paths agree at index `d`. -/
private lemma ds_paths_prefix {V : Type*} [Fintype V] {T : SimpleGraph V} {c u v : V}
    (hdeg : ∀ w, w ≠ u → w ≠ v → (T.neighborSet w).ncard ≤ 2)
    {x₁ x₂ : V} {p₁ : T.Walk c x₁} {p₂ : T.Walk c x₂}
    (hp₁ : p₁.IsPath) (hp₂ : p₂.IsPath)
    (hsnd : 1 ≤ p₁.length → 1 ≤ p₂.length → p₁.getVert 1 = p₂.getVert 1)
    (d : ℕ) (h1 : d ≤ p₁.length) (h2 : d ≤ p₂.length)
    (hno_u : ∀ j, 1 ≤ j → j < d → p₁.getVert j ≠ u)
    (hno_v : ∀ j, 1 ≤ j → j < d → p₁.getVert j ≠ v) :
    p₁.getVert d = p₂.getVert d := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    match d with
    | 0 => simp
    | 1 => exact hsnd h1 h2
    | k' + 2 =>
      have hk_eq : p₁.getVert (k' + 1) = p₂.getVert (k' + 1) :=
        ih (k' + 1) (by omega) (by omega) (by omega)
          (fun j hj1 hj2 => hno_u j hj1 (by omega))
          (fun j hj1 hj2 => hno_v j hj1 (by omega))
      have hk'_eq : p₁.getVert k' = p₂.getVert k' :=
        ih k' (by omega) (by omega) (by omega)
          (fun j hj1 hj2 => hno_u j hj1 (by omega))
          (fun j hj1 hj2 => hno_v j hj1 (by omega))
      have hadj_prev : T.Adj (p₁.getVert (k' + 1)) (p₁.getVert k') :=
        (p₁.adj_getVert_succ (by omega)).symm
      have hadj_next1 : T.Adj (p₁.getVert (k' + 1)) (p₁.getVert (k' + 2)) :=
        p₁.adj_getVert_succ (by omega)
      have hadj_next2 : T.Adj (p₁.getVert (k' + 1)) (p₂.getVert (k' + 2)) := by
        rw [hk_eq]
        exact p₂.adj_getVert_succ (by omega)
      have hne_prev_next1 : p₁.getVert k' ≠ p₁.getVert (k' + 2) := fun heq => by
        have := path_getVert_inj hp₁ (by omega) (by omega) heq
        omega
      have hne_prev_next2 : p₁.getVert k' ≠ p₂.getVert (k' + 2) := fun heq => by
        rw [hk'_eq] at heq
        have := path_getVert_inj hp₂ (by omega) (by omega) heq
        omega
      have hw_deg : (T.neighborSet (p₁.getVert (k' + 1))).ncard ≤ 2 :=
        hdeg _ (hno_u (k' + 1) (by omega) (by omega)) (hno_v (k' + 1) (by omega) (by omega))
      rcases deg_le_two_step hw_deg hadj_prev hadj_next1 hadj_next2 hne_prev_next1 with h | h
      · exact (hne_prev_next2 h.symm).elim
      · exact h.symm

private lemma walk_take_length {V : Type*} {T : SimpleGraph V} {a b : V}
    (p : T.Walk a b) (n : ℕ) : (p.take n).length = min n p.length := by
  induction n generalizing a p with
  | zero => simp
  | succ n ih =>
    cases p with
    | nil => rfl
    | cons h q => simp [Walk.take, ih, Nat.succ_min_succ]

private lemma walk_take_getVert {V : Type*} {T : SimpleGraph V} {a b : V}
    (p : T.Walk a b) (n j : ℕ) (hj : j ≤ n) : (p.take n).getVert j = p.getVert j := by
  induction n generalizing a p j with
  | zero => simp at hj; subst hj; simp
  | succ n ih =>
    cases p with
    | nil => cases j <;> rfl
    | cons h q =>
      cases j with
      | zero => rfl
      | succ j' => simp [Walk.take, Walk.getVert_cons_succ, ih q j' (by omega)]

private lemma walk_drop_length {V : Type*} {T : SimpleGraph V} {a b : V}
    (p : T.Walk a b) (n : ℕ) : (p.drop n).length = p.length - n := by
  induction n generalizing a p with
  | zero => simp
  | succ n ih =>
    cases p with
    | nil => simp [Walk.drop]
    | cons h q => simp [Walk.drop, ih, Nat.succ_sub_succ]

private lemma walk_getVert_drop {V : Type*} {T : SimpleGraph V} {a b : V}
    (p : T.Walk a b) (d k : ℕ) : (p.drop d).getVert k = p.getVert (d + k) := by
  induction d generalizing a p with
  | zero => simp
  | succ d ih =>
    cases p with
    | nil => simp [Walk.drop]
    | cons h q => simp [Walk.drop, Walk.getVert_cons_succ, ih, Nat.succ_add]

private lemma walk_getVert_append_le {V : Type*} {T : SimpleGraph V} {a b c : V}
    (p : T.Walk a b) (q : T.Walk b c) {k : ℕ} (hk : k ≤ p.length) :
    (p.append q).getVert k = p.getVert k := by
  induction p generalizing k with
  | nil => simp at hk; subst hk; simp
  | cons h p' ih =>
    cases k with
    | zero => simp
    | succ k' =>
      simp only [Walk.length_cons] at hk
      simp only [Walk.cons_append, Walk.getVert_cons_succ]
      exact ih q (by omega)

private lemma walk_getVert_concat_le {V : Type*} {T : SimpleGraph V} {a b c : V}
    (p : T.Walk a b) (h : T.Adj b c) {k : ℕ} (hk : k ≤ p.length) :
    (p.concat h).getVert k = p.getVert k := by
  rw [Walk.concat_eq_append]
  exact walk_getVert_append_le p _ hk

/-- Build double-spider decomposition from a tree with exact 2 branch vertices `u ≠ v`. -/
private lemma build_double_spider {V : Type} [Fintype V] (T : SimpleGraph V) (hT : T.IsTree)
    (u v : V) (huv : u ≠ v)
    (hdu : 3 ≤ (T.neighborSet u).ncard) (hdv : 3 ≤ (T.neighborSet v).ncard)
    (hdeg : ∀ w, w ≠ u → w ≠ v → (T.neighborSet w).ncard ≤ 2)
    (hnotwin : ∀ w x y : V, (∀ z, T.Adj x z ↔ z = w) → (∀ z, T.Adj y z ↔ z = w) → x = y) :
    ∃ (D : ℕ) (lu lv : List ℕ) (φ : DS D lu lv → V),
      1 ≤ D ∧
      2 ≤ lu.length ∧ 2 ≤ lv.length ∧
      (∀ l ∈ lu, 1 ≤ l) ∧ (∀ l ∈ lv, 1 ≤ l) ∧
      lu.count 1 ≤ 1 ∧ lv.count 1 ≤ 1 ∧
      D + 1 + lu.sum + lv.sum = Fintype.card V ∧
      lu.length + lv.length = {w | (T.neighborSet w).Subsingleton}.ncard ∧
      (∀ x y : DS D lu lv, T.dist (φ x) (φ y) ≤ dsDist D lu lv x y) ∧
      Function.Surjective φ := by
  -- Unique spine path P from u to v
  let P : T.Walk u v := (hT.existsUnique_path u v).choose
  have hP : P.IsPath := (hT.existsUnique_path u v).choose_spec.1
  have hP_uniq : ∀ (q : T.Walk u v), q.IsPath → q = P := (hT.existsUnique_path u v).choose_spec.2
  let D : ℕ := P.length
  have hD_pos : 1 ≤ D := by
    by_contra h0
    have hD0 : P.length = 0 := by omega
    exact huv (Walk.eq_of_length_eq_zero hD0)
  -- Unique paths from u and v to every vertex w
  let pu (w : V) : T.Walk u w := (hT.existsUnique_path u w).choose
  have hpu (w : V) : (pu w).IsPath := (hT.existsUnique_path u w).choose_spec.1
  have hpu_uniq (w : V) (q : T.Walk u w) (hq : q.IsPath) : q = pu w :=
    (hT.existsUnique_path u w).choose_spec.2 q hq
  let pv (w : V) : T.Walk v w := (hT.existsUnique_path v w).choose
  have hpv (w : V) : (pv w).IsPath := (hT.existsUnique_path v w).choose_spec.1
  have hpv_uniq (w : V) (q : T.Walk v w) (hq : q.IsPath) : q = pv w :=
    (hT.existsUnique_path v w).choose_spec.2 q hq
  -- Spine endpoints' neighbors on P
  let s₀ : V := P.getVert 1
  let s₁ : V := P.getVert (D - 1)
  have hs₀_adj : T.Adj u s₀ := by
    have := P.adj_getVert_succ (by omega : 0 < P.length)
    simpa [s₀] using this
  have hs₁_adj : T.Adj v s₁ := by
    have := P.adj_getVert_succ (by omega : D - 1 < P.length)
    have hDv : P.getVert (D - 1 + 1) = v := by
      have heq : D - 1 + 1 = P.length := by omega
      rw [heq, Walk.getVert_length]
    rw [hDv] at this
    exact this.symm
  -- Off-spine neighbor sets Au, Av
  let Au : Finset V := (T.neighborFinset u).erase s₀
  let Av : Finset V := (T.neighborFinset v).erase s₁
  have hAu_card : 2 ≤ Au.card := by
    have hs₀_mem : s₀ ∈ T.neighborFinset u := (SimpleGraph.mem_neighborFinset ..).mpr hs₀_adj
    have h1 : (T.neighborFinset u).card = (T.neighborSet u).ncard := by
      rw [← Set.ncard_coe_finset]; simp [SimpleGraph.coe_neighborFinset]
    have h2 : Au.card = (T.neighborFinset u).card - 1 := Finset.card_erase_of_mem hs₀_mem
    omega
  have hAv_card : 2 ≤ Av.card := by
    have hs₁_mem : s₁ ∈ T.neighborFinset v := (SimpleGraph.mem_neighborFinset ..).mpr hs₁_adj
    have h1 : (T.neighborFinset v).card = (T.neighborSet v).ncard := by
      rw [← Set.ncard_coe_finset]; simp [SimpleGraph.coe_neighborFinset]
    have h2 : Av.card = (T.neighborFinset v).card - 1 := Finset.card_erase_of_mem hs₁_mem
    omega
  -- Helper: take first d vertices of a path as a path
  have take_isPath : ∀ {a b : V} (p : T.Walk a b), p.IsPath → ∀ d, (p.take d).IsPath :=
    fun _ hp d => hp.take d
  have take_length : ∀ {a b : V} (p : T.Walk a b), p.IsPath → ∀ d, d ≤ p.length →
      (p.take d).length = d := fun p _ d hd => by rw [walk_take_length]; omega
  have take_getVert : ∀ {a b : V} (p : T.Walk a b), p.IsPath → ∀ d j, j ≤ d → d ≤ p.length →
      (p.take d).getVert j = p.getVert j := fun p _ d j hjd _ => walk_take_getVert p d j hjd
  -- Arm sets at u and v
  let armU (a : V) : Finset V := Finset.univ.filter fun w => w ≠ u ∧ (pu w).getVert 1 = a
  let armV (b : V) : Finset V := Finset.univ.filter fun w => w ≠ v ∧ (pv w).getVert 1 = b
  -- pu w for w ∈ armU a never hits u (for j ≥ 1) or v (for any j)
  have pu_no_u : ∀ w j, 1 ≤ j → j ≤ (pu w).length → (pu w).getVert j ≠ u := by
    intro w j hj1 hj2 heq
    have := path_getVert_inj (hpu w) (by omega : 0 ≤ (pu w).length) hj2 (by simpa using heq.symm)
    omega
  have armU_no_v : ∀ a ∈ Au, ∀ w ∈ armU a, ∀ j, j ≤ (pu w).length → (pu w).getVert j ≠ v := by
    intro a ha w hw j hj heq
    have ⟨hw_ne, hw_a⟩ := (Finset.mem_filter.mp hw).2
    have hq_path : ((pu w).take j).IsPath := take_isPath (pu w) (hpu w) j
    let q : T.Walk u v := ((pu w).take j).copy rfl heq
    have hq_eq : q = P := hP_uniq q (by simpa [q] using hq_path)
    have hj_pos : 1 ≤ j := by
      by_contra h0
      have hj0 : j = 0 := by omega
      subst hj0; simp at heq; exact huv heq
    have h1 : q.getVert 1 = s₀ := by rw [hq_eq]
    have h2 : q.getVert 1 = (pu w).getVert 1 := by
      simp only [q, Walk.getVert_copy]
      exact take_getVert (pu w) (hpu w) j 1 hj_pos hj
    have ha_eq : a = s₀ := hw_a.symm.trans (h2.symm.trans h1)
    exact (Finset.mem_erase.mp ha).1 ha_eq
  -- Symmetric for armV
  have pv_no_v : ∀ w j, 1 ≤ j → j ≤ (pv w).length → (pv w).getVert j ≠ v := by
    intro w j hj1 hj2 heq
    have := path_getVert_inj (hpv w) (by omega : 0 ≤ (pv w).length) hj2 (by simpa using heq.symm)
    omega
  have armV_no_u : ∀ b ∈ Av, ∀ w ∈ armV b, ∀ j, j ≤ (pv w).length → (pv w).getVert j ≠ u := by
    intro b hb w hw j hj heq
    have ⟨hw_ne, hw_b⟩ := (Finset.mem_filter.mp hw).2
    have hq_path : ((pv w).take j).IsPath := take_isPath (pv w) (hpv w) j
    let q : T.Walk u v := (((pv w).take j).copy rfl heq).reverse
    have hq_eq : q = P := hP_uniq q (by simpa [q] using hq_path.reverse)
    have hj_pos : 1 ≤ j := by
      by_contra h0
      have hj0 : j = 0 := by omega
      subst hj0; simp at heq; exact huv heq.symm
    have hq_len : q.length = j := by
      simp [q, take_length (pv w) (hpv w) j hj]
    have hD_eq : D = j := by
      change P.length = j; rw [← hq_eq, hq_len]
    have h1 : q.getVert (D - 1) = s₁ := by rw [hq_eq]
    have h2 : q.getVert (D - 1) = (pv w).getVert 1 := by
      simp only [q, Walk.getVert_reverse, Walk.length_copy, Walk.getVert_copy]
      rw [take_length (pv w) (hpv w) j hj]
      have : j - (D - 1) = 1 := by omega
      rw [this]
      exact take_getVert (pv w) (hpv w) j 1 hj_pos hj
    have hb_eq : b = s₁ := hw_b.symm.trans (h2.symm.trans h1)
    exact (Finset.mem_erase.mp hb).1 hb_eq
  -- Length positivity for non-root vertices
  have pu_len_pos : ∀ w, w ≠ u → 1 ≤ (pu w).length := by
    intro w hw; by_contra h0
    exact hw (Walk.eq_of_length_eq_zero (by omega : (pu w).length = 0)).symm
  have pv_len_pos : ∀ w, w ≠ v → 1 ≤ (pv w).length := by
    intro w hw; by_contra h0
    exact hw (Walk.eq_of_length_eq_zero (by omega : (pv w).length = 0)).symm
  -- Injectivity of path length on each armU a / armV b
  have lenU_inj : ∀ a ∈ Au, Set.InjOn (fun w => (pu w).length) (armU a : Set V) := by
    intro a ha w₁ hw₁ w₂ hw₂ hlen
    dsimp only at hlen
    have ⟨h1_ne, h1_a⟩ := (Finset.mem_filter.mp hw₁).2
    have ⟨h2_ne, h2_a⟩ := (Finset.mem_filter.mp hw₂).2
    have hpre := ds_paths_prefix hdeg (hpu w₁) (hpu w₂)
      (fun _ _ => h1_a.trans h2_a.symm) (pu w₁).length le_rfl (by omega)
      (fun j hj1 _ => pu_no_u w₁ j hj1 (by omega))
      (fun j _ _ => armU_no_v a ha w₁ hw₁ j (by omega))
    have h1 := Walk.getVert_length (pu w₁)
    have h2 := Walk.getVert_length (pu w₂)
    rw [hlen] at hpre
    rw [← h1, ← h2, hlen]; exact hpre
  have lenV_inj : ∀ b ∈ Av, Set.InjOn (fun w => (pv w).length) (armV b : Set V) := by
    intro b hb w₁ hw₁ w₂ hw₂ hlen
    dsimp only at hlen
    have ⟨h1_ne, h1_b⟩ := (Finset.mem_filter.mp hw₁).2
    have ⟨h2_ne, h2_b⟩ := (Finset.mem_filter.mp hw₂).2
    have hpre := ds_paths_prefix hdeg (hpv w₁) (hpv w₂)
      (fun _ _ => h1_b.trans h2_b.symm) (pv w₁).length le_rfl (by omega)
      (fun j _ _ => armV_no_u b hb w₁ hw₁ j (by omega))
      (fun j hj1 _ => pv_no_v w₁ j hj1 (by omega))
    have h1 := Walk.getVert_length (pv w₁)
    have h2 := Walk.getVert_length (pv w₂)
    rw [hlen] at hpre
    rw [← h1, ← h2, hlen]; exact hpre
  -- Taking prefix stays on the same arm
  have takeU_mem : ∀ a ∈ Au, ∀ w ∈ armU a, ∀ d, 1 ≤ d → d ≤ (pu w).length →
      (pu w).getVert d ∈ armU a ∧ (pu ((pu w).getVert d)).length = d := by
    intro a ha w hw d hd1 hd2
    have ⟨_, hw_a⟩ := (Finset.mem_filter.mp hw).2
    let x := (pu w).getVert d
    let q : T.Walk u x := (pu w).take d
    have hq_eq : q = pu x := hpu_uniq x q (take_isPath (pu w) (hpu w) d)
    have hq_len : (pu x).length = d := by rw [← hq_eq]; exact take_length (pu w) (hpu w) d hd2
    have hx_ne : x ≠ u := pu_no_u w d hd1 hd2
    have hx_a : (pu x).getVert 1 = a := by
      rw [← hq_eq, take_getVert (pu w) (hpu w) d 1 hd1 hd2, hw_a]
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx_ne, hx_a⟩, hq_len⟩
  have takeV_mem : ∀ b ∈ Av, ∀ w ∈ armV b, ∀ d, 1 ≤ d → d ≤ (pv w).length →
      (pv w).getVert d ∈ armV b ∧ (pv ((pv w).getVert d)).length = d := by
    intro b hb w hw d hd1 hd2
    have ⟨_, hw_b⟩ := (Finset.mem_filter.mp hw).2
    let x := (pv w).getVert d
    let q : T.Walk v x := (pv w).take d
    have hq_eq : q = pv x := hpv_uniq x q (take_isPath (pv w) (hpv w) d)
    have hq_len : (pv x).length = d := by rw [← hq_eq]; exact take_length (pv w) (hpv w) d hd2
    have hx_ne : x ≠ v := pv_no_v w d hd1 hd2
    have hx_b : (pv x).getVert 1 = b := by
      rw [← hq_eq, take_getVert (pv w) (hpv w) d 1 hd1 hd2, hw_b]
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx_ne, hx_b⟩, hq_len⟩
  -- For every a ∈ Au, armU a is nonempty (contains a itself) and has lengths exactly 1..armU_len a
  have mem_armU_self : ∀ a ∈ Au, a ∈ armU a := by
    intro a ha
    have ha_adj : T.Adj u a := (SimpleGraph.mem_neighborFinset ..).mp (Finset.mem_erase.mp ha).2
    have ha_ne : a ≠ u := ha_adj.ne'
    have hq_eq : Walk.cons ha_adj Walk.nil = pu a :=
      hpu_uniq a _ (Walk.IsPath.cons Walk.IsPath.nil (by simp [ha_ne.symm]))
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha_ne, by rw [← hq_eq]; simp⟩
  have mem_armV_self : ∀ b ∈ Av, b ∈ armV b := by
    intro b hb
    have hb_adj : T.Adj v b := (SimpleGraph.mem_neighborFinset ..).mp (Finset.mem_erase.mp hb).2
    have hb_ne : b ≠ v := hb_adj.ne'
    have hq_eq : Walk.cons hb_adj Walk.nil = pv b :=
      hpv_uniq b _ (Walk.IsPath.cons Walk.IsPath.nil (by simp [hb_ne.symm]))
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb_ne, by rw [← hq_eq]; simp⟩
  -- Enumerate Au, Av as lists of lengths
  let eU : Fin Au.card ≃ {a : V // a ∈ Au} := (Fintype.equivFinOfCardEq (Fintype.card_coe Au)).symm
  let eV : Fin Av.card ≃ {b : V // b ∈ Av} := (Fintype.equivFinOfCardEq (Fintype.card_coe Av)).symm
  let lu : List ℕ := List.ofFn fun i : Fin Au.card => (armU (eU i).1).card
  let lv : List ℕ := List.ofFn fun j : Fin Av.card => (armV (eV j).1).card
  have hlu_len : lu.length = Au.card := List.length_ofFn ..
  have hlv_len : lv.length = Av.card := List.length_ofFn ..
  have hlu_get : ∀ i : Fin lu.length, lu.get i = (armU (eU (i.cast hlu_len)).1).card := by
    intro i; simp [lu]; rfl
  have hlv_get : ∀ j : Fin lv.length, lv.get j = (armV (eV (j.cast hlv_len)).1).card := by
    intro j; simp [lv]; rfl
  -- Exact vertex bijection on each armU a / armV b
  have hex_armU : ∀ a ∈ Au, ∀ d, 1 ≤ d → d ≤ (armU a).card → ∃ w ∈ armU a, (pu w).length = d := by
    intro a ha d hd1 hd2
    have hne : (armU a).Nonempty := ⟨a, mem_armU_self a ha⟩
    obtain ⟨wmax, hwmax, hmax⟩ := Finset.exists_max_image (armU a) (fun w => (pu w).length) hne
    have hge : (armU a).card ≤ (pu wmax).length := by
      have hsub : (armU a).image (fun w => (pu w).length) ⊆ Finset.Icc 1 (pu wmax).length := by
        intro k hk
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hk
        exact Finset.mem_Icc.mpr ⟨pu_len_pos w (Finset.mem_filter.mp hw).2.1, hmax w hw⟩
      calc (armU a).card
          = ((armU a).image (fun w => (pu w).length)).card :=
              (Finset.card_image_of_injOn (lenU_inj a ha)).symm
        _ ≤ (Finset.Icc 1 (pu wmax).length).card := Finset.card_le_card hsub
        _ = (pu wmax).length := by simp
    exact ⟨(pu wmax).getVert d, takeU_mem a ha wmax hwmax d hd1 (le_trans hd2 hge)⟩
  have hle_armU : ∀ a ∈ Au, ∀ w ∈ armU a, (pu w).length ≤ (armU a).card := by
    intro a ha w hw
    have hsub : (Finset.Icc 1 (pu w).length).image (fun d => (pu w).getVert d) ⊆ armU a := by
      intro x hx
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
      rw [Finset.mem_Icc] at hd
      exact (takeU_mem a ha w hw d hd.1 hd.2).1
    have hinj : Set.InjOn (fun d => (pu w).getVert d) (Finset.Icc 1 (pu w).length : Set ℕ) := by
      intro i hi j hj heq
      simp only [Finset.coe_Icc, Set.mem_Icc] at hi hj
      exact path_getVert_inj (hpu w) hi.2 hj.2 heq
    calc (pu w).length
        = (Finset.Icc 1 (pu w).length).card := by simp
      _ = ((Finset.Icc 1 (pu w).length).image (fun d => (pu w).getVert d)).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (armU a).card := Finset.card_le_card hsub
  have hex_armV : ∀ b ∈ Av, ∀ d, 1 ≤ d → d ≤ (armV b).card → ∃ w ∈ armV b, (pv w).length = d := by
    intro b hb d hd1 hd2
    have hne : (armV b).Nonempty := ⟨b, mem_armV_self b hb⟩
    obtain ⟨wmax, hwmax, hmax⟩ := Finset.exists_max_image (armV b) (fun w => (pv w).length) hne
    have hge : (armV b).card ≤ (pv wmax).length := by
      have hsub : (armV b).image (fun w => (pv w).length) ⊆ Finset.Icc 1 (pv wmax).length := by
        intro k hk
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hk
        exact Finset.mem_Icc.mpr ⟨pv_len_pos w (Finset.mem_filter.mp hw).2.1, hmax w hw⟩
      calc (armV b).card
          = ((armV b).image (fun w => (pv w).length)).card :=
              (Finset.card_image_of_injOn (lenV_inj b hb)).symm
        _ ≤ (Finset.Icc 1 (pv wmax).length).card := Finset.card_le_card hsub
        _ = (pv wmax).length := by simp
    exact ⟨(pv wmax).getVert d, takeV_mem b hb wmax hwmax d hd1 (le_trans hd2 hge)⟩
  have hle_armV : ∀ b ∈ Av, ∀ w ∈ armV b, (pv w).length ≤ (armV b).card := by
    intro b hb w hw
    have hsub : (Finset.Icc 1 (pv w).length).image (fun d => (pv w).getVert d) ⊆ armV b := by
      intro x hx
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
      rw [Finset.mem_Icc] at hd
      exact (takeV_mem b hb w hw d hd.1 hd.2).1
    have hinj : Set.InjOn (fun d => (pv w).getVert d) (Finset.Icc 1 (pv w).length : Set ℕ) := by
      intro i hi j hj heq
      simp only [Finset.coe_Icc, Set.mem_Icc] at hi hj
      exact path_getVert_inj (hpv w) hi.2 hj.2 heq
    calc (pv w).length
        = (Finset.Icc 1 (pv w).length).card := by simp
      _ = ((Finset.Icc 1 (pv w).length).image (fun d => (pv w).getVert d)).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (armV b).card := Finset.card_le_card hsub
  -- Choose canonical vertex map φ : DS D lu lv → V
  let vertU (i : Fin lu.length) (d : Fin (lu.get i)) : V :=
    Classical.choose (hex_armU (eU (i.cast hlu_len)).1 (eU (i.cast hlu_len)).2 (d.1 + 1)
      (by omega) (by rw [← hlu_get i]; omega))
  have hvertU_mem : ∀ i d, vertU i d ∈ armU (eU (i.cast hlu_len)).1 := fun i d =>
    (Classical.choose_spec (hex_armU (eU (i.cast hlu_len)).1 (eU (i.cast hlu_len)).2 (d.1 + 1)
      (by omega) (by rw [← hlu_get i]; omega))).1
  have hvertU_len : ∀ i d, (pu (vertU i d)).length = d.1 + 1 := fun i d =>
    (Classical.choose_spec (hex_armU (eU (i.cast hlu_len)).1 (eU (i.cast hlu_len)).2 (d.1 + 1)
      (by omega) (by rw [← hlu_get i]; omega))).2
  let vertV (j : Fin lv.length) (d : Fin (lv.get j)) : V :=
    Classical.choose (hex_armV (eV (j.cast hlv_len)).1 (eV (j.cast hlv_len)).2 (d.1 + 1)
      (by omega) (by rw [← hlv_get j]; omega))
  have hvertV_mem : ∀ j d, vertV j d ∈ armV (eV (j.cast hlv_len)).1 := fun j d =>
    (Classical.choose_spec (hex_armV (eV (j.cast hlv_len)).1 (eV (j.cast hlv_len)).2 (d.1 + 1)
      (by omega) (by rw [← hlv_get j]; omega))).1
  have hvertV_len : ∀ j d, (pv (vertV j d)).length = d.1 + 1 := fun j d =>
    (Classical.choose_spec (hex_armV (eV (j.cast hlv_len)).1 (eV (j.cast hlv_len)).2 (d.1 + 1)
      (by omega) (by rw [← hlv_get j]; omega))).2
  let φ : DS D lu lv → V
    | .inl a => P.getVert a.1
    | .inr (.inl ⟨i, d⟩) => vertU i d
    | .inr (.inr ⟨j, d⟩) => vertV j d
  -- Spine distance lemma
  have hdist_spine : ∀ a b : Fin (D + 1), T.dist (P.getVert a.1) (P.getVert b.1) ≤ Nat.dist a.1 b.1 := by
    intro a b
    by_cases hle : a.1 ≤ b.1
    · have h1 : (P.drop a.1).getVert (b.1 - a.1) = P.getVert b.1 := by
        rw [walk_getVert_drop]; congr 1; omega
      let q : T.Walk (P.getVert a.1) (P.getVert b.1) :=
        ((P.drop a.1).take (b.1 - a.1)).copy rfl h1
      have hq_len : q.length = b.1 - a.1 := by
        simp only [q, Walk.length_copy, walk_take_length, walk_drop_length]; omega
      have := SimpleGraph.dist_le q
      rw [hq_len] at this
      have : Nat.dist a.1 b.1 = b.1 - a.1 := by rw [Nat.dist_eq_max_sub_min]; omega
      omega
    · have h1 : (P.drop b.1).getVert (a.1 - b.1) = P.getVert a.1 := by
        rw [walk_getVert_drop]; congr 1; omega
      let q : T.Walk (P.getVert b.1) (P.getVert a.1) :=
        ((P.drop b.1).take (a.1 - b.1)).copy rfl h1
      have hq_len : q.length = a.1 - b.1 := by
        simp only [q, Walk.length_copy, walk_take_length, walk_drop_length]; omega
      have := SimpleGraph.dist_le q
      rw [SimpleGraph.dist_comm, hq_len] at this
      have : Nat.dist a.1 b.1 = a.1 - b.1 := by rw [Nat.dist_eq_max_sub_min]; omega
      omega
  -- Distance bounds on same armU / armV
  have hdist_sameU : ∀ (i : Fin lu.length) (d₁ d₂ : Fin (lu.get i)),
      T.dist (vertU i d₁) (vertU i d₂) ≤ Nat.dist d₁.1 d₂.1 := by
    intro i d₁ d₂
    let a := (eU (i.cast hlu_len)).1
    have ha : a ∈ Au := (eU (i.cast hlu_len)).2
    have hm1 := hvertU_mem i d₁
    have hm2 := hvertU_mem i d₂
    have hl1 := hvertU_len i d₁
    have hl2 := hvertU_len i d₂
    have hsnd : (pu (vertU i d₁)).getVert 1 = (pu (vertU i d₂)).getVert 1 :=
      (Finset.mem_filter.mp hm1).2.2.trans (Finset.mem_filter.mp hm2).2.2.symm
    by_cases hle : d₁.1 ≤ d₂.1
    · have hpre : (pu (vertU i d₂)).getVert (d₁.1 + 1) = vertU i d₁ := by
        have := ds_paths_prefix hdeg (hpu (vertU i d₁)) (hpu (vertU i d₂))
          (fun _ _ => hsnd) (d₁.1 + 1) (by omega) (by omega)
          (fun j hj1 _ => pu_no_u _ j hj1 (by omega))
          (fun j _ _ => armU_no_v a ha _ hm1 j (by omega))
        have h1 : (pu (vertU i d₁)).getVert (d₁.1 + 1) = vertU i d₁ := by
          rw [← hl1, Walk.getVert_length]
        exact this.symm.trans h1
      let q : T.Walk (vertU i d₁) (vertU i d₂) := ((pu (vertU i d₂)).drop (d₁.1 + 1)).copy hpre rfl
      have hq_len : q.length = d₂.1 - d₁.1 := by
        simp only [q, Walk.length_copy, walk_drop_length, hl2]; omega
      have := SimpleGraph.dist_le q; rw [hq_len] at this
      have : Nat.dist d₁.1 d₂.1 = d₂.1 - d₁.1 := by rw [Nat.dist_eq_max_sub_min]; omega
      omega
    · have hpre : (pu (vertU i d₁)).getVert (d₂.1 + 1) = vertU i d₂ := by
        have := ds_paths_prefix hdeg (hpu (vertU i d₂)) (hpu (vertU i d₁))
          (fun _ _ => hsnd.symm) (d₂.1 + 1) (by omega) (by omega)
          (fun j hj1 _ => pu_no_u _ j hj1 (by omega))
          (fun j _ _ => armU_no_v a ha _ hm2 j (by omega))
        have h2 : (pu (vertU i d₂)).getVert (d₂.1 + 1) = vertU i d₂ := by
          rw [← hl2, Walk.getVert_length]
        exact this.symm.trans h2
      let q : T.Walk (vertU i d₂) (vertU i d₁) := ((pu (vertU i d₁)).drop (d₂.1 + 1)).copy hpre rfl
      have hq_len : q.length = d₁.1 - d₂.1 := by
        simp only [q, Walk.length_copy, walk_drop_length, hl1]; omega
      have := SimpleGraph.dist_le q; rw [SimpleGraph.dist_comm, hq_len] at this
      have : Nat.dist d₁.1 d₂.1 = d₁.1 - d₂.1 := by rw [Nat.dist_eq_max_sub_min]; omega
      omega
  have hdist_sameV : ∀ (j : Fin lv.length) (d₁ d₂ : Fin (lv.get j)),
      T.dist (vertV j d₁) (vertV j d₂) ≤ Nat.dist d₁.1 d₂.1 := by
    intro j d₁ d₂
    let b := (eV (j.cast hlv_len)).1
    have hb : b ∈ Av := (eV (j.cast hlv_len)).2
    have hm1 := hvertV_mem j d₁
    have hm2 := hvertV_mem j d₂
    have hl1 := hvertV_len j d₁
    have hl2 := hvertV_len j d₂
    have hsnd : (pv (vertV j d₁)).getVert 1 = (pv (vertV j d₂)).getVert 1 :=
      (Finset.mem_filter.mp hm1).2.2.trans (Finset.mem_filter.mp hm2).2.2.symm
    by_cases hle : d₁.1 ≤ d₂.1
    · have hpre : (pv (vertV j d₂)).getVert (d₁.1 + 1) = vertV j d₁ := by
        have := ds_paths_prefix hdeg (hpv (vertV j d₁)) (hpv (vertV j d₂))
          (fun _ _ => hsnd) (d₁.1 + 1) (by omega) (by omega)
          (fun j' _ _ => armV_no_u b hb _ hm1 j' (by omega))
          (fun j' hj1 _ => pv_no_v _ j' hj1 (by omega))
        have h1 : (pv (vertV j d₁)).getVert (d₁.1 + 1) = vertV j d₁ := by
          rw [← hl1, Walk.getVert_length]
        exact this.symm.trans h1
      let q : T.Walk (vertV j d₁) (vertV j d₂) := ((pv (vertV j d₂)).drop (d₁.1 + 1)).copy hpre rfl
      have hq_len : q.length = d₂.1 - d₁.1 := by
        simp only [q, Walk.length_copy, walk_drop_length, hl2]; omega
      have := SimpleGraph.dist_le q; rw [hq_len] at this
      have : Nat.dist d₁.1 d₂.1 = d₂.1 - d₁.1 := by rw [Nat.dist_eq_max_sub_min]; omega
      omega
    · have hpre : (pv (vertV j d₁)).getVert (d₂.1 + 1) = vertV j d₂ := by
        have := ds_paths_prefix hdeg (hpv (vertV j d₂)) (hpv (vertV j d₁))
          (fun _ _ => hsnd.symm) (d₂.1 + 1) (by omega) (by omega)
          (fun j' _ _ => armV_no_u b hb _ hm2 j' (by omega))
          (fun j' hj1 _ => pv_no_v _ j' hj1 (by omega))
        have h2 : (pv (vertV j d₂)).getVert (d₂.1 + 1) = vertV j d₂ := by
          rw [← hl2, Walk.getVert_length]
        exact this.symm.trans h2
      let q : T.Walk (vertV j d₂) (vertV j d₁) := ((pv (vertV j d₁)).drop (d₂.1 + 1)).copy hpre rfl
      have hq_len : q.length = d₁.1 - d₂.1 := by
        simp only [q, Walk.length_copy, walk_drop_length, hl1]; omega
      have := SimpleGraph.dist_le q; rw [SimpleGraph.dist_comm, hq_len] at this
      have : Nat.dist d₁.1 d₂.1 = d₁.1 - d₂.1 := by rw [Nat.dist_eq_max_sub_min]; omega
      omega
  -- Distance upper bound for all pairs in DS D lu lv
  have hdist_tri : ∀ a b c : V, T.dist a c ≤ T.dist a b + T.dist b c := fun a b c => by
    obtain ⟨p1, hp1⟩ := (hT.connected.preconnected a b).exists_walk_length_eq_dist
    obtain ⟨p2, hp2⟩ := (hT.connected.preconnected b c).exists_walk_length_eq_dist
    have := SimpleGraph.dist_le (p1.append p2)
    rw [Walk.length_append, hp1, hp2] at this
    exact this
  have hdist : ∀ x y : DS D lu lv, T.dist (φ x) (φ y) ≤ dsDist D lu lv x y := by
    intro x y
    cases x with
    | inl a =>
      cases y with
      | inl b => exact hdist_spine a b
      | inr yr =>
        cases yr with
        | inl p =>
          have h1 : T.dist (P.getVert a.1) u ≤ a.1 := by
            have := hdist_spine a ⟨0, by omega⟩
            have h0 : P.getVert 0 = u := Walk.getVert_zero P
            rw [h0] at this
            simpa [Nat.dist_zero_right] using this
          have h2 : T.dist u (vertU p.1 p.2) ≤ p.2.1 + 1 := by
            have := SimpleGraph.dist_le (pu (vertU p.1 p.2))
            rwa [hvertU_len p.1 p.2] at this
          exact (hdist_tri _ u _).trans (Nat.add_le_add h1 h2)
        | inr p =>
          have h1 : T.dist (P.getVert a.1) v ≤ D - a.1 := by
            have := hdist_spine a ⟨D, by omega⟩
            have hDv : P.getVert D = v := Walk.getVert_length P
            rw [hDv] at this
            have hd : Nat.dist a.1 D = D - a.1 := by rw [Nat.dist_eq_max_sub_min]; omega
            exact le_trans this (le_of_eq hd)
          have h2 : T.dist v (vertV p.1 p.2) ≤ p.2.1 + 1 := by
            have := SimpleGraph.dist_le (pv (vertV p.1 p.2))
            rwa [hvertV_len p.1 p.2] at this
          exact (hdist_tri _ v _).trans (Nat.add_le_add h1 h2)
    | inr xr =>
      cases xr with
      | inl p1 =>
        cases y with
        | inl b =>
          have h1 : T.dist (vertU p1.1 p1.2) u ≤ p1.2.1 + 1 := by
            rw [SimpleGraph.dist_comm]
            have := SimpleGraph.dist_le (pu (vertU p1.1 p1.2))
            rwa [hvertU_len p1.1 p1.2] at this
          have h2 : T.dist u (P.getVert b.1) ≤ b.1 := by
            have := hdist_spine ⟨0, by omega⟩ b
            have h0 : P.getVert 0 = u := Walk.getVert_zero P
            rw [h0] at this
            simpa [Nat.dist_zero_left] using this
          exact (hdist_tri _ u _).trans (Nat.add_le_add h1 h2)
        | inr yr =>
          cases yr with
          | inl p2 =>
            dsimp [φ, dsDist]
            by_cases heq : p1.1 = p2.1
            · rw [if_pos heq]
              rcases p1 with ⟨i1, d1⟩; rcases p2 with ⟨i2, d2⟩
              dsimp at heq; subst heq; exact hdist_sameU i1 d1 d2
            · rw [if_neg heq]
              let q : T.Walk (vertU p1.1 p1.2) (vertU p2.1 p2.2) :=
                (pu (vertU p1.1 p1.2)).reverse.append (pu (vertU p2.1 p2.2))
              have := SimpleGraph.dist_le q
              simpa [q, Walk.length_append, Walk.length_reverse, hvertU_len] using this
          | inr p2 =>
            let q : T.Walk (vertU p1.1 p1.2) (vertV p2.1 p2.2) :=
              ((pu (vertU p1.1 p1.2)).reverse.append P).append (pv (vertV p2.1 p2.2))
            have := SimpleGraph.dist_le q
            change T.dist (vertU p1.1 p1.2) (vertV p2.1 p2.2) ≤ (p1.2.1 + 1) + D + (p2.2.1 + 1)
            simpa [q, Walk.length_append, Walk.length_reverse, hvertU_len, hvertV_len, D] using this
      | inr p1 =>
        cases y with
        | inl b =>
          have h1 : T.dist (vertV p1.1 p1.2) v ≤ p1.2.1 + 1 := by
            rw [SimpleGraph.dist_comm]
            have := SimpleGraph.dist_le (pv (vertV p1.1 p1.2))
            rwa [hvertV_len p1.1 p1.2] at this
          have h2 : T.dist v (P.getVert b.1) ≤ D - b.1 := by
            have := hdist_spine ⟨D, by omega⟩ b
            have hDv : P.getVert D = v := Walk.getVert_length P
            rw [hDv] at this
            have hd : Nat.dist D b.1 = D - b.1 := by rw [Nat.dist_eq_max_sub_min]; omega
            exact le_trans this (le_of_eq hd)
          exact (hdist_tri _ v _).trans (Nat.add_le_add h1 h2)
        | inr yr =>
          cases yr with
          | inl p2 =>
            let q : T.Walk (vertV p1.1 p1.2) (vertU p2.1 p2.2) :=
              ((pv (vertV p1.1 p1.2)).reverse.append P.reverse).append (pu (vertU p2.1 p2.2))
            have := SimpleGraph.dist_le q
            change T.dist (vertV p1.1 p1.2) (vertU p2.1 p2.2) ≤ (p1.2.1 + 1) + D + (p2.2.1 + 1)
            simpa [q, Walk.length_append, Walk.length_reverse, hvertU_len, hvertV_len, D] using this
          | inr p2 =>
            dsimp [φ, dsDist]
            by_cases heq : p1.1 = p2.1
            · rw [if_pos heq]
              rcases p1 with ⟨j1, d1⟩; rcases p2 with ⟨j2, d2⟩
              dsimp at heq; subst heq; exact hdist_sameV j1 d1 d2
            · rw [if_neg heq]
              let q : T.Walk (vertV p1.1 p1.2) (vertV p2.1 p2.2) :=
                (pv (vertV p1.1 p1.2)).reverse.append (pv (vertV p2.1 p2.2))
              have := SimpleGraph.dist_le q
              simpa [q, Walk.length_append, Walk.length_reverse, hvertV_len] using this
  -- Every vertex outside P.support lies in some armU a or armV b
  let spineSet : Finset V := (Finset.range (D + 1)).image (fun j => P.getVert j)
  have hcover_sets : ∀ w : V, w ∈ spineSet ∨ (∃ a ∈ Au, w ∈ armU a) ∨ (∃ b ∈ Av, w ∈ armV b) := by
    intro w
    by_cases hwP : w ∈ spineSet
    · exact Or.inl hwP
    · right
      have hw_ne_u : w ≠ u := fun heq => hwP (Finset.mem_image.mpr ⟨0, by simp, by simp [heq]⟩)
      have hw_ne_v : w ≠ v := fun heq => hwP (Finset.mem_image.mpr ⟨D, by simp, by simp [heq, D]⟩)
      have hlen_pos : 1 ≤ (pu w).length := pu_len_pos w hw_ne_u
      let x := (pu w).getVert 1
      by_cases hxs : x = s₀
      · right
        -- Induction along P: pu w follows P all the way to P.getVert D = v
        have hfollow : ∀ j, j ≤ D → j ≤ (pu w).length ∧ (pu w).getVert j = P.getVert j := by
          intro j
          induction j using Nat.strong_induction_on with
          | h j ih =>
            intro hj
            match j with
            | 0 => exact ⟨by omega, by simp⟩
            | 1 => exact ⟨hlen_pos, hxs⟩
            | k' + 2 =>
              obtain ⟨hk_len, hk_eq⟩ := ih (k' + 1) (by omega) (by omega)
              obtain ⟨hk'_len, hk'_eq⟩ := ih k' (by omega) (by omega)
              have hk_lt : k' + 1 < (pu w).length := by
                by_contra hge
                have heq : (pu w).length = k' + 1 := by omega
                have hweq : w = P.getVert (k' + 1) := by
                  rw [← Walk.getVert_length (pu w), heq, hk_eq]
                exact hwP (Finset.mem_image.mpr ⟨k' + 1, Finset.mem_range.mpr (by omega), hweq.symm⟩)
              have hne_u : P.getVert (k' + 1) ≠ u := fun heq => by
                have := path_getVert_inj hP (by omega : k' + 1 ≤ P.length) (by omega : 0 ≤ P.length)
                  (by rw [Walk.getVert_zero]; exact heq)
                omega
              have hne_v : P.getVert (k' + 1) ≠ v := fun heq => by
                have := path_getVert_inj hP (by omega : k' + 1 ≤ P.length) (le_refl P.length)
                  (by rw [Walk.getVert_length]; exact heq)
                omega
              have hadj_prev : T.Adj (P.getVert (k' + 1)) (P.getVert k') :=
                (P.adj_getVert_succ (by omega)).symm
              have hadj_nextP : T.Adj (P.getVert (k' + 1)) (P.getVert (k' + 2)) :=
                P.adj_getVert_succ (by omega)
              have hadj_nextW : T.Adj (P.getVert (k' + 1)) ((pu w).getVert (k' + 2)) := by
                rw [← hk_eq]; exact (pu w).adj_getVert_succ hk_lt
              have hne_pn : P.getVert k' ≠ P.getVert (k' + 2) := fun heq => by
                have := path_getVert_inj hP (by omega) (by omega) heq; omega
              have hne_pw : P.getVert k' ≠ (pu w).getVert (k' + 2) := fun heq => by
                rw [← hk'_eq] at heq
                have := path_getVert_inj (hpu w) (by omega) (by omega) heq; omega
              rcases deg_le_two_step (hdeg _ hne_u hne_v) hadj_prev hadj_nextP hadj_nextW hne_pn with h | h
              · exact (hne_pw h.symm).elim
              · exact ⟨by omega, h⟩
        have ⟨hD_le, hD_eq⟩ := hfollow D le_rfl
        have hv_eq : (pu w).getVert D = v := by rw [hD_eq, Walk.getVert_length]
        have hv_mem : v ∈ (pu w).support := hv_eq ▸ Walk.getVert_mem_support (pu w) D
        let q : T.Walk v w := ((pu w).drop D).copy hv_eq rfl
        have hq_eq : q = pv w := hpv_uniq w q (by simpa [q] using (hpu w).drop D)
        have hq_len : 1 ≤ q.length := by rw [hq_eq]; exact pv_len_pos w hw_ne_v
        let y := (pv w).getVert 1
        have hy_adj : T.Adj v y := by
          have hpos : 0 < (pv w).length := pv_len_pos w hw_ne_v
          have := (pv w).adj_getVert_succ hpos
          simpa [y] using this
        have hy_ne_s₁ : y ≠ s₁ := fun heq => by
          have h1 : (pu w).getVert (D + 1) = y := by
            dsimp only [y]
            rw [← hq_eq]; simp only [q, Walk.getVert_copy, walk_getVert_drop]
          have h2 : (pu w).getVert (D - 1) = s₁ := (hfollow (D - 1) (by omega)).2
          have hlen_w : D + 1 ≤ (pu w).length := by
            have hq_len' : 1 ≤ q.length := hq_len
            simp only [q, Walk.length_copy, walk_drop_length] at hq_len'
            omega
          have := path_getVert_inj (hpu w) (by omega) (by omega) (h1.trans (heq.trans h2.symm))
          omega
        exact ⟨y, Finset.mem_erase.mpr ⟨hy_ne_s₁, (SimpleGraph.mem_neighborFinset ..).mpr hy_adj⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_ne_v, rfl⟩⟩
      · left
        have hx_adj : T.Adj u x := by
          have := (pu w).adj_getVert_succ (by omega : 0 < (pu w).length)
          simpa [x] using this
        exact ⟨x, Finset.mem_erase.mpr ⟨hxs, (SimpleGraph.mem_neighborFinset ..).mpr hx_adj⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_ne_u, rfl⟩⟩
  -- Surjectivity of φ
  have hsurj : Function.Surjective φ := by
    intro w
    rcases hcover_sets w with hwS | ⟨a, ha, hwa⟩ | ⟨b, hb, hwb⟩
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hwS
      exact ⟨.inl ⟨j, Finset.mem_range.mp hj⟩, rfl⟩
    · let i0 : Fin Au.card := eU.symm ⟨a, ha⟩
      let i : Fin lu.length := i0.cast hlu_len.symm
      have hi_val : (eU (i.cast hlu_len)).1 = a := by simp [i, i0]
      have hwa' : w ∈ armU (eU (i.cast hlu_len)).1 := hi_val ▸ hwa
      have hpos : 1 ≤ (pu w).length := pu_len_pos w (Finset.mem_filter.mp hwa').2.1
      have hle : (pu w).length ≤ lu.get i := by
        rw [hlu_get i]; exact hle_armU _ (eU (i.cast hlu_len)).2 w hwa'
      refine ⟨.inr (.inl ⟨i, ⟨(pu w).length - 1, by omega⟩⟩), ?_⟩
      exact lenU_inj _ (eU (i.cast hlu_len)).2 (hvertU_mem i _) hwa'
        (by dsimp only; rw [hvertU_len]; dsimp only; omega)
    · let j0 : Fin Av.card := eV.symm ⟨b, hb⟩
      let j : Fin lv.length := j0.cast hlv_len.symm
      have hj_val : (eV (j.cast hlv_len)).1 = b := by simp [j, j0]
      have hwb' : w ∈ armV (eV (j.cast hlv_len)).1 := hj_val ▸ hwb
      have hpos : 1 ≤ (pv w).length := pv_len_pos w (Finset.mem_filter.mp hwb').2.1
      have hle : (pv w).length ≤ lv.get j := by
        rw [hlv_get j]; exact hle_armV _ (eV (j.cast hlv_len)).2 w hwb'
      refine ⟨.inr (.inr ⟨j, ⟨(pv w).length - 1, by omega⟩⟩), ?_⟩
      exact lenV_inj _ (eV (j.cast hlv_len)).2 (hvertV_mem j _) hwb'
        (by dsimp only; rw [hvertV_len]; dsimp only; omega)
  -- Disjointness of spineSet, armU a (a ∈ Au), armV b (b ∈ Av)
  have hdisj_spine_U : ∀ a ∈ Au, Disjoint spineSet (armU a) := by
    intro a ha
    rw [Finset.disjoint_left]
    intro w hwS hwU
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hwS
    rw [Finset.mem_range] at hj
    have ⟨hne, hwa⟩ := (Finset.mem_filter.mp hwU).2
    have hj_pos : 1 ≤ j := by
      by_contra h0
      have hj0 : j = 0 := by omega
      exact hne (by rw [hj0, Walk.getVert_zero])
    have hq_eq : P.take j = pu (P.getVert j) :=
      hpu_uniq _ _ (take_isPath P hP j)
    have h1 : (pu (P.getVert j)).getVert 1 = s₀ := by
      rw [← hq_eq]
      exact take_getVert P hP j 1 hj_pos (by omega)
    exact (Finset.mem_erase.mp ha).1 (hwa.symm.trans h1)
  have hdisj_spine_V : ∀ b ∈ Av, Disjoint spineSet (armV b) := by
    intro b hb
    rw [Finset.disjoint_left]
    intro w hwS hwV
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hwS
    rw [Finset.mem_range] at hj
    have ⟨hne, hwb⟩ := (Finset.mem_filter.mp hwV).2
    have hj_lt : j < D := by
      by_contra hge
      have hjD : j = D := by omega
      exact hne (by rw [hjD, Walk.getVert_length])
    let q : T.Walk v (P.getVert j) := (P.drop j).reverse
    have hq_eq : q = pv (P.getVert j) := hpv_uniq _ q (hP.drop j).reverse
    have h1 : (pv (P.getVert j)).getVert 1 = s₁ := by
      rw [← hq_eq]
      change (P.drop j).reverse.getVert 1 = P.getVert (D - 1)
      rw [Walk.getVert_reverse, walk_drop_length, walk_getVert_drop]
      congr 1; omega
    exact (Finset.mem_erase.mp hb).1 (hwb.symm.trans h1)
  have hdisj_U_V : ∀ a ∈ Au, ∀ b ∈ Av, Disjoint (armU a) (armV b) := by
    intro a ha b hb
    rw [Finset.disjoint_left]
    intro w hwU hwV
    have ⟨hw_ne_u, hwa⟩ := (Finset.mem_filter.mp hwU).2
    have ⟨hw_ne_v, hwb⟩ := (Finset.mem_filter.mp hwV).2
    -- P.append (pv w) is a path from u to w (since pv w only hits P at v)
    have hdisj_sup : ∀ z ∈ P.support, z ∈ (pv w).support → z = v := by
      intro z hzP hzw
      obtain ⟨j, rfl, hj⟩ := Walk.mem_support_iff_exists_getVert.mp hzP
      obtain ⟨m, hm_eq, hm⟩ := Walk.mem_support_iff_exists_getVert.mp hzw
      by_cases hm0 : m = 0
      · subst hm0; simpa using hm_eq.symm
      · have hmemV : (pv w).getVert m ∈ armV b :=
          (takeV_mem b hb w hwV m (by omega) hm).1
        have hmemS : P.getVert j ∈ spineSet := Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by omega), rfl⟩
        exact (Finset.disjoint_left.mp (hdisj_spine_V b hb) hmemS (hm_eq ▸ hmemV)).elim
    have hpath_app : (P.append (pv w)).IsPath := by
      rw [Walk.isPath_def, Walk.support_append]
      have hP_nd : P.support.Nodup := hP.support_nodup
      have hpv_nd : (pv w).support.tail.Nodup := (hpv w).support_nodup.tail
      refine List.nodup_append.mpr ⟨hP_nd, hpv_nd, fun z hzP y hyt heq => ?_⟩
      subst heq
      have hzv : z = v := hdisj_sup z hzP (List.mem_of_mem_tail hyt)
      cases hsup : (pv w).support with
      | nil => simp [hsup] at hyt
      | cons hd tl =>
        have hhd : hd = v := by
          have := Walk.head_support (pv w); simp [hsup] at this; exact this
        have hnd : (hd :: tl).Nodup := hsup ▸ (hpv w).support_nodup
        rw [hsup] at hyt
        exact (List.nodup_cons.mp hnd).1 (by rw [hhd, ← hzv]; exact hyt)
    have heq_pu : P.append (pv w) = pu w := hpu_uniq w _ hpath_app
    have h1 : (pu w).getVert 1 = s₀ := by
      rw [← heq_pu, walk_getVert_append_le P _ (by omega : 1 ≤ P.length)]
    exact (Finset.mem_erase.mp ha).1 (hwa.symm.trans h1)
  have hdisj_U : Set.PairwiseDisjoint (Au : Set V) armU := by
    intro a₁ _ a₂ _ hne
    change Disjoint (armU a₁) (armU a₂)
    rw [Finset.disjoint_left]
    intro w h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.2.symm.trans (Finset.mem_filter.mp h2).2.2)
  have hdisj_V : Set.PairwiseDisjoint (Av : Set V) armV := by
    intro b₁ _ b₂ _ hne
    change Disjoint (armV b₁) (armV b₂)
    rw [Finset.disjoint_left]
    intro w h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.2.symm.trans (Finset.mem_filter.mp h2).2.2)
  -- Cardinality of V
  have hspine_card : spineSet.card = D + 1 := by
    have hinj : Set.InjOn (fun j => P.getVert j) (Finset.range (D + 1) : Set ℕ) := by
      intro i hi j hj heq
      simp only [Finset.coe_range, Set.mem_Iio] at hi hj
      exact path_getVert_inj hP (by omega) (by omega) heq
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have hunion : spineSet ∪ (Au.biUnion armU) ∪ (Av.biUnion armV) = Finset.univ := by
    ext w; simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, iff_true]
    rcases hcover_sets w with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  have hlu_sum : lu.sum = ∑ a ∈ Au, (armU a).card := by
    simp only [lu, List.sum_ofFn]
    rw [← Finset.sum_coe_sort Au]
    exact Fintype.sum_equiv eU (fun i => (armU (eU i).1).card) (fun a => (armU a.1).card) (fun _ => rfl)
  have hlv_sum : lv.sum = ∑ b ∈ Av, (armV b).card := by
    simp only [lv, List.sum_ofFn]
    rw [← Finset.sum_coe_sort Av]
    exact Fintype.sum_equiv eV (fun j => (armV (eV j).1).card) (fun b => (armV b.1).card) (fun _ => rfl)
  have hcard_V : D + 1 + lu.sum + lv.sum = Fintype.card V := by
    have hd1 : Disjoint spineSet (Au.biUnion armU) := by
      rw [Finset.disjoint_biUnion_right]; exact hdisj_spine_U
    have hd2 : Disjoint (spineSet ∪ Au.biUnion armU) (Av.biUnion armV) := by
      rw [Finset.disjoint_union_left]
      constructor
      · rw [Finset.disjoint_biUnion_right]; exact hdisj_spine_V
      · rw [Finset.disjoint_biUnion_left]
        intro a ha
        rw [Finset.disjoint_biUnion_right]; exact hdisj_U_V a ha
    calc D + 1 + lu.sum + lv.sum
        = spineSet.card + (Au.biUnion armU).card + (Av.biUnion armV).card := by
            rw [hspine_card, Finset.card_biUnion hdisj_U, Finset.card_biUnion hdisj_V,
                hlu_sum, hlv_sum]
      _ = (spineSet ∪ Au.biUnion armU ∪ Av.biUnion armV).card := by
            rw [← Finset.card_union_of_disjoint hd1, ← Finset.card_union_of_disjoint hd2]
      _ = Fintype.card V := by rw [hunion]; rfl
  -- Exact leaf characterization: leaves are precisely the endpoints of armU a (a ∈ Au) and armV b (b ∈ Av)
  have hleaf_char : ∀ w : V, (T.neighborSet w).Subsingleton ↔
      (∃ a ∈ Au, w ∈ armU a ∧ (pu w).length = (armU a).card) ∨
      (∃ b ∈ Av, w ∈ armV b ∧ (pv w).length = (armV b).card) := by
    intro w
    constructor
    · intro hsub
      rcases hcover_sets w with hwS | ⟨a, ha, hwa⟩ | ⟨b, hb, hwb⟩
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hwS
        rw [Finset.mem_range] at hj
        by_cases hj0 : j = 0
        · subst hj0
          have hfin : (T.neighborSet u).ncard ≤ 1 := Set.ncard_le_one_iff_subsingleton.mpr (by simpa using hsub)
          omega
        · by_cases hjD : j = D
          · subst hjD
            have hDv : P.getVert D = v := Walk.getVert_length P
            have hfin : (T.neighborSet v).ncard ≤ 1 := Set.ncard_le_one_iff_subsingleton.mpr (hDv ▸ hsub)
            omega
          · have h1 : T.Adj (P.getVert j) (P.getVert (j - 1)) := by
              have := (P.adj_getVert_succ (by omega : j - 1 < P.length)).symm
              simpa [Nat.sub_add_cancel (by omega : 1 ≤ j)] using this
            have h2 : T.Adj (P.getVert j) (P.getVert (j + 1)) := P.adj_getVert_succ (by omega)
            have heq := hsub h1 h2
            have := path_getVert_inj hP (by omega) (by omega) heq
            omega
      · left; refine ⟨a, ha, hwa, ?_⟩
        by_contra hne
        have hlt : (pu w).length < (armU a).card := lt_of_le_of_ne (hle_armU a ha w hwa) hne
        obtain ⟨x, hx, hx_len⟩ := hex_armU a ha ((pu w).length + 1) (by omega) (by omega)
        have hw_pos : 1 ≤ (pu w).length := pu_len_pos w (Finset.mem_filter.mp hwa).2.1
        have hprev_eq : (pu x).getVert (pu w).length = w := by
          have := ds_paths_prefix hdeg (hpu w) (hpu x)
            (fun _ _ => (Finset.mem_filter.mp hwa).2.2.trans (Finset.mem_filter.mp hx).2.2.symm)
            (pu w).length le_rfl (by omega)
            (fun j hj1 _ => pu_no_u w j hj1 (by omega))
            (fun j _ _ => armU_no_v a ha w hwa j (by omega))
          simpa [Walk.getVert_length] using this.symm
        have hadj1 : T.Adj w x := by
          have := (pu x).adj_getVert_succ (by omega : (pu w).length < (pu x).length)
          rw [hprev_eq, ← hx_len, Walk.getVert_length] at this; exact this
        have hadj2 : T.Adj w ((pu w).getVert ((pu w).length - 1)) := by
          have := ((pu w).adj_getVert_succ (by omega : (pu w).length - 1 < (pu w).length)).symm
          have hlast : (pu w).getVert ((pu w).length - 1 + 1) = w := by
            rw [Nat.sub_add_cancel hw_pos, Walk.getVert_length]
          rwa [hlast] at this
        have heq := hsub hadj1 hadj2
        have h1 : (pu x).getVert ((pu w).length + 1) = x := by rw [← hx_len, Walk.getVert_length]
        have h2 : (pu x).getVert ((pu w).length - 1) = (pu w).getVert ((pu w).length - 1) := by
          have := ds_paths_prefix hdeg (hpu w) (hpu x)
            (fun _ _ => (Finset.mem_filter.mp hwa).2.2.trans (Finset.mem_filter.mp hx).2.2.symm)
            ((pu w).length - 1) (by omega) (by omega)
            (fun j hj1 _ => pu_no_u w j hj1 (by omega))
            (fun j _ _ => armU_no_v a ha w hwa j (by omega))
          exact this.symm
        have := path_getVert_inj (hpu x) (by omega) (by omega) (h1.trans (heq.trans h2.symm))
        omega
      · right; refine ⟨b, hb, hwb, ?_⟩
        by_contra hne
        have hlt : (pv w).length < (armV b).card := lt_of_le_of_ne (hle_armV b hb w hwb) hne
        obtain ⟨x, hx, hx_len⟩ := hex_armV b hb ((pv w).length + 1) (by omega) (by omega)
        have hw_pos : 1 ≤ (pv w).length := pv_len_pos w (Finset.mem_filter.mp hwb).2.1
        have hprev_eq : (pv x).getVert (pv w).length = w := by
          have := ds_paths_prefix hdeg (hpv w) (hpv x)
            (fun _ _ => (Finset.mem_filter.mp hwb).2.2.trans (Finset.mem_filter.mp hx).2.2.symm)
            (pv w).length le_rfl (by omega)
            (fun j _ _ => armV_no_u b hb w hwb j (by omega))
            (fun j hj1 _ => pv_no_v w j hj1 (by omega))
          simpa [Walk.getVert_length] using this.symm
        have hadj1 : T.Adj w x := by
          have := (pv x).adj_getVert_succ (by omega : (pv w).length < (pv x).length)
          rw [hprev_eq, ← hx_len, Walk.getVert_length] at this; exact this
        have hadj2 : T.Adj w ((pv w).getVert ((pv w).length - 1)) := by
          have := ((pv w).adj_getVert_succ (by omega : (pv w).length - 1 < (pv w).length)).symm
          have hlast : (pv w).getVert ((pv w).length - 1 + 1) = w := by
            rw [Nat.sub_add_cancel hw_pos, Walk.getVert_length]
          rwa [hlast] at this
        have heq := hsub hadj1 hadj2
        have h1 : (pv x).getVert ((pv w).length + 1) = x := by rw [← hx_len, Walk.getVert_length]
        have h2 : (pv x).getVert ((pv w).length - 1) = (pv w).getVert ((pv w).length - 1) := by
          have := ds_paths_prefix hdeg (hpv w) (hpv x)
            (fun _ _ => (Finset.mem_filter.mp hwb).2.2.trans (Finset.mem_filter.mp hx).2.2.symm)
            ((pv w).length - 1) (by omega) (by omega)
            (fun j _ _ => armV_no_u b hb w hwb j (by omega))
            (fun j hj1 _ => pv_no_v w j hj1 (by omega))
          exact this.symm
        have := path_getVert_inj (hpv x) (by omega) (by omega) (h1.trans (heq.trans h2.symm))
        omega
    · rintro (⟨a, ha, hwa, hlen⟩ | ⟨b, hb, hwb, hlen⟩)
      · intro z₁ hz₁ z₂ hz₂
        -- Only neighbor of w is (pu w).getVert (len - 1)
        have huniq : ∀ z, T.Adj w z → z = (pu w).getVert ((pu w).length - 1) := by
          intro z hz
          have hw_pos : 1 ≤ (pu w).length := pu_len_pos w (Finset.mem_filter.mp hwa).2.1
          by_cases hmem : z ∈ (pu w).support
          · obtain ⟨m, hm_eq, hm⟩ := Walk.mem_support_iff_exists_getVert.mp hmem
            by_cases hm_eq' : m = (pu w).length - 1
            · rw [← hm_eq, hm_eq']
            · exfalso
              have hm_lt : m < (pu w).length - 1 := by
                by_contra hge
                have : m = (pu w).length := by omega
                rw [this, Walk.getVert_length] at hm_eq
                exact hz.ne hm_eq
              let p1 : T.Walk z w := Walk.cons hz.symm Walk.nil
              let p2 : T.Walk z w := ((pu w).drop m).copy hm_eq rfl
              have hp1 : p1.IsPath := Walk.IsPath.cons Walk.IsPath.nil (by simp [hz.ne'])
              have hp2 : p2.IsPath := by simpa [p2] using (hpu w).drop m
              have heq_p := ((hT.existsUnique_path z w).choose_spec.2 p1 hp1).trans
                ((hT.existsUnique_path z w).choose_spec.2 p2 hp2).symm
              have := congrArg Walk.length heq_p
              simp [p1, p2] at this; omega
          · exfalso
            let q : T.Walk u z := (pu w).concat hz
            have hq_path : q.IsPath := (hpu w).concat hmem hz
            have hq_eq : q = pu z := hpu_uniq z q hq_path
            have hz_ne : z ≠ u := fun heq => hmem (heq ▸ Walk.start_mem_support (pu w))
            have hz_a : (pu z).getVert 1 = a := by
              rw [← hq_eq, walk_getVert_concat_le (pu w) hz (by omega : 1 ≤ (pu w).length)]
              exact (Finset.mem_filter.mp hwa).2.2
            have hz_mem : z ∈ armU a := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz_ne, hz_a⟩
            have hle := hle_armU a ha z hz_mem
            rw [← hq_eq, Walk.length_concat] at hle; omega
        exact (huniq z₁ hz₁).trans (huniq z₂ hz₂).symm
      · intro z₁ hz₁ z₂ hz₂
        have huniq : ∀ z, T.Adj w z → z = (pv w).getVert ((pv w).length - 1) := by
          intro z hz
          have hw_pos : 1 ≤ (pv w).length := pv_len_pos w (Finset.mem_filter.mp hwb).2.1
          by_cases hmem : z ∈ (pv w).support
          · obtain ⟨m, hm_eq, hm⟩ := Walk.mem_support_iff_exists_getVert.mp hmem
            by_cases hm_eq' : m = (pv w).length - 1
            · rw [← hm_eq, hm_eq']
            · exfalso
              have hm_lt : m < (pv w).length - 1 := by
                by_contra hge
                have : m = (pv w).length := by omega
                rw [this, Walk.getVert_length] at hm_eq
                exact hz.ne hm_eq
              let p1 : T.Walk z w := Walk.cons hz.symm Walk.nil
              let p2 : T.Walk z w := ((pv w).drop m).copy hm_eq rfl
              have hp1 : p1.IsPath := Walk.IsPath.cons Walk.IsPath.nil (by simp [hz.ne'])
              have hp2 : p2.IsPath := by simpa [p2] using (hpv w).drop m
              have heq_p := ((hT.existsUnique_path z w).choose_spec.2 p1 hp1).trans
                ((hT.existsUnique_path z w).choose_spec.2 p2 hp2).symm
              have := congrArg Walk.length heq_p
              simp [p1, p2] at this; omega
          · exfalso
            let q : T.Walk v z := (pv w).concat hz
            have hq_path : q.IsPath := (hpv w).concat hmem hz
            have hq_eq : q = pv z := hpv_uniq z q hq_path
            have hz_ne : z ≠ v := fun heq => hmem (heq ▸ Walk.start_mem_support (pv w))
            have hz_b : (pv z).getVert 1 = b := by
              rw [← hq_eq, walk_getVert_concat_le (pv w) hz (by omega : 1 ≤ (pv w).length)]
              exact (Finset.mem_filter.mp hwb).2.2
            have hz_mem : z ∈ armV b := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz_ne, hz_b⟩
            have hle := hle_armV b hb z hz_mem
            rw [← hq_eq, Walk.length_concat] at hle; omega
        exact (huniq z₁ hz₁).trans (huniq z₂ hz₂).symm
  -- Leaf count = Au.card + Av.card = lu.length + lv.length
  let leafU (a : V) : V :=
    if ha : a ∈ Au then
      Classical.choose (hex_armU a ha (armU a).card
        (Finset.card_pos.mpr ⟨a, mem_armU_self a ha⟩) le_rfl)
    else u
  let leafV (b : V) : V :=
    if hb : b ∈ Av then
      Classical.choose (hex_armV b hb (armV b).card
        (Finset.card_pos.mpr ⟨b, mem_armV_self b hb⟩) le_rfl)
    else v
  have hleafU_spec : ∀ a ∈ Au, leafU a ∈ armU a ∧ (pu (leafU a)).length = (armU a).card := by
    intro a ha; dsimp only [leafU]; rw [dif_pos ha]
    exact Classical.choose_spec (hex_armU a ha (armU a).card
      (Finset.card_pos.mpr ⟨a, mem_armU_self a ha⟩) le_rfl)
  have hleafV_spec : ∀ b ∈ Av, leafV b ∈ armV b ∧ (pv (leafV b)).length = (armV b).card := by
    intro b hb; dsimp only [leafV]; rw [dif_pos hb]
    exact Classical.choose_spec (hex_armV b hb (armV b).card
      (Finset.card_pos.mpr ⟨b, mem_armV_self b hb⟩) le_rfl)
  have hleaves_eq : {w | (T.neighborSet w).Subsingleton} =
      ((Au.image leafU ∪ Av.image leafV : Finset V) : Set V) := by
    ext w
    rw [Set.mem_ofPred_eq, hleaf_char]
    simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, Finset.mem_image]
    constructor
    · rintro (⟨a, ha, hwa, hlen⟩ | ⟨b, hb, hwb, hlen⟩)
      · left; refine ⟨a, ha, ?_⟩
        exact lenU_inj a ha (hleafU_spec a ha).1 hwa ((hleafU_spec a ha).2.trans hlen.symm)
      · right; refine ⟨b, hb, ?_⟩
        exact lenV_inj b hb (hleafV_spec b hb).1 hwb ((hleafV_spec b hb).2.trans hlen.symm)
    · rintro (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩)
      · exact Or.inl ⟨a, ha, (hleafU_spec a ha).1, (hleafU_spec a ha).2⟩
      · exact Or.inr ⟨b, hb, (hleafV_spec b hb).1, (hleafV_spec b hb).2⟩
  have hlc : lu.length + lv.length = {w | (T.neighborSet w).Subsingleton}.ncard := by
    rw [hleaves_eq, Set.ncard_coe_finset]
    have hdisj_l : Disjoint (Au.image leafU) (Av.image leafV) := by
      rw [Finset.disjoint_left]
      intro w h1 h2
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨b, hb, heq⟩ := Finset.mem_image.mp h2
      exact Finset.disjoint_left.mp (hdisj_U_V a ha b hb) (hleafU_spec a ha).1 (heq ▸ (hleafV_spec b hb).1)
    have hinjU : Set.InjOn leafU (Au : Set V) := by
      intro a₁ ha₁ a₂ ha₂ heq
      have h1 := (Finset.mem_filter.mp (hleafU_spec a₁ ha₁).1).2.2
      have h2 := (Finset.mem_filter.mp (hleafU_spec a₂ ha₂).1).2.2
      rw [heq] at h1; exact h1.symm.trans h2
    have hinjV : Set.InjOn leafV (Av : Set V) := by
      intro b₁ hb₁ b₂ hb₂ heq
      have h1 := (Finset.mem_filter.mp (hleafV_spec b₁ hb₁).1).2.2
      have h2 := (Finset.mem_filter.mp (hleafV_spec b₂ hb₂).1).2.2
      rw [heq] at h1; exact h1.symm.trans h2
    rw [Finset.card_union_of_disjoint hdisj_l, Finset.card_image_of_injOn hinjU,
        Finset.card_image_of_injOn hinjV, hlu_len, hlv_len]
  -- No twin leaves implies lu.count 1 ≤ 1 and lv.count 1 ≤ 1
  have hcount_ofFn : ∀ {n : ℕ} (f : Fin n → ℕ),
      (∀ i j : Fin n, f i = 1 → f j = 1 → i = j) → (List.ofFn f).count 1 ≤ 1 := by
    intro n f huniq
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.ofFn_succ, List.count_cons]
      by_cases hf0 : f 0 = 1
      · have hzero : (List.ofFn (fun i : Fin n => f i.succ)).count 1 = 0 := by
          rw [List.count_eq_zero]
          intro hmem
          obtain ⟨i, hi⟩ := List.mem_ofFn.mp hmem
          have := huniq i.succ 0 hi hf0
          exact Fin.succ_ne_zero i this
        simp [hf0, hzero]
      · have hih := ih (fun i => f i.succ) (fun i j hi hj => Fin.succ_injective n (huniq i.succ j.succ hi hj))
        have hbeq : (f 0 == 1) = false := by simp [hf0]
        simp [hbeq, hih]
  have hlu_cnt : lu.count 1 ≤ 1 := by
    refine hcount_ofFn _ (fun i j hi hj => eU.injective (Subtype.ext ?_))
    let a := (eU i).1; let b := (eU j).1
    have ha : a ∈ Au := (eU i).2; have hb : b ∈ Au := (eU j).2
    have ha_leaf : (T.neighborSet a).Subsingleton := (hleaf_char a).mpr (Or.inl ⟨a, ha, mem_armU_self a ha, by
      have ha_adj : T.Adj u a := (SimpleGraph.mem_neighborFinset ..).mp (Finset.mem_erase.mp ha).2
      have hq : Walk.cons ha_adj Walk.nil = pu a :=
        hpu_uniq a _ (Walk.IsPath.cons Walk.IsPath.nil (by simp [ha_adj.ne]))
      rw [← hq]; simpa using hi.symm⟩)
    have hb_leaf : (T.neighborSet b).Subsingleton := (hleaf_char b).mpr (Or.inl ⟨b, hb, mem_armU_self b hb, by
      have hb_adj : T.Adj u b := (SimpleGraph.mem_neighborFinset ..).mp (Finset.mem_erase.mp hb).2
      have hq : Walk.cons hb_adj Walk.nil = pu b :=
        hpu_uniq b _ (Walk.IsPath.cons Walk.IsPath.nil (by simp [hb_adj.ne]))
      rw [← hq]; simpa using hj.symm⟩)
    have ha_adj : T.Adj u a := (SimpleGraph.mem_neighborFinset ..).mp (Finset.mem_erase.mp ha).2
    have hb_adj : T.Adj u b := (SimpleGraph.mem_neighborFinset ..).mp (Finset.mem_erase.mp hb).2
    exact hnotwin u a b (fun z => ⟨fun hz => ha_leaf hz ha_adj.symm, fun hz => hz ▸ ha_adj.symm⟩)
      (fun z => ⟨fun hz => hb_leaf hz hb_adj.symm, fun hz => hz ▸ hb_adj.symm⟩)
  have hlv_cnt : lv.count 1 ≤ 1 := by
    refine hcount_ofFn _ (fun i j hi hj => eV.injective (Subtype.ext ?_))
    let a := (eV i).1; let b := (eV j).1
    have ha : a ∈ Av := (eV i).2; have hb : b ∈ Av := (eV j).2
    have ha_leaf : (T.neighborSet a).Subsingleton := (hleaf_char a).mpr (Or.inr ⟨a, ha, mem_armV_self a ha, by
      have ha_adj : T.Adj v a := (SimpleGraph.mem_neighborFinset ..).mp (Finset.mem_erase.mp ha).2
      have hq : Walk.cons ha_adj Walk.nil = pv a :=
        hpv_uniq a _ (Walk.IsPath.cons Walk.IsPath.nil (by simp [ha_adj.ne]))
      rw [← hq]; simpa using hi.symm⟩)
    have hb_leaf : (T.neighborSet b).Subsingleton := (hleaf_char b).mpr (Or.inr ⟨b, hb, mem_armV_self b hb, by
      have hb_adj : T.Adj v b := (SimpleGraph.mem_neighborFinset ..).mp (Finset.mem_erase.mp hb).2
      have hq : Walk.cons hb_adj Walk.nil = pv b :=
        hpv_uniq b _ (Walk.IsPath.cons Walk.IsPath.nil (by simp [hb_adj.ne]))
      rw [← hq]; simpa using hj.symm⟩)
    have ha_adj : T.Adj v a := (SimpleGraph.mem_neighborFinset ..).mp (Finset.mem_erase.mp ha).2
    have hb_adj : T.Adj v b := (SimpleGraph.mem_neighborFinset ..).mp (Finset.mem_erase.mp hb).2
    exact hnotwin v a b (fun z => ⟨fun hz => ha_leaf hz ha_adj.symm, fun hz => hz ▸ ha_adj.symm⟩)
      (fun z => ⟨fun hz => hb_leaf hz hb_adj.symm, fun hz => hz ▸ hb_adj.symm⟩)
  have hlu_pos : ∀ l ∈ lu, 1 ≤ l := by
    intro l hl
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hl
    exact Finset.card_pos.mpr ⟨(eU i).1, mem_armU_self (eU i).1 (eU i).2⟩
  have hlv_pos : ∀ l ∈ lv, 1 ≤ l := by
    intro l hl
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hl
    exact Finset.card_pos.mpr ⟨(eV j).1, mem_armV_self (eV j).1 (eV j).2⟩
  exact ⟨D, lu, lv, φ, hD_pos, by omega, by omega, hlu_pos, hlv_pos, hlu_cnt, hlv_cnt,
    hcard_V, hlc, hdist, hsurj⟩

end TreeToDoubleSpider

/-- Short-spine case (`1 ≤ D < k`) in pure double-spider coordinates. -/
def H1 : Prop :=
  ∀ (k D : ℕ) (lu lv : List ℕ),
    300 < k → 1 ≤ D → D < k →
    2 ≤ lu.length → 2 ≤ lv.length →
    (∀ l ∈ lu, 1 ≤ l) → (∀ l ∈ lv, 1 ≤ l) →
    lu.count 1 ≤ 1 → lv.count 1 ≤ 1 →
    k ≤ lu.length + lv.length →
    lu.length + lv.length + (k - 1) ^ 2 + 1 < D + 1 + lu.sum + lv.sum →
    D + 1 + lu.sum + lv.sum ≤ k ^ 2 →
    ∃ f : Fin k → (Fin (D + 1) ⊕ (Σ i : Fin lu.length, Fin (lu.get i)) ⊕
                   (Σ j : Fin lv.length, Fin (lv.get j))),
      ∀ v : (Fin (D + 1) ⊕ (Σ i : Fin lu.length, Fin (lu.get i)) ⊕
             (Σ j : Fin lv.length, Fin (lv.get j))), ∃ i : Fin k,
        (match f i, v with
        | Sum.inl a, Sum.inl b => Nat.dist a.1 b.1
        | Sum.inl a, Sum.inr (Sum.inl ⟨_, d⟩) => a.1 + (d.1 + 1)
        | Sum.inl a, Sum.inr (Sum.inr ⟨_, d⟩) => (D - a.1) + (d.1 + 1)
        | Sum.inr (Sum.inl ⟨_, d⟩), Sum.inl b => (d.1 + 1) + b.1
        | Sum.inr (Sum.inr ⟨_, d⟩), Sum.inl b => (d.1 + 1) + (D - b.1)
        | Sum.inr (Sum.inl ⟨i₁, d₁⟩), Sum.inr (Sum.inl ⟨i₂, d₂⟩) =>
            if i₁ = i₂ then Nat.dist d₁.1 d₂.1 else (d₁.1 + 1) + (d₂.1 + 1)
        | Sum.inr (Sum.inr ⟨j₁, d₁⟩), Sum.inr (Sum.inr ⟨j₂, d₂⟩) =>
            if j₁ = j₂ then Nat.dist d₁.1 d₂.1 else (d₁.1 + 1) + (d₂.1 + 1)
        | Sum.inr (Sum.inl ⟨_, d₁⟩), Sum.inr (Sum.inr ⟨_, d₂⟩) => (d₁.1 + 1) + D + (d₂.1 + 1)
        | Sum.inr (Sum.inr ⟨_, d₁⟩), Sum.inr (Sum.inl ⟨_, d₂⟩) => (d₁.1 + 1) + D + (d₂.1 + 1)) + i.1 < k

/-- Long-spine case (`k ≤ D`) in pure double-spider coordinates. -/
def H2 : Prop :=
  ∀ (k D : ℕ) (lu lv : List ℕ),
    300 < k → k ≤ D →
    2 ≤ lu.length → 2 ≤ lv.length →
    (∀ l ∈ lu, 1 ≤ l) → (∀ l ∈ lv, 1 ≤ l) →
    lu.count 1 ≤ 1 → lv.count 1 ≤ 1 →
    k ≤ lu.length + lv.length →
    lu.length + lv.length + (k - 1) ^ 2 + 1 < D + 1 + lu.sum + lv.sum →
    D + 1 + lu.sum + lv.sum ≤ k ^ 2 →
    ∃ f : Fin k → (Fin (D + 1) ⊕ (Σ i : Fin lu.length, Fin (lu.get i)) ⊕
                   (Σ j : Fin lv.length, Fin (lv.get j))),
      ∀ v : (Fin (D + 1) ⊕ (Σ i : Fin lu.length, Fin (lu.get i)) ⊕
             (Σ j : Fin lv.length, Fin (lv.get j))), ∃ i : Fin k,
        (match f i, v with
        | Sum.inl a, Sum.inl b => Nat.dist a.1 b.1
        | Sum.inl a, Sum.inr (Sum.inl ⟨_, d⟩) => a.1 + (d.1 + 1)
        | Sum.inl a, Sum.inr (Sum.inr ⟨_, d⟩) => (D - a.1) + (d.1 + 1)
        | Sum.inr (Sum.inl ⟨_, d⟩), Sum.inl b => (d.1 + 1) + b.1
        | Sum.inr (Sum.inr ⟨_, d⟩), Sum.inl b => (d.1 + 1) + (D - b.1)
        | Sum.inr (Sum.inl ⟨i₁, d₁⟩), Sum.inr (Sum.inl ⟨i₂, d₂⟩) =>
            if i₁ = i₂ then Nat.dist d₁.1 d₂.1 else (d₁.1 + 1) + (d₂.1 + 1)
        | Sum.inr (Sum.inr ⟨j₁, d₁⟩), Sum.inr (Sum.inr ⟨j₂, d₂⟩) =>
            if j₁ = j₂ then Nat.dist d₁.1 d₂.1 else (d₁.1 + 1) + (d₂.1 + 1)
        | Sum.inr (Sum.inl ⟨_, d₁⟩), Sum.inr (Sum.inr ⟨_, d₂⟩) => (d₁.1 + 1) + D + (d₂.1 + 1)
        | Sum.inr (Sum.inr ⟨_, d₁⟩), Sum.inr (Sum.inl ⟨_, d₂⟩) => (d₁.1 + 1) + D + (d₂.1 + 1)) + i.1 < k

theorem main :
    H1 → H2 → OMA.R_BurningNumberConjecture_burning_number_conjecture_R3_H2_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 k hk V _ T hT _ hbranch hleaves hlow hhigh hnotwin _
  obtain ⟨u, v, huv, hdu, hdv, hdeg⟩ := hbranch
  obtain ⟨D, lu, lv, φ, hD1, hlu2, hlv2, hlu_pos, hlv_pos, hlu_cnt, hlv_cnt,
    hcard, hlc, hdist, hsurj⟩ :=
    build_double_spider T hT u v huv hdu hdv hdeg hnotwin
  have hres : ∃ f : Fin k → DS D lu lv, ∀ x, ∃ i : Fin k, dsDist D lu lv (f i) x + i.1 < k := by
    by_cases hDk : D < k
    · exact h1 k D lu lv hk hD1 hDk hlu2 hlv2 hlu_pos hlv_pos hlu_cnt hlv_cnt
        (by omega) (by omega) (by omega)
    · exact h2 k D lu lv hk (Nat.le_of_not_lt hDk) hlu2 hlv2 hlu_pos hlv_pos hlu_cnt hlv_cnt
        (by omega) (by omega) (by omega)
  obtain ⟨f, hf⟩ := hres
  refine ⟨fun i => φ (f i), fun w => ?_⟩
  obtain ⟨x, rfl⟩ := hsurj w
  obtain ⟨i, hi⟩ := hf x
  exact ⟨i, hT.connected.preconnected (φ (f i)) (φ x),
    Nat.lt_of_le_of_lt (Nat.add_le_add_right (hdist (f i) x) i.1) hi⟩

end OMA.R_BurningNumberConjecture_burning_number_conjecture_R3_H2_R1_H2_R1_H1_R1_H2_R1
