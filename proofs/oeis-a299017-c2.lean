import OMAStatements.S_oeis_a299017_c2

/-!
# A299017: proof

Every diagonal has exactly one endpoint (u,v) with u odd, so a packing has at most
floor((n+1)/2) (n+1) members. For even n this is n(n+1)/2, and it is attained by the diagonals
(i,j)-(i+1,j+1) with max(i,j) odd. For odd n >= 5 the maximum lies strictly between two consecutive
triangular numbers: a packing of 16 in the 5 by 5 grid is extended by the same diagonals with
max(i,j) >= 6 even. For n = 3 a weighted count gives at most 20/3.
-/

namespace OMA.P_oeis_a299017_c2

open Finset

/-! ### The same packings on `Fin n` -/

abbrev Diagonal (n : ℕ) := Fin n × Fin n × Bool

def endpoints {n : ℕ} (d : Diagonal n) : Finset (ℕ × ℕ) :=
  let i := d.1.val
  let j := d.2.1.val
  if d.2.2 then {(i, j), (i + 1, j + 1)}
  else {(i, j + 1), (i + 1, j)}

def packing {n : ℕ} (s : Finset (Diagonal n)) : Prop :=
  ∀ d ∈ s, ∀ e ∈ s, d ≠ e →
    (d.1, d.2.1) ≠ (e.1, e.2.1) ∧ Disjoint (endpoints d) (endpoints e)

noncomputable def maxDiagonals (n : ℕ) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Diagonal n)).powerset.filter packing).sup Finset.card

def commonValues : Set ℕ :=
  {v | (∃ n : ℕ, 0 < n ∧ maxDiagonals n = v) ∧
       (∃ k : ℕ, k * (k + 1) / 2 = v)}

def emb (n : ℕ) : Diagonal n ↪ OMA.S_oeis_a299017_c2.Diagonal where
  toFun d := (d.1.val, d.2.1.val, d.2.2)
  inj' := by
    rintro ⟨i, j, o⟩ ⟨i', j', o'⟩ h
    simp only [Prod.mk.injEq] at h
    rw [Fin.ext h.1, Fin.ext h.2.1, h.2.2]

lemma emb_mk {n : ℕ} (i j : Fin n) (o : Bool) : emb n (i, j, o) = (i.val, j.val, o) := rfl

lemma compat_iff {n : ℕ} (d e : Diagonal n) :
    OMA.S_oeis_a299017_c2.compatible (emb n d) (emb n e) ↔
      (d.1, d.2.1) ≠ (e.1, e.2.1) ∧ Disjoint (endpoints d) (endpoints e) := by
  obtain ⟨i, j, o⟩ := d
  obtain ⟨i', j', o'⟩ := e
  cases o <;> cases o' <;>
    simp only [OMA.S_oeis_a299017_c2.compatible, OMA.S_oeis_a299017_c2.leftPt,
      OMA.S_oeis_a299017_c2.rightPt, emb_mk, endpoints, if_true,
      Bool.false_eq_true, if_false, disjoint_insert_left, disjoint_singleton_left, mem_insert,
      mem_singleton, ne_eq, Prod.mk.injEq, Fin.ext_iff] <;>
    omega

lemma max_eq (n : ℕ) : OMA.S_oeis_a299017_c2.maxDiagonals n = maxDiagonals n := by
  classical
  unfold OMA.S_oeis_a299017_c2.maxDiagonals maxDiagonals
  refine le_antisymm (Finset.sup_le fun t ht => ?_) (Finset.sup_le fun s hs => ?_)
  · obtain ⟨h1, h2⟩ := mem_filter.1 ht
    rw [mem_powerset] at h1
    let s : Finset (Diagonal n) := univ.filter fun d => emb n d ∈ t
    have h3 : s.map (emb n) = t := by
      ext ⟨i, j, o⟩
      simp only [s, mem_map, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨d, hd, h⟩; exact h ▸ hd
      · intro h
        have h4 := h1 h
        simp only [OMA.S_oeis_a299017_c2.board, mem_product, mem_range, mem_univ, and_true] at h4
        exact ⟨(⟨i, h4.1⟩, ⟨j, h4.2⟩, o), h, rfl⟩
    have h5 : packing s := fun d hd e he hne =>
      (compat_iff d e).1 (h2 _ (mem_filter.1 hd).2 _ (mem_filter.1 he).2
        fun h => hne ((emb n).injective h))
    rw [← h3, card_map]
    exact Finset.le_sup (f := Finset.card)
      (mem_filter.2 ⟨mem_powerset.2 (subset_univ _), by convert h5⟩)
  · have h2 : packing s := by convert (mem_filter.1 hs).2
    rw [← card_map (emb n)]
    refine Finset.le_sup (f := Finset.card) (mem_filter.2 ⟨mem_powerset.2 ?_, ?_⟩)
    · intro x hx
      obtain ⟨d, _, rfl⟩ := mem_map.1 hx
      simp only [OMA.S_oeis_a299017_c2.board, emb, Function.Embedding.coeFn_mk, mem_product,
        mem_range, mem_univ, and_true]
      exact ⟨d.1.2, d.2.1.2⟩
    · intro x hx y hy hne
      obtain ⟨d, hd, rfl⟩ := mem_map.1 hx
      obtain ⟨e, he, rfl⟩ := mem_map.1 hy
      exact (compat_iff d e).2 (h2 d hd e he fun h => hne (h ▸ rfl))

lemma common_eq : OMA.S_oeis_a299017_c2.commonValues = commonValues := by
  unfold OMA.S_oeis_a299017_c2.commonValues commonValues
  simp only [max_eq]

/-! ### Upper bounds -/

def oddEnd {n : ℕ} (d : Diagonal n) : ℕ × ℕ :=
  if d.1.val % 2 = 1 then (d.1.val, if d.2.2 then d.2.1.val else d.2.1.val + 1)
  else (d.1.val + 1, if d.2.2 then d.2.1.val + 1 else d.2.1.val)

lemma oddEnd_mem {n : ℕ} (d : Diagonal n) : oddEnd d ∈ endpoints d := by
  obtain ⟨i, j, o⟩ := d
  cases o <;> by_cases h : i.val % 2 = 1 <;> simp [oddEnd, endpoints, h]

lemma card_odd (m : ℕ) : ((range m).filter fun u => u % 2 = 1).card = m / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [range_add_one, filter_insert]
    split_ifs with h
    · rw [card_insert_of_notMem (by simp), ih]; omega
    · rw [ih]; omega

lemma upper {n : ℕ} {s : Finset (Diagonal n)} (hs : packing s) : s.card ≤ (n + 1) / 2 * (n + 1) := by
  rw [← card_odd (n + 1), ← card_range (n + 1), ← card_product, card_range]
  refine card_le_card_of_injOn oddEnd ?_ ?_
  · rintro ⟨i, j, o⟩ _
    have := i.2
    have := j.2
    rw [mem_coe, mem_product, mem_filter, mem_range, mem_range]
    cases o <;> by_cases h : i.val % 2 = 1 <;> simp [oddEnd, h] <;> omega
  · intro d hd e he h
    by_contra hne
    have h1 := (hs d hd e he hne).2
    exact disjoint_left.1 h1 (oddEnd_mem d) (h ▸ oddEnd_mem e)

lemma M_le (n : ℕ) : maxDiagonals n ≤ (n + 1) / 2 * (n + 1) := by
  classical
  unfold maxDiagonals
  exact Finset.sup_le fun s hs => upper (by convert (mem_filter.1 hs).2)

/-! ### The 3 by 3 grid -/

/-- weights of the vertices, three times those of the dual linear program -/
def wv (v : Fin 4 × Fin 4) : ℕ :=
  if (v.1 = 0 ∨ v.1 = 3) ∧ (v.2 = 0 ∨ v.2 = 3) then 0
  else if v.1 = 0 ∨ v.1 = 3 ∨ v.2 = 0 ∨ v.2 = 3 then 1 else 2

def wc (c : Fin 3 × Fin 3) : ℕ := if c.1 ≠ 1 ∧ c.2 ≠ 1 then 1 else 0

lemma three {s : Finset (Diagonal 3)} (hs : packing s) : s.card ≤ 6 := by
  have h1 : ∀ v : Fin 4 × Fin 4,
      (s.filter fun d => (v.1.val, v.2.val) ∈ endpoints d).card ≤ 1 := by
    intro v
    rw [card_le_one]
    intro d hd e he
    by_contra hne
    exact disjoint_left.1 (hs d (mem_filter.1 hd).1 e (mem_filter.1 he).1 hne).2
      (mem_filter.1 hd).2 (mem_filter.1 he).2
  have h2 : ∀ c : Fin 3 × Fin 3, (s.filter fun d => (d.1, d.2.1) = c).card ≤ 1 := by
    intro c
    rw [card_le_one]
    intro d hd e he
    by_contra hne
    exact (hs d (mem_filter.1 hd).1 e (mem_filter.1 he).1 hne).1
      ((mem_filter.1 hd).2.trans (mem_filter.1 he).2.symm)
  have h3 : ∀ d : Diagonal 3, 3 ≤
      ∑ v : Fin 4 × Fin 4, wv v * (if (v.1.val, v.2.val) ∈ endpoints d then 1 else 0) +
      ∑ c : Fin 3 × Fin 3, wc c * (if (d.1, d.2.1) = c then 1 else 0) := by decide
  have h4 : 3 * s.card ≤
      ∑ v : Fin 4 × Fin 4, wv v * (s.filter fun d => (v.1.val, v.2.val) ∈ endpoints d).card +
      ∑ c : Fin 3 × Fin 3, wc c * (s.filter fun d => (d.1, d.2.1) = c).card := by
    have h5 := sum_le_sum fun d (_ : d ∈ s) => h3 d
    rw [sum_const, smul_eq_mul, sum_add_distrib, sum_comm, sum_comm (s := s) (t := univ)] at h5
    simp only [← mul_sum, ← card_filter] at h5
    omega
  have h6 : ∑ v : Fin 4 × Fin 4, wv v *
      (s.filter fun d => (v.1.val, v.2.val) ∈ endpoints d).card ≤ ∑ v, wv v * 1 :=
    sum_le_sum fun v _ => Nat.mul_le_mul_left _ (h1 v)
  have h7 : ∑ c : Fin 3 × Fin 3, wc c * (s.filter fun d => (d.1, d.2.1) = c).card ≤
      ∑ c, wc c * 1 := sum_le_sum fun c _ => Nat.mul_le_mul_left _ (h2 c)
  have h8 : ∑ v, wv v * 1 = 16 := by decide
  have h9 : ∑ c, wc c * 1 = 4 := by decide
  omega

/-! ### Packings given by a rule on the cells -/

def cnt (p : ℕ → ℕ → Bool → Bool) (n : ℕ) : ℕ :=
  ((range n ×ˢ (range n ×ˢ (univ : Finset Bool))).filter fun d => p d.1 d.2.1 d.2.2 = true).card

def ends (i j : ℕ) (o : Bool) : Finset (ℕ × ℕ) :=
  if o then {(i, j), (i + 1, j + 1)} else {(i, j + 1), (i + 1, j)}

def Good (p : ℕ → ℕ → Bool → Bool) : Prop := ∀ i j o i' j' o', p i j o = true → p i' j' o' = true →
  (i, j, o) ≠ (i', j', o') → (i, j) ≠ (i', j') ∧ Disjoint (ends i j o) (ends i' j' o')

lemma lower {p : ℕ → ℕ → Bool → Bool} (hp : Good p) (n : ℕ) : cnt p n ≤ maxDiagonals n := by
  classical
  let s : Finset (Diagonal n) := univ.filter fun d => p d.1 d.2.1 d.2.2 = true
  have hs : packing s := by
    rintro ⟨i, j, o⟩ hd ⟨i', j', o'⟩ he hne
    have h1 : p i j o = true := (mem_filter.1 hd).2
    have h2 : p i' j' o' = true := (mem_filter.1 he).2
    have h3 := hp _ _ _ _ _ _ h1 h2 (by
      intro h
      simp only [Prod.mk.injEq] at h
      exact hne (by rw [Fin.ext h.1, Fin.ext h.2.1, h.2.2]))
    refine ⟨fun h => h3.1 ?_, h3.2⟩
    simp only [Prod.mk.injEq] at h
    rw [h.1, h.2]
  have hc : cnt p n = s.card := by
    unfold cnt
    symm
    refine card_bij (fun d _ => (d.1.val, d.2.1.val, d.2.2)) ?_ ?_ ?_
    · intro d hd
      have := (mem_filter.1 hd).2
      simp only [mem_filter, mem_product, mem_range, mem_univ, and_true]
      exact ⟨⟨d.1.2, d.2.1.2⟩, this⟩
    · rintro ⟨i, j, o⟩ _ ⟨i', j', o'⟩ _ h
      simp only [Prod.mk.injEq] at h
      rw [Fin.ext h.1, Fin.ext h.2.1, h.2.2]
    · rintro ⟨i, j, o⟩ hd
      simp only [mem_filter, mem_product, mem_range, mem_univ, and_true] at hd
      exact ⟨(⟨i, hd.1.1⟩, ⟨j, hd.1.2⟩, o), mem_filter.2 ⟨mem_univ _, hd.2⟩, rfl⟩
  rw [hc]
  unfold maxDiagonals
  exact Finset.le_sup (f := Finset.card) (mem_filter.2 ⟨mem_powerset.2 (subset_univ _), by convert hs⟩)

lemma cnt_step (p : ℕ → ℕ → Bool → Bool) (n : ℕ) (b : Bool)
    (h : ∀ i j o, max i j = n → p i j o = (b && o)) :
    cnt p (n + 1) = cnt p n + if b then 2 * n + 1 else 0 := by
  have h1 : (range (n + 1) ×ˢ (range (n + 1) ×ˢ (univ : Finset Bool))).filter
      (fun d => p d.1 d.2.1 d.2.2 = true) =
      (range n ×ˢ (range n ×ˢ (univ : Finset Bool))).filter (fun d => p d.1 d.2.1 d.2.2 = true) ∪
      (if b then (range (n + 1)).image (fun j => (n, j, true)) ∪
        (range n).image (fun i => (i, n, true)) else ∅) := by
    ext ⟨i, j, o⟩
    simp only [mem_union, mem_filter, mem_product, mem_range, mem_univ, and_true]
    by_cases hm : max i j = n
    · rw [h i j o hm]
      have h2 : ¬ (i < n ∧ j < n) := by omega
      cases b <;> cases o <;> simp [h2] <;> omega
    · have h2 : (i < n + 1 ∧ j < n + 1) ↔ (i < n ∧ j < n) := by omega
      rw [h2]
      constructor
      · exact Or.inl
      · rintro (h3 | h3)
        · exact h3
        · exfalso
          cases b
          · simp at h3
          · simp at h3; omega
  unfold cnt
  rw [h1, card_union_of_disjoint]
  · congr 1
    cases b
    · simp
    · simp only [if_true]
      rw [card_union_of_disjoint, card_image_of_injective, card_image_of_injective, card_range,
        card_range]
      · omega
      · intro x y h; simpa using h
      · intro x y h; simpa using h
      · rw [disjoint_left]
        intro d hd he
        simp only [mem_image, mem_range] at hd he
        obtain ⟨x, _, rfl⟩ := hd
        obtain ⟨y, hy, e⟩ := he
        simp only [Prod.mk.injEq] at e
        omega
  · rw [disjoint_left]
    rintro ⟨i, j, o⟩ hd he
    simp only [mem_filter, mem_product, mem_range] at hd
    cases b
    · simp at he
    · simp at he; omega

/-! ### Even n -/

def pe (i j : ℕ) (o : Bool) : Bool := o && decide (max i j % 2 = 1)

lemma good_pe : Good pe := by
  intro i j o i' j' o' h h' hne
  simp only [pe, Bool.and_eq_true, decide_eq_true_eq] at h h'
  obtain ⟨rfl, h⟩ := h
  obtain ⟨rfl, h'⟩ := h'
  have hij : ¬ (i = i' ∧ j = j') := by rintro ⟨rfl, rfl⟩; exact hne rfl
  refine ⟨by simpa using hij, ?_⟩
  simp only [ends, if_true, disjoint_insert_left, disjoint_singleton_left, mem_insert, mem_singleton,
    Prod.mk.injEq]
  omega

lemma cnt_pe (k : ℕ) : cnt pe (2 * k) = k * (2 * k + 1) := by
  induction k with
  | zero => simp [cnt]
  | succ k ih =>
    have h1 := cnt_step pe (2 * k) false (by
      intro i j o h; simp only [pe, h]; cases o <;> simp)
    have h2 := cnt_step pe (2 * k + 1) true (by
      intro i j o h; simp only [pe, h]; cases o <;> simp <;> omega)
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, h2, h1, ih]
    simp only [if_true, Bool.false_eq_true, if_false]
    ring

lemma M_even (k : ℕ) : maxDiagonals (2 * k) = k * (2 * k + 1) := by
  refine le_antisymm ?_ ?_
  · have := M_le (2 * k)
    rwa [show (2 * k + 1) / 2 = k by omega] at this
  · rw [← cnt_pe]; exact lower good_pe _

/-! ### n = 1 and n = 3 -/

def ps (i j : ℕ) (o : Bool) : Bool := o && decide (max i j % 2 = 0)

lemma good_ps : Good ps := by
  intro i j o i' j' o' h h' hne
  simp only [ps, Bool.and_eq_true, decide_eq_true_eq] at h h'
  obtain ⟨rfl, h⟩ := h
  obtain ⟨rfl, h'⟩ := h'
  have hij : ¬ (i = i' ∧ j = j') := by rintro ⟨rfl, rfl⟩; exact hne rfl
  refine ⟨by simpa using hij, ?_⟩
  simp only [ends, if_true, disjoint_insert_left, disjoint_singleton_left, mem_insert, mem_singleton,
    Prod.mk.injEq]
  omega

lemma M_one : maxDiagonals 1 = 1 := by
  refine le_antisymm ?_ ?_
  · classical
    unfold maxDiagonals
    refine Finset.sup_le fun s hs => ?_
    have hp : packing s := by convert (mem_filter.1 hs).2
    rw [card_le_one]
    intro d hd e he
    by_contra hne
    exact (hp d hd e he hne).1 (Subsingleton.elim _ _)
  · have : cnt ps 1 = 1 := by decide
    rw [← this]; exact lower good_ps 1

lemma M_three : maxDiagonals 3 = 6 := by
  refine le_antisymm ?_ ?_
  · classical
    unfold maxDiagonals
    exact Finset.sup_le fun s hs => three (by convert (mem_filter.1 hs).2)
  · have : cnt ps 3 = 6 := by decide
    rw [← this]; exact lower good_ps 3

/-! ### Odd n >= 5 -/

def five : List (ℕ × ℕ × Bool) := [(0, 0, false), (0, 1, false), (0, 2, false), (0, 4, true), (1, 2, false), (1, 4, true), (2, 0, true), (2, 1, true), (2, 3, true), (2, 4, true), (3, 0, true), (3, 2, false), (4, 0, true), (4, 2, false), (4, 3, false), (4, 4, false)]

def po (i j : ℕ) (o : Bool) : Bool :=
  decide ((i, j, o) ∈ five) || (o && decide (max i j % 2 = 0 ∧ 6 ≤ max i j))

lemma five_lt : ∀ d ∈ five, d.1 < 5 ∧ d.2.1 < 5 := by decide

lemma five_good : ∀ d ∈ five, ∀ e ∈ five, d ≠ e → (d.1, d.2.1) ≠ (e.1, e.2.1) ∧
    Disjoint (ends d.1 d.2.1 d.2.2) (ends e.1 e.2.1 e.2.2) := by decide

lemma ends_le {i j : ℕ} {o : Bool} (hi : i < 5) (hj : j < 5) :
    ∀ v ∈ ends i j o, v.1 ≤ 5 ∧ v.2 ≤ 5 := by
  intro v hv
  cases o <;> simp only [ends, if_true, Bool.false_eq_true, if_false, mem_insert, mem_singleton] at hv <;>
    rcases hv with rfl | rfl <;> simp only <;> omega

lemma ends_ge {i j : ℕ} (h : 6 ≤ max i j) : ∀ v ∈ ends i j true, 6 ≤ v.1 ∨ 6 ≤ v.2 := by
  intro v hv
  simp only [ends, if_true, mem_insert, mem_singleton] at hv
  rcases hv with rfl | rfl <;> simp only <;> omega

lemma good_po : Good po := by
  intro i j o i' j' o' h h' hne
  simp only [po, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h h'
  rcases h with h | ⟨rfl, h, h6⟩ <;> rcases h' with h' | ⟨rfl, h', h6'⟩
  · exact five_good _ h _ h' hne
  · have hl := five_lt _ h
    simp only at hl
    refine ⟨by intro e; simp only [Prod.mk.injEq] at e; omega, disjoint_left.2 fun v hv hv' => ?_⟩
    have a := ends_le hl.1 hl.2 v hv
    have b := ends_ge h6' v hv'
    omega
  · have hl := five_lt _ h'
    simp only at hl
    refine ⟨by intro e; simp only [Prod.mk.injEq] at e; omega, disjoint_left.2 fun v hv hv' => ?_⟩
    have a := ends_le hl.1 hl.2 v hv'
    have b := ends_ge h6 v hv
    omega
  · have hij : ¬ (i = i' ∧ j = j') := by rintro ⟨rfl, rfl⟩; exact hne rfl
    refine ⟨by simpa using hij, ?_⟩
    simp only [ends, if_true, disjoint_insert_left, disjoint_singleton_left, mem_insert,
      mem_singleton, Prod.mk.injEq]
    omega

lemma po_far {i j : ℕ} (o : Bool) (h : 5 ≤ max i j) :
    po i j o = (decide (max i j % 2 = 0 ∧ 6 ≤ max i j) && o) := by
  have : (i, j, o) ∉ five := fun hm => by
    have := five_lt _ hm
    simp only at this
    omega
  simp [po, this, Bool.and_comm]

lemma cnt_po (k : ℕ) : cnt po (2 * k + 5) = (k + 3) * (2 * k + 5) + 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    have h1 := cnt_step po (2 * k + 5) false (by
      intro i j o h
      rw [po_far o (by omega), h]
      have : ¬ ((2 * k + 5) % 2 = 0 ∧ 6 ≤ 2 * k + 5) := by omega
      simp [this])
    have h2 := cnt_step po (2 * k + 5 + 1) true (by
      intro i j o h
      rw [po_far o (by omega), h]
      have : (2 * k + 5 + 1) % 2 = 0 ∧ 6 ≤ 2 * k + 5 + 1 := by omega
      simp [this])
    rw [show 2 * (k + 1) + 5 = 2 * k + 5 + 1 + 1 by ring, h2, h1, ih]
    simp only [if_true, Bool.false_eq_true, if_false]
    ring

lemma M_odd (k : ℕ) : (k + 3) * (2 * k + 5) < maxDiagonals (2 * k + 5) ∧
    maxDiagonals (2 * k + 5) < (k + 3) * (2 * k + 7) := by
  constructor
  · have := lower good_po (2 * k + 5)
    rw [cnt_po] at this
    omega
  · have := M_le (2 * k + 5)
    rw [show (2 * k + 5 + 1) / 2 = k + 3 by omega] at this
    nlinarith

/-! ### The sequence -/

def sq (n : ℕ) : ℕ := if n ≤ 3 then n * (n + 1) / 2 else (n - 2) * (2 * n - 3)

lemma sq_add (m : ℕ) : sq (m + 4) = (m + 2) * (2 * m + 5) := by
  unfold sq
  rw [if_neg (by omega), show m + 4 - 2 = m + 2 by omega, show 2 * (m + 4) - 3 = 2 * m + 5 by omega]

lemma sq_mono : StrictMono sq := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  rcases Nat.lt_or_ge n 4 with h | h
  · interval_cases n <;> decide
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
    rw [show m + 4 + 1 = (m + 1) + 4 by ring, sq_add, sq_add]
    nlinarith

lemma tri_even (k : ℕ) : 2 * k * (2 * k + 1) / 2 = k * (2 * k + 1) := by
  rw [mul_assoc]; exact Nat.mul_div_cancel_left _ (by norm_num)

lemma sq_mem {n : ℕ} (hn : 0 < n) : sq n ∈ commonValues := by
  rcases Nat.lt_or_ge n 4 with h | h
  · interval_cases n
    · exact ⟨⟨1, by norm_num, M_one⟩, 1, by decide⟩
    · exact ⟨⟨2, by norm_num, M_even 1⟩, 2, by decide⟩
    · exact ⟨⟨3, by norm_num, M_three⟩, 3, by decide⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
    rw [sq_add]
    refine ⟨⟨2 * (m + 2), by omega, ?_⟩, 2 * (m + 2), ?_⟩
    · rw [M_even]; ring
    · rw [tri_even]; ring

lemma mem_sq {v : ℕ} (hv : v ∈ commonValues) : ∃ n, 0 < n ∧ sq n = v := by
  obtain ⟨⟨n, hn, h1⟩, t, h2⟩ := hv
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [M_even] at h1
    rcases Nat.lt_or_ge k 2 with h | h
    · interval_cases k
      · omega
      · exact ⟨2, by norm_num, h1⟩
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
      exact ⟨m + 4, by omega, by rw [sq_add, ← h1]; ring⟩
  · rcases Nat.lt_or_ge k 2 with h | h
    · interval_cases k
      · exact ⟨1, by norm_num, by rw [← h1]; exact M_one.symm⟩
      · exact ⟨3, by norm_num, by rw [← h1]; exact M_three.symm⟩
    · exfalso
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
      have h3 := M_odd m
      rw [show 2 * (m + 2) + 1 = 2 * m + 5 by ring] at h1
      rw [h1, ← h2] at h3
      have h4 : 2 * (t * (t + 1) / 2) = t * (t + 1) :=
        Nat.mul_div_cancel' (Nat.even_mul_succ_self t).two_dvd
      rcases Nat.lt_or_ge t (2 * m + 6) with h5 | h5
      · have : t * (t + 1) ≤ (2 * m + 5) * (2 * m + 6) := Nat.mul_le_mul (by omega) (by omega)
        nlinarith [h3.1]
      · have : (2 * m + 6) * (2 * m + 7) ≤ t * (t + 1) := Nat.mul_le_mul h5 (by omega)
        nlinarith [h3.2]

lemma sq_form {n : ℕ} (hn : 3 < n) : (sq n : ℤ) = 6 - 7 * (n : ℤ) + 2 * (n : ℤ) ^ 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 4 ≤ n from hn)
  rw [sq_add]; push_cast; ring

open PowerSeries in
lemma gf : PowerSeries.mk (fun n => (sq n : ℤ)) * (1 - X) ^ 3 =
    X * (1 + 6 * X ^ 4 - 3 * X ^ 5) := by
  have e1 : PowerSeries.mk (fun n => (sq n : ℤ)) * (1 - X) ^ 3 =
      PowerSeries.mk (fun n => (sq n : ℤ)) - C (3 : ℤ) * (PowerSeries.mk (fun n => (sq n : ℤ)) * X ^ 1)
      + C (3 : ℤ) * (PowerSeries.mk (fun n => (sq n : ℤ)) * X ^ 2)
      - PowerSeries.mk (fun n => (sq n : ℤ)) * X ^ 3 := by
    rw [show (C (3 : ℤ) : PowerSeries ℤ) = 3 from map_ofNat _ 3]; ring
  have e2 : (X * (1 + 6 * X ^ 4 - 3 * X ^ 5) : PowerSeries ℤ) =
      X ^ 1 + C (6 : ℤ) * X ^ 5 - C (3 : ℤ) * X ^ 6 := by
    rw [show (C (3 : ℤ) : PowerSeries ℤ) = 3 from map_ofNat _ 3,
      show (C (6 : ℤ) : PowerSeries ℤ) = 6 from map_ofNat _ 6]; ring
  rw [e1, e2]
  ext n
  simp only [map_sub, map_add, coeff_C_mul, coeff_mul_X_pow', coeff_mk, coeff_X_pow,
    coeff_C]
  rcases Nat.lt_or_ge n 7 with h | h
  · interval_cases n <;> norm_num [sq]
  · rw [if_pos (show 1 ≤ n by omega), if_pos (show 2 ≤ n by omega), if_pos (show 3 ≤ n by omega),
      if_neg (show ¬ n = 1 by omega), if_pos (show 5 ≤ n by omega),
      if_neg (show ¬ n - 5 = 0 by omega), if_pos (show 6 ≤ n by omega),
      if_neg (show ¬ n - 6 = 0 by omega), sq_form (by omega), sq_form (by omega),
      sq_form (by omega), sq_form (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega),
      Nat.cast_sub (by omega)]
    push_cast; ring

end OMA.P_oeis_a299017_c2

open OMA.P_oeis_a299017_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a299017_c2.main := by
  refine ⟨sq, by decide, sq_mono, ?_, gf, fun n hn => sq_form hn, fun n hn => ?_⟩
  · rw [common_eq]
    ext v
    constructor
    · rintro ⟨n, hn, rfl⟩; exact sq_mem hn
    · intro hv
      obtain ⟨n, hn, h⟩ := mem_sq hv
      exact ⟨n, hn, h⟩
  · rw [sq_form (by omega), sq_form (by omega), sq_form (by omega), sq_form (by omega),
      Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast; ring
