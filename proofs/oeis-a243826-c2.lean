import OMAStatements.S_oeis_a243826_c2
import Mathlib

namespace K3D_a243826

open OMA.S_oeis_a243826_c2

theorem white_fin {n : ℕ} (g : Grid n) (p : Fin n × Fin n) :
    white g p.1.val p.2.val = g p := by
  simp [white]

theorem white_lt {n : ℕ} (g : Grid n) (r c : ℕ) (h : white g r c = true) : r < n ∧ c < n := by
  unfold white at h
  by_cases hr : r < n
  · by_cases hc : c < n
    · exact ⟨hr, hc⟩
    · simp [hr, hc] at h
  · simp [hr] at h

theorem across_sep {n : ℕ} (g : Grid n) (hl : legal g) (p q : Fin n × Fin n)
    (hp : across g p = true) (hq : across g q = true) (hrow : p.1 = q.1)
    (hlt : p.2.val < q.2.val) : p.2.val + 4 ≤ q.2.val := by
  obtain ⟨_, hA, _, _⟩ := hl
  obtain ⟨h1, h2⟩ := hA p hp
  have hgp : g p = true := by
    unfold across at hp
    simp only [Bool.and_eq_true] at hp
    exact hp.1
  have hq' : white g q.1.val (q.2.val - 1) = false := by
    unfold across at hq
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at hq
    rcases hq.2 with h | h
    · omega
    · exact h
  rw [← hrow] at hq'
  by_contra hcon
  have hc : q.2.val - 1 = p.2.val ∨ q.2.val - 1 = p.2.val + 1 ∨ q.2.val - 1 = p.2.val + 2 := by
    omega
  rcases hc with hc | hc | hc
  · rw [hc, white_fin] at hq'
    rw [hq'] at hgp
    exact Bool.false_ne_true hgp
  · rw [hc, h1] at hq'
    simp at hq'
  · rw [hc, h2] at hq'
    simp at hq'

theorem down_sep {n : ℕ} (g : Grid n) (hl : legal g) (p q : Fin n × Fin n)
    (hp : down g p = true) (hq : down g q = true) (hcol : p.2 = q.2)
    (hlt : p.1.val < q.1.val) : p.1.val + 4 ≤ q.1.val := by
  obtain ⟨_, _, hD, _⟩ := hl
  obtain ⟨h1, h2⟩ := hD p hp
  have hgp : g p = true := by
    unfold down at hp
    simp only [Bool.and_eq_true] at hp
    exact hp.1
  have hq' : white g (q.1.val - 1) q.2.val = false := by
    unfold down at hq
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at hq
    rcases hq.2 with h | h
    · omega
    · exact h
  rw [← hcol] at hq'
  by_contra hcon
  have hc : q.1.val - 1 = p.1.val ∨ q.1.val - 1 = p.1.val + 1 ∨ q.1.val - 1 = p.1.val + 2 := by
    omega
  rcases hc with hc | hc | hc
  · rw [hc, white_fin] at hq'
    rw [hq'] at hgp
    exact Bool.false_ne_true hgp
  · rw [hc, h1] at hq'
    simp at hq'
  · rw [hc, h2] at hq'
    simp at hq'

theorem across_card {n : ℕ} (g : Grid n) (hl : legal g) :
    (Finset.univ.filter (fun p => across g p = true)).card ≤ n * ((n + 1) / 4) := by
  have hA := hl.2.1
  have ht : (Finset.range n ×ˢ Finset.range ((n + 1) / 4)).card = n * ((n + 1) / 4) := by
    rw [Finset.card_product, Finset.card_range, Finset.card_range]
  rw [← ht]
  apply Finset.card_le_card_of_injOn (fun p : Fin n × Fin n => (p.1.val, p.2.val / 4))
  · intro p hp
    have hp' : across g p = true := (Finset.mem_filter.mp hp).2
    have h2 := (white_lt g _ _ (hA p hp').2).2
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio]
    exact ⟨p.1.isLt, by omega⟩
  · intro p hp q hq hpq
    have hp' : across g p = true := (Finset.mem_filter.mp hp).2
    have hq' : across g q = true := (Finset.mem_filter.mp hq).2
    simp only [Prod.mk.injEq] at hpq
    obtain ⟨hr, hc⟩ := hpq
    have hrow : p.1 = q.1 := Fin.ext hr
    have hcol : p.2 = q.2 := by
      apply Fin.ext
      rcases lt_trichotomy p.2.val q.2.val with h | h | h
      · have := across_sep g hl p q hp' hq' hrow h
        omega
      · exact h
      · have := across_sep g hl q p hq' hp' hrow.symm h
        omega
    exact Prod.ext hrow hcol

theorem down_card {n : ℕ} (g : Grid n) (hl : legal g) :
    (Finset.univ.filter (fun p => down g p = true)).card ≤ n * ((n + 1) / 4) := by
  have hD := hl.2.2.1
  have ht : (Finset.range n ×ˢ Finset.range ((n + 1) / 4)).card = n * ((n + 1) / 4) := by
    rw [Finset.card_product, Finset.card_range, Finset.card_range]
  rw [← ht]
  apply Finset.card_le_card_of_injOn (fun p : Fin n × Fin n => (p.2.val, p.1.val / 4))
  · intro p hp
    have hp' : down g p = true := (Finset.mem_filter.mp hp).2
    have h2 := (white_lt g _ _ (hD p hp').2).1
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio]
    exact ⟨p.2.isLt, by omega⟩
  · intro p hp q hq hpq
    have hp' : down g p = true := (Finset.mem_filter.mp hp).2
    have hq' : down g q = true := (Finset.mem_filter.mp hq).2
    simp only [Prod.mk.injEq] at hpq
    obtain ⟨hc, hr⟩ := hpq
    have hcol : p.2 = q.2 := Fin.ext hc
    have hrow : p.1 = q.1 := by
      apply Fin.ext
      rcases lt_trichotomy p.1.val q.1.val with h | h | h
      · have := down_sep g hl p q hp' hq' hcol h
        omega
      · exact h
      · have := down_sep g hl q p hq' hp' hcol.symm h
        omega
    exact Prod.ext hrow hcol

theorem max_le (n : ℕ) : maximum n ≤ 2 * n * ((n + 1) / 4) := by
  classical
  unfold maximum
  apply Finset.sup_le
  intro g hg
  have hl := (Finset.mem_filter.mp hg).2
  unfold clues
  have h1 := across_card g hl
  have h2 := down_card g hl
  have : 2 * n * ((n + 1) / 4) = n * ((n + 1) / 4) + n * ((n + 1) / 4) := by ring
  omega

theorem adj_symm {n : ℕ} (g : Grid n) (p q : Fin n × Fin n) (h : adjacent g p q) :
    adjacent g q p := by
  obtain ⟨hp, hq, h⟩ := h
  refine ⟨hq, hp, ?_⟩
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1.symm, h2.symm⟩
  · exact Or.inr ⟨h1.symm, h2.symm⟩

theorem rtg_symm {n : ℕ} (g : Grid n) {a b : Fin n × Fin n}
    (h : Relation.ReflTransGen (adjacent g) a b) : Relation.ReflTransGen (adjacent g) b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head (adj_symm g _ _ hbc) ih

theorem to_root {n : ℕ} (g : Grid n) (root : Fin n × Fin n)
    (par : Fin n × Fin n → Fin n × Fin n) (rk : Fin n × Fin n → ℕ)
    (h : ∀ p, g p = true → p ≠ root →
      (g (par p) = true ∧
        ((p.1 = (par p).1 ∧ (p.2.val + 1 = (par p).2.val ∨ (par p).2.val + 1 = p.2.val)) ∨
          (p.2 = (par p).2 ∧ (p.1.val + 1 = (par p).1.val ∨ (par p).1.val + 1 = p.1.val)))) ∧
        rk (par p) < rk p) :
    ∀ m p, rk p = m → g p = true → Relation.ReflTransGen (adjacent g) p root := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro p hm hp
    by_cases hr : p = root
    · rw [hr]
    · obtain ⟨⟨hg, hadj⟩, hlt⟩ := h p hp hr
      exact Relation.ReflTransGen.head ⟨hp, hg, hadj⟩ (ih (rk (par p)) (by omega) (par p) rfl hg)

theorem conn_of {n : ℕ} (g : Grid n) (root : Fin n × Fin n)
    (par : Fin n × Fin n → Fin n × Fin n) (rk : Fin n × Fin n → ℕ)
    (h : ∀ p, g p = true → p ≠ root →
      (g (par p) = true ∧
        ((p.1 = (par p).1 ∧ (p.2.val + 1 = (par p).2.val ∨ (par p).2.val + 1 = p.2.val)) ∨
          (p.2 = (par p).2 ∧ (p.1.val + 1 = (par p).1.val ∨ (par p).1.val + 1 = p.1.val)))) ∧
        rk (par p) < rk p) :
    ∀ p q, g p = true → g q = true → Relation.ReflTransGen (adjacent g) p q := by
  intro p q hp hq
  have h1 := to_root g root par rk h _ p rfl hp
  have h2 := to_root g root par rk h _ q rfl hq
  exact h1.trans (rtg_symm g h2)
def g6Tbl : List (List Bool) :=
  [[true, true, true, true, true, true],
   [true, true, true, true, true, true],
   [true, true, true, true, true, true],
   [true, true, true, true, true, true],
   [true, true, true, true, true, true],
   [true, true, true, true, true, true]]
def g6 : Grid 6 := fun p => (g6Tbl.getD p.1.val []).getD p.2.val false
def g6ParTbl : List (List ℕ) :=
  [[0, 0, 1, 2, 3, 4],
   [0, 6, 7, 8, 9, 10],
   [6, 12, 13, 14, 15, 16],
   [12, 18, 19, 20, 21, 22],
   [18, 24, 25, 26, 27, 28],
   [24, 30, 31, 32, 33, 34]]
def g6RkTbl : List (List ℕ) :=
  [[0, 1, 2, 3, 4, 5],
   [1, 2, 3, 4, 5, 6],
   [2, 3, 4, 5, 6, 7],
   [3, 4, 5, 6, 7, 8],
   [4, 5, 6, 7, 8, 9],
   [5, 6, 7, 8, 9, 10]]
def g6Par (p : Fin 6 × Fin 6) : Fin 6 × Fin 6 :=
  let c := (g6ParTbl.getD p.1.val []).getD p.2.val 0
  (⟨c / 6 % 6, Nat.mod_lt _ (by norm_num)⟩, ⟨c % 6, Nat.mod_lt _ (by norm_num)⟩)
def g6Rk (p : Fin 6 × Fin 6) : ℕ := (g6RkTbl.getD p.1.val []).getD p.2.val 0
def g10Tbl : List (List Bool) :=
  [[false, false, true, true, true, false, false, true, true, true],
   [true, true, true, true, true, false, true, true, true, true],
   [true, true, true, true, true, false, true, true, true, true],
   [true, true, true, true, false, true, true, true, true, true],
   [false, false, false, true, true, true, false, true, true, true],
   [true, true, true, false, true, true, true, false, false, false],
   [true, true, true, true, true, false, true, true, true, true],
   [true, true, true, true, false, true, true, true, true, true],
   [true, true, true, true, false, true, true, true, true, true],
   [true, true, true, false, false, true, true, true, false, false]]
def g10 : Grid 10 := fun p => (g10Tbl.getD p.1.val []).getD p.2.val false
def g10ParTbl : List (List ℕ) :=
  [[0, 0, 2, 2, 3, 0, 0, 17, 7, 8],
   [11, 12, 2, 12, 13, 0, 26, 16, 17, 18],
   [21, 22, 12, 22, 23, 0, 36, 26, 27, 28],
   [31, 32, 22, 32, 0, 45, 35, 36, 37, 38],
   [0, 0, 0, 33, 43, 44, 0, 37, 47, 48],
   [51, 52, 62, 0, 44, 54, 55, 0, 0, 0],
   [61, 62, 63, 64, 54, 0, 56, 66, 67, 68],
   [71, 72, 73, 63, 0, 76, 66, 76, 77, 78],
   [81, 82, 83, 73, 0, 86, 76, 86, 87, 88],
   [91, 92, 82, 0, 0, 96, 86, 96, 0, 0]]
def g10RkTbl : List (List ℕ) :=
  [[0, 0, 0, 1, 2, 0, 0, 13, 14, 15],
   [3, 2, 1, 2, 3, 0, 11, 12, 13, 14],
   [4, 3, 2, 3, 4, 0, 10, 11, 12, 13],
   [5, 4, 3, 4, 0, 8, 9, 10, 11, 12],
   [0, 0, 0, 5, 6, 7, 0, 11, 12, 13],
   [13, 12, 11, 0, 7, 8, 9, 0, 0, 0],
   [12, 11, 10, 9, 8, 0, 10, 11, 12, 13],
   [13, 12, 11, 10, 0, 12, 11, 12, 13, 14],
   [14, 13, 12, 11, 0, 13, 12, 13, 14, 15],
   [15, 14, 13, 0, 0, 14, 13, 14, 0, 0]]
def g10Par (p : Fin 10 × Fin 10) : Fin 10 × Fin 10 :=
  let c := (g10ParTbl.getD p.1.val []).getD p.2.val 0
  (⟨c / 10 % 10, Nat.mod_lt _ (by norm_num)⟩, ⟨c % 10, Nat.mod_lt _ (by norm_num)⟩)
def g10Rk (p : Fin 10 × Fin 10) : ℕ := (g10RkTbl.getD p.1.val []).getD p.2.val 0

theorem g6_legal : legal g6 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  exact conn_of g6 (0, 0) g6Par g6Rk (by decide +kernel)

theorem g10_legal : legal g10 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  exact conn_of g10 (0, 2) g10Par g10Rk (by decide +kernel)

theorem g6_clues : clues g6 = 12 := by decide +kernel

theorem g10_clues : clues g10 = 40 := by decide +kernel

theorem le_max {n : ℕ} (g : Grid n) (h : legal g) : clues g ≤ maximum n := by
  classical
  unfold maximum
  exact Finset.le_sup (f := clues) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)

end K3D_a243826

theorem OMA.solution : type_of% @OMA.S_oeis_a243826_c2.main := by
  refine ⟨K3D_a243826.max_le, ?_, ?_⟩
  · apply le_antisymm (K3D_a243826.max_le 6)
    have h := K3D_a243826.le_max K3D_a243826.g6 K3D_a243826.g6_legal
    rw [K3D_a243826.g6_clues] at h
    simpa using h
  · apply le_antisymm (K3D_a243826.max_le 10)
    have h := K3D_a243826.le_max K3D_a243826.g10 K3D_a243826.g10_legal
    rw [K3D_a243826.g10_clues] at h
    simpa using h
