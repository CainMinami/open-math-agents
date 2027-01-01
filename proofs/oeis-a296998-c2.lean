import OMAStatements.S_oeis_a296998_c2

/-!
# A296998: proof of Barker's recurrence

A progression in a line of the grid is given by a direction b, a line y, a start x and a step d >= 1.
A set of four points contains at most two of them, and two different ones only if they lie on one
line in one of six relative positions. With L m n the number of (x,d), d >= 1, x + m d < n, this gives

  a(n) = C(n^2,4) - 2 n (L 2 n (n^2 - 3) - L 3 n - 2 L 4 n).

Since L m (n+m) = L m n + n, the recurrence is a polynomial identity.
-/

namespace OMA.P_oeis_a296998_c2

open Finset OMA.S_oeis_a296998_c2
open scoped Classical

/-! ### Counting (x,d) -/

def A (m n : ℕ) : Finset (ℕ × ℕ) :=
  (range n ×ˢ range (n + 1)).filter fun p => 1 ≤ p.2 ∧ p.1 + m * p.2 < n

def L (m n : ℕ) : ℕ := (A m n).card

lemma mem_A {m n : ℕ} (hm : 1 ≤ m) (x d : ℕ) : (x, d) ∈ A m n ↔ 1 ≤ d ∧ x + m * d < n := by
  unfold A
  simp only [mem_filter, mem_product, mem_range]
  constructor
  · exact fun h => h.2
  · intro h
    have : d ≤ m * d := Nat.le_mul_of_pos_left d hm
    exact ⟨⟨by omega, by omega⟩, h⟩

lemma L_step (m n : ℕ) (hm : 1 ≤ m) : L m (n + m) = L m n + n := by
  unfold L
  have h1 : A m (n + m) = (A m n).image (fun p => (p.1, p.2 + 1)) ∪
      (range n).image (fun x => (x, 1)) := by
    ext ⟨x, d⟩
    rw [mem_A hm, mem_union, mem_image, mem_image]
    constructor
    · rintro ⟨h1, h2⟩
      rcases Nat.eq_or_lt_of_le h1 with h | h
      · right
        subst h
        exact ⟨x, mem_range.2 (by omega), rfl⟩
      · left
        obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ d from h)
        refine ⟨(x, e + 1), (mem_A hm _ _).2 ⟨by omega, ?_⟩, rfl⟩
        have : m * (e + 2) = m * (e + 1) + m := by ring
        omega
    · rintro (⟨⟨x', d'⟩, h, e⟩ | ⟨x', h, e⟩)
      · rw [mem_A hm] at h
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        have : m * (d' + 1) = m * d' + m := by ring
        omega
      · simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        have := mem_range.1 h
        omega
  rw [h1, card_union_of_disjoint, card_image_of_injective, card_image_of_injective, card_range]
  · intro x y h; simpa using h
  · rintro ⟨x, d⟩ ⟨x', d'⟩ h; simpa using h
  · rw [disjoint_left]
    intro p hp hq
    obtain ⟨⟨x, d⟩, h, rfl⟩ := mem_image.1 hp
    obtain ⟨y, _, e⟩ := mem_image.1 hq
    rw [mem_A hm] at h
    simp only [Prod.mk.injEq] at e
    omega

/-! ### Progressions -/

/-- direction, line, start, step -/
abbrev T := Bool × ℕ × ℕ × ℕ

def P (b : Bool) (y x : ℕ) : ℕ × ℕ := if b then (x, y) else (y, x)

lemma P_inj {b : Bool} {y x x' : ℕ} : P b y x = P b y x' ↔ x = x' := by
  cases b <;> simp [P]

def pts (t : T) : Finset (ℕ × ℕ) :=
  {P t.1 t.2.1 t.2.2.1, P t.1 t.2.1 (t.2.2.1 + t.2.2.2), P t.1 t.2.1 (t.2.2.1 + 2 * t.2.2.2)}

def I (m n : ℕ) : Finset T := univ ×ˢ (range n ×ˢ A m n)

lemma mem_I {m n : ℕ} (hm : 1 ≤ m) (b : Bool) (y x d : ℕ) :
    (b, y, x, d) ∈ I m n ↔ y < n ∧ 1 ≤ d ∧ x + m * d < n := by
  unfold I
  rw [mem_product, mem_product, mem_A hm]
  simp

lemma card_I (m n : ℕ) : (I m n).card = 2 * (n * L m n) := by
  unfold I L
  rw [card_product, card_product, card_range]
  rfl

def grid (n : ℕ) : Finset (ℕ × ℕ) := range n ×ˢ range n

def S4 (n : ℕ) : Finset (Finset (ℕ × ℕ)) := (grid n).powersetCard 4

lemma pts_sub {n : ℕ} {t : T} (h : t ∈ I 2 n) : pts t ⊆ grid n := by
  obtain ⟨b, y, x, d⟩ := t
  rw [mem_I (by norm_num)] at h
  intro p hp
  simp only [pts, mem_insert, mem_singleton] at hp
  rcases hp with rfl | rfl | rfl <;> cases b <;> simp [P, grid] <;> omega

lemma card_pts {n : ℕ} {t : T} (h : t ∈ I 2 n) : (pts t).card = 3 := by
  obtain ⟨b, y, x, d⟩ := t
  rw [mem_I (by norm_num)] at h
  unfold pts
  rw [card_eq_three]
  refine ⟨_, _, _, ?_, ?_, ?_, rfl⟩ <;> rw [Ne, P_inj] <;> simp only <;> omega

/-- the progressions inside `s` -/
def N (n : ℕ) (s : Finset (ℕ × ℕ)) : Finset T := (I 2 n).filter fun t => pts t ⊆ s

lemma card_over {g t : Finset (ℕ × ℕ)} (ht : t ⊆ g) (h3 : t.card = 3) :
    ((g.powersetCard 4).filter fun s => t ⊆ s).card = g.card - 3 := by
  have : (g.powersetCard 4).filter (fun s => t ⊆ s) = (g \ t).image (fun w => insert w t) := by
    ext s
    simp only [mem_filter, mem_powersetCard, mem_image, mem_sdiff]
    constructor
    · rintro ⟨⟨h1, h2⟩, h⟩
      have hc : (s \ t).card = 1 := by rw [card_sdiff_of_subset h]; omega
      obtain ⟨w, hw⟩ := card_eq_one.1 hc
      have hw' : w ∈ s \ t := by rw [hw]; exact mem_singleton_self w
      refine ⟨w, ⟨h1 (mem_sdiff.1 hw').1, (mem_sdiff.1 hw').2⟩, ?_⟩
      rw [insert_eq, ← hw, sdiff_union_of_subset h]
    · rintro ⟨w, ⟨h1, h2⟩, rfl⟩
      refine ⟨⟨insert_subset h1 ht, ?_⟩, subset_insert _ _⟩
      rw [card_insert_of_notMem h2, h3]
  rw [this, card_image_of_injOn, card_sdiff_of_subset ht, h3]
  intro w hw w' hw' e
  have h1 : w ∈ insert w' t := by
    have : w ∈ insert w t := mem_insert_self _ _
    simpa only [e] using this
  rcases mem_insert.1 h1 with h | h
  · exact h
  · exact absurd h (mem_sdiff.1 hw).2

lemma sum_N (n : ℕ) : ∑ s ∈ S4 n, (N n s).card = 2 * (n * L 2 n) * (n ^ 2 - 3) := by
  have h1 : ∑ s ∈ S4 n, (N n s).card =
      ∑ t ∈ I 2 n, ((S4 n).filter fun s => pts t ⊆ s).card := by
    unfold N
    simp only [card_filter]
    exact sum_comm
  rw [h1, sum_congr rfl fun t ht => (show ((S4 n).filter fun s => pts t ⊆ s).card = (grid n).card - 3
    from card_over (pts_sub ht) (card_pts ht)), sum_const, card_I,
    smul_eq_mul]
  congr 2
  simp [grid, sq]

/-- the six relative positions of two progressions with two common points -/
def Rel (i : Fin 6) (t u : T) : Prop :=
  t.1 = u.1 ∧ t.2.1 = u.2.1 ∧
  match i with
  | 0 => u.2.2.1 = t.2.2.1 + t.2.2.2 ∧ u.2.2.2 = t.2.2.2
  | 1 => t.2.2.1 = u.2.2.1 + u.2.2.2 ∧ t.2.2.2 = u.2.2.2
  | 2 => u.2.2.1 = t.2.2.1 ∧ u.2.2.2 = 2 * t.2.2.2
  | 3 => t.2.2.1 = u.2.2.1 ∧ t.2.2.2 = 2 * u.2.2.2
  | 4 => t.2.2.1 = u.2.2.1 + 2 * t.2.2.2 ∧ u.2.2.2 = 2 * t.2.2.2
  | 5 => u.2.2.1 = t.2.2.1 + 2 * u.2.2.2 ∧ t.2.2.2 = 2 * u.2.2.2

lemma mem_pts {t : T} {g : ℕ × ℕ} (h : g ∈ pts t) :
    ∃ u, g = P t.1 t.2.1 u ∧ (u = t.2.2.1 ∨ u = t.2.2.1 + t.2.2.2 ∨ u = t.2.2.1 + 2 * t.2.2.2) := by
  simp only [pts, mem_insert, mem_singleton] at h
  rcases h with h | h | h
  · exact ⟨_, h, Or.inl rfl⟩
  · exact ⟨_, h, Or.inr (Or.inl rfl)⟩
  · exact ⟨_, h, Or.inr (Or.inr rfl)⟩

set_option maxHeartbeats 4000000 in
-- 81 small linear systems
lemma key_arith {x d x' d' g k : ℕ} (hd : 1 ≤ d) (hd' : 1 ≤ d')
    (cg1 : g = x ∨ g = x + d ∨ g = x + 2 * d) (cg2 : g = x' ∨ g = x' + d' ∨ g = x' + 2 * d')
    (ck1 : k = x ∨ k = x + d ∨ k = x + 2 * d) (ck2 : k = x' ∨ k = x' + d' ∨ k = x' + 2 * d')
    (hgk : g ≠ k) (hne : ¬ (x = x' ∧ d = d')) :
    (x' = x + d ∧ d' = d) ∨ (x = x' + d' ∧ d = d') ∨ (x' = x ∧ d' = 2 * d) ∨
      (x = x' ∧ d = 2 * d') ∨ (x = x' + 2 * d ∧ d' = 2 * d) ∨ (x' = x + 2 * d' ∧ d = 2 * d') := by
  rcases cg1 with c | c | c <;> rcases cg2 with c' | c' | c' <;>
    rcases ck1 with k | k | k <;> rcases ck2 with k' | k' | k' <;> omega

lemma rel_of {n : ℕ} {t u : T} (ht : t ∈ I 2 n) (hu : u ∈ I 2 n) (hne : t ≠ u)
    {s : Finset (ℕ × ℕ)} (hs : s.card = 4) (h1 : pts t ⊆ s) (h2 : pts u ⊆ s) :
    ∃ i, Rel i t u := by
  have hi : 1 < (pts t ∩ pts u).card := by
    have a := card_union_add_card_inter (pts t) (pts u)
    have b := card_le_card (union_subset h1 h2)
    rw [card_pts ht, card_pts hu] at a
    omega
  obtain ⟨g, hg, h, hh, hgh⟩ := one_lt_card.1 hi
  obtain ⟨g1, eg1, cg1⟩ := mem_pts (mem_inter.1 hg).1
  obtain ⟨g2, eg2, cg2⟩ := mem_pts (mem_inter.1 hg).2
  obtain ⟨k1, ek1, ck1⟩ := mem_pts (mem_inter.1 hh).1
  obtain ⟨k2, ek2, ck2⟩ := mem_pts (mem_inter.1 hh).2
  obtain ⟨b, y, x, d⟩ := t
  obtain ⟨b', y', x', d'⟩ := u
  rw [mem_I (by norm_num)] at ht hu
  have e1 := eg1.symm.trans eg2
  have e2 := ek1.symm.trans ek2
  have e3 : g1 ≠ k1 := by
    rintro rfl
    exact hgh (eg1.trans ek1.symm)
  simp only at cg1 cg2 ck1 ck2 e1 e2
  have hb : b = b' := by
    cases b <;> cases b' <;> simp only [P, Prod.mk.injEq, if_true, Bool.false_eq_true, if_false] at e1 e2 <;>
      first | rfl | (exfalso; omega)
  subst hb
  have hy : y = y' ∧ g1 = g2 ∧ k1 = k2 := by
    cases b <;> simp only [P, Prod.mk.injEq, if_true, Bool.false_eq_true, if_false] at e1 e2 <;> omega
  obtain ⟨rfl, rfl, rfl⟩ := hy
  have hxd : ¬ (x = x' ∧ d = d') := by
    rintro ⟨rfl, rfl⟩; exact hne rfl
  have key : (x' = x + d ∧ d' = d) ∨ (x = x' + d' ∧ d = d') ∨ (x' = x ∧ d' = 2 * d) ∨
      (x = x' ∧ d = 2 * d') ∨ (x = x' + 2 * d ∧ d' = 2 * d) ∨ (x' = x + 2 * d' ∧ d = 2 * d') := by
    exact key_arith ht.2.1 hu.2.1 cg1 cg2 ck1 ck2 e3 hxd
  rcases key with k | k | k | k | k | k
  · exact ⟨0, rfl, rfl, k⟩
  · exact ⟨1, rfl, rfl, k⟩
  · exact ⟨2, rfl, rfl, k⟩
  · exact ⟨3, rfl, rfl, k⟩
  · exact ⟨4, rfl, rfl, k⟩
  · exact ⟨5, rfl, rfl, k⟩

/-- the point that `u` adds to `t` -/
lemma extra {n : ℕ} {t u : T} (ht : t ∈ I 2 n) (hu : u ∈ I 2 n) {i : Fin 6} (h : Rel i t u) :
    ∃ v, P t.1 t.2.1 v ∈ pts u ∧
      v ≠ t.2.2.1 ∧ v ≠ t.2.2.1 + t.2.2.2 ∧ v ≠ t.2.2.1 + 2 * t.2.2.2 ∧
      pts u ⊆ insert (P t.1 t.2.1 v) (pts t) ∧
      ((v = t.2.2.1 + 3 * t.2.2.2 ∧ u.2.2.1 = t.2.2.1 + t.2.2.2 ∧ u.2.2.2 = t.2.2.2) ∨
       (v + t.2.2.2 = t.2.2.1 ∧ u.2.2.1 = v ∧ u.2.2.2 = t.2.2.2) ∨
       (v = t.2.2.1 + 4 * t.2.2.2 ∧ u.2.2.1 = t.2.2.1 ∧ u.2.2.2 = 2 * t.2.2.2) ∨
       (2 * v = 2 * t.2.2.1 + t.2.2.2 ∧ u.2.2.1 = t.2.2.1 ∧ 2 * u.2.2.2 = t.2.2.2) ∨
       (v + 2 * t.2.2.2 = t.2.2.1 ∧ u.2.2.1 = v ∧ u.2.2.2 = 2 * t.2.2.2) ∨
       (2 * v = 2 * t.2.2.1 + 3 * t.2.2.2 ∧ u.2.2.1 = t.2.2.1 + t.2.2.2 ∧
          2 * u.2.2.2 = t.2.2.2)) := by
  obtain ⟨b, y, x, d⟩ := t
  obtain ⟨b', y', x', d'⟩ := u
  rw [mem_I (by norm_num)] at ht hu
  obtain ⟨h1, h2, h3⟩ := h
  simp only at h1 h2
  subst h1 h2
  have sub : ∀ v, (∀ w, (w = x' ∨ w = x' + d' ∨ w = x' + 2 * d') →
      (w = v ∨ w = x ∨ w = x + d ∨ w = x + 2 * d)) →
      pts (b, y, x', d') ⊆ insert (P b y v) (pts (b, y, x, d)) := by
    intro v hv g hg
    obtain ⟨w, rfl, hw⟩ := mem_pts hg
    simp only [pts, mem_insert, mem_singleton, P_inj]
    exact hv w hw
  dsimp only
  fin_cases i <;> simp only at h3
  · refine ⟨x + 3 * d, ?_, by omega, by omega, by omega, sub (x + 3 * d) (fun w hw => by omega), by omega⟩
    simp only [pts, mem_insert, mem_singleton, P_inj]; omega
  · refine ⟨x', ?_, by omega, by omega, by omega, sub (x') (fun w hw => by omega), by omega⟩
    simp [pts]
  · refine ⟨x + 4 * d, ?_, by omega, by omega, by omega, sub (x + 4 * d) (fun w hw => by omega), by omega⟩
    simp only [pts, mem_insert, mem_singleton, P_inj]; omega
  · refine ⟨x + d', ?_, by omega, by omega, by omega, sub (x + d') (fun w hw => by omega), by omega⟩
    simp only [pts, mem_insert, mem_singleton, P_inj]; omega
  · refine ⟨x', ?_, by omega, by omega, by omega, sub (x') (fun w hw => by omega), by omega⟩
    simp [pts]
  · refine ⟨x + 3 * d', ?_, by omega, by omega, by omega, sub (x + 3 * d') (fun w hw => by omega), by omega⟩
    simp only [pts, mem_insert, mem_singleton, P_inj]; omega

lemma not_mem_pts {t : T} {v : ℕ} (h : v ≠ t.2.2.1 ∧ v ≠ t.2.2.1 + t.2.2.2 ∧
    v ≠ t.2.2.1 + 2 * t.2.2.2) : P t.1 t.2.1 v ∉ pts t := by
  simp only [pts, mem_insert, mem_singleton, P_inj]
  omega

set_option maxHeartbeats 2000000 in
-- 36 pairs of relative positions
lemma N_le (n : ℕ) (s : Finset (ℕ × ℕ)) (hs : s.card = 4) : (N n s).card ≤ 2 := by
  by_contra hc
  obtain ⟨t, u, w, ht, hu, hw, h1, h2, h3⟩ := two_lt_card_iff.1 (not_le.1 hc)
  obtain ⟨ht, ht'⟩ := mem_filter.1 ht
  obtain ⟨hu, hu'⟩ := mem_filter.1 hu
  obtain ⟨hw, hw'⟩ := mem_filter.1 hw
  obtain ⟨i, hi⟩ := rel_of ht hu h1 hs ht' hu'
  obtain ⟨j, hj⟩ := rel_of ht hw h2 hs ht' hw'
  obtain ⟨v, a1, a2, a3, a4, _, a5⟩ := extra ht hu hi
  obtain ⟨v', b1, b2, b3, b4, _, b5⟩ := extra ht hw hj
  have hv : v = v' := by
    by_contra hne
    have n1 := not_mem_pts (t := t) ⟨a2, a3, a4⟩
    have n2 := not_mem_pts (t := t) ⟨b2, b3, b4⟩
    have n3 : P t.1 t.2.1 v ∉ insert (P t.1 t.2.1 v') (pts t) := by
      rw [mem_insert, P_inj]
      rintro (h | h)
      · exact hne h
      · exact n1 h
    have h5 := card_le_card (insert_subset (hu' a1) (insert_subset (hw' b1) ht'))
    rw [card_insert_of_notMem n3, card_insert_of_notMem n2, card_pts ht] at h5
    omega
  subst hv
  apply h3
  obtain ⟨b, y, x, d⟩ := t
  obtain ⟨b', y', x', d'⟩ := u
  obtain ⟨b'', y'', x'', d''⟩ := w
  rw [mem_I (by norm_num)] at ht hu hw
  have q1 := hi.1
  have q2 := hi.2.1
  have q3 := hj.1
  have q4 := hj.2.1
  simp only at q1 q2 q3 q4 a5 b5
  subst q1 q2 q3 q4
  have : x' = x'' ∧ d' = d'' := by omega
  rw [this.1, this.2]

lemma over_pair {n : ℕ} {t u : T} (ht : t ∈ I 2 n) (hu : u ∈ I 2 n) (hne : t ≠ u) :
    ((S4 n).filter fun s => pts t ⊆ s ∧ pts u ⊆ s).card = if ∃ i, Rel i t u then 1 else 0 := by
  split_ifs with h
  · obtain ⟨i, hi⟩ := h
    obtain ⟨v, a1, a2, a3, a4, a5, _⟩ := extra ht hu hi
    have n1 := not_mem_pts (t := t) ⟨a2, a3, a4⟩
    rw [card_eq_one]
    refine ⟨insert (P t.1 t.2.1 v) (pts t), ?_⟩
    have hc : (insert (P t.1 t.2.1 v) (pts t)).card = 4 := by
      rw [card_insert_of_notMem n1, card_pts ht]
    ext s
    simp only [S4, mem_filter, mem_powersetCard, mem_singleton]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact (eq_of_subset_of_card_le (insert_subset (h4 a1) h3) (by rw [h2, hc])).symm
    · rintro rfl
      exact ⟨⟨insert_subset (pts_sub hu a1) (pts_sub ht), hc⟩, subset_insert _ _, a5⟩
  · rw [card_eq_zero, filter_eq_empty_iff]
    rintro s hs ⟨h1, h2⟩
    exact h (rel_of ht hu hne (mem_powersetCard.1 hs).2 h1 h2)

lemma rel_ne {n : ℕ} {t u : T} (ht : t ∈ I 2 n) (hu : u ∈ I 2 n) {i : Fin 6} (h : Rel i t u) :
    t ≠ u := by
  rintro rfl
  obtain ⟨b, y, x, d⟩ := t
  rw [mem_I (by norm_num)] at ht
  have := h.2.2
  fin_cases i <;> simp only at this <;> omega

lemma rel_unique {n : ℕ} {t u : T} (ht : t ∈ I 2 n) (hu : u ∈ I 2 n) {i j : Fin 6}
    (h : Rel i t u) (h' : Rel j t u) : i = j := by
  obtain ⟨b, y, x, d⟩ := t
  obtain ⟨b', y', x', d'⟩ := u
  rw [mem_I (by norm_num)] at ht hu
  have h1 := h.2.2
  have h2 := h'.2.2
  clear h h'
  fin_cases i <;> fin_cases j <;> simp only at h1 h2 <;> first | rfl | (exfalso; omega)

noncomputable def W (n : ℕ) (i : Fin 6) : Finset (T × T) := (I 2 n ×ˢ I 2 n).filter fun q => Rel i q.1 q.2

def mk1 (i : Fin 6) (t : T) : T × T :=
  match i with
  | 0 => (t, (t.1, t.2.1, t.2.2.1 + t.2.2.2, t.2.2.2))
  | 1 => ((t.1, t.2.1, t.2.2.1 + t.2.2.2, t.2.2.2), t)
  | 2 => (t, (t.1, t.2.1, t.2.2.1, 2 * t.2.2.2))
  | 3 => ((t.1, t.2.1, t.2.2.1, 2 * t.2.2.2), t)
  | 4 => ((t.1, t.2.1, t.2.2.1 + 2 * t.2.2.2, t.2.2.2), (t.1, t.2.1, t.2.2.1, 2 * t.2.2.2))
  | 5 => ((t.1, t.2.1, t.2.2.1, 2 * t.2.2.2), (t.1, t.2.1, t.2.2.1 + 2 * t.2.2.2, t.2.2.2))

def wd (i : Fin 6) : ℕ := match i with
  | 0 => 3
  | 1 => 3
  | _ => 4

lemma card_W (n : ℕ) (i : Fin 6) : (W n i).card = 2 * (n * L (wd i) n) := by
  rw [← card_I]
  symm
  refine card_bij (fun t _ => mk1 i t) ?_ ?_ ?_
  · rintro ⟨b, y, x, d⟩ ht
    refine mem_filter.2 ?_
    fin_cases i
    · have h := (mem_I (m := 3) (by norm_num) _ _ _ _).1 ht
      refine ⟨mem_product.2 ⟨(mem_I (by norm_num) b y (x) (d)).2 (by omega),
        (mem_I (by norm_num) b y (x + d) (d)).2 (by omega)⟩, rfl, rfl, ?_⟩
      show x + d = x + d ∧ d = d
      omega
    · have h := (mem_I (m := 3) (by norm_num) _ _ _ _).1 ht
      refine ⟨mem_product.2 ⟨(mem_I (by norm_num) b y (x + d) (d)).2 (by omega),
        (mem_I (by norm_num) b y (x) (d)).2 (by omega)⟩, rfl, rfl, ?_⟩
      show x + d = x + d ∧ d = d
      omega
    · have h := (mem_I (m := 4) (by norm_num) _ _ _ _).1 ht
      refine ⟨mem_product.2 ⟨(mem_I (by norm_num) b y (x) (d)).2 (by omega),
        (mem_I (by norm_num) b y (x) (2 * d)).2 (by omega)⟩, rfl, rfl, ?_⟩
      show x = x ∧ 2 * d = 2 * (d)
      omega
    · have h := (mem_I (m := 4) (by norm_num) _ _ _ _).1 ht
      refine ⟨mem_product.2 ⟨(mem_I (by norm_num) b y (x) (2 * d)).2 (by omega),
        (mem_I (by norm_num) b y (x) (d)).2 (by omega)⟩, rfl, rfl, ?_⟩
      show x = x ∧ 2 * d = 2 * (d)
      omega
    · have h := (mem_I (m := 4) (by norm_num) _ _ _ _).1 ht
      refine ⟨mem_product.2 ⟨(mem_I (by norm_num) b y (x + 2 * d) (d)).2 (by omega),
        (mem_I (by norm_num) b y (x) (2 * d)).2 (by omega)⟩, rfl, rfl, ?_⟩
      show x + 2 * d = x + 2 * (d) ∧ 2 * d = 2 * (d)
      omega
    · have h := (mem_I (m := 4) (by norm_num) _ _ _ _).1 ht
      refine ⟨mem_product.2 ⟨(mem_I (by norm_num) b y (x) (2 * d)).2 (by omega),
        (mem_I (by norm_num) b y (x + 2 * d) (d)).2 (by omega)⟩, rfl, rfl, ?_⟩
      show x + 2 * d = x + 2 * (d) ∧ 2 * d = 2 * (d)
      omega
  · rintro ⟨b, y, x, d⟩ _ ⟨b', y', x', d'⟩ _ h
    fin_cases i
    · have h' : ((b, y, x, d), (b, y, x + d, d)) =
          ((b', y', x', d'), (b', y', x' + d', d')) := h
      simp only [Prod.mk.injEq] at h' ⊢
      obtain ⟨⟨h1, h2, h3, h4⟩, _, _, h5, h6⟩ := h'
      exact ⟨h1, h2, by omega, by omega⟩
    · have h' : ((b, y, x + d, d), (b, y, x, d)) =
          ((b', y', x' + d', d'), (b', y', x', d')) := h
      simp only [Prod.mk.injEq] at h' ⊢
      obtain ⟨⟨h1, h2, h3, h4⟩, _, _, h5, h6⟩ := h'
      exact ⟨h1, h2, by omega, by omega⟩
    · have h' : ((b, y, x, d), (b, y, x, 2 * d)) =
          ((b', y', x', d'), (b', y', x', 2 * d')) := h
      simp only [Prod.mk.injEq] at h' ⊢
      obtain ⟨⟨h1, h2, h3, h4⟩, _, _, h5, h6⟩ := h'
      exact ⟨h1, h2, by omega, by omega⟩
    · have h' : ((b, y, x, 2 * d), (b, y, x, d)) =
          ((b', y', x', 2 * d'), (b', y', x', d')) := h
      simp only [Prod.mk.injEq] at h' ⊢
      obtain ⟨⟨h1, h2, h3, h4⟩, _, _, h5, h6⟩ := h'
      exact ⟨h1, h2, by omega, by omega⟩
    · have h' : ((b, y, x + 2 * d, d), (b, y, x, 2 * d)) =
          ((b', y', x' + 2 * d', d'), (b', y', x', 2 * d')) := h
      simp only [Prod.mk.injEq] at h' ⊢
      obtain ⟨⟨h1, h2, h3, h4⟩, _, _, h5, h6⟩ := h'
      exact ⟨h1, h2, by omega, by omega⟩
    · have h' : ((b, y, x, 2 * d), (b, y, x + 2 * d, d)) =
          ((b', y', x', 2 * d'), (b', y', x' + 2 * d', d')) := h
      simp only [Prod.mk.injEq] at h' ⊢
      obtain ⟨⟨h1, h2, h3, h4⟩, _, _, h5, h6⟩ := h'
      exact ⟨h1, h2, by omega, by omega⟩
  · rintro ⟨⟨b, y, x, d⟩, ⟨b', y', x', d'⟩⟩ h
    unfold W at h
    rw [mem_filter, mem_product] at h
    obtain ⟨⟨h1, h2⟩, h3, h4, h5⟩ := h
    simp only at h1 h2 h3 h4
    subst h3 h4
    rw [mem_I (by norm_num)] at h1 h2
    fin_cases i <;> simp only at h5 <;> obtain ⟨h5, h6⟩ := h5
    · refine ⟨(b, y, x, d), (mem_I (m := 3) (by norm_num) _ _ _ _).2 (by omega), ?_⟩
      show ((b, y, x, d), (b, y, x + d, d)) = ((b, y, x, d), (b, y, x', d'))
      simp only [Prod.mk.injEq, true_and, and_true]
      omega
    · refine ⟨(b, y, x', d'), (mem_I (m := 3) (by norm_num) _ _ _ _).2 (by omega), ?_⟩
      show ((b, y, x' + d', d'), (b, y, x', d')) = ((b, y, x, d), (b, y, x', d'))
      simp only [Prod.mk.injEq, true_and, and_true]
      omega
    · refine ⟨(b, y, x, d), (mem_I (m := 4) (by norm_num) _ _ _ _).2 (by omega), ?_⟩
      show ((b, y, x, d), (b, y, x, 2 * d)) = ((b, y, x, d), (b, y, x', d'))
      simp only [Prod.mk.injEq, true_and, and_true]
      omega
    · refine ⟨(b, y, x', d'), (mem_I (m := 4) (by norm_num) _ _ _ _).2 (by omega), ?_⟩
      show ((b, y, x', 2 * d'), (b, y, x', d')) = ((b, y, x, d), (b, y, x', d'))
      simp only [Prod.mk.injEq, true_and, and_true]
      omega
    · refine ⟨(b, y, x', d), (mem_I (m := 4) (by norm_num) _ _ _ _).2 (by omega), ?_⟩
      show ((b, y, x' + 2 * d, d), (b, y, x', 2 * d)) = ((b, y, x, d), (b, y, x', d'))
      simp only [Prod.mk.injEq, true_and, and_true]
      omega
    · refine ⟨(b, y, x, d'), (mem_I (m := 4) (by norm_num) _ _ _ _).2 (by omega), ?_⟩
      show ((b, y, x, 2 * d'), (b, y, x + 2 * d', d')) = ((b, y, x, d), (b, y, x', d'))
      simp only [Prod.mk.injEq, true_and, and_true]
      omega

lemma sum_pairs (n : ℕ) : ∑ s ∈ S4 n, (N n s).offDiag.card = 4 * n * L 3 n + 8 * n * L 4 n := by
  have h1 : ∀ s, (N n s).offDiag = (I 2 n).offDiag.filter fun q => pts q.1 ⊆ s ∧ pts q.2 ⊆ s := by
    intro s
    ext q
    simp only [N, mem_offDiag, mem_filter]
    tauto
  have h2 : ∑ s ∈ S4 n, (N n s).offDiag.card =
      ∑ q ∈ (I 2 n).offDiag, ((S4 n).filter fun s => pts q.1 ⊆ s ∧ pts q.2 ⊆ s).card := by
    simp only [h1, card_filter]
    exact sum_comm
  have h3 : ∑ q ∈ (I 2 n).offDiag, ((S4 n).filter fun s => pts q.1 ⊆ s ∧ pts q.2 ⊆ s).card =
      ((I 2 n).offDiag.filter fun q => ∃ i, Rel i q.1 q.2).card := by
    rw [card_filter]
    refine sum_congr rfl fun q hq => ?_
    obtain ⟨a, b, c⟩ := mem_offDiag.1 hq
    exact over_pair a b c
  have h4 : (I 2 n).offDiag.filter (fun q => ∃ i, Rel i q.1 q.2) = univ.biUnion (W n) := by
    ext q
    simp only [W, mem_filter, mem_offDiag, mem_biUnion, mem_univ, true_and, mem_product]
    constructor
    · rintro ⟨⟨a, b, _⟩, i, hi⟩; exact ⟨i, ⟨a, b⟩, hi⟩
    · rintro ⟨i, ⟨a, b⟩, hi⟩; exact ⟨⟨a, b, rel_ne a b hi⟩, i, hi⟩
  rw [h2, h3, h4, card_biUnion]
  · simp only [card_W, Fin.sum_univ_six, wd]
    ring
  · intro i _ j _ hij
    rw [Function.onFun, disjoint_left]
    intro q hq hq'
    obtain ⟨a, b⟩ := mem_filter.1 hq
    exact hij (rel_unique (mem_product.1 a).1 (mem_product.1 a).2 b (mem_filter.1 hq').2)

/-! ### The count -/

def emb (n : ℕ) : Grid n ↪ ℕ × ℕ :=
  ⟨fun p => (p.1, p.2), fun p q h => by
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)⟩

lemma map_univ' (n : ℕ) : (univ : Finset (Grid n)).map (emb n) = grid n := by
  ext ⟨x, y⟩
  simp only [mem_map, mem_univ, true_and, grid, mem_product, mem_range]
  constructor
  · rintro ⟨p, h⟩
    have h' : ((p.1 : ℕ), (p.2 : ℕ)) = (x, y) := h
    simp only [Prod.mk.injEq] at h'
    have := p.1.2
    have := p.2.2
    omega
  · rintro ⟨h1, h2⟩
    exact ⟨(⟨x, h1⟩, ⟨y, h2⟩), rfl⟩

lemma bad_iff (n : ℕ) (s : Finset (Grid n)) :
    (∃ p ∈ s, ∃ q ∈ s, ∃ r ∈ s, badTriple n p q r) ↔ (N n (s.map (emb n))).Nonempty := by
  constructor
  · rintro ⟨p, hp, q, hq, r, hr, h⟩
    have hp' : ((p.1 : ℕ), (p.2 : ℕ)) ∈ s.map (emb n) := mem_map_of_mem (emb n) hp
    have hq' : ((q.1 : ℕ), (q.2 : ℕ)) ∈ s.map (emb n) := mem_map_of_mem (emb n) hq
    have hr' : ((r.1 : ℕ), (r.2 : ℕ)) ∈ s.map (emb n) := mem_map_of_mem (emb n) hr
    obtain ⟨⟨p1, hp1⟩, ⟨p2, hp2⟩⟩ := p
    obtain ⟨⟨q1, hq1⟩, ⟨q2, hq2⟩⟩ := q
    obtain ⟨⟨r1, hr1⟩, ⟨r2, hr2⟩⟩ := r
    simp only [badTriple, Ne, Prod.mk.injEq, Fin.mk.injEq] at h
    simp only at hp' hq' hr'
    have mk : ∀ b y x d, y < n → 1 ≤ d → x + 2 * d < n → P b y x ∈ s.map (emb n) →
        P b y (x + d) ∈ s.map (emb n) → P b y (x + 2 * d) ∈ s.map (emb n) →
        (N n (s.map (emb n))).Nonempty := by
      intro b y x d h1 h2 h3 h4 h5 h6
      refine ⟨(b, y, x, d), mem_filter.2 ⟨(mem_I (by norm_num) _ _ _ _).2 ⟨h1, h2, h3⟩, ?_⟩⟩
      intro g hg
      simp only [pts, mem_insert, mem_singleton] at hg
      rcases hg with rfl | rfl | rfl <;> assumption
    rcases h with ⟨h1, h2, h3, h4, h5, h6⟩ | ⟨h1, h2, h3, h4, h5, h6⟩
    · subst h4 h5
      rcases Nat.lt_or_ge p1 q1 with h | h
      · refine mk true p2 p1 (q1 - p1) hp2 (by omega) (by omega) hp' ?_ ?_
        · rw [show p1 + (q1 - p1) = q1 by omega]; exact hq'
        · rw [show p1 + 2 * (q1 - p1) = r1 by omega]; exact hr'
      · have : p1 ≠ q1 := by tauto
        refine mk true p2 r1 (p1 - q1) hp2 (by omega) (by omega) hr' ?_ ?_
        · rw [show r1 + (p1 - q1) = q1 by omega]; exact hq'
        · rw [show r1 + 2 * (p1 - q1) = p1 by omega]; exact hp'
    · subst h4 h5
      rcases Nat.lt_or_ge p2 q2 with h | h
      · refine mk false p1 p2 (q2 - p2) hp1 (by omega) (by omega) hp' ?_ ?_
        · rw [show p2 + (q2 - p2) = q2 by omega]; exact hq'
        · rw [show p2 + 2 * (q2 - p2) = r2 by omega]; exact hr'
      · have : p2 ≠ q2 := by tauto
        refine mk false p1 r2 (p2 - q2) hp1 (by omega) (by omega) hr' ?_ ?_
        · rw [show r2 + (p2 - q2) = q2 by omega]; exact hq'
        · rw [show r2 + 2 * (p2 - q2) = p2 by omega]; exact hp'
  · rintro ⟨⟨b, y, x, d⟩, h⟩
    obtain ⟨h1, h2⟩ := mem_filter.1 h
    rw [mem_I (by norm_num)] at h1
    obtain ⟨p, hp, ep⟩ := mem_map.1 (h2 (show P b y x ∈ _ by simp [pts]))
    obtain ⟨q, hq, eq⟩ := mem_map.1 (h2 (show P b y (x + d) ∈ _ by simp [pts]))
    obtain ⟨r, hr, er⟩ := mem_map.1 (h2 (show P b y (x + 2 * d) ∈ _ by simp [pts]))
    refine ⟨p, hp, q, hq, r, hr, ?_⟩
    obtain ⟨⟨p1, hp1⟩, ⟨p2, hp2⟩⟩ := p
    obtain ⟨⟨q1, hq1⟩, ⟨q2, hq2⟩⟩ := q
    obtain ⟨⟨r1, hr1⟩, ⟨r2, hr2⟩⟩ := r
    change (p1, p2) = _ at ep
    change (q1, q2) = _ at eq
    change (r1, r2) = _ at er
    simp only [badTriple, Ne, Prod.mk.injEq, Fin.mk.injEq]
    cases b <;> simp only [P, Prod.mk.injEq, if_true, Bool.false_eq_true, if_false] at ep eq er
    · right; omega
    · left; omega

lemma good_count (n : ℕ) :
    a296998 n = ((S4 n).filter fun s => ¬ (N n s).Nonempty).card := by
  unfold a296998 subsets
  refine card_bij (fun s _ => s.map (emb n)) ?_ ?_ ?_
  · intro s hs
    obtain ⟨_, h1, h2⟩ := mem_filter.1 hs
    refine mem_filter.2 ⟨mem_powersetCard.2 ⟨?_, by rw [card_map, h1]⟩, ?_⟩
    · rw [← map_univ']; exact map_subset_map.2 (subset_univ _)
    · rw [← bad_iff]
      rintro ⟨p, hp, q, hq, r, hr, h⟩
      exact h2 p hp q hq r hr h
  · intro s _ t _ h
    exact map_injective _ h
  · intro s hs
    obtain ⟨h1, h2⟩ := mem_filter.1 hs
    obtain ⟨h3, h4⟩ := mem_powersetCard.1 h1
    rw [← map_univ'] at h3
    obtain ⟨u, _, rfl⟩ := subset_map_iff.1 h3
    refine ⟨u, mem_filter.2 ⟨mem_powerset.2 (subset_univ _), ?_, ?_⟩, rfl⟩
    · rw [card_map] at h4; exact h4
    · intro p hp q hq r hr h
      exact h2 ((bad_iff n u).1 ⟨p, hp, q, hq, r, hr, h⟩)

lemma total (n : ℕ) (hn : 1 ≤ n) : (a296998 n : ℚ) = ((n ^ 2).choose 4 : ℚ)
    - 2 * n * (L 2 n * ((n : ℚ) ^ 2 - 3) - L 3 n - 2 * L 4 n) := by
  have h1 : ∀ s ∈ S4 n, (2 : ℚ) * (if ¬ (N n s).Nonempty then 1 else 0) =
      2 - 2 * (N n s).card + (N n s).offDiag.card := by
    intro s hs
    have h := N_le n s (mem_powersetCard.1 hs).2
    rw [offDiag_card]
    by_cases h0 : (N n s).Nonempty
    · have h2 := card_pos.2 h0
      rw [if_neg (not_not.2 h0)]
      interval_cases (N n s).card <;> norm_num
    · rw [if_pos h0, not_nonempty_iff_eq_empty.1 h0]; simp
  have h2 := sum_congr rfl h1
  rw [← mul_sum, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const] at h2
  have h3 : (∑ s ∈ S4 n, (if ¬ (N n s).Nonempty then 1 else 0) : ℚ) = a296998 n := by
    rw [good_count, card_filter]; push_cast; rfl
  have h4 : (∑ s ∈ S4 n, ((N n s).card : ℚ)) = 2 * (n * L 2 n) * ((n : ℚ) ^ 2 - 3) := by
    have := sum_N n
    rcases Nat.eq_or_lt_of_le hn with h1' | h1'
    · subst h1'
      have hL : L 2 1 = 0 := by decide
      rw [hL] at this ⊢
      have h5 : ((∑ s ∈ S4 1, (N 1 s).card : ℕ) : ℚ) = 0 := by rw [this]; simp
      push_cast at h5
      rw [h5]; simp
    have hq : 3 ≤ n ^ 2 := by nlinarith
    have h5 : ((∑ s ∈ S4 n, (N n s).card : ℕ) : ℚ) =
      ((2 * (n * L 2 n) * (n ^ 2 - 3) : ℕ) : ℚ) := by rw [this]
    push_cast [Nat.cast_sub hq] at h5
    exact h5
  have h5 : (∑ s ∈ S4 n, ((N n s).offDiag.card : ℚ)) = 4 * n * L 3 n + 8 * n * L 4 n := by
    exact_mod_cast sum_pairs n
  have h6 : (S4 n).card = (n ^ 2).choose 4 := by
    unfold S4; rw [card_powersetCard]; simp [grid, sq]
  rw [h3, h4, h5, h6, nsmul_eq_mul] at h2
  linear_combination h2 / 2

lemma choose4 (m : ℕ) : (m.choose 4 : ℚ) = m * (m - 1) * (m - 2) * (m - 3) / 24 := by
  have ch : ∀ n k : ℕ, (n.choose (k + 1) : ℚ) * (k + 1) = n.choose k * ((n : ℚ) - k) := by
    intro n k
    have h := Nat.choose_succ_right_eq n k
    rcases Nat.lt_or_ge n k with h1 | h1
    · rw [Nat.choose_eq_zero_of_lt h1, Nat.choose_eq_zero_of_lt (by omega)]; simp
    · rw [← Nat.cast_sub h1]; exact_mod_cast h
  have h1 := ch m 1
  have h2 := ch m 2
  have h3 := ch m 3
  rw [Nat.choose_one_right] at h1
  push_cast at h1 h2 h3
  norm_num at h1 h2 h3
  linear_combination h3 / 4 + h2 * ((m : ℚ) - 3) / 12 + h1 * ((m : ℚ) - 2) * ((m : ℚ) - 3) / 24

end OMA.P_oeis_a296998_c2

open OMA.S_oeis_a296998_c2 OMA.P_oeis_a296998_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a296998_c2.main := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 22 ≤ n by omega)
  rw [show k + 22 - 1 = k + 21 by omega,
    show k + 22 - 2 = k + 20 by omega,
    show k + 22 - 3 = k + 19 by omega,
    show k + 22 - 4 = k + 18 by omega,
    show k + 22 - 5 = k + 17 by omega,
    show k + 22 - 6 = k + 16 by omega,
    show k + 22 - 8 = k + 14 by omega,
    show k + 22 - 9 = k + 13 by omega,
    show k + 22 - 10 = k + 12 by omega,
    show k + 22 - 11 = k + 11 by omega,
    show k + 22 - 12 = k + 10 by omega,
    show k + 22 - 13 = k + 9 by omega,
    show k + 22 - 15 = k + 7 by omega,
    show k + 22 - 16 = k + 6 by omega,
    show k + 22 - 17 = k + 5 by omega,
    show k + 22 - 18 = k + 4 by omega,
    show k + 22 - 19 = k + 3 by omega,
    show k + 22 - 20 = k + 2 by omega,
    show k + 22 - 21 = k + 1 by omega]
  have l2_3 : (L 2 (k + 3) : ℚ) = L 2 (k + 1) + (k + 1) := by
    exact_mod_cast L_step 2 (k + 1) (by norm_num)
  have l2_4 : (L 2 (k + 4) : ℚ) = L 2 (k + 2) + (k + 2) := by
    exact_mod_cast L_step 2 (k + 2) (by norm_num)
  have l2_5 : (L 2 (k + 5) : ℚ) = L 2 (k + 3) + (k + 3) := by
    exact_mod_cast L_step 2 (k + 3) (by norm_num)
  have l2_6 : (L 2 (k + 6) : ℚ) = L 2 (k + 4) + (k + 4) := by
    exact_mod_cast L_step 2 (k + 4) (by norm_num)
  have l2_7 : (L 2 (k + 7) : ℚ) = L 2 (k + 5) + (k + 5) := by
    exact_mod_cast L_step 2 (k + 5) (by norm_num)
  have l2_8 : (L 2 (k + 8) : ℚ) = L 2 (k + 6) + (k + 6) := by
    exact_mod_cast L_step 2 (k + 6) (by norm_num)
  have l2_9 : (L 2 (k + 9) : ℚ) = L 2 (k + 7) + (k + 7) := by
    exact_mod_cast L_step 2 (k + 7) (by norm_num)
  have l2_10 : (L 2 (k + 10) : ℚ) = L 2 (k + 8) + (k + 8) := by
    exact_mod_cast L_step 2 (k + 8) (by norm_num)
  have l2_11 : (L 2 (k + 11) : ℚ) = L 2 (k + 9) + (k + 9) := by
    exact_mod_cast L_step 2 (k + 9) (by norm_num)
  have l2_12 : (L 2 (k + 12) : ℚ) = L 2 (k + 10) + (k + 10) := by
    exact_mod_cast L_step 2 (k + 10) (by norm_num)
  have l2_13 : (L 2 (k + 13) : ℚ) = L 2 (k + 11) + (k + 11) := by
    exact_mod_cast L_step 2 (k + 11) (by norm_num)
  have l2_14 : (L 2 (k + 14) : ℚ) = L 2 (k + 12) + (k + 12) := by
    exact_mod_cast L_step 2 (k + 12) (by norm_num)
  have l2_15 : (L 2 (k + 15) : ℚ) = L 2 (k + 13) + (k + 13) := by
    exact_mod_cast L_step 2 (k + 13) (by norm_num)
  have l2_16 : (L 2 (k + 16) : ℚ) = L 2 (k + 14) + (k + 14) := by
    exact_mod_cast L_step 2 (k + 14) (by norm_num)
  have l2_17 : (L 2 (k + 17) : ℚ) = L 2 (k + 15) + (k + 15) := by
    exact_mod_cast L_step 2 (k + 15) (by norm_num)
  have l2_18 : (L 2 (k + 18) : ℚ) = L 2 (k + 16) + (k + 16) := by
    exact_mod_cast L_step 2 (k + 16) (by norm_num)
  have l2_19 : (L 2 (k + 19) : ℚ) = L 2 (k + 17) + (k + 17) := by
    exact_mod_cast L_step 2 (k + 17) (by norm_num)
  have l2_20 : (L 2 (k + 20) : ℚ) = L 2 (k + 18) + (k + 18) := by
    exact_mod_cast L_step 2 (k + 18) (by norm_num)
  have l2_21 : (L 2 (k + 21) : ℚ) = L 2 (k + 19) + (k + 19) := by
    exact_mod_cast L_step 2 (k + 19) (by norm_num)
  have l2_22 : (L 2 (k + 22) : ℚ) = L 2 (k + 20) + (k + 20) := by
    exact_mod_cast L_step 2 (k + 20) (by norm_num)
  have l3_4 : (L 3 (k + 4) : ℚ) = L 3 (k + 1) + (k + 1) := by
    exact_mod_cast L_step 3 (k + 1) (by norm_num)
  have l3_5 : (L 3 (k + 5) : ℚ) = L 3 (k + 2) + (k + 2) := by
    exact_mod_cast L_step 3 (k + 2) (by norm_num)
  have l3_6 : (L 3 (k + 6) : ℚ) = L 3 (k + 3) + (k + 3) := by
    exact_mod_cast L_step 3 (k + 3) (by norm_num)
  have l3_7 : (L 3 (k + 7) : ℚ) = L 3 (k + 4) + (k + 4) := by
    exact_mod_cast L_step 3 (k + 4) (by norm_num)
  have l3_8 : (L 3 (k + 8) : ℚ) = L 3 (k + 5) + (k + 5) := by
    exact_mod_cast L_step 3 (k + 5) (by norm_num)
  have l3_9 : (L 3 (k + 9) : ℚ) = L 3 (k + 6) + (k + 6) := by
    exact_mod_cast L_step 3 (k + 6) (by norm_num)
  have l3_10 : (L 3 (k + 10) : ℚ) = L 3 (k + 7) + (k + 7) := by
    exact_mod_cast L_step 3 (k + 7) (by norm_num)
  have l3_11 : (L 3 (k + 11) : ℚ) = L 3 (k + 8) + (k + 8) := by
    exact_mod_cast L_step 3 (k + 8) (by norm_num)
  have l3_12 : (L 3 (k + 12) : ℚ) = L 3 (k + 9) + (k + 9) := by
    exact_mod_cast L_step 3 (k + 9) (by norm_num)
  have l3_13 : (L 3 (k + 13) : ℚ) = L 3 (k + 10) + (k + 10) := by
    exact_mod_cast L_step 3 (k + 10) (by norm_num)
  have l3_14 : (L 3 (k + 14) : ℚ) = L 3 (k + 11) + (k + 11) := by
    exact_mod_cast L_step 3 (k + 11) (by norm_num)
  have l3_15 : (L 3 (k + 15) : ℚ) = L 3 (k + 12) + (k + 12) := by
    exact_mod_cast L_step 3 (k + 12) (by norm_num)
  have l3_16 : (L 3 (k + 16) : ℚ) = L 3 (k + 13) + (k + 13) := by
    exact_mod_cast L_step 3 (k + 13) (by norm_num)
  have l3_17 : (L 3 (k + 17) : ℚ) = L 3 (k + 14) + (k + 14) := by
    exact_mod_cast L_step 3 (k + 14) (by norm_num)
  have l3_18 : (L 3 (k + 18) : ℚ) = L 3 (k + 15) + (k + 15) := by
    exact_mod_cast L_step 3 (k + 15) (by norm_num)
  have l3_19 : (L 3 (k + 19) : ℚ) = L 3 (k + 16) + (k + 16) := by
    exact_mod_cast L_step 3 (k + 16) (by norm_num)
  have l3_20 : (L 3 (k + 20) : ℚ) = L 3 (k + 17) + (k + 17) := by
    exact_mod_cast L_step 3 (k + 17) (by norm_num)
  have l3_21 : (L 3 (k + 21) : ℚ) = L 3 (k + 18) + (k + 18) := by
    exact_mod_cast L_step 3 (k + 18) (by norm_num)
  have l3_22 : (L 3 (k + 22) : ℚ) = L 3 (k + 19) + (k + 19) := by
    exact_mod_cast L_step 3 (k + 19) (by norm_num)
  have l4_5 : (L 4 (k + 5) : ℚ) = L 4 (k + 1) + (k + 1) := by
    exact_mod_cast L_step 4 (k + 1) (by norm_num)
  have l4_6 : (L 4 (k + 6) : ℚ) = L 4 (k + 2) + (k + 2) := by
    exact_mod_cast L_step 4 (k + 2) (by norm_num)
  have l4_7 : (L 4 (k + 7) : ℚ) = L 4 (k + 3) + (k + 3) := by
    exact_mod_cast L_step 4 (k + 3) (by norm_num)
  have l4_8 : (L 4 (k + 8) : ℚ) = L 4 (k + 4) + (k + 4) := by
    exact_mod_cast L_step 4 (k + 4) (by norm_num)
  have l4_9 : (L 4 (k + 9) : ℚ) = L 4 (k + 5) + (k + 5) := by
    exact_mod_cast L_step 4 (k + 5) (by norm_num)
  have l4_10 : (L 4 (k + 10) : ℚ) = L 4 (k + 6) + (k + 6) := by
    exact_mod_cast L_step 4 (k + 6) (by norm_num)
  have l4_11 : (L 4 (k + 11) : ℚ) = L 4 (k + 7) + (k + 7) := by
    exact_mod_cast L_step 4 (k + 7) (by norm_num)
  have l4_12 : (L 4 (k + 12) : ℚ) = L 4 (k + 8) + (k + 8) := by
    exact_mod_cast L_step 4 (k + 8) (by norm_num)
  have l4_13 : (L 4 (k + 13) : ℚ) = L 4 (k + 9) + (k + 9) := by
    exact_mod_cast L_step 4 (k + 9) (by norm_num)
  have l4_14 : (L 4 (k + 14) : ℚ) = L 4 (k + 10) + (k + 10) := by
    exact_mod_cast L_step 4 (k + 10) (by norm_num)
  have l4_15 : (L 4 (k + 15) : ℚ) = L 4 (k + 11) + (k + 11) := by
    exact_mod_cast L_step 4 (k + 11) (by norm_num)
  have l4_16 : (L 4 (k + 16) : ℚ) = L 4 (k + 12) + (k + 12) := by
    exact_mod_cast L_step 4 (k + 12) (by norm_num)
  have l4_17 : (L 4 (k + 17) : ℚ) = L 4 (k + 13) + (k + 13) := by
    exact_mod_cast L_step 4 (k + 13) (by norm_num)
  have l4_18 : (L 4 (k + 18) : ℚ) = L 4 (k + 14) + (k + 14) := by
    exact_mod_cast L_step 4 (k + 14) (by norm_num)
  have l4_19 : (L 4 (k + 19) : ℚ) = L 4 (k + 15) + (k + 15) := by
    exact_mod_cast L_step 4 (k + 15) (by norm_num)
  have l4_20 : (L 4 (k + 20) : ℚ) = L 4 (k + 16) + (k + 16) := by
    exact_mod_cast L_step 4 (k + 16) (by norm_num)
  have l4_21 : (L 4 (k + 21) : ℚ) = L 4 (k + 17) + (k + 17) := by
    exact_mod_cast L_step 4 (k + 17) (by norm_num)
  have l4_22 : (L 4 (k + 22) : ℚ) = L 4 (k + 18) + (k + 18) := by
    exact_mod_cast L_step 4 (k + 18) (by norm_num)
  have t22 := total (k + 22) (by omega)
  have t21 := total (k + 21) (by omega)
  have t20 := total (k + 20) (by omega)
  have t19 := total (k + 19) (by omega)
  have t18 := total (k + 18) (by omega)
  have t17 := total (k + 17) (by omega)
  have t16 := total (k + 16) (by omega)
  have t14 := total (k + 14) (by omega)
  have t13 := total (k + 13) (by omega)
  have t12 := total (k + 12) (by omega)
  have t11 := total (k + 11) (by omega)
  have t10 := total (k + 10) (by omega)
  have t9 := total (k + 9) (by omega)
  have t7 := total (k + 7) (by omega)
  have t6 := total (k + 6) (by omega)
  have t5 := total (k + 5) (by omega)
  have t4 := total (k + 4) (by omega)
  have t3 := total (k + 3) (by omega)
  have t1 := total (k + 1) (by omega)
  have t2 := total (k + 2) (by omega)
  rw [← @Int.cast_inj ℚ]
  push_cast
  rw [t22, t21, t20, t19, t18, t17, t16, t14, t13, t12, t11, t10, t9, t7, t6, t5, t4, t3, t2, t1]
  simp only [choose4, l2_22, l2_21, l2_20, l2_19, l2_18, l2_17, l2_16, l2_15, l2_14, l2_13, l2_12, l2_11, l2_10, l2_9, l2_8, l2_7, l2_6, l2_5, l2_4, l2_3, l3_22, l3_21, l3_20, l3_19, l3_18, l3_17, l3_16, l3_15, l3_14, l3_13, l3_12, l3_11, l3_10, l3_9, l3_8, l3_7, l3_6, l3_5, l3_4, l4_22, l4_21, l4_20, l4_19, l4_18, l4_17, l4_16, l4_15, l4_14, l4_13, l4_12, l4_11, l4_10, l4_9, l4_8, l4_7, l4_6, l4_5]
  push_cast
  ring
