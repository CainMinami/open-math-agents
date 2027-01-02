import OMAReductions.R_erdos_132_R1_H2_R1

/-
Step erdos-132.R1.H2.R1.H1: hypothesis H1 of reduction erdos-132.R1.H2.R1.
Credit: @Pampasgras

Every complete grid P i j = o + x i • u + y j • v (i ≤ r, j ≤ s, ⟪u,v⟫ ≥ 0, x and y strictly
increasing) with at least 128 k³ points has at least k rare distances.

Idea. A box is a pair of index intervals [a,b] × [c,e]; its diagonal is dist (P a c) (P b e) and its
defect is a + (r - b) + c + (s - e). Every pair of grid points is at most as long as the diagonal
of the box it spans, and enlarging a box strictly lengthens its diagonal. Growing a box one index
at a time up to the full grid therefore shows that at least defect-many distances of the grid
exceed its diagonal. So a distance d with fewer than k larger distances is only realised by pairs
whose box has defect < k: the indices i, j, i' lie within k of an end of their range, and for fixed
(i, j, i') at most two j' work (a circle meets a line twice). That gives at most 2(2k)³ ordered
pairs, hence multiplicity ≤ 8k³ ≤ |grid|. Finally the grid has at least k distances, so at least
k of them have fewer than k larger ones.
-/

section

open Finset
open scoped Classical InnerProductSpace
open OMA.S_erdos_132 (rareDistances)

namespace OMA.GridPlan

/-- Passing to a larger threshold loses at least that threshold. -/
lemma card_gt_step (S : Finset ℝ) {d d' : ℝ} (h : d < d') (hd' : d' ∈ S) :
    (S.filter (fun e => d' < e)).card + 1 ≤ (S.filter (fun e => d < e)).card :=
  card_lt_card ((ssubset_iff_of_subset (monotone_filter_right _ fun _ _ => h.trans)).2
    ⟨d', mem_filter.2 ⟨hd', h⟩, by simp⟩)

/-- L1. Squared distance between two grid points. -/
lemma grid_dist_sq (o u v : EuclideanSpace ℝ (Fin 2)) (x y : ℕ → ℝ) (i j i' j' : ℕ) :
    dist (o + x i • u + y j • v) (o + x i' • u + y j' • v) ^ 2 =
      (x i' - x i) ^ 2 * ‖u‖ ^ 2 + (y j' - y j) ^ 2 * ‖v‖ ^ 2
        + 2 * ((x i' - x i) * (y j' - y j)) * ⟪u, v⟫_ℝ := by
  rw [dist_eq_norm', show o + x i' • u + y j' • v - (o + x i • u + y j • v)
    = (x i' - x i) • u + (y j' - y j) • v by module, norm_add_sq_real]
  simp [norm_smul, real_inner_smul_left, real_inner_smul_right, mul_pow]
  ring

/-- L2. Grid points with different indices are different points. -/
lemma grid_injective (o u v : EuclideanSpace ℝ (Fin 2)) (hind : LinearIndependent ℝ ![u, v])
    (x y : ℕ → ℝ) (hx : StrictMono x) (hy : StrictMono y) :
    Function.Injective (fun p : ℕ × ℕ => o + x p.1 • u + y p.2 • v) := fun p q h =>
  Prod.ext_iff.2 ((hind.eq_of_pair (by simpa [add_assoc] using h)).imp
    (hx.injective ·) (hy.injective ·))

/-- Two grid points with different indices give a distance of the grid. -/
lemma dist_mem (o u v : EuclideanSpace ℝ (Fin 2)) (hind : LinearIndependent ℝ ![u, v])
    (x y : ℕ → ℝ) (hx : StrictMono x) (hy : StrictMono y) (r s : ℕ) {i j i' j' : ℕ}
    (hi : i ≤ r) (hi' : i' ≤ r) (hj : j ≤ s) (hj' : j' ≤ s) (hne : (i, j) ≠ (i', j')) :
    dist (o + x i • u + y j • v) (o + x i' • u + y j' • v) ∈
      ((((range (r+1)) ×ˢ (range (s+1))).image (fun p => o + x p.1 • u + y p.2 • v)).offDiag.image
        (fun p => dist p.1 p.2)) :=
  mem_image.2 ⟨(_, _), mem_offDiag.2 ⟨mem_image.2 ⟨(i, j), by simp; omega, rfl⟩,
    mem_image.2 ⟨(i', j'), by simp; omega, rfl⟩,
    (grid_injective o u v hind x y hx hy).ne hne⟩, rfl⟩

/-- L4. Every pair is at most as long as the diagonal of the box it spans
(the cross term 2·Δx·Δy·⟪u,v⟫ is at most 2·|Δx|·|Δy|·⟪u,v⟫ because ⟪u,v⟫ ≥ 0). -/
lemma dist_le_box (o u v : EuclideanSpace ℝ (Fin 2)) (huv : 0 ≤ ⟪u, v⟫_ℝ)
    (x y : ℕ → ℝ) (hx : Monotone x) (hy : Monotone y) (i j i' j' : ℕ) :
    dist (o + x i • u + y j • v) (o + x i' • u + y j' • v) ≤
      dist (o + x (min i i') • u + y (min j j') • v)
        (o + x (max i i') • u + y (max j j') • v) := by
  refine le_of_sq_le_sq ?_ dist_nonneg
  rw [grid_dist_sq, grid_dist_sq, hx.map_max, hx.map_min, hy.map_max, hy.map_min,
    max_sub_min_eq_abs, max_sub_min_eq_abs, sq_abs, sq_abs, ← abs_mul]
  gcongr
  apply le_abs_self

/-- L5. Enlarging a box strictly makes its diagonal strictly longer. -/
lemma diag_lt_diag (o u v : EuclideanSpace ℝ (Fin 2)) (hind : LinearIndependent ℝ ![u, v])
    (huv : 0 ≤ ⟪u, v⟫_ℝ) (x y : ℕ → ℝ) (hx : StrictMono x) (hy : StrictMono y)
    {a b c e a' b' c' e' : ℕ} (hab : a ≤ b) (hce : c ≤ e)
    (ha : a' ≤ a) (hb : b ≤ b') (hc : c' ≤ c) (he : e ≤ e')
    (hstrict : a' < a ∨ b < b' ∨ c' < c ∨ e < e') :
    dist (o + x a • u + y c • v) (o + x b • u + y e • v) <
      dist (o + x a' • u + y c' • v) (o + x b' • u + y e' • v) := by
  apply lt_of_pow_lt_pow_left₀ 2 dist_nonneg
  rw [grid_dist_sq, grid_dist_sq]
  have hA : 0 < ‖u‖ := norm_pos_iff.2 (hind.ne_zero 0)
  have hB : 0 < ‖v‖ := norm_pos_iff.2 (hind.ne_zero 1)
  have := hx.monotone ha
  have := hx.monotone hb
  have := hy.monotone hc
  have := hy.monotone he
  have h0 : 0 ≤ x b - x a := sub_nonneg.2 (hx.monotone hab)
  have h1 : 0 ≤ y e - y c := sub_nonneg.2 (hy.monotone hce)
  have hX : x b - x a ≤ x b' - x a' := by linarith
  have hY : y e - y c ≤ y e' - y c' := by linarith
  have := h0.trans hX
  have := h1.trans hY
  have : x b - x a < x b' - x a' ∨ y e - y c < y e' - y c' := by
    rcases hstrict with h | h | h | h
    iterate 2 exact .inl (by linarith [hx h])
    iterate 2 exact .inr (by linarith [hy h])
  refine add_lt_add_of_lt_of_le ?_ (by gcongr)
  rcases this with h | h
  · exact add_lt_add_of_lt_of_le (by gcongr) (by gcongr)
  · exact add_lt_add_of_le_of_lt (by gcongr) (by gcongr)

/-- L6. KEY. The diagonal of a box of defect δ has at least δ distinct grid distances above it:
grow the box one index at a time up to the full grid (L5); each step gives a new, larger distance.
Induction on the defect. -/
lemma defect_le_card_gt (o u v : EuclideanSpace ℝ (Fin 2)) (hind : LinearIndependent ℝ ![u, v])
    (huv : 0 ≤ ⟪u, v⟫_ℝ) (x y : ℕ → ℝ) (hx : StrictMono x) (hy : StrictMono y) (r s : ℕ)
    {a b c e : ℕ} (hab : a ≤ b) (hbr : b ≤ r) (hce : c ≤ e) (hes : e ≤ s) :
    a + (r - b) + c + (s - e) ≤
      (((((range (r+1)) ×ˢ (range (s+1))).image (fun p => o + x p.1 • u + y p.2 • v)).offDiag.image
        (fun p => dist p.1 p.2)).filter
          (fun d => dist (o + x a • u + y c • v) (o + x b • u + y e • v) < d)).card := by
  generalize h : a + (r - b) + c + (s - e) = n
  induction n generalizing a b c e with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    obtain ⟨a', b', c', e', ha, hb, hc, he, hbr', hes', hstrict, hn⟩ : ∃ a' b' c' e' : ℕ,
        a' ≤ a ∧ b ≤ b' ∧ c' ≤ c ∧ e ≤ e' ∧ b' ≤ r ∧ e' ≤ s ∧
        (a' < a ∨ b < b' ∨ c' < c ∨ e < e') ∧ a' + (r - b') + c' + (s - e') = n := by
      by_cases h1 : 0 < a
      · exact ⟨a - 1, b, c, e, by omega⟩
      by_cases h2 : b < r
      · exact ⟨a, b + 1, c, e, by omega⟩
      by_cases h3 : 0 < c
      · exact ⟨a, b, c - 1, e, by omega⟩
      · exact ⟨a, b, c, e + 1, by omega⟩
    exact (Nat.add_le_add_right (ih (by omega) hbr' (by omega) hes' hn) 1).trans
      (card_gt_step _ (diag_lt_diag o u v hind huv x y hx hy hab hce ha hb hc he hstrict)
        (dist_mem o u v hind x y hx hy r s (by omega) hbr' (by omega) hes' (by simp; omega)))

/-- L8. A circle meets a line in at most two points. -/
lemma line_sphere (q0 v w : EuclideanSpace ℝ (Fin 2)) (hv : v ≠ 0) (y : ℕ → ℝ)
    (hy : Function.Injective y) (s : ℕ) (d : ℝ) :
    ((range (s+1)).filter (fun j => dist w (q0 + y j • v) = d)).card ≤ 2 := by
  by_contra! hcon
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := two_lt_card.1 hcon
  have key : ∀ j ∈ (range (s+1)).filter (fun j => dist w (q0 + y j • v) = d),
      ‖v‖ ^ 2 * y j ^ 2 - 2 * ⟪w - q0, v⟫_ℝ * y j = d ^ 2 - ‖w - q0‖ ^ 2 := fun j hj => by
    rw [← (mem_filter.1 hj).2, dist_eq_norm, sub_add_eq_sub_sub, norm_sub_sq_real]
    simp [norm_smul, real_inner_smul_right, mul_pow]
    ring
  have pair : ∀ j ∈ (range (s+1)).filter (fun j => dist w (q0 + y j • v) = d), a ≠ j →
      ‖v‖ ^ 2 * (y a + y j) = 2 * ⟪w - q0, v⟫_ℝ := fun j hj h =>
    mul_left_cancel₀ (sub_ne_zero.2 (hy.ne h)) (by linear_combination key a ha - key j hj)
  exact hbc (hy (mul_left_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.2 hv))
    (by linear_combination pair b hb hab - pair c hc hac)))

/-- L10. COUNT. A distance of rank < k is realised by at most 2(2k)³ ordered pairs: the
indices i, j, i' are within k of an end of their range, and (L8) at most two j' remain. -/
lemma top_mult_le (o u v : EuclideanSpace ℝ (Fin 2)) (hind : LinearIndependent ℝ ![u, v])
    (huv : 0 ≤ ⟪u, v⟫_ℝ) (x y : ℕ → ℝ) (hx : StrictMono x) (hy : StrictMono y) (r s k : ℕ)
    (d : ℝ)
    (hd : ((((((range (r+1)) ×ˢ (range (s+1))).image (fun p => o + x p.1 • u + y p.2 • v)).offDiag.image
        (fun p => dist p.1 p.2)).filter (fun e => d < e)).card < k)) :
    ((((range (r+1)) ×ˢ (range (s+1))).image (fun p => o + x p.1 • u + y p.2 • v)).offDiag.filter
      (fun p => dist p.1 p.2 = d)).card ≤ 16 * k ^ 3 := by
  let W := fun n => range k ∪ Ico (n+1-k) (n+1)
  have hW : ∀ n, (W n).card ≤ 2 * k := fun n => (card_union_le _ _).trans (by simp; omega)
  have hsub : (((range (r+1)) ×ˢ (range (s+1))).image
      (fun p => o + x p.1 • u + y p.2 • v)).offDiag.filter (fun p => dist p.1 p.2 = d) ⊆
      (W r ×ˢ W s ×ˢ W r).biUnion fun t => ((range (s+1)).filter
        (fun j' => dist (o + x t.1 • u + y t.2.1 • v) (o + x t.2.2 • u + y j' • v) = d)).image
          (fun j' => (o + x t.1 • u + y t.2.1 • v, o + x t.2.2 • u + y j' • v)) := by
    rintro ⟨p, q⟩ h
    simp only [mem_filter, mem_offDiag, mem_image, mem_product, mem_range] at h
    obtain ⟨⟨⟨⟨i, j⟩, ⟨hi, hj⟩, rfl⟩, ⟨⟨i', j'⟩, ⟨hi', hj'⟩, rfl⟩, -⟩, rfl⟩ := h
    have := (defect_le_card_gt o u v hind huv x y hx hy r s (a := min i i') (b := max i i')
      (c := min j j') (e := max j j') (by omega) (by omega) (by omega) (by omega)).trans_lt
      ((card_le_card (monotone_filter_right _ fun _ _ h =>
        (dist_le_box o u v huv x y hx.monotone hy.monotone i j i' j').trans_lt h)).trans_lt hd)
    refine mem_biUnion.2 ⟨(i, j, i'), ?_, mem_image.2 ⟨j', mem_filter.2 ⟨mem_range.2 hj', rfl⟩, rfl⟩⟩
    simp only [W, mem_product, mem_union, mem_range, mem_Ico]
    omega
  refine (card_le_card hsub).trans ((card_biUnion_le_card_mul _ _ 2 fun t _ =>
    card_image_le.trans (line_sphere _ v _ (hind.ne_zero 1) y hy.injective _ _)).trans ?_)
  rw [card_product, card_product]
  calc _ ≤ 2 * k * (2 * k * (2 * k)) * 2 := by gcongr <;> apply hW
    _ = 16 * k ^ 3 := by ring

/-- L11. A finite set of reals with at least k elements has at least k elements of rank < k
(otherwise the largest element of larger rank has fewer than k elements above it). -/
lemma top_k (S : Finset ℝ) (k : ℕ) (hk : k ≤ S.card) :
    k ≤ (S.filter (fun d => (S.filter (fun e => d < e)).card < k)).card := by
  by_contra! h
  obtain ⟨m, hm, hmax⟩ := exists_max_image
    (S \ S.filter (fun d => (S.filter (fun e => d < e)).card < k)) id
    (sdiff_nonempty.2 fun h' => (card_le_card h').not_gt (h.trans_le hk))
  refine (mem_sdiff.1 hm).2 (mem_filter.2 ⟨(mem_sdiff.1 hm).1,
    (card_le_card fun e he => ?_).trans_lt h⟩)
  by_contra he'
  exact (mem_filter.1 he).2.not_ge (hmax e (mem_sdiff.2 ⟨(mem_filter.1 he).1, he'⟩))

/-- L12. A grid with at least 128k³ points has at least k distinct distances. -/
lemma k_le_distances (o u v : EuclideanSpace ℝ (Fin 2)) (hind : LinearIndependent ℝ ![u, v])
    (huv : 0 ≤ ⟪u, v⟫_ℝ) (x y : ℕ → ℝ) (hx : StrictMono x) (hy : StrictMono y) (r s k : ℕ)
    (hk : 128*k^3 ≤ (r+1)*(s+1)) :
    k ≤ ((((range (r+1)) ×ˢ (range (s+1))).image (fun p => o + x p.1 • u + y p.2 • v)).offDiag.image
      (fun p => dist p.1 p.2)).card := by
  by_contra! h
  have hk1 : 0 < k := by omega
  have hrs : k ≤ r + s := by
    by_contra! h'
    have := Nat.mul_le_mul (show r+1 ≤ k by omega) (show s+1 ≤ k by omega)
    have := Nat.pow_le_pow_right hk1 (show 2 ≤ 3 by omega)
    have := pow_pos hk1 3
    linarith
  obtain ⟨b, e, hb, he, hbe⟩ : ∃ b e, b ≤ r ∧ e ≤ s ∧ b + e = 1 := by
    rcases Nat.eq_zero_or_pos s with _ | _
    exacts [⟨1, 0, by omega⟩, ⟨0, 1, by omega⟩]
  have := (defect_le_card_gt o u v hind huv x y hx hy r s (a := 0) (c := 0)
    b.zero_le hb e.zero_le he).trans_lt (card_lt_card (filter_ssubset.2
      ⟨_, dist_mem o u v hind x y hx hy r s r.zero_le hb s.zero_le he (by simp; omega),
        lt_irrefl _⟩))
  omega

end OMA.GridPlan

/-- Assembly: the distances of rank < k are rare, and there are at least k of them. -/
theorem OMA.solution : OMA.R_erdos_132_R1_H2_R1.H1 := by
  intro o u v hind huv x y hx hy r s k hk
  refine (GridPlan.top_k _ k (GridPlan.k_le_distances o u v hind huv x y hx hy r s k hk)).trans
    (card_le_card fun d hd => ?_)
  obtain ⟨hdD, hrank⟩ := mem_filter.1 hd
  refine mem_filter.2 ⟨hdD, OMA.R_erdos_132_R1.multiplicity_pos hdD, ?_⟩
  refine (Nat.div_le_div_right
    (GridPlan.top_mult_le o u v hind huv x y hx hy r s k d hrank)).trans ?_
  rw [card_image_of_injective _ (GridPlan.grid_injective o u v hind x y hx hy), card_product,
    card_range, card_range]
  omega

end
