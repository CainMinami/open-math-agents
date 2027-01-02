import OMAReductions.R_arxiv_1805_02156_R1

/-!
# A planar family with a large strong clique

Attach one leaf to each vertex of the outer face of an octahedron.
Give each pendant edge multiplicity 2t and each edge of the opposite
face multiplicity t. The resulting 9t copies form a strong clique.

For the drawing, each of the fifteen edge types gets a thin triangle.
An integer affine separator for each pair of triangles certifies that
the curved edges stay apart. On the diagonal, the separator measures
the height of a curve above its chord.
-/

-- Credit: @Qwert-ly

namespace OMA.Octahedron1805

open OMA.S_arxiv_1805_02156

private abbrev V := Fin 9
private abbrev Kind := Fin 15

private def ends : Kind → V × V :=
  ![(0, 6), (1, 7), (2, 8), (3, 4), (4, 5), (5, 3), (0, 1), (1, 2),
    (2, 0), (0, 4), (0, 5), (1, 3), (1, 5), (2, 3), (2, 4)]

private lemma noLoop : ∀ i : Kind, (ends i).1 ≠ (ends i).2 := by decide

private abbrev touches (i : Kind) (v : V) : Prop :=
  (ends i).1 = v ∨ (ends i).2 = v

private lemma covered : ∀ v : V, ∃ j : Kind, touches j v := by decide

private def slope (i : Kind) : ℕ := if i.val < 3 then 2 else if i.val < 6 then 1 else 0

private def baseCount (i : Kind) : ℕ := if i.val < 6 then 0 else 1

private def mult (t : ℕ) (i : Kind) : ℕ := slope i * t + baseCount i

private lemma mult_pos {t : ℕ} (ht : 0 < t) (i : Kind) : 0 < mult t i := by
  unfold mult slope baseCount
  split_ifs <;> omega

private abbrev Edge (t : ℕ) := Σ i : Kind, Fin (mult t i)

private abbrev Label (t : ℕ) := Fin (Fintype.card (Edge t))

private noncomputable def decode (t : ℕ) : Label t ≃ Edge t :=
  (Fintype.equivFin (Edge t)).symm

private noncomputable def graph (t : ℕ) : MultiGraph 9 (Fintype.card (Edge t)) where
  ends e := ends ((decode t e).1)
  loopless e := noLoop ((decode t e).1)

-- Expand only the fixed outer sum, keeping the copy indices symbolic.
private def total (f : Kind → ℕ) : ℕ :=
  f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 +
    (f 8 + (f 9 + (f 10 + (f 11 + (f 12 + (f 13 + f 14)))))))))))))

private lemma total_eq (f : Kind → ℕ) : total f = ∑ i, f i := by
  change total f = ∑ i : Fin 15, f i
  simp [total, Fin.sum_univ_succ]

private lemma count (t : ℕ) (P : Kind → Prop) [DecidablePred P]
    (Q : Label t → Prop) [DecidablePred Q]
    (h : ∀ e, Q e ↔ P (decode t e).1) :
    (Finset.univ.filter Q).card =
      total (fun i => if P i then slope i else 0) * t +
      total (fun i => if P i then baseCount i else 0) := by
  rw [Finset.card_filter, total_eq, total_eq, Finset.sum_mul, ← Finset.sum_add_distrib]
  calc
    _ = ∑ x : Edge t, if P x.1 then (1 : ℕ) else 0 := by
      apply Fintype.sum_equiv (decode t)
      intro e
      exact if_congr (h e) rfl rfl
    _ = _ := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : P i
      · simp only [hi, if_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one]
        simp [mult]
      · simp [hi]

private lemma degreeData : ∀ v : V,
    total (fun i => if touches i v then slope i else 0) = 2 ∧
    total (fun i => if touches i v then baseCount i else 0) =
      (if v.val < 3 then 4 else if v.val < 6 then 2 else 0) := by decide +kernel

private lemma degree (t : ℕ) : maximumDegree (graph t) = 2 * t + 4 := by
  classical
  let d := fun v : V => (Finset.univ.filter fun e => incident (graph t) e v).card
  have hd (v : V) : d v = 2 * t + (if v.val < 3 then 4 else if v.val < 6 then 2 else 0) := by
    unfold d
    rw [count t (fun i => touches i v) (fun e => incident (graph t) e v) (fun _ => Iff.rfl),
      (degreeData v).1, (degreeData v).2]
  change Finset.univ.sup d = _
  apply le_antisymm
  · apply Finset.sup_le
    intro v _
    rw [hd]
    split_ifs <;> omega
  · have h0 : d 0 = 2 * t + 4 := by simpa using hd 0
    rw [← h0]
    exact Finset.le_sup (Finset.mem_univ (0 : V))

-- A bridge meets the first edge at one of its two endpoints,
-- and likewise for the second edge.
private abbrev hits (i k : Kind) : Prop :=
  touches k (ends i).1 ∨ touches k (ends i).2

private lemma bridges : ∀ i : Kind, i.val < 6 → ∀ j : Kind, j.val < 6 →
    ∃ k : Kind, hits i k ∧ hits j k := by decide +kernel

private lemma witness {i k : Kind} (h : hits i k) :
    ∃ v, touches i v ∧ touches k v := by
  rcases h with h | h
  · exact ⟨_, Or.inl rfl, h⟩
  · exact ⟨_, Or.inr rfl, h⟩

private lemma conflict {t : ℕ} (ht : 0 < t) (e f : Label t)
    (he : (decode t e).1.val < 6) (hf : (decode t f).1.val < 6) (hne : e ≠ f) :
    (strongConflictGraph (graph t)).Adj e f := by
  obtain ⟨k, hk, hk'⟩ := bridges _ he _ hf
  let g := (decode t).symm ⟨k, ⟨0, mult_pos ht k⟩⟩
  have hg : (decode t g).1 = k := by simp [g]
  simp only [strongConflictGraph, SimpleGraph.fromRel_adj]
  refine ⟨hne, Or.inl (Or.inr ⟨g, ?_, ?_⟩)⟩
  · change ∃ v, touches (decode t e).1 v ∧ touches (decode t g).1 v
    rw [hg]
    exact witness hk
  · change ∃ v, touches (decode t g).1 v ∧ touches (decode t f).1 v
    rw [hg]
    obtain ⟨v, hv, hv'⟩ := witness hk'
    exact ⟨v, hv', hv⟩

private lemma cliqueBound (t : ℕ) (ht : 0 < t) :
    9 * t ≤ (strongConflictGraph (graph t)).chromaticNumber.toNat := by
  let S := {e : Label t // (decode t e).1.val < 6}
  have size : Fintype.card S = 9 * t := by
    have ha : total (fun i => if i.val < 6 then slope i else 0) = 9 := by decide
    have hb : total (fun i => if i.val < 6 then baseCount i else 0) = 0 := by decide
    unfold S
    rw [Fintype.card_subtype, count t (fun i => i.val < 6)
      (fun e => (decode t e).1.val < 6) (fun _ => Iff.rfl), ha, hb, add_zero]
  obtain ⟨c⟩ := (strongConflictGraph (graph t)).colorable_chromaticNumber_of_fintype
  have inj : Function.Injective (fun e : S => c e.val) := by
    intro e f h
    apply Subtype.ext
    by_contra hne
    exact c.valid (conflict ht e.val f.val e.property f.property hne) h
  have bound := Fintype.card_le_of_injective _ inj
  rw [size, Fintype.card_fin] at bound
  exact bound

-- Integer coordinates and affine tests for the drawing.
private abbrev Grid := ℤ × ℤ
private abbrev Line := ℤ × ℤ × ℤ

private def vertex : V → Grid :=
  ![(0, 0), (72, 0), (0, 72), (32, 32), (8, 32), (32, 8), (-8, -8), (80, 0), (0, 80)]

private def startPt (i : Kind) : Grid := vertex (ends i).1
private def endPt (i : Kind) : Grid := vertex (ends i).2

private def tip : Kind → Grid :=
  ![(-3, -5), (76, 1), (-1, 76), (20, 31), (21, 21), (31, 20), (36, 1), (35, 35),
    (1, 36), (3, 16), (16, 5), (51, 15), (52, 3), (17, 53), (5, 52)]

private def score (l : Line) (p : Grid) : ℤ :=
  l.1 * p.1 + l.2.1 * p.2 + l.2.2

-- Row i, column j puts the tip of i strictly below the line.
-- The endpoints of j are always above or on it, even when j = i.
private abbrev Valid (i j : Kind) (l : Line) : Prop :=
  score l (startPt i) ≤ 0 ∧ score l (endPt i) ≤ 0 ∧ score l (tip i) < 0 ∧
  0 ≤ score l (startPt j) ∧ 0 ≤ score l (endPt j) ∧ (i ≠ j → 0 ≤ score l (tip j))

private def Row (i : Kind) : Prop := ∃ r : Kind → Line, ∀ j, Valid i j (r j)

private lemma row0 : Row 0 :=
  ⟨![(-1, 1, 0), (0, 1, 0), (-1, 1, -72), (-1, 1, 0), (0, 1, -8),
     (0, 1, -8), (0, 1, 0), (0, 1, 0), (-1, 1, 0), (-1, 1, 0),
     (0, 1, 0), (0, 1, 0), (0, 1, 0), (-1, 1, 0), (-1, 1, -24)], by decide +kernel⟩

private lemma row1 : Row 1 :=
  ⟨![(-1, -1, 0), (0, -1, 0), (-1, 0, 0), (-1, -1, 64), (-1, -1, 42),
     (-1, -1, 64), (-1, -1, 72), (-1, -1, 72), (-1, -1, 72), (-1, -1, 40),
     (-1, -1, 40), (-1, -1, 72), (-1, -1, 72), (-1, -1, 72), (-1, -1, 72)], by decide +kernel⟩

private lemma row2 : Row 2 :=
  ⟨![(-1, -1, 0), (0, -1, 1), (1, 0, 0), (-1, -1, 64), (-1, -1, 42),
     (-1, -1, 64), (-1, -1, 72), (-1, -1, 72), (-1, -1, 72), (-1, -1, 40),
     (-1, -1, 40), (-1, -1, 72), (-1, -1, 72), (-1, -1, 72), (-1, -1, 72)], by decide +kernel⟩

private lemma row3 : Row 3 :=
  ⟨![(-1, -1, 0), (0, -1, 1), (-1, 0, 0), (0, 1, -32), (-1, -2, 72),
     (1, -1, 0), (0, -1, 1), (1, 1, -70), (-1, 0, 1), (-1, -1, 40),
     (-1, -1, 40), (1, -1, 0), (0, -1, 8), (0, 1, -32), (-1, 0, 8)], by decide +kernel⟩

private lemma row4 : Row 4 :=
  ⟨![(-1, -1, 0), (0, -1, 1), (-1, 0, 0), (1, 2, -72), (-1, -1, 40),
     (2, 1, -72), (0, -1, 1), (1, 1, -70), (-1, 0, 1), (-1, -1, 40),
     (-1, -1, 40), (1, 0, -32), (0, -1, 8), (0, 1, -32), (-1, 0, 8)], by decide +kernel⟩

private lemma row5 : Row 5 :=
  ⟨![(-1, -1, 0), (0, -1, 1), (-1, 0, 0), (-1, 1, 0), (-2, -1, 72),
     (1, 0, -32), (0, -1, 1), (1, 1, -70), (-1, 0, 1), (-1, -1, 40),
     (-1, -1, 40), (1, 0, -32), (0, -1, 8), (-1, 1, 0), (-1, 0, 8)], by decide +kernel⟩

private lemma row6 : Row 6 :=
  ⟨![(-1, -1, 0), (1, -1, -72), (-1, 0, 0), (-1, 1, 0), (0, 1, -8),
     (0, 1, -8), (0, -1, 0), (1, 2, -72), (-1, 1, 0), (-1, 1, 0),
     (-1, 4, 0), (1, 2, -72), (1, 7, -72), (-1, 1, 0), (-1, 1, -24)], by decide +kernel⟩

private lemma row7 : Row 7 :=
  ⟨![(-1, -1, 0), (1, -1, -72), (-1, 0, 0), (-1, -1, 64), (-1, -1, 42),
     (-1, -1, 64), (-1, -2, 72), (1, 1, -72), (-2, -1, 72), (-1, -1, 40),
     (-1, -1, 40), (-4, -5, 288), (-1, -2, 72), (-10, -9, 648), (-2, -1, 72)], by decide +kernel⟩

private lemma row8 : Row 8 :=
  ⟨![(-1, -1, 0), (1, -1, -72), (-1, 0, 0), (1, 0, -8), (1, 0, -8),
     (1, -1, 0), (1, -1, 0), (2, 1, -72), (-1, 0, 0), (6, -1, 0),
     (1, -1, 0), (1, -1, 0), (1, -1, -24), (2, 1, -72), (5, 1, -72)], by decide +kernel⟩

private lemma row9 : Row 9 :=
  ⟨![(-1, -1, 0), (1, -1, -72), (-1, 0, 0), (1, 0, -8), (1, 0, -8),
     (1, -1, 0), (1, -1, 0), (1, 1, -70), (-6, 1, 0), (4, -1, 0),
     (1, -1, 0), (1, -1, 0), (1, -1, -24), (0, 1, -32), (-1, 1, -24)], by decide +kernel⟩

private lemma row10 : Row 10 :=
  ⟨![(-1, -1, 0), (1, -1, -72), (-1, 0, 0), (-1, 1, 0), (0, 1, -8),
     (0, 1, -8), (1, -4, 0), (1, 1, -70), (-1, 1, 0), (-1, 1, 0),
     (1, -4, 0), (1, 0, -32), (1, -1, -24), (-1, 1, 0), (-1, 1, -24)], by decide +kernel⟩

private lemma row11 : Row 11 :=
  ⟨![(-1, -1, 0), (1, -1, -72), (-1, 0, 0), (-1, -1, 64), (-1, -1, 42),
     (-1, -1, 64), (-1, -2, 72), (4, 5, -288), (-1, 0, 1), (-1, -1, 40),
     (-1, -1, 40), (4, 5, -288), (-1, -2, 72), (-1, 0, 32), (-1, 0, 8)], by decide +kernel⟩

private lemma row12 : Row 12 :=
  ⟨![(-1, -1, 0), (1, -1, -72), (-1, 0, 0), (-1, 0, 32), (-1, 0, 32),
     (-1, 0, 32), (-1, -7, 72), (1, 2, -72), (-1, 0, 1), (-1, -1, 40),
     (-1, -1, 40), (1, 2, -72), (1, 5, -72), (-1, 0, 32), (-1, 0, 8)], by decide +kernel⟩

private lemma row13 : Row 13 :=
  ⟨![(-1, -1, 0), (0, -1, 1), (-1, 0, 0), (-1, -1, 64), (-1, -1, 42),
     (-1, -1, 64), (0, -1, 1), (10, 9, -648), (-2, -1, 72), (-1, -1, 40),
     (-1, -1, 40), (0, -1, 32), (0, -1, 8), (-5, -4, 288), (-2, -1, 72)], by decide +kernel⟩

private lemma row14 : Row 14 :=
  ⟨![(-1, -1, 0), (0, -1, 1), (-1, 0, 0), (0, -1, 32), (0, -1, 32),
     (0, -1, 32), (0, -1, 1), (2, 1, -72), (-5, -1, 72), (-1, -1, 40),
     (-1, -1, 40), (0, -1, 32), (0, -1, 8), (2, 1, -72), (-5, -1, 72)], by decide +kernel⟩

private lemma rows (i : Kind) : Row i := by
  fin_cases i
  · exact row0
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6
  · exact row7
  · exact row8
  · exact row9
  · exact row10
  · exact row11
  · exact row12
  · exact row13
  · exact row14

private lemma separate (i j : Kind) : ∃ l : Line, Valid i j l := by
  obtain ⟨r, hr⟩ := rows i
  exact ⟨r j, hr j⟩

noncomputable section

private abbrev Plane := ℝ × ℝ

private def loc (p : Grid) : Plane := (p.1, p.2)

private def pos (v : V) : Plane := loc (vertex v)

private lemma pos_inj : Function.Injective pos := by
  have hi : ∀ u v : V, vertex u = vertex v → u = v := by decide
  intro u v h
  apply hi
  apply Prod.ext
  · have e : ((vertex u).1 : ℝ) = ((vertex v).1 : ℝ) := congrArg Prod.fst h
    exact_mod_cast e
  · have e : ((vertex u).2 : ℝ) = ((vertex v).2 : ℝ) := congrArg Prod.snd h
    exact_mod_cast e

private def test (l : Line) (p : Plane) : ℝ :=
  (l.1 : ℝ) * p.1 + (l.2.1 : ℝ) * p.2 + l.2.2

private lemma test_loc (l : Line) (p : Grid) :
    test l (loc p) = (score l p : ℝ) := by
  simp [test, loc, score]

-- The three weights add to one. The height varies with the copy index.
private def coord (a b c s h : ℝ) : ℝ :=
  (1 - s - h) * a + (s - h) * b + (2 * h) * c

private def point (i : Kind) (s h : ℝ) : Plane :=
  (coord (loc (startPt i)).1 (loc (endPt i)).1 (loc (tip i)).1 s h,
   coord (loc (startPt i)).2 (loc (endPt i)).2 (loc (tip i)).2 s h)

private lemma test_point (l : Line) (i : Kind) (s h : ℝ) :
    test l (point i s h) =
      (1 - s - h) * (score l (startPt i) : ℝ) +
      (s - h) * (score l (endPt i) : ℝ) + (2 * h) * (score l (tip i) : ℝ) := by
  rw [← test_loc, ← test_loc, ← test_loc]
  simp only [test, point, coord]
  ring

private def height (k : ℕ) (s : ℝ) : ℝ := s * (1 - s) / ((k : ℝ) + 2)

private def curve (i : Kind) (k : ℕ) (s : ℝ) : Plane := point i s (height k s)

private lemma weights (k : ℕ) {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    0 < 1 - s - height k s ∧ 0 < s - height k s ∧ 0 < 2 * height k s := by
  have ha := hs.1
  have hb := sub_pos.mpr hs.2
  have hd : (1 : ℝ) < (k : ℝ) + 2 := by linarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg k]
  have h : height k s < s * (1 - s) := div_lt_self (mul_pos ha hb) hd
  refine ⟨sub_pos.mpr (h.trans (mul_lt_of_lt_one_left hb hs.2)),
    sub_pos.mpr (h.trans (mul_lt_of_lt_one_right ha (by linarith))), ?_⟩
  unfold height
  exact mul_pos (by norm_num) (div_pos (mul_pos ha hb) (by positivity))

private lemma below {i j : Kind} {l : Line} (hl : Valid i j l) (k : ℕ)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) : test l (curve i k s) < 0 := by
  obtain ⟨ha, hb, hc⟩ := weights k hs
  unfold curve
  rw [test_point]
  have h₁ := mul_nonpos_of_nonneg_of_nonpos ha.le (Int.cast_nonpos.mpr hl.1)
  have h₂ := mul_nonpos_of_nonneg_of_nonpos hb.le (Int.cast_nonpos.mpr hl.2.1)
  have h₃ := mul_neg_of_pos_of_neg hc (Int.cast_lt_zero.mpr hl.2.2.1)
  linarith only [h₁, h₂, h₃]

private lemma above {i j : Kind} {l : Line} (hl : Valid i j l) (hne : i ≠ j) (k : ℕ)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) : 0 ≤ test l (curve j k s) := by
  obtain ⟨ha, hb, hc⟩ := weights k hs
  obtain ⟨_, _, _, h₁, h₂, h₃⟩ := hl
  unfold curve
  rw [test_point]
  exact add_nonneg (add_nonneg (mul_nonneg ha.le (Int.cast_nonneg h₁))
    (mul_nonneg hb.le (Int.cast_nonneg h₂))) (mul_nonneg hc.le (Int.cast_nonneg (h₃ hne)))

private lemma avoids (i : Kind) (k : ℕ) (v : V) {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    curve i k s ≠ pos v := by
  obtain ⟨j, hj⟩ := covered v
  obtain ⟨l, hl⟩ := separate i j
  have h := below hl k hs
  intro he
  rw [he, pos, test_loc] at h
  apply (Int.cast_lt_zero.mp h).not_ge
  rcases hj with rfl | rfl
  · exact hl.2.2.2.1
  · exact hl.2.2.2.2.1

private lemma coord_eq {a b c s u h : ℝ} (hne : s ≠ u)
    (he : coord a b c s h = coord a b c u h) : a = b := by
  unfold coord at he
  have hprod : (s - u) * (a - b) = 0 := by linarith only [he]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hne))

-- The diagonal separator recovers the height. At fixed height the two
-- distinct endpoints make the affine parameter unique.
private lemma point_inj (i : Kind) {s u h g : ℝ} (he : point i s h = point i u g) :
    s = u ∧ h = g := by
  obtain ⟨l, hl⟩ := separate i i
  have ha : score l (startPt i) = 0 := le_antisymm hl.1 hl.2.2.2.1
  have hb : score l (endPt i) = 0 := le_antisymm hl.2.1 hl.2.2.2.2.1
  have hc : (score l (tip i) : ℝ) < 0 := Int.cast_lt_zero.mpr hl.2.2.1
  have eq := congrArg (test l) he
  rw [test_point, test_point, ha, hb] at eq
  simp only [Int.cast_zero, mul_zero, add_zero, zero_add] at eq
  have hh : h = g := by linarith only [mul_right_cancel₀ hc.ne eq]
  subst g
  refine ⟨?_, rfl⟩
  by_contra hne
  apply noLoop i
  apply pos_inj
  exact Prod.ext (coord_eq hne (congrArg Prod.fst he)) (coord_eq hne (congrArg Prod.snd he))

private lemma height_inj {k m : ℕ} {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1)
    (he : height k s = height m s) : k = m := by
  unfold height at he
  have hp : 0 < s * (1 - s) := mul_pos hs.1 (sub_pos.mpr hs.2)
  have eq := (div_eq_div_iff (by positivity : (k : ℝ) + 2 ≠ 0)
    (by positivity : (m : ℝ) + 2 ≠ 0)).mp he
  have h : (k : ℝ) = m := by linarith only [mul_left_cancel₀ hp.ne' eq]
  exact_mod_cast h

private lemma curve_unique {i j : Kind} {k m : ℕ} {s u : ℝ}
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) (hu : u ∈ Set.Ioo (0 : ℝ) 1)
    (he : curve i k s = curve j m u) : i = j ∧ k = m := by
  by_cases hij : i = j
  · subst j
    change point i s (height k s) = point i u (height m u) at he
    obtain ⟨h, heq⟩ := point_inj i he
    subst u
    exact ⟨rfl, height_inj hs heq⟩
  · obtain ⟨l, hl⟩ := separate i j
    have h := below hl k hs
    rw [he] at h
    exact (h.not_ge (above hl hij m hu)).elim

private def draw {t : ℕ} (e : Edge t) : ℝ → Plane := curve e.1 e.2.val

private lemma draw_unique {t : ℕ} (e f : Edge t) {s u : ℝ}
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) (hu : u ∈ Set.Ioo (0 : ℝ) 1)
    (he : draw e s = draw f u) : e = f := by
  rcases e with ⟨i, k⟩
  rcases f with ⟨j, m⟩
  obtain ⟨hij, hkm⟩ := curve_unique (i := i) (j := j) (k := k.val) (m := m.val) hs hu he
  subst j
  have h : k = m := Fin.ext hkm
  rw [h]

private lemma curve_spec (i : Kind) (k : ℕ) :
    ContinuousOn (curve i k) (Set.Icc 0 1) ∧ Set.InjOn (curve i k) (Set.Icc 0 1) ∧
    curve i k 0 = pos (ends i).1 ∧ curve i k 1 = pos (ends i).2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply Continuous.continuousOn
    change Continuous (fun s => point i s (height k s))
    unfold point coord height
    fun_prop
  · intro s _ u _ he
    exact (point_inj i (s := s) (u := u) (h := height k s) (g := height k u) he).1
  · simp [curve, point, coord, height, pos, startPt, loc]
  · simp [curve, point, coord, height, pos, endPt, loc]

private lemma planar_graph (t : ℕ) : planar (graph t) := by
  refine ⟨pos, pos_inj, fun e => draw (decode t e), ?_, ?_, ?_⟩
  · intro e
    exact curve_spec (decode t e).1 (decode t e).2.val
  · rintro e v ⟨s, hs, he⟩
    exact avoids (decode t e).1 (decode t e).2.val v hs he
  · intro e f hne
    apply Set.disjoint_left.mpr
    rintro p ⟨s, hs, he⟩ ⟨u, hu, hf⟩
    apply hne
    exact (decode t).injective (draw_unique (decode t e) (decode t f) hs hu (he.trans hf.symm))

end

end OMA.Octahedron1805

open OMA.Octahedron1805 OMA.S_arxiv_1805_02156

theorem OMA.solution : OMA.R_arxiv_1805_02156_R1.H2 := by
  refine ⟨18, ?_⟩
  intro D
  let t := D + 1
  refine ⟨9, Fintype.card (Edge t), graph t, planar_graph t, ?_, ?_⟩
  · rw [degree]
    change D ≤ 2 * (D + 1) + 4
    omega
  · rw [degree]
    have h : (9 : ℝ) * (t : ℝ) ≤ (strongConflictGraph (graph t)).chromaticNumber.toNat := by
      exact_mod_cast cliqueBound t (Nat.succ_pos D)
    push_cast
    linarith
