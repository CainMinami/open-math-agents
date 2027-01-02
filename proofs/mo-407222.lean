import OMAStatements.S_mo_407222
import Mathlib

-- assembled piece 1: mo-407222.R1.lean; imports removed; 0 identical later blocks removed; 0 raw-conflict blocks preserved in named scope; no piece namespace wrapper
section

namespace OMA.R_mo_407222_R1

open Set OMA.S_mo_407222

/-- Spatial convergence for the three regular tilings. -/
def H1 : Prop :=
  ∀ T : PlaneTiling, (T.regularGrid 4 ∨ T.regularGrid 3 ∨ T.regularGrid 6) →
    ∀ (k : ℕ), 0 < k → ∀ s : Sampling, HasMean T s k (spatialAnswer T s k)

/-- Geometric bounds and translation recurrence for Penrose kite-and-dart tilings. -/
def H2 : Prop :=
  ∀ T : PlaneTiling, IsPenroseP2 T →
    (∃ a b : ℝ, ∃ center : T.Cell → Plane, 0 < a ∧ 0 < b ∧
      ∀ i, Metric.ball (center i) a ⊆ interior (T.tile i).region ∧
        (T.tile i).region ⊆ Metric.closedBall (center i) b) ∧
    (∃ c : ℝ, 1 ≤ c ∧ ∀ l r b t L R B U s : ℝ, 1 ≤ s →
      s ≤ r - l → r - l ≤ 2 * s → s ≤ t - b → t - b ≤ 2 * s →
      c * s ≤ R - L → c * s ≤ U - B → ∃ u : Plane,
        L ≤ l + u.1 ∧ r + u.1 ≤ R ∧ B ≤ b + u.2 ∧ t + u.2 ≤ U ∧
        ∀ i, (T.tile i).region ⊆ Ioo l r ×ˢ Ioo b t →
          ∃ j, (T.tile j).region = (fun p : Plane => u + p) '' (T.tile i).region)

/-- Geometric bounds and translation recurrence imply convergence of both
coloring statistics. -/
def H3 : Prop :=
  ∀ T : PlaneTiling,
    (∃ a b : ℝ, ∃ center : T.Cell → Plane, 0 < a ∧ 0 < b ∧
      ∀ i, Metric.ball (center i) a ⊆ interior (T.tile i).region ∧
        (T.tile i).region ⊆ Metric.closedBall (center i) b) →
    (∃ c : ℝ, 1 ≤ c ∧ ∀ l r b t L R B U s : ℝ, 1 ≤ s →
      s ≤ r - l → r - l ≤ 2 * s → s ≤ t - b → t - b ≤ 2 * s →
      c * s ≤ R - L → c * s ≤ U - B → ∃ u : Plane,
        L ≤ l + u.1 ∧ r + u.1 ≤ R ∧ B ≤ b + u.2 ∧ t + u.2 ≤ U ∧
        ∀ i, (T.tile i).region ⊆ Ioo l r ×ˢ Ioo b t →
          ∃ j, (T.tile j).region = (fun p : Plane => u + p) '' (T.tile i).region) →
    ∀ (k : ℕ), 0 < k → ∀ s : Sampling, HasMean T s k (spatialAnswer T s k)

/-- Finite averages, rooted means and the two corner-valence counterexamples. -/
def H4 : Prop :=
  (∀ (T : PlaneTiling) (cells : Finset T.Cell), cells.Nonempty → ∀ k : ℕ, 0 < k →
    ∀ s : Sampling, meanOverColors s (T.onCells cells) k =
      edgeAverage (T.onCells cells) k (meanInGraph s)) ∧
  (∀ (T : PlaneTiling) (k : ℕ) [NeZero k] (v : T.Cell),
    rootMean T k v = ⨆ r : ℕ, rootWindowSum T k v r) ∧
  ¬ DeterminedByCorners .cluster ∧ ¬ DeterminedByCorners .cell

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_407222.main := by
  intro hregular hpenrose hconverges hother
  refine ⟨hother.1, hother.2.1, ?_, hother.2.2⟩
  intro T hT
  rcases hT with h | h | h | h
  · exact hregular T (Or.inl h)
  · exact hregular T (Or.inr (Or.inl h))
  · exact hregular T (Or.inr (Or.inr h))
  · exact hconverges T (hpenrose T h).1 (hpenrose T h).2

end OMA.R_mo_407222_R1

end

-- assembled piece 2: mo-407222.R1.H1.lean; imports removed; 0 identical later blocks removed; 0 raw-conflict blocks preserved in named scope; no piece namespace wrapper
section

section MO407222_Boxes

namespace MO407222

open Filter Finset Set
open scoped BigOperators Topology

structure Rectangle where
  left : ℝ
  right : ℝ
  bottom : ℝ
  top : ℝ
  width_pos : left < right
  height_pos : bottom < top

namespace Rectangle

noncomputable def width (B : Rectangle) : ℝ := B.right - B.left

noncomputable def height (B : Rectangle) : ℝ := B.top - B.bottom

noncomputable def area (B : Rectangle) : ℝ := B.width * B.height

theorem width_positive (B : Rectangle) : 0 < B.width := sub_pos.mpr B.width_pos

theorem height_positive (B : Rectangle) : 0 < B.height := sub_pos.mpr B.height_pos

theorem area_positive (B : Rectangle) : 0 < B.area := mul_pos B.width_positive B.height_positive

def openRegion (B : Rectangle) : Set (ℝ × ℝ) :=
  Ioo B.left B.right ×ˢ Ioo B.bottom B.top

def closedRegion (B : Rectangle) : Set (ℝ × ℝ) :=
  Icc B.left B.right ×ˢ Icc B.bottom B.top

def Fits (A B : Rectangle) : Prop :=
  B.left ≤ A.left ∧ A.right ≤ B.right ∧ B.bottom ≤ A.bottom ∧ A.top ≤ B.top

theorem Fits.openRegion_subset {A B : Rectangle} (h : A.Fits B) : A.openRegion ⊆ B.openRegion := by
  rintro p ⟨hx,hy⟩
  exact ⟨Ioo_subset_Ioo h.1 h.2.1 hx, Ioo_subset_Ioo h.2.2.1 h.2.2.2 hy⟩

theorem Fits.closedRegion_subset {A B : Rectangle} (h : A.Fits B) : A.closedRegion ⊆ B.closedRegion := by
  rintro p ⟨hx,hy⟩
  exact ⟨Icc_subset_Icc h.1 h.2.1 hx, Icc_subset_Icc h.2.2.1 h.2.2.2 hy⟩

theorem disjoint_openRegion_of_right_le_left {A B : Rectangle} (h : A.right ≤ B.left) :
    Disjoint A.openRegion B.openRegion := by
  rw [Set.disjoint_left]
  rintro p ⟨hp,_⟩ ⟨hq,_⟩
  exact (not_lt_of_ge (h.trans hq.1.le)) hp.2

theorem disjoint_openRegion_of_top_le_bottom {A B : Rectangle} (h : A.top ≤ B.bottom) :
    Disjoint A.openRegion B.openRegion := by
  rw [Set.disjoint_left]
  rintro p ⟨_,hp⟩ ⟨_,hq⟩
  exact (not_lt_of_ge (h.trans hq.1.le)) hp.2

def AtScale (B : Rectangle) (s : ℝ) : Prop :=
  s ≤ B.width ∧ B.width ≤ 2*s ∧ s ≤ B.height ∧ B.height ≤ 2*s

theorem AtScale.area_lower {B : Rectangle} {s : ℝ} (h : B.AtScale s) (hs : 0 ≤ s) :
    s^2 ≤ B.area := by
  simpa [area, pow_two] using mul_le_mul h.1 h.2.2.1 hs B.width_positive.le

theorem AtScale.area_upper {B : Rectangle} {s : ℝ} (h : B.AtScale s) :
    B.area ≤ (2*s)^2 := by
  simpa [area, pow_two] using mul_le_mul h.2.1 h.2.2.2 B.height_positive.le
    (B.width_positive.le.trans h.2.1)

def centered (r : ℝ) (hr : 0 < r) : Rectangle :=
  ⟨-r, r, -r, r, by linarith, by linarith⟩

noncomputable def translate (B : Rectangle) (v : ℝ × ℝ) : Rectangle :=
  ⟨B.left+v.1, B.right+v.1, B.bottom+v.2, B.top+v.2,
    by linarith [B.width_pos], by linarith [B.height_pos]⟩

@[simp] theorem width_translate (B : Rectangle) (v : ℝ × ℝ) : (B.translate v).width = B.width := by
  dsimp [translate, width]; ring

@[simp] theorem height_translate (B : Rectangle) (v : ℝ × ℝ) : (B.translate v).height = B.height := by
  dsimp [translate, height]; ring

theorem add_mem_openRegion_translate {B : Rectangle} {v p : ℝ × ℝ} (hp : p ∈ B.openRegion) :
    v+p ∈ (B.translate v).openRegion := by
  obtain ⟨⟨hl,hr⟩,⟨hb,ht⟩⟩ := hp
  change (B.left+v.1 < v.1+p.1 ∧ v.1+p.1 < B.right+v.1) ∧
    (B.bottom+v.2 < v.2+p.2 ∧ v.2+p.2 < B.top+v.2)
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

theorem centered_atScale (r : ℝ) (hr : 0 < r) : (centered r hr).AtScale (2*r) := by
  dsimp [centered, AtScale, width, height]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private def grid {m n : ℕ} (x : Fin (m+1) → ℝ) (y : Fin (n+1) → ℝ)
    (hx : StrictMono x) (hy : StrictMono y) (p : Fin m × Fin n) : Rectangle :=
  ⟨x p.1.castSucc, x p.1.succ, y p.2.castSucc, y p.2.succ,
    hx p.1.castSucc_lt_succ, hy p.2.castSucc_lt_succ⟩

private theorem grid_fits {B : Rectangle} {m n : ℕ} {x : Fin (m+1) → ℝ} {y : Fin (n+1) → ℝ}
    (hx : StrictMono x) (hy : StrictMono y) (hl : x 0 = B.left) (hr : x (Fin.last m) = B.right)
    (hb : y 0 = B.bottom) (ht : y (Fin.last n) = B.top) (p : Fin m × Fin n) :
    (grid x y hx hy p).Fits B := by
  exact ⟨hl ▸ hx.monotone (Fin.zero_le _), hr ▸ hx.monotone (Fin.le_last _),
    hb ▸ hy.monotone (Fin.zero_le _), ht ▸ hy.monotone (Fin.le_last _)⟩

private theorem grid_disjoint {m n : ℕ} {x : Fin (m+1) → ℝ} {y : Fin (n+1) → ℝ}
    (hx : StrictMono x) (hy : StrictMono y) :
    Pairwise (fun i j => Disjoint (grid x y hx hy i).openRegion (grid x y hx hy j).openRegion) := by
  intro i j hne
  by_cases h₁ : i.1 = j.1
  · have h₂ : i.2 ≠ j.2 := fun h => hne (Prod.ext h₁ h)
    rcases lt_or_gt_of_ne h₂ with h | h
    · exact disjoint_openRegion_of_top_le_bottom (hy.monotone (Fin.succ_le_castSucc_iff.mpr h))
    · exact (disjoint_openRegion_of_top_le_bottom (hy.monotone (Fin.succ_le_castSucc_iff.mpr h))).symm
  · rcases lt_or_gt_of_ne h₁ with h | h
    · exact disjoint_openRegion_of_right_le_left (hx.monotone (Fin.succ_le_castSucc_iff.mpr h))
    · exact (disjoint_openRegion_of_right_le_left (hx.monotone (Fin.succ_le_castSucc_iff.mpr h))).symm

private theorem sum_differences {n : ℕ} (f : Fin (n+1) → ℝ) :
    (∑ i : Fin n, (f i.succ - f i.castSucc)) = f (Fin.last n) - f 0 := by
  rw [sum_sub_distrib]
  linarith [Fin.sum_univ_succ f, Fin.sum_univ_castSucc f]

private theorem grid_area {B : Rectangle} {m n : ℕ} {x : Fin (m+1) → ℝ} {y : Fin (n+1) → ℝ}
    (hx : StrictMono x) (hy : StrictMono y) (hl : x 0 = B.left) (hr : x (Fin.last m) = B.right)
    (hb : y 0 = B.bottom) (ht : y (Fin.last n) = B.top) :
    (∑ p, (grid x y hx hy p).area) = B.area := by
  rw [Fintype.sum_prod_type]
  change (∑ i : Fin m, ∑ j : Fin n, (x i.succ - x i.castSucc) * (y j.succ - y j.castSucc)) = _
  simp_rw [← mul_sum, ← sum_mul, sum_differences, hl, hr, hb, ht]
  rfl

private noncomputable def equallySpaced (a d : ℝ) (n : ℕ) (i : Fin (n+1)) : ℝ := a + i.val * (d/n)

private theorem equallySpaced_strictMono (a d : ℝ) {n : ℕ} (hd : 0 < d) (hn : 0 < n) :
    StrictMono (equallySpaced a d n) := by
  intro i j hij
  have h' : (i.val : ℝ) < j.val := by exact_mod_cast hij
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  exact add_lt_add_of_le_of_lt le_rfl (mul_lt_mul_of_pos_right h' (div_pos hd hn'))

private theorem equallySpaced_last (a d : ℝ) {n : ℕ} (hn : 0 < n) :
    equallySpaced a d n (Fin.last n) = a+d := by
  have h : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp [equallySpaced, mul_div_cancel₀, h]

private theorem equallySpaced_difference (a d : ℝ) {n : ℕ} (i : Fin n) :
    equallySpaced a d n i.succ - equallySpaced a d n i.castSucc = d/n := by
  simp [equallySpaced, Fin.val_succ, Fin.val_castSucc, Nat.cast_add]
  ring

private theorem choose_divisions {s d : ℝ} (hs : 0 < s) (h : s ≤ d) :
    ∃ n : ℕ, 0 < n ∧ s ≤ d/n ∧ d/n ≤ 2*s := by
  let n := ⌊d/s⌋₊
  have h₁ : 1 ≤ d/s := (le_div_iff₀ hs).2 (by simpa)
  have hn : 0 < n := Nat.floor_pos.mpr h₁
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h₂ : (n : ℝ) ≤ d/s := Nat.floor_le (zero_le_one.trans h₁)
  have h₃ : d/s < (n : ℝ)+1 := Nat.lt_floor_add_one _
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨n,hn,(le_div_iff₀ hn').2 ?_,(div_le_iff₀ hn').2 ?_⟩
  · have h' := (le_div_iff₀ hs).1 h₂
    simpa [mul_comm] using h'
  · have h' := ((div_lt_iff₀ hs).1 h₃).le
    nlinarith [mul_nonneg (sub_nonneg.mpr hn₁) hs.le]

theorem partition_atScale {B : Rectangle} {s : ℝ} (hs : 0 < s) (hw : s ≤ B.width) (hh : s ≤ B.height) :
    ∃ (m n : ℕ) (R : Fin m × Fin n → Rectangle),
      (∀ i, (R i).Fits B ∧ (R i).AtScale s) ∧
      Pairwise (fun i j => Disjoint (R i).openRegion (R j).openRegion) ∧
      (∑ i, (R i).area) = B.area := by
  obtain ⟨m,hm,hml,hmu⟩ := choose_divisions hs hw
  obtain ⟨n,hn,hnl,hnu⟩ := choose_divisions hs hh
  let x := equallySpaced B.left B.width m
  let y := equallySpaced B.bottom B.height n
  have hx : StrictMono x := equallySpaced_strictMono _ _ B.width_positive hm
  have hy : StrictMono y := equallySpaced_strictMono _ _ B.height_positive hn
  have hl : x 0 = B.left := by simp [x, equallySpaced]
  have hb : y 0 = B.bottom := by simp [y, equallySpaced]
  have hr : x (Fin.last m) = B.right := by
    change equallySpaced B.left B.width m (Fin.last m) = _
    rw [equallySpaced_last _ _ hm, width]; ring
  have ht : y (Fin.last n) = B.top := by
    change equallySpaced B.bottom B.height n (Fin.last n) = _
    rw [equallySpaced_last _ _ hn, height]; ring
  refine ⟨m,n,grid x y hx hy,?_,grid_disjoint hx hy,grid_area hx hy hl hr hb ht⟩
  intro i
  refine ⟨grid_fits hx hy hl hr hb ht i,?_⟩
  change s ≤ x i.1.succ - x i.1.castSucc ∧ x i.1.succ - x i.1.castSucc ≤ 2*s ∧
    s ≤ y i.2.succ - y i.2.castSucc ∧ y i.2.succ - y i.2.castSucc ≤ 2*s
  simp only [x, y, equallySpaced_difference]
  exact ⟨hml,hmu,hnl,hnu⟩

theorem partition_around {B Q : Rectangle} {s : ℝ} (hs : 0 < s)
    (hl : B.left+s ≤ Q.left) (hr : Q.right+s ≤ B.right)
    (hb : B.bottom+s ≤ Q.bottom) (ht : Q.top+s ≤ B.top) (hw : s ≤ Q.width) (hh : s ≤ Q.height) :
    ∃ R : Fin 3 × Fin 3 → Rectangle, R (1,1) = Q ∧
      (∀ i, (R i).Fits B ∧ s ≤ (R i).width ∧ s ≤ (R i).height) ∧
      Pairwise (fun i j => Disjoint (R i).openRegion (R j).openRegion) ∧
      (∑ i, (R i).area) = B.area := by
  let x : Fin 4 → ℝ := ![B.left,Q.left,Q.right,B.right]
  let y : Fin 4 → ℝ := ![B.bottom,Q.bottom,Q.top,B.top]
  have hxGap (i : Fin 3) : s ≤ x i.succ - x i.castSucc := by
    fin_cases i
    · change s ≤ Q.left-B.left; linarith
    · exact hw
    · change s ≤ B.right-Q.right; linarith
  have hyGap (i : Fin 3) : s ≤ y i.succ - y i.castSucc := by
    fin_cases i
    · change s ≤ Q.bottom-B.bottom; linarith
    · exact hh
    · change s ≤ B.top-Q.top; linarith
  have hx : StrictMono x := Fin.strictMono_iff_lt_succ.2 (fun i => sub_pos.mp (hs.trans_le (hxGap i)))
  have hy : StrictMono y := Fin.strictMono_iff_lt_succ.2 (fun i => sub_pos.mp (hs.trans_le (hyGap i)))
  refine ⟨grid x y hx hy,rfl,fun i => ⟨grid_fits hx hy rfl rfl rfl rfl i,hxGap i.1,hyGap i.2⟩,
    grid_disjoint hx hy,grid_area hx hy rfl rfl rfl rfl⟩

end Rectangle

end MO407222
end MO407222_Boxes
section MO407222_Repetitive

namespace MO407222.Rectangle

open Filter Finset Set
open scoped BigOperators Topology

def Superadditive (F : Rectangle → ℝ) : Prop :=
  ∀ {ι : Type} [Fintype ι] (B : Rectangle) (R : ι → Rectangle),
    (∀ i, (R i).Fits B) → Pairwise (fun i j => Disjoint (R i).openRegion (R j).openRegion) →
    (∑ i, (R i).area) = B.area → (∑ i, F (R i)) ≤ F B

def Repeats (F : Rectangle → ℝ) (c : ℝ) : Prop :=
  ∀ (A B : Rectangle) (s : ℝ), 1 ≤ s → A.AtScale s →
    c*s ≤ B.width → c*s ≤ B.height →
    ∃ Q : Rectangle, Q.Fits B ∧ Q.width = A.width ∧ Q.height = A.height ∧ F A ≤ F Q

noncomputable def normalized (F : Rectangle → ℝ) (B : Rectangle) : ℝ := F B / B.area

private theorem lower_on_large_rectangles {F : Rectangle → ℝ} (hF : Superadditive F)
    {s a : ℝ} (hs : 0 < s) (ha : ∀ B, B.AtScale s → a ≤ normalized F B)
    {B : Rectangle} (hw : s ≤ B.width) (hh : s ≤ B.height) : a ≤ normalized F B := by
  obtain ⟨m,n,R,hfit,hdisj,harea⟩ := partition_atScale hs hw hh
  apply (le_div_iff₀ B.area_positive).mpr
  calc
    a * B.area = ∑ i, a * (R i).area := by rw [← mul_sum, harea]
    _ ≤ ∑ i, F (R i) := sum_le_sum (fun i _ => (le_div_iff₀ (R i).area_positive).mp (ha _ (hfit i).2))
    _ ≤ F B := hF B R (fun i => (hfit i).1) hdisj harea

private noncomputable def centralThird (B : Rectangle) : Rectangle :=
  ⟨B.left+B.width/3,B.right-B.width/3,B.bottom+B.height/3,B.top-B.height/3,
    by have h := B.width_pos; dsimp [width]; linarith,
    by have h := B.height_pos; dsimp [height]; linarith⟩

private theorem centralThird_width (B : Rectangle) : (centralThird B).width = B.width/3 := by
  simp [centralThird, width]; ring

private theorem centralThird_height (B : Rectangle) : (centralThird B).height = B.height/3 := by
  simp [centralThird, height]; ring

private theorem add_density_from_copy {F : Rectangle → ℝ} (hF : Superadditive F) {c : ℝ} (hc : 1 ≤ c)
    (hrep : Repeats F c) {s t a : ℝ} (hs : 1 ≤ s) (ht : 0 < t) (hts : t ≤ s)
    (ha : ∀ B, B.AtScale t → a ≤ normalized F B) {A B : Rectangle} (hA : A.AtScale s)
    (hB : B.AtScale (3*c*s)) (hbetter : a ≤ normalized F A) :
    a + (1/(6*c)^2) * (normalized F A-a) ≤ normalized F B := by
  have hc' : (0 : ℝ) < c := zero_lt_one.trans_le hc
  have hs' : (0 : ℝ) < s := zero_lt_one.trans_le hs
  have hw : c*s ≤ B.width/3 := by linarith [hB.1]
  have hh : c*s ≤ B.height/3 := by linarith [hB.2.2.1]
  obtain ⟨Q,hQ,hqw,hqh,hvalue⟩ :=
    hrep A (centralThird B) s hs hA (by rwa [centralThird_width]) (by rwa [centralThird_height])
  have hpad : t ≤ c*s := hts.trans (by nlinarith)
  obtain ⟨R,hcenter,hfit,hdisj,harea⟩ := partition_around (B := B) (Q := Q) ht
    (by have h := hQ.1; change B.left+B.width/3 ≤ Q.left at h; linarith)
    (by have h := hQ.2.1; change Q.right ≤ B.right-B.width/3 at h; linarith)
    (by have h := hQ.2.2.1; change B.bottom+B.height/3 ≤ Q.bottom at h; linarith)
    (by have h := hQ.2.2.2; change Q.top ≤ B.top-B.height/3 at h; linarith)
    (by rw [hqw]; exact hts.trans hA.1) (by rw [hqh]; exact hts.trans hA.2.2.1)
  have hAq : Q.area = A.area := by simp [area, hqw, hqh]
  let gain := normalized F A - a
  have hgain : 0 ≤ gain := sub_nonneg.mpr hbetter
  let p : Fin 3 × Fin 3 := (1,1)
  have hpiece (i : Fin 3 × Fin 3) :
      a * (R i).area + (if i=p then gain * Q.area else 0) ≤ F (R i) := by
    by_cases hi : i=p
    · subst i
      rw [if_pos rfl, show R p = Q from hcenter, ← add_mul, hAq]
      have he : a+gain = normalized F A := by dsimp [gain]; ring
      rw [he, normalized, div_mul_cancel₀ _ A.area_positive.ne']
      exact hvalue
    · rw [if_neg hi, add_zero]
      exact (le_div_iff₀ (R i).area_positive).mp
        (lower_on_large_rectangles hF ht ha (hfit i).2.1 (hfit i).2.2)
  have htotal : a * B.area + gain * Q.area ≤ F B := by
    calc
      _ = ∑ i, (a * (R i).area + (if i=p then gain * Q.area else 0)) := by
        simp [sum_add_distrib, ← mul_sum, harea]
      _ ≤ ∑ i, F (R i) := sum_le_sum (fun i _ => hpiece i)
      _ ≤ F B := hF B R (fun i => (hfit i).1) hdisj harea
  have hqArea : s^2 ≤ Q.area := hAq ▸ hA.area_lower hs'.le
  have hbArea : B.area ≤ (6*c)^2*s^2 := hB.area_upper.trans (by ring_nf; rfl)
  have hcPow : 0 < (6*c)^2 := by positivity
  have hratio : 1/(6*c)^2 ≤ Q.area/B.area := by
    apply (le_div_iff₀ B.area_positive).mpr
    calc
      _ ≤ 1/(6*c)^2 * ((6*c)^2*s^2) := mul_le_mul_of_nonneg_left hbArea (by positivity)
      _ = s^2 := by field_simp
      _ ≤ _ := hqArea
  have hlower : a + Q.area/B.area * gain ≤ normalized F B := by
    refine (le_div_iff₀ B.area_positive).mpr ?_
    calc
      _ = a*B.area + gain*Q.area := by field_simp [B.area_positive.ne']
      _ ≤ F B := htotal
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right hratio hgain)).trans hlower

theorem normalized_uniform_limit {F : Rectangle → ℝ} {c M : ℝ} (hc : 1 ≤ c)
    (hF : Superadditive F) (hrep : Repeats F c) (hnonneg : ∀ B, 0 ≤ F B)
    (hbound : ∀ B, 1 ≤ B.width → 1 ≤ B.height → F B ≤ M * B.area) :
    ∃ L : ℝ, ∀ ε > 0, ∃ t ≥ (1 : ℝ), ∀ s ≥ t, ∀ B, B.AtScale s → |normalized F B - L| < ε := by
  let values (s : ℝ) := {q : ℝ | ∃ B : Rectangle, B.AtScale s ∧ normalized F B = q}
  let low (s : ℝ) := sInf (values s)
  let levels := {q : ℝ | ∃ s ≥ (1 : ℝ), low s = q}
  let L := sSup levels
  have hnonempty {s : ℝ} (hs : 1 ≤ s) : (values s).Nonempty := by
    have hs' : 0 < s/2 := by linarith
    refine ⟨normalized F (centered (s/2) hs'),centered (s/2) hs',?_,rfl⟩
    have h := centered_atScale _ hs'
    rwa [show 2*(s/2) = s by ring] at h
  have hlo : ∀ s, BddBelow (values s) := fun _ => ⟨0,by
    rintro _ ⟨B,_,rfl⟩
    exact div_nonneg (hnonneg B) B.area_positive.le⟩
  have hlow (s : ℝ) (B : Rectangle) (h : B.AtScale s) : low s ≤ normalized F B :=
    csInf_le (hlo s) ⟨B,h,rfl⟩
  have hlevels : levels.Nonempty := ⟨low 1,1,le_rfl,rfl⟩
  have hhi : BddAbove levels := ⟨M,by
    rintro _ ⟨s,hs,rfl⟩
    obtain ⟨_,B,hB,rfl⟩ := hnonempty hs
    exact (hlow s B hB).trans ((div_le_iff₀ B.area_positive).2
      (hbound B (hs.trans hB.1) (hs.trans hB.2.2.1)))⟩
  have hL (s : ℝ) (hs : 1 ≤ s) : low s ≤ L := le_csSup hhi ⟨s,hs,rfl⟩
  have hclose {δ : ℝ} (hδ : 0 < δ) : ∃ t ≥ (1 : ℝ), L-δ < low t := by
    obtain ⟨_,⟨t,ht,rfl⟩,ha⟩ := exists_lt_of_lt_csSup hlevels (sub_lt_self L hδ)
    exact ⟨t,ht,ha⟩
  refine ⟨L,fun ε hε => ?_⟩
  let α : ℝ := 1/(6*c)^2
  have hα : 0 < α := by
    have : (0 : ℝ) < c := zero_lt_one.trans_le hc
    positivity
  let δ := min ε (α*ε/2)
  have hδ : 0 < δ := lt_min hε (by positivity)
  obtain ⟨t,ht,ha⟩ := hclose hδ
  refine ⟨t,ht,fun s hst B hB => ?_⟩
  have hbase : low t ≤ normalized F B := lower_on_large_rectangles hF (by linarith)
    (hlow t) (hst.trans hB.1) (hst.trans hB.2.2.1)
  have hlower : L-ε < normalized F B := (sub_le_sub_left (min_le_left _ _) _).trans_lt (ha.trans_le hbase)
  have hupper : normalized F B < L+ε := by
    by_contra! hnot
    let C := 3*c*s
    have hC : 1 ≤ C := by
      have hs : 1 ≤ s := ht.trans hst
      dsimp [C]; nlinarith [mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr hs)]
    have hgain : low t + α*ε ≤ low C := by
      apply le_csInf (hnonempty hC)
      rintro _ ⟨D,hD,rfl⟩
      have hh : ε ≤ normalized F B - low t := by linarith [hL t ht]
      have h' := add_density_from_copy hF hc hrep (ht.trans hst) (by linarith : 0<t)
        hst (hlow t) hB hD (by linarith)
      exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left hh hα.le)).trans h'
    have hδle : δ ≤ α*ε/2 := min_le_right _ _
    have hpos : 0 < α*ε := mul_pos hα hε
    linarith [hL C hC]
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

theorem centered_tendsto_normalized {F : Rectangle → ℝ} {c M : ℝ} (hc : 1 ≤ c)
    (hF : Superadditive F) (hrep : Repeats F c) (hnonneg : ∀ B, 0 ≤ F B)
    (hbound : ∀ B, 1 ≤ B.width → 1 ≤ B.height → F B ≤ M * B.area) :
    ∃ L : ℝ, Tendsto (fun r : ℕ => normalized F (centered ((r : ℝ)+1) (by positivity))) atTop (𝓝 L) := by
  obtain ⟨L,hL⟩ := normalized_uniform_limit hc hF hrep hnonneg hbound
  refine ⟨L,Metric.tendsto_nhds.2 fun ε hε => ?_⟩
  obtain ⟨t,_,ht⟩ := hL ε hε
  obtain ⟨n,hn⟩ := exists_nat_ge t
  filter_upwards [eventually_ge_atTop n] with r hr
  have hr' : (n : ℝ) ≤ r := by exact_mod_cast hr
  simpa only [Real.dist_eq] using ht (2*((r : ℝ)+1)) (by linarith)
    (centered ((r : ℝ)+1) (by positivity)) (centered_atScale _ (by positivity))

end MO407222.Rectangle
end MO407222_Repetitive
section MO407222_Finite

namespace MO407222

open Finset OMA.S_mo_407222 SimpleGraph
open scoped BigOperators Classical ENNReal Topology

private noncomputable def coloredEdges {V : Type} [Fintype V] {k : ℕ}
    (G : SimpleGraph V) (c : V → Fin k) : Finset (Sym2 V) :=
  (monoGraph G c).edgeSet.toFinite.toFinset

private theorem mem_coloredEdges {V : Type} [Fintype V] {k : ℕ} (G : SimpleGraph V)
    (c : V → Fin k) (e : Sym2 V) : e ∈ coloredEdges G c ↔ e ∈ (monoGraph G c).edgeSet :=
  Set.Finite.mem_toFinset _

private def componentColorEquiv {V : Type} {k : ℕ} (H : SimpleGraph V) :
    {c : V → Fin k // ∀ v w, H.Adj v w → c v = c w} ≃ (H.ConnectedComponent → Fin k) where
  toFun c := Quot.lift c.val (fun _ _ h => by
    obtain ⟨p⟩ := h
    induction p with
    | nil => rfl
    | cons e _ ih => exact (c.property _ _ e).trans ih)
  invFun f := ⟨fun v => f (H.connectedComponentMk v), fun _ _ h =>
    congrArg f (ConnectedComponent.sound h.reachable)⟩
  left_inv c := Subtype.ext rfl
  right_inv f := funext (ConnectedComponent.ind fun _ => rfl)

private theorem containing_count {V : Type} [Fintype V] (G : SimpleGraph V)
    (k : ℕ) (B : Finset (Sym2 V)) (hB : (B : Set (Sym2 V)) ⊆ G.edgeSet) :
    (∑ c : V → Fin k, if B ⊆ coloredEdges G c then (1 : ℤ) else 0) =
      (k : ℤ) ^ Nat.card (fromEdgeSet (B : Set (Sym2 V))).ConnectedComponent := by
  let H := fromEdgeSet (B : Set (Sym2 V))
  have compatible (c : V → Fin k) : B ⊆ coloredEdges G c ↔ ∀ v w, H.Adj v w → c v = c w := by
    constructor
    · intro hc v w hvw
      have hm := ((fromEdgeSet_adj (s := (B : Set (Sym2 V)))).mp hvw).1
      exact ((monoGraph G c).mem_edgeSet.mp ((mem_coloredEdges G c _).mp (hc hm))).2
    · intro hc e he
      induction e using Sym2.ind with
      | h v w =>
        have adj := G.mem_edgeSet.mp (hB he)
        apply (mem_coloredEdges G c _).mpr
        exact (monoGraph G c).mem_edgeSet.mpr
          ⟨adj,hc v w ((fromEdgeSet_adj (s := (B : Set (Sym2 V)))).mpr ⟨he,adj.ne⟩)⟩
  let eqv := (Equiv.subtypeEquivRight compatible).trans (componentColorEquiv H)
  let := Fintype.ofFinite H.ConnectedComponent
  have hcard : Fintype.card {c : V → Fin k // B ⊆ coloredEdges G c} =
      k ^ Nat.card H.ConnectedComponent := by
    rw [Fintype.card_congr eqv, Nat.card_eq_fintype_card, Fintype.card_pi]
    simp
  rw [sum_boole, ← Fintype.card_subtype]
  exact_mod_cast hcard

private theorem interval_alternating_sum {α : Type} [DecidableEq α] (E A M : Finset α) (hM : M ⊆ E) :
    (∑ B ∈ E.powerset, if A ⊆ B ∧ B ⊆ M then (-1 : ℤ) ^ (B.card - A.card) else 0) =
      if A = M then 1 else 0 := by
  by_cases ham : A ⊆ M
  · rw [← sum_filter]
    have bij : (∑ B ∈ E.powerset.filter (fun B => A ⊆ B ∧ B ⊆ M),
        (-1 : ℤ) ^ (B.card - A.card)) = ∑ C ∈ (M \ A).powerset, (-1 : ℤ) ^ C.card := by
      apply sum_bij (fun B _ => B \ A)
      · intro B hB
        have hBM := ((mem_filter.mp hB).2).2
        exact mem_powerset.mpr (sdiff_subset_sdiff hBM (Subset.rfl))
      · intro B hB C hC h
        have haB := ((mem_filter.mp hB).2).1
        have haC := ((mem_filter.mp hC).2).1
        simpa only [sdiff_union_of_subset haB, sdiff_union_of_subset haC] using congrArg (· ∪ A) h
      · intro C hC
        have hc := mem_powerset.mp hC
        have hCM : C ⊆ M := hc.trans sdiff_subset
        refine ⟨A ∪ C, mem_filter.mpr ⟨mem_powerset.mpr ((union_subset ham hCM).trans hM),
          subset_union_left, union_subset ham hCM⟩, ?_⟩
        exact union_sdiff_cancel_left (disjoint_sdiff.mono_right hc)
      · intro B hB
        rw [card_sdiff_of_subset ((mem_filter.mp hB).2).1]
    rw [bij, sum_powerset_neg_one_pow_card]
    congr 1
    exact propext (sdiff_eq_empty_iff_subset.trans ⟨fun h => le_antisymm ham h, fun h => h ▸ Subset.rfl⟩)
  · have hne : A ≠ M := fun h => ham (h ▸ Subset.rfl)
    rw [if_neg hne]
    exact sum_eq_zero fun B _ => if_neg (fun h => ham (h.1.trans h.2))

private theorem exact_count {V : Type} [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (A : Finset (Sym2 V)) :
    exactEdgeCount G.edgeSet.toFinite.toFinset A k =
      ∑ c : V → Fin k, if A = coloredEdges G c then (1 : ℤ) else 0 := by
  let E := G.edgeSet.toFinite.toFinset
  have memE (e : Sym2 V) : e ∈ E ↔ e ∈ G.edgeSet := Set.Finite.mem_toFinset _
  have colored_subset (c : V → Fin k) : coloredEdges G c ⊆ E := by
    have hmono : monoGraph G c ≤ G := fun _ _ h => h.1
    intro e h
    exact (memE e).mpr (edgeSet_mono hmono ((mem_coloredEdges G c e).mp h))
  unfold exactEdgeCount
  change (∑ B ∈ E.powerset, if A ⊆ B then (-1 : ℤ) ^ (B.card - A.card) *
    (k : ℤ) ^ Nat.card (fromEdgeSet (B : Set (Sym2 V))).ConnectedComponent else 0) = _
  calc
    _ = ∑ B ∈ E.powerset, ∑ c : V → Fin k,
        if A ⊆ B ∧ B ⊆ coloredEdges G c then (-1 : ℤ) ^ (B.card - A.card) else 0 := by
      apply sum_congr rfl
      intro B hB
      by_cases h : A ⊆ B
      · rw [if_pos h, ← containing_count G k B (fun _ he =>
          (memE _).mp ((mem_powerset.mp hB) he)), mul_sum]
        exact sum_congr rfl fun c _ => by simp [h, mul_ite]
      · simp [h]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro c _
      exact interval_alternating_sum E A (coloredEdges G c) (colored_subset c)

theorem finite_edge_average {V : Type} [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (statistic : SimpleGraph V → ℚ) :
    (∑ c : V → Fin k, statistic (monoGraph G c)) / (k : ℚ)^Fintype.card V =
      edgeAverage G k statistic := by
  unfold edgeAverage
  congr 1
  let E := G.edgeSet.toFinite.toFinset
  change _ = ∑ A ∈ E.powerset, _
  have hmem (c : V → Fin k) : coloredEdges G c ∈ E.powerset := by
    have hmono : monoGraph G c ≤ G := fun _ _ h => h.1
    apply mem_powerset.mpr
    intro e h
    exact (Set.Finite.mem_toFinset _).mpr (edgeSet_mono hmono ((mem_coloredEdges G c e).mp h))
  have hgraph (c : V → Fin k) : fromEdgeSet (coloredEdges G c : Set (Sym2 V)) = monoGraph G c := by
    rw [show (coloredEdges G c : Set (Sym2 V)) = (monoGraph G c).edgeSet from
      Set.ext (mem_coloredEdges G c), fromEdgeSet_edgeSet]
  symm
  calc
    _ = ∑ A ∈ E.powerset, ∑ c : V → Fin k,
        if A = coloredEdges G c then statistic (fromEdgeSet (A : Set (Sym2 V))) else 0 := by
      apply sum_congr rfl
      intro A _
      rw [exact_count, Int.cast_sum, sum_mul]
      exact sum_congr rfl fun c _ => by split <;> simp_all
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro c _
      rw [sum_ite_eq', if_pos (hmem c), hgraph]

theorem meanOverColors_eq_edgeAverage {V : Type} [Fintype V] (G : SimpleGraph V)
    (k : ℕ) (s : Sampling) : meanOverColors s G k = edgeAverage G k (meanInGraph s) :=
  finite_edge_average G k (meanInGraph s)

theorem hasMean_spatialAnswer_of_hasMean (T : PlaneTiling) (s : Sampling) (k : ℕ)
    {m : ℝ≥0∞} (h : HasMean T s k m) : HasMean T s k (spatialAnswer T s k) := by
  have eq : spatialAnswer T s k = m := by
    unfold spatialAnswer
    have h' := h
    unfold HasMean at h'
    simp only [meanOverColors_eq_edgeAverage] at h'
    exact h'.liminf_eq
  rw [eq]
  exact h

end MO407222
end MO407222_Finite
section MO407222_Geometry

namespace MO407222.Geometry

abbrev Point := ℝ × ℝ
abbrev Site := ℤ × ℤ

def hex (x y : ℝ) : Prop :=
  |2*x + y| ≤ 3 ∧ |x + 2*y| ≤ 3 ∧ |x - y| ≤ 3

def cutHex (x y : ℝ) : Prop :=
  hex x y ∧ |x| ≤ 7/4 ∧ |y| ≤ 7/4 ∧ |x+y| ≤ 7/4

def lowerTriangle (x y : ℝ) : Prop :=
  x ≤ 5/4 ∧ y ≤ 5/4 ∧ 7/4 ≤ x + y

def upperTriangle (x y : ℝ) : Prop := lowerTriangle (3-x) (3-y)

def hexAt (i : Site) (p : Point) : Prop :=
  hex (p.1 - 3*(i.1 : ℝ)) (p.2 - 3*(i.2 : ℝ))

def cutAt (i : Site) (p : Point) : Prop :=
  cutHex (p.1 - 3*(i.1 : ℝ)) (p.2 - 3*(i.2 : ℝ))

def triangleAt (i : Site) (upper : Bool) (p : Point) : Prop :=
  if upper then upperTriangle (p.1 - 3*(i.1 : ℝ)) (p.2 - 3*(i.2 : ℝ))
  else lowerTriangle (p.1 - 3*(i.1 : ℝ)) (p.2 - 3*(i.2 : ℝ))

private theorem hex_neg (x y : ℝ) : hex (-x) (-y) ↔ hex x y := by
  simp only [hex, abs_le]
  constructor <;> intro h <;> and_intros <;> linarith

private theorem cut_neg (x y : ℝ) : cutHex (-x) (-y) ↔ cutHex x y := by
  simp only [cutHex, hex, abs_le]
  constructor <;> intro h <;> and_intros <;> linarith

private theorem box_lower_cover (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x+y ≤ 3) :
    cutHex x y ∨ cutHex (x-3) y ∨ cutHex x (y-3) ∨ lowerTriangle x y := by
  by_cases ha : 2*x+y ≤ 3
  · by_cases hb : x+2*y ≤ 3
    · by_cases hc : x+y ≤ 7/4
      · left
        simp only [cutHex, hex, abs_le]
        and_intros <;> linarith
      · right; right; right
        unfold lowerTriangle
        and_intros <;> linarith
    · by_cases hc : 5/4 ≤ y
      · right; right; left
        simp only [cutHex, hex, abs_le]
        and_intros <;> linarith
      · right; right; right
        unfold lowerTriangle
        and_intros <;> linarith
  · by_cases hb : y ≤ x
    · by_cases hc : 5/4 ≤ x
      · right; left
        simp only [cutHex, hex, abs_le]
        and_intros <;> linarith
      · right; right; right
        unfold lowerTriangle
        and_intros <;> linarith
    · by_cases hc : 5/4 ≤ y
      · right; right; left
        simp only [cutHex, hex, abs_le]
        and_intros <;> linarith
      · right; right; right
        unfold lowerTriangle
        and_intros <;> linarith

private theorem box_cover (x y : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 3) (hy : 0 ≤ y) (hy' : y ≤ 3) :
    cutHex x y ∨ cutHex (x-3) y ∨ cutHex x (y-3) ∨ cutHex (x-3) (y-3) ∨
    lowerTriangle x y ∨ upperTriangle x y := by
  by_cases h : x+y ≤ 3
  · rcases box_lower_cover x y hx hy h with h₀ | h₁ | h₂ | h₃
    · exact .inl h₀
    · exact .inr (.inl h₁)
    · exact .inr (.inr (.inl h₂))
    · exact .inr (.inr (.inr (.inr (.inl h₃))))
  · rcases box_lower_cover (3-x) (3-y) (by linarith) (by linarith) (by linarith) with
        h₀ | h₁ | h₂ | h₃
    · right; right; right; left
      apply (cut_neg _ _).mp
      simpa only [neg_sub] using h₀
    · right; right; left
      apply (cut_neg _ _).mp
      simpa only [neg_sub, sub_sub_cancel_left] using h₁
    · right; left
      apply (cut_neg _ _).mp
      simpa only [neg_sub, sub_sub_cancel_left] using h₂
    · exact .inr (.inr (.inr (.inr (.inr h₃))))

private theorem residual_bounds (x : ℝ) :
    0 ≤ x - 3*(⌊x/3⌋ : ℤ) ∧ x - 3*(⌊x/3⌋ : ℤ) ≤ 3 := by
  have h₁ := Int.floor_le (x/3)
  have h₂ := Int.lt_floor_add_one (x/3)
  constructor <;> linarith

theorem truncated_plane_coverage (p : Point) :
    (∃ i, cutAt i p) ∨ ∃ i upper, triangleAt i upper p := by
  let i := ⌊p.1/3⌋
  let j := ⌊p.2/3⌋
  let x := p.1 - 3*(i : ℝ)
  let y := p.2 - 3*(j : ℝ)
  have hx : 0 ≤ x ∧ x ≤ 3 := residual_bounds p.1
  have hy : 0 ≤ y ∧ y ≤ 3 := residual_bounds p.2
  rcases box_cover x y hx.1 hx.2 hy.1 hy.2 with h₀ | h₁ | h₂ | h₃ | h₄ | h₅
  · exact .inl ⟨(i,j), h₀⟩
  · left; refine ⟨(i+1,j), ?_⟩
    have he : p.1 - 3*((i+1 : ℤ) : ℝ) = x-3 := by simp [x]; linarith
    simpa only [cutAt, he] using h₁
  · left; refine ⟨(i,j+1), ?_⟩
    have he : p.2 - 3*((j+1 : ℤ) : ℝ) = y-3 := by simp [y]; linarith
    simpa only [cutAt, he] using h₂
  · left; refine ⟨(i+1,j+1), ?_⟩
    have he₁ : p.1 - 3*((i+1 : ℤ) : ℝ) = x-3 := by simp [x]; linarith
    have he₂ : p.2 - 3*((j+1 : ℤ) : ℝ) = y-3 := by simp [y]; linarith
    simpa only [cutAt, he₁, he₂] using h₃
  · exact .inr ⟨(i,j), false, h₄⟩
  · exact .inr ⟨(i,j), true, h₅⟩

theorem lower_triangle_in_hexagons (x y : ℝ) (h : lowerTriangle x y) :
    hex x y ∨ hex (x-3) y ∨ hex x (y-3) := by
  rcases h with ⟨hx,hy,hs⟩
  by_cases ha : 2*x+y ≤ 3
  · by_cases hb : x+2*y ≤ 3
    · left
      simp only [hex, abs_le]
      and_intros <;> linarith
    · right; right
      simp only [hex, abs_le]
      and_intros <;> linarith
  · by_cases hb : y ≤ x
    · right; left
      simp only [hex, abs_le]
      and_intros <;> linarith
    · right; right
      simp only [hex, abs_le]
      and_intros <;> linarith

theorem hex_plane_coverage (p : Point) : ∃ i, hexAt i p := by
  rcases truncated_plane_coverage p with ⟨i, hi⟩ | ⟨⟨i,j⟩, u, hu⟩
  · exact ⟨i, hi.1⟩
  · let x := p.1 - 3*(i : ℝ)
    let y := p.2 - 3*(j : ℝ)
    have hx : p.1 - 3*((i+1 : ℤ) : ℝ) = x-3 := by simp [x]; linarith
    have hy : p.2 - 3*((j+1 : ℤ) : ℝ) = y-3 := by simp [y]; linarith
    cases u
    · rcases lower_triangle_in_hexagons x y hu with h | h | h
      · exact ⟨(i,j), h⟩
      · exact ⟨(i+1,j), by simpa only [hexAt, hx] using h⟩
      · exact ⟨(i,j+1), by simpa only [hexAt, hy] using h⟩
    · rcases lower_triangle_in_hexagons (3-x) (3-y) hu with h | h | h
      · refine ⟨(i+1,j+1), ?_⟩
        have he := (hex_neg (x-3) (y-3)).mp (by simpa only [neg_sub] using h)
        simpa only [hexAt, hx, hy] using he
      · refine ⟨(i,j+1), ?_⟩
        have he := (hex_neg x (y-3)).mp (by simpa only [neg_sub, sub_sub_cancel_left] using h)
        simpa only [hexAt, hy] using he
      · refine ⟨(i+1,j), ?_⟩
        have he := (hex_neg (x-3) y).mp (by simpa only [neg_sub, sub_sub_cancel_left] using h)
        simpa only [hexAt, hx] using he

private theorem convex_band (m n a b : ℝ) :
    Convex ℝ {p : Point | a ≤ m*p.1+n*p.2 ∧ m*p.1+n*p.2 ≤ b} := by
  intro p hp q hq s t hs ht hst
  change _ ≤ _ ∧ _ ≤ _ at hp hq ⊢
  have he : m*(s • p + t • q).1+n*(s • p + t • q).2 =
      s*(m*p.1+n*p.2) + t*(m*q.1+n*q.2) := by
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  rw [he]
  constructor
  · calc a = s*a+t*a := by rw [← add_mul, hst, one_mul]
         _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hp.1 hs) (mul_le_mul_of_nonneg_left hq.1 ht)
  · calc _ ≤ s*b+t*b := add_le_add (mul_le_mul_of_nonneg_left hp.2 hs) (mul_le_mul_of_nonneg_left hq.2 ht)
         _ = b := by rw [← add_mul, hst, one_mul]

end MO407222.Geometry
end MO407222_Geometry
section MO407222_TileHex
open Set OMA.S_mo_407222
open scoped Topology Pointwise

namespace MO407222.HexTile

abbrev Pt := ℝ × ℝ

def hexV : Fin 6 → Pt := ![⟨1,1⟩, ⟨2,-1⟩, ⟨1,-2⟩, ⟨-1,-1⟩, ⟨-2,1⟩, ⟨-1,2⟩]

def hexPoly : Polygon Pt 6 := ⟨hexV⟩

lemma hexV_injective : Function.Injective hexV := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [hexV] <;> norm_num at h

private lemma collinear_det_zero {a b c : Pt} (h : Collinear ℝ ({a,b,c} : Set Pt)) :
    (b.1-a.1)*(c.2-a.2) - (b.2-a.2)*(c.1-a.1) = 0 := by
  rw [collinear_iff_exists_forall_eq_smul_vadd] at h
  obtain ⟨p₀, v, hv⟩ := h
  obtain ⟨ra, ha⟩ := hv a (by simp)
  obtain ⟨rb, hb⟩ := hv b (by simp)
  obtain ⟨rc, hc⟩ := hv c (by simp)
  have ha1 : a.1 = ra * v.1 + p₀.1 := by
    simpa [Prod.smul_fst, smul_eq_mul] using congrArg Prod.fst ha
  have ha2 : a.2 = ra * v.2 + p₀.2 := by
    simpa [Prod.smul_snd, smul_eq_mul] using congrArg Prod.snd ha
  have hb1 : b.1 = rb * v.1 + p₀.1 := by
    simpa [Prod.smul_fst, smul_eq_mul] using congrArg Prod.fst hb
  have hb2 : b.2 = rb * v.2 + p₀.2 := by
    simpa [Prod.smul_snd, smul_eq_mul] using congrArg Prod.snd hb
  have hc1 : c.1 = rc * v.1 + p₀.1 := by
    simpa [Prod.smul_fst, smul_eq_mul] using congrArg Prod.fst hc
  have hc2 : c.2 = rc * v.2 + p₀.2 := by
    simpa [Prod.smul_snd, smul_eq_mul] using congrArg Prod.snd hc
  rw [show b.1 - a.1 = (rb-ra) * v.1 from by rw [hb1, ha1]; ring,
      show b.2 - a.2 = (rb-ra) * v.2 from by rw [hb2, ha2]; ring,
      show c.1 - a.1 = (rc-ra) * v.1 from by rw [hc1, ha1]; ring,
      show c.2 - a.2 = (rc-ra) * v.2 from by rw [hc2, ha2]; ring]
  ring

lemma hexV_genuine : ∀ i : Fin 6, ¬ Collinear ℝ
    ({hexV i, hexV (finRotate 6 i), hexV (finRotate 6 (finRotate 6 i))} : Set Pt) := by
  intro i
  fin_cases i <;>
    (intro h; have := collinear_det_zero h; simp [hexV] at this; norm_num at this)

def hexReg : Set Pt := {p | |2*p.1 + p.2| ≤ 3 ∧ |p.1 + 2*p.2| ≤ 3 ∧ |p.1 - p.2| ≤ 3}

def hexRegOpen : Set Pt := {p | |2*p.1 + p.2| < 3 ∧ |p.1 + 2*p.2| < 3 ∧ |p.1 - p.2| < 3}

theorem convex_band (m n a b : ℝ) : Convex ℝ {p : Pt | a ≤ m*p.1+n*p.2 ∧ m*p.1+n*p.2 ≤ b} := by
  intro p hp q hq s t hs ht hst
  change _ ≤ _ ∧ _ ≤ _ at hp hq ⊢
  have he : m*(s • p + t • q).1+n*(s • p + t • q).2 =
      s*(m*p.1+n*p.2) + t*(m*q.1+n*q.2) := by
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  rw [he]
  constructor
  · calc a = s*a+t*a := by rw [← add_mul, hst, one_mul]
         _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hp.1 hs) (mul_le_mul_of_nonneg_left hq.1 ht)
  · calc _ ≤ s*b+t*b := add_le_add (mul_le_mul_of_nonneg_left hp.2 hs) (mul_le_mul_of_nonneg_left hq.2 ht)
         _ = b := by rw [← add_mul, hst, one_mul]

theorem hexReg_convex : Convex ℝ hexReg := by
  have h1 := convex_band 2 1 (-3) 3
  have h2 := convex_band 1 2 (-3) 3
  have h3 := convex_band 1 (-1) (-3) 3
  have h : hexReg = ({p : Pt | -3 ≤ 2*p.1+1*p.2 ∧ 2*p.1+1*p.2 ≤ 3} ∩
      {p : Pt | -3 ≤ 1*p.1+2*p.2 ∧ 1*p.1+2*p.2 ≤ 3}) ∩
      {p : Pt | -3 ≤ 1*p.1+(-1)*p.2 ∧ 1*p.1+(-1)*p.2 ≤ 3} := by
    ext p
    simp only [hexReg, mem_inter_iff, mem_ofPred_eq, abs_le, one_mul, neg_one_mul,
      sub_eq_add_neg]
    tauto
  rw [h]
  exact (h1.inter h2).inter h3

theorem hexReg_closed : IsClosed hexReg := by
  have h : hexReg = ({p : Pt | |2*p.1+p.2| ≤ 3} ∩ {p : Pt | |p.1+2*p.2| ≤ 3}) ∩
      {p : Pt | |p.1-p.2| ≤ 3} := by
    ext p; simp only [hexReg, mem_inter_iff, mem_ofPred_eq]; tauto
  rw [h]
  refine IsClosed.inter (IsClosed.inter ?_ ?_) ?_
  · exact isClosed_le (by fun_prop) continuous_const
  · exact isClosed_le (by fun_prop) continuous_const
  · exact isClosed_le (by fun_prop) continuous_const

private lemma abs_sub_le_add (a b : ℝ) : |a - b| ≤ |a| + |b| := by
  simpa [sub_eq_add_neg] using abs_add_le a (-b)

theorem hexReg_bounded : Bornology.IsBounded hexReg := by
  refine (Metric.isBounded_closedBall (x := (0 : Pt)) (r := 3)).subset ?_
  intro p hp
  simp only [hexReg, mem_ofPred_eq] at hp
  obtain ⟨h1, h2, h3⟩ := hp
  have hx : |p.1| ≤ 2 := by
    have e : 3*p.1 = (2*p.1+p.2) + (p.1-p.2) := by ring
    have h3x : |3*p.1| ≤ 6 := by
      rw [e]
      calc |(2*p.1+p.2) + (p.1-p.2)| ≤ |2*p.1+p.2| + |p.1-p.2| := abs_add_le _ _
        _ ≤ 6 := by linarith
    have h3 : |3*p.1| = 3*|p.1| := by rw [abs_mul]; norm_num
    rw [h3] at h3x; linarith
  have hy : |p.2| ≤ 2 := by
    have e : 3*p.2 = (p.1+2*p.2) - (p.1-p.2) := by ring
    have h3y : |3*p.2| ≤ 6 := by
      rw [e]
      calc |(p.1+2*p.2) - (p.1-p.2)| ≤ |p.1+2*p.2| + |p.1-p.2| := abs_sub_le_add _ _
        _ ≤ 6 := by linarith
    have h3 : |3*p.2| = 3*|p.2| := by rw [abs_mul]; norm_num
    rw [h3] at h3y; linarith
  rw [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  simp only [Prod.fst_zero, Prod.snd_zero, sub_zero, max_le_iff]
  exact ⟨by linarith, by linarith⟩

private lemma push_out {c : ℝ} (hc : 0 < c) {m n : ℝ} {S : Set Pt}
    (hS : S ⊆ {q : Pt | |m*q.1 + n*q.2| ≤ c}) {p : Pt} (hint : p ∈ interior S)
    {v : Pt} (hv : m*v.1 + n*v.2 = 1) (heq : |m*p.1 + n*p.2| = c) : False := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior p hint
  have hεpos : 0 < ε := hε
  set K : ℝ := |v.1| + |v.2| + 1 with hK
  have hKpos : 0 < K := by have a := abs_nonneg v.1; have b := abs_nonneg v.2; simp only [hK]; linarith
  have hvK1 : |v.1| ≤ K := by simp only [hK]; linarith [abs_nonneg v.2]
  have hvK2 : |v.2| ≤ K := by simp only [hK]; linarith [abs_nonneg v.1]
  set δ : ℝ := ε / (2*K) with hδ
  have hδpos : 0 < δ := by simp only [hδ]; positivity
  have hδK : δ * K = ε/2 := by simp only [hδ]; field_simp
  have key : ∀ s : ℝ, (s = 1 ∨ s = -1) → m*p.1 + n*p.2 = s*c → False := by
    intro s hs hLc
    have hsabs : |s| = 1 := by rcases hs with h | h <;> rw [h] <;> norm_num
    set q : Pt := (p.1 + s*δ*v.1, p.2 + s*δ*v.2) with hq
    have hmem : q ∈ Metric.ball p ε := by
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      have e1 : q.1 - p.1 = s*δ*v.1 := by simp only [hq]; ring
      have e2 : q.2 - p.2 = s*δ*v.2 := by simp only [hq]; ring
      rw [e1, e2]
      refine max_lt ?_ ?_
      · have hh : |s * δ * v.1| = δ * |v.1| := by
          rw [abs_mul, abs_mul, hsabs, abs_of_pos hδpos]; ring
        rw [hh]; nlinarith
      · have hh : |s * δ * v.2| = δ * |v.2| := by
          rw [abs_mul, abs_mul, hsabs, abs_of_pos hδpos]; ring
        rw [hh]; nlinarith
    have hb : |m*q.1 + n*q.2| ≤ c := hS (interior_subset (hball hmem))
    have eL : m*q.1 + n*q.2 = (m*p.1 + n*p.2) + s*δ*(m*v.1 + n*v.2) := by
      simp only [hq]; ring
    rw [eL, hv, mul_one] at hb
    rw [hLc, show s*c + s*δ = s*(c+δ) by ring, abs_mul,
      abs_of_pos (by linarith : (0:ℝ) < c + δ), hsabs, one_mul] at hb
    linarith
  rcases abs_eq (le_of_lt hc) |>.1 heq with h | h
  · exact key 1 (Or.inl rfl) (by simpa using h)
  · exact key (-1) (Or.inr rfl) (by rw [h]; ring)

theorem hexReg_interior : interior hexReg = hexRegOpen := by
  apply Subset.antisymm
  · intro p hp
    have hpR : p ∈ hexReg := interior_subset hp
    simp only [hexReg, mem_ofPred_eq] at hpR
    obtain ⟨h1, h2, h3⟩ := hpR
    refine ⟨?_, ?_, ?_⟩
    · by_contra hlt
      refine push_out (c := 3) (m := 2) (n := 1) (by norm_num) (S := hexReg) ?_ hp
        (v := (1/2, 0)) (by norm_num) ?_
      · intro q hq; simpa using hq.1
      · simpa using (le_antisymm h1 (not_lt.1 hlt))
    · by_contra hlt
      refine push_out (c := 3) (m := 1) (n := 2) (by norm_num) (S := hexReg) ?_ hp
        (v := (0, 1/2)) (by norm_num) ?_
      · intro q hq; simpa using hq.2.1
      · simpa using (le_antisymm h2 (not_lt.1 hlt))
    · by_contra hlt
      refine push_out (c := 3) (m := 1) (n := -1) (by norm_num) (S := hexReg) ?_ hp
        (v := (1, 0)) (by norm_num) ?_
      · intro q hq
        have h' : |(1:ℝ)*q.1 + (-1)*q.2| ≤ 3 := by
          rw [show (1:ℝ)*q.1 + (-1)*q.2 = q.1 - q.2 by ring]; exact hq.2.2
        exact h'
      · have h' : |(1:ℝ)*p.1 + (-1)*p.2| = 3 := by
          rw [show (1:ℝ)*p.1 + (-1)*p.2 = p.1 - p.2 by ring]
          exact le_antisymm h3 (not_lt.1 hlt)
        exact h'
  · intro p hp
    simp only [hexRegOpen, mem_ofPred_eq] at hp
    obtain ⟨h1, h2, h3⟩ := hp
    set δ : ℝ := min (3 - |2*p.1+p.2|) (min (3 - |p.1+2*p.2|) (3 - |p.1-p.2|)) with hδdef
    have hδ1 : 0 < 3 - |2*p.1+p.2| := by linarith
    have hδ2 : 0 < 3 - |p.1+2*p.2| := by linarith
    have hδ3 : 0 < 3 - |p.1-p.2| := by linarith
    have hδ : 0 < δ := by simp only [hδdef]; exact lt_min hδ1 (lt_min hδ2 hδ3)
    have hδA : δ ≤ 3 - |2*p.1+p.2| := by simp only [hδdef]; exact min_le_left _ _
    have hδB : δ ≤ 3 - |p.1+2*p.2| := by
      simp only [hδdef]; exact le_trans (min_le_right _ _) (min_le_left _ _)
    have hδC : δ ≤ 3 - |p.1-p.2| := by
      simp only [hδdef]; exact le_trans (min_le_right _ _) (min_le_right _ _)
    have hsub : Metric.ball p (δ/3) ⊆ hexReg := by
      intro q hq
      simp only [hexReg, mem_ofPred_eq]
      have hd : max |q.1 - p.1| |q.2 - p.2| < δ/3 := by
        simpa [Metric.mem_ball, Prod.dist_eq, Real.dist_eq] using hq
      have hd1 : |q.1 - p.1| < δ/3 := lt_of_le_of_lt (le_max_left _ _) hd
      have hd2 : |q.2 - p.2| < δ/3 := lt_of_le_of_lt (le_max_right _ _) hd
      refine ⟨?_, ?_, ?_⟩
      · have e : 2*q.1 + q.2 = (2*p.1+p.2) + (2*(q.1-p.1) + (q.2-p.2)) := by ring
        rw [e]
        calc |(2*p.1+p.2) + (2*(q.1-p.1) + (q.2-p.2))|
            ≤ |2*p.1+p.2| + |2*(q.1-p.1) + (q.2-p.2)| := abs_add_le _ _
          _ ≤ |2*p.1+p.2| + (2*|q.1-p.1| + |q.2-p.2|) := by
              have h2' : |2*(q.1-p.1) + (q.2-p.2)| ≤ 2*|q.1-p.1| + |q.2-p.2| := by
                refine (abs_add_le _ _).trans (le_of_eq ?_)
                rw [abs_mul]; norm_num
              linarith
          _ ≤ |2*p.1+p.2| + δ := by linarith
          _ ≤ 3 := by linarith
      · have e : q.1 + 2*q.2 = (p.1+2*p.2) + ((q.1-p.1) + 2*(q.2-p.2)) := by ring
        rw [e]
        calc |(p.1+2*p.2) + ((q.1-p.1) + 2*(q.2-p.2))|
            ≤ |p.1+2*p.2| + |(q.1-p.1) + 2*(q.2-p.2)| := abs_add_le _ _
          _ ≤ |p.1+2*p.2| + (|q.1-p.1| + 2*|q.2-p.2|) := by
              have h2' : |(q.1-p.1) + 2*(q.2-p.2)| ≤ |q.1-p.1| + 2*|q.2-p.2| := by
                refine (abs_add_le _ _).trans (le_of_eq ?_)
                rw [abs_mul]; norm_num
              linarith
          _ ≤ |p.1+2*p.2| + δ := by linarith
          _ ≤ 3 := by linarith
      · have e : q.1 - q.2 = (p.1-p.2) + ((q.1-p.1) - (q.2-p.2)) := by ring
        rw [e]
        calc |(p.1-p.2) + ((q.1-p.1) - (q.2-p.2))|
            ≤ |p.1-p.2| + |(q.1-p.1) - (q.2-p.2)| := abs_add_le _ _
          _ ≤ |p.1-p.2| + (|q.1-p.1| + |q.2-p.2|) := by
              have := abs_sub_le_add (q.1-p.1) (q.2-p.2); linarith
          _ ≤ |p.1-p.2| + δ := by linarith
          _ ≤ 3 := by linarith
    exact mem_interior_iff_mem_nhds.mpr
      (Filter.mem_of_superset (Metric.ball_mem_nhds p (by linarith)) hsub)

theorem hexReg_frontier : frontier hexReg = hexReg \ hexRegOpen := by
  rw [frontier, hexReg_closed.closure_eq, hexReg_interior]

theorem hexReg_zero_mem_interior : (0 : Pt) ∈ interior hexReg := by
  rw [hexReg_interior]
  simp only [hexRegOpen, mem_ofPred_eq]
  norm_num

theorem hexReg_closure_interior : closure (interior hexReg) = hexReg := by
  rw [hexReg_convex.closure_interior_eq_closure_of_nonempty_interior ⟨0, hexReg_zero_mem_interior⟩,
    hexReg_closed.closure_eq]

theorem windowBox_convex : Convex ℝ (windowBox 1 : Set Pt) := convex_Icc _ _

theorem windowBox_interior_nonempty : (interior (windowBox 1 : Set Pt)).Nonempty := by
  refine ⟨0, mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset
    (Metric.ball_mem_nhds (0 : Pt) one_pos) ?_)⟩
  intro p hp
  rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hp
  simp only [Prod.fst_zero, Prod.snd_zero, sub_zero, max_lt_iff] at hp
  have h1 := abs_lt.1 hp.1
  have h2 := abs_lt.1 hp.2
  simp only [windowBox, mem_Icc, Prod.le_def]
  norm_num
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

theorem windowBox_bounded : Bornology.IsBounded (windowBox 1 : Set Pt) := by
  refine (Metric.isBounded_closedBall (x := (0 : Pt)) (r := 2)).subset ?_
  intro p hp
  simp only [windowBox, mem_Icc, Prod.le_def] at hp
  norm_num at hp
  rw [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  simp only [Prod.fst_zero, Prod.snd_zero, sub_zero, max_le_iff]
  refine ⟨?_, ?_⟩ <;> rw [abs_le] <;> constructor <;> linarith [hp.1.1, hp.1.2, hp.2.1, hp.2.2]

theorem hexReg_closedDisk : Nonempty (hexReg ≃ₜ ↥(windowBox 1)) := by
  obtain ⟨e, -, h2, -⟩ := exists_homeomorph_image_eq (s := hexReg) (t := (windowBox 1 : Set Pt))
    hexReg_convex ⟨0, hexReg_zero_mem_interior⟩
    ((NormedSpace.isVonNBounded_iff ℝ).mpr hexReg_bounded)
    windowBox_convex windowBox_interior_nonempty
    ((NormedSpace.isVonNBounded_iff ℝ).mpr windowBox_bounded)
  have himg : e '' hexReg = (windowBox 1 : Set Pt) := by
    have h := h2
    simp only [windowBox] at h ⊢
    rwa [hexReg_closed.closure_eq, isClosed_Icc.closure_eq] at h
  have hf : ∀ x : ↥hexReg, e (x : Pt) ∈ (windowBox 1 : Set Pt) := by
    intro x
    rw [← himg]
    exact mem_image_of_mem e x.2
  have hg : ∀ y : ↥(windowBox 1), e.symm (y : Pt) ∈ hexReg := by
    intro y
    have hy : (y : Pt) ∈ e '' hexReg := by rw [himg]; exact y.2
    obtain ⟨x, hx, hxe⟩ := hy
    rw [← hxe]
    simpa using hx
  refine ⟨{ toFun := fun x => ⟨e x, hf x⟩
            invFun := fun y => ⟨e.symm y, hg y⟩
            left_inv := fun x => Subtype.ext (by simp)
            right_inv := fun y => Subtype.ext (by simp)
            continuous_toFun := Continuous.subtype_mk
              (e.continuous.comp continuous_subtype_val) hf
            continuous_invFun := Continuous.subtype_mk
              (e.symm.continuous.comp continuous_subtype_val) hg }⟩

lemma finRotate_six : ∀ i : Fin 6, finRotate 6 i = i + 1 := by decide

lemma hexV_rot (i : Fin 6) : hexV (finRotate 6 i) = hexV (i + 1) := by rw [finRotate_six]

lemma mem_segment_iff (a b p : Pt) :
    p ∈ segment ℝ a b ↔ ∃ t ∈ Icc (0:ℝ) 1, (1-t) • a + t • b = p := by
  rw [segment_eq_image_lineMap]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t, ht, by rw [AffineMap.lineMap_apply_module]⟩
  · rintro ⟨t, ht, h⟩
    exact ⟨t, ht, by rw [AffineMap.lineMap_apply_module, h]⟩

lemma hexV_mem (i : Fin 6) : hexV i ∈ hexReg := by
  fin_cases i <;> simp only [hexV, hexReg, mem_ofPred_eq] <;> norm_num

lemma edge_subset_frontier (i : Fin 6) :
    segment ℝ (hexV i) (hexV (i + 1)) ⊆ hexReg \ hexRegOpen := by
  intro p hp
  refine ⟨hexReg_convex.segment_subset (hexV_mem i) (hexV_mem (i+1)) hp, ?_⟩
  rw [mem_segment_iff] at hp
  obtain ⟨t, ht, hpt⟩ := hp
  fin_cases i
  · have hx : p.1 = 1 + t := by
      rw [← hpt]; simp [hexV]; ring
    have hy : p.2 = 1 - 2*t := by
      rw [← hpt]; simp [hexV]; ring
    intro hopen
    simp only [hexRegOpen, mem_ofPred_eq] at hopen
    rw [show 2*p.1 + p.2 = 3 by rw [hx, hy]; ring] at hopen
    norm_num at hopen
  · have hx : p.1 = 2 - t := by
      rw [← hpt]; simp [hexV]; ring
    have hy : p.2 = -1 - t := by
      rw [← hpt]; simp [hexV]; ring
    intro hopen
    simp only [hexRegOpen, mem_ofPred_eq] at hopen
    rw [show p.1 - p.2 = 3 by rw [hx, hy]; ring] at hopen
    norm_num at hopen
  · have hx : p.1 = 1 - 2*t := by
      rw [← hpt]; simp [hexV]; ring
    have hy : p.2 = -2 + t := by
      rw [← hpt]; simp [hexV]; ring
    intro hopen
    simp only [hexRegOpen, mem_ofPred_eq] at hopen
    rw [show p.1 + 2*p.2 = -3 by rw [hx, hy]; ring] at hopen
    norm_num at hopen
  · have hx : p.1 = -1 - t := by
      rw [← hpt]; simp [hexV]; ring
    have hy : p.2 = -1 + 2*t := by
      rw [← hpt]; simp [hexV]; ring
    intro hopen
    simp only [hexRegOpen, mem_ofPred_eq] at hopen
    rw [show 2*p.1 + p.2 = -3 by rw [hx, hy]; ring] at hopen
    norm_num at hopen
  · have hx : p.1 = -2 + t := by
      rw [← hpt]; simp [hexV]; ring
    have hy : p.2 = 1 + t := by
      rw [← hpt]; simp [hexV]; ring
    intro hopen
    simp only [hexRegOpen, mem_ofPred_eq] at hopen
    rw [show p.1 - p.2 = -3 by rw [hx, hy]; ring] at hopen
    norm_num at hopen
  · have hx : p.1 = -1 + 2*t := by
      rw [← hpt]; simp [hexV]; ring
    have hy : p.2 = 2 - t := by
      rw [← hpt]; simp [hexV]; ring
    intro hopen
    simp only [hexRegOpen, mem_ofPred_eq] at hopen
    rw [show p.1 + 2*p.2 = 3 by rw [hx, hy]; ring] at hopen
    norm_num at hopen

lemma frontier_subset_edges :
    hexReg \ hexRegOpen ⊆ ⋃ i : Fin 6, segment ℝ (hexV i) (hexV (i + 1)) := by
  rintro p ⟨hp, hnopen⟩
  simp only [hexReg, mem_ofPred_eq] at hp
  obtain ⟨h1, h2, h3⟩ := hp
  simp only [hexRegOpen, mem_ofPred_eq] at hnopen
  obtain ⟨h1a, h1b⟩ := abs_le.1 h1
  obtain ⟨h2a, h2b⟩ := abs_le.1 h2
  obtain ⟨h3a, h3b⟩ := abs_le.1 h3
  have hcases : |2*p.1 + p.2| = 3 ∨ |p.1 + 2*p.2| = 3 ∨ |p.1 - p.2| = 3 := by
    by_contra h
    simp only [not_or] at h
    exact hnopen ⟨lt_of_le_of_ne h1 h.1, lt_of_le_of_ne h2 h.2.1,
      lt_of_le_of_ne h3 h.2.2⟩
  rcases hcases with hL1 | hL2 | hL3
  · rcases (abs_eq (by norm_num : (0:ℝ) ≤ 3)).1 hL1 with h | h
    · refine mem_iUnion.2 ⟨⟨0, by norm_num⟩, ?_⟩
      rw [mem_segment_iff]
      refine ⟨p.1 - 1, ⟨by linarith, by linarith⟩, ?_⟩
      ext <;> simp [hexV, smul_eq_mul] <;> linarith
    · refine mem_iUnion.2 ⟨⟨3, by norm_num⟩, ?_⟩
      rw [mem_segment_iff]
      refine ⟨-1 - p.1, ⟨by linarith, by linarith⟩, ?_⟩
      ext <;> simp [hexV, smul_eq_mul] <;> linarith
  · rcases (abs_eq (by norm_num : (0:ℝ) ≤ 3)).1 hL2 with h | h
    · refine mem_iUnion.2 ⟨⟨5, by norm_num⟩, ?_⟩
      rw [mem_segment_iff]
      refine ⟨(p.1 + 1)/2, ⟨by linarith, by linarith⟩, ?_⟩
      ext <;> simp [hexV, smul_eq_mul] <;> linarith
    · refine mem_iUnion.2 ⟨⟨2, by norm_num⟩, ?_⟩
      rw [mem_segment_iff]
      refine ⟨(1 - p.1)/2, ⟨by linarith, by linarith⟩, ?_⟩
      ext <;> simp [hexV, smul_eq_mul] <;> linarith
  · rcases (abs_eq (by norm_num : (0:ℝ) ≤ 3)).1 hL3 with h | h
    · refine mem_iUnion.2 ⟨⟨1, by norm_num⟩, ?_⟩
      rw [mem_segment_iff]
      refine ⟨2 - p.1, ⟨by linarith, by linarith⟩, ?_⟩
      ext <;> simp [hexV, smul_eq_mul] <;> linarith
    · refine mem_iUnion.2 ⟨⟨4, by norm_num⟩, ?_⟩
      rw [mem_segment_iff]
      refine ⟨p.1 + 2, ⟨by linarith, by linarith⟩, ?_⟩
      ext <;> simp [hexV, smul_eq_mul] <;> linarith

theorem hexReg_boundary : frontier hexReg = hexPoly.boundary ℝ := by
  rw [hexReg_frontier]
  apply Subset.antisymm
  · intro p hp
    have h := frontier_subset_edges hp
    simpa only [mem_iUnion, Polygon.boundary, Polygon.edgeSet, hexPoly,
      affineSegment_eq_segment, hexV_rot] using h
  · intro p hp
    simp only [mem_iUnion, Polygon.boundary, Polygon.edgeSet, hexPoly,
      affineSegment_eq_segment, hexV_rot] at hp
    obtain ⟨i, hi⟩ := hp
    exact edge_subset_frontier i hi

def hexTile : Tile where
  sideCount := 6
  atLeastThree := by norm_num
  polygon := hexPoly
  distinctCorners := hexV_injective
  genuineCorners := hexV_genuine
  region := hexReg
  closedDisk := hexReg_closedDisk
  regularRegion := hexReg_closure_interior
  boundaryEq := hexReg_boundary

def dodecVq : Fin 12 → ℚ × ℚ :=
  ![(-5/4,-1/2), (-1/2,-5/4), (1/2,-7/4), (5/4,-7/4), (7/4,-5/4), (7/4,-1/2),
    (5/4,1/2), (1/2,5/4), (-1/2,7/4), (-5/4,7/4), (-7/4,5/4), (-7/4,1/2)]

def dodecV (i : Fin 12) : Pt := ((dodecVq i).1, (dodecVq i).2)

def dodecPoly : Polygon Pt 12 := ⟨dodecV⟩

lemma dodecVq_injective : Function.Injective dodecVq := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [dodecVq] <;> norm_num at h

lemma dodecV_injective : Function.Injective dodecV := by
  intro i j h
  have h1 : (dodecVq i).1 = (dodecVq j).1 := by
    have hh := congrArg Prod.fst h
    simp only [dodecV] at hh
    exact_mod_cast hh
  have h2 : (dodecVq i).2 = (dodecVq j).2 := by
    have hh := congrArg Prod.snd h
    simp only [dodecV] at hh
    exact_mod_cast hh
  exact dodecVq_injective (Prod.ext h1 h2)

lemma finRotate_twelve : ∀ i : Fin 12, finRotate 12 i = i + 1 := by decide

lemma dodecV_rot (i : Fin 12) : dodecV (finRotate 12 i) = dodecV (i + 1) := by
  rw [finRotate_twelve]

lemma dodecV_genuine : ∀ i : Fin 12, ¬ Collinear ℝ
    ({dodecV i, dodecV (finRotate 12 i), dodecV (finRotate 12 (finRotate 12 i))} : Set Pt) := by
  intro i
  fin_cases i <;>
    (intro h; have := collinear_det_zero h; simp [dodecV, dodecVq] at this; norm_num at this)

def dodecReg : Set Pt := {p | |2*p.1 + p.2| ≤ 3 ∧ |p.1 + 2*p.2| ≤ 3 ∧ |p.1 - p.2| ≤ 3 ∧
  |p.1| ≤ 7/4 ∧ |p.2| ≤ 7/4 ∧ |p.1 + p.2| ≤ 7/4}

def dodecOpen : Set Pt := {p | |2*p.1 + p.2| < 3 ∧ |p.1 + 2*p.2| < 3 ∧ |p.1 - p.2| < 3 ∧
  |p.1| < 7/4 ∧ |p.2| < 7/4 ∧ |p.1 + p.2| < 7/4}

theorem dodecReg_convex : Convex ℝ dodecReg := by
  intro p hp q hq s t hs ht hst
  simp only [dodecReg, mem_ofPred_eq] at hp hq ⊢
  obtain ⟨hp1, hp2, hp3, hp4, hp5, hp6⟩ := hp
  obtain ⟨hq1, hq2, hq3, hq4, hq5, hq6⟩ := hq
  have hsp : ∀ x : ℝ, s * |x| = |s * x| := by
    intro x; rw [abs_mul, abs_of_nonneg hs]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have e : 2*(s • p + t • q).1 + (s • p + t • q).2 = s*(2*p.1+p.2) + t*(2*q.1+q.2) := by
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    rw [e]
    calc |s*(2*p.1+p.2) + t*(2*q.1+q.2)|
        ≤ |s*(2*p.1+p.2)| + |t*(2*q.1+q.2)| := abs_add_le _ _
      _ = s * |2*p.1+p.2| + t * |2*q.1+q.2| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht]
      _ ≤ s * 3 + t * 3 := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_left hp1 hs
          · exact mul_le_mul_of_nonneg_left hq1 ht
      _ = 3 := by rw [← add_mul, hst, one_mul]
  · have e : (s • p + t • q).1 + 2*(s • p + t • q).2 = s*(p.1+2*p.2) + t*(q.1+2*q.2) := by
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    rw [e]
    calc |s*(p.1+2*p.2) + t*(q.1+2*q.2)|
        ≤ |s*(p.1+2*p.2)| + |t*(q.1+2*q.2)| := abs_add_le _ _
      _ = s * |p.1+2*p.2| + t * |q.1+2*q.2| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht]
      _ ≤ s * 3 + t * 3 := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_left hp2 hs
          · exact mul_le_mul_of_nonneg_left hq2 ht
      _ = 3 := by rw [← add_mul, hst, one_mul]
  · have e : (s • p + t • q).1 - (s • p + t • q).2 = s*(p.1-p.2) + t*(q.1-q.2) := by
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    rw [e]
    calc |s*(p.1-p.2) + t*(q.1-q.2)|
        ≤ |s*(p.1-p.2)| + |t*(q.1-q.2)| := abs_add_le _ _
      _ = s * |p.1-p.2| + t * |q.1-q.2| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht]
      _ ≤ s * 3 + t * 3 := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_left hp3 hs
          · exact mul_le_mul_of_nonneg_left hq3 ht
      _ = 3 := by rw [← add_mul, hst, one_mul]
  · have e : (s • p + t • q).1 = s*(p.1) + t*(q.1) := by
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    rw [e]
    calc |s*(p.1) + t*(q.1)|
        ≤ |s*(p.1)| + |t*(q.1)| := abs_add_le _ _
      _ = s * |p.1| + t * |q.1| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht]
      _ ≤ s * (7/4) + t * (7/4) := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_left hp4 hs
          · exact mul_le_mul_of_nonneg_left hq4 ht
      _ = 7/4 := by rw [← add_mul, hst, one_mul]
  · have e : (s • p + t • q).2 = s*(p.2) + t*(q.2) := by
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    rw [e]
    calc |s*(p.2) + t*(q.2)|
        ≤ |s*(p.2)| + |t*(q.2)| := abs_add_le _ _
      _ = s * |p.2| + t * |q.2| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht]
      _ ≤ s * (7/4) + t * (7/4) := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_left hp5 hs
          · exact mul_le_mul_of_nonneg_left hq5 ht
      _ = 7/4 := by rw [← add_mul, hst, one_mul]
  · have e : (s • p + t • q).1 + (s • p + t • q).2 = s*(p.1+p.2) + t*(q.1+q.2) := by
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    rw [e]
    calc |s*(p.1+p.2) + t*(q.1+q.2)|
        ≤ |s*(p.1+p.2)| + |t*(q.1+q.2)| := abs_add_le _ _
      _ = s * |p.1+p.2| + t * |q.1+q.2| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht]
      _ ≤ s * (7/4) + t * (7/4) := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_left hp6 hs
          · exact mul_le_mul_of_nonneg_left hq6 ht
      _ = 7/4 := by rw [← add_mul, hst, one_mul]

theorem dodecReg_closed : IsClosed dodecReg := by
  have hcont : Continuous fun p : Pt =>
      (|2*p.1+p.2|, |p.1+2*p.2|, |p.1-p.2|, |p.1|, |p.2|, |p.1+p.2|) := by fun_prop
  have h : dodecReg = (fun p : Pt =>
      (|2*p.1+p.2|, |p.1+2*p.2|, |p.1-p.2|, |p.1|, |p.2|, |p.1+p.2|)) ⁻¹'
      Set.Iic (3, 3, 3, 7/4, 7/4, 7/4) := by
    ext p
    simp only [dodecReg, mem_ofPred_eq, mem_preimage, mem_Iic, Prod.le_def]
  rw [h]
  exact isClosed_Iic.preimage hcont

theorem dodecReg_bounded : Bornology.IsBounded dodecReg := by
  refine (Metric.isBounded_closedBall (x := (0 : Pt)) (r := 7/4)).subset ?_
  intro p hp
  simp only [dodecReg, mem_ofPred_eq] at hp
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hp
  obtain ⟨h4a, h4b⟩ := abs_le.1 h4
  obtain ⟨h5a, h5b⟩ := abs_le.1 h5
  rw [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  simp only [Prod.fst_zero, Prod.snd_zero, sub_zero, max_le_iff]
  exact ⟨by linarith, by linarith⟩

private lemma shift_bound {m n δ : ℝ} (hmn : |m| + |n| ≤ 3) {a b : ℝ}
    (ha : |a| < δ/3) (hb : |b| < δ/3) (hδ : 0 ≤ δ) : |m*a + n*b| ≤ δ := by
  have h1 : |m*a| ≤ |m| * (δ/3) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (le_of_lt ha) (abs_nonneg m)
  have h2 : |n*b| ≤ |n| * (δ/3) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (le_of_lt hb) (abs_nonneg n)
  calc |m*a + n*b| ≤ |m*a| + |n*b| := abs_add_le _ _
    _ ≤ |m| * (δ/3) + |n| * (δ/3) := add_le_add h1 h2
    _ = (|m|+|n|) * (δ/3) := by ring
    _ ≤ 3 * (δ/3) := by
        apply mul_le_mul_of_nonneg_right hmn; linarith
    _ = δ := by ring

theorem dodecReg_interior : interior dodecReg = dodecOpen := by
  apply Subset.antisymm
  · intro p hp
    have hpR : p ∈ dodecReg := interior_subset hp
    simp only [dodecReg, mem_ofPred_eq] at hpR
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hpR
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · by_contra hlt
      refine push_out (c := 3) (m := 2) (n := 1) (by norm_num) (S := dodecReg) ?_ hp
        (v := (1/2, 0)) (by norm_num) ?_
      · intro q hq; simpa using hq.1
      · simpa using (le_antisymm h1 (not_lt.1 hlt))
    · by_contra hlt
      refine push_out (c := 3) (m := 1) (n := 2) (by norm_num) (S := dodecReg) ?_ hp
        (v := (0, 1/2)) (by norm_num) ?_
      · intro q hq; simpa using hq.2.1
      · simpa using (le_antisymm h2 (not_lt.1 hlt))
    · by_contra hlt
      refine push_out (c := 3) (m := 1) (n := -1) (by norm_num) (S := dodecReg) ?_ hp
        (v := (1, 0)) (by norm_num) ?_
      · intro q hq
        have h' : |(1:ℝ)*q.1 + (-1)*q.2| ≤ 3 := by
          rw [show (1:ℝ)*q.1 + (-1)*q.2 = q.1 - q.2 by ring]; exact hq.2.2.1
        exact h'
      · have h' : |(1:ℝ)*p.1 + (-1)*p.2| = 3 := by
          rw [show (1:ℝ)*p.1 + (-1)*p.2 = p.1 - p.2 by ring]
          exact le_antisymm h3 (not_lt.1 hlt)
        exact h'
    · by_contra hlt
      refine push_out (c := 7/4) (m := 1) (n := 0) (by norm_num) (S := dodecReg) ?_ hp
        (v := (1, 0)) (by norm_num) ?_
      · intro q hq; simpa using hq.2.2.2.1
      · simpa using (le_antisymm h4 (not_lt.1 hlt))
    · by_contra hlt
      refine push_out (c := 7/4) (m := 0) (n := 1) (by norm_num) (S := dodecReg) ?_ hp
        (v := (0, 1)) (by norm_num) ?_
      · intro q hq; simpa using hq.2.2.2.2.1
      · simpa using (le_antisymm h5 (not_lt.1 hlt))
    · by_contra hlt
      refine push_out (c := 7/4) (m := 1) (n := 1) (by norm_num) (S := dodecReg) ?_ hp
        (v := (1, 0)) (by norm_num) ?_
      · intro q hq; simpa using hq.2.2.2.2.2
      · simpa using (le_antisymm h6 (not_lt.1 hlt))
  · intro p hp
    simp only [dodecOpen, mem_ofPred_eq] at hp
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hp
    set δ : ℝ := min (3 - |2*p.1+p.2|) (min (3 - |p.1+2*p.2|)
      (min (3 - |p.1-p.2|) (min (7/4 - |p.1|) (min (7/4 - |p.2|) (7/4 - |p.1+p.2|)))))
      with hδdef
    have hδ1 : 0 < 3 - |2*p.1+p.2| := by linarith
    have hδ2 : 0 < 3 - |p.1+2*p.2| := by linarith
    have hδ3 : 0 < 3 - |p.1-p.2| := by linarith
    have hδ4 : 0 < 7/4 - |p.1| := by linarith
    have hδ5 : 0 < 7/4 - |p.2| := by linarith
    have hδ6 : 0 < 7/4 - |p.1+p.2| := by linarith
    have hδ : 0 < δ := by
      simp only [hδdef]
      exact lt_min hδ1 (lt_min hδ2 (lt_min hδ3 (lt_min hδ4 (lt_min hδ5 hδ6))))
    have hδA : δ ≤ 3 - |2*p.1+p.2| := by simp only [hδdef]; exact min_le_left _ _
    have hδB : δ ≤ 3 - |p.1+2*p.2| := by
      simp only [hδdef]; exact le_trans (min_le_right _ _) (min_le_left _ _)
    have hδC : δ ≤ 3 - |p.1-p.2| := by
      simp only [hδdef]
      exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
    have hδD : δ ≤ 7/4 - |p.1| := by
      simp only [hδdef]
      exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
        (le_trans (min_le_right _ _) (min_le_left _ _)))
    have hδE : δ ≤ 7/4 - |p.2| := by
      simp only [hδdef]
      exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
        (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))))
    have hδF : δ ≤ 7/4 - |p.1+p.2| := by
      simp only [hδdef]
      exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
        (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))))
    have hsub : Metric.ball p (δ/3) ⊆ dodecReg := by
      intro q hq
      simp only [dodecReg, mem_ofPred_eq]
      have hd : max |q.1 - p.1| |q.2 - p.2| < δ/3 := by
        simpa [Metric.mem_ball, Prod.dist_eq, Real.dist_eq] using hq
      have hd1 : |q.1 - p.1| < δ/3 := lt_of_le_of_lt (le_max_left _ _) hd
      have hd2 : |q.2 - p.2| < δ/3 := lt_of_le_of_lt (le_max_right _ _) hd
      have s21 : |2*(q.1-p.1) + 1*(q.2-p.2)| ≤ δ := shift_bound (by norm_num) hd1 hd2 hδ.le
      have s12 : |1*(q.1-p.1) + 2*(q.2-p.2)| ≤ δ := shift_bound (by norm_num) hd1 hd2 hδ.le
      have s1m1 : |1*(q.1-p.1) + (-1)*(q.2-p.2)| ≤ δ := shift_bound (by norm_num) hd1 hd2 hδ.le
      have s10 : |1*(q.1-p.1) + 0*(q.2-p.2)| ≤ δ := shift_bound (by norm_num) hd1 hd2 hδ.le
      have s01 : |0*(q.1-p.1) + 1*(q.2-p.2)| ≤ δ := shift_bound (by norm_num) hd1 hd2 hδ.le
      have s11 : |1*(q.1-p.1) + 1*(q.2-p.2)| ≤ δ := shift_bound (by norm_num) hd1 hd2 hδ.le
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · have e : 2*q.1 + q.2 = (2*p.1+p.2) + (2*(q.1-p.1) + 1*(q.2-p.2)) := by ring
        rw [e]
        calc |(2*p.1+p.2) + (2*(q.1-p.1) + 1*(q.2-p.2))|
            ≤ |2*p.1+p.2| + |2*(q.1-p.1) + 1*(q.2-p.2)| := abs_add_le _ _
          _ ≤ |2*p.1+p.2| + δ := by linarith
          _ ≤ 3 := by linarith
      · have e : q.1 + 2*q.2 = (p.1+2*p.2) + (1*(q.1-p.1) + 2*(q.2-p.2)) := by ring
        rw [e]
        calc |(p.1+2*p.2) + (1*(q.1-p.1) + 2*(q.2-p.2))|
            ≤ |p.1+2*p.2| + |1*(q.1-p.1) + 2*(q.2-p.2)| := abs_add_le _ _
          _ ≤ |p.1+2*p.2| + δ := by linarith
          _ ≤ 3 := by linarith
      · have e : q.1 - q.2 = (p.1-p.2) + (1*(q.1-p.1) + (-1)*(q.2-p.2)) := by ring
        rw [e]
        calc |(p.1-p.2) + (1*(q.1-p.1) + (-1)*(q.2-p.2))|
            ≤ |p.1-p.2| + |1*(q.1-p.1) + (-1)*(q.2-p.2)| := abs_add_le _ _
          _ ≤ |p.1-p.2| + δ := by linarith
          _ ≤ 3 := by linarith
      · have e : q.1 = p.1 + (1*(q.1-p.1) + 0*(q.2-p.2)) := by ring
        rw [e]
        calc |p.1 + (1*(q.1-p.1) + 0*(q.2-p.2))|
            ≤ |p.1| + |1*(q.1-p.1) + 0*(q.2-p.2)| := abs_add_le _ _
          _ ≤ |p.1| + δ := by linarith
          _ ≤ 7/4 := by linarith
      · have e : q.2 = p.2 + (0*(q.1-p.1) + 1*(q.2-p.2)) := by ring
        rw [e]
        calc |p.2 + (0*(q.1-p.1) + 1*(q.2-p.2))|
            ≤ |p.2| + |0*(q.1-p.1) + 1*(q.2-p.2)| := abs_add_le _ _
          _ ≤ |p.2| + δ := by linarith
          _ ≤ 7/4 := by linarith
      · have e : q.1 + q.2 = (p.1+p.2) + (1*(q.1-p.1) + 1*(q.2-p.2)) := by ring
        rw [e]
        calc |(p.1+p.2) + (1*(q.1-p.1) + 1*(q.2-p.2))|
            ≤ |p.1+p.2| + |1*(q.1-p.1) + 1*(q.2-p.2)| := abs_add_le _ _
          _ ≤ |p.1+p.2| + δ := by linarith
          _ ≤ 7/4 := by linarith
    exact mem_interior_iff_mem_nhds.mpr
      (Filter.mem_of_superset (Metric.ball_mem_nhds p (by linarith)) hsub)

theorem dodecReg_frontier : frontier dodecReg = dodecReg \ dodecOpen := by
  rw [frontier, dodecReg_closed.closure_eq, dodecReg_interior]

theorem dodecReg_zero_mem_interior : (0 : Pt) ∈ interior dodecReg := by
  rw [dodecReg_interior]
  simp only [dodecOpen, mem_ofPred_eq]
  norm_num

theorem dodecReg_closure_interior : closure (interior dodecReg) = dodecReg := by
  rw [dodecReg_convex.closure_interior_eq_closure_of_nonempty_interior
    ⟨0, dodecReg_zero_mem_interior⟩, dodecReg_closed.closure_eq]

theorem dodecReg_closedDisk : Nonempty (dodecReg ≃ₜ ↥(windowBox 1)) := by
  obtain ⟨e, -, h2, -⟩ := exists_homeomorph_image_eq (s := dodecReg) (t := (windowBox 1 : Set Pt))
    dodecReg_convex ⟨0, dodecReg_zero_mem_interior⟩
    ((NormedSpace.isVonNBounded_iff ℝ).mpr dodecReg_bounded)
    windowBox_convex windowBox_interior_nonempty
    ((NormedSpace.isVonNBounded_iff ℝ).mpr windowBox_bounded)
  have himg : e '' dodecReg = (windowBox 1 : Set Pt) := by
    have h := h2
    simp only [windowBox] at h ⊢
    rwa [dodecReg_closed.closure_eq, isClosed_Icc.closure_eq] at h
  have hf : ∀ x : ↥dodecReg, e (x : Pt) ∈ (windowBox 1 : Set Pt) := by
    intro x
    rw [← himg]
    exact mem_image_of_mem e x.2
  have hg : ∀ y : ↥(windowBox 1), e.symm (y : Pt) ∈ dodecReg := by
    intro y
    have hy : (y : Pt) ∈ e '' dodecReg := by rw [himg]; exact y.2
    obtain ⟨x, hx, hxe⟩ := hy
    rw [← hxe]
    simpa using hx
  exact ⟨{ toFun := fun x => ⟨e x, hf x⟩
           invFun := fun y => ⟨e.symm y, hg y⟩
           left_inv := fun x => Subtype.ext (by simp)
           right_inv := fun y => Subtype.ext (by simp)
           continuous_toFun := Continuous.subtype_mk
             (e.continuous.comp continuous_subtype_val) hf
           continuous_invFun := Continuous.subtype_mk
             (e.symm.continuous.comp continuous_subtype_val) hg }⟩

private lemma affine_const_on_seg {m n c : ℝ} {a b : Pt}
    (ha : m*a.1 + n*a.2 = c) (hb : m*b.1 + n*b.2 = c) :
    ∀ p ∈ segment ℝ a b, m*p.1 + n*p.2 = c := by
  intro p hp
  rw [mem_segment_iff] at hp
  obtain ⟨t, ht, hpt⟩ := hp
  rw [← hpt]
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  have e : m*((1-t)*a.1 + t*b.1) + n*((1-t)*a.2 + t*b.2)
      = (1-t)*(m*a.1 + n*a.2) + t*(m*b.1 + n*b.2) := by ring
  rw [e, ha, hb]; ring

lemma dodecV_mem (i : Fin 12) : dodecV i ∈ dodecReg := by
  fin_cases i <;> simp [dodecV, dodecVq, dodecReg] <;> norm_num

lemma dodec_edge_subset_frontier (i : Fin 12) :
    segment ℝ (dodecV i) (dodecV (i + 1)) ⊆ dodecReg \ dodecOpen := by
  fin_cases i
  · intro p hp
    refine ⟨dodecReg_convex.segment_subset (dodecV_mem 0) (dodecV_mem (0+1)) hp, ?_⟩
    have hL := affine_const_on_seg (m := 1) (n := 1) (c := -7/4)
      (a := dodecV 0) (b := dodecV (0+1))
      (by simp [dodecV, dodecVq]; try norm_num) (by simp [dodecV, dodecVq]; try norm_num)
    intro hopen
    simp only [dodecOpen, mem_ofPred_eq] at hopen
    have hlt := hopen.2.2.2.2.2
    have hE : p.1 + p.2 = -7/4 := by simpa using hL p hp
    rw [hE] at hlt
    norm_num at hlt
  · intro p hp
    refine ⟨dodecReg_convex.segment_subset (dodecV_mem 1) (dodecV_mem (1+1)) hp, ?_⟩
    have hL := affine_const_on_seg (m := 1) (n := 2) (c := -3)
      (a := dodecV 1) (b := dodecV (1+1))
      (by simp [dodecV, dodecVq]; try norm_num) (by simp [dodecV, dodecVq]; try norm_num)
    intro hopen
    simp only [dodecOpen, mem_ofPred_eq] at hopen
    have hlt := hopen.2.1
    have hE : p.1 + 2*p.2 = -3 := by simpa using hL p hp
    rw [hE] at hlt
    norm_num at hlt
  · intro p hp
    refine ⟨dodecReg_convex.segment_subset (dodecV_mem 2) (dodecV_mem (2+1)) hp, ?_⟩
    have hL := affine_const_on_seg (m := 0) (n := 1) (c := -7/4)
      (a := dodecV 2) (b := dodecV (2+1))
      (by simp [dodecV, dodecVq]; try norm_num) (by simp [dodecV, dodecVq]; try norm_num)
    intro hopen
    simp only [dodecOpen, mem_ofPred_eq] at hopen
    have hlt := hopen.2.2.2.2.1
    have hE : p.2 = -7/4 := by simpa using hL p hp
    rw [hE] at hlt
    norm_num at hlt
  · intro p hp
    refine ⟨dodecReg_convex.segment_subset (dodecV_mem 3) (dodecV_mem (3+1)) hp, ?_⟩
    have hL := affine_const_on_seg (m := 1) (n := -1) (c := 3)
      (a := dodecV 3) (b := dodecV (3+1))
      (by simp [dodecV, dodecVq]; try norm_num) (by simp [dodecV, dodecVq]; try norm_num)
    intro hopen
    simp only [dodecOpen, mem_ofPred_eq] at hopen
    have hlt := hopen.2.2.1
    have hE : p.1 - p.2 = 3 := by
      have h := hL p hp
      rw [show (1:ℝ)*p.1 + (-1)*p.2 = p.1 - p.2 by ring] at h
      exact h
    rw [hE] at hlt
    norm_num at hlt
  · intro p hp
    refine ⟨dodecReg_convex.segment_subset (dodecV_mem 4) (dodecV_mem (4+1)) hp, ?_⟩
    have hL := affine_const_on_seg (m := 1) (n := 0) (c := 7/4)
      (a := dodecV 4) (b := dodecV (4+1))
      (by simp [dodecV, dodecVq]; try norm_num) (by simp [dodecV, dodecVq]; try norm_num)
    intro hopen
    simp only [dodecOpen, mem_ofPred_eq] at hopen
    have hlt := hopen.2.2.2.1
    have hE : p.1 = 7/4 := by simpa using hL p hp
    rw [hE] at hlt
    norm_num at hlt
  · intro p hp
    refine ⟨dodecReg_convex.segment_subset (dodecV_mem 5) (dodecV_mem (5+1)) hp, ?_⟩
    have hL := affine_const_on_seg (m := 2) (n := 1) (c := 3)
      (a := dodecV 5) (b := dodecV (5+1))
      (by simp [dodecV, dodecVq]; try norm_num) (by simp [dodecV, dodecVq]; try norm_num)
    intro hopen
    simp only [dodecOpen, mem_ofPred_eq] at hopen
    have hlt := hopen.1
    have hE : 2*p.1 + p.2 = 3 := by simpa using hL p hp
    rw [hE] at hlt
    norm_num at hlt
  · intro p hp
    refine ⟨dodecReg_convex.segment_subset (dodecV_mem 6) (dodecV_mem (6+1)) hp, ?_⟩
    have hL := affine_const_on_seg (m := 1) (n := 1) (c := 7/4)
      (a := dodecV 6) (b := dodecV (6+1))
      (by simp [dodecV, dodecVq]; try norm_num) (by simp [dodecV, dodecVq]; try norm_num)
    intro hopen
    simp only [dodecOpen, mem_ofPred_eq] at hopen
    have hlt := hopen.2.2.2.2.2
    have hE : p.1 + p.2 = 7/4 := by simpa using hL p hp
    rw [hE] at hlt
    norm_num at hlt
  · intro p hp
    refine ⟨dodecReg_convex.segment_subset (dodecV_mem 7) (dodecV_mem (7+1)) hp, ?_⟩
    have hL := affine_const_on_seg (m := 1) (n := 2) (c := 3)
      (a := dodecV 7) (b := dodecV (7+1))
      (by simp [dodecV, dodecVq]; try norm_num) (by simp [dodecV, dodecVq]; try norm_num)
    intro hopen
    simp only [dodecOpen, mem_ofPred_eq] at hopen
    have hlt := hopen.2.1
    have hE : p.1 + 2*p.2 = 3 := by simpa using hL p hp
    rw [hE] at hlt
    norm_num at hlt
  · intro p hp
    refine ⟨dodecReg_convex.segment_subset (dodecV_mem 8) (dodecV_mem (8+1)) hp, ?_⟩
    have hL := affine_const_on_seg (m := 0) (n := 1) (c := 7/4)
      (a := dodecV 8) (b := dodecV (8+1))
      (by simp [dodecV, dodecVq]; try norm_num) (by simp [dodecV, dodecVq]; try norm_num)
    intro hopen
    simp only [dodecOpen, mem_ofPred_eq] at hopen
    have hlt := hopen.2.2.2.2.1
    have hE : p.2 = 7/4 := by simpa using hL p hp
    rw [hE] at hlt
    norm_num at hlt
  · intro p hp
    refine ⟨dodecReg_convex.segment_subset (dodecV_mem 9) (dodecV_mem (9+1)) hp, ?_⟩
    have hL := affine_const_on_seg (m := 1) (n := -1) (c := -3)
      (a := dodecV 9) (b := dodecV (9+1))
      (by simp [dodecV, dodecVq]; try norm_num) (by simp [dodecV, dodecVq]; try norm_num)
    intro hopen
    simp only [dodecOpen, mem_ofPred_eq] at hopen
    have hlt := hopen.2.2.1
    have hE : p.1 - p.2 = -3 := by
      have h := hL p hp
      rw [show (1:ℝ)*p.1 + (-1)*p.2 = p.1 - p.2 by ring] at h
      exact h
    rw [hE] at hlt
    norm_num at hlt
  · intro p hp
    refine ⟨dodecReg_convex.segment_subset (dodecV_mem 10) (dodecV_mem (10+1)) hp, ?_⟩
    have hL := affine_const_on_seg (m := 1) (n := 0) (c := -7/4)
      (a := dodecV 10) (b := dodecV (10+1))
      (by simp [dodecV, dodecVq]; try norm_num) (by simp [dodecV, dodecVq]; try norm_num)
    intro hopen
    simp only [dodecOpen, mem_ofPred_eq] at hopen
    have hlt := hopen.2.2.2.1
    have hE : p.1 = -7/4 := by simpa using hL p hp
    rw [hE] at hlt
    norm_num at hlt
  · intro p hp
    refine ⟨dodecReg_convex.segment_subset (dodecV_mem 11) (dodecV_mem (11+1)) hp, ?_⟩
    have hL := affine_const_on_seg (m := 2) (n := 1) (c := -3)
      (a := dodecV 11) (b := dodecV (11+1))
      (by simp [dodecV, dodecVq]; try norm_num) (by simp [dodecV, dodecVq]; try norm_num)
    intro hopen
    simp only [dodecOpen, mem_ofPred_eq] at hopen
    have hlt := hopen.1
    have hE : 2*p.1 + p.2 = -3 := by simpa using hL p hp
    rw [hE] at hlt
    norm_num at hlt

lemma dodec_frontier_subset_edges :
    dodecReg \ dodecOpen ⊆ ⋃ i : Fin 12, segment ℝ (dodecV i) (dodecV (i + 1)) := by
  rintro p ⟨hp, hnopen⟩
  simp only [dodecReg, mem_ofPred_eq] at hp
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hp
  simp only [dodecOpen, mem_ofPred_eq] at hnopen
  obtain ⟨h1a, h1b⟩ := abs_le.1 h1
  obtain ⟨h2a, h2b⟩ := abs_le.1 h2
  obtain ⟨h3a, h3b⟩ := abs_le.1 h3
  obtain ⟨h4a, h4b⟩ := abs_le.1 h4
  obtain ⟨h5a, h5b⟩ := abs_le.1 h5
  obtain ⟨h6a, h6b⟩ := abs_le.1 h6
  have hcases : |2*p.1 + p.2| = 3 ∨ |p.1 + 2*p.2| = 3 ∨ |p.1 - p.2| = 3 ∨
      |p.1| = 7/4 ∨ |p.2| = 7/4 ∨ |p.1 + p.2| = 7/4 := by
    by_contra hh
    simp only [not_or] at hh
    exact hnopen ⟨lt_of_le_of_ne h1 hh.1, lt_of_le_of_ne h2 hh.2.1,
      lt_of_le_of_ne h3 hh.2.2.1, lt_of_le_of_ne h4 hh.2.2.2.1,
      lt_of_le_of_ne h5 hh.2.2.2.2.1, lt_of_le_of_ne h6 hh.2.2.2.2.2⟩
  rcases hcases with hL1 | hL2 | hL3 | hL4 | hL5 | hL6
  · rcases (abs_eq (by norm_num : (0:ℝ) ≤ 3)).1 hL1 with h | h
    · refine mem_iUnion.2 ⟨⟨5, by norm_num⟩, ?_⟩
      rw [mem_segment_iff]
      refine ⟨-2*p.1 + 7/2, ?_, ?_⟩
      · constructor <;> linarith
      · ext <;> simp [dodecV, dodecVq] <;> linarith
    · refine mem_iUnion.2 ⟨⟨11, by norm_num⟩, ?_⟩
      rw [mem_segment_iff]
      refine ⟨2*p.1 + 7/2, ?_, ?_⟩
      · constructor <;> linarith
      · ext <;> simp [dodecV, dodecVq] <;> linarith
  · rcases (abs_eq (by norm_num : (0:ℝ) ≤ 3)).1 hL2 with h | h
    · refine mem_iUnion.2 ⟨⟨7, by norm_num⟩, ?_⟩
      rw [mem_segment_iff]
      refine ⟨-p.1 + 1/2, ?_, ?_⟩
      · constructor <;> linarith
      · ext <;> simp [dodecV, dodecVq] <;> linarith
    · refine mem_iUnion.2 ⟨⟨1, by norm_num⟩, ?_⟩
      rw [mem_segment_iff]
      refine ⟨p.1 + 1/2, ?_, ?_⟩
      · constructor <;> linarith
      · ext <;> simp [dodecV, dodecVq] <;> linarith
  · rcases (abs_eq (by norm_num : (0:ℝ) ≤ 3)).1 hL3 with h | h
    · refine mem_iUnion.2 ⟨⟨3, by norm_num⟩, ?_⟩
      rw [mem_segment_iff]
      refine ⟨2*p.1 - 5/2, ?_, ?_⟩
      · constructor <;> linarith
      · ext <;> simp [dodecV, dodecVq] <;> linarith
    · refine mem_iUnion.2 ⟨⟨9, by norm_num⟩, ?_⟩
      rw [mem_segment_iff]
      refine ⟨-2*p.1 - 5/2, ?_, ?_⟩
      · constructor <;> linarith
      · ext <;> simp [dodecV, dodecVq] <;> linarith
  · rcases (abs_eq (by norm_num : (0:ℝ) ≤ 7/4)).1 hL4 with h | h
    · refine mem_iUnion.2 ⟨⟨4, by norm_num⟩, ?_⟩
      rw [mem_segment_iff]
      refine ⟨(4/3)*p.2 + 5/3, ?_, ?_⟩
      · constructor <;> linarith
      · ext <;> simp [dodecV, dodecVq] <;> linarith
    · refine mem_iUnion.2 ⟨⟨10, by norm_num⟩, ?_⟩
      rw [mem_segment_iff]
      refine ⟨(-4/3)*p.2 + 5/3, ?_, ?_⟩
      · constructor <;> linarith
      · ext <;> simp [dodecV, dodecVq] <;> linarith
  · rcases (abs_eq (by norm_num : (0:ℝ) ≤ 7/4)).1 hL5 with h | h
    · refine mem_iUnion.2 ⟨⟨8, by norm_num⟩, ?_⟩
      rw [mem_segment_iff]
      refine ⟨(-4/3)*p.1 - 2/3, ?_, ?_⟩
      · constructor <;> linarith
      · ext <;> simp [dodecV, dodecVq] <;> linarith
    · refine mem_iUnion.2 ⟨⟨2, by norm_num⟩, ?_⟩
      rw [mem_segment_iff]
      refine ⟨(4/3)*p.1 - 2/3, ?_, ?_⟩
      · constructor <;> linarith
      · ext <;> simp [dodecV, dodecVq] <;> linarith
  · rcases (abs_eq (by norm_num : (0:ℝ) ≤ 7/4)).1 hL6 with h | h
    · refine mem_iUnion.2 ⟨⟨6, by norm_num⟩, ?_⟩
      rw [mem_segment_iff]
      refine ⟨(-4/3)*p.1 + 5/3, ?_, ?_⟩
      · constructor <;> linarith
      · ext <;> simp [dodecV, dodecVq] <;> linarith
    · refine mem_iUnion.2 ⟨⟨0, by norm_num⟩, ?_⟩
      rw [mem_segment_iff]
      refine ⟨(4/3)*p.1 + 5/3, ?_, ?_⟩
      · constructor <;> linarith
      · ext <;> simp [dodecV, dodecVq] <;> linarith

theorem dodecReg_boundary : frontier dodecReg = dodecPoly.boundary ℝ := by
  rw [dodecReg_frontier]
  apply Subset.antisymm
  · intro p hp
    have h := dodec_frontier_subset_edges hp
    simpa only [mem_iUnion, Polygon.boundary, Polygon.edgeSet, dodecPoly,
      affineSegment_eq_segment, dodecV_rot] using h
  · intro p hp
    simp only [mem_iUnion, Polygon.boundary, Polygon.edgeSet, dodecPoly,
      affineSegment_eq_segment, dodecV_rot] at hp
    obtain ⟨i, hi⟩ := hp
    exact dodec_edge_subset_frontier i hi

def dodecTile : Tile where
  sideCount := 12
  atLeastThree := by norm_num
  polygon := dodecPoly
  distinctCorners := dodecV_injective
  genuineCorners := dodecV_genuine
  region := dodecReg
  closedDisk := dodecReg_closedDisk
  regularRegion := dodecReg_closure_interior
  boundaryEq := dodecReg_boundary

private lemma push_out_le {c m n : ℝ} {S : Set Pt}
    (hS : S ⊆ {q : Pt | m*q.1 + n*q.2 ≤ c}) {p : Pt} (hint : p ∈ interior S)
    {v : Pt} (hv : 0 < m*v.1 + n*v.2) (heq : m*p.1 + n*p.2 = c) : False := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior p hint
  set K : ℝ := |v.1| + |v.2| + 1 with hK
  have hKpos : 0 < K := by have a := abs_nonneg v.1; have b := abs_nonneg v.2; simp only [hK]; linarith
  have hvK1 : |v.1| ≤ K := by simp only [hK]; linarith [abs_nonneg v.2]
  have hvK2 : |v.2| ≤ K := by simp only [hK]; linarith [abs_nonneg v.1]
  set δ : ℝ := ε / (2*K) with hδ
  have hδpos : 0 < δ := by simp only [hδ]; positivity
  have hδK : δ * K = ε/2 := by simp only [hδ]; field_simp
  set q : Pt := (p.1 + δ*v.1, p.2 + δ*v.2) with hq
  have hmem : q ∈ Metric.ball p ε := by
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    have e1 : q.1 - p.1 = δ*v.1 := by simp only [hq]; ring
    have e2 : q.2 - p.2 = δ*v.2 := by simp only [hq]; ring
    rw [e1, e2]
    refine max_lt ?_ ?_
    · have hh : |δ * v.1| = δ * |v.1| := by rw [abs_mul, abs_of_pos hδpos]
      rw [hh]; nlinarith
    · have hh : |δ * v.2| = δ * |v.2| := by rw [abs_mul, abs_of_pos hδpos]
      rw [hh]; nlinarith
  have hb : m*q.1 + n*q.2 ≤ c := hS (interior_subset (hball hmem))
  have eL : m*q.1 + n*q.2 = (m*p.1 + n*p.2) + δ*(m*v.1 + n*v.2) := by
    simp only [hq]; ring
  rw [eL, heq] at hb
  have : 0 < δ*(m*v.1 + n*v.2) := by nlinarith
  linarith

noncomputable def triV : Fin 3 → Pt := ![⟨5/4,1/2⟩, ⟨5/4,5/4⟩, ⟨1/2,5/4⟩]

noncomputable def triPoly : Polygon Pt 3 := ⟨triV⟩

lemma triV_injective : Function.Injective triV := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [triV] <;> norm_num at h

lemma triV_genuine : ∀ i : Fin 3, ¬ Collinear ℝ
    ({triV i, triV (finRotate 3 i), triV (finRotate 3 (finRotate 3 i))} : Set Pt) := by
  intro i
  fin_cases i <;>
    (intro h; have := collinear_det_zero h; simp [triV] at this; norm_num at this)

def triReg : Set Pt := {p | p.1 ≤ 5/4 ∧ p.2 ≤ 5/4 ∧ 7/4 ≤ p.1 + p.2}

def triOpen : Set Pt := {p | p.1 < 5/4 ∧ p.2 < 5/4 ∧ 7/4 < p.1 + p.2}

theorem triReg_convex : Convex ℝ triReg := by
  intro p hp q hq s t hs ht hst
  simp only [triReg, mem_ofPred_eq] at hp hq ⊢
  obtain ⟨hp1, hp2, hp3⟩ := hp
  obtain ⟨hq1, hq2, hq3⟩ := hq
  have e1 : (s • p + t • q).1 = s*p.1 + t*q.1 := by
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
  have e2 : (s • p + t • q).2 = s*p.2 + t*q.2 := by
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
  refine ⟨?_, ?_, ?_⟩
  · rw [e1]; nlinarith
  · rw [e2]; nlinarith
  · rw [show (s • p + t • q).1 + (s • p + t • q).2 = s*(p.1+p.2) + t*(q.1+q.2) by
      rw [e1, e2]; ring]
    nlinarith

theorem triReg_closed : IsClosed triReg := by
  have hcont : Continuous fun p : Pt => (p.1, p.2, -(p.1 + p.2)) := by fun_prop
  have h : triReg = (fun p : Pt => (p.1, p.2, -(p.1 + p.2))) ⁻¹' Set.Iic (5/4, 5/4, -7/4) := by
    ext p
    simp only [triReg, mem_ofPred_eq, mem_preimage, mem_Iic, Prod.le_def]
    constructor <;> intro hp <;> refine ⟨hp.1, hp.2.1, ?_⟩ <;> linarith [hp.2.2]
  rw [h]
  exact isClosed_Iic.preimage hcont

theorem triReg_bounded : Bornology.IsBounded triReg := by
  refine (Metric.isBounded_closedBall (x := (0 : Pt)) (r := 2)).subset ?_
  intro p hp
  simp only [triReg, mem_ofPred_eq] at hp
  obtain ⟨h1, h2, h3⟩ := hp
  have hx : 1/2 ≤ p.1 := by linarith
  rw [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  simp only [Prod.fst_zero, Prod.snd_zero, sub_zero, max_le_iff]
  constructor <;> rw [abs_le] <;> constructor <;> linarith

theorem triReg_interior : interior triReg = triOpen := by
  apply Subset.antisymm
  · intro p hp
    have hpR : p ∈ triReg := interior_subset hp
    simp only [triReg, mem_ofPred_eq] at hpR
    obtain ⟨h1, h2, h3⟩ := hpR
    refine ⟨?_, ?_, ?_⟩
    · by_contra hlt
      refine push_out_le (c := 5/4) (m := 1) (n := 0) (S := triReg) ?_ hp
        (v := (1, 0)) (by norm_num) ?_
      · intro q hq; simpa using hq.1
      · simpa using (le_antisymm h1 (not_lt.1 hlt))
    · by_contra hlt
      refine push_out_le (c := 5/4) (m := 0) (n := 1) (S := triReg) ?_ hp
        (v := (0, 1)) (by norm_num) ?_
      · intro q hq; simpa using hq.2.1
      · simpa using (le_antisymm h2 (not_lt.1 hlt))
    · by_contra hlt
      refine push_out_le (c := -7/4) (m := -1) (n := -1) (S := triReg) ?_ hp
        (v := (-1, 0)) (by norm_num) ?_
      · intro q hq
        have h := hq.2.2
        simpa using (show -1*q.1 + -1*q.2 ≤ (-7/4 : ℝ) by linarith)
      · have h4 : 7/4 = p.1 + p.2 := le_antisymm h3 (not_lt.1 hlt)
        simpa using (show -1*p.1 + -1*p.2 = (-7/4 : ℝ) by linarith)
  · intro p hp
    simp only [triOpen, mem_ofPred_eq] at hp
    obtain ⟨h1, h2, h3⟩ := hp
    set δ : ℝ := min (5/4 - p.1) (min (5/4 - p.2) (p.1 + p.2 - 7/4)) with hδdef
    have hδ1 : 0 < 5/4 - p.1 := by linarith
    have hδ2 : 0 < 5/4 - p.2 := by linarith
    have hδ3 : 0 < p.1 + p.2 - 7/4 := by linarith
    have hδ : 0 < δ := by simp only [hδdef]; exact lt_min hδ1 (lt_min hδ2 hδ3)
    have hδA : δ ≤ 5/4 - p.1 := by simp only [hδdef]; exact min_le_left _ _
    have hδB : δ ≤ 5/4 - p.2 := by
      simp only [hδdef]; exact le_trans (min_le_right _ _) (min_le_left _ _)
    have hδC : δ ≤ p.1 + p.2 - 7/4 := by
      simp only [hδdef]; exact le_trans (min_le_right _ _) (min_le_right _ _)
    have hsub : Metric.ball p (δ/3) ⊆ triReg := by
      intro q hq
      simp only [triReg, mem_ofPred_eq]
      have hd : max |q.1 - p.1| |q.2 - p.2| < δ/3 := by
        simpa [Metric.mem_ball, Prod.dist_eq, Real.dist_eq] using hq
      have hd1 : |q.1 - p.1| < δ/3 := lt_of_le_of_lt (le_max_left _ _) hd
      have hd2 : |q.2 - p.2| < δ/3 := lt_of_le_of_lt (le_max_right _ _) hd
      obtain ⟨hd1a, hd1b⟩ := abs_lt.1 hd1
      obtain ⟨hd2a, hd2b⟩ := abs_lt.1 hd2
      have e1 : q.1 = p.1 + (q.1 - p.1) := by ring
      have e2 : q.2 = p.2 + (q.2 - p.2) := by ring
      refine ⟨?_, ?_, ?_⟩
      · rw [e1]; linarith
      · rw [e2]; linarith
      · rw [show q.1 + q.2 = (p.1 + p.2) + ((q.1 - p.1) + (q.2 - p.2)) by ring]
        linarith
    have hball_nhds : Metric.ball p (δ/3) ∈ nhds p := Metric.ball_mem_nhds p (by linarith)
    exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset hball_nhds hsub)

theorem triReg_frontier : frontier triReg = triReg \ triOpen := by
  rw [frontier, triReg_closed.closure_eq, triReg_interior]

theorem triReg_zero_mem_interior : (⟨1,1⟩ : Pt) ∈ interior triReg := by
  rw [triReg_interior]
  simp only [triOpen, mem_ofPred_eq]
  norm_num

theorem triReg_closure_interior : closure (interior triReg) = triReg := by
  rw [triReg_convex.closure_interior_eq_closure_of_nonempty_interior
    ⟨⟨1,1⟩, triReg_zero_mem_interior⟩, triReg_closed.closure_eq]

theorem triReg_closedDisk : Nonempty (triReg ≃ₜ ↥(windowBox 1)) := by
  obtain ⟨e, -, h2, -⟩ := exists_homeomorph_image_eq (s := triReg) (t := (windowBox 1 : Set Pt))
    triReg_convex ⟨⟨1,1⟩, triReg_zero_mem_interior⟩
    ((NormedSpace.isVonNBounded_iff ℝ).mpr triReg_bounded)
    windowBox_convex windowBox_interior_nonempty
    ((NormedSpace.isVonNBounded_iff ℝ).mpr windowBox_bounded)
  have himg : e '' triReg = (windowBox 1 : Set Pt) := by
    have h := h2
    simp only [windowBox] at h ⊢
    rwa [triReg_closed.closure_eq, isClosed_Icc.closure_eq] at h
  have hf : ∀ x : ↥triReg, e (x : Pt) ∈ (windowBox 1 : Set Pt) := by
    intro x
    rw [← himg]
    exact mem_image_of_mem e x.2
  have hg : ∀ y : ↥(windowBox 1), e.symm (y : Pt) ∈ triReg := by
    intro y
    have hy : (y : Pt) ∈ e '' triReg := by rw [himg]; exact y.2
    obtain ⟨x, hx, hxe⟩ := hy
    rw [← hxe]
    simpa using hx
  exact ⟨{ toFun := fun x => ⟨e x, hf x⟩
           invFun := fun y => ⟨e.symm y, hg y⟩
           left_inv := fun x => Subtype.ext (by simp)
           right_inv := fun y => Subtype.ext (by simp)
           continuous_toFun := Continuous.subtype_mk
             (e.continuous.comp continuous_subtype_val) hf
           continuous_invFun := Continuous.subtype_mk
             (e.symm.continuous.comp continuous_subtype_val) hg }⟩

lemma finRotate_three : ∀ i : Fin 3, finRotate 3 i = i + 1 := by decide

lemma triV_rot (i : Fin 3) : triV (finRotate 3 i) = triV (i + 1) := by rw [finRotate_three]

lemma triV_mem (i : Fin 3) : triV i ∈ triReg := by
  fin_cases i <;> simp [triV, triReg] <;> norm_num

lemma tri_edge_subset_frontier (i : Fin 3) :
    segment ℝ (triV i) (triV (i + 1)) ⊆ triReg \ triOpen := by
  fin_cases i
  · intro p hp
    refine ⟨triReg_convex.segment_subset (triV_mem 0) (triV_mem (0+1)) hp, ?_⟩
    have hL := affine_const_on_seg (m := 1) (n := 0) (c := 5/4)
      (a := triV 0) (b := triV (0+1))
      (by simp [triV]; try norm_num) (by simp [triV]; try norm_num)
    intro hopen
    simp only [triOpen, mem_ofPred_eq] at hopen
    have hlt := hopen.1
    have hE : p.1 = 5/4 := by simpa using hL p hp
    rw [hE] at hlt
    norm_num at hlt
  · intro p hp
    refine ⟨triReg_convex.segment_subset (triV_mem 1) (triV_mem (1+1)) hp, ?_⟩
    have hL := affine_const_on_seg (m := 0) (n := 1) (c := 5/4)
      (a := triV 1) (b := triV (1+1))
      (by simp [triV]; try norm_num) (by simp [triV]; try norm_num)
    intro hopen
    simp only [triOpen, mem_ofPred_eq] at hopen
    have hlt := hopen.2.1
    have hE : p.2 = 5/4 := by simpa using hL p hp
    rw [hE] at hlt
    norm_num at hlt
  · intro p hp
    refine ⟨triReg_convex.segment_subset (triV_mem 2) (triV_mem (2+1)) hp, ?_⟩
    have hL := affine_const_on_seg (m := 1) (n := 1) (c := 7/4)
      (a := triV 2) (b := triV (2+1))
      (by simp [triV]; try norm_num) (by simp [triV]; try norm_num)
    intro hopen
    simp only [triOpen, mem_ofPred_eq] at hopen
    have hlt := hopen.2.2
    have hE : p.1 + p.2 = 7/4 := by simpa using hL p hp
    rw [hE] at hlt
    norm_num at hlt

lemma tri_frontier_subset_edges :
    triReg \ triOpen ⊆ ⋃ i : Fin 3, segment ℝ (triV i) (triV (i + 1)) := by
  rintro p ⟨hp, hnopen⟩
  simp only [triReg, mem_ofPred_eq] at hp
  obtain ⟨h1, h2, h3⟩ := hp
  simp only [triOpen, mem_ofPred_eq] at hnopen
  have hcases : p.1 = 5/4 ∨ p.2 = 5/4 ∨ p.1 + p.2 = 7/4 := by
    by_contra hh
    simp only [not_or] at hh
    exact hnopen ⟨lt_of_le_of_ne h1 hh.1, lt_of_le_of_ne h2 hh.2.1,
      lt_of_le_of_ne h3 (Ne.symm hh.2.2)⟩
  rcases hcases with hc | hc | hc
  · refine mem_iUnion.2 ⟨⟨0, by norm_num⟩, ?_⟩
    rw [mem_segment_iff]
    refine ⟨(4/3)*p.2 - 2/3, ?_, ?_⟩
    · constructor <;> linarith
    · ext <;> simp [triV] <;> linarith
  · refine mem_iUnion.2 ⟨⟨1, by norm_num⟩, ?_⟩
    rw [mem_segment_iff]
    refine ⟨(5 - 4*p.1)/3, ?_, ?_⟩
    · constructor <;> linarith
    · ext <;> simp [triV] <;> linarith
  · refine mem_iUnion.2 ⟨⟨2, by norm_num⟩, ?_⟩
    rw [mem_segment_iff]
    refine ⟨(4/3)*p.1 - 2/3, ?_, ?_⟩
    · constructor <;> linarith
    · ext <;> simp [triV] <;> linarith

theorem triReg_boundary : frontier triReg = triPoly.boundary ℝ := by
  rw [triReg_frontier]
  apply Subset.antisymm
  · intro p hp
    have h := tri_frontier_subset_edges hp
    simpa only [mem_iUnion, Polygon.boundary, Polygon.edgeSet, triPoly,
      affineSegment_eq_segment, triV_rot] using h
  · intro p hp
    simp only [mem_iUnion, Polygon.boundary, Polygon.edgeSet, triPoly,
      affineSegment_eq_segment, triV_rot] at hp
    obtain ⟨i, hi⟩ := hp
    exact tri_edge_subset_frontier i hi

noncomputable def triTile : Tile where
  sideCount := 3
  atLeastThree := by norm_num
  polygon := triPoly
  distinctCorners := triV_injective
  genuineCorners := triV_genuine
  region := triReg
  closedDisk := triReg_closedDisk
  regularRegion := triReg_closure_interior
  boundaryEq := triReg_boundary

noncomputable def utriV : Fin 3 → Pt := ![⟨7/4,7/4⟩, ⟨7/4,5/2⟩, ⟨5/2,7/4⟩]

noncomputable def utriPoly : Polygon Pt 3 := ⟨utriV⟩

lemma utriV_injective : Function.Injective utriV := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [utriV] <;> norm_num at h

lemma utriV_genuine : ∀ i : Fin 3, ¬ Collinear ℝ
    ({utriV i, utriV (finRotate 3 i), utriV (finRotate 3 (finRotate 3 i))} : Set Pt) := by
  intro i
  fin_cases i <;>
    (intro h; have := collinear_det_zero h; simp [utriV] at this; norm_num at this)

def utriReg : Set Pt := {p | 7/4 ≤ p.1 ∧ 7/4 ≤ p.2 ∧ p.1 + p.2 ≤ 17/4}

def utriOpen : Set Pt := {p | 7/4 < p.1 ∧ 7/4 < p.2 ∧ p.1 + p.2 < 17/4}

theorem utriReg_convex : Convex ℝ utriReg := by
  intro p hp q hq s t hs ht hst
  simp only [utriReg, mem_ofPred_eq] at hp hq ⊢
  obtain ⟨hp1, hp2, hp3⟩ := hp
  obtain ⟨hq1, hq2, hq3⟩ := hq
  have e1 : (s • p + t • q).1 = s*p.1 + t*q.1 := by
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
  have e2 : (s • p + t • q).2 = s*p.2 + t*q.2 := by
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
  refine ⟨?_, ?_, ?_⟩
  · rw [e1]; nlinarith
  · rw [e2]; nlinarith
  · rw [show (s • p + t • q).1 + (s • p + t • q).2 = s*(p.1+p.2) + t*(q.1+q.2) by
      rw [e1, e2]; ring]
    nlinarith

theorem utriReg_closed : IsClosed utriReg := by
  have hcont : Continuous fun p : Pt => (-p.1, -p.2, p.1 + p.2) := by fun_prop
  have h : utriReg = (fun p : Pt => (-p.1, -p.2, p.1 + p.2)) ⁻¹' Set.Iic (-7/4, -7/4, 17/4) := by
    ext p
    simp only [utriReg, mem_ofPred_eq, mem_preimage, mem_Iic, Prod.le_def]
    constructor
    · intro hp
      exact ⟨by linarith [hp.1], by linarith [hp.2.1], hp.2.2⟩
    · intro hp
      exact ⟨by linarith [hp.1], by linarith [hp.2.1], hp.2.2⟩
  rw [h]
  exact isClosed_Iic.preimage hcont

theorem utriReg_bounded : Bornology.IsBounded utriReg := by
  refine (Metric.isBounded_closedBall (x := (0 : Pt)) (r := 5/2)).subset ?_
  intro p hp
  simp only [utriReg, mem_ofPred_eq] at hp
  obtain ⟨h1, h2, h3⟩ := hp
  have hx : p.1 ≤ 5/2 := by linarith
  have hy : p.2 ≤ 5/2 := by linarith
  rw [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  simp only [Prod.fst_zero, Prod.snd_zero, sub_zero, max_le_iff]
  constructor <;> rw [abs_le] <;> constructor <;> linarith

theorem utriReg_interior : interior utriReg = utriOpen := by
  apply Subset.antisymm
  · intro p hp
    have hpR : p ∈ utriReg := interior_subset hp
    simp only [utriReg, mem_ofPred_eq] at hpR
    obtain ⟨h1, h2, h3⟩ := hpR
    refine ⟨?_, ?_, ?_⟩
    · by_contra hlt
      refine push_out_le (c := -7/4) (m := -1) (n := 0) (S := utriReg) ?_ hp
        (v := (-1, 0)) (by norm_num) ?_
      · intro q hq
        have h := hq.1
        simpa using (show -1*q.1 + 0*q.2 ≤ (-7/4 : ℝ) by linarith)
      · have h4 : 7/4 = p.1 := le_antisymm h1 (not_lt.1 hlt)
        simpa using (show -1*p.1 + 0*p.2 = (-7/4 : ℝ) by linarith)
    · by_contra hlt
      refine push_out_le (c := -7/4) (m := 0) (n := -1) (S := utriReg) ?_ hp
        (v := (0, -1)) (by norm_num) ?_
      · intro q hq
        have h := hq.2.1
        simpa using (show 0*q.1 + -1*q.2 ≤ (-7/4 : ℝ) by linarith)
      · have h4 : 7/4 = p.2 := le_antisymm h2 (not_lt.1 hlt)
        simpa using (show 0*p.1 + -1*p.2 = (-7/4 : ℝ) by linarith)
    · by_contra hlt
      refine push_out_le (c := 17/4) (m := 1) (n := 1) (S := utriReg) ?_ hp
        (v := (1, 0)) (by norm_num) ?_
      · intro q hq; simpa using hq.2.2
      · simpa using (le_antisymm h3 (not_lt.1 hlt))
  · intro p hp
    simp only [utriOpen, mem_ofPred_eq] at hp
    obtain ⟨h1, h2, h3⟩ := hp
    set δ : ℝ := min (p.1 - 7/4) (min (p.2 - 7/4) (17/4 - (p.1 + p.2))) with hδdef
    have hδ1 : 0 < p.1 - 7/4 := by linarith
    have hδ2 : 0 < p.2 - 7/4 := by linarith
    have hδ3 : 0 < 17/4 - (p.1 + p.2) := by linarith
    have hδ : 0 < δ := by simp only [hδdef]; exact lt_min hδ1 (lt_min hδ2 hδ3)
    have hδA : δ ≤ p.1 - 7/4 := by simp only [hδdef]; exact min_le_left _ _
    have hδB : δ ≤ p.2 - 7/4 := by
      simp only [hδdef]; exact le_trans (min_le_right _ _) (min_le_left _ _)
    have hδC : δ ≤ 17/4 - (p.1 + p.2) := by
      simp only [hδdef]; exact le_trans (min_le_right _ _) (min_le_right _ _)
    have hsub : Metric.ball p (δ/3) ⊆ utriReg := by
      intro q hq
      simp only [utriReg, mem_ofPred_eq]
      have hd : max |q.1 - p.1| |q.2 - p.2| < δ/3 := by
        simpa [Metric.mem_ball, Prod.dist_eq, Real.dist_eq] using hq
      have hd1 : |q.1 - p.1| < δ/3 := lt_of_le_of_lt (le_max_left _ _) hd
      have hd2 : |q.2 - p.2| < δ/3 := lt_of_le_of_lt (le_max_right _ _) hd
      obtain ⟨hd1a, hd1b⟩ := abs_lt.1 hd1
      obtain ⟨hd2a, hd2b⟩ := abs_lt.1 hd2
      have e1 : q.1 = p.1 + (q.1 - p.1) := by ring
      have e2 : q.2 = p.2 + (q.2 - p.2) := by ring
      refine ⟨?_, ?_, ?_⟩
      · rw [e1]; linarith
      · rw [e2]; linarith
      · rw [show q.1 + q.2 = (p.1 + p.2) + ((q.1 - p.1) + (q.2 - p.2)) by ring]
        linarith
    have hball_nhds : Metric.ball p (δ/3) ∈ nhds p := Metric.ball_mem_nhds p (by linarith)
    exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset hball_nhds hsub)

theorem utriReg_frontier : frontier utriReg = utriReg \ utriOpen := by
  rw [frontier, utriReg_closed.closure_eq, utriReg_interior]

theorem utriReg_point_mem_interior : (⟨2,2⟩ : Pt) ∈ interior utriReg := by
  rw [utriReg_interior]
  simp only [utriOpen, mem_ofPred_eq]
  norm_num

theorem utriReg_closure_interior : closure (interior utriReg) = utriReg := by
  rw [utriReg_convex.closure_interior_eq_closure_of_nonempty_interior
    ⟨⟨2,2⟩, utriReg_point_mem_interior⟩, utriReg_closed.closure_eq]

theorem utriReg_closedDisk : Nonempty (utriReg ≃ₜ ↥(windowBox 1)) := by
  obtain ⟨e, -, h2, -⟩ := exists_homeomorph_image_eq (s := utriReg) (t := (windowBox 1 : Set Pt))
    utriReg_convex ⟨⟨2,2⟩, utriReg_point_mem_interior⟩
    ((NormedSpace.isVonNBounded_iff ℝ).mpr utriReg_bounded)
    windowBox_convex windowBox_interior_nonempty
    ((NormedSpace.isVonNBounded_iff ℝ).mpr windowBox_bounded)
  have himg : e '' utriReg = (windowBox 1 : Set Pt) := by
    have h := h2
    simp only [windowBox] at h ⊢
    rwa [utriReg_closed.closure_eq, isClosed_Icc.closure_eq] at h
  have hf : ∀ x : ↥utriReg, e (x : Pt) ∈ (windowBox 1 : Set Pt) := by
    intro x
    rw [← himg]
    exact mem_image_of_mem e x.2
  have hg : ∀ y : ↥(windowBox 1), e.symm (y : Pt) ∈ utriReg := by
    intro y
    have hy : (y : Pt) ∈ e '' utriReg := by rw [himg]; exact y.2
    obtain ⟨x, hx, hxe⟩ := hy
    rw [← hxe]
    simpa using hx
  exact ⟨{ toFun := fun x => ⟨e x, hf x⟩
           invFun := fun y => ⟨e.symm y, hg y⟩
           left_inv := fun x => Subtype.ext (by simp)
           right_inv := fun y => Subtype.ext (by simp)
           continuous_toFun := Continuous.subtype_mk
             (e.continuous.comp continuous_subtype_val) hf
           continuous_invFun := Continuous.subtype_mk
             (e.symm.continuous.comp continuous_subtype_val) hg }⟩

lemma utriV_rot (i : Fin 3) : utriV (finRotate 3 i) = utriV (i + 1) := by rw [finRotate_three]

lemma utriV_mem (i : Fin 3) : utriV i ∈ utriReg := by
  fin_cases i <;> simp [utriV, utriReg] <;> norm_num

lemma utri_edge_subset_frontier (i : Fin 3) :
    segment ℝ (utriV i) (utriV (i + 1)) ⊆ utriReg \ utriOpen := by
  fin_cases i
  · intro p hp
    refine ⟨utriReg_convex.segment_subset (utriV_mem 0) (utriV_mem (0+1)) hp, ?_⟩
    have hL := affine_const_on_seg (m := 1) (n := 0) (c := 7/4)
      (a := utriV 0) (b := utriV (0+1))
      (by simp [utriV]; try norm_num) (by simp [utriV]; try norm_num)
    intro hopen
    simp only [utriOpen, mem_ofPred_eq] at hopen
    have hlt := hopen.1
    have hE : p.1 = 7/4 := by simpa using hL p hp
    rw [hE] at hlt
    norm_num at hlt
  · intro p hp
    refine ⟨utriReg_convex.segment_subset (utriV_mem 1) (utriV_mem (1+1)) hp, ?_⟩
    have hL := affine_const_on_seg (m := 1) (n := 1) (c := 17/4)
      (a := utriV 1) (b := utriV (1+1))
      (by simp [utriV]; try norm_num) (by simp [utriV]; try norm_num)
    intro hopen
    simp only [utriOpen, mem_ofPred_eq] at hopen
    have hlt := hopen.2.2
    have hE : p.1 + p.2 = 17/4 := by simpa using hL p hp
    rw [hE] at hlt
    norm_num at hlt
  · intro p hp
    refine ⟨utriReg_convex.segment_subset (utriV_mem 2) (utriV_mem (2+1)) hp, ?_⟩
    have hL := affine_const_on_seg (m := 0) (n := 1) (c := 7/4)
      (a := utriV 2) (b := utriV (2+1))
      (by simp [utriV]; try norm_num) (by simp [utriV]; try norm_num)
    intro hopen
    simp only [utriOpen, mem_ofPred_eq] at hopen
    have hlt := hopen.2.1
    have hE : p.2 = 7/4 := by simpa using hL p hp
    rw [hE] at hlt
    norm_num at hlt

lemma utri_frontier_subset_edges :
    utriReg \ utriOpen ⊆ ⋃ i : Fin 3, segment ℝ (utriV i) (utriV (i + 1)) := by
  rintro p ⟨hp, hnopen⟩
  simp only [utriReg, mem_ofPred_eq] at hp
  obtain ⟨h1, h2, h3⟩ := hp
  simp only [utriOpen, mem_ofPred_eq] at hnopen
  have hcases : p.1 = 7/4 ∨ p.2 = 7/4 ∨ p.1 + p.2 = 17/4 := by
    by_contra hh
    simp only [not_or] at hh
    exact hnopen ⟨lt_of_le_of_ne h1 (Ne.symm hh.1), lt_of_le_of_ne h2 (Ne.symm hh.2.1),
      lt_of_le_of_ne h3 hh.2.2⟩
  rcases hcases with hc | hc | hc
  · refine mem_iUnion.2 ⟨⟨0, by norm_num⟩, ?_⟩
    rw [mem_segment_iff]
    refine ⟨(4/3)*p.2 - 7/3, ?_, ?_⟩
    · constructor <;> linarith
    · ext <;> simp [utriV] <;> linarith
  · refine mem_iUnion.2 ⟨⟨2, by norm_num⟩, ?_⟩
    rw [mem_segment_iff]
    refine ⟨(10 - 4*p.1)/3, ?_, ?_⟩
    · constructor <;> linarith
    · ext <;> simp [utriV] <;> linarith
  · refine mem_iUnion.2 ⟨⟨1, by norm_num⟩, ?_⟩
    rw [mem_segment_iff]
    refine ⟨(4/3)*p.1 - 7/3, ?_, ?_⟩
    · constructor <;> linarith
    · ext <;> simp [utriV] <;> linarith

theorem utriReg_boundary : frontier utriReg = utriPoly.boundary ℝ := by
  rw [utriReg_frontier]
  apply Subset.antisymm
  · intro p hp
    have h := utri_frontier_subset_edges hp
    simpa only [mem_iUnion, Polygon.boundary, Polygon.edgeSet, utriPoly,
      affineSegment_eq_segment, utriV_rot] using h
  · intro p hp
    simp only [mem_iUnion, Polygon.boundary, Polygon.edgeSet, utriPoly,
      affineSegment_eq_segment, utriV_rot] at hp
    obtain ⟨i, hi⟩ := hp
    exact utri_edge_subset_frontier i hi

noncomputable def utriTile : Tile where
  sideCount := 3
  atLeastThree := by norm_num
  polygon := utriPoly
  distinctCorners := utriV_injective
  genuineCorners := utriV_genuine
  region := utriReg
  closedDisk := utriReg_closedDisk
  regularRegion := utriReg_closure_interior
  boundaryEq := utriReg_boundary

end MO407222.HexTile
end MO407222_TileHex
section MO407222_TileShift
open Set OMA.S_mo_407222
open scoped Topology Pointwise

namespace OMA.S_mo_407222

abbrev Pt := Plane

noncomputable def shiftHomeo (v : Pt) : Pt ≃ₜ Pt where
  toFun := fun x => v + x
  invFun := fun x => x - v
  left_inv := by intro x; simp
  right_inv := by intro x; simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

lemma shiftHomeo_apply (v x : Pt) : shiftHomeo v x = v + x := rfl

lemma image_frontier_shift (v : Pt) (s : Set Pt) :
    shiftHomeo v '' frontier s = frontier (shiftHomeo v '' s) := by
  unfold frontier
  rw [Set.image_sdiff (shiftHomeo v).injective, (shiftHomeo v).image_closure,
    (shiftHomeo v).image_interior]

lemma collinear_shift_iff (v : Pt) (s : Set Pt) :
    Collinear ℝ (shiftHomeo v '' s) ↔ Collinear ℝ s := by
  rw [collinear_iff_exists_forall_eq_smul_vadd, collinear_iff_exists_forall_eq_smul_vadd]
  constructor
  · rintro ⟨q₀, w, hw⟩
    refine ⟨q₀ - v, w, ?_⟩
    intro p hp
    have hmem : shiftHomeo v p ∈ shiftHomeo v '' s := ⟨p, hp, rfl⟩
    obtain ⟨r, hr⟩ := hw (shiftHomeo v p) hmem
    refine ⟨r, ?_⟩
    have h1 : p = shiftHomeo v p - v := by simp [shiftHomeo_apply]
    rw [h1, hr]
    simp only [vadd_eq_add]
    abel
  · rintro ⟨p₀, w, hw⟩
    refine ⟨v + p₀, w, ?_⟩
    intro q hq
    obtain ⟨p, hp, rfl⟩ := hq
    obtain ⟨r, hr⟩ := hw p hp
    refine ⟨r, ?_⟩
    rw [hr]
    simp only [vadd_eq_add, shiftHomeo_apply]
    abel

noncomputable def shiftSubtype (v : Pt) (s : Set Pt) :
    ↥(shiftHomeo v '' s) ≃ₜ ↥s := by
  have hsub : ∀ x : ↥(shiftHomeo v '' s), (x : Pt) - v ∈ s := by
    intro x
    obtain ⟨y, hy, hyx⟩ := x.2
    have hx : (x : Pt) = v + y := hyx.symm
    rw [hx]; simp [hy]
  have hpre : ∀ y : ↥s, v + (y : Pt) ∈ shiftHomeo v '' s := by
    intro y
    exact ⟨(y : Pt), y.2, rfl⟩
  exact { toFun := fun x => ⟨(x : Pt) - v, hsub x⟩
          invFun := fun y => ⟨v + (y : Pt), hpre y⟩
          left_inv := by intro x; apply Subtype.ext; simp
          right_inv := by intro y; apply Subtype.ext; simp
          continuous_toFun := Continuous.subtype_mk (by fun_prop) hsub
          continuous_invFun := Continuous.subtype_mk (by fun_prop) hpre }

noncomputable def Tile.translate (t : Tile) (v : Pt) : Tile where
  sideCount := t.sideCount
  atLeastThree := t.atLeastThree
  polygon := ⟨fun i => v + t.polygon i⟩
  distinctCorners := by
    intro i j h
    exact t.distinctCorners (add_left_cancel h)
  genuineCorners := by
    intro i h
    apply t.genuineCorners i
    have himg : ({v + t.polygon i, v + t.polygon (finRotate t.sideCount i),
        v + t.polygon (finRotate t.sideCount (finRotate t.sideCount i))} : Set Pt) =
        shiftHomeo v '' ({t.polygon i, t.polygon (finRotate t.sideCount i),
          t.polygon (finRotate t.sideCount (finRotate t.sideCount i))} : Set Pt) := by
      ext x
      simp only [mem_insert_iff, mem_singleton_iff, mem_image, shiftHomeo_apply]
      constructor
      · rintro (rfl | rfl | rfl)
        · exact ⟨_, Or.inl rfl, rfl⟩
        · exact ⟨_, Or.inr (Or.inl rfl), rfl⟩
        · exact ⟨_, Or.inr (Or.inr rfl), rfl⟩
      · rintro ⟨y, hy, rfl⟩
        rcases hy with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
    rw [himg] at h
    exact (collinear_shift_iff v _).mp h
  region := shiftHomeo v '' t.region
  closedDisk := by
    obtain ⟨e⟩ := t.closedDisk
    exact ⟨(shiftSubtype v t.region).trans e⟩
  regularRegion := by
    rw [← (shiftHomeo v).image_interior, ← (shiftHomeo v).image_closure, t.regularRegion]
  boundaryEq := by
    rw [← image_frontier_shift, t.boundaryEq]
    simp only [Polygon.boundary, Polygon.edgeSet, Set.image_iUnion, affineSegment_eq_segment]
    apply Set.iUnion_congr
    intro i
    show (fun x : Pt => v + x) '' segment ℝ (t.polygon i) (t.polygon (finRotate t.sideCount i))
      = segment ℝ (v + t.polygon i) (v + t.polygon (finRotate t.sideCount i))
    rw [show (fun x : Pt => v + x) '' segment ℝ (t.polygon i) (t.polygon (finRotate t.sideCount i))
        = v +ᵥ segment ℝ (t.polygon i) (t.polygon (finRotate t.sideCount i)) from rfl]
    simp

end OMA.S_mo_407222
end MO407222_TileShift
section MO407222_Tiling
open Set OMA.S_mo_407222
open scoped Topology Pointwise

namespace MO407222.Tiling

abbrev Pt := ℝ × ℝ

def hexShift (i : ℤ × ℤ) : Pt := (3*(i.1 : ℝ), 3*(i.2 : ℝ))

lemma mem_translated_hexReg (v p : Pt) :
    p ∈ (shiftHomeo v '' MO407222.HexTile.hexReg) ↔
      |2*(p.1 - v.1) + (p.2 - v.2)| ≤ 3 ∧ |(p.1 - v.1) + 2*(p.2 - v.2)| ≤ 3 ∧
      |(p.1 - v.1) - (p.2 - v.2)| ≤ 3 := by
  constructor
  · rintro ⟨q, hq, rfl⟩
    simpa [shiftHomeo_apply, MO407222.HexTile.hexReg] using hq
  · intro h
    exact ⟨p - v, by simpa [MO407222.HexTile.hexReg] using h, by simp [shiftHomeo_apply]⟩

noncomputable def hexRegion (i : ℤ × ℤ) : Set Pt :=
  shiftHomeo (hexShift i) '' MO407222.HexTile.hexReg

lemma hexTiling_covers : (⋃ i : ℤ × ℤ, hexRegion i) = univ := by
  ext p
  simp only [mem_iUnion, mem_univ, iff_true]
  obtain ⟨i, hi⟩ := MO407222.Geometry.hex_plane_coverage p
  refine ⟨i, ?_⟩
  rw [hexRegion, mem_translated_hexReg]
  simpa [MO407222.Geometry.hexAt, MO407222.Geometry.hex, hexShift] using hi

end MO407222.Tiling
end MO407222_Tiling
section MO407222_Honeycomb

namespace MO407222

open scoped BigOperators
open SimpleGraph

noncomputable section

def monochromatic {V K : Type*} (G : SimpleGraph V) (color : V → K) : SimpleGraph V where
  Adj a b := G.Adj a b ∧ color a = color b
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => G.loopless.irrefl _ h.1⟩

section Expectation

open Finset Fintype

end Expectation


section BoxExpectations

open Finset Fintype

end BoxExpectations

section Truncation

open Finset Fintype

theorem expect_restrict_sum {V W K : Type*} [DecidableEq V] [DecidableEq W]
    [Fintype V] [Fintype W] [Fintype K] [Nonempty K] (f : (V → K) → ℚ) :
    (𝔼 c : V ⊕ W → K, f (c ∘ Sum.inl)) = 𝔼 c : V → K, f c := by
  calc
    _ = 𝔼 c : (V → K) × (W → K), f c.1 := by
      exact Fintype.expect_equiv (Equiv.sumArrowEquivProdArrow V W K) _ _ (fun _ => rfl)
    _ = _ := by rw [← univ_product_univ, Finset.expect_product]; simp

end Truncation

section BoxPartition

open Finset Fintype

theorem expect_restrict_embedding {V W K : Type} [DecidableEq V] [DecidableEq W]
    [Fintype V] [Fintype W]
    [Fintype K] [Nonempty K] (e : V ↪ W) (f : (V → K) → ℚ) :
    (𝔼 c : W → K, f (c ∘ e)) = 𝔼 c : V → K, f c := by
  classical
  let U := {w : W // w ∉ Set.range e}
  let := Fintype.ofFinite U
  let equiv : V ⊕ U ≃ W :=
    (Equiv.sumCongr (Equiv.ofInjective e e.injective) (Equiv.refl U)).trans
      (Equiv.sumCompl (fun w => w ∈ Set.range e))
  calc
    _ = 𝔼 c : V ⊕ U → K, f (c ∘ Sum.inl) :=
      Fintype.expect_equiv (Equiv.arrowCongr equiv.symm (Equiv.refl K)) _ _ (fun _ => rfl)
    _ = _ := expect_restrict_sum f

theorem componentCount_cover {V I : Type} {W : I → Type} [Finite V] [∀ i, Finite (W i)] [Fintype I]
    (G : SimpleGraph V) (subgraphs : ∀ i, SimpleGraph (W i)) (hom : ∀ i, subgraphs i →g G)
    (uncovered : V → Prop) (cover : ∀ v, ¬ uncovered v → ∃ i w, hom i w = v) :
    Nat.card G.ConnectedComponent ≤
      (∑ i, Nat.card (subgraphs i).ConnectedComponent) + Nat.card {v // uncovered v} := by
  classical
  let := fun i : I => Fintype.ofFinite (subgraphs i).ConnectedComponent
  let := Fintype.ofFinite {v // uncovered v}
  let f : (Σ i, (subgraphs i).ConnectedComponent) ⊕ {v // uncovered v} → G.ConnectedComponent :=
    Sum.elim (fun c => c.2.map (hom c.1)) (fun v => G.connectedComponentMk v.1)
  have h : Function.Surjective f := by
    intro c
    refine c.ind fun v => ?_
    by_cases hu : uncovered v
    · exact ⟨.inr ⟨v, hu⟩, rfl⟩
    · obtain ⟨i, w, hw⟩ := cover v hu
      exact ⟨.inl ⟨i, (subgraphs i).connectedComponentMk w⟩, congrArg G.connectedComponentMk hw⟩
  simpa only [Nat.card_sum, Nat.card_sigma] using Nat.card_le_card_of_surjective f h

end BoxPartition

section Limits

open Filter
open scoped Topology

end Limits

section TileSampling

open Finset

end TileSampling

section Concentration

open Finset Fintype

private theorem real_expect_mono {Ω : Type*} [Fintype Ω] {f g : Ω → ℝ}
    (h : ∀ x, f x ≤ g x) : (𝔼 x, f x) ≤ 𝔼 x, g x := by
  simp only [Fintype.expect_eq_sum_div_card]
  exact div_le_div_of_nonneg_right (sum_le_sum (fun x _ => h x)) (by positivity)

private theorem expect_abs_diff_le {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {f g : Ω → ℝ} {d : ℝ} (h : ∀ x, |f x - g x| ≤ d) :
    |(𝔼 x, f x) - (𝔼 x, g x)| ≤ d := by
  rw [abs_le, ← expect_sub_distrib]
  constructor
  · simpa only [Fintype.expect_const] using
      (real_expect_mono (f := fun _ => -d) (fun x => (abs_le.mp (h x)).1))
  · simpa only [Fintype.expect_const] using
      (real_expect_mono (g := fun _ => d) (fun x => (abs_le.mp (h x)).2))

private theorem expect_cons {K : Type*} [Fintype K] {n : ℕ} (f : (Fin (n + 1) → K) → ℝ) :
    (𝔼 w, f w) = 𝔼 c : Fin n → K, 𝔼 a : K, f (Fin.cons a c) := by
  let e : ((Fin n → K) × K) ≃ (Fin (n + 1) → K) :=
    (Equiv.prodComm (Fin n → K) K).trans (Fin.consEquiv fun _ => K)
  calc
    _ = 𝔼 p : (Fin n → K) × K, f (Fin.cons p.2 p.1) :=
      (Fintype.expect_equiv e _ _ (fun _ => rfl)).symm
    _ = _ := by rw [← univ_product_univ, Finset.expect_product]

def CoordinateBound {I K : Type*} (f : (I → K) → ℝ) (d : ℝ) : Prop :=
  ∀ (i : I) (a b : I → K), (∀ j ≠ i, a j = b j) → |f a - f b| ≤ d

private theorem conditional_second_moment {K : Type*} [Fintype K] [Nonempty K]
    (u d : ℝ) (v : K → ℝ) (hmean : (𝔼 a, v a) = 0) (hbound : ∀ a, |v a| ≤ d) :
    (𝔼 a, (u + v a)^2) ≤ u^2 + d^2 := by
  have hsq (a : K) : (v a)^2 ≤ d^2 := sq_le_sq' (abs_le.mp (hbound a)).1 (abs_le.mp (hbound a)).2
  have heq (a : K) : (u + v a)^2 = u^2 + (2*u)*v a + (v a)^2 := by ring
  simp_rw [heq, expect_add_distrib, ← mul_expect, Fintype.expect_const, hmean, mul_zero, add_zero]
  exact add_le_add (le_refl _) (by simpa only [Fintype.expect_const] using
    (real_expect_mono (g := fun _ => d^2) hsq))

private theorem conditional_fourth_moment {K : Type*} [Fintype K] [Nonempty K]
    (u d : ℝ) (v : K → ℝ) (hmean : (𝔼 a, v a) = 0) (hbound : ∀ a, |v a| ≤ d) :
    (𝔼 a, (u + v a)^4) ≤ u^4 + 8*d^2*u^2 + 3*d^4 := by
  have hb (a : K) : (u + v a)^4 ≤ u^4 + (4*u^3)*v a + 8*d^2*u^2 + 3*d^4 := by
    have h₂ : v a ^ 2 ≤ d^2 := sq_le_sq' (abs_le.mp (hbound a)).1 (abs_le.mp (hbound a)).2
    have h₄ : (v a ^ 2)^2 ≤ (d^2)^2 := pow_le_pow_left₀ (sq_nonneg _) h₂ _
    have hmul := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 8*u^2 by positivity)
    nlinarith only [h₄, hmul, sq_nonneg (v a * (u - v a))]
  have he := real_expect_mono hb
  simp_rw [expect_add_distrib, ← mul_expect, hmean, mul_zero, add_zero, Fintype.expect_const] at he
  exact he

theorem bounded_moments_fin {K : Type*} [Fintype K] [Nonempty K] (d : ℝ) (hd : 0 ≤ d)
    (n : ℕ) (f : (Fin n → K) → ℝ) (h : CoordinateBound f d) :
    let μ := 𝔼 c, f c
    (𝔼 c, (f c - μ)^2) ≤ (n : ℝ)*d^2 ∧
      (𝔼 c, (f c - μ)^4) ≤ 4*(n : ℝ)^2*d^4 := by
  induction n with
  | zero =>
    have he (c : Fin 0 → K) : f c = f Fin.elim0 := congrArg f (Subsingleton.elim c Fin.elim0)
    simp [he]
  | succ n ih =>
    let g (c : Fin n → K) := 𝔼 a : K, f (Fin.cons a c)
    let μ := 𝔼 c, g c
    let u (c : Fin n → K) := g c - μ
    let v (c : Fin n → K) (a : K) := f (Fin.cons a c) - g c
    have hμ : (𝔼 c, f c) = μ := expect_cons f
    have hgv : CoordinateBound g d := by
      intro i a b hsame
      apply expect_abs_diff_le (f := fun k : K => f (Fin.cons k a))
        (g := fun k : K => f (Fin.cons k b))
      intro k
      apply h i.succ
      intro j hj
      refine Fin.cases (by simp) (fun j' => ?_) j hj
      intro hne
      simpa only [Fin.cons_succ] using hsame j' (fun he => hne (congrArg Fin.succ he))
    have hm (c : Fin n → K) : (𝔼 a, v c a) = 0 := by
      simp [v, g, expect_sub_distrib]
    have hb (c : Fin n → K) (a : K) : |v c a| ≤ d := by
      have he := expect_abs_diff_le (f := fun _ : K => f (Fin.cons a c))
        (g := fun b : K => f (Fin.cons b c)) (d := d) (by
          intro b
          apply h 0
          intro j hj
          refine Fin.cases (fun h₀ => (h₀ rfl).elim) (fun _ _ => by simp) j hj)
      simpa only [Fintype.expect_const, v, g] using he
    have hsum (c : Fin n → K) (a : K) : f (Fin.cons a c) - μ = u c + v c a := by
      dsimp [u, v]
      ring
    obtain ⟨h₂, h₄⟩ := ih g hgv
    change (𝔼 c, (g c - μ)^2) ≤ (n : ℝ)*d^2 at h₂
    change (𝔼 c, (g c - μ)^4) ≤ 4*(n : ℝ)^2*d^4 at h₄
    dsimp only
    rw [hμ, expect_cons (fun c => (f c - μ)^2), expect_cons (fun c => (f c - μ)^4)]
    simp_rw [hsum]
    constructor
    · have hstep := real_expect_mono (fun c => conditional_second_moment (u c) d (v c) (hm c) (hb c))
      rw [expect_add_distrib, Fintype.expect_const] at hstep
      exact le_trans hstep (by
        change (𝔼 c, (g c - μ)^2) + d^2 ≤ _
        push_cast
        linarith only [h₂])
    · have hstep := real_expect_mono (fun c => conditional_fourth_moment (u c) d (v c) (hm c) (hb c))
      simp only [expect_add_distrib, ← mul_expect, Fintype.expect_const] at hstep
      refine le_trans hstep ?_
      change (𝔼 c, (g c - μ)^4) + 8*d^2*(𝔼 c, (g c - μ)^2) + 3*d^4 ≤ _
      have h₂' := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 8*d^2 by positivity)
      push_cast
      nlinarith only [h₂', h₄, pow_nonneg hd 4]

theorem bounded_fourth_moment {I K : Type*} [Fintype I] [DecidableEq I]
    [Fintype K] [Nonempty K] {f : (I → K) → ℝ} {d : ℝ} (hd : 0 ≤ d)
    (h : CoordinateBound f d) :
    (𝔼 c, (f c - (𝔼 w, f w))^4) ≤ 4*(Fintype.card I : ℝ)^2*d^4 := by
  let e := Fintype.equivFin I
  let f' (w : Fin (Fintype.card I) → K) := f (w ∘ e)
  let enc := Equiv.arrowCongr e (Equiv.refl K)
  have henc (c : I → K) : f' (enc c) = f c := by
    apply congrArg f
    funext i
    simp [enc, Equiv.arrowCongr_apply]
  have hb : CoordinateBound f' d := by
    intro i a b hsame
    refine h (e.symm i) (a ∘ e) (b ∘ e) ?_
    intro j hj
    exact hsame (e j) (fun he => hj (e.apply_eq_iff_eq.mp (he.trans (e.apply_symm_apply i).symm)))
  have hμ : (𝔼 c, f c) = 𝔼 w, f' w :=
    Fintype.expect_equiv enc _ _ (fun c => (henc c).symm)
  rw [hμ]
  have he :
      (𝔼 c, (f c - (𝔼 w, f' w))^4) = 𝔼 w, (f' w - (𝔼 z, f' z))^4 :=
    Fintype.expect_equiv enc _ _ (fun c => by rw [henc])
  exact he.trans_le (bounded_moments_fin d hd _ f' hb).2

end Concentration

section Recoloring

open Finset

theorem componentCount_le_of_incident_edges {V : Type*} [Finite V]
    {G H : SimpleGraph V} (hle : G ≤ H) (v : V) (s : Finset V)
    (hadj : ∀ a b, H.Adj a b → G.Adj a b ∨ (a = v ∧ b ∈ s) ∨ (b = v ∧ a ∈ s)) :
    Nat.card G.ConnectedComponent ≤ Nat.card H.ConnectedComponent + s.card := by
  classical
  let := Fintype.ofFinite H.ConnectedComponent
  let := Fintype.ofFinite (↑s : Type _)
  let included : G →g H := Hom.ofLE hle
  let special (c : G.ConnectedComponent) := ∃ w ∈ s, G.connectedComponentMk w = c
  let label (c : G.ConnectedComponent) := if special c then G.connectedComponentMk v else c
  have label_v : label (G.connectedComponentMk v) = G.connectedComponentMk v := by
    simp [label]
  have label_mem (w : V) (hw : w ∈ s) : label (G.connectedComponentMk w) = G.connectedComponentMk v := by
    have h : special (G.connectedComponentMk w) := ⟨w, hw, rfl⟩
    exact if_pos h
  have label_eq {a b} (h : H.Adj a b) : label (G.connectedComponentMk a) = label (G.connectedComponentMk b) := by
    rcases hadj a b h with hg | ⟨rfl, hb⟩ | ⟨rfl, ha⟩
    · exact congrArg label (ConnectedComponent.sound hg.reachable)
    · rw [label_v, label_mem _ hb]
    · rw [label_v, label_mem _ ha]
  have label_walk {a b} (p : H.Walk a b) : label (G.connectedComponentMk a) = label (G.connectedComponentMk b) := by
    induction p with
    | nil => rfl
    | cons adj _ ih => exact (label_eq adj).trans ih
  let collapse (c : H.ConnectedComponent) := c.lift
    (fun x => label (G.connectedComponentMk x)) (fun _ _ p _ => label_walk p)
  have hcollapse (c : G.ConnectedComponent) : collapse (c.map included) = label c :=
    c.ind (fun _ => rfl)
  let f (c : G.ConnectedComponent) : H.ConnectedComponent ⊕ (↑s : Type _) :=
    if hc : special c then .inr ⟨hc.choose, hc.choose_spec.1⟩ else .inl (c.map included)
  have hf : Function.Injective f := by
    intro a b hab
    by_cases ha : special a <;> by_cases hb : special b
    · have hw : ha.choose = hb.choose := by
        simpa only [f, dif_pos ha, dif_pos hb, Sum.inr.injEq, Subtype.mk.injEq] using hab
      exact ha.choose_spec.2.symm.trans ((congrArg G.connectedComponentMk hw).trans hb.choose_spec.2)
    · simp only [f, dif_pos ha, dif_neg hb, reduceCtorEq] at hab
    · simp only [f, dif_neg ha, dif_pos hb, reduceCtorEq] at hab
    · have hc : a.map included = b.map included := by
        simpa only [f, dif_neg ha, dif_neg hb, Sum.inl.injEq] using hab
      simpa only [hcollapse, label, if_neg ha, if_neg hb] using congrArg collapse hc
  simpa only [Nat.card_sum, Nat.card_eq_finsetCard] using Nat.card_le_card_of_injective f hf

theorem monochromatic_count_coordinateBound {V K : Type*} [Finite V] (G : SimpleGraph V)
    (s : V → Finset V) (hs : ∀ v w, G.Adj v w → w ∈ s v)
    {d : ℕ} (hd : ∀ v, (s v).card ≤ d) :
    CoordinateBound (fun c : V → K => (Nat.card (monochromatic G c).ConnectedComponent : ℝ)) d := by
  intro v a b hsame
  let A := monochromatic G a
  let B := monochromatic G b
  let U := A ⊔ B
  let E : V → V → Prop := fun x y => (x = v ∧ y ∈ s v) ∨ (y = v ∧ x ∈ s v)
  have extra (M : SimpleGraph V) (hM : ∀ x y, x ≠ v → y ≠ v → U.Adj x y → M.Adj x y)
      (x y) (hxy : U.Adj x y) : M.Adj x y ∨ E x y := by
    have hg : G.Adj x y := (SimpleGraph.sup_adj A B x y).mp hxy |>.elim And.left And.left
    by_cases hx : x = v
    · exact Or.inr (Or.inl ⟨hx, hs v y (hx ▸ hg)⟩)
    · by_cases hy : y = v
      · exact Or.inr (Or.inr ⟨hy, hs v x (hy ▸ hg.symm)⟩)
      · exact Or.inl (hM x y hx hy hxy)
  have sameOff (x y) (hx : x ≠ v) (hy : y ≠ v) : A.Adj x y ↔ B.Adj x y := by
    change (G.Adj x y ∧ a x = a y) ↔ (G.Adj x y ∧ b x = b y)
    rw [hsame x hx, hsame y hy]
  have hA : Nat.card A.ConnectedComponent ≤ Nat.card U.ConnectedComponent + (s v).card :=
    componentCount_le_of_incident_edges le_sup_left v (s v) (extra A (fun x y hx hy he =>
      ((SimpleGraph.sup_adj A B x y).mp he).elim id (sameOff x y hx hy).mpr))
  have hB : Nat.card B.ConnectedComponent ≤ Nat.card U.ConnectedComponent + (s v).card :=
    componentCount_le_of_incident_edges le_sup_right v (s v) (extra B (fun x y hx hy he =>
      ((SimpleGraph.sup_adj A B x y).mp he).elim (sameOff x y hx hy).mp id))
  have hleA : Nat.card U.ConnectedComponent ≤ Nat.card A.ConnectedComponent :=
    Nat.card_le_card_of_surjective _ (ConnectedComponent.surjective_map_ofLE (le_sup_left : A ≤ U))
  have hleB : Nat.card U.ConnectedComponent ≤ Nat.card B.ConnectedComponent :=
    Nat.card_le_card_of_surjective _ (ConnectedComponent.surjective_map_ofLE (le_sup_right : B ≤ U))
  change |(Nat.card A.ConnectedComponent : ℝ) - (Nat.card B.ConnectedComponent : ℝ)| ≤ (d : ℝ)
  apply abs_le.mpr
  constructor
  · have hnat : Nat.card B.ConnectedComponent ≤ Nat.card A.ConnectedComponent + d := by
      have hh := hd v
      omega
    have hc : (Nat.card B.ConnectedComponent : ℝ) ≤ Nat.card A.ConnectedComponent + (d : ℝ) := by exact_mod_cast hnat
    linarith only [hc]
  · have hnat : Nat.card A.ConnectedComponent ≤ Nat.card B.ConnectedComponent + d := by
      have hh := hd v
      omega
    have hc : (Nat.card A.ConnectedComponent : ℝ) ≤ Nat.card B.ConnectedComponent + (d : ℝ) := by exact_mod_cast hnat
    linarith only [hc]

end Recoloring

section AverageSize

open Finset Fintype Filter
open scoped Topology

private theorem abs_expect_sub_le {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (f : Ω → ℝ) (a : ℝ) : |(𝔼 x, f x) - a| ≤ 𝔼 x, |f x - a| := by
  apply abs_le.mpr
  constructor
  · have he := real_expect_mono (fun x => neg_abs_le (f x - a))
    simpa only [expect_neg_distrib, expect_sub_distrib, Fintype.expect_const] using he
  · have he := real_expect_mono (fun x => le_abs_self (f x - a))
    simpa only [expect_sub_distrib, Fintype.expect_const] using he

private theorem reciprocal_error_bound {N ρ μ x ε δ : ℝ}
    (hN : 0 < N) (hρ : 0 < ρ) (hμ : ρ/2 ≤ μ) (hx : N⁻¹ ≤ x)
    (hε : 0 < ε) (hδ : 0 < δ) (hδρ : δ ≤ ρ/4) (hδε : δ ≤ ε * ρ^2 / 16) :
    |x⁻¹ - μ⁻¹| ≤ ε/2 + ((N + 2/ρ)/δ^4) * (x - μ)^4 := by
  have hx₀ : 0 < x := (inv_pos.mpr hN).trans_le hx
  have hμ₀ : 0 < μ := (by positivity : (0 : ℝ) < ρ/2).trans_le hμ
  have hfactor : 0 ≤ (N + 2/ρ)/δ^4 := by positivity
  by_cases hclose : |x - μ| ≤ δ
  · have hxρ : ρ/4 ≤ x := by linarith only [(abs_le.mp hclose).1, hδρ, hμ]
    have hprod : ρ^2/8 ≤ x*μ := by
      calc
        _ = (ρ/4)*(ρ/2) := by ring
        _ ≤ _ := mul_le_mul hxρ hμ (by positivity) hx₀.le
    have heq : x⁻¹ - μ⁻¹ = (μ - x)/(x*μ) := by field_simp [hx₀.ne', hμ₀.ne']
    have hl : |x⁻¹ - μ⁻¹| ≤ ε/2 := by
      rw [heq, abs_div, abs_of_pos (mul_pos hx₀ hμ₀), abs_sub_comm, div_le_iff₀ (mul_pos hx₀ hμ₀)]
      calc
        _ ≤ δ := hclose
        _ ≤ ε * ρ^2 / 16 := hδε
        _ = (ε/2)*(ρ^2/8) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hprod (by positivity)
    exact hl.trans (le_add_of_nonneg_right (mul_nonneg hfactor (by positivity)))
  · have hp : δ^4 ≤ (x - μ)^4 := by
      have h : δ^4 ≤ |x - μ|^4 := pow_le_pow_left₀ hδ.le (le_of_not_ge hclose) _
      simpa only [← abs_pow, abs_of_nonneg (show 0 ≤ (x - μ)^4 by positivity)] using h
    have hxi : x⁻¹ ≤ N := by simpa using (inv_le_inv₀ hx₀ (inv_pos.mpr hN)).2 hx
    have hμi : μ⁻¹ ≤ 2/ρ := by
      simpa [div_eq_mul_inv, mul_comm] using (inv_le_inv₀ hμ₀ (show 0 < ρ/2 by positivity)).2 hμ
    calc
      |x⁻¹ - μ⁻¹| ≤ N + 2/ρ := by
        apply abs_le.mpr
        constructor <;> linarith only [hxi, hμi, inv_nonneg.mpr hx₀.le, inv_nonneg.mpr hμ₀.le, hN.le,
          show 0 ≤ 2/ρ by positivity]
      _ = ((N + 2/ρ)/δ^4) * δ^4 := by field_simp [hδ.ne']
      _ ≤ ((N + 2/ρ)/δ^4) * (x - μ)^4 := mul_le_mul_of_nonneg_left hp hfactor
      _ ≤ _ := le_add_of_nonneg_left (by positivity)

theorem expect_reciprocal_tendsto {Ω : ℕ → Type*} [∀ n, Fintype (Ω n)] [∀ n, Nonempty (Ω n)]
    (x : (n : ℕ) → Ω n → ℝ) (N : ℕ → ℝ) (hN : ∀ n, 0 < N n)
    (hNlarge : Tendsto N atTop atTop) (hx : ∀ n c, (N n)⁻¹ ≤ x n c)
    {ρ D : ℝ} (hρ : 0 < ρ)
    (hm : Tendsto (fun n => 𝔼 c, x n c) atTop (𝓝 ρ))
    (hmoment : ∀ n, (𝔼 c, (x n c - (𝔼 w, x n w))^4) ≤ D/(N n)^2) :
    Tendsto (fun n => 𝔼 c, (x n c)⁻¹) atTop (𝓝 ρ⁻¹) := by
  let μ (n : ℕ) := 𝔼 c, x n c
  let A (n : ℕ) := 𝔼 c, (x n c)⁻¹
  have hdiff : Tendsto (fun n => A n - (μ n)⁻¹) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.2 ?_
    intro ε hε
    let δ := min (ρ/4) (ε*ρ^2/16)
    have hδ : 0 < δ := lt_min (by positivity) (by positivity)
    have hρ₂ : ρ/2 < ρ := by linarith only [hρ]
    have hμhi : ∀ᶠ n in atTop, ρ/2 < μ n := hm.eventually (Ioi_mem_nhds hρ₂)
    have hInv : Tendsto (fun n => (N n)⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp hNlarge
    let err (n : ℕ) := ((N n + 2/ρ)/δ^4) * (D/(N n)^2)
    have herr : Tendsto err atTop (𝓝 0) := by
      have hp : Tendsto (fun n => (D/δ^4) * ((N n)⁻¹ + (2/ρ)*((N n)⁻¹)^2)) atTop (𝓝 (0 : ℝ)) := by
        simpa using (hInv.add ((hInv.pow 2).const_mul (2/ρ))).const_mul (D/δ^4)
      apply hp.congr
      intro n
      dsimp only [err]
      field_simp [(hN n).ne', hδ.ne', hρ.ne']
    have herrsmall : ∀ᶠ n in atTop, err n < ε/2 :=
      herr.eventually (Iio_mem_nhds (show 0 < ε/2 by positivity))
    filter_upwards [hμhi, herrsmall] with n hμ hsmall
    rw [Real.dist_eq, sub_zero]
    have he := real_expect_mono (fun c => reciprocal_error_bound (hN n) hρ hμ.le (hx n c)
      hε hδ (min_le_left _ _) (min_le_right _ _))
    rw [expect_add_distrib, Fintype.expect_const, ← mul_expect] at he
    have hpoint := (abs_expect_sub_le (fun c => (x n c)⁻¹) (μ n)⁻¹).trans he
    have hf : 0 ≤ (N n + 2/ρ)/δ^4 :=
      div_nonneg (add_nonneg (hN n).le (by positivity)) (by positivity)
    have hs : ((N n + 2/ρ)/δ^4) * (𝔼 c, (x n c - μ n)^4) ≤ err n :=
      mul_le_mul_of_nonneg_left (hmoment n) hf
    linarith only [hpoint, hs, hsmall]
  have hinv : Tendsto (fun n => (μ n)⁻¹) atTop (𝓝 ρ⁻¹) := hm.inv₀ hρ.ne'
  simpa only [sub_add_cancel, zero_add, A] using hdiff.add hinv

end AverageSize

section PeriodicDegrees

open Finset

end PeriodicDegrees

section ClusterAverage

open Finset Fintype Filter
open scoped Topology

def densityAtColor {V K : Type*} [Fintype V] (G : SimpleGraph V) (c : V → K) : ℝ :=
  (Nat.card (monochromatic G c).ConnectedComponent : ℝ) / Fintype.card V

def expectedUniformComponentSize {V K : Type*} [Fintype V] [DecidableEq V] [Fintype K]
    (G : SimpleGraph V) : ℝ :=
  𝔼 c : V → K, (Fintype.card V : ℝ) / Nat.card (monochromatic G c).ConnectedComponent

private theorem densityAtColor_fourth_moment {V K : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype K] [Nonempty K] (G : SimpleGraph V) {d : ℝ} (hd : 0 ≤ d)
    (hc : CoordinateBound (fun c : V → K => (Nat.card (monochromatic G c).ConnectedComponent : ℝ)) d) :
    (𝔼 c : V → K, (densityAtColor G c - (𝔼 w : V → K, densityAtColor G w))^4) ≤
      (4*d^4)/(Fintype.card V : ℝ)^2 := by
  let N : ℝ := Fintype.card V
  let count (c : V → K) : ℝ := Nat.card (monochromatic G c).ConnectedComponent
  have hN : 0 < N := by
    dsimp [N]
    exact_mod_cast (Fintype.card_pos (α := V))
  have hm : (𝔼 c : V → K, densityAtColor G c) = (𝔼 c, count c)/N := by
    unfold densityAtColor
    exact (Finset.expect_div _ count N).symm
  have h := bounded_fourth_moment hd hc
  calc
    _ = (𝔼 c, (count c - (𝔼 w, count w))^4)/N^4 := by
      rw [hm]
      change (𝔼 c, (count c/N - (𝔼 w, count w)/N)^4) = _
      simp only [← sub_div, div_pow, ← expect_div]
    _ ≤ (4*N^2*d^4)/N^4 := div_le_div_of_nonneg_right h (by positivity)
    _ = _ := by
      change _ = (4*d^4)/N^2
      field_simp [hN.ne']

theorem graph_component_mean_tendsto {V : ℕ → Type*} {K : Type*} [Fintype K] [Nonempty K]
    [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)] [∀ n, Nonempty (V n)]
    (G : ∀ n, SimpleGraph (V n)) {d : ℝ} (hd : 0 ≤ d)
    (hbound : ∀ n, CoordinateBound
      (fun c : V n → K => (Nat.card (monochromatic (G n) c).ConnectedComponent : ℝ)) d)
    (hsize : Tendsto (fun n => (Fintype.card (V n) : ℝ)) atTop atTop)
    {ρ : ℝ} (hρ : 0 < ρ) (hlim : Tendsto (fun n => 𝔼 c : V n → K, densityAtColor (G n) c) atTop (𝓝 ρ)) :
    Tendsto (fun n => expectedUniformComponentSize (K := K) (G n)) atTop (𝓝 ρ⁻¹) := by
  let N (n : ℕ) : ℝ := Fintype.card (V n)
  have hN (n : ℕ) : 0 < N n := by
    dsimp [N]
    exact_mod_cast (Fintype.card_pos (α := V n))
  have hx (n : ℕ) (c : V n → K) : (N n)⁻¹ ≤ densityAtColor (G n) c := by
    have hcard : 1 ≤ Nat.card (monochromatic (G n) c).ConnectedComponent := Nat.card_pos
    change (N n)⁻¹ ≤ (Nat.card (monochromatic (G n) c).ConnectedComponent : ℝ) / N n
    simpa only [one_div] using div_le_div_of_nonneg_right
      (show (1 : ℝ) ≤ Nat.card (monochromatic (G n) c).ConnectedComponent by exact_mod_cast hcard) (hN n).le
  have hconv := expect_reciprocal_tendsto (fun n (c : V n → K) => densityAtColor (G n) c)
    N hN hsize hx hρ hlim (fun n => densityAtColor_fourth_moment (G n) hd (hbound n))
  simpa only [expectedUniformComponentSize, densityAtColor, inv_div] using hconv

end ClusterAverage

section InducedPatch

open Finset Fintype

end InducedPatch

end

end MO407222
end MO407222_Honeycomb
section MO407222_Dual
open Finset OMA.S_mo_407222
open scoped BigOperators

namespace MO407222.Tiling

open MO407222.Geometry

theorem mem_window_iff (T : PlaneTiling) (r : ℕ) (i : T.Cell) :
    i ∈ T.window r ↔ ∃ p, p ∈ (T.tile i).region ∧ p ∈ windowBox r := by
  unfold PlaneTiling.window
  exact (T.finiteWindows r).mem_toFinset

end MO407222.Tiling
end MO407222_Dual
section MO407222_Periodic

namespace MO407222

open Filter Finset OMA.S_mo_407222 SimpleGraph
open scoped BigOperators Classical ENNReal Topology

private theorem rooted_stat_le {V W : Type} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G →g H) (he : Function.Injective e) (v : V) :
    cellsInCluster G v ≤ cellsInCluster H (e v) := by
  unfold cellsInCluster
  exact_mod_cast calc
    ((G.connectedComponentMk v).supp).ncard = (e '' (G.connectedComponentMk v).supp).ncard :=
      (Set.ncard_image_of_injective _ he).symm
    _ ≤ ((H.connectedComponentMk (e v)).supp).ncard := by
      apply Set.ncard_le_ncard _ (Set.toFinite _)
      rintro _ ⟨w,hw,rfl⟩
      simp only [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq] at hw ⊢
      exact hw.map e

theorem finite_rootAverage_le_of_hom {V W : Type} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G →g H) (he : Function.Injective e)
    (k : ℕ) [NeZero k] (v : V) :
    edgeAverage G k (fun H' => cellsInCluster H' v) ≤
      edgeAverage H k (fun H' => cellsInCluster H' (e v)) := by
  let i : V ↪ W := ⟨e,he⟩
  rw [← finite_edge_average, ← finite_edge_average]
  have nPow (α : Type) [Fintype α] : Fintype.card (α → Fin k) = k ^ Fintype.card α := by
    rw [Fintype.card_pi]
    simp
  simp only [← Nat.cast_pow, ← nPow, ← Fintype.expect_eq_sum_div_card]
  rw [← expect_restrict_embedding i]
  simp only [Fintype.expect_eq_sum_div_card]
  apply div_le_div_of_nonneg_right (sum_le_sum ?_) (by positivity)
  intro c _
  let e' : monoGraph G (c ∘ i) →g monoGraph H c := ⟨i,fun h => ⟨e.map_adj h.1,h.2⟩⟩
  exact rooted_stat_le e' he v

noncomputable def latticeSquare (r : ℕ) : Finset (ℤ × ℤ) :=
  Icc (-(r : ℤ)) (r : ℤ) ×ˢ Icc (-(r : ℤ)) (r : ℤ)

@[simp] theorem mem_latticeSquare (r : ℕ) (v : ℤ × ℤ) : v ∈ latticeSquare r ↔
    |v.1| ≤ (r : ℤ) ∧ |v.2| ≤ (r : ℤ) := by
  simp only [latticeSquare, mem_product, mem_Icc, abs_le]


end MO407222
end MO407222_Periodic
section MO407222_Spatial

namespace MO407222

open Filter Finset OMA.S_mo_407222 SimpleGraph
open scoped BigOperators Classical ENNReal Topology

noncomputable def expectedClusterMass {V : Type} [Fintype V] (G : SimpleGraph V) (k : ℕ) : ℚ :=
  ∑ v : V, edgeAverage G k (fun H => cellsInCluster H v)

theorem meanOverColors_cell_eq_mass_div_card {V : Type} [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    meanOverColors .cell G k = expectedClusterMass G k / Fintype.card V := by
  let := Classical.decEq V
  unfold meanOverColors meanInGraph expectedClusterMass
  simp_rw [← finite_edge_average]
  simp only [div_eq_mul_inv, ← sum_mul]
  rw [sum_comm (s := (univ : Finset (V → Fin k))) (t := (univ : Finset V))]
  ring

theorem rootAverage_nonneg {V : Type} [Fintype V] (G : SimpleGraph V) (k : ℕ) (v : V) :
    0 ≤ edgeAverage G k (fun H => cellsInCluster H v) := by
  rw [← finite_edge_average]
  exact div_nonneg (sum_nonneg fun _ _ => Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _)

theorem sum_clusterMass_le {W I : Type} [Fintype W] [Fintype I]
    {V : I → Type} [∀ i, Fintype (V i)] (H : SimpleGraph W) (G : ∀ i, SimpleGraph (V i))
    (e : ∀ i, G i →g H) (he : Function.Injective (fun a : Σ i, V i => e a.1 a.2))
    (k : ℕ) [NeZero k] : (∑ i, expectedClusterMass (G i) k) ≤ expectedClusterMass H k := by
  let f (w : W) := edgeAverage H k (fun H' => cellsInCluster H' w)
  let emb : (Σ i, V i) ↪ W := ⟨fun a => e a.1 a.2,he⟩
  have hInj (i : I) : Function.Injective (e i) := fun v w h => by
    have ha : (⟨i,v⟩ : Σ j, V j) = ⟨i,w⟩ := he h
    simpa using ha
  calc
    _ ≤ ∑ i, ∑ v : V i, f (e i v) := sum_le_sum (fun i _ => sum_le_sum (fun v _ =>
      finite_rootAverage_le_of_hom (e i) (hInj i) k v))
    _ = ∑ a ∈ (univ : Finset (Σ i, V i)).map emb, f a := by
      rw [sum_map, Fintype.sum_sigma]
      rfl
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun w _ _ => rootAverage_nonneg H k w)

noncomputable def expectedComponentDeficit {V : Type} [Fintype V] (G : SimpleGraph V) (k : ℕ) : ℚ :=
  𝔼 c : V → Fin k, ((Fintype.card V : ℚ) - Nat.card (monoGraph G c).ConnectedComponent)

theorem sum_componentDeficit_le {W I : Type} [Fintype W] [Fintype I]
    {V : I → Type} [∀ i, Fintype (V i)] (H : SimpleGraph W) (G : ∀ i, SimpleGraph (V i))
    (e : ∀ i, G i →g H) (he : Function.Injective (fun a : Σ i, V i => e a.1 a.2))
    (k : ℕ) [NeZero k] : (∑ i, expectedComponentDeficit (G i) k) ≤ expectedComponentDeficit H k := by
  let emb : (Σ i, V i) ↪ W := ⟨fun a => e a.1 a.2,he⟩
  let U := {w : W // w ∉ Set.range emb}
  let := Fintype.ofFinite U
  let equiv : (Σ i, V i) ⊕ U ≃ W :=
    (Equiv.sumCongr (Equiv.ofInjective emb emb.injective) (Equiv.refl U)).trans
      (Equiv.sumCompl (fun w => w ∈ Set.range emb))
  have hcard : Fintype.card W = (∑ i, Fintype.card (V i)) + Nat.card U := by
    rw [← Fintype.card_congr equiv, Fintype.card_sum, Fintype.card_sigma, Nat.card_eq_fintype_card]
  let Q (i : I) (c : V i → Fin k) : ℚ := (Fintype.card (V i) : ℚ) - Nat.card (monoGraph (G i) c).ConnectedComponent
  let em (i : I) : V i ↪ W := ⟨e i,fun x y h => by
    have eq : (⟨i,x⟩ : Σ j, V j) = ⟨i,y⟩ := he h
    simpa using eq⟩
  have point (c : W → Fin k) : (∑ i, Q i (c ∘ em i)) ≤
      (Fintype.card W : ℚ) - Nat.card (monoGraph H c).ConnectedComponent := by
    let hom (i : I) : monoGraph (G i) (c ∘ em i) →g monoGraph H c :=
      ⟨em i,fun h => ⟨(e i).map_adj h.1,h.2⟩⟩
    have covered (w : W) (hw : ¬ w ∉ Set.range emb) : ∃ i v, hom i v = w := by
      obtain ⟨⟨i,v⟩,hv⟩ := not_not.mp hw
      exact ⟨i,v,hv⟩
    have hc := componentCount_cover (monoGraph H c) (fun i => monoGraph (G i) (c ∘ em i))
      hom (fun w => w ∉ Set.range emb) covered
    have hcard' := (show (Fintype.card W : ℚ) = (∑ i, (Fintype.card (V i) : ℚ)) + Nat.card U by exact_mod_cast hcard)
    have hc' : (Nat.card (monoGraph H c).ConnectedComponent : ℚ) ≤
        (∑ i, (Nat.card (monoGraph (G i) (c ∘ em i)).ConnectedComponent : ℚ)) + Nat.card U := by
      exact_mod_cast hc
    simp only [Q, sum_sub_distrib]
    linarith
  change (∑ i, 𝔼 c : V i → Fin k, Q i c) ≤ _
  simp_rw [← expect_restrict_embedding (em _) (Q _) ]
  rw [← expect_sum_comm]
  simp only [expectedComponentDeficit, Fintype.expect_eq_sum_div_card]
  exact div_le_div_of_nonneg_right (sum_le_sum (fun c _ => point c)) (by positivity)

theorem sum_min_le_min_sums {I : Type} (s : Finset I) (f g : I → ℝ) :
    (∑ i ∈ s, min (f i) (g i)) ≤ min (∑ i ∈ s, f i) (∑ i ∈ s, g i) :=
  le_min (sum_le_sum fun _ _ => min_le_left _ _) (sum_le_sum fun _ _ => min_le_right _ _)

theorem tendsto_of_capped_limits {X : Type} {l : Filter X} (f : X → ℝ≥0∞)
    (h : ∀ n : ℕ, ∃ m : ℝ≥0∞, Tendsto (fun x => min (f x) (n : ℝ≥0∞)) l (𝓝 m)) :
    ∃ m : ℝ≥0∞, Tendsto f l (𝓝 m) := by
  choose m hm using h
  by_cases hb : ∃ n, m n < (n : ℝ≥0∞)
  · obtain ⟨n,hn⟩ := hb
    refine ⟨m n,(hm n).congr' ?_⟩
    filter_upwards [(tendsto_order.mp (hm n)).2 n hn] with x hx
    by_cases he : f x ≤ (n : ℝ≥0∞)
    · exact min_eq_left he
    · rw [min_eq_right (le_of_not_ge he)] at hx
      exact (lt_irrefl _ hx).elim
  · refine ⟨∞,tendsto_order.2 ⟨?_,fun _ h' => (not_lt_of_ge le_top h').elim⟩⟩
    intro a ha
    obtain ⟨n,hn⟩ := ENNReal.exists_nat_gt ha.ne
    have hlt : a < m n := hn.trans_le (le_of_not_gt fun h' => hb ⟨n,h'⟩)
    filter_upwards [(tendsto_order.mp (hm n)).1 a hlt] with x hx
    exact hx.trans_le (min_le_left _ _)

private theorem inv_expect_le_expect_inv {Ω : Type} [Fintype Ω] [Nonempty Ω]
    (x : Ω → ℝ) (hx : ∀ a, 0 < x a) : (𝔼 a, x a)⁻¹ ≤ 𝔼 a, (x a)⁻¹ := by
  let m := 𝔼 a, x a
  have hm : 0 < m := by
    unfold m
    rw [Fintype.expect_eq_sum_div_card]
    exact div_pos (sum_pos (fun a _ => hx a) univ_nonempty) (by exact_mod_cast Fintype.card_pos (α := Ω))
  have ht (a : Ω) : 2*m⁻¹ - x a * (m^2)⁻¹ ≤ (x a)⁻¹ := by
    rw [← one_div (x a), le_div_iff₀ (hx a)]
    field_simp
    nlinarith [sq_nonneg (m-x a)]
  have he : (𝔼 a, (2*m⁻¹ - x a * (m^2)⁻¹)) ≤ (𝔼 a, (x a)⁻¹) := by
    simp only [Fintype.expect_eq_sum_div_card]
    exact div_le_div_of_nonneg_right (sum_le_sum fun a _ => ht a) (by positivity)
  have distrib : (𝔼 a, (x a * (m^2)⁻¹)) = m * (m^2)⁻¹ := by
    conv => left; simp only [Fintype.expect_eq_sum_div_card, ← sum_mul]
    change (∑ a, x a) * (m^2)⁻¹ / (Fintype.card Ω : ℝ) = m * (m^2)⁻¹
    rw [show m = (∑ a, x a) / (Fintype.card Ω : ℝ) from Fintype.expect_eq_sum_div_card _]
    ring
  rw [expect_sub_distrib, expect_const univ_nonempty, distrib] at he
  change (2*m⁻¹ - m * (m^2)⁻¹) ≤ _ at he
  have eq : 2*m⁻¹ - m * (m^2)⁻¹ = m⁻¹ := by field_simp; norm_num
  exact eq ▸ he

private theorem densityAtColor_pos {V K : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    (c : V → K) : 0 < densityAtColor G c := by
  unfold densityAtColor
  exact div_pos (by exact_mod_cast Nat.card_pos (α := (monochromatic G c).ConnectedComponent))
    (by exact_mod_cast Fintype.card_pos (α := V))

theorem graph_component_mean_converges {V : ℕ → Type} {K : Type} [Fintype K] [Nonempty K]
    [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)] [∀ n, Nonempty (V n)]
    (G : ∀ n, SimpleGraph (V n)) {d : ℝ} (hd : 0 ≤ d)
    (hbound : ∀ n, CoordinateBound
      (fun c : V n → K => (Nat.card (monochromatic (G n) c).ConnectedComponent : ℝ)) d)
    (hsize : Tendsto (fun n => (Fintype.card (V n) : ℝ)) atTop atTop)
    {ρ : ℝ} (hlim : Tendsto (fun n => 𝔼 c : V n → K, densityAtColor (G n) c) atTop (𝓝 ρ)) :
    ∃ m : ℝ≥0∞, Tendsto (fun n => ENNReal.ofReal (expectedUniformComponentSize (K := K) (G n)))
      atTop (𝓝 m) := by
  let D (n : ℕ) := 𝔼 c : V n → K, densityAtColor (G n) c
  have hD (n : ℕ) : 0 < D n := by
    unfold D
    rw [Fintype.expect_eq_sum_div_card]
    exact div_pos (sum_pos (fun c _ => densityAtColor_pos (G n) c) univ_nonempty) (by positivity)
  by_cases hp : 0 < ρ
  · exact ⟨ENNReal.ofReal ρ⁻¹,(ENNReal.continuous_ofReal.tendsto _).comp
      (graph_component_mean_tendsto G hd hbound hsize hp hlim)⟩
  · have hz : ρ = 0 := le_antisymm (le_of_not_gt hp)
      (ge_of_tendsto hlim (Eventually.of_forall fun n => (hD n).le))
    have hDinv : Tendsto (fun n => (D n)⁻¹) atTop atTop := by
      apply tendsto_inv_nhdsGT_zero.comp
      rw [nhdsWithin, tendsto_inf, tendsto_principal]
      rw [hz] at hlim
      exact ⟨hlim,Eventually.of_forall hD⟩
    have hInvLe (n : ℕ) : (D n)⁻¹ ≤ expectedUniformComponentSize (K := K) (G n) := by
      have h := inv_expect_le_expect_inv (densityAtColor (K := K) (G n)) (densityAtColor_pos (G n))
      simpa only [expectedUniformComponentSize, densityAtColor, inv_div, D] using h
    exact ⟨∞,ENNReal.tendsto_ofReal_atTop.comp (tendsto_atTop_mono hInvLe hDinv)⟩

theorem meanOverColors_cluster_eq_expectedComponentSize {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) :
    (meanOverColors .cluster G k : ℝ) = expectedUniformComponentSize (K := Fin k) G := by
  unfold meanOverColors meanInGraph expectedUniformComponentSize
  simp only [Fintype.expect_eq_sum_div_card, Fintype.card_pi, Fintype.card_fin, prod_const, card_univ]
  push_cast
  apply congrArg (fun a : ℝ => a / (k : ℝ) ^ Fintype.card V)
  exact sum_congr (by ext c; simp) (fun _ _ => rfl)

end MO407222
end MO407222_Spatial
section MO407222_TileBounds

namespace MO407222

open Filter Finset Set MeasureTheory OMA.S_mo_407222
open scoped BigOperators Classical ENNReal Topology

theorem tile_region_nonempty (t : Tile) : t.region.Nonempty := by
  obtain ⟨e⟩ := t.closedDisk
  have h : (0 : Plane) ∈ windowBox 1 := by simp [windowBox, Prod.le_def]
  exact ⟨(e.symm ⟨0,h⟩).val,(e.symm ⟨0,h⟩).property⟩

theorem region_injective (T : PlaneTiling) : Function.Injective (fun i => (T.tile i).region) := by
  intro i j he
  by_contra hij
  have ht : (_root_.interior (T.tile i).region).Nonempty := by
    apply closure_nonempty_iff.mp
    rw [(T.tile i).regularRegion]
    exact tile_region_nonempty (T.tile i)
  have h := T.disjointInteriors hij
  change (T.tile i).region = (T.tile j).region at he
  change Disjoint (_root_.interior (T.tile i).region) (_root_.interior (T.tile j).region) at h
  rw [← he] at h
  obtain ⟨p,hp⟩ := ht
  exact (Set.disjoint_left.mp h) hp hp

theorem mem_windowBox_dist (p : Plane) (r : ℕ) : p ∈ windowBox r ↔ dist p 0 ≤ r := by
  simp only [windowBox, Set.mem_Icc, Prod.le_def, Prod.dist_eq, max_le_iff, Prod.fst_zero,
    Prod.snd_zero, Real.dist_eq, sub_zero, abs_le]
  tauto

private theorem rectangle_in_window (B : Rectangle) : ∃ r : ℕ, B.openRegion ⊆ windowBox r := by
  obtain ⟨r,hr⟩ := exists_nat_ge (|B.left|+|B.right|+|B.bottom|+|B.top|)
  refine ⟨r,?_⟩
  rintro p ⟨⟨hl,hr'⟩,⟨hb,ht⟩⟩
  change (-(r : ℝ) ≤ p.1 ∧ -(r : ℝ) ≤ p.2) ∧ (p.1 ≤ r ∧ p.2 ≤ r)
  have hL := abs_nonneg B.left
  have hR := abs_nonneg B.right
  have hB := abs_nonneg B.bottom
  have hT := abs_nonneg B.top
  have hl' : -(r : ℝ) ≤ B.left := by linarith [neg_abs_le B.left]
  have hr'' : B.right ≤ (r : ℝ) := by linarith [le_abs_self B.right]
  have hb' : -(r : ℝ) ≤ B.bottom := by linarith [neg_abs_le B.bottom]
  have ht' : B.top ≤ (r : ℝ) := by linarith [le_abs_self B.top]
  exact ⟨⟨hl'.trans hl.le,hb'.trans hb.le⟩,⟨hr'.le.trans hr'',ht.le.trans ht'⟩⟩

private theorem finite_contained (T : PlaneTiling) (B : Rectangle) :
    {i : T.Cell | (T.tile i).region ⊆ B.openRegion}.Finite := by
  obtain ⟨r,hr⟩ := rectangle_in_window B
  apply (T.finiteWindows r).subset
  intro i hi
  obtain ⟨p,hp⟩ := tile_region_nonempty (T.tile i)
  exact ⟨p,hp,hr (hi hp)⟩

noncomputable def containedTiles (T : PlaneTiling) (B : Rectangle) : Finset T.Cell :=
  (finite_contained T B).toFinset

@[simp] theorem mem_containedTiles (T : PlaneTiling) (B : Rectangle) (i : T.Cell) :
    i ∈ containedTiles T B ↔ (T.tile i).region ⊆ B.openRegion := Set.Finite.mem_toFinset _

theorem containedTiles_disjoint (T : PlaneTiling) {A B : Rectangle}
    (h : Disjoint A.openRegion B.openRegion) : Disjoint (containedTiles T A) (containedTiles T B) := by
  rw [Finset.disjoint_left]
  intro i hi hj
  obtain ⟨p,hp⟩ := tile_region_nonempty (T.tile i)
  exact (Set.disjoint_left.mp h) ((mem_containedTiles T A i).1 hi hp) ((mem_containedTiles T B i).1 hj hp)

theorem containedTiles_mono (T : PlaneTiling) {A B : Rectangle} (h : A.Fits B) :
    containedTiles T A ⊆ containedTiles T B := by
  intro i hi
  exact (mem_containedTiles T B i).2 (((mem_containedTiles T A i).1 hi).trans h.openRegion_subset)

theorem window_nonempty (T : PlaneTiling) (r : ℕ) : (T.window r).Nonempty := by
  obtain ⟨i,hi⟩ := Set.mem_iUnion.1 (show (0 : Plane) ∈ ⋃ j, (T.tile j).region from
    T.covers.symm ▸ Set.mem_univ 0)
  refine ⟨i,(Tiling.mem_window_iff T r i).2 ⟨0,hi,?_⟩⟩
  rw [mem_windowBox_dist, dist_self]
  positivity

private theorem volume_openRegion (B : Rectangle) :
    volume B.openRegion = ENNReal.ofReal B.area := by
  change (volume.prod volume) (Ioo B.left B.right ×ˢ Ioo B.bottom B.top) = _
  simp only [Measure.prod_prod, Real.volume_Ioo]
  change ENNReal.ofReal B.width * ENNReal.ofReal B.height = ENNReal.ofReal B.area
  exact (ENNReal.ofReal_mul B.width_positive.le).symm

private theorem openRegion_square (p : Plane) (r : ℝ) (hr : 0 < r) :
    ((Rectangle.centered r hr).translate p).openRegion = Metric.ball p r := by
  ext q
  change ((-r+p.1 < q.1 ∧ q.1 < r+p.1) ∧ (-r+p.2 < q.2 ∧ q.2 < r+p.2)) ↔ dist q p < r
  simp only [Prod.dist_eq, Real.dist_eq, max_lt_iff, abs_lt]
  constructor <;> rintro ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩ <;> exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

private theorem closedRegion_square (p : Plane) (r : ℝ) (hr : 0 < r) :
    ((Rectangle.centered r hr).translate p).closedRegion = Metric.closedBall p r := by
  ext q
  change ((-r+p.1 ≤ q.1 ∧ q.1 ≤ r+p.1) ∧ (-r+p.2 ≤ q.2 ∧ q.2 ≤ r+p.2)) ↔ dist q p ≤ r
  simp only [Prod.dist_eq, Real.dist_eq, max_le_iff, abs_le]
  constructor <;> rintro ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩ <;> exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

private theorem volume_ball_plane (p : Plane) (r : ℝ) (hr : 0 < r) :
    volume (Metric.ball p r) = ENNReal.ofReal ((2*r)^2) := by
  rw [← openRegion_square p r hr, volume_openRegion, Rectangle.area,
    Rectangle.width_translate, Rectangle.height_translate]
  congr 1
  dsimp [Rectangle.centered, Rectangle.width, Rectangle.height]; ring

private theorem volume_closedBall_plane_zero (r : ℕ) :
    volume (windowBox r) = ENNReal.ofReal ((2*(r : ℝ))^2) := by
  have eq : windowBox r = Icc (-(r : ℝ)) r ×ˢ Icc (-(r : ℝ)) r := by
    ext p; simp only [windowBox, Set.mem_Icc, Prod.le_def, mem_prod]; tauto
  rw [eq]
  change (volume.prod volume) _ = _
  simp only [Measure.prod_prod, Real.volume_Icc]
  rw [← ENNReal.ofReal_mul (by linarith [Nat.cast_nonneg (α := ℝ) r])]
  congr 1
  ring

structure UniformTileBounds (T : PlaneTiling) where
  innerRadius : ℝ
  outerRadius : ℝ
  inner_pos : 0 < innerRadius
  outer_pos : 0 < outerRadius
  center : T.Cell → Plane
  inner_subset : ∀ i, Metric.ball (center i) innerRadius ⊆ _root_.interior (T.tile i).region
  subset_outer : ∀ i, (T.tile i).region ⊆ Metric.closedBall (center i) outerRadius

namespace UniformTileBounds

variable {T : PlaneTiling} (U : UniformTileBounds T)

private theorem inner_balls_disjoint : Pairwise (fun i j : T.Cell =>
    Disjoint (Metric.ball (U.center i) U.innerRadius) (Metric.ball (U.center j) U.innerRadius)) :=
  fun i j h => (T.disjointInteriors h).mono (U.inner_subset i) (U.inner_subset j)

private theorem pack_bound (s : Finset T.Cell) {A : Set Plane} {v : ℝ} (hv : 0 ≤ v)
    (hvol : volume A = ENNReal.ofReal v)
    (h : ∀ i ∈ s, Metric.ball (U.center i) U.innerRadius ⊆ A) :
    (s.card : ℝ) * (2*U.innerRadius)^2 ≤ v := by
  have hm : volume (⋃ i ∈ s, Metric.ball (U.center i) U.innerRadius) ≤ volume A :=
    measure_mono (iUnion₂_subset h)
  have hd : (s : Set T.Cell).PairwiseDisjoint (fun i => Metric.ball (U.center i) U.innerRadius) :=
    fun _ _ _ _ hne => U.inner_balls_disjoint hne
  rw [measure_biUnion_finset hd (fun _ _ => measurableSet_ball),hvol] at hm
  simp_rw [volume_ball_plane _ _ U.inner_pos] at hm
  rw [sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)] at hm
  exact (ENNReal.ofReal_le_ofReal_iff hv).mp hm

theorem card_contained_le (B : Rectangle) :
    ((containedTiles T B).card : ℝ) ≤ ((2*U.innerRadius)^2)⁻¹ * B.area := by
  have h := U.pack_bound (containedTiles T B) B.area_positive.le (volume_openRegion B) (by
    intro i hi
    exact ((U.inner_subset i).trans interior_subset).trans ((mem_containedTiles T B i).1 hi))
  rw [inv_mul_eq_div]
  exact (le_div_iff₀ (by have := U.inner_pos; positivity)).2 h

include U in
theorem exists_degree_bound : ∃ d : ℕ, ∀ (r : ℕ) (v : ↥(T.window r)),
    ((univ : Finset ↥(T.window r)).filter fun w => (T.patch r).Adj v w).card ≤ d := by
  obtain ⟨d,hd⟩ := exists_nat_ge ((2*(2*U.outerRadius+U.innerRadius))^2 / (2*U.innerRadius)^2)
  refine ⟨d,fun r v => ?_⟩
  let e : ↥(T.window r) ↪ T.Cell := ⟨Subtype.val,Subtype.val_injective⟩
  let N := univ.filter fun w => (T.patch r).Adj v w
  let R := 2*U.outerRadius+U.innerRadius
  have hR : 0 < R := by have := U.outer_pos; have := U.inner_pos; dsimp [R]; positivity
  have hpack := U.pack_bound (N.map e) (sq_nonneg (2*R)) (volume_ball_plane (U.center v.val) R hR) (by
    intro i hi
    obtain ⟨w,hw,rfl⟩ := Finset.mem_map.1 hi
    have hadj : T.dual.Adj v.val w.val := (mem_filter.1 hw).2
    obtain ⟨_,p,q,_,hseg⟩ := hadj
    have hp := hseg (left_mem_segment ℝ p q)
    have hpv := U.subset_outer v.val hp.1
    have hpw := U.subset_outer w.val hp.2
    have hvc : dist (U.center w.val) (U.center v.val) ≤ 2*U.outerRadius := by
      rw [two_mul]
      exact (dist_triangle _ p _).trans (add_le_add (by simpa [dist_comm] using hpw) hpv)
    intro z hz
    change dist z (U.center w.val) < U.innerRadius at hz
    change dist z (U.center v.val) < R
    have ht := dist_triangle z (U.center w.val) (U.center v.val)
    dsimp [R]; linarith)
  rw [card_map] at hpack
  have hN := (le_div_iff₀ (show 0 < (2*U.innerRadius)^2 by have := U.inner_pos; positivity)).2 hpack
  exact_mod_cast hN.trans hd

theorem card_window_lower (r : ℕ) : ((2*(r : ℝ))^2) ≤
    ((T.window r).card : ℝ) * (2*U.outerRadius)^2 := by
  have hcover' : windowBox r ⊆ ⋃ i ∈ T.window r, Metric.closedBall (U.center i) U.outerRadius := by
    intro p hp
    obtain ⟨i,hi⟩ := Set.mem_iUnion.1 (show p ∈ ⋃ j, (T.tile j).region from T.covers.symm ▸ mem_univ p)
    exact Set.mem_iUnion₂.2 ⟨i,(Tiling.mem_window_iff T r i).2 ⟨p,hi,hp⟩,U.subset_outer i hi⟩
  have hvol (p : Plane) : volume (Metric.closedBall p U.outerRadius) = ENNReal.ofReal ((2*U.outerRadius)^2) := by
    rw [← closedRegion_square p _ U.outer_pos]
    change (volume.prod volume) (Icc (-U.outerRadius+p.1) (U.outerRadius+p.1) ×ˢ
      Icc (-U.outerRadius+p.2) (U.outerRadius+p.2)) = _
    simp only [Measure.prod_prod, Real.volume_Icc]
    rw [
      show U.outerRadius+p.1-(-U.outerRadius+p.1) = 2*U.outerRadius by ring,
      show U.outerRadius+p.2-(-U.outerRadius+p.2) = 2*U.outerRadius by ring,
      pow_two, ← ENNReal.ofReal_mul (by have := U.outer_pos; positivity)]
  have hm := (measure_mono (μ := volume) hcover').trans (measure_biUnion_finset_le _ _)
  rw [volume_closedBall_plane_zero] at hm
  simp_rw [hvol] at hm
  rw [sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)] at hm
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hm

include U in
theorem card_window_tendsto : Tendsto (fun r => ((T.window r).card : ℝ)) atTop atTop := by
  have hR : 0 < (2*U.outerRadius)^2 := by have := U.outer_pos; positivity
  refine tendsto_atTop.2 fun z => ?_
  obtain ⟨n,hn⟩ := exists_nat_ge (max 1 (z*(2*U.outerRadius)^2))
  filter_upwards [eventually_ge_atTop n] with r hr
  have hr' : (n : ℝ) ≤ r := by exact_mod_cast hr
  have h₁ := (le_max_left 1 (z*(2*U.outerRadius)^2)).trans (hn.trans hr')
  have h₂ := (le_max_right 1 (z*(2*U.outerRadius)^2)).trans (hn.trans hr')
  apply (le_of_mul_le_mul_right ?_ hR)
  exact h₂.trans ((show (r : ℝ) ≤ (2*(r : ℝ))^2 by nlinarith [sq_nonneg ((r : ℝ)-1)]).trans
    (U.card_window_lower r))

theorem contained_centered_le_window {r : ℕ} (hr : 0 < (r : ℝ)) :
    containedTiles T (Rectangle.centered r hr) ⊆ T.window r := by
  intro i hi
  obtain ⟨p,hp⟩ := tile_region_nonempty (T.tile i)
  have h := (mem_containedTiles T _ i).1 hi hp
  exact (Tiling.mem_window_iff T r i).2 ⟨p,hp,by
    obtain ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩ := h
    exact ⟨⟨h₁.le,h₃.le⟩,⟨h₂.le,h₄.le⟩⟩⟩

theorem window_le_contained_centered {r d : ℕ} (hd : 2*U.outerRadius < d) :
    T.window r ⊆ containedTiles T (Rectangle.centered ((r : ℝ)+d) (by
      have : (0 : ℝ) < d := by linarith [U.outer_pos]
      positivity)) := by
  intro i hi
  obtain ⟨p,hp,hw⟩ := (Tiling.mem_window_iff T r i).1 hi
  refine (mem_containedTiles T _ i).2 fun q hq => ?_
  have hpc : dist p (U.center i) ≤ U.outerRadius := U.subset_outer i hp
  have hqc : dist q (U.center i) ≤ U.outerRadius := U.subset_outer i hq
  have hw' := (mem_windowBox_dist p r).1 hw
  have hq' : dist q 0 < (r : ℝ)+d := by
    have hqt := dist_triangle q (U.center i) p
    have hqt' := dist_triangle q p (0 : Plane)
    have hcp : dist (U.center i) p ≤ U.outerRadius := by rwa [dist_comm]
    linarith
  have h := hq'
  simp only [Prod.dist_eq, Prod.fst_zero, Prod.snd_zero, Real.dist_eq, sub_zero, max_lt_iff, abs_lt] at h
  exact h

end UniformTileBounds

end MO407222
end MO407222_TileBounds
section MO407222_WindowLimits

namespace MO407222

open Filter Finset Set OMA.S_mo_407222
open scoped BigOperators Classical ENNReal Topology

def LinearlyRepetitive (T : PlaneTiling) : Prop :=
  ∃ c : ℝ, 1 ≤ c ∧ ∀ (A B : Rectangle) (s : ℝ), 1 ≤ s → A.AtScale s →
    c*s ≤ B.width → c*s ≤ B.height → ∃ u : Plane, (A.translate u).Fits B ∧
      ∀ i ∈ containedTiles T A, ∃ j : T.Cell, (T.tile j).region = (fun p => u+p) '' (T.tile i).region

private theorem containedTiles_translate_hom (T : PlaneTiling) (A : Rectangle) (u : Plane)
    (h : ∀ i ∈ containedTiles T A, ∃ j : T.Cell, (T.tile j).region = (fun p => u+p) '' (T.tile i).region) :
    ∃ e : T.onCells (containedTiles T A) →g T.onCells (containedTiles T (A.translate u)),
      Function.Injective e := by
  choose f hf using fun i : ↥(containedTiles T A) => h i.val i.property
  have hmem (i : ↥(containedTiles T A)) : f i ∈ containedTiles T (A.translate u) := by
    apply (mem_containedTiles T _ _).2
    rw [hf i]
    rintro _ ⟨p,hp,rfl⟩
    exact Rectangle.add_mem_openRegion_translate ((mem_containedTiles T _ _).1 i.property hp)
  have h_injective : Function.Injective f := by
    intro i j he
    apply Subtype.ext
    apply region_injective T
    have e : (fun p => u+p) '' (T.tile i.val).region = (fun p => u+p) '' (T.tile j.val).region := by
      rw [← hf i, ← hf j, he]
    apply Set.image_injective.mpr (add_right_injective u)
    exact e
  let e : T.onCells (containedTiles T A) →g T.onCells (containedTiles T (A.translate u)) :=
    ⟨fun i => ⟨f i,hmem i⟩,?_⟩
  · exact ⟨e,fun i j he => h_injective (congrArg Subtype.val he)⟩
  · intro i j hij
    change T.dual.Adj i.val j.val at hij
    change T.dual.Adj (f i) (f j)
    obtain ⟨hne,p,q,hpq,hseg⟩ := hij
    refine ⟨fun h' => hne (congrArg Subtype.val (h_injective h')),u+p,u+q,fun h' => hpq (add_left_cancel h'),?_⟩
    rw [← segment_translate_image ℝ u p q, hf i, hf j]
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨⟨z,(hseg hz).1,rfl⟩,⟨z,(hseg hz).2,rfl⟩⟩

private def PatchSuperadditive (T : PlaneTiling) (F : Finset T.Cell → ℝ) : Prop :=
  ∀ {I : Type} [Fintype I] (s : I → Finset T.Cell) (t : Finset T.Cell)
    (e : ∀ i, T.onCells (s i) →g T.onCells t),
    Function.Injective (fun a : Σ i, ↥(s i) => e a.1 a.2) → (∑ i, F (s i)) ≤ F t

private theorem PatchSuperadditive.le_of_hom {T : PlaneTiling} {F : Finset T.Cell → ℝ}
    (hF : PatchSuperadditive T F) {s t : Finset T.Cell} (e : T.onCells s →g T.onCells t)
    (he : Function.Injective e) : F s ≤ F t := by
  have h : Function.Injective (fun a : Σ _ : Unit, ↥s => e a.2) := by
    rintro ⟨⟨⟩,i⟩ ⟨⟨⟩,j⟩ hj
    exact congrArg (Sigma.mk ()) (he hj)
  simpa using hF (fun _ : Unit => s) t (fun _ => e) h

private theorem PatchSuperadditive.mono {T : PlaneTiling} {F : Finset T.Cell → ℝ}
    (hF : PatchSuperadditive T F) {s t : Finset T.Cell} (h : s ⊆ t) : F s ≤ F t := by
  let e : T.onCells s →g T.onCells t := ⟨fun i => ⟨i.val,h i.property⟩,fun h' => h'⟩
  exact hF.le_of_hom e (fun _ _ he => Subtype.ext (congrArg (fun v : ↥t => v.val) he))

private theorem PatchSuperadditive.on_containedTiles {T : PlaneTiling} {F : Finset T.Cell → ℝ}
    (hF : PatchSuperadditive T F) : Rectangle.Superadditive (fun B => F (containedTiles T B)) := by
  intro I _ B R hfit hdisj _
  let e (i : I) : T.onCells (containedTiles T (R i)) →g T.onCells (containedTiles T B) :=
    ⟨fun v => ⟨v.val,containedTiles_mono T (hfit i) v.property⟩,fun h => h⟩
  apply hF (fun i => containedTiles T (R i)) _ e
  rintro ⟨i,v⟩ ⟨j,w⟩ h
  have he : v.val = w.val := congrArg Subtype.val h
  by_cases hij : i = j
  · subst j
    exact congrArg (Sigma.mk i) (Subtype.ext he)
  · exact ((Finset.disjoint_left.mp (containedTiles_disjoint T (hdisj hij))) v.property
      (he.symm ▸ w.property)).elim

private theorem PatchSuperadditive.repeats {T : PlaneTiling} {F : Finset T.Cell → ℝ}
    (hF : PatchSuperadditive T F) (hrep : LinearlyRepetitive T) :
    ∃ c : ℝ, 1 ≤ c ∧ Rectangle.Repeats (fun B => F (containedTiles T B)) c := by
  obtain ⟨c,hc,h⟩ := hrep
  refine ⟨c,hc,fun A B s hs hA hbw hbh => ?_⟩
  obtain ⟨u,hfit,hu⟩ := h A B s hs hA hbw hbh
  obtain ⟨e,he⟩ := containedTiles_translate_hom T A u hu
  exact ⟨A.translate u,hfit,A.width_translate u,A.height_translate u,hF.le_of_hom e he⟩

private noncomputable def cap (F : Rectangle → ℝ) (m : ℝ) (B : Rectangle) : ℝ :=
  min (F B) (m * B.area)

private theorem cap_superadditive {F : Rectangle → ℝ} (hF : Rectangle.Superadditive F) (m : ℝ) :
    Rectangle.Superadditive (cap F m) := by
  intro I _ B R hfit hdisj harea
  refine (sum_min_le_min_sums univ (fun i => F (R i)) (fun i => m*(R i).area)).trans (min_le_min ?_ ?_)
  · exact hF B R hfit hdisj harea
  · rw [← mul_sum, harea]

private theorem cap_repeats {F : Rectangle → ℝ} {c : ℝ} (h : Rectangle.Repeats F c) (m : ℝ) :
    Rectangle.Repeats (cap F m) c := by
  intro A B s hs hA hw hh
  obtain ⟨Q,hfit,hqw,hqh,hf⟩ := h A B s hs hA hw hh
  refine ⟨Q,hfit,hqw,hqh,min_le_min hf (le_of_eq ?_)⟩
  simp [Rectangle.area, hqw, hqh]

private theorem normalized_cap (F : Rectangle → ℝ) (m : ℝ) (B : Rectangle) :
    Rectangle.normalized (cap F m) B = min (Rectangle.normalized F B) m := by
  unfold Rectangle.normalized cap
  rw [div_eq_mul_inv, min_mul_of_nonneg _ _ (inv_nonneg.mpr B.area_positive.le),
    show m * B.area * B.area⁻¹ = m by rw [mul_assoc, mul_inv_cancel₀ B.area_positive.ne', mul_one],
    div_eq_mul_inv]

private noncomputable def squareArea (r : ℕ) : ℝ := (2*(r : ℝ))^2

private theorem centered_area {r : ℕ} (hr : 0 < (r : ℝ)) :
    (Rectangle.centered r hr).area = squareArea r := by
  dsimp [Rectangle.centered, Rectangle.area, Rectangle.width, Rectangle.height, squareArea]
  ring

private theorem squareArea_pos {r : ℕ} (hr : 0 < r) : 0 < squareArea r := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  unfold squareArea
  positivity

private theorem squareArea_mono : Monotone squareArea := by
  intro r s hrs
  have h : (r : ℝ) ≤ s := by exact_mod_cast hrs
  exact pow_le_pow_left₀ (by positivity) (by linarith) _

private theorem shift_nat_atTop (d : ℕ) : Tendsto (fun r : ℕ => r+d) atTop atTop :=
  tendsto_atTop_mono (fun r => Nat.le_add_right r d) tendsto_id

private theorem squareArea_ratio (d : ℕ) :
    Tendsto (fun r : ℕ => squareArea (r+1+d)/squareArea (r+1)) atTop (𝓝 1) := by
  have h := (tendsto_const_div_atTop_nhds_zero_nat (d : ℝ)).comp (shift_nat_atTop 1)
  have h' := ((tendsto_const_nhds (x := (1 : ℝ))).add h).pow 2
  have ht : Tendsto (fun r : ℕ => (1 + (d : ℝ)/((r : ℝ)+1))^2) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one, add_zero, one_pow] using h'
  refine ht.congr fun r => ?_
  have hn : (0 : ℝ) < (r : ℝ)+1 := by positivity
  simp only [squareArea, Nat.cast_add, Nat.cast_one]
  field_simp

private noncomputable def windowDensity {T : PlaneTiling} (F : Finset T.Cell → ℝ) (r : ℕ) : ℝ :=
  F (T.window r)/squareArea r

private theorem capped_windowDensity_tendsto {T : PlaneTiling} (U : UniformTileBounds T)
    (hrep : LinearlyRepetitive T) {F : Finset T.Cell → ℝ} (hF : PatchSuperadditive T F)
    (hp : ∀ a, 0 ≤ F a) (m : ℕ) : ∃ L : ℝ,
    Tendsto (fun r => min (windowDensity F r) (m : ℝ)) atTop (𝓝 L) := by
  obtain ⟨c,hc,hr⟩ := hF.repeats hrep
  obtain ⟨L,hL⟩ := Rectangle.centered_tendsto_normalized hc (cap_superadditive hF.on_containedTiles m)
    (cap_repeats hr m) (fun B => le_min (hp _) (by positivity [B.area_positive])) (fun B _ _ => min_le_right _ _)
  obtain ⟨d,hd⟩ := exists_nat_gt (2*U.outerRadius)
  have hr (r : ℕ) : (0 : ℝ) < ((r+1 : ℕ) : ℝ) := by positivity
  let v (r : ℕ) := min (F (containedTiles T (Rectangle.centered (r+1 : ℕ) (hr r)))/squareArea (r+1)) (m : ℝ)
  have hv : Tendsto v atTop (𝓝 L) := by
    refine hL.congr fun r => ?_
    rw [normalized_cap]
    have he : Rectangle.centered ((r : ℝ)+1) (by positivity) = Rectangle.centered (r+1 : ℕ) (hr r) := by
      simp [Nat.cast_add, Nat.cast_one]
    rw [he]
    simp only [Rectangle.normalized, centered_area, v]
  have hlarge := ((squareArea_ratio d).mul (hv.comp (shift_nat_atTop d)))
  have halg (r : ℕ) : (r+d)+1 = (r+1)+d := by omega
  have hlow (r : ℕ) : v r ≤ min (windowDensity F (r+1)) m := by
    apply min_le_min_right
    exact div_le_div_of_nonneg_right (hF.mono (UniformTileBounds.contained_centered_le_window (hr r)))
      (squareArea_pos (by omega)).le
  have hhigh (r : ℕ) : min (windowDensity F (r+1)) m ≤ squareArea (r+1+d)/squareArea (r+1) * v (r+d) := by
    let lo := squareArea (r+1)
    let hi := squareArea (r+d+1)
    have hlo : 0 < lo := squareArea_pos (by omega)
    have hhi : 0 < hi := squareArea_pos (by omega)
    have hrat : 1 ≤ hi/lo := (le_div_iff₀ hlo).2 (by simpa using squareArea_mono (show r+1 ≤ r+d+1 by omega))
    have hf' : F (T.window (r+1)) ≤ F (containedTiles T (Rectangle.centered (r+d+1 : ℕ) (hr (r+d)))) := by
      have h := hF.mono (U.window_le_contained_centered (r := r+1) hd)
      simpa only [halg, Nat.cast_add, Nat.cast_one] using h
    rw [show squareArea (r+1+d) = hi from congrArg squareArea (halg r).symm]
    let q := F (containedTiles T (Rectangle.centered (r+d+1 : ℕ) (hr (r+d))))
    change min (F (T.window (r+1))/lo) m ≤ (hi/lo) * min (q/hi) m
    rw [mul_min_of_nonneg _ _ (by positivity)]
    apply min_le_min
    · calc
        _ ≤ q/lo := div_le_div_of_nonneg_right hf' hlo.le
        _ = _ := by field_simp
    · exact (by simpa using mul_le_mul_of_nonneg_right hrat (Nat.cast_nonneg (α := ℝ) m))
  refine ⟨L,(tendsto_add_atTop_iff_nat 1).1 ?_⟩
  have hlarge' : Tendsto (fun r => squareArea (r+1+d)/squareArea (r+1) * v (r+d)) atTop (𝓝 L) := by
    simpa only [one_mul, Function.comp_def] using hlarge
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hv hlarge' hlow hhigh

private theorem windowDensity_tendsto {T : PlaneTiling} (U : UniformTileBounds T)
    (hrep : LinearlyRepetitive T) {F : Finset T.Cell → ℝ} (hF : PatchSuperadditive T F)
    (hp : ∀ a, 0 ≤ F a) : ∃ m : ℝ≥0∞, Tendsto (fun r => ENNReal.ofReal (windowDensity F r)) atTop (𝓝 m) := by
  apply tendsto_of_capped_limits
  intro n
  obtain ⟨L,hL⟩ := capped_windowDensity_tendsto U hrep hF hp n
  refine ⟨ENNReal.ofReal L,?_⟩
  simpa only [Function.comp_def, ENNReal.ofReal_min, ENNReal.ofReal_natCast] using
    (ENNReal.continuous_ofReal.tendsto L).comp hL

private theorem eventually_windowDensity_le {T : PlaneTiling} (U : UniformTileBounds T)
    {F : Finset T.Cell → ℝ} (hF : PatchSuperadditive T F) (hcard : ∀ s, F s ≤ s.card) :
    ∃ M : ℝ, ∀ᶠ r : ℕ in atTop, windowDensity F r ≤ M := by
  obtain ⟨d,hd⟩ := exists_nat_gt (2*U.outerRadius)
  let a := ((2*U.innerRadius)^2)⁻¹
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hratio := (tendsto_order.1 (squareArea_ratio d)).2 2 (by norm_num)
  obtain ⟨n,hn⟩ := Filter.eventually_atTop.1 hratio
  refine ⟨a*2,?_⟩
  filter_upwards [eventually_ge_atTop (n+1)] with r hr
  have rp : 0 < r := by omega
  have hA : 0 < squareArea r := squareArea_pos rp
  have hR := hn (r-1) (by omega)
  have one_add : r-1+1 = r := by omega
  rw [one_add] at hR
  have hr' : (0 : ℝ) < r := by exact_mod_cast rp
  let B := Rectangle.centered ((r : ℝ)+d) (by positivity)
  have haB : B.area = squareArea (r+d) := by
    have hrd : (0 : ℝ) < ((r+d : ℕ) : ℝ) := by positivity
    simpa only [B, Nat.cast_add] using centered_area hrd
  have h' : F (T.window r) ≤ a * squareArea (r+d) := by
    calc
      _ ≤ F (containedTiles T B) := hF.mono (U.window_le_contained_centered hd)
      _ ≤ ((containedTiles T B).card : ℝ) := hcard _
      _ ≤ a * squareArea (r+d) := by rw [← haB]; exact U.card_contained_le B
  calc
    windowDensity F r ≤ (a*squareArea (r+d))/squareArea r := div_le_div_of_nonneg_right h' hA.le
    _ = a*(squareArea (r+d)/squareArea r) := by ring
    _ ≤ a*2 := mul_le_mul_of_nonneg_left hR.le ha

private theorem bounded_windowDensity_tendsto {T : PlaneTiling} (U : UniformTileBounds T)
    (hrep : LinearlyRepetitive T) {F : Finset T.Cell → ℝ} (hF : PatchSuperadditive T F)
    (hp : ∀ a, 0 ≤ F a) (hcard : ∀ s, F s ≤ s.card) : ∃ L : ℝ,
    Tendsto (windowDensity F) atTop (𝓝 L) := by
  obtain ⟨M,hM⟩ := eventually_windowDensity_le U hF hcard
  obtain ⟨m,hm⟩ := exists_nat_ge M
  obtain ⟨L,hL⟩ := capped_windowDensity_tendsto U hrep hF hp m
  refine ⟨L,hL.congr' ?_⟩
  filter_upwards [hM] with r hr
  exact min_eq_left (hr.trans hm)

private theorem card_superadditive (T : PlaneTiling) : PatchSuperadditive T (fun s => s.card) := by
  intro I _ s t e he
  have h := Fintype.card_le_of_injective (fun a : Σ i, ↥(s i) => e a.1 a.2) he
  rw [Fintype.card_sigma] at h
  simp only [Fintype.card_coe] at h
  change (∑ i, ((s i).card : ℝ)) ≤ t.card
  exact_mod_cast h

private noncomputable def patchMass (T : PlaneTiling) (k : ℕ) (s : Finset T.Cell) : ℝ :=
  expectedClusterMass (T.onCells s) k

private noncomputable def patchDeficit (T : PlaneTiling) (k : ℕ) (s : Finset T.Cell) : ℝ :=
  expectedComponentDeficit (T.onCells s) k

private theorem patchMass_superadditive (T : PlaneTiling) (k : ℕ) [NeZero k] :
    PatchSuperadditive T (patchMass T k) := by
  intro I _ s t e he
  change (∑ i, (expectedClusterMass (T.onCells (s i)) k : ℝ)) ≤ (expectedClusterMass (T.onCells t) k : ℝ)
  exact_mod_cast sum_clusterMass_le (T.onCells t) (fun i => T.onCells (s i)) e he k

private theorem patchDeficit_superadditive (T : PlaneTiling) (k : ℕ) [NeZero k] :
    PatchSuperadditive T (patchDeficit T k) := by
  intro I _ s t e he
  change (∑ i, (expectedComponentDeficit (T.onCells (s i)) k : ℝ)) ≤ (expectedComponentDeficit (T.onCells t) k : ℝ)
  exact_mod_cast sum_componentDeficit_le (T.onCells t) (fun i => T.onCells (s i)) e he k

private theorem patchMass_nonneg (T : PlaneTiling) (k : ℕ) (s : Finset T.Cell) : 0 ≤ patchMass T k s := by
  unfold patchMass expectedClusterMass
  exact_mod_cast sum_nonneg fun v _ => rootAverage_nonneg (T.onCells s) k v

private theorem componentCount_le_card {V : Type} [Fintype V] (G : SimpleGraph V) :
    Nat.card G.ConnectedComponent ≤ Fintype.card V := by
  rw [← Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_surjective G.connectedComponentMk (fun c => c.ind (fun v => ⟨v,rfl⟩))

private theorem patchDeficit_nonneg (T : PlaneTiling) (k : ℕ) (s : Finset T.Cell) : 0 ≤ patchDeficit T k s := by
  let := Classical.decEq ↥s
  unfold patchDeficit expectedComponentDeficit
  suffices h : (0 : ℚ) ≤ 𝔼 c : ↥s → Fin k,
    ((Fintype.card ↥s : ℚ) - Nat.card (monoGraph (T.onCells s) c).ConnectedComponent) by exact_mod_cast h
  simp only [Fintype.expect_eq_sum_div_card]
  apply div_nonneg _ (by positivity)
  apply sum_nonneg
  intro c _
  apply sub_nonneg.mpr
  exact_mod_cast (componentCount_le_card (monoGraph (T.onCells s) c))

private theorem patchDeficit_le_card (T : PlaneTiling) (k : ℕ) [NeZero k] (s : Finset T.Cell) :
    patchDeficit T k s ≤ s.card := by
  let := Classical.decEq ↥s
  unfold patchDeficit expectedComponentDeficit
  have h : (𝔼 c : ↥s → Fin k, ((Fintype.card ↥s : ℚ) - Nat.card (monoGraph (T.onCells s) c).ConnectedComponent)) ≤
      𝔼 _c : ↥s → Fin k, (Fintype.card ↥s : ℚ) := by
    simp only [Fintype.expect_eq_sum_div_card]
    exact div_le_div_of_nonneg_right (sum_le_sum fun _ _ => sub_le_self _ (by positivity)) (by positivity)
  rw [expect_const univ_nonempty] at h
  rw [← Fintype.card_coe s]
  exact_mod_cast h

private theorem density_eq_one_sub_deficit {V : Type} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (k : ℕ) [NeZero k] :
    (𝔼 c : V → Fin k, densityAtColor G c) = 1 - (expectedComponentDeficit G k : ℝ)/Fintype.card V := by
  let D (c : V → Fin k) := Nat.card (monochromatic G c).ConnectedComponent
  have hD : (expectedComponentDeficit G k : ℝ) = Fintype.card V - 𝔼 c : V → Fin k, (D c : ℝ) := by
    rw [expectedComponentDeficit, expect_sub_distrib, expect_const univ_nonempty]
    simp only [Fintype.expect_eq_sum_div_card]
    push_cast
    rfl
  have hN : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold densityAtColor
  rw [← expect_div, hD]
  change (𝔼 c, (D c : ℝ))/Fintype.card V = _
  field_simp
  ring

private theorem positive_card_density_limit {T : PlaneTiling} (U : UniformTileBounds T) {N : ℝ}
    (hN : Tendsto (windowDensity (T := T) (fun s => s.card)) atTop (𝓝 N)) : 0 < N := by
  have hR : 0 < (2*U.outerRadius)^2 := by have := U.outer_pos; positivity
  apply lt_of_lt_of_le (show 0 < ((2*U.outerRadius)^2)⁻¹ from inv_pos.mpr hR)
  apply ge_of_tendsto hN
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with r hr
  apply (le_div_iff₀ (squareArea_pos hr)).2
  rw [inv_mul_eq_div]
  exact (div_le_iff₀ hR).2 (U.card_window_lower r)

theorem spatialAnswer_of_linearlyRepetitive (T : PlaneTiling) (U : UniformTileBounds T)
    (hrep : LinearlyRepetitive T) (k : ℕ) (hk : 0 < k) (s : Sampling) : HasMean T s k (spatialAnswer T s k) := by
  let : NeZero k := ⟨hk.ne'⟩
  obtain ⟨N,hN⟩ := bounded_windowDensity_tendsto U hrep (card_superadditive T)
    (fun _ => by positivity) (fun _ => le_rfl)
  have hNp : 0 < N := positive_card_density_limit U hN
  cases s with
  | cell =>
    obtain ⟨L,hL⟩ := windowDensity_tendsto U hrep (patchMass_superadditive T k) (patchMass_nonneg T k)
    have hE := (ENNReal.continuous_ofReal.tendsto N).comp hN
    have h := ENNReal.Tendsto.div hL (Or.inr (ENNReal.ofReal_ne_zero_iff.mpr hNp)) hE (Or.inl ENNReal.ofReal_ne_top)
    apply hasMean_spatialAnswer_of_hasMean _ _ _ (m := L/ENNReal.ofReal N)
    change Tendsto _ _ _
    apply h.congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with r hr
    have hA := squareArea_pos hr
    have hcard : (0 : ℝ) < (T.window r).card := by exact_mod_cast (window_nonempty T r).card_pos
    have hden : 0 < windowDensity (T := T) (fun s => s.card) r := div_pos hcard hA
    rw [Function.comp_apply, ← ENNReal.ofReal_div_of_pos hden, meanOverColors_cell_eq_mass_div_card]
    congr 1
    change (patchMass T k (T.window r) / squareArea r) / ((T.window r).card / squareArea r) =
      ((expectedClusterMass (T.patch r) k / (Fintype.card ↥(T.window r) : ℚ) : ℚ) : ℝ)
    push_cast
    rw [Fintype.card_coe]
    unfold patchMass
    field_simp
    rfl
  | cluster =>
    obtain ⟨D,hD⟩ := bounded_windowDensity_tendsto U hrep (patchDeficit_superadditive T k)
      (patchDeficit_nonneg T k) (patchDeficit_le_card T k)
    let := fun r : ℕ => Classical.decEq ↥(T.window r)
    have nonempty (r : ℕ) : Nonempty ↥(T.window r) := ⟨⟨_,(window_nonempty T r).choose_spec⟩⟩
    have hd := (tendsto_const_nhds (x := (1 : ℝ))).sub (hD.div hN hNp.ne')
    have hd' : Tendsto (fun r => 𝔼 c : ↥(T.window r) → Fin k, densityAtColor (T.patch r) c)
        atTop (𝓝 (1-D/N)) := by
      apply hd.congr'
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with r hr
      have hA := squareArea_pos hr
      rw [density_eq_one_sub_deficit]
      congr 1
      change (patchDeficit T k (T.window r) / squareArea r) / ((T.window r).card / squareArea r) =
        (expectedComponentDeficit (T.patch r) k : ℝ) / Fintype.card ↥(T.window r)
      rw [Fintype.card_coe]
      unfold patchDeficit
      field_simp
      rfl
    obtain ⟨d,hd⟩ := U.exists_degree_bound
    have hbound (r : ℕ) : CoordinateBound
        (fun c : ↥(T.window r) → Fin k => (Nat.card (monochromatic (T.patch r) c).ConnectedComponent : ℝ)) d :=
      monochromatic_count_coordinateBound (T.patch r) (fun v => univ.filter ((T.patch r).Adj v))
        (fun _ _ h => mem_filter.2 ⟨mem_univ _,h⟩) (hd r)
    have hsize : Tendsto (fun r => (Fintype.card ↥(T.window r) : ℝ)) atTop atTop := by
      simpa only [Fintype.card_coe] using U.card_window_tendsto
    obtain ⟨m,hm⟩ := graph_component_mean_converges T.patch (Nat.cast_nonneg _) hbound hsize hd'
    exact hasMean_spatialAnswer_of_hasMean _ _ _ (m := m) (by
      simpa only [HasMean, meanOverColors_cluster_eq_expectedComponentSize] using hm)

end MO407222
end MO407222_WindowLimits
section MO407222_Square

open Set OMA.S_mo_407222
open scoped Topology Pointwise

namespace MO407222.Square

noncomputable def sqV : Fin 4 → Plane := ![(1,0),(0,1),(-1,0),(0,-1)]

noncomputable def sqPoly : Polygon Plane 4 := ⟨sqV⟩

lemma sqV_injective : Function.Injective sqV := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [sqV] <;> try norm_num at h

lemma finRotate_four : ∀ i : Fin 4, finRotate 4 i = i + 1 := by decide

private lemma square_collinear_det_zero {a b c : Plane} (h : Collinear ℝ ({a,b,c} : Set Plane)) :
    (b.1-a.1)*(c.2-a.2) - (b.2-a.2)*(c.1-a.1) = 0 := by
  rw [collinear_iff_exists_forall_eq_smul_vadd] at h
  obtain ⟨p₀, v, hv⟩ := h
  obtain ⟨ra, ha⟩ := hv a (by simp)
  obtain ⟨rb, hb⟩ := hv b (by simp)
  obtain ⟨rc, hc⟩ := hv c (by simp)
  have ha1 : a.1 = ra * v.1 + p₀.1 := by
    simpa [Prod.smul_fst, smul_eq_mul] using congrArg Prod.fst ha
  have ha2 : a.2 = ra * v.2 + p₀.2 := by
    simpa [Prod.smul_snd, smul_eq_mul] using congrArg Prod.snd ha
  have hb1 : b.1 = rb * v.1 + p₀.1 := by
    simpa [Prod.smul_fst, smul_eq_mul] using congrArg Prod.fst hb
  have hb2 : b.2 = rb * v.2 + p₀.2 := by
    simpa [Prod.smul_snd, smul_eq_mul] using congrArg Prod.snd hb
  have hc1 : c.1 = rc * v.1 + p₀.1 := by
    simpa [Prod.smul_fst, smul_eq_mul] using congrArg Prod.fst hc
  have hc2 : c.2 = rc * v.2 + p₀.2 := by
    simpa [Prod.smul_snd, smul_eq_mul] using congrArg Prod.snd hc
  rw [show b.1 - a.1 = (rb-ra) * v.1 from by rw [hb1, ha1]; ring,
      show b.2 - a.2 = (rb-ra) * v.2 from by rw [hb2, ha2]; ring,
      show c.1 - a.1 = (rc-ra) * v.1 from by rw [hc1, ha1]; ring,
      show c.2 - a.2 = (rc-ra) * v.2 from by rw [hc2, ha2]; ring]
  ring

lemma sqV_genuine : ∀ i : Fin 4, ¬ Collinear ℝ
    ({sqV i, sqV (finRotate 4 i), sqV (finRotate 4 (finRotate 4 i))} : Set Plane) := by
  intro i
  fin_cases i <;>
    (intro h; have := square_collinear_det_zero h; simp [sqV] at this; try norm_num at this)

def sqReg : Set Plane := {p | |p.1 + p.2| ≤ 1 ∧ |p.1 - p.2| ≤ 1}

def sqOpen : Set Plane := {p | |p.1 + p.2| < 1 ∧ |p.1 - p.2| < 1}

theorem sqReg_convex : Convex ℝ sqReg := by
  have h1 := MO407222.HexTile.convex_band 1 1 (-1) 1
  have h2 := MO407222.HexTile.convex_band 1 (-1) (-1) 1
  have h : sqReg = ({p : Plane | -1 ≤ 1*p.1 + 1*p.2 ∧ 1*p.1 + 1*p.2 ≤ 1} ∩
      {p : Plane | -1 ≤ 1*p.1 + (-1)*p.2 ∧ 1*p.1 + (-1)*p.2 ≤ 1}) := by
    ext p
    simp only [sqReg, mem_inter_iff, Set.mem_ofPred_eq, abs_le, one_mul, neg_one_mul]
    constructor
    · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  rw [h]
  exact h1.inter h2

theorem sqReg_closed : IsClosed sqReg := by
  have hcont : Continuous fun p : Plane => (|p.1+p.2|, |p.1-p.2|) := by fun_prop
  have h : sqReg = (fun p : Plane => (|p.1+p.2|, |p.1-p.2|)) ⁻¹' Set.Iic ((1:ℝ),(1:ℝ)) := by
    ext p
    simp only [sqReg, Set.mem_ofPred_eq, mem_preimage, mem_Iic, Prod.le_def]
  rw [h]
  exact isClosed_Iic.preimage hcont

theorem sqReg_bounded : Bornology.IsBounded sqReg := by
  refine (Metric.isBounded_closedBall (x := (0 : Plane)) (r := 1)).subset ?_
  intro p hp
  simp only [sqReg, Set.mem_ofPred_eq] at hp
  obtain ⟨h1, h2⟩ := hp
  have hx : |p.1| ≤ 1 := by
    have e : 2*p.1 = (p.1+p.2) + (p.1-p.2) := by ring
    have h : |2*p.1| ≤ 2 := by
      rw [e]
      calc |(p.1+p.2) + (p.1-p.2)| ≤ |p.1+p.2| + |p.1-p.2| := abs_add_le _ _
        _ ≤ 2 := by linarith
    have h2' : |2*p.1| = 2*|p.1| := by rw [abs_mul]; norm_num
    rw [h2'] at h; linarith
  have hy : |p.2| ≤ 1 := by
    have e : 2*p.2 = (p.1+p.2) - (p.1-p.2) := by ring
    have h : |2*p.2| ≤ 2 := by
      rw [e]
      calc |(p.1+p.2) - (p.1-p.2)| = |(p.1+p.2) + -(p.1-p.2)| := by rw [sub_eq_add_neg]
        _ ≤ |p.1+p.2| + |-(p.1-p.2)| := abs_add_le _ _
        _ = |p.1+p.2| + |p.1-p.2| := by rw [abs_neg]
        _ ≤ 2 := by linarith
    have h2' : |2*p.2| = 2*|p.2| := by rw [abs_mul]; norm_num
    rw [h2'] at h; linarith
  rw [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  simp only [Prod.fst_zero, Prod.snd_zero, sub_zero, max_le_iff]
  exact ⟨by linarith, by linarith⟩

private lemma square_push_out {c : ℝ} (hc : 0 < c) {m n : ℝ} {S : Set Plane}
    (hS : S ⊆ {q : Plane | |m*q.1 + n*q.2| ≤ c}) {p : Plane} (hint : p ∈ _root_.interior S)
    {v : Plane} (hv : m*v.1 + n*v.2 = 1) (heq : |m*p.1 + n*p.2| = c) : False := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior p hint
  have hεpos : 0 < ε := hε
  set K : ℝ := |v.1| + |v.2| + 1 with hK
  have hKpos : 0 < K := by have a := abs_nonneg v.1; have b := abs_nonneg v.2; simp only [hK]; linarith
  have hvK1 : |v.1| ≤ K := by simp only [hK]; linarith [abs_nonneg v.2]
  have hvK2 : |v.2| ≤ K := by simp only [hK]; linarith [abs_nonneg v.1]
  set δ : ℝ := ε / (2*K) with hδ
  have hδpos : 0 < δ := by simp only [hδ]; positivity
  have hδK : δ * K = ε/2 := by simp only [hδ]; field_simp
  have key : ∀ s : ℝ, (s = 1 ∨ s = -1) → m*p.1 + n*p.2 = s*c → False := by
    intro s hs hLc
    have hsabs : |s| = 1 := by rcases hs with h | h <;> rw [h] <;> norm_num
    set q : Plane := (p.1 + s*δ*v.1, p.2 + s*δ*v.2) with hq
    have hmem : q ∈ Metric.ball p ε := by
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      have e1 : q.1 - p.1 = s*δ*v.1 := by simp only [hq]; ring
      have e2 : q.2 - p.2 = s*δ*v.2 := by simp only [hq]; ring
      rw [e1, e2]
      refine max_lt ?_ ?_
      · have hh : |s * δ * v.1| = δ * |v.1| := by
          rw [abs_mul, abs_mul, hsabs, abs_of_pos hδpos]; ring
        rw [hh]; nlinarith
      · have hh : |s * δ * v.2| = δ * |v.2| := by
          rw [abs_mul, abs_mul, hsabs, abs_of_pos hδpos]; ring
        rw [hh]; nlinarith
    have hb : |m*q.1 + n*q.2| ≤ c := hS (interior_subset (hball hmem))
    have eL : m*q.1 + n*q.2 = (m*p.1 + n*p.2) + s*δ*(m*v.1 + n*v.2) := by
      simp only [hq]; ring
    rw [eL, hv, mul_one] at hb
    rw [hLc, show s*c + s*δ = s*(c+δ) by ring, abs_mul,
      abs_of_pos (by linarith : (0:ℝ) < c + δ), hsabs, one_mul] at hb
    linarith
  rcases abs_eq (le_of_lt hc) |>.1 heq with h | h
  · exact key 1 (Or.inl rfl) (by simpa using h)
  · exact key (-1) (Or.inr rfl) (by rw [h]; ring)

theorem sqReg_interior : _root_.interior sqReg = sqOpen := by
  apply Subset.antisymm
  · intro p hp
    have hpR : p ∈ sqReg := interior_subset hp
    simp only [sqReg, Set.mem_ofPred_eq] at hpR
    obtain ⟨h1, h2⟩ := hpR
    refine ⟨?_, ?_⟩
    · by_contra hlt
      refine square_push_out (c := 1) (m := 1) (n := 1) (by norm_num) (S := sqReg) ?_ hp
        (v := (1/2, 1/2)) (by norm_num) ?_
      · intro q hq; simpa using hq.1
      · simpa using (le_antisymm h1 (not_lt.1 hlt))
    · by_contra hlt
      refine square_push_out (c := 1) (m := 1) (n := -1) (by norm_num) (S := sqReg) ?_ hp
        (v := (1/2, -1/2)) (by norm_num) ?_
      · intro q hq
        have h' : |(1:ℝ)*q.1 + (-1)*q.2| ≤ 1 := by
          rw [show (1:ℝ)*q.1 + (-1)*q.2 = q.1 - q.2 by ring]; exact hq.2
        exact h'
      · have h' : |(1:ℝ)*p.1 + (-1)*p.2| = 1 := by
          rw [show (1:ℝ)*p.1 + (-1)*p.2 = p.1 - p.2 by ring]
          exact le_antisymm h2 (not_lt.1 hlt)
        exact h'
  · intro p hp
    simp only [sqOpen, Set.mem_ofPred_eq] at hp
    obtain ⟨h1, h2⟩ := hp
    set δ : ℝ := min (1 - |p.1+p.2|) (1 - |p.1-p.2|) with hδdef
    have hδ1 : 0 < 1 - |p.1+p.2| := by linarith
    have hδ2 : 0 < 1 - |p.1-p.2| := by linarith
    have hδ : 0 < δ := by
      simp only [hδdef]; exact lt_min hδ1 hδ2
    have hδA : δ ≤ 1 - |p.1+p.2| := by simp only [hδdef]; exact min_le_left _ _
    have hδB : δ ≤ 1 - |p.1-p.2| := by simp only [hδdef]; exact min_le_right _ _
    have hsub : Metric.ball p (δ/3) ⊆ sqReg := by
      intro q hq
      simp only [sqReg, Set.mem_ofPred_eq]
      have hd : max |q.1 - p.1| |q.2 - p.2| < δ/3 := by
        simpa [Metric.mem_ball, Prod.dist_eq, Real.dist_eq] using hq
      have hd1 : |q.1 - p.1| < δ/3 := lt_of_le_of_lt (le_max_left _ _) hd
      have hd2 : |q.2 - p.2| < δ/3 := lt_of_le_of_lt (le_max_right _ _) hd
      constructor
      · have e : q.1 + q.2 = (p.1+p.2) + ((q.1-p.1) + (q.2-p.2)) := by ring
        rw [e]
        calc |(p.1+p.2) + ((q.1-p.1) + (q.2-p.2))|
            ≤ |p.1+p.2| + |(q.1-p.1) + (q.2-p.2)| := abs_add_le _ _
          _ ≤ |p.1+p.2| + (|q.1-p.1| + |q.2-p.2|) := by
              have := abs_add_le (q.1-p.1) (q.2-p.2); linarith
          _ ≤ |p.1+p.2| + δ := by linarith
          _ ≤ 1 := by linarith
      · have e : q.1 - q.2 = (p.1-p.2) + ((q.1-p.1) - (q.2-p.2)) := by ring
        rw [e]
        calc |(p.1-p.2) + ((q.1-p.1) - (q.2-p.2))|
            ≤ |p.1-p.2| + |(q.1-p.1) - (q.2-p.2)| := abs_add_le _ _
          _ ≤ |p.1-p.2| + (|q.1-p.1| + |q.2-p.2|) := by
              have h : |(q.1-p.1) - (q.2-p.2)| ≤ |q.1-p.1| + |q.2-p.2| := by
                calc |(q.1-p.1) - (q.2-p.2)| = |(q.1-p.1) + -(q.2-p.2)| := by rw [sub_eq_add_neg]
                  _ ≤ |q.1-p.1| + |-(q.2-p.2)| := abs_add_le _ _
                  _ = |q.1-p.1| + |q.2-p.2| := by rw [abs_neg]
              linarith
          _ ≤ |p.1-p.2| + δ := by linarith
          _ ≤ 1 := by linarith
    have hball_nhds : Metric.ball p (δ/3) ∈ nhds p := Metric.ball_mem_nhds p (by linarith)
    exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset hball_nhds hsub)

theorem sqReg_frontier : frontier sqReg = sqReg \ sqOpen := by
  rw [frontier, sqReg_closed.closure_eq, sqReg_interior]

theorem sqReg_zero_mem_interior : (0 : Plane) ∈ _root_.interior sqReg := by
  rw [sqReg_interior]
  simp only [sqOpen, Set.mem_ofPred_eq, Prod.fst_zero, Prod.snd_zero]
  norm_num

theorem sqReg_closure_interior : closure (_root_.interior sqReg) = sqReg := by
  rw [sqReg_convex.closure_interior_eq_closure_of_nonempty_interior
    ⟨0, sqReg_zero_mem_interior⟩, sqReg_closed.closure_eq]

theorem sqReg_closedDisk : Nonempty (sqReg ≃ₜ ↥(windowBox 1)) := by
  obtain ⟨e, -, h2, -⟩ := exists_homeomorph_image_eq (s := sqReg) (t := (windowBox 1 : Set Plane))
    sqReg_convex ⟨0, sqReg_zero_mem_interior⟩
    ((NormedSpace.isVonNBounded_iff ℝ).mpr sqReg_bounded)
    MO407222.HexTile.windowBox_convex MO407222.HexTile.windowBox_interior_nonempty
    ((NormedSpace.isVonNBounded_iff ℝ).mpr MO407222.HexTile.windowBox_bounded)
  have himg : e '' sqReg = (windowBox 1 : Set Plane) := by
    have h := h2
    simp only [windowBox] at h ⊢
    rwa [sqReg_closed.closure_eq, isClosed_Icc.closure_eq] at h
  have hf : ∀ x : ↥sqReg, e (x : Plane) ∈ (windowBox 1 : Set Plane) := by
    intro x
    rw [← himg]
    exact mem_image_of_mem e x.2
  have hg : ∀ y : ↥(windowBox 1), e.symm (y : Plane) ∈ sqReg := by
    intro y
    have hy : (y : Plane) ∈ e '' sqReg := by rw [himg]; exact y.2
    obtain ⟨x, hx, hxe⟩ := hy
    rw [← hxe]
    simpa using hx
  exact ⟨{ toFun := fun x => ⟨e x, hf x⟩
           invFun := fun y => ⟨e.symm y, hg y⟩
           left_inv := fun x => Subtype.ext (by simp)
           right_inv := fun y => Subtype.ext (by simp)
           continuous_toFun := Continuous.subtype_mk
             (e.continuous.comp continuous_subtype_val) hf
           continuous_invFun := Continuous.subtype_mk
             (e.symm.continuous.comp continuous_subtype_val) hg }⟩

lemma mem_segment_iff (a b p : Plane) :
    p ∈ segment ℝ a b ↔ ∃ t ∈ Icc (0:ℝ) 1, (1-t) • a + t • b = p := by
  rw [segment_eq_image_lineMap]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t, ht, by rw [AffineMap.lineMap_apply_module]⟩
  · rintro ⟨t, ht, h⟩
    exact ⟨t, ht, by rw [AffineMap.lineMap_apply_module, h]⟩

lemma sqV_mem (i : Fin 4) : sqV i ∈ sqReg := by
  fin_cases i <;> norm_num [sqV, sqReg]

lemma edge_subset_frontier (i : Fin 4) :
    segment ℝ (sqV i) (sqV (i + 1)) ⊆ sqReg \ sqOpen := by
  intro p hp
  refine ⟨sqReg_convex.segment_subset (sqV_mem i) (sqV_mem (i+1)) hp, ?_⟩
  rw [mem_segment_iff] at hp
  obtain ⟨t, ht, hpt⟩ := hp
  intro hopen
  simp only [sqOpen, Set.mem_ofPred_eq] at hopen
  fin_cases i
  · have hx : p.1 = 1 - t := by rw [← hpt]; simp [sqV]
    have hy : p.2 = t := by rw [← hpt]; simp [sqV]
    have h := hopen.1
    rw [show p.1 + p.2 = 1 by rw [hx, hy]; ring] at h
    norm_num at h
  · have hx : p.1 = -t := by rw [← hpt]; simp [sqV]
    have hy : p.2 = 1 - t := by rw [← hpt]; simp [sqV]
    have h := hopen.2
    rw [show p.1 - p.2 = -1 by rw [hx, hy]; ring] at h
    norm_num at h
  · have hx : p.1 = -1 + t := by rw [← hpt]; simp [sqV]; ring
    have hy : p.2 = -t := by rw [← hpt]; simp [sqV]
    have h := hopen.1
    rw [show p.1 + p.2 = -1 by rw [hx, hy]; ring] at h
    norm_num at h
  · have hx : p.1 = t := by rw [← hpt]; simp [sqV]
    have hy : p.2 = -1 + t := by rw [← hpt]; simp [sqV]; ring
    have h := hopen.2
    rw [show p.1 - p.2 = 1 by rw [hx, hy]; ring] at h
    norm_num at h

lemma frontier_subset_edges :
    sqReg \ sqOpen ⊆ ⋃ i : Fin 4, segment ℝ (sqV i) (sqV (i + 1)) := by
  rintro p ⟨hp, hnopen⟩
  simp only [sqReg, Set.mem_ofPred_eq] at hp
  obtain ⟨h1, h2⟩ := hp
  simp only [sqOpen, Set.mem_ofPred_eq] at hnopen
  obtain ⟨h1a, h1b⟩ := abs_le.1 h1
  obtain ⟨h2a, h2b⟩ := abs_le.1 h2
  have hcases : |p.1 + p.2| = 1 ∨ |p.1 - p.2| = 1 := by
    by_contra hh
    simp only [not_or] at hh
    exact hnopen ⟨lt_of_le_of_ne h1 hh.1, lt_of_le_of_ne h2 hh.2⟩
  rcases hcases with hc | hc
  · rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).1 hc with h | h
    · refine mem_iUnion.2 ⟨⟨0, by norm_num⟩, ?_⟩
      rw [mem_segment_iff]
      refine ⟨p.2, ⟨by linarith, by linarith⟩, ?_⟩
      ext <;> simp [sqV]
      all_goals linarith
    · refine mem_iUnion.2 ⟨⟨2, by norm_num⟩, ?_⟩
      rw [mem_segment_iff]
      refine ⟨-p.2, ⟨by linarith, by linarith⟩, ?_⟩
      ext <;> simp [sqV]
      all_goals linarith
  · rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).1 hc with h | h
    · refine mem_iUnion.2 ⟨⟨3, by norm_num⟩, ?_⟩
      rw [mem_segment_iff]
      refine ⟨p.1, ⟨by linarith, by linarith⟩, ?_⟩
      ext <;> simp [sqV]
      all_goals linarith
    · refine mem_iUnion.2 ⟨⟨1, by norm_num⟩, ?_⟩
      rw [mem_segment_iff]
      refine ⟨-p.1, ⟨by linarith, by linarith⟩, ?_⟩
      ext <;> simp [sqV]
      all_goals linarith

theorem sqReg_boundary : frontier sqReg = sqPoly.boundary ℝ := by
  rw [sqReg_frontier]
  apply Subset.antisymm
  · intro p hp
    have h := frontier_subset_edges hp
    simpa only [mem_iUnion, Polygon.boundary, Polygon.edgeSet, sqPoly, finRotate_four,
      affineSegment_eq_segment] using h
  · intro p hp
    simp only [mem_iUnion, Polygon.boundary, Polygon.edgeSet, sqPoly, finRotate_four,
      affineSegment_eq_segment] at hp
    obtain ⟨i, hi⟩ := hp
    exact edge_subset_frontier i hi

noncomputable def sqTile : Tile where
  sideCount := 4
  atLeastThree := by norm_num
  polygon := sqPoly
  distinctCorners := sqV_injective
  genuineCorners := sqV_genuine
  region := sqReg
  closedDisk := sqReg_closedDisk
  regularRegion := sqReg_closure_interior
  boundaryEq := sqReg_boundary

noncomputable def sqCenter (i : ℤ × ℤ) : Plane := ((i.1 + i.2 : ℤ), (i.1 - i.2 : ℤ))

noncomputable def sqRegAt (i : ℤ × ℤ) : Set Plane :=
  shiftHomeo (sqCenter i) '' sqReg

noncomputable def sqTileAt (i : ℤ × ℤ) : Tile := sqTile.translate (sqCenter i)

lemma sqRegAt_eq_region (i : ℤ × ℤ) : (sqTileAt i).region = sqRegAt i := rfl

lemma sqRegAt_interior (i : ℤ × ℤ) :
    _root_.interior (sqRegAt i) = shiftHomeo (sqCenter i) '' sqOpen := by
  rw [sqRegAt, ← (shiftHomeo (sqCenter i)).image_interior, sqReg_interior]

lemma abs_add_abs_eq_max (a b : ℝ) : |a| + |b| = max |a+b| |a-b| := by
  have h1 : |a+b| ≤ |a| + |b| := abs_add_le _ _
  have h2 : |a-b| ≤ |a| + |b| := by
    calc |a-b| = |a + -b| := by rw [sub_eq_add_neg]
      _ ≤ |a| + |-b| := abs_add_le _ _
      _ = |a| + |b| := by rw [abs_neg]
  refine le_antisymm ?_ (max_le h1 h2)
  rcases lt_or_ge a 0 with ha | ha <;> rcases lt_or_ge b 0 with hb | hb
  · have hab : a + b < 0 := by linarith
    have he : |a+b| = |a| + |b| := by
      rw [abs_of_neg hab, abs_of_neg ha, abs_of_neg hb]; ring
    calc |a| + |b| = |a+b| := he.symm
      _ ≤ max |a+b| |a-b| := le_max_left _ _
  · have hsub : a - b < 0 := by linarith
    have he : |a-b| = |a| + |b| := by
      rw [abs_of_neg hsub, abs_of_neg ha, abs_of_nonneg hb]; ring
    calc |a| + |b| = |a-b| := he.symm
      _ ≤ max |a+b| |a-b| := le_max_right _ _
  · have hsub : (0:ℝ) < a - b := by linarith
    have he : |a-b| = |a| + |b| := by
      rw [abs_of_pos hsub, abs_of_nonneg ha, abs_of_neg hb]; ring
    calc |a| + |b| = |a-b| := he.symm
      _ ≤ max |a+b| |a-b| := le_max_right _ _
  · have hab : (0:ℝ) ≤ a + b := by linarith
    have he : |a+b| = |a| + |b| := by
      rw [abs_of_nonneg hab, abs_of_nonneg ha, abs_of_nonneg hb]
    calc |a| + |b| = |a+b| := he.symm
      _ ≤ max |a+b| |a-b| := le_max_left _ _

lemma exists_even_near (u : ℝ) : ∃ m : ℤ, |u - 2*(m:ℝ)| ≤ 1 := by
  refine ⟨⌊(u+1)/2⌋, ?_⟩
  have h1 : ((⌊(u+1)/2⌋ : ℤ) : ℝ) ≤ (u+1)/2 := Int.floor_le _
  have h2 : (u+1)/2 < ((⌊(u+1)/2⌋ : ℤ) : ℝ) + 1 := Int.lt_floor_add_one _
  rw [abs_le]; constructor <;> linarith

lemma sqTiling_covers : (⋃ i : ℤ × ℤ, sqRegAt i) = univ := by
  ext p
  simp only [mem_iUnion, mem_univ, iff_true]
  obtain ⟨m, hm⟩ := exists_even_near (p.1 + p.2)
  obtain ⟨n, hn⟩ := exists_even_near (p.1 - p.2)
  refine ⟨(m,n), ?_⟩
  have hmem : p - sqCenter (m,n) ∈ sqReg := by
    simp only [sqReg, Set.mem_ofPred_eq]
    have e1 : (p - sqCenter (m,n)).1 + (p - sqCenter (m,n)).2 = (p.1+p.2) - 2*(m:ℝ) := by
      simp only [sqCenter, Prod.fst_sub, Prod.snd_sub]
      push_cast; ring
    have e2 : (p - sqCenter (m,n)).1 - (p - sqCenter (m,n)).2 = (p.1-p.2) - 2*(n:ℝ) := by
      simp only [sqCenter, Prod.fst_sub, Prod.snd_sub]
      push_cast; ring
    rw [e1, e2]; exact ⟨hm, hn⟩
  exact ⟨p - sqCenter (m,n), hmem, by simp [shiftHomeo_apply]⟩

lemma sqTiling_disjoint (i j : ℤ × ℤ) (hne : i ≠ j) :
    Disjoint (_root_.interior (sqRegAt i)) (_root_.interior (sqRegAt j)) := by
  rw [Set.disjoint_left]
  intro p hp hq
  rw [sqRegAt_interior] at hp hq
  obtain ⟨a, ha, hpa⟩ := hp
  obtain ⟨b, hb, hpb⟩ := hq
  simp only [shiftHomeo_apply] at hpa hpb
  simp only [sqOpen, Set.mem_ofPred_eq] at ha hb
  have hab : sqCenter i + a = sqCenter j + b := by rw [hpa, hpb]
  have hc1 : a.1 - b.1 = ((j.1:ℝ) + (j.2:ℝ)) - ((i.1:ℝ) + (i.2:ℝ)) := by
    have h := congrArg Prod.fst hab
    simp only [Prod.fst_add, sqCenter] at h
    push_cast at h; linarith
  have hc2 : a.2 - b.2 = ((j.1:ℝ) - (j.2:ℝ)) - ((i.1:ℝ) - (i.2:ℝ)) := by
    have h := congrArg Prod.snd hab
    simp only [Prod.snd_add, sqCenter] at h
    push_cast at h; linarith
  have key : ∀ k : ℤ, |2*(k:ℝ)| < 2 → k = 0 := by
    intro k hk
    have h2 : |2*(k:ℝ)| = 2*|(k:ℝ)| := by rw [abs_mul]; norm_num
    rw [h2] at hk
    have h1 : |(k:ℝ)| < 1 := by linarith
    have h1' : (k:ℝ) < 1 := (abs_lt.1 h1).2
    have h2' : (-1:ℝ) < (k:ℝ) := (abs_lt.1 h1).1
    have h3 : k < 1 := by exact_mod_cast h1'
    have h4 : (-1:ℤ) < k := by exact_mod_cast h2'
    omega
  have e1 : 2*((j.1 - i.1 : ℤ) : ℝ) = (a.1 + a.2) - (b.1 + b.2) := by push_cast; linarith
  have e2 : 2*((j.2 - i.2 : ℤ) : ℝ) = (a.1 - a.2) - (b.1 - b.2) := by push_cast; linarith
  have h1 : j.1 - i.1 = 0 := by
    apply key
    rw [e1]
    calc |(a.1+a.2) - (b.1+b.2)| ≤ |a.1+a.2| + |b.1+b.2| := by
          calc |(a.1+a.2) - (b.1+b.2)| = |(a.1+a.2) + -(b.1+b.2)| := by rw [sub_eq_add_neg]
            _ ≤ |a.1+a.2| + |-(b.1+b.2)| := abs_add_le _ _
            _ = |a.1+a.2| + |b.1+b.2| := by rw [abs_neg]
      _ < 2 := by linarith [ha.1, hb.1]
  have h2 : j.2 - i.2 = 0 := by
    apply key
    rw [e2]
    calc |(a.1-a.2) - (b.1-b.2)| ≤ |a.1-a.2| + |b.1-b.2| := by
          calc |(a.1-a.2) - (b.1-b.2)| = |(a.1-a.2) + -(b.1-b.2)| := by rw [sub_eq_add_neg]
            _ ≤ |a.1-a.2| + |-(b.1-b.2)| := abs_add_le _ _
            _ = |a.1-a.2| + |b.1-b.2| := by rw [abs_neg]
      _ < 2 := by linarith [ha.2, hb.2]
  exact hne (Prod.ext (by omega) (by omega))

lemma sqTiling_finiteWindows (r : ℕ) :
    {i : ℤ × ℤ | ((sqRegAt i ∩ windowBox r).Nonempty)}.Finite := by
  have hfin : (((Finset.Icc (-((r:ℤ)+1)) ((r:ℤ)+1) ×ˢ
      Finset.Icc (-((r:ℤ)+1)) ((r:ℤ)+1)) : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)).Finite :=
    Finset.finite_toSet _
  refine hfin.subset ?_
  rintro ⟨i1,i2⟩ ⟨p, hp1, hp2⟩
  simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_Icc]
  simp only [sqRegAt, mem_image, shiftHomeo_apply] at hp1
  obtain ⟨q, hq, hqp⟩ := hp1
  simp only [sqReg, Set.mem_ofPred_eq] at hq
  simp only [windowBox, Set.mem_Icc, Prod.le_def] at hp2
  have hqx : |q.1| ≤ 1 := by
    have e : 2*q.1 = (q.1+q.2) + (q.1-q.2) := by ring
    have := abs_add_le (q.1+q.2) (q.1-q.2)
    have h : |2*q.1| ≤ 2 := by
      rw [e]
      calc |(q.1+q.2) + (q.1-q.2)| ≤ |q.1+q.2| + |q.1-q.2| := abs_add_le _ _
        _ ≤ 2 := by linarith [hq.1, hq.2]
    have h2 : |2*q.1| = 2*|q.1| := by rw [abs_mul]; norm_num
    rw [h2] at h; linarith
  have hqy : |q.2| ≤ 1 := by
    have e : 2*q.2 = (q.1+q.2) - (q.1-q.2) := by ring
    have h : |2*q.2| ≤ 2 := by
      rw [e]
      calc |(q.1+q.2) - (q.1-q.2)| = |(q.1+q.2) + -(q.1-q.2)| := by rw [sub_eq_add_neg]
        _ ≤ |q.1+q.2| + |-(q.1-q.2)| := abs_add_le _ _
        _ = |q.1+q.2| + |q.1-q.2| := by rw [abs_neg]
        _ ≤ 2 := by linarith [hq.1, hq.2]
    have h2 : |2*q.2| = 2*|q.2| := by rw [abs_mul]; norm_num
    rw [h2] at h; linarith
  have hp1r : |p.1| ≤ (r:ℝ) := by
    rw [abs_le]; exact ⟨by linarith [hp2.1.1], by linarith [hp2.1.2]⟩
  have hp2r : |p.2| ≤ (r:ℝ) := by
    rw [abs_le]; exact ⟨by linarith [hp2.2.1], by linarith [hp2.2.2]⟩
  have hq1 : q.1 = p.1 - ((i1:ℝ) + (i2:ℝ)) := by
    have h := congrArg Prod.fst hqp
    simp only [Prod.fst_add, sqCenter] at h
    push_cast at h; linarith
  have hq2 : q.2 = p.2 - ((i1:ℝ) - (i2:ℝ)) := by
    have h := congrArg Prod.snd hqp
    simp only [Prod.snd_add, sqCenter] at h
    push_cast at h; linarith
  have hb1 : |((i1:ℝ) + (i2:ℝ))| ≤ (r:ℝ) + 1 := by
    have e : (i1:ℝ) + (i2:ℝ) = p.1 - q.1 := by rw [hq1]; ring
    rw [e]
    calc |p.1 - q.1| ≤ |p.1| + |q.1| := by
          calc |p.1 - q.1| = |p.1 + -q.1| := by rw [sub_eq_add_neg]
            _ ≤ |p.1| + |-q.1| := abs_add_le _ _
            _ = |p.1| + |q.1| := by rw [abs_neg]
      _ ≤ (r:ℝ) + 1 := by linarith
  have hb2 : |((i1:ℝ) - (i2:ℝ))| ≤ (r:ℝ) + 1 := by
    have e : (i1:ℝ) - (i2:ℝ) = p.2 - q.2 := by rw [hq2]; ring
    rw [e]
    calc |p.2 - q.2| ≤ |p.2| + |q.2| := by
          calc |p.2 - q.2| = |p.2 + -q.2| := by rw [sub_eq_add_neg]
            _ ≤ |p.2| + |-q.2| := abs_add_le _ _
            _ = |p.2| + |q.2| := by rw [abs_neg]
      _ ≤ (r:ℝ) + 1 := by linarith
  have hi1 : |i1| ≤ (r:ℤ) + 1 := by
    have : 2*(i1:ℝ) = ((i1:ℝ)+(i2:ℝ)) + ((i1:ℝ)-(i2:ℝ)) := by ring
    have h : |2*(i1:ℝ)| ≤ 2*((r:ℝ)+1) := by
      rw [this]
      calc |((i1:ℝ)+(i2:ℝ)) + ((i1:ℝ)-(i2:ℝ))|
          ≤ |((i1:ℝ)+(i2:ℝ))| + |((i1:ℝ)-(i2:ℝ))| := abs_add_le _ _
        _ ≤ 2*((r:ℝ)+1) := by linarith
    have h2 : |2*(i1:ℝ)| = 2*|(i1:ℝ)| := by rw [abs_mul]; norm_num
    rw [h2] at h
    have h3 : |(i1:ℝ)| ≤ ((r:ℤ)+1 : ℝ) := by
      have hcast : ((r:ℤ)+1 : ℝ) = (r:ℝ)+1 := by push_cast; ring
      rw [hcast]; linarith
    exact_mod_cast h3
  have hi2 : |i2| ≤ (r:ℤ) + 1 := by
    have : 2*(i2:ℝ) = ((i1:ℝ)+(i2:ℝ)) - ((i1:ℝ)-(i2:ℝ)) := by ring
    have h : |2*(i2:ℝ)| ≤ 2*((r:ℝ)+1) := by
      rw [this]
      calc |((i1:ℝ)+(i2:ℝ)) - ((i1:ℝ)-(i2:ℝ))|
          = |((i1:ℝ)+(i2:ℝ)) + -((i1:ℝ)-(i2:ℝ))| := by rw [sub_eq_add_neg]
        _ ≤ |((i1:ℝ)+(i2:ℝ))| + |-((i1:ℝ)-(i2:ℝ))| := abs_add_le _ _
        _ = |((i1:ℝ)+(i2:ℝ))| + |((i1:ℝ)-(i2:ℝ))| := by rw [abs_neg]
        _ ≤ 2*((r:ℝ)+1) := by linarith
    have h2 : |2*(i2:ℝ)| = 2*|(i2:ℝ)| := by rw [abs_mul]; norm_num
    rw [h2] at h
    have h3 : |(i2:ℝ)| ≤ ((r:ℤ)+1 : ℝ) := by
      have hcast : ((r:ℤ)+1 : ℝ) = (r:ℝ)+1 := by push_cast; ring
      rw [hcast]; linarith
    exact_mod_cast h3
  rw [abs_le] at hi1 hi2
  exact ⟨⟨hi1.1, hi1.2⟩, ⟨hi2.1, hi2.2⟩⟩

noncomputable def sqTiling : PlaneTiling where
  Cell := ℤ × ℤ
  tile := sqTileAt
  disjointInteriors := by
    intro i j hne
    have h : (sqTileAt i).region = sqRegAt i := rfl
    have h' : (sqTileAt j).region = sqRegAt j := rfl
    rw [h, h']
    exact sqTiling_disjoint i j hne
  covers := by
    have h : ∀ i, (sqTileAt i).region = sqRegAt i := fun i => rfl
    simp only [h]
    exact sqTiling_covers
  finiteWindows := by
    have h : ∀ i, (sqTileAt i).region = sqRegAt i := fun i => rfl
    simp only [h]
    exact sqTiling_finiteWindows

noncomputable def sqBounds : UniformTileBounds sqTiling where
  innerRadius := 1/2
  outerRadius := 1
  inner_pos := by norm_num
  outer_pos := by norm_num
  center := sqCenter
  inner_subset := by
    intro i p hp
    rw [Metric.mem_ball] at hp
    have hd : max |p.1 - (sqCenter i).1| |p.2 - (sqCenter i).2| < 1/2 := by
      simpa [Prod.dist_eq, Real.dist_eq] using hp
    have hd1 : |p.1 - (sqCenter i).1| < 1/2 := lt_of_le_of_lt (le_max_left _ _) hd
    have hd2 : |p.2 - (sqCenter i).2| < 1/2 := lt_of_le_of_lt (le_max_right _ _) hd
    change p ∈ _root_.interior (sqRegAt i)
    rw [show _root_.interior (sqRegAt i) = shiftHomeo (sqCenter i) '' sqOpen from sqRegAt_interior i]
    refine ⟨p - sqCenter i, ?_, by simp [shiftHomeo_apply]⟩
    simp only [sqOpen, Set.mem_ofPred_eq]
    have e1 : (p - sqCenter i).1 + (p - sqCenter i).2 = (p.1 - (sqCenter i).1) + (p.2 - (sqCenter i).2) := by
      simp only [Prod.fst_sub, Prod.snd_sub]
    have e2 : (p - sqCenter i).1 - (p - sqCenter i).2 = (p.1 - (sqCenter i).1) - (p.2 - (sqCenter i).2) := by
      simp only [Prod.fst_sub, Prod.snd_sub]
    constructor
    · rw [e1]; calc |(p.1 - (sqCenter i).1) + (p.2 - (sqCenter i).2)|
          ≤ |p.1 - (sqCenter i).1| + |p.2 - (sqCenter i).2| := abs_add_le _ _
        _ < 1 := by linarith
    · rw [e2]; calc |(p.1 - (sqCenter i).1) - (p.2 - (sqCenter i).2)|
          = |(p.1 - (sqCenter i).1) + -(p.2 - (sqCenter i).2)| := by rw [sub_eq_add_neg]
        _ ≤ |p.1 - (sqCenter i).1| + |-(p.2 - (sqCenter i).2)| := abs_add_le _ _
        _ = |p.1 - (sqCenter i).1| + |p.2 - (sqCenter i).2| := by rw [abs_neg]
        _ < 1 := by linarith
  subset_outer := by
    intro i p hp
    change p ∈ sqRegAt i at hp
    simp only [sqRegAt, mem_image, shiftHomeo_apply] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    simp only [sqReg, Set.mem_ofPred_eq] at hq
    have hqx : |q.1| ≤ 1 := by
      have e : 2*q.1 = (q.1+q.2) + (q.1-q.2) := by ring
      have h : |2*q.1| ≤ 2 := by
        rw [e]
        calc |(q.1+q.2) + (q.1-q.2)| ≤ |q.1+q.2| + |q.1-q.2| := abs_add_le _ _
          _ ≤ 2 := by linarith [hq.1, hq.2]
      have h2 : |2*q.1| = 2*|q.1| := by rw [abs_mul]; norm_num
      rw [h2] at h; linarith
    have hqy : |q.2| ≤ 1 := by
      have e : 2*q.2 = (q.1+q.2) - (q.1-q.2) := by ring
      have h : |2*q.2| ≤ 2 := by
        rw [e]
        calc |(q.1+q.2) - (q.1-q.2)| = |(q.1+q.2) + -(q.1-q.2)| := by rw [sub_eq_add_neg]
          _ ≤ |q.1+q.2| + |-(q.1-q.2)| := abs_add_le _ _
          _ = |q.1+q.2| + |q.1-q.2| := by rw [abs_neg]
          _ ≤ 2 := by linarith [hq.1, hq.2]
      have h2 : |2*q.2| = 2*|q.2| := by rw [abs_mul]; norm_num
      rw [h2] at h; linarith
    rw [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    simp only [Prod.fst_add, Prod.snd_add]
    rw [show (sqCenter i).1 + q.1 - (sqCenter i).1 = q.1 by ring,
        show (sqCenter i).2 + q.2 - (sqCenter i).2 = q.2 by ring]
    rw [max_le_iff]
    exact ⟨by linarith, by linarith⟩

end MO407222.Square
end MO407222_Square
section MO407222_Classify

open Set Filter OMA.S_mo_407222
open scoped Topology Pointwise

namespace MO407222

def IsPeriod (T : PlaneTiling) (v : Plane) : Prop :=
  ∀ i : T.Cell, ∃ j : T.Cell, (T.tile j).region = (fun p => v + p) '' (T.tile i).region

theorem linearlyRepetitive_of_lattice (T : PlaneTiling) (L : AddSubgroup Plane)
    (hper : ∀ v ∈ L, IsPeriod T v)
    (hcov : ∃ R : ℝ, ∀ p : Plane, ∃ v ∈ L, dist p v ≤ R) :
    LinearlyRepetitive T := by
  obtain ⟨R, hR⟩ := hcov
  obtain ⟨v0, _, hv0⟩ := hR 0
  have hRnonneg : 0 ≤ R := le_trans dist_nonneg hv0
  refine ⟨2*R + 4, by linarith, ?_⟩
  intro A B s hs hA hw hh
  set ca : Plane := ((A.left + A.right)/2, (A.bottom + A.top)/2) with hca
  set cb : Plane := ((B.left + B.right)/2, (B.bottom + B.top)/2) with hcb
  obtain ⟨u, huL, hudist⟩ := hR (cb - ca)
  have hdu : dist (cb - ca) u = max |(cb - ca).1 - u.1| |(cb - ca).2 - u.2| := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  rw [hdu] at hudist
  have hu1 : |u.1 - (cb.1 - ca.1)| ≤ R := by
    have h : |(cb - ca).1 - u.1| ≤ R := le_trans (le_max_left _ _) hudist
    simpa [abs_sub_comm] using h
  have hu2 : |u.2 - (cb.2 - ca.2)| ≤ R := by
    have h : |(cb - ca).2 - u.2| ≤ R := le_trans (le_max_right _ _) hudist
    simpa [abs_sub_comm] using h
  have hu1' : -(R) ≤ u.1 - (cb.1 - ca.1) := (abs_le.1 hu1).1
  have hu1'' : u.1 - (cb.1 - ca.1) ≤ R := (abs_le.1 hu1).2
  have hu2' : -(R) ≤ u.2 - (cb.2 - ca.2) := (abs_le.1 hu2).1
  have hu2'' : u.2 - (cb.2 - ca.2) ≤ R := (abs_le.1 hu2).2
  have hAw : A.right - A.left ≤ 2*s := by
    have := hA.2.1
    simpa [Rectangle.width] using this
  have hAh : A.top - A.bottom ≤ 2*s := by
    have := hA.2.2.2
    simpa [Rectangle.height] using this
  have hBw : (2*R + 4)*s ≤ B.right - B.left := by
    simpa [Rectangle.width] using hw
  have hBh : (2*R + 4)*s ≤ B.top - B.bottom := by
    simpa [Rectangle.height] using hh
  refine ⟨u, ?_, fun i _ => hper u huL i⟩
  have hca1 : ca.1 = (A.left + A.right)/2 := by simp [hca]
  have hca2 : ca.2 = (A.bottom + A.top)/2 := by simp [hca]
  have hcb1 : cb.1 = (B.left + B.right)/2 := by simp [hcb]
  have hcb2 : cb.2 = (B.bottom + B.top)/2 := by simp [hcb]
  have aw : A.width = A.right - A.left := rfl
  have ah : A.height = A.top - A.bottom := rfl
  have bw : B.width = B.right - B.left := rfl
  have bh : B.height = B.top - B.bottom := rfl
  simp only [Rectangle.Fits, Rectangle.translate]
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith [hu1', hAw, hBw, hs, hRnonneg, hca1, hcb1, aw, bw]
  · nlinarith [hu1'', hAw, hBw, hs, hRnonneg, hca1, hcb1, aw, bw]
  · nlinarith [hu2', hAh, hBh, hs, hRnonneg, hca2, hcb2, ah, bh]
  · nlinarith [hu2'', hAh, hBh, hs, hRnonneg, hca2, hcb2, ah, bh]

theorem hasMean_spatialAnswer_of_lattice (T : PlaneTiling) (L : AddSubgroup Plane)
    (hper : ∀ v ∈ L, IsPeriod T v)
    (hcov : ∃ R : ℝ, ∀ p : Plane, ∃ v ∈ L, dist p v ≤ R)
    (U : UniformTileBounds T) (k : ℕ) (hk : 0 < k) (s : Sampling) :
    HasMean T s k (spatialAnswer T s k) :=
  spatialAnswer_of_linearlyRepetitive T U (linearlyRepetitive_of_lattice T L hper hcov) k hk s

end MO407222
end MO407222_Classify
section MO407222_Jordan

open Set OMA.S_mo_407222
open scoped Topology

namespace MO407222

theorem region_isCompact (T : PlaneTiling) (i : T.Cell) : IsCompact (T.tile i).region := by
  obtain ⟨e⟩ := (T.tile i).closedDisk
  have hbase : IsCompact (windowBox 1 : Set Plane) := by
    simpa [windowBox] using isCompact_Icc
  have hcomp : IsCompact (Set.univ : Set ↥(windowBox 1)) := isCompact_iff_isCompact_univ.mp hbase
  have himg : IsCompact (Set.univ : Set ↥(T.tile i).region) := by
    have h := hcomp.image e.symm.continuous
    rwa [Set.image_univ, Set.range_eq_univ.mpr e.symm.surjective] at h
  rwa [isCompact_iff_isCompact_univ]

theorem region_isClosed (T : PlaneTiling) (i : T.Cell) : IsClosed (T.tile i).region :=
  (region_isCompact T i).isClosed

variable {X : Type*} [TopologicalSpace X]

theorem eq_empty_or_subset_of_isClopen {s U : Set X} (hU : IsPreconnected U)
    (h : IsClopen ((↑) ⁻¹' s : Set U)) : s ∩ U = ∅ ∨ U ⊆ s := by
  obtain ⟨O, hO, hOU⟩ := isOpen_induced_iff.mp h.2
  obtain ⟨O', hO', hO'U⟩ := isOpen_induced_iff.mp h.1.isOpen_compl
  have hOs : O ∩ U = s ∩ U := by
    ext x
    constructor
    · rintro ⟨hxO, hxU⟩
      have hx : (⟨x, hxU⟩ : U) ∈ ((↑) ⁻¹' O : Set U) := hxO
      rw [hOU] at hx
      exact ⟨hx, hxU⟩
    · rintro ⟨hxs, hxU⟩
      have hx : (⟨x, hxU⟩ : U) ∈ ((↑) ⁻¹' O : Set U) := by rw [hOU]; exact hxs
      exact ⟨hx, hxU⟩
  have hO's : O' ∩ U = U \ s := by
    ext x
    constructor
    · rintro ⟨hxO', hxU⟩
      have hx : (⟨x, hxU⟩ : U) ∈ ((↑) ⁻¹' O' : Set U) := hxO'
      rw [hO'U] at hx
      exact ⟨hxU, hx⟩
    · rintro ⟨hxU, hxs⟩
      have hx : (⟨x, hxU⟩ : U) ∈ ((↑) ⁻¹' O' : Set U) := by rw [hO'U]; exact hxs
      exact ⟨hx, hxU⟩
  by_cases hne : (s ∩ U).Nonempty
  · right
    intro x hxU
    by_contra hxs
    have hne2 : (U \ s).Nonempty := ⟨x, hxU, hxs⟩
    have hsub : U ⊆ O ∪ O' := by
      intro y hy
      by_cases hys : y ∈ s
      · left
        have : (⟨y, hy⟩ : U) ∈ ((↑) ⁻¹' O : Set U) := by rw [hOU]; exact hys
        exact this
      · right
        have : (⟨y, hy⟩ : U) ∈ ((↑) ⁻¹' O' : Set U) := by rw [hO'U]; exact hys
        exact this
    have h1 : (U ∩ O).Nonempty := by
      obtain ⟨y, hys, hyU⟩ := hne
      have hy : y ∈ O ∩ U := by rw [hOs]; exact ⟨hys, hyU⟩
      exact ⟨y, hyU, hy.1⟩
    have h2 : (U ∩ O').Nonempty := by
      obtain ⟨y, hyU, hys⟩ := hne2
      have hy : y ∈ O' ∩ U := by rw [hO's]; exact ⟨hyU, hys⟩
      exact ⟨y, hyU, hy.1⟩
    obtain ⟨y, hyU, hyO, hyO'⟩ := hU O O' hO hO' hsub h1 h2
    have hys : y ∈ s := by
      have : y ∈ O ∩ U := ⟨hyO, hyU⟩
      rw [hOs] at this
      exact this.1
    have hyns : y ∉ s := by
      have : y ∈ O' ∩ U := ⟨hyO', hyU⟩
      rw [hO's] at this
      exact this.2
    exact hyns hys
  · left
    ext x
    constructor
    · rintro ⟨hxs, hxU⟩
      exact hne ⟨x, hxs, hxU⟩
    · intro h
      exact absurd h (by simp)

theorem frontier_disjoint_interior (P : Set X) : Disjoint (frontier P) (_root_.interior P) := by
  rw [Set.disjoint_left]
  intro x hx hx'
  have hx2 : x ∉ _root_.interior P := by
    simpa only [frontier, Set.mem_sdiff] using hx.2
  exact hx2 hx'

theorem region_interior_eq_empty_or_subset {T : PlaneTiling} (i : T.Cell) {P : Set Plane}
    (hP : Convex ℝ P) (hfront : frontier (T.tile i).region = frontier P) :
    (T.tile i).region ∩ _root_.interior P = ∅ ∨
      _root_.interior P ⊆ (T.tile i).region := by
  have hdisj : Disjoint (frontier (T.tile i).region) (_root_.interior P) := by
    rw [hfront]
    exact frontier_disjoint_interior P
  have hclopen : IsClopen ((↑) ⁻¹' (T.tile i).region : Set ↥(_root_.interior P)) := by
    constructor
    · exact (region_isClosed T i).preimage continuous_subtype_val
    · rw [isOpen_induced_iff]
      refine ⟨_root_.interior (T.tile i).region, isOpen_interior, ?_⟩
      ext x
      simp only [Set.mem_preimage]
      constructor
      · intro hx
        exact interior_subset hx
      · intro hxK
        by_contra hxint
        have hxcl : (x : Plane) ∈ closure (T.tile i).region := subset_closure hxK
        have hxf : (x : Plane) ∈ frontier (T.tile i).region := ⟨hxcl, hxint⟩
        exact (Set.disjoint_left.1 hdisj) hxf x.2
  exact eq_empty_or_subset_of_isClopen (hP.interior.isPreconnected) hclopen

theorem mem_interior_of_mem_of_not_frontier {K : Set X} {x : X}
    (hxK : x ∈ K) (hxf : x ∉ frontier K) : x ∈ _root_.interior K := by
  by_contra h
  exact hxf ⟨subset_closure hxK, h⟩

theorem region_connected (T : PlaneTiling) (i : T.Cell) : IsConnected (T.tile i).region := by
  obtain ⟨e⟩ := (T.tile i).closedDisk
  have hne : (windowBox 1 : Set Plane).Nonempty := by
    refine ⟨(0,0), ?_⟩
    simp [windowBox]
  have hbase : IsConnected (windowBox 1 : Set Plane) :=
    MO407222.HexTile.windowBox_convex.isConnected hne
  have hbase' : IsConnected (Set.univ : Set ↥(windowBox 1)) := by
    rw [← connectedSpace_iff_univ]
    rwa [isConnected_iff_connectedSpace] at hbase
  have himg : e.symm '' (Set.univ : Set ↥(windowBox 1)) = (Set.univ : Set ↥(T.tile i).region) := by
    rw [Set.image_univ, Set.range_eq_univ.mpr e.symm.surjective]
  have hconn : IsConnected (Set.univ : Set ↥(T.tile i).region) := by
    rw [← himg]
    exact hbase'.image e.symm e.symm.continuous.continuousOn
  rw [isConnected_iff_connectedSpace, connectedSpace_iff_univ]
  exact hconn

theorem subset_of_interior_subset {K P : Set X} (hK : closure (_root_.interior K) = K)
    (hP : IsClosed P) (h : _root_.interior K ⊆ P) : K ⊆ P := by
  rw [← hK]
  calc closure (_root_.interior K) ⊆ closure P := closure_mono h
    _ = P := hP.closure_eq

theorem eq_of_interior_subset_of_subset {K P : Set X} (hK : closure (_root_.interior K) = K)
    (hP : closure (_root_.interior P) = P) (h1 : _root_.interior K ⊆ P)
    (h2 : _root_.interior P ⊆ K) : K = P := by
  have hPcl : IsClosed P := by rw [← hP]; exact isClosed_closure
  have hKcl : IsClosed K := by rw [← hK]; exact isClosed_closure
  exact le_antisymm (subset_of_interior_subset hK hPcl h1)
    (subset_of_interior_subset hP hKcl h2)

theorem closedBall_subset_of_sphere_subset {P : Set Plane} (hP : Convex ℝ P)
    {c : Plane} {r : ℝ} (hr : 0 < r) (h : Metric.sphere c r ⊆ P) :
    Metric.closedBall c r ⊆ P := by
  have hc : c ∈ P := by
    have ha : c + (r, 0) ∈ Metric.sphere c r := by
      rw [Metric.mem_sphere, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      have e1 : (c + (r, 0)).1 - c.1 = r := by simp
      have e2 : (c + (r, 0)).2 - c.2 = 0 := by simp
      rw [e1, e2]
      simp only [abs_zero, abs_of_pos hr]
      exact max_eq_left (le_of_lt hr)
    have hb : c - (r, 0) ∈ Metric.sphere c r := by
      rw [Metric.mem_sphere, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      have e1 : (c - (r, 0)).1 - c.1 = -r := by simp
      have e2 : (c - (r, 0)).2 - c.2 = 0 := by simp
      rw [e1, e2]
      simp only [abs_zero, abs_neg, abs_of_pos hr]
      exact max_eq_left (le_of_lt hr)
    have hmid := hP (h ha) (h hb) (by norm_num) (by norm_num)
      (by norm_num : (1:ℝ)/2 + 1/2 = 1)
    convert hmid using 1
    ext <;> simp [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
  intro y hy
  rw [Metric.mem_closedBall] at hy
  by_cases hyd : y = c
  · rwa [hyd]
  · have hd : dist y c = max |y.1 - c.1| |y.2 - c.2| := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    set d : ℝ := max |y.1 - c.1| |y.2 - c.2| with hdd
    have hdpos : 0 < d := by
      rw [← hd]
      exact dist_pos.mpr hyd
    have hdler : d ≤ r := by rw [← hd]; exact hy
    set z : Plane := (c.1 + (r/d)*(y.1 - c.1), c.2 + (r/d)*(y.2 - c.2)) with hzz
    have hzdist : dist z c = r := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      have h1 : z.1 - c.1 = (r/d)*(y.1 - c.1) := by simp [hzz]
      have h2 : z.2 - c.2 = (r/d)*(y.2 - c.2) := by simp [hzz]
      rw [h1, h2, abs_mul, abs_mul, abs_of_pos (div_pos hr hdpos)]
      rw [← mul_max_of_nonneg _ _ (le_of_lt (div_pos hr hdpos))]
      rw [← hdd]
      field_simp
    have hzP : z ∈ P := h hzdist
    have hyz : y = (1 - d/r) • c + (d/r) • z := by
      ext
      · simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul]
        simp [hzz]
        field_simp [hr.ne', hdpos.ne']
        try ring
      · simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul]
        simp [hzz]
        field_simp [hr.ne', hdpos.ne']
        try ring
    rw [hyz]
    exact hP hc hzP (by
      have : d/r ≤ 1 := (div_le_one hr).mpr hdler
      linarith) (by positivity) (by field_simp; ring)

theorem frontier_nonempty_of_bounded {P : Set Plane} (hP : IsClosed P)
    (hbdd : ∃ R : ℝ, P ⊆ Metric.closedBall (0 : Plane) R)
    (hne : (_root_.interior P).Nonempty) : (frontier P).Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  have hsub : P ⊆ _root_.interior P := by
    intro x hx
    by_contra hxint
    have hxf : x ∈ frontier P := ⟨subset_closure hx, hxint⟩
    rw [h] at hxf
    exact hxf
  have hPeq : P = _root_.interior P := Subset.antisymm hsub interior_subset
  have hopen : IsOpen P := by
    rw [hPeq]
    exact isOpen_interior
  have hneP : P.Nonempty := hne.mono interior_subset
  have hneC : Pᶜ.Nonempty := by
    obtain ⟨R, hR⟩ := hbdd
    have hR0 : 0 ≤ R := by
      obtain ⟨x0, hx0⟩ := hneP
      exact le_trans dist_nonneg (hR hx0)
    refine ⟨(R + 1, 0), ?_⟩
    simp only [mem_compl_iff]
    intro hmem
    have hdist := hR hmem
    have hdist' : max |R + 1| 0 ≤ R := by simpa using hdist
    have h2 : |R + 1| ≤ R := le_trans (le_max_left _ _) hdist'
    have h3 : |R + 1| = R + 1 := abs_of_pos (by linarith)
    rw [h3] at h2
    linarith
  have hCopen : IsOpen Pᶜ := by
    rw [isOpen_compl_iff]
    exact hP
  have hcover : (Set.univ : Set Plane) ⊆ P ∪ Pᶜ := by
    intro x _
    simp
  have hcontra := isPreconnected_univ P Pᶜ hopen hCopen hcover
    ⟨hneP.choose, trivial, hneP.choose_spec⟩
    ⟨hneC.choose, trivial, hneC.choose_spec⟩
  obtain ⟨x, -, hxP, hxC⟩ := hcontra
  exact hxC hxP

theorem ray_not_mem_of_convex {P : Set Plane} (hP : Convex ℝ P) {c u : Plane}
    (hc : c ∈ P) (hu : u ∉ P) {t : ℝ} (ht : 1 ≤ t) : c + t • (u - c) ∉ P := by
  intro hmem
  apply hu
  have htpos : 0 < t := by linarith
  have hone : (1 : ℝ) - 1/t = (t - 1)/t := by field_simp
  have hcoe : u = (1 - 1/t) • c + (1/t) • (c + t • (u - c)) := by
    ext <;> simp [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
    · field_simp
      try ring
    · field_simp
      try ring
  rw [hcoe]
  refine hP hc hmem ?_ ?_ ?_
  · rw [hone]; apply div_nonneg (by linarith) (by linarith)
  · positivity
  · rw [hone]; field_simp; ring

theorem not_mem_of_dist_gt {P : Set Plane} {c : Plane} {r : ℝ}
    (hsub : P ⊆ Metric.closedBall c r) {y : Plane} (hy : r < dist y c) : y ∉ P := by
  intro hyP
  have hle : dist y c ≤ r := by
    simpa using hsub hyP
  linarith

theorem dist_center_add_smul (c x : Plane) (a : ℝ) :
    dist (c + a • (x - c)) c = |a| * dist x c := by
  rw [dist_eq_norm]
  have h1 : c + a • (x - c) - c = a • (x - c) := by abel
  rw [h1, norm_smul, Real.norm_eq_abs, ← dist_eq_norm]

theorem proj_mem_sphere (c x : Plane) {R : ℝ} (hR0 : 0 < R) (hd : 0 < dist x c) :
    c + (R / dist x c) • (x - c) ∈ Metric.sphere c R := by
  rw [Metric.mem_sphere, dist_center_add_smul]
  rw [abs_of_nonneg (div_nonneg hR0.le hd.le)]
  exact div_mul_cancel₀ R hd.ne'

theorem radial_joined {P : Set Plane} (hP : Convex ℝ P) {c : Plane} (hc : c ∈ P)
    {r R : ℝ} (hsub : P ⊆ Metric.closedBall c r) (hrR : r < R) {x : Plane}
    (hx : x ∉ P) : JoinedIn Pᶜ x (c + (R / dist x c) • (x - c)) := by
  have hxne : x ≠ c := by rintro rfl; exact hx hc
  have hdpos : 0 < dist x c := dist_pos.mpr hxne
  have hdne : dist x c ≠ 0 := hdpos.ne'
  have hr0 : 0 ≤ r := by
    have h := hsub hc
    rw [Metric.mem_closedBall] at h
    simpa using h
  have hR0 : 0 < R := lt_of_le_of_lt hr0 hrR
  let f : ℝ → Plane := fun t => c + (((1 - t) * dist x c + t * R) / dist x c) • (x - c)
  have hcont : ContinuousOn f (Set.Icc (0:ℝ) 1) := by
    apply Continuous.continuousOn
    change Continuous fun t : ℝ =>
      c + (((1 - t) * dist x c + t * R) / dist x c) • (x - c)
    fun_prop
  have hf0 : f 0 = x := by
    show c + (((1 - (0:ℝ)) * dist x c + 0 * R) / dist x c) • (x - c) = x
    have h1 : (1 - (0:ℝ)) * dist x c + 0 * R = dist x c := by ring
    rw [h1, div_self hdne, one_smul, add_sub_cancel]
  have hf1 : f 1 = c + (R / dist x c) • (x - c) := by
    show c + (((1 - (1:ℝ)) * dist x c + 1 * R) / dist x c) • (x - c)
      = c + (R / dist x c) • (x - c)
    have h1 : (1 - (1:ℝ)) * dist x c + 1 * R = R := by ring
    rw [h1]
  have hmem : f '' Set.Icc (0:ℝ) 1 ⊆ Pᶜ := by
    rintro y ⟨t, ht, rfl⟩
    rw [mem_compl_iff]
    have ht0 : 0 ≤ t := ht.1
    have ht1 : t ≤ 1 := ht.2
    have hnum : 0 ≤ (1 - t) * dist x c + t * R := by
      have h1t : 0 ≤ 1 - t := by linarith
      nlinarith [hdpos.le, hR0.le]
    rcases le_total (dist x c) R with hdR | hRd
    · have hlam : 1 ≤ ((1 - t) * dist x c + t * R) / dist x c := by
        rw [le_div_iff₀ hdpos]
        nlinarith
      show f t ∉ P
      exact ray_not_mem_of_convex hP hc hx hlam
    · have hge : R ≤ dist (f t) c := by
        show R ≤ dist (c + (((1 - t) * dist x c + t * R) / dist x c) • (x - c)) c
        rw [dist_center_add_smul]
        rw [abs_of_nonneg (div_nonneg hnum hdpos.le)]
        rw [div_mul_cancel₀ _ hdne]
        nlinarith
      show f t ∉ P
      exact not_mem_of_dist_gt hsub (lt_of_lt_of_le hrR hge)
  exact JoinedIn.ofLine hcont hf0 hf1 hmem

theorem isPathConnected_compl_of_convex {P : Set Plane} (hP : Convex ℝ P)
    (hne : (_root_.interior P).Nonempty) (hbdd : Bornology.IsBounded P) :
    IsPathConnected Pᶜ := by
  obtain ⟨c, hcint⟩ := hne
  have hcP : c ∈ P := interior_subset hcint
  obtain ⟨r, hsub⟩ := hbdd.subset_closedBall c
  have hr0 : 0 ≤ r := by
    have h := hsub hcP
    rw [Metric.mem_closedBall] at h
    simpa using h
  have hrR : r < r + 1 := by linarith
  have hR0 : 0 < r + 1 := by linarith
  have hrank : 1 < Module.rank ℝ Plane := by
    rw [rank_prod', Module.rank_self, one_add_one_eq_two]
    exact Cardinal.one_lt_two
  have hsphere : IsPathConnected (Metric.sphere c (r + 1)) :=
    isPathConnected_sphere hrank c hR0.le
  have hsphere_sub : Metric.sphere c (r + 1) ⊆ Pᶜ := by
    intro y hy
    rw [mem_compl_iff, Metric.mem_sphere] at *
    exact not_mem_of_dist_gt hsub (by linarith)
  have hp0sphere : c + (r + 1, 0) ∈ Metric.sphere c (r + 1) := by
    rw [Metric.mem_sphere, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    have e1 : (c + (r + 1, 0)).1 - c.1 = r + 1 := by simp
    have e2 : (c + (r + 1, 0)).2 - c.2 = 0 := by simp
    rw [e1, e2, abs_zero, abs_of_pos hR0]
    exact max_eq_left hR0.le
  refine ⟨c + (r + 1, 0), hsphere_sub hp0sphere, ?_⟩
  intro y hy
  have hdpos : 0 < dist y c := dist_pos.mpr (by rintro rfl; exact hy hcP)
  have h1 : JoinedIn Pᶜ (c + (r + 1, 0)) (c + ((r + 1) / dist y c) • (y - c)) :=
    (hsphere.joinedIn (c + (r + 1, 0)) hp0sphere (c + ((r + 1) / dist y c) • (y - c))
      (proj_mem_sphere c y hR0 hdpos)).mono hsphere_sub
  have h2 : JoinedIn Pᶜ y (c + ((r + 1) / dist y c) • (y - c)) :=
    radial_joined hP hcP hsub hrR hy
  exact h1.trans h2.symm

theorem isPreconnected_compl_of_convex {P : Set Plane} (hP : Convex ℝ P)
    (hne : (_root_.interior P).Nonempty) (hbdd : Bornology.IsBounded P) :
    IsPreconnected Pᶜ :=
  (isPathConnected_compl_of_convex hP hne hbdd).isConnected.isPreconnected

theorem isPreconnected_compl_closure_of_convex {P : Set Plane} (hP : Convex ℝ P)
    (hne : (_root_.interior P).Nonempty) (hbdd : Bornology.IsBounded P) :
    IsPreconnected (closure P)ᶜ :=
  isPreconnected_compl_of_convex hP.closure (hne.mono (interior_mono subset_closure))
    hbdd.closure

theorem eq_of_frontier_eq_of_convex {K P : Set Plane}
    (hKcl : IsClosed K) (hKreg : closure (_root_.interior K) = K)
    (hKbdd : Bornology.IsBounded K) (hKne : K.Nonempty)
    (hPcl : IsClosed P) (hPconv : Convex ℝ P) (hPne : (_root_.interior P).Nonempty)
    (hPbdd : Bornology.IsBounded P) (hPreg : closure (_root_.interior P) = P)
    (hfront : frontier K = frontier P) : K = P := by
  have hKint : (_root_.interior K).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    have hKempty : K = ∅ := by rw [← hKreg, h, closure_empty]
    exact hKne.ne_empty hKempty
  obtain ⟨rP, hPsub⟩ := hPbdd.subset_closedBall (0 : Plane)
  obtain ⟨rK, hKsub⟩ := hKbdd.subset_closedBall (0 : Plane)
  have hrP : 0 ≤ rP := by
    obtain ⟨x0, hx0⟩ := hPne
    have h := hPsub (interior_subset hx0)
    rw [Metric.mem_closedBall] at h
    linarith [dist_nonneg (x := x0) (y := (0 : Plane))]
  obtain ⟨x0, hx0⟩ := hKne
  have hrK : 0 ≤ rK := by
    have h := hKsub hx0
    rw [Metric.mem_closedBall] at h
    linarith [dist_nonneg (x := x0) (y := (0 : Plane))]
  have hyP : ((max rP rK + 1 : ℝ), (0 : ℝ)) ∉ P := by
    intro hmem
    have hd := hPsub hmem
    rw [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hd
    simp only [Prod.fst_zero, Prod.snd_zero, sub_zero, abs_zero] at hd
    have h1 : |max rP rK + 1| = max rP rK + 1 := abs_of_pos (by linarith [le_max_left rP rK])
    rw [h1] at hd
    have h2 : max rP rK + 1 ≤ max (max rP rK + 1) 0 := le_max_left _ _
    linarith [le_max_left rP rK]
  have hyK : ((max rP rK + 1 : ℝ), (0 : ℝ)) ∉ K := by
    intro hmem
    have hd := hKsub hmem
    rw [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hd
    simp only [Prod.fst_zero, Prod.snd_zero, sub_zero, abs_zero] at hd
    have h1 : |max rP rK + 1| = max rP rK + 1 := abs_of_pos (by linarith [le_max_right rP rK])
    rw [h1] at hd
    have h2 : max rP rK + 1 ≤ max (max rP rK + 1) 0 := le_max_left _ _
    linarith [le_max_right rP rK]
  have hclopen : IsClopen ((↑) ⁻¹' K : Set ↥(Pᶜ)) := by
    constructor
    · exact hKcl.preimage continuous_subtype_val
    · rw [isOpen_induced_iff]
      refine ⟨_root_.interior K, isOpen_interior, ?_⟩
      ext x
      simp only [mem_preimage]
      constructor
      · intro hx
        exact interior_subset hx
      · intro hxK
        have hxP : (x : Plane) ∉ P := fun h => x.property h
        have hxfP : (x : Plane) ∉ frontier P := by
          intro h
          exact hxP (by simpa [hPcl.closure_eq] using frontier_subset_closure h)
        have hxfK : (x : Plane) ∉ frontier K := by rw [hfront]; exact hxfP
        exact mem_interior_of_mem_of_not_frontier hxK hxfK
  have hPc : IsPreconnected Pᶜ := isPreconnected_compl_of_convex hPconv hPne hPbdd
  have hKP : K ⊆ P := by
    rcases eq_empty_or_subset_of_isClopen (s := K) (U := Pᶜ) hPc hclopen with hdisj | hsub
    · intro x hxK
      by_contra hxP
      have hxmem : x ∈ K ∩ Pᶜ := ⟨hxK, by simpa using hxP⟩
      rw [hdisj] at hxmem
      exact hxmem
    · exact absurd (hsub (by simpa using hyP)) hyK
  have hintPK : _root_.interior P ⊆ K := by
    have hclopen2 : IsClopen ((↑) ⁻¹' K : Set ↥(_root_.interior P)) := by
      constructor
      · exact hKcl.preimage continuous_subtype_val
      · rw [isOpen_induced_iff]
        refine ⟨_root_.interior K, isOpen_interior, ?_⟩
        ext x
        simp only [mem_preimage]
        constructor
        · intro hx
          exact interior_subset hx
        · intro hxK
          have hxfP : (x : Plane) ∉ frontier P := by
            intro h
            exact (Set.disjoint_left.1 (frontier_disjoint_interior P)) h x.2
          have hxfK : (x : Plane) ∉ frontier K := by rw [hfront]; exact hxfP
          exact mem_interior_of_mem_of_not_frontier hxK hxfK
    have hintKsub : _root_.interior K ⊆ _root_.interior P :=
      interior_maximal (Subset.trans interior_subset hKP) isOpen_interior
    have hne : (K ∩ _root_.interior P).Nonempty :=
      hKint.mono fun x hx => ⟨interior_subset hx, hintKsub hx⟩
    rcases eq_empty_or_subset_of_isClopen (s := K) (U := _root_.interior P)
      hPconv.interior.isPreconnected hclopen2 with hdisj | hsub
    · have h0 : K ∩ _root_.interior P = ∅ := hdisj
      exact absurd hne (by rw [h0]; exact not_nonempty_empty)
    · exact hsub
  have hPK : P ⊆ K := by
    rw [← hPreg]
    calc closure (_root_.interior P) ⊆ closure K := closure_mono hintPK
      _ = K := hKcl.closure_eq
  exact Subset.antisymm hKP hPK

theorem region_eq_convexHull_of_frontier_eq (T : PlaneTiling) (i : T.Cell)
    (hfront : frontier (convexHull ℝ (Set.range (T.tile i).polygon)) =
      (T.tile i).polygon.boundary ℝ) :
    (T.tile i).region = convexHull ℝ (Set.range (T.tile i).polygon) := by
  let i0 : Fin (T.tile i).sideCount :=
    ⟨0, by have h := (T.tile i).atLeastThree; omega⟩
  set P : Set Plane := convexHull ℝ (Set.range (T.tile i).polygon) with hP
  have hPconv : Convex ℝ P := convex_convexHull ℝ _
  have hPcl : IsClosed P := by
    rw [hP]
    exact ((Set.finite_range (T.tile i).polygon).isCompact_convexHull ℝ).isClosed
  have hPbdd : Bornology.IsBounded P := by
    rw [hP]
    exact ((Set.finite_range (T.tile i).polygon).isCompact_convexHull ℝ).isBounded
  have hfinrank : Module.finrank ℝ Plane = 2 := by
    simp [Module.finrank_prod]
  let p1 : Plane := (T.tile i).polygon i0
  let p2 : Plane := (T.tile i).polygon (finRotate (T.tile i).sideCount i0)
  let p3 : Plane := (T.tile i).polygon
    (finRotate (T.tile i).sideCount (finRotate (T.tile i).sideCount i0))
  have hindep : AffineIndependent ℝ ![p1, p2, p3] := by
    rw [affineIndependent_iff_not_collinear_set]
    simpa [p1, p2, p3] using (T.tile i).genuineCorners i0
  let S : Affine.Simplex ℝ Plane 2 := ⟨![p1, p2, p3], hindep⟩
  have hspan3 : affineSpan ℝ (Set.range ![p1, p2, p3]) = ⊤ := by
    have h := S.span_eq_top hfinrank
    have hS : Set.range S.points = Set.range ![p1, p2, p3] := rfl
    rwa [hS] at h
  have hsub : Set.range ![p1, p2, p3] ⊆ Set.range (T.tile i).polygon := by
    rintro x ⟨j, rfl⟩
    fin_cases j
    · exact ⟨i0, rfl⟩
    · exact ⟨finRotate (T.tile i).sideCount i0, rfl⟩
    · exact ⟨finRotate (T.tile i).sideCount (finRotate (T.tile i).sideCount i0), rfl⟩
  have hPne : (_root_.interior P).Nonempty := by
    rw [hP]
    refine (interior_convexHull_nonempty_iff_affineSpan_eq_top
      (s := Set.range (T.tile i).polygon)).mpr ?_
    have hle : (⊤ : AffineSubspace ℝ Plane) ≤ affineSpan ℝ (Set.range (T.tile i).polygon) := by
      rw [← hspan3]
      exact affineSpan_mono ℝ hsub
    exact top_le_iff.mp hle
  have hPreg : closure (_root_.interior P) = P := by
    rw [hPconv.closure_interior_eq_closure_of_nonempty_interior hPne, hPcl.closure_eq]
  have hfront' : frontier (T.tile i).region = frontier P := by
    rw [(T.tile i).boundaryEq, ← hfront]
  exact eq_of_frontier_eq_of_convex (region_isClosed T i) (T.tile i).regularRegion
    (region_isCompact T i).isBounded (region_connected T i).nonempty
    hPcl hPconv hPne hPbdd hPreg hfront'

end MO407222
end MO407222_Jordan
section MO407222_Regular

open Set OMA.S_mo_407222
open scoped Topology

namespace MO407222

theorem triangle_frontier_convexHull (p : Polygon Plane 3)
    (hi : AffineIndependent ℝ p.vertices) :
    frontier (convexHull ℝ (range p)) = p.boundary ℝ := by
  let b : AffineBasis (Fin 3) ℝ Plane :=
    ⟨p.vertices, hi, hi.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr
      (by simp [Module.finrank_prod])⟩
  have hclosed : IsClosed (convexHull ℝ (range b)) :=
    ((finite_range b).isCompact_convexHull ℝ).isClosed
  change frontier (convexHull ℝ (range b)) = p.boundary ℝ
  rw [frontier, hclosed.closure_eq, b.interior_convexHull,
    b.convexHull_eq_nonneg_coord]
  have hedge (i : Fin 3) : p.edgeSet ℝ i = segment ℝ (b i) (b (finRotate 3 i)) :=
    affineSegment_eq_segment _ _ _
  have hrot0 : finRotate 3 (0 : Fin 3) = 1 := by decide
  have hrot1 : finRotate 3 (1 : Fin 3) = 2 := by decide
  have hrot2 : finRotate 3 (2 : Fin 3) = 0 := by decide
  ext x
  simp only [mem_sdiff, mem_ofPred_eq, Polygon.boundary, mem_iUnion]
  constructor
  · rintro ⟨h₀, hpos⟩
    push Not at hpos
    obtain ⟨j, hj⟩ := hpos
    have hz : b.coord j x = 0 := le_antisymm hj (h₀ j)
    have hsum := b.sum_coord_apply_eq_one x
    have hx := b.linear_combination_coord_eq_self x
    rw [Fin.sum_univ_three] at hsum hx
    have hj' : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hj' with rfl | rfl | rfl
    · refine ⟨1, ?_⟩
      rw [hedge, hrot1]
      refine ⟨_, _, h₀ 1, h₀ 2, ?_, ?_⟩
      · simpa only [hz, zero_add] using hsum
      · simpa only [hz, zero_smul, zero_add] using hx
    · refine ⟨2, ?_⟩
      rw [hedge, hrot2]
      refine ⟨_, _, h₀ 2, h₀ 0, ?_, ?_⟩
      · rw [add_comm]
        simpa only [hz, add_zero] using hsum
      · rw [add_comm]
        simpa only [hz, zero_smul, add_zero] using hx
    · refine ⟨0, ?_⟩
      rw [hedge, hrot0]
      refine ⟨_, _, h₀ 0, h₀ 1, ?_, ?_⟩
      · simpa only [hz, add_zero] using hsum
      · simpa only [hz, zero_smul, add_zero] using hx
  · rintro ⟨i, hi⟩
    rw [hedge, segment_eq_image_lineMap] at hi
    obtain ⟨t, ht, rfl⟩ := hi
    have hc (j : Fin 3) :
        b.coord j (AffineMap.lineMap (b i) (b (finRotate 3 i)) t) =
          (1 - t) * (if j = i then 1 else 0) +
            t * (if j = finRotate 3 i then 1 else 0) := by
      rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_module,
        b.coord_apply, b.coord_apply, smul_eq_mul, smul_eq_mul]
    refine ⟨fun j => ?_, ?_⟩
    · rw [hc]
      have ht' : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
      split_ifs <;> simp [ht.1, ht']
    · have hz : b.coord (finRotate 3 (finRotate 3 i))
          (AffineMap.lineMap (b i) (b (finRotate 3 i)) t) = 0 := by
        rw [hc]
        have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by omega
        rcases hi' with rfl | rfl | rfl <;> simp [hrot0, hrot1, hrot2]
      exact fun hp => (ne_of_gt (hp _)) hz

theorem triangle_region_eq_convexHull (T : PlaneTiling) (i : T.Cell)
    (h : (T.tile i).sideCount = 3) :
    (T.tile i).region = convexHull ℝ (range (T.tile i).polygon) := by
  apply region_eq_convexHull_of_frontier_eq
  generalize ht : T.tile i = t at h ⊢
  obtain ⟨n, hn, p, hd, hg, region, disk, reg, front⟩ := t
  change n = 3 at h
  subst n
  apply triangle_frontier_convexHull
  have hpoints : p.vertices = ![p 0, p 1, p 2] := by
    funext j
    fin_cases j <;> rfl
  change AffineIndependent ℝ p.vertices
  rw [hpoints]
  rw [affineIndependent_iff_not_collinear_set]
  have hrot0 : finRotate 3 (0 : Fin 3) = 1 := by decide
  have hrot1 : finRotate 3 (1 : Fin 3) = 2 := by decide
  simpa only [hrot0, hrot1, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two] using hg 0

theorem regularGrid_sideCount {T : PlaneTiling} {n : ℕ} (hn : 0 < n)
    (h : T.regularGrid n) (i : T.Cell) : (T.tile i).sideCount = n := by
  classical
  obtain ⟨_, radius, hr, htile⟩ := h
  obtain ⟨c, s, hs, hvertices⟩ := htile i
  have hs0 : s ≠ 0 := by
    intro hzero
    simp [hzero] at hs
    linarith
  have h₁ : Function.Injective (fun j => Complex.mk ((T.tile i).polygon j).1
      ((T.tile i).polygon j).2) :=
    Complex.equivRealProd.symm.injective.comp (T.tile i).distinctCorners
  have h₂ : Function.Injective (fun z : ℂ => c + s * z) := fun _ _ h =>
    mul_left_cancel₀ hs0 (add_left_cancel h)
  have hroots : {z : ℂ | z ^ n = 1} = ↑(Polynomial.nthRootsFinset n (1 : ℂ)) := by
    ext z
    exact (Polynomial.mem_nthRootsFinset hn (1 : ℂ)).symm
  have hcard := congrArg Set.ncard hvertices
  rw [ncard_range_of_injective h₁, Nat.card_fin, ncard_image_of_injective _ h₂,
    hroots, ncard_coe_finset, (Complex.isPrimitiveRoot_exp n hn.ne').card_nthRootsFinset] at hcard
  exact hcard

theorem regularGrid_three_region_eq_convexHull {T : PlaneTiling} (h : T.regularGrid 3)
    (i : T.Cell) : (T.tile i).region = convexHull ℝ (range (T.tile i).polygon) :=
  triangle_region_eq_convexHull T i (regularGrid_sideCount (by decide) h i)

noncomputable def complexSimilarity (c s : ℂ) (hs : s ≠ 0) : ℂ ≃ᵃ[ℝ] Plane :=
  ((Units.mulLeftLinearEquiv ℝ ℂ (Units.mk0 s hs)).toAffineEquiv.trans
    (AffineEquiv.constVAdd ℝ ℂ c)).trans Complex.equivRealProdLm.toAffineEquiv

theorem complexSimilarity_apply (c s : ℂ) (hs : s ≠ 0) (z : ℂ) :
    complexSimilarity c s hs z = Complex.equivRealProd (c + s * z) := rfl

theorem complexSimilarity_dist (c s : ℂ) (hs : s ≠ 0) (z w : ℂ) :
    dist (complexSimilarity c s hs z) (complexSimilarity c s hs w) ≤ ‖s‖ * dist z w ∧
    ‖s‖ * dist z w ≤ 2 * dist (complexSimilarity c s hs z) (complexSimilarity c s hs w) := by
  have hsub : (c + s * z) - (c + s * w) = s * (z - w) := by ring
  have hd : dist (complexSimilarity c s hs z) (complexSimilarity c s hs w) =
      max |(s * (z - w)).re| |(s * (z - w)).im| := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    change max |(c + s * z).re - (c + s * w).re| |(c + s * z).im - (c + s * w).im| = _
    rw [← Complex.sub_re, ← Complex.sub_im, hsub]
  rw [hd, dist_eq_norm, ← norm_mul]
  refine ⟨max_le (Complex.abs_re_le_norm _) (Complex.abs_im_le_norm _), ?_⟩
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  exact (add_le_add (le_max_left _ _) (le_max_right _ _)).trans_eq (two_mul _).symm

noncomputable def cartesianSimilarity (c s : ℂ) (hs : s ≠ 0) : Plane ≃ᵃ[ℝ] Plane :=
  Complex.equivRealProdLm.symm.toAffineEquiv.trans (complexSimilarity c s hs)

theorem cartesianSimilarity_apply (c s : ℂ) (hs : s ≠ 0) (p : Plane) :
    cartesianSimilarity c s hs p = Complex.equivRealProd (c + s * Complex.equivRealProd.symm p) := rfl

theorem cartesianSimilarity_dist (c s : ℂ) (hs : s ≠ 0) (x y : Plane) :
    dist (cartesianSimilarity c s hs x) (cartesianSimilarity c s hs y) ≤ 2 * ‖s‖ * dist x y ∧
    ‖s‖ * dist x y ≤ 2 * dist (cartesianSimilarity c s hs x) (cartesianSimilarity c s hs y) := by
  let u := Complex.equivRealProd.symm x
  let v := Complex.equivRealProd.symm y
  have hid : dist x y ≤ dist u v ∧ dist u v ≤ 2 * dist x y := by
    simpa only [u, v, complexSimilarity_apply, norm_one, one_mul, zero_add, Equiv.apply_symm_apply]
      using complexSimilarity_dist 0 1 one_ne_zero u v
  have h := complexSimilarity_dist c s hs u v
  refine ⟨?_, (mul_le_mul_of_nonneg_left hid.1 (norm_nonneg s)).trans h.2⟩
  calc
    _ ≤ ‖s‖ * dist u v := h.1
    _ ≤ ‖s‖ * (2 * dist x y) := mul_le_mul_of_nonneg_left hid.2 (norm_nonneg s)
    _ = 2 * ‖s‖ * dist x y := by ring

theorem normSq_cartesian_sub (x y : Plane) :
    Complex.normSq (Complex.equivRealProd.symm x - Complex.equivRealProd.symm y) =
      planeDistSq x y := by
  change (x.1 - y.1) * (x.1 - y.1) + (x.2 - y.2) * (x.2 - y.2) = _
  unfold planeDistSq
  ring

theorem regularGrid_uniformTileBounds_of_convexHull {T : PlaneTiling} {n : ℕ} (hn : 0 < n)
    (h : T.regularGrid n)
    (hregion : ∀ i, (T.tile i).region = convexHull ℝ (range (T.tile i).polygon)) :
    Nonempty (UniformTileBounds T) := by
  classical
  obtain ⟨_, radius, hr, htiles⟩ := h
  choose center scale hscale hvertices using htiles
  have hscale₀ (i : T.Cell) : scale i ≠ 0 := by
    intro hzero
    have h := hscale i
    rw [hzero, norm_zero] at h
    exact hr.ne' h.symm
  let A (i : T.Cell) := complexSimilarity (center i) (scale i) (hscale₀ i)
  let e (i : T.Cell) : ℂ ≃ₜ Plane := (A i).toContinuousAffineEquiv.toHomeomorph
  let roots : Set ℂ := {z | z ^ n = 1}
  let P := convexHull ℝ roots
  have himage (i : T.Cell) : (T.tile i).region = e i '' P := by
    rw [hregion]
    change convexHull ℝ (range (T.tile i).polygon) = (A i).toAffineMap '' convexHull ℝ roots
    rw [(A i).toAffineMap.image_convexHull]
    congr 1
    have hh := congrArg (fun s : Set ℂ => Complex.equivRealProd '' s) (hvertices i)
    rw [← Set.range_comp, Set.image_image] at hh
    exact hh
  have hint (i : T.Cell) : _root_.interior (T.tile i).region = e i '' _root_.interior P := by
    rw [himage, (e i).image_interior]
  obtain ⟨i₀, _⟩ := Set.mem_iUnion.1 (show (0 : Plane) ∈ ⋃ i, (T.tile i).region from
    T.covers.symm ▸ mem_univ _)
  have hnonempty : (_root_.interior (T.tile i₀).region).Nonempty := by
    rw [← closure_nonempty_iff, (T.tile i₀).regularRegion]
    exact tile_region_nonempty (T.tile i₀)
  rw [hint, image_nonempty] at hnonempty
  obtain ⟨p, hp⟩ := hnonempty
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp
    (show p ∈ _root_.interior (_root_.interior P) from by rwa [interior_interior]))
  have hPbounded : Bornology.IsBounded P := by
    refine Metric.isBounded_closedBall.subset (convexHull_min ?_ (convex_closedBall (0 : ℂ) 1))
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_eq_one_of_pow_eq_one hz hn.ne']
  obtain ⟨R, hR, hP⟩ := hPbounded.subset_closedBall_lt 0 p
  have hmetric (i : T.Cell) (z w : ℂ) :
      dist (e i z) (e i w) ≤ radius * dist z w ∧
      radius * dist z w ≤ 2 * dist (e i z) (e i w) := by
    change dist (A i z) (A i w) ≤ radius * dist z w ∧
      radius * dist z w ≤ 2 * dist (A i z) (A i w)
    simpa only [hscale i] using complexSimilarity_dist (center i) (scale i) (hscale₀ i) z w
  refine ⟨{
    innerRadius := radius * δ / 2
    outerRadius := radius * R
    inner_pos := by positivity
    outer_pos := mul_pos hr hR
    center := fun i => e i p
    inner_subset := ?_
    subset_outer := ?_ }⟩
  · intro i x hx
    obtain ⟨z, rfl⟩ := (e i).surjective x
    rw [hint]
    refine ⟨z, hball ?_, rfl⟩
    rw [Metric.mem_ball] at hx ⊢
    have hd := (hmetric i z p).2
    exact (mul_lt_mul_iff_right₀ hr).mp (by nlinarith)
  · intro i x hx
    rw [himage] at hx
    obtain ⟨z, hz, rfl⟩ := hx
    exact (hmetric i z p).1.trans (mul_le_mul_of_nonneg_left (hP hz) hr.le)

theorem regularGrid_three_uniformTileBounds {T : PlaneTiling} (h : T.regularGrid 3) :
    Nonempty (UniformTileBounds T) :=
  regularGrid_uniformTileBounds_of_convexHull (by decide) h (regularGrid_three_region_eq_convexHull h)

theorem extremePoints_segment_pair {a b : Plane} (hab : a ≠ b) :
    (segment ℝ a b).extremePoints ℝ = ({a, b} : Set Plane) := by
  have hleft (x y : Plane) (hne : x ≠ y) : x ∈ (segment ℝ x y).extremePoints ℝ := by
    refine mem_extremePoints_iff_forall_segment.mpr ⟨left_mem_segment ℝ x y, ?_⟩
    simp only [segment_eq_image_lineMap]
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ ⟨t, ht, hx⟩
    have hzero : AffineMap.lineMap u v t = 0 := by
      apply AffineMap.lineMap_injective ℝ hne
      rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_zero]
      exact hx
    by_cases hu₀ : u = 0
    · exact Or.inl (by simp [hu₀])
    by_cases hv₀ : v = 0
    · exact Or.inr (by simp [hv₀])
    have hu' := lt_of_le_of_ne hu.1 (Ne.symm hu₀)
    have hv' := lt_of_le_of_ne hv.1 (Ne.symm hv₀)
    exfalso
    rw [AffineMap.lineMap_apply_module, smul_eq_mul, smul_eq_mul] at hzero
    rcases eq_or_lt_of_le ht.2 with ht₁ | ht₁
    · simp [ht₁, hv₀] at hzero
    · nlinarith [mul_pos (sub_pos.mpr ht₁) hu', mul_nonneg ht.1 hv'.le]
  apply Subset.antisymm
  · rw [← convexHull_pair]
    exact extremePoints_convexHull_subset
  · rw [insert_subset_iff, singleton_subset_iff]
    refine ⟨hleft a b hab, ?_⟩
    rw [segment_symm]
    exact hleft b a hab.symm

theorem tile_eq_of_mem_interior_mem {T : PlaneTiling} {i j : T.Cell} {p : Plane}
    (hi : p ∈ _root_.interior (T.tile i).region) (hj : p ∈ (T.tile j).region) : i = j := by
  by_contra hne
  rw [← (T.tile j).regularRegion] at hj
  obtain ⟨q, hq⟩ := mem_closure_iff_nhds.mp hj _
    (isOpen_interior.mem_nhds hi)
  exact (Set.disjoint_left.mp (T.disjointInteriors hne)) hq.1 hq.2

theorem segment_endpoints {a b x y : Plane} (hab : a ≠ b) (hxy : x ≠ y)
    (h : segment ℝ a b = segment ℝ x y) : (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  have he : ({x, y} : Set Plane) = {a, b} := by
    rw [← extremePoints_segment_pair hxy, ← extremePoints_segment_pair hab, h]
  have hx : x = a ∨ x = b := by
    have : x ∈ ({a, b} : Set Plane) := he ▸ (by simp : x ∈ ({x, y} : Set Plane))
    simpa only [mem_insert_iff, mem_singleton_iff] using this
  have hy : y = a ∨ y = b := by
    have : y ∈ ({a, b} : Set Plane) := he ▸ (by simp : y ∈ ({x, y} : Set Plane))
    simpa only [mem_insert_iff, mem_singleton_iff] using this
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> grind

end MO407222
end MO407222_Regular
section MO407222_TriangleGrid

open Set OMA.S_mo_407222

namespace MO407222

private theorem normSq_planeDiff (x y : Plane) :
    Complex.normSq (Complex.equivRealProdLm.symm x - Complex.equivRealProdLm.symm y) =
      planeDistSq x y := normSq_cartesian_sub x y

private theorem normSq_sub_cubeRoots {u v : ℂ} (hu : u ^ 3 = 1) (hv : v ^ 3 = 1)
    (hne : u ≠ v) : Complex.normSq (u - v) = 3 := by
  have hv₀ : v ≠ 0 := by
    intro h
    simp [h] at hv
  let w := u / v
  have hw : w ^ 3 = 1 := by simp [w, div_pow, hu, hv]
  have hw₀ : w ≠ 0 := by
    intro h
    simp [h] at hw
  have hw₁ : w ≠ 1 := fun h => hne ((div_eq_iff hv₀).mp h |>.trans (one_mul _))
  have hsum : w ^ 2 + w + 1 = 0 := by
    have hm : (w - 1) * (w ^ 2 + w + 1) = 0 := by linear_combination hw
    exact (mul_eq_zero.mp hm).resolve_left (sub_ne_zero.mpr hw₁)
  have hconj : starRingEnd ℂ w = w ^ 2 := by
    rw [← Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one hw (by decide))]
    apply mul_left_cancel₀ hw₀
    rw [mul_inv_cancel₀ hw₀, ← pow_succ', hw]
  have hre : (w + starRingEnd ℂ w + 1).re = 0 := by
    rw [hconj, add_comm w, hsum, Complex.zero_re]
  simp only [Complex.add_re, Complex.conj_re, Complex.one_re] at hre
  have hnorm : Complex.normSq (w - 1) = 3 := by
    rw [Complex.normSq_sub, Complex.normSq_eq_norm_sq w,
      Complex.norm_eq_one_of_pow_eq_one hw (by decide)]
    simp only [map_one, mul_one]
    linarith
  rw [show u - v = (w - 1) * v by
    rw [sub_mul, one_mul, div_mul_cancel₀ u hv₀]]
  rw [Complex.normSq_mul, hnorm, Complex.normSq_eq_norm_sq,
    Complex.norm_eq_one_of_pow_eq_one hv (by decide)]
  norm_num

theorem regularGrid_three_equidistant {T : PlaneTiling} (h : T.regularGrid 3) :
    ∃ d : ℝ, 0 < d ∧ ∀ (i : T.Cell) (a b : Fin (T.tile i).sideCount), a ≠ b →
      planeDistSq ((T.tile i).polygon a) ((T.tile i).polygon b) = d := by
  obtain ⟨_, r, hr, htiles⟩ := h
  refine ⟨3 * r ^ 2, by positivity, ?_⟩
  intro i a b hab
  obtain ⟨c, s, hs, hvs⟩ := htiles i
  obtain ⟨u, hu, hua⟩ := hvs ▸ mem_range_self a
  obtain ⟨v, hv, hvb⟩ := hvs ▸ mem_range_self b
  have huv : u ≠ v := by
    intro e
    have hvv := hua.symm.trans ((congrArg (fun z : ℂ => c + s * z) e).trans hvb)
    exact hab ((T.tile i).distinctCorners (Complex.equivRealProd.symm.injective hvv))
  change u ^ 3 = 1 at hu
  change v ^ 3 = 1 at hv
  change c + s * u = Complex.equivRealProdLm.symm ((T.tile i).polygon a) at hua
  change c + s * v = Complex.equivRealProdLm.symm ((T.tile i).polygon b) at hvb
  calc
    planeDistSq ((T.tile i).polygon a) ((T.tile i).polygon b) =
        Complex.normSq
          (Complex.equivRealProdLm.symm ((T.tile i).polygon a) -
            Complex.equivRealProdLm.symm ((T.tile i).polygon b)) := (normSq_planeDiff _ _).symm
    _ = Complex.normSq (s * (u - v)) := by
      rw [← hua, ← hvb]
      congr 1
      ring
    _ = 3 * r ^ 2 := by
      rw [Complex.normSq_mul, normSq_sub_cubeRoots hu hv huv, Complex.normSq_eq_norm_sq, hs, mul_comm]

private theorem tip_eq_or_eq_halfTurn {a b p q : Plane} (hab : a ≠ b)
    (hp₁ : planeDistSq p a = planeDistSq b a)
    (hp₂ : planeDistSq p b = planeDistSq b a)
    (hq₁ : planeDistSq q a = planeDistSq b a)
    (hq₂ : planeDistSq q b = planeDistSq b a) : q = p ∨ q = a + b - p := by
  let f := Complex.equivRealProdLm.symm
  have hd (x y : Plane) : Complex.normSq (f x - f y) = planeDistSq x y :=
    normSq_planeDiff x y
  let d := f b - f a
  have hd₀ : d ≠ 0 := sub_ne_zero.mpr (f.injective.ne hab.symm)
  have hds : Complex.normSq d ≠ 0 := fun h => hd₀ (Complex.normSq_eq_zero.mp h)
  let x := (f p - f a) / d
  let y := (f q - f a) / d
  have hscale (z : Plane) : ((f z - f a) / d - 1) * d = f z - f b := by
    rw [sub_mul, div_mul_cancel₀ _ hd₀, one_mul]
    dsimp [d]
    abel
  have hn₁ (z : Plane) (hz : planeDistSq z a = planeDistSq b a) :
      Complex.normSq ((f z - f a) / d) = 1 := by
    rw [Complex.normSq_div, hd, show Complex.normSq d = planeDistSq b a from hd b a, ← hz]
    exact div_self (hz.symm ▸ (show planeDistSq b a ≠ 0 from (hd b a) ▸ hds))
  have hn₂ (z : Plane) (hz : planeDistSq z b = planeDistSq b a) :
      Complex.normSq ((f z - f a) / d - 1) = 1 := by
    apply mul_right_cancel₀ hds
    rw [← Complex.normSq_mul, hscale, hd, one_mul, hz, ← hd b a]
  have hre (z : ℂ) (h₁ : Complex.normSq z = 1) (h₂ : Complex.normSq (z - 1) = 1) :
      z.re = 1 / 2 := by
    rw [Complex.normSq_sub, h₁] at h₂
    simp only [map_one, mul_one] at h₂
    linarith
  have hx := hre x (hn₁ p hp₁) (hn₂ p hp₂)
  have hy := hre y (hn₁ q hq₁) (hn₂ q hq₂)
  have him : y.im ^ 2 = x.im ^ 2 := by
    have hxn := hn₁ p hp₁
    have hyn := hn₁ q hq₁
    change Complex.normSq x = 1 at hxn
    change Complex.normSq y = 1 at hyn
    rw [Complex.normSq_apply, hx] at hxn
    rw [Complex.normSq_apply, hy] at hyn
    nlinarith
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ him with hsame | hneg
  · left
    apply f.injective
    have he : y = x := Complex.ext (hy.trans hx.symm) hsame
    change (f q - f a) / d = (f p - f a) / d at he
    have hm := congrArg (fun z : ℂ => z * d) he
    change (f q - f a) / d * d = (f p - f a) / d * d at hm
    rw [div_mul_cancel₀ _ hd₀, div_mul_cancel₀ _ hd₀] at hm
    exact sub_left_inj.mp hm
  · right
    apply f.injective
    have he : y = 1 - x := Complex.ext (by simp only [Complex.sub_re, Complex.one_re, hx, hy]; norm_num)
      (by simp only [Complex.sub_im, Complex.one_im, zero_sub, hneg])
    have hm := congrArg (fun z : ℂ => z * d) he
    change (f q - f a) / d * d = (1 - (f p - f a) / d) * d at hm
    rw [div_mul_cancel₀ _ hd₀, sub_mul, one_mul, div_mul_cancel₀ _ hd₀] at hm
    rw [map_sub, map_add]
    dsimp [d] at hm
    linear_combination hm

private theorem triangle_edge_data (t : Tile) (ht : t.sideCount = 3)
    (a : Fin t.sideCount) :
    let b := finRotate t.sideCount a
    let c := finRotate t.sideCount b
    a ≠ b ∧ c ≠ a ∧ c ≠ b ∧
      range t.polygon = insert (t.polygon c) {t.polygon a, t.polygon b} := by
  obtain ⟨n, hn, p, hd, hg, region, disk, reg, front⟩ := t
  change n = 3 at ht
  subst n
  let b := finRotate 3 a
  let c := finRotate 3 b
  have hne : ∀ i : Fin 3, i ≠ finRotate 3 i ∧
      finRotate 3 (finRotate 3 i) ≠ i ∧ finRotate 3 (finRotate 3 i) ≠ finRotate 3 i := by decide
  refine ⟨(hne a).1, (hne a).2.1, (hne a).2.2, ?_⟩
  have hidx : ∀ i j : Fin 3, j = i ∨ j = finRotate 3 i ∨ j = finRotate 3 (finRotate 3 i) := by
    decide
  change range p = insert (p c) {p a, p b}
  ext x
  simp only [mem_range, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨j, rfl⟩
    rcases hidx a j with h | h | h
    · exact Or.inr (Or.inl (congrArg p h))
    · exact Or.inr (Or.inr (congrArg p h))
    · exact Or.inl (congrArg p h)
  · rintro (rfl | rfl | rfl)
    exacts [⟨c, rfl⟩, ⟨a, rfl⟩, ⟨b, rfl⟩]

noncomputable def halfTurn (a b : Plane) : Plane ≃ᵃ[ℝ] Plane :=
  AffineEquiv.pointReflection ℝ ((1 / 2 : ℝ) • (a + b))

theorem halfTurn_apply (a b x : Plane) : halfTurn a b x = a + b - x := by
  rw [halfTurn, AffineEquiv.pointReflection_apply]
  change (1 / 2 : ℝ) • (a + b) - x + (1 / 2 : ℝ) • (a + b) = _
  rw [sub_add_eq_add_sub, ← add_smul]
  norm_num

theorem regularGrid_three_across_edge {T : PlaneTiling} (h : T.regularGrid 3)
    (i : T.Cell) (a : Fin (T.tile i).sideCount) :
    let A := (T.tile i).polygon a
    let B := (T.tile i).polygon (finRotate _ a)
    ∃ j : T.Cell, j ≠ i ∧
      range (T.tile j).polygon = halfTurn A B '' range (T.tile i).polygon ∧
      (T.tile j).region = halfTurn A B '' (T.tile i).region := by
  obtain ⟨j, x, hji, hedge⟩ := h.1 i a
  have hi := regularGrid_sideCount (by decide) h i
  have hj := regularGrid_sideCount (by decide) h j
  let b := finRotate (T.tile i).sideCount a
  let c := finRotate (T.tile i).sideCount b
  let y := finRotate (T.tile j).sideCount x
  let z := finRotate (T.tile j).sideCount y
  let A := (T.tile i).polygon a
  let B := (T.tile i).polygon b
  let P := (T.tile i).polygon c
  let X := (T.tile j).polygon x
  let Y := (T.tile j).polygon y
  let Q := (T.tile j).polygon z
  obtain ⟨hab, hca, hcb, hv₁⟩ := triangle_edge_data (T.tile i) hi a
  obtain ⟨hxy, hzx, hzy, hv₂⟩ := triangle_edge_data (T.tile j) hj x
  change range (T.tile i).polygon = insert P {A, B} at hv₁
  change range (T.tile j).polygon = insert Q {X, Y} at hv₂
  have hAB : A ≠ B := (T.tile i).distinctCorners.ne hab
  have hXY : X ≠ Y := (T.tile j).distinctCorners.ne hxy
  have hsegment : segment ℝ A B = segment ℝ X Y := by
    simpa only [Polygon.edgeSet, affineSegment_eq_segment] using hedge
  have hpair : ({X, Y} : Set Plane) = {A, B} := by
    rw [← extremePoints_segment_pair hXY, ← extremePoints_segment_pair hAB, hsegment]
  obtain ⟨d, _, hdist⟩ := regularGrid_three_equidistant h
  have hbase : planeDistSq B A = d := hdist i b a hab.symm
  have hdistQ (U : Plane) (hU : U ∈ ({A, B} : Set Plane)) : planeDistSq Q U = d := by
    rw [← hpair, mem_insert_iff, mem_singleton_iff] at hU
    rcases hU with rfl | rfl
    · exact hdist j z x hzx
    · exact hdist j z y hzy
  have htip := tip_eq_or_eq_halfTurn hAB
    ((hdist i c a hca).trans hbase.symm) ((hdist i c b hcb).trans hbase.symm)
    ((hdistQ A (by simp)).trans hbase.symm) ((hdistQ B (by simp)).trans hbase.symm)
  have htip' : Q = A + B - P := by
    rcases htip with hsame | hturn
    · exfalso
      apply hji
      apply region_injective T
      change (T.tile j).region = (T.tile i).region
      change Q = P at hsame
      rw [regularGrid_three_region_eq_convexHull h j, regularGrid_three_region_eq_convexHull h i,
        hv₂, hv₁, hpair, hsame]
    · exact hturn
  have hreflect : range (T.tile j).polygon = halfTurn A B '' range (T.tile i).polygon := by
    rw [hv₂, hv₁, hpair, image_insert_eq, image_pair]
    have hA : halfTurn A B A = B := by rw [halfTurn_apply]; abel
    have hB : halfTurn A B B = A := by rw [halfTurn_apply]; abel
    rw [hA, hB, halfTurn_apply, htip', pair_comm]
  refine ⟨j, hji, hreflect, ?_⟩
  rw [regularGrid_three_region_eq_convexHull h j, regularGrid_three_region_eq_convexHull h i]
  change convexHull ℝ (range (T.tile j).polygon) =
    (halfTurn A B).toAffineMap '' convexHull ℝ (range (T.tile i).polygon)
  exact (congrArg (convexHull ℝ) hreflect).trans
    ((halfTurn A B).toAffineMap.image_convexHull _).symm

private theorem triangle_edge_indices (t : Tile) (hn : t.sideCount = 3)
    {a b : Fin t.sideCount} (hab : a ≠ b) :
    finRotate t.sideCount a = b ∨ finRotate t.sideCount b = a := by
  obtain ⟨n, hn', p, hd, hg, region, disk, reg, front⟩ := t
  change n = 3 at hn
  subst n
  exact (by decide : ∀ a b : Fin 3, a ≠ b → finRotate 3 a = b ∨ finRotate 3 b = a) a b hab

private def HasVertexSet (T : PlaneTiling) (S : Set Plane) : Prop :=
  ∃ i, range (T.tile i).polygon = S

private theorem hasVertexSet_halfTurn {T : PlaneTiling} (h : T.regularGrid 3) {S : Set Plane}
    (hS : HasVertexSet T S) {a b : Plane} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) :
    HasVertexSet T (halfTurn a b '' S) := by
  obtain ⟨i, hi⟩ := hS
  rw [← hi] at ha hb ⊢
  obtain ⟨a', rfl⟩ := ha
  obtain ⟨b', rfl⟩ := hb
  have hne : a' ≠ b' := fun e => hab (congrArg (T.tile i).polygon e)
  rcases triangle_edge_indices (T.tile i) (regularGrid_sideCount (by decide) h i) hne with
    he | he
  · obtain ⟨j, _, hj, _⟩ := regularGrid_three_across_edge h i a'
    simp only [he] at hj
    exact ⟨j, hj⟩
  · obtain ⟨j, _, hj, _⟩ := regularGrid_three_across_edge h i b'
    simp only [he] at hj
    have hsym (x y : Plane) : (halfTurn x y : Plane → Plane) = halfTurn y x := by
      funext p
      simp only [halfTurn_apply, add_comm x y]
    exact ⟨j, (congrArg (fun f : Plane → Plane => f '' range (T.tile i).polygon)
      (hsym _ _)) ▸ hj⟩

private def translateVertices (v : Plane) (S : Set Plane) : Set Plane :=
  (fun p => v + p) '' S

@[simp] private theorem translateVertices_zero (S : Set Plane) :
    translateVertices 0 S = S := by
  simp [translateVertices]

private theorem translateVertices_add (v w : Plane) (S : Set Plane) :
    translateVertices (v + w) S = translateVertices v (translateVertices w S) := by
  simp only [translateVertices, image_image, add_assoc]

private theorem hasVertexSet_sub_of_three {T : PlaneTiling} (h : T.regularGrid 3) {S : Set Plane}
    (hS : HasVertexSet T S) {a b c : Plane} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hab : a ≠ b) (hac : a ≠ c) : HasVertexSet T (translateVertices (b - c) S) := by
  let f := halfTurn a b
  have hfirst := hasVertexSet_halfTurn h hS ha hb hab
  have hsecond := hasVertexSet_halfTurn h hfirst (mem_image_of_mem f ha) (mem_image_of_mem f hc)
    (f.injective.ne hac)
  have himage : halfTurn (f a) (f c) '' (f '' S) = translateVertices (b - c) S := by
    rw [image_image, translateVertices]
    have heq (p : Plane) : halfTurn (f a) (f c) (f p) = b - c + p := by
      simp only [f, halfTurn_apply]
      abel
    simp only [heq]
  exact himage ▸ hsecond

private def vertexSetTranslationGroup (T : PlaneTiling) (S : Set Plane) : AddSubgroup Plane where
  carrier := { w | ∀ q, HasVertexSet T (translateVertices (w + q) S) ↔
    HasVertexSet T (translateVertices q S) }
  zero_mem' := by simp
  add_mem' {v w} hv hw q := by
    rw [add_assoc]
    exact (hv (w + q)).trans (hw q)
  neg_mem' {v} hv q := by
    have hh := (hv (-v + q)).symm
    simpa only [← add_assoc, add_neg_cancel, zero_add] using hh

private theorem sub_mem_vertexSetTranslationGroup {T : PlaneTiling} (h : T.regularGrid 3)
    {S : Set Plane} {a b c : Plane} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hab : a ≠ b) (hac : a ≠ c) : b - c ∈ vertexSetTranslationGroup T S := by
  have hstep (q : Plane) (hq : HasVertexSet T (translateVertices q S)) :
      HasVertexSet T (translateVertices ((b - c) + q) S) := by
    have hh := hasVertexSet_sub_of_three h hq
      (mem_image_of_mem (q + ·) ha) (mem_image_of_mem (q + ·) hb) (mem_image_of_mem (q + ·) hc)
      (fun e => hab (add_left_cancel e)) (fun e => hac (add_left_cancel e))
    rw [show q + b - (q + c) = b - c by abel] at hh
    rwa [translateVertices_add]
  have hback (q : Plane) (hq : HasVertexSet T (translateVertices q S)) :
      HasVertexSet T (translateVertices ((c - b) + q) S) := by
    have hh := hasVertexSet_sub_of_three h hq
      (mem_image_of_mem (q + ·) ha) (mem_image_of_mem (q + ·) hc) (mem_image_of_mem (q + ·) hb)
      (fun e => hac (add_left_cancel e)) (fun e => hab (add_left_cancel e))
    rw [show q + c - (q + b) = c - b by abel] at hh
    rwa [translateVertices_add]
  intro q
  refine ⟨fun hq => ?_, hstep q⟩
  have hh := hback ((b - c) + q) hq
  rwa [show (c - b) + ((b - c) + q) = q by abel] at hh

private theorem triangle_coordinates {a b c : Plane} (hind : AffineIndependent ℝ ![a, b, c])
    (x : Plane) : ∃ s t : ℝ, x = a + s • (b - a) + t • (c - a) := by
  let B : AffineBasis (Fin 3) ℝ Plane :=
    ⟨![a, b, c], hind, hind.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr
      (by simp [Module.finrank_prod])⟩
  let s := B.coord 1 x
  let t := B.coord 2 x
  have hsum := B.sum_coord_apply_eq_one x
  have hrep := B.linear_combination_coord_eq_self x
  rw [Fin.sum_univ_three] at hsum hrep
  change B.coord 0 x + s + t = 1 at hsum
  change B.coord 0 x • a + s • b + t • c = x at hrep
  have ha : a = B.coord 0 x • a + (s • a + t • a) := by
    rw [← add_smul, ← add_smul, ← add_assoc, hsum, one_smul]
  have ha' : a - (s • a + t • a) = B.coord 0 x • a := sub_eq_of_eq_add ha
  refine ⟨s, t, ?_⟩
  calc
    x = B.coord 0 x • a + s • b + t • c := hrep.symm
    _ = (a - (s • a + t • a)) + s • b + t • c := by rw [ha']
    _ = a + s • (b - a) + t • (c - a) := by rw [smul_sub, smul_sub]; abel

private theorem combination_mem_triangle (a b c : Plane) (r s t : ℝ)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : 0 ≤ t) (h : r + s + t = 1) :
    r • a + s • b + t • c ∈ convexHull ℝ ({a, b, c} : Set Plane) := by
  refine mem_convexHull_of_exists_fintype ![r, s, t] ![a, b, c] ?_ ?_ ?_ ?_
  · intro i
    fin_cases i <;> assumption
  · rw [Fin.sum_univ_three]
    exact h
  · intro i
    fin_cases i <;> simp
  · simp [Fin.sum_univ_three]

private theorem mem_triangle_mesh {a b c : Plane} (hind : AffineIndependent ℝ ![a, b, c])
    (x : Plane) :
    ∃ m n : ℤ, let v := m • (b - a) + n • (c - a)
      x ∈ convexHull ℝ (translateVertices v {a, b, c}) ∨
      x ∈ convexHull ℝ (translateVertices v {b + c - a, b, c}) := by
  obtain ⟨s, t, hx⟩ := triangle_coordinates hind x
  let v := ⌊s⌋ • (b - a) + ⌊t⌋ • (c - a)
  let α := Int.fract s
  let β := Int.fract t
  have hα : 0 ≤ α := Int.fract_nonneg s
  have hβ : 0 ≤ β := Int.fract_nonneg t
  have hα' : α ≤ 1 := (Int.fract_lt_one s).le
  have hβ' : β ≤ 1 := (Int.fract_lt_one t).le
  have hx' : x = (v + a) + α • (b - a) + β • (c - a) := by
    conv_lhs => rw [hx]
    change a + s • (b - a) + t • (c - a) =
      (⌊s⌋ • (b - a) + ⌊t⌋ • (c - a) + a) +
        (s - (⌊s⌋ : ℝ)) • (b - a) + (t - (⌊t⌋ : ℝ)) • (c - a)
    rw [← Int.cast_smul_eq_zsmul ℝ ⌊s⌋ (b - a), ← Int.cast_smul_eq_zsmul ℝ ⌊t⌋ (c - a)]
    module
  refine ⟨⌊s⌋, ⌊t⌋, ?_⟩
  change x ∈ convexHull ℝ (translateVertices v {a, b, c}) ∨
    x ∈ convexHull ℝ (translateVertices v {b + c - a, b, c})
  simp only [translateVertices, image_insert_eq, image_singleton]
  by_cases h : α + β ≤ 1
  · left
    have hcomb : x = (1 - α - β) • (v + a) + α • (v + b) + β • (v + c) := by
      conv_lhs => rw [hx']
      module
    rw [hcomb]
    exact combination_mem_triangle (v + a) (v + b) (v + c) (1 - α - β) α β
      (by linarith) hα hβ (by ring)
  · right
    have hcomb : x = (α + β - 1) • (v + (b + c - a)) +
        (1 - β) • (v + b) + (1 - α) • (v + c) := by
      conv_lhs => rw [hx']
      module
    rw [hcomb]
    exact combination_mem_triangle (v + (b + c - a)) (v + b) (v + c) (α + β - 1) (1 - β) (1 - α)
      (by linarith) (by linarith) (by linarith) (by ring)

theorem regularGrid_three_period_lattice {T : PlaneTiling} (h : T.regularGrid 3) :
    ∃ L : AddSubgroup Plane, (∀ v ∈ L, IsPeriod T v) ∧
      ∃ R : ℝ, ∀ p : Plane, ∃ v ∈ L, dist p v ≤ R := by
  obtain ⟨i, _⟩ := mem_iUnion.mp (show (0 : Plane) ∈ ⋃ i, (T.tile i).region from
    T.covers.symm ▸ mem_univ _)
  let ia : Fin (T.tile i).sideCount := ⟨0, by have := (T.tile i).atLeastThree; omega⟩
  let ib := finRotate _ ia
  let ic := finRotate _ ib
  let a := (T.tile i).polygon ia
  let b := (T.tile i).polygon ib
  let c := (T.tile i).polygon ic
  let d := b + c - a
  let S₀ : Set Plane := {a, b, c}
  let S₁ : Set Plane := {d, b, c}
  let L := AddSubgroup.zmultiples (b - a) ⊔ AddSubgroup.zmultiples (c - a)
  have hind : AffineIndependent ℝ ![a, b, c] := by
    rw [affineIndependent_iff_not_collinear_set]
    exact (T.tile i).genuineCorners ia
  obtain ⟨hab', hca', hcb', hvers⟩ :=
    triangle_edge_data (T.tile i) (regularGrid_sideCount (by decide) h i) ia
  have hab : a ≠ b := (T.tile i).distinctCorners.ne hab'
  have hca : c ≠ a := (T.tile i).distinctCorners.ne hca'
  have hcb : c ≠ b := (T.tile i).distinctCorners.ne hcb'
  have hS₀ : HasVertexSet T S₀ := by
    refine ⟨i, ?_⟩
    change range (T.tile i).polygon = insert c {a, b} at hvers
    rw [hvers]
    ext p
    simp only [S₀, mem_insert_iff, mem_singleton_iff]
    tauto
  have hS₁ : HasVertexSet T S₁ := by
    have ht := hasVertexSet_halfTurn h hS₀
      (show b ∈ S₀ by simp [S₀]) (show c ∈ S₀ by simp [S₀]) hcb.symm
    have hturn : halfTurn b c '' S₀ = S₁ := by
      simp only [S₀, S₁, image_insert_eq, image_singleton, halfTurn_apply, d]
      rw [show b + c - b = c by abel, show b + c - c = b by abel, pair_comm]
    exact hturn ▸ ht
  have hdc : d - c = b - a := by dsimp [d]; abel
  have hdb : d - b = c - a := by dsimp [d]; abel
  have hbd : b ≠ d := fun e => hca (sub_eq_zero.mp (hdb.symm.trans (sub_eq_zero.mpr e.symm)))
  have hcd : c ≠ d := fun e => hab (sub_eq_zero.mp (hdc.symm.trans (sub_eq_zero.mpr e.symm))).symm
  have hL₀ : L ≤ vertexSetTranslationGroup T S₀ := by
    refine sup_le (AddSubgroup.zmultiples_le.mpr ?_) (AddSubgroup.zmultiples_le.mpr ?_)
    · exact sub_mem_vertexSetTranslationGroup h
        (show c ∈ S₀ by simp [S₀]) (show b ∈ S₀ by simp [S₀]) (show a ∈ S₀ by simp [S₀]) hcb hca
    · exact sub_mem_vertexSetTranslationGroup h
        (show b ∈ S₀ by simp [S₀]) (show c ∈ S₀ by simp [S₀]) (show a ∈ S₀ by simp [S₀]) hcb.symm hab.symm
  have hL₁ : L ≤ vertexSetTranslationGroup T S₁ := by
    refine sup_le (AddSubgroup.zmultiples_le.mpr ?_) (AddSubgroup.zmultiples_le.mpr ?_)
    · rw [← hdc]
      exact sub_mem_vertexSetTranslationGroup h
        (show b ∈ S₁ by simp [S₁]) (show d ∈ S₁ by simp [S₁]) (show c ∈ S₁ by simp [S₁]) hbd hcb.symm
    · rw [← hdb]
      exact sub_mem_vertexSetTranslationGroup h
        (show c ∈ S₁ by simp [S₁]) (show d ∈ S₁ by simp [S₁]) (show b ∈ S₁ by simp [S₁]) hcd hcb
  have hreal {S : Set Plane} (hS : HasVertexSet T S) (hL : L ≤ vertexSetTranslationGroup T S)
      {w : Plane} (hw : w ∈ L) : HasVertexSet T (translateVertices w S) := by
    have hp := hL hw
    change ∀ q, HasVertexSet T (translateVertices (w + q) S) ↔
      HasVertexSet T (translateVertices q S) at hp
    simpa only [add_zero, translateVertices_zero] using hp 0 |>.mpr (by simpa only [translateVertices_zero])
  have hmem (m n : ℤ) : m • (b - a) + n • (c - a) ∈ L :=
    AddSubgroup.add_mem_sup (AddSubgroup.mem_zmultiples_iff.mpr ⟨m, rfl⟩)
      (AddSubgroup.mem_zmultiples_iff.mpr ⟨n, rfl⟩)
  refine ⟨L, ?_, ‖b - a‖ + ‖c - a‖, ?_⟩
  · intro v hv j
    have hne : (_root_.interior (T.tile j).region).Nonempty := by
      rw [← closure_nonempty_iff, (T.tile j).regularRegion]
      exact tile_region_nonempty _
    obtain ⟨p, hp⟩ := hne
    obtain ⟨m, n, htri⟩ := mem_triangle_mesh hind p
    let w := m • (b - a) + n • (c - a)
    change p ∈ convexHull ℝ (translateVertices w S₀) ∨
      p ∈ convexHull ℝ (translateVertices w S₁) at htri
    have hcase : ∃ S : Set Plane, HasVertexSet T S ∧ L ≤ vertexSetTranslationGroup T S ∧
        p ∈ convexHull ℝ (translateVertices w S) := by
      rcases htri with h₀ | h₁
      · exact ⟨S₀, hS₀, hL₀, h₀⟩
      · exact ⟨S₁, hS₁, hL₁, h₁⟩
    obtain ⟨S, hS, hL, hpS⟩ := hcase
    obtain ⟨j', hj'⟩ := hreal hS hL (hmem m n)
    have hp' : p ∈ (T.tile j').region := by
      rwa [regularGrid_three_region_eq_convexHull h j', hj']
    have hjj' := tile_eq_of_mem_interior_mem hp hp'
    obtain ⟨k, hk⟩ := hreal hS hL (L.add_mem hv (hmem m n))
    refine ⟨k, ?_⟩
    rw [hjj', regularGrid_three_region_eq_convexHull h k, regularGrid_three_region_eq_convexHull h j',
      hk, hj', translateVertices_add]
    exact ((AffineEquiv.constVAdd ℝ Plane v).toAffineMap.image_convexHull _).symm
  · intro p
    obtain ⟨s, t, hp⟩ := triangle_coordinates hind (a + p)
    have hp' : p = s • (b - a) + t • (c - a) := by
      rw [add_assoc a] at hp
      exact add_left_cancel hp
    refine ⟨⌊s⌋ • (b - a) + ⌊t⌋ • (c - a), hmem _ _, ?_⟩
    have hfrac (x : ℝ) (u : Plane) : ‖Int.fract x • u‖ ≤ ‖u‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg x)]
      exact mul_le_of_le_one_left (norm_nonneg u) (Int.fract_lt_one x).le
    rw [dist_eq_norm, hp', ← Int.cast_smul_eq_zsmul ℝ ⌊s⌋ (b - a),
      ← Int.cast_smul_eq_zsmul ℝ ⌊t⌋ (c - a)]
    have heq : s • (b - a) + t • (c - a) -
          ((⌊s⌋ : ℝ) • (b - a) + (⌊t⌋ : ℝ) • (c - a)) =
        Int.fract s • (b - a) + Int.fract t • (c - a) := by
      unfold Int.fract
      module
    rw [heq]
    exact (norm_add_le _ _).trans (add_le_add (hfrac s _) (hfrac t _))

theorem regularGrid_three_hasMean {T : PlaneTiling} (h : T.regularGrid 3)
    (k : ℕ) (hk : 0 < k) (s : Sampling) : HasMean T s k (spatialAnswer T s k) := by
  obtain ⟨L, hper, hcov⟩ := regularGrid_three_period_lattice h
  obtain ⟨U⟩ := regularGrid_three_uniformTileBounds h
  exact hasMean_spatialAnswer_of_lattice T L hper hcov U k hk s

end MO407222
end MO407222_TriangleGrid
section MO407222_TileTopology

open Set OMA.S_mo_407222
open scoped Topology Affine

namespace MO407222

private theorem dense_compl_line {a b : Plane} (hab : a ≠ b) :
    Dense ((line[ℝ, a, b] : Set Plane)ᶜ) := by
  let L := line[ℝ, a, b]
  have hd : Module.finrank ℝ L.direction = 1 := by
    change Module.finrank ℝ (affineSpan ℝ ({a, b} : Set Plane)).direction = 1
    rw [direction_affineSpan, vectorSpan_pair, finrank_span_singleton (vsub_ne_zero.mpr hab)]
  have hi : _root_.interior (L : Set Plane) = ∅ := by
    rw [← not_nonempty_iff_eq_empty]
    intro h
    have htop : L = ⊤ := by
      have hle : affineSpan ℝ (_root_.interior (L : Set Plane)) ≤ L :=
        affineSpan_le.mpr interior_subset
      rw [isOpen_interior.affineSpan_eq_top h, top_le_iff] at hle
      exact hle
    rw [htop, AffineSubspace.direction_top, finrank_top, Module.finrank_prod] at hd
    norm_num at hd
  intro x
  change x ∈ closure (L : Set Plane)ᶜ
  rw [closure_compl, hi, compl_empty]
  exact mem_univ _

private theorem segment_avoids_puncture {p x z : Plane} (hx : x ≠ p)
    (hz : z ∉ line[ℝ, p, x]) : p ∉ segment ℝ x z := by
  intro hp
  rw [segment_eq_image_lineMap] at hp
  obtain ⟨t, _, rfl⟩ := hp
  have hline : line[ℝ, AffineMap.lineMap x z t, x] = line[ℝ, x, z] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne (AffineMap.lineMap_mem_affineSpan_pair _ _ _)
      (left_mem_affineSpan_pair ℝ _ _) hx.symm
  rw [hline] at hz
  exact hz (right_mem_affineSpan_pair ℝ _ _)

theorem isPathConnected_punctured_convex {K : Set Plane} (hK : Convex ℝ K)
    (hint : (_root_.interior K).Nonempty) (p : Plane) :
    IsPathConnected (K \ {p}) := by
  obtain ⟨x, hxne, hxint⟩ := (dense_compl_singleton p).exists_mem_open isOpen_interior hint
  refine ⟨x, ⟨interior_subset hxint, hxne⟩, ?_⟩
  intro y hy
  have hx : x ≠ p := hxne
  have hy' : y ≠ p := hy.2
  have hopen : IsOpen ((line[ℝ, p, y] : Set Plane)ᶜ) :=
    (line[ℝ, p, y]).closed_of_finiteDimensional.isOpen_compl
  have hdense : Dense ((line[ℝ, p, x] : Set Plane)ᶜ ∩ (line[ℝ, p, y] : Set Plane)ᶜ) :=
    (dense_compl_line hx.symm).inter_of_isOpen_right (dense_compl_line hy'.symm) hopen
  obtain ⟨z, ⟨hzx, hzy⟩, hz⟩ := hdense.exists_mem_open isOpen_interior hint
  have hseg (a : Plane) (ha : a ∈ K) (hne : a ≠ p) (h : z ∉ line[ℝ, p, a]) :
      JoinedIn (K \ {p}) a z := by
    apply JoinedIn.of_segment_subset
    intro w hw
    refine ⟨hK.segment_subset ha (interior_subset hz) hw, ?_⟩
    rintro (rfl : w = p)
    exact segment_avoids_puncture hne h hw
  exact (hseg x (interior_subset hxint) hx hzx).trans (hseg y hy.1 hy' hzy).symm

theorem exists_disk_nhds_pathConnected_puncture {K : Set Plane}
    (disk : Nonempty (K ≃ₜ ↥(windowBox 1))) (p : K)
    {V : Set K} (hV : V ∈ 𝓝 p) :
    ∃ U ∈ 𝓝 p, U ⊆ V ∧ IsPathConnected (U \ {p}) := by
  obtain ⟨e⟩ := disk
  have hW : e.symm ⁻¹' V ∈ 𝓝 (e p) :=
    e.symm.continuous.continuousAt.preimage_mem_nhds (by simpa using hV)
  obtain ⟨W, hW', hsub⟩ := (mem_nhds_subtype _ _ _).mp hW
  obtain ⟨r, hr, hrW⟩ := Metric.mem_nhds_iff.mp hW'
  let B := Metric.ball (↑(e p) : Plane) r
  let D : Set Plane := windowBox 1
  let U₀ : Set D := Subtype.val ⁻¹' B
  have hU₀ : U₀ ∈ 𝓝 (e p) :=
    (mem_nhds_subtype _ _ _).mpr ⟨B, Metric.ball_mem_nhds _ hr, Subset.rfl⟩
  have hUV : U₀ ⊆ e.symm ⁻¹' V := (preimage_mono hrW).trans hsub
  have hreg : closure (_root_.interior D) = D := by
    rw [HexTile.windowBox_convex.closure_interior_eq_closure_of_nonempty_interior
      HexTile.windowBox_interior_nonempty]
    exact isClosed_Icc.closure_eq
  have hpD : (↑(e p) : Plane) ∈ closure (_root_.interior D) := by
    rw [hreg]
    exact (e p).property
  have hI : (_root_.interior (B ∩ D)).Nonempty := by
    rw [interior_inter, Metric.isOpen_ball.interior_eq]
    exact (mem_closure_iff_nhds.mp hpD) B (Metric.ball_mem_nhds _ hr)
  have hB := isPathConnected_punctured_convex
    ((convex_ball _ _).inter HexTile.windowBox_convex) hI (↑(e p) : Plane)
  have hconn : IsPathConnected (U₀ \ {e p}) := by
    rw [Topology.IsInducing.subtypeVal.isPathConnected_iff]
    have himage : (Subtype.val : D → Plane) '' (U₀ \ {e p}) = (B ∩ D) \ {↑(e p)} := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨⟨hy.1, y.property⟩, fun he => hy.2 (Subtype.ext he)⟩
      · rintro ⟨⟨hxB, hxD⟩, hne⟩
        exact ⟨⟨x, hxD⟩, ⟨hxB, fun he => hne (congrArg Subtype.val he)⟩, rfl⟩
    rwa [himage]
  let U := e ⁻¹' U₀
  refine ⟨U, e.continuous.continuousAt.preimage_mem_nhds hU₀, ?_, ?_⟩
  · intro x hx
    simpa only [mem_preimage, Homeomorph.symm_apply_apply] using hUV hx
  · have hpuncture : U \ {p} = e ⁻¹' (U₀ \ {e p}) := by
      rw [preimage_sdiff, show e ⁻¹' ({e p} : Set D) = {p} by ext x; simp]
    exact hpuncture.symm ▸ e.isPathConnected_preimage.mpr hconn

theorem disk_punctured_nhds_cannot_split {K : Set Plane}
    (disk : Nonempty (K ≃ₜ ↥(windowBox 1))) (p : K) {V A B : Set Plane}
    (hV : V ∈ 𝓝 (p : Plane)) (hA : IsOpen A) (hB : IsOpen B) (hAB : Disjoint A B)
    (hpA : (p : Plane) ∈ closure (K ∩ A))
    (hpB : (p : Plane) ∈ closure (K ∩ B))
    (hcover : (K ∩ V) \ {(p : Plane)} ⊆ A ∪ B) : False := by
  obtain ⟨U, hU, hUV, hconn⟩ := exists_disk_nhds_pathConnected_puncture disk p
    (continuous_subtype_val.continuousAt.preimage_mem_nhds hV)
  obtain ⟨W, hW, hWU⟩ := (mem_nhds_subtype _ _ _).mp hU
  have hnotA : (p : Plane) ∉ A := by
    intro hp
    obtain ⟨x, hx⟩ := mem_closure_iff_nhds.mp hpB A (hA.mem_nhds hp)
    exact disjoint_left.mp hAB hx.1 hx.2.2
  have hnotB : (p : Plane) ∉ B := by
    intro hp
    obtain ⟨x, hx⟩ := mem_closure_iff_nhds.mp hpA B (hB.mem_nhds hp)
    exact disjoint_left.mp hAB hx.2.2 hx.1
  have hmeet (C : Set Plane) (hpC : (p : Plane) ∈ closure (K ∩ C))
      (hnotC : (p : Plane) ∉ C) :
      ((U \ {p}) ∩ (Subtype.val ⁻¹' C : Set K)).Nonempty := by
    obtain ⟨x, hxW, hxR, hxC⟩ := mem_closure_iff_nhds.mp hpC W hW
    refine ⟨⟨x, hxR⟩, ⟨hWU hxW, ?_⟩, hxC⟩
    intro he
    have hx := congrArg Subtype.val (mem_singleton_iff.mp he)
    exact hnotC (hx ▸ hxC)
  have hsub : U \ {p} ⊆ (Subtype.val ⁻¹' A : Set K) ∪ Subtype.val ⁻¹' B := by
    rintro x ⟨hx, hxp⟩
    exact hcover ⟨⟨x.property, hUV hx⟩, fun he => hxp (Subtype.ext he)⟩
  obtain ⟨x, _, hxA, hxB⟩ := hconn.isConnected.isPreconnected _ _
    (hA.preimage continuous_subtype_val) (hB.preimage continuous_subtype_val)
    hsub (hmeet A hpA hnotA) (hmeet B hpB hnotB)
  exact disjoint_left.mp hAB hxA hxB

theorem exists_tile_nhds_pathConnected_puncture (t : Tile) (p : t.region)
    {V : Set t.region} (hV : V ∈ 𝓝 p) :
    ∃ U ∈ 𝓝 p, U ⊆ V ∧ IsPathConnected (U \ {p}) :=
  exists_disk_nhds_pathConnected_puncture t.closedDisk p hV

theorem tile_punctured_nhds_cannot_split (t : Tile) (p : t.region) {V A B : Set Plane}
    (hV : V ∈ 𝓝 (p : Plane)) (hA : IsOpen A) (hB : IsOpen B) (hAB : Disjoint A B)
    (hpA : (p : Plane) ∈ closure (t.region ∩ A))
    (hpB : (p : Plane) ∈ closure (t.region ∩ B))
    (hcover : (t.region ∩ V) \ {(p : Plane)} ⊆ A ∪ B) : False :=
  disk_punctured_nhds_cannot_split t.closedDisk p hV hA hB hAB hpA hpB hcover

theorem chamber_inside_or_outside {K C : Set Plane} (hK : IsClosed K)
    (hC : IsPreconnected C) (havoid : Disjoint C (frontier K)) :
    C ⊆ K ∨ Disjoint C K := by
  by_cases hin : (C ∩ K).Nonempty
  · left
    intro x hx
    by_contra hxK
    have hinterior (y : Plane) (hy : y ∈ C) (hyK : y ∈ K) : y ∈ _root_.interior K :=
      mem_interior_of_mem_of_not_frontier hyK (fun hyf => disjoint_left.mp havoid hy hyf)
    have hcover : C ⊆ _root_.interior K ∪ Kᶜ := by
      intro y hy
      by_cases hyK : y ∈ K
      · exact Or.inl (hinterior y hy hyK)
      · exact Or.inr hyK
    obtain ⟨y, hyC, hyK⟩ := hin
    obtain ⟨z, _, hzI, hzC⟩ := hC _ _ isOpen_interior hK.isOpen_compl hcover
      ⟨y, hyC, hinterior y hyC hyK⟩ ⟨x, hx, hxK⟩
    exact hzC (interior_subset hzI)
  · exact Or.inr (disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hin))

theorem adjacent_chambers_opposite {K A B V : Set Plane} (hK : IsClosed K)
    (hreg : closure (_root_.interior K) = K)
    (hA : IsPreconnected A) (hB : IsPreconnected B)
    (hAf : Disjoint A (frontier K)) (hBf : Disjoint B (frontier K))
    (hV : IsOpen V) (hVf : (V ∩ frontier K).Nonempty)
    (hcover : V \ frontier K ⊆ A ∪ B) :
    (A ⊆ K ∧ Disjoint B K) ∨ (Disjoint A K ∧ B ⊆ K) := by
  obtain ⟨x, hxV, hxf⟩ := hVf
  rw [frontier_eq_closure_inter_closure] at hxf
  have hxI : x ∈ closure (_root_.interior K) := by
    rw [hreg, ← hK.closure_eq]
    exact hxf.1
  obtain ⟨a, haV, haK⟩ := mem_closure_iff_nhds.mp hxI V (hV.mem_nhds hxV)
  obtain ⟨b, hbV, hbK⟩ := mem_closure_iff_nhds.mp hxf.2 V (hV.mem_nhds hxV)
  have ha : a ∈ A ∪ B := hcover ⟨haV, fun haf =>
    disjoint_left.mp (frontier_disjoint_interior K) haf haK⟩
  have hfK : frontier K ⊆ K := by
    simpa only [hK.closure_eq] using (frontier_subset_closure : frontier K ⊆ closure K)
  have hb : b ∈ A ∪ B := hcover ⟨hbV, fun hbf => hbK (hfK hbf)⟩
  rcases chamber_inside_or_outside hK hA hAf with hAi | hAo
  · rcases chamber_inside_or_outside hK hB hBf with hBi | hBo
    · exact (hbK (hb.elim (fun h => hAi h) (fun h => hBi h))).elim
    · exact Or.inl ⟨hAi, hBo⟩
  · rcases chamber_inside_or_outside hK hB hBf with hBi | hBo
    · exact Or.inr ⟨hAo, hBi⟩
    · have hai := interior_subset haK
      exact (ha.elim (fun h => disjoint_left.mp hAo h hai)
        (fun h => disjoint_left.mp hBo h hai)).elim

end MO407222
end MO407222_TileTopology
section MO407222_Crossing

open Set OMA.S_mo_407222
open scoped Topology

namespace MO407222

private def quadrant (r a b : ℝ) : Set Plane :=
  Metric.ball 0 r ∩ {p | 0 < a * p.1} ∩ {p | 0 < b * p.2}

private theorem mem_ball_zero {p : Plane} {r : ℝ} :
    p ∈ Metric.ball 0 r ↔ |p.1| < r ∧ |p.2| < r := by
  rw [Metric.mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff, Real.norm_eq_abs, Real.norm_eq_abs]

private theorem quadrant_convex (r a b : ℝ) : Convex ℝ (quadrant r a b) :=
  ((convex_ball _ _).inter
    ((convex_Ioi (0 : ℝ)).linear_preimage (a • LinearMap.fst ℝ ℝ ℝ))).inter
    ((convex_Ioi (0 : ℝ)).linear_preimage (b • LinearMap.snd ℝ ℝ ℝ))

private theorem nonempty_quadrant {r a b : ℝ} (hr : 0 < r) (ha : |a| = 1) (hb : |b| = 1) :
    (quadrant r a b).Nonempty := by
  have ha' : a * a = 1 := by nlinarith [sq_abs a]
  have hb' : b * b = 1 := by nlinarith [sq_abs b]
  refine ⟨(a * (r / 2), b * (r / 2)), ⟨?_, ?_⟩, ?_⟩
  · rw [mem_ball_zero]
    change |a * (r / 2)| < r ∧ |b * (r / 2)| < r
    simp only [abs_mul, ha, hb, one_mul, abs_of_pos (show 0 < r / 2 by positivity)]
    exact ⟨by linarith, by linarith⟩
  · change 0 < a * (a * (r / 2))
    rw [← mul_assoc, ha', one_mul]
    positivity
  · change 0 < b * (b * (r / 2))
    rw [← mul_assoc, hb', one_mul]
    positivity

private theorem quadrant_avoids_axes {K : Set Plane} {r a b : ℝ}
    (haxes : ∀ p ∈ Metric.ball (0 : Plane) r, p ∈ frontier K ↔ p.1 = 0 ∨ p.2 = 0) :
    Disjoint (quadrant r a b) (frontier K) := by
  rw [disjoint_left]
  rintro p ⟨⟨hp, hpx⟩, hpy⟩ hpf
  change 0 < a * p.1 at hpx
  change 0 < b * p.2 at hpy
  rcases (haxes p hp).mp hpf with hx | hy
  · simp [hx] at hpx
  · simp [hy] at hpy

private theorem horizontal_ray_chambers {K : Set Plane} {r a : ℝ} (hr : 0 < r)
    (ha : |a| = 1) (hK : IsClosed K) (hreg : closure (_root_.interior K) = K)
    (haxes : ∀ p ∈ Metric.ball (0 : Plane) r, p ∈ frontier K ↔ p.1 = 0 ∨ p.2 = 0) :
    (quadrant r a 1 ⊆ K ∧ Disjoint (quadrant r a (-1)) K) ∨
      (Disjoint (quadrant r a 1) K ∧ quadrant r a (-1) ⊆ K) := by
  let V : Set Plane := Metric.ball 0 r ∩ {p | 0 < a * p.1}
  have hV : IsOpen V := Metric.isOpen_ball.inter
    (isOpen_lt continuous_const (continuous_const.mul continuous_fst))
  have hav : a * a = 1 := by nlinarith [sq_abs a]
  have hpoint : ((a * (r / 2), 0) : Plane) ∈ Metric.ball 0 r := by
    rw [mem_ball_zero]
    change |a * (r / 2)| < r ∧ |(0 : ℝ)| < r
    rw [abs_mul, ha, one_mul, abs_zero, abs_of_pos (by positivity)]
    exact ⟨by linarith, hr⟩
  have hVf : (V ∩ frontier K).Nonempty := by
    refine ⟨(a * (r / 2), 0), ⟨hpoint, ?_⟩, (haxes _ hpoint).mpr (Or.inr rfl)⟩
    change 0 < a * (a * (r / 2))
    rw [← mul_assoc, hav, one_mul]
    positivity
  apply adjacent_chambers_opposite hK hreg (quadrant_convex _ _ _).isPreconnected
    (quadrant_convex _ _ _).isPreconnected (quadrant_avoids_axes haxes)
    (quadrant_avoids_axes haxes) hV hVf
  rintro p ⟨hp, hpf⟩
  have hne : p.2 ≠ 0 := fun h => hpf ((haxes p hp.1).mpr (Or.inr h))
  rcases lt_or_gt_of_ne hne with hn | hn
  · exact Or.inr ⟨hp, by change 0 < (-1 : ℝ) * p.2; linarith⟩
  · exact Or.inl ⟨hp, by change 0 < (1 : ℝ) * p.2; linarith⟩

private theorem vertical_ray_chambers {K : Set Plane} {r b : ℝ} (hr : 0 < r)
    (hb : |b| = 1) (hK : IsClosed K) (hreg : closure (_root_.interior K) = K)
    (haxes : ∀ p ∈ Metric.ball (0 : Plane) r, p ∈ frontier K ↔ p.1 = 0 ∨ p.2 = 0) :
    (quadrant r 1 b ⊆ K ∧ Disjoint (quadrant r (-1) b) K) ∨
      (Disjoint (quadrant r 1 b) K ∧ quadrant r (-1) b ⊆ K) := by
  let V : Set Plane := Metric.ball 0 r ∩ {p | 0 < b * p.2}
  have hV : IsOpen V := Metric.isOpen_ball.inter
    (isOpen_lt continuous_const (continuous_const.mul continuous_snd))
  have hbv : b * b = 1 := by nlinarith [sq_abs b]
  have hpoint : ((0, b * (r / 2)) : Plane) ∈ Metric.ball 0 r := by
    rw [mem_ball_zero]
    change |(0 : ℝ)| < r ∧ |b * (r / 2)| < r
    rw [abs_mul, hb, one_mul, abs_zero, abs_of_pos (by positivity)]
    exact ⟨hr, by linarith⟩
  have hVf : (V ∩ frontier K).Nonempty := by
    refine ⟨(0, b * (r / 2)), ⟨hpoint, ?_⟩, (haxes _ hpoint).mpr (Or.inl rfl)⟩
    change 0 < b * (b * (r / 2))
    rw [← mul_assoc, hbv, one_mul]
    positivity
  apply adjacent_chambers_opposite hK hreg (quadrant_convex _ _ _).isPreconnected
    (quadrant_convex _ _ _).isPreconnected (quadrant_avoids_axes haxes)
    (quadrant_avoids_axes haxes) hV hVf
  rintro p ⟨hp, hpf⟩
  have hne : p.1 ≠ 0 := fun h => hpf ((haxes p hp.1).mpr (Or.inl h))
  rcases lt_or_gt_of_ne hne with hn | hn
  · exact Or.inr ⟨⟨hp.1, by change 0 < (-1 : ℝ) * p.1; linarith⟩, hp.2⟩
  · exact Or.inl ⟨⟨hp.1, by change 0 < (1 : ℝ) * p.1; linarith⟩, hp.2⟩

private theorem quadrant_accumulates {r a b : ℝ} (hr : 0 < r) (ha : |a| = 1) (hb : |b| = 1) :
    (0 : Plane) ∈ closure (quadrant r a b) := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨p, ⟨⟨hp, hx⟩, hy⟩⟩ := nonempty_quadrant (lt_min hr hε) ha hb
  rw [Metric.mem_ball, lt_min_iff] at hp
  exact ⟨p, ⟨⟨hp.1, hx⟩, hy⟩, by simpa only [dist_comm] using hp.2⟩

private theorem split_of_opposite_quadrants {K : Set Plane} {r b : ℝ} (hr : 0 < r)
    (disk : Nonempty (K ≃ₜ ↥(windowBox 1))) (hb : |b| = 1) (h0 : (0 : Plane) ∈ K)
    (hin : quadrant r 1 b ⊆ K) (hin' : quadrant r (-1) (-b) ⊆ K)
    (hout : Disjoint (quadrant r 1 (-b)) K) (hout' : Disjoint (quadrant r (-1) b) K) : False := by
  let A : Set Plane := {p | 0 < p.1 + b * p.2}
  let B : Set Plane := {p | p.1 + b * p.2 < 0}
  have hA : IsOpen A := isOpen_lt continuous_const (continuous_fst.add (continuous_const.mul continuous_snd))
  have hB : IsOpen B := isOpen_lt (continuous_fst.add (continuous_const.mul continuous_snd)) continuous_const
  have hAB : Disjoint A B := by
    rw [disjoint_left]
    intro p hp hq
    exact lt_asymm (show 0 < p.1 + b * p.2 from hp) hq
  have hQA : quadrant r 1 b ⊆ K ∩ A := by
    rintro p hp
    refine ⟨hin hp, ?_⟩
    obtain ⟨⟨_, hx⟩, hy⟩ := hp
    change 0 < (1 : ℝ) * p.1 at hx
    change 0 < b * p.2 at hy
    change 0 < p.1 + b * p.2
    linarith
  have hQB : quadrant r (-1) (-b) ⊆ K ∩ B := by
    rintro p hp
    refine ⟨hin' hp, ?_⟩
    obtain ⟨⟨_, hx⟩, hy⟩ := hp
    change 0 < (-1 : ℝ) * p.1 at hx
    change 0 < -b * p.2 at hy
    change p.1 + b * p.2 < 0
    rw [neg_mul] at hy
    linarith
  have hnegb : |-b| = 1 := by rwa [abs_neg]
  have haccA := closure_mono hQA (quadrant_accumulates hr (by norm_num) hb)
  have haccB := closure_mono hQB (quadrant_accumulates hr (by norm_num) hnegb)
  apply disk_punctured_nhds_cannot_split disk ⟨0, h0⟩ (Metric.ball_mem_nhds _ hr)
    hA hB hAB haccA haccB
  rintro p ⟨⟨hpK, hpV⟩, hp₀⟩
  by_contra h
  have hline : p.1 + b * p.2 = 0 := by
    change ¬ (0 < p.1 + b * p.2 ∨ p.1 + b * p.2 < 0) at h
    exact le_antisymm (le_of_not_gt (fun h' => h (Or.inl h'))) (le_of_not_gt (fun h' => h (Or.inr h')))
  have hpx : p.1 ≠ 0 := by
    intro hx
    have hb₀ : b ≠ 0 := by intro h'; simp [h'] at hb
    have hpy : p.2 = 0 := (mul_eq_zero.mp (by linarith : b * p.2 = 0)).resolve_left hb₀
    exact hp₀ (Prod.ext hx hpy)
  rcases lt_or_gt_of_ne hpx with hx | hx
  · apply disjoint_left.mp hout' _ hpK
    refine ⟨⟨hpV, ?_⟩, ?_⟩
    · change 0 < (-1 : ℝ) * p.1
      linarith
    · change 0 < b * p.2
      linarith
  · apply disjoint_left.mp hout _ hpK
    refine ⟨⟨hpV, ?_⟩, ?_⟩
    · change 0 < (1 : ℝ) * p.1
      linarith
    · change 0 < -b * p.2
      rw [neg_mul]
      linarith

theorem disk_frontier_not_axes {K : Set Plane} (disk : Nonempty (K ≃ₜ ↥(windowBox 1)))
    (hreg : closure (_root_.interior K) = K) {r : ℝ} (hr : 0 < r)
    (haxes : ∀ p ∈ Metric.ball (0 : Plane) r, p ∈ frontier K ↔ p.1 = 0 ∨ p.2 = 0) :
    False := by
  have hK : IsClosed K := hreg ▸ isClosed_closure
  have h0 : (0 : Plane) ∈ K := by
    rw [← hK.closure_eq]
    exact frontier_subset_closure ((haxes 0 (Metric.mem_ball_self hr)).mpr (Or.inl rfl))
  have right := horizontal_ray_chambers hr (by norm_num : |(1 : ℝ)| = 1) hK hreg haxes
  have left := horizontal_ray_chambers hr (by norm_num : |(-1 : ℝ)| = 1) hK hreg haxes
  have top := vertical_ray_chambers hr (by norm_num : |(1 : ℝ)| = 1) hK hreg haxes
  have incompatible {a b : ℝ} (ha : |a| = 1) (hb : |b| = 1) :
      ¬ (quadrant r a b ⊆ K ∧ Disjoint (quadrant r a b) K) := by
    rintro ⟨hsub, hdis⟩
    obtain ⟨p, hp⟩ := nonempty_quadrant hr ha hb
    exact disjoint_left.mp hdis hp (hsub hp)
  have hNE := incompatible (by norm_num : |(1 : ℝ)| = 1) (by norm_num : |(1 : ℝ)| = 1)
  have hNW := incompatible (by norm_num : |(-1 : ℝ)| = 1) (by norm_num : |(1 : ℝ)| = 1)
  have hcases :
      (quadrant r 1 1 ⊆ K ∧ quadrant r (-1) (-1) ⊆ K ∧
        Disjoint (quadrant r 1 (-1)) K ∧ Disjoint (quadrant r (-1) 1) K) ∨
      (quadrant r 1 (-1) ⊆ K ∧ quadrant r (-1) 1 ⊆ K ∧
        Disjoint (quadrant r 1 1) K ∧ Disjoint (quadrant r (-1) (-1)) K) := by tauto
  rcases hcases with ⟨h₁, h₂, h₃, h₄⟩ | ⟨h₁, h₂, h₃, h₄⟩
  · exact split_of_opposite_quadrants hr disk (by norm_num) h0 h₁ h₂ h₃ h₄
  · apply split_of_opposite_quadrants (b := -1) hr disk (by norm_num) h0 h₁ _ _ h₄
    · simpa only [neg_neg] using h₂
    · simpa only [neg_neg] using h₃

theorem disk_frontier_not_axes_in_chart {K : Set Plane} (disk : Nonempty (K ≃ₜ ↥(windowBox 1)))
    (hreg : closure (_root_.interior K) = K) (F : Plane ≃ᵃ[ℝ] Plane) {r : ℝ} (hr : 0 < r)
    (haxes : ∀ p ∈ Metric.ball (0 : Plane) r, F p ∈ frontier K ↔ p.1 = 0 ∨ p.2 = 0) : False := by
  let e := F.toContinuousAffineEquiv.toHomeomorph
  let P := e.symm '' K
  obtain ⟨D⟩ := disk
  have hd : Nonempty (P ≃ₜ ↥(windowBox 1)) := ⟨(e.symm.image K).symm.trans D⟩
  have hgreg : closure (_root_.interior P) = P := by
    rw [← e.symm.image_interior, ← e.symm.image_closure, hreg]
  apply disk_frontier_not_axes hd hgreg hr
  intro p hp
  rw [← e.symm.image_frontier, e.symm.image_eq_preimage_symm]
  exact haxes p hp

def planeDet (u v : Plane) : ℝ := u.1 * v.2 - u.2 * v.1

noncomputable def directionsEquiv (u v : Plane) (h : planeDet u v ≠ 0) :
    Plane ≃ₗ[ℝ] Plane where
  toFun z := z.1 • u + z.2 • v
  invFun w := (planeDet w v / planeDet u v, planeDet u w / planeDet u v)
  left_inv z := by
    apply Prod.ext
    · change planeDet (z.1 • u + z.2 • v) v / planeDet u v = z.1
      apply (div_eq_iff h).2
      simp only [planeDet, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    · change planeDet u (z.1 • u + z.2 • v) / planeDet u v = z.2
      apply (div_eq_iff h).2
      simp only [planeDet, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
  right_inv z := by
    have hcoord (a b c : ℝ) (he : planeDet z v * a + planeDet u z * b = c * planeDet u v) :
        (planeDet z v / planeDet u v) * a + (planeDet u z / planeDet u v) * b = c := by
      calc
        _ = (planeDet z v * a + planeDet u z * b) / planeDet u v := by ring
        _ = c := (div_eq_iff h).2 he
    exact Prod.ext (hcoord u.1 v.1 z.1 (by unfold planeDet; ring))
      (hcoord u.2 v.2 z.2 (by unfold planeDet; ring))
  map_add' x y := by
    apply Prod.ext <;>
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
  map_smul' a x := by
    apply Prod.ext <;>
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        RingHom.id_apply] <;> ring

theorem disk_frontier_not_transverse_lines {K : Set Plane}
    (disk : Nonempty (K ≃ₜ ↥(windowBox 1))) (hreg : closure (_root_.interior K) = K)
    (p u v : Plane) (hdet : planeDet u v ≠ 0) {δ : ℝ} (hδ : 0 < δ)
    (hfront : ∀ q ∈ Metric.ball p δ, q ∈ frontier K ↔
      q ∈ range (fun t : ℝ => p + t • u) ∪ range (fun t : ℝ => p + t • v)) : False := by
  let F := (directionsEquiv u v hdet).toAffineEquiv.trans (AffineEquiv.constVAdd ℝ Plane p)
  have hF (q : Plane) : F q = p + (q.1 • u + q.2 • v) := rfl
  have hF₀ : F 0 = p := by rw [hF]; simp
  have hN : F ⁻¹' Metric.ball p δ ∈ 𝓝 (0 : Plane) := by
    apply F.continuous_of_finiteDimensional.continuousAt.preimage_mem_nhds
    rw [hF₀]
    exact Metric.ball_mem_nhds _ hδ
  obtain ⟨r, hr, hrF⟩ := Metric.mem_nhds_iff.mp hN
  apply disk_frontier_not_axes_in_chart disk hreg F hr
  intro q hq
  have hloc : F q ∈ Metric.ball p δ := hrF hq
  rw [hfront _ hloc]
  constructor
  · rintro (⟨t, ht⟩ | ⟨t, ht⟩)
    · have he : F ((t, 0) : Plane) = F q := by rw [hF]; simpa only [zero_smul, add_zero] using ht
      exact Or.inr (congrArg Prod.snd (F.injective he)).symm
    · have he : F ((0, t) : Plane) = F q := by rw [hF]; simpa only [zero_smul, zero_add] using ht
      exact Or.inl (congrArg Prod.fst (F.injective he)).symm
  · rintro (hx | hy)
    · exact Or.inr ⟨q.2, by rw [hF, hx, zero_smul, zero_add]⟩
    · exact Or.inl ⟨q.1, by rw [hF, hy, zero_smul, add_zero]⟩

theorem segment_agrees_with_line_near_interior {a b p : Plane} (hab : a ≠ b)
    (hp : p ∈ openSegment ℝ a b) :
    ∃ δ > 0, ∀ q ∈ Metric.ball p δ,
      q ∈ segment ℝ a b ↔ q ∈ range (fun s : ℝ => p + s • (b - a)) := by
  rw [openSegment_eq_image_lineMap] at hp
  obtain ⟨t, ht, rfl⟩ := hp
  have hnorm : 0 < ‖b - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hab.symm)
  have hline (s : ℝ) : AffineMap.lineMap a b (t + s) =
      AffineMap.lineMap a b t + s • (b - a) := by
    simp only [AffineMap.lineMap_apply_module', add_smul]
    abel
  refine ⟨min t (1 - t) * ‖b - a‖, mul_pos (lt_min ht.1 (sub_pos.mpr ht.2)) hnorm, ?_⟩
  intro q hq
  rw [segment_eq_image_lineMap]
  constructor
  · rintro ⟨s, _, rfl⟩
    refine ⟨s - t, ?_⟩
    change AffineMap.lineMap a b t + (s - t) • (b - a) = AffineMap.lineMap a b s
    rw [← hline, show t + (s - t) = s by ring]
  · rintro ⟨s, rfl⟩
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs] at hq
    have hs := (abs_lt.mp ((mul_lt_mul_iff_left₀ hnorm).mp hq))
    refine ⟨t + s, ⟨?_, ?_⟩, hline s⟩
    · exact le_of_lt (by linarith [min_le_left t (1 - t), hs.1])
    · exact le_of_lt (by linarith [min_le_right t (1 - t), hs.2])

theorem planar_segment_isClosed (a b : Plane) : IsClosed (segment ℝ a b) := by
  rw [segment_eq_image_lineMap]
  have hc := (AffineMap.lineMap a b : ℝ →ᵃ[ℝ] Plane).continuous_of_finiteDimensional
  exact (isCompact_Icc.image hc).isClosed

theorem disk_frontier_not_isolated_crossing {K : Set Plane} {ι : Type*} [Finite ι]
    (disk : Nonempty (K ≃ₜ ↥(windowBox 1))) (hreg : closure (_root_.interior K) = K)
    (a b : ι → Plane) (hfront : frontier K = ⋃ k, segment ℝ (a k) (b k))
    (i j : ι) (p : Plane)
    (hi : p ∈ openSegment ℝ (a i) (b i)) (hj : p ∈ openSegment ℝ (a j) (b j))
    (hdet : planeDet (b i - a i) (b j - a j) ≠ 0)
    (honly : ∀ k, p ∈ segment ℝ (a k) (b k) → k = i ∨ k = j) : False := by
  have hi' : a i ≠ b i := by
    intro h
    apply hdet
    simp [h, planeDet]
  have hj' : a j ≠ b j := by
    intro h
    apply hdet
    simp [h, planeDet]
  obtain ⟨r, hr, hlinei⟩ := segment_agrees_with_line_near_interior hi' hi
  obtain ⟨s, hs, hlinej⟩ := segment_agrees_with_line_near_interior hj' hj
  let E := ⋃ k : {k // k ≠ i ∧ k ≠ j}, segment ℝ (a k) (b k)
  have hclosed : IsClosed E := by
    apply isClosed_iUnion_of_finite
    intro k
    exact planar_segment_isClosed _ _
  have hpE : p ∉ E := by
    intro hp
    obtain ⟨k, hk⟩ := mem_iUnion.mp hp
    exact (honly k hk).elim k.property.1 k.property.2
  have hN : (Metric.ball p r ∩ Metric.ball p s) ∩ Eᶜ ∈ 𝓝 p :=
    Filter.inter_mem (Filter.inter_mem (Metric.ball_mem_nhds _ hr) (Metric.ball_mem_nhds _ hs))
      (hclosed.isOpen_compl.mem_nhds hpE)
  obtain ⟨δ, hδ, hδN⟩ := Metric.mem_nhds_iff.mp hN
  apply disk_frontier_not_transverse_lines disk hreg p _ _ hdet hδ
  intro q hq
  obtain ⟨⟨hqr, hqs⟩, hqE⟩ := hδN hq
  rw [hfront, mem_union, ← hlinei q hqr, ← hlinej q hqs]
  constructor
  · intro h
    obtain ⟨k, hk⟩ := mem_iUnion.mp h
    by_cases hki : k = i
    · exact Or.inl (hki ▸ hk)
    by_cases hkj : k = j
    · exact Or.inr (hkj ▸ hk)
    exact (hqE (mem_iUnion.mpr ⟨⟨k, hki, hkj⟩, hk⟩)).elim
  · rintro (hi | hj)
    · exact mem_iUnion.mpr ⟨i, hi⟩
    · exact mem_iUnion.mpr ⟨j, hj⟩

end MO407222
end MO407222_Crossing
section MO407222_TripleCrossing

open Set OMA.S_mo_407222
open scoped Topology

namespace MO407222

private def xCoord : Plane →ₗ[ℝ] ℝ := LinearMap.fst ℝ ℝ ℝ
private def yCoord : Plane →ₗ[ℝ] ℝ := LinearMap.snd ℝ ℝ ℝ

private def positiveSector (r : ℝ) (l m : Plane →ₗ[ℝ] ℝ) : Set Plane :=
  Metric.ball 0 r ∩ l ⁻¹' Ioi 0 ∩ m ⁻¹' Ioi 0

private theorem sector_convex (r : ℝ) (l m : Plane →ₗ[ℝ] ℝ) :
    Convex ℝ (positiveSector r l m) :=
  ((convex_ball _ _).inter ((convex_Ioi _).linear_preimage l)).inter
    ((convex_Ioi _).linear_preimage m)

private theorem sector_open (r : ℝ) (l m : Plane →ₗ[ℝ] ℝ) : IsOpen (positiveSector r l m) :=
  (Metric.isOpen_ball.inter (isOpen_Ioi.preimage l.continuous_of_finiteDimensional)).inter
    (isOpen_Ioi.preimage m.continuous_of_finiteDimensional)

private theorem sector_accumulates {r : ℝ} (hr : 0 < r) {l m : Plane →ₗ[ℝ] ℝ}
    {v : Plane} (hl : 0 < l v) (hm : 0 < m v) : (0 : Plane) ∈ closure (positiveSector r l m) := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  let t := min r ε / (‖v‖ + 1)
  have ht : 0 < t := div_pos (lt_min hr hε) (by positivity)
  have hd : dist (t • v) 0 < min r ε := by
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    change min r ε / (‖v‖ + 1) * ‖v‖ < min r ε
    rw [div_mul_eq_mul_div]
    apply (div_lt_iff₀ (by positivity)).2
    nlinarith [lt_min hr hε]
  refine ⟨t • v, ⟨⟨(lt_min_iff.mp hd).1, ?_⟩, ?_⟩,
    by rw [dist_comm]; exact (lt_min_iff.mp hd).2⟩
  · change 0 < l (t • v)
    rw [map_smul, smul_eq_mul]
    exact mul_pos ht hl
  · change 0 < m (t • v)
    rw [map_smul, smul_eq_mul]
    exact mul_pos ht hm

private def lowerPositive (r : ℝ) : Set Plane := positiveSector r yCoord (xCoord - yCoord)
private def upperPositive (r : ℝ) : Set Plane := positiveSector r xCoord (yCoord - xCoord)
private def northwest (r : ℝ) : Set Plane := positiveSector r (-xCoord) yCoord
private def southeast (r : ℝ) : Set Plane := positiveSector r xCoord (-yCoord)

private theorem midpoints_ball {r : ℝ} (hr : 0 < r) :
    ((r / 2, r / 2) : Plane) ∈ Metric.ball 0 r ∧
    ((r / 2, 0) : Plane) ∈ Metric.ball 0 r ∧ ((0, r / 2) : Plane) ∈ Metric.ball 0 r := by
  simp only [Metric.mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff, Real.norm_eq_abs]
  norm_num [abs_of_pos (show 0 < r / 2 by positivity), hr]

private theorem triple_avoid {K : Set Plane} {r : ℝ}
    (haxes : ∀ q ∈ Metric.ball (0 : Plane) r, q ∈ frontier K ↔ q.1 = 0 ∨ q.2 = 0 ∨ q.1 = q.2) :
    Disjoint (lowerPositive r) (frontier K) ∧ Disjoint (upperPositive r) (frontier K) ∧
      Disjoint (northwest r) (frontier K) ∧ Disjoint (southeast r) (frontier K) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [disjoint_left] <;>
    rintro p ⟨⟨hp, h₁⟩, h₂⟩ hpf
  all_goals
    simp only [mem_preimage, mem_Ioi, xCoord, yCoord, LinearMap.sub_apply, LinearMap.neg_apply,
      LinearMap.fst_apply, LinearMap.snd_apply] at h₁ h₂
    rcases (haxes p hp).mp hpf with h | h | h <;> linarith

private theorem triple_adjacent {K : Set Plane} {r : ℝ} (hr : 0 < r)
    (hreg : closure (_root_.interior K) = K)
    (haxes : ∀ q ∈ Metric.ball (0 : Plane) r, q ∈ frontier K ↔ q.1 = 0 ∨ q.2 = 0 ∨ q.1 = q.2) :
    ((lowerPositive r ⊆ K ∧ Disjoint (upperPositive r) K) ∨
      (Disjoint (lowerPositive r) K ∧ upperPositive r ⊆ K)) ∧
    ((lowerPositive r ⊆ K ∧ Disjoint (southeast r) K) ∨
      (Disjoint (lowerPositive r) K ∧ southeast r ⊆ K)) ∧
    ((upperPositive r ⊆ K ∧ Disjoint (northwest r) K) ∨
      (Disjoint (upperPositive r) K ∧ northwest r ⊆ K)) := by
  have hK : IsClosed K := hreg ▸ isClosed_closure
  obtain ⟨ha, hb, hc, hd⟩ := triple_avoid haxes
  obtain ⟨hdiag, hright, htop⟩ := midpoints_ball hr
  have hhalf : 0 < r / 2 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · apply adjacent_chambers_opposite (V := positiveSector r xCoord yCoord) hK hreg
      (sector_convex _ _ _).isPreconnected (sector_convex _ _ _).isPreconnected ha hb (sector_open _ _ _)
    · exact ⟨(r / 2, r / 2), ⟨⟨hdiag, hhalf⟩, hhalf⟩, (haxes _ hdiag).mpr (Or.inr (Or.inr rfl))⟩
    · rintro q ⟨⟨⟨hq, hx⟩, hy⟩, hqf⟩
      have hne : q.2 ≠ q.1 := fun h => hqf ((haxes q hq).mpr (Or.inr (Or.inr h.symm)))
      rcases lt_or_gt_of_ne hne with h | h
      · exact Or.inl ⟨⟨hq, hy⟩, sub_pos.mpr h⟩
      · exact Or.inr ⟨⟨hq, hx⟩, sub_pos.mpr h⟩
  · apply adjacent_chambers_opposite (V := positiveSector r xCoord (xCoord - yCoord)) hK hreg
      (sector_convex _ _ _).isPreconnected (sector_convex _ _ _).isPreconnected ha hd (sector_open _ _ _)
    · refine ⟨(r / 2, 0), ⟨⟨hright, hhalf⟩, ?_⟩, (haxes _ hright).mpr (Or.inr (Or.inl rfl))⟩
      change 0 < r / 2 - 0
      rwa [sub_zero]
    · rintro q ⟨⟨⟨hq, hx⟩, hyx⟩, hqf⟩
      have hy : q.2 ≠ 0 := fun h => hqf ((haxes q hq).mpr (Or.inr (Or.inl h)))
      rcases lt_or_gt_of_ne hy with h | h
      · exact Or.inr ⟨⟨hq, hx⟩, neg_pos.mpr h⟩
      · exact Or.inl ⟨⟨hq, h⟩, hyx⟩
  · apply adjacent_chambers_opposite (V := positiveSector r yCoord (yCoord - xCoord)) hK hreg
      (sector_convex _ _ _).isPreconnected (sector_convex _ _ _).isPreconnected hb hc (sector_open _ _ _)
    · refine ⟨(0, r / 2), ⟨⟨htop, hhalf⟩, ?_⟩, (haxes _ htop).mpr (Or.inl rfl)⟩
      change 0 < r / 2 - 0
      rwa [sub_zero]
    · rintro q ⟨⟨⟨hq, hy⟩, hxy⟩, hqf⟩
      have hx : q.1 ≠ 0 := fun h => hqf ((haxes q hq).mpr (Or.inl h))
      rcases lt_or_gt_of_ne hx with h | h
      · exact Or.inr ⟨⟨hq, neg_pos.mpr h⟩, hy⟩
      · exact Or.inl ⟨⟨hq, h⟩, hxy⟩

private theorem triple_lower_inside_impossible {K : Set Plane} {r : ℝ} (hr : 0 < r)
    (disk : Nonempty (K ≃ₜ ↥(windowBox 1))) (hreg : closure (_root_.interior K) = K)
    (haxes : ∀ q ∈ Metric.ball (0 : Plane) r, q ∈ frontier K ↔ q.1 = 0 ∨ q.2 = 0 ∨ q.1 = q.2)
    (hin : lowerPositive r ⊆ K) (hout : Disjoint (upperPositive r) K) : False := by
  obtain ⟨_, hR, hT⟩ := triple_adjacent hr hreg haxes
  have acc₀ : (0 : Plane) ∈ closure (lowerPositive r) := by
    apply sector_accumulates hr (v := (2, 1))
    · norm_num [yCoord]
    · norm_num [xCoord, yCoord]
  have acc₁ : (0 : Plane) ∈ closure (upperPositive r) := by
    apply sector_accumulates hr (v := (1, 2))
    · norm_num [xCoord]
    · norm_num [xCoord, yCoord]
  have acc₂ : (0 : Plane) ∈ closure (northwest r) := by
    apply sector_accumulates hr (v := (-1, 1))
    · norm_num [xCoord]
    · norm_num [yCoord]
  have hout₅ : Disjoint (southeast r) K := by
    rcases hR with ⟨_, hh⟩ | ⟨hdis, _⟩
    · exact hh
    · obtain ⟨p, hp⟩ := closure_nonempty_iff.mp ⟨(0 : Plane), acc₀⟩
      exact (disjoint_left.mp hdis hp (hin hp)).elim
  have hin₂ : northwest r ⊆ K := by
    rcases hT with ⟨hsub, _⟩ | ⟨_, hh⟩
    · obtain ⟨p, hp⟩ := closure_nonempty_iff.mp ⟨(0 : Plane), acc₁⟩
      exact (disjoint_left.mp hout hp (hsub hp)).elim
    · exact hh
  let A : Set Plane := {p | 0 < p.1 + 2 * p.2} ∩ {p | 0 < 2 * p.1 - p.2}
  let B : Set Plane := {p | p.1 + 2 * p.2 < 0} ∪ {p | 2 * p.1 - p.2 < 0}
  have hL : Continuous (fun p : Plane => p.1 + 2 * p.2) :=
    continuous_fst.add (continuous_const.mul continuous_snd)
  have hM : Continuous (fun p : Plane => 2 * p.1 - p.2) :=
    (continuous_const.mul continuous_fst).sub continuous_snd
  have hA : IsOpen A := (isOpen_lt continuous_const hL).inter (isOpen_lt continuous_const hM)
  have hB : IsOpen B := (isOpen_lt hL continuous_const).union (isOpen_lt hM continuous_const)
  have hAB : Disjoint A B := by
    rw [disjoint_left]
    rintro p ⟨hl, hm⟩ (h | h)
    · exact lt_asymm (show 0 < p.1 + 2 * p.2 from hl) h
    · exact lt_asymm (show 0 < 2 * p.1 - p.2 from hm) h
  have hQA : lowerPositive r ⊆ K ∩ A := by
    intro p hp
    refine ⟨hin hp, ?_⟩
    obtain ⟨⟨_, hy⟩, hyx⟩ := hp
    have hy' : 0 < p.2 := hy
    have hyx' : 0 < p.1 - p.2 := hyx
    exact ⟨show 0 < p.1 + 2 * p.2 by linarith, show 0 < 2 * p.1 - p.2 by linarith⟩
  have hQB : northwest r ⊆ K ∩ B := by
    intro p hp
    refine ⟨hin₂ hp, Or.inr ?_⟩
    obtain ⟨⟨_, hx⟩, hy⟩ := hp
    have hx' : 0 < -p.1 := hx
    have hy' : 0 < p.2 := hy
    show 2 * p.1 - p.2 < 0
    linarith
  have hzF := (haxes 0 (Metric.mem_ball_self hr)).2 (Or.inl rfl)
  have hzK : (0 : Plane) ∈ K := by
    have hK : IsClosed K := hreg ▸ isClosed_closure
    simpa only [hK.closure_eq] using (frontier_subset_closure hzF : (0 : Plane) ∈ closure K)
  apply disk_punctured_nhds_cannot_split disk ⟨0, hzK⟩ (Metric.ball_mem_nhds _ hr)
    hA hB hAB (closure_mono hQA acc₀) (closure_mono hQB acc₂)
  rintro p ⟨⟨hpK, hpV⟩, h0⟩
  by_contra hp
  change ¬ ((0 < p.1 + 2 * p.2 ∧ 0 < 2 * p.1 - p.2) ∨
    (p.1 + 2 * p.2 < 0 ∨ 2 * p.1 - p.2 < 0)) at hp
  have hl : 0 ≤ p.1 + 2 * p.2 := le_of_not_gt (fun h => hp (Or.inr (Or.inl h)))
  have hm : 0 ≤ 2 * p.1 - p.2 := le_of_not_gt (fun h => hp (Or.inr (Or.inr h)))
  rcases hl.eq_or_lt with he | hl'
  · have hx : 0 < p.1 := by
      by_contra! hh
      exact h0 (Prod.ext (by linarith : p.1 = 0) (by linarith : p.2 = 0))
    apply disjoint_left.mp hout₅ _ hpK
    exact ⟨⟨hpV, hx⟩, show 0 < -p.2 by linarith⟩
  · have he : 0 = 2 * p.1 - p.2 := le_antisymm hm (le_of_not_gt (fun h => hp (Or.inl ⟨hl', h⟩)))
    apply disjoint_left.mp hout _ hpK
    exact ⟨⟨hpV, show 0 < p.1 by linarith⟩, show 0 < p.2 - p.1 by linarith⟩

theorem disk_frontier_not_three_axes {K : Set Plane} (disk : Nonempty (K ≃ₜ ↥(windowBox 1)))
    (hreg : closure (_root_.interior K) = K) {r : ℝ} (hr : 0 < r)
    (haxes : ∀ q ∈ Metric.ball (0 : Plane) r, q ∈ frontier K ↔ q.1 = 0 ∨ q.2 = 0 ∨ q.1 = q.2) : False := by
  rcases (triple_adjacent hr hreg haxes).1 with ⟨hin, hout⟩ | ⟨hout, hin⟩
  · exact triple_lower_inside_impossible hr disk hreg haxes hin hout
  · let swap := Homeomorph.prodComm ℝ ℝ
    let K' := swap.symm '' K
    obtain ⟨e⟩ := disk
    have hd : Nonempty (K' ≃ₜ ↥(windowBox 1)) := ⟨(swap.symm.image K).symm.trans e⟩
    have hreg' : closure (_root_.interior K') = K' := by
      rw [← swap.symm.image_interior, ← swap.symm.image_closure, hreg]
    have haxes' (p : Plane) (hp : p ∈ Metric.ball (0 : Plane) r) :
        p ∈ frontier K' ↔ p.1 = 0 ∨ p.2 = 0 ∨ p.1 = p.2 := by
      have hs : swap p ∈ Metric.ball (0 : Plane) r := by
        rw [Metric.mem_ball, dist_zero_right, Prod.norm_def] at hp ⊢
        simpa only [show (swap p).1 = p.2 from rfl, show (swap p).2 = p.1 from rfl, max_comm] using hp
      rw [← swap.symm.image_frontier, swap.symm.image_eq_preimage_symm]
      change swap p ∈ frontier K ↔ _
      rw [haxes (swap p) hs]
      change (p.2 = 0 ∨ p.1 = 0 ∨ p.2 = p.1) ↔ _
      tauto
    apply triple_lower_inside_impossible hr hd hreg' haxes'
    · intro p hp
      refine ⟨swap p, hin ⟨⟨?_, hp.1.2⟩, hp.2⟩, swap.symm_apply_apply p⟩
      have hball := hp.1.1
      rw [Metric.mem_ball, dist_zero_right, Prod.norm_def] at hball ⊢
      simpa only [show (swap p).1 = p.2 from rfl, show (swap p).2 = p.1 from rfl, max_comm] using hball
    · rw [disjoint_left]
      rintro p hp ⟨q, hq, rfl⟩
      have hball := hp.1.1
      have hball' : q ∈ Metric.ball (0 : Plane) r := by
        rw [Metric.mem_ball, dist_zero_right, Prod.norm_def] at hball ⊢
        simpa only [show (swap.symm q).1 = q.2 from rfl, show (swap.symm q).2 = q.1 from rfl, max_comm] using hball
      exact disjoint_left.mp hout ⟨⟨hball', hp.1.2⟩, hp.2⟩ hq

theorem disk_frontier_not_three_lines {K : Set Plane}
    (disk : Nonempty (K ≃ₜ ↥(windowBox 1))) (hreg : closure (_root_.interior K) = K)
    (u v : Plane) (hdet : planeDet u v ≠ 0) {δ : ℝ} (hδ : 0 < δ)
    (hfront : ∀ q ∈ Metric.ball (0 : Plane) δ, q ∈ frontier K ↔
      q ∈ range (fun t : ℝ => t • u) ∨ q ∈ range (fun t : ℝ => t • v) ∨
        q ∈ range (fun t : ℝ => t • (u + v))) : False := by
  let e := (directionsEquiv u v hdet).toContinuousLinearEquiv.toHomeomorph
  let P := e.symm '' K
  obtain ⟨D⟩ := disk
  have hD : Nonempty (P ≃ₜ ↥(windowBox 1)) := ⟨(e.symm.image K).symm.trans D⟩
  have hP : closure (_root_.interior P) = P := by
    rw [← e.symm.image_interior, ← e.symm.image_closure, hreg]
  have heval (q : Plane) : e q = q.1 • u + q.2 • v := rfl
  have he0 : e 0 = 0 := by rw [heval]; simp
  have hN : e ⁻¹' Metric.ball (0 : Plane) δ ∈ 𝓝 (0 : Plane) := by
    apply e.continuous.continuousAt.preimage_mem_nhds
    rw [he0]
    exact Metric.ball_mem_nhds _ hδ
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hN
  apply disk_frontier_not_three_axes hD hP hr
  intro q hq
  rw [← e.symm.image_frontier, e.symm.image_eq_preimage_symm]
  change e q ∈ frontier K ↔ _
  rw [hfront (e q) (hball hq)]
  constructor
  · rintro (⟨t, ht⟩ | ⟨t, ht⟩ | ⟨t, ht⟩)
    · have hh : e ((t, 0) : Plane) = e q := by rw [heval]; simpa only [zero_smul, add_zero] using ht
      exact Or.inr (Or.inl (congrArg Prod.snd (e.injective hh)).symm)
    · have hh : e ((0, t) : Plane) = e q := by rw [heval]; simpa only [zero_smul, zero_add] using ht
      exact Or.inl (congrArg Prod.fst (e.injective hh)).symm
    · have hh : e ((t, t) : Plane) = e q := by rw [heval]; simpa only [smul_add] using ht
      exact Or.inr (Or.inr ((congrArg Prod.fst (e.injective hh)).symm.trans (congrArg Prod.snd (e.injective hh))))
  · rintro (h | h | h)
    · exact Or.inr (Or.inl ⟨q.2, by rw [heval, h, zero_smul, zero_add]⟩)
    · exact Or.inl ⟨q.1, by rw [heval, h, zero_smul, add_zero]⟩
    · exact Or.inr (Or.inr ⟨q.1, by
        change q.1 • (u + v) = e q
        rw [heval, smul_add, ← h]⟩)

end MO407222
end MO407222_TripleCrossing
section MO407222_SquareGrid

open Set OMA.S_mo_407222
open scoped Topology

namespace MO407222

open Square

private def HasStoredEdge (f : Fin 4 → Fin 4) (a b : Fin 4) : Prop :=
  ∃ i : Fin 4, (f i = a ∧ f (i + 1) = b) ∨ (f i = b ∧ f (i + 1) = a)

private instance (f : Fin 4 → Fin 4) (a b : Fin 4) : Decidable (HasStoredEdge f a b) :=
  inferInstanceAs (Decidable (∃ i : Fin 4, (f i = a ∧ f (i + 1) = b) ∨ (f i = b ∧ f (i + 1) = a)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem square_order_cases : ∀ f : Fin 4 → Fin 4, Function.Injective f →
    (∀ a b : Fin 4, HasStoredEdge f a b ↔ a + 1 = b ∨ b + 1 = a) ∨
      (HasStoredEdge f 0 2 ∧ HasStoredEdge f 1 3) := by
  decide

set_option maxRecDepth 4096 in
private theorem square_vertex_pair_cases : ∀ a b : Fin 4, a ≠ b →
    (a + 1 = b ∨ b + 1 = a) ∨
      (a = 0 ∧ b = 2 ∨ a = 2 ∧ b = 0) ∨ (a = 1 ∧ b = 3 ∨ a = 3 ∧ b = 1) := by
  decide

private noncomputable def storedEdges (f : Fin 4 → Fin 4) : Set Plane :=
  ⋃ i : Fin 4, segment ℝ (sqV (f i)) (sqV (f (i + 1)))

private theorem segment_subset_storedEdges {f : Fin 4 → Fin 4} {a b : Fin 4}
    (h : HasStoredEdge f a b) : segment ℝ (sqV a) (sqV b) ⊆ storedEdges f := by
  obtain ⟨i, hi⟩ := h
  intro p hp
  refine mem_iUnion.mpr ⟨i, ?_⟩
  rcases hi with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · simpa only [h₁, h₂] using hp
  · simpa only [h₁, h₂, segment_symm ℝ (sqV b) (sqV a)] using hp

private theorem storedEdges_cyclic {f : Fin 4 → Fin 4}
    (h : ∀ a b : Fin 4, HasStoredEdge f a b ↔ a + 1 = b ∨ b + 1 = a) :
    storedEdges f = frontier sqReg := by
  rw [sqReg_frontier]
  apply Subset.antisymm
  · intro p hp
    obtain ⟨i, hi⟩ := mem_iUnion.mp hp
    have he := (h (f i) (f (i + 1))).mp ⟨i, Or.inl ⟨rfl, rfl⟩⟩
    rcases he with he | he
    · rw [← he] at hi
      exact edge_subset_frontier _ hi
    · rw [segment_symm, ← he] at hi
      exact edge_subset_frontier _ hi
  · intro p hp
    obtain ⟨i, hi⟩ := mem_iUnion.mp (frontier_subset_edges hp)
    exact segment_subset_storedEdges ((h i (i + 1)).mpr (Or.inl rfl)) hi

private theorem near_zero_coord {p : Plane} (hp : p ∈ Metric.ball (0 : Plane) (1 / 3)) :
    |p.1| < 1 / 3 ∧ |p.2| < 1 / 3 := by
  rw [Metric.mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff, Real.norm_eq_abs, Real.norm_eq_abs] at hp
  exact hp

private theorem segment_horizontal {p : Plane} :
    p ∈ segment ℝ (sqV 0) (sqV 2) → p.2 = 0 := by
  rw [Square.mem_segment_iff]
  rintro ⟨t, _, rfl⟩
  simp [sqV]

private theorem segment_vertical {p : Plane} :
    p ∈ segment ℝ (sqV 1) (sqV 3) → p.1 = 0 := by
  rw [Square.mem_segment_iff]
  rintro ⟨t, _, rfl⟩
  simp [sqV]

private theorem storedEdges_at_crossing {f : Fin 4 → Fin 4} (hf : Function.Injective f)
    (hh : HasStoredEdge f 0 2) (hv : HasStoredEdge f 1 3) {p : Plane}
    (hp : p ∈ Metric.ball (0 : Plane) (1 / 3)) :
    p ∈ storedEdges f ↔ p.1 = 0 ∨ p.2 = 0 := by
  obtain ⟨hx, hy⟩ := near_zero_coord hp
  constructor
  · intro h
    obtain ⟨i, hi⟩ := mem_iUnion.mp h
    have hne : f i ≠ f (i + 1) := hf.ne ((by decide : ∀ j : Fin 4, j ≠ j + 1) i)
    have hn : p ∈ sqOpen := by
      refine ⟨(abs_add_le _ _).trans_lt (by linarith), ?_⟩
      rw [sub_eq_add_neg]
      exact (abs_add_le _ _).trans_lt (by rw [abs_neg]; linarith)
    rcases square_vertex_pair_cases _ _ hne with (he | he) | ((⟨ha,hb⟩ | ⟨ha,hb⟩) | (⟨ha,hb⟩ | ⟨ha,hb⟩))
    · rw [← he] at hi
      exact ((edge_subset_frontier _ hi).2 hn).elim
    · rw [segment_symm, ← he] at hi
      exact ((edge_subset_frontier _ hi).2 hn).elim
    · exact Or.inr (segment_horizontal (by simpa only [ha, hb] using hi))
    · exact Or.inr (segment_horizontal (by simpa only [ha, hb, segment_symm ℝ (sqV 2) (sqV 0)] using hi))
    · exact Or.inl (segment_vertical (by simpa only [ha, hb] using hi))
    · exact Or.inl (segment_vertical (by simpa only [ha, hb, segment_symm ℝ (sqV 3) (sqV 1)] using hi))
  · rintro (hx₀ | hy₀)
    · apply segment_subset_storedEdges hv
      rw [Square.mem_segment_iff]
      have hy' := abs_lt.mp hy
      refine ⟨(1 - p.2) / 2, ⟨by linarith, by linarith⟩, Prod.ext ?_ ?_⟩
      · simpa [sqV] using hx₀.symm
      · simp [sqV]
        ring
    · apply segment_subset_storedEdges hh
      rw [Square.mem_segment_iff]
      have hx' := abs_lt.mp hx
      refine ⟨(1 - p.1) / 2, ⟨by linarith, by linarith⟩, Prod.ext ?_ ?_⟩
      · simp [sqV]
        ring
      · simpa [sqV] using hy₀.symm

private theorem square_cyclic_of_disk {K : Set Plane} (disk : Nonempty (K ≃ₜ ↥(windowBox 1)))
    (hreg : closure (_root_.interior K) = K) {f : Fin 4 → Fin 4} (hf : Function.Injective f)
    (hfront : frontier K = storedEdges f) :
    ∀ a b : Fin 4, HasStoredEdge f a b ↔ a + 1 = b ∨ b + 1 = a := by
  rcases square_order_cases f hf with h | ⟨hh, hv⟩
  · exact h
  · exfalso
    apply disk_frontier_not_axes disk hreg (r := 1 / 3) (by norm_num)
    intro p hp
    rw [hfront]
    exact storedEdges_at_crossing hf hh hv hp

private theorem square_region_identified {K : Set Plane} (disk : Nonempty (K ≃ₜ ↥(windowBox 1)))
    (hreg : closure (_root_.interior K) = K) (hcompact : IsCompact K)
    (hfront : frontier K = frontier sqReg) : K = sqReg := by
  have hne : K.Nonempty := by
    obtain ⟨e⟩ := disk
    have hz : (0 : Plane) ∈ windowBox 1 := by norm_num [windowBox, Prod.le_def]
    exact ⟨(e.symm ⟨0, hz⟩ : K), (e.symm ⟨0, hz⟩).property⟩
  exact eq_of_frontier_eq_of_convex hcompact.isClosed hreg hcompact.isBounded hne
    sqReg_closed sqReg_convex ⟨0, sqReg_zero_mem_interior⟩ sqReg_bounded sqReg_closure_interior
    hfront

private theorem sqV_complex (i : Fin 4) :
    Complex.equivRealProd.symm (sqV i) = Complex.I ^ i.val := by
  fin_cases i <;> apply Complex.ext <;>
    norm_num [sqV, Complex.I_sq, Complex.I_pow_three]

private theorem fourthRoots_eq : {z : ℂ | z ^ 4 = 1} =
    range (fun i : Fin 4 => Complex.equivRealProd.symm (sqV i)) := by
  ext z
  constructor
  · intro hz
    obtain ⟨j, hj, hje⟩ := Complex.isPrimitiveRoot_I.eq_pow_of_pow_eq_one hz
    exact ⟨⟨j, hj⟩, (sqV_complex ⟨j, hj⟩).trans hje⟩
  · rintro ⟨i, rfl⟩
    change (Complex.equivRealProd.symm (sqV i)) ^ 4 = 1
    rw [sqV_complex, ← pow_mul, mul_comm i.val, pow_mul, Complex.I_pow_four, one_pow]

noncomputable def squareSimilarity (c s : ℂ) (hs : s ≠ 0) : Plane ≃ᵃ[ℝ] Plane :=
  cartesianSimilarity c s hs

theorem squareSimilarity_apply (c s : ℂ) (hs : s ≠ 0) (p : Plane) :
    squareSimilarity c s hs p = Complex.equivRealProd (c + s * Complex.equivRealProd.symm p) := rfl

private theorem square_vertices_image {t : Tile} {c s : ℂ} (hs : s ≠ 0)
    (hv : range (fun j => Complex.equivRealProd.symm (t.polygon j)) =
      (fun z : ℂ => c + s * z) '' {z : ℂ | z ^ 4 = 1}) :
    range t.polygon = squareSimilarity c s hs '' range sqV := by
  rw [fourthRoots_eq] at hv
  have hh := congrArg (fun C : Set ℂ => Complex.equivRealProd '' C) hv
  rw [← range_comp', image_image, ← range_comp'] at hh
  rw [← range_comp']
  simpa only [Equiv.apply_symm_apply, squareSimilarity_apply] using hh

private theorem normalized_square (t : Tile) (hn : t.sideCount = 4)
    (hcompact : IsCompact t.region) (F : Plane ≃ᵃ[ℝ] Plane)
    (hV : range t.polygon = F '' range sqV) :
    t.region = F '' sqReg ∧
      range (t.polygon.edgeSet ℝ) = range (fun j => F '' sqPoly.edgeSet ℝ j) := by
  obtain ⟨n, hn', p, hp, hg, region, disk, hreg, hboundary⟩ := t
  change n = 4 at hn
  subst n
  change range p = F '' range sqV at hV
  change region = F '' sqReg ∧
    range (p.edgeSet ℝ) = range (fun j => F '' sqPoly.edgeSet ℝ j)
  let e := F.toContinuousAffineEquiv.toHomeomorph
  let K := e.symm '' region
  have hf (i : Fin 4) : ∃ j, F (sqV j) = p i := by
    have hi : p i ∈ F '' range sqV := hV ▸ mem_range_self i
    obtain ⟨p', ⟨j, rfl⟩, h⟩ := hi
    exact ⟨j, h⟩
  choose f hf using hf
  have hf_inj : Function.Injective f := by
    intro i j hij
    exact hp ((hf i).symm.trans ((congrArg (fun k => F (sqV k)) hij).trans (hf j)))
  have hnormalized (i : Fin 4) : F.symm (p i) = sqV (f i) := by
    rw [← hf i, F.symm_apply_apply]
  have hmap (i : Fin 4) :
      e.symm '' p.edgeSet ℝ i = segment ℝ (sqV (f i)) (sqV (f (i + 1))) := by
    rw [Polygon.edgeSet, affineSegment_eq_segment, finRotate_four]
    change F.symm.toAffineMap '' segment ℝ (p i) (p (i + 1)) = _
    rw [image_segment]
    exact congrArg₂ (segment ℝ) (hnormalized i) (hnormalized (i + 1))
  have hfront : frontier K = storedEdges f := by
    rw [← e.symm.image_frontier, hboundary, Polygon.boundary, image_iUnion]
    exact congrArg (fun g : Fin 4 → Set Plane => ⋃ i, g i) (funext hmap)
  have hKdisk : Nonempty (K ≃ₜ ↥(windowBox 1)) := by
    obtain ⟨E⟩ := disk
    exact ⟨(e.symm.image region).symm.trans E⟩
  have hKreg : closure (_root_.interior K) = K := by
    rw [← e.symm.image_interior, ← e.symm.image_closure, hreg]
  have hc := square_cyclic_of_disk hKdisk hKreg hf_inj hfront
  have hK := square_region_identified hKdisk hKreg (hcompact.image e.symm.continuous)
    (hfront.trans (storedEdges_cyclic hc))
  have hcancel (U : Set Plane) : e '' (e.symm '' U) = U := by
    rw [image_image]
    simp
  have hstandard (i : Fin 4) :
      sqPoly.edgeSet ℝ i = segment ℝ (sqV i) (sqV (i + 1)) := by
    rw [Polygon.edgeSet, finRotate_four, affineSegment_eq_segment]
    rfl
  refine ⟨(hcancel region).symm.trans (congrArg (fun X : Set Plane => e '' X) hK), ?_⟩
  ext U
  constructor
  · rintro ⟨i, rfl⟩
    have he := (hc (f i) (f (i + 1))).mp ⟨i, Or.inl ⟨rfl, rfl⟩⟩
    have hm := hmap i
    obtain ⟨j, hj⟩ : ∃ j, e.symm '' p.edgeSet ℝ i = sqPoly.edgeSet ℝ j := by
      rcases he with he | he
      · refine ⟨f i, ?_⟩
        rwa [hstandard, he]
      · refine ⟨f (i + 1), ?_⟩
        rw [hstandard, he, segment_symm]
        exact hm
    exact ⟨j, (congrArg (fun X : Set Plane => e '' X) hj.symm).trans (hcancel _)⟩
  · rintro ⟨j, rfl⟩
    obtain ⟨i, hi⟩ := (hc j (j+1)).mpr (Or.inl rfl)
    have hm : e.symm '' p.edgeSet ℝ i = sqPoly.edgeSet ℝ j := by
      rw [hmap, hstandard]
      rcases hi with h₁ | h₂
      · simp only [h₁.1, h₁.2]
      · simp only [h₂.1, h₂.2, segment_symm ℝ (sqV (j + 1)) (sqV j)]
    exact ⟨i, (hcancel _).symm.trans (congrArg (fun X : Set Plane => e '' X) hm)⟩

theorem regularGrid_four_tile_chart {T : PlaneTiling} (h : T.regularGrid 4)
    (i : T.Cell) {c s : ℂ} (hs : s ≠ 0)
    (hv : range (fun j => Complex.equivRealProd.symm ((T.tile i).polygon j)) =
      (fun z : ℂ => c + s * z) '' {z : ℂ | z ^ 4 = 1}) :
    (T.tile i).region = squareSimilarity c s hs '' sqReg ∧
      range ((T.tile i).polygon.edgeSet ℝ) =
        range (fun j => squareSimilarity c s hs '' sqPoly.edgeSet ℝ j) :=
  normalized_square (T.tile i) (regularGrid_sideCount (by decide) h i) (region_isCompact T i) _
    (square_vertices_image hs hv)

private theorem sqReg_eq_convexHull : sqReg = convexHull ℝ (range sqV) := by
  refine Subset.antisymm ?_ (convexHull_min ?_ sqReg_convex)
  · intro p hp
    let C := convexHull ℝ (range sqV)
    have h0 : (0 : Plane) ∈ C := by
      apply (convex_convexHull ℝ _).segment_subset
        (subset_convexHull ℝ _ (mem_range_self (0 : Fin 4)))
        (subset_convexHull ℝ _ (mem_range_self (2 : Fin 4)))
      rw [Square.mem_segment_iff, show sqV 0 = (1, 0) from rfl, show sqV 2 = (-1, 0) from rfl]
      refine ⟨1 / 2, by norm_num, Prod.ext ?_ ?_⟩ <;> norm_num
    let a : Fin 4 := if 0 ≤ p.1 then 0 else 2
    let b : Fin 4 := if 0 ≤ p.2 then 1 else 3
    have ha : |p.1| • sqV a = (p.1, 0) := by
      by_cases h : 0 ≤ p.1
      · simp [a, h, sqV, abs_of_nonneg h]
      · simp [a, h, sqV, abs_of_neg (lt_of_not_ge h)]
    have hb : |p.2| • sqV b = (0, p.2) := by
      by_cases h : 0 ≤ p.2
      · simp [b, h, sqV, abs_of_nonneg h]
      · simp [b, h, sqV, abs_of_neg (lt_of_not_ge h)]
    have hw : 0 ≤ 1 - |p.1| - |p.2| := by
      change |p.1 + p.2| ≤ 1 ∧ |p.1 - p.2| ≤ 1 at hp
      have h := max_le hp.1 hp.2
      rw [← abs_add_abs_eq_max] at h
      linarith
    have hm : p ∈ convexHull ℝ C := by
      refine mem_convexHull_of_exists_fintype ![|p.1|, |p.2|, 1 - |p.1| - |p.2|]
        ![sqV a, sqV b, (0 : Plane)] ?_ ?_ ?_ ?_
      · intro i
        fin_cases i
        · exact abs_nonneg _
        · exact abs_nonneg _
        · exact hw
      · rw [Fin.sum_univ_three]
        change |p.1| + |p.2| + (1 - |p.1| - |p.2|) = 1
        ring
      · intro i
        fin_cases i
        · exact subset_convexHull ℝ _ (mem_range_self a)
        · exact subset_convexHull ℝ _ (mem_range_self b)
        · exact h0
      · rw [Fin.sum_univ_three]
        change |p.1| • sqV a + |p.2| • sqV b + (1 - |p.1| - |p.2|) • (0 : Plane) = p
        rw [ha, hb, smul_zero, add_zero]
        simp
    rwa [(convex_convexHull ℝ (range sqV)).convexHull_eq] at hm
  · rintro _ ⟨i, rfl⟩
    exact sqV_mem i

theorem regularGrid_four_region_eq_convexHull {T : PlaneTiling} (h : T.regularGrid 4)
    (i : T.Cell) : (T.tile i).region = convexHull ℝ (range (T.tile i).polygon) := by
  obtain ⟨r, hr, htiles⟩ := h.2
  obtain ⟨c, s, hs, hv⟩ := htiles i
  have hs₀ : s ≠ 0 := by
    intro hz
    rw [hz, norm_zero] at hs
    exact hr.ne' hs.symm
  let F := squareSimilarity c s hs₀
  have hreg : (T.tile i).region = F '' sqReg := (regularGrid_four_tile_chart h i hs₀ hv).1
  rw [hreg, sqReg_eq_convexHull, square_vertices_image hs₀ hv]
  exact F.toAffineMap.image_convexHull _

theorem regularGrid_four_uniformTileBounds {T : PlaneTiling} (h : T.regularGrid 4) :
    Nonempty (UniformTileBounds T) :=
  regularGrid_uniformTileBounds_of_convexHull (by decide) h (regularGrid_four_region_eq_convexHull h)

private def complexVertices (t : Tile) : Set ℂ :=
  range (fun j => Complex.equivRealProd.symm (t.polygon j))

private theorem image_complexVertices (t : Tile) :
    Complex.equivRealProd '' complexVertices t = range t.polygon := by
  rw [complexVertices, ← range_comp']
  simp only [Equiv.apply_symm_apply]

private def squareVertices (c s : ℂ) : Set ℂ :=
  (fun z => c + s * z) '' {z : ℂ | z ^ 4 = 1}

private theorem squareVertices_rotate (c s w : ℂ) (hw : w ^ 4 = 1) :
    squareVertices c (s * w) = squareVertices c s := by
  have hw₀ : w ≠ 0 := by intro h; simp [h] at hw
  ext z
  constructor
  · rintro ⟨p, hp, rfl⟩
    change p ^ 4 = 1 at hp
    refine ⟨w * p, ?_, by ring⟩
    change (w * p) ^ 4 = 1
    rw [mul_pow, hp, hw, one_mul]
  · rintro ⟨p, hp, rfl⟩
    change p ^ 4 = 1 at hp
    refine ⟨p / w, ?_, ?_⟩
    · change (p / w) ^ 4 = 1
      rw [div_pow, hp, hw, div_one]
    · change c + (s * w) * (p / w) = c + s * p
      have he : w * (p / w) = p := (mul_comm _ _).trans (div_mul_cancel₀ _ hw₀)
      rw [mul_assoc, he]

private theorem square_side_pow (k : Fin 4) : Complex.I ^ (k + 1 : Fin 4).val = Complex.I ^ k.val * Complex.I := by
  fin_cases k
  · exact pow_succ _ _
  · exact pow_succ _ _
  · exact pow_succ _ _
  · change Complex.I ^ 0 = Complex.I ^ 3 * Complex.I
    rw [← pow_succ, Complex.I_pow_four, pow_zero]

private theorem chart_edge_segment (c s : ℂ) (hs : s ≠ 0) (k : Fin 4) :
    squareSimilarity c s hs '' sqPoly.edgeSet ℝ k =
      segment ℝ (Complex.equivRealProd (c + s * Complex.I ^ k.val))
        (Complex.equivRealProd (c + (s * Complex.I ^ k.val) * Complex.I)) := by
  rw [Polygon.edgeSet, affineSegment_eq_segment, finRotate_four]
  change (squareSimilarity c s hs).toAffineMap '' segment ℝ (sqV k) (sqV (k + 1)) = _
  rw [image_segment]
  change segment ℝ (squareSimilarity c s hs (sqV k)) (squareSimilarity c s hs (sqV (k + 1))) = _
  simp only [squareSimilarity_apply, sqV_complex, square_side_pow, mul_assoc]

private theorem I_ne_one : Complex.I ≠ 1 := by
  intro h
  have hh := congrArg Complex.re h
  norm_num at hh

private theorem square_across_chart {T : PlaneTiling} (h : T.regularGrid 4)
    (i : T.Cell) {c s : ℂ} (hs : s ≠ 0) (hi : complexVertices (T.tile i) = squareVertices c s)
    (k : Fin 4) :
    ∃ j : T.Cell, j ≠ i ∧
      complexVertices (T.tile j) =
        squareVertices (c + s * Complex.I ^ k.val + (s * Complex.I ^ k.val) * Complex.I) s := by
  let F := squareSimilarity c s hs
  have hf := (regularGrid_four_tile_chart h i hs hi).2
  obtain ⟨a, ha⟩ : ∃ a, (T.tile i).polygon.edgeSet ℝ a = F '' sqPoly.edgeSet ℝ k := by
    have he : (F '' sqPoly.edgeSet ℝ k) ∈ range ((T.tile i).polygon.edgeSet ℝ) :=
      hf.symm ▸ mem_range_self k
    exact he
  obtain ⟨j, b, hji, hab⟩ := h.1 i a
  obtain ⟨r, hr, htiles⟩ := h.2
  obtain ⟨d, t, ht, hvj⟩ := htiles j
  have ht₀ : t ≠ 0 := by
    intro hz
    rw [hz, norm_zero] at ht
    exact hr.ne' ht.symm
  let G := squareSimilarity d t ht₀
  have hg := (regularGrid_four_tile_chart h j ht₀ hvj).2
  obtain ⟨l, hl⟩ : ∃ l, G '' sqPoly.edgeSet ℝ l = (T.tile j).polygon.edgeSet ℝ b := by
    have he : (T.tile j).polygon.edgeSet ℝ b ∈ range (fun l => G '' sqPoly.edgeSet ℝ l) :=
      hg ▸ mem_range_self b
    exact he
  have hseg : F '' sqPoly.edgeSet ℝ k = G '' sqPoly.edgeSet ℝ l :=
    ha.symm.trans (hab.trans hl.symm)
  change squareSimilarity c s hs '' sqPoly.edgeSet ℝ k =
    squareSimilarity d t ht₀ '' sqPoly.edgeSet ℝ l at hseg
  rw [chart_edge_segment, chart_edge_segment] at hseg
  let u := s * Complex.I ^ k.val
  let v := t * Complex.I ^ l.val
  have hu : u ≠ 0 := mul_ne_zero hs (pow_ne_zero _ Complex.I_ne_zero)
  have hv : v ≠ 0 := mul_ne_zero ht₀ (pow_ne_zero _ Complex.I_ne_zero)
  have hn (x y : ℂ) (hy : y ≠ 0) :
      Complex.equivRealProd (x + y) ≠ Complex.equivRealProd (x + y * Complex.I) := by
    intro he
    have h₁ := Complex.equivRealProd.injective he
    have hm : y * (Complex.I - 1) = 0 := by linear_combination -h₁
    exact (mul_ne_zero hy (sub_ne_zero.mpr I_ne_one)) hm
  have hends := segment_endpoints (hn c u hu) (hn d v hv) hseg
  have hpow (m : ℕ) : (Complex.I ^ m) ^ 4 = 1 := by
    rw [← pow_mul, mul_comm m, pow_mul, Complex.I_pow_four, one_pow]
  have hrotU : squareVertices c u = squareVertices c s := squareVertices_rotate c s _ (hpow _)
  have hrotV : squareVertices d v = squareVertices d t := squareVertices_rotate d t _ (hpow _)
  change complexVertices (T.tile j) = squareVertices d t at hvj
  refine ⟨j, hji, ?_⟩
  change complexVertices (T.tile j) = squareVertices (c + u + u * Complex.I) s
  rcases hends with hSame | hFlip
  · have h₁ := Complex.equivRealProd.injective hSame.1
    have h₂ := Complex.equivRealProd.injective hSame.2
    have hmul : (v - u) * (Complex.I - 1) = 0 := by linear_combination h₂ - h₁
    have huv : v = u := sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr I_ne_one))
    have hdc : d = c := by linear_combination h₁ - huv
    have heq : complexVertices (T.tile j) = complexVertices (T.tile i) := by
      rw [hvj, ← hrotV, hdc, huv, hrotU, hi]
    exfalso
    apply hji
    apply region_injective T
    change (T.tile j).region = (T.tile i).region
    rw [regularGrid_four_region_eq_convexHull h j, regularGrid_four_region_eq_convexHull h i,
      ← image_complexVertices, ← image_complexVertices, heq]
  · have h₁ := Complex.equivRealProd.injective hFlip.1
    have h₂ := Complex.equivRealProd.injective hFlip.2
    have hmul : (v + u) * (Complex.I - 1) = 0 := by linear_combination h₂ - h₁
    have huv : v = -u := eq_neg_of_add_eq_zero_left
      ((mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr I_ne_one))
    have hdc : d = c + u + u * Complex.I := by linear_combination h₁ - huv
    rw [hvj, ← hrotV, huv, show -u = u * (-1) by ring,
      squareVertices_rotate _ _ _ (by norm_num), hdc]
    exact squareVertices_rotate _ _ _ (hpow _)

private def HasSquareAt (T : PlaneTiling) (s c : ℂ) : Prop :=
  ∃ i, complexVertices (T.tile i) = squareVertices c s

private noncomputable def squareSideOffset (s : ℂ) (k : Fin 4) : ℂ :=
  s * Complex.I ^ k.val + (s * Complex.I ^ k.val) * Complex.I

private theorem square_center_step {T : PlaneTiling} (h : T.regularGrid 4)
    {s c : ℂ} (hs : s ≠ 0) (hc : HasSquareAt T s c) (k : Fin 4) :
    HasSquareAt T s (c + squareSideOffset s k) := by
  obtain ⟨i, hi⟩ := hc
  obtain ⟨j, _, hj⟩ := square_across_chart h i hs hi k
  exact ⟨j, by simpa only [squareSideOffset, add_assoc] using hj⟩

private theorem square_offsets (s : ℂ) :
    squareSideOffset s 0 = s * (1 + Complex.I) ∧
    squareSideOffset s 2 = -(s * (1 + Complex.I)) ∧
    squareSideOffset s 3 = s * (1 - Complex.I) ∧
    squareSideOffset s 1 = -(s * (1 - Complex.I)) := by
  have hI : Complex.I * Complex.I = -1 := by simpa only [pow_two] using Complex.I_sq
  refine ⟨?_, ?_, ?_, ?_⟩
  · change s * Complex.I ^ 0 + (s * Complex.I ^ 0) * Complex.I = _
    rw [pow_zero, mul_one]
    ring
  · change s * Complex.I ^ 2 + (s * Complex.I ^ 2) * Complex.I = _
    rw [Complex.I_sq]
    ring
  · change s * Complex.I ^ 3 + (s * Complex.I ^ 3) * Complex.I = _
    rw [Complex.I_pow_three, mul_assoc s (-Complex.I), neg_mul, hI]
    ring
  · change s * Complex.I ^ 1 + (s * Complex.I ^ 1) * Complex.I = _
    rw [pow_one, mul_assoc s Complex.I, hI]
    ring

private def squareCenterTranslationGroup (T : PlaneTiling) (s : ℂ) : AddSubgroup ℂ where
  carrier := { w | ∀ c, HasSquareAt T s (c + w) ↔ HasSquareAt T s c }
  zero_mem' := by simp
  add_mem' {v w} hv hw c := by
    rw [← add_assoc]
    exact (hw (c + v)).trans (hv c)
  neg_mem' {v} hv c := by
    have h := (hv (c + -v)).symm
    simpa only [add_assoc, neg_add_cancel, add_zero] using h

private theorem square_period_generators {T : PlaneTiling} (h : T.regularGrid 4) {s : ℂ} (hs : s ≠ 0) :
    s * (1 + Complex.I) ∈ squareCenterTranslationGroup T s ∧
      s * (1 - Complex.I) ∈ squareCenterTranslationGroup T s := by
  obtain ⟨h₀, h₂, h₃, h₁⟩ := square_offsets s
  have hgen (w : ℂ) (i j : Fin 4) (hi : squareSideOffset s i = w)
      (hj : squareSideOffset s j = -w) : w ∈ squareCenterTranslationGroup T s := by
    intro c
    refine ⟨fun hc => ?_, fun hc => ?_⟩
    · have hstep := square_center_step h hs hc j
      rwa [hj, add_assoc, add_neg_cancel, add_zero] at hstep
    · simpa only [hi] using square_center_step h hs hc i
  exact ⟨hgen _ 0 2 h₀ h₂, hgen _ 3 1 h₃ h₁⟩

private theorem square_center_as_combination (s : ℂ) (i : ℤ × ℤ) :
    s * Complex.equivRealProd.symm (sqCenter i) =
      i.1 • (s * (1 + Complex.I)) + i.2 • (s * (1 - Complex.I)) := by
  have hcenter : Complex.equivRealProd.symm (sqCenter i) =
      (i.1 : ℂ) * (1 + Complex.I) + (i.2 : ℂ) * (1 - Complex.I) := by
    rw [Complex.equivRealProd_symm_apply]
    simp only [sqCenter]
    push_cast
    ring
  rw [hcenter, ← Int.cast_smul_eq_zsmul ℂ i.1, ← Int.cast_smul_eq_zsmul ℂ i.2]
  simp only [smul_eq_mul]
  ring

private theorem square_chart_translate (c s : ℂ) (hs : s ≠ 0) (w : ℂ) (X : Set Plane) :
    squareSimilarity (c + w) s hs '' X =
      (fun p => Complex.equivRealProd w + p) '' (squareSimilarity c s hs '' X) := by
  rw [image_image]
  have he (p : Plane) :
      squareSimilarity (c + w) s hs p = Complex.equivRealProd w + squareSimilarity c s hs p := by
    simp only [squareSimilarity_apply]
    change Complex.equivRealProd (c + w + s * Complex.equivRealProd.symm p) =
      Complex.equivRealProd (w + (c + s * Complex.equivRealProd.symm p))
    congr 1
    abel
  simp only [he]

private theorem square_chart_covers (c s : ℂ) (hs : s ≠ 0) (p : Plane) :
    ∃ i : ℤ × ℤ, p ∈ squareSimilarity (c + s * Complex.equivRealProd.symm (sqCenter i)) s hs '' sqReg := by
  obtain ⟨q, rfl⟩ := (squareSimilarity c s hs).surjective p
  obtain ⟨i, a, ha, hq⟩ := mem_iUnion.mp
    (show q ∈ ⋃ i, sqRegAt i from sqTiling_covers.symm ▸ mem_univ q)
  refine ⟨i, a, ha, ?_⟩
  rw [← hq, shiftHomeo_apply, squareSimilarity_apply, squareSimilarity_apply]
  change Complex.equivRealProd (c + s * Complex.equivRealProd.symm (sqCenter i) +
      s * Complex.equivRealProd.symm a) =
    Complex.equivRealProd (c + s * (Complex.equivRealProd.symm (sqCenter i) + Complex.equivRealProd.symm a))
  congr 1
  ring

theorem regularGrid_four_period_lattice {T : PlaneTiling} (h : T.regularGrid 4) :
    ∃ L : AddSubgroup Plane, (∀ v ∈ L, IsPeriod T v) ∧
      ∃ R : ℝ, ∀ p : Plane, ∃ v ∈ L, dist p v ≤ R := by
  obtain ⟨i, _⟩ := mem_iUnion.mp (show (0 : Plane) ∈ ⋃ i, (T.tile i).region from
    T.covers.symm ▸ mem_univ _)
  obtain ⟨r, hr, htiles⟩ := h.2
  obtain ⟨c, s, hs, hvertices⟩ := htiles i
  have hs₀ : s ≠ 0 := by
    intro hzero
    rw [hzero, norm_zero] at hs
    exact hr.ne' hs.symm
  let Lc := AddSubgroup.zmultiples (s * (1 + Complex.I)) ⊔
    AddSubgroup.zmultiples (s * (1 - Complex.I))
  let toPlane := Complex.equivRealProdAddHom.toAddMonoidHom
  let L := Lc.map toPlane
  have hL : Lc ≤ squareCenterTranslationGroup T s := by
    obtain ⟨ha, hb⟩ := square_period_generators h hs₀
    exact sup_le (AddSubgroup.zmultiples_le.mpr ha) (AddSubgroup.zmultiples_le.mpr hb)
  have hcenter (u : ℤ × ℤ) : s * Complex.equivRealProd.symm (sqCenter u) ∈ Lc := by
    rw [square_center_as_combination]
    exact AddSubgroup.add_mem_sup (AddSubgroup.mem_zmultiples_iff.mpr ⟨u.1, rfl⟩)
      (AddSubgroup.mem_zmultiples_iff.mpr ⟨u.2, rfl⟩)
  have hreal (w : ℂ) (hw : w ∈ Lc) : HasSquareAt T s (c + w) := by
    have hh := hL hw
    change ∀ d, HasSquareAt T s (d + w) ↔ HasSquareAt T s d at hh
    exact (hh c).mpr ⟨i, hvertices⟩
  refine ⟨L, ?_, ?_⟩
  · intro v hv j
    obtain ⟨w, hw, rfl⟩ := AddSubgroup.mem_map.mp hv
    have hint : (_root_.interior (T.tile j).region).Nonempty := by
      rw [← closure_nonempty_iff, (T.tile j).regularRegion]
      exact tile_region_nonempty _
    obtain ⟨p, hp⟩ := hint
    obtain ⟨u, hu⟩ := square_chart_covers c s hs₀ p
    let z := s * Complex.equivRealProd.symm (sqCenter u)
    obtain ⟨j', hj'⟩ := hreal z (hcenter u)
    have hreg := (regularGrid_four_tile_chart h j' hs₀ hj').1
    have hp' : p ∈ (T.tile j').region := hreg.symm ▸ hu
    have hjj' := tile_eq_of_mem_interior_mem hp hp'
    obtain ⟨k, hk⟩ := hreal (z + w) (Lc.add_mem (hcenter u) hw)
    have hreg' := (regularGrid_four_tile_chart h k hs₀ hk).1
    refine ⟨k, ?_⟩
    rw [hjj', hreg', hreg, ← add_assoc, square_chart_translate]
    rfl
  · have hsquare : IsCompact sqReg := Metric.isCompact_of_isClosed_isBounded sqReg_closed sqReg_bounded
    have hbdd : Bornology.IsBounded (squareSimilarity 0 s hs₀ '' sqReg) :=
      (hsquare.image (squareSimilarity 0 s hs₀).continuous_of_finiteDimensional).isBounded
    obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : Plane)
    refine ⟨R, fun p => ?_⟩
    obtain ⟨u, hu⟩ := square_chart_covers 0 s hs₀ p
    let z := s * Complex.equivRealProd.symm (sqCenter u)
    refine ⟨toPlane z, AddSubgroup.mem_map.mpr ⟨z, hcenter u, rfl⟩, ?_⟩
    change p ∈ squareSimilarity (0 + z) s hs₀ '' sqReg at hu
    rw [square_chart_translate] at hu
    obtain ⟨q, hq, rfl⟩ := hu
    have hdist : dist q (0 : Plane) ≤ R := hR hq
    change dist (Complex.equivRealProd z + q) (Complex.equivRealProd z) ≤ R
    simpa only [dist_eq_norm, add_sub_cancel_left, sub_zero] using hdist

theorem regularGrid_four_hasMean {T : PlaneTiling} (h : T.regularGrid 4)
    (k : ℕ) (hk : 0 < k) (s : Sampling) : HasMean T s k (spatialAnswer T s k) := by
  obtain ⟨L, hper, hcov⟩ := regularGrid_four_period_lattice h
  obtain ⟨U⟩ := regularGrid_four_uniformTileBounds h
  exact hasMean_spatialAnswer_of_lattice T L hper hcov U k hk s

end MO407222
end MO407222_SquareGrid
section MO407222_HexReference

open Set OMA.S_mo_407222

namespace MO407222

open HexTile

noncomputable def hexToComplex : Plane ≃ₗ[ℝ] ℂ where
  toFun p := ⟨(p.1 + p.2) / 2, (p.1 - p.2) * Real.sqrt 3 / 6⟩
  invFun z := (z.re + Real.sqrt 3 * z.im, z.re - Real.sqrt 3 * z.im)
  left_inv p := by
    have h : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    apply Prod.ext
    · change (p.1 + p.2) / 2 + Real.sqrt 3 * ((p.1 - p.2) * Real.sqrt 3 / 6) = p.1
      linear_combination (p.1 - p.2) / 6 * h
    · change (p.1 + p.2) / 2 - Real.sqrt 3 * ((p.1 - p.2) * Real.sqrt 3 / 6) = p.2
      linear_combination -(p.1 - p.2) / 6 * h
  right_inv z := by
    have h : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    apply Complex.ext
    · change (z.re + Real.sqrt 3 * z.im + (z.re - Real.sqrt 3 * z.im)) / 2 = z.re
      ring
    · change ((z.re + Real.sqrt 3 * z.im) - (z.re - Real.sqrt 3 * z.im)) * Real.sqrt 3 / 6 = z.im
      linear_combination z.im / 3 * h
  map_add' p q := by
    apply Complex.ext <;>
      simp only [Complex.add_re, Complex.add_im, Prod.fst_add, Prod.snd_add] <;> ring
  map_smul' r p := by
    apply Complex.ext <;>
      simp only [Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply] <;> ring

noncomputable def hexRoot : ℂ := ⟨1 / 2, Real.sqrt 3 / 2⟩

theorem hexRoot_sq : hexRoot ^ 2 = hexRoot - 1 := by
  have h : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  apply Complex.ext
  · simp only [pow_two, Complex.mul_re, Complex.sub_re, Complex.one_re, hexRoot]
    linear_combination -h / 4
  · simp only [pow_two, Complex.mul_im, Complex.sub_im, Complex.one_im, hexRoot]
    ring

theorem hexRoot_cube : hexRoot ^ 3 = -1 := by
  rw [pow_succ, hexRoot_sq, sub_mul, one_mul, ← pow_two, hexRoot_sq]
  ring

private theorem hexRoot_pow_four : hexRoot ^ 4 = -hexRoot := by
  rw [pow_succ, hexRoot_cube, neg_one_mul]

private theorem hexRoot_pow_five : hexRoot ^ 5 = 1 - hexRoot := by
  rw [pow_succ, hexRoot_pow_four, neg_mul, ← pow_two, hexRoot_sq]
  ring

theorem hexRoot_primitive : IsPrimitiveRoot hexRoot 6 := by
  refine IsPrimitiveRoot.mk_of_lt _ (by decide) ?_ ?_
  · rw [show 6 = 3 * 2 by decide, pow_mul, hexRoot_cube, neg_one_sq]
  · intro k hk hk'
    interval_cases k <;> intro h <;>
      simp only [pow_one, hexRoot_sq, hexRoot_cube, hexRoot_pow_four, hexRoot_pow_five] at h <;>
      have he := congrArg Complex.re h <;>
      norm_num [Complex.sub_re, hexRoot] at he

theorem hexV_toComplex (i : Fin 6) : hexToComplex (hexV i) = hexRoot ^ i.val := by
  have htab (j : Fin 6) :
      hexRoot ^ j.val = ![1, hexRoot, hexRoot - 1, -1, -hexRoot, 1 - hexRoot] j := by
    fin_cases j
    · exact pow_zero _
    · exact pow_one _
    · exact hexRoot_sq
    · exact hexRoot_cube
    · exact hexRoot_pow_four
    · exact hexRoot_pow_five
  rw [htab]
  fin_cases i <;> apply Complex.ext <;>
    norm_num [hexToComplex, hexV, hexRoot, Complex.sub_re, Complex.sub_im] <;> ring

theorem sixthRoots_eq_hexVertices : {z : ℂ | z ^ 6 = 1} = range (fun i => hexToComplex (hexV i)) := by
  ext z
  constructor
  · intro h
    obtain ⟨i, hi, he⟩ := hexRoot_primitive.eq_pow_of_pow_eq_one h
    exact ⟨⟨i, hi⟩, (hexV_toComplex ⟨i, hi⟩).trans he⟩
  · rintro ⟨i, rfl⟩
    change (hexToComplex (hexV i)) ^ 6 = 1
    rw [hexV_toComplex, ← pow_mul, mul_comm i.val, pow_mul, hexRoot_primitive.pow_eq_one, one_pow]

noncomputable def hexSimilarity (c s : ℂ) (hs : s ≠ 0) : Plane ≃ᵃ[ℝ] Plane :=
  hexToComplex.toAffineEquiv.trans (complexSimilarity c s hs)

theorem hexSimilarity_apply (c s : ℂ) (hs : s ≠ 0) (p : Plane) :
    hexSimilarity c s hs p = Complex.equivRealProd (c + s * hexToComplex p) := rfl

theorem hex_vertices_image {t : Tile} {c s : ℂ} (hs : s ≠ 0)
    (hv : range (fun j => Complex.equivRealProd.symm (t.polygon j)) =
      (fun z : ℂ => c + s * z) '' {z : ℂ | z ^ 6 = 1}) :
    range t.polygon = hexSimilarity c s hs '' range hexV := by
  rw [sixthRoots_eq_hexVertices] at hv
  have hh := congrArg (fun C : Set ℂ => Complex.equivRealProd '' C) hv
  rw [← range_comp', image_image, ← range_comp'] at hh
  rw [← range_comp']
  simpa only [Equiv.apply_symm_apply, hexSimilarity_apply] using hh

theorem hex_shift_toComplex (i : ℤ × ℤ) :
    hexToComplex (Tiling.hexShift i) = i.1 • (1 + hexRoot) + i.2 • (2 - hexRoot) := by
  rw [← Int.cast_smul_eq_zsmul ℂ i.1, ← Int.cast_smul_eq_zsmul ℂ i.2]
  apply Complex.ext
  · simp [hexToComplex, Tiling.hexShift, smul_eq_mul, Complex.mul_re, Complex.sub_re, hexRoot]
    ring
  · simp [hexToComplex, Tiling.hexShift, smul_eq_mul, Complex.mul_im, Complex.sub_im, hexRoot]
    ring

theorem hex_chart_covers (c s : ℂ) (hs : s ≠ 0) (p : Plane) :
    ∃ i : ℤ × ℤ, p ∈ hexSimilarity (c + s * hexToComplex (Tiling.hexShift i)) s hs '' hexReg := by
  obtain ⟨q, rfl⟩ := (hexSimilarity c s hs).surjective p
  obtain ⟨i, a, ha, hq⟩ := mem_iUnion.mp
    (show q ∈ ⋃ i, Tiling.hexRegion i from Tiling.hexTiling_covers.symm ▸ mem_univ q)
  refine ⟨i, a, ha, ?_⟩
  rw [← hq, shiftHomeo_apply, hexSimilarity_apply, hexSimilarity_apply, map_add hexToComplex]
  congr 1
  ring

end MO407222
end MO407222_HexReference
section MO407222_HexFinite

namespace MO407222

def HexStoredEdge (f : Fin 6 → Fin 6) (a b : Fin 6) : Prop :=
  ∃ i : Fin 6, (f i = a ∧ f (i + 1) = b) ∨ (f i = b ∧ f (i + 1) = a)

instance (f : Fin 6 → Fin 6) (a b : Fin 6) : Decidable (HexStoredEdge f a b) :=
  inferInstanceAs (Decidable (∃ i : Fin 6, (f i = a ∧ f (i + 1) = b) ∨ (f i = b ∧ f (i + 1) = a)))

def HexChordsAlternate (a b c d : Fin 6) : Prop :=
  (a < c ∧ c < b ∧ b < d) ∨ (c < a ∧ a < d ∧ d < b)

instance (a b c d : Fin 6) : Decidable (HexChordsAlternate a b c d) :=
  inferInstanceAs (Decidable ((a < c ∧ c < b ∧ b < d) ∨ (c < a ∧ a < d ∧ d < b)))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in

theorem hex_order_cyclic_or_alternating : ∀ f : Equiv.Perm (Fin 6),
    (∀ a b : Fin 6, HexStoredEdge f a b ↔ a + 1 = b ∨ b + 1 = a) ∨
      ∃ a b c d : Fin 6, HexChordsAlternate a b c d ∧ HexStoredEdge f a b ∧ HexStoredEdge f c d := by
  decide

namespace HexFinite

def hexVInt : Fin 6 → ℤ × ℤ := ![(1, 1), (2, -1), (1, -2), (-1, -1), (-2, 1), (-1, 2)]

def chordX (a b : Fin 6) : ℤ := (hexVInt a).2 - (hexVInt b).2
def chordY (a b : Fin 6) : ℤ := (hexVInt b).1 - (hexVInt a).1
def chordC (a b : Fin 6) : ℤ :=
  (hexVInt a).1 * (hexVInt b).2 - (hexVInt b).1 * (hexVInt a).2

def chordDet (a b c d e f : Fin 6) : ℤ :=
  (chordX c d * chordY e f - chordY c d * chordX e f) * chordC a b +
  (chordX e f * chordY a b - chordY e f * chordX a b) * chordC c d +
  (chordX a b * chordY c d - chordY a b * chordX c d) * chordC e f

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem chordDet_zero_only_diameters : ∀ a b c d e f : Fin 6,
    HexChordsAlternate a b c d → e < f → (e, f) ≠ (a, b) → (e, f) ≠ (c, d) →
    chordDet a b c d e f = 0 → b = a + 3 ∧ d = c + 3 ∧ f = e + 3 := by
  decide

def chordVector (a b : Fin 6) : ℤ × ℤ := hexVInt b - hexVInt a

def intDet (u v : ℤ × ℤ) : ℤ := u.1 * v.2 - u.2 * v.1

def crossingDen (a b c d : Fin 6) : ℤ := intDet (chordVector a b) (chordVector c d)

def crossingT (a b c d : Fin 6) : ℚ :=
  intDet (chordVector a c) (chordVector c d) / (crossingDen a b c d : ℚ)

def crossingU (a b c d : Fin 6) : ℚ :=
  intDet (chordVector a c) (chordVector a b) / (crossingDen a b c d : ℚ)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem crossing_numerators : ∀ a b c d : Fin 6, HexChordsAlternate a b c d →
    let D := crossingDen a b c d
    let N := intDet (chordVector a c) (chordVector c d)
    let M := intDet (chordVector a c) (chordVector a b)
    (0 < N ∧ N < D ∧ 0 < M ∧ M < D ∧ 0 < D) ∨
      (D < N ∧ N < 0 ∧ D < M ∧ M < 0 ∧ D < 0) := by
  decide

theorem crossing_parameters (a b c d : Fin 6) (h : HexChordsAlternate a b c d) :
    crossingDen a b c d ≠ 0 ∧
      (0 < crossingT a b c d ∧ crossingT a b c d < 1) ∧
      (0 < crossingU a b c d ∧ crossingU a b c d < 1) := by
  rcases crossing_numerators a b c d h with ⟨ht, ht', hu, hu', hd⟩ | ⟨ht', ht, hu', hu, hd⟩
  · have hd' : (0 : ℚ) < (crossingDen a b c d : ℚ) := by exact_mod_cast hd
    refine ⟨hd.ne', ⟨div_pos (by exact_mod_cast ht) hd', ?_⟩,
      ⟨div_pos (by exact_mod_cast hu) hd', ?_⟩⟩
    · unfold crossingT
      apply (div_lt_iff₀ hd').2
      rw [one_mul]
      exact_mod_cast ht'
    · unfold crossingU
      apply (div_lt_iff₀ hd').2
      rw [one_mul]
      exact_mod_cast hu'
  · have hd' : (crossingDen a b c d : ℚ) < 0 := by exact_mod_cast hd
    refine ⟨hd.ne, ⟨div_pos_of_neg_of_neg (by exact_mod_cast ht) hd', ?_⟩,
      ⟨div_pos_of_neg_of_neg (by exact_mod_cast hu) hd', ?_⟩⟩
    · unfold crossingT
      apply (div_lt_iff_of_neg hd').2
      rw [one_mul]
      exact_mod_cast ht'
    · unfold crossingU
      apply (div_lt_iff_of_neg hd').2
      rw [one_mul]
      exact_mod_cast hu'

end HexFinite

end MO407222
end MO407222_HexFinite
section MO407222_HexOrder

open Set OMA.S_mo_407222
open scoped Topology

namespace MO407222

open HexTile HexFinite

private theorem hexVInt_cast (i : Fin 6) :
    hexV i = (((hexVInt i).1 : ℝ), ((hexVInt i).2 : ℝ)) := by
  fin_cases i <;> norm_num [hexV, hexVInt]

private theorem point_on_chord_line {a b : Fin 6} {p : Plane}
    (hp : p ∈ segment ℝ (hexV a) (hexV b)) :
    (chordX a b : ℝ) * p.1 + (chordY a b : ℝ) * p.2 + (chordC a b : ℝ) = 0 := by
  rw [segment_eq_image_lineMap] at hp
  obtain ⟨t, _, rfl⟩ := hp
  rw [AffineMap.lineMap_apply_module, hexVInt_cast, hexVInt_cast]
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, chordX, chordY, chordC]
  push_cast
  ring

theorem hex_concurrent_chords_are_diameters {a b c d e f : Fin 6} {p : Plane}
    (halt : HexChordsAlternate a b c d) (hef : e < f) (h₁ : (e, f) ≠ (a, b))
    (h₂ : (e, f) ≠ (c, d)) (hp₁ : p ∈ segment ℝ (hexV a) (hexV b))
    (hp₂ : p ∈ segment ℝ (hexV c) (hexV d)) (hp₃ : p ∈ segment ℝ (hexV e) (hexV f)) :
    b = a + 3 ∧ d = c + 3 ∧ f = e + 3 := by
  have h1 := point_on_chord_line hp₁
  have h2 := point_on_chord_line hp₂
  have h3 := point_on_chord_line hp₃
  apply chordDet_zero_only_diameters a b c d e f halt hef h₁ h₂
  have hreal : (chordDet a b c d e f : ℝ) = 0 := by
    unfold chordDet
    push_cast
    linear_combination
      ((chordX c d : ℝ) * (chordY e f : ℝ) - (chordY c d : ℝ) * (chordX e f : ℝ)) * h1 +
      ((chordX e f : ℝ) * (chordY a b : ℝ) - (chordY e f : ℝ) * (chordX a b : ℝ)) * h2 +
      ((chordX a b : ℝ) * (chordY c d : ℝ) - (chordY a b : ℝ) * (chordX c d : ℝ)) * h3
  exact_mod_cast hreal

theorem hex_alternating_chords_cross {a b c d : Fin 6} (halt : HexChordsAlternate a b c d) :
    ∃ p : Plane, p ∈ openSegment ℝ (hexV a) (hexV b) ∧ p ∈ openSegment ℝ (hexV c) (hexV d) ∧
      planeDet (hexV b - hexV a) (hexV d - hexV c) ≠ 0 := by
  obtain ⟨hden, ⟨ht₀, ht₁⟩, ⟨hu₀, hu₁⟩⟩ := crossing_parameters a b c d halt
  let t : ℝ := crossingT a b c d
  let u : ℝ := crossingU a b c d
  have ht : t ∈ Ioo (0 : ℝ) 1 :=
    ⟨by change 0 < (crossingT a b c d : ℝ); exact_mod_cast ht₀,
      by change (crossingT a b c d : ℝ) < 1; exact_mod_cast ht₁⟩
  have hu : u ∈ Ioo (0 : ℝ) 1 :=
    ⟨by change 0 < (crossingU a b c d : ℝ); exact_mod_cast hu₀,
      by change (crossingU a b c d : ℝ) < 1; exact_mod_cast hu₁⟩
  have hd : (crossingDen a b c d : ℝ) ≠ 0 := by exact_mod_cast hden
  have he : AffineMap.lineMap (hexV a) (hexV b) t = AffineMap.lineMap (hexV c) (hexV d) u := by
    rw [AffineMap.lineMap_apply_module', AffineMap.lineMap_apply_module']
    simp only [hexVInt_cast, t, u, crossingT, crossingU, Rat.cast_div, Rat.cast_intCast]
    apply Prod.ext <;>
      simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul] <;>
      field_simp [hd] <;> simp only [crossingDen, chordVector, intDet, Prod.fst_sub, Prod.snd_sub] <;>
      push_cast <;> ring
  refine ⟨AffineMap.lineMap (hexV a) (hexV b) t, lineMap_mem_openSegment ℝ _ _ ht, ?_, ?_⟩
  · rw [he]
    exact lineMap_mem_openSegment ℝ _ _ hu
  · have hde : (crossingDen a b c d : ℝ) = planeDet (hexV b - hexV a) (hexV d - hexV c) := by
      simp only [crossingDen, chordVector, intDet, planeDet, hexVInt_cast, Prod.fst_sub, Prod.snd_sub]
      push_cast
      rfl
    rwa [← hde]

private def lowerEndpoint (f : Fin 6 → Fin 6) (i : Fin 6) : Fin 6 := min (f i) (f (i + 1))
private def upperEndpoint (f : Fin 6 → Fin 6) (i : Fin 6) : Fin 6 := max (f i) (f (i + 1))

private theorem sorted_endpoints_pair (f : Fin 6 → Fin 6) (i : Fin 6) :
    ({lowerEndpoint f i, upperEndpoint f i} : Set (Fin 6)) = {f i, f (i + 1)} := by
  unfold lowerEndpoint upperEndpoint
  rcases le_total (f i) (f (i + 1)) with h | h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h, pair_comm]

private theorem sorted_endpoints_injective {f : Fin 6 → Fin 6} (hf : Function.Injective f) :
    Function.Injective (fun i => (lowerEndpoint f i, upperEndpoint f i)) := by
  intro i j h
  have he : ({f i, f (i + 1)} : Set (Fin 6)) = {f j, f (j + 1)} := by
    rw [← sorted_endpoints_pair f i, ← sorted_endpoints_pair f j]
    exact congrArg (fun ab : Fin 6 × Fin 6 => ({ab.1, ab.2} : Set (Fin 6))) h
  have hfirst : f i ∈ ({f j, f (j + 1)} : Set (Fin 6)) := he ▸ (by simp)
  have hsecond : f (i + 1) ∈ ({f j, f (j + 1)} : Set (Fin 6)) := he ▸ (by simp)
  simp only [mem_insert_iff, mem_singleton_iff] at hfirst hsecond
  rcases hfirst with hfirst | hfirst
  · exact hf hfirst
  · rcases hsecond with hsecond | hsecond
    · exact ((by decide : ∀ x y : Fin 6, x = y + 1 → x + 1 ≠ y) i j (hf hfirst) (hf hsecond)).elim
    · exact add_right_cancel (hf hsecond)

private theorem hexStoredEdge_iff_sorted {f : Fin 6 → Fin 6} {a b : Fin 6} (hab : a ≤ b) :
    HexStoredEdge f a b ↔ ∃ i, (lowerEndpoint f i, upperEndpoint f i) = (a, b) := by
  constructor
  · rintro ⟨i, (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)⟩
    · exact ⟨i, by simp only [lowerEndpoint, upperEndpoint, h₁, h₂, min_eq_left hab, max_eq_right hab]⟩
    · exact ⟨i, by simp only [lowerEndpoint, upperEndpoint, h₁, h₂, min_eq_right hab, max_eq_left hab]⟩
  · rintro ⟨i, hi⟩
    have h₁ := congrArg Prod.fst hi
    have h₂ := congrArg Prod.snd hi
    change min (f i) (f (i + 1)) = a at h₁
    change max (f i) (f (i + 1)) = b at h₂
    refine ⟨i, ?_⟩
    rcases le_total (f i) (f (i + 1)) with h | h
    · rw [min_eq_left h] at h₁
      rw [max_eq_right h] at h₂
      exact Or.inl ⟨h₁, h₂⟩
    · rw [min_eq_right h] at h₁
      rw [max_eq_left h] at h₂
      exact Or.inr ⟨h₂, h₁⟩

private theorem sorted_segment_eq (f : Fin 6 → Fin 6) (i : Fin 6) :
    segment ℝ (hexV (lowerEndpoint f i)) (hexV (upperEndpoint f i)) =
      segment ℝ (hexV (f i)) (hexV (f (i + 1))) := by
  unfold lowerEndpoint upperEndpoint
  rcases le_total (f i) (f (i + 1)) with h | h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h, segment_symm]

private theorem HexChordsAlternate.ordered {a b c d : Fin 6} (h : HexChordsAlternate a b c d) :
    a < b ∧ c < d := by
  rcases h with ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩
  · exact ⟨h₁.trans h₂, h₂.trans h₃⟩
  · exact ⟨h₂.trans h₃, h₁.trans h₂⟩

theorem hex_disk_alternating_requires_three_diameters {f : Fin 6 → Fin 6} (hf : Function.Injective f)
    {K : Set Plane} (disk : Nonempty (K ≃ₜ ↥(windowBox 1))) (hreg : closure (_root_.interior K) = K)
    (hfront : frontier K = ⋃ i : Fin 6, segment ℝ (hexV (f i)) (hexV (f (i + 1))))
    {a b c d : Fin 6} (halt : HexChordsAlternate a b c d)
    (hab : HexStoredEdge f a b) (hcd : HexStoredEdge f c d) :
    ∃ e g : Fin 6, e < g ∧ HexStoredEdge f e g ∧ (e, g) ≠ (a, b) ∧ (e, g) ≠ (c, d) ∧
      b = a + 3 ∧ d = c + 3 ∧ g = e + 3 := by
  let low := lowerEndpoint f
  let high := upperEndpoint f
  obtain ⟨i, hi⟩ := (hexStoredEdge_iff_sorted (le_of_lt halt.ordered.1)).1 hab
  obtain ⟨j, hj⟩ := (hexStoredEdge_iff_sorted (le_of_lt halt.ordered.2)).1 hcd
  obtain ⟨p, hp₁, hp₂, hdet⟩ := hex_alternating_chords_cross halt
  change (low i, high i) = (a, b) at hi
  change (low j, high j) = (c, d) at hj
  have hfront' : frontier K = ⋃ k : Fin 6, segment ℝ (hexV (low k)) (hexV (high k)) := by
    simpa only [low, high, sorted_segment_eq] using hfront
  have hia : low i = a := congrArg Prod.fst hi
  have hib : high i = b := congrArg Prod.snd hi
  have hjc : low j = c := congrArg Prod.fst hj
  have hjd : high j = d := congrArg Prod.snd hj
  have hp₁' : p ∈ openSegment ℝ (hexV (low i)) (hexV (high i)) := by
    rwa [hia, hib]
  have hp₂' : p ∈ openSegment ℝ (hexV (low j)) (hexV (high j)) := by
    rwa [hjc, hjd]
  have hdet' : planeDet (hexV (high i) - hexV (low i)) (hexV (high j) - hexV (low j)) ≠ 0 := by
    rwa [hia, hib, hjc, hjd]
  have hthird : ∃ k, k ≠ i ∧ k ≠ j ∧ p ∈ segment ℝ (hexV (low k)) (hexV (high k)) := by
    by_contra hnone
    apply disk_frontier_not_isolated_crossing disk hreg _ _ hfront' i j p hp₁' hp₂' hdet'
    intro k hk
    by_contra! he
    exact hnone ⟨k, he.1, he.2, hk⟩
  obtain ⟨k, hki, hkj, hp₃⟩ := hthird
  have he : low k < high k := by
    change min (f k) (f (k + 1)) < max (f k) (f (k + 1))
    have hn : f k ≠ f (k + 1) := hf.ne ((by decide : ∀ i : Fin 6, i ≠ i + 1) k)
    rcases lt_or_gt_of_ne hn with hl | hl
    · rwa [min_eq_left hl.le, max_eq_right hl.le]
    · rwa [min_eq_right hl.le, max_eq_left hl.le]
  have hpair₁ : (low k, high k) ≠ (a, b) :=
    fun e => hki (sorted_endpoints_injective hf (e.trans hi.symm))
  have hpair₂ : (low k, high k) ≠ (c, d) :=
    fun e => hkj (sorted_endpoints_injective hf (e.trans hj.symm))
  exact ⟨low k, high k, he, (hexStoredEdge_iff_sorted he.le).2 ⟨k, rfl⟩,
    hpair₁, hpair₂, hex_concurrent_chords_are_diameters halt he hpair₁ hpair₂
      (openSegment_subset_segment _ _ _ hp₁) (openSegment_subset_segment _ _ _ hp₂) hp₃⟩

private theorem sorted_diameter_cases : ∀ a b : Fin 6, a < b → b = a + 3 →
    (a = 0 ∧ b = 3) ∨ (a = 1 ∧ b = 4) ∨ (a = 2 ∧ b = 5) := by decide

theorem hex_disk_cyclic_or_three_diameters (f : Equiv.Perm (Fin 6)) {K : Set Plane}
    (disk : Nonempty (K ≃ₜ ↥(windowBox 1))) (hreg : closure (_root_.interior K) = K)
    (hfront : frontier K = ⋃ i : Fin 6, segment ℝ (hexV (f i)) (hexV (f (i + 1)))) :
    (∀ a b : Fin 6, HexStoredEdge f a b ↔ a + 1 = b ∨ b + 1 = a) ∨
      (HexStoredEdge f 0 3 ∧ HexStoredEdge f 1 4 ∧ HexStoredEdge f 2 5) := by
  rcases hex_order_cyclic_or_alternating f with h | ⟨a, b, c, d, halt, hab, hcd⟩
  · exact Or.inl h
  · right
    obtain ⟨e, g, heg, hedge, he₁, he₂, hdiam₁, hdiam₂, hdiam₃⟩ :=
      hex_disk_alternating_requires_three_diameters f.injective disk hreg hfront halt hab hcd
    have hne : (a, b) ≠ (c, d) := by
      intro eq
      have heq : a = c := congrArg Prod.fst eq
      rcases halt with ⟨h, _, _⟩ | ⟨h, _, _⟩ <;> simp [heq] at h
    have h₁ := sorted_diameter_cases a b halt.ordered.1 hdiam₁
    have h₂ := sorted_diameter_cases c d halt.ordered.2 hdiam₂
    have h₃ := sorted_diameter_cases e g heg hdiam₃
    clear halt hdiam₁ hdiam₂ hdiam₃
    rcases h₁ with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
      rcases h₂ with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
      rcases h₃ with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
      first | exact ⟨by assumption, by assumption, by assumption⟩ | contradiction

private theorem hex_non_diameter_constant : ∀ a b : Fin 6, a ≠ b → b ≠ a + 3 →
    chordC a b ≠ 0 := by decide

private theorem hexV_opposite (i : Fin 6) : hexV (i + 3) = -hexV i := by
  have hInt : ∀ i : Fin 6, hexVInt (i + 3) = -hexVInt i := by decide
  rw [hexVInt_cast, hexVInt_cast, hInt]
  simp

private theorem origin_in_open_diameter (i : Fin 6) :
    (0 : Plane) ∈ openSegment ℝ (hexV i) (hexV (i + 3)) := by
  have h := lineMap_mem_openSegment ℝ (hexV i) (hexV (i + 3))
    (show (1 / 2 : ℝ) ∈ Ioo 0 1 from by norm_num)
  have hz : AffineMap.lineMap (hexV i) (hexV (i + 3)) (1 / 2 : ℝ) = 0 := by
    rw [AffineMap.lineMap_apply_module, hexV_opposite]
    module
  exact hz ▸ h

private theorem diameter_segment_cases (a : Fin 6) :
    segment ℝ (hexV a) (hexV (a + 3)) = segment ℝ (hexV 0) (hexV 3) ∨
    segment ℝ (hexV a) (hexV (a + 3)) = segment ℝ (hexV 1) (hexV 4) ∨
    segment ℝ (hexV a) (hexV (a + 3)) = segment ℝ (hexV 2) (hexV 5) := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  · exact Or.inl (segment_symm ℝ _ _)
  · exact Or.inr (Or.inl (segment_symm ℝ _ _))
  · exact Or.inr (Or.inr (segment_symm ℝ _ _))

theorem hex_three_diameters_local {K : Set Plane} {f : Fin 6 → Fin 6} (hf : Function.Injective f)
    (hfront : frontier K = ⋃ i : Fin 6, segment ℝ (hexV (f i)) (hexV (f (i + 1))))
    (h₀ : HexStoredEdge f 0 3) (h₁ : HexStoredEdge f 1 4) (h₂ : HexStoredEdge f 2 5) :
    ∃ δ > 0, ∀ q ∈ Metric.ball (0 : Plane) δ, q ∈ frontier K ↔
      q ∈ range (fun t : ℝ => t • (hexV 3 - hexV 0)) ∨
      q ∈ range (fun t : ℝ => t • (hexV 4 - hexV 1)) ∨
      q ∈ range (fun t : ℝ => t • (hexV 5 - hexV 2)) := by
  let E := ⋃ i : {i : Fin 6 // f (i + 1) ≠ f i + 3}, segment ℝ (hexV (f i)) (hexV (f (i + 1)))
  have hE : IsClosed E := isClosed_iUnion_of_finite fun _ => planar_segment_isClosed _ _
  have hzE : (0 : Plane) ∉ E := by
    intro hz
    obtain ⟨k, hk⟩ := mem_iUnion.mp hz
    have hne := hf.ne ((by decide : ∀ i : Fin 6, i ≠ i + 1) k)
    have hconst := point_on_chord_line hk
    simp only [Prod.fst_zero, Prod.snd_zero, mul_zero, zero_add] at hconst
    exact hex_non_diameter_constant _ _ hne k.property (Int.cast_eq_zero.mp hconst)
  have hnear (i : Fin 6) : ∃ δ > 0, ∀ q ∈ Metric.ball (0 : Plane) δ,
      q ∈ segment ℝ (hexV i) (hexV (i + 3)) ↔ q ∈ range (fun t : ℝ => t • (hexV (i + 3) - hexV i)) := by
    have hn : i ≠ i + 3 := (by decide : ∀ i : Fin 6, i ≠ i + 3) i
    simpa only [zero_add] using segment_agrees_with_line_near_interior (hexV_injective.ne hn)
      (origin_in_open_diameter i)
  obtain ⟨r₀, hr₀, hline₀⟩ := hnear 0
  obtain ⟨r₁, hr₁, hline₁⟩ := hnear 1
  obtain ⟨r₂, hr₂, hline₂⟩ := hnear 2
  have hN : Metric.ball (0 : Plane) r₀ ∩ Metric.ball 0 r₁ ∩ Metric.ball 0 r₂ ∩ Eᶜ ∈ 𝓝 (0 : Plane) :=
    Filter.inter_mem
      (Filter.inter_mem (Filter.inter_mem (Metric.ball_mem_nhds _ hr₀) (Metric.ball_mem_nhds _ hr₁))
        (Metric.ball_mem_nhds _ hr₂)) (hE.isOpen_compl.mem_nhds hzE)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hN
  refine ⟨δ, hδ, ?_⟩
  intro q hq
  obtain ⟨⟨⟨hq₀, hq₁⟩, hq₂⟩, hqE⟩ := hball hq
  have e₀ := hline₀ q hq₀
  have e₁ := hline₁ q hq₁
  have e₂ := hline₂ q hq₂
  change q ∈ segment ℝ (hexV 0) (hexV 3) ↔ q ∈ range (fun t : ℝ => t • (hexV 3 - hexV 0)) at e₀
  change q ∈ segment ℝ (hexV 1) (hexV 4) ↔ q ∈ range (fun t : ℝ => t • (hexV 4 - hexV 1)) at e₁
  change q ∈ segment ℝ (hexV 2) (hexV 5) ↔ q ∈ range (fun t : ℝ => t • (hexV 5 - hexV 2)) at e₂
  rw [hfront, ← e₀, ← e₁, ← e₂]
  constructor
  · intro h
    obtain ⟨i, hi⟩ := mem_iUnion.mp h
    have hd : f (i + 1) = f i + 3 := by
      by_contra hn
      exact hqE (mem_iUnion.mpr ⟨⟨i, hn⟩, hi⟩)
    rw [hd] at hi
    rcases diameter_segment_cases (f i) with ho | ho | ho
    · exact Or.inl (ho ▸ hi)
    · exact Or.inr (Or.inl (ho ▸ hi))
    · exact Or.inr (Or.inr (ho ▸ hi))
  · have hmem {a b : Fin 6} (he : HexStoredEdge f a b) (hp : q ∈ segment ℝ (hexV a) (hexV b)) :
        q ∈ ⋃ i : Fin 6, segment ℝ (hexV (f i)) (hexV (f (i + 1))) := by
      rcases he with ⟨i, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩
      · exact mem_iUnion.mpr ⟨i, show q ∈ segment ℝ (hexV (f i)) (hexV (f (i + 1))) by rwa [ha, hb]⟩
      · exact mem_iUnion.mpr ⟨i, show q ∈ segment ℝ (hexV (f i)) (hexV (f (i + 1))) by
          rwa [ha, hb, segment_symm]⟩
    rintro (ho | ho | ho)
    · exact hmem h₀ ho
    · exact hmem h₁ ho
    · exact hmem h₂ ho

private theorem range_smul_neg (u : Plane) :
    range (fun t : ℝ => t • (-u)) = range (fun t : ℝ => t • u) := by
  ext p
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨-t, by change (-t) • u = t • (-u); rw [neg_smul, smul_neg]⟩
  · rintro ⟨t, rfl⟩
    exact ⟨-t, by change (-t) • (-u) = t • u; rw [neg_smul, smul_neg, neg_neg]⟩

theorem hex_disk_cyclic (f : Equiv.Perm (Fin 6)) {K : Set Plane}
    (disk : Nonempty (K ≃ₜ ↥(windowBox 1))) (hreg : closure (_root_.interior K) = K)
    (hfront : frontier K = ⋃ i : Fin 6, segment ℝ (hexV (f i)) (hexV (f (i + 1)))) :
    ∀ a b : Fin 6, HexStoredEdge f a b ↔ a + 1 = b ∨ b + 1 = a := by
  rcases hex_disk_cyclic_or_three_diameters f disk hreg hfront with h | ⟨h₀, h₁, h₂⟩
  · exact h
  · exfalso
    obtain ⟨r, hr, hloc⟩ := hex_three_diameters_local f.injective hfront h₀ h₁ h₂
    let u : Plane := (2, 2)
    let v : Plane := (-4, 2)
    have hd : planeDet u v ≠ 0 := by norm_num [planeDet, u, v]
    have h30 : hexV 3 - hexV 0 = -u := by
      rw [show hexV 3 = (-1, -1) from rfl, show hexV 0 = (1, 1) from rfl]
      apply Prod.ext <;> norm_num [u]
    have h41 : hexV 4 - hexV 1 = v := by
      rw [show hexV 4 = (-2, 1) from rfl, show hexV 1 = (2, -1) from rfl]
      apply Prod.ext <;> norm_num [v]
    have h52 : hexV 5 - hexV 2 = u + v := by
      rw [show hexV 5 = (-1, 2) from rfl, show hexV 2 = (1, -2) from rfl]
      apply Prod.ext <;> norm_num [u, v]
    apply disk_frontier_not_three_lines disk hreg u v hd hr
    intro q hq
    rw [← range_smul_neg u, ← h30, ← h52, ← h41]
    exact hloc q hq

private theorem hex_frontier_cyclic_eq {f : Fin 6 → Fin 6}
    (hf : ∀ a b : Fin 6, HexStoredEdge f a b ↔ a + 1 = b ∨ b + 1 = a) :
    (⋃ i : Fin 6, segment ℝ (hexV (f i)) (hexV (f (i + 1)))) = frontier hexReg := by
  rw [hexReg_boundary, Polygon.boundary]
  simp only [Polygon.edgeSet, hexPoly, affineSegment_eq_segment, hexV_rot]
  apply Subset.antisymm
  · intro p hp
    obtain ⟨i, hi⟩ := mem_iUnion.mp hp
    have h := (hf _ _).mp ⟨i, Or.inl ⟨rfl, rfl⟩⟩
    rcases h with h | h
    · exact mem_iUnion.mpr ⟨f i, by rwa [h]⟩
    · exact mem_iUnion.mpr ⟨f (i + 1), by rwa [h, segment_symm]⟩
  · intro p hp
    obtain ⟨i, hi⟩ := mem_iUnion.mp hp
    obtain ⟨j, h | h⟩ := (hf i (i + 1)).mpr (Or.inl rfl)
    · exact mem_iUnion.mpr ⟨j, by rwa [h.1, h.2]⟩
    · exact mem_iUnion.mpr ⟨j, by rwa [h.1, h.2, segment_symm]⟩

theorem hex_reference_region_of_frontier (f : Equiv.Perm (Fin 6)) {K : Set Plane}
    (disk : Nonempty (K ≃ₜ ↥(windowBox 1))) (hreg : closure (_root_.interior K) = K)
    (hcompact : IsCompact K)
    (hfront : frontier K = ⋃ i : Fin 6, segment ℝ (hexV (f i)) (hexV (f (i + 1)))) :
    K = hexReg := by
  have hne : K.Nonempty := by
    obtain ⟨e⟩ := disk
    have hz : (0 : Plane) ∈ windowBox 1 := by norm_num [windowBox, Prod.le_def]
    exact ⟨(e.symm ⟨0, hz⟩ : K), (e.symm ⟨0, hz⟩).property⟩
  exact eq_of_frontier_eq_of_convex hcompact.isClosed hreg hcompact.isBounded hne
    hexReg_closed hexReg_convex ⟨0, hexReg_zero_mem_interior⟩ hexReg_bounded hexReg_closure_interior
    (hfront.trans (hex_frontier_cyclic_eq (hex_disk_cyclic f disk hreg hfront)))

theorem hexReg_eq_convexHull : hexReg = convexHull ℝ (range hexV) := by
  let C := convexHull ℝ (range hexV)
  have hC : Convex ℝ C := convex_convexHull ℝ _
  have hvertices : range hexV ⊆ hexReg := by
    rintro _ ⟨i, rfl⟩
    exact hexV_mem i
  have hface : frontier hexReg ⊆ C := by
    intro p hp
    rw [hexReg_boundary, Polygon.boundary] at hp
    obtain ⟨i, hp⟩ := mem_iUnion.mp hp
    apply hC.segment_subset (subset_convexHull ℝ _ (mem_range_self i))
      (subset_convexHull ℝ _ (mem_range_self (finRotate 6 i)))
    simpa only [Polygon.edgeSet, hexPoly, affineSegment_eq_segment] using hp
  have hextreme : hexReg.extremePoints ℝ ⊆ frontier hexReg := by
    intro p hp
    exact ⟨subset_closure (extremePoints_subset hp), fun hi =>
      disjoint_left.mp (disjoint_interior_extremePoints _) hi hp⟩
  have hK : IsCompact hexReg := Metric.isCompact_of_isClosed_isBounded hexReg_closed hexReg_bounded
  have hclosedC : IsClosed C := ((finite_range hexV).isCompact_convexHull ℝ).isClosed
  refine Subset.antisymm ?_ (convexHull_min hvertices hexReg_convex)
  rw [← closure_convexHull_extremePoints hK hexReg_convex]
  exact closure_minimal (convexHull_min (hextreme.trans hface) hC) hclosedC

private theorem normalized_hexagon (t : Tile) (hn : t.sideCount = 6)
    (hcompact : IsCompact t.region) (F : Plane ≃ᵃ[ℝ] Plane)
    (hV : range t.polygon = F '' range hexV) :
    t.region = F '' hexReg ∧
      range (t.polygon.edgeSet ℝ) = range (fun j => F '' hexPoly.edgeSet ℝ j) := by
  obtain ⟨n, hn', p, hp, hg, region, disk, hreg, hboundary⟩ := t
  change n = 6 at hn
  subst n
  change range p = F '' range hexV at hV
  change region = F '' hexReg ∧ range (p.edgeSet ℝ) = range (fun j => F '' hexPoly.edgeSet ℝ j)
  let e := F.toContinuousAffineEquiv.toHomeomorph
  let K := e.symm '' region
  have hf (i : Fin 6) : ∃ j, F (hexV j) = p i := by
    have hi : p i ∈ F '' range hexV := hV ▸ mem_range_self i
    obtain ⟨p', ⟨j, rfl⟩, h⟩ := hi
    exact ⟨j, h⟩
  choose f hf using hf
  have hfinj : Function.Injective f := by
    intro i j hij
    exact hp ((hf i).symm.trans ((congrArg (fun k => F (hexV k)) hij).trans (hf j)))
  let perm := Equiv.ofBijective f ⟨hfinj, Finite.injective_iff_surjective.mp hfinj⟩
  have hnorm (i : Fin 6) : F.symm (p i) = hexV (f i) := by
    rw [← hf i, F.symm_apply_apply]
  have hmap (i : Fin 6) :
      e.symm '' p.edgeSet ℝ i = segment ℝ (hexV (f i)) (hexV (f (i + 1))) := by
    rw [Polygon.edgeSet, affineSegment_eq_segment, finRotate_six]
    change F.symm.toAffineMap '' segment ℝ (p i) (p (i + 1)) = _
    rw [image_segment]
    exact congrArg₂ (segment ℝ) (hnorm i) (hnorm (i + 1))
  have hfront : frontier K = ⋃ i : Fin 6, segment ℝ (hexV (perm i)) (hexV (perm (i + 1))) := by
    rw [← e.symm.image_frontier, hboundary, Polygon.boundary, image_iUnion]
    exact congrArg (fun g : Fin 6 → Set Plane => ⋃ i, g i) (funext hmap)
  have hKdisk : Nonempty (K ≃ₜ ↥(windowBox 1)) := by
    obtain ⟨E⟩ := disk
    exact ⟨(e.symm.image region).symm.trans E⟩
  have hKreg : closure (_root_.interior K) = K := by
    rw [← e.symm.image_interior, ← e.symm.image_closure, hreg]
  have hK := hex_reference_region_of_frontier perm hKdisk hKreg (hcompact.image e.symm.continuous) hfront
  have hcycle : ∀ a b : Fin 6, HexStoredEdge f a b ↔ a + 1 = b ∨ b + 1 = a :=
    hex_disk_cyclic perm hKdisk hKreg hfront
  have hcancel (U : Set Plane) : e '' (e.symm '' U) = U := by
    rw [image_image]
    simp
  have hstandard (i : Fin 6) : hexPoly.edgeSet ℝ i = segment ℝ (hexV i) (hexV (i + 1)) := by
    rw [Polygon.edgeSet, finRotate_six, affineSegment_eq_segment]
    rfl
  refine ⟨(hcancel region).symm.trans (congrArg (fun X : Set Plane => e '' X) hK), ?_⟩
  ext U
  constructor
  · rintro ⟨i, rfl⟩
    have ho := (hcycle (f i) (f (i + 1))).mp ⟨i, Or.inl ⟨rfl, rfl⟩⟩
    obtain ⟨j, hj⟩ : ∃ j, e.symm '' p.edgeSet ℝ i = hexPoly.edgeSet ℝ j := by
      rcases ho with ho | ho
      · exact ⟨f i, by rw [hmap, hstandard, ho]⟩
      · exact ⟨f (i + 1), by rw [hmap, hstandard, ho, segment_symm]⟩
    exact ⟨j, (congrArg (fun X : Set Plane => e '' X) hj.symm).trans (hcancel _)⟩
  · rintro ⟨j, rfl⟩
    obtain ⟨i, hi⟩ := (hcycle j (j + 1)).mpr (Or.inl rfl)
    have hm : e.symm '' p.edgeSet ℝ i = hexPoly.edgeSet ℝ j := by
      rw [hmap, hstandard]
      rcases hi with hi | hi
      · rw [hi.1, hi.2]
      · rw [hi.1, hi.2, segment_symm]
    exact ⟨i, (hcancel _).symm.trans (congrArg (fun X : Set Plane => e '' X) hm)⟩

theorem regularGrid_six_tile_chart {T : PlaneTiling} (h : T.regularGrid 6)
    (i : T.Cell) {c s : ℂ} (hs : s ≠ 0)
    (hv : range (fun j => Complex.equivRealProd.symm ((T.tile i).polygon j)) =
      (fun z : ℂ => c + s * z) '' {z : ℂ | z ^ 6 = 1}) :
    (T.tile i).region = hexSimilarity c s hs '' hexReg ∧
      range ((T.tile i).polygon.edgeSet ℝ) =
        range (fun j => hexSimilarity c s hs '' hexPoly.edgeSet ℝ j) :=
  normalized_hexagon (T.tile i) (regularGrid_sideCount (by decide) h i) (region_isCompact T i) _
    (hex_vertices_image hs hv)

theorem regularGrid_six_region_eq_convexHull {T : PlaneTiling} (h : T.regularGrid 6)
    (i : T.Cell) : (T.tile i).region = convexHull ℝ (range (T.tile i).polygon) := by
  obtain ⟨r, hr, htiles⟩ := h.2
  obtain ⟨c, s, hs, hv⟩ := htiles i
  have hs₀ : s ≠ 0 := by
    intro hz
    rw [hz, norm_zero] at hs
    exact hr.ne' hs.symm
  have hregion := (regularGrid_six_tile_chart h i hs₀ hv).1
  rw [hregion, hexReg_eq_convexHull, hex_vertices_image hs₀ hv]
  exact (hexSimilarity c s hs₀).toAffineMap.image_convexHull _

theorem regularGrid_six_uniformTileBounds {T : PlaneTiling} (h : T.regularGrid 6) :
    Nonempty (UniformTileBounds T) :=
  regularGrid_uniformTileBounds_of_convexHull (by decide) h (regularGrid_six_region_eq_convexHull h)

end MO407222
end MO407222_HexOrder
section MO407222_RegularPeriods

open Set OMA.S_mo_407222

namespace MO407222

def tileComplexVertices (t : Tile) : Set ℂ :=
  range (fun j => Complex.equivRealProd.symm (t.polygon j))

theorem image_tileComplexVertices (t : Tile) :
    Complex.equivRealProd '' tileComplexVertices t = range t.polygon := by
  rw [tileComplexVertices, ← range_comp']
  simp only [Equiv.apply_symm_apply]

def rootChartVertices (n : ℕ) (c s : ℂ) : Set ℂ :=
  (fun z => c + s * z) '' {z : ℂ | z ^ n = 1}

theorem rootChartVertices_rotate (n : ℕ) (hn : n ≠ 0) (c s w : ℂ) (hw : w ^ n = 1) :
    rootChartVertices n c (s * w) = rootChartVertices n c s := by
  have hw₀ : w ≠ 0 := by
    intro h
    rw [h, zero_pow hn] at hw
    exact zero_ne_one hw
  ext z
  constructor
  · rintro ⟨p, hp, rfl⟩
    change p ^ n = 1 at hp
    refine ⟨w * p, ?_, by ring⟩
    change (w * p) ^ n = 1
    rw [mul_pow, hp, hw, one_mul]
  · rintro ⟨p, hp, rfl⟩
    change p ^ n = 1 at hp
    refine ⟨p / w, ?_, ?_⟩
    · change (p / w) ^ n = 1
      rw [div_pow, hp, hw, div_one]
    · change c + (s * w) * (p / w) = c + s * p
      have he : w * (p / w) = p := (mul_comm _ _).trans (div_mul_cancel₀ _ hw₀)
      rw [mul_assoc, he]

theorem complex_chart_edge_center {c d u v ζ : ℂ} (hu : u ≠ 0) (hv : v ≠ 0) (hζ : ζ ≠ 1)
    (hseg : segment ℝ (Complex.equivRealProd (c + u)) (Complex.equivRealProd (c + u * ζ)) =
      segment ℝ (Complex.equivRealProd (d + v)) (Complex.equivRealProd (d + v * ζ))) :
    (d = c ∧ v = u) ∨ (d = c + u + u * ζ ∧ v = -u) := by
  have hn (x y : ℂ) (hy : y ≠ 0) :
      Complex.equivRealProd (x + y) ≠ Complex.equivRealProd (x + y * ζ) := by
    intro he
    have h₁ := Complex.equivRealProd.injective he
    have hm : y * (ζ - 1) = 0 := by linear_combination -h₁
    exact (mul_ne_zero hy (sub_ne_zero.mpr hζ)) hm
  rcases segment_endpoints (hn c u hu) (hn d v hv) hseg with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · have he₁ := Complex.equivRealProd.injective h₁
    have he₂ := Complex.equivRealProd.injective h₂
    have hm : (v - u) * (ζ - 1) = 0 := by linear_combination he₂ - he₁
    have huv : v = u := sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_right (sub_ne_zero.mpr hζ))
    exact Or.inl ⟨by linear_combination he₁ - huv, huv⟩
  · have he₁ := Complex.equivRealProd.injective h₁
    have he₂ := Complex.equivRealProd.injective h₂
    have hm : (v + u) * (ζ - 1) = 0 := by linear_combination he₂ - he₁
    have huv : v = -u :=
      eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hm).resolve_right (sub_ne_zero.mpr hζ))
    exact Or.inr ⟨by linear_combination he₁ - huv, huv⟩

def centerTranslationGroup (P : ℂ → Prop) : AddSubgroup ℂ where
  carrier := { w | ∀ c, P (c + w) ↔ P c }
  zero_mem' := by simp
  add_mem' {v w} hv hw c := by
    rw [← add_assoc]
    exact (hw (c + v)).trans (hv c)
  neg_mem' {v} hv c := by
    have h := (hv (c + -v)).symm
    simpa only [add_assoc, neg_add_cancel, add_zero] using h

theorem centerTranslationGroup_mem {P : ℂ → Prop} (w : ℂ)
    (hplus : ∀ c, P c → P (c + w)) (hminus : ∀ c, P c → P (c + -w)) :
    w ∈ centerTranslationGroup P := by
  intro c
  refine ⟨fun h => ?_, hplus c⟩
  simpa only [add_assoc, add_neg_cancel, add_zero] using hminus (c + w) h

theorem period_lattice_of_complex_chart (T : PlaneTiling) (Lc : AddSubgroup ℂ)
    (R : ℂ → Set Plane) (c : ℂ)
    (hshift : ∀ d w : ℂ, R (d + w) = (fun p => Complex.equivRealProd w + p) '' R d)
    (hreal : ∀ w ∈ Lc, ∃ i, (T.tile i).region = R (c + w))
    (hcover : ∀ d : ℂ, ∀ p : Plane, ∃ w ∈ Lc, p ∈ R (d + w))
    (hbdd : Bornology.IsBounded (R 0)) :
    ∃ L : AddSubgroup Plane, (∀ v ∈ L, IsPeriod T v) ∧
      ∃ R : ℝ, ∀ p : Plane, ∃ v ∈ L, dist p v ≤ R := by
  let toPlane := Complex.equivRealProdAddHom.toAddMonoidHom
  let L := Lc.map toPlane
  refine ⟨L, ?_, ?_⟩
  · intro v hv j
    obtain ⟨w, hw, rfl⟩ := AddSubgroup.mem_map.mp hv
    have hint : (_root_.interior (T.tile j).region).Nonempty := by
      rw [← closure_nonempty_iff, (T.tile j).regularRegion]
      exact tile_region_nonempty _
    obtain ⟨p, hp⟩ := hint
    obtain ⟨z, hz, hpz⟩ := hcover c p
    obtain ⟨j', hj'⟩ := hreal z hz
    have hp' : p ∈ (T.tile j').region := hj'.symm ▸ hpz
    have hjj' := tile_eq_of_mem_interior_mem hp hp'
    obtain ⟨k, hk⟩ := hreal (z + w) (Lc.add_mem hz hw)
    refine ⟨k, ?_⟩
    rw [hjj', hk, hj', ← add_assoc, hshift]
    rfl
  · obtain ⟨r, hr⟩ := hbdd.subset_closedBall (0 : Plane)
    refine ⟨r, fun p => ?_⟩
    obtain ⟨w, hw, hp⟩ := hcover 0 p
    refine ⟨toPlane w, AddSubgroup.mem_map.mpr ⟨w, hw, rfl⟩, ?_⟩
    rw [hshift] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    have hdist : dist q (0 : Plane) ≤ r := hr hq
    change dist (Complex.equivRealProd w + q) (Complex.equivRealProd w) ≤ r
    simpa only [dist_eq_norm, add_sub_cancel_left, sub_zero] using hdist

end MO407222
end MO407222_RegularPeriods
section MO407222_HexPeriods

open Set OMA.S_mo_407222

namespace MO407222

open HexTile

private theorem hex_side_pow (k : Fin 6) :
    hexRoot ^ (k + 1 : Fin 6).val = hexRoot ^ k.val * hexRoot := by
  fin_cases k
  · exact pow_succ _ _
  · exact pow_succ _ _
  · exact pow_succ _ _
  · exact pow_succ _ _
  · exact pow_succ _ _
  · change hexRoot ^ 0 = hexRoot ^ 5 * hexRoot
    rw [← pow_succ, hexRoot_primitive.pow_eq_one, pow_zero]

private theorem hexChart_edge_segment (c s : ℂ) (hs : s ≠ 0) (k : Fin 6) :
    hexSimilarity c s hs '' hexPoly.edgeSet ℝ k =
      segment ℝ (Complex.equivRealProd (c + s * hexRoot ^ k.val))
        (Complex.equivRealProd (c + (s * hexRoot ^ k.val) * hexRoot)) := by
  rw [Polygon.edgeSet, affineSegment_eq_segment, finRotate_six]
  change (hexSimilarity c s hs).toAffineMap '' segment ℝ (hexV k) (hexV (k + 1)) = _
  rw [image_segment]
  change segment ℝ (hexSimilarity c s hs (hexV k)) (hexSimilarity c s hs (hexV (k + 1))) = _
  simp only [hexSimilarity_apply, hexV_toComplex, hex_side_pow, mul_assoc]

private theorem hex_across_chart {T : PlaneTiling} (h : T.regularGrid 6)
    (i : T.Cell) {c s : ℂ} (hs : s ≠ 0) (hi : tileComplexVertices (T.tile i) = rootChartVertices 6 c s)
    (k : Fin 6) :
    ∃ j : T.Cell, j ≠ i ∧ tileComplexVertices (T.tile j) =
        rootChartVertices 6 (c + s * hexRoot ^ k.val + (s * hexRoot ^ k.val) * hexRoot) s := by
  let F := hexSimilarity c s hs
  have hf := (regularGrid_six_tile_chart h i hs hi).2
  obtain ⟨a, ha⟩ : ∃ a, (T.tile i).polygon.edgeSet ℝ a = F '' hexPoly.edgeSet ℝ k := by
    have he : (F '' hexPoly.edgeSet ℝ k) ∈ range ((T.tile i).polygon.edgeSet ℝ) :=
      hf.symm ▸ mem_range_self k
    exact he
  obtain ⟨j, b, hji, hab⟩ := h.1 i a
  obtain ⟨r, hr, htiles⟩ := h.2
  obtain ⟨d, t, ht, hvj⟩ := htiles j
  have ht₀ : t ≠ 0 := by
    intro hz
    rw [hz, norm_zero] at ht
    exact hr.ne' ht.symm
  let G := hexSimilarity d t ht₀
  have hg := (regularGrid_six_tile_chart h j ht₀ hvj).2
  obtain ⟨l, hl⟩ : ∃ l, G '' hexPoly.edgeSet ℝ l = (T.tile j).polygon.edgeSet ℝ b := by
    have he : (T.tile j).polygon.edgeSet ℝ b ∈ range (fun l => G '' hexPoly.edgeSet ℝ l) :=
      hg ▸ mem_range_self b
    exact he
  have hseg : hexSimilarity c s hs '' hexPoly.edgeSet ℝ k =
      hexSimilarity d t ht₀ '' hexPoly.edgeSet ℝ l := ha.symm.trans (hab.trans hl.symm)
  rw [hexChart_edge_segment, hexChart_edge_segment] at hseg
  let u := s * hexRoot ^ k.val
  let v := t * hexRoot ^ l.val
  have hroot₀ : hexRoot ≠ 0 := by
    intro hzero
    have hreal := congrArg Complex.re hzero
    norm_num [hexRoot] at hreal
  have hroot₁ : hexRoot ≠ 1 := by
    intro hone
    have hreal := congrArg Complex.re hone
    norm_num [hexRoot] at hreal
  have hpow (m : ℕ) : (hexRoot ^ m) ^ 6 = 1 := by
    rw [← pow_mul, mul_comm m, pow_mul, hexRoot_primitive.pow_eq_one, one_pow]
  have hrotU : rootChartVertices 6 c u = rootChartVertices 6 c s :=
    rootChartVertices_rotate 6 (by decide) c s _ (hpow _)
  have hrotV : rootChartVertices 6 d v = rootChartVertices 6 d t :=
    rootChartVertices_rotate 6 (by decide) d t _ (hpow _)
  have hcenters := complex_chart_edge_center
    (mul_ne_zero hs (pow_ne_zero k.val hroot₀)) (mul_ne_zero ht₀ (pow_ne_zero l.val hroot₀)) hroot₁ hseg
  change (d = c ∧ v = u) ∨ (d = c + u + u * hexRoot ∧ v = -u) at hcenters
  change tileComplexVertices (T.tile j) = rootChartVertices 6 d t at hvj
  refine ⟨j, hji, ?_⟩
  change tileComplexVertices (T.tile j) = rootChartVertices 6 (c + u + u * hexRoot) s
  rcases hcenters with ⟨hdc, hvu⟩ | ⟨hdc, hvu⟩
  · have heq : tileComplexVertices (T.tile j) = tileComplexVertices (T.tile i) := by
      rw [hvj, ← hrotV, hdc, hvu, hrotU, hi]
    exfalso
    apply hji
    apply region_injective T
    change (T.tile j).region = (T.tile i).region
    rw [regularGrid_six_region_eq_convexHull h j, regularGrid_six_region_eq_convexHull h i,
      ← image_tileComplexVertices, ← image_tileComplexVertices, heq]
  · rw [hvj, ← hrotV, hvu, show -u = u * (-1) by ring,
      rootChartVertices_rotate 6 (by decide) _ _ _ (by norm_num), hdc]
    exact rootChartVertices_rotate 6 (by decide) _ _ _ (hpow _)

private def HasHexAt (T : PlaneTiling) (s c : ℂ) : Prop :=
  ∃ i, tileComplexVertices (T.tile i) = rootChartVertices 6 c s

private noncomputable def hexSideOffset (s : ℂ) (k : Fin 6) : ℂ :=
  s * hexRoot ^ k.val + (s * hexRoot ^ k.val) * hexRoot

private theorem hex_center_step {T : PlaneTiling} (h : T.regularGrid 6)
    {s c : ℂ} (hs : s ≠ 0) (hc : HasHexAt T s c) (k : Fin 6) :
    HasHexAt T s (c + hexSideOffset s k) := by
  obtain ⟨i, hi⟩ := hc
  obtain ⟨j, _, hj⟩ := hex_across_chart h i hs hi k
  exact ⟨j, by simpa only [hexSideOffset, add_assoc] using hj⟩

private theorem hex_offsets (s : ℂ) :
    hexSideOffset s 0 = s * (1 + hexRoot) ∧ hexSideOffset s 3 = -(s * (1 + hexRoot)) ∧
      hexSideOffset s 5 = s * (2 - hexRoot) ∧ hexSideOffset s 2 = -(s * (2 - hexRoot)) := by
  have h₄ : hexRoot ^ 4 = -hexRoot := by rw [pow_succ, hexRoot_cube, neg_one_mul]
  have h₅ : hexRoot ^ 5 = 1 - hexRoot := by
    rw [pow_succ, h₄, neg_mul, ← pow_two, hexRoot_sq]
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · change s * hexRoot ^ 0 + (s * hexRoot ^ 0) * hexRoot = _
    rw [pow_zero]
    ring
  · change s * hexRoot ^ 3 + (s * hexRoot ^ 3) * hexRoot = _
    rw [hexRoot_cube]
    ring
  · change s * hexRoot ^ 5 + (s * hexRoot ^ 5) * hexRoot = _
    rw [mul_assoc s, ← pow_succ, hexRoot_primitive.pow_eq_one, h₅]
    ring
  · change s * hexRoot ^ 2 + (s * hexRoot ^ 2) * hexRoot = _
    rw [mul_assoc s, ← pow_succ, hexRoot_cube, hexRoot_sq]
    ring

private theorem hex_period_generators {T : PlaneTiling} (h : T.regularGrid 6) {s : ℂ} (hs : s ≠ 0) :
    s * (1 + hexRoot) ∈ centerTranslationGroup (HasHexAt T s) ∧
      s * (2 - hexRoot) ∈ centerTranslationGroup (HasHexAt T s) := by
  obtain ⟨h₀, h₃, h₅, h₂⟩ := hex_offsets s
  have hgen (w : ℂ) (i j : Fin 6) (hi : hexSideOffset s i = w)
      (hj : hexSideOffset s j = -w) : w ∈ centerTranslationGroup (HasHexAt T s) :=
    centerTranslationGroup_mem w
      (fun _ hc => by simpa only [hi] using hex_center_step h hs hc i)
      (fun _ hc => by simpa only [hj] using hex_center_step h hs hc j)
  exact ⟨hgen _ 0 3 h₀ h₃, hgen _ 5 2 h₅ h₂⟩

private theorem hexChart_translate (c s : ℂ) (hs : s ≠ 0) (w : ℂ) :
    hexSimilarity (c + w) s hs '' hexReg =
      (fun p => Complex.equivRealProd w + p) '' (hexSimilarity c s hs '' hexReg) := by
  rw [image_image]
  have he (p : Plane) :
      hexSimilarity (c + w) s hs p = Complex.equivRealProd w + hexSimilarity c s hs p := by
    simp only [hexSimilarity_apply]
    change Complex.equivRealProd (c + w + s * hexToComplex p) =
      Complex.equivRealProd (w + (c + s * hexToComplex p))
    congr 1
    abel
  simp only [he]

theorem regularGrid_six_period_lattice {T : PlaneTiling} (h : T.regularGrid 6) :
    ∃ L : AddSubgroup Plane, (∀ v ∈ L, IsPeriod T v) ∧
      ∃ R : ℝ, ∀ p : Plane, ∃ v ∈ L, dist p v ≤ R := by
  obtain ⟨i, _⟩ := mem_iUnion.mp (show (0 : Plane) ∈ ⋃ i, (T.tile i).region from
    T.covers.symm ▸ mem_univ _)
  obtain ⟨r, hr, htiles⟩ := h.2
  obtain ⟨c, s, hs, hverts⟩ := htiles i
  have hs₀ : s ≠ 0 := by
    intro hz
    rw [hz, norm_zero] at hs
    exact hr.ne' hs.symm
  let L := AddSubgroup.zmultiples (s * (1 + hexRoot)) ⊔
    AddSubgroup.zmultiples (s * (2 - hexRoot))
  have hL : L ≤ centerTranslationGroup (HasHexAt T s) := by
    obtain ⟨ha, hb⟩ := hex_period_generators h hs₀
    exact sup_le (AddSubgroup.zmultiples_le.mpr ha) (AddSubgroup.zmultiples_le.mpr hb)
  let R (d : ℂ) := hexSimilarity d s hs₀ '' hexReg
  apply period_lattice_of_complex_chart T L R c (fun d w => hexChart_translate d s hs₀ w)
  · intro w hw
    have hh := hL hw
    change ∀ d, HasHexAt T s (d + w) ↔ HasHexAt T s d at hh
    obtain ⟨j, hj⟩ := (hh c).mpr ⟨i, hverts⟩
    exact ⟨j, (regularGrid_six_tile_chart h j hs₀ hj).1⟩
  · intro d p
    obtain ⟨u, hu⟩ := hex_chart_covers d s hs₀ p
    refine ⟨s * hexToComplex (Tiling.hexShift u), ?_, hu⟩
    have he : s * hexToComplex (Tiling.hexShift u) =
        u.1 • (s * (1 + hexRoot)) + u.2 • (s * (2 - hexRoot)) := by
      rw [hex_shift_toComplex, ← Int.cast_smul_eq_zsmul ℂ u.1, ← Int.cast_smul_eq_zsmul ℂ u.2,
        ← Int.cast_smul_eq_zsmul ℂ u.1, ← Int.cast_smul_eq_zsmul ℂ u.2]
      simp only [smul_eq_mul]
      ring
    rw [he]
    exact AddSubgroup.add_mem_sup (AddSubgroup.mem_zmultiples_iff.mpr ⟨u.1, rfl⟩)
      (AddSubgroup.mem_zmultiples_iff.mpr ⟨u.2, rfl⟩)
  · have hcompact : IsCompact hexReg := Metric.isCompact_of_isClosed_isBounded hexReg_closed hexReg_bounded
    exact (hcompact.image (hexSimilarity 0 s hs₀).continuous_of_finiteDimensional).isBounded

theorem regularGrid_six_hasMean {T : PlaneTiling} (h : T.regularGrid 6)
    (k : ℕ) (hk : 0 < k) (s : Sampling) : HasMean T s k (spatialAnswer T s k) := by
  obtain ⟨L, hper, hcov⟩ := regularGrid_six_period_lattice h
  obtain ⟨U⟩ := regularGrid_six_uniformTileBounds h
  exact hasMean_spatialAnswer_of_lattice T L hper hcov U k hk s

end MO407222
end MO407222_HexPeriods

open OMA.S_mo_407222

theorem mo_407222_r1_h1 : OMA.R_mo_407222_R1.H1 := by
  intro T hT k hk s
  rcases hT with hT | hT | hT
  · exact MO407222.regularGrid_four_hasMean hT k hk s
  · exact MO407222.regularGrid_three_hasMean hT k hk s
  · exact MO407222.regularGrid_six_hasMean hT k hk s

end

-- assembled piece 3: mo-407222.R1.H2.lean; imports removed; 156 identical later blocks removed; 1 raw-conflict blocks preserved in named scope; no piece namespace wrapper
section

section MO407222_Boxes

namespace MO407222

open Filter Finset Set
open scoped BigOperators Topology

namespace Rectangle

end Rectangle

end MO407222
end MO407222_Boxes
section MO407222_TileHex
open Set OMA.S_mo_407222
open scoped Topology Pointwise

namespace MO407222.HexTile

end MO407222.HexTile
end MO407222_TileHex
section MO407222_TileBounds

namespace MO407222

open Filter Finset Set MeasureTheory OMA.S_mo_407222
open scoped BigOperators Classical ENNReal Topology

namespace UniformTileBounds

variable {T : PlaneTiling} (U : UniformTileBounds T)

end UniformTileBounds

end MO407222
end MO407222_TileBounds
section MO407222_WindowLimits

namespace MO407222

open Filter Finset Set OMA.S_mo_407222
open scoped BigOperators Classical ENNReal Topology

end MO407222
end MO407222_WindowLimits
section MO407222_Square

open Set OMA.S_mo_407222
open scoped Topology Pointwise

namespace MO407222.Square

end MO407222.Square
end MO407222_Square
section MO407222_Jordan

open Set OMA.S_mo_407222
open scoped Topology

namespace MO407222

variable {X : Type*} [TopologicalSpace X]

end MO407222
end MO407222_Jordan
section MO407222_Regular

open Set OMA.S_mo_407222
open scoped Topology

namespace MO407222

-- raw-byte duplicate preserved; theorem bytes and CR sites unchanged
namespace OMAFixDup2389
open _root_.MO407222
theorem complexSimilarity_apply (c s : ℂ) (hs : s ≠ 0) (z : ℂ) :
    complexSimilarity c s hs z = Complex.equivRealProd (c + s * z) := rfl

end OMAFixDup2389

end MO407222
end MO407222_Regular
section MO407222_TileTopology

open Set OMA.S_mo_407222
open scoped Topology Affine

namespace MO407222

end MO407222
end MO407222_TileTopology
section MO407222_FiniteFrontiers

open Set OMA.S_mo_407222

namespace MO407222

def segmentLine (a b : Plane) : Plane →ᵃ[ℝ] ℝ :=
  (((b.1 - a.1) • LinearMap.snd ℝ ℝ ℝ -
    (b.2 - a.2) • LinearMap.fst ℝ ℝ ℝ).toAffineMap).comp
      (AffineEquiv.constVAdd ℝ Plane (-a)).toAffineMap

theorem segmentLine_apply (a b p : Plane) :
    segmentLine a b p = (b.1 - a.1) * (p.2 - a.2) - (b.2 - a.2) * (p.1 - a.1) := by
  change (b.1 - a.1) * ((-a).2 + p.2) - (b.2 - a.2) * ((-a).1 + p.1) = _
  simp only [Prod.fst_neg, Prod.snd_neg]
  ring

theorem segmentLine_eq_zero_of_mem {a b p : Plane} (hp : p ∈ segment ℝ a b) :
    segmentLine a b p = 0 := by
  rw [segment_eq_image_lineMap] at hp
  obtain ⟨t, _, rfl⟩ := hp
  have ha : segmentLine a b a = 0 := by rw [segmentLine_apply]; ring
  have hb : segmentLine a b b = 0 := by rw [segmentLine_apply]; ring
  rw [AffineMap.apply_lineMap, ha, hb, AffineMap.lineMap_apply_module, smul_zero, smul_zero, add_zero]

theorem dense_off_segmentLine {a b : Plane} (hab : a ≠ b) :
    Dense {p : Plane | segmentLine a b p ≠ 0} := by
  have hsurj : Function.Surjective (segmentLine a b) := by
    intro y
    by_cases hx : b.1 = a.1
    · have hy : b.2 - a.2 ≠ 0 := sub_ne_zero.mpr fun h => hab (Prod.ext hx h).symm
      refine ⟨(a.1 - y / (b.2 - a.2), a.2), ?_⟩
      rw [segmentLine_apply]
      change (b.1 - a.1) * (a.2 - a.2) -
          (b.2 - a.2) * (a.1 - y / (b.2 - a.2) - a.1) = _
      rw [show a.1 - y / (b.2 - a.2) - a.1 = -(y / (b.2 - a.2)) by ring,
        sub_self, mul_zero, zero_sub, mul_neg, neg_neg, mul_comm (b.2 - a.2), div_mul_cancel₀ _ hy]
    · have hx' := sub_ne_zero.mpr hx
      refine ⟨(a.1, a.2 + y / (b.1 - a.1)), ?_⟩
      rw [segmentLine_apply]
      change (b.1 - a.1) * (a.2 + y / (b.1 - a.1) - a.2) -
          (b.2 - a.2) * (a.1 - a.1) = _
      rw [add_sub_cancel_left, sub_self, mul_zero, sub_zero, mul_comm (b.1 - a.1),
        div_mul_cancel₀ _ hx']
  have hopen := (segmentLine a b).isOpenMap (segmentLine a b).continuous_of_finiteDimensional hsurj
  apply dense_iff_inter_open.mpr
  intro U hU hne
  obtain ⟨_, hy, x, hx, rfl⟩ := (dense_compl_singleton (0 : ℝ)).exists_mem_open
    (hopen U hU) (hne.image _)
  exact ⟨x, hx, hy⟩

theorem uniform_innerRadius_of_finite_frontiers {ι : Type*} [Fintype ι]
    (f : ι → Plane →ᵃ[ℝ] ℝ)
    (hdense : ∀ i, Dense {p : Plane | f i p ≠ 0}) :
    ∃ r : ℝ, 0 < r ∧ ∀ K : Set Plane, IsClosed K → (_root_.interior K).Nonempty →
      frontier K ⊆ ⋃ i, {p : Plane | f i p = 0} →
      ∃ c : Plane, Metric.ball c r ⊆ _root_.interior K := by
  classical
  let C (σ : ι → Bool) : Set Plane :=
    ⋂ i, f i ⁻¹' (if σ i then Ioi 0 else Iio 0)
  have hCopen (σ : ι → Bool) : IsOpen (C σ) := by
    apply isOpen_iInter_of_finite
    intro i
    apply IsOpen.preimage (f i).continuous_of_finiteDimensional
    split_ifs <;> first | exact isOpen_Ioi | exact isOpen_Iio
  have hCconv (σ : ι → Bool) : Convex ℝ (C σ) := by
    apply convex_iInter
    intro i
    apply Convex.affine_preimage
    split_ifs <;> first | exact convex_Ioi _ | exact convex_Iio _
  have hCball (σ : ι → Bool) : ∃ c r, 0 < r ∧
      ((C σ).Nonempty → Metric.ball c r ⊆ C σ) := by
    by_cases h : (C σ).Nonempty
    · obtain ⟨c, hc⟩ := h
      obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp ((hCopen σ).mem_nhds hc)
      exact ⟨c, r, hr, fun _ => hsub⟩
    · exact ⟨0, 1, zero_lt_one, fun h' => (h h').elim⟩
  choose center radius hpos hball using hCball
  have hn : (Finset.univ : Finset (ι → Bool)).Nonempty := ⟨fun _ => false, Finset.mem_univ _⟩
  let r := Finset.univ.inf' hn radius
  have hr : 0 < r := by
    dsimp [r]
    rw [Finset.lt_inf'_iff]
    exact fun σ _ => hpos σ
  refine ⟨r, hr, ?_⟩
  intro K hK hInt hfront
  have hd : Dense (⋂ i, {p : Plane | f i p ≠ 0}) :=
    dense_iInter_of_isOpen (fun i =>
      (isClosed_eq (f i).continuous_of_finiteDimensional continuous_const).isOpen_compl) hdense
  obtain ⟨x, hnz, hx⟩ := hd.exists_mem_open isOpen_interior hInt
  let σ (i : ι) : Bool := decide (0 < f i x)
  have hxC : x ∈ C σ := by
    apply mem_iInter.mpr
    intro i
    have hne : f i x ≠ 0 := mem_iInter.mp hnz i
    change f i x ∈ (if σ i then Ioi 0 else Iio 0)
    rcases lt_or_gt_of_ne hne with hi | hi
    · simpa [σ, not_lt_of_ge hi.le] using hi
    · simp [σ, hi]
  have hdis : Disjoint (C σ) (frontier K) := by
    rw [disjoint_left]
    intro p hp hpf
    obtain ⟨i, hzero⟩ := mem_iUnion.mp (hfront hpf)
    have hm := mem_iInter.mp hp i
    change f i p = 0 at hzero
    change f i p ∈ (if σ i then Ioi 0 else Iio 0) at hm
    cases hi : σ i <;> simp [hi, hzero] at hm
  have hsub : C σ ⊆ K := by
    rcases chamber_inside_or_outside hK (hCconv σ).isPreconnected hdis with h | h
    · exact h
    · exact (disjoint_left.mp h hxC (interior_subset hx)).elim
  have hrσ : r ≤ radius σ := Finset.inf'_le radius (Finset.mem_univ σ)
  exact ⟨center σ, (Metric.ball_subset_ball hrσ).trans
    ((hball σ ⟨x, hxC⟩).trans (interior_maximal hsub (hCopen σ)))⟩

theorem subset_closedBall_of_frontier_subset {K : Set Plane} (hK : IsCompact K)
    (c : Plane) {r : ℝ} (hr : 0 < r) (hfront : frontier K ⊆ Metric.closedBall c r) :
    K ⊆ Metric.closedBall c r := by
  let P := Metric.closedBall c r
  have hPint : (_root_.interior P).Nonempty :=
    ⟨c, interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball (Metric.mem_ball_self hr)⟩
  have hC : IsPreconnected Pᶜ :=
    isPreconnected_compl_of_convex (convex_closedBall c r) hPint Metric.isBounded_closedBall
  have hdis : Disjoint Pᶜ (frontier K) := by
    rw [disjoint_left]
    exact fun _ hx hxf => hx (hfront hxf)
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall c
  let t := max r R + 1
  let p : Plane := c + (t, 0)
  have ht : 0 < t := by dsimp [t]; linarith [le_max_left r R]
  have hdist : dist p c = t := by
    rw [dist_eq_norm]
    change ‖c + (t, 0) - c‖ = t
    rw [add_sub_cancel_left, Prod.norm_def]
    simp only [Real.norm_eq_abs, abs_of_pos ht, abs_zero, max_eq_left ht.le]
  have hpP : p ∈ Pᶜ := by
    change ¬ dist p c ≤ r
    rw [hdist]
    dsimp [t]
    linarith [le_max_left r R]
  have hpK : p ∉ K := by
    intro hp
    have hle : dist p c ≤ R := hR hp
    rw [hdist] at hle
    dsimp [t] at hle
    linarith [le_max_right r R]
  rcases chamber_inside_or_outside hK.isClosed hC hdis with h | h
  · exact (hpK (h hpP)).elim
  · intro x hx
    by_contra hxp
    exact disjoint_left.mp h hxp hx

end MO407222
end MO407222_FiniteFrontiers
section MO407222_PenroseGeometry

open Set OMA.S_mo_407222

namespace MO407222

noncomputable def penroseAxis (kite : Bool) : ℝ :=
  if kite then Real.goldenRatio else 1

noncomputable def penroseWingX : ℝ := Real.goldenRatio ^ 2 / 2

noncomputable def penroseWingY : ℝ :=
  Real.sqrt (Real.goldenRatio ^ 2 - penroseWingX ^ 2)

theorem penroseAxis_pos (kite : Bool) : 0 < penroseAxis kite := by
  cases kite
  · exact zero_lt_one
  · exact Real.goldenRatio_pos

theorem penroseWingY_pos : 0 < penroseWingY := by
  have hφ := Real.goldenRatio_pos
  have h₁ : 0 < Real.goldenRatio - penroseWingX := by
    unfold penroseWingX
    nlinarith [mul_pos hφ (sub_pos.mpr Real.goldenRatio_lt_two)]
  have h₂ : 0 < Real.goldenRatio + penroseWingX := by unfold penroseWingX; positivity
  exact Real.sqrt_pos.2 (by nlinarith [mul_pos h₁ h₂])

theorem penroseWingY_sq :
    penroseWingY ^ 2 = Real.goldenRatio ^ 2 - penroseWingX ^ 2 := by
  have h : 0 < Real.goldenRatio ^ 2 - penroseWingX ^ 2 := by
    by_contra! hn
    have hz : penroseWingY = 0 := Real.sqrt_eq_zero_of_nonpos hn
    exact (ne_of_gt penroseWingY_pos) hz
  exact Real.sq_sqrt h.le

noncomputable def penroseVertex (kite reflected : Bool) : Fin 4 → Plane :=
  ![0, (penroseWingX, if reflected then -penroseWingY else penroseWingY),
    (penroseAxis kite, 0), (penroseWingX, if reflected then penroseWingY else -penroseWingY)]

@[simp] theorem penroseVertex_zero (kite reflected : Bool) : penroseVertex kite reflected 0 = 0 := rfl

@[simp] theorem penroseVertex_one (kite reflected : Bool) : penroseVertex kite reflected 1 =
    (penroseWingX, if reflected then -penroseWingY else penroseWingY) := rfl

@[simp] theorem penroseVertex_two (kite reflected : Bool) : penroseVertex kite reflected 2 =
    (penroseAxis kite, 0) := rfl

@[simp] theorem penroseVertex_three (kite reflected : Bool) : penroseVertex kite reflected 3 =
    (penroseWingX, if reflected then penroseWingY else -penroseWingY) := rfl

private theorem axis_width_eq (kite : Bool) :
    penroseAxis kite * Real.goldenRatio ^ 2 =
      Real.goldenRatio ^ 2 + penroseAxis kite ^ 2 - 1 := by
  cases kite
  · simp [penroseAxis]
  · simp only [penroseAxis, if_true]
    linear_combination (Real.goldenRatio - 1) * Real.goldenRatio_sq

private theorem penrose_wing_coordinates (kite : Bool) {z : ℂ}
    (h₁ : Complex.normSq z = Real.goldenRatio ^ 2)
    (h₂ : Complex.normSq (z - (penroseAxis kite : ℂ)) = 1) :
    z.re = penroseWingX ∧ z.im ^ 2 = penroseWingY ^ 2 := by
  have h₁' := h₁
  rw [Complex.normSq_apply] at h₁'
  rw [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
    sub_zero] at h₂
  have hre : z.re = penroseWingX := by
    apply mul_left_cancel₀ (penroseAxis_pos kite).ne'
    unfold penroseWingX
    nlinarith only [h₁', h₂, axis_width_eq kite]
  refine ⟨hre, ?_⟩
  rw [penroseWingY_sq]
  rw [hre] at h₁'
  nlinarith only [h₁']

private theorem penrose_four_point_chart (kite : Bool) {short : ℝ} (hshort : 0 < short)
    {A B C D : Plane} (hne : B ≠ D)
    (hab : planeDistSq A B = (Real.goldenRatio * short) ^ 2)
    (hbc : planeDistSq B C = short ^ 2) (hcd : planeDistSq C D = short ^ 2)
    (hda : planeDistSq D A = (Real.goldenRatio * short) ^ 2)
    (hac : planeDistSq A C = (penroseAxis kite * short) ^ 2) :
    ∃ (reflected : Bool) (center scale : ℂ) (hs₀ : scale ≠ 0), ‖scale‖ = short ∧
      cartesianSimilarity center scale hs₀ (penroseVertex kite reflected 0) = A ∧
      cartesianSimilarity center scale hs₀ (penroseVertex kite reflected 1) = B ∧
      cartesianSimilarity center scale hs₀ (penroseVertex kite reflected 2) = C ∧
      cartesianSimilarity center scale hs₀ (penroseVertex kite reflected 3) = D := by
  let z := Complex.equivRealProd.symm
  let a := z A
  let s := (z C - a) / (penroseAxis kite : ℂ)
  have haxis : (penroseAxis kite : ℂ) ≠ 0 := by exact_mod_cast (penroseAxis_pos kite).ne'
  have hcomm (p q : Plane) : planeDistSq p q = planeDistSq q p := by
    unfold planeDistSq
    ring
  have hCA : Complex.normSq (z C - a) = (penroseAxis kite * short) ^ 2 := by
    change Complex.normSq (Complex.equivRealProd.symm C - Complex.equivRealProd.symm A) = _
    rw [normSq_cartesian_sub, hcomm C A, hac]
  have hss : Complex.normSq s = short ^ 2 := by
    rw [show s = (z C - a) / (penroseAxis kite : ℂ) from rfl, Complex.normSq_div,
      hCA, Complex.normSq_ofReal, mul_pow, pow_two (penroseAxis kite), mul_comm]
    exact mul_div_cancel_right₀ _ (mul_ne_zero (penroseAxis_pos kite).ne' (penroseAxis_pos kite).ne')
  have hs : ‖s‖ = short :=
    (sq_eq_sq₀ (norm_nonneg _) hshort.le).mp ((Complex.normSq_eq_norm_sq s).symm.trans hss)
  have hs₀ : s ≠ 0 := by intro h; rw [h, norm_zero] at hs; exact hshort.ne' hs.symm
  let Z (p : Plane) := (z p - a) / s
  have hA : Z A = 0 := by simp [Z, a]
  have hC : Z C = (penroseAxis kite : ℂ) := by
    change (z C - a) / s = _
    rw [div_eq_iff hs₀, mul_comm, show s = (z C - a) / (penroseAxis kite : ℂ) from rfl,
      div_mul_cancel₀ _ haxis]
  have hnorm (p q : Plane) : Complex.normSq (Z p - Z q) = planeDistSq p q / short ^ 2 := by
    change Complex.normSq ((z p - a) / s - (z q - a) / s) = _
    rw [← sub_div, sub_sub_sub_cancel_right, Complex.normSq_div, normSq_cartesian_sub, hss]
  have hlong (p : Plane) (hp : planeDistSq p A = (Real.goldenRatio * short) ^ 2) :
      Complex.normSq (Z p) = Real.goldenRatio ^ 2 := by
    have h := hnorm p A
    rw [hA, sub_zero, hp, mul_pow, mul_div_cancel_right₀ _ (pow_ne_zero _ hshort.ne')] at h
    exact h
  have hclose (p : Plane) (hp : planeDistSq p C = short ^ 2) :
      Complex.normSq (Z p - (penroseAxis kite : ℂ)) = 1 := by
    rw [← hC, hnorm, hp, div_self (pow_ne_zero _ hshort.ne')]
  obtain ⟨hBr, hBi⟩ := penrose_wing_coordinates kite
    (hlong B ((hcomm B A).trans hab)) (hclose B hbc)
  obtain ⟨hDr, hDi⟩ := penrose_wing_coordinates kite
    (hlong D hda) (hclose D ((hcomm D C).trans hcd))
  have hreconstruct (p : Plane) :
      cartesianSimilarity a s hs₀ (Complex.equivRealProd (Z p)) = p := by
    rw [cartesianSimilarity_apply, Equiv.symm_apply_apply]
    change Complex.equivRealProd (a + s * ((z p - a) / s)) = p
    rw [mul_comm s, div_mul_cancel₀ _ hs₀, add_sub_cancel]
    exact Equiv.apply_symm_apply _ _
  have hBD : Z B ≠ Z D := fun h => hne ((hreconstruct B).symm.trans
    ((congrArg (fun w : ℂ => cartesianSimilarity a s hs₀ (Complex.equivRealProd w)) h).trans
      (hreconstruct D)))
  have hDBim : (Z D).im = -(Z B).im := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hDi.trans hBi.symm) with h | h
    · exact (hBD (Complex.ext (hBr.trans hDr.symm) h.symm)).elim
    · exact h
  have hAx (reflected : Bool) :
      cartesianSimilarity a s hs₀ (penroseVertex kite reflected 0) = A ∧
        cartesianSimilarity a s hs₀ (penroseVertex kite reflected 2) = C := by
    constructor
    · change cartesianSimilarity a s hs₀ ((0, 0) : Plane) = A
      simpa only [hA, Complex.equivRealProd_apply, Complex.zero_re, Complex.zero_im]
        using hreconstruct A
    · simpa only [penroseVertex_two, hC, Complex.equivRealProd_apply, Complex.ofReal_re, Complex.ofReal_im]
        using hreconstruct C
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hBi with h | h
  · refine ⟨false, a, s, hs₀, hs, (hAx false).1, ?_, (hAx false).2, ?_⟩
    · simpa only [penroseVertex_one, Bool.false_eq_true, if_false, Complex.equivRealProd_apply, hBr, h]
        using hreconstruct B
    · simpa only [penroseVertex_three, Bool.false_eq_true, if_false, Complex.equivRealProd_apply, hDr, hDBim, h]
        using hreconstruct D
  · refine ⟨true, a, s, hs₀, hs, (hAx true).1, ?_, (hAx true).2, ?_⟩
    · simpa only [penroseVertex_one, if_true, Complex.equivRealProd_apply, hBr, h] using hreconstruct B
    · simpa only [penroseVertex_three, if_true, Complex.equivRealProd_apply, hDr, hDBim, h, neg_neg]
        using hreconstruct D

def penroseVertexMark (kite : Bool) : Fin 4 → Bool := ![kite, !kite, kite, !kite]

theorem markedPenroseTile_chart (t : Tile) {short : ℝ} (hshort : 0 < short)
    {mark : Plane → Bool} (h : IsMarkedPenroseTile t short mark) :
    ∃ (kite reflected : Bool) (center scale : ℂ) (hs₀ : scale ≠ 0), ‖scale‖ = short ∧
      ∃ e : Fin 4 ≃ Fin t.sideCount,
        (∀ i, finRotate t.sideCount (e i) = e (i + 1)) ∧
        (∀ i, t.polygon (e i) = cartesianSimilarity center scale hs₀ (penroseVertex kite reflected i)) ∧
        (∀ i, mark (t.polygon (e i)) = penroseVertexMark kite i) := by
  obtain ⟨n, hn, p, hp, hg, region, hdisk, hreg, hbd⟩ := t
  obtain ⟨hsize, h⟩ := h
  change n = 4 at hsize
  subst n
  obtain ⟨start, kite, hab, hbc, hcd, hda, hac, ha, hb, hc, hd⟩ := h
  let next := finRotate 4
  have hneIdx : ∀ i : Fin 4, finRotate 4 i ≠ finRotate 4 (finRotate 4 (finRotate 4 i)) := by
    decide
  have hne : p (next start) ≠ p (next (next (next start))) := hp.ne (hneIdx start)
  have hdiag : planeDistSq (p start) (p (next (next start))) = (penroseAxis kite * short) ^ 2 := by
    cases kite
    · simpa only [penroseAxis, Bool.false_eq_true, if_false, one_mul] using hac
    · exact hac
  obtain ⟨reflected, center, scale, hs₀, hs, hA, hB, hC, hD⟩ :=
    penrose_four_point_chart kite hshort hne hab hbc hcd hda hdiag
  let e : Fin 4 ≃ Fin 4 :=
    ⟨(start + ·), (· - start), fun i => by
      change (start + i) - start = i
      rw [add_comm start, add_sub_cancel_right],
      fun i => by
        change start + (i - start) = i
        rw [add_comm start, sub_add_cancel]⟩
  have hcycle (i : Fin 4) : next (e i) = e (i + 1) := by
    change finRotate 4 (start + i) = start + (i + 1)
    rw [finRotate_apply, add_assoc]
  have h0 : e 0 = start := add_zero _
  have h1 : e 1 = next start := (hcycle 0).symm.trans (congrArg next h0)
  have h2 : e 2 = next (next start) := (hcycle 1).symm.trans (congrArg next h1)
  have h3 : e 3 = next (next (next start)) := (hcycle 2).symm.trans (congrArg next h2)
  refine ⟨kite, reflected, center, scale, hs₀, hs, e, hcycle, ?_, ?_⟩
  · have align (i : Fin 4) : p (e i) =
        cartesianSimilarity center scale hs₀ (penroseVertex kite reflected i) := by
      fin_cases i
      · change p (e 0) = _
        rw [h0]
        exact hA.symm
      · change p (e 1) = _
        rw [h1]
        exact hB.symm
      · change p (e 2) = _
        rw [h2]
        exact hC.symm
      · change p (e 3) = _
        rw [h3]
        exact hD.symm
    exact align
  · have marks (i : Fin 4) : mark (p (e i)) = penroseVertexMark kite i := by
      fin_cases i
      · change mark (p (e 0)) = kite
        rwa [h0]
      · change mark (p (e 1)) = !kite
        rwa [h1]
      · change mark (p (e 2)) = kite
        rwa [h2]
      · change mark (p (e 3)) = !kite
        rwa [h3]
    exact marks

noncomputable def penrosePolygon (kite reflected : Bool) : Polygon Plane 4 :=
  ⟨penroseVertex kite reflected⟩

theorem markedPenroseTile_chart_frontier (t : Tile) (kite reflected : Bool)
    (F : Plane ≃ᵃ[ℝ] Plane) (e : Fin 4 ≃ Fin t.sideCount)
    (hcycle : ∀ i, finRotate t.sideCount (e i) = e (i + 1))
    (hvertex : ∀ i, t.polygon (e i) = F (penroseVertex kite reflected i)) :
    frontier (F.toContinuousAffineEquiv.toHomeomorph.symm '' t.region) =
      (penrosePolygon kite reflected).boundary ℝ := by
  let E := F.toContinuousAffineEquiv.toHomeomorph
  change frontier (E.symm '' t.region) = _
  rw [← E.symm.image_frontier, t.boundaryEq, Polygon.boundary, Polygon.boundary, image_iUnion,
    ← e.surjective.iUnion_comp (fun i => E.symm '' t.polygon.edgeSet ℝ i)]
  apply iUnion_congr
  intro i
  rw [Polygon.edgeSet, Polygon.edgeSet, affineSegment_eq_segment, affineSegment_eq_segment, hcycle]
  change F.symm.toAffineMap '' segment ℝ (t.polygon (e i)) (t.polygon (e (i + 1))) = _
  rw [image_segment]
  change segment ℝ (F.symm (t.polygon (e i))) (F.symm (t.polygon (e (i + 1)))) =
    segment ℝ (penroseVertex kite reflected i) (penroseVertex kite reflected (finRotate 4 i))
  rw [hvertex i, hvertex (i + 1), F.symm_apply_apply, F.symm_apply_apply, finRotate_apply]

theorem penroseVertex_adjacent_ne (kite reflected : Bool) (i : Fin 4) :
    penroseVertex kite reflected i ≠ penroseVertex kite reflected (i + 1) := by
  have h := penroseWingY_pos
  fin_cases i
  · change penroseVertex kite reflected 0 ≠ penroseVertex kite reflected 1
    intro h'
    have hy := congrArg Prod.snd h'
    cases reflected <;> simp at hy <;> linarith
  · change penroseVertex kite reflected 1 ≠ penroseVertex kite reflected 2
    intro h'
    have hy := congrArg Prod.snd h'
    cases reflected <;> simp at hy <;> linarith
  · change penroseVertex kite reflected 2 ≠ penroseVertex kite reflected 3
    intro h'
    have hy := congrArg Prod.snd h'
    cases reflected <;> simp at hy <;> linarith
  · change penroseVertex kite reflected 3 ≠ penroseVertex kite reflected 0
    intro h'
    have hy := congrArg Prod.snd h'
    cases reflected <;> simp at hy <;> linarith

private theorem penrose_reference_bounds :
    ∃ δ > 0, ∃ R > 0, ∀ kite reflected, ∀ K : Set Plane, IsCompact K →
      (_root_.interior K).Nonempty → frontier K = (penrosePolygon kite reflected).boundary ℝ →
      (∃ p : Plane, Metric.ball p δ ⊆ _root_.interior K) ∧ K ⊆ Metric.closedBall 0 R := by
  let vertices : Bool × Bool × Fin 4 → Plane := fun i => penroseVertex i.1 i.2.1 i.2.2
  let lines : Bool × Bool × Fin 4 → Plane →ᵃ[ℝ] ℝ := fun i =>
    segmentLine (vertices i) (vertices (i.1, i.2.1, i.2.2 + 1))
  obtain ⟨δ, hδ, hinscribed⟩ := uniform_innerRadius_of_finite_frontiers lines
    (fun i => dense_off_segmentLine (penroseVertex_adjacent_ne i.1 i.2.1 i.2.2))
  obtain ⟨R, hR, hvertices⟩ :=
    ((finite_range vertices).isCompact.isBounded).subset_closedBall_lt 0 (0 : Plane)
  refine ⟨δ, hδ, R, hR, ?_⟩
  intro kite reflected K hK hInt hbd
  have heach {p : Plane} (hp : p ∈ frontier K) :
      ∃ i : Fin 4, p ∈ segment ℝ (penroseVertex kite reflected i) (penroseVertex kite reflected (i + 1)) := by
    rw [hbd, Polygon.boundary, mem_iUnion] at hp
    obtain ⟨i, hi⟩ := hp
    refine ⟨i, ?_⟩
    simpa only [Polygon.edgeSet, affineSegment_eq_segment, finRotate_apply, penrosePolygon] using hi
  constructor
  · apply hinscribed K hK.isClosed hInt
    intro p hp
    obtain ⟨i, hi⟩ := heach hp
    exact mem_iUnion.mpr ⟨(kite, reflected, i), segmentLine_eq_zero_of_mem hi⟩
  · apply subset_closedBall_of_frontier_subset hK 0 hR
    intro p hp
    obtain ⟨i, hi⟩ := heach hp
    exact (convex_closedBall (0 : Plane) R).segment_subset
      (hvertices (mem_range_self (kite, reflected, i)))
      (hvertices (mem_range_self (kite, reflected, i + 1))) hi

theorem penrose_uniformTileBounds {T : PlaneTiling} (h : IsPenroseP2 T) :
    Nonempty (UniformTileBounds T) := by
  classical
  obtain ⟨_, short, mark, hshort, htiles⟩ := h
  choose kite reflected c s hs₀ hnorm reindex hcycle hvertex _ using
    (fun i => markedPenroseTile_chart (T.tile i) hshort (htiles i))
  let F (i : T.Cell) := cartesianSimilarity (c i) (s i) (hs₀ i)
  let E (i : T.Cell) := (F i).toContinuousAffineEquiv.toHomeomorph
  let K (i : T.Cell) := (E i).symm '' (T.tile i).region
  have hcompact (i : T.Cell) : IsCompact (K i) :=
    (region_isCompact T i).image (E i).symm.continuous
  have hint (i : T.Cell) : (_root_.interior (K i)).Nonempty := by
    rw [← (E i).symm.image_interior, image_nonempty, ← closure_nonempty_iff, (T.tile i).regularRegion]
    exact tile_region_nonempty _
  have hbd (i : T.Cell) : frontier (K i) = (penrosePolygon (kite i) (reflected i)).boundary ℝ :=
    markedPenroseTile_chart_frontier (T.tile i) (kite i) (reflected i) (F i)
      (reindex i) (hcycle i) (hvertex i)
  obtain ⟨δ, hδ, R, hR, hb⟩ := penrose_reference_bounds
  have hex (i : T.Cell) : ∃ p : Plane, Metric.ball p δ ⊆ _root_.interior (K i) :=
    (hb (kite i) (reflected i) (K i) (hcompact i) (hint i) (hbd i)).1
  have houter (i : T.Cell) : K i ⊆ Metric.closedBall 0 R :=
    (hb (kite i) (reflected i) (K i) (hcompact i) (hint i) (hbd i)).2
  choose p hball using hex
  have hcenter (i : T.Cell) : p i ∈ K i :=
    interior_subset (hball i (Metric.mem_ball_self hδ))
  have himage (i : T.Cell) : (T.tile i).region = E i '' K i := by
    symm
    change E i '' ((E i).symm '' (T.tile i).region) = _
    rw [image_image]
    simp
  have hmetric (i : T.Cell) (x y : Plane) :
      dist (E i x) (E i y) ≤ 2 * short * dist x y ∧
      short * dist x y ≤ 2 * dist (E i x) (E i y) := by
    change dist (F i x) (F i y) ≤ 2 * short * dist x y ∧
      short * dist x y ≤ 2 * dist (F i x) (F i y)
    simpa only [hnorm i] using cartesianSimilarity_dist (c i) (s i) (hs₀ i) x y
  refine ⟨{
    innerRadius := short * δ / 2
    outerRadius := 4 * short * R
    inner_pos := by positivity
    outer_pos := by positivity
    center := fun i => E i (p i)
    inner_subset := ?_
    subset_outer := ?_ }⟩
  · intro i x hx
    obtain ⟨q, rfl⟩ := (E i).surjective x
    rw [himage, ← (E i).image_interior]
    refine ⟨q, hball i ?_, rfl⟩
    rw [Metric.mem_ball] at hx ⊢
    have hh := (hmetric i q (p i)).2
    exact (mul_lt_mul_iff_right₀ hshort).mp (by linarith)
  · intro i x hx
    rw [himage] at hx
    obtain ⟨q, hq, rfl⟩ := hx
    have hdist : dist q (p i) ≤ 2 * R := by
      have hq' := houter i hq
      have hp' := houter i (hcenter i)
      rw [Metric.mem_closedBall] at hq' hp'
      linarith [dist_triangle q 0 (p i), dist_comm (0 : Plane) (p i)]
    apply (hmetric i q (p i)).1.trans
    calc
      2 * short * dist q (p i) ≤ (2 * short) * (2 * R) :=
        mul_le_mul_of_nonneg_left hdist (by positivity)
      _ = 4 * short * R := by ring

end MO407222
end MO407222_PenroseGeometry
section MO407222_PenroseRegions

open Set OMA.S_mo_407222

namespace MO407222

open Square

private noncomputable def horizontalShear (m : ℝ) : Plane ≃ₜ Plane where
  toFun p := (p.1 + m * |p.2|, p.2)
  invFun p := (p.1 - m * |p.2|, p.2)
  left_inv p := Prod.ext (add_sub_cancel_right _ _) rfl
  right_inv p := Prod.ext (sub_add_cancel _ _) rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private def linearShear (m : ℝ) : Plane →ₗ[ℝ] Plane :=
  (LinearMap.fst ℝ ℝ ℝ + m • LinearMap.snd ℝ ℝ ℝ).prod (LinearMap.snd ℝ ℝ ℝ)

private theorem shear_image_hull (m : ℝ) {S : Set Plane}
    (h : (∀ p ∈ S, 0 ≤ p.2) ∨ (∀ p ∈ S, p.2 ≤ 0)) :
    horizontalShear m '' convexHull ℝ S = convexHull ℝ (horizontalShear m '' S) := by
  have step (m' : ℝ) (he : EqOn (horizontalShear m) (linearShear m') (convexHull ℝ S)) :
      horizontalShear m '' convexHull ℝ S = convexHull ℝ (horizontalShear m '' S) := by
    rw [he.image_eq, (linearShear m').image_convexHull, (he.mono (subset_convexHull ℝ S)).image_eq]
  rcases h with h | h
  · apply step m
    have hs : convexHull ℝ S ⊆ LinearMap.snd ℝ ℝ ℝ ⁻¹' Ici (0 : ℝ) :=
      convexHull_min h ((convex_Ici _).linear_preimage _)
    intro p hp
    change (p.1 + m * |p.2|, p.2) = (p.1 + m * p.2, p.2)
    rw [abs_of_nonneg (hs hp)]
  · apply step (-m)
    have hs : convexHull ℝ S ⊆ LinearMap.snd ℝ ℝ ℝ ⁻¹' Iic (0 : ℝ) :=
      convexHull_min h ((convex_Iic _).linear_preimage _)
    intro p hp
    change (p.1 + m * |p.2|, p.2) = (p.1 + -m * p.2, p.2)
    rw [abs_of_nonpos (hs hp), mul_neg, neg_mul]

private noncomputable def wingShearAmount (kite : Bool) : ℝ :=
  (penroseAxis kite / 2 - penroseWingX) / penroseWingY

private noncomputable def diamondHeight (reflected : Bool) : ℝ :=
  if reflected then -penroseWingY else penroseWingY

private theorem diamondHeight_ne_zero (reflected : Bool) : diamondHeight reflected ≠ 0 := by
  cases reflected
  · exact penroseWingY_pos.ne'
  · exact neg_ne_zero.mpr penroseWingY_pos.ne'

private noncomputable def diamondChart (kite reflected : Bool) : Plane ≃ᵃ[ℝ] Plane :=
  ((LinearEquiv.prodCongr
      (Units.mulLeftLinearEquiv ℝ ℝ (Units.mk0 (-(penroseAxis kite / 2)) (by
        exact neg_ne_zero.mpr (div_pos (penroseAxis_pos kite) (by norm_num)).ne')))
      (Units.mulLeftLinearEquiv ℝ ℝ (Units.mk0 (diamondHeight reflected) (diamondHeight_ne_zero reflected)))).toAffineEquiv).trans
    (AffineEquiv.constVAdd ℝ Plane (penroseAxis kite / 2, 0))

private theorem diamondChart_apply (kite reflected : Bool) (p : Plane) :
    diamondChart kite reflected p =
      (penroseAxis kite / 2 + (-(penroseAxis kite / 2)) * p.1, diamondHeight reflected * p.2) := by
  change (penroseAxis kite / 2 + (-(penroseAxis kite / 2)) * p.1,
    0 + diamondHeight reflected * p.2) = _
  rw [zero_add]

private theorem shear_penroseVertex (kite reflected : Bool) (i : Fin 4) :
    horizontalShear (wingShearAmount kite) (penroseVertex kite reflected i) =
      diamondChart kite reflected (sqV i) := by
  have hy := penroseWingY_pos
  have hterm : wingShearAmount kite * penroseWingY = penroseAxis kite / 2 - penroseWingX := by
    unfold wingShearAmount
    exact div_mul_cancel₀ _ hy.ne'
  rw [diamondChart_apply]
  fin_cases i
  · change ((0 : ℝ) + wingShearAmount kite * |(0 : ℝ)|, (0 : ℝ)) =
      (penroseAxis kite / 2 + (-(penroseAxis kite / 2)) * 1, diamondHeight reflected * 0)
    apply Prod.ext <;> simp
  · change (penroseWingX + wingShearAmount kite * |diamondHeight reflected|, diamondHeight reflected) =
      (penroseAxis kite / 2 + (-(penroseAxis kite / 2)) * 0, diamondHeight reflected * 1)
    have hAbs : |diamondHeight reflected| = penroseWingY := by
      cases reflected <;> simp [diamondHeight, abs_of_pos hy]
    rw [hAbs, hterm]
    apply Prod.ext <;> simp
  · change (penroseAxis kite + wingShearAmount kite * |(0 : ℝ)|, (0 : ℝ)) =
      (penroseAxis kite / 2 + (-(penroseAxis kite / 2)) * (-1), diamondHeight reflected * 0)
    apply Prod.ext <;> simp
  · have h : (if reflected then penroseWingY else -penroseWingY) = -diamondHeight reflected := by
      cases reflected <;> simp [diamondHeight]
    change (penroseWingX + wingShearAmount kite * |if reflected then penroseWingY else -penroseWingY|,
      if reflected then penroseWingY else -penroseWingY) =
        (penroseAxis kite / 2 + (-(penroseAxis kite / 2)) * 0, diamondHeight reflected * (-1))
    have hAbs : |diamondHeight reflected| = penroseWingY := by
      cases reflected <;> simp [diamondHeight, abs_of_pos hy]
    rw [h, abs_neg, hAbs, hterm]
    apply Prod.ext <;> simp

private theorem shear_penrose_edge (kite reflected : Bool) (i : Fin 4) :
    horizontalShear (wingShearAmount kite) '' (penrosePolygon kite reflected).edgeSet ℝ i =
      diamondChart kite reflected '' sqPoly.edgeSet ℝ i := by
  rw [Polygon.edgeSet, Polygon.edgeSet, affineSegment_eq_segment, affineSegment_eq_segment]
  change horizontalShear (wingShearAmount kite) '' segment ℝ (penroseVertex kite reflected i)
      (penroseVertex kite reflected (finRotate 4 i)) =
    (diamondChart kite reflected).toAffineMap '' segment ℝ (sqV i) (sqV (finRotate 4 i))
  rw [image_segment]
  change horizontalShear (wingShearAmount kite) '' segment ℝ (penroseVertex kite reflected i)
      (penroseVertex kite reflected (finRotate 4 i)) =
    segment ℝ (diamondChart kite reflected (sqV i)) (diamondChart kite reflected (sqV (finRotate 4 i)))
  rw [← shear_penroseVertex, ← shear_penroseVertex, ← convexHull_pair, ← convexHull_pair]
  have h :
      (0 ≤ (penroseVertex kite reflected i).2 ∧ 0 ≤ (penroseVertex kite reflected (finRotate 4 i)).2) ∨
      ((penroseVertex kite reflected i).2 ≤ 0 ∧ (penroseVertex kite reflected (finRotate 4 i)).2 ≤ 0) := by
    have hy := penroseWingY_pos.le
    have rot₀ : finRotate 4 (0 : Fin 4) = 1 := by decide
    have rot₁ : finRotate 4 (1 : Fin 4) = 2 := by decide
    have rot₂ : finRotate 4 (2 : Fin 4) = 3 := by decide
    have rot₃ : finRotate 4 (3 : Fin 4) = 0 := by decide
    fin_cases i <;> cases reflected <;> simp [rot₀, rot₁, rot₂, rot₃, hy]
  rw [shear_image_hull]
  · rw [image_pair]
  · rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact Or.inl (by rintro p (rfl | rfl); exacts [h₁, h₂])
    · exact Or.inr (by rintro p (rfl | rfl); exacts [h₁, h₂])

private theorem shear_region_eq_diamond {K : Set Plane} (kite reflected : Bool)
    (hK : IsCompact K) (hne : K.Nonempty) (hreg : closure (_root_.interior K) = K)
    (hfront : frontier K = (penrosePolygon kite reflected).boundary ℝ) :
    horizontalShear (wingShearAmount kite) '' K = diamondChart kite reflected '' sqReg := by
  let H := horizontalShear (wingShearAmount kite)
  let F := diamondChart kite reflected
  let E := F.toContinuousAffineEquiv.toHomeomorph
  let P := E '' sqReg
  change H '' K = P
  have hQreg : closure (_root_.interior (H '' K)) = H '' K := by
    rw [← H.image_interior, ← H.image_closure, hreg]
  have hPreg : closure (_root_.interior P) = P := by
    rw [← E.image_interior, ← E.image_closure, sqReg_closure_interior]
  have hPint : (_root_.interior P).Nonempty := by
    rw [← E.image_interior, image_nonempty]
    exact ⟨0, sqReg_zero_mem_interior⟩
  have hPc : IsCompact P :=
    (Metric.isCompact_of_isClosed_isBounded sqReg_closed sqReg_bounded).image E.continuous
  have hPconv : Convex ℝ P := sqReg_convex.affine_image F.toAffineMap
  have hboundaries : frontier (H '' K) = frontier P := by
    rw [← H.image_frontier, ← E.image_frontier, hfront, sqReg_boundary, Polygon.boundary,
      Polygon.boundary, image_iUnion, image_iUnion]
    exact congrArg (fun g : Fin 4 → Set Plane => ⋃ i, g i) (funext (shear_penrose_edge kite reflected))
  exact eq_of_frontier_eq_of_convex (hK.image H.continuous).isClosed hQreg
    (hK.image H.continuous).isBounded (hne.image H) hPc.isClosed hPconv hPint hPc.isBounded
    hPreg hboundaries

private theorem diamond_half_mem {p : Plane} {s : ℝ} (hs : s ^ 2 = 1)
    (hp : p ∈ sqReg) (hside : 0 ≤ s * p.2) :
    p ∈ convexHull ℝ ({(1, 0), (0, s), (-1, 0)} : Set Plane) := by
  let y := s * p.2
  have hsAbs : |s| = 1 := (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp
    (by rw [sq_abs, hs, one_pow])
  have hy : y = |p.2| := by
    change s * p.2 = |p.2|
    rw [← abs_of_nonneg hside, abs_mul, hsAbs, one_mul]
  have hxy : |p.1| + y ≤ 1 := by
    rw [hy, abs_add_abs_eq_max]
    exact max_le hp.1 hp.2
  let a := (1 - y + p.1) / 2
  let b := (1 - y - p.1) / 2
  have ha : 0 ≤ a := by dsimp [a]; linarith [neg_abs_le p.1]
  have hb : 0 ≤ b := by dsimp [b]; linarith [le_abs_self p.1]
  refine mem_convexHull_of_exists_fintype ![a, y, b] ![(1, 0), (0, s), (-1, 0)] ?_ ?_ ?_ ?_
  · intro i
    fin_cases i
    · exact ha
    · exact hside
    · exact hb
  · rw [Fin.sum_univ_three]
    change a + y + b = 1
    dsimp [a, b]
    ring
  · intro i
    fin_cases i <;> simp
  · rw [Fin.sum_univ_three]
    change a • ((1, 0) : Plane) + y • (0, s) + b • (-1, 0) = p
    apply Prod.ext
    · change a * 1 + y * 0 + b * (-1) = p.1
      dsimp [a, b]
      ring
    · change a * 0 + y * s + b * 0 = p.2
      dsimp [y]
      linear_combination p.2 * hs

private theorem sqReg_eq_two_triangles :
    sqReg = convexHull ℝ ({sqV 0, sqV 1, sqV 2} : Set Plane) ∪
      convexHull ℝ ({sqV 0, sqV 3, sqV 2} : Set Plane) := by
  apply Subset.antisymm
  · intro p hp
    rcases le_total 0 p.2 with h | h
    · exact Or.inl (diamond_half_mem (s := 1) (by norm_num) hp (by simpa only [one_mul] using h))
    · exact Or.inr (diamond_half_mem (s := -1) (by norm_num) hp (by linarith))
  · apply union_subset <;> apply convexHull_min _ sqReg_convex <;>
      rintro _ (rfl | rfl | rfl) <;> apply sqV_mem

noncomputable def penroseRegion (kite reflected : Bool) : Set Plane :=
  convexHull ℝ ({penroseVertex kite reflected 0, penroseVertex kite reflected 1,
    penroseVertex kite reflected 2} : Set Plane) ∪
  convexHull ℝ ({penroseVertex kite reflected 0, penroseVertex kite reflected 3,
    penroseVertex kite reflected 2} : Set Plane)

private theorem shear_reference_region (kite reflected : Bool) :
    horizontalShear (wingShearAmount kite) '' penroseRegion kite reflected =
      diamondChart kite reflected '' sqReg := by
  let V := penroseVertex kite reflected
  let H := horizontalShear (wingShearAmount kite)
  let F := diamondChart kite reflected
  have hhalf (j : Fin 4) :
      H '' convexHull ℝ ({V 0, V j, V 2} : Set Plane) =
        F '' convexHull ℝ ({sqV 0, sqV j, sqV 2} : Set Plane) := by
    have hsign : (∀ p ∈ ({V 0, V j, V 2} : Set Plane), 0 ≤ p.2) ∨
        (∀ p ∈ ({V 0, V j, V 2} : Set Plane), p.2 ≤ 0) := by
      rcases le_total 0 (V j).2 with hj | hj
      · left
        rintro _ (rfl | rfl | rfl)
        · exact le_refl _
        · exact hj
        · exact le_refl _
      · right
        rintro _ (rfl | rfl | rfl)
        · exact le_refl _
        · exact hj
        · exact le_refl _
    change horizontalShear (wingShearAmount kite) '' convexHull ℝ ({V 0, V j, V 2} : Set Plane) =
      F.toAffineMap '' convexHull ℝ ({sqV 0, sqV j, sqV 2} : Set Plane)
    rw [shear_image_hull _ hsign, F.toAffineMap.image_convexHull,
      image_insert_eq, image_pair, image_insert_eq, image_pair]
    exact congrArg (convexHull ℝ) (by
      change ({H (V 0), H (V j), H (V 2)} : Set Plane) = {F (sqV 0), F (sqV j), F (sqV 2)}
      simp only [H, V, F, shear_penroseVertex])
  change H '' (convexHull ℝ ({V 0, V 1, V 2} : Set Plane) ∪
    convexHull ℝ ({V 0, V 3, V 2} : Set Plane)) = F '' sqReg
  rw [sqReg_eq_two_triangles, image_union, image_union, hhalf 1, hhalf 3]

theorem penroseRegion_closedDisk (kite reflected : Bool) :
    Nonempty (penroseRegion kite reflected ≃ₜ ↥(windowBox 1)) := by
  let H := horizontalShear (wingShearAmount kite)
  let E := (diamondChart kite reflected).toContinuousAffineEquiv.toHomeomorph
  have he : H '' penroseRegion kite reflected = E '' sqReg := shear_reference_region kite reflected
  obtain ⟨D⟩ := sqReg_closedDisk
  exact ⟨(H.image _).trans ((Homeomorph.setCongr he).trans ((E.image _).symm.trans D))⟩

theorem penroseRegion_regularClosed (kite reflected : Bool) :
    closure (_root_.interior (penroseRegion kite reflected)) = penroseRegion kite reflected := by
  let H := horizontalShear (wingShearAmount kite)
  let E := (diamondChart kite reflected).toContinuousAffineEquiv.toHomeomorph
  have he : H '' penroseRegion kite reflected = E '' sqReg := shear_reference_region kite reflected
  apply H.injective.image_injective
  rw [H.image_closure, H.image_interior, he, ← E.image_interior, ← E.image_closure, sqReg_closure_interior]

theorem penroseRegion_boundary (kite reflected : Bool) :
    frontier (penroseRegion kite reflected) = (penrosePolygon kite reflected).boundary ℝ := by
  let H := horizontalShear (wingShearAmount kite)
  let E := (diamondChart kite reflected).toContinuousAffineEquiv.toHomeomorph
  have he : H '' penroseRegion kite reflected = E '' sqReg := shear_reference_region kite reflected
  apply H.injective.image_injective
  rw [H.image_frontier, he, ← E.image_frontier, sqReg_boundary, Polygon.boundary, Polygon.boundary,
    image_iUnion, image_iUnion]
  exact iUnion_congr fun i => (shear_penrose_edge kite reflected i).symm

theorem penroseDart_midAxis_interior (r : Bool) :
    AffineMap.lineMap (penroseVertex false r 0) (penroseVertex false r 2) (1 / 2 : ℝ) ∈
      _root_.interior (penroseRegion false r) := by
  let H := horizontalShear (wingShearAmount false)
  let E := (diamondChart false r).toContinuousAffineEquiv.toHomeomorph
  have he : H '' penroseRegion false r = E '' sqReg := shear_reference_region false r
  have hp : E 0 ∈ _root_.interior (E '' sqReg) := by
    rw [← E.image_interior]
    exact mem_image_of_mem E sqReg_zero_mem_interior
  have hm : H (AffineMap.lineMap (penroseVertex false r 0) (penroseVertex false r 2) (1 / 2 : ℝ)) = E 0 := by
    rw [AffineMap.lineMap_apply_module, penroseVertex_zero, penroseVertex_two, smul_zero, zero_add]
    change H ((1 / 2 : ℝ) • ((1, 0) : Plane)) = diamondChart false r 0
    rw [diamondChart_apply]
    apply Prod.ext <;> simp [H, horizontalShear, penroseAxis]
  rw [← hm, ← he, ← H.image_interior] at hp
  obtain ⟨p, hp, heq⟩ := hp
  rwa [H.injective heq] at hp

theorem penroseVertex_injective (kite reflected : Bool) :
    Function.Injective (penroseVertex kite reflected) := by
  intro i j h
  have he := congrArg (horizontalShear (wingShearAmount kite)) h
  rw [shear_penroseVertex, shear_penroseVertex] at he
  exact sqV_injective ((diamondChart kite reflected).injective he)

private theorem collinear_triple_det_zero {a b c : Plane} (h : Collinear ℝ ({a, b, c} : Set Plane)) :
    (b.1-a.1)*(c.2-a.2) - (b.2-a.2)*(c.1-a.1) = 0 := by
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem (k := ℝ) (show a ∈ ({a,b,c} : Set Plane) by simp)).mp h
  obtain ⟨s, hs⟩ := hv b (by simp)
  obtain ⟨t, ht⟩ := hv c (by simp)
  rw [hs, ht]
  change (s*v.1+a.1-a.1)*(t*v.2+a.2-a.2) - (s*v.2+a.2-a.2)*(t*v.1+a.1-a.1) = 0
  ring

theorem penroseVertex_genuineCorners (kite reflected : Bool) (i : Fin 4) :
    ¬ Collinear ℝ ({penroseVertex kite reflected i, penroseVertex kite reflected (finRotate 4 i),
      penroseVertex kite reflected (finRotate 4 (finRotate 4 i))} : Set Plane) := by
  intro hc
  have h := collinear_triple_det_zero hc
  have hx : 0 < penroseWingX := by unfold penroseWingX; positivity
  have hy : 0 < penroseWingY := penroseWingY_pos
  have ha : 0 < penroseAxis kite := penroseAxis_pos kite
  have hdiff : penroseAxis kite - penroseWingX ≠ 0 := by
    cases kite
    · have hh : 1 < penroseWingX := by unfold penroseWingX; linarith [Real.goldenRatio_sq, Real.one_lt_goldenRatio]
      exact (sub_neg.mpr hh).ne
    · have hh : penroseWingX < Real.goldenRatio := by
        unfold penroseWingX
        nlinarith [mul_pos Real.goldenRatio_pos (sub_pos.mpr Real.goldenRatio_lt_two)]
      exact (sub_pos.mpr hh).ne'
  have hrot₀ : finRotate 4 (0 : Fin 4) = 1 := by decide
  have hrot₁ : finRotate 4 (1 : Fin 4) = 2 := by decide
  have hrot₂ : finRotate 4 (2 : Fin 4) = 3 := by decide
  have hrot₃ : finRotate 4 (3 : Fin 4) = 0 := by decide
  fin_cases i <;> cases reflected <;>
    simp [hrot₀, hrot₁, hrot₂, hrot₃] at h <;>
    rcases h with h | h <;> first | exact hdiff h | linarith only [h, hx, hy, ha]

theorem penroseRegion_eq_of_frontier {K : Set Plane} (kite reflected : Bool)
    (hK : IsCompact K) (hne : K.Nonempty) (hreg : closure (_root_.interior K) = K)
    (hfront : frontier K = (penrosePolygon kite reflected).boundary ℝ) :
    K = penroseRegion kite reflected :=
  (horizontalShear (wingShearAmount kite)).injective.image_injective
    ((shear_region_eq_diamond kite reflected hK hne hreg hfront).trans
      (shear_reference_region kite reflected).symm)

theorem markedPenroseTile_chart_region (T : PlaneTiling) (i : T.Cell) (kite reflected : Bool)
    (F : Plane ≃ᵃ[ℝ] Plane) (e : Fin 4 ≃ Fin (T.tile i).sideCount)
    (hcycle : ∀ j, finRotate (T.tile i).sideCount (e j) = e (j + 1))
    (hvertex : ∀ j, (T.tile i).polygon (e j) = F (penroseVertex kite reflected j)) :
    (T.tile i).region = F '' penroseRegion kite reflected := by
  let E := F.toContinuousAffineEquiv.toHomeomorph
  let K := E.symm '' (T.tile i).region
  have hK : IsCompact K := (region_isCompact T i).image E.symm.continuous
  have hne : K.Nonempty := (tile_region_nonempty (T.tile i)).image E.symm
  have hreg : closure (_root_.interior K) = K := by
    rw [← E.symm.image_interior, ← E.symm.image_closure, (T.tile i).regularRegion]
  have hfront : frontier K = (penrosePolygon kite reflected).boundary ℝ :=
    markedPenroseTile_chart_frontier (T.tile i) kite reflected F e hcycle hvertex
  have hident := penroseRegion_eq_of_frontier kite reflected hK hne hreg hfront
  change (T.tile i).region = E '' penroseRegion kite reflected
  rw [← hident]
  change (T.tile i).region = E '' (E.symm '' (T.tile i).region)
  rw [image_image]
  simp

end MO407222
end MO407222_PenroseRegions
section MO407222_PenroseEdges

open Set OMA.S_mo_407222

namespace MO407222

noncomputable def penroseRotation : ℂ :=
  ⟨Real.goldenRatio / 2, penroseWingY / Real.goldenRatio⟩

theorem penroseRotation_normSq : Complex.normSq penroseRotation = 1 := by
  have hφ : Real.goldenRatio ≠ 0 := Real.goldenRatio_pos.ne'
  rw [Complex.normSq_apply]
  change (Real.goldenRatio / 2) * (Real.goldenRatio / 2) +
    penroseWingY / Real.goldenRatio * (penroseWingY / Real.goldenRatio) = 1
  have hw : penroseWingY ^ 2 =
      Real.goldenRatio ^ 2 - (Real.goldenRatio ^ 2 / 2) ^ 2 := by
    simpa [penroseWingX] using penroseWingY_sq
  generalize Real.goldenRatio = φ at *
  field_simp
  nlinarith [hw]

theorem penroseRotation_sq : penroseRotation ^ 2 =
    (Real.goldenRatio : ℂ) * penroseRotation - 1 := by
  have h := penroseRotation_normSq
  rw [Complex.normSq_apply] at h
  have hre : penroseRotation.re = Real.goldenRatio / 2 := rfl
  apply Complex.ext <;> simp only [pow_two, Complex.mul_re, Complex.mul_im, Complex.sub_re,
    Complex.sub_im, Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero, sub_zero] <;>
    rw [hre] <;> rw [hre] at h <;> nlinarith only [h]

private theorem penroseRotation_cube : penroseRotation ^ 3 =
    (Real.goldenRatio : ℂ) * penroseRotation - Real.goldenRatio := by
  have hφ : (Real.goldenRatio : ℂ) ^ 2 = Real.goldenRatio + 1 := by
    exact_mod_cast Real.goldenRatio_sq
  calc
    penroseRotation ^ 3 = (Real.goldenRatio : ℂ) * penroseRotation ^ 2 - penroseRotation := by
      linear_combination penroseRotation * penroseRotation_sq
    _ = _ := by
      rw [penroseRotation_sq]
      linear_combination penroseRotation * hφ

private theorem penroseRotation_fourth : penroseRotation ^ 4 =
    penroseRotation - Real.goldenRatio := by
  have hφ : (Real.goldenRatio : ℂ) ^ 2 = Real.goldenRatio + 1 := by
    exact_mod_cast Real.goldenRatio_sq
  calc
    penroseRotation ^ 4 = (Real.goldenRatio : ℂ) * penroseRotation ^ 2 -
        (Real.goldenRatio : ℂ) * penroseRotation := by
      linear_combination penroseRotation * penroseRotation_cube
    _ = _ := by
      rw [penroseRotation_sq]
      linear_combination penroseRotation * hφ

theorem penroseRotation_fifth : penroseRotation ^ 5 = -1 := by
  rw [pow_succ, penroseRotation_fourth]
  linear_combination penroseRotation_sq

theorem penroseRotation_tenth : penroseRotation ^ 10 = 1 := by
  rw [show (10 : ℕ) = 5 * 2 by decide, pow_mul, penroseRotation_fifth]
  norm_num

noncomputable def penroseEdgeLength (i : Fin 4) : ℝ :=
  if i = 0 ∨ i = 3 then Real.goldenRatio else 1

def penroseEdgeTurn (kite reflected : Bool) : Fin 4 → Fin 10 :=
  if reflected then ![9, if kite then 2 else 3, if kite then 3 else 2, 6]
  else ![1, if kite then 8 else 7, if kite then 7 else 8, 4]

theorem penroseRotation_scaled :
    (Real.goldenRatio : ℂ) * penroseRotation = ⟨penroseWingX, penroseWingY⟩ := by
  have hφ : Real.goldenRatio ≠ 0 := Real.goldenRatio_pos.ne'
  apply Complex.ext
  · change Real.goldenRatio * (Real.goldenRatio / 2) - 0 * _ = penroseWingX
    unfold penroseWingX
    ring
  · change Real.goldenRatio * (penroseWingY / Real.goldenRatio) + 0 * _ = penroseWingY
    rw [zero_mul, add_zero, mul_div_cancel₀ _ hφ]

private theorem penroseRotation_pow_seven : penroseRotation ^ 7 = -penroseRotation ^ 2 := by
  rw [show (7 : ℕ) = 5 + 2 by decide, pow_add, penroseRotation_fifth, neg_one_mul]

private theorem penroseRotation_pow_eight : penroseRotation ^ 8 = -penroseRotation ^ 3 := by
  rw [show (8 : ℕ) = 5 + 3 by decide, pow_add, penroseRotation_fifth, neg_one_mul]

private theorem penroseRotation_pow_nine : penroseRotation ^ 9 = -penroseRotation ^ 4 := by
  rw [show (9 : ℕ) = 5 + 4 by decide, pow_add, penroseRotation_fifth, neg_one_mul]

theorem penroseEdge_vector (kite reflected : Bool) (i : Fin 4) :
    Complex.equivRealProd.symm (penroseVertex kite reflected (i + 1)) -
      Complex.equivRealProd.symm (penroseVertex kite reflected i) =
    (penroseEdgeLength i : ℂ) * penroseRotation ^ (penroseEdgeTurn kite reflected i).val := by
  have h₄ : (Real.goldenRatio : ℂ) * penroseRotation ^ 4 = ⟨-penroseWingX, penroseWingY⟩ := by
    rw [penroseRotation_fourth, mul_sub, penroseRotation_scaled]
    apply Complex.ext
    · change penroseWingX - (Real.goldenRatio * Real.goldenRatio - 0 * 0) = -penroseWingX
      unfold penroseWingX
      ring
    · simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, zero_mul, add_zero, sub_zero]
  have h₆ : penroseRotation ^ 6 = -penroseRotation := by
    rw [pow_succ, penroseRotation_fifth, neg_one_mul]
  have hφ : Real.goldenRatio ≠ 0 := Real.goldenRatio_pos.ne'
  have hre : penroseRotation.re = Real.goldenRatio / 2 := rfl
  have him : penroseRotation.im = penroseWingY / Real.goldenRatio := rfl
  fin_cases i <;> cases reflected <;> cases kite <;>
    simp only [penroseEdgeLength, penroseEdgeTurn, penroseVertex_zero,
      penroseVertex_one, penroseVertex_two, penroseVertex_three, Bool.false_eq_true,
      if_false, if_true, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Fin.isValue, Fin.reduceAdd, Fin.reduceEq, false_or, or_true, true_or, or_false,
      Fin.val_ofNat, Nat.reduceMod, penroseRotation_pow_seven,
      penroseRotation_pow_eight, penroseRotation_pow_nine, h₆, mul_neg, h₄, penroseRotation_sq,
      penroseRotation_cube, pow_one, penroseRotation_scaled, Complex.ofReal_one, one_mul,
      Complex.equivRealProd_symm_apply] <;>
    apply Complex.ext <;>
    simp [Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im,
      Complex.ofReal_re, Complex.ofReal_im, hre, him, penroseWingX,
      penroseRotation_pow_seven, penroseRotation_pow_eight, penroseRotation_pow_nine,
      penroseRotation_fourth, penroseRotation_sq, penroseRotation_cube,
      penroseRotation_scaled, h₆, h₄, penroseAxis, Bool.false_eq_true, if_true,
      if_false, Real.goldenRatio_sq] <;>
    field_simp [hφ] <;> ring_nf <;> norm_num [Real.sq_sqrt] <;> ring

end MO407222
end MO407222_PenroseEdges
section MO407222_PenroseAdjacency

open Set OMA.S_mo_407222

namespace MO407222

theorem penroseWingX_gt_one : 1 < penroseWingX := by
  unfold penroseWingX
  nlinarith [Real.goldenRatio_sq, Real.goldenRatio_pos]

theorem penroseWingX_lt_three_halves : penroseWingX < 3 / 2 := by
  unfold penroseWingX
  nlinarith [Real.goldenRatio_sq, Real.goldenRatio_pos, Real.goldenRatio_lt_two]

theorem two_penroseWingX_sub_one : 2 * penroseWingX - 1 = Real.goldenRatio := by
  unfold penroseWingX
  nlinarith [Real.goldenRatio_sq]

theorem dart_reflex_point_mem_region {t : ℝ} (ht0 : 0 < t) (ht : t < 1 / 2) :
    ((1 : ℝ) - t * (penroseWingX - 1), -t * penroseWingY) ∈ penroseRegion false false := by
  have hw1 : 1 < penroseWingX := penroseWingX_gt_one
  have hφ : 2 * penroseWingX - 1 = Real.goldenRatio := two_penroseWingX_sub_one
  have hφ2 : Real.goldenRatio < 2 := Real.goldenRatio_lt_two
  set α : ℝ := 2 * t * (penroseWingX - 1) with hαdef
  set β : ℝ := 1 - t * (2 * penroseWingX - 1) with hβdef
  have hα : 0 ≤ α := by rw [hαdef]; positivity
  have hβ : 0 ≤ β := by rw [hβdef]; nlinarith
  have hsum : α + β + t = 1 := by rw [hαdef, hβdef]; ring
  have hmem : α • (0 : Plane) + β • (1, 0) + t • (penroseWingX, -penroseWingY) ∈
      convexHull ℝ ({(0 : Plane), (1, 0), (penroseWingX, -penroseWingY)} : Set Plane) := by
    have h := (convex_convexHull ℝ
      ({(0 : Plane), (1, 0), (penroseWingX, -penroseWingY)} : Set Plane)).sum_mem
      (t := Finset.univ) (w := ![α, β, t]) (z := ![0, (1, 0), (penroseWingX, -penroseWingY)])
      (by
        intro i _
        fin_cases i <;> simp [hα, hβ, ht0.le])
      (by simp [Fin.sum_univ_three, hsum])
      (by
        intro i _
        fin_cases i <;> exact subset_convexHull ℝ _ (by simp))
    convert h using 1
    simp [Fin.sum_univ_three]
  have hEq : α • (0 : Plane) + β • (1, 0) + t • (penroseWingX, -penroseWingY) =
      ((1 : ℝ) - t * (penroseWingX - 1), -t * penroseWingY) := by
    rw [hαdef, hβdef]
    apply Prod.ext
    · simp
      ring
    · simp
  have hset : ({(0 : Plane), (1, 0), (penroseWingX, -penroseWingY)} : Set Plane) =
      ({penroseVertex false false 0, penroseVertex false false 3,
        penroseVertex false false 2} : Set Plane) := by
    ext x
    simp [penroseVertex, penroseAxis]
    tauto
  rw [penroseRegion, ← hset]
  exact Or.inr (hEq ▸ hmem)

end MO407222
end MO407222_PenroseAdjacency
section MO407222_PenroseDartInterior

open Set OMA.S_mo_407222

namespace MO407222

theorem mem_interior_axis_triangle {d x y u v : ℝ} (hd : d ≠ 0) (hy : y ≠ 0)
    (hu : 0 < u) (hv : 0 < v) (hw : u + v < 1) :
    u • ((d, 0) : Plane) + v • (x, y) ∈
      _root_.interior (convexHull ℝ ({(0 : Plane), (d, 0), (x, y)} : Set Plane)) := by
  let b (p : Plane) : ℝ := p.2 / y
  let a (p : Plane) : ℝ := (p.1 - x * b p) / d
  let c (p : Plane) : ℝ := 1 - a p - b p
  have hb : Continuous b := continuous_snd.div_const y
  have ha : Continuous a := (continuous_fst.sub (continuous_const.mul hb)).div_const d
  have hc : Continuous c := (continuous_const.sub ha).sub hb
  let U : Set Plane := {p | 0 < c p} ∩ {p | 0 < a p} ∩ {p | 0 < b p}
  have hU : IsOpen U :=
    ((isOpen_lt continuous_const hc).inter (isOpen_lt continuous_const ha)).inter
      (isOpen_lt continuous_const hb)
  apply mem_interior.mpr
  refine ⟨U, ?_, hU, ?_⟩
  · intro p hp
    obtain ⟨⟨hpc, hpa⟩, hpb⟩ := hp
    change 0 < c p at hpc
    change 0 < a p at hpa
    change 0 < b p at hpb
    have hsum : c p + a p + b p = 1 := by dsimp [c]; ring
    have hmem := (convex_convexHull ℝ
      ({(0 : Plane), (d, 0), (x, y)} : Set Plane)).sum_mem
      (t := Finset.univ) (w := ![c p, a p, b p]) (z := ![0, (d, 0), (x, y)])
      (by
        intro i _
        fin_cases i <;> simp [hpc.le, hpa.le, hpb.le])
      (by simp [Fin.sum_univ_three, hsum])
      (by
        intro i _
        fin_cases i <;> exact subset_convexHull ℝ _ (by simp))
    have heq : c p • (0 : Plane) + a p • (d, 0) + b p • (x, y) = p := by
      apply Prod.ext
      · change c p * 0 + a p * d + b p * x = p.1
        simp only [a, div_mul_cancel₀ _ hd]
        ring
      · change c p * 0 + a p * 0 + b p * y = p.2
        simp [b, hy]
    have hmem' : c p • (0 : Plane) + a p • (d, 0) + b p • (x, y) ∈
        convexHull ℝ ({(0 : Plane), (d, 0), (x, y)} : Set Plane) := by
      simpa [Fin.sum_univ_three] using hmem
    rwa [heq] at hmem'
  · let p : Plane := u • ((d, 0) : Plane) + v • (x, y)
    change (0 < c p ∧ 0 < a p) ∧ 0 < b p
    have hpb : b p = v := by
      change (u * 0 + v * y) / y = v
      simp [hy]
    have hpa : a p = u := by
      change (u * d + v * x - x * b p) / d = u
      rw [hpb]
      rw [show u * d + v * x - x * v = u * d by ring, mul_div_cancel_right₀ _ hd]
    have hpc : 0 < c p := by
      dsimp [c]
      rw [hpa, hpb]
      linarith
    exact ⟨⟨hpc, hpa ▸ hu⟩, hpb ▸ hv⟩

private theorem dart_reflex_extension_mem_triangle {y t : ℝ} (hy : y ≠ 0)
    (ht0 : 0 < t) (ht : t < 1 / 2) :
    (1, 0) + t • ((1, 0) - (penroseWingX, -y) : Plane) ∈
      _root_.interior (convexHull ℝ ({(0 : Plane), (1, 0), (penroseWingX, y)} : Set Plane)) := by
  have hu : 0 < 1 - t * (2 * penroseWingX - 1) := by
    rw [two_penroseWingX_sub_one]
    nlinarith [mul_lt_mul_of_pos_left Real.goldenRatio_lt_two ht0]
  have hw : (1 - t * (2 * penroseWingX - 1)) + t < 1 := by
    nlinarith [mul_pos (sub_pos.mpr penroseWingX_gt_one) ht0]
  convert mem_interior_axis_triangle one_ne_zero hy hu ht0 hw using 1
  apply Prod.ext
  · simp
    ring
  · simp

theorem dart_reflex_extension_mem_interior (reflected : Bool) (wing : Fin 4)
    (hwing : wing = 1 ∨ wing = 3) {t : ℝ} (ht0 : 0 < t) (ht : t < 1 / 2) :
    penroseVertex false reflected 2 + t •
      (penroseVertex false reflected 2 - penroseVertex false reflected wing) ∈
        _root_.interior (penroseRegion false reflected) := by
  have hy := penroseWingY_pos.ne'
  have hpos := dart_reflex_extension_mem_triangle hy ht0 ht
  have hneg := dart_reflex_extension_mem_triangle (neg_ne_zero.mpr hy) ht0 ht
  have hswap (w : Plane) : ({0, w, (1, 0)} : Set Plane) = {0, (1, 0), w} := by
    ext p
    simp only [mem_insert_iff, mem_singleton_iff]
    tauto
  rcases hwing with rfl | rfl
  · cases reflected <;>
      simp only [penroseRegion, penroseVertex_zero, penroseVertex_one, penroseVertex_two,
        penroseVertex_three, penroseAxis, Bool.false_eq_true, if_false, if_true] <;>
      apply interior_mono subset_union_right <;>
      rw [hswap] <;>
      first | simpa only [neg_neg] using hneg | exact hpos
  · cases reflected <;>
      simp only [penroseRegion, penroseVertex_zero, penroseVertex_one, penroseVertex_two,
        penroseVertex_three, penroseAxis, Bool.false_eq_true, if_false, if_true] <;>
      apply interior_mono subset_union_left <;>
      rw [hswap] <;>
      first | simpa only [neg_neg] using hneg | exact hpos

end MO407222
end MO407222_PenroseDartInterior
section MO407222_PenroseEdgeAlignment

open Set OMA.S_mo_407222

namespace MO407222

theorem penroseChart_edgeSet (t : Tile) (kite reflected : Bool)
    (F : Plane ≃ᵃ[ℝ] Plane) (e : Fin 4 ≃ Fin t.sideCount)
    (hcycle : ∀ a, finRotate t.sideCount (e a) = e (a + 1))
    (hvertex : ∀ a, t.polygon (e a) = F (penroseVertex kite reflected a)) (a : Fin 4) :
    t.polygon.edgeSet ℝ (e a) = segment ℝ (F (penroseVertex kite reflected a))
      (F (penroseVertex kite reflected (a + 1))) := by
  rw [Polygon.edgeSet, affineSegment_eq_segment, hcycle, hvertex, hvertex]

private theorem penroseEdgeLength_pos (i : Fin 4) : 0 < penroseEdgeLength i := by
  unfold penroseEdgeLength
  split
  · exact Real.goldenRatio_pos
  · exact zero_lt_one

theorem penroseEdgeLength_eq_one_iff (i : Fin 4) :
    penroseEdgeLength i = 1 ↔ i = 1 ∨ i = 2 := by
  fin_cases i <;> simp [penroseEdgeLength, ne_of_gt Real.one_lt_goldenRatio]

private theorem penroseChart_edge_norm (kite reflected : Bool) (a : Fin 4)
    (c s : ℂ) (hs : s ≠ 0) :
    ‖Complex.equivRealProd.symm (cartesianSimilarity c s hs (penroseVertex kite reflected (a + 1))) -
      Complex.equivRealProd.symm (cartesianSimilarity c s hs (penroseVertex kite reflected a))‖ =
      ‖s‖ * penroseEdgeLength a := by
  have hrot : ‖penroseRotation‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [← Complex.normSq_eq_norm_sq, penroseRotation_normSq, one_pow]
  simp only [cartesianSimilarity_apply, Equiv.symm_apply_apply]
  rw [show c + s * Complex.equivRealProd.symm (penroseVertex kite reflected (a + 1)) -
      (c + s * Complex.equivRealProd.symm (penroseVertex kite reflected a)) =
      s * (Complex.equivRealProd.symm (penroseVertex kite reflected (a + 1)) -
        Complex.equivRealProd.symm (penroseVertex kite reflected a)) by ring,
    penroseEdge_vector, norm_mul, norm_mul, norm_pow, hrot, one_pow, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (penroseEdgeLength_pos a)]

theorem penroseChart_edge_length_eq (kite reflected kite' reflected' : Bool)
    (a b : Fin 4) (c s c' s' : ℂ) (hs : s ≠ 0) (hs' : s' ≠ 0) (hscale : ‖s‖ = ‖s'‖)
    (hedge : segment ℝ (cartesianSimilarity c s hs (penroseVertex kite reflected a))
      (cartesianSimilarity c s hs (penroseVertex kite reflected (a + 1))) =
      segment ℝ (cartesianSimilarity c' s' hs' (penroseVertex kite' reflected' b))
        (cartesianSimilarity c' s' hs' (penroseVertex kite' reflected' (b + 1)))) :
    penroseEdgeLength a = penroseEdgeLength b := by
  let F := cartesianSimilarity c s hs
  let G := cartesianSimilarity c' s' hs'
  obtain ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ := segment_endpoints
    (F.injective.ne (penroseVertex_adjacent_ne kite reflected a))
    (G.injective.ne (penroseVertex_adjacent_ne kite' reflected' b)) hedge
  · apply mul_left_cancel₀ (norm_ne_zero_iff.mpr hs)
    rw [← penroseChart_edge_norm kite reflected a c s hs, hscale,
      ← penroseChart_edge_norm kite' reflected' b c' s' hs', h₁, h₂]
  · apply mul_left_cancel₀ (norm_ne_zero_iff.mpr hs)
    rw [← penroseChart_edge_norm kite reflected a c s hs, hscale,
      ← penroseChart_edge_norm kite' reflected' b c' s' hs', h₁, h₂, norm_sub_rev]

def penroseShortEdgeWing (a : Fin 4) : Fin 4 := if a = 1 then 1 else 3

theorem penroseShortEdgeWing_cases (a : Fin 4) :
    penroseShortEdgeWing a = 1 ∨ penroseShortEdgeWing a = 3 := by
  unfold penroseShortEdgeWing
  split <;> simp

private theorem penrose_short_edge_as_segment (kite reflected : Bool)
    (F : Plane ≃ᵃ[ℝ] Plane) (a : Fin 4) (ha : a = 1 ∨ a = 2) :
    segment ℝ (F (penroseVertex kite reflected a)) (F (penroseVertex kite reflected (a + 1))) =
      segment ℝ (F (penroseVertex kite reflected 2))
        (F (penroseVertex kite reflected (penroseShortEdgeWing a))) := by
  rcases ha with rfl | rfl
  · exact segment_symm ℝ _ _
  · rfl

private theorem penrose_tip_ne_wing (kite reflected : Bool) (w : Fin 4) (hw : w = 1 ∨ w = 3) :
    penroseVertex kite reflected 2 ≠ penroseVertex kite reflected w := by
  rcases hw with rfl | rfl
  · exact (penroseVertex_adjacent_ne kite reflected 1).symm
  · exact penroseVertex_adjacent_ne kite reflected 2

theorem penrose_same_type_short_edge_align (kite reflected reflected' : Bool)
    (F G : Plane ≃ᵃ[ℝ] Plane) (a b : Fin 4) (ha : a = 1 ∨ a = 2) (hb : b = 1 ∨ b = 2)
    (mark : Plane → Bool)
    (hF : ∀ i, mark (F (penroseVertex kite reflected i)) = penroseVertexMark kite i)
    (hG : ∀ i, mark (G (penroseVertex kite reflected' i)) = penroseVertexMark kite i)
    (hedge : segment ℝ (F (penroseVertex kite reflected a)) (F (penroseVertex kite reflected (a + 1))) =
      segment ℝ (G (penroseVertex kite reflected' b)) (G (penroseVertex kite reflected' (b + 1)))) :
    F (penroseVertex kite reflected 2) = G (penroseVertex kite reflected' 2) ∧
      F (penroseVertex kite reflected (penroseShortEdgeWing a)) =
        G (penroseVertex kite reflected' (penroseShortEdgeWing b)) := by
  rw [penrose_short_edge_as_segment kite reflected F a ha,
    penrose_short_edge_as_segment kite reflected' G b hb] at hedge
  let w := penroseShortEdgeWing a
  let z := penroseShortEdgeWing b
  have hw : w = 1 ∨ w = 3 := penroseShortEdgeWing_cases a
  have hz : z = 1 ∨ z = 3 := penroseShortEdgeWing_cases b
  rcases segment_endpoints (F.injective.ne (penrose_tip_ne_wing kite reflected w hw))
    (G.injective.ne (penrose_tip_ne_wing kite reflected' z hz)) hedge with ⟨h₁, h₂⟩ | ⟨h₁, _⟩
  · exact ⟨h₁.symm, h₂.symm⟩
  · have h := (hG 2).symm.trans ((congrArg mark h₁).trans (hF w))
    rcases hw with hh | hh <;> rw [hh] at h <;> cases kite <;> contradiction

theorem penrose_mixed_type_short_edge_align (reflected reflected' : Bool)
    (F G : Plane ≃ᵃ[ℝ] Plane) (a b : Fin 4) (ha : a = 1 ∨ a = 2) (hb : b = 1 ∨ b = 2)
    (mark : Plane → Bool)
    (hF : ∀ i, mark (F (penroseVertex true reflected i)) = penroseVertexMark true i)
    (hG : ∀ i, mark (G (penroseVertex false reflected' i)) = penroseVertexMark false i)
    (hedge : segment ℝ (F (penroseVertex true reflected a)) (F (penroseVertex true reflected (a + 1))) =
      segment ℝ (G (penroseVertex false reflected' b)) (G (penroseVertex false reflected' (b + 1)))) :
    G (penroseVertex false reflected' 2) = F (penroseVertex true reflected (penroseShortEdgeWing a)) ∧
      G (penroseVertex false reflected' (penroseShortEdgeWing b)) = F (penroseVertex true reflected 2) := by
  rw [penrose_short_edge_as_segment true reflected F a ha,
    penrose_short_edge_as_segment false reflected' G b hb] at hedge
  rcases segment_endpoints
    (F.injective.ne (penrose_tip_ne_wing true reflected _ (penroseShortEdgeWing_cases a)))
    (G.injective.ne (penrose_tip_ne_wing false reflected' _ (penroseShortEdgeWing_cases b))) hedge with
      ⟨h, _⟩ | ⟨h₁, h₂⟩
  · have h' := (hG 2).symm.trans ((congrArg mark h).trans (hF 2))
    contradiction
  · exact ⟨h₁, h₂⟩

end MO407222
end MO407222_PenroseEdgeAlignment
section MO407222_PenroseShortEdges

open Set OMA.S_mo_407222

namespace MO407222

private theorem penrose_chart_extension (F : Plane ≃ᵃ[ℝ] Plane) (a b : Plane) (t : ℝ) :
    F (a + t • (a - b)) = F a + t • (F a - F b) := by
  rw [add_comm a (t • (a - b)), add_comm (F a) (t • (F a - F b))]
  change F.toAffineMap (t • (a -ᵥ b) +ᵥ a) =
    t • (F.toAffineMap a -ᵥ F.toAffineMap b) +ᵥ F.toAffineMap a
  rw [← F.toAffineMap.linearMap_vsub, ← F.toAffineMap.linear.map_smul, ← F.toAffineMap.map_vadd]

private theorem dart_chart_extension_mem_interior (T : PlaneTiling) (i : T.Cell)
    (reflected : Bool) (F : Plane ≃ᵃ[ℝ] Plane) (e : Fin 4 ≃ Fin (T.tile i).sideCount)
    (hcycle : ∀ j, finRotate (T.tile i).sideCount (e j) = e (j + 1))
    (hvertex : ∀ j, (T.tile i).polygon (e j) = F (penroseVertex false reflected j))
    (w : Fin 4) {t : ℝ}
    (ht : penroseVertex false reflected 2 + t •
        (penroseVertex false reflected 2 - penroseVertex false reflected w) ∈
      _root_.interior (penroseRegion false reflected)) :
    F (penroseVertex false reflected 2) + t •
        (F (penroseVertex false reflected 2) - F (penroseVertex false reflected w)) ∈
      _root_.interior (T.tile i).region := by
  let E := F.toContinuousAffineEquiv.toHomeomorph
  rw [markedPenroseTile_chart_region T i false reflected F e hcycle hvertex,
    ← penrose_chart_extension]
  change E _ ∈ _root_.interior (E '' penroseRegion false reflected)
  rw [← E.image_interior]
  exact mem_image_of_mem E ht

theorem darts_eq_of_short_edge_aligned {T : PlaneTiling} (i j : T.Cell) (r r' : Bool)
    (F G : Plane ≃ᵃ[ℝ] Plane) (e : Fin 4 ≃ Fin (T.tile i).sideCount)
    (f : Fin 4 ≃ Fin (T.tile j).sideCount)
    (hcycle : ∀ a, finRotate (T.tile i).sideCount (e a) = e (a + 1))
    (hcycle' : ∀ a, finRotate (T.tile j).sideCount (f a) = f (a + 1))
    (hv : ∀ a, (T.tile i).polygon (e a) = F (penroseVertex false r a))
    (hv' : ∀ a, (T.tile j).polygon (f a) = G (penroseVertex false r' a))
    {w z : Fin 4} (hw : w = 1 ∨ w = 3) (hz : z = 1 ∨ z = 3)
    (hreflex : F (penroseVertex false r 2) = G (penroseVertex false r' 2))
    (hwing : F (penroseVertex false r w) = G (penroseVertex false r' z)) : i = j := by
  have ht₀ : (0 : ℝ) < 1 / 4 := by norm_num
  have ht₁ : (1 / 4 : ℝ) < 1 / 2 := by norm_num
  have hinside := dart_chart_extension_mem_interior T i r F e hcycle hv w
    (dart_reflex_extension_mem_interior r w hw ht₀ ht₁)
  have hinside' := dart_chart_extension_mem_interior T j r' G f hcycle' hv' z
    (dart_reflex_extension_mem_interior r' z hz ht₀ ht₁)
  rw [hreflex, hwing] at hinside
  exact tile_eq_of_mem_interior_mem hinside (interior_subset hinside')

theorem dart_short_edges_kite {T : PlaneTiling} (hedgeToEdge : T.edgeToEdge)
    {short : ℝ} (hshort : 0 < short) {mark : Plane → Bool}
    (hmark : ∀ i : T.Cell, IsMarkedPenroseTile (T.tile i) short mark)
    (i : T.Cell) (r : Bool) (c s : ℂ) (hs : s ≠ 0) (hscale : ‖s‖ = short)
    (e : Fin 4 ≃ Fin (T.tile i).sideCount)
    (hcycle : ∀ a, finRotate (T.tile i).sideCount (e a) = e (a + 1))
    (hv : ∀ a, (T.tile i).polygon (e a) = cartesianSimilarity c s hs (penroseVertex false r a))
    (hm : ∀ a, mark ((T.tile i).polygon (e a)) = penroseVertexMark false a)
    (a : Fin 4) (ha : a = 1 ∨ a = 2) :
    ∃ (j : T.Cell) (r' : Bool) (c' s' : ℂ) (hs' : s' ≠ 0)
      (f : Fin 4 ≃ Fin (T.tile j).sideCount) (b : Fin 4),
      j ≠ i ∧ (b = 1 ∨ b = 2) ∧
      (T.tile i).polygon.edgeSet ℝ (e a) = (T.tile j).polygon.edgeSet ℝ (f b) ∧
      ‖s'‖ = short ∧
      (∀ k, finRotate (T.tile j).sideCount (f k) = f (k + 1)) ∧
      (∀ k, (T.tile j).polygon (f k) = cartesianSimilarity c' s' hs' (penroseVertex true r' k)) ∧
      (∀ k, mark ((T.tile j).polygon (f k)) = penroseVertexMark true k) := by
  obtain ⟨j, b', hji, hshared⟩ := hedgeToEdge i (e a)
  obtain ⟨kite, r', c', s', hs', hscale', f, hcycle', hv', hm'⟩ :=
    markedPenroseTile_chart (T.tile j) hshort (hmark j)
  let b := f.symm b'
  have hshared' : (T.tile i).polygon.edgeSet ℝ (e a) = (T.tile j).polygon.edgeSet ℝ (f b) := by
    simpa [b] using hshared
  let F := cartesianSimilarity c s hs
  let G := cartesianSimilarity c' s' hs'
  have hseg := hshared'
  rw [penroseChart_edgeSet (T.tile i) false r F e hcycle hv a,
    penroseChart_edgeSet (T.tile j) kite r' G f hcycle' hv' b] at hseg
  have hlen := penroseChart_edge_length_eq false r kite r' a b c s c' s' hs hs'
    (hscale.trans hscale'.symm) hseg
  have hb : b = 1 ∨ b = 2 := (penroseEdgeLength_eq_one_iff b).mp
    (hlen.symm.trans ((penroseEdgeLength_eq_one_iff a).mpr ha))
  cases kite with
  | false =>
    have hF (k : Fin 4) : mark (F (penroseVertex false r k)) = penroseVertexMark false k := by
      rw [← hv k]
      exact hm k
    have hG (k : Fin 4) : mark (G (penroseVertex false r' k)) = penroseVertexMark false k := by
      rw [← hv' k]
      exact hm' k
    obtain ⟨hreflex, hwing⟩ :=
      penrose_same_type_short_edge_align false r r' F G a b ha hb mark hF hG hseg
    let w := penroseShortEdgeWing a
    let z := penroseShortEdgeWing b
    have hw : w = 1 ∨ w = 3 := penroseShortEdgeWing_cases a
    have hz : z = 1 ∨ z = 3 := penroseShortEdgeWing_cases b
    exact (hji.symm (darts_eq_of_short_edge_aligned i j r r' F G e f
      hcycle hcycle' hv hv' hw hz hreflex hwing)).elim
  | true => exact ⟨j, r', c', s', hs', f, b, hji, hb, hshared', hscale', hcycle', hv', hm'⟩

end MO407222
end MO407222_PenroseShortEdges
section MO407222_PenroseKiteNeighbors

open Set OMA.S_mo_407222

namespace MO407222

private noncomputable def kiteWingHeight (below : Bool) : ℝ :=
  if below then -penroseWingY else penroseWingY

noncomputable def kiteWingOffset (below : Bool) : ℂ :=
  ⟨penroseWingX - Real.goldenRatio, kiteWingHeight below⟩

private theorem kiteWingOffset_mul (b : Bool) : kiteWingOffset b * kiteWingOffset (!b) = 1 := by
  have hre : (penroseWingX - Real.goldenRatio) ^ 2 + penroseWingY ^ 2 = 1 := by
    rw [penroseWingY_sq]
    unfold penroseWingX
    linear_combination (1 - Real.goldenRatio) * Real.goldenRatio_sq
  cases b <;> apply Complex.ext <;>
    simp only [kiteWingOffset, kiteWingHeight, Bool.not_true, Bool.not_false, Bool.false_eq_true,
      if_false, if_true, Complex.mul_re, Complex.mul_im, Complex.one_re, Complex.one_im] <;>
    nlinarith only [hre]

private theorem kiteWingOffset_add (b : Bool) :
    kiteWingOffset b + kiteWingOffset (!b) = 1 - (Real.goldenRatio : ℂ) := by
  cases b <;> apply Complex.ext <;>
    simp only [kiteWingOffset, kiteWingHeight, Bool.not_true, Bool.not_false, Bool.false_eq_true,
      if_false, if_true, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im] <;>
    linarith [two_penroseWingX_sub_one]

private theorem kiteWingOffset_ne_zero (b : Bool) : kiteWingOffset b ≠ 0 := by
  intro h
  simpa [h] using kiteWingOffset_mul b

private theorem kiteWingOffset_sq (b : Bool) :
    kiteWingOffset b ^ 2 = (kiteWingOffset (!b) - 1) / (Real.goldenRatio : ℂ) := by
  have hφ : (Real.goldenRatio : ℂ) ≠ 0 := by exact_mod_cast Real.goldenRatio_ne_zero
  have hs : (Real.goldenRatio : ℂ) ^ 2 = Real.goldenRatio + 1 := by
    exact_mod_cast Real.goldenRatio_sq
  apply (eq_div_iff hφ).mpr
  linear_combination ((Real.goldenRatio : ℂ) * kiteWingOffset b - 1) * kiteWingOffset_add b -
    (Real.goldenRatio : ℂ) * kiteWingOffset_mul b - kiteWingOffset b * hs

private theorem kiteWingOffset_sq_ne (b : Bool) :
    kiteWingOffset b ^ 2 ≠ kiteWingOffset (!b) ^ 2 := by
  intro h
  rw [kiteWingOffset_sq b, kiteWingOffset_sq (!b), Bool.not_not] at h
  have hd : (Real.goldenRatio : ℂ) ≠ 0 := by exact_mod_cast Real.goldenRatio_ne_zero
  have hi := congrArg Complex.im ((div_left_inj' hd).mp h)
  cases b <;> simp [kiteWingOffset, kiteWingHeight] at hi <;> linarith [penroseWingY_pos]

private theorem kiteRegion_has_half (r b : Bool) :
    convexHull ℝ ({(0 : Plane), (Real.goldenRatio, 0), (penroseWingX, kiteWingHeight b)} : Set Plane)
      ⊆ penroseRegion true r := by
  have hswap (p q : Plane) : ({0, p, q} : Set Plane) = {0, q, p} := by
    ext z
    simp only [mem_insert_iff, mem_singleton_iff]
    tauto
  rw [hswap]
  cases r <;> cases b <;>
    simp only [kiteWingHeight, penroseRegion, penroseAxis, penroseVertex_zero,
      penroseVertex_one, penroseVertex_two, penroseVertex_three, Bool.false_eq_true, if_false,
      if_true] <;>
    first | exact subset_union_left | exact subset_union_right

private theorem kiteRegion_reflection (r s : Bool) : penroseRegion true r = penroseRegion true s := by
  cases r <;> cases s <;> try rfl
  all_goals
    simp only [penroseRegion, penroseVertex_one, penroseVertex_three, Bool.false_eq_true, if_false,
      if_true, union_comm]
    rfl

private theorem kite_overlap_reference_interior (r b : Bool) :
    Complex.equivRealProd ((Real.goldenRatio : ℂ) + ((1 / 4 : ℝ) : ℂ) * kiteWingOffset b ^ 2) ∈
      _root_.interior (penroseRegion true r) := by
  let φ := Real.goldenRatio
  let t : ℝ := 1 / 4
  have ht : 0 < t := by norm_num [t]
  have ht' : t < 1 := by norm_num [t]
  have hφ : 0 < φ := Real.goldenRatio_pos
  have hy : kiteWingHeight (!b) ≠ 0 := by
    cases b <;> simp [kiteWingHeight, penroseWingY_pos.ne']
  have hu : 0 < 1 - t := sub_pos.mpr ht'
  have hv : 0 < t / φ := div_pos ht hφ
  have hlt : (1 - t) + t / φ < 1 := by
    have htφ : t / φ < t := (div_lt_iff₀ hφ).2
      (lt_mul_of_one_lt_right ht Real.one_lt_goldenRatio)
    linarith
  apply interior_mono (kiteRegion_has_half r (!b))
  have h := mem_interior_axis_triangle (x := penroseWingX) hφ.ne' hy hu hv hlt
  have hφc : (φ : ℂ) ≠ 0 := by exact_mod_cast hφ.ne'
  have hφsq : (φ : ℂ) ^ 2 = (φ : ℂ) + 1 := by exact_mod_cast Real.goldenRatio_sq
  have hpoint : (φ : ℂ) + (t : ℂ) * kiteWingOffset b ^ 2 =
      (↑(1 - t) : ℂ) * (φ : ℂ) + (↑(t / φ) : ℂ) * (kiteWingOffset (!b) + (φ : ℂ)) := by
    rw [kiteWingOffset_sq]
    change (φ : ℂ) + (t : ℂ) * ((kiteWingOffset (!b) - 1) / (φ : ℂ)) = _
    push_cast
    apply (mul_left_cancel₀ hφc)
    simp only [mul_add]
    field_simp [hφc]
    linear_combination (t : ℂ) * hφsq
  change Complex.equivRealProd ((φ : ℂ) + (t : ℂ) * kiteWingOffset b ^ 2) ∈
    _root_.interior (convexHull ℝ ({(0 : Plane), (φ, 0), (penroseWingX, kiteWingHeight (!b))} : Set Plane))
  rw [hpoint]
  convert h using 1
  apply Prod.ext <;>
    simp only [Complex.equivRealProd_apply, Complex.mul_re, Complex.mul_im, Complex.add_re,
      Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, kiteWingOffset, Prod.fst_add,
      Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_zero, zero_mul, sub_zero,
      add_zero, zero_add, φ, sub_add_cancel]

structure PenroseTileChart (t : Tile) (short : ℝ) (mark : Plane → Bool) where
  kite : Bool
  reflected : Bool
  center : ℂ
  scale : ℂ
  scale_ne : scale ≠ 0
  norm_scale : ‖scale‖ = short
  index : Fin 4 ≃ Fin t.sideCount
  cycle : ∀ a, finRotate t.sideCount (index a) = index (a + 1)
  vertex : ∀ a, t.polygon (index a) =
    cartesianSimilarity center scale scale_ne (penroseVertex kite reflected a)
  marks : ∀ a, mark (t.polygon (index a)) = penroseVertexMark kite a

namespace PenroseTileChart

theorem nonempty_of_marked {t : Tile} {short : ℝ} {mark : Plane → Bool}
    (hs : 0 < short) (h : IsMarkedPenroseTile t short mark) :
    Nonempty (PenroseTileChart t short mark) := by
  obtain ⟨k, r, c, s, hn, hnorm, e, hc, hv, hm⟩ := markedPenroseTile_chart t hs h
  exact ⟨⟨k, r, c, s, hn, hnorm, e, hc, hv, hm⟩⟩

noncomputable def affine {t : Tile} {short : ℝ} {mark : Plane → Bool}
    (K : PenroseTileChart t short mark) : Plane ≃ᵃ[ℝ] Plane :=
  cartesianSimilarity K.center K.scale K.scale_ne

theorem region_eq {T : PlaneTiling} {i : T.Cell} {short : ℝ} {mark : Plane → Bool}
    (K : PenroseTileChart (T.tile i) short mark) :
    (T.tile i).region = K.affine '' penroseRegion K.kite K.reflected :=
  markedPenroseTile_chart_region T i K.kite K.reflected K.affine K.index K.cycle K.vertex

private theorem kite_region_eq {T : PlaneTiling} {i : T.Cell} {short : ℝ} {mark : Plane → Bool}
    (K : PenroseTileChart (T.tile i) short mark) (hk : K.kite = true) :
    (T.tile i).region = K.affine '' penroseRegion true K.reflected := by
  rw [K.region_eq, hk]

theorem edge_eq {t : Tile} {short : ℝ} {mark : Plane → Bool}
    (K : PenroseTileChart t short mark) (a : Fin 4) :
    t.polygon.edgeSet ℝ (K.index a) = segment ℝ (K.affine (penroseVertex K.kite K.reflected a))
      (K.affine (penroseVertex K.kite K.reflected (a + 1))) :=
  penroseChart_edgeSet t K.kite K.reflected K.affine K.index K.cycle K.vertex a

theorem vertex_mark {t : Tile} {short : ℝ} {mark : Plane → Bool}
    (K : PenroseTileChart t short mark) (a : Fin 4) :
    mark (K.affine (penroseVertex K.kite K.reflected a)) = penroseVertexMark K.kite a := by
  exact (congrArg mark (K.vertex a)).symm.trans (K.marks a)

end PenroseTileChart

def kiteWingBelow (r : Bool) (w : Fin 4) : Bool := if w = 1 then r else !r

theorem kite_wing_offset (r : Bool) (w : Fin 4) (hw : w = 1 ∨ w = 3) :
    Complex.equivRealProd.symm (penroseVertex true r w) =
      (Real.goldenRatio : ℂ) + kiteWingOffset (kiteWingBelow r w) := by
  rcases hw with rfl | rfl <;> cases r <;> apply Complex.ext <;>
    simp [kiteWingBelow, kiteWingOffset, kiteWingHeight, Complex.add_re, Complex.add_im,
      Complex.equivRealProd_symm_apply]

theorem kite_across_aligned_short_edge {T : PlaneTiling} {i j : T.Cell} {short : ℝ}
    {mark : Plane → Bool} (hij : i ≠ j)
    (K : PenroseTileChart (T.tile i) short mark) (L : PenroseTileChart (T.tile j) short mark)
    (hk : K.kite = true) (hl : L.kite = true) {w z : Fin 4}
    (hw : w = 1 ∨ w = 3) (hz : z = 1 ∨ z = 3)
    (hC : K.affine (penroseVertex true K.reflected 2) = L.affine (penroseVertex true L.reflected 2))
    (hW : K.affine (penroseVertex true K.reflected w) = L.affine (penroseVertex true L.reflected z)) :
    L.scale = K.scale * kiteWingOffset (kiteWingBelow K.reflected w) ^ 2 ∧
    kiteWingBelow L.reflected z = !kiteWingBelow K.reflected w ∧
    K.affine (Complex.equivRealProd ((Real.goldenRatio : ℂ) + ((1 / 4 : ℝ) : ℂ))) ∈
      _root_.interior (T.tile j).region := by
  let φ : ℂ := Real.goldenRatio
  let b := kiteWingBelow K.reflected w
  let b' := kiteWingBelow L.reflected z
  let u := kiteWingOffset b
  let v := kiteWingOffset b'
  have hφp : Complex.equivRealProd.symm (Real.goldenRatio, 0) = φ := rfl
  have hC' : K.center + K.scale * φ = L.center + L.scale * φ := by
    apply Complex.equivRealProd.injective
    simpa only [PenroseTileChart.affine, cartesianSimilarity_apply, penroseVertex_two,
      penroseAxis, if_true, hφp] using hC
  have hW' : K.center + K.scale * (φ + u) = L.center + L.scale * (φ + v) := by
    apply Complex.equivRealProd.injective
    simpa only [PenroseTileChart.affine, cartesianSimilarity_apply, kite_wing_offset _ _ hw,
      kite_wing_offset _ _ hz] using hW
  have hvec : K.scale * u = L.scale * v := by linear_combination hW' - hC'
  have hdiff : b' ≠ b := by
    intro he
    have hv : v = u := congrArg kiteWingOffset he
    have hscale : K.scale = L.scale := by
      rw [hv] at hvec
      exact mul_right_cancel₀ (kiteWingOffset_ne_zero b) hvec
    have hc : K.center = L.center := by rw [hscale, add_left_inj] at hC'; exact hC'
    apply hij
    apply region_injective T
    change (T.tile i).region = (T.tile j).region
    rw [K.kite_region_eq hk, L.kite_region_eq hl, kiteRegion_reflection K.reflected L.reflected]
    have hchart : K.affine = L.affine := by
      apply AffineEquiv.ext
      intro p
      simp [PenroseTileChart.affine, cartesianSimilarity_apply, hc, hscale]
    rw [hchart]
  have hbool : ∀ x y : Bool, x ≠ y → x = !y := by decide
  have hflip : b' = !b := hbool b' b hdiff
  have huv : u * v = 1 := by
    change kiteWingOffset b * kiteWingOffset b' = 1
    rw [hflip, kiteWingOffset_mul]
  have hscale : L.scale = K.scale * u ^ 2 := by
    calc
      L.scale = (L.scale * v) * u := by rw [mul_assoc, mul_comm v u, huv, mul_one]
      _ = _ := by rw [← hvec]; ring
  have hinv : L.scale * v ^ 2 = K.scale := by
    calc
      L.scale * v ^ 2 = (L.scale * v) * v := by ring
      _ = K.scale := by rw [← hvec, mul_assoc, huv, mul_one]
  let t : ℂ := ((1 / 4 : ℝ) : ℂ)
  have hp : L.affine (Complex.equivRealProd (φ + t * v ^ 2)) =
      K.affine (Complex.equivRealProd (φ + t)) := by
    simp only [PenroseTileChart.affine, cartesianSimilarity_apply, Equiv.symm_apply_apply]
    congr 1
    linear_combination -hC' + t * hinv
  refine ⟨hscale, hflip, ?_⟩
  rw [← hp, L.kite_region_eq hl]
  let E := L.affine.toContinuousAffineEquiv.toHomeomorph
  change E (Complex.equivRealProd (φ + t * v ^ 2)) ∈
    _root_.interior (E '' penroseRegion true L.reflected)
  rw [← E.image_interior]
  exact mem_image_of_mem E (kite_overlap_reference_interior L.reflected b')

theorem kite_has_dart_on_short_edge_in_chart {T : PlaneTiling} (hT : T.edgeToEdge) {short : ℝ}
    {mark : Plane → Bool} (chart : ∀ j : T.Cell, PenroseTileChart (T.tile j) short mark)
    (i : T.Cell) (K : PenroseTileChart (T.tile i) short mark) (hk : K.kite = true) :
    ∃ (a : Fin 4) (j : T.Cell) (b : Fin 4),
      (a = 1 ∨ a = 2) ∧ j ≠ i ∧ (chart j).kite = false ∧ (b = 1 ∨ b = 2) ∧
        (T.tile i).polygon.edgeSet ℝ (K.index a) = (T.tile j).polygon.edgeSet ℝ ((chart j).index b) := by
  have across (a : Fin 4) (ha : a = 1 ∨ a = 2) :
      ∃ j : T.Cell, ∃ b : Fin 4, j ≠ i ∧ (b = 1 ∨ b = 2) ∧
        (T.tile i).polygon.edgeSet ℝ (K.index a) = (T.tile j).polygon.edgeSet ℝ ((chart j).index b) := by
    obtain ⟨j, b', hj, he'⟩ := hT i (K.index a)
    let L := chart j
    let b := L.index.symm b'
    have he : (T.tile i).polygon.edgeSet ℝ (K.index a) = (T.tile j).polygon.edgeSet ℝ (L.index b) := by
      simpa [b] using he'
    have hseg := he
    rw [K.edge_eq, L.edge_eq] at hseg
    have hlen := penroseChart_edge_length_eq K.kite K.reflected L.kite L.reflected a b
      K.center K.scale L.center L.scale K.scale_ne L.scale_ne
      (K.norm_scale.trans L.norm_scale.symm) hseg
    have hb := (penroseEdgeLength_eq_one_iff b).mp
      (hlen.symm.trans ((penroseEdgeLength_eq_one_iff a).mpr ha))
    exact ⟨j, b, hj, hb, he⟩
  have ha₁ : (1 : Fin 4) = 1 ∨ (1 : Fin 4) = 2 := Or.inl rfl
  have ha₂ : (2 : Fin 4) = 1 ∨ (2 : Fin 4) = 2 := Or.inr rfl
  obtain ⟨j₁, b₁, hj₁, hb₁, he₁⟩ := across 1 ha₁
  obtain ⟨j₂, b₂, hj₂, hb₂, he₂⟩ := across 2 ha₂
  by_cases hfalse₁ : (chart j₁).kite = false
  · exact ⟨1, j₁, b₁, ha₁, hj₁, hfalse₁, hb₁, he₁⟩
  by_cases hfalse₂ : (chart j₂).kite = false
  · exact ⟨2, j₂, b₂, ha₂, hj₂, hfalse₂, hb₂, he₂⟩
  have htrue₁ : (chart j₁).kite = true := by simpa using hfalse₁
  have htrue₂ : (chart j₂).kite = true := by simpa using hfalse₂
  have overlaps {a b : Fin 4} (ha : a = 1 ∨ a = 2) (hb : b = 1 ∨ b = 2)
      {j : T.Cell} (hj : j ≠ i) (hl : (chart j).kite = true)
      (he : (T.tile i).polygon.edgeSet ℝ (K.index a) = (T.tile j).polygon.edgeSet ℝ ((chart j).index b)) :
      (chart j).scale = K.scale * kiteWingOffset (kiteWingBelow K.reflected (penroseShortEdgeWing a)) ^ 2 ∧
      K.affine (Complex.equivRealProd ((Real.goldenRatio : ℂ) + ((1 / 4 : ℝ) : ℂ))) ∈
        _root_.interior (T.tile j).region := by
    let L := chart j
    rw [K.edge_eq, L.edge_eq, hk, hl] at he
    have hmk (w : Fin 4) := K.vertex_mark w
    have hml (w : Fin 4) := L.vertex_mark w
    simp only [hk] at hmk
    simp only [show L.kite = true from hl] at hml
    obtain ⟨hC, hW⟩ := penrose_same_type_short_edge_align true K.reflected L.reflected
      K.affine L.affine a b ha hb mark hmk hml he
    obtain ⟨hs, _, hp⟩ := kite_across_aligned_short_edge hj.symm K L hk hl
      (penroseShortEdgeWing_cases a) (penroseShortEdgeWing_cases b) hC hW
    exact ⟨hs, hp⟩
  obtain ⟨hs₁, hp₁⟩ := overlaps ha₁ hb₁ hj₁ htrue₁ he₁
  obtain ⟨hs₂, hp₂⟩ := overlaps ha₂ hb₂ hj₂ htrue₂ he₂
  have hj : j₁ = j₂ := tile_eq_of_mem_interior_mem hp₁ (interior_subset hp₂)
  have hs := congrArg (fun j => (chart j).scale) hj
  rw [hs₁, hs₂] at hs
  have hd := mul_left_cancel₀ K.scale_ne hs
  change kiteWingOffset K.reflected ^ 2 = kiteWingOffset (!K.reflected) ^ 2 at hd
  exact (kiteWingOffset_sq_ne K.reflected hd).elim

theorem kite_has_dart_on_short_edge {T : PlaneTiling} (hT : T.edgeToEdge) {short : ℝ}
    (hshort : 0 < short) {mark : Plane → Bool}
    (hmark : ∀ j : T.Cell, IsMarkedPenroseTile (T.tile j) short mark)
    (i : T.Cell) (K : PenroseTileChart (T.tile i) short mark) (hk : K.kite = true) :
    ∃ (a : Fin 4) (j : T.Cell) (L : PenroseTileChart (T.tile j) short mark) (b : Fin 4),
      (a = 1 ∨ a = 2) ∧ j ≠ i ∧ L.kite = false ∧ (b = 1 ∨ b = 2) ∧
        (T.tile i).polygon.edgeSet ℝ (K.index a) = (T.tile j).polygon.edgeSet ℝ (L.index b) := by
  let chart (j : T.Cell) : PenroseTileChart (T.tile j) short mark :=
    Classical.choice (PenroseTileChart.nonempty_of_marked hshort (hmark j))
  obtain ⟨a, j, b, ha, hj, hl, hb, he⟩ := kite_has_dart_on_short_edge_in_chart hT chart i K hk
  exact ⟨a, j, chart j, b, ha, hj, hl, hb, he⟩

end MO407222
end MO407222_PenroseKiteNeighbors
section MO407222_PenroseEdgeUniqueness

open Set OMA.S_mo_407222

namespace MO407222

private theorem axis_triangle_small_height (p : Plane) (hy : p.2 ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℝ, |s| < δ → 0 < s / p.2 →
      ((1 / 2 : ℝ), s) ∈
        _root_.interior (convexHull ℝ ({(0 : Plane), (1, 0), p} : Set Plane)) := by
  let b (s : ℝ) := s / p.2
  let a (s : ℝ) := 1 / 2 - b s * p.1
  have hb : Continuous b := continuous_id.div_const _
  have ha : Continuous a := continuous_const.sub (hb.mul continuous_const)
  let U : Set ℝ := {s | 0 < a s} ∩ {s | a s + b s < 1}
  have hU : IsOpen U := (isOpen_lt continuous_const ha).inter
    (isOpen_lt (ha.add hb) continuous_const)
  have h0 : (0 : ℝ) ∈ U := by norm_num [U, a, b]
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU 0 h0
  refine ⟨δ, hδ, fun s hs hsign => ?_⟩
  have hm : s ∈ U := hball (by simpa [Real.dist_eq] using hs)
  change 0 < a s ∧ a s + b s < 1 at hm
  have hp := mem_interior_axis_triangle (x := p.1) one_ne_zero hy hm.1 hsign hm.2
  have he : a s • ((1, 0) : Plane) + b s • p = ((1 / 2 : ℝ), s) := by
    apply Prod.ext
    · change a s * 1 + b s * p.1 = 1 / 2
      dsimp [a]
      ring
    · change a s * 0 + (s / p.2) * p.2 = s
      simp [hy]
  have hxy : ((p.1, p.2) : Plane) = p := Prod.eta _
  rwa [hxy, he] at hp

private theorem axis_triangles_overlap {p q : Plane} (h : 0 < p.2 * q.2) :
    ((_root_.interior (convexHull ℝ ({(0 : Plane), (1, 0), p} : Set Plane))) ∩
      _root_.interior (convexHull ℝ ({(0 : Plane), (1, 0), q} : Set Plane))).Nonempty := by
  have hp : p.2 ≠ 0 := left_ne_zero_of_mul h.ne'
  have hq : q.2 ≠ 0 := right_ne_zero_of_mul h.ne'
  obtain ⟨e, he, hep⟩ := axis_triangle_small_height p hp
  obtain ⟨f, hf, hfq⟩ := axis_triangle_small_height q hq
  let δ := min e f / 2
  have hδ : 0 < δ := half_pos (lt_min he hf)
  have hm : δ < min e f := half_lt_self (lt_min he hf)
  have hpe : δ < e := hm.trans_le (min_le_left _ _)
  have hqf : δ < f := hm.trans_le (min_le_right _ _)
  rcases mul_pos_iff.mp h with ⟨hp, hq⟩ | ⟨hp, hq⟩
  · exact ⟨(1 / 2, δ), hep δ (by simpa [abs_of_pos hδ] using hpe) (div_pos hδ hp),
      hfq δ (by simpa [abs_of_pos hδ] using hqf) (div_pos hδ hq)⟩
  · exact ⟨(1 / 2, -δ), hep (-δ) (by simpa [abs_of_pos hδ] using hpe)
        (div_pos_of_neg_of_neg (neg_neg_of_pos hδ) hp),
      hfq (-δ) (by simpa [abs_of_pos hδ] using hqf) (div_pos_of_neg_of_neg (neg_neg_of_pos hδ) hq)⟩

private theorem penrose_short_edge_triangle {T : PlaneTiling} {i : T.Cell} {short : ℝ}
    {mark : Plane → Bool} (K : PenroseTileChart (T.tile i) short mark) (a : Fin 4)
    (ha : a = 1 ∨ a = 2) :
    ∃ p q x : Plane, p ≠ q ∧ (T.tile i).polygon.edgeSet ℝ (K.index a) = segment ℝ p q ∧
      ¬ Collinear ℝ ({p, q, x} : Set Plane) ∧
      convexHull ℝ ({p, q, x} : Set Plane) ⊆ (T.tile i).region := by
  let V := penroseVertex K.kite K.reflected
  let P (j : Fin 4) := K.affine (V j)
  have hcorner (j : Fin 4) : ¬ Collinear ℝ ({P j, P (j + 1), P ((j + 1) + 1)} : Set Plane) := by
    have hc := (T.tile i).genuineCorners (K.index j)
    rwa [K.cycle, K.cycle, K.vertex, K.vertex, K.vertex] at hc
  have himage (a b c : Fin 4) :
      convexHull ℝ ({P a, P b, P c} : Set Plane) =
        K.affine.toAffineMap '' convexHull ℝ ({V a, V b, V c} : Set Plane) := by
    rw [K.affine.toAffineMap.image_convexHull, image_insert_eq, image_pair]
    rfl
  refine ⟨P a, P (a + 1), P 0, K.affine.injective.ne (penroseVertex_adjacent_ne _ _ _),
    K.edge_eq a, ?_, ?_⟩
  · rcases ha with rfl | rfl
    · convert hcorner 0 using 2
      ext p
      simp only [mem_insert_iff, mem_singleton_iff]
      simp only [Fin.reduceAdd]
      tauto
    · exact hcorner 2
  · rw [himage, K.region_eq]
    apply image_mono
    rcases ha with rfl | rfl
    · apply subset_trans _ (subset_union_left (t := convexHull ℝ ({V 0, V 3, V 2} : Set Plane)))
      apply convexHull_mono
      simp only [insert_subset_iff, singleton_subset_iff, mem_insert_iff, mem_singleton_iff]
      exact ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), Or.inl rfl⟩
    · apply subset_trans _ (subset_union_right (s := convexHull ℝ ({V 0, V 1, V 2} : Set Plane)))
      apply convexHull_mono
      simp only [insert_subset_iff, singleton_subset_iff, mem_insert_iff, mem_singleton_iff]
      exact ⟨Or.inr (Or.inr rfl), Or.inr (Or.inl rfl), Or.inl rfl⟩

private theorem normalize_triangle_height (F : Plane ≃ᵃ[ℝ] Plane) {p q x : Plane}
    (h0 : F 0 = p) (h1 : F (1, 0) = q) (hx : ¬ Collinear ℝ ({p, q, x} : Set Plane)) :
    (F.symm x).2 ≠ 0 := by
  intro h
  apply hx
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨p, q - p, ?_⟩
  intro y hy
  rcases hy with rfl | rfl | hy
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩
  · change y = x at hy
    subst y
    refine ⟨(F.symm x).1, ?_⟩
    let t := (F.symm x).1
    have hxy : t • ((1, 0) : Plane) = F.symm x := by apply Prod.ext <;> simp [t, h]
    have hmap : F (t • ((1, 0) : Plane)) = t • (q - p) + p := by
      have he : t • (((1, 0) : Plane) -ᵥ (0 : Plane)) +ᵥ (0 : Plane) = t • ((1, 0) : Plane) := by simp
      rw [← he]
      change F.toAffineMap _ = _
      rw [F.toAffineMap.map_vadd, F.toAffineMap.linear.map_smul, F.toAffineMap.linearMap_vsub]
      change t • (F (1, 0) - F 0) + F 0 = _
      rw [h0, h1]
    rw [hxy, F.apply_symm_apply] at hmap
    exact hmap

private theorem normalized_triangle_maps_into {K : Set Plane} (F : Plane ≃ᵃ[ℝ] Plane)
    {p q x : Plane} (h0 : F 0 = p) (h1 : F (1, 0) = q)
    (hx : convexHull ℝ ({p, q, x} : Set Plane) ⊆ K) {y : Plane}
    (hy : y ∈ _root_.interior (convexHull ℝ ({(0 : Plane), (1, 0), F.symm x} : Set Plane))) :
    F y ∈ _root_.interior K := by
  have htri : F '' convexHull ℝ ({(0 : Plane), (1, 0), F.symm x} : Set Plane) =
      convexHull ℝ ({p, q, x} : Set Plane) := by
    change F.toAffineMap '' convexHull ℝ ({(0 : Plane), (1, 0), F.symm x} : Set Plane) = _
    rw [F.toAffineMap.image_convexHull, image_insert_eq, image_pair]
    change convexHull ℝ ({F 0, F (1, 0), F (F.symm x)} : Set Plane) = _
    rw [h0, h1, F.apply_symm_apply]
  let E := F.toContinuousAffineEquiv.toHomeomorph
  have him : E y ∈ _root_.interior (E '' convexHull ℝ ({(0 : Plane), (1, 0), F.symm x} : Set Plane)) := by
    rw [← E.image_interior]
    exact mem_image_of_mem E hy
  exact interior_mono (htri ▸ hx) him

private theorem axis_triangle_half_neighborhood (p : Plane) (hy : p.2 ≠ 0) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∃ U : Set Plane, IsOpen U ∧ (t, 0) ∈ U ∧ ∀ z ∈ U, 0 ≤ z.2 / p.2 →
      z ∈ convexHull ℝ ({(0 : Plane), (1, 0), p} : Set Plane) := by
  let b (z : Plane) := z.2 / p.2
  let a (z : Plane) := z.1 - b z * p.1
  have hb : Continuous b := continuous_snd.div_const _
  have ha : Continuous a := continuous_fst.sub (hb.mul continuous_const)
  let U : Set Plane := {z | 0 < a z} ∩ {z | a z + b z < 1}
  have hU : IsOpen U := (isOpen_lt continuous_const ha).inter
    (isOpen_lt (ha.add hb) continuous_const)
  have h₀ : (t, 0) ∈ U := by simpa [U, a, b] using ht
  refine ⟨U, hU, h₀, ?_⟩
  intro z hz hbz
  change 0 < a z ∧ a z + b z < 1 at hz
  let c := 1 - a z - b z
  have hc : 0 ≤ c := by dsimp only [c]; linarith [hz.2]
  refine mem_convexHull_of_exists_fintype ![c, a z, b z] ![0, (1, 0), p] ?_ ?_ ?_ ?_
  · intro i
    fin_cases i
    · exact hc
    · exact hz.1.le
    · exact hbz
  · rw [Fin.sum_univ_three]
    change c + a z + b z = 1
    dsimp only [c]
    ring
  · intro i
    fin_cases i <;> simp
  · rw [Fin.sum_univ_three]
    apply Prod.ext
    · change c * 0 + a z * 1 + b z * p.1 = z.1
      dsimp only [a]
      ring
    · change c * 0 + a z * 0 + (z.2 / p.2) * p.2 = z.2
      simp [hy]

theorem two_regions_interior_union_along_edge {A B : Set Plane} {p q x y : Plane} (hpq : p ≠ q)
    (hx : ¬ Collinear ℝ ({p, q, x} : Set Plane)) (hy : ¬ Collinear ℝ ({p, q, y} : Set Plane))
    (hA : convexHull ℝ ({p, q, x} : Set Plane) ⊆ A)
    (hB : convexHull ℝ ({p, q, y} : Set Plane) ⊆ B)
    (hdisj : Disjoint (_root_.interior A) (_root_.interior B)) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) : AffineMap.lineMap p q t ∈ _root_.interior (A ∪ B) := by
  let w := Complex.equivRealProd.symm q - Complex.equivRealProd.symm p
  have hw : w ≠ 0 := sub_ne_zero.mpr (Complex.equivRealProd.symm.injective.ne hpq.symm)
  let F := cartesianSimilarity (Complex.equivRealProd.symm p) w hw
  let E := F.toContinuousAffineEquiv.toHomeomorph
  have h0 : F 0 = p := by simp [F, cartesianSimilarity_apply]
  have h1 : F (1, 0) = q := by
    change cartesianSimilarity (Complex.equivRealProd.symm p) w hw (Complex.equivRealProd 1) = q
    simp [cartesianSimilarity_apply, w]
  let x' := F.symm x
  let y' := F.symm y
  have hx' : x'.2 ≠ 0 := normalize_triangle_height F h0 h1 hx
  have hy' : y'.2 ≠ 0 := normalize_triangle_height F h0 h1 hy
  have hnot : ¬ 0 < x'.2 * y'.2 := by
    intro hs
    obtain ⟨u, hu, hv⟩ := axis_triangles_overlap hs
    exact disjoint_left.mp hdisj (normalized_triangle_maps_into F h0 h1 hA hu)
      (normalized_triangle_maps_into F h0 h1 hB hv)
  have hside (z : Plane) : 0 ≤ z.2 / x'.2 ∨ 0 ≤ z.2 / y'.2 := by
    rcases le_total 0 z.2 with hz | hz
    · rcases lt_or_gt_of_ne hx' with hneg | hpos
      · have hypos : 0 < y'.2 := by
          rcases lt_or_gt_of_ne hy' with hn | hp
          · exact (hnot (mul_pos_of_neg_of_neg hneg hn)).elim
          · exact hp
        exact Or.inr (div_nonneg hz hypos.le)
      · exact Or.inl (div_nonneg hz hpos.le)
    · rcases lt_or_gt_of_ne hx' with hneg | hpos
      · exact Or.inl (div_nonneg_of_nonpos hz hneg.le)
      · have hyneg : y'.2 < 0 := by
          rcases lt_or_gt_of_ne hy' with hn | hp
          · exact hn
          · exact (hnot (mul_pos hpos hp)).elim
        exact Or.inr (div_nonneg_of_nonpos hz hyneg.le)
  obtain ⟨U, hU, htU, hUx⟩ := axis_triangle_half_neighborhood x' hx' ht
  obtain ⟨V, hV, htV, hVy⟩ := axis_triangle_half_neighborhood y' hy' ht
  have himage (z : Plane) : F.toAffineMap '' convexHull ℝ ({(0 : Plane), (1, 0), F.symm z} : Set Plane) =
      convexHull ℝ ({p, q, z} : Set Plane) := by
    rw [F.toAffineMap.image_convexHull, image_insert_eq, image_pair]
    change convexHull ℝ ({F 0, F (1, 0), F (F.symm z)} : Set Plane) = _
    rw [h0, h1, F.apply_symm_apply]
  refine mem_interior.mpr ⟨E '' (U ∩ V), ?_, E.isOpenMap _ (hU.inter hV), ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    rcases hside z with hs | hs
    · left
      apply hA
      rw [← himage x]
      exact mem_image_of_mem F.toAffineMap (hUx z hz.1 hs)
    · right
      apply hB
      rw [← himage y]
      exact mem_image_of_mem F.toAffineMap (hVy z hz.2 hs)
  · refine ⟨(t, 0), ⟨htU, htV⟩, ?_⟩
    have he : (t, 0) = AffineMap.lineMap (0 : Plane) (1, 0) t := by
      rw [AffineMap.lineMap_apply_module, smul_zero, zero_add]
      apply Prod.ext <;> simp
    change F.toAffineMap (t, 0) = AffineMap.lineMap p q t
    rw [he, F.toAffineMap.apply_lineMap]
    change AffineMap.lineMap (F 0) (F (1, 0)) t = _
    rw [h0, h1]

theorem penrose_short_edge_neighbor_unique {T : PlaneTiling} {i j k : T.Cell}
    {short : ℝ} {mark : Plane → Bool} (I : PenroseTileChart (T.tile i) short mark)
    (J : PenroseTileChart (T.tile j) short mark) (K : PenroseTileChart (T.tile k) short mark)
    {a b c : Fin 4} (ha : a = 1 ∨ a = 2) (hb : b = 1 ∨ b = 2) (hc : c = 1 ∨ c = 2)
    (hj : j ≠ i) (hk : k ≠ i)
    (hej : (T.tile i).polygon.edgeSet ℝ (I.index a) = (T.tile j).polygon.edgeSet ℝ (J.index b))
    (hek : (T.tile i).polygon.edgeSet ℝ (I.index a) = (T.tile k).polygon.edgeSet ℝ (K.index c)) :
    j = k := by
  obtain ⟨p, q, x, hpq, hpqe, hx, hxi⟩ := penrose_short_edge_triangle I a ha
  have rebase {p' q' u : Plane} {A : Set Plane} (h' : p' ≠ q')
      (he : segment ℝ p q = segment ℝ p' q')
      (hn : ¬ Collinear ℝ ({p', q', u} : Set Plane))
      (ht : convexHull ℝ ({p', q', u} : Set Plane) ⊆ A) :
      ¬ Collinear ℝ ({p, q, u} : Set Plane) ∧ convexHull ℝ ({p, q, u} : Set Plane) ⊆ A := by
    obtain ⟨hf, hg⟩ | ⟨hf, hg⟩ := segment_endpoints hpq h' he
    · rw [hf, hg] at hn ht
      exact ⟨hn, ht⟩
    · rw [hf, hg, insert_comm q p] at hn ht
      exact ⟨hn, ht⟩
  obtain ⟨p', q', y, hpq', hpqe', hy, hyj⟩ := penrose_short_edge_triangle J b hb
  obtain ⟨p'', q'', z, hpq'', hpqe'', hz, hzk⟩ := penrose_short_edge_triangle K c hc
  obtain ⟨hy, hyj⟩ := rebase hpq' (hpqe.symm.trans (hej.trans hpqe')) hy hyj
  obtain ⟨hz, hzk⟩ := rebase hpq'' (hpqe.symm.trans (hek.trans hpqe'')) hz hzk
  let w := Complex.equivRealProd.symm q - Complex.equivRealProd.symm p
  have hw : w ≠ 0 := sub_ne_zero.mpr (Complex.equivRealProd.symm.injective.ne hpq.symm)
  let F := cartesianSimilarity (Complex.equivRealProd.symm p) w hw
  have h0 : F 0 = p := by simp [F, cartesianSimilarity_apply]
  have h1 : F (1, 0) = q := by
    change cartesianSimilarity (Complex.equivRealProd.symm p) w hw (Complex.equivRealProd 1) = q
    simp [cartesianSimilarity_apply, w]
  have compare {j₁ j₂ : T.Cell} {x₁ x₂ : Plane}
      (h₁ : convexHull ℝ ({p, q, x₁} : Set Plane) ⊆ (T.tile j₁).region)
      (h₂ : convexHull ℝ ({p, q, x₂} : Set Plane) ⊆ (T.tile j₂).region)
      (hsame : 0 < (F.symm x₁).2 * (F.symm x₂).2) : j₁ = j₂ := by
    obtain ⟨u, hu, hv⟩ := axis_triangles_overlap hsame
    exact tile_eq_of_mem_interior_mem (normalized_triangle_maps_into F h0 h1 h₁ hu)
      (interior_subset (normalized_triangle_maps_into F h0 h1 h₂ hv))
  have hx' := normalize_triangle_height F h0 h1 hx
  have hy' := normalize_triangle_height F h0 h1 hy
  have hz' := normalize_triangle_height F h0 h1 hz
  rcases lt_or_gt_of_ne hx' with hxp | hxp
  · rcases lt_or_gt_of_ne hy' with hyp | hyp
    · exact (hj (compare hxi hyj (mul_pos_of_neg_of_neg hxp hyp)).symm).elim
    · rcases lt_or_gt_of_ne hz' with hzp | hzp
      · exact (hk (compare hxi hzk (mul_pos_of_neg_of_neg hxp hzp)).symm).elim
      · exact compare hyj hzk (mul_pos hyp hzp)
  · rcases lt_or_gt_of_ne hy' with hyp | hyp
    · rcases lt_or_gt_of_ne hz' with hzp | hzp
      · exact compare hyj hzk (mul_pos_of_neg_of_neg hyp hzp)
      · exact (hk (compare hxi hzk (mul_pos hxp hzp)).symm).elim
    · exact (hj (compare hxi hyj (mul_pos hxp hyp)).symm).elim

abbrev PenroseShortSide (T : PlaneTiling) := T.Cell × {a : Fin 4 // a = 1 ∨ a = 2}

def AcrossPenroseShortSide {T : PlaneTiling} {short : ℝ} {mark : Plane → Bool}
    (chart : ∀ i : T.Cell, PenroseTileChart (T.tile i) short mark)
    (s u : PenroseShortSide T) : Prop :=
  u.1 ≠ s.1 ∧ (T.tile s.1).polygon.edgeSet ℝ ((chart s.1).index s.2.val) =
    (T.tile u.1).polygon.edgeSet ℝ ((chart u.1).index u.2.val)

private theorem penrose_shortEdge_ne {t : Tile} {short : ℝ} {mark : Plane → Bool}
    (K : PenroseTileChart t short mark) :
    t.polygon.edgeSet ℝ (K.index 1) ≠ t.polygon.edgeSet ℝ (K.index 2) := by
  intro he
  let V := penroseVertex K.kite K.reflected
  have hV (a b : Fin 4) (h : a ≠ b) : K.affine (V a) ≠ K.affine (V b) := by
    intro heq
    exact t.distinctCorners.ne (K.index.injective.ne h)
      ((K.vertex a).trans (heq.trans (K.vertex b).symm))
  rw [K.edge_eq, K.edge_eq] at he
  obtain ⟨h, _⟩ | ⟨_, h⟩ := segment_endpoints (hV 1 2 (by decide)) (hV 2 3 (by decide)) he
  · exact hV 2 1 (by decide) h
  · exact hV 3 1 (by decide) h

theorem existsUnique_acrossPenroseShortSide {T : PlaneTiling} (hT : T.edgeToEdge)
    {short : ℝ} {mark : Plane → Bool} (chart : ∀ i : T.Cell, PenroseTileChart (T.tile i) short mark)
    (s : PenroseShortSide T) : ∃! u, AcrossPenroseShortSide chart s u := by
  obtain ⟨i, a, ha⟩ := s
  let I := chart i
  obtain ⟨j, b', hj, he'⟩ := hT i (I.index a)
  let J := chart j
  let b := J.index.symm b'
  have he : (T.tile i).polygon.edgeSet ℝ (I.index a) = (T.tile j).polygon.edgeSet ℝ (J.index b) := by
    simpa [b] using he'
  have hseg := he
  rw [I.edge_eq, J.edge_eq] at hseg
  have hlen := penroseChart_edge_length_eq I.kite I.reflected J.kite J.reflected a b
    I.center I.scale J.center J.scale I.scale_ne J.scale_ne
    (I.norm_scale.trans J.norm_scale.symm) hseg
  have hb := (penroseEdgeLength_eq_one_iff b).mp
    (hlen.symm.trans ((penroseEdgeLength_eq_one_iff a).mpr ha))
  refine ⟨(j, ⟨b, hb⟩), ⟨hj, he⟩, ?_⟩
  rintro ⟨k, c, hc⟩ ⟨hk, hec⟩
  have hkj : k = j := penrose_short_edge_neighbor_unique I (chart k) J ha hc hb hk hj hec he
  subst k
  change (T.tile i).polygon.edgeSet ℝ (I.index a) = (T.tile j).polygon.edgeSet ℝ (J.index c) at hec
  have hbc := he.symm.trans hec
  have hc' : c = b := by
    rcases hb with hb | hb <;> rcases hc with hc | hc
    · exact hc.trans hb.symm
    · rw [hb, hc] at hbc
      exact (penrose_shortEdge_ne J hbc).elim
    · rw [hb, hc] at hbc
      exact (penrose_shortEdge_ne J hbc.symm).elim
    · exact hc.trans hb.symm
  exact Prod.ext rfl (Subtype.ext hc')

private noncomputable def penroseShortSideAcross {T : PlaneTiling} (hT : T.edgeToEdge)
    {short : ℝ} {mark : Plane → Bool} (chart : ∀ i : T.Cell, PenroseTileChart (T.tile i) short mark)
    (s : PenroseShortSide T) : PenroseShortSide T :=
  Classical.choose (existsUnique_acrossPenroseShortSide hT chart s)

private theorem penroseShortSideAcross_spec {T : PlaneTiling} (hT : T.edgeToEdge)
    {short : ℝ} {mark : Plane → Bool} (chart : ∀ i : T.Cell, PenroseTileChart (T.tile i) short mark)
    (s : PenroseShortSide T) : AcrossPenroseShortSide chart s (penroseShortSideAcross hT chart s) :=
  (Classical.choose_spec (existsUnique_acrossPenroseShortSide hT chart s)).1

noncomputable def penroseShortSidePartner {T : PlaneTiling} (hT : T.edgeToEdge)
    {short : ℝ} {mark : Plane → Bool} (chart : ∀ i : T.Cell, PenroseTileChart (T.tile i) short mark) :
    PenroseShortSide T ≃ PenroseShortSide T := by
  have inv : Function.Involutive (penroseShortSideAcross hT chart) := by
    intro s
    have h := penroseShortSideAcross_spec hT chart s
    have hm := Classical.choose_spec
      (existsUnique_acrossPenroseShortSide hT chart (penroseShortSideAcross hT chart s))
    exact (hm.2 s ⟨h.1.symm, h.2.symm⟩).symm
  exact ⟨penroseShortSideAcross hT chart, penroseShortSideAcross hT chart, inv, inv⟩

theorem penroseShortSidePartner_spec {T : PlaneTiling} (hT : T.edgeToEdge)
    {short : ℝ} {mark : Plane → Bool} (chart : ∀ i : T.Cell, PenroseTileChart (T.tile i) short mark)
    (s : PenroseShortSide T) : AcrossPenroseShortSide chart s (penroseShortSidePartner hT chart s) :=
  penroseShortSideAcross_spec hT chart s

theorem penroseShortSidePartner_partner {T : PlaneTiling} (hT : T.edgeToEdge)
    {short : ℝ} {mark : Plane → Bool} (chart : ∀ i : T.Cell, PenroseTileChart (T.tile i) short mark)
    (s : PenroseShortSide T) : penroseShortSidePartner hT chart (penroseShortSidePartner hT chart s) = s :=
  (penroseShortSidePartner hT chart).left_inv s

theorem penroseShortSidePartner_kite_of_dart {T : PlaneTiling} (hT : T.edgeToEdge)
    {short : ℝ} {mark : Plane → Bool} (chart : ∀ i : T.Cell, PenroseTileChart (T.tile i) short mark)
    (s : PenroseShortSide T) (hs : (chart s.1).kite = false) :
    (chart (penroseShortSidePartner hT chart s).1).kite = true := by
  let u := penroseShortSidePartner hT chart s
  let I := chart s.1
  let J := chart u.1
  have hi : I.kite = false := hs
  change J.kite = true
  by_contra hj
  have hd : J.kite = false := by simpa using hj
  obtain ⟨hne, hseg⟩ := penroseShortSidePartner_spec hT chart s
  change (T.tile s.1).polygon.edgeSet ℝ (I.index s.2.val) =
    (T.tile u.1).polygon.edgeSet ℝ (J.index u.2.val) at hseg
  rw [I.edge_eq, J.edge_eq, hi, hd] at hseg
  have hmk (a : Fin 4) := I.vertex_mark a
  have hml (a : Fin 4) := J.vertex_mark a
  simp only [hi] at hmk
  simp only [hd] at hml
  obtain ⟨hC, hW⟩ := penrose_same_type_short_edge_align false I.reflected J.reflected
    I.affine J.affine _ _ s.2.property u.2.property mark hmk hml hseg
  have hvi (a : Fin 4) := I.vertex a
  have hvj (a : Fin 4) := J.vertex a
  simp only [hi] at hvi
  simp only [hd] at hvj
  exact hne.symm (darts_eq_of_short_edge_aligned s.1 u.1 I.reflected J.reflected I.affine J.affine
    I.index J.index I.cycle J.cycle hvi hvj (penroseShortEdgeWing_cases _) (penroseShortEdgeWing_cases _) hC hW)

theorem kite_has_shortSidePartner_dart {T : PlaneTiling} (hT : T.edgeToEdge)
    {short : ℝ} {mark : Plane → Bool} (chart : ∀ i : T.Cell, PenroseTileChart (T.tile i) short mark)
    (i : T.Cell) (hi : (chart i).kite = true) :
    ∃ a : {a : Fin 4 // a = 1 ∨ a = 2}, (chart (penroseShortSidePartner hT chart (i, a)).1).kite = false := by
  obtain ⟨a, j, b, ha, hj, hd, hb, he⟩ := kite_has_dart_on_short_edge_in_chart hT chart i (chart i) hi
  let s : PenroseShortSide T := (i, ⟨a, ha⟩)
  let u : PenroseShortSide T := (j, ⟨b, hb⟩)
  have hp : u = penroseShortSidePartner hT chart s :=
    (Classical.choose_spec (existsUnique_acrossPenroseShortSide hT chart s)).2 u ⟨hj, he⟩
  refine ⟨s.2, ?_⟩
  change (chart (penroseShortSidePartner hT chart s).1).kite = false
  rw [← hp]
  exact hd

end MO407222
end MO407222_PenroseEdgeUniqueness
section MO407222_PenroseGroups

open OMA.S_mo_407222

namespace MO407222

variable {T : PlaneTiling} {short : ℝ} {mark : Plane → Bool}

abbrev PenroseKiteIndex (chart : ∀ i : T.Cell, PenroseTileChart (T.tile i) short mark) :=
  {i : T.Cell // (chart i).kite = true}

abbrev PenroseFinePiece (chart : ∀ i : T.Cell, PenroseTileChart (T.tile i) short mark) :=
  PenroseKiteIndex chart ⊕ {s : PenroseShortSide T // (chart s.1).kite = false}

variable (hT : T.edgeToEdge) (chart : ∀ i : T.Cell, PenroseTileChart (T.tile i) short mark)

def penroseKitesPaired (i j : PenroseKiteIndex chart) : Prop :=
  ∃ a : {a : Fin 4 // a = 1 ∨ a = 2}, (penroseShortSidePartner hT chart (i.val, a)).1 = j.val

theorem penroseKitesPaired_symm {i j : PenroseKiteIndex chart}
    (h : penroseKitesPaired hT chart i j) : penroseKitesPaired hT chart j i := by
  obtain ⟨a, ha⟩ := h
  let s : PenroseShortSide T := (i.val, a)
  let u := penroseShortSidePartner hT chart s
  have hu : ((j.val, u.2) : PenroseShortSide T) = u := Prod.ext ha.symm rfl
  refine ⟨u.2, ?_⟩
  rw [hu]
  exact congrArg Prod.fst (penroseShortSidePartner_partner hT chart s)

theorem penroseKitesPaired_right_unique {i j k : PenroseKiteIndex chart}
    (hij : penroseKitesPaired hT chart i j) (hik : penroseKitesPaired hT chart i k) : j = k := by
  obtain ⟨a, ha⟩ := hij
  obtain ⟨b, hb⟩ := hik
  obtain ⟨d, hd⟩ := kite_has_shortSidePartner_dart hT chart i.val i.property
  have hne {l : PenroseKiteIndex chart} {e : {a : Fin 4 // a = 1 ∨ a = 2}}
      (hl : (penroseShortSidePartner hT chart (i.val, e)).1 = l.val) : e ≠ d := by
    intro he
    rw [he] at hl
    rw [hl, l.property] at hd
    contradiction
  have htwo : ∀ a b d : {c : Fin 4 // c = 1 ∨ c = 2}, a ≠ d → b ≠ d → a = b := by decide
  have he := htwo a b d (hne ha) (hne hb)
  rw [he] at ha
  exact Subtype.ext (ha.symm.trans hb)

def penroseKiteGroups : Setoid (PenroseKiteIndex chart) where
  r i j := i = j ∨ penroseKitesPaired hT chart i j
  iseqv := by
    constructor
    · intro i
      exact Or.inl rfl
    · rintro i j (h | h)
      · exact Or.inl h.symm
      · exact Or.inr (penroseKitesPaired_symm hT chart h)
    · rintro i j k (rfl | hij) (rfl | hjk)
      · exact Or.inl rfl
      · exact Or.inr hjk
      · exact Or.inr hij
      · exact Or.inl (penroseKitesPaired_right_unique hT chart (penroseKitesPaired_symm hT chart hij) hjk)

noncomputable def penroseFinePieceKite : PenroseFinePiece chart → PenroseKiteIndex chart
  | .inl i => i
  | .inr d => ⟨(penroseShortSidePartner hT chart d.val).1,
      penroseShortSidePartner_kite_of_dart hT chart d.val d.property⟩

noncomputable def penroseFinePieceGroup (p : PenroseFinePiece chart) :
    Quotient (penroseKiteGroups hT chart) :=
  Quotient.mk (penroseKiteGroups hT chart) (penroseFinePieceKite hT chart p)

theorem penrose_kites_in_same_group_iff (i j : PenroseKiteIndex chart) :
    penroseFinePieceGroup hT chart (.inl i) = penroseFinePieceGroup hT chart (.inl j) ↔
      i = j ∨ penroseKitesPaired hT chart i j :=
  ⟨Quotient.exact, @Quotient.sound _ (penroseKiteGroups hT chart) i j⟩

theorem penroseFinePieceGroup_surjective : Function.Surjective (penroseFinePieceGroup hT chart) := by
  intro g
  obtain ⟨i, rfl⟩ := Quotient.exists_rep g
  exact ⟨.inl i, rfl⟩

noncomputable def penroseHalfDartEquivKiteSide :
    {s : PenroseShortSide T // (chart s.1).kite = false} ≃
      {s : PenroseShortSide T // (chart s.1).kite = true ∧
        (chart (penroseShortSidePartner hT chart s).1).kite = false} where
  toFun d := ⟨penroseShortSidePartner hT chart d.val, penroseShortSidePartner_kite_of_dart hT chart d.val d.property,
    by rw [penroseShortSidePartner_partner]; exact d.property⟩
  invFun s := ⟨penroseShortSidePartner hT chart s.val, s.property.2⟩
  left_inv d := Subtype.ext (penroseShortSidePartner_partner hT chart d.val)
  right_inv s := Subtype.ext (penroseShortSidePartner_partner hT chart s.val)

end MO407222
end MO407222_PenroseGroups
section MO407222_PenroseAssembly

open Set OMA.S_mo_407222

namespace MO407222

private theorem segment_split_at (a c : Plane) {t : ℝ} (h₀ : 0 < t) (h₁ : t < 1) :
    let b := (1 - t) • a + t • c
    segment ℝ a c = segment ℝ a b ∪ segment ℝ b c := by
  let b := (1 - t) • a + t • c
  change segment ℝ a c = segment ℝ a b ∪ segment ℝ b c
  have hb : b ∈ segment ℝ a c := ⟨1 - t, t, (sub_pos.mpr h₁).le, h₀.le, by ring, rfl⟩
  apply Subset.antisymm _ (union_subset
    ((convex_segment _ _).segment_subset (left_mem_segment ℝ a c) hb)
    ((convex_segment _ _).segment_subset hb (right_mem_segment ℝ a c)))
  intro x hx
  rw [segment_eq_image] at hx
  obtain ⟨s, hs, rfl⟩ := hx
  by_cases hst : s ≤ t
  · left
    rw [segment_eq_image]
    refine ⟨s / t, ⟨div_nonneg hs.1 h₀.le, (div_le_iff₀ h₀).2 (by simpa using hst)⟩, ?_⟩
    have hst' : s / t * t = s := div_mul_cancel₀ s h₀.ne'
    have hcoef : 1 - s / t + s / t * (1 - t) = 1 - s := by nlinarith only [hst']
    dsimp only [b]
    rw [smul_add, smul_smul, smul_smul, ← add_assoc, ← add_smul, hcoef, hst']
  · right
    rw [segment_eq_image]
    have ht' := sub_pos.mpr h₁
    have hs' : 0 ≤ s - t := sub_nonneg.mpr (le_of_not_ge hst)
    refine ⟨(s - t) / (1 - t), ⟨div_nonneg hs' ht'.le, (div_le_iff₀ ht').2 (by linarith [hs.2])⟩, ?_⟩
    have hmul : ((s - t) / (1 - t)) * (1 - t) = s - t := div_mul_cancel₀ _ ht'.ne'
    have hcoef₁ : (1 - (s - t) / (1 - t)) * (1 - t) = 1 - s := by nlinarith only [hmul]
    have hcoef₂ : (1 - (s - t) / (1 - t)) * t + (s - t) / (1 - t) = s := by
      nlinarith only [hmul]
    dsimp only [b]
    rw [smul_add, smul_smul, smul_smul, add_assoc, ← add_smul, hcoef₁, hcoef₂]

theorem convexHull_triangle_split (a c p : Plane) {t : ℝ} (h₀ : 0 < t) (h₁ : t < 1) :
    let b := (1 - t) • a + t • c
    convexHull ℝ ({p, a, c} : Set Plane) =
      convexHull ℝ ({p, a, b} : Set Plane) ∪ convexHull ℝ ({p, b, c} : Set Plane) := by
  dsimp only
  rw [convexHull_insert (insert_nonempty a {c}), convexHull_insert (insert_nonempty a _),
    convexHull_insert (insert_nonempty _ {c})]
  rw [convexHull_pair, convexHull_pair, convexHull_pair, ← convexJoin_union_right,
    ← segment_split_at a c h₀ h₁]

noncomputable def penroseHalf (kite reflected : Bool) (wing : Fin 4) : Set Plane :=
  convexHull ℝ ({penroseVertex kite reflected 0, penroseVertex kite reflected wing,
    penroseVertex kite reflected 2} : Set Plane)

theorem penroseRegion_eq_halves (kite reflected : Bool) :
    penroseRegion kite reflected = penroseHalf kite reflected 1 ∪ penroseHalf kite reflected 3 := rfl

theorem penroseHalf_subset_region (kite reflected : Bool) {wing : Fin 4} (hw : wing = 1 ∨ wing = 3) :
    penroseHalf kite reflected wing ⊆ penroseRegion kite reflected := by
  rw [penroseRegion_eq_halves]
  rcases hw with rfl | rfl
  · exact subset_union_left
  · exact subset_union_right

theorem penroseHalf_image (F : Plane ≃ᵃ[ℝ] Plane) (kite reflected : Bool) (w : Fin 4) :
    F '' penroseHalf kite reflected w = convexHull ℝ ({F (penroseVertex kite reflected 0),
      F (penroseVertex kite reflected w), F (penroseVertex kite reflected 2)} : Set Plane) := by
  change F.toAffineMap '' penroseHalf kite reflected w = _
  rw [penroseHalf, F.toAffineMap.image_convexHull, image_insert_eq, image_pair]
  rfl

private noncomputable def wingUnit (below : Bool) : ℂ :=
  if below then (Real.goldenRatio : ℂ) - penroseRotation else penroseRotation

private def wingBelow (r : Bool) (w : Fin 4) : Bool := if w = 1 then r else !r

private theorem wingUnit_flip (b : Bool) : wingUnit (!b) = (Real.goldenRatio : ℂ) - wingUnit b := by
  cases b <;> simp [wingUnit]

private theorem wingUnit_sq (b : Bool) : wingUnit b ^ 2 = (Real.goldenRatio : ℂ) * wingUnit b - 1 := by
  cases b
  · exact penroseRotation_sq
  · simp only [wingUnit, if_true]
    linear_combination penroseRotation_sq

private theorem wingUnit_cube (b : Bool) :
    wingUnit b ^ 3 = (Real.goldenRatio : ℂ) * wingUnit b - (Real.goldenRatio : ℂ) := by
  have hφ : (Real.goldenRatio : ℂ) ^ 2 = (Real.goldenRatio : ℂ) + 1 := by
    exact_mod_cast Real.goldenRatio_sq
  linear_combination (wingUnit b + (Real.goldenRatio : ℂ)) * wingUnit_sq b + wingUnit b * hφ

private theorem wingUnit_sq_flip (b : Bool) : wingUnit (!b) ^ 2 = -wingUnit b ^ 3 := by
  rw [wingUnit_sq, wingUnit_flip, wingUnit_cube]
  have hφ : (Real.goldenRatio : ℂ) ^ 2 = (Real.goldenRatio : ℂ) + 1 := by
    exact_mod_cast Real.goldenRatio_sq
  linear_combination hφ

private theorem wingUnit_ne (b : Bool) : wingUnit b ≠ 0 := by
  intro h
  simpa [h] using wingUnit_sq b

private theorem penroseWing_complex (k r : Bool) (w : Fin 4) (hw : w = 1 ∨ w = 3) :
    Complex.equivRealProd.symm (penroseVertex k r w) = (Real.goldenRatio : ℂ) * wingUnit (wingBelow r w) := by
  have hneg : (Real.goldenRatio : ℂ) * ((Real.goldenRatio : ℂ) - penroseRotation) =
      ⟨penroseWingX, -penroseWingY⟩ := by
    rw [mul_sub, penroseRotation_scaled]
    apply Complex.ext
    · change Real.goldenRatio * Real.goldenRatio - 0 * 0 - penroseWingX = penroseWingX
      unfold penroseWingX
      ring
    · simp only [Complex.mul_im, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, zero_mul, add_zero, zero_sub]
  rcases hw with rfl | rfl <;> cases r <;>
    first | exact penroseRotation_scaled.symm | exact hneg.symm

private theorem penroseHalf_pos_weights (k r : Bool) (w : Fin 4) (hw : w = 1 ∨ w = 3)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b < 1) :
    Complex.equivRealProd ((a : ℂ) * (penroseAxis k : ℂ) +
      (b : ℂ) * (Real.goldenRatio : ℂ) * wingUnit (wingBelow r w)) ∈
        _root_.interior (penroseHalf k r w) := by
  let W := penroseVertex k r w
  have hy : W.2 ≠ 0 := by
    rcases hw with rfl | rfl <;> cases r <;> simp [W, penroseWingY_pos.ne']
  have h := mem_interior_axis_triangle (x := W.1) (penroseAxis_pos k).ne' hy ha hb hab
  have hswap : ({(0 : Plane), (penroseAxis k, 0), (W.1, W.2)} : Set Plane) =
      {penroseVertex k r 0, penroseVertex k r w, penroseVertex k r 2} := by
    ext p
    simp only [penroseVertex_zero, penroseVertex_two, Prod.eta, W, mem_insert_iff, mem_singleton_iff]
    tauto
  rw [hswap] at h
  rw [mul_assoc, ← penroseWing_complex k r w hw, ← Complex.real_smul, ← Complex.real_smul]
  change Complex.equivRealProdLm
    (a • (penroseAxis k : ℂ) + b • Complex.equivRealProdLm.symm W) ∈ _root_.interior (penroseHalf k r w)
  rw [map_add, map_smul, map_smul, Complex.equivRealProdLm.apply_symm_apply]
  exact h

private theorem chart_half_pos_weights {T : PlaneTiling} {i : T.Cell} {short : ℝ} {mark : Plane → Bool}
    (K : PenroseTileChart (T.tile i) short mark) (w : Fin 4) (hw : w = 1 ∨ w = 3)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b < 1) :
    Complex.equivRealProd (K.center + K.scale * ((a : ℂ) * (penroseAxis K.kite : ℂ) +
      (b : ℂ) * (Real.goldenRatio : ℂ) * wingUnit (wingBelow K.reflected w))) ∈
        _root_.interior (T.tile i).region := by
  let z : ℂ := (a : ℂ) * (penroseAxis K.kite : ℂ) +
      (b : ℂ) * (Real.goldenRatio : ℂ) * wingUnit (wingBelow K.reflected w)
  let E := K.affine.toContinuousAffineEquiv.toHomeomorph
  have h := interior_mono (penroseHalf_subset_region K.kite K.reflected hw)
    (penroseHalf_pos_weights K.kite K.reflected w hw ha hb hab)
  rw [K.region_eq]
  change E (Complex.equivRealProd z) ∈ _root_.interior (E '' penroseRegion K.kite K.reflected)
  rw [← E.image_interior]
  exact mem_image_of_mem E h

theorem penrose_half_dart_across_kite {T : PlaneTiling} {i j : T.Cell} {short : ℝ}
    {mark : Plane → Bool} (K : PenroseTileChart (T.tile i) short mark)
    (D : PenroseTileChart (T.tile j) short mark) (hk : K.kite = true) (hd : D.kite = false)
    (hij : i ≠ j) {a b : Fin 4} (ha : a = 1 ∨ a = 2) (hb : b = 1 ∨ b = 2)
    (he : (T.tile i).polygon.edgeSet ℝ (K.index a) = (T.tile j).polygon.edgeSet ℝ (D.index b)) :
    let W := penroseVertex true K.reflected (penroseShortEdgeWing a)
    (D.affine '' penroseHalf false D.reflected (penroseShortEdgeWing b) =
      convexHull ℝ ({K.affine (Real.goldenRatio • W), K.affine (penroseVertex true K.reflected 2),
        K.affine W} : Set Plane)) ∧
      D.affine (penroseVertex false D.reflected 0) = K.affine (Real.goldenRatio • W) ∧
      D.affine (penroseVertex false D.reflected 2) = K.affine W ∧
      D.affine (penroseVertex false D.reflected (penroseShortEdgeWing b)) =
        K.affine (penroseVertex true K.reflected 2) := by
  let w := penroseShortEdgeWing a
  let v := penroseShortEdgeWing b
  let x := wingBelow K.reflected w
  let y := wingBelow D.reflected v
  let z := wingUnit x
  let z' := wingUnit y
  let φ := Real.goldenRatio
  have hw : w = 1 ∨ w = 3 := penroseShortEdgeWing_cases a
  have hv : v = 1 ∨ v = 3 := penroseShortEdgeWing_cases b
  have hmK (t : Fin 4) := K.vertex_mark t
  have hmD (t : Fin 4) := D.vertex_mark t
  simp only [hk] at hmK
  simp only [hd] at hmD
  rw [K.edge_eq, D.edge_eq, hk, hd] at he
  obtain ⟨hA, hB⟩ := penrose_mixed_type_short_edge_align K.reflected D.reflected
    K.affine D.affine a b ha hb mark hmK hmD he
  change D.affine (penroseVertex false D.reflected 2) = K.affine (penroseVertex true K.reflected w) at hA
  change D.affine (penroseVertex false D.reflected v) = K.affine (penroseVertex true K.reflected 2) at hB
  have hA' : D.center + D.scale = K.center + K.scale * ((φ : ℂ) * z) := by
    apply Complex.equivRealProd.injective
    have htip : Complex.equivRealProd.symm (penroseVertex false D.reflected 2) = 1 := rfl
    simpa only [PenroseTileChart.affine, cartesianSimilarity_apply, htip, mul_one,
      penroseWing_complex true K.reflected w hw] using hA
  have hB' : D.center + D.scale * ((φ : ℂ) * z') = K.center + K.scale * (φ : ℂ) := by
    apply Complex.equivRealProd.injective
    have htip : Complex.equivRealProd.symm (penroseVertex true K.reflected 2) = (φ : ℂ) := rfl
    simpa only [PenroseTileChart.affine, cartesianSimilarity_apply, htip,
      penroseWing_complex false D.reflected v hv] using hB
  have hφ : (φ : ℂ) ^ 2 = (φ : ℂ) + 1 := by exact_mod_cast Real.goldenRatio_sq
  have hvec : D.scale * z' ^ 2 = -(K.scale * z ^ 3) := by
    linear_combination hB' - hA' + D.scale * wingUnit_sq y + K.scale * wingUnit_cube x
  have hxy : y = x := by
    by_contra hne
    have hbool : ∀ x y : Bool, x ≠ y → x = !y := by decide
    have heq : y = !x := hbool y x hne
    have hz' : z' ^ 2 = -z ^ 3 := by change wingUnit y ^ 2 = _; rw [heq, wingUnit_sq_flip]
    have hscale : D.scale = K.scale := by
      rw [hz', ← mul_neg] at hvec
      exact mul_right_cancel₀ (neg_ne_zero.mpr (pow_ne_zero _ (wingUnit_ne x))) hvec
    have hwing : z + z' = (φ : ℂ) := by
      change wingUnit x + wingUnit y = _
      rw [heq, wingUnit_flip]
      ring
    have hwing' : (φ : ℂ) * z + (φ : ℂ) * z' = (φ : ℂ) + 1 := by
      linear_combination (φ : ℂ) * hwing + hφ
    let u : ℝ := (φ - 1) / (3 * φ)
    have hφp : 0 < φ := Real.goldenRatio_pos
    have hu : 0 < u := div_pos (sub_pos.mpr Real.one_lt_goldenRatio) (by positivity)
    have hu' : u + 2 / 3 < 1 := by
      have : u < 1 / 3 := (div_lt_iff₀ (by positivity : 0 < 3 * φ)).2 (by linarith)
      linarith
    have hpK := chart_half_pos_weights K w hw hu (by norm_num : (0 : ℝ) < 2 / 3) hu'
    have hpD := chart_half_pos_weights D v hv (by norm_num : (0 : ℝ) < 1 / 3)
      (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num : (1 / 3 : ℝ) + 1 / 3 < 1)
    have huC : (u : ℂ) * (φ : ℂ) = ((φ : ℂ) - 1) / 3 := by
      have hn : (φ : ℂ) ≠ 0 := by exact_mod_cast hφp.ne'
      dsimp only [u]
      push_cast
      field_simp
    simp only [hk, hd, penroseAxis, if_true, Bool.false_eq_true, if_false, Complex.ofReal_one] at hpK hpD
    change Complex.equivRealProd
      (D.center + D.scale * (((1 / 3 : ℝ) : ℂ) * 1 + ((1 / 3 : ℝ) : ℂ) * (φ : ℂ) * z')) ∈ _ at hpD
    change Complex.equivRealProd
      (K.center + K.scale * ((u : ℂ) * (φ : ℂ) + ((2 / 3 : ℝ) : ℂ) * (φ : ℂ) * z)) ∈ _ at hpK
    have hp : D.center + D.scale * (((1 / 3 : ℝ) : ℂ) * 1 + ((1 / 3 : ℝ) : ℂ) * (φ : ℂ) * z') =
        K.center + K.scale * ((u : ℂ) * (φ : ℂ) + ((2 / 3 : ℝ) : ℂ) * (φ : ℂ) * z) := by
      rw [hscale] at hA' ⊢
      rw [huC]
      push_cast
      linear_combination hA' + (K.scale / 3) * hwing'
    rw [hp] at hpD
    exact hij (tile_eq_of_mem_interior_mem hpK (interior_subset hpD))
  have hz : z' = z := congrArg wingUnit hxy
  have hscale : D.scale = -(K.scale * z) := by
    rw [hz] at hvec
    apply mul_right_cancel₀ (pow_ne_zero 2 (wingUnit_ne x))
    linear_combination hvec
  have hcenter : D.center = K.center + K.scale * ((φ : ℂ) * ((φ : ℂ) * z)) := by
    linear_combination hA' - hscale - K.scale * z * hφ
  have ht : D.affine (penroseVertex false D.reflected 0) =
      K.affine (φ • penroseVertex true K.reflected w) := by
    have hzero : Complex.equivRealProd.symm (0 : Plane) = 0 := rfl
    simp only [PenroseTileChart.affine, cartesianSimilarity_apply, penroseVertex_zero,
      hzero, mul_zero, add_zero]
    have hsmul : Complex.equivRealProd.symm (φ • penroseVertex true K.reflected w) =
        (φ : ℂ) * ((φ : ℂ) * z) := by
      change Complex.equivRealProdLm.symm (φ • penroseVertex true K.reflected w) = _
      rw [map_smul]
      change φ • Complex.equivRealProd.symm (penroseVertex true K.reflected w) = _
      rw [penroseWing_complex true K.reflected w hw, Complex.real_smul]
    rw [hsmul, hcenter]
  refine ⟨?_, ht, hA, hB⟩
  change D.affine.toAffineMap '' penroseHalf false D.reflected v = _
  rw [penroseHalf, D.affine.toAffineMap.image_convexHull, image_insert_eq, image_pair]
  change convexHull ℝ ({D.affine (penroseVertex false D.reflected 0),
    D.affine (penroseVertex false D.reflected v), D.affine (penroseVertex false D.reflected 2)} : Set Plane) = _
  rw [ht, hB, hA]

private theorem goldenRatio_coe_ne : (Real.goldenRatio : ℂ) ≠ 0 := by
  exact_mod_cast Real.goldenRatio_ne_zero

noncomputable def penroseDilatedChart {t : Tile} {short : ℝ} {mark : Plane → Bool}
    (K : PenroseTileChart t short mark) : Plane ≃ᵃ[ℝ] Plane :=
  cartesianSimilarity K.center (K.scale * (Real.goldenRatio : ℂ))
    (mul_ne_zero K.scale_ne goldenRatio_coe_ne)

theorem penroseDilatedChart_apply {t : Tile} {short : ℝ} {mark : Plane → Bool}
    (K : PenroseTileChart t short mark) (p : Plane) :
    penroseDilatedChart K p = K.affine (Real.goldenRatio • p) := by
  have h : Complex.equivRealProd.symm (Real.goldenRatio • p) =
      (Real.goldenRatio : ℂ) * Complex.equivRealProd.symm p := by
    change Complex.equivRealProdLm.symm (Real.goldenRatio • p) = _
    rw [map_smul]
    rfl
  simp only [penroseDilatedChart, PenroseTileChart.affine, cartesianSimilarity_apply, h, mul_assoc]

private theorem triangle_insert_cycle (p q r : Plane) :
    ({p, q, r} : Set Plane) = {r, p, q} := by
  ext x
  simp only [mem_insert_iff, mem_singleton_iff]
  tauto

theorem penrose_kiteHalf_union_dartHalf {T : PlaneTiling} {i j : T.Cell} {short : ℝ}
    {mark : Plane → Bool} (K : PenroseTileChart (T.tile i) short mark)
    (D : PenroseTileChart (T.tile j) short mark) (hk : K.kite = true) (hd : D.kite = false)
    (hij : i ≠ j) {a b : Fin 4} (ha : a = 1 ∨ a = 2) (hb : b = 1 ∨ b = 2)
    (he : (T.tile i).polygon.edgeSet ℝ (K.index a) = (T.tile j).polygon.edgeSet ℝ (D.index b)) :
    K.affine '' penroseHalf true K.reflected (penroseShortEdgeWing a) ∪
      D.affine '' penroseHalf false D.reflected (penroseShortEdgeWing b) =
        penroseDilatedChart K '' penroseHalf false K.reflected (penroseShortEdgeWing a) := by
  let w := penroseShortEdgeWing a
  let W := penroseVertex true K.reflected w
  let φ := Real.goldenRatio
  let C := K.affine (penroseVertex true K.reflected 2)
  let A := K.affine 0
  let B := K.affine W
  let P := K.affine (φ • W)
  have hφ : 0 < φ := Real.goldenRatio_pos
  have ht₀ : 0 < 1 / φ := one_div_pos.mpr hφ
  have ht₁ : 1 / φ < 1 := by
    exact (div_lt_iff₀ hφ).2 (by simpa using Real.one_lt_goldenRatio)
  have hline : B = (1 - 1 / φ) • A + (1 / φ) • P := by
    change K.affine.toAffineMap W = _
    have heq : AffineMap.lineMap (0 : Plane) (φ • W) (1 / φ) = W := by
      rw [AffineMap.lineMap_apply_module, smul_zero, zero_add, smul_smul, one_div_mul_cancel hφ.ne', one_smul]
    rw [← heq, K.affine.toAffineMap.apply_lineMap, AffineMap.lineMap_apply_module]
    rfl
  have hw : penroseVertex false K.reflected w = W := by
    rcases penroseShortEdgeWing_cases a with h | h <;> dsimp [W, w] <;> rw [h] <;> rfl
  have hc : φ • penroseVertex false K.reflected 2 = penroseVertex true K.reflected 2 := by
    apply Prod.ext <;> simp [penroseAxis, φ]
  rw [(penrose_half_dart_across_kite K D hk hd hij ha hb he).1, penroseHalf_image, penroseHalf_image]
  simp only [penroseDilatedChart_apply, penroseVertex_zero, smul_zero]
  change convexHull ℝ ({A, B, C} : Set Plane) ∪ convexHull ℝ ({P, C, B} : Set Plane) =
    convexHull ℝ ({A, K.affine (φ • penroseVertex false K.reflected w),
      K.affine (φ • penroseVertex false K.reflected 2)} : Set Plane)
  rw [hw, hc]
  change _ = convexHull ℝ ({A, P, C} : Set Plane)
  rw [triangle_insert_cycle A B C, ← triangle_insert_cycle C B P, triangle_insert_cycle A P C]
  simpa only [← hline] using (convexHull_triangle_split A P C ht₀ ht₁).symm

variable {T : PlaneTiling} {short : ℝ} {mark : Plane → Bool}
variable (hT : T.edgeToEdge) (chart : ∀ i : T.Cell, PenroseTileChart (T.tile i) short mark)

noncomputable def penroseDartHalfRegion (s : PenroseShortSide T) : Set Plane :=
  (chart s.1).affine '' penroseHalf false (chart s.1).reflected (penroseShortEdgeWing s.2.val)

noncomputable def penroseKiteContribution (i : PenroseKiteIndex chart) : Set Plane :=
  (T.tile i.val).region ∪
    ⋃ a : {a : {a : Fin 4 // a = 1 ∨ a = 2} //
        (chart (penroseShortSidePartner hT chart (i.val, a)).1).kite = false},
      penroseDartHalfRegion chart (penroseShortSidePartner hT chart (i.val, a.val))

noncomputable def penroseFinePieceRegion (s : PenroseFinePiece chart) : Set Plane :=
  match s with
  | .inl i => (T.tile i.val).region
  | .inr d => penroseDartHalfRegion chart d.val

noncomputable def penroseGroupRegion (g : Quotient (penroseKiteGroups hT chart)) : Set Plane :=
  ⋃ p : {p : PenroseFinePiece chart // penroseFinePieceGroup hT chart p = g},
    penroseFinePieceRegion chart p.val

theorem penroseGroupRegion_eq_iUnion_contributions (g : Quotient (penroseKiteGroups hT chart)) :
    penroseGroupRegion hT chart g =
      ⋃ (i : PenroseKiteIndex chart) (_ : penroseFinePieceGroup hT chart (.inl i) = g),
        penroseKiteContribution hT chart i := by
  ext p
  simp only [penroseGroupRegion, mem_iUnion]
  constructor
  · rintro ⟨⟨f, hf⟩, hp⟩
    cases f with
    | inl i => exact ⟨i, hf, Or.inl hp⟩
    | inr d =>
      let i := penroseFinePieceKite hT chart (.inr d)
      let s := penroseShortSidePartner hT chart d.val
      have hpair : ((i.val, s.2) : PenroseShortSide T) = s := rfl
      have hd : (chart (penroseShortSidePartner hT chart (i.val, s.2)).1).kite = false := by
        rw [hpair, penroseShortSidePartner_partner]
        exact d.property
      refine ⟨i, hf, Or.inr (mem_iUnion.mpr ⟨⟨s.2, hd⟩, ?_⟩)⟩
      change p ∈ penroseDartHalfRegion chart (penroseShortSidePartner hT chart (i.val, s.2))
      rw [hpair, penroseShortSidePartner_partner]
      exact hp
  · rintro ⟨i, hi, hp⟩
    rcases hp with hp | hp
    · exact ⟨⟨.inl i, hi⟩, hp⟩
    · obtain ⟨a, ha⟩ := mem_iUnion.mp hp
      let s : PenroseShortSide T := (i.val, a.val)
      let d : PenroseFinePiece chart := .inr ⟨penroseShortSidePartner hT chart s, a.property⟩
      have hd : penroseFinePieceKite hT chart d = i :=
        Subtype.ext (congrArg Prod.fst (penroseShortSidePartner_partner hT chart s))
      have hgroup : penroseFinePieceGroup hT chart d = g := by
        change Quotient.mk (penroseKiteGroups hT chart) (penroseFinePieceKite hT chart d) = g
        rw [hd]
        exact hi
      exact ⟨⟨d, hgroup⟩, ha⟩

private def shortSideOne : {a : Fin 4 // a = 1 ∨ a = 2} := ⟨1, Or.inl rfl⟩
private def shortSideTwo : {a : Fin 4 // a = 1 ∨ a = 2} := ⟨2, Or.inr rfl⟩

private theorem shortSide_one_or_two (a : {a : Fin 4 // a = 1 ∨ a = 2}) :
    a = shortSideOne ∨ a = shortSideTwo :=
  a.property.imp Subtype.ext Subtype.ext

abbrev PenroseHalfIndex := {s : PenroseShortSide T // (chart s.1).kite = false}

def penroseLongEndpoints (kite : Bool) (V : Fin 4 → Plane) (other : Bool) : Plane × Plane :=
  let w : Fin 4 := if other then 3 else 1
  if kite then (V 0, V w) else (V w, V 0)

def PenroseHalfOnLongEdge (d : PenroseHalfIndex chart) (ends : Plane × Plane) : Prop :=
  let D := chart d.val.1
  D.affine (penroseVertex false D.reflected 0) = ends.1 ∧
    D.affine (penroseVertex false D.reflected 2) =
      AffineMap.lineMap ends.1 ends.2 (1 / Real.goldenRatio ^ 2)

noncomputable def penroseBend (kite : Bool) (V : Fin 4 → Plane) (side : Bool) : Plane :=
  let e := penroseLongEndpoints kite V side
  AffineMap.lineMap e.1 e.2 (1 / Real.goldenRatio ^ 2)

noncomputable def penroseChildTip (kite : Bool) (V : Fin 4 → Plane) : Plane :=
  if kite then AffineMap.lineMap (V 2) (V 0) (1 / Real.goldenRatio ^ 2) else V 2

noncomputable def penroseChildHalf (kite : Bool) (V : Fin 4 → Plane) (side : Bool) : Set Plane :=
  convexHull ℝ ({(penroseLongEndpoints kite V side).1, penroseChildTip kite V, penroseBend kite V side} : Set Plane)

noncomputable def penroseHalfWing (d : PenroseHalfIndex chart) : Plane :=
  let D := chart d.val.1
  D.affine (penroseVertex false D.reflected (penroseShortEdgeWing d.val.2.val))

noncomputable def penroseChildKite (kite : Bool) (V : Fin 4 → Plane) (side : Bool) : Set Plane :=
  let root := if kite then V (if side then 3 else 1) else V 0
  let w₁ := if kite then V 2 else penroseBend false V false
  let w₂ := if kite then penroseBend true V side else penroseBend false V true
  let tip := penroseChildTip kite V
  convexHull ℝ ({root, w₁, tip} : Set Plane) ∪ convexHull ℝ ({root, w₂, tip} : Set Plane)

def PenroseKiteSubdivision (G : Quotient (penroseKiteGroups hT chart)) (kite : Bool) (V : Fin 4 → Plane) : Prop :=
  {R : Set Plane | ∃ i : PenroseKiteIndex chart, penroseFinePieceGroup hT chart (.inl i) = G ∧
    (T.tile i.val).region = R} = range (penroseChildKite kite V)

def PenroseLongIncidences (G : Quotient (penroseKiteGroups hT chart))
    (kite : Bool) (V : Fin 4 → Plane) : Prop :=
  (∀ side : Bool, ∃ d : PenroseHalfIndex chart, penroseFinePieceGroup hT chart (.inr d) = G ∧
    PenroseHalfOnLongEdge chart d (penroseLongEndpoints kite V side) ∧
    penroseDartHalfRegion chart d.val = penroseChildHalf kite V side ∧
    penroseHalfWing chart d = penroseChildTip kite V) ∧
  ∀ d : PenroseHalfIndex chart, penroseFinePieceGroup hT chart (.inr d) = G →
    ∃ side : Bool, PenroseHalfOnLongEdge chart d (penroseLongEndpoints kite V side) ∧
      penroseDartHalfRegion chart d.val = penroseChildHalf kite V side ∧
      penroseHalfWing chart d = penroseChildTip kite V

def penroseLongIndex (side : Bool) : Fin 4 := if side then 3 else 0

def penroseSideWing (side : Bool) : Fin 4 := if side then 3 else 1

def penroseFinePieceParent : PenroseFinePiece chart → T.Cell
  | .inl k => k.val
  | .inr d => d.val.1

def PenroseFinePieceLongSide (p : PenroseFinePiece chart) (side : Bool) : Prop :=
  match p with
  | .inl _ => True
  | .inr d => penroseShortEdgeWing d.val.2.val = penroseSideWing side

def PenroseShortIncidences (G : Quotient (penroseKiteGroups hT chart)) (V : Fin 4 → Plane) : Prop :=
  ∀ side : Bool, ∃ (p : PenroseFinePiece chart) (fineSide : Bool),
    penroseFinePieceGroup hT chart p = G ∧ PenroseFinePieceLongSide chart p fineSide ∧
    (T.tile (penroseFinePieceParent chart p)).polygon.edgeSet ℝ
      ((chart (penroseFinePieceParent chart p)).index (penroseLongIndex fineSide)) =
      segment ℝ (V (penroseSideWing side)) (V 2)

theorem penroseChart_long_side_eq {t : Tile} {short : ℝ} {mark : Plane → Bool}
    (K : PenroseTileChart t short mark) (side : Bool) :
    t.polygon.edgeSet ℝ (K.index (penroseLongIndex side)) =
      segment ℝ (K.affine (penroseVertex K.kite K.reflected 0))
        (K.affine (penroseVertex K.kite K.reflected (penroseSideWing side))) := by
  rw [K.edge_eq]
  cases side
  · rfl
  · exact segment_symm ℝ _ _

private theorem shortWing_matches_long (a : {a : Fin 4 // a = 1 ∨ a = 2}) :
    ∃ side : Bool, penroseShortEdgeWing a.val = penroseSideWing side := by
  rcases shortSide_one_or_two a with rfl | rfl
  · exact ⟨false, rfl⟩
  · exact ⟨true, rfl⟩

private noncomputable def attachedHalf (i : PenroseKiteIndex chart)
    (a : {a : Fin 4 // a = 1 ∨ a = 2})
    (hd : (chart (penroseShortSidePartner hT chart (i.val, a)).1).kite = false) : PenroseHalfIndex chart :=
  ⟨penroseShortSidePartner hT chart (i.val, a), hd⟩

private theorem attachedHalf_group (i : PenroseKiteIndex chart)
    (a : {a : Fin 4 // a = 1 ∨ a = 2})
    (hd : (chart (penroseShortSidePartner hT chart (i.val, a)).1).kite = false) :
    penroseFinePieceGroup hT chart (.inr (attachedHalf hT chart i a hd)) =
      penroseFinePieceGroup hT chart (.inl i) := by
  apply congrArg (Quotient.mk (penroseKiteGroups hT chart))
  apply Subtype.ext
  exact congrArg Prod.fst (penroseShortSidePartner_partner hT chart (i.val, a))

private theorem half_eq_attachedHalf (d : PenroseHalfIndex chart) (i : PenroseKiteIndex chart)
    (h : penroseFinePieceKite hT chart (.inr d) = i) :
    ∃ (a : {a : Fin 4 // a = 1 ∨ a = 2})
      (hd : (chart (penroseShortSidePartner hT chart (i.val, a)).1).kite = false),
      d = attachedHalf hT chart i a hd := by
  let s := penroseShortSidePartner hT chart d.val
  have hp : ((i.val, s.2) : PenroseShortSide T) = s := Prod.ext (congrArg Subtype.val h).symm rfl
  have he : penroseShortSidePartner hT chart (i.val, s.2) = d.val := by
    rw [hp, penroseShortSidePartner_partner]
  have hd : (chart (penroseShortSidePartner hT chart (i.val, s.2)).1).kite = false := by
    rw [he]
    exact d.property
  exact ⟨s.2, hd, Subtype.ext he.symm⟩

private theorem attachedHalf_geometry (i : PenroseKiteIndex chart)
    (a : {a : Fin 4 // a = 1 ∨ a = 2})
    (hd : (chart (penroseShortSidePartner hT chart (i.val, a)).1).kite = false) :
    let K := chart i.val
    let W := penroseVertex true K.reflected (penroseShortEdgeWing a.val)
    PenroseHalfOnLongEdge chart (attachedHalf hT chart i a hd)
      (K.affine (Real.goldenRatio • W), K.affine 0) ∧
    penroseDartHalfRegion chart (attachedHalf hT chart i a hd).val = convexHull ℝ
      ({K.affine (Real.goldenRatio • W), K.affine (penroseVertex true K.reflected 2), K.affine W} : Set Plane) ∧
    (K.affine W = AffineMap.lineMap (K.affine (Real.goldenRatio • W)) (K.affine 0) (1 / Real.goldenRatio ^ 2)) ∧
    penroseHalfWing chart (attachedHalf hT chart i a hd) = K.affine (penroseVertex true K.reflected 2) := by
  let K := chart i.val
  let W := penroseVertex true K.reflected (penroseShortEdgeWing a.val)
  let s := penroseShortSidePartner hT chart (i.val, a)
  let D := chart s.1
  obtain ⟨hne, he⟩ := penroseShortSidePartner_spec hT chart (i.val, a)
  obtain ⟨hregion, hP, hW, hC⟩ := penrose_half_dart_across_kite K D i.property hd hne.symm
    a.property s.2.property he
  have hline : K.affine W =
      AffineMap.lineMap (K.affine (Real.goldenRatio • W)) (K.affine 0) (1 / Real.goldenRatio ^ 2) := by
    change K.affine.toAffineMap W = AffineMap.lineMap (K.affine.toAffineMap (Real.goldenRatio • W))
      (K.affine.toAffineMap 0) (1 / Real.goldenRatio ^ 2)
    rw [← K.affine.toAffineMap.apply_lineMap, AffineMap.lineMap_apply_module, smul_zero, add_zero, smul_smul]
    have hφ := Real.goldenRatio_ne_zero
    have hc : (1 - 1 / Real.goldenRatio ^ 2) * Real.goldenRatio = 1 := by
      have he := Real.goldenRatio_sq
      generalize Real.goldenRatio = φ at hφ he ⊢
      field_simp
      linear_combination he
    rw [hc, one_smul]
  exact ⟨⟨hP, hW.trans hline⟩, hregion, hline, hC⟩

private theorem penroseKite_extendedWing_mark (i : PenroseKiteIndex chart)
    (a : {a : Fin 4 // a = 1 ∨ a = 2})
    (hd : (chart (penroseShortSidePartner hT chart (i.val, a)).1).kite = false) :
    mark ((chart i.val).affine (Real.goldenRatio •
      penroseVertex true (chart i.val).reflected (penroseShortEdgeWing a.val))) = false := by
  let s := penroseShortSidePartner hT chart (i.val, a)
  let K := chart i.val
  let D := chart s.1
  obtain ⟨hne, he⟩ := penroseShortSidePartner_spec hT chart (i.val, a)
  have h := (penrose_half_dart_across_kite K D i.property hd hne.symm
    a.property s.2.property he).2.1
  rw [← h]
  have hm := D.vertex_mark 0
  change D.kite = false at hd
  rw [hd] at hm
  exact hm

theorem penroseKiteContribution_eq_dilatedDart (i : PenroseKiteIndex chart)
    (hd : ∀ a : {a : Fin 4 // a = 1 ∨ a = 2},
      (chart (penroseShortSidePartner hT chart (i.val, a)).1).kite = false) :
    penroseKiteContribution hT chart i =
      penroseDilatedChart (chart i.val) '' penroseRegion false (chart i.val).reflected := by
  let K := chart i.val
  let s₁ := penroseShortSidePartner hT chart (i.val, shortSideOne)
  let s₂ := penroseShortSidePartner hT chart (i.val, shortSideTwo)
  have he : penroseKiteContribution hT chart i = (T.tile i.val).region ∪
      (penroseDartHalfRegion chart s₁ ∪ penroseDartHalfRegion chart s₂) := by
    ext p
    simp only [penroseKiteContribution, mem_union, mem_iUnion]
    constructor
    · rintro (hp | ⟨a, ha⟩)
      · exact Or.inl hp
      · obtain h | h := shortSide_one_or_two a.val
        · change p ∈ penroseDartHalfRegion chart (penroseShortSidePartner hT chart (i.val, a.val)) at ha
          rw [h] at ha
          exact Or.inr (Or.inl ha)
        · change p ∈ penroseDartHalfRegion chart (penroseShortSidePartner hT chart (i.val, a.val)) at ha
          rw [h] at ha
          exact Or.inr (Or.inr ha)
    · rintro (hp | hp | hp)
      · exact Or.inl hp
      · exact Or.inr ⟨⟨shortSideOne, hd shortSideOne⟩, hp⟩
      · exact Or.inr ⟨⟨shortSideTwo, hd shortSideTwo⟩, hp⟩
  have hmerge (a : {a : Fin 4 // a = 1 ∨ a = 2}) :
      K.affine '' penroseHalf true K.reflected (penroseShortEdgeWing a.val) ∪
        penroseDartHalfRegion chart (penroseShortSidePartner hT chart (i.val, a)) =
      penroseDilatedChart K '' penroseHalf false K.reflected (penroseShortEdgeWing a.val) := by
    let s := penroseShortSidePartner hT chart (i.val, a)
    obtain ⟨hne, hEdge⟩ := penroseShortSidePartner_spec hT chart (i.val, a)
    exact penrose_kiteHalf_union_dartHalf K (chart s.1) i.property (hd a)
      hne.symm a.property s.2.property hEdge
  rw [he, K.region_eq]
  change (K.affine '' penroseRegion K.kite K.reflected) ∪ _ = _
  have hk : K.kite = true := i.property
  rw [hk, penroseRegion_eq_halves true, image_union, penroseRegion_eq_halves false, image_union]
  have h₁ := hmerge shortSideOne
  have h₂ := hmerge shortSideTwo
  change K.affine '' penroseHalf true K.reflected 1 ∪ penroseDartHalfRegion chart s₁ =
    penroseDilatedChart K '' penroseHalf false K.reflected 1 at h₁
  change K.affine '' penroseHalf true K.reflected 3 ∪ penroseDartHalfRegion chart s₂ =
    penroseDilatedChart K '' penroseHalf false K.reflected 3 at h₂
  rw [← h₁, ← h₂]
  ac_rfl

private theorem sole_kite_shortSide_dart (i : PenroseKiteIndex chart)
    (hsolo : ∀ j, ¬ penroseKitesPaired hT chart i j) (a : {a : Fin 4 // a = 1 ∨ a = 2}) :
    (chart (penroseShortSidePartner hT chart (i.val, a)).1).kite = false := by
  let s := penroseShortSidePartner hT chart (i.val, a)
  change (chart s.1).kite = false
  cases h : (chart s.1).kite
  · rfl
  · exact (hsolo ⟨s.1, h⟩ ⟨a, rfl⟩).elim

private def shortSideForWing (side : Bool) : {a : Fin 4 // a = 1 ∨ a = 2} :=
  if side then shortSideTwo else shortSideOne

private theorem dilated_dart_tip {t : Tile} {short : ℝ} {mark : Plane → Bool}
    (K : PenroseTileChart t short mark) :
    penroseDilatedChart K (penroseVertex false K.reflected 2) =
      K.affine (penroseVertex true K.reflected 2) := by
  rw [penroseDilatedChart_apply]
  congr 1
  apply Prod.ext <;> simp [penroseAxis]

private theorem single_kite_bend_eq (i : PenroseKiteIndex chart)
    (hsolo : ∀ j, ¬ penroseKitesPaired hT chart i j) (side : Bool) :
    let K := chart i.val
    penroseBend false (penroseDilatedChart K ∘ penroseVertex false K.reflected) side =
      K.affine (penroseVertex true K.reflected (penroseSideWing side)) := by
  let K := chart i.val
  let a := shortSideForWing side
  have h := (attachedHalf_geometry hT chart i a (sole_kite_shortSide_dart hT chart i hsolo a)).2.2.1
  change K.affine (penroseVertex true K.reflected (penroseShortEdgeWing a.val)) =
    AffineMap.lineMap (K.affine (Real.goldenRatio • penroseVertex true K.reflected (penroseShortEdgeWing a.val)))
      (K.affine 0) (1 / Real.goldenRatio ^ 2) at h
  cases side <;>
    simp only [penroseBend, penroseLongEndpoints, penroseSideWing, Bool.false_eq_true, if_false, if_true,
      Function.comp_apply, penroseDilatedChart_apply, penroseVertex_zero, smul_zero] <;>
    exact h.symm

theorem penrose_single_kite_group_region (i : PenroseKiteIndex chart)
    (hsolo : ∀ j, ¬ penroseKitesPaired hT chart i j) :
    penroseGroupRegion hT chart (penroseFinePieceGroup hT chart (.inl i)) =
      penroseDilatedChart (chart i.val) '' penroseRegion false (chart i.val).reflected := by
  rw [← penroseKiteContribution_eq_dilatedDart hT chart i (sole_kite_shortSide_dart hT chart i hsolo),
    penroseGroupRegion_eq_iUnion_contributions]
  ext p
  simp only [mem_iUnion]
  constructor
  · rintro ⟨j, hj, hp⟩
    rcases (penrose_kites_in_same_group_iff hT chart i j).mp hj.symm with h | h
    · rwa [← h] at hp
    · exact (hsolo j h).elim
  · intro hp
    exact ⟨i, rfl, hp⟩

theorem penrose_single_kite_group_marks (i : PenroseKiteIndex chart)
    (hsolo : ∀ j, ¬ penroseKitesPaired hT chart i j) (w : Fin 4) :
    (!(mark (penroseDilatedChart (chart i.val) (penroseVertex false (chart i.val).reflected w)))) =
      penroseVertexMark false w := by
  let K := chart i.val
  have hk : K.kite = true := i.property
  have hmark (w : Fin 4) := K.vertex_mark w
  simp only [hk] at hmark
  have hwing (a : {a : Fin 4 // a = 1 ∨ a = 2}) :=
    penroseKite_extendedWing_mark hT chart i a (sole_kite_shortSide_dart hT chart i hsolo a)
  rw [penroseDilatedChart_apply]
  fin_cases w
  · change (!(mark (K.affine (Real.goldenRatio • penroseVertex false K.reflected 0)))) = false
    rw [penroseVertex_zero, smul_zero, ← penroseVertex_zero true K.reflected, hmark 0]
    rfl
  · change (!(mark (K.affine (Real.goldenRatio • penroseVertex true K.reflected 1)))) = true
    rw [show mark (K.affine (Real.goldenRatio • penroseVertex true K.reflected 1)) = false from hwing shortSideOne]
    rfl
  · change (!(mark (K.affine (Real.goldenRatio • penroseVertex false K.reflected 2)))) = false
    have he : Real.goldenRatio • penroseVertex false K.reflected 2 = penroseVertex true K.reflected 2 := by
      apply Prod.ext <;> simp [penroseAxis]
    rw [he, hmark 2]
    rfl
  · change (!(mark (K.affine (Real.goldenRatio • penroseVertex true K.reflected 3)))) = true
    rw [show mark (K.affine (Real.goldenRatio • penroseVertex true K.reflected 3)) = false from hwing shortSideTwo]
    rfl

theorem penrose_single_kite_group_long (i : PenroseKiteIndex chart)
    (hsolo : ∀ j, ¬ penroseKitesPaired hT chart i j) :
    PenroseLongIncidences hT chart (penroseFinePieceGroup hT chart (.inl i)) false
      (penroseDilatedChart (chart i.val) ∘ penroseVertex false (chart i.val).reflected) := by
  let K := chart i.val
  let V := penroseDilatedChart K ∘ penroseVertex false K.reflected
  let a := shortSideForWing
  let hd (side : Bool) := sole_kite_shortSide_dart hT chart i hsolo (a side)
  have halign (side : Bool) :
      PenroseHalfOnLongEdge chart (attachedHalf hT chart i (a side) (hd side))
        (penroseLongEndpoints false V side) ∧
      penroseDartHalfRegion chart (attachedHalf hT chart i (a side) (hd side)).val =
        penroseChildHalf false V side ∧
      penroseHalfWing chart (attachedHalf hT chart i (a side) (hd side)) = penroseChildTip false V := by
    have h := attachedHalf_geometry hT chart i (a side) (hd side)
    have h0 : V 0 = K.affine 0 := by
      simp only [V, Function.comp_apply, penroseDilatedChart_apply, penroseVertex_zero, smul_zero]
    have hw : V (if side then 3 else 1) = K.affine (Real.goldenRatio •
        penroseVertex true K.reflected (penroseShortEdgeWing (a side).val)) := by
      simp only [V, Function.comp_apply, penroseDilatedChart_apply]
      cases side <;> rfl
    refine ⟨?_, ?_, ?_⟩
    · unfold penroseLongEndpoints
      simp only [Bool.false_eq_true, if_false]
      rw [hw, h0]
      exact h.1
    · simp only [penroseChildHalf, penroseLongEndpoints, Bool.false_eq_true, if_false, penroseChildTip]
      rw [single_kite_bend_eq hT chart i hsolo side, hw]
      change _ = convexHull ℝ ({K.affine (Real.goldenRatio • penroseVertex true K.reflected
        (penroseShortEdgeWing (a side).val)), penroseDilatedChart K (penroseVertex false K.reflected 2),
        K.affine (penroseVertex true K.reflected (penroseSideWing side))} : Set Plane)
      rw [dilated_dart_tip]
      cases side <;> exact h.2.1
    · change penroseHalfWing chart (attachedHalf hT chart i (a side) (hd side)) =
        penroseDilatedChart K (penroseVertex false K.reflected 2)
      rw [dilated_dart_tip]
      exact h.2.2.2
  refine ⟨fun side => ⟨attachedHalf hT chart i (a side) (hd side), attachedHalf_group hT chart i _ _,
    (halign side).1, (halign side).2⟩, ?_⟩
  intro d hgroup
  have hrs : i = penroseFinePieceKite hT chart (.inr d) ∨
      penroseKitesPaired hT chart i (penroseFinePieceKite hT chart (.inr d)) := Quotient.exact hgroup.symm
  have hr : penroseFinePieceKite hT chart (.inr d) = i :=
    hrs.elim Eq.symm (fun h => (hsolo _ h).elim)
  obtain ⟨w, _, rfl⟩ := half_eq_attachedHalf hT chart d i hr
  rcases shortSide_one_or_two w with rfl | rfl
  · exact ⟨false, halign false⟩
  · exact ⟨true, halign true⟩

theorem penrose_single_kite_group_subdivision (i : PenroseKiteIndex chart)
    (hsolo : ∀ j, ¬ penroseKitesPaired hT chart i j) :
    PenroseKiteSubdivision hT chart (penroseFinePieceGroup hT chart (.inl i)) false
      (penroseDilatedChart (chart i.val) ∘ penroseVertex false (chart i.val).reflected) := by
  let K := chart i.val
  let V := penroseDilatedChart K ∘ penroseVertex false K.reflected
  have hchild (side : Bool) : penroseChildKite false V side = (T.tile i.val).region := by
    have h0 : V 0 = K.affine 0 := by
      simp only [V, Function.comp_apply, penroseDilatedChart_apply, penroseVertex_zero, smul_zero]
    have h2 : V 2 = K.affine (penroseVertex true K.reflected 2) := dilated_dart_tip K
    simp only [penroseChildKite, penroseChildTip, Bool.false_eq_true, if_false, h0, h2]
    rw [show penroseBend false V false = K.affine (penroseVertex true K.reflected 1) from
      single_kite_bend_eq hT chart i hsolo false,
      show penroseBend false V true = K.affine (penroseVertex true K.reflected 3) from
      single_kite_bend_eq hT chart i hsolo true]
    rw [K.region_eq, show K.kite = true from i.property, penroseRegion_eq_halves, image_union,
      penroseHalf_image, penroseHalf_image, penroseVertex_zero]
  ext R
  constructor
  · rintro ⟨j, hj, hr⟩
    have h : i = j := ((penrose_kites_in_same_group_iff hT chart i j).mp hj.symm).elim id
      (fun h => (hsolo _ h).elim)
    subst j
    exact ⟨false, (hchild false).trans hr⟩
  · rintro ⟨side, rfl⟩
    exact ⟨i, rfl, (hchild side).symm⟩

theorem penrose_single_kite_group_short (i : PenroseKiteIndex chart)
    (hsolo : ∀ j, ¬ penroseKitesPaired hT chart i j) :
    PenroseShortIncidences hT chart (penroseFinePieceGroup hT chart (.inl i))
      (penroseDilatedChart (chart i.val) ∘ penroseVertex false (chart i.val).reflected) := by
  intro side
  let a := if side then shortSideTwo else shortSideOne
  let K := chart i.val
  let u := penroseShortSidePartner hT chart (i.val, a)
  let D := chart u.1
  have hd : D.kite = false := sole_kite_shortSide_dart hT chart i hsolo a
  obtain ⟨hne, he⟩ := penroseShortSidePartner_spec hT chart (i.val, a)
  obtain ⟨_, hP, _, hC⟩ := penrose_half_dart_across_kite K D i.property hd hne.symm
    a.property u.2.property he
  obtain ⟨fineSide, hv⟩ := shortWing_matches_long u.2
  refine ⟨.inr (attachedHalf hT chart i a hd), fineSide, attachedHalf_group hT chart i a hd, hv, ?_⟩
  change (T.tile u.1).polygon.edgeSet ℝ (D.index (penroseLongIndex fineSide)) = _
  rw [penroseChart_long_side_eq, hd, ← hv, hP, hC]
  simp only [Function.comp_apply, penroseDilatedChart_apply]
  have ht : Real.goldenRatio • penroseVertex false K.reflected 2 = penroseVertex true K.reflected 2 := by
    apply Prod.ext <;> simp [penroseAxis]
  rw [ht]
  cases side <;> rfl

private theorem kiteWingOffset_eq_cube (b : Bool) : kiteWingOffset b = wingUnit b ^ 3 := by
  have ho := kite_wing_offset b 1 (Or.inl rfl)
  have hw := penroseWing_complex true b 1 (Or.inl rfl)
  change Complex.equivRealProd.symm (penroseVertex true b 1) =
    (Real.goldenRatio : ℂ) + kiteWingOffset b at ho
  change Complex.equivRealProd.symm (penroseVertex true b 1) =
    (Real.goldenRatio : ℂ) * wingUnit b at hw
  linear_combination hw - ho - wingUnit_cube b

private theorem wingUnit_fourth (b : Bool) : wingUnit b ^ 4 = wingUnit b - (Real.goldenRatio : ℂ) := by
  have hφ : (Real.goldenRatio : ℂ) ^ 2 = (Real.goldenRatio : ℂ) + 1 := by
    exact_mod_cast Real.goldenRatio_sq
  linear_combination wingUnit b * wingUnit_cube b +
    (Real.goldenRatio : ℂ) * wingUnit_sq b + wingUnit b * hφ

private theorem wingUnit_cube_sq (b : Bool) : (wingUnit b ^ 3) ^ 2 = -wingUnit b := by
  have hf : wingUnit b ^ 5 = -1 := by
    linear_combination wingUnit b * wingUnit_fourth b + wingUnit_sq b
  linear_combination wingUnit b * hf

private theorem wingUnit_mul_flip (b : Bool) : wingUnit b * wingUnit (!b) = 1 := by
  rw [wingUnit_flip]
  linear_combination -wingUnit_sq b

def otherShortSide (a : {a : Fin 4 // a = 1 ∨ a = 2}) : {a : Fin 4 // a = 1 ∨ a = 2} :=
  if a.val = 1 then shortSideTwo else shortSideOne

private theorem otherShortSide_ne (a : {a : Fin 4 // a = 1 ∨ a = 2}) : otherShortSide a ≠ a := by
  rcases shortSide_one_or_two a with rfl | rfl <;> decide

private theorem shortWing_flip (r : Bool) (a : {a : Fin 4 // a = 1 ∨ a = 2}) :
    kiteWingBelow r (penroseShortEdgeWing (otherShortSide a).val) =
      !kiteWingBelow r (penroseShortEdgeWing a.val) := by
  rcases shortSide_one_or_two a with rfl | rfl <;> cases r <;> decide

private theorem kite_half_complement (r : Bool) (a : {a : Fin 4 // a = 1 ∨ a = 2}) :
    penroseRegion true r = penroseHalf true r (penroseShortEdgeWing a.val) ∪
      penroseHalf true r (penroseShortEdgeWing (otherShortSide a).val) := by
  rcases shortSide_one_or_two a with rfl | rfl
  · exact penroseRegion_eq_halves _ _
  · exact (penroseRegion_eq_halves _ _).trans (union_comm _ _)

theorem penroseRegion_eq_shortSide_halves (kite r : Bool) (a : {a : Fin 4 // a = 1 ∨ a = 2}) :
    penroseRegion kite r = penroseHalf kite r (penroseShortEdgeWing a.val) ∪
      penroseHalf kite r (penroseShortEdgeWing (otherShortSide a).val) := by
  rcases shortSide_one_or_two a with rfl | rfl
  · exact penroseRegion_eq_halves _ _
  · exact (penroseRegion_eq_halves _ _).trans (union_comm _ _)

private theorem penrose_affine_scaled_wing {t : Tile} {short : ℝ} {mark : Plane → Bool}
    (K : PenroseTileChart t short mark) (w : Fin 4) (hw : w = 1 ∨ w = 3) :
    K.affine (Real.goldenRatio • penroseVertex true K.reflected w) =
      Complex.equivRealProd (K.center + K.scale * (Real.goldenRatio : ℂ)^2 *
        wingUnit (kiteWingBelow K.reflected w)) := by
  rw [← penroseDilatedChart_apply, penroseDilatedChart, cartesianSimilarity_apply,
    penroseWing_complex true K.reflected w hw]
  congr 1
  unfold wingBelow kiteWingBelow
  ring

private theorem kite_pair_other_side {i j : PenroseKiteIndex chart} {a : {a : Fin 4 // a = 1 ∨ a = 2}}
    (h : (penroseShortSidePartner hT chart (i.val, a)).1 = j.val) :
    (chart (penroseShortSidePartner hT chart (i.val, otherShortSide a)).1).kite = false := by
  obtain ⟨d, hd⟩ := kite_has_shortSidePartner_dart hT chart i.val i.property
  have hne : d ≠ a := by
    intro he
    rw [he, h, j.property] at hd
    contradiction
  have hc : ∀ a d : {a : Fin 4 // a = 1 ∨ a = 2}, d ≠ a → d = otherShortSide a := by decide
  rwa [hc a d hne] at hd

private theorem paired_half_eq_other {i j : PenroseKiteIndex chart} {a : {a : Fin 4 // a = 1 ∨ a = 2}}
    (h : (penroseShortSidePartner hT chart (i.val, a)).1 = j.val) (d : PenroseHalfIndex chart)
    (hd : penroseFinePieceKite hT chart (.inr d) = i) :
    d = attachedHalf hT chart i (otherShortSide a) (kite_pair_other_side hT chart h) := by
  obtain ⟨b, hb, hdb⟩ := half_eq_attachedHalf hT chart d i hd
  have hne : b ≠ a := by
    intro he
    rw [he, h, j.property] at hb
    contradiction
  have hc : ∀ a b : {a : Fin 4 // a = 1 ∨ a = 2}, b ≠ a → b = otherShortSide a := by decide
  obtain rfl : b = otherShortSide a := hc a b hne
  exact hdb

private theorem kite_pair_contribution {i j : PenroseKiteIndex chart} {a : {a : Fin 4 // a = 1 ∨ a = 2}}
    (h : (penroseShortSidePartner hT chart (i.val, a)).1 = j.val) :
    let K := chart i.val
    let B := K.affine (penroseVertex true K.reflected (penroseShortEdgeWing a.val))
    let C := K.affine (penroseVertex true K.reflected 2)
    let A := K.affine 0
    let P := K.affine (Real.goldenRatio •
      penroseVertex true K.reflected (penroseShortEdgeWing (otherShortSide a).val))
    penroseKiteContribution hT chart i = convexHull ℝ ({A, B, C} : Set Plane) ∪
      convexHull ℝ ({A, P, C} : Set Plane) := by
  let K := chart i.val
  let o := otherShortSide a
  let s := penroseShortSidePartner hT chart (i.val, o)
  have hd : (chart s.1).kite = false := kite_pair_other_side hT chart h
  have hc : penroseKiteContribution hT chart i = (T.tile i.val).region ∪ penroseDartHalfRegion chart s := by
    ext p
    simp only [penroseKiteContribution, mem_union, mem_iUnion]
    constructor
    · rintro (hp | ⟨t, ht⟩)
      · exact Or.inl hp
      · have hne : t.val ≠ a := by
          intro he
          have ht' := t.property
          rw [he, h, j.property] at ht'
          contradiction
        have hf : ∀ a d : {a : Fin 4 // a = 1 ∨ a = 2}, d ≠ a → d = otherShortSide a := by decide
        change p ∈ penroseDartHalfRegion chart (penroseShortSidePartner hT chart (i.val, t.val)) at ht
        rw [hf a t.val hne] at ht
        exact Or.inr ht
    · rintro (hp | hp)
      · exact Or.inl hp
      · exact Or.inr ⟨⟨o, hd⟩, hp⟩
  obtain ⟨hne, he⟩ := penroseShortSidePartner_spec hT chart (i.val, o)
  have hm := penrose_kiteHalf_union_dartHalf K (chart s.1) i.property hd hne.symm o.property s.2.property he
  have hk : K.kite = true := i.property
  dsimp only
  rw [hc, K.region_eq, hk, kite_half_complement K.reflected a, image_union, union_assoc]
  change K.affine '' penroseHalf true K.reflected (penroseShortEdgeWing a.val) ∪
    (K.affine '' penroseHalf true K.reflected (penroseShortEdgeWing o.val) ∪
      (chart s.1).affine '' penroseHalf false (chart s.1).reflected (penroseShortEdgeWing s.2.val)) = _
  rw [hm, penroseHalf_image, penroseHalf_image]
  have hw : penroseVertex false K.reflected (penroseShortEdgeWing o.val) =
      penroseVertex true K.reflected (penroseShortEdgeWing o.val) := by
    rcases penroseShortEdgeWing_cases o.val with he | he <;> rw [he] <;> rfl
  have htip : Real.goldenRatio • penroseVertex false K.reflected 2 = penroseVertex true K.reflected 2 := by
    apply Prod.ext <;> simp [penroseAxis]
  rw [hw]
  simp only [penroseDilatedChart_apply, penroseVertex_zero, smul_zero, htip]
  rfl

private theorem wingUnit_norm (b : Bool) : ‖wingUnit b‖ = 1 := by
  have hn : ‖penroseRotation‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [← Complex.normSq_eq_norm_sq, penroseRotation_normSq, one_pow]
  cases b
  · exact hn
  · have h : wingUnit true = starRingEnd ℂ penroseRotation := by
      apply Complex.ext
      · change Real.goldenRatio - Real.goldenRatio / 2 = _
        rw [Complex.conj_re]
        change Real.goldenRatio - Real.goldenRatio / 2 = Real.goldenRatio / 2
        ring
      · change (Real.goldenRatio : ℂ).im - penroseRotation.im = _
        rw [Complex.ofReal_im, zero_sub, Complex.conj_im]
    rw [h, Complex.norm_conj, hn]

private theorem pair_group_region_eq_union (i j : PenroseKiteIndex chart)
    (hpair : penroseKitesPaired hT chart i j) :
    penroseGroupRegion hT chart (penroseFinePieceGroup hT chart (.inl i)) =
      penroseKiteContribution hT chart i ∪ penroseKiteContribution hT chart j := by
  rw [penroseGroupRegion_eq_iUnion_contributions]
  ext p
  simp only [mem_iUnion, mem_union]
  constructor
  · rintro ⟨k, hk, hp⟩
    rcases (penrose_kites_in_same_group_iff hT chart i k).mp hk.symm with h | h
    · exact Or.inl (h.symm ▸ hp)
    · exact Or.inr (penroseKitesPaired_right_unique hT chart h hpair ▸ hp)
  · rintro (hp | hp)
    · exact ⟨i, rfl, hp⟩
    · exact ⟨j, ((penrose_kites_in_same_group_iff hT chart i j).mpr (Or.inr hpair)).symm, hp⟩

set_option maxHeartbeats 800000 in

theorem penrose_paired_kite_group_region (i j : PenroseKiteIndex chart)
    (hpair : penroseKitesPaired hT chart i j) :
    ∃ (c s : ℂ) (hs : s ≠ 0) (r : Bool), ‖s‖ = Real.goldenRatio * short ∧
      (penroseGroupRegion hT chart (penroseFinePieceGroup hT chart (.inl i)) =
        cartesianSimilarity c s hs '' penroseRegion true r) ∧
      (∀ w : Fin 4, (!(mark (cartesianSimilarity c s hs (penroseVertex true r w)))) = penroseVertexMark true w) ∧
      PenroseLongIncidences hT chart (penroseFinePieceGroup hT chart (.inl i)) true
        (cartesianSimilarity c s hs ∘ penroseVertex true r) ∧
      PenroseShortIncidences hT chart (penroseFinePieceGroup hT chart (.inl i))
        (cartesianSimilarity c s hs ∘ penroseVertex true r) ∧
      PenroseKiteSubdivision hT chart (penroseFinePieceGroup hT chart (.inl i)) true
        (cartesianSimilarity c s hs ∘ penroseVertex true r) := by
  obtain ⟨a, ha⟩ := hpair
  let u := penroseShortSidePartner hT chart (i.val, a)
  let b := u.2
  let K := chart i.val
  let L := chart j.val
  let w := penroseShortEdgeWing a.val
  let v := penroseShortEdgeWing b.val
  let x := kiteWingBelow K.reflected w
  let z := wingUnit x
  let d := wingUnit (!x)
  let g : ℂ := Real.goldenRatio
  have hu : u = ((j.val, b) : PenroseShortSide T) := Prod.ext ha rfl
  have hji : j.val ≠ i.val := by
    have h := (penroseShortSidePartner_spec hT chart (i.val, a)).1
    change u.1 ≠ i.val at h
    rwa [hu] at h
  have hrev : (penroseShortSidePartner hT chart (j.val, b)).1 = i.val := by
    rw [← hu]
    exact congrArg Prod.fst (penroseShortSidePartner_partner hT chart (i.val, a))
  have he := (penroseShortSidePartner_spec hT chart (i.val, a)).2
  change (T.tile i.val).polygon.edgeSet ℝ (K.index a.val) =
    (T.tile u.1).polygon.edgeSet ℝ ((chart u.1).index u.2.val) at he
  rw [hu] at he
  change (T.tile i.val).polygon.edgeSet ℝ (K.index a.val) =
    (T.tile j.val).polygon.edgeSet ℝ (L.index b.val) at he
  have hk : K.kite = true := i.property
  have hl : L.kite = true := j.property
  rw [K.edge_eq, L.edge_eq, hk, hl] at he
  have hmk (t : Fin 4) := K.vertex_mark t
  have hml (t : Fin 4) := L.vertex_mark t
  simp only [hk] at hmk
  simp only [hl] at hml
  obtain ⟨hC, hB⟩ := penrose_same_type_short_edge_align true K.reflected L.reflected K.affine L.affine
    a.val b.val a.property b.property mark hmk hml he
  obtain ⟨hs, hflip, _⟩ := kite_across_aligned_short_edge hji.symm K L hk hl
    (penroseShortEdgeWing_cases a.val) (penroseShortEdgeWing_cases b.val) hC hB
  change L.scale = K.scale * kiteWingOffset x ^ 2 at hs
  rw [kiteWingOffset_eq_cube, wingUnit_cube_sq, mul_neg] at hs
  change L.scale = -(K.scale * z) at hs
  have hCcomplex : K.center + K.scale * g = L.center + L.scale * g := by
    apply Complex.equivRealProd.injective
    exact hC
  have hCenter : L.center = K.center + K.scale * (g + g * z) := by
    rw [hs] at hCcomplex
    linear_combination -hCcomplex
  have hg : g ^ 2 = g + 1 := by dsimp only [g]; exact_mod_cast Real.goldenRatio_sq
  have hgd : d = g - z := wingUnit_flip x
  have hzs : z ^ 2 = g * z - 1 := wingUnit_sq x
  let A := K.affine 0
  let A' := L.affine 0
  let B := K.affine (penroseVertex true K.reflected w)
  let C := K.affine (penroseVertex true K.reflected 2)
  let p := K.center + K.scale * g ^ 2 * d
  let P := Complex.equivRealProd p
  let q := K.scale * g * z ^ 3
  have hzero : Complex.equivRealProd.symm (0 : Plane) = 0 := rfl
  have hApoint : A = Complex.equivRealProd K.center := by
    simp only [A, PenroseTileChart.affine, cartesianSimilarity_apply, hzero, mul_zero, add_zero]
  have hA'point : A' = Complex.equivRealProd L.center := by
    simp only [A', PenroseTileChart.affine, cartesianSimilarity_apply, hzero, mul_zero, add_zero]
  have hP₁ : K.affine (Real.goldenRatio • penroseVertex true K.reflected
      (penroseShortEdgeWing (otherShortSide a).val)) = P := by
    rw [penrose_affine_scaled_wing _ _ (penroseShortEdgeWing_cases _), shortWing_flip]
  have hP₂ : L.affine (Real.goldenRatio • penroseVertex true L.reflected
      (penroseShortEdgeWing (otherShortSide b).val)) = P := by
    rw [penrose_affine_scaled_wing _ _ (penroseShortEdgeWing_cases _), shortWing_flip, hflip, Bool.not_not]
    change Complex.equivRealProd (L.center + L.scale * g ^ 2 * z) = Complex.equivRealProd p
    congr 1
    dsimp only [p]
    rw [hCenter, hs, hgd]
    linear_combination -K.scale * g ^ 2 * hzs - K.scale * g * (1 + z) * hg
  have hq : q ≠ 0 := mul_ne_zero (mul_ne_zero K.scale_ne goldenRatio_coe_ne) (pow_ne_zero _ (wingUnit_ne x))
  let F := cartesianSimilarity p q hq
  have hAmap : F (penroseVertex true x 1) = A := by
    have hw : Complex.equivRealProd.symm (penroseVertex true x 1) = g * z :=
      penroseWing_complex true x 1 (Or.inl rfl)
    change cartesianSimilarity p q hq (penroseVertex true x 1) = _
    rw [cartesianSimilarity_apply, hw, hApoint]
    change Complex.equivRealProd (p + q * (g * z)) = Complex.equivRealProd K.center
    congr 1
    dsimp only [p, q]
    rw [hgd]
    linear_combination K.scale * g ^ 2 * wingUnit_fourth x
  have hA'map : F (penroseVertex true x 3) = A' := by
    have hw : Complex.equivRealProd.symm (penroseVertex true x 3) = g * d :=
      penroseWing_complex true x 3 (Or.inr rfl)
    change cartesianSimilarity p q hq (penroseVertex true x 3) = _
    rw [cartesianSimilarity_apply, hw, hA'point]
    change Complex.equivRealProd (p + q * (g * d)) = Complex.equivRealProd L.center
    congr 1
    dsimp only [p, q]
    rw [hCenter, hgd]
    have hzd : z * (g - z) = 1 := (hgd ▸ wingUnit_mul_flip x)
    linear_combination K.scale * g ^ 2 * z ^ 2 * hzd + K.scale * g ^ 2 * hzs +
      K.scale * g * (1 + z) * hg
  have hBpoint : B = Complex.equivRealProd (K.center + K.scale * (g * z)) := by
    change cartesianSimilarity K.center K.scale K.scale_ne (penroseVertex true K.reflected w) = _
    rw [cartesianSimilarity_apply, penroseWing_complex true K.reflected w (penroseShortEdgeWing_cases _)]
    rfl
  have hBmap : F (penroseVertex true x 2) = B := by
    rw [hBpoint]
    change Complex.equivRealProd (p + q * g) = _
    congr 1
    dsimp only [p, q]
    rw [hgd]
    linear_combination K.scale * g ^ 2 * wingUnit_cube x + K.scale * g * z * hg
  have hPmap : F (penroseVertex true x 0) = P := by
    change cartesianSimilarity p q hq 0 = _
    rw [cartesianSimilarity_apply, hzero, mul_zero, add_zero]
  let t : ℝ := 1 / Real.goldenRatio ^ 2
  have ht₀ : 0 < t := one_div_pos.mpr (sq_pos_of_pos Real.goldenRatio_pos)
  have ht₁ : t < 1 := by
    have hp : 1 < Real.goldenRatio ^ 2 := by linarith [Real.goldenRatio_sq, Real.one_lt_goldenRatio]
    exact (div_lt_iff₀ (zero_lt_one.trans hp)).2 (by simpa using hp)
  have hline : C = (1 - t) • B + t • P := by
    rw [hBpoint]
    change Complex.equivRealProdLm (K.center + K.scale * g) =
      (1 - t) • Complex.equivRealProdLm (K.center + K.scale * (g * z)) + t • Complex.equivRealProdLm p
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    rw [Complex.real_smul, Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]
    have ht : (t : ℂ) * g ^ 2 = 1 := by
      have htR : t * Real.goldenRatio ^ 2 = 1 :=
        one_div_mul_cancel (pow_ne_zero 2 Real.goldenRatio_ne_zero)
      dsimp only [g]
      exact_mod_cast htR
    dsimp only [p]
    rw [hgd]
    linear_combination -(t : ℂ) * K.scale * g * z * hg - K.scale * (g - g * z) * ht
  have hscale : ‖q‖ = Real.goldenRatio * short := by
    dsimp only [q, z, g]
    rw [norm_mul, norm_mul, norm_pow, wingUnit_norm, one_pow, mul_one, K.norm_scale,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.goldenRatio_pos, mul_comm]
  let V := F ∘ penroseVertex true x
  let W₁ := penroseVertex true K.reflected (penroseShortEdgeWing (otherShortSide a).val)
  let W₂ := penroseVertex true L.reflected (penroseShortEdgeWing (otherShortSide b).val)
  let d₁ := attachedHalf hT chart i (otherShortSide a) (kite_pair_other_side hT chart ha)
  let d₂ := attachedHalf hT chart j (otherShortSide b) (kite_pair_other_side hT chart hrev)
  have hgeom₁ := attachedHalf_geometry hT chart i (otherShortSide a) (kite_pair_other_side hT chart ha)
  have hgeom₂ := attachedHalf_geometry hT chart j (otherShortSide b) (kite_pair_other_side hT chart hrev)
  have hTip : penroseChildTip true V = C := by
    change AffineMap.lineMap (F (penroseVertex true x 2)) (F (penroseVertex true x 0)) t = C
    rw [hBmap, hPmap, AffineMap.lineMap_apply_module, ← hline]
  have hlongEnds₁ : penroseLongEndpoints true V false = (K.affine (Real.goldenRatio • W₁), A) := by
    change (F (penroseVertex true x 0), F (penroseVertex true x 1)) = _
    rw [hPmap, hAmap, ← hP₁]
  have hlongEnds₂ : penroseLongEndpoints true V true = (L.affine (Real.goldenRatio • W₂), A') := by
    change (F (penroseVertex true x 0), F (penroseVertex true x 3)) = _
    rw [hPmap, hA'map, ← hP₂]
  have hbend₁ : penroseBend true V false = K.affine W₁ := by
    unfold penroseBend
    rw [hlongEnds₁]
    exact hgeom₁.2.2.1.symm
  have hbend₂ : penroseBend true V true = L.affine W₂ := by
    unfold penroseBend
    rw [hlongEnds₂]
    exact hgeom₂.2.2.1.symm
  have halign₁ : PenroseHalfOnLongEdge chart d₁ (penroseLongEndpoints true V false) ∧
      penroseDartHalfRegion chart d₁.val = penroseChildHalf true V false ∧
      penroseHalfWing chart d₁ = penroseChildTip true V := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hlongEnds₁]
      exact hgeom₁.1
    · rw [penroseChildHalf, hlongEnds₁, hTip, hbend₁]
      exact hgeom₁.2.1
    · rw [hTip]
      exact hgeom₁.2.2.2
  have halign₂ : PenroseHalfOnLongEdge chart d₂ (penroseLongEndpoints true V true) ∧
      penroseDartHalfRegion chart d₂.val = penroseChildHalf true V true ∧
      penroseHalfWing chart d₂ = penroseChildTip true V := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hlongEnds₂]
      exact hgeom₂.1
    · rw [penroseChildHalf, hlongEnds₂, hTip, hbend₂]
      change _ = convexHull ℝ ({L.affine (Real.goldenRatio • W₂),
        K.affine (penroseVertex true K.reflected 2), L.affine W₂} : Set Plane)
      rw [hC]
      exact hgeom₂.2.1
    · rw [hTip]
      exact hgeom₂.2.2.2.trans hC.symm
  have hlong : PenroseLongIncidences hT chart (penroseFinePieceGroup hT chart (.inl i)) true
      (F ∘ penroseVertex true x) := by
    constructor
    · intro side
      cases side
      · exact ⟨_, attachedHalf_group hT chart i _ _, halign₁.1, halign₁.2⟩
      · exact ⟨_, (attachedHalf_group hT chart j _ _).trans
          ((penrose_kites_in_same_group_iff hT chart i j).mpr (Or.inr ⟨a, ha⟩)).symm, halign₂.1, halign₂.2⟩
    · intro d hgroup
      have hrs : i = penroseFinePieceKite hT chart (.inr d) ∨
          penroseKitesPaired hT chart i (penroseFinePieceKite hT chart (.inr d)) := Quotient.exact hgroup.symm
      rcases hrs with h | h
      · rw [paired_half_eq_other hT chart ha d h.symm]
        exact ⟨false, halign₁⟩
      · have hj' := penroseKitesPaired_right_unique hT chart h ⟨a, ha⟩
        rw [paired_half_eq_other hT chart hrev d hj']
        exact ⟨true, halign₂⟩
  have hshort : PenroseShortIncidences hT chart (penroseFinePieceGroup hT chart (.inl i))
      (F ∘ penroseVertex true x) := by
    intro side
    cases side
    · obtain ⟨fineSide, hw⟩ := shortWing_matches_long a
      refine ⟨.inl i, fineSide, rfl, trivial, ?_⟩
      change (T.tile i.val).polygon.edgeSet ℝ (K.index (penroseLongIndex fineSide)) =
        segment ℝ (F (penroseVertex true x 1)) (F (penroseVertex true x 2))
      rw [penroseChart_long_side_eq, hk, ← hw, hAmap, hBmap]
      rfl
    · obtain ⟨fineSide, hv⟩ := shortWing_matches_long b
      refine ⟨.inl j, fineSide, ((penrose_kites_in_same_group_iff hT chart i j).mpr (Or.inr ⟨a, ha⟩)).symm,
        trivial, ?_⟩
      change (T.tile j.val).polygon.edgeSet ℝ (L.index (penroseLongIndex fineSide)) =
        segment ℝ (F (penroseVertex true x 3)) (F (penroseVertex true x 2))
      rw [penroseChart_long_side_eq, hl, ← hv, hA'map, hBmap, ← hB]
      rfl
  have hsubdiv : PenroseKiteSubdivision hT chart (penroseFinePieceGroup hT chart (.inl i)) true V := by
    have hchild₁ : penroseChildKite true V false = (T.tile i.val).region := by
      unfold penroseChildKite
      simp only [if_true, Bool.false_eq_true, if_false, hTip, hbend₁]
      change convexHull ℝ ({F (penroseVertex true x 1), F (penroseVertex true x 2), C} : Set Plane) ∪
        convexHull ℝ ({F (penroseVertex true x 1), K.affine W₁, C} : Set Plane) = _
      rw [hAmap, hBmap, K.region_eq, hk, penroseRegion_eq_shortSide_halves true K.reflected a,
        image_union, penroseHalf_image, penroseHalf_image, penroseVertex_zero]
    have hchild₂ : penroseChildKite true V true = (T.tile j.val).region := by
      have hB' : B = L.affine (penroseVertex true L.reflected v) := hB
      have hC' : C = L.affine (penroseVertex true L.reflected 2) := hC
      unfold penroseChildKite
      simp only [if_true, hTip, hbend₂]
      change convexHull ℝ ({F (penroseVertex true x 3), F (penroseVertex true x 2), C} : Set Plane) ∪
        convexHull ℝ ({F (penroseVertex true x 3), L.affine W₂, C} : Set Plane) = _
      rw [hA'map, hBmap, hB', hC', L.region_eq, hl, penroseRegion_eq_shortSide_halves true L.reflected b,
        image_union, penroseHalf_image, penroseHalf_image, penroseVertex_zero]
    ext R
    constructor
    · rintro ⟨k, hk, hr⟩
      rcases (penrose_kites_in_same_group_iff hT chart i k).mp hk.symm with h | h
      · subst k
        exact ⟨false, hchild₁.trans hr⟩
      · have hkj := penroseKitesPaired_right_unique hT chart h ⟨a, ha⟩
        subst k
        exact ⟨true, hchild₂.trans hr⟩
    · rintro ⟨side, rfl⟩
      cases side
      · exact ⟨i, rfl, hchild₁.symm⟩
      · exact ⟨j, ((penrose_kites_in_same_group_iff hT chart i j).mpr (Or.inr ⟨a, ha⟩)).symm,
          hchild₂.symm⟩
  refine ⟨p, q, hq, x, hscale, ?_, ?_, hlong, hshort, hsubdiv⟩
  swap
  · have hPmark := penroseKite_extendedWing_mark hT chart i (otherShortSide a)
        (kite_pair_other_side hT chart ha)
    change mark (K.affine (Real.goldenRatio • penroseVertex true K.reflected
      (penroseShortEdgeWing (otherShortSide a).val))) = false at hPmark
    rw [hP₁] at hPmark
    intro k
    fin_cases k
    · change (!(mark (F (penroseVertex true x 0)))) = true
      rw [hPmap, hPmark]; rfl
    · change (!(mark (F (penroseVertex true x 1)))) = false
      rw [hAmap, show A = K.affine (penroseVertex true K.reflected 0) from rfl, hmk 0]; rfl
    · change (!(mark (F (penroseVertex true x 2)))) = true
      rw [hBmap]
      have hbmark : mark B = false := by
        change mark (K.affine (penroseVertex true K.reflected w)) = false
        rw [hmk w]
        rcases penroseShortEdgeWing_cases a.val with h | h
        · change w = 1 at h; rw [h]; rfl
        · change w = 3 at h; rw [h]; rfl
      rw [hbmark]; rfl
    · change (!(mark (F (penroseVertex true x 3)))) = false
      rw [hA'map, show A' = L.affine (penroseVertex true L.reflected 0) from rfl, hml 0]; rfl
  rw [pair_group_region_eq_union hT chart i j ⟨a, ha⟩,
    kite_pair_contribution hT chart ha, kite_pair_contribution hT chart hrev]
  change (convexHull ℝ ({A, B, C} : Set Plane) ∪ convexHull ℝ
    ({A, K.affine (Real.goldenRatio • penroseVertex true K.reflected
      (penroseShortEdgeWing (otherShortSide a).val)), C} : Set Plane)) ∪ _ = _
  rw [hP₁, hP₂, ← hB, ← hC]
  change (convexHull ℝ ({A, B, C} : Set Plane) ∪ convexHull ℝ ({A, P, C} : Set Plane)) ∪
    (convexHull ℝ ({A', B, C} : Set Plane) ∪ convexHull ℝ ({A', P, C} : Set Plane)) =
      F '' penroseRegion true x
  rw [penroseRegion_eq_halves, image_union, penroseHalf_image, penroseHalf_image,
    hAmap, hA'map, hBmap, hPmap]
  have assemble (Q : Plane) : convexHull ℝ ({Q, B, C} : Set Plane) ∪
      convexHull ℝ ({Q, P, C} : Set Plane) = convexHull ℝ ({P, Q, B} : Set Plane) := by
    have hswap : ({Q, P, C} : Set Plane) = {Q, C, P} := by
      ext r
      simp only [mem_insert_iff, mem_singleton_iff]
      tauto
    rw [hswap, ← triangle_insert_cycle Q B P]
    simpa only [← hline] using (convexHull_triangle_split B P Q ht₀ ht₁).symm
  rw [assemble, assemble]

theorem penrose_group_region_chart (G : Quotient (penroseKiteGroups hT chart)) :
    ∃ (kite reflected : Bool) (c s : ℂ) (hs : s ≠ 0),
      ‖s‖ = Real.goldenRatio * short ∧
      penroseGroupRegion hT chart G = cartesianSimilarity c s hs '' penroseRegion kite reflected ∧
      (∀ w : Fin 4, (!(mark (cartesianSimilarity c s hs (penroseVertex kite reflected w)))) =
        penroseVertexMark kite w) ∧
      PenroseLongIncidences hT chart G kite (cartesianSimilarity c s hs ∘ penroseVertex kite reflected) ∧
      PenroseShortIncidences hT chart G (cartesianSimilarity c s hs ∘ penroseVertex kite reflected) ∧
      PenroseKiteSubdivision hT chart G kite (cartesianSimilarity c s hs ∘ penroseVertex kite reflected) := by
  obtain ⟨i, hi⟩ := Quotient.exists_rep G
  have hG : penroseFinePieceGroup hT chart (.inl i) = G := hi
  rw [← hG]
  by_cases hpair : ∃ j, penroseKitesPaired hT chart i j
  · obtain ⟨j, hj⟩ := hpair
    obtain ⟨c, s, hs, r, hscale, hreg, hm, hlong, hshort, hsubdiv⟩ := penrose_paired_kite_group_region hT chart i j hj
    exact ⟨true, r, c, s, hs, hscale, hreg, hm, hlong, hshort, hsubdiv⟩
  · push Not at hpair
    let K := chart i.val
    refine ⟨false, K.reflected, K.center, K.scale * (Real.goldenRatio : ℂ),
      mul_ne_zero K.scale_ne goldenRatio_coe_ne, ?_, penrose_single_kite_group_region hT chart i hpair,
      penrose_single_kite_group_marks hT chart i hpair, penrose_single_kite_group_long hT chart i hpair,
      penrose_single_kite_group_short hT chart i hpair, penrose_single_kite_group_subdivision hT chart i hpair⟩
    rw [norm_mul, K.norm_scale, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.goldenRatio_pos, mul_comm]

end MO407222
end MO407222_PenroseAssembly
section MO407222_PenroseCoarseRegions

open Set OMA.S_mo_407222

namespace MO407222

variable {T : PlaneTiling} {short : ℝ} {mark : Plane → Bool}
variable (chart : ∀ i : T.Cell, PenroseTileChart (T.tile i) short mark)

private def penroseFinePieceCode : PenroseFinePiece chart → T.Cell × Option (Fin 4)
  | .inl i => (i.val, none)
  | .inr d => (d.val.1, some d.val.2.val)

private theorem penroseFinePieceCode_injective : Function.Injective (penroseFinePieceCode chart) := by
  rintro (i | s) (j | t) h
  · exact congrArg Sum.inl (Subtype.ext (congrArg Prod.fst h))
  · have hn : (none : Option (Fin 4)) = some t.val.2.val := congrArg Prod.snd h
    contradiction
  · have hn : some s.val.2.val = (none : Option (Fin 4)) := congrArg Prod.snd h
    contradiction
  · have hc : s.val.1 = t.val.1 := congrArg (fun x : T.Cell × Option (Fin 4) => x.1) h
    have hs : some s.val.2.val = some t.val.2.val := congrArg (fun x : T.Cell × Option (Fin 4) => x.2) h
    exact congrArg Sum.inr (Subtype.ext (Prod.ext hc (Subtype.ext (Option.some.inj hs))))

theorem penroseFinePieceRegion_subset_tile (p : PenroseFinePiece chart) :
    penroseFinePieceRegion chart p ⊆ (T.tile (penroseFinePieceCode chart p).1).region := by
  cases p with
  | inl i => exact Subset.rfl
  | inr s =>
    let K := chart s.val.1
    change K.affine '' penroseHalf false K.reflected (penroseShortEdgeWing s.val.2.val) ⊆
      (T.tile s.val.1).region
    rw [K.region_eq, show K.kite = false from s.property]
    exact image_mono (penroseHalf_subset_region false K.reflected (penroseShortEdgeWing_cases _))

theorem penroseFinePieceRegion_cover : (⋃ p : PenroseFinePiece chart, penroseFinePieceRegion chart p) = univ := by
  refine eq_univ_of_forall fun x => ?_
  have hx : x ∈ ⋃ i : T.Cell, (T.tile i).region := by rw [T.covers]; trivial
  obtain ⟨i, hx⟩ := mem_iUnion.mp hx
  let K := chart i
  cases hk : K.kite
  · rw [K.region_eq, hk, penroseRegion_eq_halves, image_union] at hx
    rcases hx with hx | hx
    · exact mem_iUnion.mpr ⟨.inr ⟨(i, ⟨1, Or.inl rfl⟩), hk⟩, hx⟩
    · exact mem_iUnion.mpr ⟨.inr ⟨(i, ⟨2, Or.inr rfl⟩), hk⟩, hx⟩
  · exact mem_iUnion.mpr ⟨.inl ⟨i, hk⟩, hx⟩

theorem penroseFinePieceRegion_isClosed (p : PenroseFinePiece chart) :
    IsClosed (penroseFinePieceRegion chart p) := by
  cases p with
  | inl i => exact (region_isCompact T i.val).isClosed
  | inr s =>
    let K := chart s.val.1
    let E := K.affine.toContinuousAffineEquiv.toHomeomorph
    change IsClosed (E '' penroseHalf false K.reflected (penroseShortEdgeWing s.val.2.val))
    apply E.isClosedMap
    unfold penroseHalf
    apply Set.Finite.isClosed_convexHull
    simp

private theorem penroseHalf_opposite_disjoint (r : Bool) :
    Disjoint (_root_.interior (penroseHalf false r 1)) (_root_.interior (penroseHalf false r 3)) := by
  have hY := penroseWingY_pos.le
  have lup : IsLinearMap ℝ (fun p : Plane => p.2) := (LinearMap.snd ℝ ℝ ℝ).isLinear
  have hsplit : (penroseHalf false r 1 ⊆ {p : Plane | 0 ≤ p.2} ∧
      penroseHalf false r 3 ⊆ {p : Plane | p.2 ≤ 0}) ∨
      (penroseHalf false r 1 ⊆ {p : Plane | p.2 ≤ 0} ∧
      penroseHalf false r 3 ⊆ {p : Plane | 0 ≤ p.2}) := by
    cases r
    · left
      constructor
      · apply convexHull_min _ (convex_halfSpace_ge lup 0)
        simp [insert_subset_iff, singleton_subset_iff, hY]
      · apply convexHull_min _ (convex_halfSpace_le lup 0)
        simp [insert_subset_iff, singleton_subset_iff, hY]
    · right
      constructor
      · apply convexHull_min _ (convex_halfSpace_le lup 0)
        simp [insert_subset_iff, singleton_subset_iff, hY]
      · apply convexHull_min _ (convex_halfSpace_ge lup 0)
        simp [insert_subset_iff, singleton_subset_iff, hY]
  rw [disjoint_iff_inter_eq_empty, ← not_nonempty_iff_eq_empty]
  intro hne
  have hd : Dense {p : Plane | p.2 ≠ 0} := by
    have h0 : (0 : Plane) ≠ (1, 0) := by intro h; have h' := congrArg Prod.fst h; norm_num at h'
    simpa [segmentLine_apply] using dense_off_segmentLine h0
  obtain ⟨p, hpy, hp⟩ := hd.exists_mem_open (isOpen_interior.inter isOpen_interior) hne
  apply hpy
  rcases hsplit with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact le_antisymm (h₂ (interior_subset hp.2)) (h₁ (interior_subset hp.1))
  · exact le_antisymm (h₁ (interior_subset hp.1)) (h₂ (interior_subset hp.2))

private theorem penroseDartHalves_disjoint {i : T.Cell} {a b : {a : Fin 4 // a = 1 ∨ a = 2}}
    (hne : a ≠ b) : Disjoint (_root_.interior (penroseDartHalfRegion chart (i, a)))
      (_root_.interior (penroseDartHalfRegion chart (i, b))) := by
  let F := (chart i).affine.toContinuousAffineEquiv.toHomeomorph
  change Disjoint (_root_.interior (F '' penroseHalf false _ (penroseShortEdgeWing a.val)))
    (_root_.interior (F '' penroseHalf false _ (penroseShortEdgeWing b.val)))
  rw [← F.image_interior, ← F.image_interior, disjoint_image_iff F.injective]
  have hcases : (a.val = 1 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 1) := by
    rcases a.property with ha | ha <;> rcases b.property with hb | hb
    · exact (hne (Subtype.ext (ha.trans hb.symm))).elim
    · exact Or.inl ⟨ha, hb⟩
    · exact Or.inr ⟨ha, hb⟩
    · exact (hne (Subtype.ext (ha.trans hb.symm))).elim
  rcases hcases with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rw [ha, hb]
  · exact penroseHalf_opposite_disjoint _
  · exact (penroseHalf_opposite_disjoint _).symm

theorem penroseFinePiece_eq_of_mem_interiors {p q : PenroseFinePiece chart} {x : Plane}
    (hp : x ∈ _root_.interior (penroseFinePieceRegion chart p))
    (hq : x ∈ _root_.interior (penroseFinePieceRegion chart q)) : p = q := by
  have hc := tile_eq_of_mem_interior_mem (interior_mono (penroseFinePieceRegion_subset_tile chart p) hp)
    (penroseFinePieceRegion_subset_tile chart q (interior_subset hq))
  cases p with
  | inl i =>
    cases q with
    | inl j => exact congrArg Sum.inl (Subtype.ext hc)
    | inr d =>
      change i.val = d.val.1 at hc
      have h := i.property
      rw [hc, d.property] at h
      contradiction
  | inr d =>
    cases q with
    | inl i =>
      change d.val.1 = i.val at hc
      have h := d.property
      rw [hc, i.property] at h
      contradiction
    | inr e =>
      obtain ⟨⟨i, a⟩, hi⟩ := d
      obtain ⟨⟨j, b⟩, hj⟩ := e
      change i = j at hc
      subst j
      by_cases h : a = b
      · subst b
        rfl
      · exact (disjoint_left.mp (penroseDartHalves_disjoint chart h) hp hq).elim

theorem penrose_cell_countable (T : PlaneTiling) : Countable T.Cell := by
  rw [← Set.countable_univ_iff]
  apply (Set.countable_iUnion (fun r : ℕ => (T.finiteWindows r).countable)).mono
  intro i _
  obtain ⟨x, hx⟩ := tile_region_nonempty (T.tile i)
  obtain ⟨r, hr⟩ := exists_nat_ge (dist x 0)
  exact mem_iUnion.mpr ⟨r, ⟨x, hx, (mem_windowBox_dist x r).2 hr⟩⟩

variable (hT : T.edgeToEdge)

theorem penroseGroupRegion_cover :
    (⋃ g : Quotient (penroseKiteGroups hT chart), penroseGroupRegion hT chart g) = univ := by
  refine eq_univ_of_forall fun x => ?_
  have hx : x ∈ ⋃ p : PenroseFinePiece chart, penroseFinePieceRegion chart p := by
    rw [penroseFinePieceRegion_cover]; trivial
  obtain ⟨p, hp⟩ := mem_iUnion.mp hx
  exact mem_iUnion.mpr ⟨_, mem_iUnion.mpr ⟨⟨p, rfl⟩, hp⟩⟩

theorem penroseGroupRegion_disjointInteriors : Pairwise fun g k : Quotient (penroseKiteGroups hT chart) =>
    Disjoint (_root_.interior (penroseGroupRegion hT chart g))
      (_root_.interior (penroseGroupRegion hT chart k)) := by
  let _ : Countable T.Cell := penrose_cell_countable T
  let _ : Countable (PenroseFinePiece chart) := (penroseFinePieceCode_injective chart).countable
  have hd : Dense (⋂ p : PenroseFinePiece chart, (frontier (penroseFinePieceRegion chart p))ᶜ) := by
    apply dense_iInter_of_isOpen (fun _ => isClosed_frontier.isOpen_compl)
    intro p
    rw [dense_iff_closure_eq, closure_compl, interior_frontier (penroseFinePieceRegion_isClosed chart p), compl_empty]
  intro g k hgk
  rw [disjoint_iff_inter_eq_empty, ← not_nonempty_iff_eq_empty]
  intro hne
  obtain ⟨x, hxf, hx⟩ := hd.exists_mem_open (isOpen_interior.inter isOpen_interior) hne
  have hxm := interior_subset hx.1
  have hxn := interior_subset hx.2
  obtain ⟨⟨p, hp⟩, hxp⟩ := mem_iUnion.mp hxm
  obtain ⟨⟨q, hq⟩, hxq⟩ := mem_iUnion.mp hxn
  have he := penroseFinePiece_eq_of_mem_interiors chart
    (mem_interior_of_mem_of_not_frontier hxp ((mem_iInter.mp hxf) p))
    (mem_interior_of_mem_of_not_frontier hxq ((mem_iInter.mp hxf) q))
  change p = q at he
  rw [he] at hp
  exact hgk (hp.symm.trans hq)

theorem penroseGroupRegion_finiteWindows (r : ℕ) :
    {g : Quotient (penroseKiteGroups hT chart) | (penroseGroupRegion hT chart g ∩ windowBox r).Nonempty}.Finite := by
  have h : {p : PenroseFinePiece chart | (penroseFinePieceRegion chart p ∩ windowBox r).Nonempty}.Finite := by
    apply ((T.finiteWindows r).prod (Set.finite_univ (α := Option (Fin 4)))).preimage
      (penroseFinePieceCode_injective chart).injOn |>.subset
    rintro p ⟨x, hx, hxw⟩
    exact ⟨⟨x, penroseFinePieceRegion_subset_tile chart p hx, hxw⟩, mem_univ _⟩
  apply (h.image (penroseFinePieceGroup hT chart)).subset
  rintro g ⟨x, hx, hxw⟩
  obtain ⟨⟨p, hp⟩, hxp⟩ := mem_iUnion.mp hx
  exact ⟨p, ⟨x, hxp, hxw⟩, hp⟩

end MO407222
end MO407222_PenroseCoarseRegions
section MO407222_PenroseCoarseTiling

open Set OMA.S_mo_407222

namespace MO407222

private theorem affine_triple_not_collinear (F : Plane ≃ᵃ[ℝ] Plane) {p q r : Plane}
    (h : ¬ Collinear ℝ ({p, q, r} : Set Plane)) : ¬ Collinear ℝ ({F p, F q, F r} : Set Plane) := by
  rw [← affineIndependent_iff_not_collinear_set]
  have hp : ![F p, F q, F r] = F ∘ ![p, q, r] := by
    funext j
    fin_cases j <;> rfl
  rw [hp]
  exact F.affineIndependent_iff.mpr (affineIndependent_iff_not_collinear_set.mpr h)

noncomputable def penroseTileIn (kite reflected : Bool) (F : Plane ≃ᵃ[ℝ] Plane) : Tile where
  sideCount := 4
  atLeastThree := by decide
  polygon := ⟨F ∘ penroseVertex kite reflected⟩
  distinctCorners := F.injective.comp (penroseVertex_injective kite reflected)
  genuineCorners := by
    intro i
    exact affine_triple_not_collinear F (penroseVertex_genuineCorners kite reflected i)
  region := F '' penroseRegion kite reflected
  closedDisk := by
    let H := F.toContinuousAffineEquiv.toHomeomorph
    obtain ⟨D⟩ := penroseRegion_closedDisk kite reflected
    exact ⟨(H.image _).symm.trans D⟩
  regularRegion := by
    let H := F.toContinuousAffineEquiv.toHomeomorph
    change closure (_root_.interior (H '' penroseRegion kite reflected)) = _
    rw [← H.image_interior, ← H.image_closure, penroseRegion_regularClosed]
    rfl
  boundaryEq := by
    let H := F.toContinuousAffineEquiv.toHomeomorph
    change frontier (H '' penroseRegion kite reflected) = _
    rw [← H.image_frontier, penroseRegion_boundary, Polygon.boundary, Polygon.boundary, image_iUnion]
    apply iUnion_congr
    intro i
    rw [Polygon.edgeSet, Polygon.edgeSet, affineSegment_eq_segment, affineSegment_eq_segment]
    change F.toAffineMap '' segment ℝ (penroseVertex kite reflected i)
      (penroseVertex kite reflected (finRotate 4 i)) = _
    rw [image_segment]
    rfl

theorem planeDistSq_similarity (c s : ℂ) (hs : s ≠ 0) (a b : Plane) :
    planeDistSq (cartesianSimilarity c s hs a) (cartesianSimilarity c s hs b) = ‖s‖ ^ 2 * planeDistSq a b := by
  rw [← normSq_cartesian_sub, ← normSq_cartesian_sub]
  simp only [cartesianSimilarity_apply, Equiv.symm_apply_apply]
  rw [show c + s * Complex.equivRealProd.symm a - (c + s * Complex.equivRealProd.symm b) =
      s * (Complex.equivRealProd.symm a - Complex.equivRealProd.symm b) by ring,
    map_mul, Complex.normSq_eq_norm_sq s]

private theorem penrose_edge_distSq (k r : Bool) (i : Fin 4) :
    planeDistSq (penroseVertex k r i) (penroseVertex k r (i + 1)) = penroseEdgeLength i ^ 2 := by
  rw [show ∀ a b : Plane, planeDistSq a b = planeDistSq b a from fun a b => by unfold planeDistSq; ring,
    ← normSq_cartesian_sub, penroseEdge_vector, map_mul, map_pow, penroseRotation_normSq, one_pow, mul_one,
    Complex.normSq_ofReal]
  rw [pow_two]

theorem penroseTileIn_marked (kite reflected : Bool) (c s : ℂ) (hs : s ≠ 0) (mark : Plane → Bool)
    (hm : ∀ i : Fin 4, mark (cartesianSimilarity c s hs (penroseVertex kite reflected i)) =
      penroseVertexMark kite i) :
    IsMarkedPenroseTile (penroseTileIn kite reflected (cartesianSimilarity c s hs)) ‖s‖ mark := by
  let F := cartesianSimilarity c s hs
  let V := penroseVertex kite reflected
  have hedge (i : Fin 4) : planeDistSq (F (V i)) (F (V (i + 1))) = (penroseEdgeLength i * ‖s‖) ^ 2 := by
    rw [planeDistSq_similarity, penrose_edge_distSq, mul_pow, mul_comm]
  have hdiag : planeDistSq (F (V 0)) (F (V 2)) =
      (if kite then Real.goldenRatio * ‖s‖ else ‖s‖) ^ 2 := by
    rw [planeDistSq_similarity]
    have haxis : planeDistSq (V 0) (V 2) = penroseAxis kite ^ 2 := by
      simp [V, planeDistSq]
    rw [haxis]
    cases kite <;> simp [penroseAxis, mul_pow, mul_comm]
  refine ⟨rfl, (0 : Fin 4), kite, ?_⟩
  change planeDistSq (F (V 0)) (F (V 1)) = (Real.goldenRatio * ‖s‖)^2 ∧
    planeDistSq (F (V 1)) (F (V 2)) = ‖s‖^2 ∧ planeDistSq (F (V 2)) (F (V 3)) = ‖s‖^2 ∧
    planeDistSq (F (V 3)) (F (V 0)) = (Real.goldenRatio * ‖s‖)^2 ∧
    planeDistSq (F (V 0)) (F (V 2)) = (if kite then Real.goldenRatio * ‖s‖ else ‖s‖)^2 ∧
    mark (F (V 0)) = kite ∧ mark (F (V 1)) = !kite ∧ mark (F (V 2)) = kite ∧ mark (F (V 3)) = !kite
  exact ⟨by simpa [penroseEdgeLength] using hedge 0, by simpa [penroseEdgeLength] using hedge 1,
    by simpa [penroseEdgeLength] using hedge 2, by simpa [penroseEdgeLength] using hedge 3,
    hdiag, hm 0, hm 1, hm 2, hm 3⟩

variable {T : PlaneTiling} {short : ℝ} {mark : Plane → Bool}
variable (hT : T.edgeToEdge) (chart : ∀ i : T.Cell, PenroseTileChart (T.tile i) short mark)

structure PenroseGroupChart (G : Quotient (penroseKiteGroups hT chart)) where
  kite : Bool
  reflected : Bool
  center : ℂ
  scale : ℂ
  scale_ne : scale ≠ 0
  norm_scale : ‖scale‖ = Real.goldenRatio * short
  region_eq : penroseGroupRegion hT chart G =
    cartesianSimilarity center scale scale_ne '' penroseRegion kite reflected
  marks : ∀ w : Fin 4, (!(mark (cartesianSimilarity center scale scale_ne (penroseVertex kite reflected w)))) =
    penroseVertexMark kite w
  longIncidences : PenroseLongIncidences hT chart G kite
    (cartesianSimilarity center scale scale_ne ∘ penroseVertex kite reflected)
  shortIncidences : PenroseShortIncidences hT chart G
    (cartesianSimilarity center scale scale_ne ∘ penroseVertex kite reflected)
  kiteSubdivision : PenroseKiteSubdivision hT chart G kite
    (cartesianSimilarity center scale scale_ne ∘ penroseVertex kite reflected)

theorem PenroseGroupChart.nonempty (G : Quotient (penroseKiteGroups hT chart)) :
    Nonempty (PenroseGroupChart hT chart G) := by
  obtain ⟨k, r, c, s, hs, hn, he, hm, hlong, hshort, hsubdiv⟩ := penrose_group_region_chart hT chart G
  exact ⟨⟨k, r, c, s, hs, hn, he, hm, hlong, hshort, hsubdiv⟩⟩

noncomputable def penroseCoarseTiling
    (C : ∀ G : Quotient (penroseKiteGroups hT chart), PenroseGroupChart hT chart G) : PlaneTiling where
  Cell := Quotient (penroseKiteGroups hT chart)
  tile G := penroseTileIn (C G).kite (C G).reflected (cartesianSimilarity (C G).center (C G).scale (C G).scale_ne)
  disjointInteriors := by
    intro G H hne
    change Disjoint (_root_.interior (cartesianSimilarity (C G).center (C G).scale (C G).scale_ne ''
      penroseRegion (C G).kite (C G).reflected)) (_root_.interior
      (cartesianSimilarity (C H).center (C H).scale (C H).scale_ne '' penroseRegion (C H).kite (C H).reflected))
    rw [← (C G).region_eq, ← (C H).region_eq]
    exact penroseGroupRegion_disjointInteriors chart hT hne
  covers := by
    simpa only [penroseTileIn, ← (C _).region_eq] using penroseGroupRegion_cover chart hT
  finiteWindows r := by
    simpa only [penroseTileIn, ← (C _).region_eq] using penroseGroupRegion_finiteWindows chart hT r

theorem penroseCoarseTiling_marked
    (C : ∀ G : Quotient (penroseKiteGroups hT chart), PenroseGroupChart hT chart G)
    (G : (penroseCoarseTiling hT chart C).Cell) :
    IsMarkedPenroseTile ((penroseCoarseTiling hT chart C).tile G) (Real.goldenRatio * short) (fun p => !mark p) := by
  rw [← (C G).norm_scale]
  exact penroseTileIn_marked (C G).kite (C G).reflected (C G).center (C G).scale (C G).scale_ne
     (fun p => !mark p) (C G).marks

theorem penroseTileIn_long_segment (kite reflected : Bool) (F : Plane ≃ᵃ[ℝ] Plane) (side : Bool) :
    let ends := penroseLongEndpoints kite (F ∘ penroseVertex kite reflected) side
    (penroseTileIn kite reflected F).polygon.edgeSet ℝ (show Fin 4 from if side then 3 else 0) =
      segment ℝ ends.1 ends.2 := by
  dsimp only
  unfold Polygon.edgeSet
  rw [affineSegment_eq_segment]
  cases kite <;> cases side <;> first | rfl | exact segment_symm ℝ _ _

private def otherHalf (d : PenroseHalfIndex chart) : PenroseHalfIndex chart :=
  ⟨(d.val.1, otherShortSide d.val.2), d.property⟩

theorem penroseCoarseTiling_region
    (C : ∀ G : Quotient (penroseKiteGroups hT chart), PenroseGroupChart hT chart G)
    (G : (penroseCoarseTiling hT chart C).Cell) :
    ((penroseCoarseTiling hT chart C).tile G).region = penroseGroupRegion hT chart G := (C G).region_eq.symm

private theorem penrose_group_contains_both_halves (d : PenroseHalfIndex chart)
    {G : Quotient (penroseKiteGroups hT chart)}
    (hd : penroseFinePieceGroup hT chart (.inr d) = G)
    (he : penroseFinePieceGroup hT chart (.inr (otherHalf chart d)) = G) :
    (T.tile d.val.1).region ⊆ penroseGroupRegion hT chart G := by
  let D := chart d.val.1
  have hk : D.kite = false := d.property
  rw [D.region_eq, hk, penroseRegion_eq_shortSide_halves false D.reflected d.val.2, image_union]
  exact union_subset (subset_iUnion (fun p : {p : PenroseFinePiece chart // penroseFinePieceGroup hT chart p = G} =>
    penroseFinePieceRegion chart p.val) ⟨.inr d, hd⟩)
    (subset_iUnion (fun p : {p : PenroseFinePiece chart // penroseFinePieceGroup hT chart p = G} =>
      penroseFinePieceRegion chart p.val) ⟨.inr (otherHalf chart d), he⟩)

private theorem penrose_same_axis_same_long (d : PenroseHalfIndex chart) (e f : Plane × Plane)
    (hd : PenroseHalfOnLongEdge chart d e) (hf : PenroseHalfOnLongEdge chart (otherHalf chart d) f) : e = f := by
  have hp : e.1 = f.1 := hd.1.symm.trans hf.1
  have hq : AffineMap.lineMap e.1 e.2 (1 / Real.goldenRatio ^ 2 : ℝ) =
      AffineMap.lineMap f.1 f.2 (1 / Real.goldenRatio ^ 2 : ℝ) := hd.2.symm.trans hf.2
  rw [hp, AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module, add_right_inj] at hq
  have ht : (1 / Real.goldenRatio ^ 2 : ℝ) ≠ 0 := one_div_ne_zero (pow_ne_zero 2 Real.goldenRatio_ne_zero)
  exact Prod.ext hp (smul_right_injective Plane ht hq)

theorem penroseCoarseTiling_long_matched
    (C : ∀ G : Quotient (penroseKiteGroups hT chart), PenroseGroupChart hT chart G)
    (G : (penroseCoarseTiling hT chart C).Cell) (side : Bool) :
    ∃ (H : (penroseCoarseTiling hT chart C).Cell) (side' : Bool), H ≠ G ∧
      ((penroseCoarseTiling hT chart C).tile G).polygon.edgeSet ℝ (show Fin 4 from if side then 3 else 0) =
      ((penroseCoarseTiling hT chart C).tile H).polygon.edgeSet ℝ (show Fin 4 from if side' then 3 else 0) := by
  let KG := C G
  let FG := cartesianSimilarity KG.center KG.scale KG.scale_ne
  let e := penroseLongEndpoints KG.kite (FG ∘ penroseVertex KG.kite KG.reflected) side
  obtain ⟨d, hd, hde, _⟩ := KG.longIncidences.1 side
  let other := otherHalf chart d
  let H := penroseFinePieceGroup hT chart (.inr other)
  let KH := C H
  let FH := cartesianSimilarity KH.center KH.scale KH.scale_ne
  obtain ⟨side', hdf, _⟩ := KH.longIncidences.2 other rfl
  let f := penroseLongEndpoints KH.kite (FH ∘ penroseVertex KH.kite KH.reflected) side'
  have hef : e = f := penrose_same_axis_same_long chart d e f hde hdf
  have hGedge : ((penroseCoarseTiling hT chart C).tile G).polygon.edgeSet ℝ
      (show Fin 4 from if side then 3 else 0) = segment ℝ e.1 e.2 :=
    penroseTileIn_long_segment KG.kite KG.reflected FG side
  have hHedge : ((penroseCoarseTiling hT chart C).tile H).polygon.edgeSet ℝ
      (show Fin 4 from if side' then 3 else 0) = segment ℝ f.1 f.2 :=
    penroseTileIn_long_segment KH.kite KH.reflected FH side'
  refine ⟨H, side', ?_, hGedge.trans ((congrArg (fun u : Plane × Plane => segment ℝ u.1 u.2) hef).trans hHedge.symm)⟩
  intro hHG
  have hone : (1 / Real.goldenRatio ^ 2 : ℝ) ∈ Icc 0 1 := by
    have h₂ : 1 < Real.goldenRatio ^ 2 := by linarith [Real.goldenRatio_sq, Real.one_lt_goldenRatio]
    have ht : 0 < Real.goldenRatio ^ 2 := zero_lt_one.trans h₂
    exact ⟨(one_div_pos.mpr ht).le, (div_le_iff₀ ht).mpr (by simpa using h₂.le)⟩
  let D := chart d.val.1
  let x := AffineMap.lineMap (D.affine (penroseVertex false D.reflected 0))
    (D.affine (penroseVertex false D.reflected 2)) (1 / 2 : ℝ)
  have hx : x ∈ segment ℝ e.1 e.2 := by
    have h₀ : D.affine (penroseVertex false D.reflected 0) ∈ segment ℝ e.1 e.2 :=
      hde.1.symm ▸ left_mem_segment ℝ _ _
    have h₂ : D.affine (penroseVertex false D.reflected 2) ∈ segment ℝ e.1 e.2 :=
      hde.2.symm ▸ lineMap_mem_segment ℝ _ _ hone
    exact (convex_segment e.1 e.2).segment_subset h₀ h₂
      (lineMap_mem_segment ℝ _ _ (by norm_num : (1 / 2 : ℝ) ∈ Icc 0 1))
  have hxi : x ∈ _root_.interior (T.tile d.val.1).region := by
    let E := D.affine.toContinuousAffineEquiv.toHomeomorph
    rw [D.region_eq, show D.kite = false from d.property]
    change x ∈ _root_.interior (E '' penroseRegion false D.reflected)
    rw [← E.image_interior]
    refine ⟨_, penroseDart_midAxis_interior D.reflected, ?_⟩
    exact D.affine.toAffineMap.apply_lineMap _ _ _
  have hsub := penrose_group_contains_both_halves hT chart d hd hHG
  have hGx : x ∈ _root_.interior ((penroseCoarseTiling hT chart C).tile G).region := by
    rw [penroseCoarseTiling_region]
    exact interior_mono hsub hxi
  have hfront : x ∈ frontier ((penroseCoarseTiling hT chart C).tile G).region := by
    rw [((penroseCoarseTiling hT chart C).tile G).boundaryEq, Polygon.boundary]
    apply mem_iUnion.mpr
    exact ⟨(show Fin 4 from if side then 3 else 0), hGedge.symm ▸ hx⟩
  exact disjoint_left.mp (frontier_disjoint_interior _) hfront hGx

private theorem penrose_half_not_collinear (kite reflected : Bool) (side : Bool) :
    ¬ Collinear ℝ ({penroseVertex kite reflected 0, penroseVertex kite reflected (penroseSideWing side),
      penroseVertex kite reflected 2} : Set Plane) := by
  cases side
  · exact penroseVertex_genuineCorners kite reflected 0
  · have h := penroseVertex_genuineCorners kite reflected 2
    convert h using 2
    ext z
    simp only [mem_insert_iff, mem_singleton_iff]
    change (z = penroseVertex kite reflected 0 ∨ z = penroseVertex kite reflected 3 ∨ z = penroseVertex kite reflected 2) ↔
      (z = penroseVertex kite reflected 2 ∨ z = penroseVertex kite reflected 3 ∨ z = penroseVertex kite reflected 0)
    tauto

private theorem penroseFinePiece_long_triangle (p : PenroseFinePiece chart) (side : Bool)
    (h : PenroseFinePieceLongSide chart p side) :
    let K := chart (penroseFinePieceParent chart p)
    let a := K.affine (penroseVertex K.kite K.reflected 0)
    let b := K.affine (penroseVertex K.kite K.reflected (penroseSideWing side))
    let z := K.affine (penroseVertex K.kite K.reflected 2)
    ¬ Collinear ℝ ({a, b, z} : Set Plane) ∧
      convexHull ℝ ({a, b, z} : Set Plane) ⊆ penroseFinePieceRegion chart p := by
  let K := chart (penroseFinePieceParent chart p)
  refine ⟨affine_triple_not_collinear K.affine (penrose_half_not_collinear K.kite K.reflected side), ?_⟩
  change convexHull ℝ ({K.affine (penroseVertex K.kite K.reflected 0),
    K.affine (penroseVertex K.kite K.reflected (penroseSideWing side)),
    K.affine (penroseVertex K.kite K.reflected 2)} : Set Plane) ⊆ _
  rw [← penroseHalf_image]
  cases p with
  | inl i =>
    change K.affine '' penroseHalf K.kite K.reflected (penroseSideWing side) ⊆ (T.tile i.val).region
    rw [show (T.tile i.val).region = K.affine '' penroseRegion K.kite K.reflected from K.region_eq]
    exact image_mono (penroseHalf_subset_region _ _ (by cases side <;> first | exact Or.inl rfl | exact Or.inr rfl))
  | inr d =>
    change K.affine '' penroseHalf K.kite K.reflected (penroseSideWing side) ⊆
      K.affine '' penroseHalf false K.reflected (penroseShortEdgeWing d.val.2.val)
    have hd : K.kite = false := d.property
    change penroseShortEdgeWing d.val.2.val = penroseSideWing side at h
    rw [hd, h]

private theorem longSide_has_finePiece (i : T.Cell) (side : Bool) :
    ∃ p : PenroseFinePiece chart, penroseFinePieceParent chart p = i ∧ PenroseFinePieceLongSide chart p side := by
  cases hk : (chart i).kite
  · let a : {a : Fin 4 // a = 1 ∨ a = 2} := if side then ⟨2, Or.inr rfl⟩ else ⟨1, Or.inl rfl⟩
    refine ⟨.inr ⟨(i, a), hk⟩, rfl, ?_⟩
    cases side <;> rfl
  · exact ⟨.inl ⟨i, hk⟩, rfl, trivial⟩

private theorem penroseFinePieceRegion_subset_group (p : PenroseFinePiece chart) :
    penroseFinePieceRegion chart p ⊆ penroseGroupRegion hT chart (penroseFinePieceGroup hT chart p) :=
  subset_iUnion (fun x : {x : PenroseFinePiece chart //
    penroseFinePieceGroup hT chart x = penroseFinePieceGroup hT chart p} => penroseFinePieceRegion chart x.val) ⟨p, rfl⟩

def penroseShortIndex (side : Bool) : Fin 4 := if side then 2 else 1

theorem penroseTileIn_short_segment (kite reflected : Bool) (F : Plane ≃ᵃ[ℝ] Plane) (side : Bool) :
    (penroseTileIn kite reflected F).polygon.edgeSet ℝ (penroseShortIndex side) =
      segment ℝ (F (penroseVertex kite reflected (penroseSideWing side))) (F (penroseVertex kite reflected 2)) := by
  unfold Polygon.edgeSet
  rw [affineSegment_eq_segment]
  cases side
  · rfl
  · exact segment_symm ℝ _ _

private theorem coarse_short_incidence {C : ∀ G : Quotient (penroseKiteGroups hT chart), PenroseGroupChart hT chart G}
    (G : (penroseCoarseTiling hT chart C).Cell) (side : Bool) :
    ∃ p : PenroseFinePiece chart, ∃ fineSide : Bool, penroseFinePieceGroup hT chart p = G ∧
      PenroseFinePieceLongSide chart p fineSide ∧
      (T.tile (penroseFinePieceParent chart p)).polygon.edgeSet ℝ
      ((chart (penroseFinePieceParent chart p)).index (penroseLongIndex fineSide)) =
        ((penroseCoarseTiling hT chart C).tile G).polygon.edgeSet ℝ (penroseShortIndex side) := by
  obtain ⟨p, n, hp, hs, he⟩ := (C G).shortIncidences side
  rw [show ((penroseCoarseTiling hT chart C).tile G).polygon.edgeSet ℝ (penroseShortIndex side) = _ from
    penroseTileIn_short_segment _ _ _ _]
  exact ⟨p, n, hp, hs, he⟩

theorem penroseCoarseTiling_short_neighbor_frontier
    (C : ∀ G : Quotient (penroseKiteGroups hT chart), PenroseGroupChart hT chart G)
    (G : (penroseCoarseTiling hT chart C).Cell) (side : Bool) :
    ∃ H : (penroseCoarseTiling hT chart C).Cell, H ≠ G ∧
      ((penroseCoarseTiling hT chart C).tile G).polygon.edgeSet ℝ (penroseShortIndex side) ⊆
        frontier ((penroseCoarseTiling hT chart C).tile H).region := by
  obtain ⟨p, n, hp, hps, he⟩ := coarse_short_incidence hT chart (C := C) G side
  let i := penroseFinePieceParent chart p
  let K := chart i
  let a := penroseLongIndex n
  obtain ⟨j, b', hj, he'⟩ := hT i (K.index a)
  let L := chart j
  let b := L.index.symm b'
  have heb : (T.tile i).polygon.edgeSet ℝ (K.index a) = (T.tile j).polygon.edgeSet ℝ (L.index b) := by
    simpa [b] using he'
  have hseg := heb
  rw [K.edge_eq, L.edge_eq] at hseg
  have hlen := penroseChart_edge_length_eq K.kite K.reflected L.kite L.reflected a b
    K.center K.scale L.center L.scale K.scale_ne L.scale_ne (K.norm_scale.trans L.norm_scale.symm) hseg
  have hlong : ∃ n' : Bool, b = penroseLongIndex n' := by
    have hl : penroseEdgeLength a = Real.goldenRatio := by cases n <;> rfl
    rw [hl] at hlen
    by_contra hh
    have hcase : ∀ z : Fin 4, (¬ ∃ s : Bool, z = penroseLongIndex s) → z = 1 ∨ z = 2 := by decide
    have h := (penroseEdgeLength_eq_one_iff b).mpr (hcase b hh)
    exact Real.one_lt_goldenRatio.ne' (hlen.trans h)
  obtain ⟨n', hb⟩ := hlong
  obtain ⟨q, hqj, hqs⟩ := longSide_has_finePiece chart j n'
  let H : (penroseCoarseTiling hT chart C).Cell := penroseFinePieceGroup hT chart q
  have hqparent : penroseFinePieceParent chart q ≠ penroseFinePieceParent chart p := by rwa [hqj]
  let a₀ := K.affine (penroseVertex K.kite K.reflected 0)
  let a₁ := K.affine (penroseVertex K.kite K.reflected (penroseSideWing n))
  let a₂ := K.affine (penroseVertex K.kite K.reflected 2)
  let b₀ := L.affine (penroseVertex L.kite L.reflected 0)
  let b₁ := L.affine (penroseVertex L.kite L.reflected (penroseSideWing n'))
  let b₂ := L.affine (penroseVertex L.kite L.reflected 2)
  have hE : ((penroseCoarseTiling hT chart C).tile G).polygon.edgeSet ℝ (penroseShortIndex side) =
      segment ℝ a₀ a₁ := he.symm.trans (penroseChart_long_side_eq K n)
  have hsame : segment ℝ a₀ a₁ = segment ℝ b₀ b₁ := by
    rw [hb, penroseChart_long_side_eq, penroseChart_long_side_eq] at heb
    exact heb
  have hane : a₀ ≠ a₁ := K.affine.injective.ne ((penroseVertex_injective K.kite K.reflected).ne (by cases n <;> decide))
  have hbne : b₀ ≠ b₁ := L.affine.injective.ne ((penroseVertex_injective L.kite L.reflected).ne (by cases n' <;> decide))
  obtain ⟨hna, hA⟩ := penroseFinePiece_long_triangle chart p n hps
  have hBdata : ¬ Collinear ℝ ({b₀, b₁, b₂} : Set Plane) ∧
      convexHull ℝ ({b₀, b₁, b₂} : Set Plane) ⊆ penroseFinePieceRegion chart q := by
    have h := penroseFinePiece_long_triangle chart q n' hqs
    dsimp only at h
    rwa [hqj] at h
  have hBdata' : ¬ Collinear ℝ ({a₀, a₁, b₂} : Set Plane) ∧
      convexHull ℝ ({a₀, a₁, b₂} : Set Plane) ⊆ penroseFinePieceRegion chart q := by
    rcases segment_endpoints hane hbne hsame with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rwa [ha, hb] at hBdata
    · rwa [ha, hb, insert_comm a₁ a₀] at hBdata
  obtain ⟨hnb, hB⟩ := hBdata'
  have hdisj : Disjoint (_root_.interior (penroseFinePieceRegion chart p))
      (_root_.interior (penroseFinePieceRegion chart q)) := by
    apply disjoint_left.mpr
    intro x hx hy
    exact hqparent (congrArg (penroseFinePieceParent chart) (penroseFinePiece_eq_of_mem_interiors chart hx hy)).symm
  have hsubsetp : penroseFinePieceRegion chart p ⊆ penroseGroupRegion hT chart G := by
    rw [← hp]
    exact penroseFinePieceRegion_subset_group hT chart p
  have hsubsetq : penroseFinePieceRegion chart q ⊆ penroseGroupRegion hT chart H :=
    penroseFinePieceRegion_subset_group hT chart q
  let m := AffineMap.lineMap a₀ a₁ (1 / 2 : ℝ)
  have hne : H ≠ G := by
    intro hHG
    have hm := two_regions_interior_union_along_edge hane hna hnb hA hB hdisj
      (by norm_num : (1 / 2 : ℝ) ∈ Ioo 0 1)
    rw [hHG] at hsubsetq
    have hin := interior_mono (union_subset hsubsetp hsubsetq) hm
    have hedge : m ∈ frontier ((penroseCoarseTiling hT chart C).tile G).region := by
      rw [((penroseCoarseTiling hT chart C).tile G).boundaryEq, Polygon.boundary]
      exact mem_iUnion.mpr ⟨penroseShortIndex side, hE.symm ▸ lineMap_mem_segment ℝ _ _ (by norm_num)⟩
    exact disjoint_left.mp (frontier_disjoint_interior _) hedge (penroseCoarseTiling_region hT chart C G ▸ hin)
  refine ⟨H, hne, ?_⟩
  intro x hx
  have hxG : x ∈ ((penroseCoarseTiling hT chart C).tile G).region := by
    apply frontier_subset_closure.trans_eq ((region_isCompact _ G).isClosed.closure_eq)
    rw [((penroseCoarseTiling hT chart C).tile G).boundaryEq, Polygon.boundary]
    exact mem_iUnion.mpr ⟨penroseShortIndex side, hx⟩
  have hxH : x ∈ ((penroseCoarseTiling hT chart C).tile H).region := by
    rw [penroseCoarseTiling_region]
    apply hsubsetq
    apply hB
    have hxseg : x ∈ segment ℝ a₀ a₁ := hE ▸ hx
    exact segment_subset_convexHull (by simp) (by simp) hxseg
  rw [← closure_sdiff_interior, (region_isCompact (penroseCoarseTiling hT chart C) H).isClosed.closure_eq]
  exact ⟨hxH, fun hi => hne (tile_eq_of_mem_interior_mem hi hxG)⟩

private theorem collinear_supporting_line (a b : Plane) :
    Collinear ℝ (affineSpan ℝ ({a, b} : Set Plane) : Set Plane) := by
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨a, b - a, fun p hp => ?_⟩
  obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hp
  exact ⟨r, hr.symm.trans (AffineMap.lineMap_apply a b r)⟩

private theorem segment_in_line (a b : Plane) : segment ℝ a b ⊆ affineSpan ℝ ({a, b} : Set Plane) :=
  (affineSpan ℝ ({a, b} : Set Plane)).convex.segment_subset (left_mem_affineSpan_pair ℝ _ _)
    (right_mem_affineSpan_pair ℝ _ _)

private theorem supporting_lines_eq {a b c d x y : Plane} (hne : x ≠ y)
    (hx₁ : x ∈ segment ℝ a b) (hy₁ : y ∈ segment ℝ a b)
    (hx₂ : x ∈ segment ℝ c d) (hy₂ : y ∈ segment ℝ c d) :
    affineSpan ℝ ({a, b} : Set Plane) = affineSpan ℝ ({c, d} : Set Plane) := by
  have h₁ := (collinear_supporting_line a b).affineSpan_eq_of_ne
    (segment_in_line a b hx₁) (segment_in_line a b hy₁) hne
  have h₂ := (collinear_supporting_line c d).affineSpan_eq_of_ne
    (segment_in_line c d hx₂) (segment_in_line c d hy₂) hne
  rw [AffineSubspace.affineSpan_coe] at h₁ h₂
  exact h₁.symm.trans h₂

private theorem edge_line_injective (kite reflected : Bool) (F : Plane ≃ᵃ[ℝ] Plane) :
    Function.Injective (fun i : Fin 4 => affineSpan ℝ ({F (penroseVertex kite reflected i),
      F (penroseVertex kite reflected (finRotate 4 i))} : Set Plane)) := by
  intro i j he
  by_contra hne
  have hc : ∀ i j : Fin 4, i ≠ j → ∃ k : Fin 4, ∀ m : Fin 4,
      (m = k ∨ m = finRotate 4 k ∨ m = finRotate 4 (finRotate 4 k)) →
        m = i ∨ m = finRotate 4 i ∨ m = j ∨ m = finRotate 4 j := by decide
  obtain ⟨k, hk⟩ := hc i j hne
  let V := F ∘ penroseVertex kite reflected
  have hcol := collinear_supporting_line (V i) (V (finRotate 4 i))
  have hm (a : Fin 4) (ha : a = i ∨ a = finRotate 4 i ∨ a = j ∨ a = finRotate 4 j) :
      V a ∈ affineSpan ℝ ({V i, V (finRotate 4 i)} : Set Plane) := by
    rcases ha with ha | ha | ha | ha
    · rw [ha]; exact left_mem_affineSpan_pair ℝ _ _
    · rw [ha]; exact right_mem_affineSpan_pair ℝ _ _
    · rw [ha, show affineSpan ℝ ({V i, V (finRotate 4 i)} : Set Plane) =
          affineSpan ℝ ({V j, V (finRotate 4 j)} : Set Plane) from he]
      exact left_mem_affineSpan_pair ℝ _ _
    · rw [ha, show affineSpan ℝ ({V i, V (finRotate 4 i)} : Set Plane) =
          affineSpan ℝ ({V j, V (finRotate 4 j)} : Set Plane) from he]
      exact right_mem_affineSpan_pair ℝ _ _
  have hn := affine_triple_not_collinear F (penroseVertex_genuineCorners kite reflected k)
  apply hn (hcol.subset ?_)
  rintro p (rfl | rfl | rfl)
  · exact hm k (hk k (Or.inl rfl))
  · exact hm _ (hk _ (Or.inr (Or.inl rfl)))
  · exact hm _ (hk _ (Or.inr (Or.inr rfl)))

theorem penroseTileIn_edge_segment (kite reflected : Bool) (F : Plane ≃ᵃ[ℝ] Plane) (i : Fin 4) :
    (penroseTileIn kite reflected F).polygon.edgeSet ℝ i =
      segment ℝ (F (penroseVertex kite reflected i)) (F (penroseVertex kite reflected (finRotate 4 i))) := by
  unfold Polygon.edgeSet
  rw [affineSegment_eq_segment]
  rfl

theorem distinct_coarse_edges_inter_subsingleton
    (kite reflected : Bool) (F : Plane ≃ᵃ[ℝ] Plane) {i j : Fin 4} (hne : i ≠ j) :
    ((penroseTileIn kite reflected F).polygon.edgeSet ℝ i ∩
      (penroseTileIn kite reflected F).polygon.edgeSet ℝ j).Subsingleton := by
  rw [penroseTileIn_edge_segment, penroseTileIn_edge_segment]
  intro x hx y hy
  by_contra hxy
  exact hne (edge_line_injective kite reflected F (supporting_lines_eq hxy hx.1 hy.1 hx.2 hy.2))

private theorem dense_real_compl_finite {s : Set ℝ} (hf : s.Finite) : Dense sᶜ := by
  let _ : Fintype s := hf.fintype
  have hd : Dense (⋂ x : s, ({x.val} : Set ℝ)ᶜ) :=
    dense_iInter_of_isOpen (fun _ => isClosed_singleton.isOpen_compl) fun x => dense_compl_singleton x.val
  convert hd using 1
  ext x
  simp only [mem_compl_iff, mem_iInter, mem_singleton_iff, Subtype.forall]
  exact ⟨fun h y hy he => h (he ▸ hy), fun h hx => h x hx rfl⟩

theorem penrose_segment_in_one_side (kite reflected : Bool) (F : Plane ≃ᵃ[ℝ] Plane)
    {a b : Plane} (hne : a ≠ b)
    (hc : segment ℝ a b ⊆ frontier (penroseTileIn kite reflected F).region) :
    ∃ i : Fin 4, segment ℝ a b ⊆ (penroseTileIn kite reflected F).polygon.edgeSet ℝ i := by
  let V := F ∘ penroseVertex kite reflected
  let edge (i : Fin 4) := segment ℝ (V i) (V (finRotate 4 i))
  let f : ℝ →ᵃ[ℝ] Plane := AffineMap.lineMap a b
  let S (i : Fin 4) := Icc (0 : ℝ) 1 ∩ f ⁻¹' edge i
  have hcover : Icc (0 : ℝ) 1 ⊆ ⋃ i, S i := by
    intro t ht
    have h := hc (lineMap_mem_segment ℝ a b ht)
    rw [(penroseTileIn kite reflected F).boundaryEq, Polygon.boundary] at h
    obtain ⟨i, hi⟩ := mem_iUnion.mp h
    change Fin 4 at i
    rw [penroseTileIn_edge_segment] at hi
    exact mem_iUnion.mpr ⟨i, ht, hi⟩
  have hsome : ∃ i, ¬ (S i).Subsingleton := by
    by_contra h
    push Not at h
    have hd := dense_real_compl_finite (finite_iUnion fun i => (h i).finite)
    obtain ⟨r, hr, hr'⟩ := hd.exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr (zero_lt_one : (0 : ℝ) < 1))
    exact hr (hcover (Ioo_subset_Icc_self hr'))
  obtain ⟨i, hi⟩ := hsome
  have hline (k : Fin 4) (hk : ¬ (S k).Subsingleton) :
      affineSpan ℝ ({a, b} : Set Plane) = affineSpan ℝ ({V k, V (finRotate 4 k)} : Set Plane) := by
    obtain ⟨q, hq, r, hr, hqr⟩ := not_subsingleton_iff.mp hk
    have hneq := (AffineMap.lineMap_injective ℝ hne).ne hqr
    exact supporting_lines_eq hneq (lineMap_mem_segment ℝ _ _ hq.1)
      (lineMap_mem_segment ℝ _ _ hr.1) hq.2 hr.2
  let bad := ⋃ j : {j : Fin 4 // j ≠ i}, S j.val
  have hbad : bad.Finite := by
    apply finite_iUnion
    intro j
    apply Set.Subsingleton.finite
    by_contra h
    exact j.property (edge_line_injective kite reflected F ((hline j.val h).symm.trans (hline i hi)))
  have hclosed : IsClosed (edge i) := by
    dsimp [edge]
    rw [segment_eq_image_lineMap]
    exact (isCompact_Icc.image AffineMap.lineMap_continuous).isClosed
  have hcl : IsClosed (f ⁻¹' edge i) := hclosed.preimage AffineMap.lineMap_continuous
  have hoo : Ioo (0 : ℝ) 1 ⊆ f ⁻¹' edge i := by
    intro t ht
    by_contra ht'
    have hu : IsOpen (Ioo (0 : ℝ) 1 ∩ (f ⁻¹' edge i)ᶜ) := isOpen_Ioo.inter hcl.isOpen_compl
    obtain ⟨u, hnu, hu'⟩ := (dense_real_compl_finite hbad).exists_mem_open hu ⟨t, ht, ht'⟩
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hcover (Ioo_subset_Icc_self hu'.1))
    by_cases hji : j = i
    · exact hu'.2 (hji ▸ hj.2)
    · exact hnu (mem_iUnion.mpr ⟨⟨j, hji⟩, hj⟩)
  have hall : Icc (0 : ℝ) 1 ⊆ f ⁻¹' edge i := by
    rw [← closure_Ioo zero_ne_one]
    exact hcl.closure_subset_iff.mpr hoo
  refine ⟨i, ?_⟩
  rw [penroseTileIn_edge_segment, segment_eq_image_lineMap]
  exact image_subset_iff.mpr hall

private theorem planeDistSq_lineMap (a b : Plane) (s t : ℝ) :
    planeDistSq (AffineMap.lineMap a b s) (AffineMap.lineMap a b t) = (s-t)^2 * planeDistSq a b := by
  simp only [planeDistSq, AffineMap.lineMap_apply_module, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

private theorem segment_eq_of_subset_of_planeDistSq_eq {a b c d : Plane} (hcd : c ≠ d)
    (hsub : segment ℝ a b ⊆ segment ℝ c d) (hdist : planeDistSq a b = planeDistSq c d) :
    segment ℝ a b = segment ℝ c d := by
  have ha := hsub (left_mem_segment ℝ a b)
  have hb := hsub (right_mem_segment ℝ a b)
  rw [segment_eq_image_lineMap] at ha hb
  obtain ⟨s, hs, rfl⟩ := ha
  obtain ⟨t, ht, rfl⟩ := hb
  have hpos : planeDistSq c d ≠ 0 := by
    intro he
    apply hcd
    unfold planeDistSq at he
    apply Prod.ext
    · have hz : (c.1 - d.1)^2 = 0 := by nlinarith only [he, sq_nonneg (c.1 - d.1), sq_nonneg (c.2-d.2)]
      by_contra h
      exact (pow_ne_zero _ (sub_ne_zero.mpr h)) hz
    · have hz : (c.2 - d.2)^2 = 0 := by nlinarith only [he, sq_nonneg (c.1-d.1), sq_nonneg (c.2-d.2)]
      by_contra h
      exact (pow_ne_zero _ (sub_ne_zero.mpr h)) hz
  rw [planeDistSq_lineMap] at hdist
  have hst : (s - t)^2 = (1 : ℝ)^2 := by
    simpa only [one_pow] using mul_right_cancel₀ hpos (hdist.trans (one_mul _).symm)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hst with h | h
  · have hs' : s = 1 := by linarith [hs.2, ht.1]
    have ht' : t = 0 := by linarith [hs.2, ht.1]
    rw [hs', ht', AffineMap.lineMap_apply_one, AffineMap.lineMap_apply_zero, segment_symm]
  · have hs' : s = 0 := by linarith [hs.1, ht.2]
    have ht' : t = 1 := by linarith [hs.1, ht.2]
    rw [hs', ht', AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one]

private theorem short_planeDistSq (kite reflected : Bool) (c s : ℂ) (hs : s ≠ 0) (side : Bool) :
    planeDistSq (cartesianSimilarity c s hs (penroseVertex kite reflected (penroseSideWing side)))
      (cartesianSimilarity c s hs (penroseVertex kite reflected 2)) = ‖s‖ ^ 2 := by
  rw [planeDistSq_similarity]
  cases side
  · rw [show planeDistSq (penroseVertex kite reflected (penroseSideWing false)) (penroseVertex kite reflected 2) =
           planeDistSq (penroseVertex kite reflected 1) (penroseVertex kite reflected (1 + 1)) from rfl,
      penrose_edge_distSq]
    simp [penroseEdgeLength]
  · have h := penrose_edge_distSq kite reflected 2
    have hcomm (a b : Plane) : planeDistSq a b = planeDistSq b a := by unfold planeDistSq; ring
    rw [hcomm, show planeDistSq (penroseVertex kite reflected 2) (penroseVertex kite reflected (penroseSideWing true)) =
           planeDistSq (penroseVertex kite reflected 2) (penroseVertex kite reflected (2 + 1)) from rfl,
      h]
    simp [penroseEdgeLength]

private theorem penroseTileIn_long_triangle (kite reflected : Bool) (F : Plane ≃ᵃ[ℝ] Plane) (side : Bool) :
    ∃ a b x : Plane, a ≠ b ∧ (penroseTileIn kite reflected F).polygon.edgeSet ℝ (penroseLongIndex side) =
      segment ℝ a b ∧ ¬ Collinear ℝ ({a, b, x} : Set Plane) ∧
      convexHull ℝ ({a, b, x} : Set Plane) ⊆ (penroseTileIn kite reflected F).region := by
  let V := penroseVertex kite reflected
  let w := penroseSideWing side
  refine ⟨F (V 0), F (V w), F (V 2), F.injective.ne ((penroseVertex_injective kite reflected).ne ?_),
    ?_, affine_triple_not_collinear F (penrose_half_not_collinear kite reflected side), ?_⟩
  · cases side <;> decide
  · rw [penroseTileIn_edge_segment]
    cases side
    · rfl
    · exact segment_symm ℝ _ _
  · rw [← penroseHalf_image]
    apply image_mono (penroseHalf_subset_region _ _ ?_)
    cases side <;> first | exact Or.inl rfl | exact Or.inr rfl

private theorem subsegment_midpoint_in_open {a b c d : Plane} (hne : a ≠ b)
    (hab : segment ℝ a b ⊆ segment ℝ c d) :
    ∃ t ∈ Ioo (0 : ℝ) 1, AffineMap.lineMap c d t = AffineMap.lineMap a b (1 / 2 : ℝ) := by
  have ha := hab (left_mem_segment ℝ _ _)
  have hb := hab (right_mem_segment ℝ _ _)
  rw [segment_eq_image_lineMap] at ha hb
  obtain ⟨u, hu, h₁⟩ := ha
  obtain ⟨v, hv, h₂⟩ := hb
  have huv : u ≠ v := by intro h; exact hne (h₁.symm.trans (h ▸ h₂))
  refine ⟨(u+v)/2, ⟨?_, ?_⟩, ?_⟩
  · have h := hu.1
    have h' := hv.1
    by_contra! he
    exact huv (by linarith)
  · have h := hu.2
    have h' := hv.2
    by_contra! he
    exact huv (by linarith)
  · rw [← h₁, ← h₂, ← (AffineMap.lineMap c d).apply_lineMap]
    congr 1
    rw [AffineMap.lineMap_apply_ring]
    ring

private theorem short_edge_not_inside_long
    (C : ∀ G : Quotient (penroseKiteGroups hT chart), PenroseGroupChart hT chart G)
    {G H : (penroseCoarseTiling hT chart C).Cell} (hHG : H ≠ G) (side side' : Bool) :
    ¬ ((penroseCoarseTiling hT chart C).tile G).polygon.edgeSet ℝ (penroseShortIndex side) ⊆
      ((penroseCoarseTiling hT chart C).tile H).polygon.edgeSet ℝ (penroseLongIndex side') := by
  intro hsub
  let U := penroseCoarseTiling hT chart C
  let FG := cartesianSimilarity (C G).center (C G).scale (C G).scale_ne
  let FH := cartesianSimilarity (C H).center (C H).scale (C H).scale_ne
  let a := FG (penroseVertex (C G).kite (C G).reflected (penroseSideWing side))
  let b := FG (penroseVertex (C G).kite (C G).reflected 2)
  have hab : a ≠ b := FG.injective.ne ((penroseVertex_injective _ _).ne (by cases side <;> decide))
  have hGedge : (U.tile G).polygon.edgeSet ℝ (penroseShortIndex side) = segment ℝ a b :=
    penroseTileIn_short_segment _ _ FG side
  obtain ⟨J, n, hJ, he⟩ := penroseCoarseTiling_long_matched hT chart C H side'
  let FJ := cartesianSimilarity (C J).center (C J).scale (C J).scale_ne
  have he' : (U.tile H).polygon.edgeSet ℝ (penroseLongIndex side') =
      (U.tile J).polygon.edgeSet ℝ (penroseLongIndex n) := he
  obtain ⟨c,d,x,hcd,hHedge,hx,hH⟩ := penroseTileIn_long_triangle (C H).kite (C H).reflected FH side'
  obtain ⟨c',d',y,hcd',hJedge,hy,hY⟩ := penroseTileIn_long_triangle (C J).kite (C J).reflected FJ n
  change (U.tile H).polygon.edgeSet ℝ (penroseLongIndex side') = _ at hHedge
  change (U.tile J).polygon.edgeSet ℝ (penroseLongIndex n) = _ at hJedge
  have hsame := hHedge.symm.trans (he'.trans hJedge)
  have HJdata : ¬ Collinear ℝ ({c, d, y} : Set Plane) ∧
      convexHull ℝ ({c, d, y} : Set Plane) ⊆ (U.tile J).region := by
    rcases segment_endpoints hcd hcd' hsame with ⟨hc, hd⟩ | ⟨hc, hd⟩
    · rw [hc, hd] at hy hY
      exact ⟨hy, hY⟩
    · rw [hc, hd, insert_comm d c] at hy hY
      exact ⟨hy, hY⟩
  have hsub' : segment ℝ a b ⊆ segment ℝ c d := hGedge ▸ hHedge ▸ hsub
  obtain ⟨t, ht, ht'⟩ := subsegment_midpoint_in_open hab hsub'
  have hi := two_regions_interior_union_along_edge hcd hx HJdata.1 hH HJdata.2
    (U.disjointInteriors hJ.symm) ht
  rw [ht'] at hi
  have hm : AffineMap.lineMap a b (1 / 2 : ℝ) ∈ (U.tile G).region := by
    apply frontier_subset_closure.trans_eq (region_isCompact U G).isClosed.closure_eq
    rw [(U.tile G).boundaryEq, Polygon.boundary]
    exact mem_iUnion.mpr ⟨penroseShortIndex side, hGedge.symm ▸ lineMap_mem_segment ℝ _ _ (by norm_num)⟩
  have hm' : AffineMap.lineMap a b (1 / 2 : ℝ) ∈ closure (_root_.interior (U.tile G).region) := by
    rw [(U.tile G).regularRegion]
    exact hm
  obtain ⟨z, hzU, hzG⟩ := mem_closure_iff_nhds.mp hm' _ (isOpen_interior.mem_nhds hi)
  have heq : G = J := by
    rcases interior_subset hzU with hzH | hzJ
    · exact (hHG (tile_eq_of_mem_interior_mem hzG hzH).symm).elim
    · exact tile_eq_of_mem_interior_mem hzG hzJ
  have hgeom : segment ℝ a b ⊆ (U.tile G).polygon.edgeSet ℝ (penroseLongIndex n) := by
    rw [heq, hJedge]
    exact hsame ▸ hsub'
  have hn : penroseShortIndex side ≠ penroseLongIndex n := by cases side <;> cases n <;> decide
  have hsmall := distinct_coarse_edges_inter_subsingleton (C G).kite (C G).reflected FG hn
  exact hab (hsmall ⟨hGedge.symm ▸ left_mem_segment ℝ _ _, hgeom (left_mem_segment ℝ _ _)⟩
    ⟨hGedge.symm ▸ right_mem_segment ℝ _ _, hgeom (right_mem_segment ℝ _ _)⟩)

theorem penroseCoarseTiling_edgeToEdge
    (C : ∀ G : Quotient (penroseKiteGroups hT chart), PenroseGroupChart hT chart G) :
    (penroseCoarseTiling hT chart C).edgeToEdge := by
  let U := penroseCoarseTiling hT chart C
  intro G a
  change Fin 4 at a
  have hall : ∀ i : Fin 4, (∃ s : Bool, i = penroseLongIndex s) ∨ (∃ s : Bool, i = penroseShortIndex s) := by decide
  rcases hall a with ⟨s, rfl⟩ | ⟨s, rfl⟩
  · obtain ⟨H, t, hh, he⟩ := penroseCoarseTiling_long_matched hT chart C G s
    exact ⟨H, penroseLongIndex t, hh, he⟩
  · let K := C G
    let F := cartesianSimilarity K.center K.scale K.scale_ne
    let a := F (penroseVertex K.kite K.reflected (penroseSideWing s))
    let b := F (penroseVertex K.kite K.reflected 2)
    have hab : a ≠ b := F.injective.ne ((penroseVertex_injective _ _).ne (by cases s <;> decide))
    have he : (U.tile G).polygon.edgeSet ℝ (penroseShortIndex s) = segment ℝ a b :=
      penroseTileIn_short_segment _ _ _ _
    obtain ⟨H, hne, hH⟩ := penroseCoarseTiling_short_neighbor_frontier hT chart C G s
    have hH' : segment ℝ a b ⊆ frontier (U.tile H).region := he ▸ hH
    let L := C H
    let F' := cartesianSimilarity L.center L.scale L.scale_ne
    obtain ⟨e, hsub⟩ := penrose_segment_in_one_side L.kite L.reflected F' hab hH'
    have hsub' : segment ℝ a b ⊆ (U.tile H).polygon.edgeSet ℝ e := hsub
    rcases hall e with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · exact (short_edge_not_inside_long hT chart C hne s t (he.symm ▸ hsub')).elim
    · let c := F' (penroseVertex L.kite L.reflected (penroseSideWing t))
      let d := F' (penroseVertex L.kite L.reflected 2)
      have hcd : c ≠ d := F'.injective.ne ((penroseVertex_injective _ _).ne (by cases t <;> decide))
      have hf : (U.tile H).polygon.edgeSet ℝ (penroseShortIndex t) = segment ℝ c d :=
        penroseTileIn_short_segment _ _ _ _
      have hlen : planeDistSq a b = planeDistSq c d := by
        change planeDistSq (F (penroseVertex K.kite K.reflected (penroseSideWing s)))
          (F (penroseVertex K.kite K.reflected 2)) =
          planeDistSq (F' (penroseVertex L.kite L.reflected (penroseSideWing t))) (F' (penroseVertex L.kite L.reflected 2))
        rw [short_planeDistSq, short_planeDistSq, K.norm_scale, L.norm_scale]
      exact ⟨H, penroseShortIndex t, hne, he.trans ((segment_eq_of_subset_of_planeDistSq_eq hcd (hf ▸ hsub') hlen).trans hf.symm)⟩

theorem penroseCoarseTiling_isPenroseP2 (hshort : 0 < short)
    (C : ∀ G : Quotient (penroseKiteGroups hT chart), PenroseGroupChart hT chart G) :
    IsPenroseP2 (penroseCoarseTiling hT chart C) :=
  ⟨penroseCoarseTiling_edgeToEdge hT chart C, Real.goldenRatio * short, fun p => !mark p,
    mul_pos Real.goldenRatio_pos hshort, penroseCoarseTiling_marked hT chart C⟩

structure PenroseStage where
  tiling : PlaneTiling
  short : ℝ
  short_pos : 0 < short
  mark : Plane → Bool
  edgeToEdge : tiling.edgeToEdge
  marked : ∀ i : tiling.Cell, IsMarkedPenroseTile (tiling.tile i) short mark

namespace PenroseStage

theorem isPenroseP2 (S : PenroseStage) : IsPenroseP2 S.tiling :=
  ⟨S.edgeToEdge, S.short, S.mark, S.short_pos, S.marked⟩

theorem exists_initial (T : PlaneTiling) (h : IsPenroseP2 T) : ∃ S : PenroseStage, S.tiling = T := by
  obtain ⟨he, short, mark, hp, hm⟩ := h
  exact ⟨⟨T, short, hp, mark, he, hm⟩, rfl⟩

noncomputable def tileChart (S : PenroseStage) (i : S.tiling.Cell) :
    PenroseTileChart (S.tiling.tile i) S.short S.mark :=
  Classical.choice (PenroseTileChart.nonempty_of_marked S.short_pos (S.marked i))

noncomputable def coarseChart (S : PenroseStage) (G : Quotient (penroseKiteGroups S.edgeToEdge S.tileChart)) :
    PenroseGroupChart S.edgeToEdge S.tileChart G :=
  Classical.choice (PenroseGroupChart.nonempty S.edgeToEdge S.tileChart G)

noncomputable def next (S : PenroseStage) : PenroseStage where
  tiling := penroseCoarseTiling S.edgeToEdge S.tileChart S.coarseChart
  short := Real.goldenRatio * S.short
  short_pos := mul_pos Real.goldenRatio_pos S.short_pos
  mark p := !S.mark p
  edgeToEdge := penroseCoarseTiling_edgeToEdge S.edgeToEdge S.tileChart S.coarseChart
  marked := penroseCoarseTiling_marked S.edgeToEdge S.tileChart S.coarseChart

theorem next_region (S : PenroseStage) (G : S.next.tiling.Cell) :
    (S.next.tiling.tile G).region = penroseGroupRegion S.edgeToEdge S.tileChart G :=
  penroseCoarseTiling_region S.edgeToEdge S.tileChart S.coarseChart G

noncomputable def level (S : PenroseStage) : ℕ → PenroseStage
  | 0 => S
  | n + 1 => (S.level n).next

theorem level_short (S : PenroseStage) (n : ℕ) : (S.level n).short = Real.goldenRatio ^ n * S.short := by
  induction n with
  | zero => simp [level]
  | succ n ih =>
    change Real.goldenRatio * (S.level n).short = _
    rw [ih, pow_succ']
    ring

theorem level_isPenroseP2 (S : PenroseStage) (n : ℕ) : IsPenroseP2 (S.level n).tiling :=
  (S.level n).isPenroseP2

end PenroseStage

end MO407222
end MO407222_PenroseCoarseTiling
section MO407222_PenroseSubdivision

open Set OMA.S_mo_407222

namespace MO407222

private theorem affine_image_triangle (F : Plane ≃ᵃ[ℝ] Plane) (a b c : Plane) :
    F '' convexHull ℝ ({a, b, c} : Set Plane) = convexHull ℝ ({F a, F b, F c} : Set Plane) := by
  change F.toAffineMap '' convexHull ℝ ({a,b,c} : Set Plane) = _
  rw [F.toAffineMap.image_convexHull, image_insert_eq, image_pair]
  rfl

private theorem penroseLongEndpoints_affine (F : Plane ≃ᵃ[ℝ] Plane) (kite : Bool)
    (V : Fin 4 → Plane) (side : Bool) :
    penroseLongEndpoints kite (F ∘ V) side = Prod.map F F (penroseLongEndpoints kite V side) := by
  cases kite <;> cases side <;> rfl

theorem penroseBend_affine (F : Plane ≃ᵃ[ℝ] Plane) (kite : Bool)
    (V : Fin 4 → Plane) (side : Bool) : F (penroseBend kite V side) = penroseBend kite (F ∘ V) side := by
  unfold penroseBend
  rw [penroseLongEndpoints_affine]
  exact F.toAffineMap.apply_lineMap _ _ _

theorem penroseChildTip_affine (F : Plane ≃ᵃ[ℝ] Plane) (kite : Bool)
    (V : Fin 4 → Plane) : F (penroseChildTip kite V) = penroseChildTip kite (F ∘ V) := by
  cases kite
  · rfl
  · exact F.toAffineMap.apply_lineMap _ _ _

theorem penroseChildKite_affine (F : Plane ≃ᵃ[ℝ] Plane) (kite : Bool) (V : Fin 4 → Plane) (side : Bool) :
    F '' penroseChildKite kite V side = penroseChildKite kite (F ∘ V) side := by
  cases kite <;> simp only [penroseChildKite, Bool.false_eq_true, if_false, if_true, image_union,
    affine_image_triangle, penroseChildTip_affine, penroseBend_affine, Function.comp_apply]

noncomputable def penroseOppositeDartWing (tip reflex wing : Plane) : Plane :=
  tip - wing + AffineMap.lineMap tip reflex (2 * penroseWingX)

theorem penroseOppositeDartWing_affine (F : Plane ≃ᵃ[ℝ] Plane) (a b w : Plane) :
    F (penroseOppositeDartWing a b w) = penroseOppositeDartWing (F a) (F b) (F w) := by
  change F.toAffineMap ((a -ᵥ w) +ᵥ AffineMap.lineMap a b (2 * penroseWingX)) = _
  rw [F.toAffineMap.map_vadd, F.toAffineMap.linearMap_vsub, F.toAffineMap.apply_lineMap]
  rfl

private theorem reference_dart_opposite (r : Bool) (a : {a : Fin 4 // a = 1 ∨ a = 2}) :
    penroseOppositeDartWing (penroseVertex false r 0) (penroseVertex false r 2)
      (penroseVertex false r (penroseShortEdgeWing a.val)) =
        penroseVertex false r (penroseShortEdgeWing (otherShortSide a).val) := by
  have ha : a = (⟨1, Or.inl rfl⟩ : {a : Fin 4 // a = 1 ∨ a = 2}) ∨
      a = (⟨2, Or.inr rfl⟩ : {a : Fin 4 // a = 1 ∨ a = 2}) := a.property.imp Subtype.ext Subtype.ext
  rcases ha with rfl | rfl
  · change penroseOppositeDartWing (penroseVertex false r 0) (penroseVertex false r 2)
      (penroseVertex false r 1) = penroseVertex false r 3
    cases r <;> apply Prod.ext <;>
      simp [penroseOppositeDartWing, AffineMap.lineMap_apply_module, penroseAxis] <;> ring
  · change penroseOppositeDartWing (penroseVertex false r 0) (penroseVertex false r 2)
      (penroseVertex false r 3) = penroseVertex false r 1
    cases r <;> apply Prod.ext <;>
      simp [penroseOppositeDartWing, AffineMap.lineMap_apply_module, penroseAxis] <;> ring

noncomputable def penroseDartFromVertices (a c w : Plane) : Set Plane :=
  convexHull ℝ ({a, w, c} : Set Plane) ∪
    convexHull ℝ ({a, penroseOppositeDartWing a c w, c} : Set Plane)

theorem penroseDartFromVertices_affine (F : Plane ≃ᵃ[ℝ] Plane) (a c w : Plane) :
    F '' penroseDartFromVertices a c w = penroseDartFromVertices (F a) (F c) (F w) := by
  simp only [penroseDartFromVertices, image_union, affine_image_triangle, penroseOppositeDartWing_affine]

noncomputable def penroseChildDart (kite : Bool) (V : Fin 4 → Plane) (side : Bool) : Set Plane :=
  penroseDartFromVertices (penroseLongEndpoints kite V side).1 (penroseBend kite V side) (penroseChildTip kite V)

theorem penroseChildDart_affine (F : Plane ≃ᵃ[ℝ] Plane) (kite : Bool) (V : Fin 4 → Plane) (side : Bool) :
    F '' penroseChildDart kite V side = penroseChildDart kite (F ∘ V) side := by
  simp only [penroseChildDart, penroseDartFromVertices_affine, penroseLongEndpoints_affine,
    penroseBend_affine, penroseChildTip_affine, Prod.map_fst]

variable {T : PlaneTiling} {short : ℝ} {mark : Plane → Bool}
variable (hT : T.edgeToEdge) (chart : ∀ i : T.Cell, PenroseTileChart (T.tile i) short mark)

private theorem region_eq_dart_from_half (d : PenroseHalfIndex chart) :
    let D := chart d.val.1
    (T.tile d.val.1).region = penroseDartFromVertices (D.affine (penroseVertex false D.reflected 0))
      (D.affine (penroseVertex false D.reflected 2)) (penroseHalfWing chart d) := by
  let D := chart d.val.1
  have hk : D.kite = false := d.property
  dsimp only
  rw [D.region_eq, hk, penroseRegion_eq_shortSide_halves false D.reflected d.val.2, image_union,
    penroseHalf_image, penroseHalf_image]
  unfold penroseDartFromVertices penroseHalfWing
  rw [← penroseOppositeDartWing_affine, reference_dart_opposite]

theorem penrose_dart_region_of_incidence (kite : Bool) (V : Fin 4 → Plane) (side : Bool)
    (d : PenroseHalfIndex chart) (inc : PenroseHalfOnLongEdge chart d (penroseLongEndpoints kite V side))
    (hwing : penroseHalfWing chart d = penroseChildTip kite V) :
    (T.tile d.val.1).region = penroseChildDart kite V side := by
  rw [region_eq_dart_from_half chart d, inc.1, inc.2, hwing]
  rfl

def penroseFineRegions (G : Quotient (penroseKiteGroups hT chart)) : Set (Set Plane) :=
  {R | ∃ p : PenroseFinePiece chart, penroseFinePieceGroup hT chart p = G ∧
    (T.tile (penroseFinePieceParent chart p)).region = R}

noncomputable def penroseChildren (kite : Bool) (V : Fin 4 → Plane) : Set (Set Plane) :=
  range (penroseChildKite kite V) ∪ range (penroseChildDart kite V)

theorem penroseFineRegions_eq_children (G : Quotient (penroseKiteGroups hT chart))
    (C : PenroseGroupChart hT chart G) :
    penroseFineRegions hT chart G = penroseChildren C.kite
      (cartesianSimilarity C.center C.scale C.scale_ne ∘ penroseVertex C.kite C.reflected) := by
  let V := cartesianSimilarity C.center C.scale C.scale_ne ∘ penroseVertex C.kite C.reflected
  change penroseFineRegions hT chart G = range (penroseChildKite C.kite V) ∪ range (penroseChildDart C.kite V)
  ext R
  constructor
  · rintro ⟨p, hp, hr⟩
    cases p with
    | inl i =>
      left
      rw [← C.kiteSubdivision]
      exact ⟨i, hp, hr⟩
    | inr d =>
      right
      obtain ⟨side, inc, _, hw⟩ := C.longIncidences.2 d hp
      exact ⟨side, (penrose_dart_region_of_incidence chart C.kite V side d inc hw).symm.trans hr⟩
  · rintro (hk | hd)
    · rw [← C.kiteSubdivision] at hk
      obtain ⟨i, hi, hr⟩ := hk
      exact ⟨.inl i, hi, hr⟩
    · obtain ⟨side, rfl⟩ := hd
      obtain ⟨d, hd, inc, _, hw⟩ := C.longIncidences.1 side
      exact ⟨.inr d, hd, penrose_dart_region_of_incidence chart C.kite V side d inc hw⟩

theorem penroseChildren_affine (F : Plane ≃ᵃ[ℝ] Plane) (kite : Bool) (V : Fin 4 → Plane) :
    (fun R => F '' R) '' penroseChildren kite V = penroseChildren kite (F ∘ V) := by
  have apply_range (f g : Bool → Set Plane) (h : ∀ i, F '' f i = g i) :
      (fun R => F '' R) '' range f = range g := by
    ext R
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, (h i).symm⟩
    · rintro ⟨i, rfl⟩
      exact ⟨f i, ⟨i, rfl⟩, h i⟩
  unfold penroseChildren
  rw [image_union, apply_range _ _ (penroseChildKite_affine F kite V),
    apply_range _ _ (penroseChildDart_affine F kite V)]

namespace PenroseStage

noncomputable def coarseVertices (S : PenroseStage) (G : S.next.tiling.Cell) : Fin 4 → Plane :=
  let C := S.coarseChart G
  cartesianSimilarity C.center C.scale C.scale_ne ∘ penroseVertex C.kite C.reflected

theorem fineRegions_affine (S U : PenroseStage) (G : S.next.tiling.Cell) (H : U.next.tiling.Cell)
    (F : Plane ≃ᵃ[ℝ] Plane) (hk : (S.coarseChart G).kite = (U.coarseChart H).kite)
    (hv : F ∘ S.coarseVertices G = U.coarseVertices H) :
    (fun R => F '' R) '' penroseFineRegions S.edgeToEdge S.tileChart G =
      penroseFineRegions U.edgeToEdge U.tileChart H := by
  rw [penroseFineRegions_eq_children _ _ _ (S.coarseChart G),
    penroseFineRegions_eq_children _ _ _ (U.coarseChart H), penroseChildren_affine]
  change penroseChildren (S.coarseChart G).kite (F ∘ S.coarseVertices G) =
    penroseChildren (U.coarseChart H).kite (U.coarseVertices H)
  rw [hk, hv]

end PenroseStage

private theorem penroseTileIn_edge_contained (k r l s : Bool) (F G : Plane ≃ᵃ[ℝ] Plane)
    (h : (penroseTileIn k r F).region = (penroseTileIn l s G).region) (i : Fin 4) :
    ∃ j : Fin 4, (penroseTileIn k r F).polygon.edgeSet ℝ i ⊆ (penroseTileIn l s G).polygon.edgeSet ℝ j := by
  have ht : (penroseTileIn k r F).polygon.edgeSet ℝ i ⊆ frontier (penroseTileIn l s G).region := by
    rw [← h, (penroseTileIn k r F).boundaryEq, Polygon.boundary]
    exact subset_iUnion _ i
  rw [penroseTileIn_edge_segment] at ht ⊢
  exact penrose_segment_in_one_side l s G (F.injective.ne (by
    rw [finRotate_apply]
    exact penroseVertex_adjacent_ne k r i)) ht

private theorem penroseTileIn_edges_match (k r l s : Bool) (F G : Plane ≃ᵃ[ℝ] Plane)
    (h : (penroseTileIn k r F).region = (penroseTileIn l s G).region) (i : Fin 4) :
    ∃ j : Fin 4, (penroseTileIn k r F).polygon.edgeSet ℝ i = (penroseTileIn l s G).polygon.edgeSet ℝ j := by
  obtain ⟨j, hj⟩ := penroseTileIn_edge_contained k r l s F G h i
  obtain ⟨i', hi'⟩ := penroseTileIn_edge_contained l s k r G F h.symm j
  have hi : i = i' := by
    by_contra hn
    have hsmall := distinct_coarse_edges_inter_subsingleton k r F hn
    let p := F (penroseVertex k r i)
    let q := F (penroseVertex k r (finRotate 4 i))
    have hp : p ∈ (penroseTileIn k r F).polygon.edgeSet ℝ i := by
      rw [penroseTileIn_edge_segment]; exact left_mem_segment ℝ _ _
    have hq : q ∈ (penroseTileIn k r F).polygon.edgeSet ℝ i := by
      rw [penroseTileIn_edge_segment]; exact right_mem_segment ℝ _ _
    have hneq : p ≠ q := F.injective.ne (by rw [finRotate_apply]; exact penroseVertex_adjacent_ne k r i)
    exact hneq (hsmall ⟨hp, hi' (hj hp)⟩ ⟨hq, hi' (hj hq)⟩)
  subst i'
  exact ⟨j, Subset.antisymm hj hi'⟩

private theorem long_edges_from_tip (kite reflected : Bool) (F : Plane ≃ᵃ[ℝ] Plane) (b : Bool) :
    (penroseTileIn kite reflected F).polygon.edgeSet ℝ (penroseLongIndex b) =
      segment ℝ (F (penroseVertex kite reflected 0)) (F (penroseVertex kite reflected (penroseSideWing b))) := by
  rw [penroseTileIn_edge_segment]
  cases b
  · rfl
  · exact segment_symm ℝ _ _

private theorem penroseTileIn_distinct_edge (kite reflected : Bool) (F : Plane ≃ᵃ[ℝ] Plane) {i j : Fin 4}
    (h : (penroseTileIn kite reflected F).polygon.edgeSet ℝ i = (penroseTileIn kite reflected F).polygon.edgeSet ℝ j) :
    i = j := by
  by_contra hn
  have hs := distinct_coarse_edges_inter_subsingleton kite reflected F hn
  rw [← h, inter_self, penroseTileIn_edge_segment] at hs
  have hneq := F.injective.ne (show penroseVertex kite reflected i ≠ penroseVertex kite reflected (finRotate 4 i) by
    rw [finRotate_apply]; exact penroseVertex_adjacent_ne kite reflected i)
  exact hneq (hs (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _))

theorem penrose_charts_recognize_region (k r l s : Bool) (c z d w : ℂ) (hz : z ≠ 0) (hw : w ≠ 0)
    (hn : ‖z‖ = ‖w‖)
    (hr : cartesianSimilarity c z hz '' penroseRegion k r = cartesianSimilarity d w hw '' penroseRegion l s) :
    k = l ∧
      ((cartesianSimilarity c z hz ∘ penroseVertex k r) = (cartesianSimilarity d w hw ∘ penroseVertex l s) ∨
      (cartesianSimilarity c z hz ∘ penroseVertex k r) =
        (cartesianSimilarity d w hw ∘ penroseVertex l s) ∘ Equiv.swap (1 : Fin 4) 3) := by
  let F := cartesianSimilarity c z hz
  let G := cartesianSimilarity d w hw
  let V := F ∘ penroseVertex k r
  let W := G ∘ penroseVertex l s
  let E (i : Fin 4) := (penroseTileIn k r F).polygon.edgeSet ℝ i
  let E' (i : Fin 4) := (penroseTileIn l s G).polygon.edgeSet ℝ i
  have hVe (b : Bool) : E (penroseLongIndex b) = segment ℝ (V 0) (V (penroseSideWing b)) :=
    long_edges_from_tip k r F b
  have hWe (b : Bool) : E' (penroseLongIndex b) = segment ℝ (W 0) (W (penroseSideWing b)) :=
    long_edges_from_tip l s G b
  have hVs (b : Bool) : E (penroseShortIndex b) = segment ℝ (V (penroseSideWing b)) (V 2) :=
    penroseTileIn_short_segment k r F b
  have hWs (b : Bool) : E' (penroseShortIndex b) = segment ℝ (W (penroseSideWing b)) (W 2) :=
    penroseTileIn_short_segment l s G b
  have hmatch (i : Fin 4) : ∃ j : Fin 4, E i = E' j ∧ penroseEdgeLength i = penroseEdgeLength j := by
    obtain ⟨j, he⟩ := penroseTileIn_edges_match k r l s F G hr i
    have hseg := he
    rw [penroseTileIn_edge_segment, penroseTileIn_edge_segment, finRotate_apply, finRotate_apply] at hseg
    exact ⟨j, he, penroseChart_edge_length_eq k r l s i j c z d w hz hw hn hseg⟩
  have hlong (b : Bool) : ∃ b' : Bool, E (penroseLongIndex b) = E' (penroseLongIndex b') := by
    obtain ⟨j, he, hl⟩ := hmatch (penroseLongIndex b)
    have hl' : penroseEdgeLength (penroseLongIndex b) = Real.goldenRatio := by cases b <;> rfl
    have hj : j = 0 ∨ j = 3 := by
      by_contra hc
      have ht : ∀ j : Fin 4, ¬ (j = 0 ∨ j = 3) → j = 1 ∨ j = 2 := by decide
      exact Real.one_lt_goldenRatio.ne' (hl'.symm.trans (hl.trans ((penroseEdgeLength_eq_one_iff j).mpr (ht j hc))))
    rcases hj with rfl | rfl
    · exact ⟨false, he⟩
    · exact ⟨true, he⟩
  have hshort (b : Bool) : ∃ b' : Bool, E (penroseShortIndex b) = E' (penroseShortIndex b') := by
    obtain ⟨j, he, hl⟩ := hmatch (penroseShortIndex b)
    have hl' : penroseEdgeLength (penroseShortIndex b) = 1 := by cases b <;> rfl
    rcases (penroseEdgeLength_eq_one_iff j).mp (hl.symm.trans hl') with rfl | rfl
    · exact ⟨false, he⟩
    · exact ⟨true, he⟩
  obtain ⟨b₁, h₁⟩ := hlong false
  obtain ⟨b₃, h₃⟩ := hlong true
  obtain ⟨b₂, h₂⟩ := hshort false
  obtain ⟨b₄, h₄⟩ := hshort true
  have hne₁ : b₁ ≠ b₃ := by
    intro h
    rw [h] at h₁
    have hn := penroseTileIn_distinct_edge k r F (h₁.trans h₃.symm)
    exact (by decide : penroseLongIndex false ≠ penroseLongIndex true) hn
  have hne₂ : penroseShortIndex b₂ ≠ penroseShortIndex b₄ := by
    intro h
    rw [h] at h₂
    have hn := penroseTileIn_distinct_edge k r F (h₂.trans h₄.symm)
    exact (by decide : penroseShortIndex false ≠ penroseShortIndex true) hn
  have h0 : V 0 = W 0 := by
    have hsmall : (E' (penroseLongIndex b₁) ∩ E' (penroseLongIndex b₃)).Subsingleton :=
      distinct_coarse_edges_inter_subsingleton l s G
      (show penroseLongIndex b₁ ≠ penroseLongIndex b₃ by
        cases b₁ <;> cases b₃ <;> first | decide | exact (hne₁ rfl).elim)
    have hV₁ : V 0 ∈ E (penroseLongIndex false) := by
      rw [hVe]; exact left_mem_segment ℝ _ _
    have hV₃ : V 0 ∈ E (penroseLongIndex true) := by
      rw [hVe]; exact left_mem_segment ℝ _ _
    have hW (b : Bool) : W 0 ∈ E' (penroseLongIndex b) := by
      rw [hWe]; exact left_mem_segment ℝ _ _
    exact hsmall ⟨h₁ ▸ hV₁, h₃ ▸ hV₃⟩ ⟨hW _, hW _⟩
  have h2 : V 2 = W 2 := by
    have hsmall : (E' (penroseShortIndex b₂) ∩ E' (penroseShortIndex b₄)).Subsingleton :=
      distinct_coarse_edges_inter_subsingleton l s G hne₂
    have hV (b : Bool) : V 2 ∈ E (penroseShortIndex b) := by
      rw [hVs]; exact right_mem_segment ℝ _ _
    have hW (b : Bool) : W 2 ∈ E' (penroseShortIndex b) := by
      rw [hWs]; exact right_mem_segment ℝ _ _
    exact hsmall ⟨h₂ ▸ hV _, h₄ ▸ hV _⟩ ⟨hW _, hW _⟩
  have haxis (kite reflected : Bool) : planeDistSq (penroseVertex kite reflected 0) (penroseVertex kite reflected 2) =
      penroseAxis kite ^ 2 := by simp [planeDistSq]
  have hdiag := congrArg₂ planeDistSq h0 h2
  change planeDistSq (F (penroseVertex k r 0)) (F (penroseVertex k r 2)) =
    planeDistSq (G (penroseVertex l s 0)) (G (penroseVertex l s 2)) at hdiag
  rw [planeDistSq_similarity, planeDistSq_similarity, haxis, haxis, hn] at hdiag
  have heq := (sq_eq_sq₀ (penroseAxis_pos k).le (penroseAxis_pos l).le).mp
    (mul_left_cancel₀ (pow_ne_zero _ (norm_ne_zero_iff.mpr hw)) hdiag)
  have hk : k = l := by cases k <;> cases l <;> first | rfl | exact (Real.one_lt_goldenRatio.ne heq).elim |
      exact (Real.one_lt_goldenRatio.ne heq.symm).elim
  have hwing (b b' : Bool) (hE : E (penroseLongIndex b) = E' (penroseLongIndex b')) :
      V (penroseSideWing b) = W (penroseSideWing b') := by
    rw [hVe, hWe] at hE
    have hV : V 0 ≠ V (penroseSideWing b) := F.injective.ne ((penroseVertex_injective _ _).ne (by cases b <;> decide))
    have hW : W 0 ≠ W (penroseSideWing b') := G.injective.ne ((penroseVertex_injective _ _).ne (by cases b' <;> decide))
    rcases segment_endpoints hV hW hE with ⟨_, h⟩ | ⟨h, _⟩
    · exact h.symm
    · exact (hV (h0.trans h)).elim
  have hv₁ := hwing false b₁ h₁
  have hv₃ := hwing true b₃ h₃
  refine ⟨hk, ?_⟩
  cases b₁ <;> cases b₃
  · exact (hne₁ rfl).elim
  · left
    funext j
    fin_cases j
    · exact h0
    · exact hv₁
    · exact h2
    · exact hv₃
  · right
    funext j
    have hswap (j : Fin 4) : Equiv.swap (1 : Fin 4) 3 j = ![0,3,2,1] j := by
      fin_cases j <;> decide
    change V j = W (Equiv.swap (1 : Fin 4) 3 j)
    rw [hswap]
    fin_cases j
    · exact h0
    · exact hv₁
    · exact h2
    · exact hv₃
  · exact (hne₁ rfl).elim

theorem penroseChildren_swapWings (kite : Bool) (V : Fin 4 → Plane) :
    penroseChildren kite (V ∘ Equiv.swap (1 : Fin 4) 3) = penroseChildren kite V := by
  let P := Equiv.swap (1 : Fin 4) 3
  have h0 : P 0 = 0 := by decide
  have h1 : P 1 = 3 := by decide
  have h2 : P 2 = 2 := by decide
  have h3 : P 3 = 1 := by decide
  have hEnds (side : Bool) : penroseLongEndpoints kite (V ∘ P) side = penroseLongEndpoints kite V (!side) := by
    cases kite <;> cases side <;>
      simp only [penroseLongEndpoints, Bool.false_eq_true, if_false, if_true, Bool.not_false, Bool.not_true,
        Function.comp_apply, h0, h1, h3]
  have hBend (side : Bool) : penroseBend kite (V ∘ P) side = penroseBend kite V (!side) := by
    unfold penroseBend
    rw [hEnds]
  have hTip : penroseChildTip kite (V ∘ P) = penroseChildTip kite V := by
    cases kite <;> simp only [penroseChildTip, Bool.false_eq_true, if_false, if_true, Function.comp_apply, h0, h2]
  have hD (side : Bool) : penroseChildDart kite (V ∘ P) side = penroseChildDart kite V (!side) := by
    simp only [penroseChildDart, hEnds, hBend, hTip]
  have hK (side : Bool) : penroseChildKite kite (V ∘ P) side = penroseChildKite kite V (!side) := by
    cases kite
    · simp only [penroseChildKite, Bool.false_eq_true, if_false, Function.comp_apply, h0, hBend, hTip,
        Bool.not_false, Bool.not_true, union_comm]
    · cases side <;> simp only [penroseChildKite, Bool.false_eq_true, if_false, if_true, Function.comp_apply,
        h1, h2, h3, Bool.not_false, Bool.not_true, hBend, hTip]
  have hrange (f g : Bool → Set Plane) (h : ∀ side, f side = g (!side)) : range f = range g := by
    ext R
    constructor
    · rintro ⟨s, rfl⟩
      exact ⟨!s, (h s).symm⟩
    · rintro ⟨s, rfl⟩
      exact ⟨!s, by simpa only [Bool.not_not] using h (!s)⟩
  unfold penroseChildren
  rw [hrange _ _ hK, hrange _ _ hD]

private theorem cartesianSimilarity_add_left (u : Plane) (c s : ℂ) (hn : s ≠ 0) (p : Plane) :
    u + cartesianSimilarity c s hn p = cartesianSimilarity (Complex.equivRealProd.symm u + c) s hn p := by
  rw [cartesianSimilarity_apply, cartesianSimilarity_apply]
  change u + Complex.equivRealProdLm (c + s * Complex.equivRealProd.symm p) = _
  rw [add_assoc, map_add]
  rfl

namespace PenroseStage

theorem fineRegions_translate (S U : PenroseStage) (hshort : S.short = U.short)
    (G : S.next.tiling.Cell) (H : U.next.tiling.Cell) (u : Plane)
    (hreg : (fun p : Plane => u + p) '' (S.next.tiling.tile G).region = (U.next.tiling.tile H).region) :
    (fun R : Set Plane => (fun p : Plane => u + p) '' R) '' penroseFineRegions S.edgeToEdge S.tileChart G =
      penroseFineRegions U.edgeToEdge U.tileChart H := by
  let A := S.coarseChart G
  let B := U.coarseChart H
  let f : Plane ≃ᵃ[ℝ] Plane := AffineEquiv.constVAdd ℝ Plane u
  let F := cartesianSimilarity (Complex.equivRealProd.symm u + A.center) A.scale A.scale_ne
  let K := cartesianSimilarity B.center B.scale B.scale_ne
  have hv (x : Plane) : f (cartesianSimilarity A.center A.scale A.scale_ne x) = F x :=
    cartesianSimilarity_add_left u A.center A.scale A.scale_ne x
  have hnorm : ‖A.scale‖ = ‖B.scale‖ := by rw [A.norm_scale, B.norm_scale, hshort]
  change f '' (cartesianSimilarity A.center A.scale A.scale_ne '' penroseRegion A.kite A.reflected) =
    K '' penroseRegion B.kite B.reflected at hreg
  rw [image_image] at hreg
  simp only [hv] at hreg
  obtain ⟨hk, he⟩ := penrose_charts_recognize_region A.kite A.reflected B.kite B.reflected
    _ _ _ _ A.scale_ne B.scale_ne hnorm hreg
  change (fun R : Set Plane => f '' R) '' penroseFineRegions S.edgeToEdge S.tileChart G =
    penroseFineRegions U.edgeToEdge U.tileChart H
  rw [penroseFineRegions_eq_children _ _ _ A, penroseFineRegions_eq_children _ _ _ B, penroseChildren_affine]
  have hv' : f ∘ (cartesianSimilarity A.center A.scale A.scale_ne ∘ penroseVertex A.kite A.reflected) =
      F ∘ penroseVertex A.kite A.reflected := funext fun i => hv (penroseVertex A.kite A.reflected i)
  rw [hv']
  change penroseChildren A.kite (F ∘ penroseVertex A.kite A.reflected) =
    penroseChildren B.kite (K ∘ penroseVertex B.kite B.reflected)
  rcases he with he | he
  · rw [he, hk]
  · rw [he, penroseChildren_swapWings, hk]

end PenroseStage

namespace PenroseStage

noncomputable def contributes (S : PenroseStage) : (n : ℕ) → S.tiling.Cell → (S.level n).tiling.Cell → Prop
  | 0, i, G => i = G
  | n + 1, i, G => ∃ H : (S.level n).tiling.Cell, S.contributes n i H ∧
      ((S.level n).tiling.tile H).region ∈
        penroseFineRegions (S.level n).edgeToEdge (S.level n).tileChart G

theorem contributes_translate (S : PenroseStage) (n : ℕ)
    (G H : (S.level n).tiling.Cell) (u : Plane)
    (hreg : (fun p : Plane => u + p) '' ((S.level n).tiling.tile G).region = ((S.level n).tiling.tile H).region)
    (i : S.tiling.Cell) (hi : S.contributes n i G) :
    ∃ j : S.tiling.Cell, S.contributes n j H ∧
      (fun p : Plane => u + p) '' (S.tiling.tile i).region = (S.tiling.tile j).region := by
  induction n with
  | zero =>
    change i = G at hi
    subst G
    exact ⟨H, rfl, hreg⟩
  | succ n ih =>
    let L := S.level n
    obtain ⟨G', hG', hmem⟩ := hi
    have hc := L.fineRegions_translate L rfl G H u hreg
    let R := (L.tiling.tile G').region
    have ht : (fun p : Plane => u + p) '' R ∈ penroseFineRegions L.edgeToEdge L.tileChart H := by
      rw [← hc]
      exact mem_image_of_mem _ hmem
    obtain ⟨p, hp, hr⟩ := ht
    obtain ⟨j, hj, hcopy⟩ := ih G' (penroseFinePieceParent L.tileChart p) hr.symm hG'
    exact ⟨j, ⟨penroseFinePieceParent L.tileChart p, hj, ⟨p, hp, rfl⟩⟩, hcopy⟩

theorem fineRegion_mem_of_intersects_interior (S : PenroseStage) (i : S.tiling.Cell) (G : S.next.tiling.Cell)
    {p : Plane} (hi : p ∈ _root_.interior (S.tiling.tile i).region) (hg : p ∈ (S.next.tiling.tile G).region) :
    (S.tiling.tile i).region ∈ penroseFineRegions S.edgeToEdge S.tileChart G := by
  rw [S.next_region] at hg
  obtain ⟨⟨q, hq⟩, hp⟩ := mem_iUnion.mp hg
  have ht : penroseFinePieceRegion S.tileChart q ⊆
      (S.tiling.tile (penroseFinePieceParent S.tileChart q)).region := by
    cases q
    · exact penroseFinePieceRegion_subset_tile S.tileChart _
    · exact penroseFinePieceRegion_subset_tile S.tileChart _
  have he := tile_eq_of_mem_interior_mem hi (ht hp)
  exact ⟨q, hq, congrArg (fun j => (S.tiling.tile j).region) he.symm⟩

private theorem away_from_boundaries_dense (S : PenroseStage) :
    Dense (⋂ a : (Σ n : ℕ, (S.level n).tiling.Cell), (frontier (((S.level a.1).tiling.tile a.2).region))ᶜ) := by
  let _ (n : ℕ) : Countable (S.level n).tiling.Cell := penrose_cell_countable (S.level n).tiling
  apply dense_iInter_of_isOpen (fun _ => isClosed_frontier.isOpen_compl)
  intro a
  rw [dense_iff_closure_eq, closure_compl, interior_frontier (region_isCompact (S.level a.1).tiling a.2).isClosed,
    compl_empty]

theorem exists_contributing_coarse_tile (S : PenroseStage) (n : ℕ) (i : S.tiling.Cell) :
    ∃ G : (S.level n).tiling.Cell, S.contributes n i G ∧
      (_root_.interior (S.tiling.tile i).region ∩ _root_.interior ((S.level n).tiling.tile G).region).Nonempty := by
  have hne : (_root_.interior (S.tiling.tile i).region).Nonempty := by
    apply closure_nonempty_iff.mp
    rw [(S.tiling.tile i).regularRegion]
    exact tile_region_nonempty (S.tiling.tile i)
  obtain ⟨x, havoid, hx⟩ := (away_from_boundaries_dense S).exists_mem_open isOpen_interior hne
  have hchain (m : ℕ) : ∃ G : (S.level m).tiling.Cell,
      S.contributes m i G ∧ x ∈ _root_.interior ((S.level m).tiling.tile G).region := by
    induction m with
    | zero => exact ⟨i, rfl, hx⟩
    | succ m hm =>
      obtain ⟨F, hF, hxF⟩ := hm
      have hall : x ∈ ⋃ (j : (S.level (m + 1)).tiling.Cell), ((S.level (m + 1)).tiling.tile j).region := by
        rw [(S.level (m + 1)).tiling.covers]; trivial
      obtain ⟨G, hG⟩ := mem_iUnion.mp hall
      exact ⟨G, ⟨F, hF, fineRegion_mem_of_intersects_interior (S.level m) F G hxF hG⟩,
        mem_interior_of_mem_of_not_frontier hG (mem_iInter.mp havoid ⟨m+1,G⟩)⟩
  obtain ⟨G, hi, hG⟩ := hchain n
  exact ⟨G, hi, x, hx, hG⟩

theorem tile_copies_of_coarse_patch (S : PenroseStage) (n : ℕ) (A : Set Plane) (u : Plane)
    (hc : ∀ G : (S.level n).tiling.Cell, (((S.level n).tiling.tile G).region ∩ A).Nonempty →
      ∃ H : (S.level n).tiling.Cell,
        (fun x : Plane => u + x) '' ((S.level n).tiling.tile G).region = ((S.level n).tiling.tile H).region)
    (i : S.tiling.Cell) (hi : (S.tiling.tile i).region ⊆ A) :
    ∃ j : S.tiling.Cell, (fun x : Plane => u + x) '' (S.tiling.tile i).region = (S.tiling.tile j).region := by
  obtain ⟨G, hg, x, hx, hX⟩ := S.exists_contributing_coarse_tile n i
  obtain ⟨H, hcopy⟩ := hc G ⟨x, interior_subset hX, hi (interior_subset hx)⟩
  obtain ⟨j, _, hj⟩ := S.contributes_translate n G H u hcopy i hg
  exact ⟨j, hj⟩

end PenroseStage

end MO407222
end MO407222_PenroseSubdivision
section MO407222_PenroseRecurrence

open Set OMA.S_mo_407222

namespace MO407222

namespace PenroseStage

private theorem exists_level_for_radius (S : PenroseStage) {η s : ℝ}
    (hη : 0 < η) (hs : 1 ≤ s) :
    ∃ n : ℕ, s ≤ η * (S.level n).short ∧
      (S.level n).short ≤ max S.short (Real.goldenRatio / η) * s := by
  have hex : ∃ n : ℕ, s ≤ η * (S.level n).short := by
    have hpos := mul_pos hη S.short_pos
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (s / (η * S.short)) Real.one_lt_goldenRatio
    refine ⟨n, ?_⟩
    rw [S.level_short, mul_left_comm]
    exact (div_le_iff₀ hpos).mp hn.le
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  cases hn : Nat.find hex with
  | zero =>
    change S.short ≤ _
    exact (le_max_left _ _).trans
      (le_mul_of_one_le_right (S.short_pos.le.trans (le_max_left _ _)) hs)
  | succ m =>
    have hsmall : η * (S.level m).short < s :=
      lt_of_not_ge (Nat.find_min hex (by omega))
    change Real.goldenRatio * (S.level m).short ≤ _
    calc
      _ = (Real.goldenRatio / η) * (η * (S.level m).short) := by field_simp
      _ ≤ (Real.goldenRatio / η) * s :=
        mul_le_mul_of_nonneg_left hsmall.le (div_nonneg Real.goldenRatio_pos.le hη.le)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (zero_le_one.trans hs)

theorem linearlyRepetitive_of_coarse_ball_copies (S : PenroseStage) {η C : ℝ}
    (hη : 0 < η) (hC : 0 ≤ C)
    (copies : ∀ (n : ℕ) (x y : Plane), ∃ u : Plane,
      dist (u + x) y ≤ C * (S.level n).short ∧
      ∀ G : (S.level n).tiling.Cell,
        (((S.level n).tiling.tile G).region ∩ Metric.closedBall x (η * (S.level n).short)).Nonempty →
        ∃ H : (S.level n).tiling.Cell,
          (fun p : Plane => u + p) '' ((S.level n).tiling.tile G).region =
            ((S.level n).tiling.tile H).region) :
    LinearlyRepetitive S.tiling := by
  let L := max S.short (Real.goldenRatio / η)
  have hL : 0 ≤ L := S.short_pos.le.trans (le_max_left _ _)
  refine ⟨2 * (C * L + 1), by nlinarith [mul_nonneg hC hL], ?_⟩
  intro A B s hs hA hBw hBh
  obtain ⟨n, hr, hn⟩ := S.exists_level_for_radius hη hs
  let x : Plane := ((A.left + A.right) / 2, (A.bottom + A.top) / 2)
  let y : Plane := ((B.left + B.right) / 2, (B.bottom + B.top) / 2)
  obtain ⟨u, hu, huCopies⟩ := copies n x y
  have huDist : dist (u + x) y ≤ C * L * s := by
    rw [mul_assoc]
    exact hu.trans (mul_le_mul_of_nonneg_left hn hC)
  rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq] at huDist
  obtain ⟨hu₁, hu₂⟩ := huDist
  have hw := hA.2.1
  have hh := hA.2.2.2
  unfold Rectangle.width at hw hBw
  unfold Rectangle.height at hh hBh
  refine ⟨u, ?_, ?_⟩
  · change B.left ≤ A.left + u.1 ∧ A.right + u.1 ≤ B.right ∧
      B.bottom ≤ A.bottom + u.2 ∧ A.top + u.2 ≤ B.top
    rw [abs_le] at hu₁ hu₂
    obtain ⟨hu₁l, hu₁r⟩ := hu₁
    obtain ⟨hu₂l, hu₂r⟩ := hu₂
    change -(C * L * s) ≤ u.1 + (A.left + A.right) / 2 - (B.left + B.right) / 2 at hu₁l
    change u.1 + (A.left + A.right) / 2 - (B.left + B.right) / 2 ≤ C * L * s at hu₁r
    change -(C * L * s) ≤ u.2 + (A.bottom + A.top) / 2 - (B.bottom + B.top) / 2 at hu₂l
    change u.2 + (A.bottom + A.top) / 2 - (B.bottom + B.top) / 2 ≤ C * L * s at hu₂r
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · have hA_ball : A.openRegion ⊆ Metric.closedBall x (η * (S.level n).short) := by
      intro p hp
      obtain ⟨⟨hl, hr'⟩, ⟨hb, ht⟩⟩ := hp
      change A.left < p.1 at hl
      change p.1 < A.right at hr'
      change A.bottom < p.2 at hb
      change p.2 < A.top at ht
      rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq]
      change |p.1 - (A.left + A.right) / 2| ≤ _ ∧ |p.2 - (A.bottom + A.top) / 2| ≤ _
      exact ⟨(abs_le.mpr ⟨by linarith, by linarith⟩).trans hr,
        (abs_le.mpr ⟨by linarith, by linarith⟩).trans hr⟩
    intro i hi
    obtain ⟨j, hj⟩ := S.tile_copies_of_coarse_patch n _ u huCopies i
      (((mem_containedTiles S.tiling A i).mp hi).trans hA_ball)
    exact ⟨j, hj.symm⟩

end PenroseStage

end MO407222
end MO407222_PenroseRecurrence
section MO407222_PenroseOrientation

open Set OMA.S_mo_407222

namespace MO407222

namespace PenroseTileChart

variable {t u : Tile} {short : ℝ} {mark : Plane → Bool}

theorem edge_vector (K : PenroseTileChart t short mark) (a : Fin 4) :
    Complex.equivRealProd.symm (K.affine (penroseVertex K.kite K.reflected (a + 1))) -
      Complex.equivRealProd.symm (K.affine (penroseVertex K.kite K.reflected a)) =
        K.scale * ((penroseEdgeLength a : ℂ) *
          penroseRotation ^ (penroseEdgeTurn K.kite K.reflected a).val) := by
  simp only [affine, cartesianSimilarity_apply, Equiv.symm_apply_apply]
  rw [← penroseEdge_vector]
  ring

theorem scale_eq_mul_pow_of_shared_edge
    (K : PenroseTileChart t short mark) (L : PenroseTileChart u short mark) (a b : Fin 4)
    (he : t.polygon.edgeSet ℝ (K.index a) = u.polygon.edgeSet ℝ (L.index b)) :
    ∃ n : ℕ, L.scale = K.scale * penroseRotation ^ n := by
  let e := (penroseEdgeTurn K.kite K.reflected a).val
  let f := (penroseEdgeTurn L.kite L.reflected b).val
  let l : ℂ := penroseEdgeLength a
  have hl : l ≠ 0 := by
    change ((penroseEdgeLength a : ℝ) : ℂ) ≠ 0
    rw [Complex.ofReal_ne_zero]
    unfold penroseEdgeLength
    split
    · exact Real.goldenRatio_ne_zero
    · exact one_ne_zero
  rw [K.edge_eq, L.edge_eq] at he
  have hlen := penroseChart_edge_length_eq K.kite K.reflected L.kite L.reflected a b
    K.center K.scale L.center L.scale K.scale_ne L.scale_ne
    (K.norm_scale.trans L.norm_scale.symm) he
  have hk := K.edge_vector a
  have hL := L.edge_vector b
  rw [← hlen] at hL
  have hcancel {z : ℂ} (h : K.scale * (l * penroseRotation ^ e) =
      z * (l * penroseRotation ^ f)) : z = K.scale * penroseRotation ^ (e + (10 - f)) := by
    have hf : f ≤ 10 := (penroseEdgeTurn L.kite L.reflected b).isLt.le
    have hunit : penroseRotation ^ f * penroseRotation ^ (10 - f) = 1 := by
      rw [← pow_add, Nat.add_sub_of_le hf, penroseRotation_tenth]
    have hh := congrArg (fun x : ℂ => x * penroseRotation ^ (10 - f)) h
    apply mul_left_cancel₀ hl
    calc
      l * z = z * (l * penroseRotation ^ f) * penroseRotation ^ (10 - f) := by
        calc
          _ = l * z * (penroseRotation ^ f * penroseRotation ^ (10 - f)) := by rw [hunit, mul_one]
          _ = _ := by ring
      _ = _ := by rw [← hh, pow_add]; ring
  obtain ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ := segment_endpoints
    (K.affine.injective.ne (penroseVertex_adjacent_ne _ _ a))
    (L.affine.injective.ne (penroseVertex_adjacent_ne _ _ b)) he
  · refine ⟨e + (10 - f), hcancel ?_⟩
    rw [← hk, ← hL, h₁, h₂]
  · have hneg : K.scale * (l * penroseRotation ^ e) =
        (-L.scale) * (l * penroseRotation ^ f) := by
      rw [neg_mul, ← hL, ← hk, h₁, h₂, neg_sub]
    refine ⟨e + (10 - f) + 5, ?_⟩
    rw [pow_add, penroseRotation_fifth, ← mul_assoc, mul_neg_one, ← hcancel hneg, neg_neg]

end PenroseTileChart

private theorem edge_triangle {T : PlaneTiling} {i : T.Cell} {short : ℝ} {mark : Plane → Bool}
    (K : PenroseTileChart (T.tile i) short mark) (a : Fin 4) :
    ∃ x : Plane, let p := (T.tile i).polygon (K.index a)
      let q := (T.tile i).polygon (K.index (a + 1))
      ¬ Collinear ℝ ({p, q, x} : Set Plane) ∧
        convexHull ℝ ({p, q, x} : Set Plane) ⊆ (T.tile i).region := by
  let P (j : Fin 4) := (T.tile i).polygon (K.index j)
  have hcorner (j : Fin 4) : ¬ Collinear ℝ ({P j, P (j + 1), P ((j + 1) + 1)} : Set Plane) := by
    have hc := (T.tile i).genuineCorners (K.index j)
    rwa [K.cycle, K.cycle] at hc
  have hhalf (w : Fin 4) (hw : w = 1 ∨ w = 3) :
      convexHull ℝ ({P 0, P w, P 2} : Set Plane) ⊆ (T.tile i).region := by
    simp only [P, K.vertex, ← penroseHalf_image, K.region_eq]
    exact image_mono (penroseHalf_subset_region _ _ hw)
  change ∃ x : Plane, ¬ Collinear ℝ ({P a, P (a + 1), x} : Set Plane) ∧
    convexHull ℝ ({P a, P (a + 1), x} : Set Plane) ⊆ (T.tile i).region
  fin_cases a
  · exact ⟨P 2, hcorner 0, hhalf 1 (Or.inl rfl)⟩
  · have h : ({P 1, P 2, P 0} : Set Plane) = {P 0, P 1, P 2} := by
      ext p
      simp only [mem_insert_iff, mem_singleton_iff]
      tauto
    refine ⟨P 0, ?_⟩
    change ¬ Collinear ℝ ({P 1, P 2, P 0} : Set Plane) ∧
      convexHull ℝ ({P 1, P 2, P 0} : Set Plane) ⊆ (T.tile i).region
    rw [h]
    exact ⟨hcorner 0, hhalf 1 (Or.inl rfl)⟩
  · have h : ({P 2, P 3, P 0} : Set Plane) = {P 0, P 3, P 2} := by
      ext p
      simp only [mem_insert_iff, mem_singleton_iff]
      tauto
    refine ⟨P 0, hcorner 2, ?_⟩
    change convexHull ℝ ({P 2, P 3, P 0} : Set Plane) ⊆ _
    rw [h]
    exact hhalf 3 (Or.inr rfl)
  · have hc : ({P 3, P 0, P 2} : Set Plane) = {P 2, P 3, P 0} := by
      ext p
      simp only [mem_insert_iff, mem_singleton_iff]
      tauto
    refine ⟨P 2, ?_, ?_⟩
    · change ¬ Collinear ℝ ({P 3, P 0, P 2} : Set Plane)
      rw [hc]
      exact hcorner 2
    · change convexHull ℝ ({P 3, P 0, P 2} : Set Plane) ⊆ _
      rw [insert_comm]
      exact hhalf 3 (Or.inr rfl)

theorem penrose_side_mem_interior_union {T : PlaneTiling} {i j : T.Cell} {short : ℝ}
    {mark : Plane → Bool} (K : PenroseTileChart (T.tile i) short mark)
    (L : PenroseTileChart (T.tile j) short mark) (a b : Fin 4)
    (hne : i ≠ j) (he : (T.tile i).polygon.edgeSet ℝ (K.index a) =
      (T.tile j).polygon.edgeSet ℝ (L.index b))
    {z : Plane} (hz : z ∈ (T.tile i).polygon.edgeSet ℝ (K.index a))
    (hz₀ : z ≠ (T.tile i).polygon (K.index a))
    (hz₁ : z ≠ (T.tile i).polygon (K.index (a + 1))) :
    z ∈ _root_.interior ((T.tile i).region ∪ (T.tile j).region) := by
  let p := (T.tile i).polygon (K.index a)
  let q := (T.tile i).polygon (K.index (a + 1))
  let p' := (T.tile j).polygon (L.index b)
  let q' := (T.tile j).polygon (L.index (b + 1))
  have hseg : (T.tile i).polygon.edgeSet ℝ (K.index a) = segment ℝ p q := by
    rw [Polygon.edgeSet, affineSegment_eq_segment, K.cycle]
  have hseg' : (T.tile j).polygon.edgeSet ℝ (L.index b) = segment ℝ p' q' := by
    rw [Polygon.edgeSet, affineSegment_eq_segment, L.cycle]
  have hpq : p ≠ q := (T.tile i).distinctCorners.ne (K.index.injective.ne (by omega))
  have hpq' : p' ≠ q' := (T.tile j).distinctCorners.ne (L.index.injective.ne (by omega))
  obtain ⟨x, hx, hxi⟩ := edge_triangle K a
  obtain ⟨y, hy', hyj'⟩ := edge_triangle L b
  have hy : ¬ Collinear ℝ ({p, q, y} : Set Plane) ∧
      convexHull ℝ ({p, q, y} : Set Plane) ⊆ (T.tile j).region := by
    change ¬ Collinear ℝ ({p', q', y} : Set Plane) at hy'
    change convexHull ℝ ({p', q', y} : Set Plane) ⊆ (T.tile j).region at hyj'
    obtain ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ := segment_endpoints hpq hpq' (hseg.symm.trans (he.trans hseg'))
    · simpa only [h₁, h₂] using And.intro hy' hyj'
    · simpa only [h₁, h₂, insert_comm q p] using And.intro hy' hyj'
  rw [hseg, ← affineSegment_eq_segment] at hz
  obtain ⟨s, hs, rfl⟩ := hz
  have hs₀ : s ≠ 0 := by
    rintro rfl
    exact hz₀ (AffineMap.lineMap_apply_zero p q)
  have hs₁ : s ≠ 1 := by
    rintro rfl
    exact hz₁ (AffineMap.lineMap_apply_one p q)
  exact two_regions_interior_union_along_edge hpq hx hy.1 hxi hy.2
    (T.disjointInteriors hne) ⟨lt_of_le_of_ne hs.1 hs₀.symm, lt_of_le_of_ne hs.2 hs₁⟩

theorem tile_regions_locallyFinite (T : PlaneTiling) :
    LocallyFinite (fun i => (T.tile i).region) := by
  intro x
  obtain ⟨r, hr⟩ := exists_nat_gt (dist x 0 + 1)
  refine ⟨Metric.ball x 1, Metric.ball_mem_nhds x zero_lt_one, (T.finiteWindows r).subset ?_⟩
  rintro i ⟨p, hp, hpx⟩
  have hpx' := Metric.mem_ball.mp hpx
  exact ⟨p, hp, (mem_windowBox_dist p r).mpr (by linarith [dist_triangle p x 0])⟩

namespace PenroseStage

theorem all_of_closed_under_shared_edges (S : PenroseStage) (P : S.tiling.Cell → Prop)
    (hstep : ∀ (i j : S.tiling.Cell) (a : Fin (S.tiling.tile i).sideCount)
      (b : Fin (S.tiling.tile j).sideCount), P i → i ≠ j →
      (S.tiling.tile i).polygon.edgeSet ℝ a = (S.tiling.tile j).polygon.edgeSet ℝ b → P j)
    {i : S.tiling.Cell} (hi : P i) (j : S.tiling.Cell) : P j := by
  let T := S.tiling
  let _ : Countable T.Cell := penrose_cell_countable T
  let V : Set Plane := ⋃ k : T.Cell, range (T.tile k).polygon.vertices
  have hV : V.Countable := countable_iUnion fun _ => countable_range _
  let U : Set Plane := ⋃ k : {k : T.Cell // P k}, (T.tile k).region
  have hU : IsClosed U :=
    ((tile_regions_locallyFinite T).comp_injective Subtype.val_injective).isClosed_iUnion
      fun k => (region_isCompact T k).isClosed
  have hUI : U ∩ Vᶜ ⊆ _root_.interior U := by
    rintro z ⟨hzU, hzV⟩
    obtain ⟨k, hk⟩ := mem_iUnion.mp hzU
    by_cases hin : z ∈ _root_.interior (T.tile k).region
    · exact interior_mono (subset_iUnion (fun n : {k : T.Cell // P k} => (T.tile n).region) k) hin
    have hf : z ∈ frontier (T.tile k).region := by
      rw [frontier, (region_isCompact T k).isClosed.closure_eq]
      exact ⟨hk, hin⟩
    rw [(T.tile k).boundaryEq, Polygon.boundary] at hf
    obtain ⟨a, ha⟩ := mem_iUnion.mp hf
    obtain ⟨m, b, hm, he⟩ := S.edgeToEdge k a
    let K := S.tileChart k
    let M := S.tileChart m
    let a' := K.index.symm a
    let b' := M.index.symm b
    have hmP := hstep k m a b k.property hm.symm he
    have havoid (n : T.Cell) (c : Fin (T.tile n).sideCount) : z ≠ (T.tile n).polygon c := by
      intro hc
      exact hzV (mem_iUnion.mpr ⟨n, ⟨c, hc.symm⟩⟩)
    have hzint := penrose_side_mem_interior_union K M a' b' hm.symm
      (by simpa [a', b'] using he) (by simpa [a'] using ha)
      (havoid k _) (havoid k _)
    apply interior_mono _ hzint
    exact union_subset (subset_iUnion (fun n : {k : T.Cell // P k} => (T.tile n).region) k)
      (subset_iUnion (fun n : {k : T.Cell // P k} => (T.tile n).region) ⟨m, hmP⟩)
  have hpoint (k : T.Cell) : (Vᶜ ∩ _root_.interior (T.tile k).region).Nonempty := by
    apply (hV.dense_compl ℝ).exists_mem_open isOpen_interior
    apply closure_nonempty_iff.mp
    rw [(T.tile k).regularRegion]
    exact tile_region_nonempty (T.tile k)
  have hdim : 1 < Module.rank ℝ Plane := by
    rw [rank_prod', Module.rank_self, one_add_one_eq_two]
    exact Cardinal.one_lt_two
  have hconn : IsPathConnected Vᶜ := hV.isPathConnected_compl_of_one_lt_rank hdim
  have hcontained : Vᶜ ⊆ _root_.interior U := by
    apply hconn.isConnected.isPreconnected.subset_of_closure_inter_subset isOpen_interior
    · obtain ⟨z, hzV, hzi⟩ := hpoint i
      exact ⟨z, hzV, hUI ⟨mem_iUnion.mpr ⟨⟨i, hi⟩, interior_subset hzi⟩, hzV⟩⟩
    · rintro z ⟨hzU, hzV⟩
      have hzU' : z ∈ U := (closure_minimal interior_subset hU) hzU
      exact hUI ⟨hzU', hzV⟩
  obtain ⟨z, hzV, hzj⟩ := hpoint j
  obtain ⟨k, hzk⟩ := mem_iUnion.mp (interior_subset (hcontained hzV))
  exact (tile_eq_of_mem_interior_mem hzj hzk).symm ▸ k.property

theorem scale_eq_mul_pow (S : PenroseStage) (i j : S.tiling.Cell) :
    ∃ n : Fin 10, (S.tileChart j).scale = (S.tileChart i).scale * penroseRotation ^ n.val := by
  have h : ∃ n : ℕ, (S.tileChart j).scale = (S.tileChart i).scale * penroseRotation ^ n := by
    apply S.all_of_closed_under_shared_edges
      (fun k => ∃ n : ℕ, (S.tileChart k).scale = (S.tileChart i).scale * penroseRotation ^ n)
      ?_ (i := i) ⟨0, by simp⟩
    rintro k l a b ⟨n, hn⟩ - he
    let K := S.tileChart k
    let L := S.tileChart l
    obtain ⟨m, hm⟩ := K.scale_eq_mul_pow_of_shared_edge L (K.index.symm a) (L.index.symm b)
      (by simpa using he)
    exact ⟨n + m, by rw [hm, hn, pow_add, mul_assoc]⟩
  obtain ⟨n, hn⟩ := h
  have hmod : penroseRotation ^ n = penroseRotation ^ (n % 10) := by
    conv_lhs => rw [← Nat.mod_add_div n 10]
    rw [pow_add, pow_mul, penroseRotation_tenth, one_pow, mul_one]
  exact ⟨⟨n % 10, Nat.mod_lt _ (by decide)⟩, hn.trans (congrArg _ hmod)⟩

end PenroseStage

end MO407222
end MO407222_PenroseOrientation
section MO407222_PenroseExact

open Set OMA.S_mo_407222

namespace MO407222

structure PenroseCoord where
  c0 : ℤ
  c1 : ℤ
  c2 : ℤ
  c3 : ℤ
  deriving DecidableEq

namespace PenroseCoord

private theorem rotation_ne_neg_one : penroseRotation ≠ -1 := by
  intro h
  have hr := congrArg Complex.re h
  change Real.goldenRatio / 2 = -1 at hr
  linarith [Real.goldenRatio_pos]

theorem rotation_quartic : penroseRotation ^ 4 =
    penroseRotation ^ 3 - penroseRotation ^ 2 + penroseRotation - 1 := by
  have hn : penroseRotation + 1 ≠ 0 := by
    intro h
    apply rotation_ne_neg_one
    linear_combination h
  apply mul_left_cancel₀ hn
  linear_combination penroseRotation_fifth

theorem goldenRatio_eq_rotation : (Real.goldenRatio : ℂ) =
    1 + penroseRotation ^ 2 - penroseRotation ^ 3 := by
  have hφ : (Real.goldenRatio : ℂ) ^ 2 = Real.goldenRatio + 1 := by
    exact_mod_cast Real.goldenRatio_sq
  linear_combination (penroseRotation + (Real.goldenRatio : ℂ) - 1) * penroseRotation_sq +
    penroseRotation * hφ

instance : Zero PenroseCoord := ⟨⟨0, 0, 0, 0⟩⟩
instance : One PenroseCoord := ⟨⟨1, 0, 0, 0⟩⟩
instance : Add PenroseCoord :=
  ⟨fun x y => ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2, x.c3 + y.c3⟩⟩
instance : Sub PenroseCoord :=
  ⟨fun x y => ⟨x.c0 - y.c0, x.c1 - y.c1, x.c2 - y.c2, x.c3 - y.c3⟩⟩

def rotate (x : PenroseCoord) : PenroseCoord :=
  ⟨-x.c3, x.c0 + x.c3, x.c1 - x.c3, x.c2 + x.c3⟩

private def scaleByInt (i : ℤ) (x : PenroseCoord) : PenroseCoord :=
  ⟨i * x.c0, i * x.c1, i * x.c2, i * x.c3⟩

instance : Mul PenroseCoord :=
  ⟨fun x y => scaleByInt y.c0 x + scaleByInt y.c1 x.rotate +
    scaleByInt y.c2 x.rotate.rotate + scaleByInt y.c3 x.rotate.rotate.rotate⟩

noncomputable def eval (x : PenroseCoord) : ℂ :=
  x.c0 + x.c1 * penroseRotation + x.c2 * penroseRotation ^ 2 + x.c3 * penroseRotation ^ 3

@[simp] theorem eval_zero : eval 0 = 0 := by
  change eval ⟨0, 0, 0, 0⟩ = 0
  simp [eval]

@[simp] theorem eval_one : eval 1 = 1 := by
  change eval ⟨1, 0, 0, 0⟩ = 1
  simp [eval]

@[simp] theorem eval_add (x y : PenroseCoord) : eval (x + y) = eval x + eval y := by
  change eval ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2, x.c3 + y.c3⟩ = _
  simp only [eval, Int.cast_add]
  ring

@[simp] theorem eval_sub (x y : PenroseCoord) : eval (x - y) = eval x - eval y := by
  change eval ⟨x.c0 - y.c0, x.c1 - y.c1, x.c2 - y.c2, x.c3 - y.c3⟩ = _
  simp only [eval, Int.cast_sub]
  ring

@[simp] theorem eval_rotate (x : PenroseCoord) : x.rotate.eval = x.eval * penroseRotation := by
  simp only [eval, rotate, Int.cast_neg, Int.cast_sub, Int.cast_add]
  linear_combination -(x.c3 : ℂ) * rotation_quartic

private theorem eval_scaleByInt (n : ℤ) (x : PenroseCoord) : (scaleByInt n x).eval = n * x.eval := by
  simp only [eval, scaleByInt, Int.cast_mul]
  ring

@[simp] theorem eval_mul (x y : PenroseCoord) : eval (x * y) = eval x * eval y := by
  change eval (scaleByInt y.c0 x + scaleByInt y.c1 x.rotate +
    scaleByInt y.c2 x.rotate.rotate + scaleByInt y.c3 x.rotate.rotate.rotate) = _
  simp only [eval_add, eval_scaleByInt, eval_rotate]
  unfold eval
  ring

def phi : PenroseCoord := ⟨1, 0, 1, -1⟩

def rotation : PenroseCoord := ⟨0, 1, 0, 0⟩

@[simp] theorem eval_phi : phi.eval = (Real.goldenRatio : ℂ) := by
  rw [goldenRatio_eq_rotation]
  simp [phi, eval, sub_eq_add_neg]

@[simp] theorem eval_rotation : rotation.eval = penroseRotation := by simp [rotation, eval]

def vertex (kite : Bool) : Fin 4 → PenroseCoord :=
  ![0, ⟨1, 0, 1, 0⟩, if kite then phi else 1, ⟨1, 0, 0, -1⟩]

theorem eval_vertex (kite : Bool) (i : Fin 4) :
    (vertex kite i).eval = Complex.equivRealProd.symm (penroseVertex kite false i) := by
  fin_cases i
  · exact eval_zero
  · change (⟨1, 0, 1, 0⟩ : PenroseCoord).eval = ⟨penroseWingX, penroseWingY⟩
    simpa [eval, penroseRotation_sq] using penroseRotation_scaled
  · change eval (if kite then phi else 1) = (penroseAxis kite : ℂ)
    cases kite <;> simp [penroseAxis]
  · change (⟨1, 0, 0, -1⟩ : PenroseCoord).eval = ⟨penroseWingX, -penroseWingY⟩
    have hwing : (Real.goldenRatio : ℂ) * ((Real.goldenRatio : ℂ) - penroseRotation) =
        ⟨penroseWingX, -penroseWingY⟩ := by
      rw [mul_sub, penroseRotation_scaled]
      apply Complex.ext
      · change Real.goldenRatio * Real.goldenRatio - 0 * 0 - penroseWingX = penroseWingX
        unfold penroseWingX
        ring
      · simp
    rw [← hwing]
    simp only [eval, Int.cast_one, Int.cast_zero, Int.cast_neg, zero_mul, add_zero, neg_one_mul]
    have hφ : (Real.goldenRatio : ℂ) ^ 2 = Real.goldenRatio + 1 := by
      exact_mod_cast Real.goldenRatio_sq
    linear_combination -hφ - goldenRatio_eq_rotation - penroseRotation_sq

def turn : ℕ → PenroseCoord
  | 0 => 1
  | n + 1 => (turn n).rotate

@[simp] theorem eval_turn (n : ℕ) : (turn n).eval = penroseRotation ^ n := by
  induction n with
  | zero => simp [turn]
  | succ n ih => rw [turn, eval_rotate, ih, pow_succ]

private def phiInv : PenroseCoord := phi - 1
def shrink : ℕ → PenroseCoord
  | 0 => 1
  | n + 1 => shrink n * phiInv

private def along (s p q : PenroseCoord) : PenroseCoord := p + s * (q - p)
private def bendRatio : PenroseCoord := phiInv * phiInv

@[simp] theorem eval_phiInv : phiInv.eval = ((Real.goldenRatio : ℂ)⁻¹) := by
  simp only [phiInv, eval_sub, eval_one, eval_phi]
  have hφ : (Real.goldenRatio : ℂ) ^ 2 = Real.goldenRatio + 1 := by
    exact_mod_cast Real.goldenRatio_sq
  have hf : (Real.goldenRatio : ℂ) ≠ 0 := by exact_mod_cast Real.goldenRatio_ne_zero
  field_simp [hf]
  linear_combination hφ

@[simp] theorem eval_shrink (n : ℕ) : (shrink n).eval = ((Real.goldenRatio : ℂ)⁻¹) ^ n := by
  induction n with
  | zero => simp [shrink]
  | succ n ih => rw [shrink, eval_mul, ih, eval_phiInv, pow_succ]

@[simp] theorem eval_bendRatio : bendRatio.eval = ((1 / Real.goldenRatio ^ 2 : ℝ) : ℂ) := by
  simp [bendRatio, div_eq_mul_inv, pow_two]

noncomputable def point (p : PenroseCoord) : Plane := Complex.equivRealProd p.eval

@[simp] theorem point_vertex (kite : Bool) (i : Fin 4) :
    (vertex kite i).point = penroseVertex kite false i := by
  rw [point, eval_vertex, Equiv.apply_symm_apply]

private theorem point_along (s p q : PenroseCoord) {r : ℝ} (hs : s.eval = (r : ℂ)) :
    (along s p q).point = AffineMap.lineMap p.point q.point r := by
  simp only [along, point, eval_add, eval_mul, eval_sub, hs, AffineMap.lineMap_apply_module]
  apply Prod.ext <;>
    simp [Complex.mul_re, Complex.mul_im, Complex.equivRealProd_apply] <;> ring

private theorem point_opposite (p q w : PenroseCoord) :
    (p - w + along (phi * phi) p q).point = penroseOppositeDartWing p.point q.point w.point := by
  rw [penroseOppositeDartWing, ← point_along (phi * phi) p q (r := 2 * penroseWingX)]
  · simp only [point, eval_add, eval_sub]
    rfl
  · have he : 2 * penroseWingX = Real.goldenRatio * Real.goldenRatio := by
      unfold penroseWingX
      ring
    rw [he, Complex.ofReal_mul, eval_mul, eval_phi]

private def longEnds (kite : Bool) (V : Fin 4 → PenroseCoord) (side : Bool) :
    PenroseCoord × PenroseCoord :=
  let w : Fin 4 := if side then 3 else 1
  if kite then (V 0, V w) else (V w, V 0)

private def bend (kite : Bool) (V : Fin 4 → PenroseCoord) (side : Bool) : PenroseCoord :=
  let e := longEnds kite V side
  along bendRatio e.1 e.2

private def childTip (kite : Bool) (V : Fin 4 → PenroseCoord) : PenroseCoord :=
  if kite then along bendRatio (V 2) (V 0) else V 2

private def childQuad (kite : Bool) (V : Fin 4 → PenroseCoord) (kind side : Bool) :
    Fin 4 → PenroseCoord :=
  let tip := childTip kite V
  if kind then
    let root := if kite then V (if side then 3 else 1) else V 0
    let w₁ := if kite then V 2 else bend false V false
    let w₂ := if kite then bend true V side else bend false V true
    ![root, w₁, tip, w₂]
  else
    let root := (longEnds kite V side).1
    let reflex := bend kite V side
    ![root, tip, reflex, root - tip + along (phi * phi) root reflex]

private theorem point_bend (kite : Bool) (V : Fin 4 → PenroseCoord) (side : Bool) :
    (bend kite V side).point = penroseBend kite (point ∘ V) side := by
  rw [bend, point_along _ _ _ eval_bendRatio]
  cases kite <;> rfl

private theorem point_childTip (kite : Bool) (V : Fin 4 → PenroseCoord) :
    (childTip kite V).point = penroseChildTip kite (point ∘ V) := by
  cases kite
  · rfl
  · exact point_along _ _ _ eval_bendRatio

private noncomputable def quadRegion (V : Fin 4 → Plane) : Set Plane :=
  convexHull ℝ ({V 0, V 1, V 2} : Set Plane) ∪ convexHull ℝ ({V 0, V 3, V 2} : Set Plane)

private theorem quadRegion_child (kite : Bool) (V : Fin 4 → PenroseCoord) (kind side : Bool) :
    quadRegion (point ∘ childQuad kite V kind side) =
      if kind then penroseChildKite kite (point ∘ V) side
      else penroseChildDart kite (point ∘ V) side := by
  cases kind
  · cases kite <;> cases side <;>
      simp [quadRegion, childQuad, penroseChildDart, penroseDartFromVertices, longEnds,
        penroseLongEndpoints, point_opposite, point_bend, point_childTip]
  · cases kite <;> cases side <;>
      simp [quadRegion, childQuad, penroseChildKite, point_bend, point_childTip]

structure TileCode where
  kite : Bool
  center : PenroseCoord
  scale : PenroseCoord
  deriving DecidableEq

namespace TileCode

def corners (T : TileCode) (i : Fin 4) : PenroseCoord :=
  T.center + T.scale * vertex T.kite i

noncomputable def region (T : TileCode) : Set Plane := quadRegion (point ∘ T.corners)

def unitChild (kite kind side : Bool) : TileCode :=
  let V := childQuad kite (vertex kite) kind side
  ⟨kind, V 0, (if kind then phiInv else 1) * (V 2 - V 0)⟩

private theorem unitChild_corners : ∀ (kite kind side : Bool),
    let V := childQuad kite (vertex kite) kind side
    let Q := (unitChild kite kind side).corners
    Q 0 = V 0 ∧ Q 2 = V 2 ∧
      ((Q 1 = V 1 ∧ Q 3 = V 3) ∨ (Q 1 = V 3 ∧ Q 3 = V 1)) := by decide

theorem unitChild_scale : ∀ (kite kind side : Bool), ∃ i : Fin 10,
    (unitChild kite kind side).scale = phiInv * turn i.val := by decide

theorem unitChild_region (kite kind side : Bool) :
    (unitChild kite kind side).region =
      if kind then penroseChildKite kite (penroseVertex kite false) side
      else penroseChildDart kite (penroseVertex kite false) side := by
  have hc : point ∘ vertex kite = penroseVertex kite false := funext (point_vertex kite)
  obtain ⟨h0, h2, hw | hw⟩ := unitChild_corners kite kind side
  · rw [← hc, ← quadRegion_child]
    simp only [region, quadRegion, Function.comp_apply, h0, h2, hw.1, hw.2]
  · rw [← hc, ← quadRegion_child]
    simp only [region, quadRegion, Function.comp_apply, h0, h2, hw.1, hw.2, union_comm]

def unit (kite : Bool) : TileCode := ⟨kite, 0, 1⟩

def child (T : TileCode) (kind side : Bool) : TileCode :=
  let Q := unitChild T.kite kind side
  ⟨Q.kite, T.center + T.scale * Q.center, T.scale * Q.scale⟩

def follow (T : TileCode) (path : List (Bool × Bool)) : TileCode :=
  path.foldl (fun Q b => Q.child b.1 b.2) T

private theorem quadRegion_affine (F : Plane ≃ᵃ[ℝ] Plane) (V : Fin 4 → Plane) :
    F '' quadRegion V = quadRegion (F ∘ V) := by
  have himage (i : Fin 4) :
      F '' convexHull ℝ ({V 0, V i, V 2} : Set Plane) =
        convexHull ℝ ({F (V 0), F (V i), F (V 2)} : Set Plane) := by
    change F.toAffineMap '' convexHull ℝ _ = _
    rw [F.toAffineMap.image_convexHull, image_insert_eq, image_pair]
    rfl
  unfold quadRegion
  rw [image_union, himage, himage]
  rfl

theorem corners_point (T : TileCode) (hs : T.scale.eval ≠ 0) (i : Fin 4) :
    (T.corners i).point =
      cartesianSimilarity T.center.eval T.scale.eval hs (penroseVertex T.kite false i) := by
  simp [corners, point, cartesianSimilarity_apply, eval_vertex]

theorem unit_region (kite : Bool) : (unit kite).region = penroseRegion kite false := by
  have h (i : Fin 4) : ((unit kite).corners i).point = penroseVertex kite false i := by
    simp [corners, unit, point, eval_vertex]
  simp only [region, quadRegion, Function.comp_apply, h]
  rfl

theorem region_eq_image (T : TileCode) (hs : T.scale.eval ≠ 0) :
    T.region = cartesianSimilarity T.center.eval T.scale.eval hs '' penroseRegion T.kite false := by
  change quadRegion (point ∘ T.corners) = _ '' quadRegion (penroseVertex T.kite false)
  rw [quadRegion_affine]
  congr 1
  exact funext (T.corners_point hs)

theorem child_region (T : TileCode) (hs : T.scale.eval ≠ 0) (kind side : Bool) :
    (T.child kind side).region =
      cartesianSimilarity T.center.eval T.scale.eval hs '' (unitChild T.kite kind side).region := by
  rw [region, region, quadRegion_affine]
  congr 1
  funext i
  simp only [Function.comp_apply, child, corners, point, cartesianSimilarity_apply, Equiv.symm_apply_apply,
    eval_add, eval_mul]
  congr 1
  ring

theorem norm_rotation : ‖penroseRotation‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [← Complex.normSq_eq_norm_sq, penroseRotation_normSq, one_pow]

theorem norm_unitChild_scale (kite kind side : Bool) :
    ‖(unitChild kite kind side).scale.eval‖ = Real.goldenRatio⁻¹ := by
  obtain ⟨i, hi⟩ := unitChild_scale kite kind side
  rw [hi, eval_mul, eval_phiInv, eval_turn, norm_mul, norm_pow, norm_rotation, one_pow,
    mul_one, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.goldenRatio_pos]

theorem norm_child_scale (T : TileCode) (kind side : Bool) :
    ‖(T.child kind side).scale.eval‖ = ‖T.scale.eval‖ / Real.goldenRatio := by
  simp [child, norm_unitChild_scale, div_eq_mul_inv]

theorem norm_follow_scale (T : TileCode) (path : List (Bool × Bool)) :
    ‖(T.follow path).scale.eval‖ = ‖T.scale.eval‖ / Real.goldenRatio ^ path.length := by
  induction path generalizing T with
  | nil => simp [follow]
  | cons b path ih =>
    change ‖((T.child b.1 b.2).follow path).scale.eval‖ = _
    rw [ih, norm_child_scale, div_div, List.length_cons, pow_succ']

end TileCode

end PenroseCoord

namespace PenroseStage

open PenroseCoord

theorem exists_tile_of_coded_child (S : PenroseStage) (G : S.next.tiling.Cell)
    (Q : TileCode) (c s : ℂ) (hs : s ≠ 0)
    (hn : ‖s‖ * ‖Q.scale.eval‖ = S.next.short)
    (hQ : cartesianSimilarity c s hs '' Q.region = (S.next.tiling.tile G).region)
    (kind side : Bool) :
    ∃ i : S.tiling.Cell, cartesianSimilarity c s hs '' (Q.child kind side).region =
      (S.tiling.tile i).region := by
  let A := S.coarseChart G
  let F := cartesianSimilarity c s hs
  have hq : Q.scale.eval ≠ 0 := by
    intro h
    rw [h, norm_zero, mul_zero] at hn
    exact S.next.short_pos.ne' hn.symm
  let W := cartesianSimilarity Q.center.eval Q.scale.eval hq
  let E := cartesianSimilarity (c + s * Q.center.eval) (s * Q.scale.eval) (mul_ne_zero hs hq)
  have hEW (p : Plane) : F (W p) = E p := by
    simp only [F, W, E, cartesianSimilarity_apply, Equiv.symm_apply_apply]
    congr 1
    ring
  have hnorm : ‖A.scale‖ = ‖s * Q.scale.eval‖ := by
    rw [norm_mul, hn]
    exact A.norm_scale
  have hr : cartesianSimilarity A.center A.scale A.scale_ne '' penroseRegion A.kite A.reflected =
      E '' penroseRegion Q.kite false := by
    change F '' Q.region = cartesianSimilarity A.center A.scale A.scale_ne ''
      penroseRegion A.kite A.reflected at hQ
    rw [← hQ, Q.region_eq_image hq, image_image]
    exact congrArg (fun f => f '' penroseRegion Q.kite false) (funext hEW)
  obtain ⟨hk, hvertices⟩ := penrose_charts_recognize_region A.kite A.reflected Q.kite false
    A.center A.scale _ _ A.scale_ne (mul_ne_zero hs hq) hnorm hr
  have hchildren : penroseFineRegions S.edgeToEdge S.tileChart G =
      penroseChildren Q.kite (E ∘ penroseVertex Q.kite false) := by
    rw [penroseFineRegions_eq_children _ _ _ A]
    rcases hvertices with he | he
    · rw [he, hk]
    · rw [he, penroseChildren_swapWings, hk]
  have hV : F ∘ (W ∘ penroseVertex Q.kite false) = E ∘ penroseVertex Q.kite false :=
    funext fun i => hEW (penroseVertex Q.kite false i)
  have hunit : (TileCode.unitChild Q.kite kind side).region ∈
      penroseChildren Q.kite (penroseVertex Q.kite false) := by
    rw [TileCode.unitChild_region]
    cases kind
    · exact Or.inr ⟨side, rfl⟩
    · exact Or.inl ⟨side, rfl⟩
  have hmem : F '' (Q.child kind side).region ∈ penroseFineRegions S.edgeToEdge S.tileChart G := by
    rw [hchildren, ← hV, ← penroseChildren_affine, ← penroseChildren_affine, Q.child_region hq]
    exact mem_image_of_mem _ (mem_image_of_mem _ hunit)
  obtain ⟨p, _, hp⟩ := hmem
  exact ⟨penroseFinePieceParent S.tileChart p, hp.symm⟩

theorem exists_tile_of_coded_path (S : PenroseStage) (Q : TileCode) (path : List (Bool × Bool))
    (G : (S.level path.length).tiling.Cell) (c s : ℂ) (hs : s ≠ 0)
    (hn : ‖s‖ * ‖Q.scale.eval‖ = (S.level path.length).short)
    (hQ : cartesianSimilarity c s hs '' Q.region = ((S.level path.length).tiling.tile G).region) :
    ∃ i : S.tiling.Cell, cartesianSimilarity c s hs '' (Q.follow path).region =
      (S.tiling.tile i).region := by
  induction path generalizing Q with
  | nil => exact ⟨G, hQ⟩
  | cons b path ih =>
    let U := S.level path.length
    obtain ⟨H, hH⟩ := U.exists_tile_of_coded_child G Q c s hs hn hQ b.1 b.2
    have hs' : ‖s‖ * ‖(Q.child b.1 b.2).scale.eval‖ = U.short := by
      rw [Q.norm_child_scale, ← mul_div_assoc, hn]
      change Real.goldenRatio * U.short / Real.goldenRatio = U.short
      field_simp [Real.goldenRatio_ne_zero]
    exact ih (Q.child b.1 b.2) H hs' hH

end PenroseStage

end MO407222
end MO407222_PenroseExact
section MO407222_PenroseStarWitness

open Set OMA.S_mo_407222

namespace MO407222
namespace PenroseCoord

structure StarCorner where
  kite : Bool
  vertex : Fin 4
  turn : Fin 10
  deriving DecidableEq

def starShapes : Fin 7 → List StarCorner := ![
  [⟨false, 0, 0⟩, ⟨false, 0, 2⟩, ⟨false, 0, 4⟩, ⟨false, 0, 6⟩, ⟨false, 0, 8⟩],
  [⟨false, 0, 0⟩, ⟨false, 0, 2⟩, ⟨false, 0, 4⟩, ⟨true, 1, 9⟩, ⟨true, 3, 5⟩],
  [⟨false, 0, 0⟩, ⟨true, 1, 5⟩, ⟨true, 1, 9⟩, ⟨true, 3, 1⟩, ⟨true, 3, 5⟩],
  [⟨false, 1, 0⟩, ⟨false, 3, 2⟩, ⟨true, 2, 4⟩, ⟨true, 2, 8⟩],
  [⟨false, 1, 0⟩, ⟨false, 3, 8⟩, ⟨true, 0, 3⟩, ⟨true, 0, 5⟩, ⟨true, 2, 4⟩],
  [⟨false, 2, 0⟩, ⟨true, 1, 4⟩, ⟨true, 3, 6⟩],
  [⟨true, 0, 0⟩, ⟨true, 0, 2⟩, ⟨true, 0, 4⟩, ⟨true, 0, 6⟩, ⟨true, 0, 8⟩]
]

def rotatedStar (shape : Fin 7) (r : Fin 10) : List StarCorner :=
  (starShapes shape).map (fun k => {k with turn := k.turn + r})

private structure Certificate where
  center : PenroseCoord
  words : List ℕ

private def decodeWord (w : ℕ) : List (Bool × Bool) :=
  (List.range 6).map fun i =>
    let d := w / 4 ^ (5 - i) % 4
    (d < 2, d % 2 = 1)

private theorem decodeWord_length (w : ℕ) : (decodeWord w).length = 6 := by
  simp [decodeWord]

private def fromKite : Fin 7 → Fin 10 → Certificate := ![
  ![
    ⟨⟨0, 2, -1, 0⟩, [23, 86, 227, 87, 226]⟩,
    ⟨⟨1, 0, 0, 0⟩, [3635, 1378, 1394, 3619, 3618]⟩,
    ⟨⟨0, 2, -1, 0⟩, [23, 86, 227, 87, 226]⟩,
    ⟨⟨1, 0, 0, 0⟩, [3635, 1378, 1394, 3619, 3618]⟩,
    ⟨⟨0, 2, -1, 0⟩, [23, 86, 227, 87, 226]⟩,
    ⟨⟨1, 0, 0, 0⟩, [3635, 1378, 1394, 3619, 3618]⟩,
    ⟨⟨0, 2, -1, 0⟩, [23, 86, 227, 87, 226]⟩,
    ⟨⟨1, 0, 0, 0⟩, [3635, 1378, 1394, 3619, 3618]⟩,
    ⟨⟨0, 2, -1, 0⟩, [23, 86, 227, 87, 226]⟩,
    ⟨⟨1, 0, 0, 0⟩, [3635, 1378, 1394, 3619, 3618]⟩
  ],
  ![
    ⟨⟨1, -3, 5, -3⟩, [339, 1387, 368, 369, 338]⟩,
    ⟨⟨3, -3, 1, 1⟩, [2131, 3615, 2160, 2161, 2130]⟩,
    ⟨⟨-1, 5, -5, 2⟩, [327, 3603, 3632, 3633, 3602]⟩,
    ⟨⟨0, -1, 3, -2⟩, [391, 3778, 3779, 3808, 3809]⟩,
    ⟨⟨3, -4, 4, -1⟩, [954, 902, 944, 945, 903]⟩,
    ⟨⟨1, 2, -2, 1⟩, [198, 255, 240, 241, 250]⟩,
    ⟨⟨-2, 3, 0, -2⟩, [1362, 1363, 3627, 1392, 1393]⟩,
    ⟨⟨2, -3, 4, -2⟩, [1479, 194, 195, 224, 225]⟩,
    ⟨⟨3, 0, -3, 3⟩, [1386, 1350, 1376, 1377, 1351]⟩,
    ⟨⟨-1, 3, -1, -1⟩, [1354, 1414, 1456, 1457, 1415]⟩
  ],
  ![
    ⟨⟨-1, 0, 4, -4⟩, [1472, 1473, 1476, 1477, 202]⟩,
    ⟨⟨4, -6, 5, -1⟩, [350, 336, 337, 340, 341]⟩,
    ⟨⟨1, 3, -4, 2⟩, [1419, 1408, 1409, 1412, 1413]⟩,
    ⟨⟨-2, 2, 2, -3⟩, [0, 1, 4, 5, 346]⟩,
    ⟨⟨3, -6, 6, -2⟩, [2138, 3776, 3777, 3780, 3781]⟩,
    ⟨⟨3, -1, -1, 2⟩, [911, 80, 81, 84, 85]⟩,
    ⟨⟨-2, 6, -4, 1⟩, [783, 528, 529, 532, 533]⟩,
    ⟨⟨1, -4, 7, -4⟩, [907, 896, 897, 900, 901]⟩,
    ⟨⟨4, -3, 1, 1⟩, [206, 192, 193, 196, 197]⟩,
    ⟨⟨0, 5, -6, 3⟩, [16, 17, 20, 21, 238]⟩
  ],
  ![
    ⟨⟨6, -11, 10, -3⟩, [4, 5, 339, 1387]⟩,
    ⟨⟨1, 5, -8, 5⟩, [368, 369, 3635, 1378]⟩,
    ⟨⟨-5, 7, -1, -3⟩, [86, 87, 84, 85]⟩,
    ⟨⟨4, -8, 8, -3⟩, [3635, 3632, 3633, 3619]⟩,
    ⟨⟨3, 2, -6, 5⟩, [0, 1, 23, 86]⟩,
    ⟨⟨-5, 9, -4, -1⟩, [946, 944, 945, 534]⟩,
    ⟨⟨0, -3, 7, -5⟩, [23, 20, 21, 227]⟩,
    ⟨⟨7, -8, 4, 1⟩, [1479, 1476, 1477, 195]⟩,
    ⟨⟨0, 8, -11, 6⟩, [1350, 1351, 1348, 1349]⟩,
    ⟨⟨-2, 0, 5, -5⟩, [1378, 1376, 1377, 1394]⟩
  ],
  ![
    ⟨⟨3, -5, 5, -2⟩, [1377, 1400, 1362, 1351, 1392]⟩,
    ⟨⟨4, -1, -3, 4⟩, [350, 257, 348, 906, 340]⟩,
    ⟨⟨-2, 5, -3, 0⟩, [1387, 1386, 369, 1384, 1376]⟩,
    ⟨⟨1, -6, 10, -6⟩, [4, 346, 344, 350, 337]⟩,
    ⟨⟨4, -3, 0, 2⟩, [368, 3644, 338, 327, 3633]⟩,
    ⟨⟨-2, 7, -6, 2⟩, [1, 92, 911, 346, 84]⟩,
    ⟨⟨-2, 1, 4, -4⟩, [945, 540, 783, 903, 532]⟩,
    ⟨⟨6, -9, 7, -1⟩, [911, 81, 908, 907, 900]⟩,
    ⟨⟨0, 4, -4, 2⟩, [955, 954, 97, 952, 944]⟩,
    ⟨⟨-3, 5, -1, -2⟩, [20, 238, 236, 1479, 225]⟩
  ],
  ![
    ⟨⟨6, -3, -3, 5⟩, [5, 1387, 1384]⟩,
    ⟨⟨-4, 7, -3, -1⟩, [344, 350, 348]⟩,
    ⟨⟨1, -11, 18, -11⟩, [4, 339, 337]⟩,
    ⟨⟨6, -6, 2, 2⟩, [92, 346, 344]⟩,
    ⟨⟨-5, 15, -14, 5⟩, [1, 86, 84]⟩,
    ⟨⟨-2, -1, 7, -6⟩, [92, 911, 908]⟩,
    ⟨⟨8, -11, 7, 0⟩, [0, 23, 21]⟩,
    ⟨⟨2, 5, -9, 6⟩, [236, 1479, 1477]⟩,
    ⟨⟨-8, 10, -1, -5⟩, [20, 227, 225]⟩,
    ⟨⟨5, -8, 7, -2⟩, [1356, 238, 236]⟩
  ],
  ![
    ⟨⟨3, -3, 2, 0⟩, [0, 5, 16, 21, 1384]⟩,
    ⟨⟨1, -1, 2, -1⟩, [92, 344, 908, 348, 904]⟩,
    ⟨⟨3, -3, 2, 0⟩, [0, 5, 16, 21, 1384]⟩,
    ⟨⟨1, -1, 2, -1⟩, [92, 344, 908, 348, 904]⟩,
    ⟨⟨3, -3, 2, 0⟩, [0, 5, 16, 21, 1384]⟩,
    ⟨⟨1, -1, 2, -1⟩, [92, 344, 908, 348, 904]⟩,
    ⟨⟨3, -3, 2, 0⟩, [0, 5, 16, 21, 1384]⟩,
    ⟨⟨1, -1, 2, -1⟩, [92, 344, 908, 348, 904]⟩,
    ⟨⟨3, -3, 2, 0⟩, [0, 5, 16, 21, 1384]⟩,
    ⟨⟨1, -1, 2, -1⟩, [92, 344, 908, 348, 904]⟩
  ]
]

private def fromDart : Fin 7 → Fin 10 → Certificate := ![
  ![
    ⟨⟨1, 0, 0, 0⟩, [3891, 2594, 2610, 3875, 3874]⟩,
    ⟨⟨0, 2, -2, 1⟩, [23, 86, 227, 87, 226]⟩,
    ⟨⟨1, 0, 0, 0⟩, [3891, 2594, 2610, 3875, 3874]⟩,
    ⟨⟨0, 2, -2, 1⟩, [23, 86, 227, 87, 226]⟩,
    ⟨⟨1, 0, 0, 0⟩, [3891, 2594, 2610, 3875, 3874]⟩,
    ⟨⟨0, 2, -2, 1⟩, [23, 86, 227, 87, 226]⟩,
    ⟨⟨1, 0, 0, 0⟩, [3891, 2594, 2610, 3875, 3874]⟩,
    ⟨⟨0, 2, -2, 1⟩, [23, 86, 227, 87, 226]⟩,
    ⟨⟨1, 0, 0, 0⟩, [3891, 2594, 2610, 3875, 3874]⟩,
    ⟨⟨0, 2, -2, 1⟩, [23, 86, 227, 87, 226]⟩
  ],
  ![
    ⟨⟨0, -1, 3, -2⟩, [2695, 194, 195, 224, 225]⟩,
    ⟨⟨4, -3, 0, 2⟩, [2602, 2566, 2592, 2593, 2567]⟩,
    ⟨⟨-1, 4, -3, 1⟩, [2570, 2054, 2080, 2081, 2055]⟩,
    ⟨⟨-1, 0, 3, -3⟩, [339, 2603, 368, 369, 338]⟩,
    ⟨⟨3, -4, 3, -1⟩, [3155, 3871, 3184, 3185, 3154]⟩,
    ⟨⟨1, 3, -5, 3⟩, [327, 3859, 3888, 3889, 3858]⟩,
    ⟨⟨-1, 1, 1, -2⟩, [391, 4034, 4035, 4064, 4065]⟩,
    ⟨⟨1, -3, 4, -2⟩, [954, 902, 944, 945, 903]⟩,
    ⟨⟨1, 1, -2, 2⟩, [3011, 3055, 3040, 3041, 3010]⟩,
    ⟨⟨-2, 5, -3, 0⟩, [2578, 2579, 2608, 2609, 3883]⟩
  ],
  ![
    ⟨⟨-2, 0, 4, -4⟩, [907, 896, 897, 900, 901]⟩,
    ⟨⟨3, -4, 3, 0⟩, [3018, 192, 193, 196, 197]⟩,
    ⟨⟨2, 2, -5, 4⟩, [16, 17, 20, 21, 238]⟩,
    ⟨⟨-3, 4, 0, -2⟩, [2688, 2689, 2692, 2693, 202]⟩,
    ⟨⟨2, -5, 6, -3⟩, [350, 336, 337, 340, 341]⟩,
    ⟨⟨2, 1, -3, 3⟩, [2143, 2048, 2049, 2052, 2053]⟩,
    ⟨⟨-3, 5, -2, -1⟩, [0, 1, 4, 5, 346]⟩,
    ⟨⟨1, -4, 6, -4⟩, [3162, 4032, 4033, 4036, 4037]⟩,
    ⟨⟨3, -3, 1, 1⟩, [911, 80, 81, 84, 85]⟩,
    ⟨⟨-1, 5, -6, 3⟩, [783, 528, 529, 532, 533]⟩
  ],
  ![
    ⟨⟨5, -9, 8, -2⟩, [2695, 2692, 2693, 195]⟩,
    ⟨⟨4, 2, -8, 7⟩, [2566, 2567, 2564, 2565]⟩,
    ⟨⟨-4, 5, 0, -3⟩, [2594, 2592, 2593, 2610]⟩,
    ⟨⟨2, -8, 11, -6⟩, [4, 5, 339, 2603]⟩,
    ⟨⟨4, 0, -5, 5⟩, [368, 369, 3891, 2594]⟩,
    ⟨⟨-5, 10, -7, 1⟩, [86, 87, 84, 85]⟩,
    ⟨⟨1, -5, 8, -5⟩, [3891, 3888, 3889, 3875]⟩,
    ⟨⟨5, -3, -2, 4⟩, [0, 1, 23, 86]⟩,
    ⟨⟨-4, 10, -9, 3⟩, [946, 944, 945, 534]⟩,
    ⟨⟨-3, 2, 3, -4⟩, [23, 20, 21, 227]⟩
  ],
  ![
    ⟨⟨3, -8, 9, -4⟩, [911, 81, 908, 907, 900]⟩,
    ⟨⟨1, 2, -4, 3⟩, [955, 954, 97, 952, 944]⟩,
    ⟨⟨-3, 7, -5, 1⟩, [20, 238, 236, 2695, 225]⟩,
    ⟨⟨1, -3, 5, -3⟩, [2593, 2616, 2578, 2567, 2608]⟩,
    ⟨⟨5, -5, 1, 2⟩, [350, 257, 348, 906, 340]⟩,
    ⟨⟨-1, 5, -5, 2⟩, [2603, 2602, 369, 2600, 2592]⟩,
    ⟨⟨-3, 0, 6, -6⟩, [4, 346, 344, 350, 337]⟩,
    ⟨⟨4, -5, 3, 0⟩, [368, 3900, 338, 327, 3889]⟩,
    ⟨⟨0, 5, -7, 4⟩, [1, 92, 911, 346, 84]⟩,
    ⟨⟨-4, 5, -1, -2⟩, [945, 540, 783, 903, 532]⟩
  ],
  ![
    ⟨⟨5, -1, -5, 6⟩, [236, 2695, 2693]⟩,
    ⟨⟨-8, 15, -10, 1⟩, [20, 227, 225]⟩,
    ⟨⟨2, -6, 8, -4⟩, [2572, 238, 236]⟩,
    ⟨⟨7, -8, 3, 2⟩, [5, 2603, 2600]⟩,
    ⟨⟨-3, 8, -7, 2⟩, [344, 350, 348]⟩,
    ⟨⟨-6, 0, 11, -11⟩, [4, 339, 337]⟩,
    ⟨⟨5, -8, 6, -1⟩, [92, 346, 344]⟩,
    ⟨⟨0, 10, -15, 9⟩, [1, 86, 84]⟩,
    ⟨⟨-5, 5, 1, -4⟩, [92, 911, 908]⟩,
    ⟨⟨5, -11, 11, -4⟩, [0, 23, 21]⟩
  ],
  ![
    ⟨⟨0, 0, 1, -1⟩, [92, 344, 908, 348, 904]⟩,
    ⟨⟨2, -3, 3, -1⟩, [0, 5, 16, 21, 2600]⟩,
    ⟨⟨0, 0, 1, -1⟩, [92, 344, 908, 348, 904]⟩,
    ⟨⟨2, -3, 3, -1⟩, [0, 5, 16, 21, 2600]⟩,
    ⟨⟨0, 0, 1, -1⟩, [92, 344, 908, 348, 904]⟩,
    ⟨⟨2, -3, 3, -1⟩, [0, 5, 16, 21, 2600]⟩,
    ⟨⟨0, 0, 1, -1⟩, [92, 344, 908, 348, 904]⟩,
    ⟨⟨2, -3, 3, -1⟩, [0, 5, 16, 21, 2600]⟩,
    ⟨⟨0, 0, 1, -1⟩, [92, 344, 908, 348, 904]⟩,
    ⟨⟨2, -3, 3, -1⟩, [0, 5, 16, 21, 2600]⟩
  ]
]

private def certificate (kite : Bool) : Fin 7 → Fin 10 → Certificate :=
  if kite then fromKite else fromDart

private def coefficientSize (p : PenroseCoord) : ℕ :=
  p.c0.natAbs + p.c1.natAbs + p.c2.natAbs + p.c3.natAbs

private theorem norm_eval_le_coefficientSize (p : PenroseCoord) :
    ‖p.eval‖ ≤ (coefficientSize p : ℝ) := by
  calc
    ‖p.eval‖ ≤ ‖(p.c0 : ℂ)‖ + ‖(p.c1 : ℂ) * penroseRotation‖ +
        ‖(p.c2 : ℂ) * penroseRotation ^ 2‖ + ‖(p.c3 : ℂ) * penroseRotation ^ 3‖ := by
      unfold eval
      exact (norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
    _ = (coefficientSize p : ℝ) := by
      simp [coefficientSize, Complex.norm_intCast, TileCode.norm_rotation, Nat.cast_natAbs]

private theorem certificate_size_le (kite : Bool) (shape : Fin 7) (r : Fin 10) :
    coefficientSize (certificate kite shape r).center ≤ 41 := by
  cases kite <;> fin_cases shape <;> fin_cases r <;> decide

private def checks (kite : Bool) (shape : Fin 7) (r : Fin 10) : Bool :=
  let cert := certificate kite shape r
  (rotatedStar shape r).all fun k =>
    cert.words.any fun w =>
      let Q := (TileCode.unit kite).follow (decodeWord w)
      decide (Q.kite = k.kite ∧ Q.corners k.vertex = cert.center ∧
        Q.scale = shrink 6 * turn k.turn.val)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem certificates_valid (kite : Bool) (shape : Fin 7) (r : Fin 10) :
    checks kite shape r = true := by
  cases kite <;> fin_cases shape <;> fin_cases r <;> decide

theorem star_has_coded_paths (kite : Bool) (shape : Fin 7) (r : Fin 10) :
    ∃ p : PenroseCoord, ‖p.eval‖ ≤ 41 ∧ ∀ k ∈ rotatedStar shape r,
      ∃ path : List (Bool × Bool), path.length = 6 ∧
        let Q := (TileCode.unit kite).follow path
        Q.kite = k.kite ∧ Q.corners k.vertex = p ∧ Q.scale = shrink 6 * turn k.turn.val := by
  refine ⟨(certificate kite shape r).center,
    (norm_eval_le_coefficientSize _).trans (by exact_mod_cast certificate_size_le kite shape r), ?_⟩
  intro k hk
  have h := certificates_valid kite shape r
  unfold checks at h
  obtain ⟨w, _, hw⟩ := List.any_eq_true.mp (List.all_eq_true.mp h k hk)
  exact ⟨decodeWord w, decodeWord_length w, of_decide_eq_true hw⟩

noncomputable def StarCorner.regionAt (k : StarCorner) (p s : ℂ) : Set Plane :=
  (fun x => Complex.equivRealProd (p + (s * penroseRotation ^ k.turn.val) *
    (Complex.equivRealProd.symm x -
      Complex.equivRealProd.symm (penroseVertex k.kite false k.vertex)))) ''
    penroseRegion k.kite false

end PenroseCoord

namespace PenroseStage

open PenroseCoord

theorem realizes_coded_star (S : PenroseStage) (G : (S.level 6).tiling.Cell)
    (shape : Fin 7) (r : Fin 10) :
    ∃ p : ℂ, ‖p - ((S.level 6).tileChart G).center‖ ≤ 41 * (S.level 6).short ∧
      ∀ k ∈ rotatedStar shape r, ∃ i : S.tiling.Cell,
      (S.tiling.tile i).region = k.regionAt p
        (((S.level 6).tileChart G).scale * ((Real.goldenRatio : ℂ)⁻¹) ^ 6) := by
  let K := (S.level 6).tileChart G
  let F := K.affine
  obtain ⟨p, hpNorm, hp⟩ := star_has_coded_paths K.kite shape r
  refine ⟨K.center + K.scale * p.eval, ?_, ?_⟩
  · change ‖K.center + K.scale * p.eval - K.center‖ ≤ _
    rw [add_sub_cancel_left, norm_mul, K.norm_scale, mul_comm (41 : ℝ)]
    exact mul_le_mul_of_nonneg_left hpNorm (S.level 6).short_pos.le
  intro k hk
  obtain ⟨path, hl, hkind, hcorner, hscale⟩ := hp k hk
  let Q := (TileCode.unit K.kite).follow path
  have hnorm : ‖K.scale‖ * ‖(TileCode.unit K.kite).scale.eval‖ = (S.level 6).short := by
    simp only [TileCode.unit, eval_one, norm_one, mul_one, K.norm_scale]
  have hroot : F '' (TileCode.unit K.kite).region = ((S.level 6).tiling.tile G).region := by
    rw [TileCode.unit_region, K.region_eq]
    congr 1
    cases K.reflected <;>
      simp [penroseRegion, union_comm]
  have hpath (n : ℕ) (hlen : path.length = n) (H : (S.level n).tiling.Cell)
      (hn : ‖K.scale‖ * ‖(TileCode.unit K.kite).scale.eval‖ = (S.level n).short)
      (hr : F '' (TileCode.unit K.kite).region = ((S.level n).tiling.tile H).region) :
      ∃ i : S.tiling.Cell, F '' Q.region = (S.tiling.tile i).region := by
    subst n
    exact S.exists_tile_of_coded_path (TileCode.unit K.kite) path H K.center K.scale K.scale_ne hn hr
  obtain ⟨i, hi⟩ := hpath 6 hl G hnorm hroot
  let f : ℂ := ((Real.goldenRatio : ℂ)⁻¹) ^ 6
  have hscale' : Q.scale.eval = f * penroseRotation ^ k.turn.val := by
    change Q.scale = _ at hscale
    rw [hscale, eval_mul, eval_shrink, eval_turn]
  have hf : f ≠ 0 := by
    apply pow_ne_zero _ (inv_ne_zero _)
    exact_mod_cast Real.goldenRatio_ne_zero
  have hrot : penroseRotation ≠ 0 := norm_ne_zero_iff.mp (by rw [TileCode.norm_rotation]; exact one_ne_zero)
  have hQne : Q.scale.eval ≠ 0 := by
    rw [hscale']
    exact mul_ne_zero hf (pow_ne_zero _ hrot)
  have hkQ : Q.kite = k.kite := hkind
  have hp' : Q.center.eval + Q.scale.eval *
      Complex.equivRealProd.symm (penroseVertex k.kite false k.vertex) = p.eval := by
    have he := congrArg eval hcorner
    change eval (Q.corners k.vertex) = eval p at he
    simpa only [TileCode.corners, eval_add, eval_mul, eval_vertex, hkQ] using he
  refine ⟨i, ?_⟩
  rw [← hi, Q.region_eq_image hQne, image_image, hkQ]
  unfold StarCorner.regionAt
  congr 1
  funext x
  simp only [F, PenroseTileChart.affine, cartesianSimilarity_apply, Equiv.symm_apply_apply]
  congr 1
  rw [← hp', hscale']
  ring

end PenroseStage
end MO407222
end MO407222_PenroseStarWitness
section MO407222_PenroseLocalRecurrence

open Set OMA.S_mo_407222

namespace MO407222

open PenroseCoord

private theorem rotation_pow_add (a b : Fin 10) :
    penroseRotation ^ (a + b).val = penroseRotation ^ a.val * penroseRotation ^ b.val := by
  rw [← pow_add, Fin.val_add]
  conv_rhs => rw [← Nat.mod_add_div (a.val + b.val) 10]
  rw [pow_add, pow_mul, penroseRotation_tenth, one_pow, mul_one]

private theorem axis_eq_of_regionAt (S : PenroseStage) (i : S.tiling.Cell)
    (k : StarCorner) (p s : ℂ) (hs : ‖s‖ = S.short)
    (h : (S.tiling.tile i).region = k.regionAt p s) :
    (S.tileChart i).scale = s * penroseRotation ^ k.turn.val := by
  let K := S.tileChart i
  let z := s * penroseRotation ^ k.turn.val
  let c := p - z * Complex.equivRealProd.symm (penroseVertex k.kite false k.vertex)
  have hnorm : ‖z‖ = S.short := by
    simp [z, hs, TileCode.norm_rotation]
  have hzne : z ≠ 0 := by
    rw [← norm_ne_zero_iff, hnorm]
    exact S.short_pos.ne'
  let F := cartesianSimilarity c z hzne
  have he : k.regionAt p s = F '' penroseRegion k.kite false := by
    unfold StarCorner.regionAt
    congr 1
    funext x
    simp only [F, cartesianSimilarity_apply, c, z]
    congr 1
    ring
  have hr := K.region_eq.symm.trans (h.trans he)
  obtain ⟨hk, hv⟩ := penrose_charts_recognize_region K.kite K.reflected k.kite false
    K.center K.scale c z K.scale_ne hzne (K.norm_scale.trans hnorm.symm) hr
  have hax (a : Fin 4) (ha : a = 0 ∨ a = 2) :
      K.affine (penroseVertex K.kite K.reflected a) = F (penroseVertex k.kite false a) := by
    rcases hv with hv | hv
    · exact congrFun hv a
    · have hswap : Equiv.swap (1 : Fin 4) 3 a = a := by rcases ha with rfl | rfl <;> decide
      simpa only [Function.comp_apply, hswap, PenroseTileChart.affine, F] using congrFun hv a
  have h0 := congrArg Complex.equivRealProd.symm (hax 0 (Or.inl rfl))
  have h2 := congrArg Complex.equivRealProd.symm (hax 2 (Or.inr rfl))
  have hzero : Complex.equivRealProd.symm 0 = 0 := rfl
  simp only [PenroseTileChart.affine, F, penroseVertex_zero, cartesianSimilarity_apply,
    Equiv.symm_apply_apply, hzero, mul_zero, add_zero] at h0
  simp only [PenroseTileChart.affine, F, penroseVertex_two, cartesianSimilarity_apply,
    Equiv.symm_apply_apply, hk] at h2
  rw [h0] at h2
  have hpos : (penroseAxis k.kite : ℂ) ≠ 0 := by exact_mod_cast (penroseAxis_pos k.kite).ne'
  exact mul_right_cancel₀ hpos (add_left_cancel h2)

private theorem reference_region_norm_le (kite reflected : Bool) {x : Plane}
    (hx : x ∈ penroseRegion kite reflected) :
    ‖Complex.equivRealProd.symm x‖ ≤ Real.goldenRatio := by
  let E := Complex.equivRealProdLm.symm.toLinearMap
  let U := E ⁻¹' Metric.closedBall (0 : ℂ) Real.goldenRatio
  have hU : Convex ℝ U := (convex_closedBall _ _).linear_preimage E
  have hwing : ‖(⟨penroseWingX, penroseWingY⟩ : ℂ)‖ = Real.goldenRatio := by
    rw [← penroseRotation_scaled, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.goldenRatio_pos, TileCode.norm_rotation, mul_one]
  have hwing' : ‖(⟨penroseWingX, -penroseWingY⟩ : ℂ)‖ = Real.goldenRatio := by
    rw [← hwing]
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have hcorner (i : Fin 4) : penroseVertex kite reflected i ∈ U := by
    change E (penroseVertex kite reflected i) ∈ Metric.closedBall (0 : ℂ) Real.goldenRatio
    rw [Metric.mem_closedBall, dist_zero_right]
    change ‖Complex.equivRealProd.symm (penroseVertex kite reflected i)‖ ≤ Real.goldenRatio
    fin_cases i
    · change ‖(0 : ℂ)‖ ≤ _
      simpa only [norm_zero] using Real.goldenRatio_pos.le
    · cases reflected
      · exact hwing.le
      · exact hwing'.le
    · change ‖(penroseAxis kite : ℂ)‖ ≤ _
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (penroseAxis_pos kite)]
      cases kite
      · exact Real.one_lt_goldenRatio.le
      · exact le_rfl
    · cases reflected
      · exact hwing'.le
      · exact hwing.le
  have hhalf (w : Fin 4) : penroseHalf kite reflected w ⊆ U := by
    apply convexHull_min _ hU
    intro p hp
    simp only [mem_insert_iff, mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl
    · exact hcorner 0
    · exact hcorner w
    · exact hcorner 2
  rw [penroseRegion_eq_halves] at hx
  have hUmem : E x ∈ Metric.closedBall (0 : ℂ) Real.goldenRatio :=
    union_subset (hhalf 1) (hhalf 3) hx
  rw [Metric.mem_closedBall, dist_zero_right] at hUmem
  exact hUmem

private theorem dist_from_chart_center_le (S : PenroseStage) (i : S.tiling.Cell) (y : ℂ)
    (hy : Complex.equivRealProd y ∈ (S.tiling.tile i).region) :
    ‖y - (S.tileChart i).center‖ ≤ Real.goldenRatio * S.short := by
  let K := S.tileChart i
  rw [K.region_eq] at hy
  obtain ⟨x, hx, he⟩ := hy
  have hcomplex := congrArg Complex.equivRealProd.symm he
  simp only [PenroseTileChart.affine, cartesianSimilarity_apply, Equiv.symm_apply_apply] at hcomplex
  change ‖y - K.center‖ ≤ _
  rw [← hcomplex, add_sub_cancel_left, norm_mul, K.norm_scale, mul_comm Real.goldenRatio S.short]
  exact mul_le_mul_of_nonneg_left (reference_region_norm_le _ _ hx) S.short_pos.le

private theorem star_point_mem (k : StarCorner) (p s : ℂ) :
    Complex.equivRealProd p ∈ k.regionAt p s := by
  have hk : penroseVertex k.kite false k.vertex ∈ penroseRegion k.kite false := by
    let v := penroseVertex k.kite false
    have h₁ : convexHull ℝ ({v 0, v 1, v 2} : Set Plane) ⊆ penroseRegion k.kite false :=
      penroseHalf_subset_region k.kite false (Or.inl rfl)
    have h₃ : convexHull ℝ ({v 0, v 3, v 2} : Set Plane) ⊆ penroseRegion k.kite false :=
      penroseHalf_subset_region k.kite false (Or.inr rfl)
    change v k.vertex ∈ _
    generalize k.vertex = i
    fin_cases i
    · exact h₁ (subset_convexHull ℝ _ (by simp))
    · exact h₁ (subset_convexHull ℝ _ (by simp))
    · exact h₁ (subset_convexHull ℝ _ (by simp))
    · exact h₃ (subset_convexHull ℝ _ (by simp))
  refine ⟨_, hk, ?_⟩
  simp only [sub_self, mul_zero, add_zero]

private theorem star_region_translate (k : StarCorner) (p q s : ℂ) :
    (fun x : Plane => Complex.equivRealProd (q - p) + x) '' k.regionAt p s = k.regionAt q s := by
  unfold StarCorner.regionAt
  rw [image_image]
  congr 1
  funext x
  let z := s * penroseRotation ^ k.turn.val *
    (Complex.equivRealProd.symm x -
      Complex.equivRealProd.symm (penroseVertex k.kite false k.vertex))
  change Complex.equivRealProdLm (q - p) + Complex.equivRealProdLm (p + z) =
    Complex.equivRealProdLm (q + z)
  rw [← map_add]
  congr 1
  ring

namespace PenroseStage

theorem realizes_coded_star_with_axis (S : PenroseStage) (G : (S.level 6).tiling.Cell)
    (base : S.tiling.Cell) (shape : Fin 7) (r : Fin 10) :
    ∃ p : ℂ, ‖p - ((S.level 6).tileChart G).center‖ ≤ 41 * (S.level 6).short ∧
      ∀ k ∈ rotatedStar shape r, ∃ i : S.tiling.Cell,
        (S.tiling.tile i).region = k.regionAt p (S.tileChart base).scale := by
  let K := (S.level 6).tileChart G
  let s : ℂ := K.scale * ((Real.goldenRatio : ℂ)⁻¹) ^ 6
  have hs : ‖s‖ = S.short := by
    simp only [s, norm_mul, norm_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.goldenRatio_pos, K.norm_scale, S.level_short, inv_pow]
    field_simp [Real.goldenRatio_ne_zero]
  let k₀ : StarCorner := ⟨false, 0, 0⟩
  obtain ⟨p₀, _, hp₀⟩ := S.realizes_coded_star G 0 0
  obtain ⟨j, hj⟩ := hp₀ k₀ (by decide)
  have hjaxis : (S.tileChart j).scale = s := by
    simpa [k₀] using axis_eq_of_regionAt S j k₀ p₀ s hs hj
  obtain ⟨n, hn⟩ := S.scale_eq_mul_pow j base
  rw [hjaxis] at hn
  obtain ⟨p, hp, hp'⟩ := S.realizes_coded_star G shape (r + n)
  refine ⟨p, hp, ?_⟩
  intro k hk
  let l : StarCorner := {k with turn := k.turn + n}
  have hl : l ∈ rotatedStar shape (r + n) := by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hk
    exact List.mem_map.mpr ⟨a, ha, by simp only [l, add_assoc]⟩
  obtain ⟨i, hi⟩ := hp' l hl
  refine ⟨i, hi.trans ?_⟩
  unfold StarCorner.regionAt
  change _ '' penroseRegion k.kite false = _ '' penroseRegion k.kite false
  rw [hn]
  congr 1
  funext x
  simp only [l, rotation_pow_add]
  congr 1
  ring

theorem realizes_coded_star_near (S : PenroseStage) (base : S.tiling.Cell)
    (shape : Fin 7) (r : Fin 10) (y : ℂ) :
    ∃ p : ℂ, ‖p - y‖ ≤ (41 + Real.goldenRatio) * Real.goldenRatio ^ 6 * S.short ∧
      ∀ k ∈ rotatedStar shape r, ∃ i : S.tiling.Cell,
        (S.tiling.tile i).region = k.regionAt p (S.tileChart base).scale := by
  let T := S.level 6
  have hcover : Complex.equivRealProd y ∈ ⋃ i : T.tiling.Cell, (T.tiling.tile i).region := by
    rw [T.tiling.covers]
    exact mem_univ _
  obtain ⟨G, hG⟩ := mem_iUnion.mp hcover
  obtain ⟨p, hp, hstar⟩ := S.realizes_coded_star_with_axis G base shape r
  refine ⟨p, ?_, hstar⟩
  let c := (T.tileChart G).center
  calc
    ‖p - y‖ ≤ ‖p - c‖ + ‖y - c‖ := by
      rw [norm_sub_rev y c]
      simpa only [sub_add_sub_cancel] using (norm_add_le (p - c) (c - y))
    _ ≤ 41 * T.short + Real.goldenRatio * T.short :=
      add_le_add hp (dist_from_chart_center_le T G y hG)
    _ = _ := by
      change 41 * (S.level 6).short + Real.goldenRatio * (S.level 6).short = _
      rw [S.level_short]
      ring

theorem linearlyRepetitive_of_ball_star_cover (S : PenroseStage) {η : ℝ} (hη : 0 < η)
    (hcover : ∀ (n : ℕ) (x : Plane), ∃ (base : (S.level n).tiling.Cell) (p : ℂ)
      (shape : Fin 7) (r : Fin 10), ∀ G : (S.level n).tiling.Cell,
      (((S.level n).tiling.tile G).region ∩ Metric.closedBall x (η * (S.level n).short)).Nonempty →
      ∃ k ∈ rotatedStar shape r, ((S.level n).tiling.tile G).region =
        k.regionAt p ((S.level n).tileChart base).scale) :
    LinearlyRepetitive S.tiling := by
  let A := (41 + Real.goldenRatio) * Real.goldenRatio ^ 6
  have hφ := Real.goldenRatio_pos
  refine S.linearlyRepetitive_of_coarse_ball_copies hη (C := A + 2 * Real.goldenRatio) (by positivity) ?_
  intro n x y
  let T := S.level n
  let X := Complex.equivRealProd.symm x
  let Y := Complex.equivRealProd.symm y
  obtain ⟨base, p, shape, r, hstar⟩ := hcover n x
  obtain ⟨q, hq, hcopies⟩ := T.realizes_coded_star_near base shape r Y
  let u := Complex.equivRealProd (q - p)
  have hX : x ∈ ⋃ G : T.tiling.Cell, (T.tiling.tile G).region := by
    rw [T.tiling.covers]
    exact mem_univ _
  obtain ⟨G, hxG⟩ := mem_iUnion.mp hX
  have hxBall : x ∈ Metric.closedBall x (η * T.short) := Metric.mem_closedBall_self
    (mul_nonneg hη.le T.short_pos.le)
  obtain ⟨k, _, hk⟩ := hstar G ⟨x, hxG, hxBall⟩
  have hpG : Complex.equivRealProd p ∈ (T.tiling.tile G).region := by
    rw [hk]
    exact star_point_mem k p _
  have hxG' : Complex.equivRealProd X ∈ (T.tiling.tile G).region := by
    rw [show Complex.equivRealProd X = x from Equiv.apply_symm_apply _ _]
    exact hxG
  let c := (T.tileChart G).center
  have hXp : ‖X - p‖ ≤ 2 * Real.goldenRatio * T.short := by
    calc
      ‖X - p‖ ≤ ‖X - c‖ + ‖p - c‖ := by
        rw [norm_sub_rev p c]
        simpa only [sub_add_sub_cancel] using norm_add_le (X - c) (c - p)
      _ ≤ _ := by
        linarith [dist_from_chart_center_le T G X hxG', dist_from_chart_center_le T G p hpG]
  refine ⟨u, ?_, ?_⟩
  · rw [dist_eq_norm]
    change ‖Complex.equivRealProdLm (q - p) + Complex.equivRealProdLm X - Complex.equivRealProdLm Y‖ ≤ _
    rw [← map_add, ← map_sub]
    calc
      _ ≤ ‖q - p + X - Y‖ := Complex.equivRealProd_apply_le _
      _ ≤ ‖q - Y‖ + ‖X - p‖ := by
        rw [show q - p + X - Y = (q - Y) + (X - p) by ring]
        exact norm_add_le _ _
      _ ≤ _ := by
        rw [add_mul]
        exact add_le_add hq hXp
  · intro H hH
    obtain ⟨a, ha, haH⟩ := hstar H hH
    obtain ⟨J, hJ⟩ := hcopies a ha
    exact ⟨J, by rw [haH, star_region_translate, ← hJ]⟩

end PenroseStage
end MO407222
end MO407222_PenroseLocalRecurrence
section MO407222_PenroseStarEnumeration

open Set OMA.S_mo_407222

namespace MO407222

theorem penroseRotation_eq_exp :
    penroseRotation = Complex.exp ((↑(Real.pi / 5) : ℂ) * Complex.I) := by
  let z := Complex.exp ((↑(Real.pi / 5) : ℂ) * Complex.I)
  have hRe : penroseRotation.re = z.re := by
    change Real.goldenRatio / 2 = z.re
    rw [show z.re = Real.cos (Real.pi / 5) from Complex.exp_ofReal_mul_I_re _, Real.cos_pi_div_five]
    unfold Real.goldenRatio
    ring
  have hsim : 0 ≤ z.im := by
    rw [show z.im = Real.sin (Real.pi / 5) from Complex.exp_ofReal_mul_I_im _]
    exact Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
  have hrim : 0 ≤ penroseRotation.im := div_nonneg penroseWingY_pos.le Real.goldenRatio_pos.le
  have hz : Complex.normSq z = 1 := by
    rw [Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow]
  have hrot := penroseRotation_normSq
  simp only [Complex.normSq_apply] at hz hrot
  rw [hRe] at hrot
  have hIm : penroseRotation.im = z.im := by
    apply (sq_eq_sq₀ hrim hsim).mp
    nlinarith only [hz, hrot]
  exact Complex.ext hRe hIm

theorem penroseRotation_isPrimitiveRoot : IsPrimitiveRoot penroseRotation 10 := by
  rw [penroseRotation_eq_exp]
  convert Complex.isPrimitiveRoot_exp 10 (by decide) using 2
  push_cast
  ring

theorem penroseRotation_pow_injective :
    Function.Injective (fun k : Fin 10 => penroseRotation ^ k.val) := by
  intro i j h
  exact Fin.ext (penroseRotation_isPrimitiveRoot.pow_inj i.isLt j.isLt h)

namespace PenroseCoord

namespace StarCorner

def firstRay (k : StarCorner) : Fin 10 :=
  penroseEdgeTurn k.kite false (k.vertex - 1) + 5 + k.turn

def lastRay (k : StarCorner) : Fin 10 :=
  penroseEdgeTurn k.kite false k.vertex + k.turn

def width (k : StarCorner) : ℕ :=
  if k.kite then ![2, 2, 4, 2] k.vertex else ![2, 1, 6, 1] k.vertex

def firstShort (k : StarCorner) : Bool := decide (k.vertex = 2 ∨ k.vertex = 3)
def lastShort (k : StarCorner) : Bool := decide (k.vertex = 1 ∨ k.vertex = 2)

def mark (k : StarCorner) : Bool := penroseVertexMark k.kite k.vertex

theorem width_pos (k : StarCorner) : 0 < k.width := by
  obtain ⟨kite, vertex, _⟩ := k
  cases kite <;> fin_cases vertex <;> norm_num [width]

theorem lastRay_eq (k : StarCorner) : k.lastRay = k.firstRay + ⟨k.width % 10, by omega⟩ := by
  obtain ⟨kite, vertex, turn⟩ := k
  cases kite <;> fin_cases vertex <;> fin_cases turn <;> decide

def compatible (a b : StarCorner) : Bool :=
  (a.lastShort == b.firstShort) && (a.mark == b.mark) && (!a.lastShort || a.kite || b.kite)

end StarCorner

private def starts (ray : Fin 10) : List StarCorner :=
  [false, true].flatMap fun kite =>
    (List.finRange 4).map fun vertex =>
      let k : StarCorner := ⟨kite, vertex, 0⟩
      {k with turn := ray - k.firstRay}

private theorem mem_starts (k : StarCorner) : k ∈ starts k.firstRay := by
  obtain ⟨kite, vertex, turn⟩ := k
  apply List.mem_flatMap.mpr
  refine ⟨kite, by cases kite <;> simp, List.mem_map.mpr ?_⟩
  refine ⟨vertex, List.mem_finRange _, ?_⟩
  change (⟨kite, vertex,
    (penroseEdgeTurn kite false (vertex - 1) + 5 + turn) -
      (penroseEdgeTurn kite false (vertex - 1) + 5 + 0)⟩ : StarCorner) = _
  rw [add_zero, add_sub_cancel_left]

private def matchesNext (k : StarCorner) (xs : List StarCorner) : Bool :=
  match xs with
  | [] => true
  | a :: _ => k.compatible a

def MatchedArc (ray : Fin 10) (span : ℕ) : List StarCorner → Prop
  | [] => span = 0
  | k :: rest => k.firstRay = ray ∧ k.width ≤ span ∧ matchesNext k rest = true ∧
      MatchedArc k.lastRay (span - k.width) rest

def matchesCyclicSeam (xs : List StarCorner) : Bool :=
  match xs.getLast?, xs.head? with
  | some a, some b => a.compatible b
  | _, _ => false

private def accepts (previous : Option StarCorner) (xs : List StarCorner) : Bool :=
  match previous with
  | none => true
  | some k => matchesNext k xs

private def arcs : (fuel span : ℕ) → Fin 10 → Option StarCorner → List (List StarCorner)
  | 0, span, _, _ => if span = 0 then [[]] else []
  | fuel + 1, span, ray, previous =>
    if span = 0 then [[]]
    else (starts ray).flatMap fun k =>
      if k.width ≤ span ∧ accepts previous [k] = true then
        (arcs fuel (span - k.width) k.lastRay (some k)).map (k :: ·)
      else []

private theorem mem_arcs {ray : Fin 10} {span fuel : ℕ} {previous : Option StarCorner}
    {xs : List StarCorner} (h : MatchedArc ray span xs) (hf : span ≤ fuel)
    (hp : accepts previous xs = true) : xs ∈ arcs fuel span ray previous := by
  induction xs generalizing ray span fuel previous with
  | nil =>
    change span = 0 at h
    subst span
    cases fuel <;> simp [arcs]
  | cons k rest ih =>
    obtain ⟨hk, hw, hm, hrest⟩ := h
    have ha : accepts previous [k] = true := by cases previous <;> exact hp
    have hpos := k.width_pos
    have hsp : span ≠ 0 := by omega
    subst ray
    cases fuel with
    | zero => omega
    | succ fuel =>
      rw [arcs, if_neg hsp]
      refine List.mem_flatMap.mpr ⟨k, mem_starts k, ?_⟩
      rw [if_pos ⟨hw, ha⟩]
      exact List.mem_map.mpr ⟨rest, ih hrest (by omega) hm, rfl⟩

private def knownShape (xs : List StarCorner) : Bool :=
  (List.finRange 7).any fun g =>
    (List.finRange 10).any fun r => decide (xs.Perm (rotatedStar g r))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem arcs_known (ray : Fin 10) :
    ((arcs 10 10 ray none).filter matchesCyclicSeam).all knownShape = true := by
  fin_cases ray <;> decide

theorem matchedArc_classification {ray : Fin 10} {xs : List StarCorner}
    (h : MatchedArc ray 10 xs) (hc : matchesCyclicSeam xs = true) :
    ∃ shape : Fin 7, ∃ r : Fin 10, xs.Perm (rotatedStar shape r) := by
  have hx : xs ∈ (arcs 10 10 ray none).filter matchesCyclicSeam :=
    List.mem_filter.mpr ⟨mem_arcs h le_rfl rfl, hc⟩
  have hshape := List.all_eq_true.mp (arcs_known ray) xs hx
  unfold knownShape at hshape
  obtain ⟨shape, _, hshape⟩ := List.any_eq_true.mp hshape
  obtain ⟨r, _, hr⟩ := List.any_eq_true.mp hshape
  exact ⟨shape, r, of_decide_eq_true hr⟩

end PenroseCoord
end MO407222
end MO407222_PenroseStarEnumeration
section MO407222_PenroseStarGeometry

open Set OMA.S_mo_407222

namespace MO407222

namespace PenroseStage

private theorem eq_one_of_mem_interior_union {T : PlaneTiling} {i j k : T.Cell} {p : Plane}
    (hp : p ∈ _root_.interior ((T.tile i).region ∪ (T.tile j).region))
    (hk : p ∈ (T.tile k).region) : k = i ∨ k = j := by
  rw [← (T.tile k).regularRegion] at hk
  obtain ⟨q, hq, hqk⟩ := mem_closure_iff.mp hk _ isOpen_interior hp
  rcases interior_subset hq with hqi | hqj
  · exact Or.inl (tile_eq_of_mem_interior_mem hqk hqi)
  · exact Or.inr (tile_eq_of_mem_interior_mem hqk hqj)

theorem exists_common_corner_of_shared_point (S : PenroseStage) (p : Plane) :
    ∃ v : Plane, ∀ i : S.tiling.Cell, p ∈ (S.tiling.tile i).region →
      v ∈ range (S.tiling.tile i).polygon.vertices := by
  classical
  let T := S.tiling
  by_cases hp : ∀ i : T.Cell, p ∈ (T.tile i).region → p ∈ range (T.tile i).polygon.vertices
  · exact ⟨p, hp⟩
  push Not at hp
  obtain ⟨i, hi, hn⟩ := hp
  let K := S.tileChart i
  by_cases hpi : p ∈ _root_.interior (T.tile i).region
  · refine ⟨(T.tile i).polygon (K.index 0), ?_⟩
    intro k hk
    rw [← tile_eq_of_mem_interior_mem hpi hk]
    exact mem_range_self _
  have hf : p ∈ frontier (T.tile i).region := by
    rw [frontier, (region_isCompact T i).isClosed.closure_eq]
    exact ⟨hi, hpi⟩
  rw [(T.tile i).boundaryEq, Polygon.boundary] at hf
  obtain ⟨a, ha⟩ := mem_iUnion.mp hf
  obtain ⟨j, b, hj, he⟩ := S.edgeToEdge i a
  let L := S.tileChart j
  let a' := K.index.symm a
  let b' := L.index.symm b
  have ha' : p ∈ (T.tile i).polygon.edgeSet ℝ (K.index a') := by simpa [a'] using ha
  have he' : (T.tile i).polygon.edgeSet ℝ (K.index a') =
      (T.tile j).polygon.edgeSet ℝ (L.index b') := by simpa [a', b'] using he
  have hav (a : Fin (T.tile i).sideCount) : p ≠ (T.tile i).polygon a :=
    fun hh => hn ⟨a, hh.symm⟩
  have hpU := penrose_side_mem_interior_union K L a' b' hj.symm he' ha' (hav _) (hav _)
  let v := K.affine (penroseVertex K.kite K.reflected a')
  have hvi : v ∈ range (T.tile i).polygon.vertices := ⟨K.index a', K.vertex a'⟩
  have hvj : v ∈ range (T.tile j).polygon.vertices := by
    rw [K.edge_eq, L.edge_eq] at he'
    obtain ⟨h, _⟩ | ⟨_, h⟩ := segment_endpoints
      (K.affine.injective.ne (penroseVertex_adjacent_ne _ _ a'))
      (L.affine.injective.ne (penroseVertex_adjacent_ne _ _ b')) he'
    · exact ⟨L.index b', (L.vertex b').trans h⟩
    · exact ⟨L.index (b' + 1), (L.vertex (b' + 1)).trans h⟩
  refine ⟨v, fun k hk => ?_⟩
  rcases eq_one_of_mem_interior_union hpU hk with rfl | rfl
  · exact hvi
  · exact hvj

end PenroseStage
end MO407222
end MO407222_PenroseStarGeometry
section MO407222_PenroseCornerSectors

open Set OMA.S_mo_407222

namespace MO407222

namespace PenroseCoord

private theorem rotation_pow_mod (n : ℕ) :
    penroseRotation ^ (n % 10) = penroseRotation ^ n := by
  conv_rhs => rw [← Nat.mod_add_div n 10]
  rw [pow_add, pow_mul, penroseRotation_tenth, one_pow, mul_one]

theorem rotation_fin_add (a b : Fin 10) :
    penroseRotation ^ (a + b).val = penroseRotation ^ a.val * penroseRotation ^ b.val := by
  rw [Fin.val_add, rotation_pow_mod, pow_add]

def asRay (n : ℕ) : Fin 10 := ⟨n % 10, Nat.mod_lt _ (by decide)⟩

theorem rotation_asRay (n : ℕ) : penroseRotation ^ (asRay n).val = penroseRotation ^ n :=
  rotation_pow_mod n

private theorem rotation_ne_zero : penroseRotation ≠ 0 := by
  apply norm_ne_zero_iff.mp
  rw [TileCode.norm_rotation]
  exact one_ne_zero

private theorem rotation_pow_im (n : ℕ) :
    (penroseRotation ^ n).im = Real.sin ((n : ℝ) * (Real.pi / 5)) := by
  rw [penroseRotation_eq_exp, ← Complex.exp_nat_mul]
  convert Complex.exp_ofReal_mul_I_im ((n : ℝ) * (Real.pi / 5)) using 2
  push_cast
  ring

private theorem rotation_pow_im_pos {n : ℕ} (hn : 0 < n) (hn' : n < 5) :
    0 < (penroseRotation ^ n).im := by
  have hp := Real.pi_pos
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast hn
  have hn₅ : (n : ℝ) < 5 := by exact_mod_cast hn'
  rw [rotation_pow_im]
  apply Real.sin_pos_of_pos_of_lt_pi (mul_pos hn₀ (by positivity))
  nlinarith [mul_pos (sub_pos.mpr hn₅) hp]

private theorem rotation_pow_im_nonneg {n : ℕ} (hn : n < 5) :
    0 ≤ (penroseRotation ^ n).im := by
  by_cases h : n = 0
  · simp [h]
  · exact (rotation_pow_im_pos (Nat.pos_of_ne_zero h) hn).le

private theorem conj_rotation_pow_mul {j m : ℕ} (h : j ≤ m) :
    star (penroseRotation ^ j) * penroseRotation ^ m = penroseRotation ^ (m - j) := by
  have hunit : star penroseRotation * penroseRotation = 1 := by
    rw [mul_comm]
    change penroseRotation * (starRingEnd ℂ) penroseRotation = 1
    rw [Complex.mul_conj, penroseRotation_normSq, Complex.ofReal_one]
  calc
    _ = (star penroseRotation * penroseRotation) ^ j * penroseRotation ^ (m - j) := by
      change (starRingEnd ℂ) (penroseRotation ^ j) * penroseRotation ^ m =
        ((starRingEnd ℂ) penroseRotation * penroseRotation) ^ j * penroseRotation ^ (m - j)
      rw [mul_pow, map_pow, mul_assoc, ← pow_add, Nat.add_sub_of_le h]
    _ = _ := by rw [hunit, one_pow, one_mul]

noncomputable def sectorProbe (r : Fin 10) : ℂ :=
  penroseRotation ^ r.val + penroseRotation ^ (r + 1).val

private theorem sectorProbe_shift (f : Fin 10) (j : ℕ) :
    sectorProbe (f + asRay j) =
      penroseRotation ^ f.val * (penroseRotation ^ j + penroseRotation ^ (j + 1)) := by
  rw [sectorProbe, rotation_fin_add, rotation_asRay, rotation_fin_add, rotation_fin_add,
    rotation_asRay, mul_add, pow_succ]
  simp [mul_assoc]

private theorem probe_positive_combination {j m : ℕ} (hjm : j < m) (hm : m < 5) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
      penroseRotation ^ j + penroseRotation ^ (j + 1) = (A : ℂ) + B * penroseRotation ^ m := by
  let q := penroseRotation ^ m
  let w := penroseRotation ^ j + penroseRotation ^ (j + 1)
  have hq : 0 < q.im := rotation_pow_im_pos (by omega) hm
  have hw : 0 < w.im := add_pos_of_nonneg_of_pos
    (rotation_pow_im_nonneg (by omega)) (rotation_pow_im_pos (by omega) (by omega))
  have hwq : 0 < (star w * q).im := by
    rw [show star w * q = penroseRotation ^ (m - j) + penroseRotation ^ (m - (j + 1)) by
      dsimp only [w, q]
      rw [star_add, add_mul, conj_rotation_pow_mul hjm.le, conj_rotation_pow_mul hjm]]
    exact add_pos_of_pos_of_nonneg (rotation_pow_im_pos (by omega) (by omega))
      (rotation_pow_im_nonneg (by omega))
  let B := w.im / q.im
  let A := w.re - B * q.re
  have hA : A = (star w * q).im / q.im := by
    change w.re - w.im / q.im * q.re = ((starRingEnd ℂ) w * q).im / q.im
    rw [Complex.mul_im, Complex.conj_re, Complex.conj_im]
    field_simp [hq.ne']
    ring
  refine ⟨A, B, lt_of_lt_of_eq (div_pos hwq hq) hA.symm, div_pos hw hq, ?_⟩
  change w = (A : ℂ) + B * q
  apply Complex.ext
  · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    dsimp only [A]
    ring
  · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      zero_mul, add_zero, zero_add]
    exact (div_mul_cancel₀ _ hq.ne').symm

private theorem triangle_interior_complex {p u v : ℂ} (hu : u ≠ 0) (hv : (v / u).im ≠ 0)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b < 1) :
    Complex.equivRealProd (p + (a : ℂ) * u + (b : ℂ) * v) ∈ _root_.interior
      (convexHull ℝ ({Complex.equivRealProd p, Complex.equivRealProd (p + u),
        Complex.equivRealProd (p + v)} : Set Plane)) := by
  let F := cartesianSimilarity p u hu
  let E := F.toContinuousAffineEquiv.toHomeomorph
  let Y := Complex.equivRealProd (v / u)
  have hFy : F Y = Complex.equivRealProd (p + v) := by
    simp only [F, Y, cartesianSimilarity_apply, Equiv.symm_apply_apply]
    rw [mul_div_cancel₀ _ hu]
  have hF1 : F (1, 0) = Complex.equivRealProd (p + u) := by
    change F (Complex.equivRealProd 1) = _
    simp [F, cartesianSimilarity_apply]
  have hF0 : F 0 = Complex.equivRealProd p := by
    change F (Complex.equivRealProd 0) = _
    simp [F, cartesianSimilarity_apply]
  have htri : E '' convexHull ℝ ({(0 : Plane), (1, 0), Y} : Set Plane) =
      convexHull ℝ ({Complex.equivRealProd p, Complex.equivRealProd (p + u),
        Complex.equivRealProd (p + v)} : Set Plane) := by
    change F.toAffineMap '' convexHull ℝ _ = _
    rw [F.toAffineMap.image_convexHull, image_insert_eq, image_pair]
    change convexHull ℝ ({F 0, F (1, 0), F Y} : Set Plane) = _
    rw [hF0, hF1, hFy]
  have hmem : a • ((1, 0) : Plane) + b • Y ∈ _root_.interior
      (convexHull ℝ ({(0 : Plane), (1, 0), Y} : Set Plane)) := by
    simpa only [Y, Complex.equivRealProd_apply] using
      mem_interior_axis_triangle (d := 1) one_ne_zero hv ha hb hab
  have he : E (a • ((1, 0) : Plane) + b • Y) =
      Complex.equivRealProd (p + (a : ℂ) * u + (b : ℂ) * v) := by
    change F (a • ((1, 0) : Plane) + b • Y) = _
    have h1 : Complex.equivRealProdLm 1 = (1, 0) := rfl
    have hY : Complex.equivRealProdLm (v / u) = Y := rfl
    rw [← h1, ← hY, ← map_smul, ← map_smul, ← map_add]
    change F (Complex.equivRealProd (a • (1 : ℂ) + b • (v / u))) = _
    dsimp only [F]
    rw [cartesianSimilarity_apply, Equiv.symm_apply_apply]
    congr 1
    rw [Complex.real_smul, Complex.real_smul, mul_one, mul_add]
    rw [show u * ((b : ℂ) * (v / u)) = (b : ℂ) * v by
      rw [mul_left_comm, mul_div_cancel₀ _ hu]]
    ring
  rw [← he, ← htri, ← E.image_interior]
  exact mem_image_of_mem _ hmem

theorem triangle_sector_probe (p s : ℂ) (hs : s ≠ 0) (f : Fin 10)
    {m j : ℕ} (hjm : j < m) (hm : m < 5) {l r : ℝ} (hl : 0 < l) (hr : 0 < r) :
    let u := s * (l : ℂ) * penroseRotation ^ f.val
    let v := s * (r : ℂ) * penroseRotation ^ f.val * penroseRotation ^ m
    ∃ δ > 0, ∀ t : ℝ, 0 < t → t < δ →
      Complex.equivRealProd (p + s * (t : ℂ) * sectorProbe (f + asRay j)) ∈ _root_.interior
        (convexHull ℝ ({Complex.equivRealProd p, Complex.equivRealProd (p + u),
          Complex.equivRealProd (p + v)} : Set Plane)) := by
  intro u v
  obtain ⟨A, B, hA, hB, hprobe⟩ := probe_positive_combination hjm hm
  let a := A / l
  let b := B / r
  have ha : 0 < a := div_pos hA hl
  have hb : 0 < b := div_pos hB hr
  have hpos : 0 < a + b := add_pos ha hb
  have hlC : (l : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hpow : penroseRotation ^ f.val ≠ 0 := pow_ne_zero _ rotation_ne_zero
  have hu : u ≠ 0 := mul_ne_zero (mul_ne_zero hs hlC) hpow
  have hv : (v / u).im ≠ 0 := by
    have he : v / u = ((r / l : ℝ) : ℂ) * penroseRotation ^ m := by
      dsimp [u, v]
      push_cast
      field_simp [hlC, hs, hpow]
    rw [he, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    exact (mul_pos (div_pos hr hl) (rotation_pow_im_pos (by omega) hm)).ne'
  refine ⟨1 / (a + b), div_pos zero_lt_one hpos, fun t ht ht' => ?_⟩
  have hsum : t * a + t * b < 1 := by
    rw [← mul_add]
    exact (lt_div_iff₀ hpos).mp ht'
  have hvec : s * (t : ℂ) * sectorProbe (f + asRay j) =
      ((t * a : ℝ) : ℂ) * u + ((t * b : ℝ) : ℂ) * v := by
    rw [sectorProbe_shift, hprobe]
    dsimp only [a, b, u, v]
    push_cast
    field_simp [hlC, hrC]
  rw [hvec, ← add_assoc]
  exact triangle_interior_complex hu hv (mul_pos ht ha) (mul_pos ht hb) hsum

private def referenceTurn (kite : Bool) (a b : Fin 4) : Fin 10 :=
  if b = a + 1 then penroseEdgeTurn kite false a
  else if a = b + 1 then penroseEdgeTurn kite false b + 5
  else if a = 0 then 0 else 5

private noncomputable def referenceLength (kite : Bool) (a b : Fin 4) : ℝ :=
  if b = a + 1 then penroseEdgeLength a
  else if a = b + 1 then penroseEdgeLength b
  else penroseAxis kite

private def triangleSide (a b : Fin 4) : Prop :=
  b = a + 1 ∨ a = b + 1 ∨ (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0)

private instance (a b : Fin 4) : Decidable (triangleSide a b) := by
  unfold triangleSide
  infer_instance

private theorem referenceLength_pos (kite : Bool) (a b : Fin 4) :
    0 < referenceLength kite a b := by
  have h (i : Fin 4) : 0 < penroseEdgeLength i := by
    unfold penroseEdgeLength
    split
    · exact Real.goldenRatio_pos
    · exact zero_lt_one
  unfold referenceLength
  split
  · exact h _
  · split
    · exact h _
    · exact penroseAxis_pos kite

private theorem reference_difference (kite : Bool) {a b : Fin 4} (hab : triangleSide a b) :
    Complex.equivRealProd.symm (penroseVertex kite false b) -
      Complex.equivRealProd.symm (penroseVertex kite false a) =
      (referenceLength kite a b : ℂ) * penroseRotation ^ (referenceTurn kite a b).val := by
  by_cases h₁ : b = a + 1
  · subst b
    simpa [referenceLength, referenceTurn] using penroseEdge_vector kite false a
  by_cases h₂ : a = b + 1
  · subst a
    rw [referenceLength, if_neg h₁, if_pos rfl, referenceTurn, if_neg h₁, if_pos rfl, rotation_fin_add]
    have hζ : penroseRotation ^ (5 : Fin 10).val = -1 := penroseRotation_fifth
    rw [hζ, ← mul_assoc, mul_neg_one, ← penroseEdge_vector, neg_sub]
  rcases hab with h | h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact (h₁ h).elim
  · exact (h₂ h).elim
  · change (penroseAxis kite : ℂ) - 0 = _ * penroseRotation ^ (0 : ℕ)
    simp [referenceLength]
  · change 0 - (penroseAxis kite : ℂ) = _ * penroseRotation ^ (5 : ℕ)
    simp [referenceLength, penroseRotation_fifth]

private structure HalfSector where
  first : Fin 4
  last : Fin 4
  ray : Fin 10
  width : ℕ
  deriving DecidableEq

private def halfSectors (kite : Bool) (i : Fin 4) : List HalfSector :=
  ![[⟨3, 2, 9, 1⟩, ⟨2, 1, 0, 1⟩],
    [⟨0, 2, 6, if kite then 2 else 1⟩],
    [⟨1, 0, if kite then 3 else 2, if kite then 2 else 3⟩, ⟨0, 3, 5, if kite then 2 else 3⟩],
    [⟨2, 0, if kite then 2 else 3, if kite then 2 else 1⟩]] i

private theorem halfSector_valid : ∀ (kite : Bool) (i : Fin 4), ∀ h ∈ halfSectors kite i,
    triangleSide i h.first ∧ triangleSide i h.last ∧
      referenceTurn kite i h.first = h.ray ∧
      referenceTurn kite i h.last = h.ray + asRay h.width ∧ h.width < 5 ∧
      (({i, h.first, h.last} : Finset (Fin 4)) = {0, 1, 2} ∨
        ({i, h.first, h.last} : Finset (Fin 4)) = {0, 3, 2}) := by decide

private theorem halfSector_covers : ∀ (kite : Bool) (i : Fin 4) (j : Fin 10),
    j.val < (StarCorner.mk kite i 0).width →
      ∃ h ∈ halfSectors kite i, ∃ d : Fin 10, d.val < h.width ∧
        (StarCorner.mk kite i 0).firstRay + j = h.ray + d := by decide

private theorem halfSector_region (kite : Bool) (i : Fin 4) {h : HalfSector}
    (hh : h ∈ halfSectors kite i) :
    convexHull ℝ ({penroseVertex kite false i, penroseVertex kite false h.first,
      penroseVertex kite false h.last} : Set Plane) ⊆ penroseRegion kite false := by
  have hsub (w : Fin 4) (hw : w = 1 ∨ w = 3)
      (he : ({i, h.first, h.last} : Finset (Fin 4)) = {0, w, 2}) :
      convexHull ℝ ({penroseVertex kite false i, penroseVertex kite false h.first,
        penroseVertex kite false h.last} : Set Plane) ⊆ penroseRegion kite false := by
    have he' := congrArg (fun x : Finset (Fin 4) => penroseVertex kite false '' (x : Set (Fin 4))) he
    simp only [Finset.coe_insert, Finset.coe_singleton, image_insert_eq, image_singleton] at he'
    rw [he']
    exact penroseHalf_subset_region kite false hw
  rcases (halfSector_valid kite i h hh).2.2.2.2.2 with h₁ | h₃
  · exact hsub 1 (Or.inl rfl) h₁
  · exact hsub 3 (Or.inr rfl) h₃

namespace StarCorner

def occupies (k : StarCorner) (d : Fin 10) : Prop :=
  ∃ j : Fin 10, j.val < k.width ∧ d = k.firstRay + j

theorem regionAt_image (k : StarCorner) (p s : ℂ) (hs : s ≠ 0) :
    k.regionAt p s =
      cartesianSimilarity (p - (s * penroseRotation ^ k.turn.val) *
        Complex.equivRealProd.symm (penroseVertex k.kite false k.vertex))
        (s * penroseRotation ^ k.turn.val) (mul_ne_zero hs (pow_ne_zero _ rotation_ne_zero)) ''
        penroseRegion k.kite false := by
  unfold regionAt
  congr 1
  funext z
  rw [cartesianSimilarity_apply]
  congr 1
  ring

theorem sector_mem_interior (k : StarCorner) (p s : ℂ) (hs : s ≠ 0) {d : Fin 10}
    (hd : k.occupies d) :
    ∃ δ > 0, ∀ t : ℝ, 0 < t → t < δ →
      Complex.equivRealProd (p + s * (t : ℂ) * sectorProbe d) ∈ _root_.interior (k.regionAt p s) := by
  obtain ⟨j, hj, rfl⟩ := hd
  let V := penroseVertex k.kite false
  obtain ⟨h, hh, j', hj', hstep⟩ := halfSector_covers k.kite k.vertex j hj
  obtain ⟨hfirst, hlast, hfturn, hlturn, hwidth, _⟩ := halfSector_valid k.kite k.vertex h hh
  let f := k.turn + h.ray
  have hj'Eq : asRay j'.val = j' := by
    apply Fin.ext
    exact Nat.mod_eq_of_lt j'.isLt
  have hdEq : k.firstRay + j = f + asRay j'.val := by
    rw [hj'Eq, show k.firstRay + j = k.turn + ((StarCorner.mk k.kite k.vertex 0).firstRay + j) by
      simp [firstRay, add_comm, add_left_comm], hstep, ← add_assoc]
  let l := referenceLength k.kite k.vertex h.first
  let r := referenceLength k.kite k.vertex h.last
  obtain ⟨δ, hδ, hprobe⟩ := triangle_sector_probe p s hs f hj' hwidth
    (referenceLength_pos k.kite k.vertex h.first) (referenceLength_pos k.kite k.vertex h.last)
  rw [hdEq]
  refine ⟨δ, hδ, fun t ht ht' => interior_mono ?_ (hprobe t ht ht')⟩
  rw [k.regionAt_image p s hs]
  let z := s * penroseRotation ^ k.turn.val
  let c := p - z * Complex.equivRealProd.symm (V k.vertex)
  let F := cartesianSimilarity c z (mul_ne_zero hs (pow_ne_zero _ rotation_ne_zero))
  let a := s * (l : ℂ) * penroseRotation ^ f.val
  let b := s * (r : ℂ) * penroseRotation ^ f.val * penroseRotation ^ h.width
  change convexHull ℝ ({Complex.equivRealProd p, Complex.equivRealProd (p + a),
    Complex.equivRealProd (p + b)} : Set Plane) ⊆ F '' _
  have hF (u : Fin 4) : F (V u) = Complex.equivRealProd
      (p + z * (Complex.equivRealProd.symm (V u) - Complex.equivRealProd.symm (V k.vertex))) := by
    dsimp only [F]
    rw [cartesianSimilarity_apply]
    congr 1
    dsimp only [c]
    ring
  have hFa : F (V k.vertex) = Complex.equivRealProd p := by rw [hF, sub_self, mul_zero, add_zero]
  have hFb : F (V h.first) = Complex.equivRealProd (p + a) := by
    rw [hF, reference_difference k.kite hfirst, hfturn]
    congr 1
    dsimp only [a, f, z, l]
    rw [rotation_fin_add]
    ring
  have hFc : F (V h.last) = Complex.equivRealProd (p + b) := by
    rw [hF, reference_difference k.kite hlast, hlturn]
    congr 1
    dsimp only [b, f, z, r]
    rw [rotation_fin_add, rotation_fin_add, rotation_asRay]
    ring
  rw [← hFa, ← hFb, ← hFc]
  have he : F '' convexHull ℝ ({V k.vertex, V h.first, V h.last} : Set Plane) =
      convexHull ℝ ({F (V k.vertex), F (V h.first), F (V h.last)} : Set Plane) := by
    change F.toAffineMap '' convexHull ℝ _ = _
    rw [F.toAffineMap.image_convexHull, image_insert_eq, image_pair]
    rfl
  rw [← he]
  exact image_mono (halfSector_region k.kite k.vertex hh)

end StarCorner

end PenroseCoord
end MO407222
end MO407222_PenroseCornerSectors
section MO407222_PenroseVertexCycles

namespace MO407222
namespace PenroseCoord

private theorem asRay_add (a b : ℕ) : asRay (a + b) = asRay a + asRay b := by
  apply Fin.ext
  exact Nat.add_mod a b 10

private theorem asRay_val (a : Fin 10) : asRay a.val = a := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt a.isLt

private theorem asRay_ten : asRay 10 = 0 := by decide

private theorem StarCorner.width_lt_ten (k : StarCorner) : k.width < 10 := by
  obtain ⟨kite, vertex, _⟩ := k
  cases kite <;> fin_cases vertex <;> norm_num [width]

private theorem StarCorner.occupies_offset (k : StarCorner) {n : ℕ} (hn : n < k.width) :
    k.occupies (k.firstRay + asRay n) := by
  refine ⟨asRay n, ?_, rfl⟩
  change n % 10 < k.width
  rwa [Nat.mod_eq_of_lt (hn.trans k.width_lt_ten)]

private theorem StarCorner.occupies_first (k : StarCorner) : k.occupies k.firstRay :=
  ⟨0, k.width_pos, (add_zero _).symm⟩

theorem corner_cycle_classification (A : Set StarCorner) {root : StarCorner} (hr : root ∈ A)
    (hdisj : ∀ ⦃a b : StarCorner⦄, a ∈ A → b ∈ A →
      ∀ d : Fin 10, a.occupies d → b.occupies d → a = b)
    (hnext : ∀ ⦃a : StarCorner⦄, a ∈ A →
      ∃ b ∈ A, a.lastRay = b.firstRay ∧ a.compatible b = true) :
    ∃ shape : Fin 7, ∃ r : Fin 10, ∀ k ∈ A, k ∈ rotatedStar shape r := by
  let f := root.firstRay
  have hbuild (fuel : ℕ) (n : ℕ) (k : StarCorner)
      (hfuel : 10 - n ≤ fuel) (hn : n < 10) (hk : k ∈ A) (hfirst : k.firstRay = f + asRay n) :
      ∃ xs : List StarCorner, MatchedArc k.firstRay (10 - n) (k :: xs) ∧
        (∃ last, (k :: xs).getLast? = some last ∧ last.compatible root = true) ∧
        ∀ t : ℕ, n ≤ t → t < 10 → ∃ c ∈ k :: xs, c ∈ A ∧ c.occupies (f + asRay t) := by
    induction fuel generalizing n k with
    | zero => omega
    | succ fuel ih =>
      have hw : k.width ≤ 10 - n := by
        by_contra hwide
        have hn₀ : n ≠ 0 := by
          intro hn₀
          subst n
          exact hwide (by simpa using k.width_lt_ten.le)
        have hocc := k.occupies_offset (n := 10 - n) (by omega)
        rw [hfirst, add_assoc, ← asRay_add, Nat.add_sub_of_le hn.le, asRay_ten, add_zero] at hocc
        have he := hdisj hk hr f hocc root.occupies_first
        have hzero : asRay n = 0 := by
          apply add_left_cancel (a := f)
          rw [add_zero, ← hfirst, he]
        exact hn₀ (by simpa [asRay, Nat.mod_eq_of_lt hn] using congrArg Fin.val hzero)
      have hlast : k.lastRay = f + asRay (n + k.width) := by
        have he : k.lastRay = k.firstRay + asRay k.width := k.lastRay_eq
        rw [he, hfirst, asRay_add, add_assoc]
      have hslot (t : ℕ) (ht₀ : n ≤ t) (ht₁ : t < n + k.width) : k.occupies (f + asRay t) := by
        have hocc := k.occupies_offset (n := t - n) (by omega)
        rwa [hfirst, add_assoc, ← asRay_add, Nat.add_sub_of_le ht₀] at hocc
      obtain ⟨l, hl, hlfirst, hkl⟩ := hnext hk
      have hwpos := k.width_pos
      have hlFirst : l.firstRay = f + asRay (n + k.width) := hlfirst.symm.trans hlast
      by_cases hfull : n + k.width = 10
      · have he : l = root := by
          have hlOcc := l.occupies_first
          rw [hlFirst, hfull, asRay_ten, add_zero] at hlOcc
          exact hdisj hl hr f hlOcc root.occupies_first
        refine ⟨[], ⟨rfl, hw, rfl, ?_⟩, ⟨k, rfl, he ▸ hkl⟩, ?_⟩
        · show 10 - n - k.width = 0
          omega
        · exact fun t ht ht' => ⟨k, by simp, hk, hslot t ht (by omega)⟩
      · obtain ⟨xs, ha, ⟨last, hlast', hkroot⟩, hc⟩ :=
          ih (n + k.width) l (by omega) (by omega) hl hlFirst
        refine ⟨l :: xs, ⟨rfl, hw, hkl, ?_⟩, ⟨last, ?_, hkroot⟩, ?_⟩
        · rw [hlfirst, show 10 - n - k.width = 10 - (n + k.width) by omega]
          exact ha
        · simpa using hlast'
        · intro t ht ht'
          by_cases ht'' : t < n + k.width
          · exact ⟨k, by simp, hk, hslot t ht ht''⟩
          · obtain ⟨a, ha', haA, hot⟩ := hc t (by omega) ht'
            exact ⟨a, List.mem_cons_of_mem _ ha', haA, hot⟩
  obtain ⟨xs, ha, ⟨last, hlast, hl⟩, hc⟩ := hbuild 10 0 root (by decide) (by decide) hr
    (by simp [f, asRay])
  have hseam : matchesCyclicSeam (root :: xs) = true := by
    simpa [matchesCyclicSeam, hlast] using hl
  obtain ⟨shape, r, hperm⟩ := matchedArc_classification ha hseam
  refine ⟨shape, r, fun k hk => hperm.mem_iff.mp ?_⟩
  let n := (k.firstRay - f).val
  have hdir : f + asRay n = k.firstRay := by
    dsimp only [n]
    rw [asRay_val, add_comm, sub_add_cancel]
  obtain ⟨a, ha', haA, hot⟩ := hc n (Nat.zero_le _) (Fin.isLt _)
  rw [hdir] at hot
  have he : a = k := hdisj haA hk k.firstRay hot k.occupies_first
  exact he ▸ ha'

end PenroseCoord
end MO407222
end MO407222_PenroseVertexCycles
section MO407222_PenroseVertexStars

open Set OMA.S_mo_407222

namespace MO407222

private def normalizedPermutation (reflected : Bool) : Fin 4 ≃ Fin 4 :=
  if reflected then Equiv.swap 1 3 else Equiv.refl _

private theorem normalized_reference (kite reflected : Bool) (i : Fin 4) :
    penroseVertex kite reflected (normalizedPermutation reflected i) = penroseVertex kite false i := by
  cases reflected <;> fin_cases i <;> rfl

private theorem normalized_mark : ∀ (kite reflected : Bool) (i : Fin 4),
    penroseVertexMark kite (normalizedPermutation reflected i) = penroseVertexMark kite i := by decide

private theorem normalizedPermutation_next : ∀ i : Fin 4,
    normalizedPermutation true (i + 1) + 1 = normalizedPermutation true i := by decide

namespace PenroseTileChart

variable {t : Tile} {short : ℝ} {mark : Plane → Bool}

def normalIndex (K : PenroseTileChart t short mark) : Fin 4 ≃ Fin t.sideCount :=
  (normalizedPermutation K.reflected).trans K.index

noncomputable def normalPoint (K : PenroseTileChart t short mark) (a : Fin 4) : Plane :=
  K.affine (penroseVertex K.kite false a)

theorem normal_vertex (K : PenroseTileChart t short mark) (a : Fin 4) :
    t.polygon (K.normalIndex a) = K.normalPoint a := by
  change t.polygon (K.index (normalizedPermutation K.reflected a)) = _
  rw [K.vertex, normalized_reference]
  rfl

private theorem normal_mark (K : PenroseTileChart t short mark) (a : Fin 4) :
    mark (K.normalPoint a) = penroseVertexMark K.kite a := by
  rw [← K.normal_vertex]
  change mark (t.polygon (K.index (normalizedPermutation K.reflected a))) = _
  rw [K.marks, normalized_mark]

private theorem normalPoint_ne (K : PenroseTileChart t short mark) (a : Fin 4) :
    K.normalPoint a ≠ K.normalPoint (a + 1) :=
  K.affine.injective.ne (penroseVertex_adjacent_ne _ _ a)

theorem region_eq_normal {T : PlaneTiling} {i : T.Cell}
    (K : PenroseTileChart (T.tile i) short mark) :
    (T.tile i).region = K.affine '' penroseRegion K.kite false := by
  rw [K.region_eq]
  congr 1
  cases K.reflected <;> simp [penroseRegion, union_comm]

private def normalSide (K : PenroseTileChart t short mark) (a : Fin 4) : Fin t.sideCount :=
  if K.reflected then K.normalIndex (a + 1) else K.normalIndex a

private theorem normalSide_surj (K : PenroseTileChart t short mark) : Function.Surjective K.normalSide := by
  intro b
  cases h : K.reflected
  · exact ⟨K.normalIndex.symm b, by simp [normalSide, h]⟩
  · exact ⟨K.normalIndex.symm b - 1, by simp [normalSide, h]⟩

private theorem normal_edge (K : PenroseTileChart t short mark) (a : Fin 4) :
    t.polygon.edgeSet ℝ (K.normalSide a) = segment ℝ (K.normalPoint a) (K.normalPoint (a + 1)) := by
  cases h : K.reflected
  · simp [normalSide, h]
    change t.polygon.edgeSet ℝ (K.index (normalizedPermutation K.reflected a)) = _
    rw [K.edge_eq, normalized_reference]
    simp only [h, normalizedPermutation, Bool.false_eq_true, if_false, Equiv.refl_apply, normalPoint]
  · simp [normalSide, h]
    change t.polygon.edgeSet ℝ (K.index (normalizedPermutation K.reflected (a + 1))) = _
    rw [K.edge_eq, normalized_reference]
    have hcycle : normalizedPermutation K.reflected (a + 1) + 1 =
        normalizedPermutation K.reflected a := by simpa only [h] using normalizedPermutation_next a
    rw [hcycle, normalized_reference, segment_symm]
    rfl

private theorem normal_vector (K : PenroseTileChart t short mark) (a : Fin 4) :
    Complex.equivRealProd.symm (K.normalPoint (a + 1)) -
      Complex.equivRealProd.symm (K.normalPoint a) =
      K.scale * ((penroseEdgeLength a : ℂ) * penroseRotation ^ (penroseEdgeTurn K.kite false a).val) := by
  simp only [normalPoint, affine, cartesianSimilarity_apply, Equiv.symm_apply_apply]
  rw [← penroseEdge_vector]
  ring

private theorem normalSide_raw_short (K : PenroseTileChart t short mark) {a : Fin 4}
    (ha : a = 1 ∨ a = 2) : K.index.symm (K.normalSide a) = 1 ∨ K.index.symm (K.normalSide a) = 2 := by
  cases h : K.reflected <;> rcases ha with rfl | rfl <;>
    simp [normalSide, normalIndex, h, normalizedPermutation]
  all_goals decide

end PenroseTileChart

namespace PenroseCoord

private theorem StarCorner.firstShort_iff (k : StarCorner) :
    k.firstShort = true ↔ penroseEdgeLength (k.vertex - 1) = 1 := by
  rw [penroseEdgeLength_eq_one_iff]
  simp only [StarCorner.firstShort, decide_eq_true_eq]
  exact (show ∀ a : Fin 4, a = 2 ∨ a = 3 ↔ (a - 1) = 1 ∨ (a - 1) = 2 by decide) k.vertex

private theorem StarCorner.lastShort_iff (k : StarCorner) :
    k.lastShort = true ↔ penroseEdgeLength k.vertex = 1 := by
  rw [penroseEdgeLength_eq_one_iff]
  simp [StarCorner.lastShort]

private theorem StarCorner.occupies_last_unit (k : StarCorner) : k.occupies (k.lastRay - 1) := by
  have hm : k.width ≤ 6 := by
    obtain ⟨kite, vertex, _⟩ := k
    cases kite <;> fin_cases vertex <;> norm_num [StarCorner.width]
  have hp := k.width_pos
  refine ⟨⟨k.width - 1, by omega⟩, ?_, ?_⟩
  · change k.width - 1 < k.width
    omega
  rw [k.lastRay_eq, add_sub_assoc]
  congr 1
  apply Fin.ext
  rw [Fin.val_sub]
  change (10 - 1 + k.width % 10) % 10 = k.width - 1
  omega

variable (S : PenroseStage) (base : S.tiling.Cell)

private def HasCorner (p : ℂ) (i : S.tiling.Cell) (k : StarCorner) : Prop :=
  k.kite = (S.tileChart i).kite ∧
  (S.tileChart i).scale = (S.tileChart base).scale * penroseRotation ^ k.turn.val ∧
  (S.tileChart i).normalPoint k.vertex = Complex.equivRealProd p

private theorem hasCorner_at (p : ℂ) (i : S.tiling.Cell) (a : Fin 4)
    (hp : (S.tileChart i).normalPoint a = Complex.equivRealProd p) :
    ∃ k : StarCorner, k.vertex = a ∧ HasCorner S base p i k := by
  obtain ⟨r, hr⟩ := S.scale_eq_mul_pow base i
  exact ⟨⟨(S.tileChart i).kite, a, r⟩, rfl, rfl, hr, hp⟩

private theorem hasCorner_of_vertex (p : ℂ) (i : S.tiling.Cell)
    (hp : Complex.equivRealProd p ∈ range (S.tiling.tile i).polygon.vertices) :
    ∃ k, HasCorner S base p i k := by
  obtain ⟨a, ha⟩ := hp
  let K := S.tileChart i
  obtain ⟨b, rfl⟩ := K.normalIndex.surjective a
  rw [K.normal_vertex] at ha
  obtain ⟨k, _, hk⟩ := hasCorner_at S base p i b ha
  exact ⟨k, hk⟩

private theorem HasCorner.region_eq {p : ℂ} {i : S.tiling.Cell} {k : StarCorner}
    (h : HasCorner S base p i k) :
    (S.tiling.tile i).region = k.regionAt p (S.tileChart base).scale := by
  obtain ⟨hk, hs, hp⟩ := h
  let K := S.tileChart i
  let z := (S.tileChart base).scale * penroseRotation ^ k.turn.val
  rw [K.region_eq_normal, ← hk, k.regionAt_image p (S.tileChart base).scale (S.tileChart base).scale_ne]
  have hc : K.center = p - z * Complex.equivRealProd.symm (penroseVertex k.kite false k.vertex) := by
    have he := congrArg Complex.equivRealProd.symm hp
    simp only [PenroseTileChart.normalPoint, PenroseTileChart.affine, cartesianSimilarity_apply,
      Equiv.symm_apply_apply, ← hk, hs] at he
    change K.center + z * Complex.equivRealProd.symm (penroseVertex k.kite false k.vertex) = p at he
    rw [← he, add_sub_cancel_right]
  congr 1
  funext x
  change K.scale = z at hs
  simp only [PenroseTileChart.affine, cartesianSimilarity_apply, hc, hs]
  rfl

private theorem HasCorner.mark_eq {p : ℂ} {i : S.tiling.Cell} {k : StarCorner}
    (h : HasCorner S base p i k) : S.mark (Complex.equivRealProd p) = k.mark := by
  rw [← h.2.2, (S.tileChart i).normal_mark, ← h.1]
  rfl

private theorem eq_of_nonoverlapping_tiles {p : ℂ} {i j : S.tiling.Cell} {k l : StarCorner}
    (hk : HasCorner S base p i k) (hl : HasCorner S base p j l)
    {d : Fin 10} (hdk : k.occupies d) (hdl : l.occupies d) : i = j := by
  let s := (S.tileChart base).scale
  have hs : s ≠ 0 := (S.tileChart base).scale_ne
  obtain ⟨u, hu, hku⟩ := k.sector_mem_interior p s hs hdk
  obtain ⟨v, hv, hlv⟩ := l.sector_mem_interior p s hs hdl
  let t := min u v / 2
  have ht := half_pos (lt_min hu hv)
  have htm := half_lt_self (lt_min hu hv)
  have h1 := hku t ht (htm.trans_le (min_le_left _ _))
  have h2 := hlv t ht (htm.trans_le (min_le_right _ _))
  rw [← hk.region_eq S base] at h1
  rw [← hl.region_eq S base] at h2
  exact tile_eq_of_mem_interior_mem h1 (interior_subset h2)

private theorem hasCorner_unique {p : ℂ} {i : S.tiling.Cell} {k l : StarCorner}
    (hk : HasCorner S base p i k) (hl : HasCorner S base p i l) : k = l := by
  have hkind := hk.1.trans hl.1.symm
  have hturn : k.turn = l.turn := penroseRotation_pow_injective
    (mul_left_cancel₀ (S.tileChart base).scale_ne (hk.2.1.symm.trans hl.2.1))
  have hvert : k.vertex = l.vertex := (penroseVertex_injective _ _)
    ((S.tileChart i).affine.injective (hk.2.2.trans hl.2.2.symm))
  cases k
  cases l
  congr

private theorem HasCorner.last_vector {p : ℂ} {i : S.tiling.Cell} {k : StarCorner}
    (hk : HasCorner S base p i k) :
    Complex.equivRealProd.symm ((S.tileChart i).normalPoint (k.vertex + 1)) -
      Complex.equivRealProd.symm ((S.tileChart i).normalPoint k.vertex) =
      (S.tileChart base).scale * (penroseEdgeLength k.vertex : ℂ) * penroseRotation ^ k.lastRay.val := by
  rw [(S.tileChart i).normal_vector, ← hk.1, hk.2.1, StarCorner.lastRay, rotation_fin_add]
  ring

private theorem HasCorner.first_vector {p : ℂ} {i : S.tiling.Cell} {k : StarCorner}
    (hk : HasCorner S base p i k) :
    Complex.equivRealProd.symm ((S.tileChart i).normalPoint (k.vertex - 1)) -
      Complex.equivRealProd.symm ((S.tileChart i).normalPoint k.vertex) =
      (S.tileChart base).scale * (penroseEdgeLength (k.vertex - 1) : ℂ) *
        penroseRotation ^ k.firstRay.val := by
  have he := (S.tileChart i).normal_vector (k.vertex - 1)
  rw [sub_add_cancel, ← hk.1, hk.2.1] at he
  rw [StarCorner.firstRay, rotation_fin_add, rotation_fin_add]
  have h₅ : penroseRotation ^ (5 : Fin 10).val = -1 := penroseRotation_fifth
  rw [h₅]
  linear_combination -he

private theorem ray_eq_of_length_mul (s : ℂ) (hs : s ≠ 0) (a : Fin 4) {u v : Fin 10}
    (h : s * (penroseEdgeLength a : ℂ) * penroseRotation ^ u.val =
      s * (penroseEdgeLength a : ℂ) * penroseRotation ^ v.val) : u = v := by
  have hlen : penroseEdgeLength a ≠ 0 := by
    unfold penroseEdgeLength
    split
    · exact Real.goldenRatio_ne_zero
    · exact one_ne_zero
  have hlenC : (penroseEdgeLength a : ℂ) ≠ 0 := by exact_mod_cast hlen
  exact penroseRotation_pow_injective (mul_left_cancel₀ (mul_ne_zero hs hlenC) h)

private theorem darts_eq_of_normal_short {i j : S.tiling.Cell} {a b : Fin 4}
    (hk : (S.tileChart i).kite = false) (hl : (S.tileChart j).kite = false)
    (ha : a = 1 ∨ a = 2) (hb : b = 1 ∨ b = 2)
    (he : (S.tiling.tile i).polygon.edgeSet ℝ ((S.tileChart i).normalSide a) =
      (S.tiling.tile j).polygon.edgeSet ℝ ((S.tileChart j).normalSide b)) : i = j := by
  let K := S.tileChart i
  let L := S.tileChart j
  let u := K.index.symm (K.normalSide a)
  let v := L.index.symm (L.normalSide b)
  have hu := K.normalSide_raw_short ha
  have hv := L.normalSide_raw_short hb
  have hraw : (S.tiling.tile i).polygon.edgeSet ℝ (K.index u) =
      (S.tiling.tile j).polygon.edgeSet ℝ (L.index v) := by simpa [u, v] using he
  rw [K.edge_eq, L.edge_eq, show K.kite = false from hk, show L.kite = false from hl] at hraw
  have hmK (a : Fin 4) : S.mark (K.affine (penroseVertex false K.reflected a)) =
      penroseVertexMark false a := by
    simpa only [show K.kite = false from hk] using K.vertex_mark a
  have hmL (a : Fin 4) : S.mark (L.affine (penroseVertex false L.reflected a)) =
      penroseVertexMark false a := by
    simpa only [show L.kite = false from hl] using L.vertex_mark a
  obtain ⟨hax, hw⟩ := penrose_same_type_short_edge_align false K.reflected L.reflected
    K.affine L.affine u v hu hv S.mark hmK hmL hraw
  apply darts_eq_of_short_edge_aligned i j K.reflected L.reflected K.affine L.affine K.index L.index
    K.cycle L.cycle (w := penroseShortEdgeWing u) (z := penroseShortEdgeWing v)
  · intro a
    simpa only [PenroseTileChart.affine, show K.kite = false from hk] using K.vertex a
  · intro a
    simpa only [PenroseTileChart.affine, show L.kite = false from hl] using L.vertex a
  · exact penroseShortEdgeWing_cases u
  · exact penroseShortEdgeWing_cases v
  · exact hax
  · exact hw

private theorem hasCorner_successor {p : ℂ} {i : S.tiling.Cell} {k : StarCorner}
    (hk : HasCorner S base p i k) :
    ∃ j : S.tiling.Cell, ∃ l, HasCorner S base p j l ∧ k.lastRay = l.firstRay ∧
      k.compatible l = true := by
  let K := S.tileChart i
  let a := k.vertex
  obtain ⟨j, bj, hj, he⟩ := S.edgeToEdge i (K.normalSide a)
  let L := S.tileChart j
  obtain ⟨b, rfl⟩ := L.normalSide_surj bj
  have hseg : segment ℝ (K.normalPoint a) (K.normalPoint (a + 1)) =
      segment ℝ (L.normalPoint b) (L.normalPoint (b + 1)) :=
    (K.normal_edge a).symm.trans (he.trans (L.normal_edge b))
  let s := (S.tileChart base).scale
  have hs : s ≠ 0 := (S.tileChart base).scale_ne
  have hlen := penroseChart_edge_length_eq K.kite false L.kite false a b K.center K.scale
    L.center L.scale K.scale_ne L.scale_ne (K.norm_scale.trans L.norm_scale.symm) hseg
  obtain ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ := segment_endpoints (K.normalPoint_ne a) (L.normalPoint_ne b) hseg
  · obtain ⟨l, hlv, hl⟩ := hasCorner_at S base p j b (h₁.trans hk.2.2)
    have hL := hl.last_vector S base
    rw [hlv, h₁, h₂, ← hlen] at hL
    have hrays : k.lastRay = l.lastRay := ray_eq_of_length_mul s hs a
      ((hk.last_vector S base).symm.trans hL)
    have hocc := l.occupies_last_unit
    rw [← hrays] at hocc
    exact (hj (eq_of_nonoverlapping_tiles S base hk hl k.occupies_last_unit hocc).symm).elim
  · obtain ⟨l, hlv, hl⟩ := hasCorner_at S base p j (b + 1) (h₂.trans hk.2.2)
    have hL := hl.first_vector S base
    rw [hlv, add_sub_cancel_right, h₁, h₂, ← hlen] at hL
    have hrays : k.lastRay = l.firstRay := ray_eq_of_length_mul s hs a
      ((hk.last_vector S base).symm.trans hL)
    have hmark : k.mark = l.mark := (hk.mark_eq S base).symm.trans (hl.mark_eq S base)
    have hfirst : l.firstShort = true ↔ penroseEdgeLength b = 1 := by
      rw [l.firstShort_iff, hlv, add_sub_cancel_right]
    have hshort : k.lastShort = l.firstShort := by
      apply Bool.eq_iff_iff.mpr
      rw [k.lastShort_iff, hfirst, hlen]
    refine ⟨j, l, hl, hrays, ?_⟩
    have hkdart : k.lastShort = true → k.kite = true ∨ l.kite = true := by
      intro hkShort
      by_contra hnot
      push Not at hnot
      have hk' : k.kite = false := Bool.eq_false_iff.mpr hnot.1
      have hl' : l.kite = false := Bool.eq_false_iff.mpr hnot.2
      have ha : a = 1 ∨ a = 2 := (penroseEdgeLength_eq_one_iff a).mp (k.lastShort_iff.mp hkShort)
      have hb : b = 1 ∨ b = 2 := (penroseEdgeLength_eq_one_iff b).mp
        (hlen.symm.trans (k.lastShort_iff.mp hkShort))
      exact hj (darts_eq_of_normal_short S (hk.1.symm.trans hk') (hl.1.symm.trans hl') ha hb he).symm
    cases he' : k.lastShort
    · simp [StarCorner.compatible, ← hshort, hmark, he']
    · rcases hkdart he' with hh | hh <;> simp [StarCorner.compatible, ← hshort, hmark, he', hh]

theorem regionAt_of_vertex (p : ℂ) (i : S.tiling.Cell)
    (hp : Complex.equivRealProd p ∈ range (S.tiling.tile i).polygon.vertices) :
    ∃ k : StarCorner, (S.tiling.tile i).region = k.regionAt p (S.tileChart base).scale := by
  obtain ⟨k, hk⟩ := hasCorner_of_vertex S base p i hp
  exact ⟨k, hk.region_eq S base⟩

theorem tiling_vertex_star (p : ℂ)
    (hp : ∃ i : S.tiling.Cell, Complex.equivRealProd p ∈ range (S.tiling.tile i).polygon.vertices) :
    ∃ shape : Fin 7, ∃ r : Fin 10, ∀ i : S.tiling.Cell,
      Complex.equivRealProd p ∈ range (S.tiling.tile i).polygon.vertices →
      ∃ k ∈ rotatedStar shape r, (S.tiling.tile i).region = k.regionAt p (S.tileChart base).scale := by
  let A : Set StarCorner := {k | ∃ i : S.tiling.Cell, HasCorner S base p i k}
  obtain ⟨i, hi⟩ := hp
  obtain ⟨root, hroot⟩ := hasCorner_of_vertex S base p i hi
  have hdisj ⦃a b : StarCorner⦄ (ha : a ∈ A) (hb : b ∈ A) (d : Fin 10)
      (hda : a.occupies d) (hdb : b.occupies d) : a = b := by
    obtain ⟨i, hi⟩ := ha
    obtain ⟨j, hj⟩ := hb
    have h := eq_of_nonoverlapping_tiles S base hi hj hda hdb
    subst j
    exact hasCorner_unique S base hi hj
  have hnext ⦃a : StarCorner⦄ (ha : a ∈ A) :
      ∃ b ∈ A, a.lastRay = b.firstRay ∧ a.compatible b = true := by
    obtain ⟨i, hi⟩ := ha
    obtain ⟨j, b, hb, hray, hcompat⟩ := hasCorner_successor S base hi
    exact ⟨b, ⟨j, hb⟩, hray, hcompat⟩
  obtain ⟨shape, r, hr⟩ := corner_cycle_classification A (root := root) ⟨i, hroot⟩ hdisj hnext
  refine ⟨shape, r, fun j hj => ?_⟩
  obtain ⟨k, hk⟩ := hasCorner_of_vertex S base p j hj
  exact ⟨k, hr k ⟨j, hk⟩, hk.region_eq S base⟩

end PenroseCoord
end MO407222
end MO407222_PenroseVertexStars
section MO407222_PenroseUniformPatches

open Set OMA.S_mo_407222

namespace MO407222

open PenroseCoord

namespace PenroseStage

private def vertexPatch (S : PenroseStage) (p : Plane) : Set Plane :=
  ⋃ i : {i : S.tiling.Cell // p ∈ range (S.tiling.tile i).polygon.vertices}, (S.tiling.tile i).region

private theorem mem_interior_vertexPatch (S : PenroseStage) (x : Plane) :
    ∃ p, (∀ i : S.tiling.Cell, x ∈ (S.tiling.tile i).region →
      p ∈ range (S.tiling.tile i).polygon.vertices) ∧ x ∈ _root_.interior (S.vertexPatch p) := by
  obtain ⟨p, hp⟩ := S.exists_common_corner_of_shared_point x
  let T := S.tiling
  let U : Set Plane :=
    ⋃ i : {i : T.Cell // p ∉ range (T.tile i).polygon.vertices}, (T.tile i).region
  have hU : IsClosed U :=
    ((tile_regions_locallyFinite T).comp_injective Subtype.val_injective).isClosed_iUnion
      fun i => (region_isCompact T i).isClosed
  refine ⟨p, hp, mem_interior.mpr ⟨Uᶜ, ?_, hU.isOpen_compl, ?_⟩⟩
  · intro y hy
    have hY : y ∈ ⋃ i : T.Cell, (T.tile i).region := by rw [T.covers]; trivial
    obtain ⟨i, hi⟩ := mem_iUnion.mp hY
    have hcorner : p ∈ range (T.tile i).polygon.vertices := by
      by_contra h
      exact hy (mem_iUnion.mpr ⟨⟨i, h⟩, hi⟩)
    exact mem_iUnion.mpr ⟨⟨i, hcorner⟩, hi⟩
  · intro hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact i.property (hp i hi)

private theorem vertex_of_mem_interior_vertexPatch {S : PenroseStage} {x p : Plane} {i : S.tiling.Cell}
    (hx : x ∈ _root_.interior (S.vertexPatch p)) (hi : x ∈ (S.tiling.tile i).region) :
    p ∈ range (S.tiling.tile i).polygon.vertices := by
  rw [← (S.tiling.tile i).regularRegion] at hi
  obtain ⟨y, hy, hyi⟩ := mem_closure_iff.mp hi _ isOpen_interior hx
  obtain ⟨j, hj⟩ := mem_iUnion.mp (interior_subset hy)
  have he := tile_eq_of_mem_interior_mem hyi hj
  rw [he]
  exact j.property

end PenroseStage

private abbrev PatchCode := Bool × (Fin 4 → Set StarCorner)

private instance : Finite StarCorner :=
  Finite.of_injective (fun k : StarCorner => (k.kite, k.vertex, k.turn)) (by
    rintro ⟨a, i, r⟩ ⟨b, j, s⟩ h
    cases h
    rfl)

private noncomputable def codedPatch (d : PatchCode) (a : Fin 4) : Set Plane :=
  ⋃ k : d.2 a, k.val.regionAt (Complex.equivRealProd.symm (penroseVertex d.1 false a)) 1

private theorem reference_isCompact (kite : Bool) : IsCompact (penroseRegion kite false) := by
  unfold penroseRegion
  exact ((finite_singleton _).insert _ |>.insert _ |>.isCompact_convexHull ℝ).union
    ((finite_singleton _).insert _ |>.insert _ |>.isCompact_convexHull ℝ)

private theorem uniform_code_radius :
    ∃ δ > 0, ∀ d : PatchCode, penroseRegion d.1 false ⊆ ⋃ a, _root_.interior (codedPatch d a) →
      ∀ x ∈ penroseRegion d.1 false, ∃ a, Metric.ball x δ ⊆ _root_.interior (codedPatch d a) := by
  classical
  let _ : Fintype PatchCode := Fintype.ofFinite _
  have h (d : PatchCode) :
      ∃ δ > 0, (penroseRegion d.1 false ⊆ ⋃ a, _root_.interior (codedPatch d a)) →
        ∀ x ∈ penroseRegion d.1 false, ∃ a, Metric.ball x δ ⊆ _root_.interior (codedPatch d a) := by
    by_cases hd : penroseRegion d.1 false ⊆ ⋃ a, _root_.interior (codedPatch d a)
    · obtain ⟨ε, hε, he⟩ := lebesgue_number_lemma_of_metric (reference_isCompact d.1)
        (fun a => isOpen_interior (s := codedPatch d a)) hd
      exact ⟨ε, hε, fun _ => he⟩
    · exact ⟨1, zero_lt_one, fun h' => (hd h').elim⟩
  choose radius hpos hcover using h
  have hne : (Finset.univ : Finset PatchCode).Nonempty :=
    ⟨(false, fun _ => ∅), Finset.mem_univ _⟩
  obtain ⟨d₀, _, hmin⟩ := Finset.exists_min_image Finset.univ radius hne
  refine ⟨radius d₀, hpos d₀, fun d hd x hx => ?_⟩
  obtain ⟨a, ha⟩ := hcover d hd x hx
  exact ⟨a, (Metric.ball_subset_ball (hmin d (Finset.mem_univ _))).trans ha⟩

private theorem image_unit_regionAt (k : StarCorner) (p c s : ℂ) (hs : s ≠ 0) :
    cartesianSimilarity c s hs '' k.regionAt p 1 = k.regionAt (c + s * p) s := by
  unfold StarCorner.regionAt
  rw [image_image]
  congr 1
  funext x
  simp only [cartesianSimilarity_apply, Equiv.symm_apply_apply, one_mul]
  congr 1
  ring

namespace PenroseStage

private theorem exists_patch_code (S : PenroseStage) (i : S.tiling.Cell) :
    ∃ d : PatchCode, d.1 = (S.tileChart i).kite ∧ ∀ a : Fin 4,
      (S.tileChart i).affine '' codedPatch d a = S.vertexPatch ((S.tileChart i).normalPoint a) := by
  let K := S.tileChart i
  let p (a : Fin 4) := K.center + K.scale * Complex.equivRealProd.symm (penroseVertex K.kite false a)
  have hp (a : Fin 4) : K.normalPoint a = Complex.equivRealProd (p a) := rfl
  let C (a : Fin 4) : Set StarCorner := {k | ∃ j : S.tiling.Cell,
    K.normalPoint a ∈ range (S.tiling.tile j).polygon.vertices ∧
    (S.tiling.tile j).region = k.regionAt (p a) K.scale}
  refine ⟨(K.kite, C), rfl, fun a => ?_⟩
  change K.affine '' (⋃ k : C a,
    k.val.regionAt (Complex.equivRealProd.symm (penroseVertex K.kite false a)) 1) = _
  rw [image_iUnion]
  simp only [PenroseTileChart.affine, image_unit_regionAt]
  ext x
  constructor
  · intro hx
    obtain ⟨k, hk⟩ := mem_iUnion.mp hx
    obtain ⟨j, hj, he⟩ := k.property
    exact mem_iUnion.mpr ⟨⟨j, hj⟩, he.symm ▸ hk⟩
  · intro hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    have hj' : Complex.equivRealProd (p a) ∈ range (S.tiling.tile j).polygon.vertices :=
      (hp a) ▸ j.property
    obtain ⟨k, he⟩ := regionAt_of_vertex S i (p a) j hj'
    exact mem_iUnion.mpr ⟨⟨k, j, j.property, he⟩, he ▸ hj⟩

theorem exists_uniform_common_vertex :
    ∃ η > 0, ∀ (S : PenroseStage) (x : Plane),
      ∃ i : S.tiling.Cell, ∃ p ∈ range (S.tiling.tile i).polygon.vertices,
        ∀ j : S.tiling.Cell, (((S.tiling.tile j).region ∩ Metric.closedBall x (η * S.short))).Nonempty →
          p ∈ range (S.tiling.tile j).polygon.vertices := by
  obtain ⟨δ, hδ, hcover⟩ := uniform_code_radius
  refine ⟨δ / 4, by positivity, fun S x => ?_⟩
  have hX : x ∈ ⋃ i : S.tiling.Cell, (S.tiling.tile i).region := by rw [S.tiling.covers]; trivial
  obtain ⟨i, hi⟩ := mem_iUnion.mp hX
  let K := S.tileChart i
  let F := K.affine
  let E := F.toContinuousAffineEquiv.toHomeomorph
  obtain ⟨d, hd, hdPatch⟩ := S.exists_patch_code i
  have htile : (S.tiling.tile i).region = F '' penroseRegion d.1 false := by
    rw [hd]
    exact K.region_eq_normal
  have hpatch (a : Fin 4) : E '' _root_.interior (codedPatch d a) =
      _root_.interior (S.vertexPatch (K.normalPoint a)) := by
    rw [E.image_interior]
    exact congrArg _root_.interior (hdPatch a)
  have hsub : penroseRegion d.1 false ⊆ ⋃ a, _root_.interior (codedPatch d a) := by
    intro v hv
    have hvI : F v ∈ (S.tiling.tile i).region := htile.symm ▸ mem_image_of_mem F hv
    obtain ⟨p, hp, hpint⟩ := S.mem_interior_vertexPatch (F v)
    obtain ⟨b, rfl⟩ := hp i hvI
    obtain ⟨a, rfl⟩ := K.normalIndex.surjective b
    rw [K.normal_vertex, ← hpatch] at hpint
    obtain ⟨u, hu, hu'⟩ := hpint
    exact mem_iUnion.mpr ⟨a, (F.injective hu') ▸ hu⟩
  obtain ⟨y, hy, rfl⟩ := htile ▸ hi
  obtain ⟨a, ha⟩ := hcover d hsub y hy
  refine ⟨i, K.normalPoint a, ⟨K.normalIndex a, K.normal_vertex a⟩, ?_⟩
  rintro j ⟨q, hqj, hqy⟩
  have hdist := (cartesianSimilarity_dist K.center K.scale K.scale_ne (F.symm q) y).2
  change ‖K.scale‖ * dist (F.symm q) y ≤ 2 * dist (F (F.symm q)) (F y) at hdist
  rw [F.apply_symm_apply, K.norm_scale] at hdist
  have hq' : dist q (F y) ≤ δ / 4 * S.short := Metric.mem_closedBall.mp hqy
  have hball : F.symm q ∈ Metric.ball y δ := by
    apply Metric.mem_ball.mpr
    apply (mul_lt_mul_iff_right₀ S.short_pos).mp
    calc
      S.short * dist (F.symm q) y ≤ 2 * dist q (F y) := hdist
      _ ≤ 2 * (δ / 4 * S.short) := mul_le_mul_of_nonneg_left hq' (by norm_num)
      _ < S.short * δ := by nlinarith [mul_pos hδ S.short_pos]
  have hqi : q ∈ _root_.interior (S.vertexPatch (K.normalPoint a)) := by
    rw [← hpatch]
    exact ⟨F.symm q, ha hball, F.apply_symm_apply _⟩
  exact vertex_of_mem_interior_vertexPatch hqi hqj

theorem linearlyRepetitive (S : PenroseStage) : LinearlyRepetitive S.tiling := by
  obtain ⟨η, hη, hlocal⟩ := exists_uniform_common_vertex
  refine S.linearlyRepetitive_of_ball_star_cover hη (fun n x => ?_)
  let T := S.level n
  obtain ⟨i, p, hp, hvertices⟩ := hlocal T x
  let z := Complex.equivRealProd.symm p
  have he : Complex.equivRealProd z = p := Complex.equivRealProd.apply_symm_apply p
  obtain ⟨shape, r, hregions⟩ := tiling_vertex_star T i z ⟨i, he.symm ▸ hp⟩
  exact ⟨i, z, shape, r, fun G hG => hregions G (he.symm ▸ hvertices G hG)⟩

end PenroseStage

theorem penrose_linearlyRepetitive (T : PlaneTiling) (hT : IsPenroseP2 T) : LinearlyRepetitive T := by
  obtain ⟨S, rfl⟩ := PenroseStage.exists_initial T hT
  exact S.linearlyRepetitive

end MO407222
end MO407222_PenroseUniformPatches

open Set OMA.S_mo_407222 MO407222

theorem mo_407222_r1_h2 : OMA.R_mo_407222_R1.H2 := by
  intro T hT
  obtain ⟨bounds⟩ := penrose_uniformTileBounds hT
  obtain ⟨c, hc, hrep⟩ := penrose_linearlyRepetitive T hT
  refine ⟨⟨bounds.innerRadius, bounds.outerRadius, bounds.center, bounds.inner_pos,
    bounds.outer_pos, fun i => ⟨bounds.inner_subset i, bounds.subset_outer i⟩⟩, c, hc, ?_⟩
  intro l r b t L R B U s hs hwidth hwidth' hheight hheight' hw hh
  have hcs : 0 < c * s := mul_pos (zero_lt_one.trans_le hc) (zero_lt_one.trans_le hs)
  let A : Rectangle := ⟨l, r, b, t, by linarith, by linarith⟩
  let D : Rectangle := ⟨L, R, B, U, by linarith, by linarith⟩
  obtain ⟨u, hu, hcopy⟩ := hrep A D s hs ⟨hwidth, hwidth', hheight, hheight'⟩ hw hh
  exact ⟨u, hu.1, hu.2.1, hu.2.2.1, hu.2.2.2,
    fun i hi => hcopy i ((mem_containedTiles T A i).mpr hi)⟩

end

-- assembled piece 4: mo-407222.R1.H3.lean; imports removed; 148 identical later blocks removed; 0 raw-conflict blocks preserved in named scope; no piece namespace wrapper
section

section MO407222_Boxes

namespace MO407222

open Filter Finset Set
open scoped BigOperators Topology

namespace Rectangle

end Rectangle

end MO407222
end MO407222_Boxes
section MO407222_Repetitive

namespace MO407222.Rectangle

open Filter Finset Set
open scoped BigOperators Topology

end MO407222.Rectangle
end MO407222_Repetitive
section MO407222_Finite

namespace MO407222

open Finset OMA.S_mo_407222 SimpleGraph
open scoped BigOperators Classical ENNReal Topology

end MO407222
end MO407222_Finite
section MO407222_Honeycomb

namespace MO407222

open scoped BigOperators
open SimpleGraph

noncomputable section

section Expectation

open Finset Fintype

end Expectation

section Grid

open Finset

end Grid

section BoxExpectations

open Finset Fintype

end BoxExpectations

section Truncation

open Finset Fintype

end Truncation

section BoxPartition

open Finset Fintype

end BoxPartition

section Limits

open Filter
open scoped Topology

end Limits

section TileSampling

open Finset

end TileSampling

section Concentration

open Finset Fintype

end Concentration

section Recoloring

open Finset

end Recoloring

section AverageSize

open Finset Fintype Filter
open scoped Topology

end AverageSize

section PeriodicDegrees

open Finset

end PeriodicDegrees

section ClusterAverage

open Finset Fintype Filter
open scoped Topology

end ClusterAverage

section InducedPatch

open Finset Fintype

end InducedPatch

end

end MO407222
end MO407222_Honeycomb
section MO407222_Dual
open Finset OMA.S_mo_407222
open scoped BigOperators

namespace MO407222.Tiling

end MO407222.Tiling
end MO407222_Dual
section MO407222_Periodic

namespace MO407222

open Filter Finset OMA.S_mo_407222 SimpleGraph
open scoped BigOperators Classical ENNReal Topology

end MO407222
end MO407222_Periodic
section MO407222_Spatial

namespace MO407222

open Filter Finset OMA.S_mo_407222 SimpleGraph
open scoped BigOperators Classical ENNReal Topology

end MO407222
end MO407222_Spatial
section MO407222_TileBounds

namespace MO407222

open Filter Finset Set MeasureTheory OMA.S_mo_407222
open scoped BigOperators Classical ENNReal Topology

namespace UniformTileBounds

variable {T : PlaneTiling} (U : UniformTileBounds T)

end UniformTileBounds

end MO407222
end MO407222_TileBounds
section MO407222_WindowLimits

namespace MO407222

open Filter Finset Set OMA.S_mo_407222
open scoped BigOperators Classical ENNReal Topology

end MO407222
end MO407222_WindowLimits

open Set OMA.S_mo_407222 MO407222

theorem mo_407222_r1_h3 : OMA.R_mo_407222_R1.H3 := by
  intro T hBounds hRep k hk s
  obtain ⟨a, b, center, ha, hb, hcenter⟩ := hBounds
  obtain ⟨c, hc, hcopy⟩ := hRep
  let U : UniformTileBounds T := ⟨a, b, ha, hb, center, fun i => (hcenter i).1,
    fun i => (hcenter i).2⟩
  apply spatialAnswer_of_linearlyRepetitive T U _ k hk s
  refine ⟨c, hc, ?_⟩
  intro A B σ hσ hA hw hh
  obtain ⟨u, hL, hR, hB, hT, htiles⟩ := hcopy A.left A.right A.bottom A.top
    B.left B.right B.bottom B.top σ hσ hA.1 hA.2.1 hA.2.2.1 hA.2.2.2 hw hh
  exact ⟨u, ⟨hL, hR, hB, hT⟩,
    fun i hi => htiles i ((mem_containedTiles T A i).mp hi)⟩

end

-- assembled piece 5: mo-407222.R1.H4.lean; imports removed; 162 identical later blocks removed; 0 raw-conflict blocks preserved in named scope; no piece namespace wrapper
section

section MO407222_Finite

namespace MO407222

open Finset OMA.S_mo_407222 SimpleGraph
open scoped BigOperators Classical ENNReal Topology

end MO407222
end MO407222_Finite
section MO407222_PathLaw

namespace MO407222

open Finset MeasureTheory OMA.S_mo_407222 SimpleGraph
open scoped BigOperators Classical ENNReal

noncomputable def colorLaw (V : Type) (k : ℕ) [NeZero k] : Measure (V → Fin k) :=
  Measure.infinitePi fun _ : V => (PMF.uniformOfFintype (Fin k)).toMeasure

theorem measure_common_color_avoided {V : Type} (k : ℕ) [NeZero k] (s t : Finset V)
    (hs : s.Nonempty) (hd : Disjoint s t) :
    colorLaw V k {c | ∃ a : Fin k, (∀ v ∈ s, c v = a) ∧ (∀ v ∈ t, c v ≠ a)} =
      ((k : ℝ≥0∞)⁻¹) ^ (s.card - 1) * (1 - (k : ℝ≥0∞)⁻¹) ^ t.card := by
  let colorAt (a : Fin k) (v : V) := if v ∈ s then ({a} : Set (Fin k)) else {a}ᶜ
  let colorClass (a : Fin k) := Set.pi (↑(s ∪ t) : Set V) (colorAt a)
  have agree (a : Fin k) (c : V → Fin k) : c ∈ colorClass a ↔
      (∀ v ∈ s, c v = a) ∧ (∀ v ∈ t, c v ≠ a) := by
    constructor
    · intro h
      exact ⟨fun v hv => by simpa [colorAt, hv] using h v (mem_union_left t hv),
        fun v hv => by
          have hv' : v ∉ s := fun hvs => Finset.disjoint_left.mp hd hvs hv
          simpa [colorAt, hv'] using h v (mem_union_right s hv)⟩
    · rintro ⟨he,hn⟩ v hv
      by_cases h : v ∈ s
      · simpa [colorAt, h] using he v h
      · simpa [colorAt, h] using hn v ((mem_union.mp hv).resolve_left h)
  have partition : {c : V → Fin k | ∃ a : Fin k, (∀ v ∈ s, c v = a) ∧ (∀ v ∈ t, c v ≠ a)} =
      ⋃ a, colorClass a := Set.ext fun _ => by simp [agree]
  obtain ⟨v,hv⟩ := hs
  have disjointClasses : Pairwise (fun a b => Disjoint (colorClass a) (colorClass b)) := by
    intro a b hab
    refine Set.disjoint_left.mpr fun c ha hb => hab ?_
    exact (((agree a c).mp ha).1 v hv).symm.trans (((agree b c).mp hb).1 v hv)
  have measurableAt (a : Fin k) (v : V) : MeasurableSet (colorAt a v) := by
    unfold colorAt
    split_ifs
    · exact measurableSet_singleton _
    · exact (measurableSet_singleton _).compl
  have measurableClass (a : Fin k) : MeasurableSet (colorClass a) :=
    MeasurableSet.pi (s ∪ t).countable_toSet (fun v _ => measurableAt a v)
  rw [partition, measure_iUnion disjointClasses measurableClass, tsum_fintype]
  let p : ℝ≥0∞ := (k : ℝ≥0∞)⁻¹
  have singletonMass (a : Fin k) : (PMF.uniformOfFintype (Fin k)).toMeasure {a} = p := by
    simp only [PMF.toMeasure_apply_singleton, measurableSet_singleton, PMF.uniformOfFintype_apply,
      Fintype.card_fin, p]
  have classMass (a : Fin k) : colorLaw V k (colorClass a) = p ^ s.card * (1-p) ^ t.card := by
    unfold colorLaw colorClass
    rw [Measure.infinitePi_pi _ (fun v _ => measurableAt a v), prod_union hd]
    congr 1
    · rw [← prod_const]
      exact prod_congr rfl fun v hv => by simp [colorAt, hv, singletonMass]
    · rw [← prod_const]
      apply prod_congr rfl
      intro v hv
      have hv' : v ∉ s := fun hvs => Finset.disjoint_left.mp hd hvs hv
      simp only [colorAt, if_neg hv']
      rw [measure_compl (measurableSet_singleton _) (measure_ne_top _ _), measure_univ, singletonMass]
  simp only [classMass, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  nth_rw 1 [show s.card = 1 + (s.card - 1) by have := card_pos.mpr ⟨v,hv⟩; omega]
  rw [pow_add, pow_one, mul_assoc, show p = (k : ℝ≥0∞)⁻¹ from rfl,
    ENNReal.mul_inv_cancel_left (by simp [NeZero.ne k]) (by simp)]

theorem measure_constant_color {V : Type} (k : ℕ) [NeZero k] (s : Finset V) (hs : s.Nonempty) :
    colorLaw V k {c | ∃ a : Fin k, ∀ v ∈ s, c v = a} = ((k : ℝ≥0∞)⁻¹) ^ (s.card - 1) := by
  simpa using measure_common_color_avoided k s ∅ hs (disjoint_empty_right s)

theorem measure_color_agreement {V : Type} (k : ℕ) [NeZero k] {v w : V} (hvw : v ≠ w) :
    colorLaw V k {c | c v = c w} = (k : ℝ≥0∞)⁻¹ := by
  let s : Finset V := {v,w}
  have eventEq : {c : V → Fin k | c v = c w} = {c | ∃ a : Fin k, ∀ u ∈ s, c u = a} := by
    ext c
    simp only [Set.mem_ofPred_eq, s, mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]
    exact ⟨fun h => ⟨c w,h,rfl⟩, fun ⟨_,hv,hw⟩ => hv.trans hw.symm⟩
  rw [eventEq, measure_constant_color k s ⟨v,mem_insert_self _ _⟩]
  simp [s, hvw]

theorem measure_color_agreement_via_some {V : Type} (k : ℕ) [NeZero k] {v w : V}
    (hvw : v ≠ w) (s : Finset V) (hv : v ∉ s) (hw : w ∉ s) :
    colorLaw V k {c | c v = c w ∧ ∃ u ∈ s, c u = c v} =
      (k : ℝ≥0∞)⁻¹ * (1 - (1 - (k : ℝ≥0∞)⁻¹) ^ s.card) := by
  let E : Set (V → Fin k) := {c | c v = c w}
  let F : Set (V → Fin k) := {c | c v = c w ∧ ∀ u ∈ s, c u ≠ c v}
  have hEF : F ⊆ E := fun _ h => h.1
  have hMeasE : MeasurableSet E := measurableSet_eq_fun (measurable_pi_apply v) (measurable_pi_apply w)
  have hMeasF : MeasurableSet F := by
    have eq : F = E ∩ ⋂ u : s, {c : V → Fin k | c u.val ≠ c v} := by ext c; simp [F,E]
    rw [eq]
    exact hMeasE.inter (MeasurableSet.iInter fun u =>
      (measurableSet_eq_fun (measurable_pi_apply u.val) (measurable_pi_apply v)).compl)
  have hF : F = {c | ∃ a : Fin k, (∀ u ∈ ({v,w} : Finset V), c u = a) ∧ (∀ u ∈ s, c u ≠ a)} := by
    ext c
    simp only [F, Set.mem_ofPred_eq, mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]
    constructor
    · rintro ⟨h,h'⟩
      exact ⟨c v,⟨rfl,h.symm⟩,h'⟩
    · rintro ⟨a,⟨h,h'⟩,hn⟩
      exact ⟨h.trans h'.symm,fun u hu => h.symm ▸ hn u hu⟩
  let p : ℝ≥0∞ := (k : ℝ≥0∞)⁻¹
  have hMass : colorLaw V k F = p * (1-p) ^ s.card := by
    rw [hF, measure_common_color_avoided k {v,w} s ⟨v,mem_insert_self _ _⟩ (by simp [hv,hw])]
    simp [p, hvw]
  have hDiff : {c : V → Fin k | c v = c w ∧ ∃ u ∈ s, c u = c v} = E \ F := by
    ext c
    simp [E,F,and_comm]
    tauto
  rw [hDiff, measure_sdiff hEF hMeasF.nullMeasurableSet (by
    rw [hMass]
    apply ENNReal.mul_ne_top (by simp [p, NeZero.ne k])
    exact ne_top_of_le_ne_top (by simp) (pow_le_one₀ (zero_le) tsub_le_self)),
    show colorLaw V k E = p from measure_color_agreement k hvw, hMass]
  change p - p * (1-p) ^ s.card = p * (1 - (1-p) ^ s.card)
  rw [ENNReal.mul_sub (fun _ _ => by simp [p, NeZero.ne k]), mul_one]

theorem measure_monochromatic_path {V : Type} (k : ℕ) [NeZero k] (G : SimpleGraph V)
    {v w : V} (p : G.Walk v w) (hp : p.IsPath) :
    colorLaw V k {c | ∀ u ∈ p.support, c u = c v} = ((k : ℝ≥0∞)⁻¹) ^ p.length := by
  let s := p.support.toFinset
  have hv : v ∈ s := List.mem_toFinset.mpr p.start_mem_support
  have eventEq : {c : V → Fin k | ∀ u ∈ p.support, c u = c v} =
      {c | ∃ a : Fin k, ∀ u ∈ s, c u = a} := by
    ext c
    constructor
    · intro h
      exact ⟨c v,fun u hu => h u (List.mem_toFinset.mp hu)⟩
    · intro h u hu
      obtain ⟨a,ha⟩ := h
      exact (ha u (List.mem_toFinset.mpr hu)).trans (ha v hv).symm
  rw [eventEq, measure_constant_color k s ⟨v,hv⟩]
  simp [s, List.toFinset_card_of_nodup hp.support_nodup, Walk.length_support]

private def WalkCode {V : Type} (G : SimpleGraph V) : ℕ → V → Type
  | 0, _ => PUnit
  | n+1, v => Σ u : G.neighborSet v, WalkCode G n u.val

private noncomputable abbrev walkCodeFintype {V : Type} (G : SimpleGraph V)
    [∀ v, Fintype (G.neighborSet v)] : ∀ n v, Fintype (WalkCode G n v)
  | 0, _ => inferInstanceAs (Fintype PUnit)
  | n+1, v => by
    letI (u : G.neighborSet v) := walkCodeFintype G n u.val
    exact inferInstanceAs (Fintype (Σ u : G.neighborSet v, WalkCode G n u.val))

noncomputable local instance {V : Type} (G : SimpleGraph V) [∀ v, Fintype (G.neighborSet v)]
    (n : ℕ) (v : V) : Fintype (WalkCode G n v) := walkCodeFintype G n v

private def codedWalk {V : Type} (G : SimpleGraph V) : ∀ {n v}, WalkCode G n v → Σ w, G.Walk v w
  | 0, v, _ => ⟨v,.nil⟩
  | _+1, _, ⟨u,j⟩ => let q := codedWalk G j; ⟨q.1,q.2.cons u.property⟩

private theorem coded_length {V : Type} (G : SimpleGraph V) {n v} (j : WalkCode G n v) :
    (codedWalk G j).2.length = n := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    rcases j with ⟨u,j⟩
    exact congrArg Nat.succ (ih j)

private theorem exists_code {V : Type} (G : SimpleGraph V) {v w : V} (q : G.Walk v w) :
    ∃ j : WalkCode G q.length v, codedWalk G j = ⟨w,q⟩ := by
  induction q with
  | nil => exact ⟨PUnit.unit,rfl⟩
  | cons h q ih =>
    obtain ⟨j,hj⟩ := ih
    refine ⟨⟨⟨_,h⟩,j⟩,?_⟩
    change (⟨(codedWalk G j).1,(codedWalk G j).2.cons h⟩ : Σ w, G.Walk _ w) = _
    rw [hj]

private theorem card_walkCode_le {V : Type} (G : SimpleGraph V) [∀ v, Fintype (G.neighborSet v)]
    (d : ℕ) (degreeBound : ∀ v, G.degree v ≤ d) (n : ℕ) (v : V) :
    Fintype.card (WalkCode G n v) ≤ d ^ n := by
  induction n generalizing v with
  | zero => change Fintype.card PUnit ≤ d ^ 0; simp
  | succ n ih =>
    change Fintype.card (Σ u : G.neighborSet v, WalkCode G n u.val) ≤ _
    rw [Fintype.card_sigma]
    calc
      _ ≤ ∑ _u : G.neighborSet v, d ^ n := sum_le_sum (fun u _ => ih u.val)
      _ = G.degree v * d ^ n := by
        simp only [sum_const, card_univ, nsmul_eq_mul, Nat.cast_id, card_neighborSet_eq_degree]
      _ ≤ d ^ (n+1) := by rw [pow_succ']; exact Nat.mul_le_mul_right _ (degreeBound v)

private def codedEvent {V : Type} (G : SimpleGraph V) (k : ℕ) {n : ℕ} {v : V}
    (j : WalkCode G n v) : Set (V → Fin k) :=
  {c | (codedWalk G j).2.IsPath ∧ ∀ u ∈ (codedWalk G j).2.support, c u = c v}

private theorem path_exists_eq_iUnion {V : Type} (G : SimpleGraph V) (k n : ℕ) (v : V) :
    {c : V → Fin k | ∃ (w : V) (p : G.Walk v w), p.length = n ∧ p.IsPath ∧ ∀ u ∈ p.support, c u = c v} =
      ⋃ j : WalkCode G n v, codedEvent G k j := by
  ext c
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, codedEvent]
  constructor
  · rintro ⟨w,p,rfl,hp,hc⟩
    obtain ⟨j,hj⟩ := exists_code G p
    exact ⟨j,by rw [hj]; exact ⟨hp,hc⟩⟩
  · rintro ⟨j,hp,hc⟩
    exact ⟨_,(codedWalk G j).2,coded_length G j,hp,hc⟩

private theorem sum_codedEvent_le {V : Type} (G : SimpleGraph V)
    [∀ v, Fintype (G.neighborSet v)] (d : ℕ) (degreeBound : ∀ v, G.degree v ≤ d)
    (k : ℕ) [NeZero k] (n : ℕ) (v : V) :
    (∑' j : WalkCode G n v, colorLaw V k (codedEvent G k j)) ≤ ((d : ℝ≥0∞) / k) ^ n := by
  rw [tsum_fintype]
  calc
    _ ≤ ∑ _j : WalkCode G n v, ((k : ℝ≥0∞)⁻¹) ^ n := by
      apply sum_le_sum
      intro j _
      by_cases hp : (codedWalk G j).2.IsPath
      · simp only [codedEvent, hp, true_and]
        rw [measure_monochromatic_path k G _ hp, coded_length]
      · simp [codedEvent, hp]
    _ = (Fintype.card (WalkCode G n v) : ℝ≥0∞) * ((k : ℝ≥0∞)⁻¹) ^ n := by
      simp [nsmul_eq_mul]
    _ ≤ _ := by
      rw [div_eq_mul_inv, mul_pow]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_walkCode_le G d degreeBound n v) zero_le

theorem measure_exists_monochromatic_path_le {V : Type} (G : SimpleGraph V)
    [∀ v, Fintype (G.neighborSet v)] (d : ℕ) (degreeBound : ∀ v, G.degree v ≤ d)
    (k : ℕ) [NeZero k] (n : ℕ) (v : V) :
    colorLaw V k {c | ∃ (w : V) (p : G.Walk v w), p.length = n ∧ p.IsPath ∧ ∀ u ∈ p.support, c u = c v} ≤
      ((d : ℝ≥0∞) / k) ^ n := by
  rw [path_exists_eq_iUnion]
  exact (measure_iUnion_le _).trans (sum_codedEvent_le G d degreeBound k n v)

def endpointEvent {V : Type} (G : SimpleGraph V) (k n : ℕ) (v w : V) : Set (V → Fin k) :=
  {c | ∃ p : G.Walk v w, p.length = n ∧ p.IsPath ∧ ∀ u ∈ p.support, c u = c v}

private theorem endpoint_eq_iUnion {V : Type} (G : SimpleGraph V) (k n : ℕ) (v w : V) :
    endpointEvent G k n v w = ⋃ j : WalkCode G n v,
      if (codedWalk G j).1 = w then codedEvent G k j else ∅ := by
  ext c
  simp only [Set.mem_iUnion, endpointEvent, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨p,rfl,hp,hc⟩
    obtain ⟨j,hj⟩ := exists_code G p
    have hw : (codedWalk G j).1 = w := congrArg Sigma.fst hj
    refine ⟨j,?_⟩
    rw [if_pos hw]
    simp only [codedEvent, Set.mem_ofPred_eq]
    rw [hj]
    exact ⟨hp,hc⟩
  · rintro ⟨j,h⟩
    split_ifs at h with hj
    · have hc := h
      simp only [codedEvent, Set.mem_ofPred_eq] at hc
      subst w
      exact ⟨_,coded_length G j,hc⟩
    · exact h.elim

theorem endpointEvent_measurable {V : Type} (G : SimpleGraph V)
    [∀ v, Fintype (G.neighborSet v)] (k n : ℕ) (v w : V) : MeasurableSet (endpointEvent G k n v w) := by
  rw [endpoint_eq_iUnion]
  apply MeasurableSet.iUnion
  intro j
  by_cases h : (codedWalk G j).1 = w
  · rw [if_pos h]
    by_cases hp : (codedWalk G j).2.IsPath
    · simp only [codedEvent, hp, true_and]
      let s := (codedWalk G j).2.support.toFinset
      classical
      have eq_set : {c : V → Fin k | ∀ u ∈ (codedWalk G j).2.support, c u = c v} =
          ⋂ u : s, {c | c u.val = c v} := by
        ext c
        simp [s]
      rw [eq_set]
      exact MeasurableSet.iInter (fun _ => measurableSet_eq_fun (measurable_pi_apply _) (measurable_pi_apply _))
    · simp [codedEvent, hp]
  · simp [h]

private theorem sum_endpoint_le {V : Type} (G : SimpleGraph V)
    [∀ v, Fintype (G.neighborSet v)] (d : ℕ) (degreeBound : ∀ v, G.degree v ≤ d)
    (k : ℕ) [NeZero k] (n : ℕ) (v : V) :
    (∑' w : V, colorLaw V k (endpointEvent G k n v w)) ≤ ((d : ℝ≥0∞) / k) ^ n := by
  calc
    _ ≤ ∑' w : V, ∑' j : WalkCode G n v, if (codedWalk G j).1 = w then colorLaw V k (codedEvent G k j) else 0 := by
      apply ENNReal.tsum_le_tsum
      intro w
      rw [endpoint_eq_iUnion]
      refine (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun j => ?_)
      split_ifs <;> simp
    _ = ∑' j : WalkCode G n v, colorLaw V k (codedEvent G k j) := by
      rw [ENNReal.tsum_comm]
      exact tsum_congr fun j => tsum_ite_eq' _ _
    _ ≤ _ := sum_codedEvent_le G d degreeBound k n v

theorem sum_long_path_endpoint_probabilities_le {V : Type} (G : SimpleGraph V)
    [∀ v, Fintype (G.neighborSet v)] (d : ℕ) (degreeBound : ∀ v, G.degree v ≤ d)
    (k : ℕ) [NeZero k] (n : ℕ) (v : V) :
    (∑' w : V, colorLaw V k
      {c | ∃ p : G.Walk v w, n ≤ p.length ∧ p.IsPath ∧ ∀ u ∈ p.support, c u = c v}) ≤
        ((d : ℝ≥0∞) / k) ^ n * (1 - (d : ℝ≥0∞) / k)⁻¹ := by
  have unionEq (w : V) : {c : V → Fin k | ∃ p : G.Walk v w, n ≤ p.length ∧ p.IsPath ∧
        ∀ u ∈ p.support, c u = c v} = ⋃ a : ℕ, endpointEvent G k (n+a) v w := by
    ext c
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, endpointEvent]
    constructor
    · rintro ⟨p,hl,hp,hc⟩
      exact ⟨p.length-n,p,by omega,hp,hc⟩
    · rintro ⟨a,p,hl,hp,hc⟩
      exact ⟨p,by omega,hp,hc⟩
  simp only [unionEq]
  calc
    _ ≤ ∑' w : V, ∑' a : ℕ, colorLaw V k (endpointEvent G k (n+a) v w) :=
      ENNReal.tsum_le_tsum (fun _ => measure_iUnion_le _)
    _ ≤ ∑' a : ℕ, ((d : ℝ≥0∞) / k) ^ (n+a) := by
      rw [ENNReal.tsum_comm]
      exact ENNReal.tsum_le_tsum (fun a => sum_endpoint_le G d degreeBound k (n+a) v)
    _ = _ := by simp only [pow_add, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]

theorem reachable_iff_constant_color_path {V : Type} (G : SimpleGraph V) {k : ℕ}
    (c : V → Fin k) (v w : V) : (monoGraph G c).Reachable v w ↔
      ∃ p : G.Walk v w, p.IsPath ∧ ∀ u ∈ p.support, c u = c v := by
  have hmono : monoGraph G c ≤ G := fun _ _ h => h.1
  let embed := Hom.ofLE hmono
  constructor
  · intro hr
    apply hr.elim_path
    rintro ⟨p,hp⟩
    refine ⟨p.map embed, hp.map (fun _ _ h => h), ?_⟩
    have sameSupport (p' : (monoGraph G c).Walk v w) : (p'.map embed).support = p'.support := by
      rw [Walk.support_map]
      exact List.map_id _
    rw [sameSupport]
    clear hr hp sameSupport embed hmono
    induction p with
    | nil => intro u hu; exact congrArg c (List.mem_singleton.mp hu)
    | cons h q ih =>
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · rfl
      · exact (ih u hu).trans h.2.symm
  · rintro ⟨p,hp,hc⟩
    clear hp
    suffices (monoGraph G c).Walk v w from this.reachable
    induction p with
    | nil => exact .nil
    | cons h q ih =>
      have root_eq := hc _ (List.mem_cons.mpr (Or.inr q.start_mem_support))
      exact .cons ⟨h,root_eq.symm⟩ (ih fun u hu =>
        (hc u (List.mem_cons.mpr (Or.inr hu))).trans root_eq.symm)

theorem reachable_event_eq_iUnion {V : Type} (G : SimpleGraph V) (k : ℕ) (v w : V) :
    {c : V → Fin k | (monoGraph G c).Reachable v w} = ⋃ n : ℕ, endpointEvent G k n v w := by
  ext c
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, endpointEvent, reachable_iff_constant_color_path]
  exact ⟨fun ⟨p,hp,hc⟩ => ⟨p.length,p,rfl,hp,hc⟩, fun ⟨_,p,_,hp,hc⟩ => ⟨p,hp,hc⟩⟩

noncomputable def shortPathMean {V : Type} (G : SimpleGraph V) (k : ℕ) [NeZero k]
    (n : ℕ) (v : V) : ℝ≥0∞ :=
  ∑' w : V, colorLaw V k (⋃ a : Fin n, endpointEvent G k a.val v w)

theorem reachability_mass_short_bounds {V : Type} (G : SimpleGraph V)
    [∀ v, Fintype (G.neighborSet v)] (d : ℕ) (degreeBound : ∀ v, G.degree v ≤ d)
    (k : ℕ) [NeZero k] (n : ℕ) (v : V) :
    let mass := ∑' w : V, colorLaw V k {c | (monoGraph G c).Reachable v w}
    shortPathMean G k n v ≤ mass ∧ mass ≤ shortPathMean G k n v +
        ((d : ℝ≥0∞) / k) ^ n * (1 - (d : ℝ≥0∞) / k)⁻¹ := by
  dsimp only
  constructor
  · apply ENNReal.tsum_le_tsum
    intro w
    apply measure_mono
    intro c hc
    obtain ⟨a,ha⟩ := Set.mem_iUnion.mp hc
    obtain ⟨p,_,hp,hcolor⟩ := ha
    exact (reachable_iff_constant_color_path G c v w).mpr ⟨p,hp,hcolor⟩
  · let tail (w : V) := {c : V → Fin k | ∃ p : G.Walk v w,
      n ≤ p.length ∧ p.IsPath ∧ ∀ u ∈ p.support, c u = c v}
    have bound (w : V) : colorLaw V k {c | (monoGraph G c).Reachable v w} ≤
        colorLaw V k (⋃ a : Fin n, endpointEvent G k a.val v w) + colorLaw V k (tail w) := by
      refine (measure_mono ?_).trans (measure_union_le _ _)
      intro c hc
      obtain ⟨p,hp,hcolor⟩ := (reachable_iff_constant_color_path G c v w).mp hc
      by_cases h : p.length < n
      · exact Or.inl (Set.mem_iUnion.mpr ⟨⟨p.length,h⟩,p,rfl,hp,hcolor⟩)
      · exact Or.inr ⟨p,Nat.le_of_not_gt h,hp,hcolor⟩
    refine (ENNReal.tsum_le_tsum bound).trans ?_
    rw [ENNReal.tsum_add]
    exact add_le_add le_rfl (sum_long_path_endpoint_probabilities_le G d degreeBound k n v)

end MO407222
end MO407222_PathLaw
section MO407222_Root

namespace MO407222

open Finset MeasureTheory OMA.S_mo_407222 SimpleGraph
open scoped BigOperators Classical ENNReal

theorem window_mono (T : PlaneTiling) : Monotone T.window := by
  intro r s hrs i hi
  unfold PlaneTiling.window at hi ⊢
  obtain ⟨p,hp,hw⟩ := (Set.Finite.mem_toFinset _).mp hi
  refine (Set.Finite.mem_toFinset _).mpr ⟨p,hp,?_⟩
  have hrs' : (r : ℝ) ≤ (s : ℝ) := by exact_mod_cast hrs
  have hl : ((-(s : ℝ), -(s : ℝ)) : Plane) ≤ (-(r : ℝ), -(r : ℝ)) :=
    ⟨neg_le_neg hrs',neg_le_neg hrs'⟩
  have hu : (((r : ℝ), (r : ℝ)) : Plane) ≤ ((s : ℝ), (s : ℝ)) := ⟨hrs',hrs'⟩
  exact Set.Icc_subset_Icc hl hu hw

theorem exists_window (T : PlaneTiling) (i : T.Cell) : ∃ r, i ∈ T.window r := by
  obtain ⟨e⟩ := (T.tile i).closedDisk

  have hzero : (0 : Plane) ∈ windowBox 1 := by norm_num [windowBox, Set.mem_Icc, Prod.le_def]
  let v := e.symm ⟨0,hzero⟩
  obtain ⟨r,hr⟩ := exists_nat_ge (max |v.val.1| |v.val.2|)
  refine ⟨r,(Set.Finite.mem_toFinset _).mpr ⟨v.val,v.property,?_⟩⟩
  have h₁ := abs_le.mp ((le_max_left _ _).trans hr)
  have h₂ := abs_le.mp ((le_max_right _ _).trans hr)
  exact ⟨⟨h₁.1,h₂.1⟩,h₁.2,h₂.2⟩

private theorem exists_window_for_finset (T : PlaneTiling) (s : Finset T.Cell) : ∃ r, s ⊆ T.window r := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,empty_subset _⟩
  | insert i s _ ih =>
    obtain ⟨r,hr⟩ := ih
    obtain ⟨s',hs'⟩ := exists_window T i
    exact ⟨max r s', insert_subset_iff.mpr ⟨window_mono T (le_max_right _ _) hs',
      hr.trans (window_mono T (le_max_left _ _))⟩⟩

private def reachedAt (T : PlaneTiling) {k : ℕ} (c : T.Cell → Fin k) (r : ℕ) (v w : T.Cell) : Prop :=
  ∃ (hv : v ∈ T.window r) (hw : w ∈ T.window r),
    (monoGraph (T.patch r) ((T.window r).restrict c)).Reachable ⟨v,hv⟩ ⟨w,hw⟩

private theorem reachedAt_mono (T : PlaneTiling) {k : ℕ} (c : T.Cell → Fin k)
    (v w : T.Cell) {r s : ℕ} (hrs : r ≤ s) : reachedAt T c r v w → reachedAt T c s v w := by
  rintro ⟨hv,hw,reach⟩
  let e : (monoGraph (T.patch r) ((T.window r).restrict c)) →g
      (monoGraph (T.patch s) ((T.window s).restrict c)) :=
    ⟨fun x => ⟨x.val, window_mono T hrs x.property⟩, fun h => h⟩
  exact ⟨window_mono T hrs hv, window_mono T hrs hw, reach.map e⟩

private theorem exists_reachedAt (T : PlaneTiling) {k : ℕ} (c : T.Cell → Fin k) (v w : T.Cell) :
    (∃ r, reachedAt T c r v w) ↔ (monoGraph T.dual c).Reachable v w := by
  constructor
  · rintro ⟨r,hv,hw,reach⟩
    let e : (monoGraph (T.patch r) ((T.window r).restrict c)) →g monoGraph T.dual c :=
      ⟨Subtype.val, fun h => h⟩
    exact reach.map e
  · rintro ⟨p⟩
    obtain ⟨r,hr⟩ := exists_window_for_finset T p.support.toFinset
    have hp : ∀ x ∈ p.support, x ∈ (↑(T.window r) : Set T.Cell) := fun x hx => hr (List.mem_toFinset.mpr hx)
    exact ⟨r,hp _ p.start_mem_support,hp _ p.end_mem_support,(p.induce _ hp).reachable⟩

private noncomputable def windowClusterSize (T : PlaneTiling) {k : ℕ} (v : T.Cell) (r : ℕ)
    (c : T.window r → Fin k) : ℝ≥0∞ :=
  if hv : v ∈ T.window r then (↑((monoGraph (T.patch r) c).connectedComponentMk ⟨v,hv⟩).supp.ncard : ℝ≥0∞)
  else 0

private theorem size_eq_tsum (T : PlaneTiling) {k : ℕ} (v : T.Cell) (r : ℕ) (c : T.Cell → Fin k) :
    windowClusterSize T v r ((T.window r).restrict c) =
      ∑' w : T.Cell, if reachedAt T c r v w then (1 : ℝ≥0∞) else 0 := by
  unfold windowClusterSize
  by_cases hv : v ∈ T.window r
  · rw [dif_pos hv, tsum_eq_sum (s := T.window r)]
    · let H := monoGraph (T.patch r) ((T.window r).restrict c)
      let D := (H.connectedComponentMk ⟨v,hv⟩).supp
      change (D.ncard : ℝ≥0∞) = _
      rw [Set.ncard_eq_toFinset_card D, ← Finset.tsum_subtype, tsum_fintype, sum_boole]
      congr 2
      ext w
      simp only [mem_filter, mem_univ, true_and, Set.Finite.mem_toFinset, D, H,
        ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
      exact ⟨fun h => ⟨hv,w.property,h.symm⟩, fun ⟨_,_,h⟩ => h.symm⟩
    · exact fun w hw => if_neg (fun ⟨_,hw',_⟩ => hw hw')
  · simp [hv, reachedAt]

private theorem size_mono (T : PlaneTiling) {k : ℕ} (v : T.Cell) :
    Monotone (fun (r : ℕ) (c : T.Cell → Fin k) => windowClusterSize T v r ((T.window r).restrict c)) := by
  intro r s hrs c
  change windowClusterSize T v r ((T.window r).restrict c) ≤
    windowClusterSize T v s ((T.window s).restrict c)
  rw [size_eq_tsum, size_eq_tsum]
  apply ENNReal.tsum_le_tsum
  intro w
  by_cases h : reachedAt T c r v w
  · rw [if_pos h, if_pos (reachedAt_mono T c v w hrs h)]
  · rw [if_neg h]
    exact bot_le

private theorem root_size_eq_sup (T : PlaneTiling) {k : ℕ} (v : T.Cell) (c : T.Cell → Fin k) :
    (∑' w : T.Cell, if (monoGraph T.dual c).Reachable v w then (1 : ℝ≥0∞) else 0) =
      ⨆ r, windowClusterSize T v r ((T.window r).restrict c) := by
  refine le_antisymm ?_ (iSup_le fun r => ?_)
  · rw [ENNReal.tsum_eq_iSup_sum]
    apply iSup_le
    intro s
    have existsBound (w : T.Cell) : ∃ r, (monoGraph T.dual c).Reachable v w → reachedAt T c r v w := by
      by_cases h : (monoGraph T.dual c).Reachable v w
      · obtain ⟨r,hr⟩ := (exists_reachedAt T c v w).mpr h
        exact ⟨r,fun _ => hr⟩
      · exact ⟨0,fun h' => (h h').elim⟩
    choose radius bounds using existsBound
    let r := s.sup radius
    apply le_iSup_of_le r
    rw [size_eq_tsum]
    apply le_trans (sum_le_sum (g := fun w => if reachedAt T c r v w then (1 : ℝ≥0∞) else 0) ?_)
      (ENNReal.sum_le_tsum s)
    intro w hw
    split_ifs with h h'
    · exact le_rfl
    · exact (h' (reachedAt_mono T c v w (le_sup hw) (bounds w h))).elim
    · exact bot_le
    · exact le_rfl
  · rw [size_eq_tsum]
    apply ENNReal.tsum_le_tsum
    intro w
    by_cases h : reachedAt T c r v w
    · rw [if_pos h, if_pos ((exists_reachedAt T c v w).mp ⟨r,h⟩)]
    · rw [if_neg h]
      exact bot_le

private theorem windowClusterSize_measurable (T : PlaneTiling) {k : ℕ} (v : T.Cell) (r : ℕ) :
    Measurable (windowClusterSize (k := k) T v r) :=
  measurable_of_countable _

private theorem window_integral (T : PlaneTiling) (k : ℕ) [NeZero k] (v : T.Cell) (r : ℕ) :
    (∫⁻ c, windowClusterSize T v r ((T.window r).restrict c)
      ∂Measure.infinitePi (fun _ : T.Cell => (PMF.uniformOfFintype (Fin k)).toMeasure)) =
    rootWindowSum T k v r := by
  rw [lintegral_restrict_infinitePi _ (windowClusterSize_measurable T v r), lintegral_fintype]
  unfold rootWindowSum
  by_cases hv : v ∈ T.window r
  · rw [dif_pos hv, ← finite_edge_average]
    have hk : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
    push_cast
    rw [ENNReal.ofReal_div_of_pos (pow_pos hk _), ENNReal.ofReal_sum_of_nonneg (by
      intro c _
      unfold cellsInCluster
      positivity)]
    rw [div_eq_mul_inv, sum_mul]
    apply sum_congr (by ext x; simp)
    intro c _
    congr 1
    · rw [windowClusterSize, dif_pos hv]
      simp [cellsInCluster]
    · rw [Measure.pi_singleton]
      simp only [PMF.toMeasure_apply_singleton, measurableSet_singleton, PMF.uniformOfFintype_apply,
        Fintype.card_fin, prod_const, card_univ, ← Nat.cast_pow, ENNReal.ofReal_natCast]
      rw [← ENNReal.inv_pow, Nat.cast_pow]
  · rw [dif_neg hv]
    simp [windowClusterSize, hv]

theorem rootMean_eq_iSup_rootWindowSum (T : PlaneTiling) (k : ℕ) [NeZero k] (v : T.Cell) :
    rootMean T k v = ⨆ r : ℕ, rootWindowSum T k v r := by
  unfold rootMean
  simp only [root_size_eq_sup T v]
  have hMeas (r : ℕ) : Measurable (fun c : T.Cell → Fin k =>
      windowClusterSize T v r ((T.window r).restrict c)) :=
    (windowClusterSize_measurable T v r).comp (Finset.measurable_restrict _)
  rw [lintegral_iSup hMeas (size_mono T v)]
  exact iSup_congr fun r => window_integral T k v r

set_option maxHeartbeats 600000 in

theorem cell_window_mean_eq_average (T : PlaneTiling) (k : ℕ) [NeZero k] (r : ℕ)
    (hr : (T.window r).Nonempty) :
    ENNReal.ofReal (meanOverColors .cell (T.patch r) k : ℝ) =
      (∑ v ∈ T.window r, rootWindowSum T k v r) / ((T.window r).card : ℝ≥0∞) := by
  let S := T.window r
  let := Classical.decEq (↥S)
  let G := T.patch r
  let n := Fintype.card S
  let K : ℝ := k ^ n
  let f (c : S → Fin k) (v : S) : ℝ := cellsInCluster (monoGraph G c) v
  have hn : n = S.card := Fintype.card_coe _
  have hN : (0 : ℝ) < n := by exact_mod_cast hn ▸ hr.card_pos
  have hK : 0 < K := pow_pos (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)) _
  have hf (c : S → Fin k) (v : S) : 0 ≤ f c v := by unfold f cellsInCluster; positivity
  rw [← Finset.tsum_subtype, tsum_fintype]
  have hroot (v : S) : rootWindowSum T k v.val r = ENNReal.ofReal ((∑ c, f c v) / K) := by
    unfold rootWindowSum
    rw [dif_pos v.property, ← finite_edge_average]
    push_cast
    congr 2
  change ENNReal.ofReal (meanOverColors .cell G k : ℝ) =
    (∑ v : S, rootWindowSum T k v.val r) / (S.card : ℝ≥0∞)
  simp_rw [hroot]
  rw [← hn, ← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ =>
    div_nonneg (sum_nonneg fun c _ => hf c _) hK.le), ← ENNReal.ofReal_div_of_pos hN]
  congr 1
  unfold meanOverColors meanInGraph
  push_cast
  change ((∑ c, (∑ v, f c v) / (n : ℝ)) / K) = ((∑ v, (∑ c, f c v) / K) / (n : ℝ))
  simp only [div_eq_mul_inv, ← sum_mul]
  rw [sum_comm (s := (univ : Finset (S → Fin k))) (t := (univ : Finset S))]
  ring

theorem rootMean_eq_reachability_mass (T : PlaneTiling) [∀ v, Fintype (T.dual.neighborSet v)]
    (k : ℕ) [NeZero k] (v : T.Cell) :
    rootMean T k v = ∑' w : T.Cell, colorLaw T.Cell k {c | (monoGraph T.dual c).Reachable v w} := by
  have coverage : (⋃ r : ℕ, (↑(T.window r) : Set T.Cell)) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    exact exists_window T x
  have : Countable T.Cell := Set.countable_univ_iff.mp
    (coverage ▸ Set.countable_iUnion fun r => (T.window r).countable_toSet)
  have hMeas (w : T.Cell) : MeasurableSet {c : T.Cell → Fin k | (monoGraph T.dual c).Reachable v w} := by
    rw [reachable_event_eq_iUnion]
    exact MeasurableSet.iUnion fun n => endpointEvent_measurable T.dual k n v w
  unfold rootMean
  change (∫⁻ c, ∑' w : T.Cell, if (monoGraph T.dual c).Reachable v w then (1 : ℝ≥0∞) else 0
    ∂colorLaw T.Cell k) = _
  have measIndicator (w : T.Cell) : Measurable (fun c => if (monoGraph T.dual c).Reachable v w
      then (1 : ℝ≥0∞) else 0) := Measurable.ite (hMeas w) measurable_const measurable_const
  rw [lintegral_tsum (fun w => (measIndicator w).aemeasurable)]
  apply tsum_congr
  intro w
  rw [← lintegral_indicator_one (hMeas w)]
  rfl

end MO407222
end MO407222_Root
section MO407222_TwoStep

namespace MO407222

open Finset MeasureTheory OMA.S_mo_407222 SimpleGraph
open scoped BigOperators Classical ENNReal

private theorem short_event_cases {V : Type} (G : SimpleGraph V) {k : ℕ}
    (c : V → Fin k) (v w : V) :
    c ∈ (⋃ a : Fin 3, endpointEvent G k a.val v w) ↔ w = v ∨
      (G.Adj v w ∧ c w = c v) ∨
        (v ≠ w ∧ c w = c v ∧ ∃ u, G.Adj v u ∧ G.Adj u w ∧ c u = c v) := by
  simp only [Set.mem_iUnion, endpointEvent, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨a,p,hlen,_,hcolor⟩
    have hw := hcolor _ p.end_mem_support
    have hlt := a.isLt
    cases p with
    | nil => exact Or.inl rfl
    | cons e q =>
      cases q with
      | nil => exact Or.inr (Or.inl ⟨e,hw⟩)
      | cons e' q' =>
        cases q' with
        | nil =>
          by_cases hvw : v = w
          · exact Or.inl hvw.symm
          · exact Or.inr (Or.inr ⟨hvw,hw,_,e,e',hcolor _ (by simp)⟩)
        | cons _ _ => simp only [Walk.length_cons] at hlen; omega
  · rintro (rfl | ⟨hvw,hcolor⟩ | ⟨hne,hw,u,hvu,huw,hu⟩)
    · exact ⟨0,.nil,rfl,by simp,by simp⟩
    · refine ⟨1,.cons hvw .nil,rfl,?_,?_⟩
      · simp [Walk.isPath_def, hvw.ne]
      · simp [hcolor]
    · refine ⟨2,.cons hvu (.cons huw .nil),rfl,?_,?_⟩
      · simp [Walk.isPath_def, hvu.ne, huw.ne, hne]
      · simp [hw,hu]

noncomputable def secondNeighbors {V : Type} (G : SimpleGraph V)
    [∀ v, Fintype (G.neighborSet v)] (v : V) : Finset V :=
  (G.neighborFinset v).biUnion (fun u => G.neighborFinset u) \ insert v (G.neighborFinset v)

noncomputable def commonNeighbors {V : Type} (G : SimpleGraph V)
    [∀ v, Fintype (G.neighborSet v)] (v w : V) : Finset V :=
  G.neighborFinset v ∩ G.neighborFinset w

private theorem mass_short_self {V : Type} (G : SimpleGraph V) (k : ℕ) [NeZero k] (v : V) :
    colorLaw V k (⋃ a : Fin 3, endpointEvent G k a.val v v) = 1 := by
  have eq : (⋃ a : Fin 3, endpointEvent G k a.val v v) = Set.univ := by
    ext c
    simp only [short_event_cases, true_or, Set.mem_univ]
  rw [eq, colorLaw, measure_univ]

private theorem mass_short_neighbor {V : Type} (G : SimpleGraph V) (k : ℕ) [NeZero k]
    {v w : V} (h : G.Adj v w) :
    colorLaw V k (⋃ a : Fin 3, endpointEvent G k a.val v w) = (k : ℝ≥0∞)⁻¹ := by
  have eq : (⋃ a : Fin 3, endpointEvent G k a.val v w) = {c | c v = c w} := by
    ext c
    simp only [short_event_cases, h, h.ne.symm, false_or, true_and, Set.mem_ofPred_eq]
    exact ⟨fun hc => (hc.elim id (fun h' => h'.2.1)).symm, fun hc => Or.inl hc.symm⟩
  rw [eq, measure_color_agreement k h.ne]

private theorem mass_short_nonneighbor {V : Type} (G : SimpleGraph V)
    [∀ v, Fintype (G.neighborSet v)] (k : ℕ) [NeZero k] {v w : V} (hne : v ≠ w)
    (h : ¬ G.Adj v w) : colorLaw V k (⋃ a : Fin 3, endpointEvent G k a.val v w) =
      (k : ℝ≥0∞)⁻¹ * (1 - (1 - (k : ℝ≥0∞)⁻¹) ^ (commonNeighbors G v w).card) := by
  have eq : (⋃ a : Fin 3, endpointEvent G k a.val v w) =
      {c | c v = c w ∧ ∃ u ∈ commonNeighbors G v w, c u = c v} := by
    ext c
    simp only [short_event_cases, h, hne.symm, false_or, false_and, Set.mem_ofPred_eq,
      commonNeighbors, mem_inter, mem_neighborFinset]
    exact ⟨fun ⟨_,hw,u,hvu,huw,hu⟩ => ⟨hw.symm,u,⟨hvu,huw.symm⟩,hu⟩,
      fun ⟨hw,u,⟨hvu,hwu⟩,hu⟩ => ⟨hne,hw.symm,u,hvu,hwu.symm,hu⟩⟩
  rw [eq, measure_color_agreement_via_some k hne _ (by simp [commonNeighbors]) (by simp [commonNeighbors])]

theorem shortPathMean_three {V : Type} (G : SimpleGraph V) [∀ v, Fintype (G.neighborSet v)]
    (k : ℕ) [NeZero k] (v : V) : shortPathMean G k 3 v =
      1 + (G.degree v : ℝ≥0∞) * (k : ℝ≥0∞)⁻¹ +
        ∑ w ∈ secondNeighbors G v, (k : ℝ≥0∞)⁻¹ *
          (1 - (1 - (k : ℝ≥0∞)⁻¹) ^ (commonNeighbors G v w).card) := by
  let D := secondNeighbors G v
  let N := G.neighborFinset v
  let f (w : V) := colorLaw V k (⋃ a : Fin 3, endpointEvent G k a.val v w)
  have noRoot : v ∉ N := by simp [N]
  have distant (w : V) (hw : w ∈ D) : w ≠ v ∧ ¬ G.Adj v w := by
    simpa only [D, secondNeighbors, mem_sdiff, mem_insert, mem_neighborFinset, not_or] using (mem_sdiff.mp hw).2
  have separated : Disjoint (insert v N) D :=
    disjoint_left.mpr fun _ hw hi => (mem_sdiff.mp hi).2 hw
  have hfv : f v = 1 := mass_short_self G k v
  unfold shortPathMean
  change (∑' w, f w) = 1 + _ + _
  rw [tsum_eq_sum (s := insert v N ∪ D)]
  · rw [sum_union separated, sum_insert noRoot, hfv]
    congr 1
    · congr 1
      calc
        _ = ∑ _w ∈ N, (k : ℝ≥0∞)⁻¹ := sum_congr rfl fun w hw =>
          mass_short_neighbor G k ((mem_neighborFinset G v w).mp hw)
        _ = _ := by simp [N, card_neighborFinset_eq_degree, nsmul_eq_mul]
    · exact sum_congr rfl fun w hw =>
        mass_short_nonneighbor G k (distant w hw).1.symm (distant w hw).2
  · intro w hw
    have hnot : w ∉ insert v N := fun h => hw (mem_union_left _ h)
    have hne : w ≠ v := fun h => hnot (h ▸ mem_insert_self _ _)
    have hnon : ¬ G.Adj v w := fun h => hnot (mem_insert_of_mem ((mem_neighborFinset G v w).mpr h))
    have hempty : commonNeighbors G v w = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro u hu
      obtain ⟨hvu,hwu⟩ := mem_inter.mp hu
      exact hw (mem_union_right _ (mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨u,hvu,
        (mem_neighborFinset G u w).mpr ((mem_neighborFinset G w u).mp hwu).symm⟩,hnot⟩))
    unfold f
    rw [mass_short_nonneighbor G k hne.symm hnon, hempty]
    simp

end MO407222
end MO407222_TwoStep
section MO407222_Geometry

namespace MO407222.Geometry

private theorem hex_swap (x y : ℝ) : hex x y ↔ hex y x := by
  simp only [hex, abs_le]
  constructor <;> intro h <;> and_intros <;> linarith

private theorem cut_swap (x y : ℝ) : cutHex x y ↔ cutHex y x := by
  simp only [cutHex, hex, abs_le]
  constructor <;> intro h <;> and_intros <;> linarith

def latticeNeighbors (i j : Site) : Prop :=
  (j.1-i.1 = 1 ∧ j.2-i.2 = 0) ∨ (j.1-i.1 = -1 ∧ j.2-i.2 = 0) ∨
  (j.1-i.1 = 0 ∧ j.2-i.2 = 1) ∨ (j.1-i.1 = 0 ∧ j.2-i.2 = -1) ∨
  (j.1-i.1 = 1 ∧ j.2-i.2 = -1) ∨ (j.1-i.1 = -1 ∧ j.2-i.2 = 1)

theorem hex_coordinate_bounds {x y : ℝ} (h : hex x y) :
    -2 ≤ x ∧ x ≤ 2 ∧ -2 ≤ y ∧ y ≤ 2 ∧ -2 ≤ x+y ∧ x+y ≤ 2 := by
  simp only [hex, abs_le] at h
  and_intros <;> linarith

theorem hex_intersection_neighbors {i j : Site} (hij : i ≠ j) {p : Point}
    (hi : hexAt i p) (hj : hexAt j p) : latticeNeighbors i j := by
  have h₁ := hex_coordinate_bounds hi
  have h₂ := hex_coordinate_bounds hj
  have hx : -4 ≤ 3*((j.1-i.1 : ℤ) : ℝ) ∧ 3*((j.1-i.1 : ℤ) : ℝ) ≤ 4 := by
    push_cast
    constructor <;> linarith
  have hy : -4 ≤ 3*((j.2-i.2 : ℤ) : ℝ) ∧ 3*((j.2-i.2 : ℤ) : ℝ) ≤ 4 := by
    push_cast
    constructor <;> linarith
  have hs : -4 ≤ 3*((j.1-i.1+(j.2-i.2) : ℤ) : ℝ) ∧
      3*((j.1-i.1+(j.2-i.2) : ℤ) : ℝ) ≤ 4 := by
    push_cast
    constructor <;> linarith
  have hx' : (-4 : ℤ) ≤ 3*(j.1-i.1) ∧ 3*(j.1-i.1) ≤ 4 := by exact_mod_cast hx
  have hy' : (-4 : ℤ) ≤ 3*(j.2-i.2) ∧ 3*(j.2-i.2) ≤ 4 := by exact_mod_cast hy
  have hs' : (-4 : ℤ) ≤ 3*(j.1-i.1+(j.2-i.2)) ∧ 3*(j.1-i.1+(j.2-i.2)) ≤ 4 := by
    exact_mod_cast hs
  have hn : j.1-i.1 ≠ 0 ∨ j.2-i.2 ≠ 0 := by
    by_contra! h
    exact hij (Prod.ext (by omega) (by omega))
  unfold latticeNeighbors
  omega

private theorem hex_convex (i : Site) : Convex ℝ {p | hexAt i p} := by
  let x : ℝ := 3*(i.1 : ℝ)
  let y : ℝ := 3*(i.2 : ℝ)
  convert ((convex_band 2 1 (2*x+y-3) (2*x+y+3)).inter
    (convex_band 1 2 (x+2*y-3) (x+2*y+3))).inter
      (convex_band 1 (-1) (x-y-3) (x-y+3)) using 1
  ext p
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, hexAt, hex, abs_le]
  change ((-3 ≤ 2*(p.1-x)+(p.2-y) ∧ _) ∧ _) ↔ _
  constructor <;> intro h <;> and_intros <;> linarith

private theorem cut_convex (i : Site) : Convex ℝ {p | cutAt i p} := by
  let x : ℝ := 3*(i.1 : ℝ)
  let y : ℝ := 3*(i.2 : ℝ)
  convert (((hex_convex i).inter (convex_band 1 0 (x-7/4) (x+7/4))).inter
    (convex_band 0 1 (y-7/4) (y+7/4))).inter (convex_band 1 1 (x+y-7/4) (x+y+7/4)) using 1
  ext p
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, cutAt, cutHex, abs_le, hexAt, hex, x, y]
  constructor <;> intro h <;> and_intros <;> linarith

def sharesSegment (a b : Set Point) : Prop :=
  ∃ p q : Point, p ≠ q ∧ segment ℝ p q ⊆ a ∩ b

private theorem shares_of_two_points {a b : Set Point} (ha : Convex ℝ a) (hb : Convex ℝ b)
    {p q : Point} (hp : p ∈ a ∩ b) (hq : q ∈ a ∩ b) (hne : p ≠ q) : sharesSegment a b :=
  ⟨p, q, hne, (ha.inter hb).segment_subset hp hq⟩

private theorem local_contact {dx dy : ℤ}
    (h : latticeNeighbors (0,0) (dx,dy)) :
    ∃ p q : Point, p ≠ q ∧ cutHex p.1 p.2 ∧ cutHex q.1 q.2 ∧
      cutHex (p.1-3*(dx : ℝ)) (p.2-3*(dy : ℝ)) ∧
      cutHex (q.1-3*(dx : ℝ)) (q.2-3*(dy : ℝ)) := by
  simp only [latticeNeighbors, sub_zero] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨(3/2,0), (8/5,-1/5), by norm_num, by norm_num [cutHex, hex],
      by norm_num [cutHex, hex], by norm_num [cutHex, hex], by norm_num [cutHex, hex]⟩
  · exact ⟨(-3/2,0), (-8/5,1/5), by norm_num, by norm_num [cutHex, hex],
      by norm_num [cutHex, hex], by norm_num [cutHex, hex], by norm_num [cutHex, hex]⟩
  · exact ⟨(0,3/2), (-1/5,8/5), by norm_num, by norm_num [cutHex, hex],
      by norm_num [cutHex, hex], by norm_num [cutHex, hex], by norm_num [cutHex, hex]⟩
  · exact ⟨(0,-3/2), (1/5,-8/5), by norm_num, by norm_num [cutHex, hex],
      by norm_num [cutHex, hex], by norm_num [cutHex, hex], by norm_num [cutHex, hex]⟩
  · exact ⟨(3/2,-3/2), (8/5,-7/5), by norm_num, by norm_num [cutHex, hex],
      by norm_num [cutHex, hex], by norm_num [cutHex, hex], by norm_num [cutHex, hex]⟩
  · exact ⟨(-3/2,3/2), (-8/5,7/5), by norm_num, by norm_num [cutHex, hex],
      by norm_num [cutHex, hex], by norm_num [cutHex, hex], by norm_num [cutHex, hex]⟩

theorem cut_shared_segment (i j : Site) (hij : i ≠ j) :
    sharesSegment {p | cutAt i p} {p | cutAt j p} ↔ latticeNeighbors i j := by
  constructor
  · rintro ⟨p, q, _, h⟩
    have hp := h (left_mem_segment ℝ p q)
    exact hex_intersection_neighbors hij hp.1.1 hp.2.1
  · intro h
    obtain ⟨p,q,hne, hp,hq,hp',hq'⟩ := local_contact (dx := j.1-i.1) (dy := j.2-i.2)
      (by simpa only [latticeNeighbors, sub_zero] using h)
    let place (p : Point) : Point := (3*(i.1 : ℝ)+p.1, 3*(i.2 : ℝ)+p.2)
    have place_i (p : Point) : cutAt i (place p) ↔ cutHex p.1 p.2 := by
      simp only [cutAt, place, add_sub_cancel_left]
    have place_j (p : Point) : cutAt j (place p) ↔
        cutHex (p.1-3*((j.1-i.1 : ℤ) : ℝ)) (p.2-3*((j.2-i.2 : ℤ) : ℝ)) := by
      have hx : (place p).1-3*(j.1 : ℝ) = p.1-3*((j.1-i.1 : ℤ) : ℝ) := by
        simp only [place, Int.cast_sub]
        ring
      have hy : (place p).2-3*(j.2 : ℝ) = p.2-3*((j.2-i.2 : ℤ) : ℝ) := by
        simp only [place, Int.cast_sub]
        ring
      rw [cutAt, hx, hy]
    apply shares_of_two_points (cut_convex i) (cut_convex j) (p := place p) (q := place q)
    · exact ⟨(place_i _).mpr hp, (place_j _).mpr hp'⟩
    · exact ⟨(place_i _).mpr hq, (place_j _).mpr hq'⟩
    · intro he
      have hx := congrArg Prod.fst he
      have hy := congrArg Prod.snd he
      exact hne (Prod.ext (by dsimp [place] at hx; linarith) (by dsimp [place] at hy; linarith))

theorem hex_shared_segment (i j : Site) (hij : i ≠ j) :
    sharesSegment {p | hexAt i p} {p | hexAt j p} ↔ latticeNeighbors i j := by
  constructor
  · rintro ⟨p, q, _, h⟩
    have hp := h (left_mem_segment ℝ p q)
    exact hex_intersection_neighbors hij hp.1 hp.2
  · intro h
    obtain ⟨p, q, hne, hsegment⟩ := (cut_shared_segment i j hij).mpr h
    exact ⟨p, q, hne, fun z hz => ⟨(hsegment hz).1.1, (hsegment hz).2.1⟩⟩

private def triangleOffset (i j : Site) (upper : Bool) : Site :=
  if upper then (i.1+1-j.1,i.2+1-j.2) else (j.1-i.1,j.2-i.2)

private def isTriangleCorner (d : Site) : Prop :=
  d = (0,0) ∨ d = (1,0) ∨ d = (0,1)

def triangleNeighbors (i j : Site) (upper : Bool) : Prop :=
  isTriangleCorner (triangleOffset i j upper)

theorem triangleNeighbors_false (i j : Site) :
    triangleNeighbors i j false ↔ j = i ∨ j = i + (1,0) ∨ j = i + (0,1) := by
  simp only [triangleNeighbors, triangleOffset, Bool.false_eq_true, if_false, isTriangleCorner,
    Prod.eq_iff_fst_eq_snd_eq, Prod.fst_add, Prod.snd_add]
  omega

theorem triangleNeighbors_true (i j : Site) :
    triangleNeighbors i j true ↔ j = i + (1,1) ∨ j = i + (0,1) ∨ j = i + (1,0) := by
  simp only [triangleNeighbors, triangleOffset, if_true, isTriangleCorner,
    Prod.eq_iff_fst_eq_snd_eq, Prod.fst_add, Prod.snd_add]
  omega

private def chart (i : Site) (upper : Bool) (p : Point) : Point :=
  if upper then (3-(p.1-3*(i.1 : ℝ)),3-(p.2-3*(i.2 : ℝ)))
  else (p.1-3*(i.1 : ℝ),p.2-3*(i.2 : ℝ))

private def unchart (i : Site) (upper : Bool) (p : Point) : Point :=
  if upper then (3*(i.1 : ℝ)+3-p.1,3*(i.2 : ℝ)+3-p.2)
  else (p.1+3*(i.1 : ℝ),p.2+3*(i.2 : ℝ))

private theorem chart_inverse (i : Site) (upper : Bool) (p : Point) :
    chart i upper (unchart i upper p) = p := by
  cases upper
  · simp [chart, unchart]
  · simp only [chart, unchart, if_true]
    ext <;> ring

private theorem triangle_chart (i : Site) (upper : Bool) (p : Point) :
    triangleAt i upper p ↔ lowerTriangle (chart i upper p).1 (chart i upper p).2 := by
  cases upper <;> rfl

private theorem cut_chart (i j : Site) (upper : Bool) (p : Point) :
    cutAt j p ↔ cutHex ((chart i upper p).1-3*((triangleOffset i j upper).1 : ℝ))
      ((chart i upper p).2-3*((triangleOffset i j upper).2 : ℝ)) := by
  cases upper
  · have hx : (chart i false p).1-3*((triangleOffset i j false).1 : ℝ) =
        p.1-3*(j.1 : ℝ) := by
      simp only [chart, triangleOffset, Bool.false_eq_true, if_false, Int.cast_sub]
      ring
    have hy : (chart i false p).2-3*((triangleOffset i j false).2 : ℝ) =
        p.2-3*(j.2 : ℝ) := by
      simp only [chart, triangleOffset, Bool.false_eq_true, if_false, Int.cast_sub]
      ring
    rw [cutAt, hx, hy]
  · have hx : (chart i true p).1-3*((triangleOffset i j true).1 : ℝ) =
        -(p.1-3*(j.1 : ℝ)) := by
      simp only [chart, triangleOffset, if_true, Int.cast_sub, Int.cast_add, Int.cast_one]
      ring
    have hy : (chart i true p).2-3*((triangleOffset i j true).2 : ℝ) =
        -(p.2-3*(j.2 : ℝ)) := by
      simp only [chart, triangleOffset, if_true, Int.cast_sub, Int.cast_add, Int.cast_one]
      ring
    rw [cutAt, hx, hy, cut_neg]

private theorem triangle_convex (i : Site) (upper : Bool) :
    Convex ℝ {p | triangleAt i upper p} := by
  let x : ℝ := 3*(i.1 : ℝ)
  let y : ℝ := 3*(i.2 : ℝ)
  cases upper
  · convert ((convex_band 1 0 (x+1/2) (x+5/4)).inter
      (convex_band 0 1 (y+1/2) (y+5/4))).inter
        (convex_band 1 1 (x+y+7/4) (x+y+5/2)) using 1
    ext p
    simp only [triangleAt, Bool.false_eq_true, if_false, lowerTriangle,
      Set.mem_inter_iff, Set.mem_ofPred_eq, x, y]
    constructor <;> intro h <;> and_intros <;> linarith
  · convert ((convex_band 1 0 (x+7/4) (x+5/2)).inter
      (convex_band 0 1 (y+7/4) (y+5/2))).inter
        (convex_band 1 1 (x+y+7/2) (x+y+17/4)) using 1
    ext p
    simp only [triangleAt, if_true, upperTriangle, lowerTriangle,
      Set.mem_inter_iff, Set.mem_ofPred_eq, x, y]
    constructor <;> intro h <;> and_intros <;> linarith

private theorem lower_contact_only {d : Site} {x y : ℝ} (h : lowerTriangle x y)
    (hc : cutHex (x-3*(d.1 : ℝ)) (y-3*(d.2 : ℝ))) : isTriangleCorner d := by
  have hb := hex_coordinate_bounds hc.1
  unfold lowerTriangle at h
  have hx : (-2 : ℝ) ≤ 3*(d.1 : ℝ) ∧ 3*(d.1 : ℝ) ≤ 4 := by constructor <;> linarith
  have hy : (-2 : ℝ) ≤ 3*(d.2 : ℝ) ∧ 3*(d.2 : ℝ) ≤ 4 := by constructor <;> linarith
  have hs : 3*((d.1+d.2 : ℤ) : ℝ) ≤ 5 := by push_cast; linarith
  have hxi : (-2 : ℤ) ≤ 3*d.1 ∧ 3*d.1 ≤ 4 := by exact_mod_cast hx
  have hyi : (-2 : ℤ) ≤ 3*d.2 ∧ 3*d.2 ≤ 4 := by exact_mod_cast hy
  have hsi : 3*(d.1+d.2) ≤ (5 : ℤ) := by exact_mod_cast hs
  unfold isTriangleCorner
  rw [Prod.eq_iff_fst_eq_snd_eq, Prod.eq_iff_fst_eq_snd_eq, Prod.eq_iff_fst_eq_snd_eq]
  dsimp
  omega

private theorem lower_contact {d : Site} (h : isTriangleCorner d) :
    ∃ p q : Point, p ≠ q ∧ lowerTriangle p.1 p.2 ∧ lowerTriangle q.1 q.2 ∧
      cutHex (p.1-3*(d.1 : ℝ)) (p.2-3*(d.2 : ℝ)) ∧
      cutHex (q.1-3*(d.1 : ℝ)) (q.2-3*(d.2 : ℝ)) := by
  rcases h with rfl | rfl | rfl
  · exact ⟨(5/4,1/2), (1/2,5/4), by norm_num, by norm_num [lowerTriangle],
      by norm_num [lowerTriangle], by norm_num [cutHex, hex], by norm_num [cutHex, hex]⟩
  · exact ⟨(5/4,1/2), (5/4,5/4), by norm_num, by norm_num [lowerTriangle],
      by norm_num [lowerTriangle], by norm_num [cutHex, hex], by norm_num [cutHex, hex]⟩
  · exact ⟨(1/2,5/4), (5/4,5/4), by norm_num, by norm_num [lowerTriangle],
      by norm_num [lowerTriangle], by norm_num [cutHex, hex], by norm_num [cutHex, hex]⟩

theorem triangle_shared_segment (i j : Site) (upper : Bool) :
    sharesSegment {p | triangleAt i upper p} {p | cutAt j p} ↔ triangleNeighbors i j upper := by
  constructor
  · rintro ⟨p,q,_,h⟩
    have hp := h (left_mem_segment ℝ p q)
    exact lower_contact_only ((triangle_chart i upper p).mp hp.1) ((cut_chart i j upper p).mp hp.2)
  · intro h
    obtain ⟨p,q,hne,hp,hq,hp',hq'⟩ := lower_contact h
    let place := unchart i upper
    have triangle_place (p : Point) : triangleAt i upper (place p) ↔ lowerTriangle p.1 p.2 := by
      rw [triangle_chart, show chart i upper (place p) = p from chart_inverse i upper p]
    have cut_place (p : Point) : cutAt j (place p) ↔
        cutHex (p.1-3*((triangleOffset i j upper).1 : ℝ))
          (p.2-3*((triangleOffset i j upper).2 : ℝ)) := by
      rw [cut_chart, show chart i upper (place p) = p from chart_inverse i upper p]
    apply shares_of_two_points (triangle_convex i upper) (cut_convex j) (p := place p) (q := place q)
    · exact ⟨(triangle_place _).mpr hp, (cut_place _).mpr hp'⟩
    · exact ⟨(triangle_place _).mpr hq, (cut_place _).mpr hq'⟩
    · intro he
      apply hne
      simpa only [place, chart_inverse] using congrArg (chart i upper) he

theorem triangle_disjoint {i j : Site} {u v : Bool} (hne : (i,u) ≠ (j,v)) :
    Disjoint {p | triangleAt i u p} {p | triangleAt j v p} := by
  rw [Set.disjoint_left]
  intro p hp hq
  have inside (i : Site) (u : Bool) (h : triangleAt i u p) :
      0 < p.1-3*(i.1 : ℝ) ∧ p.1-3*(i.1 : ℝ) < 3 ∧
      0 < p.2-3*(i.2 : ℝ) ∧ p.2-3*(i.2 : ℝ) < 3 := by
    cases u <;> simp [triangleAt, upperTriangle, lowerTriangle] at h <;>
      and_intros <;> linarith
  have hpi := inside i u hp
  have hpj := inside j v hq
  have eq₁ : i.1 = j.1 := by
    have hx : (-3 : ℝ) < 3*((i.1-j.1 : ℤ) : ℝ) ∧ 3*((i.1-j.1 : ℤ) : ℝ) < 3 := by
      push_cast
      constructor <;> linarith
    have hx' : (-3 : ℤ) < 3*(i.1-j.1) ∧ 3*(i.1-j.1) < 3 := by exact_mod_cast hx
    omega
  have eq₂ : i.2 = j.2 := by
    have hy : (-3 : ℝ) < 3*((i.2-j.2 : ℤ) : ℝ) ∧ 3*((i.2-j.2 : ℤ) : ℝ) < 3 := by
      push_cast
      constructor <;> linarith
    have hy' : (-3 : ℤ) < 3*(i.2-j.2) ∧ 3*(i.2-j.2) < 3 := by exact_mod_cast hy
    omega
  have e : i = j := Prod.ext eq₁ eq₂
  subst j
  cases u <;> cases v
  all_goals first | exact hne rfl | (simp [triangleAt, upperTriangle, lowerTriangle] at hp hq; linarith)

end MO407222.Geometry
end MO407222_Geometry
section MO407222_TileHex
open Set OMA.S_mo_407222
open scoped Topology Pointwise

namespace MO407222.HexTile

end MO407222.HexTile
end MO407222_TileHex
section MO407222_TileShift
open Set OMA.S_mo_407222
open scoped Topology Pointwise

namespace OMA.S_mo_407222

end OMA.S_mo_407222
end MO407222_TileShift
section MO407222_Tiling
open Set OMA.S_mo_407222
open scoped Topology Pointwise

namespace MO407222.Tiling

lemma hexShift_injective : Function.Injective hexShift := by
  intro i j h
  simp only [hexShift, Prod.mk.injEq] at h
  have h1 : (i.1 : ℝ) = (j.1 : ℝ) := by linarith [h.1]
  have h2 : (i.2 : ℝ) = (j.2 : ℝ) := by linarith [h.2]
  exact Prod.ext (by exact_mod_cast h1) (by exact_mod_cast h2)

lemma hexShift_fst (i : ℤ × ℤ) : (hexShift i).1 = 3*(i.1 : ℝ) := rfl
lemma hexShift_snd (i : ℤ × ℤ) : (hexShift i).2 = 3*(i.2 : ℝ) := rfl

lemma mem_translated_hexRegOpen (v p : Pt) :
    p ∈ (shiftHomeo v '' MO407222.HexTile.hexRegOpen) ↔
      |2*(p.1 - v.1) + (p.2 - v.2)| < 3 ∧ |(p.1 - v.1) + 2*(p.2 - v.2)| < 3 ∧
      |(p.1 - v.1) - (p.2 - v.2)| < 3 := by
  constructor
  · rintro ⟨q, hq, rfl⟩
    simpa [shiftHomeo_apply, MO407222.HexTile.hexRegOpen] using hq
  · intro h
    exact ⟨p - v, by simpa [MO407222.HexTile.hexRegOpen] using h, by simp [shiftHomeo_apply]⟩

lemma hexReg_bounds {p : Pt} (hp : p ∈ MO407222.HexTile.hexReg) : |p.1| ≤ 2 ∧ |p.2| ≤ 2 := by
  have h1 : |2*p.1+p.2| ≤ 3 := hp.1
  have h2 : |p.1+2*p.2| ≤ 3 := hp.2.1
  have h3 : |p.1-p.2| ≤ 3 := hp.2.2
  constructor
  · have e : 3*p.1 = (2*p.1+p.2) + (p.1-p.2) := by ring
    have h6 : |3*p.1| ≤ 6 := by
      rw [e]
      calc |(2*p.1+p.2) + (p.1-p.2)| ≤ |2*p.1+p.2| + |p.1-p.2| := abs_add_le _ _
        _ ≤ 6 := by linarith
    have h3' : |3*p.1| = 3*|p.1| := by rw [abs_mul]; norm_num
    rw [h3'] at h6; linarith
  · have e : 3*p.2 = (p.1+2*p.2) - (p.1-p.2) := by ring
    have hsub : |(p.1+2*p.2) - (p.1-p.2)| ≤ |p.1+2*p.2| + |p.1-p.2| := by
      calc |(p.1+2*p.2) - (p.1-p.2)| = |(p.1+2*p.2) + -(p.1-p.2)| := by rw [sub_eq_add_neg]
        _ ≤ |p.1+2*p.2| + |-(p.1-p.2)| := abs_add_le _ _
        _ = |p.1+2*p.2| + |p.1-p.2| := by rw [abs_neg]
    have h6 : |3*p.2| ≤ 6 := by
      rw [e]
      calc |(p.1+2*p.2) - (p.1-p.2)| ≤ |p.1+2*p.2| + |p.1-p.2| := hsub
        _ ≤ 6 := by linarith
    have h3' : |3*p.2| = 3*|p.2| := by rw [abs_mul]; norm_num
    rw [h3'] at h6; linarith

lemma int_zero_of_three (k1 k2 : ℤ)
    (h1 : |2*(k1:ℝ) + (k2:ℝ)| < 2) (h2 : |(k1:ℝ) + 2*(k2:ℝ)| < 2)
    (h3 : |(k1:ℝ) - (k2:ℝ)| < 2) : k1 = 0 ∧ k2 = 0 := by
  have p1 : (2*k1 + k2 : ℤ) < 2 := by exact_mod_cast (abs_lt.1 h1).2
  have p1' : (-2 : ℤ) < 2*k1 + k2 := by exact_mod_cast (abs_lt.1 h1).1
  have p2 : (k1 + 2*k2 : ℤ) < 2 := by exact_mod_cast (abs_lt.1 h2).2
  have p2' : (-2 : ℤ) < k1 + 2*k2 := by exact_mod_cast (abs_lt.1 h2).1
  have p3 : (k1 - k2 : ℤ) < 2 := by exact_mod_cast (abs_lt.1 h3).2
  have p3' : (-2 : ℤ) < k1 - k2 := by exact_mod_cast (abs_lt.1 h3).1
  constructor <;> omega

lemma hexRegion_interior (i : ℤ × ℤ) :
    interior (hexRegion i) = shiftHomeo (hexShift i) '' MO407222.HexTile.hexRegOpen := by
  rw [hexRegion, ← (shiftHomeo (hexShift i)).image_interior, MO407222.HexTile.hexReg_interior]

lemma disjoint_interiors (i j : ℤ × ℤ) (hne : i ≠ j) :
    Disjoint (interior (hexRegion i)) (interior (hexRegion j)) := by
  rw [Set.disjoint_left]
  intro p hp hq
  rw [hexRegion_interior] at hp hq
  obtain ⟨a, ha, hpa⟩ := hp
  obtain ⟨b, hb, hpb⟩ := hq
  simp only [MO407222.HexTile.hexRegOpen, mem_ofPred_eq] at ha hb
  have hab : hexShift i + a = hexShift j + b := by
    have h1 : hexShift i + a = p := by rw [← shiftHomeo_apply]; exact hpa
    have h2 : hexShift j + b = p := by rw [← shiftHomeo_apply]; exact hpb
    rw [h1, h2]
  have ha1 : a.1 - b.1 = 3*((j.1 : ℝ) - (i.1 : ℝ)) := by
    have h := congrArg Prod.fst hab
    simp only [hexShift, Prod.fst_add] at h
    linarith
  have ha2 : a.2 - b.2 = 3*((j.2 : ℝ) - (i.2 : ℝ)) := by
    have h := congrArg Prod.snd hab
    simp only [hexShift, Prod.snd_add] at h
    linarith
  set k1 : ℤ := j.1 - i.1 with hk1
  set k2 : ℤ := j.2 - i.2 with hk2
  have e1 : 3*(2*(k1:ℝ) + (k2:ℝ)) = (2*a.1 + a.2) - (2*b.1 + b.2) := by
    rw [hk1, hk2]; push_cast; linarith
  have e2 : 3*((k1:ℝ) + 2*(k2:ℝ)) = (a.1 + 2*a.2) - (b.1 + 2*b.2) := by
    rw [hk1, hk2]; push_cast; linarith
  have e3 : 3*((k1:ℝ) - (k2:ℝ)) = (a.1 - a.2) - (b.1 - b.2) := by
    rw [hk1, hk2]; push_cast; linarith
  have key : ∀ (x y : ℝ), |x| < 3 → |y| < 3 → |x - y| < 6 := by
    intro x y hx hy
    have h : |x - y| ≤ |x| + |y| := by
      calc |x - y| = |x + -y| := by rw [sub_eq_add_neg]
        _ ≤ |x| + |-y| := abs_add_le _ _
        _ = |x| + |y| := by rw [abs_neg]
    linarith
  have h1 : |2*(k1:ℝ) + (k2:ℝ)| < 2 := by
    have h := key (2*a.1 + a.2) (2*b.1 + b.2) ha.1 hb.1
    rw [← e1] at h
    have h3 : |3*(2*(k1:ℝ) + (k2:ℝ))| = 3*|2*(k1:ℝ) + (k2:ℝ)| := by
      rw [abs_mul]; norm_num
    rw [h3] at h; linarith
  have h2 : |(k1:ℝ) + 2*(k2:ℝ)| < 2 := by
    have h := key (a.1 + 2*a.2) (b.1 + 2*b.2) ha.2.1 hb.2.1
    rw [← e2] at h
    have h3 : |3*((k1:ℝ) + 2*(k2:ℝ))| = 3*|(k1:ℝ) + 2*(k2:ℝ)| := by
      rw [abs_mul]; norm_num
    rw [h3] at h; linarith
  have h3 : |(k1:ℝ) - (k2:ℝ)| < 2 := by
    have h := key (a.1 - a.2) (b.1 - b.2) ha.2.2 hb.2.2
    rw [← e3] at h
    have h4 : |3*((k1:ℝ) - (k2:ℝ))| = 3*|(k1:ℝ) - (k2:ℝ)| := by
      rw [abs_mul]; norm_num
    rw [h4] at h; linarith
  obtain ⟨hz1, hz2⟩ := int_zero_of_three k1 k2 h1 h2 h3
  apply hne
  have h1' : j.1 = i.1 := by
    have : k1 = 0 := hz1
    simp only [hk1] at this
    omega
  have h2' : j.2 = i.2 := by
    have : k2 = 0 := hz2
    simp only [hk2] at this
    omega
  exact Prod.ext h1'.symm h2'.symm

private lemma abs_sub_le_add' (a b : ℝ) : |a - b| ≤ |a| + |b| := by
  simpa [sub_eq_add_neg, abs_neg] using abs_add_le a (-b)

lemma hexTiling_finiteWindows (r : ℕ) :
    {i : ℤ × ℤ | ((hexRegion i ∩ windowBox r).Nonempty)}.Finite := by
  have hfin : ((Finset.Icc (-((r : ℤ) + 2)) ((r : ℤ) + 2) ×ˢ
      Finset.Icc (-((r : ℤ) + 2)) ((r : ℤ) + 2) : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)).Finite :=
    Finset.finite_toSet _
  refine hfin.subset ?_
  rintro ⟨i1, i2⟩ hi
  simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_Icc]
  obtain ⟨p, hp1, hp2⟩ := hi
  rw [hexRegion] at hp1
  obtain ⟨q, hq, hqp⟩ := hp1
  have hmem : p - hexShift (i1, i2) ∈ MO407222.HexTile.hexReg := by
    rw [← hqp]
    simpa [shiftHomeo_apply] using hq
  obtain ⟨hx, hy⟩ := hexReg_bounds hmem
  have hx' : |p.1 - 3*(i1 : ℝ)| ≤ 2 := by simpa [hexShift] using hx
  have hy' : |p.2 - 3*(i2 : ℝ)| ≤ 2 := by simpa [hexShift] using hy
  simp only [windowBox, Set.mem_Icc, Prod.le_def] at hp2
  have hp1r : |p.1| ≤ (r : ℝ) := by
    rw [abs_le]; exact ⟨by linarith [hp2.1.1], by linarith [hp2.1.2]⟩
  have hp2r : |p.2| ≤ (r : ℝ) := by
    rw [abs_le]; exact ⟨by linarith [hp2.2.1], by linarith [hp2.2.2]⟩
  have h3i1 : 3 * |(i1 : ℝ)| ≤ (r : ℝ) + 2 := by
    have e : 3*(i1:ℝ) = p.1 - (p.1 - 3*(i1:ℝ)) := by ring
    have hb : |3*(i1:ℝ)| ≤ (r : ℝ) + 2 := by
      rw [e]
      calc |p.1 - (p.1 - 3*(i1:ℝ))| ≤ |p.1| + |p.1 - 3*(i1:ℝ)| := abs_sub_le_add' _ _
        _ ≤ (r:ℝ) + 2 := by linarith
    have h3 : |3*(i1:ℝ)| = 3*|(i1:ℝ)| := by rw [abs_mul]; norm_num
    rwa [h3] at hb
  have h3i2 : 3 * |(i2 : ℝ)| ≤ (r : ℝ) + 2 := by
    have e : 3*(i2:ℝ) = p.2 - (p.2 - 3*(i2:ℝ)) := by ring
    have hb : |3*(i2:ℝ)| ≤ (r : ℝ) + 2 := by
      rw [e]
      calc |p.2 - (p.2 - 3*(i2:ℝ))| ≤ |p.2| + |p.2 - 3*(i2:ℝ)| := abs_sub_le_add' _ _
        _ ≤ (r:ℝ) + 2 := by linarith
    have h3 : |3*(i2:ℝ)| = 3*|(i2:ℝ)| := by rw [abs_mul]; norm_num
    rwa [h3] at hb
  have hi1 : |i1| ≤ (r : ℤ) + 2 := by
    have hr : (0:ℝ) ≤ (r:ℝ) + 2 := by positivity
    have h : |(i1:ℝ)| ≤ ((r : ℤ) + 2 : ℝ) := by
      have hcast : ((r : ℤ) + 2 : ℝ) = (r : ℝ) + 2 := by push_cast; ring
      rw [hcast]; linarith
    exact_mod_cast h
  have hi2 : |i2| ≤ (r : ℤ) + 2 := by
    have hr : (0:ℝ) ≤ (r:ℝ) + 2 := by positivity
    have h : |(i2:ℝ)| ≤ ((r : ℤ) + 2 : ℝ) := by
      have hcast : ((r : ℤ) + 2 : ℝ) = (r : ℝ) + 2 := by push_cast; ring
      rw [hcast]; linarith
    exact_mod_cast h
  rw [abs_le] at hi1 hi2
  exact ⟨⟨hi1.1, hi1.2⟩, ⟨hi2.1, hi2.2⟩⟩

noncomputable def hexTiling : PlaneTiling where
  Cell := ℤ × ℤ
  tile i := MO407222.HexTile.hexTile.translate (hexShift i)
  disjointInteriors := by
    intro i j hne
    exact disjoint_interiors i j hne
  covers := hexTiling_covers
  finiteWindows := hexTiling_finiteWindows

abbrev TruncCell := (ℤ × ℤ) ⊕ ((ℤ × ℤ) × Bool)

lemma mem_shift_image {S : Set Pt} {v p : Pt} :
    p ∈ (shiftHomeo v '' S) ↔ p - v ∈ S := by
  constructor
  · rintro ⟨q, hq, rfl⟩
    simpa [shiftHomeo_apply] using hq
  · intro h
    exact ⟨p - v, by simpa [shiftHomeo_apply] using h, by simp [shiftHomeo_apply]⟩

lemma dodecReg_iff_cutHex (x y : ℝ) :
    ((x, y) : Pt) ∈ MO407222.HexTile.dodecReg ↔ MO407222.Geometry.cutHex x y := by
  simp only [MO407222.HexTile.dodecReg, MO407222.Geometry.cutHex, MO407222.Geometry.hex,
    mem_ofPred_eq]
  tauto

lemma triReg_iff_lower (x y : ℝ) :
    ((x, y) : Pt) ∈ MO407222.HexTile.triReg ↔ MO407222.Geometry.lowerTriangle x y := by
  simp only [MO407222.HexTile.triReg, MO407222.Geometry.lowerTriangle, mem_ofPred_eq]

lemma utriReg_iff_upper (x y : ℝ) :
    ((x, y) : Pt) ∈ MO407222.HexTile.utriReg ↔ MO407222.Geometry.upperTriangle x y := by
  simp only [MO407222.HexTile.utriReg, MO407222.Geometry.upperTriangle,
    MO407222.Geometry.lowerTriangle, mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by linarith, by linarith, by linarith⟩

noncomputable def truncTile (c : TruncCell) : Tile :=
  match c with
  | Sum.inl i => MO407222.HexTile.dodecTile.translate (hexShift i)
  | Sum.inr ib =>
      (if ib.2 then MO407222.HexTile.utriTile else MO407222.HexTile.triTile).translate
        (hexShift ib.1)

noncomputable def truncRegion (c : TruncCell) : Set Pt := (truncTile c).region

lemma truncRegion_inl (i : ℤ × ℤ) :
    truncRegion (Sum.inl i) = shiftHomeo (hexShift i) '' MO407222.HexTile.dodecReg := rfl

lemma truncRegion_inr (i : ℤ × ℤ) (b : Bool) :
    truncRegion (Sum.inr (i, b)) = shiftHomeo (hexShift i) ''
      (if b then MO407222.HexTile.utriReg else MO407222.HexTile.triReg) := by
  cases b <;> rfl

lemma truncTiling_covers : (⋃ c : TruncCell, truncRegion c) = univ := by
  ext p
  simp only [mem_iUnion, mem_univ, iff_true]
  rcases MO407222.Geometry.truncated_plane_coverage p with ⟨i, hi⟩ | ⟨i, u, hi⟩
  · refine ⟨Sum.inl i, ?_⟩
    rw [truncRegion_inl, mem_shift_image]
    exact (dodecReg_iff_cutHex _ _).mpr hi
  · refine ⟨Sum.inr (i, u), ?_⟩
    rw [truncRegion_inr, mem_shift_image]
    cases u
    · exact (triReg_iff_lower _ _).mpr hi
    · exact (utriReg_iff_upper _ _).mpr hi

lemma dodecReg_bound {q : Pt} (hq : q ∈ MO407222.HexTile.dodecReg) :
    |q.1| ≤ 7/4 ∧ |q.2| ≤ 7/4 := by
  simp only [MO407222.HexTile.dodecReg, mem_ofPred_eq] at hq
  exact ⟨hq.2.2.2.1, hq.2.2.2.2.1⟩

lemma triReg_bound {q : Pt} (hq : q ∈ MO407222.HexTile.triReg) :
    |q.1| ≤ 5/4 ∧ |q.2| ≤ 5/4 := by
  simp only [MO407222.HexTile.triReg, mem_ofPred_eq] at hq
  obtain ⟨h1, h2, h3⟩ := hq
  have hx : (1/2 : ℝ) ≤ q.1 := by linarith
  constructor
  · rw [abs_le]; exact ⟨by linarith, by linarith⟩
  · rw [abs_le]; exact ⟨by linarith, by linarith⟩

lemma utriReg_bound {q : Pt} (hq : q ∈ MO407222.HexTile.utriReg) :
    |q.1| ≤ 5/2 ∧ |q.2| ≤ 5/2 := by
  simp only [MO407222.HexTile.utriReg, mem_ofPred_eq] at hq
  obtain ⟨h1, h2, h3⟩ := hq
  have hx : q.1 ≤ 5/2 := by linarith
  have hy : q.2 ≤ 5/2 := by linarith
  constructor
  · rw [abs_le]; exact ⟨by linarith, by linarith⟩
  · rw [abs_le]; exact ⟨by linarith, by linarith⟩

lemma shift_bound_of_mem {S : Set Pt} {R : ℝ} (hS : ∀ q ∈ S, |q.1| ≤ R ∧ |q.2| ≤ R)
    {r : ℕ} {v p : Pt} (hp : p ∈ shiftHomeo v '' S) (hp2 : p ∈ windowBox r) :
    |v.1| ≤ (r : ℝ) + R ∧ |v.2| ≤ (r : ℝ) + R := by
  rw [mem_shift_image] at hp
  simp only [windowBox, Set.mem_Icc, Prod.le_def] at hp2
  obtain ⟨hq1, hq2⟩ := hS (p - v) hp
  constructor
  · have h1 : |p.1| ≤ (r : ℝ) := by
      rw [abs_le]; exact ⟨by linarith [hp2.1.1], by linarith [hp2.1.2]⟩
    have e : p.1 - (p - v).1 = v.1 := by simp
    calc |v.1| = |p.1 - (p - v).1| := by rw [e]
      _ ≤ |p.1| + |(p - v).1| := abs_sub_le_add' _ _
      _ ≤ (r : ℝ) + R := by linarith
  · have h2 : |p.2| ≤ (r : ℝ) := by
      rw [abs_le]; exact ⟨by linarith [hp2.2.1], by linarith [hp2.2.2]⟩
    have e : p.2 - (p - v).2 = v.2 := by simp
    calc |v.2| = |p.2 - (p - v).2| := by rw [e]
      _ ≤ |p.2| + |(p - v).2| := abs_sub_le_add' _ _
      _ ≤ (r : ℝ) + R := by linarith

lemma int_bound {k : ℤ} {r : ℕ} (h : |3*(k:ℝ)| ≤ (r:ℝ) + 5/2) : |k| ≤ (r:ℤ) + 2 := by
  have h3 : |3*(k:ℝ)| = 3*|(k:ℝ)| := by rw [abs_mul]; norm_num
  rw [h3] at h
  have h' : |(k:ℝ)| ≤ ((r:ℤ) + 2 : ℝ) := by
    have hcast : ((r:ℤ) + 2 : ℝ) = (r:ℝ) + 2 := by push_cast; ring
    rw [hcast]; linarith
  exact_mod_cast h'

lemma truncTiling_finiteWindows (r : ℕ) :
    {c : TruncCell | ((truncRegion c ∩ windowBox r).Nonempty)}.Finite := by
  set N : ℤ := (r : ℤ) + 2 with hN
  have hA : ((Sum.inl '' ((Finset.Icc (-N) N ×ˢ Finset.Icc (-N) N : Finset (ℤ × ℤ)) :
      Set (ℤ × ℤ))) : Set TruncCell).Finite := (Finset.finite_toSet _).image Sum.inl
  have hB : ((Sum.inr '' ((((Finset.Icc (-N) N ×ˢ Finset.Icc (-N) N) ×ˢ
      (Finset.univ : Finset Bool)) : Finset ((ℤ × ℤ) × Bool)) :
      Set ((ℤ × ℤ) × Bool))) : Set TruncCell).Finite := (Finset.finite_toSet _).image Sum.inr
  refine (hA.union hB).subset ?_
  rintro c hc
  rcases c with i | ib
  · left
    obtain ⟨p, hp1, hp2⟩ := hc
    rw [truncRegion_inl] at hp1
    obtain ⟨h1, h2⟩ := shift_bound_of_mem (S := MO407222.HexTile.dodecReg) (R := 7/4)
      (by intro q hq; exact dodecReg_bound hq) hp1 hp2
    refine ⟨i, ?_, rfl⟩
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_Icc]
    have hb1 : |3*(i.1:ℝ)| ≤ (r:ℝ) + 5/2 := by
      have e : (hexShift i).1 = 3*(i.1:ℝ) := rfl
      rw [e] at h1; linarith
    have hb2 : |3*(i.2:ℝ)| ≤ (r:ℝ) + 5/2 := by
      have e : (hexShift i).2 = 3*(i.2:ℝ) := rfl
      rw [e] at h2; linarith
    have i1 := int_bound hb1
    have i2 := int_bound hb2
    rw [abs_le] at i1 i2
    exact ⟨⟨i1.1, i1.2⟩, ⟨i2.1, i2.2⟩⟩
  · right
    obtain ⟨p, hp1, hp2⟩ := hc
    have hb : ib.2 = true ∨ ib.2 = false := by cases ib.2 <;> simp
    rcases hb with hbt | hbf
    · rw [truncRegion_inr, hbt] at hp1
      simp only [if_true] at hp1
      obtain ⟨h1, h2⟩ := shift_bound_of_mem (S := MO407222.HexTile.utriReg) (R := 5/2)
        (by intro q hq; exact utriReg_bound hq) hp1 hp2
      refine ⟨ib, ?_, rfl⟩
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_Icc, Finset.mem_univ, and_true]
      have hb1 : |3*(ib.1.1:ℝ)| ≤ (r:ℝ) + 5/2 := by
        have e : (hexShift ib.1).1 = 3*(ib.1.1:ℝ) := rfl
        rw [e] at h1; linarith
      have hb2 : |3*(ib.1.2:ℝ)| ≤ (r:ℝ) + 5/2 := by
        have e : (hexShift ib.1).2 = 3*(ib.1.2:ℝ) := rfl
        rw [e] at h2; linarith
      have i1 := int_bound hb1
      have i2 := int_bound hb2
      rw [abs_le] at i1 i2
      exact ⟨⟨i1.1, i1.2⟩, ⟨i2.1, i2.2⟩⟩
    · rw [truncRegion_inr, hbf] at hp1
      simp only [Bool.false_eq_true, if_false] at hp1
      obtain ⟨h1, h2⟩ := shift_bound_of_mem (S := MO407222.HexTile.triReg) (R := 5/4)
        (by intro q hq; exact triReg_bound hq) hp1 hp2
      refine ⟨ib, ?_, rfl⟩
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_Icc, Finset.mem_univ, and_true]
      have hb1 : |3*(ib.1.1:ℝ)| ≤ (r:ℝ) + 5/2 := by
        have e : (hexShift ib.1).1 = 3*(ib.1.1:ℝ) := rfl
        rw [e] at h1; linarith
      have hb2 : |3*(ib.1.2:ℝ)| ≤ (r:ℝ) + 5/2 := by
        have e : (hexShift ib.1).2 = 3*(ib.1.2:ℝ) := rfl
        rw [e] at h2; linarith
      have i1 := int_bound hb1
      have i2 := int_bound hb2
      rw [abs_le] at i1 i2
      exact ⟨⟨i1.1, i1.2⟩, ⟨i2.1, i2.2⟩⟩

lemma truncRegion_inl_interior (i : ℤ × ℤ) :
    interior (truncRegion (Sum.inl i)) =
      shiftHomeo (hexShift i) '' MO407222.HexTile.dodecOpen := by
  rw [truncRegion_inl, ← (shiftHomeo (hexShift i)).image_interior,
    MO407222.HexTile.dodecReg_interior]

lemma truncRegion_inr_interior (i : ℤ × ℤ) (b : Bool) :
    interior (truncRegion (Sum.inr (i, b))) = shiftHomeo (hexShift i) ''
      (if b then MO407222.HexTile.utriOpen else MO407222.HexTile.triOpen) := by
  rw [truncRegion_inr]
  cases b
  · simp only [Bool.false_eq_true, if_false]
    rw [← (shiftHomeo (hexShift i)).image_interior, MO407222.HexTile.triReg_interior]
  · simp only [if_true]
    rw [← (shiftHomeo (hexShift i)).image_interior, MO407222.HexTile.utriReg_interior]

lemma dodecOpen_bounds {q : Pt} (hq : q ∈ MO407222.HexTile.dodecOpen) :
    |q.1| < 7/4 ∧ |q.2| < 7/4 ∧ |q.1 + q.2| < 7/4 := by
  simp only [MO407222.HexTile.dodecOpen, mem_ofPred_eq] at hq
  exact ⟨hq.2.2.2.1, hq.2.2.2.2.1, hq.2.2.2.2.2⟩

lemma triOpen_bounds {q : Pt} (hq : q ∈ MO407222.HexTile.triOpen) :
    (1/2 < q.1 ∧ q.1 < 5/4) ∧ (1/2 < q.2 ∧ q.2 < 5/4) := by
  simp only [MO407222.HexTile.triOpen, mem_ofPred_eq] at hq
  obtain ⟨h1, h2, h3⟩ := hq
  exact ⟨⟨by linarith, h1⟩, ⟨by linarith, h2⟩⟩

lemma utriOpen_bounds {q : Pt} (hq : q ∈ MO407222.HexTile.utriOpen) :
    (7/4 < q.1 ∧ q.1 < 5/2) ∧ (7/4 < q.2 ∧ q.2 < 5/2) := by
  simp only [MO407222.HexTile.utriOpen, mem_ofPred_eq] at hq
  obtain ⟨h1, h2, h3⟩ := hq
  exact ⟨⟨h1, by linarith⟩, ⟨h2, by linarith⟩⟩

lemma shift_sub_eq (p : Pt) (i j : ℤ × ℤ) :
    (p - hexShift i) - (p - hexShift j) = (3*((j.1 - i.1 : ℤ) : ℝ), 3*((j.2 - i.2 : ℤ) : ℝ)) := by
  ext <;> simp [hexShift, Int.cast_sub] <;> ring

lemma dd_disjoint (i j : ℤ × ℤ) (hne : i ≠ j) :
    Disjoint (interior (truncRegion (Sum.inl i))) (interior (truncRegion (Sum.inl j))) := by
  refine (disjoint_interiors i j hne).mono ?_ ?_
  · rw [truncRegion_inl_interior, hexRegion_interior]
    exact Set.image_mono (fun x hx => ⟨hx.1, hx.2.1, hx.2.2.1⟩)
  · rw [truncRegion_inl_interior, hexRegion_interior]
    exact Set.image_mono (fun x hx => ⟨hx.1, hx.2.1, hx.2.2.1⟩)

lemma ll_disjoint (i j : ℤ × ℤ) (hne : i ≠ j) :
    Disjoint (interior (truncRegion (Sum.inr (i, false))))
      (interior (truncRegion (Sum.inr (j, false)))) := by
  rw [Set.disjoint_left]
  intro p hp hq
  rw [truncRegion_inr_interior] at hp hq
  simp only [Bool.false_eq_true, if_false, mem_shift_image] at hp hq
  obtain ⟨⟨ha1, ha2⟩, ⟨ha3, ha4⟩⟩ := triOpen_bounds hp
  obtain ⟨⟨hb1, hb2⟩, ⟨hb3, hb4⟩⟩ := triOpen_bounds hq
  have hs := shift_sub_eq p i j
  have e1 : (3*((j.1 - i.1 : ℤ) : ℝ)) = (p - hexShift i).1 - (p - hexShift j).1 := by
    have h := congrArg Prod.fst hs
    simpa using h.symm
  have e2 : (3*((j.2 - i.2 : ℤ) : ℝ)) = (p - hexShift i).2 - (p - hexShift j).2 := by
    have h := congrArg Prod.snd hs
    simpa using h.symm
  have hk1 : (j.1 - i.1 : ℤ) = 0 := by
    have habs : |3*((j.1 - i.1 : ℤ) : ℝ)| < 3/4 := by
      rw [e1, abs_lt]; constructor <;> linarith
    have h3 : |3*((j.1 - i.1 : ℤ) : ℝ)| = 3*|((j.1 - i.1 : ℤ) : ℝ)| := by
      rw [abs_mul]; norm_num
    rw [h3] at habs
    have h1 : ((j.1 - i.1 : ℤ) : ℝ) < 1 := by linarith
    have h2 : (-1 : ℝ) < ((j.1 - i.1 : ℤ) : ℝ) := by linarith
    have h1' : (j.1 - i.1 : ℤ) ≤ 0 := by
      have hr : ((j.1 - i.1 : ℤ) : ℝ) < 1 := by linarith
      have hz : (j.1 - i.1 : ℤ) < 1 := by exact_mod_cast hr
      omega
    have h2' : (0 : ℤ) ≤ j.1 - i.1 := by
      exact_mod_cast (show (-1 : ℝ) < ((j.1 - i.1 : ℤ) : ℝ) by linarith)
    omega
  have hk2 : (j.2 - i.2 : ℤ) = 0 := by
    have habs : |3*((j.2 - i.2 : ℤ) : ℝ)| < 3/4 := by
      rw [e2, abs_lt]; constructor <;> linarith
    have h3 : |3*((j.2 - i.2 : ℤ) : ℝ)| = 3*|((j.2 - i.2 : ℤ) : ℝ)| := by
      rw [abs_mul]; norm_num
    rw [h3] at habs
    have h1' : (j.2 - i.2 : ℤ) ≤ 0 := by
      have hr : ((j.2 - i.2 : ℤ) : ℝ) < 1 := by linarith
      have hz : (j.2 - i.2 : ℤ) < 1 := by exact_mod_cast hr
      omega
    have h2' : (0 : ℤ) ≤ j.2 - i.2 := by
      exact_mod_cast (show (-1 : ℝ) < ((j.2 - i.2 : ℤ) : ℝ) by linarith)
    omega
  exact hne (Prod.ext (by omega) (by omega))

lemma uu_disjoint (i j : ℤ × ℤ) (hne : i ≠ j) :
    Disjoint (interior (truncRegion (Sum.inr (i, true))))
      (interior (truncRegion (Sum.inr (j, true)))) := by
  rw [Set.disjoint_left]
  intro p hp hq
  rw [truncRegion_inr_interior] at hp hq
  simp only [if_true, mem_shift_image] at hp hq
  obtain ⟨⟨ha1, ha2⟩, ⟨ha3, ha4⟩⟩ := utriOpen_bounds hp
  obtain ⟨⟨hb1, hb2⟩, ⟨hb3, hb4⟩⟩ := utriOpen_bounds hq
  have hs := shift_sub_eq p i j
  have e1 : (3*((j.1 - i.1 : ℤ) : ℝ)) = (p - hexShift i).1 - (p - hexShift j).1 := by
    have h := congrArg Prod.fst hs
    simpa using h.symm
  have e2 : (3*((j.2 - i.2 : ℤ) : ℝ)) = (p - hexShift i).2 - (p - hexShift j).2 := by
    have h := congrArg Prod.snd hs
    simpa using h.symm
  have hk1 : (j.1 - i.1 : ℤ) = 0 := by
    have habs : |3*((j.1 - i.1 : ℤ) : ℝ)| < 3/4 := by
      rw [e1, abs_lt]; constructor <;> linarith
    have h3 : |3*((j.1 - i.1 : ℤ) : ℝ)| = 3*|((j.1 - i.1 : ℤ) : ℝ)| := by
      rw [abs_mul]; norm_num
    rw [h3] at habs
    have h1' : (j.1 - i.1 : ℤ) ≤ 0 := by
      have hr : ((j.1 - i.1 : ℤ) : ℝ) < 1 := by linarith
      have hz : (j.1 - i.1 : ℤ) < 1 := by exact_mod_cast hr
      omega
    have h2' : (0 : ℤ) ≤ j.1 - i.1 := by
      exact_mod_cast (show (-1 : ℝ) < ((j.1 - i.1 : ℤ) : ℝ) by linarith)
    omega
  have hk2 : (j.2 - i.2 : ℤ) = 0 := by
    have habs : |3*((j.2 - i.2 : ℤ) : ℝ)| < 3/4 := by
      rw [e2, abs_lt]; constructor <;> linarith
    have h3 : |3*((j.2 - i.2 : ℤ) : ℝ)| = 3*|((j.2 - i.2 : ℤ) : ℝ)| := by
      rw [abs_mul]; norm_num
    rw [h3] at habs
    have h1' : (j.2 - i.2 : ℤ) ≤ 0 := by
      have hr : ((j.2 - i.2 : ℤ) : ℝ) < 1 := by linarith
      have hz : (j.2 - i.2 : ℤ) < 1 := by exact_mod_cast hr
      omega
    have h2' : (0 : ℤ) ≤ j.2 - i.2 := by
      exact_mod_cast (show (-1 : ℝ) < ((j.2 - i.2 : ℤ) : ℝ) by linarith)
    omega
  exact hne (Prod.ext (by omega) (by omega))

lemma triOpen_sum {q : Pt} (hq : q ∈ MO407222.HexTile.triOpen) : 7/4 < q.1 + q.2 := by
  simp only [MO407222.HexTile.triOpen, mem_ofPred_eq] at hq
  exact hq.2.2

lemma utriOpen_sum {q : Pt} (hq : q ∈ MO407222.HexTile.utriOpen) : q.1 + q.2 < 17/4 := by
  simp only [MO407222.HexTile.utriOpen, mem_ofPred_eq] at hq
  exact hq.2.2

lemma lu_disjoint (i j : ℤ × ℤ) :
    Disjoint (interior (truncRegion (Sum.inr (i, false))))
      (interior (truncRegion (Sum.inr (j, true)))) := by
  rw [Set.disjoint_left]
  intro p hp hq
  rw [truncRegion_inr_interior] at hp hq
  simp only [Bool.false_eq_true, if_false, if_true, mem_shift_image] at hp hq
  obtain ⟨⟨ha1, ha2⟩, ⟨ha3, ha4⟩⟩ := triOpen_bounds hp
  obtain ⟨⟨hb1, hb2⟩, ⟨hb3, hb4⟩⟩ := utriOpen_bounds hq
  have hs := shift_sub_eq p i j
  have e1 : (3*((j.1 - i.1 : ℤ) : ℝ)) = (p - hexShift i).1 - (p - hexShift j).1 := by
    have h := congrArg Prod.fst hs
    simpa using h.symm
  have hA : (3*((j.1 - i.1 : ℤ) : ℝ)) < -(1/2) := by rw [e1]; linarith
  have hB : -(2:ℝ) < 3*((j.1 - i.1 : ℤ) : ℝ) := by rw [e1]; linarith
  have hk1 : (j.1 - i.1 : ℤ) ≤ -1 := by
    have hr : ((j.1 - i.1 : ℤ) : ℝ) < 0 := by linarith
    have hz : (j.1 - i.1 : ℤ) < 0 := by exact_mod_cast hr
    omega
  have hk1' : (0 : ℤ) ≤ j.1 - i.1 := by
    have hr : (-1 : ℝ) < ((j.1 - i.1 : ℤ) : ℝ) := by linarith
    have hz : (-1 : ℤ) < j.1 - i.1 := by exact_mod_cast hr
    omega
  omega

lemma dl_disjoint (i j : ℤ × ℤ) :
    Disjoint (interior (truncRegion (Sum.inl i)))
      (interior (truncRegion (Sum.inr (j, false)))) := by
  rw [Set.disjoint_left]
  intro p hp hq
  rw [truncRegion_inl_interior] at hp
  rw [truncRegion_inr_interior] at hq
  simp only [Bool.false_eq_true, if_false, mem_shift_image] at hp hq
  obtain ⟨ha1, ha2, ha3⟩ := dodecOpen_bounds hp
  obtain ⟨ha1a, ha1b⟩ := abs_lt.1 ha1
  obtain ⟨ha2a, ha2b⟩ := abs_lt.1 ha2
  obtain ⟨ha3a, ha3b⟩ := abs_lt.1 ha3
  obtain ⟨⟨hb1, hb2⟩, ⟨hb3, hb4⟩⟩ := triOpen_bounds hq
  have hs := shift_sub_eq p i j
  have e1 : (3*((j.1 - i.1 : ℤ) : ℝ)) = (p - hexShift i).1 - (p - hexShift j).1 := by
    have h := congrArg Prod.fst hs
    simpa using h.symm
  have e2 : (3*((j.2 - i.2 : ℤ) : ℝ)) = (p - hexShift i).2 - (p - hexShift j).2 := by
    have h := congrArg Prod.snd hs
    simpa using h.symm
  have es : ((p - hexShift i).1 + (p - hexShift i).2) - ((p - hexShift j).1 + (p - hexShift j).2)
      = 3*(((j.1 - i.1) + (j.2 - i.2) : ℤ) : ℝ) := by
    have ea1 : (p - hexShift i).1 = (p - hexShift j).1 + 3*((j.1 - i.1 : ℤ) : ℝ) := by linarith [e1]
    have ea2 : (p - hexShift i).2 = (p - hexShift j).2 + 3*((j.2 - i.2 : ℤ) : ℝ) := by linarith [e2]
    rw [ea1, ea2]; push_cast; ring
  have hk1 : (j.1 - i.1 : ℤ) = 0 := by
    have hA : (3*((j.1 - i.1 : ℤ) : ℝ)) < 5/4 := by rw [e1]; linarith
    have hB : (-3:ℝ) < 3*((j.1 - i.1 : ℤ) : ℝ) := by rw [e1]; linarith
    have h1 : ((j.1 - i.1 : ℤ) : ℝ) < 1 := by linarith
    have h2 : (-1 : ℝ) < ((j.1 - i.1 : ℤ) : ℝ) := by linarith
    have h1' : (j.1 - i.1 : ℤ) ≤ 0 := by
      have hz : (j.1 - i.1 : ℤ) < 1 := by exact_mod_cast h1
      omega
    have h2' : (0 : ℤ) ≤ j.1 - i.1 := by
      have hz : (-1 : ℤ) < j.1 - i.1 := by exact_mod_cast h2
      omega
    omega
  have hk2 : (j.2 - i.2 : ℤ) = 0 := by
    have hA : (3*((j.2 - i.2 : ℤ) : ℝ)) < 5/4 := by rw [e2]; linarith
    have hB : (-3:ℝ) < 3*((j.2 - i.2 : ℤ) : ℝ) := by rw [e2]; linarith
    have h1 : ((j.2 - i.2 : ℤ) : ℝ) < 1 := by linarith
    have h2 : (-1 : ℝ) < ((j.2 - i.2 : ℤ) : ℝ) := by linarith
    have h1' : (j.2 - i.2 : ℤ) ≤ 0 := by
      have hz : (j.2 - i.2 : ℤ) < 1 := by exact_mod_cast h1
      omega
    have h2' : (0 : ℤ) ≤ j.2 - i.2 := by
      have hz : (-1 : ℤ) < j.2 - i.2 := by exact_mod_cast h2
      omega
    omega
  have hsum : (p - hexShift i).1 + (p - hexShift i).2
      = (p - hexShift j).1 + (p - hexShift j).2 := by
    have h := es
    rw [show ((j.1 - i.1) + (j.2 - i.2) : ℤ) = 0 from by omega] at h
    push_cast at h
    linarith
  have hlt : (p - hexShift i).1 + (p - hexShift i).2 < 7/4 := by linarith [ha3b]
  have hgt : 7/4 < (p - hexShift j).1 + (p - hexShift j).2 := triOpen_sum hq
  linarith

lemma du_disjoint (i j : ℤ × ℤ) :
    Disjoint (interior (truncRegion (Sum.inl i)))
      (interior (truncRegion (Sum.inr (j, true)))) := by
  rw [Set.disjoint_left]
  intro p hp hq
  rw [truncRegion_inl_interior] at hp
  rw [truncRegion_inr_interior] at hq
  simp only [if_true, mem_shift_image] at hp hq
  obtain ⟨ha1, ha2, ha3⟩ := dodecOpen_bounds hp
  obtain ⟨ha1a, ha1b⟩ := abs_lt.1 ha1
  obtain ⟨ha2a, ha2b⟩ := abs_lt.1 ha2
  obtain ⟨ha3a, ha3b⟩ := abs_lt.1 ha3
  obtain ⟨⟨hb1, hb2⟩, ⟨hb3, hb4⟩⟩ := utriOpen_bounds hq
  have hs := shift_sub_eq p i j
  have e1 : (3*((j.1 - i.1 : ℤ) : ℝ)) = (p - hexShift i).1 - (p - hexShift j).1 := by
    have h := congrArg Prod.fst hs
    simpa using h.symm
  have e2 : (3*((j.2 - i.2 : ℤ) : ℝ)) = (p - hexShift i).2 - (p - hexShift j).2 := by
    have h := congrArg Prod.snd hs
    simpa using h.symm
  have es : ((p - hexShift i).1 + (p - hexShift i).2) - ((p - hexShift j).1 + (p - hexShift j).2)
      = 3*(((j.1 - i.1) + (j.2 - i.2) : ℤ) : ℝ) := by
    have ea1 : (p - hexShift i).1 = (p - hexShift j).1 + 3*((j.1 - i.1 : ℤ) : ℝ) := by linarith [e1]
    have ea2 : (p - hexShift i).2 = (p - hexShift j).2 + 3*((j.2 - i.2 : ℤ) : ℝ) := by linarith [e2]
    rw [ea1, ea2]; push_cast; ring
  have hk1 : (j.1 - i.1 : ℤ) = -1 := by
    have hA : (3*((j.1 - i.1 : ℤ) : ℝ)) < 0 := by rw [e1]; linarith
    have hB : (-17/4:ℝ) < 3*((j.1 - i.1 : ℤ) : ℝ) := by rw [e1]; linarith
    have h1 : ((j.1 - i.1 : ℤ) : ℝ) < 0 := by linarith
    have h2 : (-2 : ℝ) < ((j.1 - i.1 : ℤ) : ℝ) := by linarith
    have h1' : (j.1 - i.1 : ℤ) ≤ -1 := by
      have hz : (j.1 - i.1 : ℤ) < 0 := by exact_mod_cast h1
      omega
    have h2' : (-2 : ℤ) < j.1 - i.1 := by exact_mod_cast h2
    omega
  have hk2 : (j.2 - i.2 : ℤ) = -1 := by
    have hA : (3*((j.2 - i.2 : ℤ) : ℝ)) < 0 := by rw [e2]; linarith
    have hB : (-17/4:ℝ) < 3*((j.2 - i.2 : ℤ) : ℝ) := by rw [e2]; linarith
    have h1 : ((j.2 - i.2 : ℤ) : ℝ) < 0 := by linarith
    have h2 : (-2 : ℝ) < ((j.2 - i.2 : ℤ) : ℝ) := by linarith
    have h1' : (j.2 - i.2 : ℤ) ≤ -1 := by
      have hz : (j.2 - i.2 : ℤ) < 0 := by exact_mod_cast h1
      omega
    have h2' : (-2 : ℤ) < j.2 - i.2 := by exact_mod_cast h2
    omega
  have hsum : (p - hexShift i).1 + (p - hexShift i).2
      = (p - hexShift j).1 + (p - hexShift j).2 - 6 := by
    have h := es
    rw [show ((j.1 - i.1) + (j.2 - i.2) : ℤ) = -2 from by omega] at h
    push_cast at h
    linarith
  have hgt : -7/4 < (p - hexShift i).1 + (p - hexShift i).2 := by linarith [ha3a]
  have hlt : (p - hexShift j).1 + (p - hexShift j).2 < 17/4 := utriOpen_sum hq
  linarith

noncomputable def truncTiling : PlaneTiling where
  Cell := TruncCell
  tile := truncTile
  disjointInteriors := by
    intro c c' hne
    rcases c with i | ⟨i, b⟩
    · rcases c' with j | ⟨j, b'⟩
      · exact dd_disjoint i j (by intro h; exact hne (by rw [h]))
      · cases b'
        · exact dl_disjoint i j
        · exact du_disjoint i j
    · rcases c' with j | ⟨j, b'⟩
      · cases b
        · exact (dl_disjoint j i).symm
        · exact (du_disjoint j i).symm
      · cases b <;> cases b'
        · exact ll_disjoint i j (by intro h; exact hne (by rw [h]))
        · exact lu_disjoint i j
        · exact (lu_disjoint j i).symm
        · exact uu_disjoint i j (by intro h; exact hne (by rw [h]))
  covers := truncTiling_covers
  finiteWindows := truncTiling_finiteWindows

end MO407222.Tiling
end MO407222_Tiling
section MO407222_Honeycomb

namespace MO407222

open scoped BigOperators
open SimpleGraph

noncomputable section

def addVertices {V I : Type*} (G : SimpleGraph V) (neighbor : I → V → Prop) :
    SimpleGraph (V ⊕ I) where
  Adj
    | .inl a, .inl b => G.Adj a b
    | .inr i, .inl a => neighbor i a
    | .inl a, .inr i => neighbor i a
    | .inr _, .inr _ => False
  symm := ⟨by
    rintro (a | i) (b | j) h
    · exact h.symm
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨by
    rintro (a | i) h
    · exact G.loopless.irrefl a h
    · exact h⟩

theorem componentCount_addVertices {V I : Type*} [Finite V] [Finite I]
    (G : SimpleGraph V) (neighbor : I → V → Prop)
    (clique : ∀ i a b, neighbor i a → neighbor i b → a ≠ b → G.Adj a b) :
    Nat.card (addVertices G neighbor).ConnectedComponent =
      Nat.card G.ConnectedComponent + Nat.card {i : I // ¬ ∃ a, neighbor i a} := by
  classical
  let H := addVertices G neighbor
  let Z := {i : I // ¬ ∃ a, neighbor i a}
  let incl : G →g H := ⟨Sum.inl, fun h => h⟩
  let code : V ⊕ I → G.ConnectedComponent ⊕ Z :=
    fun v => match v with
    | .inl a => .inl (G.connectedComponentMk a)
    | .inr i => if h : ∃ a, neighbor i a then .inl (G.connectedComponentMk h.choose)
               else .inr ⟨i, h⟩
  have code_neighbor (i a) (ha : neighbor i a) : code (.inr i) = code (.inl a) := by
    have h : ∃ b, neighbor i b := ⟨a, ha⟩
    change (if ht : ∃ b, neighbor i b then Sum.inl (G.connectedComponentMk ht.choose)
      else Sum.inr (⟨i, ht⟩ : Z)) = Sum.inl (G.connectedComponentMk a)
    rw [dif_pos h]
    congr 1
    by_cases e : h.choose = a
    · rw [e]
    · exact ConnectedComponent.sound (clique i _ _ h.choose_spec ha e).reachable
  have code_adj (u v) (h : H.Adj u v) : code u = code v := by
    rcases u with a | i <;> rcases v with b | j
    · exact congrArg Sum.inl (ConnectedComponent.sound (show G.Adj a b from h).reachable)
    · exact (code_neighbor j a h).symm
    · exact code_neighbor i b h
    · exact False.elim h
  have code_walk {u v} (w : H.Walk u v) : code u = code v := by
    induction w with
    | nil => rfl
    | cons h _ ih => exact (code_adj _ _ h).trans ih
  let f : H.ConnectedComponent → G.ConnectedComponent ⊕ Z :=
    fun c => c.lift code (fun _ _ w _ => code_walk w)
  let g : G.ConnectedComponent ⊕ Z → H.ConnectedComponent :=
    Sum.elim (fun c => c.map incl) (fun i => H.connectedComponentMk (.inr i.val))
  have gf (c : H.ConnectedComponent) : g (f c) = c := by
    refine c.ind ?_
    rintro (a | i)
    · rfl
    · change g (code (.inr i)) = _
      by_cases h : ∃ a, neighbor i a
      · change g (if ht : ∃ a, neighbor i a then Sum.inl (G.connectedComponentMk ht.choose)
                     else Sum.inr (⟨i, ht⟩ : Z)) = _
        rw [dif_pos h]
        exact ConnectedComponent.sound (show H.Adj (.inl h.choose) (.inr i) from
          h.choose_spec).reachable
      · change g (if ht : ∃ a, neighbor i a then Sum.inl (G.connectedComponentMk ht.choose)
                     else Sum.inr (⟨i, ht⟩ : Z)) = _
        rw [dif_neg h]
        rfl
  have fg (c : G.ConnectedComponent ⊕ Z) : f (g c) = c := by
    rcases c with c | i
    · exact c.ind (fun _ => rfl)
    · change code (.inr i.val) = .inr i
      change (if ht : ∃ a, neighbor i.val a then Sum.inl (G.connectedComponentMk ht.choose)
                  else Sum.inr (⟨i.val, ht⟩ : Z)) = _
      rw [dif_neg i.property]
  calc
    Nat.card H.ConnectedComponent = Nat.card (G.ConnectedComponent ⊕ Z) :=
      Nat.card_congr ⟨f, g, gf, fg⟩
    _ = _ := Nat.card_sum

def firstCandidate {V : Type*} (G : SimpleGraph V) (rank : V → ℤ) (v : V) : Prop :=
  ∀ w, rank w < rank v → ¬ G.Adj v w

theorem componentCount_add_extra_le {V I : Type*} [Finite V] [Finite I]
    (G : SimpleGraph V) (rank : V → ℤ) (center left right : I → V)
    (leftFirst : ∀ i, firstCandidate G rank (left i))
    (rightFirst : ∀ i, firstCandidate G rank (right i))
    (distinct : ∀ i, left i ≠ right i)
    (leftConnected : ∀ i, G.Reachable (left i) (center i))
    (rightConnected : ∀ i, G.Reachable (right i) (center i))
    (differentComponents : Function.Injective (G.connectedComponentMk ∘ center)) :
    Nat.card G.ConnectedComponent + Nat.card I ≤
      Nat.card {v : V // firstCandidate G rank v} := by
  classical
  let C := {v : V // firstCandidate G rank v}
  let comp : C → G.ConnectedComponent := fun v => G.connectedComponentMk v.1
  have hcomp : Function.Surjective comp := by
    intro c
    have hex : ∃ v : V, G.connectedComponentMk v = c :=
      c.ind (fun v => ⟨v, rfl⟩)
    let := Fintype.ofFinite V
    let s := Finset.univ.filter (fun v => G.connectedComponentMk v = c)
    have hs : s.Nonempty := by
      rcases hex with ⟨v, hv⟩
      exact ⟨v, by simp [s, hv]⟩
    obtain ⟨v, hv, minRank⟩ := Finset.exists_min_image s rank hs
    have hvc : G.connectedComponentMk v = c := (Finset.mem_filter.mp hv).2
    refine ⟨⟨v, ?_⟩, hvc⟩
    intro w earlier adj
    have hwc : G.connectedComponentMk w = c :=
      (ConnectedComponent.sound adj.symm.reachable).trans hvc
    exact (not_lt_of_ge (minRank w (by simp [s, hwc]))) earlier
  let pick (c : G.ConnectedComponent) : C := (hcomp c).choose
  have hpick (c) : comp (pick c) = c := (hcomp c).choose_spec
  let lc (i : I) : C := ⟨left i, leftFirst i⟩
  let rc (i : I) : C := ⟨right i, rightFirst i⟩
  let target (i : I) := G.connectedComponentMk (center i)
  let extra (i : I) : C := if lc i = pick (target i) then rc i else lc i
  have htarget (i) : comp (extra i) = target i := by
    dsimp only [extra]
    split_ifs
    · exact ConnectedComponent.sound (rightConnected i)
    · exact ConnectedComponent.sound (leftConnected i)
  have hne (i) : extra i ≠ pick (target i) := by
    dsimp only [extra]
    split_ifs with h
    · rw [← h]
      exact fun e => distinct i (congrArg Subtype.val e.symm)
    · exact h
  let inject : G.ConnectedComponent ⊕ I → C := Sum.elim pick extra
  have hinj : Function.Injective inject := by
    rintro (a | a) (b | b) h
    · have hab := congrArg comp h
      change comp (pick a) = comp (pick b) at hab
      simpa only [hpick, Sum.inl.injEq] using hab
    · change pick a = extra b at h
      have hab := congrArg comp h
      rw [hpick, htarget] at hab
      rw [hab] at h
      exact (hne b h.symm).elim
    · change extra a = pick b at h
      have hab := congrArg comp h
      rw [htarget, hpick] at hab
      rw [← hab] at h
      exact (hne a h).elim
    · change extra a = extra b at h
      have hab := congrArg comp h
      rw [htarget, htarget] at hab
      exact congrArg Sum.inr (differentComponents hab)
  simpa only [Nat.card_sum] using Nat.card_le_card_of_injective inject hinj

section Expectation

open Finset Fintype

theorem expect_color_restrictions {V K : Type*} [DecidableEq V] [DecidableEq K] [Fintype V] [Fintype K]
    (allowed : V → Finset K) :
    (𝔼 c : V → K, if ∀ v, c v ∈ allowed v then (1 : ℚ) else 0) =
      ∏ v, ((allowed v).card : ℚ) / Fintype.card K := by
  classical
  have hf : (univ.filter fun c : V → K => ∀ v, c v ∈ allowed v) = piFinset allowed := by
    ext c
    simp
  rw [Fintype.expect_eq_sum_div_card, ← sum_filter, hf, sum_const, nsmul_one,
    Fintype.card_piFinset, Fintype.card_fun, Nat.cast_prod, Nat.cast_pow]
  rw [prod_div_distrib, prod_const, card_univ]

def relativeColors {V K : Type*} [DecidableEq V] [AddGroup K] (anchor : V) :
    (V → K) ≃ (V → K) where
  toFun c v := if v = anchor then c v else c v - c anchor
  invFun c v := if v = anchor then c v else c v + c anchor
  left_inv c := by
    funext v
    by_cases h : v = anchor <;> simp [h]
  right_inv c := by
    funext v
    by_cases h : v = anchor <;> simp [h]

theorem expect_relative_pattern {V K : Type*} [DecidableEq V] [DecidableEq K]
    [Fintype V] [Fintype K] [AddGroup K]
    (anchor : V) (same different : Finset V)
    (hs : anchor ∉ same) (hd : anchor ∉ different) (hdisj : Disjoint same different) :
    (𝔼 c : V → K, if (∀ v ∈ same, c v = c anchor) ∧
      (∀ v ∈ different, c v ≠ c anchor) then (1 : ℚ) else 0) =
    (1 / (Fintype.card K : ℚ)) ^ same.card *
      (1 - 1 / (Fintype.card K : ℚ)) ^ different.card := by
  classical
  let allowed (v : V) : Finset K :=
    if v ∈ same then {0} else if v ∈ different then univ.erase 0 else univ
  have hne : (Fintype.card K : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have color_iff (c : V → K) :
      ((∀ v ∈ same, c v = c anchor) ∧ (∀ v ∈ different, c v ≠ c anchor)) ↔
        ∀ v, relativeColors anchor c v ∈ allowed v := by
    constructor
    · intro h v
      by_cases hvs : v ∈ same
      · have hv : v ≠ anchor := fun e => hs (e ▸ hvs)
        simp [allowed, relativeColors, hv, hvs, h.1 v hvs]
      · by_cases hvd : v ∈ different
        · have hv : v ≠ anchor := fun e => hd (e ▸ hvd)
          simp [allowed, relativeColors, hv, hvs, hvd, sub_eq_zero, h.2 v hvd]
        · simp [allowed, hvs, hvd]
    · intro h
      constructor
      · intro v hvs
        have hv : v ≠ anchor := fun e => hs (e ▸ hvs)
        simpa [allowed, relativeColors, hv, hvs, sub_eq_zero] using h v
      · intro v hvd
        have hv : v ≠ anchor := fun e => hd (e ▸ hvd)
        have hvs : v ∉ same := fun he => (Finset.disjoint_left.mp hdisj) he hvd
        simpa [allowed, relativeColors, hv, hvs, hvd, sub_eq_zero] using h v
  calc
    _ = 𝔼 c : V → K, if ∀ v, c v ∈ allowed v then (1 : ℚ) else 0 := by
      apply Fintype.expect_equiv (relativeColors anchor)
      intro c
      exact if_congr (color_iff c) rfl rfl
    _ = ∏ v, ((allowed v).card : ℚ) / Fintype.card K := expect_color_restrictions _
    _ = _ := by
      let p : ℚ := 1 / Fintype.card K
      have factor (v : V) : ((allowed v).card : ℚ) / Fintype.card K =
          (if v ∈ same then p else 1) * (if v ∈ different then 1 - p else 1) := by
        by_cases hvs : v ∈ same
        · have hvd : v ∉ different := fun he => (Finset.disjoint_left.mp hdisj) hvs he
          simp [allowed, p, hvs, hvd]
        · by_cases hvd : v ∈ different
          · have he : (univ.erase (0 : K)).card = Fintype.card K - 1 := by simp
            have hk : 1 ≤ Fintype.card K := Fintype.card_pos
            simp only [allowed, hvs, hvd, if_false, if_true, he, Nat.cast_sub hk, Nat.cast_one,
              one_mul, p]
            rw [sub_div, div_self hne]
          · simp [allowed, hvs, hvd, hne]
      simp only [factor, prod_mul_distrib, prod_ite, prod_const, one_pow, mul_one]
      simp [p]

end Expectation

section Grid

open Finset

abbrev LatticePoint := ℤ × ℤ
abbrev Box (n : ℕ) := Fin n × Fin n

def position {n : ℕ} (a : Box n) : LatticePoint := (a.1.val, a.2.val)

def displacement {n : ℕ} (a b : Box n) : LatticePoint := position b - position a

theorem displacement_injective {n : ℕ} (a : Box n) : Function.Injective (displacement a) := by
  intro b c h
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  apply Prod.ext <;> apply Fin.ext
  · simpa [displacement, position] using hx
  · simpa [displacement, position] using hy

@[simp] theorem displacement_self {n : ℕ} (a : Box n) : displacement a a = 0 := by
  simp [displacement]

theorem displacement_add {n : ℕ} (a b c : Box n) :
    displacement a b + displacement b c = displacement a c := by
  ext <;> simp [displacement, position]

theorem displacement_reverse {n : ℕ} (a b : Box n) : displacement b a = -displacement a b := by
  ext <;> simp [displacement, position]

def directions : Finset LatticePoint := {(1,0), (-1,0), (0,1), (0,-1), (1,-1), (-1,1)}

def triangularBox (n : ℕ) : SimpleGraph (Box n) where
  Adj a b := displacement a b ∈ directions
  symm := ⟨by
    intro a b h
    rw [displacement_reverse a b]
    simp only [directions, mem_insert, mem_singleton] at h ⊢
    rcases h with h | h | h | h | h | h <;> rw [h] <;> decide⟩
  loopless := ⟨by intro a h; rw [displacement_self] at h; exact (by decide : 0 ∉ directions) h⟩

def translated {n : ℕ} (a : Box n) (offsets : Finset LatticePoint) : Finset (Box n) :=
  univ.filter (fun b => displacement a b ∈ offsets)

@[simp] theorem mem_translated {n : ℕ} (a b : Box n) (offsets : Finset LatticePoint) :
    b ∈ translated a offsets ↔ displacement a b ∈ offsets := by simp [translated]

def Fits {n : ℕ} (a : Box n) (d : LatticePoint) : Prop :=
  0 ≤ (position a + d).1 ∧ (position a + d).1 < n ∧
  0 ≤ (position a + d).2 ∧ (position a + d).2 < n

theorem exists_displacement {n : ℕ} (a : Box n) (d : LatticePoint) (h : Fits a d) :
    ∃ b : Box n, displacement a b = d := by
  rcases h with ⟨hx, hx', hy, hy'⟩
  let x := (position a + d).1
  let y := (position a + d).2
  have hxn : x.toNat < n := by omega
  have hyn : y.toNat < n := by omega
  refine ⟨(⟨x.toNat, hxn⟩, ⟨y.toNat, hyn⟩), ?_⟩
  ext
  · change (x.toNat : ℤ) - (position a).1 = d.1
    rw [Int.toNat_of_nonneg hx]
    simp
  · change (y.toNat : ℤ) - (position a).2 = d.2
    rw [Int.toNat_of_nonneg hy]
    simp

theorem card_translated {n : ℕ} (a : Box n) (offsets : Finset LatticePoint)
    (h : ∀ d ∈ offsets, Fits a d) : (translated a offsets).card = offsets.card := by
  refine card_bij (fun b _ => displacement a b) ?_ ?_ ?_
  · intro b hb; exact (mem_translated _ _ _).mp hb
  · intro b _ c _ he; exact displacement_injective a he
  · intro d hd
    obtain ⟨b, hb⟩ := exists_displacement a d (h d hd)
    exact ⟨b, (mem_translated _ _ _).mpr (hb ▸ hd), hb⟩

def interior {n : ℕ} (a : Box (n + 4)) : Prop :=
  2 ≤ a.1.val ∧ a.1.val < n + 2 ∧ 2 ≤ a.2.val ∧ a.2.val < n + 2

instance interiorDecidable {n : ℕ} (a : Box (n + 4)) : Decidable (interior a) := by
  unfold interior
  infer_instance

theorem fits_of_interior {n : ℕ} (a : Box (n + 4)) (ha : interior a)
    (d : LatticePoint) (hx : -2 ≤ d.1 ∧ d.1 ≤ 2) (hy : -2 ≤ d.2 ∧ d.2 ≤ 2) : Fits a d := by
  obtain ⟨ha₁, ha₂, ha₃, ha₄⟩ := ha
  simp only [Fits, position, Prod.fst_add, Prod.snd_add]
  omega

theorem card_interior (n : ℕ) : (univ.filter (interior (n := n))).card = n ^ 2 := by
  let move : Box n → Box (n + 4) := fun a => (⟨a.1.val + 2, by omega⟩, ⟨a.2.val + 2, by omega⟩)
  have hcard : (univ : Finset (Box n)).card = (univ.filter (interior (n := n))).card := by
    refine card_bij (fun a _ => move a) ?_ ?_ ?_
    · intro a _; have hx := a.1.isLt; have hy := a.2.isLt
      simp only [mem_filter, mem_univ, true_and, interior, move]
      omega
    · intro a _ b _ h
      have hx := congrArg (fun v : Box (n + 4) => v.1.val) h
      have hy := congrArg (fun v : Box (n + 4) => v.2.val) h
      apply Prod.ext <;> apply Fin.ext
      · change a.1.val + 2 = b.1.val + 2 at hx; omega
      · change a.2.val + 2 = b.2.val + 2 at hy; omega
    · intro b hb
      obtain ⟨hx, hx', hy, hy'⟩ := (mem_filter.mp hb).2
      refine ⟨(⟨b.1.val - 2, by omega⟩, ⟨b.2.val - 2, by omega⟩), mem_univ _, ?_⟩
      apply Prod.ext <;> apply Fin.ext <;> simp [move] <;> omega
  rw [← hcard]
  simp [pow_two]

def earlierDirections : Finset LatticePoint := {(-1,0), (0,-1), (1,-1)}

def scanRank {n : ℕ} (a : Box n) : ℤ := (n : ℤ) * (position a).2 + (position a).1

theorem adjacent_earlier_iff {n : ℕ} (hn : 2 ≤ n) (a b : Box n) :
    ((triangularBox n).Adj a b ∧ scanRank b < scanRank a) ↔
      displacement a b ∈ earlierDirections := by
  have hr : scanRank b - scanRank a =
      (n : ℤ) * (displacement a b).2 + (displacement a b).1 := by
    simp [scanRank, displacement, mul_sub]
    ring
  change (displacement a b ∈ directions ∧ scanRank b < scanRank a) ↔ _
  rw [← sub_neg, hr]
  simp only [directions, earlierDirections, mem_insert, mem_singleton]
  constructor
  · rintro ⟨h, hlt⟩
    rcases h with h | h | h | h | h | h
    all_goals rw [h] at hlt ⊢
    all_goals first | decide | (simp at hlt <;> omega)
  · intro h
    rcases h with h | h | h <;> rw [h] <;> constructor
    all_goals first | decide | (simp <;> omega)

def wedgeEnds : Finset LatticePoint := {(-1,0), (1,-1)}

def wedge : Finset LatticePoint := insert 0 wedgeEnds

def wedgeBoundary : Finset LatticePoint :=
  (wedge.biUnion (fun a => directions.image (a + ·))) \ wedge

theorem wedgeBoundary_list : wedgeBoundary =
    {(-2,0), (-2,1), (-1,-1), (-1,1), (0,-1), (0,1), (1,-2), (1,0), (2,-2), (2,-1)} := by
  decide

theorem wedgeBoundary_card : wedgeBoundary.card = 10 := by decide

def shift {n : ℕ} (a : Box n) (d : LatticePoint) (h : Fits a d) : Box n :=
  (exists_displacement a d h).choose

@[simp] theorem displacement_shift {n : ℕ} (a : Box n) (d : LatticePoint) (h : Fits a d) :
    displacement a (shift a d h) = d := (exists_displacement a d h).choose_spec

def wedgeOccurs {n : ℕ} {K : Type*} (color : Box n → K) (a : Box n) : Prop :=
  (∀ b ∈ translated a wedgeEnds, color b = color a) ∧
  (∀ b ∈ translated a wedgeBoundary, color b ≠ color a)

theorem wedge_isolated {n : ℕ} {K : Type*} {color : Box n → K} {v : Box n}
    (event : wedgeOccurs color v) {a b : Box n}
    (ha : displacement v a ∈ wedge)
    (hab : (monochromatic (triangularBox n) color).Adj a b) : displacement v b ∈ wedge := by
  by_contra hb
  have hcolor : color a = color v := by
    rcases mem_insert.mp ha with h | h
    · have hva : a = v := displacement_injective v (h.trans (displacement_self v).symm)
      rw [hva]
    · exact event.1 a ((mem_translated _ _ _).2 h)
  have hboundary : displacement v b ∈ wedgeBoundary := by
    refine mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨displacement v a, ha, ?_⟩, hb⟩
    exact mem_image.mpr ⟨displacement a b, hab.1, displacement_add _ _ _⟩
  exact event.2 b ((mem_translated _ _ _).2 hboundary) (hab.2.symm.trans hcolor)

theorem wedge_reachable_inside {n : ℕ} {K : Type*} {color : Box n → K} {v b : Box n}
    (event : wedgeOccurs color v)
    (h : (monochromatic (triangularBox n) color).Reachable v b) : displacement v b ∈ wedge := by
  have stay {a b' : Box n} (path : (monochromatic (triangularBox n) color).Walk a b') :
      displacement v a ∈ wedge → displacement v b' ∈ wedge := by
    induction path with
    | nil => exact id
    | cons adj _ ih => exact fun h => ih (wedge_isolated event h adj)
  obtain ⟨path⟩ := h
  exact stay path (by simp [wedge])

theorem wedge_end_candidates {n : ℕ} (hn : 2 ≤ n) {K : Type*} {color : Box n → K} {v a : Box n}
    (event : wedgeOccurs color v) (ha : displacement v a ∈ wedgeEnds) :
    firstCandidate (monochromatic (triangularBox n) color) scanRank a := by
  intro b earlier hadj
  have hinside := wedge_isolated event (mem_insert_of_mem ha) hadj
  rcases mem_insert.mp hinside with hb | hb
  · have hvc : b = v := displacement_injective v (hb.trans (displacement_self v).symm)
    subst b
    have hprior : displacement v a ∈ earlierDirections := by
      simp only [wedgeEnds, mem_insert, mem_singleton] at ha
      rcases ha with h | h <;> rw [h] <;> decide
    exact (not_lt_of_ge ((adjacent_earlier_iff hn v a).mpr hprior).2.le) earlier
  · have hdiff : displacement a b = displacement v b - displacement v a := by
      rw [← displacement_add v a b, add_sub_cancel_left]
    have htri : displacement a b ∈ directions := hadj.1
    rw [hdiff] at htri
    simp only [wedgeEnds, mem_insert, mem_singleton] at ha hb
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb] at htri
    all_goals exact (by decide : _ ∉ directions) htri

theorem wedge_center_not_candidate {n : ℕ} {K : Type*} {color : Box (n + 4) → K} {v : Box (n + 4)}
    (hv : interior v) (event : wedgeOccurs color v) :
    ¬ firstCandidate (monochromatic (triangularBox (n + 4)) color) scanRank v := by
  let a := shift v (-1,0) (fits_of_interior v hv _ (by decide) (by decide))
  have ha : displacement v a = (-1,0) := displacement_shift ..
  have hprior : displacement v a ∈ earlierDirections := by rw [ha]; decide
  obtain ⟨hG, hearlier⟩ := (adjacent_earlier_iff (by omega) v a).mpr hprior
  intro hc
  apply hc a hearlier
  exact ⟨hG, (event.1 a (by rw [mem_translated, ha]; decide)).symm⟩

theorem grid_scan_deficit {n : ℕ} {K : Type*} (color : Box (n + 4) → K) :
    Nat.card (monochromatic (triangularBox (n + 4)) color).ConnectedComponent +
        Nat.card {v : Box (n + 4) // interior v ∧ wedgeOccurs color v} ≤
      Nat.card {v : Box (n + 4) //
        firstCandidate (monochromatic (triangularBox (n + 4)) color) scanRank v} := by
  let I := {v : Box (n + 4) // interior v ∧ wedgeOccurs color v}
  let G := monochromatic (triangularBox (n + 4)) color
  let l (v : I) := shift v.val (-1,0) (fits_of_interior v.val v.property.1 _ (by decide) (by decide))
  let r (v : I) := shift v.val (1,-1) (fits_of_interior v.val v.property.1 _ (by decide) (by decide))
  have hl (v : I) : displacement v.val (l v) = (-1,0) := displacement_shift ..
  have hr (v : I) : displacement v.val (r v) = (1,-1) := displacement_shift ..
  have hle (v : I) : displacement v.val (l v) ∈ wedgeEnds := by rw [hl]; decide
  have hre (v : I) : displacement v.val (r v) ∈ wedgeEnds := by rw [hr]; decide
  have neighbor (v : I) (a : Box (n + 4)) (ha : displacement v.val a ∈ wedgeEnds) :
      G.Adj v.val a := by
    refine ⟨?_, (v.property.2.1 a ((mem_translated _ _ _).mpr ha)).symm⟩
    change displacement v.val a ∈ directions
    simp only [wedgeEnds, mem_insert, mem_singleton] at ha
    rcases ha with h | h <;> rw [h] <;> decide
  refine componentCount_add_extra_le G scanRank Subtype.val l r ?_ ?_ ?_ ?_ ?_ ?_
  · exact fun v => wedge_end_candidates (by omega) v.property.2 (hle v)
  · exact fun v => wedge_end_candidates (by omega) v.property.2 (hre v)
  · intro v e
    have h := hl v
    rw [e, hr] at h
    exact (by decide : ((1,-1) : LatticePoint) ≠ (-1,0)) h
  · exact fun v => (neighbor v (l v) (hle v)).reachable.symm
  · exact fun v => (neighbor v (r v) (hre v)).reachable.symm
  · intro v w e
    have hw := wedge_reachable_inside v.property.2 (ConnectedComponent.exact e)
    rcases mem_insert.mp hw with hw | hw
    · exact Subtype.ext ((displacement_injective v.val (hw.trans (displacement_self v.val).symm)).symm)
    · exact (wedge_center_not_candidate w.property.1 w.property.2
        (wedge_end_candidates (by omega) v.property.2 hw)).elim

end Grid

section BoxExpectations

open Finset Fintype

open Classical in

def indicator (P : Prop) : ℚ := if P then 1 else 0

theorem expect_mono {Ω : Type*} [Fintype Ω] {f g : Ω → ℚ} (h : ∀ c, f c ≤ g c) :
    (𝔼 c, f c) ≤ 𝔼 c, g c := by
  simp only [Fintype.expect_eq_sum_div_card]
  exact div_le_div_of_nonneg_right (sum_le_sum (fun c _ => h c)) (by positivity)

theorem expect_mono_count {Ω V : Type*} [Fintype Ω] [Fintype V] (P : Ω → V → Prop) :
    (𝔼 c, (Nat.card {v : V // P c v} : ℚ)) = ∑ v, 𝔼 c, indicator (P c v) := by
  classical
  rw [← Finset.expect_sum_comm]
  apply Finset.expect_congr rfl
  intro c _
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.natCast_card_filter]
  rfl

theorem candidate_iff {n : ℕ} (hn : 2 ≤ n) {K : Type*} (color : Box n → K) (v : Box n) :
    firstCandidate (monochromatic (triangularBox n) color) scanRank v ↔
      ∀ a ∈ translated v earlierDirections, color a ≠ color v := by
  constructor
  · intro h a ha hc
    obtain ⟨hG, he⟩ := (adjacent_earlier_iff hn v a).mpr ((mem_translated _ _ _).mp ha)
    exact h a he ⟨hG, hc.symm⟩
  · intro h a he hadj
    exact h a ((mem_translated _ _ _).mpr ((adjacent_earlier_iff hn _ _).mp ⟨hadj.1, he⟩))
      hadj.2.symm

def scanProbability : ℚ := (2 / 3) ^ 3
def wedgeProbability : ℚ := (1 / 3) ^ 2 * (2 / 3) ^ 10

theorem expect_candidate {n : ℕ} (v : Box (n + 4)) (hv : interior v) :
    (𝔼 c : Box (n + 4) → ZMod 3,
      indicator (firstCandidate (monochromatic (triangularBox (n + 4)) c) scanRank v)) =
      scanProbability := by
  classical
  let b := translated v earlierDirections
  have h₀ : v ∉ b := by
    simp only [b, mem_translated, displacement_self]
    decide
  have h₃ : b.card = 3 := by
    rw [card_translated]
    · decide
    · intro d hd
      apply fits_of_interior v hv
      all_goals
        simp only [earlierDirections, mem_insert, mem_singleton] at hd
        rcases hd with h | h | h <;> rw [h] <;> decide
  have h := expect_relative_pattern (K := ZMod 3) v ∅ b (notMem_empty _) h₀ (disjoint_empty_left _)
  calc
    _ = 𝔼 c : Box (n + 4) → ZMod 3, if (∀ a ∈ (∅ : Finset (Box (n + 4))), c a = c v) ∧
        (∀ a ∈ b, c a ≠ c v) then (1 : ℚ) else 0 := by
      apply Finset.expect_congr rfl
      intro c _
      unfold indicator
      apply if_congr _ rfl rfl
      simpa [b] using (candidate_iff (by omega) c v)
    _ = scanProbability := by
      rw [h, h₃]
      norm_num [scanProbability, ZMod.card]

theorem expect_wedge {n : ℕ} (v : Box (n + 4)) (hv : interior v) :
    (𝔼 c : Box (n + 4) → ZMod 3, indicator (wedgeOccurs c v)) = wedgeProbability := by
  classical
  let a := translated v wedgeEnds
  let b := translated v wedgeBoundary
  have ha : v ∉ a := by
    simp only [a, mem_translated, displacement_self]
    decide
  have hb : v ∉ b := by
    simp only [b, mem_translated, displacement_self]
    decide
  have hd : Disjoint a b := by
    refine Finset.disjoint_left.mpr fun x hx hy => ?_
    have hoff : Disjoint wedgeEnds wedgeBoundary := by decide
    exact (Finset.disjoint_left.mp hoff) ((mem_translated _ _ _).mp hx) ((mem_translated _ _ _).mp hy)
  have h₂ : a.card = 2 := by
    rw [card_translated]
    · decide
    · intro d h
      apply fits_of_interior v hv
      all_goals
        simp only [wedgeEnds, mem_insert, mem_singleton] at h
        rcases h with h | h <;> rw [h] <;> decide
  have h₁₀ : b.card = 10 := by
    rw [card_translated]
    · exact wedgeBoundary_card
    · intro d h
      apply fits_of_interior v hv
      all_goals
        rw [wedgeBoundary_list] at h
        simp only [mem_insert, mem_singleton] at h
        rcases h with h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> decide
  have h := expect_relative_pattern (K := ZMod 3) v a b ha hb hd
  calc
    _ = 𝔼 c : Box (n + 4) → ZMod 3, if (∀ w ∈ a, c w = c v) ∧
          (∀ w ∈ b, c w ≠ c v) then (1 : ℚ) else 0 := by
      apply Finset.expect_congr rfl
      intro c _
      simp [indicator, wedgeOccurs, a, b]
    _ = wedgeProbability := by
      rw [h, h₂, h₁₀]
      norm_num [wedgeProbability, ZMod.card]

def baseCount (n : ℕ) : ℚ :=
  𝔼 c : Box (n + 4) → ZMod 3,
    (Nat.card (monochromatic (triangularBox (n + 4)) c).ConnectedComponent : ℚ)

theorem baseCount_bound (n : ℕ) : baseCount n ≤
    (n : ℚ) ^ 2 * (scanProbability - wedgeProbability) + ((n : ℚ) + 4) ^ 2 - (n : ℚ) ^ 2 := by
  classical
  let C := ZMod 3
  let I := (univ : Finset (Box (n + 4))).filter (interior (n := n))
  let b : (Box (n + 4) → C) → Box (n + 4) → Prop := fun color v => interior v ∧ wedgeOccurs color v
  let z : (Box (n + 4) → C) → Box (n + 4) → Prop := fun color v =>
    firstCandidate (monochromatic (triangularBox (n + 4)) color) scanRank v
  have hb : (𝔼 c, (Nat.card {v // b c v} : ℚ)) = (n : ℚ) ^ 2 * wedgeProbability := by
    rw [expect_mono_count]
    have h (v : Box (n + 4)) : (𝔼 c, indicator (b c v)) =
        if v ∈ I then wedgeProbability else 0 := by
      by_cases hv : interior v
      · simpa [b, I, hv] using (expect_wedge v hv)
      · simp [b, I, hv, indicator]
    simp only [h, Fintype.sum_ite_mem, sum_const, nsmul_eq_mul]
    simp [I, card_interior]
  have hz : (𝔼 c, (Nat.card {v // z c v} : ℚ)) ≤
      (n : ℚ) ^ 2 * scanProbability + (((n : ℚ) + 4) ^ 2 - (n : ℚ) ^ 2) := by
    rw [expect_mono_count]
    calc
      _ ≤ ∑ v, if v ∈ I then scanProbability else 1 := by
        apply sum_le_sum
        intro v _
        by_cases hv : interior v
        · simpa [z, I, hv] using (expect_candidate v hv).le
        · have h := expect_mono (f := fun c => indicator (z c v)) (g := fun _ => (1 : ℚ))
              (by intro c; unfold indicator; split_ifs <;> norm_num)
          simpa [I, hv] using h
      _ = _ := by
        rw [sum_ite, sum_const, sum_const]
        simp only [nsmul_eq_mul, mul_one]
        have he : (univ.filter (· ∈ I)).card = n ^ 2 := by simpa [I] using card_interior n
        have hc : (univ : Finset (Box (n + 4))).card = (n + 4) ^ 2 := by simp [pow_two]
        have he' : (univ.filter (· ∉ I)).card = (n + 4) ^ 2 - n ^ 2 := by
          have hf : univ.filter (· ∉ I) = univ \ I := by ext v; simp
          rw [hf, card_sdiff_of_subset (subset_univ I), hc, show I.card = n ^ 2 from card_interior n]
        have hle : n ^ 2 ≤ (n + 4) ^ 2 := Nat.pow_le_pow_left (by omega) _
        rw [he, he', Nat.cast_sub hle]
        push_cast
        rfl
  have h := expect_mono (f := fun c : Box (n + 4) → C =>
      (Nat.card (monochromatic (triangularBox (n + 4)) c).ConnectedComponent : ℚ) +
        (Nat.card {v // b c v} : ℚ))
      (g := fun c => (Nat.card {v // z c v} : ℚ)) (by
        intro c
        exact_mod_cast grid_scan_deficit c)
  rw [expect_add_distrib, ← baseCount, hb] at h
  linarith

theorem isolated_count_le {V : Type*} [Finite V] (G : SimpleGraph V) :
    Nat.card {v : V // ∀ w, ¬ G.Adj v w} ≤ Nat.card G.ConnectedComponent := by
  refine Nat.card_le_card_of_injective (fun v => G.connectedComponentMk v.val) ?_
  rintro ⟨a, ha⟩ ⟨b, _⟩ h
  apply Subtype.ext
  change G.connectedComponentMk a = G.connectedComponentMk b at h
  obtain ⟨w⟩ := ConnectedComponent.exact h
  cases w with
  | nil => rfl
  | cons adj _ => exact (ha _ adj).elim

theorem expect_isolatedVertex_lower {n : ℕ} (v : Box n) :
    ((2 : ℚ) / 3)^6 ≤ 𝔼 c : Box n → ZMod 3,
      indicator (∀ w, ¬ (monochromatic (triangularBox n) c).Adj v w) := by
  classical
  let b := translated v directions
  have h₀ : v ∉ b := by
    simp only [b, mem_translated, displacement_self]
    decide
  have hn : b.card ≤ 6 := by
    have hs : b.image (displacement v) ⊆ directions := by
      intro d hd
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hd
      exact (mem_translated _ _ _).mp hw
    have hc : directions.card = 6 := by decide
    simpa [card_image_of_injective _ (displacement_injective v), hc] using card_le_card hs
  have h := expect_relative_pattern (K := ZMod 3) v ∅ b (notMem_empty _) h₀ (disjoint_empty_left _)
  have he : (𝔼 c : Box n → ZMod 3,
      indicator (∀ w, ¬ (monochromatic (triangularBox n) c).Adj v w)) = ((2 : ℚ) / 3) ^ b.card := by
    calc
      _ = 𝔼 c : Box n → ZMod 3, if (∀ a ∈ (∅ : Finset (Box n)), c a = c v) ∧
          (∀ a ∈ b, c a ≠ c v) then (1 : ℚ) else 0 := by
        apply Finset.expect_congr rfl
        intro c _
        have hf : (∀ w, ¬ (monochromatic (triangularBox n) c).Adj v w) ↔
            (∀ a ∈ (∅ : Finset (Box n)), c a = c v) ∧ (∀ a ∈ b, c a ≠ c v) := by
          simp [b, monochromatic, triangularBox, not_and, eq_comm]
        by_cases hlocal : ∀ w, ¬ (monochromatic (triangularBox n) c).Adj v w
        · rw [indicator, if_pos hlocal, if_pos (hf.mp hlocal)]
        · rw [indicator, if_neg hlocal, if_neg (fun h => hlocal (hf.mpr h))]
      _ = _ := by rw [h]; norm_num [ZMod.card]
  rw [he]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hn

theorem baseCount_lower (n : ℕ) : ((n : ℚ) + 4)^2 * ((2 : ℚ)/3)^6 ≤ baseCount n := by
  let isolated (c : Box (n + 4) → ZMod 3) (v : Box (n + 4)) : Prop :=
    ∀ w, ¬ (monochromatic (triangularBox (n + 4)) c).Adj v w
  have h := expect_mono (f := fun c => (Nat.card {v // isolated c v} : ℚ))
    (g := fun c => (Nat.card (monochromatic (triangularBox (n + 4)) c).ConnectedComponent : ℚ))
    (by intro c; exact_mod_cast isolated_count_le (monochromatic (triangularBox (n + 4)) c))
  rw [expect_mono_count, ← baseCount] at h
  refine le_trans ?_ h
  have hs := sum_le_sum (s := (univ : Finset (Box (n + 4))))
    (fun v _ => expect_isolatedVertex_lower v : ∀ v ∈ _, _)
  simpa [isolated, pow_two, nsmul_eq_mul] using hs

end BoxExpectations

section Truncation

open Finset Fintype

abbrev Face (n : ℕ) := Box (n + 3) × Bool

def cornerOffset (i : Bool × Bool) : LatticePoint :=
  (if i.1 then 1 else 0, if i.2 then 1 else 0)

def corner {n : ℕ} (a : Box (n + 3)) (i : Bool × Bool) : Box (n + 4) :=
  (if i.1 then a.1.succ else a.1.castSucc, if i.2 then a.2.succ else a.2.castSucc)

theorem position_corner {n : ℕ} (a : Box (n + 3)) (i : Bool × Bool) :
    position (corner a i) = position a + cornerOffset i := by
  rcases i with ⟨x, y⟩
  cases x <;> cases y <;> simp [corner, position, cornerOffset]

theorem cornerOffset_injective : Function.Injective cornerOffset := by decide

theorem corner_injective {n : ℕ} (a : Box (n + 3)) : Function.Injective (corner a) := by
  intro i j h
  apply cornerOffset_injective
  have hpos := congrArg position h
  simpa only [position_corner, add_right_inj] using hpos

def faceCorners : Bool → Finset (Bool × Bool)
  | false => {(false,false), (true,false), (false,true)}
  | true => {(true,false), (false,true), (true,true)}

theorem faceCorners_card (b : Bool) : (faceCorners b).card = 3 := by cases b <;> decide

theorem faceCorners_clique :
    ∀ (t : Bool) (i j : Bool × Bool), i ∈ faceCorners t → j ∈ faceCorners t → i ≠ j →
      cornerOffset j - cornerOffset i ∈ directions := by decide

def faceTiles {n : ℕ} (f : Face n) : Finset (Box (n + 4)) :=
  (faceCorners f.2).image (corner f.1)

theorem faceTiles_card {n : ℕ} (f : Face n) : (faceTiles f).card = 3 := by
  rw [faceTiles, card_image_of_injective _ (corner_injective _), faceCorners_card]

theorem faceTiles_clique {n : ℕ} (f : Face n) {a b : Box (n + 4)}
    (ha : a ∈ faceTiles f) (hb : b ∈ faceTiles f) (hn : a ≠ b) :
    (triangularBox (n + 4)).Adj a b := by
  obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hb
  change position (corner f.1 j) - position (corner f.1 i) ∈ directions
  rw [position_corner, position_corner, add_sub_add_left_eq_sub]
  exact faceCorners_clique f.2 i j hi hj (fun h => hn (congrArg (corner f.1) h))

def truncatedBox (n : ℕ) : SimpleGraph (Box (n + 4) ⊕ Face n) :=
  addVertices (triangularBox (n + 4)) (fun f a => a ∈ faceTiles f)

def isolatedFace {n : ℕ} {K : Type*} (c : Box (n + 4) ⊕ Face n → K) (f : Face n) : Prop :=
  ∀ a ∈ faceTiles f, c (.inl a) ≠ c (.inr f)

theorem truncated_count {n : ℕ} {K : Type*} (c : Box (n + 4) ⊕ Face n → K) :
    Nat.card (monochromatic (truncatedBox n) c).ConnectedComponent =
      Nat.card (monochromatic (triangularBox (n + 4)) (c ∘ Sum.inl)).ConnectedComponent +
      Nat.card {f : Face n // isolatedFace c f} := by
  let base := monochromatic (triangularBox (n + 4)) (c ∘ Sum.inl)
  let adj (f : Face n) (a : Box (n + 4)) := a ∈ faceTiles f ∧ c (.inl a) = c (.inr f)
  have hG : monochromatic (truncatedBox n) c = addVertices base adj := by
    ext a b
    rcases a with a | a <;> rcases b with b | b
    · rfl
    · rfl
    · change (_ ∧ c (.inr a) = c (.inl b)) ↔ (_ ∧ c (.inl b) = c (.inr a))
      rw [eq_comm (a := c (.inr a))]
      rfl
    · simp [monochromatic, truncatedBox, addVertices]
  have hcl (i a b) (ha : adj i a) (hb : adj i b) (he : a ≠ b) : base.Adj a b :=
    ⟨faceTiles_clique i ha.1 hb.1 he, ha.2.trans hb.2.symm⟩
  have hi : {i : Face n // ¬ ∃ a, adj i a} = {i : Face n // isolatedFace c i} := by
    congr 1
    funext i
    simp [adj, isolatedFace, not_exists, not_and]
  rw [hG, componentCount_addVertices base adj hcl, hi]

theorem expect_isolatedFace {n : ℕ} (f : Face n) :
    (𝔼 c : Box (n + 4) ⊕ Face n → ZMod 3, indicator (isolatedFace c f)) = scanProbability := by
  classical
  let b : Finset (Box (n + 4) ⊕ Face n) := (faceTiles f).image Sum.inl
  have h₀ : Sum.inr f ∉ b := by simp [b]
  have h₃ : b.card = 3 := by
    change ((faceTiles f).image (Sum.inl : Box (n + 4) → Box (n + 4) ⊕ Face n)).card = 3
    rw [card_image_of_injective _ Sum.inl_injective, faceTiles_card]
  have h := expect_relative_pattern (K := ZMod 3) (.inr f) ∅ b (notMem_empty _) h₀
    (disjoint_empty_left _)
  calc
    _ = 𝔼 c : Box (n + 4) ⊕ Face n → ZMod 3,
        if (∀ a ∈ (∅ : Finset (Box (n + 4) ⊕ Face n)), c a = c (.inr f)) ∧
          (∀ a ∈ b, c a ≠ c (.inr f)) then (1 : ℚ) else 0 := by
      apply Finset.expect_congr rfl
      intro c _
      unfold indicator
      apply if_congr _ rfl rfl
      have hnone : ∀ a ∈ (∅ : Finset (Box (n + 4) ⊕ Face n)), c a = c (.inr f) := by simp
      rw [and_iff_right hnone]
      constructor
      · intro h a ha
        obtain ⟨tile, ht, rfl⟩ := mem_image.mp ha
        exact h tile ht
      · intro h a ha
        exact h (.inl a) (mem_image_of_mem _ ha)
    _ = scanProbability := by
      rw [h, h₃]
      norm_num [scanProbability, ZMod.card]

def truncatedCount (n : ℕ) : ℚ :=
  𝔼 c : Box (n + 4) ⊕ Face n → ZMod 3,
    (Nat.card (monochromatic (truncatedBox n) c).ConnectedComponent : ℚ)

theorem truncatedCount_exact (n : ℕ) : truncatedCount n =
    baseCount n + 2 * ((n : ℚ) + 3) ^ 2 * scanProbability := by
  have h (c : Box (n + 4) ⊕ Face n → ZMod 3) := truncated_count c
  have hr := expect_restrict_sum (V := Box (n + 4)) (W := Face n) (K := ZMod 3)
    (fun c => (Nat.card (monochromatic (triangularBox (n + 4)) c).ConnectedComponent : ℚ))
  unfold truncatedCount
  simp_rw [h, Nat.cast_add, expect_add_distrib]
  rw [hr, ← baseCount, expect_mono_count]
  simp only [expect_isolatedFace, sum_const, card_univ, nsmul_eq_mul, Fintype.card_prod,
    Fintype.card_bool, Fintype.card_fin, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
  ring

def baseDensity (n : ℕ) : ℚ := baseCount n / ((n : ℚ) + 4)^2
def truncatedDensity (n : ℕ) : ℚ := truncatedCount n / (((n : ℚ) + 4)^2 + 2 * ((n : ℚ) + 3)^2)

theorem density_deficit (n : ℕ) : scanProbability - baseDensity n ≥
    ((n : ℚ) ^ 2 * wedgeProbability - (8 * n + 16) * (1 - scanProbability)) /
      ((n : ℚ) + 4) ^ 2 := by
  have hd : 0 < ((n : ℚ) + 4) ^ 2 := by positivity
  have h := baseCount_bound n
  change _ / _ ≤ scanProbability - baseCount n / _
  calc
    _ ≤ (scanProbability * ((n : ℚ) + 4)^2 - baseCount n) / ((n : ℚ) + 4)^2 := by
      apply div_le_div_of_nonneg_right _ hd.le
      have hnum : (n : ℚ)^2 * wedgeProbability - (8 * n + 16) * (1 - scanProbability) =
          scanProbability * ((n : ℚ) + 4)^2 -
            ((n : ℚ)^2 * (scanProbability - wedgeProbability) + ((n : ℚ) + 4)^2 - (n : ℚ)^2) := by
        ring
      rw [hnum]
      exact sub_le_sub_left h _
    _ = _ := by field_simp [hd.ne']

theorem density_gap_exact (n : ℕ) : truncatedDensity n - baseDensity n =
    (2 * ((n : ℚ) + 3)^2) / (((n : ℚ) + 4)^2 + 2 * ((n : ℚ) + 3)^2) *
      (scanProbability - baseDensity n) := by
  unfold truncatedDensity baseDensity
  rw [truncatedCount_exact]
  have h₁ : ((n : ℚ) + 4)^2 ≠ 0 := by positivity
  have h₂ : ((n : ℚ) + 4)^2 + 2 * ((n : ℚ) + 3)^2 ≠ 0 := by positivity
  field_simp [h₁, h₂]
  ring

theorem density_gap_of_large_box (n : ℕ) (hn : 10000 ≤ n) :
    (1 : ℚ) / 2000 ≤ truncatedDensity n - baseDensity n := by
  have dpos : 0 < ((n : ℚ) + 4)^2 + 2 * ((n : ℚ) + 3)^2 := by positivity
  have hw : (1 : ℚ) / 2 ≤
      (2 * ((n : ℚ) + 3)^2) / (((n : ℚ) + 4)^2 + 2 * ((n : ℚ) + 3)^2) := by
    rw [le_div_iff₀ dpos]
    nlinarith [show (0 : ℚ) ≤ n by positivity, sq_nonneg (n : ℚ)]
  have hs : (1 : ℚ) / 1000 ≤ scanProbability - baseDensity n := by
    refine le_trans ?_ (density_deficit n)
    rw [le_div_iff₀ (by positivity)]
    have hx : (10000 : ℚ) ≤ n := by exact_mod_cast hn
    have hn₀ : (0 : ℚ) ≤ n := by positivity
    have hmul := mul_nonneg (sub_nonneg.mpr hx) hn₀
    have hsq : (10000 : ℚ) * n ≤ (n : ℚ)^2 := by linarith only [hmul]
    norm_num [wedgeProbability, scanProbability]
    linarith only [hsq, hx]
  rw [density_gap_exact]
  calc
    (1 : ℚ) / 2000 = (1 / 2) * (1 / 1000) := by norm_num
    _ ≤ _ := mul_le_mul hw hs (by norm_num) (by positivity)

theorem reciprocal_density_gap_of_large_box (n : ℕ) (hn : 10000 ≤ n) :
    (1 : ℚ) / 2000 ≤ (baseDensity n)⁻¹ - (truncatedDensity n)⁻¹ := by
  have hd : 0 < ((n : ℚ) + 4)^2 := by positivity
  have hbasePos : 0 < baseDensity n := by
    unfold baseDensity
    exact div_pos (lt_of_lt_of_le (by positivity) (baseCount_lower n)) hd
  have count_le (G : SimpleGraph (Box (n + 4))) :
      Nat.card G.ConnectedComponent ≤ Nat.card (Box (n + 4)) :=
    Nat.card_le_card_of_surjective G.connectedComponentMk (fun c => c.ind (fun v => ⟨v, rfl⟩))
  have hbaseLe : baseDensity n ≤ 1 := by
    unfold baseDensity
    apply (div_le_iff₀ hd).2
    have h := expect_mono
      (f := fun c : Box (n + 4) → ZMod 3 =>
        (Nat.card (monochromatic (triangularBox (n + 4)) c).ConnectedComponent : ℚ))
      (g := fun _ => (Nat.card (Box (n + 4)) : ℚ)) (by
        intro c
        exact_mod_cast count_le (monochromatic (triangularBox (n + 4)) c))
    simpa [baseCount, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin, pow_two] using h
  have hcutLe : truncatedDensity n ≤ 1 := by
    unfold truncatedDensity
    have hden : 0 < ((n : ℚ) + 4)^2 + 2 * ((n : ℚ) + 3)^2 := by positivity
    apply (div_le_iff₀ hden).2
    rw [one_mul, truncatedCount_exact]
    have hbc := (div_le_iff₀ hd).1 hbaseLe
    have hsc : scanProbability ≤ 1 := by norm_num [scanProbability]
    linarith [mul_le_mul_of_nonneg_left hsc (show 0 ≤ 2 * ((n : ℚ) + 3)^2 by positivity)]
  have hg := density_gap_of_large_box n hn
  have hcutPos : 0 < truncatedDensity n := by linarith
  have hp : 0 < baseDensity n * truncatedDensity n := mul_pos hbasePos hcutPos
  have hprod := mul_le_mul hbaseLe hcutLe hcutPos.le (show (0 : ℚ) ≤ 1 by norm_num)
  have heq : (baseDensity n)⁻¹ - (truncatedDensity n)⁻¹ =
      (truncatedDensity n - baseDensity n) / (baseDensity n * truncatedDensity n) := by
    field_simp [hbasePos.ne', hcutPos.ne']
  rw [heq, le_div_iff₀ hp]
  have hscaled : (1 : ℚ) / 2000 * (baseDensity n * truncatedDensity n) ≤ 1 / 2000 := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hprod (show (0 : ℚ) ≤ 1 / 2000 by norm_num)
  exact hscaled.trans hg

end Truncation

section BoxPartition

open Finset Fintype

private def blockCoordinate {m n : ℕ} (i : Fin (n / m)) (a : Fin m) : Fin n :=
  ⟨i.val * m + a.val, by
    calc
      i.val * m + a.val < (i.val + 1) * m := by rw [Nat.add_mul, one_mul]; omega
      _ ≤ (n / m) * m := Nat.mul_le_mul_right m (Nat.succ_le_of_lt i.isLt)
      _ ≤ n := Nat.div_mul_le_self _ _⟩

private def blockEmbedding {m n : ℕ} (i : Box (n / m)) : Box m ↪ Box n where
  toFun a := (blockCoordinate i.1 a.1, blockCoordinate i.2 a.2)
  inj' := by
    intro a b h
    have hx := congrArg (fun v : Box n => v.1.val) h
    have hy := congrArg (fun v : Box n => v.2.val) h
    apply Prod.ext <;> apply Fin.ext
    · change i.1.val * m + a.1.val = i.1.val * m + b.1.val at hx
      omega
    · change i.2.val * m + a.2.val = i.2.val * m + b.2.val at hy
      omega

private theorem block_displacement {m n : ℕ} (i : Box (n / m)) (a b : Box m) :
    displacement (blockEmbedding i a) (blockEmbedding i b) = displacement a b := by
  ext <;> simp [displacement, position, blockEmbedding, blockCoordinate, Nat.cast_add]

private def inFullBlock {n : ℕ} (m : ℕ) (v : Box n) : Prop :=
  v.1.val < (n / m) * m ∧ v.2.val < (n / m) * m

private theorem block_cover {m n : ℕ} (hm : 0 < m) (v : Box n) (hv : inFullBlock m v) :
    ∃ (i : Box (n / m)) (a : Box m), blockEmbedding i a = v := by
  refine ⟨(⟨v.1.val / m, (Nat.div_lt_iff_lt_mul hm).2 hv.1⟩,
           ⟨v.2.val / m, (Nat.div_lt_iff_lt_mul hm).2 hv.2⟩),
          (⟨v.1.val % m, Nat.mod_lt _ hm⟩, ⟨v.2.val % m, Nat.mod_lt _ hm⟩), ?_⟩
  apply Prod.ext <;> apply Fin.ext
  · change v.1.val / m * m + v.1.val % m = v.1.val
    rw [Nat.mul_comm (v.1.val / m), Nat.div_add_mod]
  · change v.2.val / m * m + v.2.val % m = v.2.val
    rw [Nat.mul_comm (v.2.val / m), Nat.div_add_mod]

private theorem card_uncovered (m n : ℕ) :
    Nat.card {v : Box n // ¬ inFullBlock m v} = n^2 - ((n / m) * m)^2 := by
  classical
  let w := (n / m) * m
  let equiv : {v : Box n // inFullBlock m v} ≃ Box w :=
    { toFun := fun v => (⟨v.val.1.val, v.property.1⟩, ⟨v.val.2.val, v.property.2⟩)
      invFun := fun a => ⟨(⟨a.1.val, a.1.isLt.trans_le (Nat.div_mul_le_self _ _)⟩,
                           ⟨a.2.val, a.2.isLt.trans_le (Nat.div_mul_le_self _ _)⟩), a.1.isLt, a.2.isLt⟩
      left_inv := by rintro ⟨⟨_, _⟩, _⟩; rfl
      right_inv := by rintro ⟨_, _⟩; rfl }
  have h : Fintype.card {v : Box n // inFullBlock m v} = w^2 := by
    rw [Fintype.card_congr equiv]
    simp [pow_two]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, h]
  simp [pow_two, w]

private theorem baseCount_partition (l n : ℕ) :
    baseCount n ≤ (((n + 4) / (l + 4) : ℕ) : ℚ)^2 * baseCount l +
      ((n : ℚ) + 4)^2 - (((((n + 4) / (l + 4)) * (l + 4)) : ℕ) : ℚ)^2 := by
  classical
  let m := l + 4
  let N := n + 4
  let B := Box (N / m)
  let leftover := {v : Box N // ¬ inFullBlock m v}
  let whole (c : Box N → ZMod 3) := monochromatic (triangularBox N) c
  let block (c : Box N → ZMod 3) (i : B) :=
    monochromatic (triangularBox m) (c ∘ blockEmbedding i)
  have h (c : Box N → ZMod 3) : Nat.card (whole c).ConnectedComponent ≤
      (∑ i, Nat.card (block c i).ConnectedComponent) + Nat.card leftover := by
    let φ (i : B) : block c i →g whole c := ⟨blockEmbedding i, by
      intro a b hab
      exact ⟨by change displacement (blockEmbedding i a) (blockEmbedding i b) ∈ directions
                rw [block_displacement]
                exact hab.1, hab.2⟩⟩
    exact componentCount_cover (whole c) (block c) φ (fun v => ¬ inFullBlock m v)
      (fun v hv => block_cover (by dsimp [m]; omega) v (not_not.mp hv))
  have he := expect_mono (f := fun c => (Nat.card (whole c).ConnectedComponent : ℚ))
    (g := fun c => (∑ i, (Nat.card (block c i).ConnectedComponent : ℚ)) + (Nat.card leftover : ℚ))
    (by intro c; exact_mod_cast h c)
  rw [expect_add_distrib, Finset.expect_sum_comm, Fintype.expect_const] at he
  have hblock (i : B) : (𝔼 c, (Nat.card (block c i).ConnectedComponent : ℚ)) = baseCount l := by
    simpa only [block, baseCount] using (expect_restrict_embedding (blockEmbedding i)
      (fun c : Box m → ZMod 3 => (Nat.card (monochromatic (triangularBox m) c).ConnectedComponent : ℚ)))
  have hB : Fintype.card B = (N / m)^2 := by simp [B, pow_two]
  simp only [hblock, sum_const, card_univ, nsmul_eq_mul, hB] at he
  have hr : ((N / m) * m)^2 ≤ N^2 := Nat.pow_le_pow_left (Nat.div_mul_le_self _ _) _
  change baseCount n ≤ _ at he
  rw [show Nat.card leftover = _ from card_uncovered m N, Nat.cast_sub hr] at he
  push_cast [N, m] at he ⊢
  convert he using 1
  ring

private theorem baseDensity_partition (l n : ℕ) :
    baseDensity n ≤ baseDensity l + 2 * ((l : ℚ) + 4) / ((n : ℚ) + 4) := by
  let M : ℚ := (l : ℚ) + 4
  let N : ℚ := (n : ℚ) + 4
  let q : ℚ := (((n + 4) / (l + 4) : ℕ) : ℚ)
  have hM : 0 < M := by dsimp [M]; positivity
  have hN : 0 < N := by dsimp [N]; positivity
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hcovered : q * M ≤ N := by
    dsimp [q, M, N]
    exact_mod_cast Nat.div_mul_le_self (n + 4) (l + 4)
  have hrest : N < q * M + M := by
    dsimp [q, M, N]
    have hmod := Nat.mod_lt (n + 4) (show 0 < l + 4 by omega)
    have hdecomp := Nat.div_add_mod (n + 4) (l + 4)
    rw [Nat.mul_comm (l + 4)] at hdecomp
    have ht : n + 4 < (n + 4) / (l + 4) * (l + 4) + (l + 4) := by omega
    exact_mod_cast ht
  have hnon : 0 ≤ baseDensity l := by
    apply div_nonneg _ (by positivity)
    exact le_trans (by positivity) (baseCount_lower l)
  have hcount : baseCount l = baseDensity l * M^2 := (div_mul_cancel₀ _ (pow_ne_zero _ hM.ne')).symm
  have hpart : baseCount n ≤ q^2 * baseCount l + N^2 - (q * M)^2 := by
    simpa [q, M, N, Nat.cast_mul, Nat.cast_add] using baseCount_partition l n
  change baseCount n / N^2 ≤ baseDensity l + 2 * M / N
  rw [div_le_iff₀ (pow_pos hN _)]
  calc
    _ ≤ q^2 * baseCount l + N^2 - (q * M)^2 := hpart
    _ = (q*M)^2 * baseDensity l + (N - q*M) * (N + q*M) := by rw [hcount]; ring
    _ ≤ N^2 * baseDensity l + M * (2*N) :=
      add_le_add (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg hq hM.le) hcovered _) hnon)
        (mul_le_mul (by linarith only [hrest]) (by linarith only [hcovered])
          (by positivity) hM.le)
    _ = _ := by field_simp [hN.ne']

end BoxPartition

section Limits

open Filter
open scoped Topology

private def reciprocalSide (n : ℕ) : ℝ := 1 / ((n : ℝ) + 4)

private theorem reciprocalSide_tendsto : Tendsto reciprocalSide atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => n + 4) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_right n 4) tendsto_id
  unfold reciprocalSide
  simpa [Function.comp_def] using
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp h

theorem baseDensity_converges : ∃ ρ : ℝ, Tendsto (fun n => (baseDensity n : ℝ)) atTop (𝓝 ρ) := by
  let d (n : ℕ) : ℝ := baseDensity n
  let ρ := sInf (Set.range d)
  have hb : BddBelow (Set.range d) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    have h : 0 ≤ baseDensity n := by
      apply div_nonneg _ (by positivity)
      exact le_trans (by positivity) (baseCount_lower n)
    change (0 : ℝ) ≤ (baseDensity n : ℝ)
    exact_mod_cast h
  refine ⟨ρ, tendsto_order.2 ⟨?_, ?_⟩⟩
  · intro a ha
    exact Eventually.of_forall fun n => ha.trans_le (csInf_le hb ⟨n, rfl⟩)
  · intro b hb'
    obtain ⟨_, ⟨l, rfl⟩, hl⟩ := exists_lt_of_csInf_lt (Set.range_nonempty d) hb'
    have he : Tendsto (fun n => d l + (2 * ((l : ℝ) + 4)) * reciprocalSide n) atTop (𝓝 (d l)) := by
      simpa using ((reciprocalSide_tendsto.const_mul (2 * ((l : ℝ) + 4))).const_add (d l))
    refine (he.eventually (Iio_mem_nhds hl)).mono fun n hn => lt_of_le_of_lt ?_ hn
    have h := Rat.cast_mono (K := ℝ) (baseDensity_partition l n)
    push_cast at h
    simpa [d, reciprocalSide, div_eq_mul_inv] using h

private def limitDeficit (n : ℕ) : ℝ :=
  (1 - 4 * reciprocalSide n)^2 * (wedgeProbability : ℝ) -
    (8 * reciprocalSide n - 16 * (reciprocalSide n)^2) * (1 - (scanProbability : ℝ))

private theorem limitDeficit_le (n : ℕ) :
    limitDeficit n ≤ (scanProbability : ℝ) - (baseDensity n : ℝ) := by
  have h : ((n : ℝ)^2 * (wedgeProbability : ℝ) - (8 * n + 16) * (1 - (scanProbability : ℝ))) /
      ((n : ℝ) + 4)^2 ≤ (scanProbability : ℝ) - (baseDensity n : ℝ) := by
    exact_mod_cast density_deficit n
  refine le_trans (le_of_eq ?_) h
  unfold limitDeficit reciprocalSide
  have hd : (n : ℝ) + 4 ≠ 0 := by positivity
  field_simp [hd]
  ring

private theorem limitDeficit_tendsto : Tendsto limitDeficit atTop (𝓝 (wedgeProbability : ℝ)) := by
  have hu := reciprocalSide_tendsto
  unfold limitDeficit
  simpa using
    ((((tendsto_const_nhds (x := (1 : ℝ))).sub (hu.const_mul (4 : ℝ))).pow 2).mul_const (wedgeProbability : ℝ)).sub
      (((hu.const_mul (8 : ℝ)).sub ((hu.pow 2).const_mul (16 : ℝ))).mul_const
        (1 - (scanProbability : ℝ)))

private def faceWeight (n : ℕ) : ℝ :=
  2 * (1 - reciprocalSide n)^2 / (1 + 2 * (1 - reciprocalSide n)^2)

private theorem faceWeight_tendsto : Tendsto faceWeight atTop (𝓝 (2 / 3 : ℝ)) := by
  have hu := reciprocalSide_tendsto
  have hv : Tendsto (fun n => 2 * (1 - reciprocalSide n)^2) atTop (𝓝 (2 : ℝ)) := by
    simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub hu).pow 2).const_mul (2 : ℝ)
  unfold faceWeight
  have hdiv : Tendsto
      (fun n => 2 * (1 - reciprocalSide n)^2 / (1 + 2 * (1 - reciprocalSide n)^2))
      atTop (𝓝 ((2 : ℝ) / (1 + 2))) :=
    hv.div ((tendsto_const_nhds (x := (1 : ℝ))).add hv) (by norm_num)
  convert hdiv using 2
  norm_num

private theorem faceWeight_identity (n : ℕ) : faceWeight n =
    2 * ((n : ℝ) + 3)^2 / (((n : ℝ) + 4)^2 + 2 * ((n : ℝ) + 3)^2) := by
  unfold faceWeight reciprocalSide
  have hd : (n : ℝ) + 4 ≠ 0 := by positivity
  have h₁ : 1 + 2 * (1 - 1 / ((n : ℝ) + 4)) ^ 2 ≠ 0 := by positivity
  have h₂ : ((n : ℝ) + 4)^2 + 2 * ((n : ℝ) + 3)^2 ≠ 0 := by positivity
  field_simp [hd, h₁, h₂]
  ring

theorem reciprocal_density_limit_gap {ρ : ℝ}
    (hbase : Tendsto (fun n => (baseDensity n : ℝ)) atTop (𝓝 ρ)) :
    let ρ' := (ρ + 2 * (scanProbability : ℝ)) / 3
    Tendsto (fun n => (truncatedDensity n : ℝ)) atTop (𝓝 ρ') ∧
      0 < ρ ∧ 0 < ρ' ∧ (32 : ℝ) / 2187 ≤ ρ⁻¹ - ρ'⁻¹ := by
  dsimp only
  let s : ℝ := scanProbability
  let t : ℝ := wedgeProbability
  let ρ' := (ρ + 2 * s) / 3
  have hdef : t ≤ s - ρ := le_of_tendsto_of_tendsto' limitDeficit_tendsto
    (tendsto_const_nhds.sub hbase) limitDeficit_le
  have heq (n : ℕ) : (truncatedDensity n : ℝ) = (baseDensity n : ℝ) +
      faceWeight n * (s - (baseDensity n : ℝ)) := by
    have h : (truncatedDensity n : ℝ) - (baseDensity n : ℝ) =
        (2 * ((n : ℝ) + 3)^2) / (((n : ℝ) + 4)^2 + 2 * ((n : ℝ) + 3)^2) *
          (s - (baseDensity n : ℝ)) := by
      have hc := congrArg (fun x : ℚ => (x : ℝ)) (density_gap_exact n)
      push_cast at hc
      exact hc
    rw [← faceWeight_identity] at h
    linarith
  have hcut : Tendsto (fun n => (truncatedDensity n : ℝ)) atTop (𝓝 ρ') := by
    have h := hbase.add (faceWeight_tendsto.mul ((tendsto_const_nhds (x := s)).sub hbase))
    have hid : ρ + 2 / 3 * (s - ρ) = ρ' := by unfold ρ'; ring
    rw [← hid]
    exact h.congr (fun n => (heq n).symm)
  have hlow (n : ℕ) : ((2 : ℝ) / 3)^6 ≤ (baseDensity n : ℝ) := by
    have h : ((2 : ℚ) / 3)^6 ≤ baseDensity n := by
      unfold baseDensity
      exact (le_div_iff₀ (by positivity)).2 (by simpa only [mul_comm] using baseCount_lower n)
    have hc : ((((2 : ℚ) / 3)^6 : ℚ) : ℝ) ≤ (baseDensity n : ℝ) := Rat.cast_mono h
    push_cast at hc
    exact hc
  have hlo := ge_of_tendsto' hbase hlow
  have hρ : 0 < ρ := lt_of_lt_of_le (by norm_num) hlo
  have ht : 0 < t := by norm_num [t, wedgeProbability]
  have hs : 0 < s := by norm_num [s, scanProbability]
  have hgap : (2 : ℝ) / 3 * t ≤ ρ' - ρ := by unfold ρ'; linarith
  have hρ' : 0 < ρ' := by unfold ρ'; positivity
  have hprod : ρ * ρ' ≤ s^2 := by
    have h₁ : ρ ≤ s := by linarith
    have h₂ : ρ' ≤ s := by unfold ρ'; linarith
    calc
      ρ * ρ' ≤ s * s := mul_le_mul h₁ h₂ hρ'.le hs.le
      _ = s^2 := by ring
  refine ⟨hcut, hρ, hρ', ?_⟩
  have hidentity : (32 : ℝ) / 2187 * s^2 = (2 / 3) * t := by
    norm_num [s, t, scanProbability, wedgeProbability]
  have hrewrite : ρ⁻¹ - ρ'⁻¹ = (ρ' - ρ) / (ρ * ρ') := by
    field_simp [hρ.ne', hρ'.ne']
  rw [hrewrite, le_div_iff₀ (mul_pos hρ hρ')]
  calc
    _ ≤ (32 : ℝ) / 2187 * s^2 := mul_le_mul_of_nonneg_left hprod (by norm_num)
    _ = _ := hidentity
    _ ≤ _ := hgap

theorem three_color_asymptotic_reciprocal_gap : ∃ ρ ρ' : ℝ,
    Tendsto (fun n => (baseDensity n : ℝ)) atTop (𝓝 ρ) ∧
    Tendsto (fun n => (truncatedDensity n : ℝ)) atTop (𝓝 ρ') ∧
    0 < ρ ∧ 0 < ρ' ∧ (32 : ℝ) / 2187 ≤ ρ⁻¹ - ρ'⁻¹ := by
  obtain ⟨ρ, hρ⟩ := baseDensity_converges
  exact ⟨ρ, (ρ + 2 * (scanProbability : ℝ)) / 3, hρ, reciprocal_density_limit_gap hρ⟩

end Limits

section TileSampling

open Finset

inductive TruncatedTile where
  | original (site : LatticePoint)
  | inserted (square : LatticePoint) (orientation : Bool)
  deriving DecidableEq

def baseNeighbors (v : LatticePoint) : Finset LatticePoint := directions.image (v + ·)

def cutNeighbors : TruncatedTile → Finset TruncatedTile
  | .original v => (baseNeighbors v).image TruncatedTile.original ∪
      (univ : Finset Bool).biUnion fun t =>
        (faceCorners t).image fun i => .inserted (v - cornerOffset i) t
  | .inserted a t => (faceCorners t).image fun i => .original (a + cornerOffset i)

def twoEdgeWalks {V : Type*} [DecidableEq V] (nbr : V → Finset V) (v : V) : ℕ :=
  ∑ a ∈ nbr v, ((nbr a) \ insert v (nbr v)).card

theorem local_path_counts :
    (baseNeighbors 0).card = 6 ∧ twoEdgeWalks baseNeighbors 0 = 18 ∧
    (cutNeighbors (.original 0)).card = 12 ∧ twoEdgeWalks cutNeighbors (.original 0) = 42 ∧
    (cutNeighbors (.inserted 0 false)).card = 3 ∧ twoEdgeWalks cutNeighbors (.inserted 0 false) = 27 ∧
    (cutNeighbors (.inserted 0 true)).card = 3 ∧ twoEdgeWalks cutNeighbors (.inserted 0 true) = 27 := by
  decide

theorem thirty_color_gap_from_path_bounds (base cut : ℚ)
    (hbase : base ≤ 1 + 6 * (1 / 30) + 18 * (1 / 30)^2 + 150 * (1 / 30)^3 / (1 - 5 * (1 / 30)))
    (hcut : 1 + 6 * (1 / 30) + 32 * (1 / 30)^2 - 176 * (1 / 30)^3 ≤ cut) :
    (64 : ℚ) / 27000 ≤ cut - base := by
  norm_num at hbase hcut ⊢
  linarith

end TileSampling

section Concentration

open Finset Fintype

end Concentration

section Recoloring

open Finset

end Recoloring

section AverageSize

open Finset Fintype Filter
open scoped Topology

end AverageSize

section PeriodicDegrees

open Finset

private theorem position_injective {n : ℕ} : Function.Injective (position (n := n)) := by
  intro a b h
  apply Prod.ext <;> apply Fin.ext
  · simpa [position] using congrArg Prod.fst h
  · simpa [position] using congrArg Prod.snd h

private theorem base_neighbor_iff (a b : LatticePoint) : b ∈ baseNeighbors a ↔ b - a ∈ directions := by
  constructor
  · rintro h
    obtain ⟨d, hd, rfl⟩ := mem_image.mp h
    simpa using hd
  · intro h
    exact mem_image.mpr ⟨b - a, h, by simp⟩

private def cutBoxEmbedding (n : ℕ) : (Box (n + 4) ⊕ Face n) ↪ TruncatedTile where
  toFun := Sum.elim (fun a => .original (position a)) (fun b => .inserted (position b.1) b.2)
  inj' := by
    rintro (a | a) (b | b) h
    · exact congrArg Sum.inl (position_injective (TruncatedTile.original.inj h))
    · cases h
    · cases h
    · obtain ⟨h₁, h₂⟩ := TruncatedTile.inserted.inj h
      exact congrArg Sum.inr (Prod.ext (position_injective h₁) h₂)

private theorem cutBoxEmbedding_adj {n : ℕ} {v w : Box (n + 4) ⊕ Face n}
    (h : (truncatedBox n).Adj v w) : cutBoxEmbedding n w ∈ cutNeighbors (cutBoxEmbedding n v) := by
  rcases v with v | f <;> rcases w with w | g
  · change TruncatedTile.original (position w) ∈
      (baseNeighbors (position v)).image TruncatedTile.original ∪ _
    exact mem_union.mpr (Or.inl (mem_image_of_mem _ ((base_neighbor_iff _ _).mpr h)))
  · change v ∈ faceTiles g at h
    obtain ⟨i, hi, rfl⟩ := mem_image.mp h
    change TruncatedTile.inserted (position g.1) g.2 ∈
      (baseNeighbors (position (corner g.1 i))).image TruncatedTile.original ∪ _
    refine mem_union.mpr (Or.inr (mem_biUnion.mpr ⟨g.2, mem_univ _, ?_⟩))
    exact mem_image.mpr ⟨i, hi, by simp [position_corner]⟩
  · change w ∈ faceTiles f at h
    obtain ⟨i, hi, rfl⟩ := mem_image.mp h
    change TruncatedTile.original (position (corner f.1 i)) ∈
      (faceCorners f.2).image (fun i => .original (position f.1 + cornerOffset i))
    exact mem_image.mpr ⟨i, hi, by rw [position_corner]⟩
  · exact False.elim h

theorem cutNeighbors_card_le (v : TruncatedTile) : (cutNeighbors v).card ≤ 12 := by
  have hdirs : directions.card = 6 := by decide
  cases v with
  | inserted a t =>
    exact (card_image_le.trans_eq (faceCorners_card t)).trans (by decide)
  | original a =>
    change ((baseNeighbors a).image TruncatedTile.original ∪
      (univ : Finset Bool).biUnion (fun t => (faceCorners t).image
        (fun i => TruncatedTile.inserted (a - cornerOffset i) t))).card ≤ 12
    have hfirst : ((baseNeighbors a).image TruncatedTile.original).card ≤ 6 :=
      card_image_le.trans (by simpa only [baseNeighbors, hdirs] using
        (card_image_le : ((directions.image (a + ·))).card ≤ directions.card))
    have hsecond : ((univ : Finset Bool).biUnion (fun t => (faceCorners t).image
        (fun i => TruncatedTile.inserted (a - cornerOffset i) t))).card ≤ 6 := by
      refine card_biUnion_le.trans ?_
      have hsum := sum_le_sum (s := (univ : Finset Bool)) (fun t _ =>
        (card_image_le : ((faceCorners t).image (fun i => TruncatedTile.inserted (a - cornerOffset i) t)).card ≤ _)
          |>.trans_eq (faceCorners_card t))
      exact hsum.trans_eq (by decide)
    exact (card_union_le _ _).trans (add_le_add hfirst hsecond)

private theorem triangular_coordinate_bound (n : ℕ) :
    CoordinateBound (fun c : Box n → ZMod 3 =>
      (Nat.card (monochromatic (triangularBox n) c).ConnectedComponent : ℝ)) (12 : ℕ) := by
  refine monochromatic_count_coordinateBound (triangularBox n) (fun v => translated v directions)
    (fun v w h => (mem_translated v w directions).mpr h) ?_
  intro v
  have hs : (translated v directions).image (displacement v) ⊆ directions := by
    intro d hd
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hd
    exact (mem_translated _ _ _).mp hw
  have h := card_le_card hs
  rw [card_image_of_injective _ (displacement_injective v)] at h
  exact h.trans (by decide)

private theorem truncated_coordinate_bound (n : ℕ) :
    CoordinateBound (fun c : Box (n + 4) ⊕ Face n → ZMod 3 =>
      (Nat.card (monochromatic (truncatedBox n) c).ConnectedComponent : ℝ)) (12 : ℕ) := by
  classical
  let S (v : Box (n + 4) ⊕ Face n) := univ.filter ((truncatedBox n).Adj v)
  refine monochromatic_count_coordinateBound (truncatedBox n) S
    (fun _ w h => mem_filter.mpr ⟨mem_univ w, h⟩) ?_
  intro v
  have hs : (S v).image (cutBoxEmbedding n) ⊆ cutNeighbors (cutBoxEmbedding n v) := by
    intro w hw
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hw
    exact cutBoxEmbedding_adj (mem_filter.mp hu).2
  rw [← card_image_of_injective (S v) (cutBoxEmbedding n).injective]
  exact (card_le_card hs).trans (cutNeighbors_card_le _)

end PeriodicDegrees

section ClusterAverage

open Finset Fintype Filter
open scoped Topology

theorem base_box_size (n : ℕ) : (Fintype.card (Box (n + 4)) : ℝ) = ((n : ℝ) + 4)^2 := by
  simp [Fintype.card_prod, Fintype.card_fin, pow_two]

theorem cut_box_size (n : ℕ) :
    (Fintype.card (Box (n + 4) ⊕ Face n) : ℝ) = ((n : ℝ) + 4)^2 + 2*((n : ℝ) + 3)^2 := by
  simp [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, pow_two]
  ring

theorem base_density_cast (n : ℕ) :
    (𝔼 c : Box (n + 4) → ZMod 3, densityAtColor (triangularBox (n + 4)) c) = (baseDensity n : ℝ) := by
  simp only [densityAtColor, ← expect_div, base_box_size, baseDensity, baseCount,
    Fintype.expect_eq_sum_div_card]
  push_cast
  rfl

theorem cut_density_cast (n : ℕ) :
    (𝔼 c : Box (n + 4) ⊕ Face n → ZMod 3, densityAtColor (truncatedBox n) c) =
      (truncatedDensity n : ℝ) := by
  simp only [densityAtColor, ← expect_div, cut_box_size, truncatedDensity, truncatedCount,
    Fintype.expect_eq_sum_div_card]
  push_cast
  rfl

theorem three_color_cluster_sample_gap : ∃ base cut : ℝ,
    Tendsto (fun n => expectedUniformComponentSize (K := ZMod 3) (triangularBox (n + 4)))
      atTop (𝓝 base) ∧
    Tendsto (fun n => expectedUniformComponentSize (K := ZMod 3) (truncatedBox n))
      atTop (𝓝 cut) ∧
    (32 : ℝ)/2187 ≤ base - cut := by
  obtain ⟨ρ, σ, hbase, hcut, hρ, hσ, hgap⟩ := three_color_asymptotic_reciprocal_gap
  have hbaseSize : Tendsto (fun n => (Fintype.card (Box (n + 4)) : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono (fun n => ?_) (tendsto_natCast_atTop_atTop (R := ℝ))
    rw [base_box_size]
    nlinarith only [show (0 : ℝ) ≤ n by positivity, sq_nonneg (n : ℝ)]
  have hcutSize : Tendsto (fun n => (Fintype.card (Box (n + 4) ⊕ Face n) : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun n => by
      rw [base_box_size, cut_box_size]
      exact le_add_of_nonneg_right (by positivity)) hbaseSize
  refine ⟨ρ⁻¹, σ⁻¹, ?_, ?_, hgap⟩
  · apply graph_component_mean_tendsto (fun n => triangularBox (n + 4)) (by norm_num : (0 : ℝ) ≤ 12)
      (fun n => triangular_coordinate_bound (n + 4)) hbaseSize hρ
    exact hbase.congr (fun n => (base_density_cast n).symm)
  · apply graph_component_mean_tendsto truncatedBox (by norm_num : (0 : ℝ) ≤ 12)
      truncated_coordinate_bound hcutSize hσ
    exact hcut.congr (fun n => (cut_density_cast n).symm)

end ClusterAverage

section InducedPatch

open Finset Fintype

theorem componentCount_le_induced_add {V W : Type} [Fintype V] [Fintype W]
    (G : SimpleGraph W) (e : V ↪ W) :
    Nat.card G.ConnectedComponent ≤
      Nat.card (G.comap e).ConnectedComponent + (Fintype.card W - Fintype.card V) := by
  classical
  let incl (_ : Unit) : G.comap e →g G := ⟨e, fun h => h⟩
  have h := componentCount_cover G (fun _ : Unit => G.comap e) incl
    (fun w => w ∉ Set.range e) (by
      intro w hw
      obtain ⟨v, hv⟩ := not_not.mp hw
      exact ⟨(), v, hv⟩)
  have hc : Nat.card {w // w ∉ Set.range e} = Fintype.card W - Fintype.card V := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
      Fintype.card_congr (Equiv.ofInjective e e.injective).symm]
  rw [hc] at h
  simpa using h

theorem expectedComponentCount_le_induced_add {V W K : Type}
    [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] [Fintype K] [Nonempty K]
    (G : SimpleGraph W) (e : V ↪ W) :
    (𝔼 c : W → K, (Nat.card (monochromatic G c).ConnectedComponent : ℚ)) ≤
      (𝔼 c : V → K, (Nat.card (monochromatic (G.comap e) c).ConnectedComponent : ℚ)) +
        ((Fintype.card W : ℚ) - Fintype.card V) := by
  let small (c : V → K) : ℚ := Nat.card (monochromatic (G.comap e) c).ConnectedComponent
  have hcard : Fintype.card V ≤ Fintype.card W := Fintype.card_le_of_injective e e.injective
  have h (c : W → K) : (Nat.card (monochromatic G c).ConnectedComponent : ℚ) ≤
      small (c ∘ e) + ((Fintype.card W : ℚ) - Fintype.card V) := by
    have he : (monochromatic G c).comap e = monochromatic (G.comap e) (c ∘ e) := by
      ext
      rfl
    have hl := componentCount_le_induced_add (monochromatic G c) e
    rw [he] at hl
    have hr : (Nat.card (monochromatic G c).ConnectedComponent : ℚ) ≤
        small (c ∘ e) + ((Fintype.card W - Fintype.card V : ℕ) : ℚ) := by
      change _ ≤ (Nat.card (monochromatic (G.comap e) (c ∘ e)).ConnectedComponent : ℚ) + _
      exact_mod_cast hl
    simpa only [Nat.cast_sub hcard] using hr
  have he := expect_mono h
  rw [Finset.expect_add_distrib, Fintype.expect_const, expect_restrict_embedding e small] at he
  exact he

end InducedPatch

end

end MO407222
end MO407222_Honeycomb
section MO407222_Dual
open Finset OMA.S_mo_407222
open scoped BigOperators

namespace MO407222.Tiling

open MO407222.Geometry

theorem hex_region_eq (i : Geometry.Site) :
    (hexTiling.tile i).region = {p | hexAt i p} := by
  change hexRegion i = _
  ext p
  rw [hexRegion, mem_translated_hexReg]
  rfl

theorem cut_region_eq (i : Geometry.Site) :
    (truncTiling.tile (.inl i)).region = {p | cutAt i p} := by
  change truncRegion (.inl i) = _
  ext p
  rw [truncRegion_inl, mem_shift_image]
  exact dodecReg_iff_cutHex _ _

theorem triangle_region_eq (i : Geometry.Site) (b : Bool) :
    (truncTiling.tile (.inr (i,b))).region = {p | triangleAt i b p} := by
  change truncRegion (.inr (i,b)) = _
  ext p
  rw [truncRegion_inr, mem_shift_image]
  cases b
  · exact triReg_iff_lower _ _
  · exact utriReg_iff_upper _ _

private theorem neighbor_ne {i j : Geometry.Site} (h : latticeNeighbors i j) : i ≠ j := by
  intro e
  subst j
  simp [latticeNeighbors] at h

theorem hexTiling_dual_adj (i j : Geometry.Site) :
    hexTiling.dual.Adj i j ↔ latticeNeighbors i j := by
  change (i ≠ j ∧ sharesSegment (hexTiling.tile i).region (hexTiling.tile j).region) ↔ _
  rw [hex_region_eq, hex_region_eq]
  constructor
  · exact fun h => (hex_shared_segment i j h.1).mp h.2
  · exact fun h => ⟨neighbor_ne h, (hex_shared_segment i j (neighbor_ne h)).mpr h⟩

theorem cut_dual_original (i j : Geometry.Site) :
    truncTiling.dual.Adj (.inl i) (.inl j) ↔ latticeNeighbors i j := by
  change (Sum.inl i ≠ (Sum.inl j : TruncCell) ∧ sharesSegment
    (truncTiling.tile (.inl i)).region (truncTiling.tile (.inl j)).region) ↔ _
  rw [cut_region_eq, cut_region_eq]
  simp only [ne_eq, Sum.inl.injEq]
  constructor
  · exact fun h => (cut_shared_segment i j h.1).mp h.2
  · exact fun h => ⟨neighbor_ne h, (cut_shared_segment i j (neighbor_ne h)).mpr h⟩

theorem cut_dual_triangle_original (i j : Geometry.Site) (b : Bool) :
    truncTiling.dual.Adj (.inr (i,b)) (.inl j) ↔ triangleNeighbors i j b := by
  change (Sum.inr (i,b) ≠ (Sum.inl j : TruncCell) ∧ sharesSegment
    (truncTiling.tile (.inr (i,b))).region (truncTiling.tile (.inl j)).region) ↔ _
  rw [triangle_region_eq, cut_region_eq]
  simpa only [ne_eq, reduceCtorEq, not_false_eq_true, true_and] using triangle_shared_segment i j b

theorem cut_dual_no_triangles (i j : Geometry.Site) (b c : Bool) :
    ¬ truncTiling.dual.Adj (.inr (i,b)) (.inr (j,c)) := by
  change ¬ (Sum.inr (i,b) ≠ (Sum.inr (j,c) : TruncCell) ∧ sharesSegment
    (truncTiling.tile (.inr (i,b))).region (truncTiling.tile (.inr (j,c))).region)
  rw [triangle_region_eq, triangle_region_eq]
  rintro ⟨hne,p,q,_,h⟩
  exact Set.disjoint_left.mp (triangle_disjoint (fun he => hne (congrArg Sum.inr he)))
    (h (left_mem_segment ℝ p q)).1 (h (left_mem_segment ℝ p q)).2

theorem latticeNeighbors_iff_directions (i j : Geometry.Site) :
    latticeNeighbors i j ↔ j-i ∈ directions := by
  simp only [latticeNeighbors, directions, mem_insert, mem_singleton, Prod.eq_iff_fst_eq_snd_eq,
    Prod.fst_sub, Prod.snd_sub]

theorem base_neighbors_iff (i j : Geometry.Site) :
    j ∈ baseNeighbors i ↔ latticeNeighbors i j := by
  rw [latticeNeighbors_iff_directions]
  constructor
  · rintro h
    obtain ⟨d,hd,rfl⟩ := mem_image.mp h
    simpa using hd
  · intro h
    exact mem_image.mpr ⟨j-i,h,by simp⟩

theorem triangleNeighbors_iff_corners (i j : Geometry.Site) (b : Bool) :
    triangleNeighbors i j b ↔ ∃ o ∈ faceCorners b, i + cornerOffset o = j := by
  cases b
  · rw [triangleNeighbors_false]
    simp [faceCorners, cornerOffset]
    aesop
  · rw [triangleNeighbors_true]
    simp [faceCorners, cornerOffset]
    aesop

def tileIndex : TruncCell ≃ TruncatedTile where
  toFun
  | .inl i => .original i
  | .inr (i,b) => .inserted i b
  invFun
  | .original i => .inl i
  | .inserted i b => .inr (i,b)
  left_inv := by rintro (i | ⟨i,b⟩) <;> rfl
  right_inv := by intro t; cases t <;> rfl

private theorem neighbors_old_old (i j : Geometry.Site) :
    TruncatedTile.original j ∈ cutNeighbors (.original i) ↔ latticeNeighbors i j := by
  simpa [cutNeighbors] using base_neighbors_iff i j

private theorem neighbors_triangle_old (i j : Geometry.Site) (b : Bool) :
    TruncatedTile.original j ∈ cutNeighbors (.inserted i b) ↔ triangleNeighbors i j b := by
  rw [triangleNeighbors_iff_corners]
  simp [cutNeighbors]

private theorem neighbors_old_triangle (i j : Geometry.Site) (b : Bool) :
    TruncatedTile.inserted i b ∈ cutNeighbors (.original j) ↔ triangleNeighbors i j b := by
  rw [triangleNeighbors_iff_corners]
  change TruncatedTile.inserted i b ∈ (baseNeighbors j).image TruncatedTile.original ∪
    ((univ : Finset Bool).biUnion fun t => (faceCorners t).image
      fun o => TruncatedTile.inserted (j - cornerOffset o) t) ↔ _
  constructor
  · intro h
    rcases mem_union.mp h with h | h
    · obtain ⟨_, _, he⟩ := mem_image.mp h
      cases he
    · obtain ⟨t, _, ht⟩ := mem_biUnion.mp h
      obtain ⟨o, ho, he⟩ := mem_image.mp ht
      obtain ⟨he', rfl⟩ := TruncatedTile.inserted.inj he
      exact ⟨o,ho, by rw [← he', sub_add_cancel]⟩
  · rintro ⟨o,ho,he⟩
    refine mem_union.mpr (Or.inr (mem_biUnion.mpr ⟨b, mem_univ _, mem_image.mpr ⟨o,ho,?_⟩⟩))
    rw [← he, add_sub_cancel_right]

theorem truncTiling_dual_adj (v w : TruncCell) :
    truncTiling.dual.Adj v w ↔ tileIndex w ∈ cutNeighbors (tileIndex v) := by
  rcases v with i | ⟨i,b⟩ <;> rcases w with j | ⟨j,c⟩
  · exact (cut_dual_original i j).trans (neighbors_old_old i j).symm
  · exact (show _ ↔ truncTiling.dual.Adj (.inr (j,c)) (.inl i) from ⟨fun h => h.symm, fun h => h.symm⟩).trans
      ((cut_dual_triangle_original j i c).trans (neighbors_old_triangle j i c).symm)
  · exact (cut_dual_triangle_original i j b).trans (neighbors_triangle_old i j b).symm
  · exact iff_of_false (cut_dual_no_triangles i j b c) (by simp [tileIndex, cutNeighbors])

def squareSite (m : ℕ) (i : Geometry.Site) : Prop :=
  |i.1| ≤ (m : ℤ) ∧ |i.2| ≤ (m : ℤ)

def centeredCutSite (m : ℕ) : TruncCell → Prop
  | .inl i => squareSite m i
  | .inr (i,_) => -(m : ℤ) ≤ i.1 ∧ i.1 < (m : ℤ) ∧ -(m : ℤ) ≤ i.2 ∧ i.2 < (m : ℤ)

private theorem index_from_window_bound {r : ℕ} {k : ℤ} (h : |3*(k : ℝ)| ≤ (r : ℝ)+5/2) :
    |k| ≤ ((r / 3 : ℕ) : ℤ)+1 := by
  have hreal : 3*((|k| : ℤ) : ℝ) ≤ (r : ℝ)+3 := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)] at h
    push_cast
    linarith
  have hint : 3*|k| ≤ (r : ℤ)+3 := by exact_mod_cast hreal
  omega

private theorem center_in_window {r : ℕ} {i : Geometry.Site} (h : squareSite (r/3) i) :
    hexShift i ∈ windowBox r := by
  have hr : (3 : ℝ)*((r/3 : ℕ) : ℝ) ≤ (r : ℝ) := by
    exact_mod_cast Nat.mul_div_le r 3
  have h₁ : |(i.1 : ℝ)| ≤ ((r/3 : ℕ) : ℝ) := by
    simpa only [Int.cast_abs, Int.cast_natCast] using (Int.cast_le.mpr h.1 :
      ((|i.1| : ℤ) : ℝ) ≤ (((r/3 : ℕ) : ℤ) : ℝ))
  have h₂ : |(i.2 : ℝ)| ≤ ((r/3 : ℕ) : ℝ) := by
    simpa only [Int.cast_abs, Int.cast_natCast] using (Int.cast_le.mpr h.2 :
      ((|i.2| : ℤ) : ℝ) ≤ (((r/3 : ℕ) : ℤ) : ℝ))
  rw [abs_le] at h₁ h₂
  simp only [windowBox, Set.mem_Icc, Prod.le_def, hexShift_fst, hexShift_snd]
  and_intros <;> linarith

theorem hex_window_sandwich (r : ℕ) (i : Geometry.Site) :
    (squareSite (r/3) i → i ∈ hexTiling.window r) ∧
    (i ∈ hexTiling.window r → squareSite (r/3+1) i) := by
  constructor
  · intro hi
    apply (mem_window_iff hexTiling r i).mpr
    refine ⟨hexShift i, ?_, center_in_window hi⟩
    rw [hex_region_eq]
    norm_num [hexAt, hex, hexShift]
  · intro hi
    obtain ⟨p,hp,hw⟩ := (mem_window_iff hexTiling r i).mp hi
    change p ∈ hexRegion i at hp
    unfold hexRegion at hp
    have hb := shift_bound_of_mem (R := (2 : ℝ)) (fun _ hq => hexReg_bounds hq) hp hw
    simp only [hexShift_fst, hexShift_snd] at hb
    exact ⟨index_from_window_bound (by linarith [hb.1]), index_from_window_bound (by linarith [hb.2])⟩

private theorem triangle_representative_in_window {r : ℕ} {i : Geometry.Site}
    {b : Bool} (hi : centeredCutSite (r/3) (.inr (i,b))) :
    ∃ p, triangleAt i b p ∧ p ∈ windowBox r := by
  let m : ℕ := r/3
  have h₁ : -(m : ℝ) ≤ (i.1 : ℝ) := by exact_mod_cast hi.1
  have h₂ : (i.1 : ℝ)+1 ≤ (m : ℝ) := by
    exact_mod_cast (show i.1 + 1 ≤ (m : ℤ) by exact hi.2.1)
  have h₃ : -(m : ℝ) ≤ (i.2 : ℝ) := by exact_mod_cast hi.2.2.1
  have h₄ : (i.2 : ℝ)+1 ≤ (m : ℝ) := by
    exact_mod_cast (show i.2 + 1 ≤ (m : ℤ) by exact hi.2.2.2)
  have hr : (3 : ℝ)*(m : ℝ) ≤ (r : ℝ) := by exact_mod_cast Nat.mul_div_le r 3
  let d : ℝ := if b then 2 else 1
  refine ⟨(3*(i.1 : ℝ)+d,3*(i.2 : ℝ)+d), ?_, ?_⟩
  · cases b <;> norm_num [triangleAt, lowerTriangle, upperTriangle, d]
  · have hd₀ : 0 ≤ d := by cases b <;> norm_num [d]
    have hd₃ : d ≤ 3 := by cases b <;> norm_num [d]
    simp only [windowBox, Set.mem_Icc, Prod.le_def]
    and_intros <;> linarith

private theorem trunc_shift_bound {r : ℕ} {v : TruncCell} {p : Pt}
    (hp : p ∈ (truncTiling.tile v).region) (hw : p ∈ windowBox r) :
    let i := v.elim id Prod.fst
    |(hexShift i).1| ≤ (r : ℝ)+5/2 ∧ |(hexShift i).2| ≤ (r : ℝ)+5/2 := by
  rcases v with i | ⟨i,b⟩
  · change p ∈ truncRegion (.inl i) at hp
    rw [truncRegion_inl] at hp
    have hb := shift_bound_of_mem (fun _ h => dodecReg_bound h) hp hw
    change |(hexShift i).1| ≤ (r : ℝ)+5/2 ∧ |(hexShift i).2| ≤ (r : ℝ)+5/2
    constructor <;> linarith
  · change p ∈ truncRegion (.inr (i,b)) at hp
    rw [truncRegion_inr] at hp
    cases b
    · have hb := shift_bound_of_mem (fun _ h => triReg_bound h) hp hw
      change |(hexShift i).1| ≤ (r : ℝ)+5/2 ∧ |(hexShift i).2| ≤ (r : ℝ)+5/2
      constructor <;> linarith
    · exact shift_bound_of_mem (fun _ h => utriReg_bound h) hp hw

theorem trunc_window_sandwich (r : ℕ) (v : TruncCell) :
    (centeredCutSite (r/3) v → v ∈ truncTiling.window r) ∧
    (v ∈ truncTiling.window r → centeredCutSite (r/3+2) v) := by
  constructor
  · intro hv
    apply (mem_window_iff truncTiling r v).mpr
    rcases v with i | ⟨i,b⟩
    · refine ⟨hexShift i, ?_, center_in_window hv⟩
      rw [cut_region_eq]
      norm_num [cutAt, cutHex, hex, hexShift]
    · obtain ⟨p,hp,hw⟩ := triangle_representative_in_window hv
      exact ⟨p,by rw [triangle_region_eq]; exact hp,hw⟩
  · intro hv
    obtain ⟨p,hp,hw⟩ := (mem_window_iff truncTiling r v).mp hv
    have hb := trunc_shift_bound hp hw
    rcases v with i | ⟨i,b⟩
    · dsimp [hexShift] at hb
      have hx := index_from_window_bound hb.1
      have hy := index_from_window_bound hb.2
      exact ⟨by omega, by omega⟩
    · dsimp [hexShift] at hb
      have hx := abs_le.mp (index_from_window_bound hb.1)
      have hy := abs_le.mp (index_from_window_bound hb.2)
      unfold centeredCutSite
      exact ⟨by omega, by omega, by omega, by omega⟩

theorem meanOverColors_three_cluster {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    (meanOverColors .cluster G 3 : ℝ) = expectedUniformComponentSize (K := ZMod 3) G := by
  classical
  let colors : Fin 3 ≃ ZMod 3 := Fintype.equivOfCardEq (by simp [ZMod.card])
  let encode : (V → Fin 3) ≃ (V → ZMod 3) := Equiv.arrowCongr (Equiv.refl V) colors
  have he (c : V → Fin 3) : monoGraph G c = monochromatic G (encode c) := by
    ext a b
    simp [monoGraph, monochromatic, encode, Equiv.arrowCongr_apply]
  calc
    _ = 𝔼 c : V → Fin 3, (Fintype.card V : ℝ) / Nat.card (monoGraph G c).ConnectedComponent := by
      simp only [meanOverColors, meanInGraph, Fintype.expect_eq_sum_div_card,
        Fintype.card_fun, Fintype.card_fin]
      push_cast
      congr 1
      exact Finset.sum_congr (by ext c; simp) (fun _ _ => rfl)
    _ = _ := Fintype.expect_equiv encode _ _ (fun c => by rw [he c])

end MO407222.Tiling
end MO407222_Dual
section MO407222_Window

namespace MO407222.Tiling

open Finset OMA.S_mo_407222
open MO407222.Geometry
open Filter
open scoped BigOperators Topology

local instance : DecidableEq hexTiling.Cell := inferInstanceAs (DecidableEq Site)
local instance : DecidableEq truncTiling.Cell := inferInstanceAs (DecidableEq TruncCell)

private def latticeBox (m n : ℕ) : Box n ↪ Site where
  toFun a := ((a.1.val : ℤ) - m, (a.2.val : ℤ) - m)
  inj' := by
    intro a b h
    have h₁ : (a.1.val : ℤ) - m = (b.1.val : ℤ) - m := congrArg Prod.fst h
    have h₂ : (a.2.val : ℤ) - m = (b.2.val : ℤ) - m := congrArg Prod.snd h
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

@[simp] private theorem latticeBox_apply {m n : ℕ} (a : Box n) :
    latticeBox m n a = ((a.1.val : ℤ)-m,(a.2.val : ℤ)-m) := rfl

private theorem latticeBox_diff {n : ℕ} (m : ℕ) (a b : Box n) :
    latticeBox m n b - latticeBox m n a = displacement a b := by
  ext <;> simp [displacement, position]

private def hexGridEmbedding (m n : ℕ) : triangularBox n ↪g hexTiling.dual where
  toFun := latticeBox m n
  inj' := (latticeBox m n).injective
  map_rel_iff' := by
    intro a b
    change hexTiling.dual.Adj (latticeBox m n a) (latticeBox m n b) ↔
      displacement a b ∈ directions
    rw [hexTiling_dual_adj, latticeNeighbors_iff_directions, latticeBox_diff]

private theorem latticeBox_corner {n : ℕ} (m : ℕ) (a : Box (n+3)) (i : Bool × Bool) :
    latticeBox m (n+4) (corner a i) = latticeBox m (n+3) a + cornerOffset i := by
  have h := position_corner a i
  ext
  · have h₁ := congrArg Prod.fst h
    simp only [position, Prod.fst_add] at h₁
    simp only [latticeBox_apply, Prod.fst_add]
    omega
  · have h₂ := congrArg Prod.snd h
    simp only [position, Prod.snd_add] at h₂
    simp only [latticeBox_apply, Prod.snd_add]
    omega

private theorem triangle_grid_adj {n : ℕ} (m : ℕ) (a : Box (n+4)) (f : Face n) :
    truncTiling.dual.Adj (.inr (latticeBox m (n+3) f.1,f.2)) (.inl (latticeBox m (n+4) a)) ↔
      a ∈ faceTiles f := by
  rw [cut_dual_triangle_original, triangleNeighbors_iff_corners]
  constructor
  · rintro ⟨o,ho,he⟩
    rw [← latticeBox_corner] at he
    exact mem_image.mpr ⟨o,ho,(latticeBox m (n+4)).injective he⟩
  · intro h
    obtain ⟨o,ho,rfl⟩ := mem_image.mp h
    exact ⟨o,ho,(latticeBox_corner _ _ _).symm⟩

private def cutBoxIndex (m n : ℕ) : Box (n+4) ⊕ Face n ↪ TruncCell where
  toFun
  | .inl a => .inl (latticeBox m (n+4) a)
  | .inr (a,b) => .inr (latticeBox m (n+3) a,b)
  inj' := by
    rintro (a | ⟨a,b⟩) (c | ⟨c,d⟩) h
    · exact congrArg Sum.inl ((latticeBox m (n+4)).injective (Sum.inl.inj h))
    · cases h
    · cases h
    · obtain ⟨h₁,h₂⟩ := Prod.mk.inj (Sum.inr.inj h)
      exact congrArg Sum.inr (Prod.ext ((latticeBox m (n+3)).injective h₁) h₂)

private def cutGridEmbedding (m n : ℕ) : truncatedBox n ↪g truncTiling.dual where
  toFun := cutBoxIndex m n
  inj' := (cutBoxIndex m n).injective
  map_rel_iff' := by
    rintro (a | f) (b | g)
    · change truncTiling.dual.Adj (.inl (latticeBox m (n+4) a))
        (.inl (latticeBox m (n+4) b)) ↔ displacement a b ∈ directions
      rw [cut_dual_original, latticeNeighbors_iff_directions, latticeBox_diff]
    · change truncTiling.dual.Adj (.inl (latticeBox m (n+4) a))
        (.inr (latticeBox m (n+3) g.1,g.2)) ↔ a ∈ faceTiles g
      exact ⟨fun h => (triangle_grid_adj m a g).mp h.symm,
        fun h => ((triangle_grid_adj m a g).mpr h).symm⟩
    · exact triangle_grid_adj m b f
    · change truncTiling.dual.Adj (.inr (latticeBox m (n+3) f.1,f.2))
        (.inr (latticeBox m (n+3) g.1,g.2)) ↔ False
      exact iff_false_intro (cut_dual_no_triangles _ _ _ _)

private theorem range_latticeBox (m n : ℕ) (i : Site) :
    i ∈ Set.range (latticeBox m n) ↔
      -(m : ℤ) ≤ i.1 ∧ i.1 < (n : ℤ)-m ∧ -(m : ℤ) ≤ i.2 ∧ i.2 < (n : ℤ)-m := by
  constructor
  · rintro ⟨a,rfl⟩
    have h₁ := a.1.isLt
    have h₂ := a.2.isLt
    simp only [latticeBox_apply]
    omega
  · rintro ⟨h₁,h₂,h₃,h₄⟩
    refine ⟨(⟨(i.1+(m : ℤ)).toNat, by omega⟩,⟨(i.2+(m : ℤ)).toNat, by omega⟩),?_⟩
    apply Prod.ext
    · change ((i.1+(m : ℤ)).toNat : ℤ)-m = i.1
      omega
    · change ((i.2+(m : ℤ)).toNat : ℤ)-m = i.2
      omega

private theorem hex_range {m n : ℕ} (hn : n = 2*m+1) (i : Site) :
    i ∈ Set.range (hexGridEmbedding m n) ↔ squareSite m i := by
  change i ∈ Set.range (latticeBox m n) ↔ _
  rw [range_latticeBox, squareSite, abs_le, abs_le, hn]
  omega

private theorem cut_range {m n : ℕ} (hn : n+4 = 2*m+1) (v : TruncCell) :
    v ∈ Set.range (cutGridEmbedding m n) ↔ centeredCutSite m v := by
  rcases v with i | ⟨i,b⟩
  · have hr : (Sum.inl i : TruncCell) ∈ Set.range (cutGridEmbedding m n) ↔
        i ∈ Set.range (hexGridEmbedding m (n+4)) := by
      constructor
      · rintro ⟨a | a, h⟩
        · exact ⟨a, Sum.inl.inj h⟩
        · cases h
      · rintro ⟨a,h⟩
        exact ⟨.inl a,congrArg Sum.inl h⟩
    exact hr.trans (hex_range hn i)
  · have hr : (Sum.inr (i,b) : TruncCell) ∈ Set.range (cutGridEmbedding m n) ↔
        i ∈ Set.range (latticeBox m (n+3)) := by
      constructor
      · rintro ⟨a | ⟨a,t⟩, h⟩
        · cases h
        · exact ⟨a, congrArg Prod.fst (Sum.inr.inj h)⟩
      · rintro ⟨a,h⟩
        exact ⟨.inr (a,b), congrArg (fun j => Sum.inr (j,b)) h⟩
    rw [hr, range_latticeBox]
    have he : n+3 = 2*m := by omega
    rw [he]
    unfold centeredCutSite
    omega

private def embedIntoWindow (T : PlaneTiling) (r : ℕ) {V : Type} {G : SimpleGraph V}
    (e : G ↪g T.dual) (h : ∀ a, e a ∈ T.window r) : G ↪g T.patch r where
  toFun a := ⟨e a,h a⟩
  inj' _ _ he := e.injective (congrArg Subtype.val he)
  map_rel_iff' := fun {_ _} => e.map_adj_iff

private noncomputable def embedOutOfWindow (T : PlaneTiling) (r : ℕ)
    {V : Type} {G : SimpleGraph V} (e : G ↪g T.dual)
    (h : ∀ a : ↥(T.window r), a.val ∈ Set.range e) : T.patch r ↪g G where
  toFun a := (h a).choose
  inj' := by
    intro a b he
    apply Subtype.ext
    exact ((h a).choose_spec.symm.trans (congrArg e he)).trans (h b).choose_spec
  map_rel_iff' := by
    intro a b
    change G.Adj (h a).choose (h b).choose ↔ T.dual.Adj a.val b.val
    rw [← e.map_adj_iff, (h a).choose_spec, (h b).choose_spec]

def windowBoxParameter (r : ℕ) : ℕ := 2*(r/3)-3

private theorem inner_width {r : ℕ} (hr : 6 ≤ r) :
    windowBoxParameter r + 4 = 2*(r/3)+1 := by unfold windowBoxParameter; omega

private theorem outer_width {r : ℕ} (hr : 6 ≤ r) :
    (windowBoxParameter r+4)+4 = 2*(r/3+2)+1 := by
  have h := inner_width hr
  omega

noncomputable def hexWindowInner (r : ℕ) (hr : 6 ≤ r) :
    triangularBox (windowBoxParameter r+4) ↪g hexTiling.patch r :=
  embedIntoWindow hexTiling r (hexGridEmbedding (r/3) _) fun a =>
    (hex_window_sandwich r _).1 ((hex_range (inner_width hr) _).mp ⟨a,rfl⟩)

noncomputable def hexWindowOuter (r : ℕ) (hr : 6 ≤ r) :
    hexTiling.patch r ↪g triangularBox ((windowBoxParameter r+4)+4) :=
  embedOutOfWindow hexTiling r (hexGridEmbedding (r/3+2) _) fun i =>
    (hex_range (outer_width hr) _).mpr (by
      have h := (hex_window_sandwich r i.val).2 i.property
      exact ⟨by have h₁ := h.1; omega, by have h₂ := h.2; omega⟩)

noncomputable def cutWindowInner (r : ℕ) (hr : 6 ≤ r) :
    truncatedBox (windowBoxParameter r) ↪g truncTiling.patch r :=
  embedIntoWindow truncTiling r (cutGridEmbedding (r/3) _) fun a =>
    (trunc_window_sandwich r _).1 ((cut_range (inner_width hr) _).mp ⟨a,rfl⟩)

noncomputable def cutWindowOuter (r : ℕ) (hr : 6 ≤ r) :
    truncTiling.patch r ↪g truncatedBox (windowBoxParameter r+4) :=
  embedOutOfWindow truncTiling r (cutGridEmbedding (r/3+2) _) fun i =>
    (cut_range (outer_width hr) _).mpr ((trunc_window_sandwich r i.val).2 i.property)

private noncomputable def meanDensity {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) : ℝ :=
  𝔼 c : V → ZMod 3, densityAtColor G c

private theorem meanDensity_nonneg {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    0 ≤ meanDensity G := by
  simp only [meanDensity, Fintype.expect_eq_sum_div_card, densityAtColor]
  positivity

private theorem card_mul_density {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hV : 0 < Fintype.card V) :
    meanDensity G * (Fintype.card V : ℝ) =
      𝔼 c : V → ZMod 3, (Nat.card (monochromatic G c).ConnectedComponent : ℝ) := by
  have h : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast hV.ne'
  simp only [meanDensity, densityAtColor, ← Finset.expect_div, div_mul_cancel₀ _ h]

private theorem meanCount_embedding {V W : Type} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ↪g H) :
    (𝔼 c : W → ZMod 3, (Nat.card (monochromatic H c).ConnectedComponent : ℝ)) ≤
      (𝔼 c : V → ZMod 3, (Nat.card (monochromatic G c).ConnectedComponent : ℝ)) +
        ((Fintype.card W : ℝ) - Fintype.card V) := by
  have he : H.comap e.toEmbedding = G := by ext a b; exact e.map_adj_iff
  have h := expectedComponentCount_le_induced_add (K := ZMod 3) H e.toEmbedding
  rw [he] at h
  have hc := Rat.cast_mono (K := ℝ) h
  simp only [Fintype.expect_eq_sum_div_card] at hc ⊢
  push_cast at hc
  exact hc

private theorem meanDensity_sandwich {V W U : Type} [Fintype V] [Fintype W] [Fintype U]
    [DecidableEq V] [DecidableEq W] [DecidableEq U]
    {G : SimpleGraph V} {H : SimpleGraph W} {J : SimpleGraph U}
    (e : G ↪g H) (f : H ↪g J) (hv : 0 < Fintype.card V) (δ : ℝ)
    (hδ : ((Fintype.card U : ℝ) - Fintype.card V) / Fintype.card V ≤ δ) :
    meanDensity J - δ ≤ meanDensity H ∧ meanDensity H ≤ meanDensity G + δ := by
  let a : ℝ := Fintype.card V
  let b : ℝ := Fintype.card W
  let c : ℝ := Fintype.card U
  have hab : Fintype.card V ≤ Fintype.card W := Fintype.card_le_of_injective e e.injective
  have hbc : Fintype.card W ≤ Fintype.card U := Fintype.card_le_of_injective f f.injective
  have hb := hv.trans_le hab
  have hc := hb.trans_le hbc
  have ha₀ : 0 < a := by change 0 < (Fintype.card V : ℝ); exact_mod_cast hv
  have hab' : a ≤ b := by
    change (Fintype.card V : ℝ) ≤ (Fintype.card W : ℝ)
    exact_mod_cast hab
  have hbc' : b ≤ c := by
    change (Fintype.card W : ℝ) ≤ (Fintype.card U : ℝ)
    exact_mod_cast hbc
  have hu := meanCount_embedding e
  have hl := meanCount_embedding f
  rw [← card_mul_density H hb, ← card_mul_density G hv] at hu
  rw [← card_mul_density J hc, ← card_mul_density H hb] at hl
  have hda : c-a ≤ δ*a := (div_le_iff₀ ha₀).mp hδ
  have hd₀ : 0 ≤ δ := by
    apply (le_of_mul_le_mul_right (a := a) ?_ ha₀)
    simpa using (sub_nonneg.mpr (hab'.trans hbc')).trans hda
  have hdb : c-a ≤ δ*b := hda.trans (mul_le_mul_of_nonneg_left hab' hd₀)
  have hJu := mul_le_mul_of_nonneg_left hbc' (meanDensity_nonneg J)
  have hGu := mul_le_mul_of_nonneg_left hab' (meanDensity_nonneg G)
  change meanDensity H*b ≤ meanDensity G*a+(b-a) at hu
  change meanDensity J*c ≤ meanDensity H*b+(c-b) at hl
  constructor
  · apply le_of_mul_le_mul_right _ (ha₀.trans_le hab')
    linarith only [hl, hJu, hdb, hab']
  · apply le_of_mul_le_mul_right _ (ha₀.trans_le hab')
    linarith only [hu, hGu, hdb, hbc']

theorem windowBoxParameter_tendsto : Tendsto windowBoxParameter atTop atTop := by
  apply tendsto_atTop.2
  intro n
  filter_upwards [eventually_ge_atTop (3*(n+3))] with r hr
  unfold windowBoxParameter
  omega

private theorem windowBoxParameter_add_tendsto : Tendsto (fun r => windowBoxParameter r+4) atTop atTop :=
  tendsto_atTop_mono (fun r => Nat.le_add_right (windowBoxParameter r) 4) windowBoxParameter_tendsto

private noncomputable def windowError (n : ℕ) : ℝ := 120 / ((n : ℝ)+4)

private theorem windowError_tendsto : Tendsto (fun r => windowError (windowBoxParameter r)) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => n+4) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_right n 4) tendsto_id
  have he : Tendsto windowError atTop (𝓝 0) := by
    unfold windowError
    simpa [Function.comp_def] using (tendsto_const_div_atTop_nhds_zero_nat (120 : ℝ)).comp h
  exact he.comp windowBoxParameter_tendsto

private theorem base_windowError (n : ℕ) :
    ((Fintype.card (Box ((n+4)+4)) : ℝ) - Fintype.card (Box (n+4))) /
      Fintype.card (Box (n+4)) ≤ windowError n := by
  rw [base_box_size (n+4), base_box_size n]
  push_cast
  unfold windowError
  have h : 0 < (n : ℝ) + 4 := by positivity
  apply (div_le_iff₀ (pow_pos h _)).2
  have H : 0 ≤ (n : ℝ) := by positivity
  have he : 120 / ((n : ℝ)+4) * ((n : ℝ)+4)^2 = 120*((n : ℝ)+4) := by
    field_simp [h.ne']
  rw [he]
  nlinarith only [H]

private theorem cut_windowError (n : ℕ) :
    ((Fintype.card (Box ((n+4)+4) ⊕ Face (n+4)) : ℝ) - Fintype.card (Box (n+4) ⊕ Face n)) /
      Fintype.card (Box (n+4) ⊕ Face n) ≤ windowError n := by
  rw [cut_box_size (n+4), cut_box_size n]
  push_cast
  unfold windowError
  have h : 0 < (n : ℝ) + 4 := by positivity
  apply (div_le_iff₀ (by positivity)).2
  calc
    _ ≤ 120*((n : ℝ)+4) := by nlinarith only [show (0 : ℝ) ≤ n by positivity]
    _ = 120 / ((n : ℝ)+4) * ((n : ℝ)+4)^2 := by field_simp [h.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)

private theorem hex_density_window_tendsto {ρ : ℝ}
    (h : Tendsto (fun n => (baseDensity n : ℝ)) atTop (𝓝 ρ)) :
    Tendsto (fun r => meanDensity (hexTiling.patch r)) atTop (𝓝 ρ) := by
  have hlo := (h.comp windowBoxParameter_add_tendsto).sub windowError_tendsto
  have hhi := (h.comp windowBoxParameter_tendsto).add windowError_tendsto
  have hb : ∀ᶠ r : ℕ in atTop,
      (baseDensity (windowBoxParameter r+4) : ℝ) - windowError (windowBoxParameter r) ≤
        meanDensity (hexTiling.patch r) ∧
      meanDensity (hexTiling.patch r) ≤ (baseDensity (windowBoxParameter r) : ℝ) + windowError (windowBoxParameter r) := by
    filter_upwards [eventually_ge_atTop 6] with r hr
    have he := meanDensity_sandwich (hexWindowInner r hr) (hexWindowOuter r hr)
      Fintype.card_pos _ (base_windowError (windowBoxParameter r))
    exact (by simpa only [meanDensity, base_density_cast] using he)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa [Function.comp_def] using hlo)
    (by simpa [Function.comp_def] using hhi) (hb.mono fun _ g => g.1) (hb.mono fun _ g => g.2)

private theorem cut_density_window_tendsto {ρ : ℝ}
    (h : Tendsto (fun n => (truncatedDensity n : ℝ)) atTop (𝓝 ρ)) :
    Tendsto (fun r => meanDensity (truncTiling.patch r)) atTop (𝓝 ρ) := by
  have hlo := (h.comp windowBoxParameter_add_tendsto).sub windowError_tendsto
  have hhi := (h.comp windowBoxParameter_tendsto).add windowError_tendsto
  have hb : ∀ᶠ r : ℕ in atTop,
      (truncatedDensity (windowBoxParameter r+4) : ℝ) - windowError (windowBoxParameter r) ≤
        meanDensity (truncTiling.patch r) ∧ meanDensity (truncTiling.patch r) ≤
        (truncatedDensity (windowBoxParameter r) : ℝ) + windowError (windowBoxParameter r) := by
    filter_upwards [eventually_ge_atTop 6] with r hr
    have he := meanDensity_sandwich (cutWindowInner r hr) (cutWindowOuter r hr)
      Fintype.card_pos _ (cut_windowError (windowBoxParameter r))
    exact (by simpa only [meanDensity, cut_density_cast] using he)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa [Function.comp_def] using hlo)
    (by simpa [Function.comp_def] using hhi) (hb.mono fun _ g => g.1) (hb.mono fun _ g => g.2)

private theorem coordinateBound_from_neighbors {V U : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (e : V ↪ U) (neighbors : U → Finset U)
    (h : ∀ v w, G.Adj v w → e w ∈ neighbors (e v)) (D : ℕ)
    (hd : ∀ u, (neighbors u).card ≤ D) :
    CoordinateBound (fun c : V → ZMod 3 =>
      (Nat.card (monochromatic G c).ConnectedComponent : ℝ)) D := by
  classical
  let s (v : V) := univ.filter fun w => e w ∈ neighbors (e v)
  refine monochromatic_count_coordinateBound G s
    (fun v w e' => mem_filter.mpr ⟨mem_univ _, h v w e'⟩) ?_
  intro v
  have hsub : (s v).image e ⊆ neighbors (e v) := by
    intro w hw
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hw
    exact (mem_filter.mp hu).2
  have hc := card_le_card hsub
  rw [card_image_of_injective _ e.injective] at hc
  exact hc.trans (hd _)

private theorem hexWindowCoordinateBound (r : ℕ) :
    CoordinateBound (fun c : ↥(hexTiling.window r) → ZMod 3 =>
      (Nat.card (monochromatic (hexTiling.patch r) c).ConnectedComponent : ℝ)) (12 : ℕ) := by
  let e : ↥(hexTiling.window r) ↪ Site := ⟨Subtype.val, Subtype.val_injective⟩
  refine coordinateBound_from_neighbors (hexTiling.patch r) e baseNeighbors ?_ 12 ?_
  · intro v w h
    exact (base_neighbors_iff v.val w.val).mpr ((hexTiling_dual_adj v.val w.val).mp h)
  · intro v
    have hc : (baseNeighbors v).card ≤ directions.card := card_image_le
    exact hc.trans (by decide)

private theorem cutWindowCoordinateBound (r : ℕ) :
    CoordinateBound (fun c : ↥(truncTiling.window r) → ZMod 3 =>
      (Nat.card (monochromatic (truncTiling.patch r) c).ConnectedComponent : ℝ)) (12 : ℕ) := by
  let e : ↥(truncTiling.window r) ↪ TruncatedTile :=
    ⟨fun c => tileIndex c.val, tileIndex.injective.comp Subtype.val_injective⟩
  refine coordinateBound_from_neighbors (truncTiling.patch r) e cutNeighbors ?_ 12 cutNeighbors_card_le
  intro v w h
  exact (truncTiling_dual_adj v.val w.val).mp h

private theorem hexWindowNonempty (r : ℕ) : Nonempty ↥(hexTiling.window r) :=
  ⟨⟨(0,0), (hex_window_sandwich r (0,0)).1 (by
    change |(0 : ℤ)| ≤ ((r/3 : ℕ) : ℤ) ∧ |(0 : ℤ)| ≤ ((r/3 : ℕ) : ℤ)
    rw [abs_zero]
    exact ⟨Int.natCast_nonneg _, Int.natCast_nonneg _⟩)⟩⟩

private theorem cutWindowNonempty (r : ℕ) : Nonempty ↥(truncTiling.window r) :=
  ⟨⟨.inl (0,0), (trunc_window_sandwich r (.inl (0,0))).1 (by
    change |(0 : ℤ)| ≤ ((r/3 : ℕ) : ℤ) ∧ |(0 : ℤ)| ≤ ((r/3 : ℕ) : ℤ)
    rw [abs_zero]
    exact ⟨Int.natCast_nonneg _, Int.natCast_nonneg _⟩)⟩⟩

private theorem hexWindowSize_tendsto :
    Tendsto (fun r => (Fintype.card ↥(hexTiling.window r) : ℝ)) atTop atTop := by
  have hlarge : Tendsto (fun r => (windowBoxParameter r : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp windowBoxParameter_tendsto
  refine tendsto_atTop_mono' atTop ?_ hlarge
  filter_upwards [eventually_ge_atTop 6] with r hr
  have hn : (windowBoxParameter r : ℝ) ≤ (Fintype.card (Box (windowBoxParameter r + 4)) : ℝ) := by
    rw [base_box_size]
    nlinarith only [sq_nonneg (windowBoxParameter r : ℝ), show (0 : ℝ) ≤ windowBoxParameter r by positivity]
  refine hn.trans ?_
  exact_mod_cast Fintype.card_le_of_injective _ (hexWindowInner r hr).injective

private theorem cutWindowSize_tendsto :
    Tendsto (fun r => (Fintype.card ↥(truncTiling.window r) : ℝ)) atTop atTop := by
  have hlarge : Tendsto (fun r => (windowBoxParameter r : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp windowBoxParameter_tendsto
  refine tendsto_atTop_mono' atTop ?_ hlarge
  filter_upwards [eventually_ge_atTop 6] with r hr
  have hn : (windowBoxParameter r : ℝ) ≤
      (Fintype.card (Box (windowBoxParameter r + 4) ⊕ Face (windowBoxParameter r)) : ℝ) := by
    rw [cut_box_size]
    have h₀ : (0 : ℝ) ≤ windowBoxParameter r := by positivity
    nlinarith only [h₀, sq_nonneg (windowBoxParameter r : ℝ),
      sq_nonneg ((windowBoxParameter r : ℝ)+3)]
  refine hn.trans ?_
  exact_mod_cast Fintype.card_le_of_injective _ (cutWindowInner r hr).injective

theorem three_color_plane_cluster_gap : ∃ x y : ℝ,
    0 < x ∧ 0 < y ∧ HasMean hexTiling .cluster 3 (ENNReal.ofReal x) ∧
      HasMean truncTiling .cluster 3 (ENNReal.ofReal y) ∧ (32 : ℝ)/2187 ≤ x-y := by
  let := hexWindowNonempty
  let := cutWindowNonempty
  obtain ⟨ρ,σ,hρ,hσ,hlow,hlow',hgap⟩ := three_color_asymptotic_reciprocal_gap
  have h₁ := graph_component_mean_tendsto hexTiling.patch (d := (12 : ℕ)) (by positivity)
    hexWindowCoordinateBound hexWindowSize_tendsto hlow (hex_density_window_tendsto hρ)
  have h₂ := graph_component_mean_tendsto truncTiling.patch (d := (12 : ℕ)) (by positivity)
    cutWindowCoordinateBound cutWindowSize_tendsto hlow' (cut_density_window_tendsto hσ)
  refine ⟨ρ⁻¹,σ⁻¹,inv_pos.mpr hlow,inv_pos.mpr hlow',?_,?_,hgap⟩
  · simpa only [HasMean, meanOverColors_three_cluster, Function.comp_def] using
      (ENNReal.continuous_ofReal.tendsto ρ⁻¹).comp h₁
  · simpa only [HasMean, meanOverColors_three_cluster, Function.comp_def] using
      (ENNReal.continuous_ofReal.tendsto σ⁻¹).comp h₂

end MO407222.Tiling
end MO407222_Window
section MO407222_Corners

namespace MO407222.Tiling

open Filter Finset OMA.S_mo_407222 MO407222.HexTile
open MO407222.Geometry
open scoped BigOperators Topology

private noncomputable def scaled (p : Site) : Point := ((p.1 : ℝ)/4, (p.2 : ℝ)/4)

private def hexCode : Fin 6 → Site :=
  ![(4,4), (8,-4), (4,-8), (-4,-4), (-8,4), (-4,8)]

private def cutCode : Fin 12 → Site :=
  ![(-5,-2), (-2,-5), (2,-7), (5,-7), (7,-5), (7,-2),
    (5,2), (2,5), (-2,7), (-5,7), (-7,5), (-7,2)]

private def triCode : Bool → Fin 3 → Site
  | false => ![(5,2), (5,5), (2,5)]
  | true => ![(7,7), (7,10), (10,7)]

private theorem hex_vertex_code (j : Fin 6) : hexV j = scaled (hexCode j) := by
  fin_cases j <;> norm_num [hexV, scaled, hexCode]

private theorem cut_vertex_code (j : Fin 12) : dodecV j = scaled (cutCode j) := by
  fin_cases j <;> norm_num [dodecV, dodecVq, scaled, cutCode]

private theorem tri_vertex_code (b : Bool) (j : Fin 3) :
    (if b then utriV j else triV j) = scaled (triCode b j) := by
  cases b <;> fin_cases j <;> norm_num [utriV, triV, scaled, triCode]

private def hexI (p : Site) : Prop :=
  |2*p.1+p.2| ≤ 12 ∧ |p.1+2*p.2| ≤ 12 ∧ |p.1-p.2| ≤ 12

private def cutI (p : Site) : Prop :=
  hexI p ∧ |p.1| ≤ 7 ∧ |p.2| ≤ 7 ∧ |p.1+p.2| ≤ 7

private def triI (b : Bool) (p : Site) : Prop :=
  if b then 7 ≤ p.1 ∧ 7 ≤ p.2 ∧ p.1+p.2 ≤ 17
  else p.1 ≤ 5 ∧ p.2 ≤ 5 ∧ 7 ≤ p.1+p.2

private def localCode (p d : Site) : Site := (p.1-12*d.1,p.2-12*d.2)

private def hexHit (p d : Site) : Prop := hexI (localCode p d)

private def cutHit (p : Site) : TruncCell → Prop
  | .inl d => cutI (localCode p d)
  | .inr (d,b) => triI b (localCode p d)

private instance (p : Site) : DecidablePred (hexHit p) := by
  intro d
  unfold hexHit hexI
  infer_instance

private instance (p : Site) : DecidablePred (cutHit p) := by
  rintro (d | ⟨d,b⟩)
  · unfold cutHit cutI hexI
    infer_instance
  · cases b <;> simp only [cutHit, triI, if_true, if_false, Bool.false_eq_true] <;> infer_instance

private def axis : Finset ℤ := {-1,0,1}
private def nearby : Finset Site := axis ×ˢ axis
private def nearbyCut : Finset TruncCell := nearby.disjSum (nearby ×ˢ (univ : Finset Bool))

private def hexHits (p : Site) : Finset Site := nearby.filter (hexHit p)
private def cutHits (p : Site) : Finset TruncCell := nearbyCut.filter (cutHit p)

set_option maxRecDepth 10000 in
private theorem hex_counts (j : Fin 6) : (hexHits (hexCode j)).card = 3 := by
  fin_cases j <;> decide

set_option maxRecDepth 10000 in
private theorem cut_counts (j : Fin 12) : (cutHits (cutCode j)).card = 3 := by
  fin_cases j <;> decide

set_option maxRecDepth 10000 in
private theorem tri_counts (b : Bool) (j : Fin 3) : (cutHits (triCode b j)).card = 3 := by
  cases b <;> fin_cases j <;> decide

private theorem abs_quarter (a b : ℤ) :
    |(a : ℝ)/4| ≤ (b : ℝ)/4 ↔ |a| ≤ b := by
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4),
    div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 4), ← Int.cast_abs, Int.cast_le]

private theorem le_quarter (a b : ℤ) :
    (a : ℝ)/4 ≤ (b : ℝ)/4 ↔ a ≤ b := by
  rw [div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 4), Int.cast_le]

private theorem scaled_hex_iff (p : Site) : hex (scaled p).1 (scaled p).2 ↔ hexI p := by
  have h₁ : 2*(scaled p).1+(scaled p).2 = ((2*p.1+p.2 : ℤ) : ℝ)/4 := by
    simp only [scaled, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
    ring
  have h₂ : (scaled p).1+2*(scaled p).2 = ((p.1+2*p.2 : ℤ) : ℝ)/4 := by
    simp only [scaled, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
    ring
  have h₃ : (scaled p).1-(scaled p).2 = ((p.1-p.2 : ℤ) : ℝ)/4 := by
    simp only [scaled, Int.cast_sub]
    ring
  unfold hex hexI
  rw [h₁,h₂,h₃]
  have h : (3 : ℝ) = ((12 : ℤ) : ℝ)/4 := by norm_num
  rw [h, abs_quarter, abs_quarter, abs_quarter]

private theorem scaled_cut_iff (p : Site) : cutHex (scaled p).1 (scaled p).2 ↔ cutI p := by
  have hsum : (scaled p).1+(scaled p).2 = ((p.1+p.2 : ℤ) : ℝ)/4 := by
    simp only [scaled, Int.cast_add]
    ring
  unfold cutHex cutI
  rw [scaled_hex_iff, hsum]
  change hexI p ∧ |(p.1 : ℝ)/4| ≤ ((7 : ℤ) : ℝ)/4 ∧
    |(p.2 : ℝ)/4| ≤ ((7 : ℤ) : ℝ)/4 ∧ |((p.1+p.2 : ℤ) : ℝ)/4| ≤ ((7 : ℤ) : ℝ)/4 ↔ _
  rw [abs_quarter, abs_quarter, abs_quarter]

private theorem scaled_tri_iff (p : Site) (b : Bool) :
    (if b then upperTriangle (scaled p).1 (scaled p).2 else lowerTriangle (scaled p).1 (scaled p).2) ↔
      triI b p := by
  have hsum : (scaled p).1+(scaled p).2 = ((p.1+p.2 : ℤ) : ℝ)/4 := by
    simp only [scaled, Int.cast_add]
    ring
  cases b
  · simp only [Bool.false_eq_true, if_false, lowerTriangle, triI, hsum]
    change (p.1 : ℝ)/4 ≤ ((5 : ℤ) : ℝ)/4 ∧ (p.2 : ℝ)/4 ≤ ((5 : ℤ) : ℝ)/4 ∧
      ((7 : ℤ) : ℝ)/4 ≤ ((p.1+p.2 : ℤ) : ℝ)/4 ↔ _
    rw [le_quarter, le_quarter, le_quarter]
  · simp only [if_true, upperTriangle, lowerTriangle, triI]
    constructor
    · intro h
      have ha : ((7 : ℤ) : ℝ)/4 ≤ (p.1 : ℝ)/4 := by dsimp [scaled] at h; linarith
      have hb : ((7 : ℤ) : ℝ)/4 ≤ (p.2 : ℝ)/4 := by dsimp [scaled] at h; linarith
      have hs : ((p.1+p.2 : ℤ) : ℝ)/4 ≤ ((17 : ℤ) : ℝ)/4 := by rw [← hsum]; linarith
      exact ⟨(le_quarter _ _).mp ha, (le_quarter _ _).mp hb, (le_quarter _ _).mp hs⟩
    · rintro ⟨ha,hb,hs⟩
      have ha' := (le_quarter _ _).mpr ha
      have hb' := (le_quarter _ _).mpr hb
      have hs' := (le_quarter _ _).mpr hs
      rw [← hsum] at hs'
      dsimp [scaled] at *
      exact ⟨by linarith, by linarith, by linarith⟩

private theorem shifted_code (i d : Site) (p : Site) :
    hexShift i + scaled p - hexShift (d+i) = scaled (localCode p d) := by
  ext
  · simp only [hexShift, scaled, localCode, Prod.fst_add, Prod.fst_sub, Int.cast_add, Int.cast_sub,
      Int.cast_mul, Int.cast_ofNat]
    ring
  · simp only [hexShift, scaled, localCode, Prod.snd_add, Prod.snd_sub, Int.cast_add, Int.cast_sub,
      Int.cast_mul, Int.cast_ofNat]
    ring

private theorem hex_region_code (i d : Site) (p : Site) :
    hexShift i + scaled p ∈ (hexTiling.tile (d+i)).region ↔ hexHit p d := by
  rw [hex_region_eq]
  change hexAt (d+i) (hexShift i+scaled p) ↔ hexHit p d
  change hex (hexShift i+scaled p-hexShift (d+i)).1 (hexShift i+scaled p-hexShift (d+i)).2 ↔ _
  rw [shifted_code, scaled_hex_iff]
  rfl

private def translateSite (i : Site) : Site ≃ Site :=
  ⟨fun d => d+i, fun d => d-i, fun d => add_sub_cancel_right d i, fun d => sub_add_cancel d i⟩

private def translateCut (i : Site) : TruncCell ≃ TruncCell :=
  Equiv.sumCongr (translateSite i) (Equiv.prodCongr (translateSite i) (Equiv.refl Bool))

private theorem trunc_region_code (i : Site) (d : TruncCell) (p : Site) :
    hexShift i + scaled p ∈ (truncTiling.tile (translateCut i d)).region ↔ cutHit p d := by
  rcases d with d | ⟨d,b⟩
  · change hexShift i + scaled p ∈ (truncTiling.tile (.inl (d+i))).region ↔ _
    rw [cut_region_eq]
    change cutHex (hexShift i+scaled p-hexShift (d+i)).1 (hexShift i+scaled p-hexShift (d+i)).2 ↔ _
    rw [shifted_code, scaled_cut_iff]
    rfl
  · change hexShift i + scaled p ∈ (truncTiling.tile (.inr (d+i,b))).region ↔ _
    rw [triangle_region_eq]
    change (if b then upperTriangle (hexShift i+scaled p-hexShift (d+i)).1
      (hexShift i+scaled p-hexShift (d+i)).2 else lowerTriangle
      (hexShift i+scaled p-hexShift (d+i)).1 (hexShift i+scaled p-hexShift (d+i)).2) ↔ _
    rw [shifted_code, scaled_tri_iff]
    rfl

private def smallCode (p : Site) : Prop := |p.1| ≤ 10 ∧ |p.2| ≤ 10

private theorem hexI_small {p : Site} (h : hexI p) : smallCode p := by
  simp only [hexI, abs_le] at h
  simp only [smallCode, abs_le]
  omega

private theorem cutI_small {p : Site} (h : cutI p) : smallCode p := hexI_small h.1

private theorem triI_small {p : Site} {b : Bool} (h : triI b p) : smallCode p := by
  cases b <;> simp only [triI, if_false, if_true, Bool.false_eq_true] at h <;>
    simp only [smallCode, abs_le] <;> omega

private theorem hexCode_small (j : Fin 6) : smallCode (hexCode j) := by unfold smallCode; fin_cases j <;> decide
private theorem cutCode_small (j : Fin 12) : smallCode (cutCode j) := by unfold smallCode; fin_cases j <;> decide
private theorem triCode_small (b : Bool) (j : Fin 3) : smallCode (triCode b j) := by
  unfold smallCode
  cases b <;> fin_cases j <;> decide

private theorem nearby_of_codes {p d : Site} (hp : smallCode p) (hd : smallCode (localCode p d)) :
    d ∈ nearby := by
  simp only [smallCode, localCode, abs_le] at hp hd
  simp only [nearby, mem_product, axis, mem_insert, mem_singleton]
  omega

private theorem hexHits_iff {p i : Site} (hp : smallCode p) :
    i ∈ hexHits p ↔ hexHit p i := by
  rw [hexHits, mem_filter]
  exact ⟨And.right, fun hi => ⟨nearby_of_codes hp (hexI_small hi),hi⟩⟩

private theorem cutHits_iff {p : Site} {d : TruncCell} (hp : smallCode p) :
    d ∈ cutHits p ↔ cutHit p d := by
  rw [cutHits, mem_filter]
  refine ⟨And.right, fun hi => ⟨?_,hi⟩⟩
  rcases d with d | ⟨d,b⟩
  · exact inl_mem_disjSum.mpr (nearby_of_codes hp (cutI_small hi))
  · exact inr_mem_disjSum.mpr (mem_product.mpr ⟨nearby_of_codes hp (triI_small hi),mem_univ _⟩)

private theorem card_incident_via_finset {α : Type} (e : α ≃ α) (s : Finset α) {P : α → Prop}
    (h : ∀ d, d ∈ s ↔ P (e d)) : Nat.card {a // P a} = s.card := by
  let f : (↑s : Type) ≃ {a // P a} :=
    { toFun := fun d => ⟨e d.val,(h _).mp d.property⟩
      invFun := fun a => ⟨e.symm a.val,(h _).mpr (by simpa using a.property)⟩
      left_inv := fun d => Subtype.ext (e.symm_apply_apply d.val)
      right_inv := fun a => Subtype.ext (e.apply_symm_apply a.val) }
  rw [Nat.card_congr f.symm, Nat.card_eq_finsetCard]

private theorem hex_incidence_count (i p : Site) (hp : smallCode p) :
    Nat.card {c : hexTiling.Cell // hexShift i + scaled p ∈ (hexTiling.tile c).region} = (hexHits p).card := by
  apply card_incident_via_finset (translateSite i)
  intro d
  exact (hexHits_iff hp).trans (hex_region_code i d p).symm

private theorem cut_incidence_count (i p : Site) (hp : smallCode p) :
    Nat.card {c : truncTiling.Cell // hexShift i + scaled p ∈ (truncTiling.tile c).region} = (cutHits p).card := by
  apply card_incident_via_finset (translateCut i)
  intro d
  exact (cutHits_iff hp).trans (trunc_region_code i d p).symm

private theorem hex_corner_incident (i : hexTiling.Cell) (j : Fin (hexTiling.tile i).sideCount) :
    Nat.card {c : hexTiling.Cell // (hexTiling.tile i).polygon j ∈ (hexTiling.tile c).region} = 3 := by
  exact (congrArg (fun p : Point => Nat.card {c : hexTiling.Cell //
    hexShift i + p ∈ (hexTiling.tile c).region}) (hex_vertex_code j)).trans
    ((hex_incidence_count i _ (hexCode_small j)).trans (hex_counts j))

private theorem cut_corner_incident (i : truncTiling.Cell) (j : Fin (truncTiling.tile i).sideCount) :
    Nat.card {c : truncTiling.Cell // (truncTiling.tile i).polygon j ∈ (truncTiling.tile c).region} = 3 := by
  rcases i with i | ⟨i,b⟩
  · exact (congrArg (fun p : Point => Nat.card {c : truncTiling.Cell //
      hexShift i + p ∈ (truncTiling.tile c).region}) (cut_vertex_code j)).trans
      ((cut_incidence_count i _ (cutCode_small j)).trans (cut_counts j))
  · cases b
    · exact (congrArg (fun p : Point => Nat.card {c : truncTiling.Cell //
        hexShift i + p ∈ (truncTiling.tile c).region}) (tri_vertex_code false j)).trans
        ((cut_incidence_count i _ (triCode_small false j)).trans (tri_counts false j))
    · exact (congrArg (fun p : Point => Nat.card {c : truncTiling.Cell //
        hexShift i + p ∈ (truncTiling.tile c).region}) (tri_vertex_code true j)).trans
        ((cut_incidence_count i _ (triCode_small true j)).trans (tri_counts true j))

private theorem cornerMean_eq_three (T : PlaneTiling) (r : ℕ)
    (incidence : ∀ (i : T.Cell) (j : Fin (T.tile i).sideCount),
      Nat.card {c : T.Cell // (T.tile i).polygon j ∈ (T.tile c).region} = 3)
    (existsCorner : ∃ i ∈ T.window r, ∃ j : Fin (T.tile i).sideCount,
      (T.tile i).polygon j ∈ windowBox r) : T.cornerMean r = 3 := by
  classical
  let cells := T.window r
  let corners := (cells.biUnion fun i => univ.image (T.tile i).polygon.vertices).filter
    (fun x => x ∈ windowBox r)
  have corner_iff (x : Plane) : x ∈ corners ↔ x ∈ windowBox r ∧
      ∃ i ∈ cells, ∃ j : Fin (T.tile i).sideCount, (T.tile i).polygon j = x := by
    simp only [corners, mem_filter, mem_biUnion, mem_image, mem_univ, true_and, and_comm]
  have nonempty : corners.Nonempty := by
    obtain ⟨i,hi,j,hj⟩ := existsCorner
    exact ⟨(T.tile i).polygon j,(corner_iff _).mpr ⟨hj,i,hi,j,rfl⟩⟩
  have count (x : Plane) (hx : x ∈ corners) :
      (cells.filter fun i => x ∈ (T.tile i).region).card = 3 := by
    obtain ⟨hxWindow,i,_,j,rfl⟩ := (corner_iff x).mp hx
    apply (card_incident_via_finset (Equiv.refl T.Cell) _ ?_).symm.trans (incidence i j)
    intro d
    rw [mem_filter]
    exact ⟨And.right, fun hd => ⟨(mem_window_iff T r d).mpr ⟨_,hd,hxWindow⟩,hd⟩⟩
  change (∑ x ∈ corners, (((cells.filter fun i => x ∈ (T.tile i).region).card : ℕ) : ℚ)) /
    (corners.card : ℚ) = 3
  have sum_eq : (∑ x ∈ corners, (((cells.filter fun i => x ∈ (T.tile i).region).card : ℕ) : ℚ)) =
      ∑ _x ∈ corners, (3 : ℚ) := by
    apply sum_congr rfl
    intro x hx
    rw [count x hx]
    norm_num
  have card_ne : (corners.card : ℚ) ≠ 0 := by exact_mod_cast nonempty.card_ne_zero
  rw [sum_eq, sum_const, nsmul_eq_mul]
  field_simp

private theorem origin_square (m : ℕ) : squareSite m (0 : Site) := by
  change |(0 : ℤ)| ≤ (m : ℤ) ∧ |(0 : ℤ)| ≤ (m : ℤ)
  simp

private theorem hex_cornerMean_eq (r : ℕ) (hr : 2 ≤ r) : hexTiling.cornerMean r = 3 := by
  apply cornerMean_eq_three _ _ hex_corner_incident
  refine ⟨(0 : Site),(hex_window_sandwich r 0).1 (origin_square _),(0 : Fin 6),?_⟩
  change hexShift 0 + hexV 0 ∈ windowBox r
  have hr' : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  norm_num [hexV, hexShift, windowBox, Set.mem_Icc, Prod.le_def]
  exact ⟨by linarith, by omega⟩

private theorem cut_cornerMean_eq (r : ℕ) (hr : 2 ≤ r) : truncTiling.cornerMean r = 3 := by
  apply cornerMean_eq_three _ _ cut_corner_incident
  refine ⟨.inl 0,(trunc_window_sandwich r (.inl 0)).1 (origin_square _),(0 : Fin 12),?_⟩
  change hexShift 0 + dodecV 0 ∈ windowBox r
  have hr' : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  norm_num [dodecV, dodecVq, hexShift, windowBox, Set.mem_Icc, Prod.le_def]
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

theorem hex_hasCornerMean : HasCornerMean hexTiling 3 := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with r hr
  rw [hex_cornerMean_eq r hr]
  norm_num

theorem trunc_hasCornerMean : HasCornerMean truncTiling 3 := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with r hr
  rw [cut_cornerMean_eq r hr]
  norm_num

theorem cluster_not_determined_by_corners : ¬ DeterminedByCorners .cluster := by
  intro determined
  obtain ⟨x,y,hx,hy,hHex,hCut,gap⟩ := three_color_plane_cluster_gap
  have equal := determined 3 (by decide) hexTiling truncTiling 3 _ _
    hex_hasCornerMean trunc_hasCornerMean hHex hCut
  have realEqual := congrArg ENNReal.toReal equal
  rw [ENNReal.toReal_ofReal hx.le, ENNReal.toReal_ofReal hy.le] at realEqual
  linarith

end MO407222.Tiling
end MO407222_Corners
section MO407222_Periodic

namespace MO407222

open Filter Finset OMA.S_mo_407222 SimpleGraph
open scoped BigOperators Classical ENNReal Topology

theorem rootWindowSum_le_of_embedding (T U : PlaneTiling) (k : ℕ) [NeZero k] {r s : ℕ}
    (e : T.patch r →g U.patch s) (he : Function.Injective e) (v : T.window r) :
    rootWindowSum T k v.val r ≤ rootWindowSum U k (e v).val s := by
  unfold rootWindowSum
  rw [dif_pos v.property, dif_pos (e v).property]
  exact ENNReal.ofReal_le_ofReal (by exact_mod_cast finite_rootAverage_le_of_hom e he k v)

theorem rootWindowSum_le_of_window_subset (T U : PlaneTiling) (k : ℕ) [NeZero k] {r s : ℕ}
    (e : T.dual →g U.dual) (he : Function.Injective e)
    (hwin : ∀ v ∈ T.window r, e v ∈ U.window s) (v : T.Cell) :
    rootWindowSum T k v r ≤ rootWindowSum U k (e v) s := by
  by_cases hv : v ∈ T.window r
  · let f : T.patch r →g U.patch s := ⟨fun w => ⟨e w.val,hwin _ w.property⟩, fun h => e.map_adj h⟩
    exact rootWindowSum_le_of_embedding T U k f (fun _ _ h => Subtype.ext (he (congrArg Subtype.val h))) ⟨v,hv⟩
  · unfold rootWindowSum
    rw [dif_neg hv]
    exact zero_le

theorem rootWindowSum_mono (T : PlaneTiling) (k : ℕ) [NeZero k] (v : T.Cell) :
    Monotone (rootWindowSum T k v) :=
  fun _ _ h => rootWindowSum_le_of_window_subset T T k ⟨id, fun h' => h'⟩ Function.injective_id
    (fun _ hv => window_mono T h hv) v

theorem card_latticeSquare (r : ℕ) : (latticeSquare r).card = (2*r+1)^2 := by
  have hc : (Icc (-(r : ℤ)) (r : ℤ)).card = 2*r+1 := by rw [Int.card_Icc]; omega
  rw [latticeSquare, card_product, hc, pow_two]

structure LatticeWindows (T : PlaneTiling) (A : Type) where
  index : ((ℤ × ℤ) × A) ≃ T.Cell
  adjTranslate : ∀ (u : ℤ × ℤ) (x y : (ℤ × ℤ) × A),
    T.dual.Adj (index x) (index y) → T.dual.Adj (index (x.1+u,x.2)) (index (y.1+u,y.2))
  inner : ∀ r : ℕ, 1 ≤ r/3 → ∀ x : (ℤ × ℤ) × A,
    x.1 ∈ latticeSquare (r/3-1) → index x ∈ T.window r
  outer : ∀ r : ℕ, ∀ x : (ℤ × ℤ) × A,
    index x ∈ T.window r → x.1 ∈ latticeSquare (r/3+2)

namespace LatticeWindows

variable {T : PlaneTiling} {A : Type} (P : LatticeWindows T A)

private def shiftHom (u : ℤ × ℤ) : T.dual →g T.dual :=
  ⟨fun x => P.index ((P.index.symm x).1+u,(P.index.symm x).2), fun {x y} h => by
    apply P.adjTranslate
    simpa using h⟩

private theorem shiftHom_injective (u : ℤ × ℤ) : Function.Injective (P.shiftHom u) := by
  intro x y h
  apply P.index.symm.injective
  have eq := P.index.injective h
  have hfst : (P.index.symm x).1 + u = (P.index.symm y).1 + u := congrArg Prod.fst eq
  have hsnd := congrArg (@Prod.snd (ℤ × ℤ) A) eq
  exact Prod.ext (add_right_cancel hfst) hsnd

private theorem shiftHom_index (u : ℤ × ℤ) (x : (ℤ × ℤ) × A) :
    P.shiftHom u (P.index x) = P.index (x.1+u,x.2) := by simp [shiftHom]

private theorem shift_win {r s : ℕ} {u : ℤ × ℤ} (hrs : r/3+3 ≤ s/3)
    (hu : u ∈ latticeSquare (s/3-(r/3+3))) (x : T.Cell) (hx : x ∈ T.window r) :
    P.shiftHom u x ∈ T.window s := by
  let z := P.index.symm x
  have hz := P.outer r z (by simpa [z] using hx)
  change P.index (z.1+u,z.2) ∈ T.window s
  apply P.inner s (by omega)
  simp only [mem_latticeSquare, abs_le] at hz hu ⊢
  simp only [Prod.fst_add, Prod.snd_add]
  omega

theorem rootWindowSum_le_interior (k : ℕ) [NeZero k] {r s : ℕ} {u : ℤ × ℤ}
    (hrs : r/3+3 ≤ s/3) (hu : u ∈ latticeSquare (s/3-(r/3+3))) (a : A) :
    rootWindowSum T k (P.index (0,a)) r ≤ rootWindowSum T k (P.index (u,a)) s := by
  have h := rootWindowSum_le_of_window_subset T T k (P.shiftHom u) (P.shiftHom_injective u)
    (P.shift_win hrs hu) (P.index (0,a))
  simpa only [P.shiftHom_index, zero_add] using h

private theorem rootMean_le_shift (k : ℕ) [NeZero k] (x : (ℤ × ℤ) × A) (u : ℤ × ℤ) :
    rootMean T k (P.index x) ≤ rootMean T k (P.index (x.1+u,x.2)) := by
  rw [rootMean_eq_iSup_rootWindowSum, rootMean_eq_iSup_rootWindowSum]
  apply iSup_le
  intro r
  let m := u.1.natAbs + u.2.natAbs
  let s := 3*(r/3+3+m)
  have hs : s/3 = r/3+3+m := by simp [s]
  have hu : u ∈ latticeSquare (s/3-(r/3+3)) := by
    rw [hs, Nat.add_sub_cancel_left, mem_latticeSquare]
    exact ⟨by rw [← Int.natCast_natAbs]; exact_mod_cast Nat.le_add_right u.1.natAbs u.2.natAbs,
      by rw [← Int.natCast_natAbs]; exact_mod_cast Nat.le_add_left u.2.natAbs u.1.natAbs⟩
  apply le_iSup_of_le s
  have h := rootWindowSum_le_of_window_subset T T k (P.shiftHom u) (P.shiftHom_injective u)
    (P.shift_win (by omega) hu) (P.index x)
  simpa only [P.shiftHom_index] using h

theorem rootMean_eq_representative (k : ℕ) [NeZero k] (u : ℤ × ℤ) (a : A) :
    rootMean T k (P.index (u,a)) = rootMean T k (P.index (0,a)) := by
  refine le_antisymm ?_ ?_
  · simpa using P.rootMean_le_shift k (u,a) (-u)
  · simpa using P.rootMean_le_shift k (0,a) u

private theorem window_radius_tendsto : Tendsto (fun r : ℕ => r/3) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop (3*b)] with r hr
  omega

private theorem lattice_ratio_tendsto (a b : ℕ) :
    Tendsto (fun r : ℕ => ((latticeSquare (r/3-a)).card : ℝ) / (latticeSquare (r/3+b)).card) atTop (𝓝 1) := by
  have hlarge : Tendsto (fun r : ℕ => 2*(r/3+b)+1) atTop atTop :=
    tendsto_atTop_mono (fun r => by omega) window_radius_tendsto
  have hc := (tendsto_const_div_atTop_nhds_zero_nat (2*((a : ℝ)+b))).comp hlarge
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hc
  have h' : Tendsto (fun r : ℕ => (1 - 2*((a : ℝ)+b)/((2*(r/3+b)+1 : ℕ) : ℝ))^2) atTop (𝓝 1) := by
    simpa only [Function.comp_def, sub_zero, one_pow] using h.pow 2
  apply h'.congr'
  filter_upwards [eventually_ge_atTop (3*a)] with r hr
  simp only [card_latticeSquare, Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, ← div_pow]
  congr 1
  have hle : a ≤ r/3 := by omega
  rw [Nat.cast_sub hle]
  field_simp
  ring

private noncomputable def periodic_grid [Fintype A] (r : ℕ) : Finset T.Cell :=
  ((latticeSquare r) ×ˢ (univ : Finset A)).map P.index.toEmbedding

private theorem mem_grid [Fintype A] (r : ℕ) (v : T.Cell) : v ∈ P.periodic_grid r ↔
    (P.index.symm v).1 ∈ latticeSquare r := by
  simp [periodic_grid, mem_map_equiv, mem_product]

private theorem card_grid [Fintype A] (r : ℕ) : (P.periodic_grid r).card =
    (latticeSquare r).card * Fintype.card A := by simp [periodic_grid]

private theorem sum_grid [Fintype A] (r : ℕ) (f : A → ℝ) :
    (∑ v ∈ P.periodic_grid r, f (P.index.symm v).2) = ((latticeSquare r).card : ℝ) * ∑ a : A, f a := by
  rw [periodic_grid, sum_map, sum_product]
  simp only [Equiv.coe_toEmbedding, Equiv.symm_apply_apply, sum_const, nsmul_eq_mul]

private theorem pos_card_square (r : ℕ) : (0 : ℝ) < (latticeSquare r).card := by
  rw [card_latticeSquare]
  positivity

private theorem inner_subset [Fintype A] {n r : ℕ} (hn : 1 ≤ n) (hr : n ≤ r/3) :
    P.periodic_grid (r/3-n) ⊆ T.window r := by
  intro v hv
  have hs := (P.mem_grid _ _).mp hv
  rw [mem_latticeSquare] at hs
  have hbd : ((r/3-n : ℕ) : ℤ) ≤ ((r/3-1 : ℕ) : ℤ) := by exact_mod_cast (show r/3-n ≤ r/3-1 by omega)
  have := P.inner r (by omega) (P.index.symm v) ((mem_latticeSquare _ _).mpr ⟨hs.1.trans hbd,hs.2.trans hbd⟩)
  simpa using this

private theorem subset_outer [Fintype A] (r : ℕ) : T.window r ⊆ P.periodic_grid (r/3+2) := by
  intro v hv
  apply (P.mem_grid _ _).mpr
  exact P.outer r (P.index.symm v) (by simpa using hv)

private theorem rootWindowSum_le_rootMean (k : ℕ) [NeZero k] (v : T.Cell) (r : ℕ) :
    rootWindowSum T k v r ≤ rootMean T k v := by
  rw [rootMean_eq_iSup_rootWindowSum]
  exact le_iSup (rootWindowSum T k v) r

private noncomputable def windowAverage (k : ℕ) (r : ℕ) : ℝ :=
  (∑ v ∈ T.window r, (rootWindowSum T k v r).toReal) / (T.window r).card

private theorem rootWindowSum_ne_top (k : ℕ) (v : T.Cell) (r : ℕ) :
    rootWindowSum T k v r ≠ ∞ := by unfold rootWindowSum; split <;> simp

private theorem grid_average_lower [Fintype A] [Nonempty A] (k : ℕ) [NeZero k]
    (l r : ℕ) (hr : l/3+3 ≤ r/3) :
    ((latticeSquare (r/3-(l/3+3))).card : ℝ) / (latticeSquare (r/3+2)).card *
      ((∑ a : A, (rootWindowSum T k (P.index (0,a)) l).toReal) / Fintype.card A) ≤ windowAverage (T := T) k r := by
  let S := T.window r
  let m := r/3-(l/3+3)
  let M := r/3+2
  let f (a : A) := (rootWindowSum T k (P.index (0,a)) l).toReal
  let h (v : T.Cell) := (rootWindowSum T k v r).toReal
  have hlow : P.periodic_grid m ⊆ S := P.inner_subset (by omega) hr
  have hhi : S ⊆ P.periodic_grid M := P.subset_outer r
  have hf (v : T.Cell) (hv : v ∈ P.periodic_grid m) : f (P.index.symm v).2 ≤ h v := by
    have h' := P.rootWindowSum_le_interior k hr ((P.mem_grid m v).mp hv) (P.index.symm v).2
    rw [Prod.eta, Equiv.apply_symm_apply] at h'
    exact ENNReal.toReal_mono (rootWindowSum_ne_top k v r) h'
  have hn : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos (α := A)
  have hlo : (0 : ℝ) < (latticeSquare m).card := pos_card_square m
  have hloCard : ((latticeSquare m).card : ℝ) * Fintype.card A ≤ (S.card : ℝ) := by
    exact_mod_cast (P.card_grid m ▸ card_le_card hlow)
  have hhiCard : (S.card : ℝ) ≤ ((latticeSquare M).card : ℝ) * Fintype.card A := by
    exact_mod_cast (P.card_grid M ▸ card_le_card hhi)
  have hSc : (0 : ℝ) < S.card := (mul_pos hlo hn).trans_le hloCard
  have hloSum : ((latticeSquare m).card : ℝ) * (∑ a, f a) ≤ ∑ v ∈ S, h v := by
    rw [← P.sum_grid]
    exact (sum_le_sum hf).trans (sum_le_sum_of_subset_of_nonneg hlow (fun _ _ _ => ENNReal.toReal_nonneg))
  change ((latticeSquare m).card : ℝ) / (latticeSquare M).card * ((∑ a, f a) / Fintype.card A) ≤
    (∑ v ∈ S, h v) / S.card
  rw [div_mul_div_comm]
  exact (div_le_div_of_nonneg_left (mul_nonneg hlo.le (sum_nonneg fun _ _ => ENNReal.toReal_nonneg)) hSc
    hhiCard).trans (div_le_div_of_nonneg_right hloSum hSc.le)

private theorem grid_average_bounds [Fintype A] [Nonempty A] (k : ℕ) [NeZero k]
    (hfinite : ∀ a : A, rootMean T k (P.index (0,a)) ≠ ∞) (l r : ℕ) (hr : l/3+3 ≤ r/3) :
    let inner : ℝ := (latticeSquare (r/3-(l/3+3))).card
    let outer : ℝ := (latticeSquare (r/3+2)).card
    let lower := (∑ a : A, (rootWindowSum T k (P.index (0,a)) l).toReal) / Fintype.card A
    let upper := (∑ a : A, (rootMean T k (P.index (0,a))).toReal) / Fintype.card A
    inner / outer * lower ≤ windowAverage (T := T) k r ∧
      windowAverage (T := T) k r ≤ outer / inner * upper := by
  let S := T.window r
  let m := r/3-(l/3+3)
  let M := r/3+2
  let f (a : A) := (rootWindowSum T k (P.index (0,a)) l).toReal
  let g (a : A) := (rootMean T k (P.index (0,a))).toReal
  let h (v : T.Cell) := (rootWindowSum T k v r).toReal
  have hlow : P.periodic_grid m ⊆ S := P.inner_subset (by omega) hr
  have hhi : S ⊆ P.periodic_grid M := P.subset_outer r
  have hg (v : T.Cell) : h v ≤ g (P.index.symm v).2 := by
    have h' := P.rootMean_eq_representative k (P.index.symm v).1 (P.index.symm v).2
    rw [Prod.eta, Equiv.apply_symm_apply] at h'
    exact ENNReal.toReal_mono (hfinite _) ((rootWindowSum_le_rootMean k v r).trans_eq h')
  have hn : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos (α := A)
  have hlo : (0 : ℝ) < (latticeSquare m).card := pos_card_square m
  have hho : (0 : ℝ) < (latticeSquare M).card := pos_card_square M
  have hloCard : ((latticeSquare m).card : ℝ) * Fintype.card A ≤ (S.card : ℝ) := by
    exact_mod_cast (P.card_grid m ▸ card_le_card hlow)
  have hSc : (0 : ℝ) < S.card := (mul_pos hlo hn).trans_le hloCard
  change ((latticeSquare m).card : ℝ) / (latticeSquare M).card * ((∑ a, f a) / Fintype.card A) ≤
      (∑ v ∈ S, h v) / S.card ∧ (∑ v ∈ S, h v) / S.card ≤
      ((latticeSquare M).card : ℝ) / (latticeSquare m).card * ((∑ a, g a) / Fintype.card A)
  constructor
  · exact P.grid_average_lower k l r hr
  · have hhiSum : (∑ v ∈ S, h v) ≤ ((latticeSquare M).card : ℝ) * ∑ a, g a := by
      rw [← P.sum_grid]
      exact (sum_le_sum fun v _ => hg v).trans
        (sum_le_sum_of_subset_of_nonneg hhi (fun _ _ _ => ENNReal.toReal_nonneg))
    rw [div_mul_div_comm]
    exact (div_le_div_of_nonneg_right hhiSum hSc.le).trans
      (div_le_div_of_nonneg_left (mul_nonneg hho.le (sum_nonneg fun _ _ => ENNReal.toReal_nonneg))
        (mul_pos hlo hn) hloCard)

include P in
private theorem ofReal_windowAverage_eq [Nonempty A] (k : ℕ) [NeZero k] (r : ℕ) (hr : 1 ≤ r/3) :
    ENNReal.ofReal (windowAverage (T := T) k r) = ENNReal.ofReal (meanOverColors .cell (T.patch r) k : ℝ) := by
  let S := T.window r
  obtain ⟨a⟩ := (inferInstance : Nonempty A)
  have hS : S.Nonempty := ⟨P.index (0,a), P.inner r hr (0,a) (by simp)⟩
  have hCard : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  rw [windowAverage, ENNReal.ofReal_div_of_pos hCard, ENNReal.ofReal_sum_of_nonneg (by
    intro v _; exact ENNReal.toReal_nonneg), ENNReal.ofReal_natCast, cell_window_mean_eq_average T k r hS]
  simp only [ENNReal.ofReal_toReal (rootWindowSum_ne_top k _ r)]
  rfl

theorem hasMean_cell [Fintype A] [Nonempty A] (k : ℕ) [NeZero k]
    (hfinite : ∀ a : A, rootMean T k (P.index (0,a)) ≠ ∞) :
    HasMean T .cell k (ENNReal.ofReal ((∑ a : A, (rootMean T k (P.index (0,a))).toReal) / Fintype.card A)) := by
  let x := (∑ a : A, (rootMean T k (P.index (0,a))).toReal) / (Fintype.card A : ℝ)
  let repWindow (l : ℕ) := (∑ a : A, (rootWindowSum T k (P.index (0,a)) l).toReal) / (Fintype.card A : ℝ)
  have hRep (a : A) : Tendsto (fun l => (rootWindowSum T k (P.index (0,a)) l).toReal) atTop
      (𝓝 (rootMean T k (P.index (0,a))).toReal) := by
    apply (ENNReal.tendsto_toReal (hfinite a)).comp
    rw [rootMean_eq_iSup_rootWindowSum]
    exact tendsto_atTop_iSup (rootWindowSum_mono T k (P.index (0,a)))
  have hRepWindow : Tendsto repWindow atTop (𝓝 x) :=
    (tendsto_finsetSum univ (fun a _ => hRep a)).div_const _
  have hAvg : Tendsto (windowAverage (T := T) k) atTop (𝓝 x) := by
    apply tendsto_order.2
    constructor
    · intro y hy
      obtain ⟨l,hl⟩ := ((tendsto_order.mp hRepWindow).1 y hy).exists
      have ht : Tendsto (fun r : ℕ => ((latticeSquare (r/3-(l/3+3))).card : ℝ) /
          (latticeSquare (r/3+2)).card * repWindow l) atTop (𝓝 (repWindow l)) := by
        simpa only [one_mul] using (lattice_ratio_tendsto (l/3+3) 2).mul
          (tendsto_const_nhds (x := repWindow l))
      filter_upwards [(tendsto_order.mp ht).1 y hl, window_radius_tendsto.eventually_ge_atTop (l/3+3)]
        with r hy' hr
      exact hy'.trans_le (P.grid_average_bounds k hfinite l r hr).1
    · intro y hy
      have ht : Tendsto (fun r : ℕ => ((latticeSquare (r/3+2)).card : ℝ) /
          (latticeSquare (r/3-3)).card * x) atTop (𝓝 x) := by
        have hInv := (lattice_ratio_tendsto 3 2).inv₀ (by norm_num)
        simpa only [one_mul, inv_one, inv_div] using hInv.mul (tendsto_const_nhds (x := x))
      filter_upwards [(tendsto_order.mp ht).2 y hy, window_radius_tendsto.eventually_ge_atTop 3] with r hy' hr
      exact (P.grid_average_bounds k hfinite 0 r hr).2.trans_lt hy'
  have hlim := (ENNReal.continuous_ofReal.tendsto x).comp hAvg
  unfold HasMean
  apply hlim.congr'
  filter_upwards [window_radius_tendsto.eventually_ge_atTop 1] with r hr
  exact P.ofReal_windowAverage_eq k r hr

theorem hasMean_cell_top [Fintype A] [Nonempty A] (k : ℕ) [NeZero k] (a : A)
    (ha : rootMean T k (P.index (0,a)) = ∞) : HasMean T .cell k ∞ := by
  have hn : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos (α := A)
  have hAvg : Tendsto (windowAverage (T := T) k) atTop atTop := by
    apply tendsto_atTop.2
    intro x
    let z := max x 0 + 1
    have hxz : x < z := by dsimp [z]; linarith [le_max_left x 0]
    have hz : 0 ≤ z := by dsimp [z]; linarith [le_max_right x 0]
    have hb : ENNReal.ofReal (z * Fintype.card A) < rootMean T k (P.index (0,a)) := by simp [ha]
    rw [rootMean_eq_iSup_rootWindowSum, lt_iSup_iff] at hb
    obtain ⟨l,hl⟩ := hb
    have hl' := ENNReal.toReal_strict_mono (rootWindowSum_ne_top k (P.index (0,a)) l) hl
    rw [ENNReal.toReal_ofReal (mul_nonneg hz hn.le)] at hl'
    let lower := (∑ b : A, (rootWindowSum T k (P.index (0,b)) l).toReal) / (Fintype.card A : ℝ)
    have hLower : x < lower := hxz.trans ((lt_div_iff₀ hn).mpr (hl'.trans_le
      (single_le_sum (f := fun b : A => (rootWindowSum T k (P.index (0,b)) l).toReal)
        (fun _ _ => ENNReal.toReal_nonneg) (mem_univ a))))
    have ht : Tendsto (fun r : ℕ => ((latticeSquare (r/3-(l/3+3))).card : ℝ) /
        (latticeSquare (r/3+2)).card * lower) atTop (𝓝 lower) := by
      simpa only [one_mul] using (lattice_ratio_tendsto (l/3+3) 2).mul (tendsto_const_nhds (x := lower))
    filter_upwards [(tendsto_order.mp ht).1 x hLower, window_radius_tendsto.eventually_ge_atTop (l/3+3)]
      with r hr' hr
    exact hr'.le.trans (P.grid_average_lower k l r hr)
  unfold HasMean
  apply (ENNReal.tendsto_ofReal_atTop.comp hAvg).congr'
  filter_upwards [window_radius_tendsto.eventually_ge_atTop 1] with r hr
  exact P.ofReal_windowAverage_eq k r hr

include P in

theorem hasMean_cell_spatialAnswer [Fintype A] [Nonempty A] (k : ℕ) [NeZero k] :
    HasMean T .cell k (spatialAnswer T .cell k) := by
  by_cases h : ∀ a, rootMean T k (P.index (0,a)) ≠ ∞
  · exact hasMean_spatialAnswer_of_hasMean T .cell k (P.hasMean_cell k h)
  · push Not at h
    obtain ⟨a,ha⟩ := h
    exact hasMean_spatialAnswer_of_hasMean T .cell k (P.hasMean_cell_top k a ha)

end LatticeWindows

end MO407222
end MO407222_Periodic
section MO407222_Cell

namespace MO407222.Tiling

open Finset MO407222.Geometry OMA.S_mo_407222 SimpleGraph
open scoped BigOperators Classical ENNReal

private abbrev neighborFintype {V U : Type} (G : SimpleGraph V) (e : V ≃ U) (nbr : U → Finset U)
    (h : ∀ v w, G.Adj v w ↔ e w ∈ nbr (e v)) (v : V) : Fintype (G.neighborSet v) :=
  Fintype.ofFinset ((nbr (e v)).map e.symm.toEmbedding) (fun w => by
    simpa only [mem_map_equiv, Equiv.symm_symm, mem_neighborSet] using (h v w).symm)

noncomputable local instance hexNeighborFintype (v : hexTiling.Cell) :
    Fintype (hexTiling.dual.neighborSet v) :=
  neighborFintype hexTiling.dual (Equiv.refl Site) baseNeighbors
    (fun i j => (hexTiling_dual_adj i j).trans (base_neighbors_iff i j).symm) v

noncomputable local instance cutNeighborFintype (v : truncTiling.Cell) :
    Fintype (truncTiling.dual.neighborSet v) :=
  neighborFintype truncTiling.dual tileIndex cutNeighbors truncTiling_dual_adj v

private theorem degree_eq_neighbors {V U : Type} (G : SimpleGraph V)
    [∀ v, Fintype (G.neighborSet v)] (e : V ≃ U) (nbr : U → Finset U)
    (adj : ∀ v w, G.Adj v w ↔ e w ∈ nbr (e v)) (v : V) : G.degree v = (nbr (e v)).card := by
  rw [← card_neighborFinset_eq_degree, ← card_map e.toEmbedding]
  congr 1
  ext w
  simp only [mem_map_equiv, mem_neighborFinset, adj, Equiv.apply_symm_apply]

private def shortEstimate {U : Type} [DecidableEq U] (nbr : U → Finset U) (v : U) : ℚ :=
  1 + (nbr v).card * (30 : ℚ)⁻¹ +
    ∑ w ∈ (nbr v).biUnion nbr \ insert v (nbr v), (30 : ℚ)⁻¹ * (1 - (1 - (30 : ℚ)⁻¹) ^
      ((nbr v) ∩ (nbr w)).card)

private theorem short_eq_estimate {V U : Type} [DecidableEq U] (G : SimpleGraph V)
    [∀ v, Fintype (G.neighborSet v)] (e : V ≃ U) (nbr : U → Finset U)
    (adj : ∀ v w, G.Adj v w ↔ e w ∈ nbr (e v)) (v : V) :
    shortPathMean G 30 3 v = ENNReal.ofReal (shortEstimate nbr (e v) : ℝ) := by
  let S := (nbr (e v)).biUnion nbr \ insert (e v) (nbr (e v))
  have hSec : (secondNeighbors G v).map e.toEmbedding = S := by
    ext w
    simp only [secondNeighbors, S, mem_map_equiv, mem_sdiff, mem_insert, mem_biUnion,
      mem_neighborFinset, adj, Equiv.apply_symm_apply]
    constructor
    · rintro ⟨⟨u,hvu,huw⟩,hn⟩
      exact ⟨⟨e u,hvu,huw⟩,fun h => hn (h.imp (fun hh => by simpa using congrArg e.symm hh) id)⟩
    · rintro ⟨⟨u,hvu,huw⟩,hn⟩
      refine ⟨⟨e.symm u, by simpa using hvu, by simpa using huw⟩,?_⟩
      exact fun h => hn (h.imp (fun h' => by simpa using congrArg e h') id)
  have hCom (w : V) : (commonNeighbors G v w).card = ((nbr (e v)) ∩ (nbr (e w))).card := by
    rw [← card_map e.toEmbedding]
    congr 1
    ext u
    simp only [commonNeighbors, mem_map_equiv, mem_inter, mem_neighborFinset, adj, Equiv.apply_symm_apply]
  have hPow (n : ℕ) : 0 ≤ (1 - (1 - (30 : ℝ)⁻¹) ^ n) := by
    exact sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))
  have hSum : ∀ w ∈ S, 0 ≤ (30 : ℝ)⁻¹ * (1 - (1 - (30 : ℝ)⁻¹) ^
      ((nbr (e v)) ∩ (nbr w)).card) := fun _ _ => mul_nonneg (by norm_num) (hPow _)
  rw [shortPathMean_three, degree_eq_neighbors G e nbr adj, shortEstimate]
  push_cast
  change _ = ENNReal.ofReal (1 + (nbr (e v)).card * (30 : ℝ)⁻¹ +
    ∑ w ∈ S, (30 : ℝ)⁻¹ * (1 - (1 - (30 : ℝ)⁻¹) ^ ((nbr (e v)) ∩ (nbr w)).card))
  rw [ENNReal.ofReal_add (by positivity) (sum_nonneg hSum),
    ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_sum_of_nonneg hSum,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_one,
    ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 30)]
  simp only [ENNReal.ofReal_ofNat]
  congr 1
  rw [← hSec, sum_map]
  apply sum_congr rfl
  intro w _
  rw [hCom, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_sub _ (by positivity),
    ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_sub _ (by norm_num), ENNReal.ofReal_one,
    ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 30), ENNReal.ofReal_ofNat]
  rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem estimates_at_representatives :
    shortEstimate baseNeighbors 0 = 1 + 6/30 + 18/900 - 6/27000 ∧
    shortEstimate cutNeighbors (.original 0) = 1 + 12/30 + 42/900 - 12/27000 ∧
    shortEstimate cutNeighbors (.inserted 0 false) = 1 + 3/30 + 27/900 - 6/27000 ∧
    shortEstimate cutNeighbors (.inserted 0 true) = 1 + 3/30 + 27/900 - 6/27000 := by
  decide +kernel

private theorem hex_degree (v : hexTiling.Cell) : hexTiling.dual.degree v ≤ 6 := by
  rw [degree_eq_neighbors hexTiling.dual (Equiv.refl Site) baseNeighbors
    (fun i j => (hexTiling_dual_adj i j).trans (base_neighbors_iff i j).symm)]
  exact card_image_le.trans (show directions.card ≤ 6 by decide)

private theorem cut_degree (v : truncTiling.Cell) : truncTiling.dual.degree v ≤ 12 := by
  rw [degree_eq_neighbors truncTiling.dual tileIndex cutNeighbors truncTiling_dual_adj]
  exact cutNeighbors_card_le _

theorem thirty_color_trunc_root_lower :
    (∑ b : Bool, rootMean truncTiling 30 (.inr (0,b))) + rootMean truncTiling 30 (.inl 0) ≥
      ENNReal.ofReal (3 + 18/30 + 96/900 - 24/27000) := by
  have lower (v : TruncCell) : ENNReal.ofReal ((shortEstimate cutNeighbors (tileIndex v)) : ℝ) ≤
      rootMean truncTiling 30 v := by
    exact le_of_eq_of_le (short_eq_estimate truncTiling.dual tileIndex cutNeighbors truncTiling_dual_adj v).symm
      ((reachability_mass_short_bounds truncTiling.dual 12 cut_degree 30 3 v).1.trans_eq
        (rootMean_eq_reachability_mass truncTiling 30 v).symm)
  rw [Fintype.sum_bool]
  refine le_trans ?_ (add_le_add (add_le_add (lower (.inr (0,true))) (lower (.inr (0,false)))) (lower (.inl 0)))
  change _ ≤ (ENNReal.ofReal ((shortEstimate cutNeighbors (.inserted 0 true)) : ℝ) +
    ENNReal.ofReal ((shortEstimate cutNeighbors (.inserted 0 false)) : ℝ)) +
    ENNReal.ofReal ((shortEstimate cutNeighbors (.original 0)) : ℝ)
  rw [estimates_at_representatives.2.2.2, estimates_at_representatives.2.2.1, estimates_at_representatives.2.1]
  push_cast
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

theorem thirty_color_hex_root_upper :
    rootMean hexTiling 30 (0 : Site) ≤ ENNReal.ofReal (1 + 6/30 + 18/900 - 6/27000 + 1/100) := by
  refine le_of_eq_of_le (rootMean_eq_reachability_mass hexTiling 30 (0 : Site)) ?_
  refine le_trans (reachability_mass_short_bounds hexTiling.dual 6 hex_degree 30 3 (0 : Site)).2 ?_
  have hShort := short_eq_estimate hexTiling.dual (Equiv.refl Site) baseNeighbors
    (fun i j => (hexTiling_dual_adj i j).trans (base_neighbors_iff i j).symm) (0 : Site)
  refine le_of_eq_of_le (congrArg (· + ((6 : ℝ≥0∞) / 30)^3 * (1 - (6 : ℝ≥0∞) / 30)⁻¹) hShort) ?_
  change ENNReal.ofReal ((shortEstimate baseNeighbors 0 : ℚ) : ℝ) +
    ((6 : ℝ≥0∞) / 30)^3 * (1 - (6 : ℝ≥0∞) / 30)⁻¹ ≤ _
  rw [estimates_at_representatives.1]
  push_cast
  have htail : ((6 : ℝ≥0∞) / 30)^3 * (1 - (6 : ℝ≥0∞) / 30)⁻¹ = ENNReal.ofReal (1/100) := by
    have h : (6 : ℝ≥0∞) / 30 = ENNReal.ofReal (6/30) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 30)]
      simp
    rw [h, ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub 1 (by norm_num), ← ENNReal.ofReal_inv_of_pos (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    norm_num
  rw [htail, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]

private theorem latticeNeighbors_translate (i j u : Site) (h : latticeNeighbors i j) :
    latticeNeighbors (i+u) (j+u) := by
  rw [latticeNeighbors_iff_directions] at h ⊢
  rwa [add_sub_add_right_eq_sub]

private theorem triangleNeighbors_translate (i j u : Site) (b : Bool) (h : triangleNeighbors i j b) :
    triangleNeighbors (i+u) (j+u) b := by
  obtain ⟨o,ho,he⟩ := (triangleNeighbors_iff_corners i j b).mp h
  apply (triangleNeighbors_iff_corners _ _ _).mpr
  exact ⟨o,ho,by rw [add_right_comm, he]⟩

private def hexIndex : (Site × Unit) ≃ hexTiling.Cell where
  toFun := Prod.fst
  invFun i := (i,())
  left_inv := by rintro ⟨i,⟨⟩⟩; rfl
  right_inv := fun _ => rfl

private def cutIndex : (Site × Option Bool) ≃ truncTiling.Cell where
  toFun
  | (i,none) => .inl i
  | (i,some b) => .inr (i,b)
  invFun
  | .inl i => (i,none)
  | .inr (i,b) => (i,some b)
  left_inv := by rintro ⟨i,a⟩; cases a <;> rfl
  right_inv := by rintro (i | ⟨i,b⟩) <;> rfl

private def hexWindows : LatticeWindows hexTiling Unit where
  index := hexIndex
  adjTranslate := fun u x y h => (hexTiling_dual_adj _ _).mpr
    (latticeNeighbors_translate x.1 y.1 u ((hexTiling_dual_adj _ _).mp h))
  inner := by
    intro r _ x hx
    have h := (mem_latticeSquare _ _).mp hx
    apply (hex_window_sandwich r x.1).1
    exact ⟨by omega, by omega⟩
  outer := by
    intro r x hx
    have h := (hex_window_sandwich r x.1).2 hx
    apply (mem_latticeSquare _ _).mpr
    obtain ⟨h₁,h₂⟩ := h
    exact ⟨by omega, by omega⟩

private def cutWindows : LatticeWindows truncTiling (Option Bool) where
  index := cutIndex
  adjTranslate := by
    rintro u ⟨i,b⟩ ⟨j,c⟩ h
    cases b <;> cases c
    · exact (cut_dual_original _ _).mpr (latticeNeighbors_translate i j u ((cut_dual_original i j).mp h))
    · exact ((cut_dual_triangle_original _ _ _).mpr
        (triangleNeighbors_translate j i u _ ((cut_dual_triangle_original j i _).mp h.symm))).symm
    · exact (cut_dual_triangle_original _ _ _).mpr
        (triangleNeighbors_translate i j u _ ((cut_dual_triangle_original i j _).mp h))
    · exact (cut_dual_no_triangles i j _ _ h).elim
  inner := by
    rintro r hr ⟨i,b⟩ hi
    change i ∈ latticeSquare (r/3-1) at hi
    obtain ⟨h₁,h₂⟩ := (mem_latticeSquare _ _).mp hi
    cases b
    · exact (trunc_window_sandwich r (.inl i)).1 ⟨by omega, by omega⟩
    · rw [abs_le] at h₁ h₂
      exact (trunc_window_sandwich r (.inr (i,_))).1 ⟨by omega, by omega, by omega, by omega⟩
  outer := by
    rintro r ⟨i,b⟩ hi
    change i ∈ latticeSquare (r/3+2)
    apply (mem_latticeSquare _ _).mpr
    cases b
    · exact (trunc_window_sandwich r (.inl i)).2 hi
    · obtain ⟨h₁,h₂,h₃,h₄⟩ := (trunc_window_sandwich r (.inr (i,_))).2 hi
      exact ⟨abs_le.mpr ⟨h₁,by omega⟩,abs_le.mpr ⟨h₃,by omega⟩⟩

private theorem rootMean_ne_top_of_degree_lt (T : PlaneTiling) [∀ v, Fintype (T.dual.neighborSet v)]
    (d k : ℕ) [NeZero k] (hd : d < k) (degreeBound : ∀ v, T.dual.degree v ≤ d) (v : T.Cell) :
    rootMean T k v ≠ ∞ := by
  have hlt : (d : ℝ≥0∞) / k < 1 := by
    rw [ENNReal.div_lt_iff (Or.inl (by simp [NeZero.ne k])) (Or.inl (by simp)), one_mul]
    exact_mod_cast hd
  apply ne_top_of_le_ne_top (ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hlt).ne')
  rw [rootMean_eq_reachability_mass]
  simpa [shortPathMean] using (reachability_mass_short_bounds T.dual d degreeBound k 0 v).2

theorem hex_cell_spatialAnswer (k : ℕ) [NeZero k] : HasMean hexTiling .cell k (spatialAnswer hexTiling .cell k) :=
  hexWindows.hasMean_cell_spatialAnswer k

theorem trunc_cell_spatialAnswer (k : ℕ) [NeZero k] : HasMean truncTiling .cell k (spatialAnswer truncTiling .cell k) :=
  cutWindows.hasMean_cell_spatialAnswer k

theorem thirty_color_plane_cell_gap : ∃ x y : ℝ, 0 ≤ x ∧ 0 ≤ y ∧
    HasMean hexTiling .cell 30 (ENNReal.ofReal x) ∧ HasMean truncTiling .cell 30 (ENNReal.ofReal y) ∧
      (148 : ℝ)/27000 ≤ y-x := by
  have hHex := rootMean_ne_top_of_degree_lt hexTiling 6 30 (by decide) hex_degree
  have hCut := rootMean_ne_top_of_degree_lt truncTiling 12 30 (by decide) cut_degree
  let x := (∑ a : Unit, (rootMean hexTiling 30 (hexWindows.index (0,a))).toReal) / (Fintype.card Unit : ℝ)
  let y := (∑ a : Option Bool, (rootMean truncTiling 30 (cutWindows.index (0,a))).toReal) /
    (Fintype.card (Option Bool) : ℝ)
  refine ⟨x,y,by positivity,by positivity,hexWindows.hasMean_cell 30 (fun _ => hHex _),
    cutWindows.hasMean_cell 30 (fun _ => hCut _),?_⟩
  have hx : x ≤ 1 + 6/30 + 18/900 - 6/27000 + 1/100 := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top thirty_color_hex_root_upper
    rw [ENNReal.toReal_ofReal (by norm_num)] at h
    dsimp only [x]
    rw [Fintype.sum_unique, Fintype.card_unique, Nat.cast_one, div_one]
    exact h
  have hy : 1 + 6/30 + 32/900 - 8/27000 ≤ y := by
    let a := rootMean truncTiling 30 (.inr (0,true))
    let b := rootMean truncTiling 30 (.inr (0,false))
    let c := rootMean truncTiling 30 (.inl 0)
    have ha : a ≠ ∞ := hCut _
    have hb : b ≠ ∞ := hCut _
    have hc : c ≠ ∞ := hCut _
    have hab := ENNReal.add_ne_top.mpr ⟨ha,hb⟩
    have h : ENNReal.ofReal (3 + 18/30 + 96/900 - 24/27000) ≤ a+b+c := by
      simpa only [Fintype.sum_bool] using thirty_color_trunc_root_lower
    have h' := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hab,hc⟩) h
    rw [ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_add hab hc, ENNReal.toReal_add ha hb] at h'
    dsimp only [y]
    rw [Fintype.sum_option, Fintype.sum_bool, show (Fintype.card (Option Bool) : ℝ) = 3 by simp]
    change _ ≤ (c.toReal + (a.toReal + b.toReal)) / 3
    linarith
  linarith

theorem cell_not_determined_by_corners : ¬ DeterminedByCorners .cell := by
  intro determined
  obtain ⟨x,y,hx,hy,hHex,hCut,gap⟩ := thirty_color_plane_cell_gap
  have equal := determined 30 (by decide) hexTiling truncTiling 3 _ _
    hex_hasCornerMean trunc_hasCornerMean hHex hCut
  have realEqual := congrArg ENNReal.toReal equal
  rw [ENNReal.toReal_ofReal hx, ENNReal.toReal_ofReal hy] at realEqual
  linarith

end MO407222.Tiling
end MO407222_Cell

open OMA.S_mo_407222 MO407222

theorem mo_407222_r1_h4 : OMA.R_mo_407222_R1.H4 := by
  exact ⟨fun T cells _ k _ s => meanOverColors_eq_edgeAverage (T.onCells cells) k s,
    fun T k _ v => rootMean_eq_iSup_rootWindowSum T k v,
    Tiling.cluster_not_determined_by_corners, Tiling.cell_not_determined_by_corners⟩

end

theorem OMA.solution : type_of% @OMA.S_mo_407222.main :=
  OMA.R_mo_407222_R1.main
    mo_407222_r1_h1
    mo_407222_r1_h2
    mo_407222_r1_h3
    mo_407222_r1_h4
