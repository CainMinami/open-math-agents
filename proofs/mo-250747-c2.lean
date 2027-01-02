import OMAStatements.S_mo_250747_c2

namespace IcosaSections
open OMA.S_mo_250747_c2

lemma golden : φ^2 = φ + 1 := by
  unfold φ
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]

lemma bounds : 3/2 < φ ∧ φ < 2 := by
  unfold φ
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  constructor <;> nlinarith [Real.sqrt_nonneg (5:ℝ)]

/- 在 Z[φ] 中只需保留 1 和 φ 的系数。 -/
structure Q where
  a : ℤ
  b : ℤ
  deriving DecidableEq

instance : Zero Q := ⟨⟨0,0⟩⟩
instance : One Q := ⟨⟨1,0⟩⟩
instance : Neg Q := ⟨fun x => ⟨-x.a,-x.b⟩⟩
instance : Add Q := ⟨fun x y => ⟨x.a+y.a,x.b+y.b⟩⟩
instance : Sub Q := ⟨fun x y => ⟨x.a-y.a,x.b-y.b⟩⟩
instance : Mul Q := ⟨fun x y =>
  ⟨x.a*y.a+x.b*y.b, x.a*y.b+x.b*y.a+x.b*y.b⟩⟩

def g : Q := ⟨0,1⟩
noncomputable def ev (x : Q) : ℝ := x.a + x.b*φ
@[simp] lemma ev_g : ev g = φ := by simp [ev,g]
@[simp] lemma ev_zero : ev 0 = 0 := by change ev ⟨0,0⟩ = _; simp [ev]
@[simp] lemma ev_one : ev 1 = 1 := by change ev ⟨1,0⟩ = _; simp [ev]
@[simp] lemma ev_neg (x : Q) : ev (-x) = -ev x := by
  change ev ⟨-x.a,-x.b⟩ = _
  simp [ev]; ring
@[simp] lemma ev_add (x y : Q) : ev (x+y) = ev x + ev y := by
  change ev ⟨x.a+y.a,x.b+y.b⟩ = _
  simp [ev]; ring
@[simp] lemma ev_sub (x y : Q) : ev (x-y) = ev x - ev y := by
  change ev ⟨x.a-y.a,x.b-y.b⟩ = _
  simp [ev]; ring
@[simp] lemma ev_mul (x y : Q) : ev (x*y) = ev x * ev y := by
  change ev ⟨x.a*y.a+x.b*y.b,x.a*y.b+x.b*y.a+x.b*y.b⟩ = _
  simp [ev]
  linear_combination -(x.b:ℝ)*y.b * golden

lemma vertex_ev (i : Fin 12) :
    (ev (vertex g i).1, ev (vertex g i).2.1, ev (vertex g i).2.2) = vertex φ i := by
  fin_cases i <;> simp [vertex]

lemma vol_ev (i j k l : Fin 12) :
    ev (vol g i j k (vertex g l)) = vol φ i j k (vertex φ l) := by
  simp only [vol, ev_add, ev_sub, ev_mul]
  rw [← vertex_ev i, ← vertex_ev j, ← vertex_ev k, ← vertex_ev l]

/- 若 A、B 处有向体积为 a、b，交点参数为 a/(a-b)。逐个检查
   220 个无序三元组，交叉相乘以避免除法。 -/
set_option maxHeartbeats 4000000 in
lemma table :
    ∀ i j k : Fin 12, i < j → j < k →
    let a := vol g i j k (vertex g 0)
    let b := vol g i j k (vertex g 2)
    let d := a-b
    a = b ∨ a = -g*d ∨ a = (1-g)*d ∨ a = 0 ∨ a = (1+1-g)*d ∨
      a+a = d ∨ a = (g-1)*d ∨ a = d ∨ a = g*d ∨ a = (1+g)*d := by
  decide +kernel

lemma axis_eq (i j k : Fin 12) (x : ℝ) :
    vol φ i j k (pos x 0) =
    vol φ i j k (vertex φ 0) - x * (vol φ i j k (vertex φ 0) - vol φ i j k (vertex φ 2)) := by
  have ha : vertex φ 0 = (0,1,φ) := rfl
  have hb : vertex φ 2 = (0,-1,φ) := rfl
  rw [ha, hb]
  simp only [pos,vol]
  ring

lemma cube : φ^3 = 2*φ + 1 := by
  linear_combination (φ+1)*golden

lemma v0 : vertex φ 0 = (0,1,φ) := rfl
lemma v1 : vertex φ 1 = (0,1,-φ) := rfl
lemma v2 : vertex φ 2 = (0,-1,φ) := rfl
lemma v3 : vertex φ 3 = (0,-1,-φ) := rfl
lemma v4 : vertex φ 4 = (1,φ,0) := rfl
lemma v5 : vertex φ 5 = (1,-φ,0) := rfl
lemma v6 : vertex φ 6 = (-1,φ,0) := rfl
lemma v7 : vertex φ 7 = (-1,-φ,0) := rfl
lemma v8 : vertex φ 8 = (φ,0,1) := rfl
lemma v9 : vertex φ 9 = (-φ,0,1) := rfl
lemma v10 : vertex φ 10 = (φ,0,-1) := rfl

set_option maxHeartbeats 1500000 in
lemma cuts (x : ℝ) : onSection x 0 ↔
      x = -φ ∨ x = 1-φ ∨ x = 0 ∨ x = 2-φ ∨ x = 1/2 ∨
      x = φ-1 ∨ x = 1 ∨ x = φ ∨ x = 1+φ := by
  constructor
  · rintro ⟨i,j,k,hij,hjk,hne,hx⟩
    rw [axis_eq, sub_eq_zero] at hx
    have hd := sub_ne_zero.mpr hne
    rcases table i j k hij hjk with h|h|h|h|h|h|h|h|h|h
    all_goals
      have he := congrArg ev h
      simp only [ev_add, ev_sub, ev_mul, ev_neg, ev_g, ev_zero, ev_one, vol_ev] at he
    · exact (hne he).elim
    · left; apply mul_right_cancel₀ hd; exact hx.symm.trans he
    · right; left; apply mul_right_cancel₀ hd; exact hx.symm.trans he
    · right; right; left; apply mul_right_cancel₀ hd; rw [← hx, zero_mul, he]
    · iterate 3 right
      left; apply mul_right_cancel₀ hd; rw [← hx]; linarith only [he]
    · iterate 4 right
      left
      apply mul_right_cancel₀ hd; rw [← hx]; linarith only [he]
    · iterate 5 right
      left
      apply mul_right_cancel₀ hd; exact hx.symm.trans he
    · iterate 6 right
      left
      apply mul_right_cancel₀ hd; rw [← hx, one_mul]; exact he
    · iterate 7 right
      left
      apply mul_right_cancel₀ hd; exact hx.symm.trans he
    · iterate 8 right
      apply mul_right_cancel₀ hd; exact hx.symm.trans he
  · rintro (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;>
      [ refine ⟨1,4,10, by decide, by decide, ?_, ?_⟩;
        refine ⟨1,4,6, by decide, by decide, ?_, ?_⟩;
        refine ⟨0,1,4, by decide, by decide, ?_, ?_⟩;
        refine ⟨3,8,9, by decide, by decide, ?_, ?_⟩;
        refine ⟨8,9,10, by decide, by decide, ?_, ?_⟩;
        refine ⟨1,8,9, by decide, by decide, ?_, ?_⟩;
        refine ⟨1,2,4, by decide, by decide, ?_, ?_⟩;
        refine ⟨3,5,7, by decide, by decide, ?_, ?_⟩;
        refine ⟨1,5,7, by decide, by decide, ?_, ?_⟩ ]
    all_goals norm_num [vol, pos, v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10]
    all_goals linarith only [bounds.1,bounds.2,golden,cube]

lemma bisector (y : ℝ) : onSection (1/2) y := by
  refine ⟨8,9,10, by decide, by decide, ?_, ?_⟩
  all_goals norm_num [vol, pos, v0,v2,v8,v9,v10] <;> linarith only [bounds.1,bounds.2,golden,cube]

lemma triangular {μ x y : ℝ} (hm : 0 < μ) (hm' : μ < 1) (hy : y ≠ 0) :
    equilibrium μ x y ↔ x = 1/2 ∧ (y = 1 ∨ y = -1) := by
  constructor
  · rintro ⟨r,s,hr,hs,hr2,hs2,fx,fy⟩
    have f : 1 - (1-μ)/r^3 - μ/s^3 = 0 := by
      apply (mul_eq_zero.mp (show y * (1 - (1-μ)/r^3 - μ/s^3) = 0 by
        linear_combination fy)).resolve_left hy
    have es : μ * (1/s^3 - 1) = 0 := by
      linear_combination fx - x*f
    have er : (1-μ) * (1/r^3 - 1) = 0 := by
      linear_combination -fx + (x-1)*f
    have hs3 := sub_eq_zero.mp ((mul_eq_zero.mp es).resolve_left hm.ne')
    have hr3 := sub_eq_zero.mp ((mul_eq_zero.mp er).resolve_left (sub_pos.mpr hm').ne')
    have hs1 : s = 1 := by
      have hh := (div_eq_iff (by positivity : s^3 ≠ 0)).mp hs3
      have h := mul_eq_zero.mp (show (s-1)*(s^2+s+1) = 0 by linarith)
      exact sub_eq_zero.mp (h.resolve_right (by positivity))
    have hr1 : r = 1 := by
      have hh := (div_eq_iff (by positivity : r^3 ≠ 0)).mp hr3
      have h := mul_eq_zero.mp (show (r-1)*(r^2+r+1) = 0 by linarith)
      exact sub_eq_zero.mp (h.resolve_right (by positivity))
    subst r s
    have xx : x = 1/2 := by linarith
    refine ⟨xx, ?_⟩
    rw [xx] at hr2
    exact sq_eq_one_iff.mp (by linarith)
  · rintro ⟨rfl, rfl|rfl⟩ <;> refine ⟨1,1,by norm_num,by norm_num,?_,?_,?_,?_⟩ <;>
      norm_num <;> ring

noncomputable def pull (x : ℝ) : ℝ := x / |x|^3

noncomputable def force (μ x : ℝ) : ℝ :=
  x - μ - (1-μ)*pull x - μ*pull (x-1)

lemma axial (μ x : ℝ) :
    equilibrium μ x 0 ↔ x ≠ 0 ∧ x ≠ 1 ∧ force μ x = 0 := by
  constructor
  · rintro ⟨r,s,hr,hs,hr2,hs2,fx,_⟩
    have er : r = |x| := by
      nlinarith [sq_abs x, abs_nonneg x]
    have es : s = |x-1| := by
      nlinarith [sq_abs (x-1), abs_nonneg (x-1)]
    subst r s
    refine ⟨abs_pos.mp hr, sub_ne_zero.mp (abs_pos.mp hs), ?_⟩
    unfold force pull
    linear_combination fx
  · rintro ⟨hx,hx',hf⟩
    refine ⟨|x|,|x-1|,abs_pos.mpr hx,abs_pos.mpr (sub_ne_zero.mpr hx'),?_,?_,?_,?_⟩
    · simp
    · simp
    · unfold force pull at hf
      linear_combination hf
    · simp

lemma pull_pos {x : ℝ} (hx : 0 < x) : pull x = 1/x^2 := by
  rw [pull, abs_of_pos hx]
  field_simp

lemma pull_neg {x : ℝ} (hx : x < 0) : pull x = -(1/x^2) := by
  rw [pull, abs_of_neg hx]
  have : x ≠ 0 := hx.ne
  field_simp

lemma flip (μ x : ℝ) : force (1-μ) (1-x) = -force μ x := by
  have h (u : ℝ) : pull (-u) = -pull u := by simp [pull, neg_div]
  unfold force
  rw [show 1-x-1 = -x by ring, show 1-x = -(x-1) by ring, h, h]
  ring

lemma decreasing {x z : ℝ} (h : x < z) (hs : z < 0 ∨ 0 < x) :
    pull z < pull x := by
  rcases hs with hz|hx
  · rw [pull_neg hz, pull_neg (h.trans hz), neg_lt_neg_iff]
    exact one_div_lt_one_div_of_lt (sq_pos_of_ne_zero hz.ne) (by nlinarith)
  · rw [pull_pos hx, pull_pos (hx.trans h)]
    exact one_div_lt_one_div_of_lt (by positivity) (by nlinarith)

lemma increasing {μ x z : ℝ} (hm : 0 < μ) (hm' : μ < 1) (h : x < z)
    (hreg : z < 0 ∨ (0 < x ∧ z < 1) ∨ 1 < x) : force μ x < force μ z := by
  have h₁ := decreasing h (by rcases hreg with a|⟨a,b⟩|a <;> first | left; linarith | right; linarith)
  have h₂ := decreasing (sub_lt_sub_right h 1)
    (by rcases hreg with a|⟨a,b⟩|a <;> first | left; linarith | right; linarith)
  unfold force
  linarith [mul_lt_mul_of_pos_left h₁ (sub_pos.mpr hm'), mul_lt_mul_of_pos_left h₂ hm]

lemma pg : pull φ = 2-φ := by
  rw [pull_pos (by linarith [bounds.1]), div_eq_iff (by have := bounds.1; positivity)]
  linarith [golden,cube]

lemma pg₁ : pull (φ-1) = φ+1 := by
  have h : 0 < φ-1 := by linarith [bounds.1]
  rw [pull_pos h, div_eq_iff (by positivity)]
  linarith [golden,cube]

lemma pg₂ : pull (φ-1-1) = -(3*φ+2) := by
  have h : φ-1-1 < 0 := by linarith [bounds.2]
  rw [pull_neg h, neg_inj, div_eq_iff (pow_ne_zero 2 h.ne)]
  linarith [golden,cube]

lemma fOuter (μ : ℝ) : force μ φ = 2*φ*((2-φ)-μ) := by
  rw [force, pg, pg₁]
  linear_combination 2*golden

lemma fInner (μ : ℝ) : force μ (φ-1) = (4*φ+2)*(μ-(2*φ-3)) := by
  rw [force, pg₁, pg₂]
  linear_combination 8*golden

lemma fMid (μ : ℝ) : force μ (1/2) = 7*(μ-1/2) := by
  norm_num [force,pull]
  ring

/- 只在各自区间上清除分母，以连续性保证至少有一个零点。 -/
noncomputable def cleared (μ a b x : ℝ) : ℝ :=
  (x-μ)*x^2*(x-1)^2 - (1-μ)*a*(x-1)^2 - μ*b*x^2

lemma root {μ a b u v : ℝ} (hu : cleared μ a b u < 0) (hv : 0 < cleared μ a b v)
    (huv : u < v)
    (signs : ∀ x : ℝ, u < x → x < v → x ≠ 0 ∧ x ≠ 1 ∧
      pull x = a/x^2 ∧ pull (x-1) = b/(x-1)^2) :
    ∃ x : ℝ, u < x ∧ x < v ∧ force μ x = 0 := by
  have hc : Continuous (cleared μ a b) := by unfold cleared; fun_prop
  obtain ⟨x,⟨h₁,h₂⟩,hx⟩ := intermediate_value_Icc huv.le hc.continuousOn
    (show (0:ℝ) ∈ Set.Icc (cleared μ a b u) (cleared μ a b v) from ⟨hu.le,hv.le⟩)
  have h₃ : u < x := h₁.lt_of_ne (by rintro rfl; exact hu.ne hx)
  have h₄ : x < v := h₂.lt_of_ne (by rintro rfl; exact hv.ne' hx)
  obtain ⟨ha,hb,hp,hq⟩ := signs x h₃ h₄
  refine ⟨x,h₃,h₄,?_⟩
  rw [force, hp, hq]
  have hz := sub_ne_zero.mpr hb
  unfold cleared at hx
  field_simp
  linear_combination hx

lemma middle {μ : ℝ} (hm : 0 < μ) (hm' : μ < 1) :
    ∃ x : ℝ, 0 < x ∧ x < 1 ∧ force μ x = 0 := by
  apply root (a := 1) (b := -1)
  · simp [cleared]; linarith
  · simpa [cleared] using hm
  · norm_num
  · intro x h₁ h₂
    exact ⟨h₁.ne',h₂.ne,pull_pos h₁, by rw [pull_neg (by linarith), neg_div]⟩

lemma exterior {μ : ℝ} (hm : 0 < μ) (hm' : μ < 1) :
    ∃ x : ℝ, 1 < x ∧ x < 2 ∧ force μ x = 0 := by
  apply root (a := 1) (b := 1)
  · simpa [cleared] using hm
  · unfold cleared; linarith
  · norm_num
  · intro x h₁ _
    have hx : 0 < x := by linarith
    exact ⟨hx.ne',h₁.ne',pull_pos hx,pull_pos (sub_pos.mpr h₁)⟩

/- 在同一无碰撞区间内，比较平衡点与截点等价于判断截点处力的符号。 -/
lemma order_force {μ x z : ℝ} (hm : 0 < μ) (hm' : μ < 1)
    (h : (x < 0 ∧ z < 0) ∨ (0 < x ∧ x < 1 ∧ 0 < z ∧ z < 1) ∨ (1 < x ∧ 1 < z)) :
    sameOrder x z (force μ x) (force μ z) := by
  have h₁ : x < z → force μ x < force μ z := fun hx => increasing hm hm' hx (by grind)
  have h₂ : z < x → force μ z < force μ x := fun hx => increasing hm hm' hx (by grind)
  unfold sameOrder
  rcases lt_trichotomy x z with hx|hx|hx
  · exact ⟨iff_of_true hx (h₁ hx), iff_of_false hx.ne (h₁ hx).ne⟩
  · subst z; simp
  · exact ⟨iff_of_false hx.not_gt (h₂ hx).not_gt, iff_of_false hx.ne' (h₂ hx).ne'⟩

lemma compare_cut {μ x z c u b : ℝ} (hm : 0 < μ) (hm' : μ < 1)
    (h : (x < 0 ∧ z < 0) ∨ (0 < x ∧ x < 1 ∧ 0 < z ∧ z < 1) ∨ (1 < x ∧ 1 < z))
    (hx : force μ x = 0) (hz : force μ z = c*(b-u)) (hc : 0 < c) :
    sameOrder x z u b := by
  have ho := order_force hm hm' h
  rw [hx,hz] at ho
  refine ⟨ho.1.trans ?_, ho.2.trans ?_⟩
  · rw [mul_pos_iff_of_pos_left hc, sub_pos]
  · rw [eq_comm, mul_eq_zero, or_iff_right hc.ne', sub_eq_zero, eq_comm]

lemma locate (μ : ℝ) (hm : 0 < μ) (hm' : μ < 1) : ∃ l m r : ℝ,
      -φ < l ∧ l < 0 ∧ 0 < m ∧ m < 1 ∧ 1 < r ∧ r < 1+φ ∧
      (∀ x y : ℝ, equilibrium μ x y ↔
        (y = 0 ∧ (x = l ∨ x = m ∨ x = r)) ∨ (x = 1/2 ∧ (y = 1 ∨ y = -1))) ∧
      sameOrder l (1-φ) μ (φ-1) ∧
      sameOrder m (2-φ) (4-2*φ) μ ∧ sameOrder m (1/2) (1/2) μ ∧
      sameOrder m (φ-1) (2*φ-3) μ ∧ sameOrder r φ μ (2-φ) := by
  obtain ⟨hφ,hφ'⟩ := bounds
  obtain ⟨r,hr,hr',fr⟩ := exterior hm hm'
  obtain ⟨m,hm₀,hm₁,fm⟩ := middle hm hm'
  obtain ⟨w,hw,hw',fw⟩ := exterior (sub_pos.mpr hm') (by linarith)
  let l := 1-w
  have hl : l < 0 := by unfold l; linarith
  have fl : force μ l = 0 := by
    have hf := flip (1-μ) w
    rw [show 1-(1-μ) = μ by ring, fw, neg_zero] at hf
    exact hf
  refine ⟨l,m,r,by unfold l; linarith,hl,hm₀,hm₁,hr,by linarith,?_,?_,?_,?_,?_,?_⟩
  · intro x y
    by_cases hy : y = 0
    · subst y
      rw [axial]
      have he : ¬ ((0:ℝ) = 1 ∨ (0:ℝ) = -1) := by norm_num
      simp only [he, and_false, or_false, true_and]
      constructor
      · rintro ⟨hx,hx',hf⟩
        rcases lt_or_gt_of_ne hx with hn|hp
        · exact Or.inl ((order_force hm hm' (Or.inl ⟨hn,hl⟩)).2.mpr (hf.trans fl.symm))
        rcases lt_or_gt_of_ne hx' with hn|hp'
        · exact Or.inr (Or.inl ((order_force hm hm'
            (Or.inr (Or.inl ⟨hp,hn,hm₀,hm₁⟩))).2.mpr (hf.trans fm.symm)))
        · exact Or.inr (Or.inr ((order_force hm hm'
            (Or.inr (Or.inr ⟨hp',hr⟩))).2.mpr (hf.trans fr.symm)))
      · rintro (rfl|rfl|rfl) <;> exact ⟨by linarith,by linarith,by assumption⟩
    · rw [triangular hm hm' hy]
      simp [hy]
  · apply compare_cut hm hm' (Or.inl ⟨hl,by linarith⟩) fl (c := 2*φ)
    · have h := flip (1-μ) φ
      rw [show 1-(1-μ) = μ by ring, fOuter] at h
      rw [h]; ring
    · linarith
  · apply compare_cut hm hm' (Or.inr (Or.inl ⟨hm₀,hm₁,by linarith,by linarith⟩)) fm
      (c := 4*φ+2)
    · have h := flip (1-μ) (φ-1)
      rw [show 1-(1-μ) = μ by ring, show 1-(φ-1) = 2-φ by ring, fInner] at h
      rw [h]; ring
    · linarith
  · exact compare_cut hm hm' (Or.inr (Or.inl ⟨hm₀,hm₁,by norm_num,by norm_num⟩)) fm
      (fMid μ) (by norm_num)
  · exact compare_cut hm hm' (Or.inr (Or.inl ⟨hm₀,hm₁,by linarith,by linarith⟩)) fm
      (fInner μ) (by linarith)
  · exact compare_cut hm hm' (Or.inr (Or.inr ⟨hr,by linarith⟩)) fr (fOuter μ) (by linarith)

end IcosaSections

open IcosaSections OMA.S_mo_250747_c2

theorem OMA.solution : type_of% @OMA.S_mo_250747_c2.main := by
  refine ⟨cuts, locate, ?_⟩
  intro μ hm hm' x y
  obtain ⟨l,m,r,hl,hl',hm₀,hm₁,hr,hr',he,a,b,c,d,e⟩ := locate μ hm hm'
  rw [he]
  by_cases hy : y = 0
  · subst y
    rw [cuts]
    obtain ⟨hp,hq⟩ := bounds
    have h0 : ¬ ((0:ℝ) = 1 ∨ (0:ℝ) = -1) := by norm_num
    simp only [h0, and_false, or_false, false_or, true_and]
    rw [← a.2, show (μ = 4-2*φ) ↔ (4-2*φ = μ) from eq_comm, ← b.2,
        show (μ = 1/2) ↔ (1/2 = μ) from eq_comm, ← c.2, show (μ = 2*φ-3) ↔ (2*φ-3 = μ) from eq_comm, ← d.2, ← e.2]
    clear he a b c d e hm hm'
    constructor
    · rintro ⟨hx, hcut⟩
      rcases hcut with h|h|h|h|h|h|h|h|h <;> grind
    · rintro (h|h|h|h|h) <;> grind
  · have ht := bisector y
    simp only [hy, false_and, false_or, or_false]
    grind
