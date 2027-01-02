import OMAStatements.S_mo_321567_c2

open OMA.S_mo_321567_c2 Finset Matrix
namespace PlaneDecomposition
noncomputable section
variable {p : ℕ} [NeZero p] {D : Finset (Dir p)} {Z : Finset (Pt p)} {w : Weight p}

lemma rows_iff :
    constraints D Z w = rhs D ↔
    (∑ x, w x) = (p : ℝ) ∧ (∀ d ∈ D, ∀ a, (∑ t, w (point d a t)) = 1) ∧
    ∀ x ∈ Z, w x = 0 := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · simpa [constraints, rhs, LinearMap.sum_apply] using congrFun h (.inl none)
    · intro d hd a
      simpa [constraints, rhs, hd, LinearMap.sum_apply] using
        congrFun h (.inl (some (d, a)))
    · intro x hx
      simpa [constraints, rhs, hx] using congrFun h (.inr x)
  · rintro ⟨ht, hl, hz⟩
    funext i
    rcases i with (_ | ⟨d, a⟩) | x
    · simp [constraints, rhs, LinearMap.sum_apply, ht]
    · by_cases hd : d ∈ D
      · simp [constraints, rhs, hd, LinearMap.sum_apply, hl d hd a]
      · simp [constraints, rhs, hd]
    · by_cases hx : x ∈ Z
      · simp [constraints, rhs, hx, hz x hx]
      · simp [constraints, rhs, hx]

lemma feasible (h : constraints D Z w = rhs D) (hn : ∀ x, 0 ≤ w x) :
    w ∈ poly D :=
  ⟨hn, (rows_iff.mp h).1, (rows_iff.mp h).2.1⟩

lemma rows_of_mem (h : w ∈ poly D) (hz : ∀ x ∈ Z, w x = 0) :
    constraints D Z w = rhs D :=
  rows_iff.mpr ⟨h.2.1, h.2.2, hz⟩

lemma convex_poly (D : Finset (Dir p)) : Convex ℝ (poly D) := by
  intro u hu v hv a b ha hb hab
  apply feasible (Z := ∅)
  · rw [map_add, map_smul, map_smul, rows_of_mem hu (by simp), rows_of_mem hv (by simp),
      ← add_smul, hab, one_smul]
  · intro x
    exact add_nonneg (mul_nonneg ha (hu.1 x)) (mul_nonneg hb (hv.1 x))

lemma compact_poly (D : Finset (Dir p)) : IsCompact (poly D) := by
  have hc : IsClosed (poly D) := by
    have eq : poly D = Set.Ici (0 : Weight p) ∩
        {w | constraints D ∅ w = rhs D} := by
      ext w
      exact ⟨fun h => ⟨h.1, rows_of_mem h (by simp)⟩, fun h => feasible h.2 h.1⟩
    rw [eq]
    exact isClosed_Ici.inter (isClosed_eq (constraints D ∅).continuous_of_finiteDimensional
      continuous_const)
  apply (isCompact_Icc (a := (0 : Weight p)) (b := fun _ => (p : ℝ))).of_isClosed_subset hc
  intro w hw
  refine ⟨hw.1, fun x => ?_⟩
  exact (single_le_sum (f := w) (fun i _ => hw.1 i) (mem_univ x)).trans_eq hw.2.1

lemma rigid_extreme (hw : w ∈ poly D)
    (hr : ∀ u ∈ poly D, (∀ x, w x = 0 → u x = 0) → u = w) :
    w ∈ (poly D).extremePoints ℝ := by
  refine mem_extremePoints_iff_left.mpr ⟨hw, ?_⟩
  rintro u hu v hv ⟨a, b, ha, hb, _, e⟩
  apply hr u hu
  intro x hx
  have he := congrFun e x
  change a * u x + b * v x = w x at he
  by_contra hn
  have hp := mul_pos ha (lt_of_le_of_ne (hu.1 x) (Ne.symm hn))
  linarith [mul_nonneg hb.le (hv.1 x)]

lemma det_iff :
    ((incidence D Z)ᵀ * incidence D Z).det ≠ 0 ↔
    ∀ u, constraints D Z u = 0 → u = 0 := by
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.mulVec_injective_iff_isUnit]
  change Function.Injective (((incidence D Z)ᵀ * incidence D Z).mulVecLin) ↔ _
  rw [← LinearMap.ker_eq_bot, Matrix.ker_mulVecLin_transpose_mul_self, LinearMap.ker_eq_bot']
  simp only [Matrix.mulVecLin_apply, incidence, LinearMap.toMatrix'_mulVec]

lemma solve_rows (hd : ((incidence D Z)ᵀ * incidence D Z).det ≠ 0)
    (hw : constraints D Z w = rhs D) : candidate D Z = w := by
  have he : incidence D Z *ᵥ w = rhs D :=
    (LinearMap.toMatrix'_mulVec _ _).trans hw
  unfold candidate
  dsimp only
  rw [← he, mulVec_mulVec w, mulVec_mulVec w, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd),
    one_mulVec]

lemma perturb (hw : ∀ x, 0 ≤ w x) (u : Weight p) (hz : ∀ x, w x = 0 → u x = 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ x, |r * u x| ≤ w x := by
  classical
  let f := fun x => if u x = 0 then (1 : ℝ) else w x / |u x|
  have hp (x) : 0 < f x := by
    unfold f
    split
    · exact one_pos
    · next h => exact div_pos (lt_of_le_of_ne (hw x) (Ne.symm (mt (hz x) h))) (abs_pos.mpr h)
  obtain ⟨y, _, hy⟩ := univ.exists_min_image f univ_nonempty
  refine ⟨f y, hp y, fun x => ?_⟩
  by_cases h : u x = 0
  · simpa [h] using hw x
  rw [abs_mul, abs_of_pos (hp y)]
  apply (le_div_iff₀ (abs_pos.mpr h)).mp
  simpa [f, h] using hy x (mem_univ _)

lemma full_rank (hw : w ∈ (poly D).extremePoints ℝ)
    (hz : ∀ x, x ∈ Z ↔ w x = 0) : ((incidence D Z)ᵀ * incidence D Z).det ≠ 0 := by
  have h := rows_of_mem hw.1 (Z := Z) (fun x => (hz x).mp)
  apply det_iff.mpr
  intro u hu
  have hplus : constraints D Z (w + u) = rhs D := by rw [map_add, h, hu, add_zero]
  obtain ⟨r, hr, he⟩ := perturb hw.1.1 u (by
    intro x hx
    have e := (rows_iff.mp hplus).2.2 x ((hz x).mpr hx)
    simpa [hx] using e)
  have h₁ : w + r • u ∈ poly D := by
    apply feasible (Z := Z)
    · rw [map_add, map_smul, h, hu, smul_zero, add_zero]
    · intro x
      change 0 ≤ w x + r * u x
      linarith [(abs_le.mp (he x)).1]
  have h₂ : w - r • u ∈ poly D := by
    apply feasible (Z := Z)
    · rw [map_sub, map_smul, h, hu, smul_zero, sub_zero]
    · intro x
      exact sub_nonneg.mpr (abs_le.mp (he x)).2
  have eq := (mem_extremePoints_iff_left.mp hw).2 _ h₁ _ h₂
    ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, by module⟩
  exact (smul_eq_zero.mp (add_eq_left.mp eq)).resolve_left hr.ne'

lemma vertex_table (D : Finset (Dir p)) : (poly D).extremePoints ℝ = vertices D := by
  classical
  ext w
  constructor
  · intro hw
    let Z := univ.filter (fun x => w x = 0)
    have hz : ∀ x, x ∈ Z ↔ w x = 0 := by simp [Z]
    have hd := full_rank hw hz
    have h := rows_of_mem hw.1 (Z := Z) (fun x => (hz x).mp)
    have he := solve_rows hd h
    exact ⟨Z, ⟨hd, by rw [he]; exact h, by rw [he]; exact hw.1.1⟩, he⟩
  · rintro ⟨Z, ⟨hd, h, hn⟩, rfl⟩
    apply rigid_extreme (feasible h hn)
    intro u hu hz
    exact (solve_rows hd (rows_of_mem hu (fun x hx => hz x ((rows_iff.mp h).2.2 x hx)))).symm

lemma hull (D : Finset (Dir p)) : poly D = convexHull ℝ (vertices D) := by
  have hf : (vertices D).Finite := (Set.toFinite _).image _
  have h := closure_convexHull_extremePoints (compact_poly D) (convex_poly D)
  rw [vertex_table, (hf.isClosed_convexHull ℝ).closure_eq] at h
  exact h.symm


lemma scale_mem {k : ℕ} (hw : w ∈ admissible p k) {r : ℝ} (hr : 0 ≤ r) :
    r • w ∈ admissible p k := by
  obtain ⟨hn, D, hd, hl⟩ := hw
  refine ⟨fun x => mul_nonneg hr (hn x), D, hd, fun d h a => ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum, hl d h a, mul_div_assoc]

lemma zero_mem {k : ℕ} (hk : k ≤ p) : (0 : Weight p) ∈ admissible p k := by
  obtain ⟨D, _, hd⟩ := exists_subset_card_eq
    (show k ≤ (univ : Finset (Dir p)).card by
      simp [Dir, ZMod.card]; omega)
  exact ⟨by simp, D, hd, by simp⟩

lemma classify {k : ℕ} (hk : k ≤ p) (w : Weight p) :
    w ∈ admissible p k ↔ w = 0 ∨ ∃ D : Finset (Dir p), D.card = k ∧
      ∃ r : ℝ, 0 < r ∧ ∃ v ∈ convexHull ℝ (vertices D), w = r • v := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne p
  constructor
  · rintro ⟨hn, D, hd, hl⟩
    by_cases hz : (∑ x, w x) = 0
    · exact Or.inl (funext (fun x =>
        (sum_eq_zero_iff_of_nonneg (fun i _ => hn i)).mp hz x (mem_univ x)))
    let r := (∑ x, w x) / (p : ℝ)
    have hr : 0 < r := div_pos
      (lt_of_le_of_ne (sum_nonneg (fun x _ => hn x)) (Ne.symm hz)) (lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hp))
    refine Or.inr ⟨D, hd, r, hr, r⁻¹ • w, ?_, (smul_inv_smul₀ hr.ne' w).symm⟩
    rw [← hull]
    refine ⟨fun x => mul_nonneg (inv_pos.mpr hr).le (hn x), ?_, ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum]
      unfold r
      field_simp
    · intro d h a
      simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum, hl d h a]
      exact inv_mul_cancel₀ hr.ne'
  · rintro (rfl | ⟨D, hd, r, hr, v, hv, rfl⟩)
    · exact zero_mem hk
    rw [← hull] at hv
    apply scale_mem _ hr.le
    exact ⟨hv.1, D, hd, fun d h a => by rw [hv.2.1, hv.2.2 d h, div_self hp]⟩

end
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def ray (d : Dir p) (x : Pt p) : ℝ :=
  d.elim (if x.1 = 0 then 1 else 0) (fun m => if x.2 = m * x.1 then 1 else 0)

lemma cross {d e : Dir p} (h : d ≠ e) (a : ZMod p) :
    (∑ t, ray d (point e a t)) = 1 := by
  cases d <;> cases e
  · exact (h rfl).elim
  · change (∑ t : ZMod p, if t = 0 then (1 : ℝ) else 0) = 1
    simp
  · rename_i m
    change (∑ t : ZMod p, if t = m * a then (1 : ℝ) else 0) = 1
    simp
  · rename_i m n
    have hmn : m - n ≠ 0 := sub_ne_zero.mpr (fun he => h (congrArg some he))
    have he (t : ZMod p) : a + n * t = m * t ↔ t = a / (m - n) := by
      rw [eq_div_iff hmn]
      constructor <;> intro ht <;> linear_combination -ht
    simp [point, ray, he]

lemma ray_mem {k : ℕ} (hk : k ≤ p) (d : Dir p) : ray d ∈ admissible p k := by
  obtain ⟨D, hs, hd⟩ := exists_subset_card_eq
    (show k ≤ (univ.erase d).card by
      rw [card_erase_of_mem (mem_univ d)]
      simpa [Dir, ZMod.card] using hk)
  have ht : (∑ x, ray d x) = (p : ℝ) := by
    change (∑ x : ZMod p × ZMod p, ray d x) = _
    rw [Fintype.sum_prod_type]
    cases d
    · change (∑ x : ZMod p, ∑ _y : ZMod p, if x = 0 then (1 : ℝ) else 0) = _
      rw [sum_comm]
      simp [ZMod.card]
    · rename_i m
      change (∑ x : ZMod p, ∑ y : ZMod p, if y = m * x then (1 : ℝ) else 0) = _
      simp [ZMod.card]
  refine ⟨?_, D, hd, fun e he a => ?_⟩
  · intro x
    cases d <;> simp [ray] <;> split <;> norm_num
  · rw [ht, div_self (show (p : ℝ) ≠ 0 by exact_mod_cast NeZero.ne p), cross (Ne.symm (mem_erase.mp (hs he)).1)]

lemma not_convex {k : ℕ} (hk : 3 ≤ k) (hkp : k ≤ p) :
    ¬ Convex ℝ (admissible p k) := by
  intro hc
  have hsum (s : Finset (Dir p)) : (∑ d ∈ s, ray d) ∈ admissible p k := by
    induction s using Finset.induction_on with
    | empty => simpa using zero_mem hkp
    | @insert d s hd ih =>
      rw [sum_insert hd]
      have h := hc (ray_mem hkp d) ih (a := 1/2) (b := 1/2)
        (by norm_num) (by norm_num) (by norm_num)
      have he := scale_mem h (r := 2) (by norm_num)
      rw [smul_add, smul_smul, smul_smul] at he
      norm_num at he
      exact he
  obtain ⟨_, D, hd, hl⟩ := hsum univ
  obtain ⟨e, he⟩ := card_pos.mp (show 0 < D.card by omega)
  have eq (a : ZMod p) :
      (∑ t, (∑ d : Dir p, ray d) (point e a t)) =
        (∑ t, ray e (point e a t)) + ((univ.erase e).card : ℝ) := by
    simp only [Finset.sum_apply]
    rw [sum_comm, ← add_sum_erase _ _ (mem_univ e)]
    congr 1
    calc
      _ = ∑ _d ∈ univ.erase e, (1 : ℝ) :=
        sum_congr rfl (fun d h => cross (mem_erase.mp h).1 a)
      _ = _ := by simp
  have hh := (hl e he 0).trans (hl e he 1).symm
  rw [eq, eq, add_left_inj] at hh
  have hp : (3 : ℝ) ≤ p := by exact_mod_cast hk.trans hkp
  cases e <;> simp [ray, point, ZMod.card] at hh <;> linarith

end

noncomputable section

lemma five (i : ZMod 5) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
  revert i
  decide

lemma sum5 (f : ZMod 5 → ℝ) : (∑ i, f i) = f 0 + f 1 + f 2 + f 3 + f 4 := by
  have hu : (univ : Finset (ZMod 5)) = {0,1,2,3,4} := by decide
  rw [hu, sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
    sum_insert (by decide), sum_singleton]
  ac_rfl

abbrev Grid := Pt 5 → ℕ

def A : Grid := fun x =>
  ![![0,0,1,1,0], ![0,1,0,1,0], ![1,1,0,0,0],
    ![0,0,1,0,1], ![1,0,0,0,1]] x.1 x.2

def B : Grid := fun x =>
  ![![0,1,0,1,0], ![0,0,0,1,1], ![0,1,1,0,0],
    ![1,0,1,0,0], ![1,0,0,0,1]] x.1 x.2

def C : Grid := fun x =>
  ![![0,0,2,0,0], ![0,2,0,0,0], ![2,0,0,0,0],
    ![0,0,0,0,2], ![0,0,0,2,0]] x.1 x.2

def E : Grid := fun x =>
  ![![0,2,0,0,0], ![0,0,0,0,2], ![0,0,2,0,0],
    ![2,0,0,0,0], ![0,0,0,2,0]] x.1 x.2

def half (g : Grid) : Weight 5 := fun x => (g x : ℝ) / 2

def lineTwo (g : Grid) (d : Dir 5) (a : ZMod 5) : ℕ :=
  g (point d a 0) + g (point d a 1) + g (point d a 2) + g (point d a 3) + g (point d a 4)

lemma half_mem (g : Grid) (h : ∀ a, lineTwo g none a = 2 ∧
    lineTwo g (some 0) a = 2 ∧ lineTwo g (some 1) a = 2) : half g ∈ poly triple := by
  have hl (d : Dir 5) (hd : d ∈ triple) (a : ZMod 5) :
      (∑ t, half g (point d a t)) = 1 := by
    have he : lineTwo g d a = 2 := by
      simp only [triple, mem_insert, mem_singleton] at hd
      rcases hd with rfl|rfl|rfl
      · exact (h a).1
      · exact (h a).2.1
      · exact (h a).2.2
    rw [sum5]
    simp only [half, ← add_div, ← Nat.cast_add]
    unfold lineTwo at he
    rw [he]
    norm_num
  refine ⟨fun x => by unfold half; positivity, ?_, hl⟩
  change (∑ x : ZMod 5 × ZMod 5, half g x) = _
  rw [Fintype.sum_prod_type]
  have hr (a : ZMod 5) : (∑ t, half g (a,t)) = 1 := hl none (by simp [triple]) a
  simp [hr, ZMod.card]

lemma memA : half A ∈ poly triple := half_mem A (by decide)
lemma memB : half B ∈ poly triple := half_mem B (by decide)
lemma memC : half C ∈ poly triple := half_mem C (by decide)
lemma memE : half E ∈ poly triple := half_mem E (by decide)

lemma relation : (2 : ℝ) • (half A - half B) = half C - half E := by
  have he : ∀ i j : ZMod 5, 2 * A (i,j) + E (i,j) = 2 * B (i,j) + C (i,j) := by decide
  funext ⟨i,j⟩
  have h := congrArg (Nat.cast : ℕ → ℝ) (he i j)
  push_cast at h
  simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, half]
  linarith

/- 若在支集上，每一条指定直线的齐次方程合起来只有零解，
则此表是顶点。下面的四个表只需要行、列和一条斜线。 -/
lemma test_grid (g : Grid) (hg : half g ∈ poly triple)
    (ht : ∀ u : Weight 5, (∀ x, g x = 0 → u x = 0) →
      (∀ a, u (a,0) + u (a,1) + u (a,2) + u (a,3) + u (a,4) = 0) →
      (∀ b, u (0,b) + u (1,b) + u (2,b) + u (3,b) + u (4,b) = 0) →
      u (0,2) + u (1,3) + u (2,4) + u (3,0) + u (4,1) = 0 →
      u = 0) : half g ∈ (poly triple).extremePoints ℝ := by
  apply rigid_extreme hg
  intro v hv hz
  let u := v - half g
  have he (d : Dir 5) (hd : d ∈ triple) (a : ZMod 5) :
      u (point d a 0) + u (point d a 1) + u (point d a 2) +
        u (point d a 3) + u (point d a 4) = 0 := by
    have e : (∑ t, u (point d a t)) = 0 := by
      simp only [u, Pi.sub_apply, sum_sub_distrib, hv.2.2 d hd a, hg.2.2 d hd a, sub_self]
    rwa [sum5] at e
  apply sub_eq_zero.mp
  apply ht u
  · intro x hx
    have h0 : half g x = 0 := by simp [half, hx]
    exact sub_eq_zero.mpr ((hz x h0).trans h0.symm)
  · exact fun a => he none (by simp [triple]) a
  · intro b
    simpa [point] using he (some 0) (by simp [triple]) b
  · exact he (some 1) (by simp [triple]) 2

set_option maxHeartbeats 2000000 in
lemma extremeA : half A ∈ (poly triple).extremePoints ℝ := by
  apply test_grid A memA
  intro u hz row col diag
  have r0 := row 0
  have r1 := row 1
  have r2 := row 2
  have r3 := row 3
  have r4 := row 4
  have c0 := col 0
  have c1 := col 1
  have c2 := col 2
  have c3 := col 3
  have c4 := col 4
  simp (disch := decide) only [hz, add_zero, zero_add] at r0 r1 r2 r3 r4 c0 c1 c2 c3 c4 diag
  funext ⟨i,j⟩
  change u (i,j) = 0
  rcases five i with rfl|rfl|rfl|rfl|rfl <;> rcases five j with rfl|rfl|rfl|rfl|rfl <;>
    first | exact hz _ (by decide) | linarith

set_option maxHeartbeats 2000000 in
lemma extremeB : half B ∈ (poly triple).extremePoints ℝ := by
  apply test_grid B memB
  intro u hz row col diag
  have r0 := row 0
  have r1 := row 1
  have r2 := row 2
  have r3 := row 3
  have r4 := row 4
  have c0 := col 0
  have c1 := col 1
  have c2 := col 2
  have c3 := col 3
  have c4 := col 4
  simp (disch := decide) only [hz, add_zero, zero_add] at r0 r1 r2 r3 r4 c0 c1 c2 c3 c4 diag
  funext ⟨i,j⟩
  change u (i,j) = 0
  rcases five i with rfl|rfl|rfl|rfl|rfl <;> rcases five j with rfl|rfl|rfl|rfl|rfl <;>
    first | exact hz _ (by decide) | linarith

lemma extremeC : half C ∈ (poly triple).extremePoints ℝ := by
  apply test_grid C memC
  intro u hz row _ _
  funext ⟨i,j⟩
  change u (i,j) = 0
  have h := row i
  rcases five i with rfl|rfl|rfl|rfl|rfl <;>
    simp (disch := decide) only [hz, add_zero, zero_add] at h <;>
    rcases five j with rfl|rfl|rfl|rfl|rfl <;> first | exact h | exact hz _ (by decide)

lemma extremeE : half E ∈ (poly triple).extremePoints ℝ := by
  apply test_grid E memE
  intro u hz row _ _
  funext ⟨i,j⟩
  change u (i,j) = 0
  have h := row i
  rcases five i with rfl|rfl|rfl|rfl|rfl <;>
    simp (disch := decide) only [hz, add_zero, zero_add] at h <;>
    rcases five j with rfl|rfl|rfl|rfl|rfl <;> first | exact h | exact hz _ (by decide)


lemma obstruction (n : ℕ) :
    ¬ ∃ (f : Weight 5 →ᵃ[ℝ] (Fin n → ℝ)) (V : Set (Fin n → ℝ)),
      Set.InjOn f (poly triple) ∧ (∀ v ∈ V, ∀ i, v i = 0 ∨ v i = 1) ∧
      f '' poly triple = convexHull ℝ V := by
  rintro ⟨f, V, hinj, hbin, heq⟩
  have binary (x : Weight 5) (hx : x ∈ (poly triple).extremePoints ℝ) :
      ∀ i, f x i = 0 ∨ f x i = 1 := by
    apply hbin
    apply extremePoints_convexHull_subset (𝕜 := ℝ)
    rw [← heq, mem_extremePoints_iff_left]
    refine ⟨⟨x, hx.1, rfl⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩ hs
    rw [← image_openSegment] at hs
    obtain ⟨u, hu, eq⟩ := hs
    have hux := hinj ((convex_poly triple).openSegment_subset hy hz hu) hx.1 eq
    rw [hux] at hu
    exact congrArg f ((mem_extremePoints_iff_left.mp hx).2 y hy z hz hu)
  have sub (x y : Weight 5) : f.linear (x - y) = f x - f y := f.linearMap_vsub x y
  have hh := congrArg f.linear relation
  rw [map_smul, sub, sub] at hh
  have hce : half C = half E := by
    apply hinj memC memE
    funext i
    have h := congrFun hh i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply] at h
    rcases binary _ extremeA i with ha|ha <;> rcases binary _ extremeB i with hb|hb <;>
      rcases binary _ extremeC i with hc|hc <;> rcases binary _ extremeE i with he|he <;>
      linarith only [ha,hb,hc,he,h]
  have h := congrFun hce (0,2)
  change (↑(2 : ℕ) : ℝ) / 2 = ↑(0 : ℕ) / 2 at h
  norm_num at h

end
end PlaneDecomposition

open PlaneDecomposition

theorem OMA.solution : type_of% @OMA.S_mo_321567_c2.main := by
  refine ⟨?_, obstruction⟩
  intro p hp k hk hkp
  exact ⟨fun D _ => ⟨vertex_table D, hull D⟩, classify hkp, not_convex hk hkp⟩

