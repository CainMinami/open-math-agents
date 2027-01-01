import OMAStatements.S_mo_462557_c2

/-!
反例的规模及按线段载点量分类的思路来自 A. R. Pessolano 与 M. Ripà，
arXiv:2611.28108 附录 B。这里改为先删去靠近棱的格点，再给相邻两段的
并集计数。这个论证即使允许重复描线也成立。
-/

open OMA.S_mo_462557_c2 Finset

namespace GridObstruction

abbrev Axis := Fin 3
abbrev Node := Axis → Fin 2000
abbrev Vertex := Point 3

def band : Finset ℕ := range 10 ∪ Ico 1990 2000

variable (U : Finset Node)

def strip (i j : Axis) : Finset Node :=
  U.filter fun x => (x i).val ∈ band ∧ (x j).val ∈ band

def removed : Finset Node := strip U 0 1 ∪ strip U 0 2 ∪ strip U 1 2

def kept : Finset Node := U \ removed U

lemma strip_bound (i j k : Axis) (h : ∀ l : Axis, l = i ∨ l = j ∨ l = k) :
    (strip U i j).card ≤ 800000 := by
  have hb : band.card ≤ 20 := by
    unfold band
    refine (card_union_le _ _).trans ?_
    rw [card_range, Nat.card_Ico]
  calc
    _ ≤ (band ×ˢ band ×ˢ range 2000).card := by
      apply card_le_card_of_injOn (fun x : Node => ((x i).val, (x j).val, (x k).val))
      · intro x hx
        rw [mem_coe, strip, mem_filter] at hx
        obtain ⟨hi, hj⟩ := hx.2
        rw [mem_coe]
        exact mem_product.mpr ⟨hi, mem_product.mpr ⟨hj, mem_range.mpr (x k).isLt⟩⟩
      · intro x _ y _ he
        simp only [Prod.mk.injEq] at he
        funext l
        rcases h l with rfl | rfl | rfl
        · exact Fin.ext he.1
        · exact Fin.ext he.2.1
        · exact Fin.ext he.2.2
    _ ≤ 800000 := by
      rw [card_product, card_product, card_range]
      exact Nat.mul_le_mul hb (Nat.mul_le_mul_right 2000 hb)

lemma kept_lower (hu : U.card = 8000000000) : 7997600000 ≤ (kept U).card := by
  have h₁ := strip_bound U 0 1 2 (by decide)
  have h₂ := strip_bound U 0 2 1 (by decide)
  have h₃ := strip_bound U 1 2 0 (by decide)
  have hr : (removed U).card ≤ 2400000 := by
    unfold removed
    have h := card_union_le (strip U 0 1) (strip U 0 2)
    have h' := card_union_le (strip U 0 1 ∪ strip U 0 2) (strip U 1 2)
    omega
  have hc : (kept U).card + (removed U).card = 8000000000 := by
    have hs (i j : Axis) : strip U i j ⊆ U := filter_subset _ _
    have hsub : removed U ⊆ U := union_subset (union_subset (hs 0 1) (hs 0 2)) (hs 1 2)
    exact (card_sdiff_add_card_eq_card hsub).trans hu
  omega

lemma one_band {x : Node} (hx : x ∈ kept U) {i j : Axis}
    (hi : (x i).val ∈ band) (hj : (x j).val ∈ band) : i = j := by
  rw [kept, mem_sdiff] at hx
  have hn := hx.2
  have hu := hx.1
  simp only [removed, mem_union, strip, mem_filter, hu, true_and] at hn
  fin_cases i <;> fin_cases j <;> first | rfl | exact (hn (by tauto)).elim

open scoped Classical in
noncomputable def hits (a b : Vertex) : Finset Node :=
  (kept U).filter fun x => onLink a b (gridPoint x)

lemma hit_iff {a b : Vertex} {x : Node} :
    x ∈ hits U a b ↔ x ∈ kept U ∧ onLink a b (gridPoint x) := by
  classical
  exact mem_filter

lemma reverse_hits (a b : Vertex) : hits U a b = hits U b a := by
  have rev (u v : Vertex) (x : Node) (h : onLink u v (gridPoint x)) :
      onLink v u (gridPoint x) := by
    obtain ⟨t, ht, ht', he⟩ := h
    exact ⟨1-t, by linarith, by linarith, fun j => by rw [he j]; ring⟩
  ext x
  rw [hit_iff, hit_iff]
  exact and_congr_right fun _ => ⟨rev a b x, rev b a x⟩

lemma proj_inj {a b : Vertex} {i : Axis} (hi : a i ≠ b i) :
    Set.InjOn (fun x : Node => (x i).val) ↑(hits U a b) := by
  intro x hx y hy h
  rw [mem_coe, hit_iff] at hx hy
  obtain ⟨s, _, _, hs⟩ := hx.2
  obtain ⟨t, _, _, ht⟩ := hy.2
  have hei : gridPoint x i = gridPoint y i := congrArg (fun n : ℕ => (n : ℝ)) h
  rw [hs, ht] at hei
  have hst := mul_right_cancel₀ (sub_ne_zero.mpr hi.symm) (add_left_cancel hei)
  subst t
  funext j
  have hj := (hs j).trans (ht j).symm
  unfold gridPoint at hj
  exact Fin.ext (Nat.cast_injective (R := ℝ) hj)

lemma capacity {a b : Vertex} (hab : a ≠ b) : (hits U a b).card ≤ 2000 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hab
  rw [← card_range 2000]
  exact card_le_card_of_injOn _ (fun x _ => mem_range.mpr (x i).isLt) (proj_inj U hi)

def near (z : ℝ) : Prop := z < 10 ∨ 1990 ≤ z

lemma near_iff (x : Node) (i : Axis) : near (gridPoint x i) ↔ (x i).val ∈ band := by
  unfold near gridPoint band
  rw [mem_union, mem_range, mem_Ico, and_iff_left (x i).isLt]
  norm_cast

/-- 从 a 出发取遇到的第一个保留点。若线段覆盖超过 1990 个保留点，
则在每个变化的坐标上，第一个点以及 a 都在边带内或更靠外。 -/
lemma first_hit {a b : Vertex} (h : 1990 < (hits U a b).card) :
    ∃ x ∈ hits U a b, ∀ i, a i ≠ b i → (x i).val ∈ band ∧ near (a i) := by
  have hparam : ∀ x ∈ hits U a b, ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
      ∀ j, gridPoint x j = a j + t * (b j - a j) :=
    fun _ hx => ((hit_iff U).mp hx).2
  choose! t ht using hparam
  obtain ⟨x, hx, hmin⟩ := exists_min_image (hits U a b) t (card_pos.mp (by omega))
  refine ⟨x, hx, ?_⟩
  intro i hi
  have he := (ht x hx).2.2 i
  rcases lt_or_gt_of_ne hi with hlt | hgt
  · have hlo : (x i).val < 10 := by
      by_contra! h10
      have hcard : (hits U a b).card ≤ (Ico 10 2000 : Finset ℕ).card := by
        refine card_le_card_of_injOn _ ?_ (proj_inj U hi)
        intro y hy
        rw [mem_coe] at hy
        rw [mem_coe, mem_Ico]
        have hm : gridPoint x i ≤ gridPoint y i := by
          rw [he, (ht y hy).2.2 i]
          exact add_le_add_right (mul_le_mul_of_nonneg_right (hmin y hy)
            (sub_nonneg.mpr hlt.le)) _
        have hv : (x i).val ≤ (y i).val := by unfold gridPoint at hm; exact_mod_cast hm
        exact ⟨h10.trans hv, (y i).isLt⟩
      rw [Nat.card_Ico] at hcard
      omega
    have hx10 : gridPoint x i < 10 := by unfold gridPoint; exact_mod_cast hlo
    refine ⟨(near_iff x i).mp (Or.inl hx10), Or.inl ?_⟩
    rw [he] at hx10
    exact lt_of_le_of_lt (le_add_of_nonneg_right
      (mul_nonneg (ht x hx).1 (sub_nonneg.mpr hlt.le))) hx10
  · have hhi : 1990 ≤ (x i).val := by
      by_contra! h1990
      have hcard : (hits U a b).card ≤ (range 1990).card := by
        refine card_le_card_of_injOn _ ?_ (proj_inj U hi)
        intro y hy
        rw [mem_coe] at hy
        rw [mem_coe, mem_range]
        have hm : gridPoint y i ≤ gridPoint x i := by
          rw [he, (ht y hy).2.2 i]
          exact add_le_add_right (mul_le_mul_of_nonpos_right (hmin y hy)
            (sub_nonpos.mpr hgt.le)) _
        have hv : (y i).val ≤ (x i).val := by unfold gridPoint at hm; exact_mod_cast hm
        exact lt_of_le_of_lt hv h1990
      rw [card_range] at hcard
      omega
    have hx1990 : 1990 ≤ gridPoint x i := by unfold gridPoint; exact_mod_cast hhi
    refine ⟨(near_iff x i).mp (Or.inr hx1990), Or.inr ?_⟩
    rw [he] at hx1990
    exact hx1990.trans (add_le_of_nonpos_right
      (mul_nonpos_of_nonneg_of_nonpos (ht x hx).1 (sub_nonpos.mpr hgt.le)))

lemma constant_coord {a b : Vertex} {x : Node} (hx : x ∈ hits U a b)
    {j : Axis} (he : a j = b j) : gridPoint x j = a j := by
  obtain ⟨t, _, _, ht⟩ := ((hit_iff U).mp hx).2
  rw [ht j, he, sub_self, mul_zero, add_zero]

/-- 若一段覆盖超过 1990 个保留点，起点恰有一个坐标在边带内或更靠外，且线段沿该轴延伸。 -/
lemma heavy_axis {a b : Vertex} (hab : a ≠ b) (h : 1990 < (hits U a b).card) :
    ∃ i : Axis, near (a i) ∧ (∀ j, near (a j) → i = j) ∧
      ∀ j, i ≠ j → a j = b j := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hab
  obtain ⟨x, hx, hv⟩ := first_hit U h
  have huniq : ∀ {j : Axis}, (x j).val ∈ band → i = j :=
    one_band U ((hit_iff U).mp hx).1 (hv i hi).1
  refine ⟨i, (hv i hi).2, ?_, ?_⟩
  · intro j hj
    apply huniq
    by_cases he : a j = b j
    · rw [← near_iff, constant_coord U hx he]
      exact hj
    · exact (hv j he).1
  · intro j hij
    by_contra he
    exact hij (huniq (hv j he).1)

/-- 若两段各自覆盖超过 1990 个保留点，共同端点就决定了同一条轴向直线，
两段的并集至多覆盖 2000 个点。否则直接相加即可。 -/
lemma pair_bound {a b c : Vertex} (hab : a ≠ b) (hbc : b ≠ c) :
    (hits U a b ∪ hits U b c).card ≤ 3990 := by
  rw [reverse_hits U a b]
  have h₁ := capacity U hab.symm
  have h₂ := capacity U hbc
  have h₃ := card_union_le (hits U b a) (hits U b c)
  by_cases hba : 1990 < (hits U b a).card
  · by_cases hbc' : 1990 < (hits U b c).card
    · obtain ⟨i, _, hu, ha⟩ := heavy_axis U hab.symm hba
      obtain ⟨j, hj, _, hc⟩ := heavy_axis U hbc hbc'
      have hij := hu j hj
      subst j
      have const (x : Node) (hx : x ∈ hits U b a ∪ hits U b c) (l : Axis) (hl : i ≠ l) :
          gridPoint x l = b l := by
        rcases mem_union.mp hx with hx | hx
        · exact constant_coord U hx (ha l hl)
        · exact constant_coord U hx (hc l hl)
      have bound : (hits U b a ∪ hits U b c).card ≤ (range 2000).card := by
        refine card_le_card_of_injOn (fun x : Node => (x i).val)
          (fun x _ => mem_range.mpr (x i).isLt) ?_
        intro x hx y hy he
        funext l
        by_cases hl : i = l
        · subst l
          exact Fin.ext he
        · have eq := (const x hx l hl).trans (const y hy l hl).symm
          unfold gridPoint at eq
          exact Fin.ext (Nat.cast_injective (R := ℝ) eq)
      rw [card_range] at bound
      omega
    · omega
  · omega

/-- 每相邻两段至多覆盖 3990 个保留点，若段数为奇数则最后一段至多覆盖 2000 个。 -/
lemma chain_bound (v : ℕ → Vertex) (r : ℕ) (h : ∀ i < r, v i ≠ v (i+1)) :
    ((range r).biUnion fun i => hits U (v i) (v (i+1))).card ≤ 1995 * r + 5 := by
  induction r using Nat.twoStepInduction with
  | zero => simp
  | one =>
    have h0 := capacity U (h 0 (by decide))
    simpa using h0
  | more m ih _ =>
    have hm := ih (fun i hi => h i (by omega))
    have hp := pair_bound U (h m (by omega)) (h (m+1) (by omega))
    rw [range_add_one, biUnion_insert, range_add_one, biUnion_insert, ← union_assoc,
      union_comm (hits U (v (m+1)) (v (m+1+1))) (hits U (v m) (v (m+1)))]
    exact (card_union_le _ _).trans (by omega)

lemma lower_for_grid (hu : U.card = 8000000000) (r : ℕ) (h : coverable 2000 3 r) :
    4008823 ≤ r := by
  obtain ⟨_, v, hv, _, hcov⟩ := h
  have hs : kept U ⊆ (range r).biUnion (fun i => hits U (v i) (v (i+1))) := by
    intro x hx
    obtain ⟨i, hi, hx'⟩ := hcov x
    exact mem_biUnion.mpr ⟨i, mem_range.mpr hi, (hit_iff U).mpr ⟨hx, hx'⟩⟩
  have hbound := (kept_lower U hu).trans ((card_le_card hs).trans (chain_bound U v r hv))
  omega

/-- 三种通式在此网格上都预言至多 4005995 段。 -/
lemma refute {c : ℕ → ℕ} (hc : c 3 ≤ 2) (hf : formula c) : False := by
  have hu : (univ : Finset Node).card = 8000000000 := by
    rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    norm_num
  have h := lower_for_grid univ hu _ (hf 2000 3 (by decide) (by decide)).1
  norm_num at h
  omega

end GridObstruction

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_462557_c2.main) := by
  rintro (⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩)
  all_goals exact GridObstruction.refute (by decide) h
