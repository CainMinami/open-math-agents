import OMAReductions.R_segment_number_three_nontrivial_knots_R1_H1_R1_H3_R1
import Mathlib

-- Step segment-number-three-nontrivial-knots.R1.H1.R1.H3.R1.H2: hypothesis H2 of reduction segment-number-three-nontrivial-knots.R1.H1.R1.H3.R1
-- Credit: @CainMinami

namespace OMA.P_segment_number_three_nontrivial_knots_R1_H1_R1_H3_R1_H2

open OMA.S_segment_number_three_nontrivial_knots
open OMA.R_segment_number_three_nontrivial_knots_R1_H1_R1
open OMA.R_segment_number_three_nontrivial_knots_R1_H1_R1_H3_R1


def PLStep (A B : Polygon) : Prop :=
  A.carrier = B.carrier ∨
    ∃ (i : Fin A.n) (b : Space),
      ¬ Collinear ℝ ({A.vertex i, b, A.vertex (finRotate A.n i)} : Set Space) ∧
      convexHull ℝ ({A.vertex i, b, A.vertex (finRotate A.n i)} : Set Space) ∩ A.carrier =
        segment ℝ (A.vertex i) (A.vertex (finRotate A.n i)) ∧
      B.carrier =
        (A.carrier \ openSegment ℝ (A.vertex i) (A.vertex (finRotate A.n i))) ∪
        segment ℝ (A.vertex i) b ∪ segment ℝ b (A.vertex (finRotate A.n i))

abbrev PLEqv := Relation.EqvGen PLStep

noncomputable def mk3 (x y z : ℝ) : Space :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm ![x, y, z]

@[simp] lemma mk3_zero (x y z : ℝ) : mk3 x y z 0 = x := rfl
@[simp] lemma mk3_one (x y z : ℝ) : mk3 x y z 1 = y := rfl
@[simp] lemma mk3_two (x y z : ℝ) : mk3 x y z 2 = z := rfl

lemma space_ext {u w : Space} (h0 : u 0 = w 0) (h1 : u 1 = w 1) (h2 : u 2 = w 2) :
    u = w := by
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

noncomputable def setZ (v : Space) (z : ℝ) : Space :=
  mk3 (v 0) (v 1) z

@[simp] lemma setZ_zero (v : Space) (z : ℝ) : setZ v z 0 = v 0 := rfl
@[simp] lemma setZ_one (v : Space) (z : ℝ) : setZ v z 1 = v 1 := rfl
@[simp] lemma setZ_two (v : Space) (z : ℝ) : setZ v z 2 = z := rfl

def posVal (K : Polygon) (p : K.Position) : ℝ :=
  ((p.1 : ℕ) : ℝ) + (p.2 : ℝ)

lemma posVal_le_imp_fst_le {K : Polygon} {p q : K.Position}
    (h : posVal K p ≤ posVal K q) : p.1 ≤ q.1 := by
  change (p.1 : ℕ) ≤ (q.1 : ℕ)
  have hp0 : 0 ≤ (p.2 : ℝ) := p.2.2.1
  have hq1 : (q.2 : ℝ) < 1 := q.2.2.2
  have hlt : ((p.1 : ℕ) : ℝ) < ((q.1 : ℕ) : ℝ) + 1 := by
    simp only [posVal] at h; linarith
  exact Nat.lt_succ_iff.mp (by exact_mod_cast hlt)

lemma posVal_inj {K : Polygon} {p q : K.Position}
    (h : posVal K p = posVal K q) : p = q := by
  have heq : p.1 = q.1 := le_antisymm (posVal_le_imp_fst_le h.le) (posVal_le_imp_fst_le h.symm.le)
  refine Prod.ext heq (Subtype.ext ?_)
  simp only [posVal, heq] at h
  linarith

lemma posVal_lt_iff {K : Polygon} {p q : K.Position} :
    posVal K p < posVal K q ↔ p.1 < q.1 ∨ (p.1 = q.1 ∧ (p.2 : ℝ) < (q.2 : ℝ)) := by
  constructor
  · intro h
    have hle : p.1 ≤ q.1 := posVal_le_imp_fst_le h.le
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact Or.inl hlt
    · right
      refine ⟨heq, ?_⟩
      simp only [posVal, heq] at h
      linarith
  · rintro (hlt | ⟨heq, hlt⟩)
    · have h1 : (p.1 : ℕ) + 1 ≤ (q.1 : ℕ) := hlt
      have h1r : ((p.1 : ℕ) : ℝ) + 1 ≤ ((q.1 : ℕ) : ℝ) := by exact_mod_cast h1
      have hp : (p.2 : ℝ) < 1 := p.2.2.2
      have hq : 0 ≤ (q.2 : ℝ) := q.2.2.1
      simp only [posVal]; linarith
    · simp only [posVal, heq]; linarith

lemma point_coord (K : Polygon) (p : K.Position) (c : Fin 3) :
    K.point p c = K.vertex p.1 c + (p.2 : ℝ) * K.edge p.1 c := by
  simp only [Polygon.point, Polygon.edge, AffineMap.lineMap_apply_module,
    PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  ring

lemma point_inj (K : Polygon) {p q : K.Position} (h : K.point p = K.point q) : p = q :=
  K.embedded h

lemma sameShadow_symm {K : Polygon} {p q : K.Position}
    (h : K.SameShadow p q) : K.SameShadow q p :=
  ⟨h.1.symm, h.2.symm⟩

lemma sameShadow_trans {K : Polygon} {p q r : K.Position}
    (h1 : K.SameShadow p q) (h2 : K.SameShadow q r) : K.SameShadow p r :=
  ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

lemma over_or_over {K : Polygon} {p q : K.Position}
    (hne : p ≠ q) (hsh : K.SameShadow p q) : K.Over p q ∨ K.Over q p := by
  have hz : K.point p 2 ≠ K.point q 2 := by
    intro h2
    exact hne (K.embedded (space_ext hsh.1 hsh.2 h2))
  rcases lt_or_gt_of_ne hz with hlt | hgt
  · exact Or.inr ⟨sameShadow_symm hsh, hlt⟩
  · exact Or.inl ⟨hsh, hgt⟩

lemma edge_xy_ne_zero {K : Polygon} (hK : K.IsDiagram) (i : Fin K.n) :
    K.edge i 0 ≠ 0 ∨ K.edge i 1 ≠ 0 := by
  by_contra h
  push Not at h
  let p0 : K.Position := (i, ⟨0, by norm_num⟩)
  let p1 : K.Position := (i, ⟨(1 : ℝ) / 2, by norm_num⟩)
  have hne : p0 ≠ p1 := by
    intro heq
    have := congrArg (fun p : K.Position => (p.2 : ℝ)) heq
    simp only [p0, p1] at this; norm_num at this
  have hsh : K.SameShadow p0 p1 := by
    constructor
    · simp only [point_coord, p0, p1, h.1, mul_zero, add_zero]
    · simp only [point_coord, p0, p1, h.2, mul_zero, add_zero]
  have hpos := (hK p0 p1 hne hsh).1
  simp only [p0] at hpos
  linarith

lemma finRotate_val {n : ℕ} (j : Fin n) :
    ((finRotate n j : Fin n) : ℕ) = (j.1 + 1) % n := by
  cases n with
  | zero => exact Fin.elim0 j
  | succ m =>
    by_cases hlast : j = Fin.last m
    · subst hlast; simp
    · rw [coe_finRotate_of_ne_last hlast]
      have hne : j.1 ≠ m := fun h => hlast (Fin.ext h)
      have hlt : j.1 + 1 < m + 1 := by omega
      exact (Nat.mod_eq_of_lt hlt).symm

lemma finRotate_ne_self {n : ℕ} (hn : 2 ≤ n) (j : Fin n) :
    finRotate n j ≠ j := by
  intro heq
  have hv := congrArg Fin.val heq
  rw [finRotate_val] at hv
  by_cases hlt : j.1 + 1 < n
  · rw [Nat.mod_eq_of_lt hlt] at hv; omega
  · have hEq : j.1 + 1 = n := by omega
    rw [hEq, Nat.mod_self] at hv; omega

lemma finRotate_symm_ne_self {n : ℕ} (hn : 2 ≤ n) (j : Fin n) :
    (finRotate n).symm j ≠ j := by
  intro heq
  apply finRotate_ne_self hn j
  calc finRotate n j = finRotate n ((finRotate n).symm j) := by rw [heq]
    _ = j := Equiv.apply_symm_apply _ _

lemma lineMap_mem_carrier (K : Polygon) (i : Fin K.n) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    AffineMap.lineMap (K.vertex i) (K.vertex (finRotate K.n i)) t ∈ K.carrier := by
  rcases lt_or_eq_of_le ht1 with hlt | rfl
  · exact ⟨(i, ⟨t, ht0, hlt⟩), rfl⟩
  · refine ⟨(finRotate K.n i, ⟨0, by norm_num⟩), ?_⟩
    simp [Polygon.point]

lemma mem_carrier_iff_exists_segment (K : Polygon) (x : Space) :
    x ∈ K.carrier ↔ ∃ i : Fin K.n, x ∈ segment ℝ (K.vertex i) (K.vertex (finRotate K.n i)) := by
  constructor
  · rintro ⟨p, rfl⟩
    refine ⟨p.1, ?_⟩
    rw [segment_eq_image]
    exact ⟨(p.2 : ℝ), ⟨p.2.2.1, le_of_lt p.2.2.2⟩, by
      simp [Polygon.point, AffineMap.lineMap_apply_module]⟩
  · rintro ⟨i, hx⟩
    rw [segment_eq_image] at hx
    obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hx
    simpa [AffineMap.lineMap_apply_module] using lineMap_mem_carrier K i ht0 ht1

lemma openSegment_disjoint_other_edge (K : Polygon) {i j : Fin K.n} (hij : j ≠ i) :
    Disjoint (openSegment ℝ (K.vertex i) (K.vertex (finRotate K.n i)))
      (segment ℝ (K.vertex j) (K.vertex (finRotate K.n j))) := by
  rw [Set.disjoint_left]
  intro x hxi hxj
  rw [openSegment_eq_image] at hxi
  rw [segment_eq_image] at hxj
  obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hxi
  obtain ⟨s, ⟨hs0, hs1⟩, hxs⟩ := hxj
  let pi : K.Position := (i, ⟨t, le_of_lt ht0, ht1⟩)
  have hp : K.point pi = (1 - t) • K.vertex i + t • K.vertex (finRotate K.n i) := by
    simp [Polygon.point, pi, AffineMap.lineMap_apply_module]
  rcases lt_or_eq_of_le hs1 with hslt | rfl
  · let pj : K.Position := (j, ⟨s, hs0, hslt⟩)
    have hq : K.point pj = (1 - s) • K.vertex j + s • K.vertex (finRotate K.n j) := by
      simp [Polygon.point, pj, AffineMap.lineMap_apply_module]
    have heq : pi = pj := point_inj K (by rw [hp, hq]; exact hxs.symm)
    exact hij (congrArg Prod.fst heq).symm
  · let pj : K.Position := (finRotate K.n j, ⟨0, by norm_num⟩)
    have hq : K.point pj = (1 - (1 : ℝ)) • K.vertex j + (1 : ℝ) • K.vertex (finRotate K.n j) := by
      simp [Polygon.point, pj]
    have heq : pi = pj := point_inj K (by rw [hp, hq]; exact hxs.symm)
    have hval := congrArg (fun p : K.Position => (p.2 : ℝ)) heq
    simp [pi, pj] at hval
    linarith

lemma carrier_diff_openSegment (K : Polygon) (hn : 2 ≤ K.n) (i : Fin K.n) :
    K.carrier \ openSegment ℝ (K.vertex i) (K.vertex (finRotate K.n i)) =
      ⋃ j ∈ ({j : Fin K.n | j ≠ i} : Set (Fin K.n)),
        segment ℝ (K.vertex j) (K.vertex (finRotate K.n j)) := by
  ext x
  simp only [Set.mem_sdiff, mem_carrier_iff_exists_segment, Set.mem_iUnion, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨j, hxj⟩, hnot⟩
    by_cases hji : j = i
    · subst hji
      rw [segment_eq_image] at hxj
      obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hxj
      rcases eq_or_lt_of_le ht0 with rfl | ht0'
      · refine ⟨(finRotate K.n).symm j, finRotate_symm_ne_self hn j, ?_⟩
        simp only [sub_zero, one_smul, zero_smul, add_zero]
        have hrot : finRotate K.n ((finRotate K.n).symm j) = j := Equiv.apply_symm_apply _ _
        rw [hrot]
        exact right_mem_segment ℝ _ _
      · rcases eq_or_lt_of_le ht1 with rfl | ht1'
        · refine ⟨finRotate K.n j, finRotate_ne_self hn j, ?_⟩
          simp only [sub_self, zero_smul, one_smul, zero_add]
          exact left_mem_segment ℝ _ _
        · exfalso; apply hnot
          rw [openSegment_eq_image]
          exact ⟨t, ⟨ht0', ht1'⟩, rfl⟩
    · exact ⟨j, hji, hxj⟩
  · rintro ⟨j, hji, hxj⟩
    exact ⟨⟨j, hxj⟩, fun hxi => Set.disjoint_left.mp (openSegment_disjoint_other_edge K hji) hxi hxj⟩

lemma exists_mem_Ioo_not_mem {a b : ℝ} (hab : a < b) (S : Finset ℝ) :
    ∃ x ∈ Set.Ioo a b, x ∉ S := by
  have hinf : (Set.Ioo a b).Infinite := Set.Ioo_infinite hab
  obtain ⟨x, hx1, hx2⟩ := (hinf.sdiff S.finite_toSet).nonempty
  exact ⟨x, hx1, hx2⟩

lemma unique_crossing_on_pair {K : Polygon} (hK : K.IsDiagram)
    {i j : Fin K.n} {p₁ q₁ p₂ q₂ : K.Position}
    (hp1 : p₁.1 = i) (hq1 : q₁.1 = j) (hp2 : p₂.1 = i) (hq2 : q₂.1 = j)
    (hne1 : p₁ ≠ q₁) (hsh1 : K.SameShadow p₁ q₁) (hsh2 : K.SameShadow p₂ q₂) :
    p₁ = p₂ ∧ q₁ = q₂ := by
  have hdet : planarDet (K.edge i) (K.edge j) ≠ 0 := by
    rw [← hp1, ← hq1]; exact (hK p₁ q₁ hne1 hsh1).2.2.1
  have h0 : ((p₁.2 : ℝ) - (p₂.2 : ℝ)) * K.edge i 0 =
      ((q₁.2 : ℝ) - (q₂.2 : ℝ)) * K.edge j 0 := by
    have a1 := hsh1.1; have a2 := hsh2.1
    simp only [point_coord, hp1, hq1, hp2, hq2] at a1 a2; linarith
  have h1 : ((p₁.2 : ℝ) - (p₂.2 : ℝ)) * K.edge i 1 =
      ((q₁.2 : ℝ) - (q₂.2 : ℝ)) * K.edge j 1 := by
    have a1 := hsh1.2; have a2 := hsh2.2
    simp only [point_coord, hp1, hq1, hp2, hq2] at a1 a2; linarith
  have hdp : ((p₁.2 : ℝ) - (p₂.2 : ℝ)) * planarDet (K.edge i) (K.edge j) = 0 := by
    simp only [planarDet]
    calc ((p₁.2 : ℝ) - (p₂.2 : ℝ)) * (K.edge i 0 * K.edge j 1 - K.edge i 1 * K.edge j 0)
        = (((p₁.2 : ℝ) - (p₂.2 : ℝ)) * K.edge i 0) * K.edge j 1 -
          (((p₁.2 : ℝ) - (p₂.2 : ℝ)) * K.edge i 1) * K.edge j 0 := by ring
      _ = (((q₁.2 : ℝ) - (q₂.2 : ℝ)) * K.edge j 0) * K.edge j 1 -
          (((q₁.2 : ℝ) - (q₂.2 : ℝ)) * K.edge j 1) * K.edge j 0 := by rw [h0, h1]
      _ = 0 := by ring
  have hdq : ((q₁.2 : ℝ) - (q₂.2 : ℝ)) * planarDet (K.edge i) (K.edge j) = 0 := by
    simp only [planarDet]
    calc ((q₁.2 : ℝ) - (q₂.2 : ℝ)) * (K.edge i 0 * K.edge j 1 - K.edge i 1 * K.edge j 0)
        = K.edge i 0 * (((q₁.2 : ℝ) - (q₂.2 : ℝ)) * K.edge j 1) -
          K.edge i 1 * (((q₁.2 : ℝ) - (q₂.2 : ℝ)) * K.edge j 0) := by ring
      _ = K.edge i 0 * (((p₁.2 : ℝ) - (p₂.2 : ℝ)) * K.edge i 1) -
          K.edge i 1 * (((p₁.2 : ℝ) - (p₂.2 : ℝ)) * K.edge i 0) := by rw [← h0, ← h1]
      _ = 0 := by ring
  have hp_eq : (p₁.2 : ℝ) = (p₂.2 : ℝ) := sub_eq_zero.mp ((mul_eq_zero.mp hdp).resolve_right hdet)
  have hq_eq : (q₁.2 : ℝ) = (q₂.2 : ℝ) := sub_eq_zero.mp ((mul_eq_zero.mp hdq).resolve_right hdet)
  exact ⟨Prod.ext (hp1.trans hp2.symm) (Subtype.ext hp_eq),
    Prod.ext (hq1.trans hq2.symm) (Subtype.ext hq_eq)⟩

lemma crossing_positions_finite {K : Polygon} (hK : K.IsDiagram) :
    {p : K.Position | ∃ q : K.Position, q ≠ p ∧ K.SameShadow p q}.Finite := by
  classical
  let g : K.Position → Fin K.n × Fin K.n := fun p =>
    if h : ∃ q : K.Position, q ≠ p ∧ K.SameShadow p q then (p.1, (Classical.choose h).1)
    else (p.1, p.1)
  have hinj : Set.InjOn g {p : K.Position | ∃ q : K.Position, q ≠ p ∧ K.SameShadow p q} := by
    intro p₁ hp₁ p₂ hp₂ hg
    have hp1' : ∃ q : K.Position, q ≠ p₁ ∧ K.SameShadow p₁ q := hp₁
    have hp2' : ∃ q : K.Position, q ≠ p₂ ∧ K.SameShadow p₂ q := hp₂
    dsimp only [g] at hg
    rw [dif_pos hp1', dif_pos hp2'] at hg
    obtain ⟨hq1_ne, hq1_sh⟩ := Classical.choose_spec hp1'
    obtain ⟨hq2_ne, hq2_sh⟩ := Classical.choose_spec hp2'
    have h1 : p₁.1 = p₂.1 := (Prod.mk.inj hg).1
    have h2 : (Classical.choose hp1').1 = (Classical.choose hp2').1 := (Prod.mk.inj hg).2
    exact (unique_crossing_on_pair hK rfl rfl h1.symm h2.symm hq1_ne.symm hq1_sh hq2_sh).1
  exact Set.Finite.of_finite_image (Set.toFinite (g '' _)) hinj

lemma not_adj_crossing {K : Polygon} (hK : K.IsDiagram)
    {p q : K.Position} (hpq : p ≠ q) (hsh : K.SameShadow p q) (j : Fin K.n)
    (hp : p.1 = (finRotate K.n).symm j ∨ p.1 = j)
    (hq : q.1 = (finRotate K.n).symm j ∨ q.1 = j) : False := by
  have hdet := (hK p q hpq hsh).2.2.1
  let jp := (finRotate K.n).symm j
  have hrot : finRotate K.n jp = j := Equiv.apply_symm_apply _ _
  have hv_add : K.vertex j = K.vertex jp + K.edge jp := by
    simp [Polygon.edge, hrot]
  have hsame : ∀ i : Fin K.n, planarDet (K.edge i) (K.edge i) = 0 := fun i => by
    simp only [planarDet]; ring
  have hadj : ∀ (a b : K.Position), a.1 = jp → b.1 = j → K.SameShadow a b →
      planarDet (K.edge jp) (K.edge j) = 0 := by
    intro a b ha hb hab
    have h0 : (1 - (a.2 : ℝ)) * K.edge jp 0 = -((b.2 : ℝ) * K.edge j 0) := by
      have s0 := hab.1; simp only [point_coord, ha, hb] at s0
      have v0 := congrArg (fun x : Space => x 0) hv_add
      simp only [PiLp.add_apply] at v0; linarith
    have h1 : (1 - (a.2 : ℝ)) * K.edge jp 1 = -((b.2 : ℝ) * K.edge j 1) := by
      have s1 := hab.2; simp only [point_coord, ha, hb] at s1
      have v1 := congrArg (fun x : Space => x 1) hv_add
      simp only [PiLp.add_apply] at v1; linarith
    have hc : (1 - (a.2 : ℝ)) * planarDet (K.edge jp) (K.edge j) = 0 := by
      simp only [planarDet]
      calc (1 - (a.2 : ℝ)) * (K.edge jp 0 * K.edge j 1 - K.edge jp 1 * K.edge j 0)
          = ((1 - (a.2 : ℝ)) * K.edge jp 0) * K.edge j 1 -
            ((1 - (a.2 : ℝ)) * K.edge jp 1) * K.edge j 0 := by ring
        _ = (-(b.2 : ℝ) * K.edge j 0) * K.edge j 1 -
            (-(b.2 : ℝ) * K.edge j 1) * K.edge j 0 := by rw [h0, h1]; ring
        _ = 0 := by ring
    exact (mul_eq_zero.mp hc).resolve_left (by linarith [a.2.2.2])
  rcases hp with hp | hp <;> rcases hq with hq | hq
  · rw [hp, hq] at hdet; exact hdet (hsame _)
  · rw [hp, hq] at hdet; exact hdet (hadj p q hp hq hsh)
  · rw [hp, hq] at hdet
    have h0 := hadj q p hq hp (sameShadow_symm hsh)
    have hswap : planarDet (K.edge j) (K.edge jp) = - planarDet (K.edge jp) (K.edge j) := by
      simp only [planarDet]; ring
    exact hdet (by rw [hswap, h0, neg_zero])
  · rw [hp, hq] at hdet; exact hdet (hsame _)

def oldEdge {n : ℕ} (i : Fin n) (j : Fin (n + 1)) : Fin n :=
  if h : j.1 ≤ i.1 then ⟨j.1, by omega⟩
  else ⟨j.1 - 1, by omega⟩

lemma oldEdge_val {n : ℕ} (i : Fin n) (j : Fin (n + 1)) :
    (oldEdge i j : ℕ) = if j.1 ≤ i.1 then j.1 else j.1 - 1 := by
  simp only [oldEdge]; split_ifs <;> rfl

lemma oldEdge_mono {n : ℕ} (i : Fin n) : Monotone (oldEdge i) := by
  intro a b hab
  change (oldEdge i a : ℕ) ≤ (oldEdge i b : ℕ)
  rw [oldEdge_val, oldEdge_val]
  have hab' : a.1 ≤ b.1 := hab
  split_ifs <;> omega

lemma oldEdge_surj {n : ℕ} (i : Fin n) : Function.Surjective (oldEdge i) := by
  intro e
  by_cases h : e.1 ≤ i.1
  · refine ⟨⟨e.1, by omega⟩, Fin.ext ?_⟩; rw [oldEdge_val]; simp [h]
  · refine ⟨⟨e.1 + 1, by omega⟩, Fin.ext ?_⟩; rw [oldEdge_val]; simp only; split_ifs <;> omega

def liftEdge {n : ℕ} (i e : Fin n) : Fin (n + 1) :=
  if h : e.1 ≤ i.1 then ⟨e.1, by omega⟩
  else ⟨e.1 + 1, by omega⟩

lemma liftEdge_val {n : ℕ} (i e : Fin n) : (liftEdge i e : ℕ) = if e.1 ≤ i.1 then e.1 else e.1 + 1 := by
  simp only [liftEdge]; split_ifs <;> rfl

lemma oldEdge_liftEdge {n : ℕ} (i e : Fin n) : oldEdge i (liftEdge i e) = e := by
  apply Fin.ext; rw [oldEdge_val, liftEdge_val]; split_ifs <;> omega

lemma liftEdge_ne_left {n : ℕ} {i e : Fin n} (he : e ≠ i) :
    (liftEdge i e).1 ≠ i.1 := by
  have hne : e.1 ≠ i.1 := fun h => he (Fin.ext h)
  simp only [liftEdge]; split_ifs <;> simp <;> omega

lemma liftEdge_ne_right {n : ℕ} {i e : Fin n} (he : e ≠ i) :
    (liftEdge i e).1 ≠ i.1 + 1 := by
  have hne : e.1 ≠ i.1 := fun h => he (Fin.ext h)
  simp only [liftEdge]; split_ifs <;> simp <;> omega

lemma liftEdge_oldEdge {n : ℕ} {i : Fin n} {j : Fin (n + 1)}
    (_hj1 : j.1 ≠ i.1) (hj2 : j.1 ≠ i.1 + 1) :
    liftEdge i (oldEdge i j) = j := by
  apply Fin.ext
  by_cases h : j.1 ≤ i.1
  · simp [liftEdge, oldEdge, h]
  · simp only [liftEdge, oldEdge, dif_neg h]
    rw [dif_neg (by show ¬ (j.1 - 1 ≤ i.1); omega)]
    simp; omega

lemma oldEdge_ne_of_ne {n : ℕ} {i : Fin n} {j : Fin (n + 1)}
    (hj1 : j.1 ≠ i.1) (hj2 : j.1 ≠ i.1 + 1) :
    oldEdge i j ≠ i := by
  intro heq
  have hv := congrArg Fin.val heq
  rw [oldEdge_val] at hv
  split_ifs at hv <;> omega

def insVertex (K : Polygon) (i : Fin K.n) (b : Space) (j : Fin (K.n + 1)) : Space :=
  if h : j.1 ≤ i.1 then K.vertex ⟨j.1, by omega⟩
  else if j.1 = i.1 + 1 then b
  else K.vertex ⟨j.1 - 1, by omega⟩

lemma insVertex_left (K : Polygon) (i : Fin K.n) (b : Space)
    (j : Fin (K.n + 1)) (hj : j.1 = i.1) :
    insVertex K i b j = K.vertex i ∧
    insVertex K i b (finRotate (K.n + 1) j) = b := by
  constructor
  · simp only [insVertex, hj, le_refl, ↓reduceDIte]
  · have hrot : (finRotate (K.n + 1) j : ℕ) = i.1 + 1 := by
      rw [finRotate_val, hj]; exact Nat.mod_eq_of_lt (by omega)
    simp only [insVertex, hrot]; rw [dif_neg (by omega)]; simp

lemma insVertex_right (K : Polygon) (i : Fin K.n) (b : Space)
    (j : Fin (K.n + 1)) (hj : j.1 = i.1 + 1) :
    insVertex K i b j = b ∧
    insVertex K i b (finRotate (K.n + 1) j) = K.vertex (finRotate K.n i) := by
  constructor
  · simp only [insVertex, hj]; rw [dif_neg (by omega)]; simp
  · have hrot : (finRotate (K.n + 1) j : ℕ) = (i.1 + 2) % (K.n + 1) := by rw [finRotate_val, hj]
    have hroti : (finRotate K.n i : ℕ) = (i.1 + 1) % K.n := finRotate_val i
    by_cases hlast : i.1 + 1 < K.n
    · have h1 : (finRotate (K.n + 1) j : ℕ) = i.1 + 2 := by
        rw [hrot]; exact Nat.mod_eq_of_lt (by omega)
      simp only [insVertex, h1]; rw [dif_neg (by omega), if_neg (by omega)]
      congr 1; apply Fin.ext; rw [hroti, Nat.mod_eq_of_lt hlast]; simp
    · have hi : i.1 + 1 = K.n := by omega
      have h1 : (finRotate (K.n + 1) j : ℕ) = 0 := by
        rw [hrot, show i.1 + 2 = K.n + 1 by omega, Nat.mod_self]
      simp only [insVertex, h1]; rw [dif_pos (by omega)]
      congr 1; apply Fin.ext; rw [hroti, hi, Nat.mod_self]

lemma insVertex_other (K : Polygon) (i : Fin K.n) (b : Space)
    (j : Fin (K.n + 1)) (hj1 : j.1 ≠ i.1) (hj2 : j.1 ≠ i.1 + 1) :
    insVertex K i b j = K.vertex (oldEdge i j) ∧
    insVertex K i b (finRotate (K.n + 1) j) = K.vertex (finRotate K.n (oldEdge i j)) := by
  have hrotj : (finRotate (K.n + 1) j : ℕ) = (j.1 + 1) % (K.n + 1) := finRotate_val j
  have hroto : (finRotate K.n (oldEdge i j) : ℕ) = ((oldEdge i j : ℕ) + 1) % K.n := finRotate_val _
  by_cases hle : j.1 ≤ i.1
  · constructor
    · simp only [insVertex, oldEdge, hle, ↓reduceDIte]
    · have hr1 : (finRotate (K.n + 1) j : ℕ) = j.1 + 1 := by
        rw [hrotj]; exact Nat.mod_eq_of_lt (by omega)
      simp only [insVertex, hr1]; rw [dif_pos (by omega)]
      congr 1; apply Fin.ext; rw [hroto]; simp only [oldEdge, hle, ↓reduceDIte]
      exact (Nat.mod_eq_of_lt (by omega)).symm
  · constructor
    · simp only [insVertex, oldEdge, dif_neg hle, if_neg hj2]
    · by_cases hlast : j.1 < K.n
      · have hr1 : (finRotate (K.n + 1) j : ℕ) = j.1 + 1 := by
          rw [hrotj]; exact Nat.mod_eq_of_lt (by omega)
        simp only [insVertex, hr1]; rw [dif_neg (by omega), if_neg (by omega)]
        congr 1; apply Fin.ext; rw [hroto]; simp only [oldEdge, dif_neg hle]
        have hlt2 : j.1 - 1 + 1 < K.n := by omega
        rw [Nat.mod_eq_of_lt hlt2]; omega
      · have hj_eq : j.1 = K.n := by omega
        have hr1 : (finRotate (K.n + 1) j : ℕ) = 0 := by rw [hrotj, hj_eq, Nat.mod_self]
        simp only [insVertex, hr1]; rw [dif_pos (by omega)]
        congr 1; apply Fin.ext; rw [hroto]; simp only [oldEdge, dif_neg hle]
        have hmod : j.1 - 1 + 1 = K.n := by omega
        rw [hmod, Nat.mod_self]

lemma insPoly_carrier (K K' : Polygon) (hn : 2 ≤ K.n) (i : Fin K.n) (b : Space)
    (hn' : K'.n = K.n + 1)
    (hv' : ∀ j : Fin K'.n, K'.vertex j = insVertex K i b (j.cast hn')) :
    K'.carrier =
      (K.carrier \ openSegment ℝ (K.vertex i) (K.vertex (finRotate K.n i))) ∪
      segment ℝ (K.vertex i) b ∪ segment ℝ b (K.vertex (finRotate K.n i)) := by
  have hcast_rot : ∀ j : Fin K'.n,
      (finRotate K'.n j).cast hn' = finRotate (K.n + 1) (j.cast hn') := by
    intro j; apply Fin.ext; simp only [Fin.val_cast, finRotate_val, hn']
  rw [carrier_diff_openSegment K hn i]
  ext x
  simp only [mem_carrier_iff_exists_segment, Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨j, hxj⟩
    have hj_eq : K'.vertex j = insVertex K i b (j.cast hn') := hv' j
    have hj_rot : K'.vertex (finRotate K'.n j) =
        insVertex K i b (finRotate (K.n + 1) (j.cast hn')) := by rw [hv', hcast_rot]
    rw [hj_eq, hj_rot] at hxj
    by_cases h1 : (j.cast hn').1 = i.1
    · obtain ⟨ha, hb⟩ := insVertex_left K i b (j.cast hn') h1
      rw [ha, hb] at hxj; exact Or.inl (Or.inr hxj)
    · by_cases h2 : (j.cast hn').1 = i.1 + 1
      · obtain ⟨ha, hb⟩ := insVertex_right K i b (j.cast hn') h2
        rw [ha, hb] at hxj; exact Or.inr hxj
      · obtain ⟨ha, hb⟩ := insVertex_other K i b (j.cast hn') h1 h2
        rw [ha, hb] at hxj
        exact Or.inl (Or.inl ⟨oldEdge i (j.cast hn'), oldEdge_ne_of_ne h1 h2, hxj⟩)
  · rintro ((⟨e, hei, hxe⟩ | hxl) | hxr)
    · let j : Fin K'.n := (liftEdge i e).cast hn'.symm
      refine ⟨j, ?_⟩
      have h1 : (j.cast hn').1 ≠ i.1 := by simpa [j] using liftEdge_ne_left hei
      have h2 : (j.cast hn').1 ≠ i.1 + 1 := by simpa [j] using liftEdge_ne_right hei
      have ho : oldEdge i (j.cast hn') = e := by simpa [j] using oldEdge_liftEdge i e
      rw [hv', hv', hcast_rot]
      obtain ⟨ha, hb⟩ := insVertex_other K i b (j.cast hn') h1 h2
      rw [ha, hb, ho]; exact hxe
    · let j : Fin K'.n := (⟨i.1, by omega⟩ : Fin (K.n + 1)).cast hn'.symm
      refine ⟨j, ?_⟩
      rw [hv', hv', hcast_rot]
      obtain ⟨ha, hb⟩ := insVertex_left K i b (j.cast hn') (by simp [j])
      rw [ha, hb]; exact hxl
    · let j : Fin K'.n := (⟨i.1 + 1, by omega⟩ : Fin (K.n + 1)).cast hn'.symm
      refine ⟨j, ?_⟩
      rw [hv', hv', hcast_rot]
      obtain ⟨ha, hb⟩ := insVertex_right K i b (j.cast hn') (by simp [j])
      rw [ha, hb]; exact hxr

lemma mem_convexHull_triple {a b c x : Space} :
    x ∈ convexHull ℝ ({a, b, c} : Set Space) ↔
      ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧
        x = α • a + β • b + γ • c := by
  constructor
  · intro hx
    have hsub : convexHull ℝ ({a, b, c} : Set Space) ⊆
        {y | ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧
          y = α • a + β • b + γ • c} := by
      refine convexHull_min ?_ ?_
      · intro y hy
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
        rcases hy with rfl | rfl | rfl
        · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
      · intro y₁ hy₁ y₂ hy₂ t₁ t₂ ht1 ht2 ht12
        obtain ⟨α₁, β₁, γ₁, hα1, hβ1, hγ1, hs1, rfl⟩ := hy₁
        obtain ⟨α₂, β₂, γ₂, hα2, hβ2, hγ2, hs2, rfl⟩ := hy₂
        refine ⟨t₁ * α₁ + t₂ * α₂, t₁ * β₁ + t₂ * β₂, t₁ * γ₁ + t₂ * γ₂,
          by nlinarith, by nlinarith, by nlinarith, by nlinarith, ?_⟩
        module
    exact hsub hx
  · rintro ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩
    have ha : a ∈ convexHull ℝ ({a, b, c} : Set Space) := subset_convexHull ℝ _ (by simp)
    have hb : b ∈ convexHull ℝ ({a, b, c} : Set Space) := subset_convexHull ℝ _ (by simp)
    have hc : c ∈ convexHull ℝ ({a, b, c} : Set Space) := subset_convexHull ℝ _ (by simp)
    have hconv : Convex ℝ (convexHull ℝ ({a, b, c} : Set Space)) := convex_convexHull ℝ _
    by_cases h1 : α + β = 0
    · have hα0 : α = 0 := by linarith
      have hβ0 : β = 0 := by linarith
      have hγ1 : γ = 1 := by linarith
      simpa [hα0, hβ0, hγ1] using hc
    · have hpos : 0 < α + β := lt_of_le_of_ne (by linarith) (Ne.symm h1)
      have hab : (α / (α + β)) • a + (β / (α + β)) • b ∈
          convexHull ℝ ({a, b, c} : Set Space) :=
        hconv ha hb (div_nonneg hα (le_of_lt hpos)) (div_nonneg hβ (le_of_lt hpos))
          (by field_simp [ne_of_gt hpos])
      have hall := hconv hab hc (le_of_lt hpos) hγ (by linarith)
      convert hall using 1
      rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ (ne_of_gt hpos),
        mul_div_cancel₀ _ (ne_of_gt hpos)]

lemma not_collinear_affine_comb {a b c : Space}
    (hnc : ¬ Collinear ℝ ({a, b, c} : Set Space))
    {α β γ : ℝ} (hsum : α + β + γ = 0) (hlin : α • a + β • b + γ • c = 0) :
    α = 0 ∧ β = 0 ∧ γ = 0 := by
  have hcol_of : ∀ (u v w : Space), ({u, v, w} : Set Space) = {a, b, c} →
      ∀ t : ℝ, u = (1 - t) • v + t • w → False := by
    intro u v w hset t hu
    apply hnc
    rw [← hset, collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨v, w - v, fun x hx => ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨t, by rw [hu, vadd_eq_add]; module⟩
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp [vadd_eq_add]⟩
  by_cases hα : α ≠ 0
  · exfalso
    apply hcol_of a b c rfl (-γ / α)
    have h1 : α • a = (-β) • b + (-γ) • c := by
      calc α • a = α • a + β • b + γ • c - β • b - γ • c := by module
        _ = 0 - β • b - γ • c := by rw [hlin]
        _ = (-β) • b + (-γ) • c := by module
    have h2 := congrArg (fun x => α⁻¹ • x) h1
    rw [smul_smul, inv_mul_cancel₀ hα, one_smul, smul_add, smul_smul, smul_smul] at h2
    rw [h2]; congr 1
    · congr 1; field_simp [hα]; linarith
    · congr 1; ring
  · push Not at hα
    by_cases hβ : β ≠ 0
    · exfalso
      have hbc : b = c := by
        have hγ : γ = -β := by linarith
        rw [hα, zero_smul, zero_add, hγ, neg_smul, ← sub_eq_add_neg, ← smul_sub] at hlin
        exact sub_eq_zero.mp ((smul_eq_zero.mp hlin).resolve_left hβ)
      exact hcol_of b a c (by ext x; simp [or_left_comm]) 1 (by simp [hbc])
    · push Not at hβ
      exact ⟨hα, hβ, by linarith⟩

lemma mkInsPoly (K : Polygon) (hn : 2 ≤ K.n) (i : Fin K.n) (b : Space)
    (hnc : ¬ Collinear ℝ ({K.vertex i, b, K.vertex (finRotate K.n i)} : Set Space))
    (hinter : convexHull ℝ ({K.vertex i, b, K.vertex (finRotate K.n i)} : Set Space) ∩ K.carrier =
      segment ℝ (K.vertex i) (K.vertex (finRotate K.n i))) :
    ∃ (K' : Polygon) (hn' : K'.n = K.n + 1),
      PLStep K K' ∧
      (∀ j : Fin K'.n, K'.vertex j = insVertex K i b (j.cast hn')) := by
  let a := K.vertex i
  let c := K.vertex (finRotate K.n i)
  have hseg_pt : ∀ r : Fin (K.n + 1) × Set.Ico (0 : ℝ) 1,
      let x := AffineMap.lineMap (insVertex K i b r.1)
        (insVertex K i b (finRotate (K.n + 1) r.1)) (r.2 : ℝ)
      (r.1.1 = i.1 → x = AffineMap.lineMap a b (r.2 : ℝ)) ∧
      (r.1.1 = i.1 + 1 → x = AffineMap.lineMap b c (r.2 : ℝ)) ∧
      (r.1.1 ≠ i.1 → r.1.1 ≠ i.1 + 1 → x = K.point (oldEdge i r.1, r.2)) := by
    intro r
    refine ⟨fun h1 => ?_, fun h2 => ?_, fun h1 h2 => ?_⟩
    · obtain ⟨ha, hb⟩ := insVertex_left K i b r.1 h1; rw [ha, hb]
    · obtain ⟨ha, hb⟩ := insVertex_right K i b r.1 h2; rw [ha, hb]
    · obtain ⟨ha, hb⟩ := insVertex_other K i b r.1 h1 h2; rw [ha, hb]; rfl
  have hnot_ab_bc : ∀ t s : ℝ, 0 ≤ t → t < 1 → 0 ≤ s → s < 1 →
      AffineMap.lineMap a b t ≠ AffineMap.lineMap b c s := by
    intro t s _ ht1 _ _ heq
    have h0 : (1 - t) • a + (t - (1 - s)) • b + (-s) • c = 0 := by
      simp only [AffineMap.lineMap_apply_module] at heq
      calc (1 - t) • a + (t - (1 - s)) • b + (-s) • c
          = ((1 - t) • a + t • b) - ((1 - s) • b + s • c) := by module
        _ = 0 := sub_eq_zero.mpr heq
    linarith [(not_collinear_affine_comb hnc (by linarith) h0).1]
  have hnot_ab_seg : ∀ t : ℝ, 0 < t → t < 1 →
      AffineMap.lineMap a b t ∉ segment ℝ a c := by
    intro t ht0 _ hmem
    rw [segment_eq_image] at hmem
    obtain ⟨s, _, hs⟩ := hmem
    have h0 : ((1 - t) - (1 - s)) • a + t • b + (-s) • c = 0 := by
      simp only [AffineMap.lineMap_apply_module] at hs
      calc ((1 - t) - (1 - s)) • a + t • b + (-s) • c
          = ((1 - t) • a + t • b) - ((1 - s) • a + s • c) := by module
        _ = 0 := sub_eq_zero.mpr hs.symm
    linarith [(not_collinear_affine_comb hnc (by linarith) h0).2.1]
  have hnot_bc_seg : ∀ t : ℝ, 0 ≤ t → t < 1 →
      AffineMap.lineMap b c t ∉ segment ℝ a c := by
    intro t _ ht1 hmem
    rw [segment_eq_image] at hmem
    obtain ⟨s, _, hs⟩ := hmem
    have h0 : (-(1 - s)) • a + (1 - t) • b + (t - s) • c = 0 := by
      simp only [AffineMap.lineMap_apply_module] at hs
      calc (-(1 - s)) • a + (1 - t) • b + (t - s) • c
          = ((1 - t) • b + t • c) - ((1 - s) • a + s • c) := by module
        _ = 0 := sub_eq_zero.mpr hs.symm
    linarith [(not_collinear_affine_comb hnc (by linarith) h0).2.1]
  have hl_vs_other : ∀ (p q : Fin (K.n + 1) × Set.Ico (0 : ℝ) 1),
      p.1.1 = i.1 → q.1.1 ≠ i.1 → q.1.1 ≠ i.1 + 1 →
      AffineMap.lineMap a b (p.2 : ℝ) = K.point (oldEdge i q.1, q.2) → False := by
    intro p q hp hq1 hq2 heq
    rcases eq_or_lt_of_le p.2.2.1 with h0 | hpos
    · rw [← h0, AffineMap.lineMap_apply_zero] at heq
      have heq_pos : (i, ⟨0, by norm_num⟩) = (oldEdge i q.1, q.2) :=
        point_inj K (by simpa [Polygon.point, a] using heq)
      exact oldEdge_ne_of_ne hq1 hq2 (congrArg Prod.fst heq_pos).symm
    · have hmem : AffineMap.lineMap a b (p.2 : ℝ) ∈ segment ℝ a c := by
        rw [← hinter]
        refine ⟨?_, ⟨(oldEdge i q.1, q.2), heq.symm⟩⟩
        rw [mem_convexHull_triple]
        exact ⟨1 - (p.2 : ℝ), p.2, 0, by linarith [p.2.2.2], p.2.2.1, le_refl 0, by linarith, by
          simp [a, AffineMap.lineMap_apply_module]⟩
      exact hnot_ab_seg p.2 hpos p.2.2.2 hmem
  have hr_vs_other : ∀ (p q : Fin (K.n + 1) × Set.Ico (0 : ℝ) 1),
      p.1.1 = i.1 + 1 → q.1.1 ≠ i.1 → q.1.1 ≠ i.1 + 1 →
      AffineMap.lineMap b c (p.2 : ℝ) = K.point (oldEdge i q.1, q.2) → False := by
    intro p q hp hq1 hq2 heq
    have hmem : AffineMap.lineMap b c (p.2 : ℝ) ∈ segment ℝ a c := by
      rw [← hinter]
      refine ⟨?_, ⟨(oldEdge i q.1, q.2), heq.symm⟩⟩
      rw [mem_convexHull_triple]
      exact ⟨0, 1 - (p.2 : ℝ), p.2, le_refl 0, by linarith [p.2.2.2], p.2.2.1, by linarith, by
        simp [c, AffineMap.lineMap_apply_module]⟩
    exact hnot_bc_seg p.2 p.2.2.1 p.2.2.2 hmem
  have hab_ne : a ≠ b := by
    intro h
    have hcoef := not_collinear_affine_comb hnc (α := 1) (β := -1) (γ := 0) (by ring) (by simp [a, h])
    norm_num at hcoef
  have hbc_ne : b ≠ c := by
    intro h
    have hcoef := not_collinear_affine_comb hnc (α := 0) (β := 1) (γ := -1) (by ring) (by simp [c, h])
    norm_num at hcoef
  have hemb : Function.Injective fun p : Fin (K.n + 1) × Set.Ico (0 : ℝ) 1 =>
      AffineMap.lineMap (insVertex K i b p.1)
        (insVertex K i b (finRotate (K.n + 1) p.1)) (p.2 : ℝ) := by
    intro p q hpq
    dsimp only at hpq
    by_cases hp1 : p.1.1 = i.1
    · rw [(hseg_pt p).1 hp1] at hpq
      by_cases hq1 : q.1.1 = i.1
      · rw [(hseg_pt q).1 hq1] at hpq
        refine Prod.ext (Fin.ext (hp1.trans hq1.symm)) (Subtype.ext ?_)
        have hsub : ((p.2 : ℝ) - (q.2 : ℝ)) • (b - a) = 0 := by
          simp only [AffineMap.lineMap_apply_module] at hpq
          calc ((p.2 : ℝ) - (q.2 : ℝ)) • (b - a)
              = ((1 - (p.2 : ℝ)) • a + (p.2 : ℝ) • b) - ((1 - (q.2 : ℝ)) • a + (q.2 : ℝ) • b) := by module
            _ = 0 := sub_eq_zero.mpr hpq
        exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right (sub_ne_zero.mpr hab_ne.symm))
      · by_cases hq2 : q.1.1 = i.1 + 1
        · rw [(hseg_pt q).2.1 hq2] at hpq
          exact False.elim (hnot_ab_bc p.2 q.2 p.2.2.1 p.2.2.2 q.2.2.1 q.2.2.2 hpq)
        · rw [(hseg_pt q).2.2 hq1 hq2] at hpq
          exact False.elim (hl_vs_other p q hp1 hq1 hq2 hpq)
    · by_cases hp2 : p.1.1 = i.1 + 1
      · rw [(hseg_pt p).2.1 hp2] at hpq
        by_cases hq1 : q.1.1 = i.1
        · rw [(hseg_pt q).1 hq1] at hpq
          exact False.elim (hnot_ab_bc q.2 p.2 q.2.2.1 q.2.2.2 p.2.2.1 p.2.2.2 hpq.symm)
        · by_cases hq2 : q.1.1 = i.1 + 1
          · rw [(hseg_pt q).2.1 hq2] at hpq
            refine Prod.ext (Fin.ext (hp2.trans hq2.symm)) (Subtype.ext ?_)
            have hsub : ((p.2 : ℝ) - (q.2 : ℝ)) • (c - b) = 0 := by
              simp only [AffineMap.lineMap_apply_module] at hpq
              calc ((p.2 : ℝ) - (q.2 : ℝ)) • (c - b)
                  = ((1 - (p.2 : ℝ)) • b + (p.2 : ℝ) • c) - ((1 - (q.2 : ℝ)) • b + (q.2 : ℝ) • c) := by module
                _ = 0 := sub_eq_zero.mpr hpq
            exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right (sub_ne_zero.mpr hbc_ne.symm))
          · rw [(hseg_pt q).2.2 hq1 hq2] at hpq
            exact False.elim (hr_vs_other p q hp2 hq1 hq2 hpq)
      · rw [(hseg_pt p).2.2 hp1 hp2] at hpq
        by_cases hq1 : q.1.1 = i.1
        · rw [(hseg_pt q).1 hq1] at hpq
          exact False.elim (hl_vs_other q p hq1 hp1 hp2 hpq.symm)
        · by_cases hq2 : q.1.1 = i.1 + 1
          · rw [(hseg_pt q).2.1 hq2] at hpq
            exact False.elim (hr_vs_other q p hq2 hp1 hp2 hpq.symm)
          · rw [(hseg_pt q).2.2 hq1 hq2] at hpq
            have heq := point_inj K hpq
            have hfst : oldEdge i p.1 = oldEdge i q.1 := congrArg Prod.fst heq
            have hsnd : p.2 = q.2 := (Prod.mk.inj heq).2
            exact Prod.ext (by rw [← liftEdge_oldEdge hp1 hp2, ← liftEdge_oldEdge hq1 hq2, hfst]) hsnd
  let K' : Polygon := {
    n := K.n + 1
    pos := Nat.succ_pos K.n
    vertex := insVertex K i b
    embedded := hemb
  }
  have hcar := insPoly_carrier K K' hn i b rfl (fun _ => rfl)
  exact ⟨K', rfl, Or.inr ⟨i, b, hnc, hinter, hcar⟩, fun _ => rfl⟩

lemma subdivide_poly (K : Polygon) (hK : K.IsDiagram)
    (i : Fin K.n) (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1)
    (hfree : ∀ r : K.Position, r ≠ (i, ⟨t, le_of_lt ht0, ht1⟩) →
      ¬ K.SameShadow r (i, ⟨t, le_of_lt ht0, ht1⟩)) :
    ∃ (K' : Polygon) (hn' : K'.n = K.n + 1) (e : K'.Position ≃ K.Position),
      K.carrier = K'.carrier ∧
      K'.IsDiagram ∧
      (∀ j : Fin K'.n, K'.vertex j = insVertex K i (K.point (i, ⟨t, le_of_lt ht0, ht1⟩)) (j.cast hn')) ∧
      (∀ p : K'.Position, K'.point p = K.point (e p)) ∧
      (∀ p : K'.Position, (e p).1 = oldEdge i (p.1.cast hn')) ∧
      (∀ p q : K'.Position, posVal K' p ≤ posVal K' q ↔ posVal K (e p) ≤ posVal K (e q)) := by
  let b : Space := K.point (i, ⟨t, le_of_lt ht0, ht1⟩)
  let toOld : Fin (K.n + 1) × Set.Ico (0 : ℝ) 1 → K.Position := fun p =>
    if h1 : p.1.1 = i.1 then
      (i, ⟨t * (p.2 : ℝ), by nlinarith [p.2.2.1], by nlinarith [p.2.2.2]⟩)
    else if h2 : p.1.1 = i.1 + 1 then
      (i, ⟨t + (1 - t) * (p.2 : ℝ), by nlinarith [p.2.2.1], by nlinarith [p.2.2.2]⟩)
    else
      (oldEdge i p.1, p.2)
  let ofOld : K.Position → Fin (K.n + 1) × Set.Ico (0 : ℝ) 1 := fun q =>
    if h : q.1 = i then
      if hs : (q.2 : ℝ) < t then
        (⟨i.1, by omega⟩, ⟨(q.2 : ℝ) / t, div_nonneg q.2.2.1 (le_of_lt ht0), (div_lt_one ht0).mpr hs⟩)
      else
        (⟨i.1 + 1, by omega⟩, ⟨((q.2 : ℝ) - t) / (1 - t),
          div_nonneg (by linarith) (by linarith),
          (div_lt_one (by linarith)).mpr (by linarith [q.2.2.2])⟩)
    else
      (liftEdge i q.1, q.2)
  have hleft : Function.LeftInverse ofOld toOld := by
    intro p
    dsimp only [toOld, ofOld]
    by_cases h1 : p.1.1 = i.1
    · rw [dif_pos h1, dif_pos rfl]
      have hlt : t * (p.2 : ℝ) < t := by nlinarith [p.2.2.2]
      rw [dif_pos hlt]
      refine Prod.ext (Fin.ext h1.symm) (Subtype.ext ?_)
      simp [mul_div_cancel_left₀ _ (ne_of_gt ht0)]
    · rw [dif_neg h1]
      by_cases h2 : p.1.1 = i.1 + 1
      · rw [dif_pos h2, dif_pos rfl]
        have hge : ¬ t + (1 - t) * (p.2 : ℝ) < t := by nlinarith [p.2.2.1]
        rw [dif_neg hge]
        refine Prod.ext (Fin.ext h2.symm) (Subtype.ext ?_)
        have h1t : 1 - t ≠ 0 := by linarith
        field_simp [h1t]; ring
      · rw [dif_neg h2, dif_neg (oldEdge_ne_of_ne h1 h2)]
        exact Prod.ext (liftEdge_oldEdge h1 h2) rfl
  have hright : Function.RightInverse ofOld toOld := by
    intro q
    dsimp only [toOld, ofOld]
    by_cases h : q.1 = i
    · rw [dif_pos h]
      by_cases hs : (q.2 : ℝ) < t
      · rw [dif_pos hs, dif_pos rfl]
        refine Prod.ext h.symm (Subtype.ext ?_)
        exact mul_div_cancel₀ _ (ne_of_gt ht0)
      · rw [dif_neg hs, dif_neg (by simp), dif_pos rfl]
        refine Prod.ext h.symm (Subtype.ext ?_)
        have h1t : 1 - t ≠ 0 := by linarith
        field_simp [h1t]; ring
    · rw [dif_neg h, dif_neg (liftEdge_ne_left h), dif_neg (liftEdge_ne_right h)]
      exact Prod.ext (oldEdge_liftEdge i q.1) rfl
  have hpt : ∀ p : Fin (K.n + 1) × Set.Ico (0 : ℝ) 1,
      AffineMap.lineMap (insVertex K i b p.1) (insVertex K i b (finRotate (K.n + 1) p.1)) (p.2 : ℝ) =
      K.point (toOld p) := by
    intro p
    dsimp only [toOld]
    by_cases h1 : p.1.1 = i.1
    · rw [dif_pos h1]
      obtain ⟨ha, hb⟩ := insVertex_left K i b p.1 h1
      rw [ha, hb]
      apply space_ext <;>
        simp only [b, Polygon.point, AffineMap.lineMap_apply_module,
          PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
    · rw [dif_neg h1]
      by_cases h2 : p.1.1 = i.1 + 1
      · rw [dif_pos h2]
        obtain ⟨ha, hb⟩ := insVertex_right K i b p.1 h2
        rw [ha, hb]
        apply space_ext <;>
          simp only [b, Polygon.point, AffineMap.lineMap_apply_module,
            PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
      · rw [dif_neg h2]
        obtain ⟨ha, hb⟩ := insVertex_other K i b p.1 h1 h2
        rw [ha, hb]; rfl
  let K' : Polygon := {
    n := K.n + 1
    pos := Nat.succ_pos K.n
    vertex := insVertex K i b
    embedded := by
      intro p q hpq; dsimp only at hpq
      rw [hpt p, hpt q] at hpq
      exact hleft.injective (point_inj K hpq)
  }
  let e : K'.Position ≃ K.Position := ⟨toOld, ofOld, hleft, hright⟩
  have hK'pt : ∀ p : K'.Position, K'.point p = K.point (e p) := hpt
  have hK'fst : ∀ p : K'.Position, (e p).1 = oldEdge i p.1 := by
    intro p; change (toOld p).1 = oldEdge i p.1; dsimp only [toOld]
    by_cases h1 : p.1.1 = i.1
    · rw [dif_pos h1]; apply Fin.ext; rw [oldEdge_val]; simp [h1]
    · rw [dif_neg h1]
      by_cases h2 : p.1.1 = i.1 + 1
      · rw [dif_pos h2]; apply Fin.ext; rw [oldEdge_val]; simp only [h2]; split_ifs <;> omega
      · rw [dif_neg h2]
  have hK'edge_smul : ∀ j : Fin K'.n, ∃ c : ℝ, 0 < c ∧ K'.edge j = c • K.edge (oldEdge i j) := by
    intro j
    by_cases h1 : j.1 = i.1
    · refine ⟨t, ht0, ?_⟩
      have ho : oldEdge i j = i := Fin.ext (by rw [oldEdge_val]; simp [h1])
      rw [ho]
      obtain ⟨ha, hb⟩ := insVertex_left K i b j h1
      change insVertex K i b (finRotate (K.n + 1) j) - insVertex K i b j = t • K.edge i
      rw [ha, hb]
      apply space_ext <;>
        simp only [b, Polygon.point, Polygon.edge, AffineMap.lineMap_apply_module,
          PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
    · by_cases h2 : j.1 = i.1 + 1
      · refine ⟨1 - t, by linarith, ?_⟩
        have ho : oldEdge i j = i := Fin.ext (by rw [oldEdge_val]; simp only [h2]; split_ifs <;> omega)
        rw [ho]
        obtain ⟨ha, hb⟩ := insVertex_right K i b j h2
        change insVertex K i b (finRotate (K.n + 1) j) - insVertex K i b j = (1 - t) • K.edge i
        rw [ha, hb]
        apply space_ext <;>
          simp only [b, Polygon.point, Polygon.edge, AffineMap.lineMap_apply_module,
            PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
      · refine ⟨1, one_pos, ?_⟩
        rw [one_smul]
        obtain ⟨ha, hb⟩ := insVertex_other K i b j h1 h2
        change insVertex K i b (finRotate (K.n + 1) j) - insVertex K i b j = K.edge (oldEdge i j)
        rw [ha, hb]; rfl
  have hcar : K.carrier = K'.carrier := by
    ext x; simp only [Polygon.carrier, Set.mem_range]
    constructor
    · rintro ⟨q, rfl⟩; exact ⟨e.symm q, by rw [hK'pt, Equiv.apply_symm_apply]⟩
    · rintro ⟨p, rfl⟩; exact ⟨e p, (hK'pt p).symm⟩
  have hdiag : K'.IsDiagram := by
    intro p q hpq hsh
    have hepq : e p ≠ e q := fun h => hpq (e.injective h)
    have hesh : K.SameShadow (e p) (e q) := by simpa only [Polygon.SameShadow, hK'pt] using hsh
    obtain ⟨hp_pos, hq_pos, hdet, huniq⟩ := hK (e p) (e q) hepq hesh
    have hpos_of : ∀ r : K'.Position, (0 : ℝ) < ((e r).2 : ℝ) →
        e r ≠ (i, ⟨t, le_of_lt ht0, ht1⟩) → 0 < (r.2 : ℝ) := by
      intro r hrpos hrne
      rcases eq_or_lt_of_le r.2.2.1 with h0 | hlt
      · exfalso
        have hrpos' : (0 : ℝ) < ((toOld r).2 : ℝ) := hrpos
        have hrne' : toOld r ≠ (i, ⟨t, le_of_lt ht0, ht1⟩) := hrne
        dsimp only [toOld] at hrpos' hrne'
        by_cases h1 : r.1.1 = i.1
        · rw [dif_pos h1] at hrpos'; simp [← h0] at hrpos'
        · rw [dif_neg h1] at hrpos' hrne'
          by_cases h2 : r.1.1 = i.1 + 1
          · rw [dif_pos h2] at hrne'
            apply hrne'; refine Prod.ext rfl (Subtype.ext ?_); simp [← h0]
          · rw [dif_neg h2] at hrpos'; simp [← h0] at hrpos'
      · exact hlt
    have hp_net : e p ≠ (i, ⟨t, le_of_lt ht0, ht1⟩) := fun heq => by
      rw [heq] at hesh hepq; exact hfree (e q) hepq.symm (sameShadow_symm hesh)
    have hq_net : e q ≠ (i, ⟨t, le_of_lt ht0, ht1⟩) := fun heq => by
      rw [heq] at hesh hepq; exact hfree (e p) hepq hesh
    obtain ⟨cp, hcp, hpe⟩ := hK'edge_smul p.1
    obtain ⟨cq, hcq, hqe⟩ := hK'edge_smul q.1
    have hdet' : planarDet (K'.edge p.1) (K'.edge q.1) ≠ 0 := by
      rw [hpe, hqe, ← hK'fst p, ← hK'fst q]
      have hmul : planarDet (cp • K.edge (e p).1) (cq • K.edge (e q).1) =
          cp * cq * planarDet (K.edge (e p).1) (K.edge (e q).1) := by
        simp only [planarDet, PiLp.smul_apply, smul_eq_mul]; ring
      rw [hmul]; exact mul_ne_zero (mul_ne_zero (ne_of_gt hcp) (ne_of_gt hcq)) hdet
    refine ⟨hpos_of p hp_pos hp_net, hpos_of q hq_pos hq_net, hdet', fun r hr => ?_⟩
    have her : K.SameShadow (e r) (e p) := by simpa only [Polygon.SameShadow, hK'pt] using hr
    rcases huniq (e r) her with h1 | h2
    · exact Or.inl (e.injective h1)
    · exact Or.inr (e.injective h2)
  have hmono_pos : ∀ p q : K'.Position, posVal K' p ≤ posVal K' q ↔ posVal K (e p) ≤ posVal K (e q) := by
    have hstrict : ∀ p q : K'.Position, posVal K' p < posVal K' q → posVal K (e p) < posVal K (e q) := by
      intro p q hlt
      rw [posVal_lt_iff] at hlt ⊢
      rcases hlt with h1 | ⟨h1, h2⟩
      · have hle : oldEdge i p.1 ≤ oldEdge i q.1 := oldEdge_mono i (le_of_lt h1)
        rw [hK'fst p, hK'fst q]
        rcases lt_or_eq_of_le hle with hlt' | heq'
        · exact Or.inl hlt'
        · right; refine ⟨heq', ?_⟩
          have hv := congrArg Fin.val heq'; rw [oldEdge_val, oldEdge_val] at hv
          have h1v : p.1.1 < q.1.1 := h1
          have hp1 : p.1.1 = i.1 := by split_ifs at hv <;> omega
          have hq1 : q.1.1 = i.1 + 1 := by split_ifs at hv <;> omega
          change ((toOld p).2 : ℝ) < ((toOld q).2 : ℝ)
          dsimp only [toOld]; rw [dif_pos hp1, dif_neg (by omega), dif_pos hq1]
          dsimp only; nlinarith [p.2.2.2, q.2.2.1]
      · right; rw [hK'fst p, hK'fst q, h1]; refine ⟨rfl, ?_⟩
        change ((toOld p).2 : ℝ) < ((toOld q).2 : ℝ); dsimp only [toOld]
        by_cases hi1 : q.1.1 = i.1
        · rw [dif_pos (by rw [h1]; exact hi1), dif_pos hi1]; dsimp only; nlinarith
        · rw [dif_neg (by rw [h1]; exact hi1), dif_neg hi1]
          by_cases hi2 : q.1.1 = i.1 + 1
          · rw [dif_pos (by rw [h1]; exact hi2), dif_pos hi2]; dsimp only; nlinarith
          · rw [dif_neg (by rw [h1]; exact hi2), dif_neg hi2]; exact h2
    intro p q
    constructor
    · intro hle
      rcases eq_or_lt_of_le hle with heq | hlt
      · rw [posVal_inj heq]
      · exact le_of_lt (hstrict p q hlt)
    · intro hle; by_contra hnot; push Not at hnot; linarith [hstrict q p hnot]
  exact ⟨K', rfl, e, hcar, hdiag, fun _ => rfl, hK'pt, hK'fst, hmono_pos⟩

lemma not_collinear_vert_tri {u v w : Space}
    (hxy : (v 0 - u 0) ≠ 0 ∨ (v 1 - u 1) ≠ 0)
    (hw0 : w 0 = v 0) (hw1 : w 1 = v 1) (hw2 : w 2 ≠ v 2) :
    ¬ Collinear ℝ ({u, w, v} : Set Space) := by
  intro hcol
  rw [collinear_iff_exists_forall_eq_smul_vadd] at hcol
  obtain ⟨p₀, d, hd⟩ := hcol
  obtain ⟨tu, htu⟩ := hd u (by simp)
  obtain ⟨tw, htw⟩ := hd w (by simp)
  obtain ⟨tv, htv⟩ := hd v (by simp)
  have hwu : w - v = (tw - tv) • d := by rw [htw, htv]; simp only [vadd_eq_add]; module
  have hvu : v - u = (tv - tu) • d := by rw [htv, htu]; simp only [vadd_eq_add]; module
  have htwv : tw - tv ≠ 0 := by
    intro h0
    have := congrArg (fun x : Space => x 2) hwu
    simp only [h0, zero_smul, PiLp.sub_apply, PiLp.zero_apply] at this
    exact hw2 (sub_eq_zero.mp this)
  have hd0 : d 0 = 0 := by
    have := congrArg (fun x : Space => x 0) hwu
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hw0, sub_self] at this
    exact (mul_eq_zero.mp this.symm).resolve_left htwv
  have hd1 : d 1 = 0 := by
    have := congrArg (fun x : Space => x 1) hwu
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hw1, sub_self] at this
    exact (mul_eq_zero.mp this.symm).resolve_left htwv
  rcases hxy with h0 | h1
  · have := congrArg (fun x : Space => x 0) hvu
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hd0, mul_zero] at this; exact h0 this
  · have := congrArg (fun x : Space => x 1) hvu
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hd1, mul_zero] at this; exact h1 this

lemma vert_tri_inter_end {K : Polygon} (hK : K.IsDiagram) (e : Fin K.n) (z' : ℝ)
    (hsep : ∀ r s : K.Position, r ≠ s → K.SameShadow r s → r.1 = e →
      let z_new := (1 - (r.2 : ℝ)) * K.vertex e 2 + (r.2 : ℝ) * z'
      K.point s 2 < min (K.point r 2) z_new ∨ max (K.point r 2) z_new < K.point s 2) :
    convexHull ℝ ({K.vertex e, setZ (K.vertex (finRotate K.n e)) z', K.vertex (finRotate K.n e)} : Set Space) ∩
      K.carrier = segment ℝ (K.vertex e) (K.vertex (finRotate K.n e)) := by
  let v := K.vertex (finRotate K.n e)
  ext x
  constructor
  · rintro ⟨hx, s, rfl⟩
    rw [mem_convexHull_triple] at hx
    obtain ⟨α, β, γ, hα, hβ, hγ, hsum, hx_eq⟩ := hx
    have hxy0 : K.point s 0 = α * K.vertex e 0 + (β + γ) * v 0 := by
      have := congrArg (fun u : Space => u 0) hx_eq
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, setZ_zero] at this; linarith
    have hxy1 : K.point s 1 = α * K.vertex e 1 + (β + γ) * v 1 := by
      have := congrArg (fun u : Space => u 1) hx_eq
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, setZ_one] at this; linarith
    rcases eq_or_lt_of_le (show β + γ ≤ 1 by linarith) with h1 | hlt1
    · have hα0 : α = 0 := by linarith
      have hsh : K.SameShadow s (finRotate K.n e, ⟨0, by norm_num⟩) := by
        constructor
        · rw [hxy0, hα0, h1]; simp [Polygon.point, v]
        · rw [hxy1, hα0, h1]; simp [Polygon.point, v]
      by_cases hsj : s = (finRotate K.n e, ⟨0, by norm_num⟩)
      · rw [hsj]; simp only [Polygon.point, AffineMap.lineMap_apply_zero]; exact right_mem_segment ℝ _ _
      · exfalso; have hpos := (hK s (finRotate K.n e, ⟨0, by norm_num⟩) hsj hsh).2.1; simp at hpos
    · let r : K.Position := (e, ⟨β + γ, by linarith, hlt1⟩)
      have h1a : 1 - (β + γ) = α := by linarith
      have hsh : K.SameShadow r s := by
        constructor
        · rw [hxy0]; simp only [r, Polygon.point, v, AffineMap.lineMap_apply_module,
            PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, h1a]
        · rw [hxy1]; simp only [r, Polygon.point, v, AffineMap.lineMap_apply_module,
            PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, h1a]
      by_cases hrs : r = s
      · rw [← hrs, segment_eq_image]
        exact ⟨β + γ, ⟨by linarith, le_of_lt hlt1⟩, by
          simp [r, Polygon.point, AffineMap.lineMap_apply_module]⟩
      · exfalso
        have hs_sep := hsep r s hrs hsh rfl; dsimp only [r] at hs_sep
        have hxz : K.point s 2 = α * K.vertex e 2 + β * z' + γ * v 2 := by
          have := congrArg (fun u : Space => u 2) hx_eq
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, setZ_two] at this; linarith
        have hrz : K.point r 2 = α * K.vertex e 2 + (β + γ) * v 2 := by
          simp only [r, Polygon.point, v, AffineMap.lineMap_apply_module,
            PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, h1a]
        have hzn : (1 - (β + γ)) * K.vertex e 2 + (β + γ) * z' = α * K.vertex e 2 + (β + γ) * z' := by
          rw [h1a]
        have hlo : min (K.point r 2) ((1 - (β + γ)) * K.vertex e 2 + (β + γ) * z') ≤ K.point s 2 := by
          rw [hxz, hrz, hzn]
          rcases le_total (v 2) z' with hle | hle
          · rw [min_eq_left (by nlinarith)]; nlinarith
          · rw [min_eq_right (by nlinarith)]; nlinarith
        have hhi : K.point s 2 ≤ max (K.point r 2) ((1 - (β + γ)) * K.vertex e 2 + (β + γ) * z') := by
          rw [hxz, hrz, hzn]
          rcases le_total (v 2) z' with hle | hle
          · rw [max_eq_right (by nlinarith)]; nlinarith
          · rw [max_eq_left (by nlinarith)]; nlinarith
        rcases hs_sep with hlt | hgt <;> linarith
  · intro hx
    refine ⟨?_, ?_⟩
    · rw [segment_eq_image] at hx; obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hx
      rw [mem_convexHull_triple]
      exact ⟨1 - t, 0, t, by linarith, le_refl 0, ht0, by linarith, by simp⟩
    · rw [mem_carrier_iff_exists_segment]; exact ⟨e, hx⟩

lemma vert_tri_inter_start {K : Polygon} (hK : K.IsDiagram) (e : Fin K.n) (z' : ℝ)
    (hsep : ∀ r s : K.Position, r ≠ s → K.SameShadow r s → r.1 = e →
      let z_new := (1 - (r.2 : ℝ)) * z' + (r.2 : ℝ) * K.vertex (finRotate K.n e) 2
      K.point s 2 < min (K.point r 2) z_new ∨ max (K.point r 2) z_new < K.point s 2) :
    convexHull ℝ ({K.vertex e, setZ (K.vertex e) z', K.vertex (finRotate K.n e)} : Set Space) ∩
      K.carrier = segment ℝ (K.vertex e) (K.vertex (finRotate K.n e)) := by
  let v := K.vertex e
  let w := K.vertex (finRotate K.n e)
  ext x
  constructor
  · rintro ⟨hx, s, rfl⟩
    rw [mem_convexHull_triple] at hx
    obtain ⟨α, β, γ, hα, hβ, hγ, hsum, hx_eq⟩ := hx
    have hxy0 : K.point s 0 = (α + β) * v 0 + γ * w 0 := by
      have := congrArg (fun u : Space => u 0) hx_eq
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, setZ_zero] at this; linarith
    have hxy1 : K.point s 1 = (α + β) * v 1 + γ * w 1 := by
      have := congrArg (fun u : Space => u 1) hx_eq
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, setZ_one] at this; linarith
    rcases eq_or_lt_of_le (show γ ≤ 1 by linarith) with rfl | hlt1
    · have hα0 : α = 0 := by linarith
      have hβ0 : β = 0 := by linarith
      have hsh : K.SameShadow s (finRotate K.n e, ⟨0, by norm_num⟩) := by
        constructor
        · rw [hxy0, hα0, hβ0]; simp [Polygon.point, w]
        · rw [hxy1, hα0, hβ0]; simp [Polygon.point, w]
      by_cases hsj : s = (finRotate K.n e, ⟨0, by norm_num⟩)
      · rw [hsj]; simp only [Polygon.point, AffineMap.lineMap_apply_zero]; exact right_mem_segment ℝ _ _
      · exfalso; have hpos := (hK s (finRotate K.n e, ⟨0, by norm_num⟩) hsj hsh).2.1; simp at hpos
    · let r : K.Position := (e, ⟨γ, hγ, hlt1⟩)
      have h1g : 1 - γ = α + β := by linarith
      have hsh : K.SameShadow r s := by
        constructor
        · rw [hxy0]; simp only [r, Polygon.point, v, w, AffineMap.lineMap_apply_module,
            PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, h1g]
        · rw [hxy1]; simp only [r, Polygon.point, v, w, AffineMap.lineMap_apply_module,
            PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, h1g]
      by_cases hrs : r = s
      · rw [← hrs, segment_eq_image]
        exact ⟨γ, ⟨hγ, le_of_lt hlt1⟩, by simp [r, Polygon.point, AffineMap.lineMap_apply_module]⟩
      · exfalso
        have hs_sep := hsep r s hrs hsh rfl; dsimp only [r] at hs_sep
        have hxz : K.point s 2 = α * v 2 + β * z' + γ * w 2 := by
          have := congrArg (fun u : Space => u 2) hx_eq
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, setZ_two] at this; linarith
        have hrz : K.point r 2 = (α + β) * v 2 + γ * w 2 := by
          simp only [r, Polygon.point, v, w, AffineMap.lineMap_apply_module,
            PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, h1g]
        have hzn : (1 - γ) * z' + γ * w 2 = (α + β) * z' + γ * w 2 := by rw [h1g]
        have hlo : min (K.point r 2) ((1 - γ) * z' + γ * w 2) ≤ K.point s 2 := by
          rw [hxz, hrz, hzn]
          rcases le_total (v 2) z' with hle | hle
          · rw [min_eq_left (by nlinarith)]; nlinarith
          · rw [min_eq_right (by nlinarith)]; nlinarith
        have hhi : K.point s 2 ≤ max (K.point r 2) ((1 - γ) * z' + γ * w 2) := by
          rw [hxz, hrz, hzn]
          rcases le_total (v 2) z' with hle | hle
          · rw [max_eq_right (by nlinarith)]; nlinarith
          · rw [max_eq_left (by nlinarith)]; nlinarith
        rcases hs_sep with hlt | hgt <;> linarith
  · intro hx
    refine ⟨?_, ?_⟩
    · rw [segment_eq_image] at hx; obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hx
      rw [mem_convexHull_triple]
      exact ⟨1 - t, 0, t, by linarith, le_refl 0, ht0, by linarith, by simp⟩
    · rw [mem_carrier_iff_exists_segment]; exact ⟨e, hx⟩

lemma moveVertexZ (K : Polygon) (hK : K.IsDiagram) (hn : 3 ≤ K.n)
    (j : Fin K.n) (z' : ℝ)
    (hsep : ∀ r s : K.Position, r ≠ s → K.SameShadow r s →
      (r.1 = (finRotate K.n).symm j ∨ r.1 = j) →
      let z_new : ℝ :=
        if r.1 = j then (1 - (r.2 : ℝ)) * z' + (r.2 : ℝ) * K.vertex (finRotate K.n j) 2
        else (1 - (r.2 : ℝ)) * K.vertex ((finRotate K.n).symm j) 2 + (r.2 : ℝ) * z'
      K.point s 2 < min (K.point r 2) z_new ∨ max (K.point r 2) z_new < K.point s 2) :
    ∃ (K' : Polygon) (hn' : K'.n = K.n),
      PLEqv K K' ∧
      K'.IsDiagram ∧
      (∀ k : Fin K'.n, K'.vertex k =
        if k.cast hn' = j then setZ (K.vertex j) z' else K.vertex (k.cast hn')) ∧
      (∀ p : K'.Position,
        K'.point p 0 = K.point (p.1.cast hn', p.2) 0 ∧
        K'.point p 1 = K.point (p.1.cast hn', p.2) 1) ∧
      (∀ p q : K'.Position, K'.Over p q ↔ K.Over (p.1.cast hn', p.2) (q.1.cast hn', q.2)) := by
  by_cases hzeq : z' = K.vertex j 2
  · refine ⟨K, rfl, Relation.EqvGen.refl K, hK, ?_, fun p => ⟨rfl, rfl⟩, fun p q => Iff.rfl⟩
    intro k; split_ifs with hkj
    · subst hkj; apply space_ext <;> simp [hzeq]
    · rfl
  · let jp : Fin K.n := (finRotate K.n).symm j
    have hjp_rot : finRotate K.n jp = j := Equiv.apply_symm_apply _ _
    have hj_ne_prev : j ≠ jp := (finRotate_symm_ne_self (by omega) j).symm
    let v_new : Space := setZ (K.vertex j) z'
    let vK' : Fin K.n → Space := fun k => if k = j then v_new else K.vertex k
    have hvK'_xy : ∀ k : Fin K.n, vK' k 0 = K.vertex k 0 ∧ vK' k 1 = K.vertex k 1 := by
      intro k; dsimp only [vK']; split_ifs with hkj
      · subst hkj; simp [v_new]
      · exact ⟨rfl, rfl⟩
    have hpt'_xy : ∀ p : K.Position,
        AffineMap.lineMap (vK' p.1) (vK' (finRotate K.n p.1)) (p.2 : ℝ) 0 = K.point p 0 ∧
        AffineMap.lineMap (vK' p.1) (vK' (finRotate K.n p.1)) (p.2 : ℝ) 1 = K.point p 1 := by
      intro p; have h1 := hvK'_xy p.1; have h2 := hvK'_xy (finRotate K.n p.1)
      constructor <;>
        simp only [Polygon.point, AffineMap.lineMap_apply_module, PiLp.add_apply,
          PiLp.smul_apply, smul_eq_mul, h1.1, h1.2, h2.1, h2.2]
    have hpt'_z : ∀ p : K.Position,
        AffineMap.lineMap (vK' p.1) (vK' (finRotate K.n p.1)) (p.2 : ℝ) 2 =
        if p.1 = j then (1 - (p.2 : ℝ)) * z' + (p.2 : ℝ) * K.vertex (finRotate K.n j) 2
        else if p.1 = jp then (1 - (p.2 : ℝ)) * K.vertex jp 2 + (p.2 : ℝ) * z'
        else K.point p 2 := by
      intro p
      simp only [Polygon.point, AffineMap.lineMap_apply_module, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul, vK']
      by_cases h1 : p.1 = j
      · have hrot : finRotate K.n p.1 ≠ j := by rw [h1]; exact finRotate_ne_self (by omega) j
        rw [if_pos h1, if_pos h1, if_neg hrot, h1]; simp [v_new]
      · rw [if_neg h1, if_neg h1]
        by_cases h2 : p.1 = jp
        · have hrot : finRotate K.n p.1 = j := by rw [h2]; exact hjp_rot
          rw [if_pos h2, if_pos hrot, h2]; simp [v_new]
        · have hrot : finRotate K.n p.1 ≠ j := by
            intro h; apply h2
            exact (Equiv.symm_apply_apply (finRotate K.n) p.1).symm.trans (congrArg (finRotate K.n).symm h)
          rw [if_neg h2, if_neg hrot]
    have hpair_z : ∀ p q : K.Position, p ≠ q → K.SameShadow p q →
        (K.point q 2 < K.point p 2 ↔
          AffineMap.lineMap (vK' q.1) (vK' (finRotate K.n q.1)) (q.2 : ℝ) 2 <
          AffineMap.lineMap (vK' p.1) (vK' (finRotate K.n p.1)) (p.2 : ℝ) 2) := by
      intro p q hpq hsh
      by_cases hp : p.1 = jp ∨ p.1 = j
      · have hq : ¬ (q.1 = jp ∨ q.1 = j) := fun hq => not_adj_crossing hK hpq hsh j hp hq
        push Not at hq
        have hqz : AffineMap.lineMap (vK' q.1) (vK' (finRotate K.n q.1)) (q.2 : ℝ) 2 = K.point q 2 := by
          rw [hpt'_z q, if_neg hq.2, if_neg hq.1]
        have hs := hsep p q hpq hsh hp
        rw [hqz, hpt'_z p]
        rcases hp with hp1 | hp2
        · rw [if_neg (by rw [hp1]; exact hj_ne_prev.symm), if_pos hp1]
          dsimp only at hs; rw [if_neg (by rw [hp1]; exact hj_ne_prev.symm)] at hs
          rcases hs with hlt | hgt
          · obtain ⟨h1, h2⟩ := lt_min_iff.mp hlt; constructor <;> intro _ <;> linarith
          · obtain ⟨h1, h2⟩ := max_lt_iff.mp hgt; constructor <;> intro _ <;> linarith
        · rw [if_pos hp2]; dsimp only at hs; rw [if_pos hp2] at hs
          rcases hs with hlt | hgt
          · obtain ⟨h1, h2⟩ := lt_min_iff.mp hlt; constructor <;> intro _ <;> linarith
          · obtain ⟨h1, h2⟩ := max_lt_iff.mp hgt; constructor <;> intro _ <;> linarith
      · by_cases hq : q.1 = jp ∨ q.1 = j
        · push Not at hp
          have hpz : AffineMap.lineMap (vK' p.1) (vK' (finRotate K.n p.1)) (p.2 : ℝ) 2 = K.point p 2 := by
            rw [hpt'_z p, if_neg hp.2, if_neg hp.1]
          have hs := hsep q p hpq.symm (sameShadow_symm hsh) hq
          rw [hpz, hpt'_z q]
          rcases hq with hq1 | hq2
          · rw [if_neg (by rw [hq1]; exact hj_ne_prev.symm), if_pos hq1]
            dsimp only at hs; rw [if_neg (by rw [hq1]; exact hj_ne_prev.symm)] at hs
            rcases hs with hlt | hgt
            · obtain ⟨h1, h2⟩ := lt_min_iff.mp hlt; constructor <;> intro _ <;> linarith
            · obtain ⟨h1, h2⟩ := max_lt_iff.mp hgt; constructor <;> intro _ <;> linarith
          · rw [if_pos hq2]; dsimp only at hs; rw [if_pos hq2] at hs
            rcases hs with hlt | hgt
            · obtain ⟨h1, h2⟩ := lt_min_iff.mp hlt; constructor <;> intro _ <;> linarith
            · obtain ⟨h1, h2⟩ := max_lt_iff.mp hgt; constructor <;> intro _ <;> linarith
        · push Not at hp hq
          rw [hpt'_z p, hpt'_z q, if_neg hp.2, if_neg hp.1, if_neg hq.2, if_neg hq.1]
    let K' : Polygon := {
      n := K.n
      pos := K.pos
      vertex := vK'
      embedded := by
        intro p q hpq; by_contra hne
        have hsh : K.SameShadow p q := by
          constructor
          · rw [← (hpt'_xy p).1, ← (hpt'_xy q).1]; exact congrArg (fun x : Space => x 0) hpq
          · rw [← (hpt'_xy p).2, ← (hpt'_xy q).2]; exact congrArg (fun x : Space => x 1) hpq
        have hz : AffineMap.lineMap (vK' p.1) (vK' (finRotate K.n p.1)) (p.2 : ℝ) 2 =
            AffineMap.lineMap (vK' q.1) (vK' (finRotate K.n q.1)) (q.2 : ℝ) 2 :=
          congrArg (fun x : Space => x 2) hpq
        rcases over_or_over hne hsh with hov | hov
        · have := (hpair_z p q hne hsh).mp hov.2; linarith
        · have := (hpair_z q p (Ne.symm hne) (sameShadow_symm hsh)).mp hov.2; linarith
    }
    have hK'_sh : ∀ p q : K'.Position, K'.SameShadow p q ↔ K.SameShadow p q := fun p q => by
      simp only [Polygon.SameShadow, Polygon.point, K', (hpt'_xy p).1, (hpt'_xy p).2,
        (hpt'_xy q).1, (hpt'_xy q).2]
    have hK'_edge_xy : ∀ i : Fin K.n, K'.edge i 0 = K.edge i 0 ∧ K'.edge i 1 = K.edge i 1 := fun i => by
      have h1 := hvK'_xy i; have h2 := hvK'_xy (finRotate K.n i)
      constructor <;> simp only [Polygon.edge, K', PiLp.sub_apply, h1.1, h1.2, h2.1, h2.2]
    have hK'_diag : K'.IsDiagram := by
      intro p q hpq hsh
      obtain ⟨h1, h2, hdet, huniq⟩ := hK p q hpq ((hK'_sh p q).mp hsh)
      refine ⟨h1, h2, ?_, fun r hr => huniq r ((hK'_sh r p).mp hr)⟩
      simpa only [planarDet, (hK'_edge_xy p.1).1, (hK'_edge_xy p.1).2,
        (hK'_edge_xy q.1).1, (hK'_edge_xy q.1).2] using hdet
    have hK'_over : ∀ p q : K'.Position, K'.Over p q ↔ K.Over p q := by
      intro p q; constructor
      · rintro ⟨hsh, hz⟩; have hsh0 := (hK'_sh p q).mp hsh
        exact ⟨hsh0, (hpair_z p q (fun h => by subst h; linarith) hsh0).mpr hz⟩
      · rintro ⟨hsh0, hz⟩
        exact ⟨(hK'_sh p q).mpr hsh0, (hpair_z p q (fun h => by subst h; linarith) hsh0).mp hz⟩
    have htri1_nc : ¬ Collinear ℝ ({K.vertex jp, v_new, K.vertex (finRotate K.n jp)} : Set Space) := by
      rw [hjp_rot]; have hxy := edge_xy_ne_zero hK jp
      exact not_collinear_vert_tri (by simpa only [Polygon.edge, hjp_rot, PiLp.sub_apply] using hxy) rfl rfl hzeq
    have htri1_inter : convexHull ℝ ({K.vertex jp, v_new, K.vertex (finRotate K.n jp)} : Set Space) ∩
        K.carrier = segment ℝ (K.vertex jp) (K.vertex (finRotate K.n jp)) := by
      have hv_eq : setZ (K.vertex (finRotate K.n jp)) z' = v_new := by rw [hjp_rot]
      rw [← hv_eq]
      refine vert_tri_inter_end hK jp z' fun r s hrs hsh hre => ?_
      have hs := hsep r s hrs hsh (Or.inl hre); dsimp only at hs
      rwa [if_neg (by rw [hre]; exact hj_ne_prev.symm)] at hs
    obtain ⟨Q1, hnQ1, hstep1, hvQ1⟩ := mkInsPoly K (by omega) jp v_new htri1_nc htri1_inter
    have hvj' : K'.vertex j = v_new := by simp [K', vK']
    have hvj1' : K'.vertex (finRotate K'.n j) = K.vertex (finRotate K.n j) := by
      change vK' (finRotate K.n j) = K.vertex (finRotate K.n j)
      dsimp only [vK']; rw [if_neg (finRotate_ne_self (by omega) j)]
    have htri2_nc : ¬ Collinear ℝ ({K'.vertex j, K.vertex j, K'.vertex (finRotate K'.n j)} : Set Space) := by
      rw [hvj', hvj1']; have hxy := edge_xy_ne_zero hK j
      have hxy' : v_new 0 - K.vertex (finRotate K.n j) 0 ≠ 0 ∨
          v_new 1 - K.vertex (finRotate K.n j) 1 ≠ 0 := by
        simp only [v_new, setZ_zero, setZ_one]
        simp only [Polygon.edge, PiLp.sub_apply] at hxy
        rcases hxy with h0 | h1
        · left; intro hc; exact h0 (by linarith)
        · right; intro hc; exact h1 (by linarith)
      have hnc := not_collinear_vert_tri (u := K.vertex (finRotate K.n j)) (v := v_new) (w := K.vertex j)
        hxy' rfl rfl (Ne.symm hzeq)
      have hset : ({K.vertex (finRotate K.n j), K.vertex j, v_new} : Set Space) =
          {v_new, K.vertex j, K.vertex (finRotate K.n j)} := by ext y; simp [or_comm, or_left_comm]
      rwa [← hset]
    have htri2_inter : convexHull ℝ ({K'.vertex j, K.vertex j, K'.vertex (finRotate K'.n j)} : Set Space) ∩
        K'.carrier = segment ℝ (K'.vertex j) (K'.vertex (finRotate K'.n j)) := by
      have hv_eq : setZ (K'.vertex j) (K.vertex j 2) = K.vertex j := by
        rw [hvj']; apply space_ext <;> simp [v_new]
      rw [← hv_eq]
      refine vert_tri_inter_start hK'_diag j (K.vertex j 2) fun r s hrs hsh hre => ?_
      have hsh0 : K.SameShadow r s := (hK'_sh r s).mp hsh
      have hnot_s : ¬ (s.1 = jp ∨ s.1 = j) := fun hs' => not_adj_crossing hK hrs hsh0 j (Or.inr hre) hs'
      push Not at hnot_s
      have hsz : K'.point s 2 = K.point s 2 := by
        change AffineMap.lineMap (vK' s.1) (vK' (finRotate K.n s.1)) (s.2 : ℝ) 2 = K.point s 2
        rw [hpt'_z s, if_neg hnot_s.2, if_neg hnot_s.1]
      have hrz : K'.point r 2 = (1 - (r.2 : ℝ)) * z' + (r.2 : ℝ) * K.vertex (finRotate K.n j) 2 := by
        change AffineMap.lineMap (vK' r.1) (vK' (finRotate K.n r.1)) (r.2 : ℝ) 2 = _
        rw [hpt'_z r, if_pos hre]
      have hr0 : K.point r 2 = (1 - (r.2 : ℝ)) * K.vertex j 2 + (r.2 : ℝ) * K.vertex (finRotate K.n j) 2 := by
        simp only [Polygon.point, hre, AffineMap.lineMap_apply_module, PiLp.add_apply,
          PiLp.smul_apply, smul_eq_mul]
      have hs := hsep r s hrs hsh0 (Or.inr hre)
      dsimp only at hs ⊢; rw [if_pos hre] at hs
      rw [hsz, hrz, hvj1', ← hr0, min_comm, max_comm]; exact hs
    have hnK' : 2 ≤ K'.n := by change 2 ≤ K.n; omega
    obtain ⟨Q2, hnQ2, hstep2, hvQ2⟩ := mkInsPoly K' hnK' j (K.vertex j) htri2_nc htri2_inter
    have hcar_Q1 := insPoly_carrier K Q1 (by omega) jp v_new hnQ1 hvQ1
    have hcar_Q2 := insPoly_carrier K' Q2 hnK' j (K.vertex j) hnQ2 hvQ2
    have hQ1_eq_Q2 : Q1.carrier = Q2.carrier := by
      rw [hcar_Q1, hcar_Q2, carrier_diff_openSegment K (by omega) jp,
        carrier_diff_openSegment K' hnK' j]
      have hvjp' : K'.vertex jp = K.vertex jp := by
        change vK' jp = _; dsimp only [vK']; rw [if_neg hj_ne_prev.symm]
      have hvjp_rot' : K'.vertex (finRotate K'.n jp) = v_new := by
        change vK' (finRotate K.n jp) = v_new; rw [hjp_rot]; dsimp only [vK']; rw [if_pos rfl]
      have hsame_other : ∀ e : Fin K.n, e ≠ jp → e ≠ j →
          segment ℝ (K.vertex e) (K.vertex (finRotate K.n e)) =
          segment ℝ (K'.vertex e) (K'.vertex (finRotate K'.n e)) := by
        intro e he1 he2
        have hrot : finRotate K.n e ≠ j := by
          intro h; apply he1
          exact (Equiv.symm_apply_apply (finRotate K.n) e).symm.trans (congrArg (finRotate K.n).symm h)
        change segment ℝ _ _ = segment ℝ (vK' e) (vK' (finRotate K.n e))
        dsimp only [vK']; rw [if_neg he2, if_neg hrot]
      ext x
      simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, hjp_rot, hvj', hvj1']
      constructor
      · rintro ((⟨e, he1, hxe⟩ | hxl) | hxr)
        · by_cases he2 : e = j
          · subst he2; exact Or.inr hxe
          · exact Or.inl (Or.inl ⟨e, he2, by rwa [← hsame_other e he1 he2]⟩)
        · refine Or.inl (Or.inl ⟨jp, hj_ne_prev.symm, ?_⟩); rwa [hvjp', hvjp_rot']
        · exact Or.inl (Or.inr hxr)
      · rintro ((⟨e, he2, hxe⟩ | hxl) | hxr)
        · by_cases he1 : e = jp
          · subst he1; refine Or.inl (Or.inr ?_); rwa [hvjp', hvjp_rot'] at hxe
          · exact Or.inl (Or.inl ⟨e, he1, by rwa [hsame_other e he1 he2]⟩)
        · exact Or.inr hxl
        · exact Or.inl (Or.inl ⟨j, hj_ne_prev, hxr⟩)
    have heqv : PLEqv K K' :=
      Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ hstep1)
        (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inl hQ1_eq_Q2))
          (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ hstep2)))
    exact ⟨K', rfl, heqv, hK'_diag, fun _ => rfl, hpt'_xy, hK'_over⟩

lemma init_edge_blk (k : ℕ) (Q : Polygon) (seg : Fin Q.n → Fin 3)
    (f : Q.Position → Fin (k + 2))
    (hQ : Q.IsDiagram) (hmono : Monotone seg) (hsurj : Function.Surjective seg)
    (hself : ∀ p q : Q.Position, p ≠ q → seg p.1 = seg q.1 → ¬ Q.SameShadow p q)
    (hov : ∀ p q : Q.Position, seg p.1 = 1 ∧ seg q.1 = 2 ∨ seg p.1 = 2 ∧ seg q.1 = 0 →
      Q.SameShadow p q → Q.Over p q)
    (hf_mono : ∀ p q : Q.Position, posVal Q p ≤ posVal Q q → f p ≤ f q)
    (hf_sign : ∀ p q : Q.Position, seg p.1 = 0 → seg q.1 = 1 → Q.SameShadow p q →
      if (k + 1 - (f q).1) % 2 = 0 then Q.Over p q else Q.Over q p) :
    ∃ (Q₁ : Polygon) (seg₁ : Fin Q₁.n → Fin 3) (blk : Fin Q₁.n → Fin (k + 2)),
      PLEqv Q Q₁ ∧ Q₁.IsDiagram ∧ Monotone seg₁ ∧ Function.Surjective seg₁ ∧ Monotone blk ∧
      (∀ p q : Q₁.Position, p ≠ q → seg₁ p.1 = seg₁ q.1 → ¬ Q₁.SameShadow p q) ∧
      (∀ p q : Q₁.Position, seg₁ p.1 = 1 ∧ seg₁ q.1 = 2 ∨ seg₁ p.1 = 2 ∧ seg₁ q.1 = 0 →
        Q₁.SameShadow p q → Q₁.Over p q) ∧
      (∀ p q : Q₁.Position, seg₁ p.1 = 0 → seg₁ q.1 = 1 → Q₁.SameShadow p q →
        if (k + 1 - (blk q.1).1) % 2 = 0 then Q₁.Over p q else Q₁.Over q p) := by
  classical
  let pairsSet (K : Polygon) : Set (K.Position × K.Position) :=
    {pq | pq.1.1 = pq.2.1 ∧ (pq.1.2 : ℝ) < (pq.2.2 : ℝ) ∧
      (∃ r, r ≠ pq.1 ∧ K.SameShadow pq.1 r) ∧ (∃ r, r ≠ pq.2 ∧ K.SameShadow pq.2 r)}
  have hpairs_fin : ∀ (K : Polygon), K.IsDiagram → (pairsSet K).Finite := by
    intro K hK
    have hcr := crossing_positions_finite hK
    exact (hcr.prod hcr).subset (fun ⟨_, _⟩ ⟨_, _, ha, hb⟩ => ⟨ha, hb⟩)
  have hind : ∀ N : ℕ, ∀ (K : Polygon) (s : Fin K.n → Fin 3) (g : K.Position → Fin (k + 2)),
      (hK : K.IsDiagram) → Monotone s → Function.Surjective s →
      (∀ p q : K.Position, p ≠ q → s p.1 = s q.1 → ¬ K.SameShadow p q) →
      (∀ p q : K.Position, s p.1 = 1 ∧ s q.1 = 2 ∨ s p.1 = 2 ∧ s q.1 = 0 →
        K.SameShadow p q → K.Over p q) →
      (∀ p q : K.Position, posVal K p ≤ posVal K q → g p ≤ g q) →
      (∀ p q : K.Position, s p.1 = 0 → s q.1 = 1 → K.SameShadow p q →
        if (k + 1 - (g q).1) % 2 = 0 then K.Over p q else K.Over q p) →
      (hpairs_fin K hK).toFinset.card ≤ N →
      ∃ (Q₁ : Polygon) (seg₁ : Fin Q₁.n → Fin 3) (blk : Fin Q₁.n → Fin (k + 2)),
        PLEqv K Q₁ ∧ Q₁.IsDiagram ∧ Monotone seg₁ ∧ Function.Surjective seg₁ ∧ Monotone blk ∧
        (∀ p q : Q₁.Position, p ≠ q → seg₁ p.1 = seg₁ q.1 → ¬ Q₁.SameShadow p q) ∧
        (∀ p q : Q₁.Position, seg₁ p.1 = 1 ∧ seg₁ q.1 = 2 ∨ seg₁ p.1 = 2 ∧ seg₁ q.1 = 0 →
          Q₁.SameShadow p q → Q₁.Over p q) ∧
        (∀ p q : Q₁.Position, seg₁ p.1 = 0 → seg₁ q.1 = 1 → Q₁.SameShadow p q →
          if (k + 1 - (blk q.1).1) % 2 = 0 then Q₁.Over p q else Q₁.Over q p) := by
    intro N
    induction N with
    | zero =>
      intro K s g hK hm hs hsf ho hgm hgs hcard
      have hempty : ∀ pq, pq ∉ pairsSet K := by
        intro pq hpq
        have hpos : 0 < (hpairs_fin K hK).toFinset.card :=
          Finset.card_pos.mpr ⟨pq, (hpairs_fin K hK).mem_toFinset.mpr hpq⟩
        omega
      have hcr_fin : {q : K.Position | s q.1 = 1 ∧ ∃ p, s p.1 = 0 ∧ K.SameShadow p q}.Finite :=
        (crossing_positions_finite hK).subset fun q ⟨hq1, p, hp0, hsh⟩ =>
          ⟨p, fun h => by subst h; simp [hp0] at hq1, sameShadow_symm hsh⟩
      let X : Finset K.Position := hcr_fin.toFinset
      let blk : Fin K.n → Fin (k + 2) := fun e =>
        let S := (X.filter fun q => q.1 ≤ e).image g
        if h : S.Nonempty then S.max' h else 0
      have hblk_mono : Monotone blk := by
        intro e₁ e₂ he
        dsimp only [blk]
        split_ifs with h1 h2 h2
        · refine Finset.max'_le _ _ _ fun x hx => ?_
          apply Finset.le_max'
          rcases Finset.mem_image.mp hx with ⟨q, hq, rfl⟩
          rw [Finset.mem_filter] at hq
          exact Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨hq.1, hq.2.trans he⟩, rfl⟩
        · exfalso; apply h2
          obtain ⟨x, hx⟩ := h1
          rcases Finset.mem_image.mp hx with ⟨q, hq, rfl⟩
          rw [Finset.mem_filter] at hq
          exact ⟨g q, Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨hq.1, hq.2.trans he⟩, rfl⟩⟩
        · exact Fin.zero_le _
        · exact le_refl _
      refine ⟨K, s, blk, Relation.EqvGen.refl K, hK, hm, hs, hblk_mono, hsf, ho, ?_⟩
      intro p q hp0 hq1 hsh
      have hqX : q ∈ X := hcr_fin.mem_toFinset.mpr ⟨hq1, p, hp0, hsh⟩
      set Sq : Finset (Fin (k + 2)) := (X.filter fun r => r.1 ≤ q.1).image g
      have hq_mem_Sq : g q ∈ Sq :=
        Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨hqX, le_refl _⟩, rfl⟩
      have hS_ne : Sq.Nonempty := ⟨g q, hq_mem_Sq⟩
      have hblk_eq : blk q.1 = g q := by
        have hdef : blk q.1 = Sq.max' hS_ne := by dsimp only [blk]; exact dif_pos hS_ne
        rw [hdef]
        refine le_antisymm ?_ (Finset.le_max' Sq (g q) hq_mem_Sq)
        refine Finset.max'_le Sq hS_ne (g q) fun x hx => ?_
        rcases Finset.mem_image.mp hx with ⟨r, hr, rfl⟩
        rw [Finset.mem_filter] at hr
        rcases lt_or_eq_of_le hr.2 with hlt | heq
        · exact hgm r q (le_of_lt (posVal_lt_iff.mpr (Or.inl hlt)))
        · obtain ⟨hr1, pr, hpr0, hshr⟩ := hcr_fin.mem_toFinset.mp hr.1
          have hr_cr : ∃ u, u ≠ r ∧ K.SameShadow r u :=
            ⟨pr, fun h => by subst h; simp [hpr0] at hr1, sameShadow_symm hshr⟩
          have hq_cr : ∃ u, u ≠ q ∧ K.SameShadow q u :=
            ⟨p, fun h => by subst h; simp [hp0] at hq1, sameShadow_symm hsh⟩
          have h2eq : (r.2 : ℝ) = (q.2 : ℝ) := by
            rcases lt_trichotomy (r.2 : ℝ) (q.2 : ℝ) with hlt' | heq' | hgt'
            · exact False.elim (hempty (r, q) ⟨heq, hlt', hr_cr, hq_cr⟩)
            · exact heq'
            · exact False.elim (hempty (q, r) ⟨heq.symm, hgt', hq_cr, hr_cr⟩)
          rw [Prod.ext heq (Subtype.ext h2eq)]
      rw [hblk_eq]; exact hgs p q hp0 hq1 hsh
    | succ N ih =>
      intro K s g hK hm hs hsf ho hgm hgs hcard
      by_cases h0 : (hpairs_fin K hK).toFinset.card = 0
      · exact ih K s g hK hm hs hsf ho hgm hgs (by omega)
      · obtain ⟨⟨q₁, q₂⟩, hmem⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h0)
        obtain ⟨heq_e, hlt_2, _, _⟩ := (hpairs_fin K hK).mem_toFinset.mp hmem
        let cr_params : Finset ℝ :=
          ((crossing_positions_finite hK).toFinset.filter fun r => r.1 = q₁.1).image
            (fun r => (r.2 : ℝ))
        obtain ⟨t, ⟨ht1, ht2⟩, ht_not⟩ := exists_mem_Ioo_not_mem hlt_2 cr_params
        have ht0 : 0 < t := lt_of_le_of_lt q₁.2.2.1 ht1
        have ht_lt1 : t < 1 := lt_trans ht2 q₂.2.2.2
        have hfree : ∀ r : K.Position, r ≠ (q₁.1, ⟨t, le_of_lt ht0, ht_lt1⟩) →
            ¬ K.SameShadow r (q₁.1, ⟨t, le_of_lt ht0, ht_lt1⟩) := by
          intro r hrne hrsh; apply ht_not
          refine Finset.mem_image.mpr ⟨(q₁.1, ⟨t, le_of_lt ht0, ht_lt1⟩), ?_, rfl⟩
          rw [Finset.mem_filter]
          exact ⟨(crossing_positions_finite hK).mem_toFinset.mpr ⟨r, hrne, sameShadow_symm hrsh⟩, rfl⟩
        obtain ⟨K', hn', e, hcar, hK', hv', hpt, hfst, hpos_iff⟩ :=
          subdivide_poly K hK q₁.1 t ht0 ht_lt1 hfree
        let s' : Fin K'.n → Fin 3 := fun j => s (oldEdge q₁.1 (j.cast hn'))
        let g' : K'.Position → Fin (k + 2) := fun p => g (e p)
        have hs'_mono : Monotone s' := fun a b hab => hm (oldEdge_mono q₁.1 hab)
        have hs'_surj : Function.Surjective s' := fun c => by
          obtain ⟨i, hi⟩ := hs c; obtain ⟨j, hj⟩ := oldEdge_surj q₁.1 i
          exact ⟨j.cast hn'.symm, by simp [s', hj, hi]⟩
        have hsh_iff : ∀ a b : K'.Position, K'.SameShadow a b ↔ K.SameShadow (e a) (e b) :=
          fun a b => by simp only [Polygon.SameShadow, hpt]
        have hov_iff : ∀ a b : K'.Position, K'.Over a b ↔ K.Over (e a) (e b) :=
          fun a b => by simp only [Polygon.Over, hsh_iff, hpt]
        have hsf' : ∀ a b : K'.Position, a ≠ b → s' a.1 = s' b.1 → ¬ K'.SameShadow a b := fun a b hab hsab hsh =>
          hsf (e a) (e b) (fun h => hab (e.injective h))
            (by simpa only [s', ← hfst] using hsab) ((hsh_iff a b).mp hsh)
        have ho' : ∀ a b : K'.Position, s' a.1 = 1 ∧ s' b.1 = 2 ∨ s' a.1 = 2 ∧ s' b.1 = 0 →
            K'.SameShadow a b → K'.Over a b := fun a b hseg hsh => by
          rw [hov_iff]; exact ho (e a) (e b) (by simpa only [s', ← hfst] using hseg) ((hsh_iff a b).mp hsh)
        have hgm' : ∀ a b : K'.Position, posVal K' a ≤ posVal K' b → g' a ≤ g' b :=
          fun a b hab => hgm (e a) (e b) ((hpos_iff a b).mp hab)
        have hgs' : ∀ a b : K'.Position, s' a.1 = 0 → s' b.1 = 1 → K'.SameShadow a b →
            if (k + 1 - (g' b).1) % 2 = 0 then K'.Over a b else K'.Over b a := fun a b ha0 hb1 hsh => by
          have h := hgs (e a) (e b) (by simpa only [s', ← hfst] using ha0)
            (by simpa only [s', ← hfst] using hb1) ((hsh_iff a b).mp hsh)
          dsimp only [g']; split_ifs at h ⊢ <;> rwa [hov_iff]
        have hcard' : (hpairs_fin K' hK').toFinset.card ≤ N := by
          let img := (hpairs_fin K' hK').toFinset.image (fun pq => (e pq.1, e pq.2))
          have hsub : img ⊆ (hpairs_fin K hK).toFinset.erase (q₁, q₂) := by
            intro xy hxy
            rcases Finset.mem_image.mp hxy with ⟨⟨a, b⟩, hab, rfl⟩
            obtain ⟨heab, hltab, ⟨ra, hran, hrash⟩, ⟨rb, hrbn, hrbsh⟩⟩ := (hpairs_fin K' hK').mem_toFinset.mp hab
            have hlt_e : posVal K (e a) < posVal K (e b) := by
              by_contra hge; push Not at hge
              have hle' := (hpos_iff b a).mpr hge
              have hlt' : posVal K' a < posVal K' b := posVal_lt_iff.mpr (Or.inr ⟨heab, hltab⟩)
              linarith
            have hfst_eq : (e a).1 = (e b).1 := by rw [hfst, hfst, heab]
            have hlt2_e : ((e a).2 : ℝ) < ((e b).2 : ℝ) := by
              rcases posVal_lt_iff.mp hlt_e with hlt1 | ⟨_, hlt2⟩
              · exact absurd hfst_eq (ne_of_lt hlt1)
              · exact hlt2
            have hmem_K : (e a, e b) ∈ (hpairs_fin K hK).toFinset := by
              rw [(hpairs_fin K hK).mem_toFinset]
              exact ⟨hfst_eq, hlt2_e,
                ⟨e ra, fun h => hran (e.injective h), (hsh_iff a ra).mp hrash⟩,
                ⟨e rb, fun h => hrbn (e.injective h), (hsh_iff b rb).mp hrbsh⟩⟩
            refine Finset.mem_erase.mpr ⟨?_, hmem_K⟩
            intro heq_pair
            have hea : e a = q₁ := (Prod.mk.inj heq_pair).1
            have heb : e b = q₂ := (Prod.mk.inj heq_pair).2
            have ha_lt : posVal K (e a) < posVal K (q₁.1, ⟨t, le_of_lt ht0, ht_lt1⟩) := by
              rw [hea, posVal_lt_iff]; exact Or.inr ⟨rfl, ht1⟩
            have hb_gt : posVal K (q₁.1, ⟨t, le_of_lt ht0, ht_lt1⟩) < posVal K (e b) := by
              rw [heb, posVal_lt_iff]; exact Or.inr ⟨heq_e, ht2⟩
            let vmid : K'.Position := ((⟨q₁.1.1 + 1, by omega⟩ : Fin (K.n + 1)).cast hn'.symm, ⟨0, by norm_num⟩)
            have hvmid_pt : K'.point vmid = K.point (q₁.1, ⟨t, le_of_lt ht0, ht_lt1⟩) := by
              change AffineMap.lineMap (K'.vertex vmid.1) (K'.vertex (finRotate K'.n vmid.1)) 0 = _
              rw [AffineMap.lineMap_apply_zero, hv']
              exact (insVertex_right K q₁.1 _ (vmid.1.cast hn') (by simp [vmid])).1
            have hvmid_e : e vmid = (q₁.1, ⟨t, le_of_lt ht0, ht_lt1⟩) :=
              point_inj K (by rw [← hpt, hvmid_pt])
            have ha_lt' : posVal K' a < posVal K' vmid := by
              by_contra hge; push Not at hge
              have := (hpos_iff vmid a).mp hge; rw [hvmid_e] at this; linarith
            have hb_gt' : posVal K' vmid < posVal K' b := by
              by_contra hge; push Not at hge
              have := (hpos_iff b vmid).mp hge; rw [hvmid_e] at this; linarith
            have ha_eq_v : a.1 = vmid.1 := le_antisymm (posVal_le_imp_fst_le ha_lt'.le)
              (heab ▸ posVal_le_imp_fst_le hb_gt'.le)
            rcases posVal_lt_iff.mp ha_lt' with hlt1 | ⟨_, hlt2⟩
            · exact absurd ha_eq_v (ne_of_lt hlt1)
            · simp only [vmid] at hlt2; linarith [a.2.2.1]
          have hinj_img : Set.InjOn (fun pq : K'.Position × K'.Position => (e pq.1, e pq.2))
              ((hpairs_fin K' hK').toFinset : Set (K'.Position × K'.Position)) := fun p₁ _ p₂ _ h =>
            Prod.ext (e.injective (Prod.mk.inj h).1) (e.injective (Prod.mk.inj h).2)
          have hcard_img : img.card = (hpairs_fin K' hK').toFinset.card :=
            Finset.card_image_of_injOn hinj_img
          have hle1 : img.card ≤ ((hpairs_fin K hK).toFinset.erase (q₁, q₂)).card :=
            Finset.card_le_card hsub
          have herase : ((hpairs_fin K hK).toFinset.erase (q₁, q₂)).card + 1 =
              (hpairs_fin K hK).toFinset.card := by rw [Finset.card_erase_add_one hmem]
          omega
        obtain ⟨Q₁, seg₁, blk, heqv', hQ₁, hm₁, hs₁, hbm₁, hsf₁, ho₁, hgs₁⟩ :=
          ih K' s' g' hK' hs'_mono hs'_surj hsf' ho' hgm' hgs' hcard'
        exact ⟨Q₁, seg₁, blk, Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inl hcar)) heqv',
          hQ₁, hm₁, hs₁, hbm₁, hsf₁, ho₁, hgs₁⟩
  exact hind (hpairs_fin Q hQ).toFinset.card Q seg f hQ hmono hsurj hself hov hf_mono hf_sign (le_refl _)




def projK (m : ℕ) {n : ℕ} (i : Fin n) (j : Fin (n + m)) : Fin n :=
  if h1 : j.1 ≤ i.1 then ⟨j.1, by omega⟩
  else if j.1 ≤ i.1 + m then i
  else ⟨j.1 - m, by omega⟩

lemma projK_val (m : ℕ) {n : ℕ} (i : Fin n) (j : Fin (n + m)) :
    (projK m i j : ℕ) = if j.1 ≤ i.1 then j.1 else if j.1 ≤ i.1 + m then i.1 else j.1 - m := by
  simp only [projK]; split_ifs <;> rfl

lemma projK_mono (m : ℕ) {n : ℕ} (i : Fin n) : Monotone (projK m i) := by
  intro a b hab
  change (projK m i a : ℕ) ≤ (projK m i b : ℕ)
  rw [projK_val, projK_val]
  have hab' : a.1 ≤ b.1 := hab
  split_ifs <;> omega

lemma projK_surj (m : ℕ) {n : ℕ} (i : Fin n) : Function.Surjective (projK m i) := by
  intro e
  by_cases h : e.1 ≤ i.1
  · refine ⟨⟨e.1, by omega⟩, Fin.ext ?_⟩
    rw [projK_val]; simp [h]
  · refine ⟨⟨e.1 + m, by omega⟩, Fin.ext ?_⟩
    rw [projK_val]; simp only; split_ifs <;> omega

lemma projK_comp_oldEdge (m : ℕ) {n : ℕ} (i : Fin n) (k : ℕ) (hk : k ≤ m)
    (j : Fin (n + m + 1)) :
    projK m i (oldEdge ⟨i.1 + k, by omega⟩ j) = projK (m + 1) i j := by
  apply Fin.ext
  rw [projK_val, projK_val, oldEdge_val]
  simp only
  split_ifs <;> omega

lemma projK_ne_iff (m : ℕ) {n : ℕ} {i : Fin n} {j : Fin (n + m)} :
    projK m i j ≠ i ↔ j.1 < i.1 ∨ i.1 + m < j.1 := by
  constructor
  · intro hne
    by_contra h; push Not at h
    apply hne; apply Fin.ext; rw [projK_val]; split_ifs <;> omega
  · intro hor heq
    have hv := congrArg Fin.val heq
    rw [projK_val] at hv
    split_ifs at hv <;> omega

def liftK (m : ℕ) {n : ℕ} (i e : Fin n) : Fin (n + m) :=
  if h : e.1 ≤ i.1 then ⟨e.1, by omega⟩ else ⟨e.1 + m, by omega⟩

lemma liftK_val (m : ℕ) {n : ℕ} (i e : Fin n) :
    (liftK m i e : ℕ) = if e.1 ≤ i.1 then e.1 else e.1 + m := by
  simp only [liftK]; split_ifs <;> rfl

lemma projK_liftK (m : ℕ) {n : ℕ} (i e : Fin n) : projK m i (liftK m i e) = e := by
  apply Fin.ext; rw [projK_val, liftK_val]; split_ifs <;> omega

lemma liftK_projK (m : ℕ) {n : ℕ} {i : Fin n} {j : Fin (n + m)} (hj : projK m i j ≠ i) :
    liftK m i (projK m i j) = j := by
  have hor := (projK_ne_iff m).mp hj
  apply Fin.ext; rw [liftK_val, projK_val]
  split_ifs <;> omega

structure SubState (K : Polygon) (i : Fin K.n) (m : ℕ) (t_prev : ℝ) where
  K' : Polygon
  hn : K'.n = K.n + m
  e : K'.Position ≃ K.Position
  hcar : K.carrier = K'.carrier
  hdiag : K'.IsDiagram
  hpt : ∀ p, K'.point p = K.point (e p)
  hfst : ∀ p, (e p).1 = projK m i (p.1.cast hn)
  hother : ∀ j : Fin K'.n, projK m i (j.cast hn) ≠ i →
    K'.vertex j = K.vertex (projK m i (j.cast hn)) ∧
    K'.vertex (finRotate K'.n j) = K.vertex (finRotate K.n (projK m i (j.cast hn)))
  ht0 : 0 ≤ t_prev
  ht1 : t_prev < 1
  hv_last : K'.vertex ((⟨i.1 + m, by omega⟩ : Fin (K.n + m)).cast hn.symm) =
    K.point (i, ⟨t_prev, ht0, ht1⟩)
  hv_end : K'.vertex (finRotate K'.n ((⟨i.1 + m, by omega⟩ : Fin (K.n + m)).cast hn.symm)) =
    K.vertex (finRotate K.n i)
  hv_in : ∀ k : Fin K'.n, K'.vertex k ∈ K.carrier

private def subState_zero (K : Polygon) (hK : K.IsDiagram) (i : Fin K.n) :
    SubState K i 0 0 where
  K' := K
  hn := rfl
  e := Equiv.refl _
  hcar := rfl
  hdiag := hK
  hpt := fun _ => rfl
  hfst := fun p => by apply Fin.ext; rw [projK_val]; simp only [Equiv.refl_apply, Fin.val_cast, add_zero]; split_ifs <;> omega
  hother := fun j _ => by
    have hproj : projK 0 i (j.cast rfl) = j := by
      apply Fin.ext; rw [projK_val]; simp only [Fin.val_cast, add_zero]; split_ifs <;> omega
    rw [hproj]; exact ⟨rfl, rfl⟩
  ht0 := le_refl 0
  ht1 := zero_lt_one
  hv_last := by
    have h1 : ((⟨i.1 + 0, by omega⟩ : Fin (K.n + 0)).cast rfl) = i := Fin.ext (by simp)
    rw [h1]; simp [Polygon.point]
  hv_end := by
    have h1 : ((⟨i.1 + 0, by omega⟩ : Fin (K.n + 0)).cast rfl) = i := Fin.ext (by simp)
    rw [h1]
  hv_in := fun k => ⟨(k, ⟨0, by norm_num⟩), by simp [Polygon.point]⟩

private lemma subState_step {K : Polygon} {i : Fin K.n} {m : ℕ} {t_prev : ℝ}
    (S : SubState K i m t_prev) (t_next : ℝ) (htp : t_prev < t_next) (ht1 : t_next < 1)
    (hfree : ∀ r : K.Position, r ≠ (i, ⟨t_next, by linarith [S.ht0], ht1⟩) →
      ¬ K.SameShadow r (i, ⟨t_next, by linarith [S.ht0], ht1⟩)) :
    ∃ S' : SubState K i (m + 1) t_next,
      (∀ j : Fin S'.K'.n, (hj : j.1 ≤ i.1 + m) →
        S'.K'.vertex j = S.K'.vertex ((⟨j.1, by have := i.2; omega⟩ : Fin (K.n + m)).cast S.hn.symm)) := by
  let im : Fin S.K'.n := (⟨i.1 + m, by omega⟩ : Fin (K.n + m)).cast S.hn.symm
  let u : ℝ := (t_next - t_prev) / (1 - t_prev)
  have hu0 : 0 < u := div_pos (by linarith) (by linarith [S.ht1])
  have hu1 : u < 1 := (div_lt_one (by linarith [S.ht1])).mpr (by linarith)
  have h1tp : 1 - t_prev ≠ 0 := by linarith [S.ht1]
  have hpt_u : S.K'.point (im, ⟨u, le_of_lt hu0, hu1⟩) =
      K.point (i, ⟨t_next, by linarith [S.ht0], ht1⟩) := by
    have hv1 : S.K'.vertex im = K.point (i, ⟨t_prev, S.ht0, S.ht1⟩) := S.hv_last
    have hv2 : S.K'.vertex (finRotate S.K'.n im) = K.vertex (finRotate K.n i) := S.hv_end
    apply space_ext <;>
      simp only [Polygon.point, hv1, hv2, AffineMap.lineMap_apply_module,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, u] <;> field_simp [h1tp] <;> ring
  have he_u : S.e (im, ⟨u, le_of_lt hu0, hu1⟩) = (i, ⟨t_next, by linarith [S.ht0], ht1⟩) :=
    point_inj K (by rw [← S.hpt, hpt_u])
  have hfree_cur : ∀ r : S.K'.Position, r ≠ (im, ⟨u, le_of_lt hu0, hu1⟩) →
      ¬ S.K'.SameShadow r (im, ⟨u, le_of_lt hu0, hu1⟩) := by
    intro r hrne hrsh
    apply hfree (S.e r) (fun h => hrne (S.e.injective (h.trans he_u.symm)))
    simpa only [Polygon.SameShadow, ← S.hpt, ← he_u] using hrsh
  obtain ⟨K_next, hn_next, e_step, hcar_step, hdiag_next, hv_next, hpt_step, hfst_step, _⟩ :=
    subdivide_poly S.K' S.hdiag im u hu0 hu1 hfree_cur
  have hn' : K_next.n = K.n + (m + 1) := by have := S.hn; omega
  have hcast_rot : ∀ j : Fin K_next.n,
      (finRotate K_next.n j).cast hn_next = finRotate (S.K'.n + 1) (j.cast hn_next) := by
    intro j; apply Fin.ext; simp only [Fin.val_cast, finRotate_val, hn_next]
  have hkeep : ∀ j : Fin K_next.n, (hj : j.1 ≤ i.1 + m) →
      K_next.vertex j = S.K'.vertex ((⟨j.1, by have := i.2; omega⟩ : Fin (K.n + m)).cast S.hn.symm) := by
    intro j hj
    rw [hv_next]; simp only [insVertex, Fin.val_cast, im]
    rw [dif_pos (by omega)]
    rfl
  have hv_new : K_next.vertex ((⟨i.1 + (m + 1), by omega⟩ : Fin (K.n + (m + 1))).cast hn'.symm) =
      K.point (i, ⟨t_next, by linarith [S.ht0], ht1⟩) := by
    rw [hv_next]
    have hval : (((⟨i.1 + (m + 1), by omega⟩ : Fin (K.n + (m + 1))).cast hn'.symm).cast hn_next).1 =
        im.1 + 1 := by simp [im]; omega
    rw [(insVertex_right S.K' im _ _ hval).1, hpt_u]
  have hv_new_end : K_next.vertex (finRotate K_next.n
      ((⟨i.1 + (m + 1), by omega⟩ : Fin (K.n + (m + 1))).cast hn'.symm)) =
      K.vertex (finRotate K.n i) := by
    rw [hv_next, hcast_rot]
    have hval : (((⟨i.1 + (m + 1), by omega⟩ : Fin (K.n + (m + 1))).cast hn'.symm).cast hn_next).1 =
        im.1 + 1 := by simp [im]; omega
    rw [(insVertex_right S.K' im _ _ hval).2]
    exact S.hv_end
  have hfst' : ∀ p : K_next.Position, (S.e (e_step p)).1 = projK (m + 1) i (p.1.cast hn') := by
    intro p
    rw [S.hfst, hfst_step]
    have hstep_val : ((oldEdge im (p.1.cast hn_next)).cast S.hn) =
        oldEdge ⟨i.1 + m, Nat.add_lt_add_right i.2 m⟩ (p.1.cast hn') := by
      apply Fin.ext; rw [Fin.val_cast, oldEdge_val, oldEdge_val]; simp only [Fin.val_cast, im]
    rw [hstep_val]
    exact projK_comp_oldEdge m i m (le_refl m) (p.1.cast hn')
  have hother' : ∀ j : Fin K_next.n, projK (m + 1) i (j.cast hn') ≠ i →
      K_next.vertex j = K.vertex (projK (m + 1) i (j.cast hn')) ∧
      K_next.vertex (finRotate K_next.n j) = K.vertex (finRotate K.n (projK (m + 1) i (j.cast hn'))) := by
    intro j hjne
    have hor := (projK_ne_iff (m + 1)).mp hjne
    simp only [Fin.val_cast] at hor
    have hj1 : (j.cast hn_next).1 ≠ im.1 := by simp only [Fin.val_cast, im]; omega
    have hj2 : (j.cast hn_next).1 ≠ im.1 + 1 := by simp only [Fin.val_cast, im]; omega
    obtain ⟨ha, hb⟩ := insVertex_other S.K' im (S.K'.point (im, ⟨u, le_of_lt hu0, hu1⟩)) (j.cast hn_next) hj1 hj2
    have ho_eq : projK m i ((oldEdge im (j.cast hn_next)).cast S.hn) = projK (m + 1) i (j.cast hn') := by
      have h1 : (oldEdge im (j.cast hn_next)).cast S.hn = oldEdge ⟨i.1 + m, Nat.add_lt_add_right i.2 m⟩ (j.cast hn') := by
        apply Fin.ext; rw [Fin.val_cast, oldEdge_val, oldEdge_val]; simp only [Fin.val_cast, im]
      rw [h1]; exact projK_comp_oldEdge m i m (le_refl m) (j.cast hn')
    have ho_ne : projK m i ((oldEdge im (j.cast hn_next)).cast S.hn) ≠ i := by rwa [ho_eq]
    obtain ⟨hsa, hsb⟩ := S.hother (oldEdge im (j.cast hn_next)) ho_ne
    rw [ho_eq] at hsa hsb
    exact ⟨by rw [hv_next, ha, hsa], by rw [hv_next, hcast_rot, hb, hsb]⟩
  have hv_in' : ∀ k : Fin K_next.n, K_next.vertex k ∈ K.carrier := by
    intro k; rw [S.hcar, hcar_step]
    exact ⟨(k, ⟨0, by norm_num⟩), by simp [Polygon.point]⟩
  exact ⟨{
    K' := K_next, hn := hn', e := e_step.trans S.e, hcar := S.hcar.trans hcar_step,
    hdiag := hdiag_next, hpt := fun p => by simp only [Equiv.trans_apply, hpt_step, S.hpt],
    hfst := hfst', hother := hother', ht0 := by linarith [S.ht0], ht1 := ht1,
    hv_last := hv_new, hv_end := hv_new_end, hv_in := hv_in'
  }, hkeep⟩

lemma subdivide_four (K : Polygon) (hK : K.IsDiagram) (i : Fin K.n)
    (t₁ t₂ t₃ t₄ : ℝ) (h0 : 0 < t₁) (h12 : t₁ < t₂) (h23 : t₂ < t₃) (h34 : t₃ < t₄) (h4 : t₄ < 1)
    (hfree : ∀ t ∈ ({t₁, t₂, t₃, t₄} : Set ℝ), ∀ ht : t ∈ Set.Ico (0 : ℝ) 1,
      ∀ r : K.Position, r ≠ (i, ⟨t, ht⟩) → ¬ K.SameShadow r (i, ⟨t, ht⟩)) :
    ∃ (K' : Polygon) (hn' : K'.n = K.n + 4) (e : K'.Position ≃ K.Position),
      K.carrier = K'.carrier ∧
      K'.IsDiagram ∧
      (∀ p : K'.Position, K'.point p = K.point (e p)) ∧
      (∀ p : K'.Position, (e p).1 = projK 4 i (p.1.cast hn')) ∧
      (∀ j : Fin K'.n, projK 4 i (j.cast hn') ≠ i →
        K'.vertex j = K.vertex (projK 4 i (j.cast hn')) ∧
        K'.vertex (finRotate K'.n j) = K.vertex (finRotate K.n (projK 4 i (j.cast hn'))) ∧
        ∀ s : Set.Ico (0 : ℝ) 1, e (j, s) = (projK 4 i (j.cast hn'), s)) ∧
      (∀ k : Fin K'.n, K'.vertex k ∈ K.carrier) ∧
      K'.vertex ((⟨i.1 + 1, by omega⟩ : Fin (K.n + 4)).cast hn'.symm) =
        K.point (i, ⟨t₁, le_of_lt h0, by linarith⟩) ∧
      K'.vertex ((⟨i.1 + 2, by omega⟩ : Fin (K.n + 4)).cast hn'.symm) =
        K.point (i, ⟨t₂, by linarith, by linarith⟩) ∧
      K'.vertex ((⟨i.1 + 3, by omega⟩ : Fin (K.n + 4)).cast hn'.symm) =
        K.point (i, ⟨t₃, by linarith, by linarith⟩) ∧
      K'.vertex ((⟨i.1 + 4, by omega⟩ : Fin (K.n + 4)).cast hn'.symm) =
        K.point (i, ⟨t₄, by linarith, h4⟩) ∧
      (∀ s : Set.Ico (0 : ℝ) 1,
        ((e ((⟨i.1 + 1, by omega⟩ : Fin (K.n + 4)).cast hn'.symm, s)).2 : ℝ) =
          t₁ + (t₂ - t₁) * (s : ℝ)) ∧
      (∀ s : Set.Ico (0 : ℝ) 1,
        ((e ((⟨i.1 + 2, by omega⟩ : Fin (K.n + 4)).cast hn'.symm, s)).2 : ℝ) =
          t₂ + (t₃ - t₂) * (s : ℝ)) ∧
      (∀ s : Set.Ico (0 : ℝ) 1,
        ((e ((⟨i.1 + 3, by omega⟩ : Fin (K.n + 4)).cast hn'.symm, s)).2 : ℝ) =
          t₃ + (t₄ - t₃) * (s : ℝ)) := by
  let S0 := subState_zero K hK i
  obtain ⟨S1, hk1⟩ := subState_step S0 t₁ h0 (by linarith) (hfree t₁ (by simp) _)
  obtain ⟨S2, hk2⟩ := subState_step S1 t₂ h12 (by linarith) (hfree t₂ (by simp) _)
  obtain ⟨S3, hk3⟩ := subState_step S2 t₃ h23 (by linarith) (hfree t₃ (by simp) _)
  obtain ⟨S4, hk4⟩ := subState_step S3 t₄ h34 h4 (hfree t₄ (by simp) _)
  have hv1 : S4.K'.vertex ((⟨i.1 + 1, by omega⟩ : Fin (K.n + 4)).cast S4.hn.symm) =
      K.point (i, ⟨t₁, le_of_lt h0, by linarith⟩) := by
    rw [hk4 _ (by simp only [Fin.val_cast]; omega), hk3 _ (by simp only [Fin.val_cast]; omega),
      hk2 _ (by simp only [Fin.val_cast]; omega)]
    exact S1.hv_last
  have hv2 : S4.K'.vertex ((⟨i.1 + 2, by omega⟩ : Fin (K.n + 4)).cast S4.hn.symm) =
      K.point (i, ⟨t₂, by linarith, by linarith⟩) := by
    rw [hk4 _ (by simp only [Fin.val_cast]; omega), hk3 _ (by simp only [Fin.val_cast]; omega)]
    exact S2.hv_last
  have hv3 : S4.K'.vertex ((⟨i.1 + 3, by omega⟩ : Fin (K.n + 4)).cast S4.hn.symm) =
      K.point (i, ⟨t₃, by linarith, by linarith⟩) := by
    rw [hk4 _ (by simp only [Fin.val_cast]; omega)]
    exact S3.hv_last
  have hv4 : S4.K'.vertex ((⟨i.1 + 4, by omega⟩ : Fin (K.n + 4)).cast S4.hn.symm) =
      K.point (i, ⟨t₄, by linarith, h4⟩) := S4.hv_last
  have hother' : ∀ j : Fin S4.K'.n, projK 4 i (j.cast S4.hn) ≠ i →
      S4.K'.vertex j = K.vertex (projK 4 i (j.cast S4.hn)) ∧
      S4.K'.vertex (finRotate S4.K'.n j) = K.vertex (finRotate K.n (projK 4 i (j.cast S4.hn))) ∧
      ∀ s : Set.Ico (0 : ℝ) 1, S4.e (j, s) = (projK 4 i (j.cast S4.hn), s) := by
    intro j hj; obtain ⟨ha, hb⟩ := S4.hother j hj
    refine ⟨ha, hb, fun s => point_inj K ?_⟩
    rw [← S4.hpt]; simp only [Polygon.point, ha, hb]
  have hseg_param : ∀ (j : Fin S4.K'.n) (a_t b_t : ℝ)
      (ha0 : 0 ≤ a_t) (ha1 : a_t < 1) (hb0 : 0 ≤ b_t) (hb1 : b_t < 1) (hab : a_t < b_t),
      S4.K'.vertex j = K.point (i, ⟨a_t, ha0, ha1⟩) →
      S4.K'.vertex (finRotate S4.K'.n j) = K.point (i, ⟨b_t, hb0, hb1⟩) →
      ∀ s : Set.Ico (0 : ℝ) 1, ((S4.e (j, s)).2 : ℝ) = a_t + (b_t - a_t) * (s : ℝ) := by
    intro j a_t b_t ha0 ha1 hb0 hb1 hab hja hjb s
    have hpt_eq : K.point (S4.e (j, s)) = K.point (i, ⟨a_t + (b_t - a_t) * (s : ℝ),
        by nlinarith [s.2.1], by nlinarith [s.2.2]⟩) := by
      rw [← S4.hpt]
      apply space_ext <;>
        simp only [Polygon.point, hja, hjb, AffineMap.lineMap_apply_module,
          PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
    exact congrArg (fun p : K.Position => (p.2 : ℝ)) (point_inj K hpt_eq)
  have hrot1 : finRotate S4.K'.n ((⟨i.1 + 1, by omega⟩ : Fin (K.n + 4)).cast S4.hn.symm) =
      (⟨i.1 + 2, by omega⟩ : Fin (K.n + 4)).cast S4.hn.symm := by
    apply Fin.ext; rw [finRotate_val]; simp only [Fin.val_cast]
    exact Nat.mod_eq_of_lt (by have := S4.hn; omega)
  have hrot2 : finRotate S4.K'.n ((⟨i.1 + 2, by omega⟩ : Fin (K.n + 4)).cast S4.hn.symm) =
      (⟨i.1 + 3, by omega⟩ : Fin (K.n + 4)).cast S4.hn.symm := by
    apply Fin.ext; rw [finRotate_val]; simp only [Fin.val_cast]
    exact Nat.mod_eq_of_lt (by have := S4.hn; omega)
  have hrot3 : finRotate S4.K'.n ((⟨i.1 + 3, by omega⟩ : Fin (K.n + 4)).cast S4.hn.symm) =
      (⟨i.1 + 4, by omega⟩ : Fin (K.n + 4)).cast S4.hn.symm := by
    apply Fin.ext; rw [finRotate_val]; simp only [Fin.val_cast]
    exact Nat.mod_eq_of_lt (by have := S4.hn; omega)
  refine ⟨S4.K', S4.hn, S4.e, S4.hcar, S4.hdiag, S4.hpt, S4.hfst, hother', S4.hv_in,
    hv1, hv2, hv3, hv4, ?_, ?_, ?_⟩
  · exact hseg_param _ t₁ t₂ (le_of_lt h0) (by linarith) (by linarith) (by linarith) h12 hv1 (by rw [hrot1]; exact hv2)
  · exact hseg_param _ t₂ t₃ (by linarith) (by linarith) (by linarith) (by linarith) h23 hv2 (by rw [hrot2]; exact hv3)
  · exact hseg_param _ t₃ t₄ (by linarith) (by linarith) (by linarith) h4 h34 hv3 (by rw [hrot3]; exact hv4)

lemma subdivide4_and_lift (K : Polygon) (hK : K.IsDiagram) (hn : 3 ≤ K.n)
    (e i : Fin K.n) (p q : K.Position) (hp : p.1 = e) (_hq : q.1 = i) (hie : i ≠ e)
    (ε z_target : ℝ) (hε : 0 < ε)
    (hlo : 0 < (q.2 : ℝ) - 2 * ε) (hhi : (q.2 : ℝ) + 2 * ε < 1)
    (hiso : ∀ r s : K.Position, r ≠ s → K.SameShadow r s → r.1 = i →
      (q.2 : ℝ) - 2 * ε ≤ (r.2 : ℝ) → (r.2 : ℝ) ≤ (q.2 : ℝ) + 2 * ε → r = q ∧ s = p)
    (hside : (K.point p 2 < K.point (i, ⟨(q.2 : ℝ) - ε, by linarith, by linarith⟩) 2 ∧
              K.point p 2 < K.point (i, ⟨(q.2 : ℝ) + ε, by linarith, by linarith⟩) 2 ∧
              K.point p 2 < z_target) ∨
             (K.point (i, ⟨(q.2 : ℝ) - ε, by linarith, by linarith⟩) 2 < K.point p 2 ∧
              K.point (i, ⟨(q.2 : ℝ) + ε, by linarith, by linarith⟩) 2 < K.point p 2 ∧
              z_target < K.point p 2)) :
    ∃ (K' : Polygon) (hn' : K'.n = K.n + 4) (eqv : K'.Position ≃ K.Position),
      PLEqv K K' ∧
      K'.IsDiagram ∧
      (∀ r : K'.Position, (eqv r).1 = projK 4 i (r.1.cast hn')) ∧
      (∀ r : K'.Position, K'.point r 0 = K.point (eqv r) 0 ∧ K'.point r 1 = K.point (eqv r) 1) ∧
      (∀ r s : K'.Position, K'.Over r s ↔ K.Over (eqv r) (eqv s)) ∧
      (∀ j : Fin K'.n, projK 4 i (j.cast hn') ≠ i →
        K'.vertex j = K.vertex (projK 4 i (j.cast hn')) ∧
        K'.vertex (finRotate K'.n j) = K.vertex (finRotate K.n (projK 4 i (j.cast hn'))) ∧
        ∀ s : Set.Ico (0 : ℝ) 1, eqv (j, s) = (projK 4 i (j.cast hn'), s) ∧
          K'.point (j, s) = K.point (projK 4 i (j.cast hn'), s)) ∧
      (∀ k : Fin K'.n, (k.cast hn').1 ≠ i.1 + 2 → (k.cast hn').1 ≠ i.1 + 3 →
        K'.vertex k ∈ K.carrier) ∧
      K'.vertex ((⟨i.1 + 1, by omega⟩ : Fin (K.n + 4)).cast hn'.symm) =
        K.point (i, ⟨(q.2 : ℝ) - 2 * ε, le_of_lt hlo, by linarith⟩) ∧
      K'.vertex ((⟨i.1 + 2, by omega⟩ : Fin (K.n + 4)).cast hn'.symm) =
        setZ (K.point (i, ⟨(q.2 : ℝ) - ε, by linarith, by linarith⟩)) z_target ∧
      K'.vertex ((⟨i.1 + 3, by omega⟩ : Fin (K.n + 4)).cast hn'.symm) =
        setZ (K.point (i, ⟨(q.2 : ℝ) + ε, by linarith, by linarith⟩)) z_target ∧
      K'.vertex ((⟨i.1 + 4, by omega⟩ : Fin (K.n + 4)).cast hn'.symm) =
        K.point (i, ⟨(q.2 : ℝ) + 2 * ε, by linarith, hhi⟩) ∧
      (∀ r s : K'.Position, r ≠ s → K'.SameShadow r s →
        ((r.1.cast hn').1 = i.1 + 1 ∨ (r.1.cast hn').1 = i.1 + 2 ∨ (r.1.cast hn').1 = i.1 + 3) →
        eqv r = q ∧ eqv s = p ∧ (r.1.cast hn').1 = i.1 + 2) := by
  let t₁ := (q.2 : ℝ) - 2 * ε
  let t₂ := (q.2 : ℝ) - ε
  let t₃ := (q.2 : ℝ) + ε
  let t₄ := (q.2 : ℝ) + 2 * ε
  have hfree : ∀ t ∈ ({t₁, t₂, t₃, t₄} : Set ℝ), ∀ ht : t ∈ Set.Ico (0 : ℝ) 1,
      ∀ r : K.Position, r ≠ (i, ⟨t, ht⟩) → ¬ K.SameShadow r (i, ⟨t, ht⟩) := by
    intro t ht_mem ht r hrne hrsh
    have hbd : t₁ ≤ t ∧ t ≤ t₄ := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht_mem
      rcases ht_mem with rfl | rfl | rfl | rfl <;> constructor <;> dsimp only [t₁, t₂, t₃, t₄] <;> linarith
    have heq := (hiso (i, ⟨t, ht⟩) r hrne.symm (sameShadow_symm hrsh) rfl hbd.1 hbd.2).1
    have htq : t = (q.2 : ℝ) := congrArg (fun x : K.Position => (x.2 : ℝ)) heq
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht_mem
    rcases ht_mem with rfl | rfl | rfl | rfl <;> dsimp only [t₁, t₂, t₃, t₄] at htq <;> linarith
  obtain ⟨K4, hn4, e4, hcar4, hK4, hpt4, hfst4, hother4, hvin4,
    hv4_1, hv4_2, hv4_3, hv4_4, hpar4_1, hpar4_2, hpar4_3⟩ :=
    subdivide_four K hK i t₁ t₂ t₃ t₄ hlo (by dsimp [t₁, t₂]; linarith)
      (by dsimp [t₂, t₃]; linarith) (by dsimp [t₃, t₄]; linarith) hhi hfree
  let j1 : Fin K4.n := (⟨i.1 + 1, by omega⟩ : Fin (K.n + 4)).cast hn4.symm
  let j2 : Fin K4.n := (⟨i.1 + 2, by omega⟩ : Fin (K.n + 4)).cast hn4.symm
  let j3 : Fin K4.n := (⟨i.1 + 3, by omega⟩ : Fin (K.n + 4)).cast hn4.symm
  let j4 : Fin K4.n := (⟨i.1 + 4, by omega⟩ : Fin (K.n + 4)).cast hn4.symm
  have hrot_j1 : finRotate K4.n j1 = j2 := by
    apply Fin.ext; rw [finRotate_val]; simp only [j1, j2, Fin.val_cast]; exact Nat.mod_eq_of_lt (by omega)
  have hrot_j2 : finRotate K4.n j2 = j3 := by
    apply Fin.ext; rw [finRotate_val]; simp only [j2, j3, Fin.val_cast]; exact Nat.mod_eq_of_lt (by omega)
  have hrot_j3 : finRotate K4.n j3 = j4 := by
    apply Fin.ext; rw [finRotate_val]; simp only [j3, j4, Fin.val_cast]; exact Nat.mod_eq_of_lt (by omega)
  have hsymm_j2 : (finRotate K4.n).symm j2 = j1 := by rw [← hrot_j1]; exact Equiv.symm_apply_apply _ _
  have hsymm_j3 : (finRotate K4.n).symm j3 = j2 := by rw [← hrot_j2]; exact Equiv.symm_apply_apply _ _
  have hcr_j123 : ∀ r s : K4.Position, r ≠ s → K4.SameShadow r s →
      (r.1 = j1 ∨ r.1 = j2 ∨ r.1 = j3) →
      e4 r = q ∧ e4 s = p ∧ r.1 = j2 ∧ (r.2 : ℝ) = 1 / 2 := by
    intro r s hrs hrsh hmem
    have hsh0 : K.SameShadow (e4 r) (e4 s) := by simpa only [Polygon.SameShadow, hpt4] using hrsh
    have hne0 : e4 r ≠ e4 s := fun h => hrs (e4.injective h)
    have hfst_r : (e4 r).1 = i := by
      rw [hfst4]; apply Fin.ext; rw [projK_val]
      rcases hmem with h1 | h2 | h3
      · rw [h1]; simp only [j1, Fin.val_cast]; split_ifs <;> omega
      · rw [h2]; simp only [j2, Fin.val_cast]; split_ifs <;> omega
      · rw [h3]; simp only [j3, Fin.val_cast]; split_ifs <;> omega
    have hbd : t₁ ≤ ((e4 r).2 : ℝ) ∧ ((e4 r).2 : ℝ) ≤ t₄ := by
      rcases hmem with h1 | h2 | h3
      · have hpar := hpar4_1 r.2; rw [show (j1, r.2) = r from Prod.ext h1.symm rfl] at hpar; rw [hpar]
        dsimp only [t₁, t₂, t₄]; constructor <;> nlinarith [r.2.2.1, r.2.2.2]
      · have hpar := hpar4_2 r.2; rw [show (j2, r.2) = r from Prod.ext h2.symm rfl] at hpar; rw [hpar]
        dsimp only [t₁, t₂, t₃, t₄]; constructor <;> nlinarith [r.2.2.1, r.2.2.2]
      · have hpar := hpar4_3 r.2; rw [show (j3, r.2) = r from Prod.ext h3.symm rfl] at hpar; rw [hpar]
        dsimp only [t₁, t₃, t₄]; constructor <;> nlinarith [r.2.2.1, r.2.2.2]
    obtain ⟨hrq, hsp⟩ := hiso (e4 r) (e4 s) hne0 hsh0 hfst_r hbd.1 hbd.2
    have hqval : ((e4 r).2 : ℝ) = (q.2 : ℝ) := congrArg (fun x : K.Position => (x.2 : ℝ)) hrq
    rcases hmem with h1 | h2 | h3
    · exfalso; have hpar := hpar4_1 r.2; rw [show (j1, r.2) = r from Prod.ext h1.symm rfl] at hpar
      dsimp only [t₁, t₂] at hpar; nlinarith [r.2.2.2]
    · have hpar := hpar4_2 r.2; rw [show (j2, r.2) = r from Prod.ext h2.symm rfl] at hpar
      dsimp only [t₂, t₃] at hpar; exact ⟨hrq, hsp, h2, by nlinarith⟩
    · exfalso; have hpar := hpar4_3 r.2; rw [show (j3, r.2) = r from Prod.ext h3.symm rfl] at hpar
      dsimp only [t₃, t₄] at hpar; nlinarith [r.2.2.1]
  have hsep1 : ∀ r s : K4.Position, r ≠ s → K4.SameShadow r s →
      (r.1 = (finRotate K4.n).symm j2 ∨ r.1 = j2) →
      let z_new : ℝ :=
        if r.1 = j2 then (1 - (r.2 : ℝ)) * z_target + (r.2 : ℝ) * K4.vertex (finRotate K4.n j2) 2
        else (1 - (r.2 : ℝ)) * K4.vertex ((finRotate K4.n).symm j2) 2 + (r.2 : ℝ) * z_target
      K4.point s 2 < min (K4.point r 2) z_new ∨ max (K4.point r 2) z_new < K4.point s 2 := by
    intro r s hrs hrsh hr1; rw [hsymm_j2] at hr1
    obtain ⟨hrq, hsp, hrj2, hr2⟩ := hcr_j123 r s hrs hrsh (hr1.imp id Or.inl)
    dsimp only; rw [if_pos hrj2, hr2, hrot_j2, hv4_3]
    have hspz : K4.point s 2 = K.point p 2 := by rw [hpt4, hsp]
    have h2' : K4.vertex j2 = K.point (i, ⟨t₂, by dsimp [t₂]; linarith, by dsimp [t₂]; linarith⟩) := hv4_2
    have h3' : K4.vertex j3 = K.point (i, ⟨t₃, by dsimp [t₃]; linarith, by dsimp [t₃]; linarith⟩) := hv4_3
    have hrpz : K4.point r 2 = (1 / 2) * K.point (i, ⟨t₂, by dsimp [t₂]; linarith, by dsimp [t₂]; linarith⟩) 2 +
        (1 / 2) * K.point (i, ⟨t₃, by dsimp [t₃]; linarith, by dsimp [t₃]; linarith⟩) 2 := by
      simp only [Polygon.point, hrj2, hr2, hrot_j2, h2', h3', AffineMap.lineMap_apply_module,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [hspz, hrpz]
    rcases hside with ⟨ha, hc, hz⟩ | ⟨ha, hc, hz⟩
    · left; exact lt_min (by dsimp [t₂, t₃]; linarith) (by dsimp [t₃]; linarith)
    · right; exact max_lt (by dsimp [t₂, t₃]; linarith) (by dsimp [t₃]; linarith)
  obtain ⟨K5, hn5, heqv45, hK5, hv5, hxy5, hov5⟩ := moveVertexZ K4 hK4 (by omega) j2 z_target hsep1
  let j2_5 : Fin K5.n := j2.cast hn5.symm
  let j3_5 : Fin K5.n := j3.cast hn5.symm
  let j4_5 : Fin K5.n := j4.cast hn5.symm
  have hrot_j2_5 : finRotate K5.n j2_5 = j3_5 := by
    apply Fin.ext; rw [finRotate_val]; simp only [j2_5, j3_5, j2, j3, Fin.val_cast]; exact Nat.mod_eq_of_lt (by omega)
  have hsymm_j3_5 : (finRotate K5.n).symm j3_5 = j2_5 := by rw [← hrot_j2_5]; exact Equiv.symm_apply_apply _ _
  have hsep2 : ∀ r s : K5.Position, r ≠ s → K5.SameShadow r s →
      (r.1 = (finRotate K5.n).symm j3_5 ∨ r.1 = j3_5) →
      let z_new : ℝ :=
        if r.1 = j3_5 then (1 - (r.2 : ℝ)) * z_target + (r.2 : ℝ) * K5.vertex (finRotate K5.n j3_5) 2
        else (1 - (r.2 : ℝ)) * K5.vertex ((finRotate K5.n).symm j3_5) 2 + (r.2 : ℝ) * z_target
      K5.point s 2 < min (K5.point r 2) z_new ∨ max (K5.point r 2) z_new < K5.point s 2 := by
    intro r s hrs hrsh hr1; rw [hsymm_j3_5] at hr1
    let r4 : K4.Position := (r.1.cast hn5, r.2)
    let s4 : K4.Position := (s.1.cast hn5, s.2)
    have hr4s4 : r4 ≠ s4 := fun h => hrs <|
      Prod.ext (Fin.ext (by simpa [r4, s4] using congrArg (fun x : K4.Position => x.1.1) h)) (Prod.mk.inj h).2
    have hsh4 : K4.SameShadow r4 s4 :=
      ⟨(hxy5 r).1.symm.trans (hrsh.1.trans (hxy5 s).1), (hxy5 r).2.symm.trans (hrsh.2.trans (hxy5 s).2)⟩
    have hr4_mem : r4.1 = j1 ∨ r4.1 = j2 ∨ r4.1 = j3 := by
      rcases hr1 with h2 | h3
      · right; left; exact Fin.ext (by simp [r4, h2, j2_5])
      · right; right; exact Fin.ext (by simp [r4, h3, j3_5])
    obtain ⟨hrq, hsp, hr4j2, hr2⟩ := hcr_j123 r4 s4 hr4s4 hsh4 hr4_mem
    have hrj2_5 : r.1 = j2_5 := Fin.ext (by simpa [r4, j2_5] using congrArg Fin.val hr4j2)
    have hne_j23 : j2_5 ≠ j3_5 := by intro h; have := congrArg Fin.val h; simp [j2_5, j3_5, j2, j3] at this
    dsimp only; rw [if_neg (by rw [hrj2_5]; exact hne_j23), hr2, hsymm_j3_5]
    have hv5_j2 : K5.vertex j2_5 = setZ (K.point (i, ⟨t₂, by dsimp [t₂]; linarith, by dsimp [t₂]; linarith⟩)) z_target := by
      rw [hv5, if_pos (by simp [j2_5]), hv4_2]
    have hv5_j3 : K5.vertex j3_5 = K.point (i, ⟨t₃, by dsimp [t₃]; linarith, by dsimp [t₃]; linarith⟩) := by
      rw [hv5, if_neg (by intro h; have := congrArg Fin.val h; simp [j3_5, j2, j3] at this)]
      have hc : j3_5.cast hn5 = j3 := by simp [j3_5]
      rw [hc, hv4_3]
    have hs4_ne : s4.1 ≠ j1 ∧ s4.1 ≠ j2 := by
      have hs_e : (e4 s4).1 = e := by rw [hsp]; exact hp
      constructor
      · intro h; apply hie; rw [← hs_e, hfst4, h]
        apply Fin.ext; rw [projK_val]; simp only [j1, Fin.val_cast]; split_ifs <;> omega
      · intro h; apply hie; rw [← hs_e, hfst4, h]
        apply Fin.ext; rw [projK_val]; simp only [j2, Fin.val_cast]; split_ifs <;> omega
    have hsz : K5.point s 2 = K.point p 2 := by
      have hvs1 : K5.vertex s.1 = K4.vertex s4.1 := by rw [hv5, if_neg hs4_ne.2]
      have hvs2 : K5.vertex (finRotate K5.n s.1) = K4.vertex (finRotate K4.n s4.1) := by
        rw [hv5]
        have hcr : (finRotate K5.n s.1).cast hn5 = finRotate K4.n s4.1 := by
          apply Fin.ext; simp only [Fin.val_cast, finRotate_val, hn5, s4]
        rw [hcr, if_neg]
        intro h; apply hs4_ne.1; rw [← hsymm_j2, ← h]; exact (Equiv.symm_apply_apply _ _).symm
      have : K5.point s = K4.point s4 := by simp only [Polygon.point, hvs1, hvs2]; rfl
      rw [this, hpt4, hsp]
    have hr2' : (r.2 : ℝ) = 1 / 2 := hr2
    have hrz : K5.point r 2 = (1 / 2) * z_target + (1 / 2) * K.point (i, ⟨t₃, by dsimp [t₃]; linarith, by dsimp [t₃]; linarith⟩) 2 := by
      simp only [Polygon.point, hrj2_5, hr2', hrot_j2_5, hv5_j2, hv5_j3, AffineMap.lineMap_apply_module,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, setZ_two]; ring
    rw [hsz, hrz, hv5_j2, setZ_two]
    rcases hside with ⟨_, hc, hz⟩ | ⟨_, hc, hz⟩
    · left; exact lt_min (by dsimp [t₃]; linarith) (by linarith)
    · right; exact max_lt (by dsimp [t₃]; linarith) (by linarith)
  obtain ⟨K6, hn6, heqv56, hK6, hv6, hxy6, hov6⟩ := moveVertexZ K5 hK5 (by omega) j3_5 z_target hsep2
  have hn6_4 : K6.n = K.n + 4 := by omega
  let e64 : K6.Position ≃ K4.Position := Equiv.prodCongr (finCongr (hn6.trans hn5)) (Equiv.refl _)
  let eqv : K6.Position ≃ K.Position := e64.trans e4
  have hxy64 : ∀ r : K6.Position, K6.point r 0 = K.point (eqv r) 0 ∧ K6.point r 1 = K.point (eqv r) 1 := fun r =>
    ⟨(hxy6 r).1.trans ((hxy5 _).1.trans (by rw [hpt4]; rfl)), (hxy6 r).2.trans ((hxy5 _).2.trans (by rw [hpt4]; rfl))⟩
  have hov64 : ∀ r s : K6.Position, K6.Over r s ↔ K.Over (eqv r) (eqv s) := fun r s => by
    rw [hov6, hov5]; simp only [Polygon.Over, Polygon.SameShadow, hpt4]; rfl
  have hfst6 : ∀ r : K6.Position, (eqv r).1 = projK 4 i (r.1.cast hn6_4) := fun r => by
    change (e4 ((r.1.cast hn6).cast hn5, r.2)).1 = _; rw [hfst4]; rfl
  have hv6_of : ∀ k : Fin K6.n, (k.cast hn6_4).1 ≠ i.1 + 2 → (k.cast hn6_4).1 ≠ i.1 + 3 →
      K6.vertex k = K4.vertex ((k.cast hn6).cast hn5) := fun k hk2 hk3 => by
    rw [hv6, if_neg (by intro h; apply hk3; simpa [j3_5, j3] using congrArg Fin.val h)]
    rw [hv5, if_neg (by intro h; apply hk2; simpa [j2] using congrArg Fin.val h)]
  have hother6 : ∀ j : Fin K6.n, projK 4 i (j.cast hn6_4) ≠ i →
      K6.vertex j = K.vertex (projK 4 i (j.cast hn6_4)) ∧
      K6.vertex (finRotate K6.n j) = K.vertex (finRotate K.n (projK 4 i (j.cast hn6_4))) ∧
      ∀ s : Set.Ico (0 : ℝ) 1, eqv (j, s) = (projK 4 i (j.cast hn6_4), s) ∧
        K6.point (j, s) = K.point (projK 4 i (j.cast hn6_4), s) := by
    intro j hj
    have hor := (projK_ne_iff 4).mp hj; simp only [Fin.val_cast] at hor
    let j4' : Fin K4.n := (j.cast hn6).cast hn5
    obtain ⟨ha, hb, hc⟩ := hother4 j4' hj
    have h1 : K6.vertex j = K.vertex (projK 4 i (j.cast hn6_4)) := by
      rw [hv6_of j (by simp; omega) (by simp; omega)]; exact ha
    have hrot_ne2 : ((finRotate K6.n j).cast hn6_4).1 ≠ i.1 + 2 := by
      simp only [Fin.val_cast, finRotate_val]
      rcases hor with hlt | hgt
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
      · by_cases hlast : j.1 + 1 < K6.n
        · rw [Nat.mod_eq_of_lt hlast]; omega
        · rw [show j.1 + 1 = K6.n by omega, Nat.mod_self]; omega
    have hrot_ne3 : ((finRotate K6.n j).cast hn6_4).1 ≠ i.1 + 3 := by
      simp only [Fin.val_cast, finRotate_val]
      rcases hor with hlt | hgt
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
      · by_cases hlast : j.1 + 1 < K6.n
        · rw [Nat.mod_eq_of_lt hlast]; omega
        · rw [show j.1 + 1 = K6.n by omega, Nat.mod_self]; omega
    have h2 : K6.vertex (finRotate K6.n j) = K.vertex (finRotate K.n (projK 4 i (j.cast hn6_4))) := by
      rw [hv6_of _ hrot_ne2 hrot_ne3]
      have hcr : ((finRotate K6.n j).cast hn6).cast hn5 = finRotate K4.n j4' := by
        apply Fin.ext; simp only [Fin.val_cast, finRotate_val, hn6, hn5, j4']
      rw [hcr]; exact hb
    refine ⟨h1, h2, fun s => ⟨hc s, ?_⟩⟩
    simp only [Polygon.point, h1, h2]
  have hv6_1 : K6.vertex ((⟨i.1 + 1, by omega⟩ : Fin (K.n + 4)).cast hn6_4.symm) =
      K.point (i, ⟨t₁, le_of_lt hlo, by dsimp [t₁]; linarith⟩) := by
    rw [hv6_of _ (by simp) (by simp)]; exact hv4_1
  have hv6_2 : K6.vertex ((⟨i.1 + 2, by omega⟩ : Fin (K.n + 4)).cast hn6_4.symm) =
      setZ (K.point (i, ⟨t₂, by dsimp [t₂]; linarith, by dsimp [t₂]; linarith⟩)) z_target := by
    rw [hv6, if_neg (by intro h; have := congrArg Fin.val h; simp [j3_5, j3] at this)]
    rw [hv5, if_pos (Fin.ext (by simp [j2])), hv4_2]
  have hv6_3 : K6.vertex ((⟨i.1 + 3, by omega⟩ : Fin (K.n + 4)).cast hn6_4.symm) =
      setZ (K.point (i, ⟨t₃, by dsimp [t₃]; linarith, by dsimp [t₃]; linarith⟩)) z_target := by
    rw [hv6, if_pos (Fin.ext (by simp [j3_5, j3]))]
    rw [hv5, if_neg (by intro h; have := congrArg Fin.val h; simp [j3_5, j2, j3] at this)]
    have : K4.vertex (j3_5.cast hn5) = K4.vertex j3 := by congr 1
    rw [this, hv4_3]
  have hv6_4 : K6.vertex ((⟨i.1 + 4, by omega⟩ : Fin (K.n + 4)).cast hn6_4.symm) =
      K.point (i, ⟨t₄, by dsimp [t₄]; linarith, hhi⟩) := by
    rw [hv6_of _ (by simp) (by simp)]; exact hv4_4
  have hcr6 : ∀ r s : K6.Position, r ≠ s → K6.SameShadow r s →
      ((r.1.cast hn6_4).1 = i.1 + 1 ∨ (r.1.cast hn6_4).1 = i.1 + 2 ∨ (r.1.cast hn6_4).1 = i.1 + 3) →
      eqv r = q ∧ eqv s = p ∧ (r.1.cast hn6_4).1 = i.1 + 2 := by
    intro r s hrs hrsh hmem
    have hsh4 : K4.SameShadow (e64 r) (e64 s) := by
      have hr := hxy64 r; have hs := hxy64 s
      exact ⟨by rw [hpt4, hpt4]; exact hr.1.symm.trans (hrsh.1.trans hs.1),
             by rw [hpt4, hpt4]; exact hr.2.symm.trans (hrsh.2.trans hs.2)⟩
    have hmem4 : (e64 r).1 = j1 ∨ (e64 r).1 = j2 ∨ (e64 r).1 = j3 := by
      rcases hmem with h1 | h2 | h3
      · left; exact Fin.ext (by simpa [e64, j1] using h1)
      · right; left; exact Fin.ext (by simpa [e64, j2] using h2)
      · right; right; exact Fin.ext (by simpa [e64, j3] using h3)
    obtain ⟨hrq, hsp, hrj2, _⟩ := hcr_j123 (e64 r) (e64 s) (fun h => hrs (e64.injective h)) hsh4 hmem4
    exact ⟨hrq, hsp, by simpa [e64, j2] using congrArg Fin.val hrj2⟩
  refine ⟨K6, hn6_4, eqv,
    Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inl hcar4))
      (Relation.EqvGen.trans _ _ _ heqv45 heqv56),
    hK6, hfst6, hxy64, hov64, hother6,
    fun k hk2 hk3 => by rw [hv6_of k hk2 hk3]; exact hvin4 _,
    hv6_1, hv6_2, hv6_3, hv6_4, hcr6⟩




noncomputable def c1 (P d₁ d₂ x : Space) : ℝ :=
  planarDet (x - P) d₂ / planarDet d₁ d₂

noncomputable def c2 (P d₁ d₂ x : Space) : ℝ :=
  planarDet d₁ (x - P) / planarDet d₁ d₂

lemma cramer_0 (P : Space) {d₁ d₂ : Space} (hD : planarDet d₁ d₂ ≠ 0) (x : Space) :
    x 0 = P 0 + c1 P d₁ d₂ x * d₁ 0 + c2 P d₁ d₂ x * d₂ 0 := by
  have hmul : (P 0 + c1 P d₁ d₂ x * d₁ 0 + c2 P d₁ d₂ x * d₂ 0) * planarDet d₁ d₂ =
      x 0 * planarDet d₁ d₂ := by
    simp only [c1, c2]
    rw [add_mul, add_mul, mul_right_comm _ _ (planarDet d₁ d₂), div_mul_cancel₀ _ hD,
      mul_right_comm _ _ (planarDet d₁ d₂), div_mul_cancel₀ _ hD]
    simp only [planarDet, PiLp.sub_apply]; ring
  exact (mul_right_cancel₀ hD hmul).symm

lemma cramer_1 (P : Space) {d₁ d₂ : Space} (hD : planarDet d₁ d₂ ≠ 0) (x : Space) :
    x 1 = P 1 + c1 P d₁ d₂ x * d₁ 1 + c2 P d₁ d₂ x * d₂ 1 := by
  have hmul : (P 1 + c1 P d₁ d₂ x * d₁ 1 + c2 P d₁ d₂ x * d₂ 1) * planarDet d₁ d₂ =
      x 1 * planarDet d₁ d₂ := by
    simp only [c1, c2]
    rw [add_mul, add_mul, mul_right_comm _ _ (planarDet d₁ d₂), div_mul_cancel₀ _ hD,
      mul_right_comm _ _ (planarDet d₁ d₂), div_mul_cancel₀ _ hD]
    simp only [planarDet, PiLp.sub_apply]; ring
  exact (mul_right_cancel₀ hD hmul).symm

lemma xy_eq_iff_coords (P : Space) {d₁ d₂ : Space} (hD : planarDet d₁ d₂ ≠ 0) (x y : Space) :
    (x 0 = y 0 ∧ x 1 = y 1) ↔ c1 P d₁ d₂ x = c1 P d₁ d₂ y ∧ c2 P d₁ d₂ x = c2 P d₁ d₂ y := by
  constructor
  · rintro ⟨h0, h1⟩; constructor <;> simp only [c1, c2, planarDet, PiLp.sub_apply, h0, h1]
  · rintro ⟨h1, h2⟩
    exact ⟨by rw [cramer_0 P hD x, cramer_0 P hD y, h1, h2],
           by rw [cramer_1 P hD x, cramer_1 P hD y, h1, h2]⟩

lemma planarDet_coords (P : Space) {d₁ d₂ : Space} (hD : planarDet d₁ d₂ ≠ 0) (u x v y : Space) :
    planarDet (u - x) (v - y) =
      planarDet d₁ d₂ *
        ((c1 P d₁ d₂ u - c1 P d₁ d₂ x) * (c2 P d₁ d₂ v - c2 P d₁ d₂ y) -
         (c2 P d₁ d₂ u - c2 P d₁ d₂ x) * (c1 P d₁ d₂ v - c1 P d₁ d₂ y)) := by
  have hu0 := cramer_0 P hD u; have hu1 := cramer_1 P hD u
  have hx0 := cramer_0 P hD x; have hx1 := cramer_1 P hD x
  have hv0 := cramer_0 P hD v; have hv1 := cramer_1 P hD v
  have hy0 := cramer_0 P hD y; have hy1 := cramer_1 P hD y
  simp only [planarDet, PiLp.sub_apply, hu0, hu1, hx0, hx1, hv0, hv1, hy0, hy1]; ring

lemma c1_lineMap (P d₁ d₂ x y : Space) (t : ℝ) :
    c1 P d₁ d₂ (AffineMap.lineMap x y t) = (1 - t) * c1 P d₁ d₂ x + t * c1 P d₁ d₂ y := by
  simp only [c1, planarDet, AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.sub_apply,
    PiLp.smul_apply, smul_eq_mul]; ring

lemma c2_lineMap (P d₁ d₂ x y : Space) (t : ℝ) :
    c2 P d₁ d₂ (AffineMap.lineMap x y t) = (1 - t) * c2 P d₁ d₂ x + t * c2 P d₁ d₂ y := by
  simp only [c2, planarDet, AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.sub_apply,
    PiLp.smul_apply, smul_eq_mul]; ring

lemma c1_comb3 (P d₁ d₂ a b c : Space) {α β γ : ℝ} (hsum : α + β + γ = 1) :
    c1 P d₁ d₂ (α • a + β • b + γ • c) =
      α * c1 P d₁ d₂ a + β * c1 P d₁ d₂ b + γ * c1 P d₁ d₂ c := by
  simp only [c1, planarDet, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  have hnum : ((α * a 0 + β * b 0 + γ * c 0 - P 0) * d₂ 1 -
      (α * a 1 + β * b 1 + γ * c 1 - P 1) * d₂ 0) =
      α * ((a 0 - P 0) * d₂ 1 - (a 1 - P 1) * d₂ 0) +
      β * ((b 0 - P 0) * d₂ 1 - (b 1 - P 1) * d₂ 0) +
      γ * ((c 0 - P 0) * d₂ 1 - (c 1 - P 1) * d₂ 0) := by
    have h0 : P 0 = (α + β + γ) * P 0 := by rw [hsum, one_mul]
    have h1 : P 1 = (α + β + γ) * P 1 := by rw [hsum, one_mul]
    calc ((α * a 0 + β * b 0 + γ * c 0 - P 0) * d₂ 1 -
            (α * a 1 + β * b 1 + γ * c 1 - P 1) * d₂ 0)
        = ((α * a 0 + β * b 0 + γ * c 0 - (α + β + γ) * P 0) * d₂ 1 -
            (α * a 1 + β * b 1 + γ * c 1 - (α + β + γ) * P 1) * d₂ 0) := by rw [← h0, ← h1]
      _ = _ := by ring
  rw [hnum]; ring

lemma c2_comb3 (P d₁ d₂ a b c : Space) {α β γ : ℝ} (hsum : α + β + γ = 1) :
    c2 P d₁ d₂ (α • a + β • b + γ • c) =
      α * c2 P d₁ d₂ a + β * c2 P d₁ d₂ b + γ * c2 P d₁ d₂ c := by
  simp only [c2, planarDet, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  have hnum : (d₁ 0 * (α * a 1 + β * b 1 + γ * c 1 - P 1) -
      d₁ 1 * (α * a 0 + β * b 0 + γ * c 0 - P 0)) =
      α * (d₁ 0 * (a 1 - P 1) - d₁ 1 * (a 0 - P 0)) +
      β * (d₁ 0 * (b 1 - P 1) - d₁ 1 * (b 0 - P 0)) +
      γ * (d₁ 0 * (c 1 - P 1) - d₁ 1 * (c 0 - P 0)) := by
    have h0 : P 0 = (α + β + γ) * P 0 := by rw [hsum, one_mul]
    have h1 : P 1 = (α + β + γ) * P 1 := by rw [hsum, one_mul]
    calc (d₁ 0 * (α * a 1 + β * b 1 + γ * c 1 - P 1) -
            d₁ 1 * (α * a 0 + β * b 0 + γ * c 0 - P 0))
        = (d₁ 0 * (α * a 1 + β * b 1 + γ * c 1 - (α + β + γ) * P 1) -
            d₁ 1 * (α * a 0 + β * b 0 + γ * c 0 - (α + β + γ) * P 0)) := by rw [← h0, ← h1]
      _ = _ := by ring
  rw [hnum]; ring

lemma c1_self (P d₁ d₂ : Space) : c1 P d₁ d₂ P = 0 := by simp [c1, planarDet]
lemma c2_self (P d₁ d₂ : Space) : c2 P d₁ d₂ P = 0 := by simp [c2, planarDet]

lemma c1_mk_coords (P : Space) {d₁ d₂ : Space} (hD : planarDet d₁ d₂ ≠ 0) (u v z : ℝ) :
    c1 P d₁ d₂ (mk3 (P 0 + u * d₁ 0 + v * d₂ 0) (P 1 + u * d₁ 1 + v * d₂ 1) z) = u := by
  simp only [c1]; rw [div_eq_iff hD]; simp only [planarDet, PiLp.sub_apply, mk3_zero, mk3_one]; ring

lemma c2_mk_coords (P : Space) {d₁ d₂ : Space} (hD : planarDet d₁ d₂ ≠ 0) (u v z : ℝ) :
    c2 P d₁ d₂ (mk3 (P 0 + u * d₁ 0 + v * d₂ 0) (P 1 + u * d₁ 1 + v * d₂ 1) z) = v := by
  simp only [c2]; rw [div_eq_iff hD]; simp only [planarDet, PiLp.sub_apply, mk3_zero, mk3_one]; ring

lemma not_collinear_of_planarDet {a b c : Space} (h : planarDet (b - a) (c - a) ≠ 0) :
    ¬ Collinear ℝ ({a, b, c} : Set Space) := by
  intro hcol
  rw [collinear_iff_exists_forall_eq_smul_vadd] at hcol
  obtain ⟨p₀, d, hd⟩ := hcol
  obtain ⟨ta, hta⟩ := hd a (by simp)
  obtain ⟨tb, htb⟩ := hd b (by simp)
  obtain ⟨tc, htc⟩ := hd c (by simp)
  have hba : b - a = (tb - ta) • d := by rw [htb, hta]; simp only [vadd_eq_add]; module
  have hca : c - a = (tc - ta) • d := by rw [htc, hta]; simp only [vadd_eq_add]; module
  apply h; rw [hba, hca]; simp only [planarDet, PiLp.smul_apply, smul_eq_mul]; ring

lemma tri_bary_props {P d₁ d₂ a b c : Space} {ε η μ z_p z_w : ℝ}
    (hε : 0 < ε) (hη : 0 < η) (hη1 : η ≤ 1) (hμ : |μ| < η * ε / 2)
    (ha1 : c1 P d₁ d₂ a = 0) (ha2 : c2 P d₁ d₂ a = -ε) (haz : a 2 = z_p)
    (hc1 : c1 P d₁ d₂ c = 0) (hc2 : c2 P d₁ d₂ c = ε) (hcz : c 2 = z_p)
    (hb1 : c1 P d₁ d₂ b = 1 + η) (hb2 : c2 P d₁ d₂ b = μ) (hbz : b 2 = z_w)
    {x : Space} (hx : x ∈ convexHull ℝ ({a, b, c} : Set Space)) :
    0 ≤ c1 P d₁ d₂ x ∧ c1 P d₁ d₂ x ≤ 1 + η ∧
    |c2 P d₁ d₂ x| ≤ 2 * ε ∧
    x 2 = (1 - c1 P d₁ d₂ x / (1 + η)) * z_p + (c1 P d₁ d₂ x / (1 + η)) * z_w ∧
    0 ≤ (c2 P d₁ d₂ x - (c1 P d₁ d₂ x / (1 + η)) * μ) + (1 - c1 P d₁ d₂ x / (1 + η)) * ε ∧
    0 ≤ (1 - c1 P d₁ d₂ x / (1 + η)) * ε - (c2 P d₁ d₂ x - (c1 P d₁ d₂ x / (1 + η)) * μ) := by
  rw [mem_convexHull_triple] at hx
  obtain ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩ := hx
  have hx1 : c1 P d₁ d₂ (α • a + β • b + γ • c) = β * (1 + η) := by
    rw [c1_comb3 P d₁ d₂ a b c hsum, ha1, hb1, hc1]; ring
  have hx2 : c2 P d₁ d₂ (α • a + β • b + γ • c) = (γ - α) * ε + β * μ := by
    rw [c2_comb3 P d₁ d₂ a b c hsum, ha2, hb2, hc2]; ring
  have h1b : 1 - β = α + γ := by linarith
  have hxz : (α • a + β • b + γ • c) 2 = (1 - β) * z_p + β * z_w := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, haz, hbz, hcz]
    rw [h1b]; ring
  have h1η : 1 + η ≠ 0 := by linarith
  have hdiv : c1 P d₁ d₂ (α • a + β • b + γ • c) / (1 + η) = β := by
    rw [hx1]; exact mul_div_cancel_right₀ β h1η
  have hμ_le : |μ| ≤ ε := by nlinarith
  have habs_x2 : |c2 P d₁ d₂ (α • a + β • b + γ • c)| ≤ 2 * ε := by
    rw [hx2]
    have h1 : |(γ - α) * ε| ≤ ε := by
      rw [abs_mul, abs_of_pos hε]
      have hga : |γ - α| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      nlinarith
    have h2 : |β * μ| ≤ ε := by rw [abs_mul, abs_of_nonneg hβ]; nlinarith
    linarith [abs_add_le ((γ - α) * ε) (β * μ)]
  have hF1 : (c2 P d₁ d₂ (α • a + β • b + γ • c) - β * μ) + (1 - β) * ε = 2 * γ * ε := by
    rw [hx2, h1b]; ring
  have hF2 : (1 - β) * ε - (c2 P d₁ d₂ (α • a + β • b + γ • c) - β * μ) = 2 * α * ε := by
    rw [hx2, h1b]; ring
  refine ⟨by rw [hx1]; nlinarith, by rw [hx1]; nlinarith, habs_x2, by rw [hdiv, hxz],
    by rw [hdiv, hF1]; nlinarith, by rw [hdiv, hF2]; nlinarith⟩

lemma affine_segment_avoid_box {x₁ y₁ x₂ y₂ : ℝ}
    (hdisj : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ¬ (0 ≤ (1 - t) * x₁ + t * y₁ ∧ (1 - t) * x₁ + t * y₁ ≤ 1 ∧ (1 - t) * x₂ + t * y₂ = 0)) :
    ∃ m : ℝ, 0 < m ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∀ ε η : ℝ, 0 < ε → 0 < η → 2 * ε < m → η < m →
        ¬ (0 ≤ (1 - t) * x₁ + t * y₁ ∧ (1 - t) * x₁ + t * y₁ ≤ 1 + η ∧
          |(1 - t) * x₂ + t * y₂| ≤ 2 * ε) := by
  let φ : ℝ → ℝ := fun t =>
    max (max (-((1 - t) * x₁ + t * y₁)) (((1 - t) * x₁ + t * y₁) - 1))
      |(1 - t) * x₂ + t * y₂|
  have hcont : Continuous φ := by
    have h1 : Continuous (fun t : ℝ => (1 - t) * x₁ + t * y₁) :=
      ((continuous_const.sub continuous_id).mul continuous_const).add (continuous_id.mul continuous_const)
    have h2 : Continuous (fun t : ℝ => (1 - t) * x₂ + t * y₂) :=
      ((continuous_const.sub continuous_id).mul continuous_const).add (continuous_id.mul continuous_const)
    exact ((h1.neg.max (h1.sub continuous_const)).max h2.abs)
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1)) hcont.continuousOn
  have hm_pos : 0 < φ t₀ := by
    by_contra hle; push Not at hle; apply hdisj t₀ ht₀
    have h1 : max (-((1 - t₀) * x₁ + t₀ * y₁)) (((1 - t₀) * x₁ + t₀ * y₁) - 1) ≤ 0 :=
      le_trans (le_max_left _ _) hle
    have h2 : |(1 - t₀) * x₂ + t₀ * y₂| ≤ 0 := le_trans (le_max_right _ _) hle
    have h1a : -((1 - t₀) * x₁ + t₀ * y₁) ≤ 0 := le_trans (le_max_left _ _) h1
    have h1b : ((1 - t₀) * x₁ + t₀ * y₁) - 1 ≤ 0 := le_trans (le_max_right _ _) h1
    exact ⟨by linarith, by linarith, abs_nonpos_iff.mp h2⟩
  refine ⟨φ t₀, hm_pos, fun t ht ε η hε hη h2ε hηm ⟨hlo, hhi, habs⟩ => ?_⟩
  have hge : φ t₀ ≤ φ t := hmin ht
  have hlt_all : φ t < φ t₀ := max_lt (max_lt (by linarith) (by linarith)) (by linarith)
  linarith

lemma exists_crossing_gap_pos {K : Polygon} (hK : K.IsDiagram) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r s : K.Position, r ≠ s → K.SameShadow r s →
      2 * δ < |K.point r 2 - K.point s 2| := by
  classical
  let cr := (crossing_positions_finite hK).toFinset
  let pairs := (cr ×ˢ cr).filter (fun pq => pq.1 ≠ pq.2 ∧ K.SameShadow pq.1 pq.2)
  by_cases hne : pairs.Nonempty
  · let gaps := pairs.image (fun pq => |K.point pq.1 2 - K.point pq.2 2|)
    have hgne : gaps.Nonempty := hne.image _
    let m := gaps.min' hgne
    have hm_pos : 0 < m := by
      obtain ⟨pq, hpq, hm_eq⟩ := Finset.mem_image.mp (Finset.min'_mem gaps hgne)
      rw [Finset.mem_filter] at hpq
      change 0 < gaps.min' hgne; rw [← hm_eq]
      have hz : K.point pq.1 2 ≠ K.point pq.2 2 := fun h2 =>
        hpq.2.1 (point_inj K (space_ext hpq.2.2.1 hpq.2.2.2 h2))
      exact abs_pos.mpr (sub_ne_zero.mpr hz)
    refine ⟨m / 3, by linarith, fun r s hrs hsh => ?_⟩
    have hr_cr : r ∈ cr := (crossing_positions_finite hK).mem_toFinset.mpr ⟨s, hrs.symm, hsh⟩
    have hs_cr : s ∈ cr := (crossing_positions_finite hK).mem_toFinset.mpr ⟨r, hrs, sameShadow_symm hsh⟩
    have hp_mem : (r, s) ∈ pairs :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hr_cr, hs_cr⟩, hrs, hsh⟩
    have hle : m ≤ |K.point r 2 - K.point s 2| :=
      Finset.min'_le gaps _ (Finset.mem_image.mpr ⟨(r, s), hp_mem, rfl⟩)
    linarith
  · refine ⟨1, one_pos, fun r s hrs hsh => ?_⟩
    exfalso; apply hne
    have hr_cr : r ∈ cr := (crossing_positions_finite hK).mem_toFinset.mpr ⟨s, hrs.symm, hsh⟩
    have hs_cr : s ∈ cr := (crossing_positions_finite hK).mem_toFinset.mpr ⟨r, hrs, sameShadow_symm hsh⟩
    exact ⟨(r, s), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hr_cr, hs_cr⟩, hrs, hsh⟩⟩

lemma exists_max_z (K : Polygon) :
    ∃ M : ℝ, ∀ x ∈ K.carrier, x 2 < M := by
  let zs : Finset ℝ := Finset.univ.image (fun k : Fin K.n => K.vertex k 2)
  have hne : zs.Nonempty := ⟨K.vertex ⟨0, K.pos⟩ 2, Finset.mem_image.mpr ⟨⟨0, K.pos⟩, Finset.mem_univ _, rfl⟩⟩
  refine ⟨zs.max' hne + 1, ?_⟩
  rintro x ⟨p, rfl⟩
  have h1 : K.vertex p.1 2 ≤ zs.max' hne :=
    Finset.le_max' zs _ (Finset.mem_image.mpr ⟨p.1, Finset.mem_univ _, rfl⟩)
  have h2 : K.vertex (finRotate K.n p.1) 2 ≤ zs.max' hne :=
    Finset.le_max' zs _ (Finset.mem_image.mpr ⟨finRotate K.n p.1, Finset.mem_univ _, rfl⟩)
  have hp0 : 0 ≤ (p.2 : ℝ) := p.2.2.1
  have hp1 : (p.2 : ℝ) < 1 := p.2.2.2
  simp only [Polygon.point, AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  nlinarith

private lemma edge_i_isolation (K : Polygon) (hK : K.IsDiagram)
    {e i : Fin K.n} {p q : K.Position} (hp : p.1 = e) (hq : q.1 = i) (hie : i ≠ e)
    (hsh : K.SameShadow p q) :
    ∃ ε1 : ℝ, 0 < ε1 ∧ 0 < (q.2 : ℝ) - 2 * ε1 ∧ (q.2 : ℝ) + 2 * ε1 < 1 ∧
      ∀ r s : K.Position, r ≠ s → K.SameShadow r s → r.1 = i →
        (q.2 : ℝ) - 2 * ε1 ≤ (r.2 : ℝ) → (r.2 : ℝ) ≤ (q.2 : ℝ) + 2 * ε1 → r = q ∧ s = p := by
  classical
  have hpq_ne : p ≠ q := fun h => hie (by rw [← hq, ← h, hp])
  have hq_pos : 0 < (q.2 : ℝ) := (hK p q hpq_ne hsh).2.1
  let others := ((crossing_positions_finite hK).toFinset.filter (fun r => r.1 = i ∧ r ≠ q)).image
    (fun r => |(r.2 : ℝ) - (q.2 : ℝ)|)
  let base := min ((q.2 : ℝ) / 3) ((1 - (q.2 : ℝ)) / 3)
  have hbase : 0 < base := lt_min (by linarith) (by linarith [q.2.2.2])
  let ε1 := if h : others.Nonempty then min base (others.min' h / 3) else base
  have hε1_pos : 0 < ε1 := by
    dsimp only [ε1]; split_ifs with hne
    · refine lt_min hbase ?_
      obtain ⟨r, hr, hr_eq⟩ := Finset.mem_image.mp (Finset.min'_mem others hne)
      rw [Finset.mem_filter] at hr
      have hne2 : (r.2 : ℝ) ≠ (q.2 : ℝ) := fun h2 => hr.2.2 (Prod.ext (hr.2.1.trans hq.symm) (Subtype.ext h2))
      have : 0 < |(r.2 : ℝ) - (q.2 : ℝ)| := abs_pos.mpr (sub_ne_zero.mpr hne2)
      linarith
    · exact hbase
  have hε1_le : ε1 ≤ base := by dsimp only [ε1]; split_ifs; exact min_le_left _ _; exact le_refl _
  refine ⟨ε1, hε1_pos, by linarith [min_le_left ((q.2 : ℝ) / 3) ((1 - (q.2 : ℝ)) / 3)],
    by linarith [min_le_right ((q.2 : ℝ) / 3) ((1 - (q.2 : ℝ)) / 3)], ?_⟩
  intro r s hrs hrsh hri hlo hhi
  have hrq : r = q := by
    by_contra hneq
    have hr_mem : r ∈ (crossing_positions_finite hK).toFinset.filter (fun r => r.1 = i ∧ r ≠ q) :=
      Finset.mem_filter.mpr ⟨(crossing_positions_finite hK).mem_toFinset.mpr ⟨s, hrs.symm, hrsh⟩, hri, hneq⟩
    have hne : others.Nonempty := ⟨|(r.2 : ℝ) - (q.2 : ℝ)|, Finset.mem_image.mpr ⟨r, hr_mem, rfl⟩⟩
    have hmin_le : others.min' hne ≤ |(r.2 : ℝ) - (q.2 : ℝ)| :=
      Finset.min'_le others _ (Finset.mem_image.mpr ⟨r, hr_mem, rfl⟩)
    have hε1_le2 : ε1 ≤ others.min' hne / 3 := by dsimp only [ε1]; rw [dif_pos hne]; exact min_le_right _ _
    have habs : |(r.2 : ℝ) - (q.2 : ℝ)| ≤ 2 * ε1 := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  refine ⟨hrq, ?_⟩
  rw [hrq] at hrs hrsh
  exact ((hK q p hpq_ne.symm (sameShadow_symm hsh)).2.2.2 s (sameShadow_symm hrsh)).resolve_left hrs.symm

lemma d1_eq_smul_edge (K : Polygon) {e : Fin K.n} (fwd : Bool) {p : K.Position} (hp : p.1 = e) :
    (if fwd then K.vertex (finRotate K.n e) else K.vertex e) - K.point p =
      (if fwd then 1 - (p.2 : ℝ) else -(p.2 : ℝ)) • K.edge e := by
  apply space_ext <;>
  · cases fwd
    · simp only [Bool.false_eq_true, ↓reduceIte, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        point_coord, hp]; ring
    · simp only [↓reduceIte, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        point_coord, hp, Polygon.edge]; ring

lemma coord_on_edge_e (K : Polygon) {e i : Fin K.n} (fwd : Bool) {p : K.Position} (hp : p.1 = e)
    (hse_ne : (if fwd then 1 - (p.2 : ℝ) else -(p.2 : ℝ)) ≠ 0)
    (hD : planarDet ((if fwd then K.vertex (finRotate K.n e) else K.vertex e) - K.point p) (K.edge i) ≠ 0)
    (t : ℝ) :
    let P := K.point p
    let d₁ := (if fwd then K.vertex (finRotate K.n e) else K.vertex e) - P
    let d₂ := K.edge i
    let s_e := if fwd then 1 - (p.2 : ℝ) else -(p.2 : ℝ)
    c1 P d₁ d₂ (AffineMap.lineMap (K.vertex e) (K.vertex (finRotate K.n e)) t) = (t - (p.2 : ℝ)) / s_e ∧
    c2 P d₁ d₂ (AffineMap.lineMap (K.vertex e) (K.vertex (finRotate K.n e)) t) = 0 := by
  intro P d₁ d₂ s_e
  have hd1_eq : d₁ = s_e • K.edge e := d1_eq_smul_edge K fwd hp
  have hdiff : AffineMap.lineMap (K.vertex e) (K.vertex (finRotate K.n e)) t - P =
      ((t - (p.2 : ℝ)) / s_e) • d₁ := by
    rw [hd1_eq, smul_smul, div_mul_cancel₀ _ hse_ne]
    apply space_ext <;>
      simp only [P, point_coord, hp, Polygon.edge, AffineMap.lineMap_apply_module,
        PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
  constructor
  · simp only [c1, hdiff]
    have : planarDet (((t - (p.2 : ℝ)) / s_e) • d₁) d₂ = ((t - (p.2 : ℝ)) / s_e) * planarDet d₁ d₂ := by
      simp only [planarDet, PiLp.smul_apply, smul_eq_mul]; ring
    rw [this, mul_div_cancel_right₀ _ hD]
  · simp only [c2, hdiff]
    have : planarDet d₁ (((t - (p.2 : ℝ)) / s_e) • d₁) = 0 := by
      simp only [planarDet, PiLp.smul_apply, smul_eq_mul]; ring
    rw [this, zero_div]

private lemma other_edge_bound (K : Polygon) (hK : K.IsDiagram)
    {e i : Fin K.n} (fwd : Bool) {p q : K.Position}
    (hp : p.1 = e) (hq : q.1 = i) (hie : i ≠ e) (hsh : K.SameShadow p q)
    (hse_ne : (if fwd then 1 - (p.2 : ℝ) else -(p.2 : ℝ)) ≠ 0)
    (hD : planarDet ((if fwd then K.vertex (finRotate K.n e) else K.vertex e) - K.point p) (K.edge i) ≠ 0)
    (ρ : ℝ) (hρ : 0 < ρ) (f : Fin K.n) :
    let P := K.point p
    let w := if fwd then K.vertex (finRotate K.n e) else K.vertex e
    let e' := if fwd then finRotate K.n e else (finRotate K.n).symm e
    let d₁ := w - P
    let d₂ := K.edge i
    ∃ εf ηf : ℝ, 0 < εf ∧ 0 < ηf ∧
      ∀ ε η : ℝ, 0 < ε → ε < εf → 0 < η → η < ηf →
        (f ≠ i → f ≠ e → f ≠ e' →
          (¬ ∃ r_e r_f : K.Position, r_e.1 = e ∧ r_f.1 = f ∧ r_e ≠ r_f ∧ K.SameShadow r_e r_f ∧
            (if fwd then (p.2 : ℝ) < (r_e.2 : ℝ) else (r_e.2 : ℝ) < (p.2 : ℝ))) →
          ∀ t ∈ Set.Icc (0 : ℝ) 1,
            let y := AffineMap.lineMap (K.vertex f) (K.vertex (finRotate K.n f)) t
            ¬ (0 ≤ c1 P d₁ d₂ y ∧ c1 P d₁ d₂ y ≤ 1 + η ∧ |c2 P d₁ d₂ y| ≤ 2 * ε)) ∧
        (f ≠ i → f ≠ e → f ≠ e' →
          ∀ r_e r_f : K.Position, r_e.1 = e → r_f.1 = f → r_e ≠ r_f → K.SameShadow r_e r_f →
          (if fwd then (p.2 : ℝ) < (r_e.2 : ℝ) else (r_e.2 : ℝ) < (p.2 : ℝ)) →
          ∀ t ∈ Set.Icc (0 : ℝ) 1,
            let y := AffineMap.lineMap (K.vertex f) (K.vertex (finRotate K.n f)) t
            0 ≤ c1 P d₁ d₂ y → c1 P d₁ d₂ y ≤ 1 + η → |c2 P d₁ d₂ y| ≤ 2 * ε →
            |t - (r_f.2 : ℝ)| < ρ ∧ |c1 P d₁ d₂ y / (1 + η) - c1 P d₁ d₂ (K.point r_e)| < ρ) := by
  intro P w e' d₁ d₂
  let s_e : ℝ := if fwd then 1 - (p.2 : ℝ) else -(p.2 : ℝ)
  have hd1_eq : d₁ = s_e • K.edge e := d1_eq_smul_edge K fwd hp
  have hc_on_e := coord_on_edge_e K fwd hp hse_ne hD
  have hpq_ne : p ≠ q := fun h => hie (by rw [← hq, ← h, hp])
  have hp_pos : 0 < (p.2 : ℝ) := (hK p q hpq_ne hsh).1
  by_cases hf_ok : f ≠ i ∧ f ≠ e ∧ f ≠ e'
  · obtain ⟨hfi, hfe, hfe'⟩ := hf_ok
    by_cases hcr : ∃ r_e r_f : K.Position, r_e.1 = e ∧ r_f.1 = f ∧ r_e ≠ r_f ∧ K.SameShadow r_e r_f ∧
        (if fwd then (p.2 : ℝ) < (r_e.2 : ℝ) else (r_e.2 : ℝ) < (p.2 : ℝ))
    · obtain ⟨re0, rf0, hre0, hrf0, hne0, hsh0, hbtw0⟩ := hcr
      have hdet_ef : planarDet (K.edge e) (K.edge f) ≠ 0 := by
        rw [← hre0, ← hrf0]; exact (hK re0 rf0 hne0 hsh0).2.2.1
      let df1 := c1 P d₁ d₂ (K.vertex (finRotate K.n f)) - c1 P d₁ d₂ (K.vertex f)
      let df2 := c2 P d₁ d₂ (K.vertex (finRotate K.n f)) - c2 P d₁ d₂ (K.vertex f)
      have hdf2_ne : df2 ≠ 0 := by
        have h1 : df2 = planarDet d₁ (K.edge f) / planarDet d₁ d₂ := by
          simp only [df2, c2, planarDet, Polygon.edge, PiLp.sub_apply]; ring
        have h2 : planarDet d₁ (K.edge f) = s_e * planarDet (K.edge e) (K.edge f) := by
          rw [hd1_eq]; simp only [planarDet, PiLp.smul_apply, smul_eq_mul]; ring
        rw [h1, h2]; exact div_ne_zero (mul_ne_zero hse_ne hdet_ef) hD
      have hdf2_pos : 0 < |df2| := abs_pos.mpr hdf2_ne
      let εf := min (ρ * |df2| / 3) (ρ * |df2| / (4 * (|df1| + 1)))
      let ηf := ρ / 2
      have hεf_pos : 0 < εf := lt_min (by positivity) (by positivity)
      refine ⟨εf, ηf, hεf_pos, by positivity, fun ε η hε hεlt hη hηlt => ⟨?_, ?_⟩⟩
      · intro _ _ _ hno; exact False.elim (hno ⟨re0, rf0, hre0, hrf0, hne0, hsh0, hbtw0⟩)
      · intro _ _ _ r_e r_f hre hrf hne hsh' hbtw t _ y _ _ habs
        obtain ⟨rfl, rfl⟩ := unique_crossing_on_pair hK hre0 hrf0 hre hrf hne0 hsh0 hsh'
        have hy_c1 : c1 P d₁ d₂ (AffineMap.lineMap (K.vertex f) (K.vertex (finRotate K.n f)) t) =
            c1 P d₁ d₂ (K.point re0) + (t - (rf0.2 : ℝ)) * df1 := by
          have hrf_c1 : c1 P d₁ d₂ (K.point rf0) = c1 P d₁ d₂ (K.point re0) :=
            ((xy_eq_iff_coords P hD _ _).mp (sameShadow_symm hsh0)).1
          rw [← hrf_c1, c1_lineMap]; simp only [Polygon.point, hrf0, c1_lineMap, df1]; ring
        have hy_c2 : c2 P d₁ d₂ (AffineMap.lineMap (K.vertex f) (K.vertex (finRotate K.n f)) t) =
            (t - (rf0.2 : ℝ)) * df2 := by
          have hrf_c2 : c2 P d₁ d₂ (K.point rf0) = 0 := by
            have h1 := ((xy_eq_iff_coords P hD _ _).mp (sameShadow_symm hsh0)).2
            have h2 : c2 P d₁ d₂ (K.point re0) = 0 := by
              have hc2 : c2 P d₁ d₂ (AffineMap.lineMap (K.vertex e) (K.vertex (finRotate K.n e)) (re0.2 : ℝ)) = 0 :=
                (hc_on_e (re0.2 : ℝ)).2
              simpa only [Polygon.point, hre0] using hc2
            exact h1.trans h2
          have hline : c2 P d₁ d₂ (K.point rf0) =
              (1 - (rf0.2 : ℝ)) * c2 P d₁ d₂ (K.vertex f) + (rf0.2 : ℝ) * c2 P d₁ d₂ (K.vertex (finRotate K.n f)) := by
            simp only [Polygon.point, hrf0, c2_lineMap]
          rw [c2_lineMap]; dsimp only [df2]; linarith
        dsimp only [y] at habs; rw [hy_c2, abs_mul] at habs
        have hdt : |t - (rf0.2 : ℝ)| ≤ 2 * ε / |df2| := (le_div_iff₀ hdf2_pos).mpr habs
        have hdt_lt : |t - (rf0.2 : ℝ)| < ρ := by
          have h1 : ε < ρ * |df2| / 3 := lt_of_lt_of_le hεlt (min_le_left _ _)
          have h2 : 2 * ε / |df2| < ρ := by rw [div_lt_iff₀ hdf2_pos]; linarith
          linarith
        have hre_c1_bd : 0 ≤ c1 P d₁ d₂ (K.point re0) ∧ c1 P d₁ d₂ (K.point re0) ≤ 1 := by
          have hre_c1 : c1 P d₁ d₂ (K.point re0) = ((re0.2 : ℝ) - (p.2 : ℝ)) / s_e := by
            have hc1 : c1 P d₁ d₂ (AffineMap.lineMap (K.vertex e) (K.vertex (finRotate K.n e)) (re0.2 : ℝ)) =
                ((re0.2 : ℝ) - (p.2 : ℝ)) / s_e := (hc_on_e (re0.2 : ℝ)).1
            simpa only [Polygon.point, hre0] using hc1
          rw [hre_c1]; dsimp only [s_e]; cases fwd
          · simp only [Bool.false_eq_true, ↓reduceIte] at hbtw ⊢
            exact ⟨div_nonneg_of_nonpos (by linarith) (by linarith),
              (div_le_iff_of_neg (by linarith)).mpr (by linarith [re0.2.2.1])⟩
          · simp only [↓reduceIte] at hbtw ⊢
            exact ⟨div_nonneg (by linarith) (by linarith [p.2.2.2]),
              (div_le_one (by linarith [p.2.2.2])).mpr (by linarith [re0.2.2.2])⟩
        have hdc1 : |c1 P d₁ d₂ (AffineMap.lineMap (K.vertex f) (K.vertex (finRotate K.n f)) t) -
            c1 P d₁ d₂ (K.point re0)| < ρ / 2 := by
          rw [hy_c1, add_sub_cancel_left, abs_mul]
          have h1 : ε < ρ * |df2| / (4 * (|df1| + 1)) := lt_of_lt_of_le hεlt (min_le_right _ _)
          have hpos : 0 < 4 * (|df1| + 1) := by positivity
          have h1' : ε * (4 * (|df1| + 1)) < ρ * |df2| := (lt_div_iff₀ hpos).mp h1
          have h2 : 2 * ε / |df2| * |df1| < ρ / 2 := by
            rw [div_mul_eq_mul_div, div_lt_iff₀ hdf2_pos]; nlinarith [abs_nonneg df1]
          nlinarith [abs_nonneg df1]
        refine ⟨hdt_lt, ?_⟩
        set y1 := c1 P d₁ d₂ (AffineMap.lineMap (K.vertex f) (K.vertex (finRotate K.n f)) t)
        set c0 := c1 P d₁ d₂ (K.point re0)
        have h1η_pos : 0 < 1 + η := by linarith
        have hrew : y1 / (1 + η) - c0 = ((y1 - c0) - η * c0) / (1 + η) := by
          have h1 : y1 / (1 + η) - c0 = (y1 - (1 + η) * c0) / (1 + η) := by
            rw [sub_div, mul_div_cancel_left₀ c0 (ne_of_gt h1η_pos)]
          rw [h1]; ring
        rw [hrew, abs_div, abs_of_pos h1η_pos, div_lt_iff₀ h1η_pos]
        have htri : |(y1 - c0) - η * c0| ≤ |y1 - c0| + |η * c0| := abs_sub _ _
        have hηc0 : |η * c0| ≤ η := by
          rw [abs_mul, abs_of_pos hη, abs_of_nonneg hre_c1_bd.1]; nlinarith [hre_c1_bd.2]
        have hη_ρ : η < ρ / 2 := hηlt
        nlinarith
    · have hdisj : ∀ t ∈ Set.Icc (0 : ℝ) 1,
          ¬ (0 ≤ (1 - t) * c1 P d₁ d₂ (K.vertex f) + t * c1 P d₁ d₂ (K.vertex (finRotate K.n f)) ∧
             (1 - t) * c1 P d₁ d₂ (K.vertex f) + t * c1 P d₁ d₂ (K.vertex (finRotate K.n f)) ≤ 1 ∧
             (1 - t) * c2 P d₁ d₂ (K.vertex f) + t * c2 P d₁ d₂ (K.vertex (finRotate K.n f)) = 0) := by
        intro t ht ⟨hc1_0, hc1_1, hc2_0⟩
        let y := AffineMap.lineMap (K.vertex f) (K.vertex (finRotate K.n f)) t
        have hy1 : c1 P d₁ d₂ y = (1 - t) * c1 P d₁ d₂ (K.vertex f) + t * c1 P d₁ d₂ (K.vertex (finRotate K.n f)) :=
          c1_lineMap P d₁ d₂ _ _ t
        have hy2 : c2 P d₁ d₂ y = (1 - t) * c2 P d₁ d₂ (K.vertex f) + t * c2 P d₁ d₂ (K.vertex (finRotate K.n f)) :=
          c2_lineMap P d₁ d₂ _ _ t
        let te : ℝ := (p.2 : ℝ) + c1 P d₁ d₂ y * s_e
        have hte_c : c1 P d₁ d₂ (AffineMap.lineMap (K.vertex e) (K.vertex (finRotate K.n e)) te) = c1 P d₁ d₂ y ∧
            c2 P d₁ d₂ (AffineMap.lineMap (K.vertex e) (K.vertex (finRotate K.n e)) te) = c2 P d₁ d₂ y := by
          rw [(hc_on_e te).1, (hc_on_e te).2, hy2, hc2_0]
          exact ⟨by simp only [te, add_sub_cancel_left]; exact mul_div_cancel_right₀ _ hse_ne, rfl⟩
        have hxy_ey := (xy_eq_iff_coords P hD _ _).mpr hte_c
        have hte_bd : 0 ≤ te ∧ te ≤ 1 := by
          dsimp only [te, s_e]; cases fwd
          · simp only [Bool.false_eq_true, ↓reduceIte]; rw [hy1]; constructor <;> nlinarith [p.2.2.1, p.2.2.2]
          · simp only [↓reduceIte]; rw [hy1]; constructor <;> nlinarith [p.2.2.1, p.2.2.2]
        let rf : K.Position := if ht1 : t < 1 then (f, ⟨t, ht.1, ht1⟩) else (finRotate K.n f, ⟨0, by norm_num⟩)
        have hrf_pt : K.point rf = y := by
          dsimp only [rf]; split_ifs with ht1
          · rfl
          · have ht_eq : t = 1 := le_antisymm ht.2 (not_lt.mp ht1); simp [y, Polygon.point, ht_eq]
        let re : K.Position := if hte1 : te < 1 then (e, ⟨te, hte_bd.1, hte1⟩) else (finRotate K.n e, ⟨0, by norm_num⟩)
        have hre_pt : K.point re = AffineMap.lineMap (K.vertex e) (K.vertex (finRotate K.n e)) te := by
          dsimp only [re]; split_ifs with hte1
          · rfl
          · have hte_eq : te = 1 := le_antisymm hte_bd.2 (not_lt.mp hte1); simp [Polygon.point, hte_eq]
        have hsh_er : K.SameShadow re rf := by rw [Polygon.SameShadow, hre_pt, hrf_pt]; exact hxy_ey
        have hre_ne_rf : re ≠ rf := by
          intro heq; have h1 := congrArg Prod.fst heq; dsimp only [re, rf] at h1
          split_ifs at h1 with hte1 ht1 ht1
          · exact hfe h1.symm
          · have hte_eq : te = 0 := by
              have h2 := congrArg (fun x : K.Position => (x.2 : ℝ)) heq
              dsimp only [re, rf] at h2; rw [dif_pos hte1, dif_neg ht1] at h2; exact h2
            cases fwd
            · apply hfe'; dsimp only [e']
              exact (Equiv.symm_apply_apply (finRotate K.n) f).symm.trans (congrArg (finRotate K.n).symm h1.symm)
            · dsimp only [te, s_e] at hte_eq; simp only [↓reduceIte] at hte_eq; rw [hy1] at hte_eq
              nlinarith [p.2.2.2]
          · have hte_eq : te = 1 := le_antisymm hte_bd.2 (not_lt.mp hte1)
            cases fwd
            · dsimp only [te, s_e] at hte_eq; simp only [Bool.false_eq_true, ↓reduceIte] at hte_eq
              rw [hy1] at hte_eq; nlinarith [p.2.2.2]
            · exact hfe' h1.symm
          · exact hfe ((finRotate K.n).injective h1).symm
        obtain ⟨hre_pos, hrf_pos, _, _⟩ := hK re rf hre_ne_rf hsh_er
        have hte_lt1 : te < 1 := by
          by_contra hge; dsimp only [re] at hre_pos; rw [dif_neg hge] at hre_pos; simp at hre_pos
        have ht_lt1 : t < 1 := by
          by_contra hge; dsimp only [rf] at hrf_pos; rw [dif_neg hge] at hrf_pos; simp at hrf_pos
        have hre_eq : re = (e, ⟨te, hte_bd.1, hte_lt1⟩) := dif_pos hte_lt1
        have hrf_eq : rf = (f, ⟨t, ht.1, ht_lt1⟩) := dif_pos ht_lt1
        have hc1_pos : 0 < c1 P d₁ d₂ y := by
          rcases eq_or_lt_of_le (hy1 ▸ hc1_0) with h0 | hpos
          · exfalso
            have hrep : re = p := by
              rw [hre_eq]; refine Prod.ext hp.symm (Subtype.ext ?_); simp [te, ← h0]
            rw [hrep] at hsh_er hre_ne_rf
            rcases (hK p q hpq_ne hsh).2.2.2 rf (sameShadow_symm hsh_er) with h1 | h2
            · exact hre_ne_rf h1.symm
            · rw [hrf_eq] at h2; exact hfi (congrArg Prod.fst h2 |>.trans hq)
          · exact hpos
        apply hcr
        refine ⟨re, rf, by rw [hre_eq], by rw [hrf_eq], hre_ne_rf, hsh_er, ?_⟩
        rw [hre_eq]; dsimp only [te, s_e]; cases fwd
        · simp only [Bool.false_eq_true, ↓reduceIte]; nlinarith
        · simp only [↓reduceIte]; nlinarith [p.2.2.2]
      obtain ⟨m, hm_pos, hm_avoid⟩ := affine_segment_avoid_box hdisj
      refine ⟨m / 2, m, by linarith, hm_pos, fun ε η hε hεlt hη hηlt => ⟨?_, ?_⟩⟩
      · intro _ _ _ _ t ht; simpa only [c1_lineMap, c2_lineMap] using hm_avoid t ht ε η hε hη (by linarith) hηlt
      · intro _ _ _ r_e r_f hre hrf hne hsh' hbtw; exact False.elim (hcr ⟨r_e, r_f, hre, hrf, hne, hsh', hbtw⟩)
  · refine ⟨1, 1, one_pos, one_pos, fun _ _ _ _ _ _ => ⟨?_, ?_⟩⟩
    · intro h1 h2 h3; exact False.elim (hf_ok ⟨h1, h2, h3⟩)
    · intro h1 h2 h3; exact False.elim (hf_ok ⟨h1, h2, h3⟩)

private lemma adj_edge_bound (K : Polygon) (hK : K.IsDiagram) (hn : 3 ≤ K.n)
    {e i : Fin K.n} (fwd : Bool) {p q : K.Position}
    (hp : p.1 = e) (hq : q.1 = i) (hie : i ≠ e) (hsh : K.SameShadow p q)
    (hse_ne : (if fwd then 1 - (p.2 : ℝ) else -(p.2 : ℝ)) ≠ 0)
    (hD : planarDet ((if fwd then K.vertex (finRotate K.n e) else K.vertex e) - K.point p) (K.edge i) ≠ 0)
    (ρ : ℝ) (hρ : 0 < ρ) :
    let P := K.point p
    let w := if fwd then K.vertex (finRotate K.n e) else K.vertex e
    let e' := if fwd then finRotate K.n e else (finRotate K.n).symm e
    let w' := if fwd then K.vertex (finRotate K.n e') else K.vertex e'
    let d₁ := w - P
    let d₂ := K.edge i
    ∃ εe ηe : ℝ, 0 < εe ∧ 0 < ηe ∧
      ∀ ε η : ℝ, 0 < ε → ε < εe → 0 < η → η < ηe →
        ∃ t_cap : ℝ, 0 < t_cap ∧ t_cap < 1 ∧ t_cap ≤ ρ ∧
          (∀ t ∈ Set.Icc (0 : ℝ) t_cap, 1 / 2 ≤ c1 P d₁ d₂ (AffineMap.lineMap w w' t)) ∧
          (∀ t ∈ Set.Icc t_cap 1,
            let y := AffineMap.lineMap w w' t
            ¬ (0 ≤ c1 P d₁ d₂ y ∧ c1 P d₁ d₂ y ≤ 1 + η ∧ |c2 P d₁ d₂ y| ≤ 2 * ε)) ∧
          (∀ t ∈ Set.Icc (0 : ℝ) t_cap,
            |1 - c1 P d₁ d₂ (AffineMap.lineMap w w' t) / (1 + η)| < ρ) := by
  intro P w e' w' d₁ d₂
  let s_e : ℝ := if fwd then 1 - (p.2 : ℝ) else -(p.2 : ℝ)
  have hc_on_e := coord_on_edge_e K fwd hp hse_ne hD
  have hpq_ne : p ≠ q := fun h => hie (by rw [← hq, ← h, hp])
  have hp_pos : 0 < (p.2 : ℝ) := (hK p q hpq_ne hsh).1
  have hw_c1 : c1 P d₁ d₂ w = 1 := by change planarDet d₁ d₂ / planarDet d₁ d₂ = 1; exact div_self hD
  have hw_c2 : c2 P d₁ d₂ w = 0 := by
    have : w - P = d₁ := rfl
    have h0 : planarDet d₁ d₁ = 0 := by simp [planarDet]; ring
    simp only [c2, this, h0, zero_div]
  let u₁ := c1 P d₁ d₂ w' - 1
  let u₂ := c2 P d₁ d₂ w'
  have hg_c1 : ∀ t : ℝ, c1 P d₁ d₂ (AffineMap.lineMap w w' t) = 1 + t * u₁ := fun t => by
    rw [c1_lineMap, hw_c1]; dsimp only [u₁]; ring
  have hg_c2 : ∀ t : ℝ, c2 P d₁ d₂ (AffineMap.lineMap w w' t) = t * u₂ := fun t => by
    rw [c2_lineMap, hw_c2]; dsimp only [u₂]; ring
  have hu_nz : u₁ ≠ 0 ∨ u₂ ≠ 0 := by
    by_contra h; push Not at h
    have hxy := (xy_eq_iff_coords P hD w' w).mpr ⟨by dsimp [u₁] at h; linarith, by rw [hw_c2]; exact h.2⟩
    have hedge_nz := edge_xy_ne_zero hK e'
    cases hfwd : fwd
    · have he'_eq : e' = (finRotate K.n).symm e := by simp [e', hfwd]
      have hw_eq : w = K.vertex e := by simp [w, hfwd]
      have hw'_eq : w' = K.vertex e' := by simp [w', hfwd]
      have hrot : finRotate K.n e' = e := by rw [he'_eq]; exact Equiv.apply_symm_apply _ _
      rw [hw_eq, hw'_eq] at hxy; simp only [Polygon.edge, hrot, PiLp.sub_apply] at hedge_nz
      rcases hedge_nz with h0 | h1 <;> [exact h0 (by linarith [hxy.1]); exact h1 (by linarith [hxy.2])]
    · have he'_eq : e' = finRotate K.n e := by simp [e', hfwd]
      have hw_eq : w = K.vertex e' := by simp [w, hfwd, he'_eq]
      have hw'_eq : w' = K.vertex (finRotate K.n e') := by simp [w', hfwd]
      rw [hw_eq, hw'_eq] at hxy; simp only [Polygon.edge, PiLp.sub_apply] at hedge_nz
      rcases hedge_nz with h0 | h1 <;> [exact h0 (by linarith [hxy.1]); exact h1 (by linarith [hxy.2])]
  have hu_dir : u₂ ≠ 0 ∨ 0 < u₁ := by
    by_contra h; push Not at h; obtain ⟨hu2_0, hu1_le⟩ := h
    have hu1_neg : u₁ < 0 := lt_of_le_of_ne hu1_le (fun h0 => hu_nz.elim (fun h1 => h1 h0) (fun h2 => h2 hu2_0))
    have hmu1 : 0 < -u₁ := by linarith
    let t0 : ℝ := min (1 / 2) (1 / (2 * (-u₁)))
    have ht0_pos : 0 < t0 := lt_min (by norm_num) (by positivity)
    have ht0_lt1 : t0 < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have h1tu_gt : 0 < 1 + t0 * u₁ := by
      have hle : t0 ≤ 1 / (2 * (-u₁)) := min_le_right _ _
      have := (le_div_iff₀ (show 0 < 2 * (-u₁) by linarith)).mp hle; linarith
    have h1tu_lt : 1 + t0 * u₁ < 1 := by nlinarith
    let te : ℝ := (p.2 : ℝ) + (1 + t0 * u₁) * s_e
    have hte_pos : 0 < te := by
      dsimp only [te, s_e]; cases fwd
      · simp only [Bool.false_eq_true, ↓reduceIte]; nlinarith
      · simp only [↓reduceIte]; nlinarith [p.2.2.2]
    have hte_lt1 : te < 1 := by
      dsimp only [te, s_e]; cases fwd
      · simp only [Bool.false_eq_true, ↓reduceIte]; nlinarith [p.2.2.2]
      · simp only [↓reduceIte]; nlinarith [p.2.2.2]
    let pe : K.Position := (e, ⟨te, le_of_lt hte_pos, hte_lt1⟩)
    let pe' : K.Position := (e', ⟨if fwd then t0 else 1 - t0, by split_ifs <;> linarith, by split_ifs <;> linarith⟩)
    have hpe'_pt : K.point pe' = AffineMap.lineMap w w' t0 := by
      cases hfwd : fwd
      · have he'_eq : e' = (finRotate K.n).symm e := by simp [e', hfwd]
        have hw_eq : w = K.vertex e := by simp [w, hfwd]
        have hw'_eq : w' = K.vertex e' := by simp [w', hfwd]
        have hrot : finRotate K.n e' = e := by rw [he'_eq]; exact Equiv.apply_symm_apply _ _
        apply space_ext <;>
          simp only [pe', Polygon.point, hfwd, Bool.false_eq_true, ↓reduceIte, hrot, hw_eq, hw'_eq,
            AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
      · have he'_eq : e' = finRotate K.n e := by simp [e', hfwd]
        have hw_eq : w = K.vertex e' := by simp [w, hfwd, he'_eq]
        have hw'_eq : w' = K.vertex (finRotate K.n e') := by simp [w', hfwd]
        apply space_ext <;>
          simp only [pe', Polygon.point, hfwd, ↓reduceIte, hw_eq, hw'_eq,
            AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hsh_ee' : K.SameShadow pe pe' := by
      rw [Polygon.SameShadow, xy_eq_iff_coords P hD, hpe'_pt, hg_c1, hg_c2, hu2_0, mul_zero]
      have hce1 : c1 P d₁ d₂ (K.point pe) = (te - (p.2 : ℝ)) / s_e := (hc_on_e te).1
      have hce2 : c2 P d₁ d₂ (K.point pe) = 0 := (hc_on_e te).2
      rw [hce1, hce2]
      exact ⟨by simp only [te, add_sub_cancel_left]; exact mul_div_cancel_right₀ _ hse_ne, rfl⟩
    have hne_ee' : pe ≠ pe' := by
      intro heq; have h1 := congrArg Prod.fst heq; dsimp only [pe, pe', e'] at h1
      cases fwd
      · exact finRotate_symm_ne_self (by omega) e h1.symm
      · exact finRotate_ne_self (by omega) e h1.symm
    cases hfwd : fwd
    · exact not_adj_crossing hK hne_ee' hsh_ee' e (Or.inr rfl) (Or.inl (by simp [pe', e', hfwd]))
    · exact not_adj_crossing hK hne_ee' hsh_ee' (finRotate K.n e)
        (Or.inl (Equiv.symm_apply_apply _ _).symm) (Or.inr (by simp [pe', e', hfwd]))
  let t_cap := min (1 / 2) (min ρ (min (1 / (2 * (|u₁| + 1))) (ρ / (2 * (|u₁| + 1)))))
  have htcap_pos : 0 < t_cap := lt_min (by norm_num) (lt_min hρ (lt_min (by positivity) (by positivity)))
  have htcap_lt1 : t_cap < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have htcap_le_ρ : t_cap ≤ ρ := le_trans (min_le_right _ _) (min_le_left _ _)
  have htcap_u1 : t_cap * (|u₁| + 1) ≤ 1 / 2 := by
    have hle : t_cap ≤ 1 / (2 * (|u₁| + 1)) :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
    linarith [(le_div_iff₀ (show 0 < 2 * (|u₁| + 1) by positivity)).mp hle]
  have htcap_ρ2 : t_cap * (|u₁| + 1) ≤ ρ / 2 := by
    have hle : t_cap ≤ ρ / (2 * (|u₁| + 1)) :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
    linarith [(le_div_iff₀ (show 0 < 2 * (|u₁| + 1) by positivity)).mp hle]
  have hclose_ρ : ∀ η : ℝ, 0 < η → η < ρ / 2 → ∀ t ∈ Set.Icc (0 : ℝ) t_cap,
      |1 - c1 P d₁ d₂ (AffineMap.lineMap w w' t) / (1 + η)| < ρ := by
    intro η hη hη2 t ht; rw [hg_c1]; have h1η : 0 < 1 + η := by linarith
    have hrew : 1 - (1 + t * u₁) / (1 + η) = (η - t * u₁) / (1 + η) := by
      have h1 : (1 + η) / (1 + η) - (1 + t * u₁) / (1 + η) = ((1 + η) - (1 + t * u₁)) / (1 + η) :=
        (sub_div _ _ _).symm
      rw [div_self (ne_of_gt h1η)] at h1; rw [h1]; ring
    rw [hrew, abs_div, abs_of_pos h1η, div_lt_iff₀ h1η]
    have htri : |η - t * u₁| ≤ |η| + |t * u₁| := abs_sub _ _
    have htu : |t * u₁| ≤ ρ / 2 := by rw [abs_mul, abs_of_nonneg ht.1]; nlinarith [ht.2, abs_nonneg u₁]
    rw [abs_of_pos hη] at htri; nlinarith
  rcases hu_dir with hu2_ne | hu1_pos
  · have hu2_pos : 0 < |u₂| := abs_pos.mpr hu2_ne
    refine ⟨t_cap * |u₂| / 2, ρ / 2, by positivity, by positivity, fun ε η hε hεlt hη hηlt => ?_⟩
    refine ⟨t_cap, htcap_pos, htcap_lt1, htcap_le_ρ, ?_, ?_, hclose_ρ η hη hηlt⟩
    · intro t ht; rw [hg_c1]
      have : |t * u₁| ≤ 1 / 2 := by rw [abs_mul, abs_of_nonneg ht.1]; nlinarith [ht.2, abs_nonneg u₁]
      linarith [(abs_le.mp this).1]
    · intro t ht y ⟨_, _, habs⟩; dsimp only [y] at habs
      rw [hg_c2, abs_mul, abs_of_nonneg (by linarith [ht.1])] at habs; nlinarith [ht.1]
  · refine ⟨1, min (t_cap * u₁) (ρ / 2), one_pos, lt_min (by positivity) (by positivity),
      fun ε η _ _ hη hηlt => ?_⟩
    refine ⟨t_cap, htcap_pos, htcap_lt1, htcap_le_ρ, ?_, ?_,
      hclose_ρ η hη (lt_of_lt_of_le hηlt (min_le_right _ _))⟩
    · intro t ht; rw [hg_c1]; nlinarith [ht.1]
    · intro t ht y ⟨_, hhi, _⟩; dsimp only [y] at hhi; rw [hg_c1] at hhi
      have hη1 : η < t_cap * u₁ := lt_of_lt_of_le hηlt (min_le_left _ _); nlinarith [ht.1]

lemma exists_edge_eps_eta (K : Polygon) (hK : K.IsDiagram) (hn : 3 ≤ K.n)
    (e i : Fin K.n) (fwd : Bool) (p q : K.Position)
    (hp : p.1 = e) (hq : q.1 = i) (hie : i ≠ e) (hsh : K.SameShadow p q)
    (ρ : ℝ) (hρ : 0 < ρ) :
    let P := K.point p
    let w := if fwd then K.vertex (finRotate K.n e) else K.vertex e
    let e' := if fwd then finRotate K.n e else (finRotate K.n).symm e
    let w' := if fwd then K.vertex (finRotate K.n e') else K.vertex e'
    let d₁ := w - P
    let d₂ := K.edge i
    i ≠ e' →
    planarDet d₁ d₂ ≠ 0 ∧
    ∃ ε_max η_max : ℝ, 0 < ε_max ∧ 0 < η_max ∧ η_max ≤ 1 ∧
      ∀ ε η : ℝ, 0 < ε → ε < ε_max → 0 < η → η < η_max →
        (0 < (q.2 : ℝ) - 2 * ε ∧ (q.2 : ℝ) + 2 * ε < 1 ∧
         ∀ r s : K.Position, r ≠ s → K.SameShadow r s → r.1 = i →
           (q.2 : ℝ) - 2 * ε ≤ (r.2 : ℝ) → (r.2 : ℝ) ≤ (q.2 : ℝ) + 2 * ε → r = q ∧ s = p) ∧
        (∀ f : Fin K.n, f ≠ i → f ≠ e → f ≠ e' →
          (¬ ∃ r_e r_f : K.Position, r_e.1 = e ∧ r_f.1 = f ∧ r_e ≠ r_f ∧ K.SameShadow r_e r_f ∧
            (if fwd then (p.2 : ℝ) < (r_e.2 : ℝ) else (r_e.2 : ℝ) < (p.2 : ℝ))) →
          ∀ t ∈ Set.Icc (0 : ℝ) 1,
            let y := AffineMap.lineMap (K.vertex f) (K.vertex (finRotate K.n f)) t
            ¬ (0 ≤ c1 P d₁ d₂ y ∧ c1 P d₁ d₂ y ≤ 1 + η ∧ |c2 P d₁ d₂ y| ≤ 2 * ε)) ∧
        (∀ f : Fin K.n, f ≠ i → f ≠ e → f ≠ e' →
          ∀ r_e r_f : K.Position, r_e.1 = e → r_f.1 = f → r_e ≠ r_f → K.SameShadow r_e r_f →
          (if fwd then (p.2 : ℝ) < (r_e.2 : ℝ) else (r_e.2 : ℝ) < (p.2 : ℝ)) →
          ∀ t ∈ Set.Icc (0 : ℝ) 1,
            let y := AffineMap.lineMap (K.vertex f) (K.vertex (finRotate K.n f)) t
            0 ≤ c1 P d₁ d₂ y → c1 P d₁ d₂ y ≤ 1 + η → |c2 P d₁ d₂ y| ≤ 2 * ε →
            |t - (r_f.2 : ℝ)| < ρ ∧ |c1 P d₁ d₂ y / (1 + η) - c1 P d₁ d₂ (K.point r_e)| < ρ) ∧
        (∃ t_cap : ℝ, 0 < t_cap ∧ t_cap < 1 ∧ t_cap ≤ ρ ∧
          (∀ t ∈ Set.Icc (0 : ℝ) t_cap, 1 / 2 ≤ c1 P d₁ d₂ (AffineMap.lineMap w w' t)) ∧
          (∀ t ∈ Set.Icc t_cap 1,
            let y := AffineMap.lineMap w w' t
            ¬ (0 ≤ c1 P d₁ d₂ y ∧ c1 P d₁ d₂ y ≤ 1 + η ∧ |c2 P d₁ d₂ y| ≤ 2 * ε)) ∧
          (∀ t ∈ Set.Icc (0 : ℝ) t_cap,
            |1 - c1 P d₁ d₂ (AffineMap.lineMap w w' t) / (1 + η)| < ρ)) := by
  classical
  intro P w e' w' d₁ d₂ _
  have hpq_ne : p ≠ q := fun h => hie (by rw [← hq, ← h, hp])
  have hp_pos : 0 < (p.2 : ℝ) := (hK p q hpq_ne hsh).1
  have hdet_ei : planarDet (K.edge e) (K.edge i) ≠ 0 := by
    rw [← hp, ← hq]; exact (hK p q hpq_ne hsh).2.2.1
  let s_e : ℝ := if fwd then 1 - (p.2 : ℝ) else -(p.2 : ℝ)
  have hse_ne : s_e ≠ 0 := by dsimp only [s_e]; split_ifs <;> linarith [p.2.2.2]
  have hD : planarDet d₁ d₂ ≠ 0 := by
    have hd1 : d₁ = s_e • K.edge e := d1_eq_smul_edge K fwd hp; rw [hd1]
    have hmul : planarDet (s_e • K.edge e) d₂ = s_e * planarDet (K.edge e) (K.edge i) := by
      simp only [planarDet, PiLp.smul_apply, smul_eq_mul, d₂]; ring
    rw [hmul]; exact mul_ne_zero hse_ne hdet_ei
  refine ⟨hD, ?_⟩
  obtain ⟨ε1, hε1_pos, hε1_lo, hε1_hi, hε1_iso⟩ := edge_i_isolation K hK hp hq hie hsh
  obtain ⟨εe, ηe, hεe_pos, hηe_pos, he'_spec⟩ := adj_edge_bound K hK hn fwd hp hq hie hsh hse_ne hD ρ hρ
  have h_edge_bound := fun f => other_edge_bound K hK fwd hp hq hie hsh hse_ne hD ρ hρ f
  let εf_fn : Fin K.n → ℝ := fun f => Classical.choose (h_edge_bound f)
  let ηf_fn : Fin K.n → ℝ := fun f => Classical.choose (Classical.choose_spec (h_edge_bound f))
  have hεf_pos : ∀ f, 0 < εf_fn f := fun f => (Classical.choose_spec (Classical.choose_spec (h_edge_bound f))).1
  have hηf_pos : ∀ f, 0 < ηf_fn f := fun f => (Classical.choose_spec (Classical.choose_spec (h_edge_bound f))).2.1
  let ε_set : Finset ℝ := Finset.univ.image εf_fn
  let η_set : Finset ℝ := Finset.univ.image ηf_fn
  have hε_ne : ε_set.Nonempty := ⟨εf_fn ⟨0, K.pos⟩, Finset.mem_image.mpr ⟨⟨0, K.pos⟩, Finset.mem_univ _, rfl⟩⟩
  have hη_ne : η_set.Nonempty := ⟨ηf_fn ⟨0, K.pos⟩, Finset.mem_image.mpr ⟨⟨0, K.pos⟩, Finset.mem_univ _, rfl⟩⟩
  have hε_min_pos : 0 < ε_set.min' hε_ne := by
    obtain ⟨f, _, hf_eq⟩ := Finset.mem_image.mp (Finset.min'_mem ε_set hε_ne); rw [← hf_eq]; exact hεf_pos f
  have hη_min_pos : 0 < η_set.min' hη_ne := by
    obtain ⟨f, _, hf_eq⟩ := Finset.mem_image.mp (Finset.min'_mem η_set hη_ne); rw [← hf_eq]; exact hηf_pos f
  let ε_max := min ε1 (min εe (ε_set.min' hε_ne))
  let η_max := min 1 (min ηe (η_set.min' hη_ne))
  refine ⟨ε_max, η_max, lt_min hε1_pos (lt_min hεe_pos hε_min_pos),
    lt_min one_pos (lt_min hηe_pos hη_min_pos), min_le_left _ _, ?_⟩
  intro ε η hε hεlt hη hηlt
  have hε_1 : ε < ε1 := lt_of_lt_of_le hεlt (min_le_left _ _)
  have hε_e : ε < εe := lt_of_lt_of_le hεlt (le_trans (min_le_right _ _) (min_le_left _ _))
  have hη_e : η < ηe := lt_of_lt_of_le hηlt (le_trans (min_le_right _ _) (min_le_left _ _))
  have hε_f : ∀ f, ε < εf_fn f := fun f =>
    lt_of_lt_of_le hεlt (le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
      (Finset.min'_le ε_set _ (Finset.mem_image.mpr ⟨f, Finset.mem_univ _, rfl⟩))))
  have hη_f : ∀ f, η < ηf_fn f := fun f =>
    lt_of_lt_of_le hηlt (le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
      (Finset.min'_le η_set _ (Finset.mem_image.mpr ⟨f, Finset.mem_univ _, rfl⟩))))
  refine ⟨⟨by linarith, by linarith, fun r s hrs hsh' hri hlo hhi =>
      hε1_iso r s hrs hsh' hri (by linarith) (by linarith)⟩,
    fun f => ((Classical.choose_spec (Classical.choose_spec (h_edge_bound f))).2.2 ε η hε (hε_f f) hη (hη_f f)).1,
    fun f => ((Classical.choose_spec (Classical.choose_spec (h_edge_bound f))).2.2 ε η hε (hε_f f) hη (hη_f f)).2,
    he'_spec ε η hε hε_e hη hη_e⟩




lemma choose_eta_mu_regular (K : Polygon) (hK : K.IsDiagram)
    (P d₁ d₂ : Space) (hD : planarDet d₁ d₂ ≠ 0)
    (i_ac : Fin K.n) (ε η_max : ℝ) (hε : 0 < ε) (hη_max : 0 < η_max)
    (ha1 : c1 P d₁ d₂ (K.vertex i_ac) = 0)
    (ha2 : c2 P d₁ d₂ (K.vertex i_ac) = -ε)
    (hc1 : c1 P d₁ d₂ (K.vertex (finRotate K.n i_ac)) = 0)
    (hc2 : c2 P d₁ d₂ (K.vertex (finRotate K.n i_ac)) = ε) :
    ∃ η ∈ Set.Ioo (0 : ℝ) η_max,
    ∃ μ ∈ Set.Ioo (-(η * ε / 2)) (η * ε / 2),
      ∀ z_b : ℝ,
        let a := K.vertex i_ac
        let c := K.vertex (finRotate K.n i_ac)
        let b := mk3 (P 0 + (1 + η) * d₁ 0 + μ * d₂ 0) (P 1 + (1 + η) * d₁ 1 + μ * d₂ 1) z_b
        (∀ f : Fin K.n, ∀ t ∈ Set.Icc (0 : ℝ) 1,
          ¬ (c1 P d₁ d₂ (AffineMap.lineMap (K.vertex f) (K.vertex (finRotate K.n f)) t) = 1 + η ∧
             c2 P d₁ d₂ (AffineMap.lineMap (K.vertex f) (K.vertex (finRotate K.n f)) t) = μ)) ∧
        (∀ k : Fin K.n, ∀ s ∈ Set.Ioo (0 : ℝ) 1,
          ¬ (c1 P d₁ d₂ (AffineMap.lineMap a b s) = c1 P d₁ d₂ (K.vertex k) ∧
             c2 P d₁ d₂ (AffineMap.lineMap a b s) = c2 P d₁ d₂ (K.vertex k))) ∧
        (∀ k : Fin K.n, ∀ s ∈ Set.Ioo (0 : ℝ) 1,
          ¬ (c1 P d₁ d₂ (AffineMap.lineMap b c s) = c1 P d₁ d₂ (K.vertex k) ∧
             c2 P d₁ d₂ (AffineMap.lineMap b c s) = c2 P d₁ d₂ (K.vertex k))) ∧
        (∀ f : Fin K.n, planarDet (b - a) (K.edge f) ≠ 0 ∧ planarDet (c - b) (K.edge f) ≠ 0) ∧
        (∀ r r' : K.Position, r ≠ r' → K.SameShadow r r' →
          (∀ s ∈ Set.Ico (0 : ℝ) 1,
            ¬ (c1 P d₁ d₂ (AffineMap.lineMap a b s) = c1 P d₁ d₂ (K.point r) ∧
               c2 P d₁ d₂ (AffineMap.lineMap a b s) = c2 P d₁ d₂ (K.point r))) ∧
          (∀ s ∈ Set.Ico (0 : ℝ) 1,
            ¬ (c1 P d₁ d₂ (AffineMap.lineMap b c s) = c1 P d₁ d₂ (K.point r) ∧
               c2 P d₁ d₂ (AffineMap.lineMap b c s) = c2 P d₁ d₂ (K.point r)))) := by
  classical
  let badEta : Finset ℝ := Finset.univ.image (fun k : Fin K.n => c1 P d₁ d₂ (K.vertex k) - 1)
  obtain ⟨η, ⟨hη0, hηlt⟩, hη_good⟩ := exists_mem_Ioo_not_mem hη_max badEta
  have hv_ne_eta : ∀ k : Fin K.n, c1 P d₁ d₂ (K.vertex k) ≠ 1 + η := fun k h =>
    hη_good (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, by linarith⟩)
  let df1 : Fin K.n → ℝ := fun f => c1 P d₁ d₂ (K.vertex (finRotate K.n f)) - c1 P d₁ d₂ (K.vertex f)
  let df2 : Fin K.n → ℝ := fun f => c2 P d₁ d₂ (K.vertex (finRotate K.n f)) - c2 P d₁ d₂ (K.vertex f)
  let S1 : Finset ℝ := Finset.univ.image fun f : Fin K.n =>
    c2 P d₁ d₂ (K.vertex f) + ((1 + η - c1 P d₁ d₂ (K.vertex f)) / df1 f) * df2 f
  let S2 : Finset ℝ := Finset.univ.image fun k : Fin K.n =>
    (1 + η) * (c2 P d₁ d₂ (K.vertex k) + ε) / c1 P d₁ d₂ (K.vertex k) - ε
  let S3 : Finset ℝ := Finset.univ.image fun k : Fin K.n =>
    (1 + η) * (c2 P d₁ d₂ (K.vertex k) - ε) / c1 P d₁ d₂ (K.vertex k) + ε
  let S4a : Finset ℝ := Finset.univ.image fun f : Fin K.n => (1 + η) * df2 f / df1 f - ε
  let S4b : Finset ℝ := Finset.univ.image fun f : Fin K.n => (1 + η) * df2 f / df1 f + ε
  let cr : Finset K.Position := (crossing_positions_finite hK).toFinset
  let S5a : Finset ℝ := cr.image fun r =>
    (1 + η) * (c2 P d₁ d₂ (K.point r) + ε) / c1 P d₁ d₂ (K.point r) - ε
  let S5b : Finset ℝ := cr.image fun r =>
    (1 + η) * (c2 P d₁ d₂ (K.point r) - ε) / c1 P d₁ d₂ (K.point r) + ε
  let badMu : Finset ℝ := S1 ∪ S2 ∪ S3 ∪ S4a ∪ S4b ∪ S5a ∪ S5b
  have hr_pos : 0 < η * ε / 2 := by positivity
  obtain ⟨μ, hμ_mem, hμ_good⟩ := exists_mem_Ioo_not_mem (by linarith : -(η * ε / 2) < η * ε / 2) badMu
  have hnot_S1 : μ ∉ S1 := fun h => hμ_good (by simp [badMu, h])
  have hnot_S2 : μ ∉ S2 := fun h => hμ_good (by simp [badMu, h])
  have hnot_S3 : μ ∉ S3 := fun h => hμ_good (by simp [badMu, h])
  have hnot_S4a : μ ∉ S4a := fun h => hμ_good (by simp [badMu, h])
  have hnot_S4b : μ ∉ S4b := fun h => hμ_good (by simp [badMu, h])
  have hnot_S5a : μ ∉ S5a := fun h => hμ_good (by simp [badMu, h])
  have hnot_S5b : μ ∉ S5b := fun h => hμ_good (by simp [badMu, h])
  refine ⟨η, ⟨hη0, hηlt⟩, μ, hμ_mem, fun z_b => ?_⟩
  intro a c b
  have hb1 : c1 P d₁ d₂ b = 1 + η := c1_mk_coords P hD (1 + η) μ z_b
  have hb2 : c2 P d₁ d₂ b = μ := c2_mk_coords P hD (1 + η) μ z_b
  have h1η_pos : 0 < 1 + η := by linarith
  have hR1 : ∀ f : Fin K.n, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ¬ (c1 P d₁ d₂ (AffineMap.lineMap (K.vertex f) (K.vertex (finRotate K.n f)) t) = 1 + η ∧
         c2 P d₁ d₂ (AffineMap.lineMap (K.vertex f) (K.vertex (finRotate K.n f)) t) = μ) := by
    intro f t _ ⟨h1, h2⟩
    rw [c1_lineMap] at h1; rw [c2_lineMap] at h2
    have h1' : t * df1 f = 1 + η - c1 P d₁ d₂ (K.vertex f) := by dsimp only [df1]; linarith
    have h2' : μ = c2 P d₁ d₂ (K.vertex f) + t * df2 f := by dsimp only [df2]; linarith
    by_cases hdf : df1 f = 0
    · rw [hdf, mul_zero] at h1'; exact hv_ne_eta f (by linarith)
    · have ht_eq : t = (1 + η - c1 P d₁ d₂ (K.vertex f)) / df1 f := (eq_div_iff hdf).mpr h1'
      exact hnot_S1 (Finset.mem_image.mpr ⟨f, Finset.mem_univ _, by rw [h2', ht_eq]⟩)
  have hab_eq : ∀ x : Space, ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      c1 P d₁ d₂ (AffineMap.lineMap a b s) = c1 P d₁ d₂ x →
      c2 P d₁ d₂ (AffineMap.lineMap a b s) = c2 P d₁ d₂ x →
      c1 P d₁ d₂ x ≠ 0 ∧ μ = (1 + η) * (c2 P d₁ d₂ x + ε) / c1 P d₁ d₂ x - ε := by
    intro x s hs h1 h2
    rw [c1_lineMap, ha1, hb1] at h1; rw [c2_lineMap, ha2, hb2] at h2
    have hx1_pos : 0 < c1 P d₁ d₂ x := by nlinarith [hs.1]
    have hx1_ne : c1 P d₁ d₂ x ≠ 0 := ne_of_gt hx1_pos
    refine ⟨hx1_ne, ?_⟩
    have hs_eq : s = c1 P d₁ d₂ x / (1 + η) := by rw [eq_div_iff (ne_of_gt h1η_pos)]; linarith
    have hcalc : s * (μ + ε) = c2 P d₁ d₂ x + ε := by linarith
    rw [hs_eq] at hcalc
    have hmul : (μ + ε) * c1 P d₁ d₂ x = (1 + η) * (c2 P d₁ d₂ x + ε) := by
      have := congrArg (· * (1 + η)) hcalc
      rw [mul_right_comm, div_mul_cancel₀ _ (ne_of_gt h1η_pos)] at this; linarith
    have hdiv : μ + ε = (1 + η) * (c2 P d₁ d₂ x + ε) / c1 P d₁ d₂ x := (eq_div_iff hx1_ne).mpr hmul
    linarith
  have hbc_eq : ∀ x : Space, ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      c1 P d₁ d₂ (AffineMap.lineMap b c s) = c1 P d₁ d₂ x →
      c2 P d₁ d₂ (AffineMap.lineMap b c s) = c2 P d₁ d₂ x →
      c1 P d₁ d₂ x ≠ 0 ∧ μ = (1 + η) * (c2 P d₁ d₂ x - ε) / c1 P d₁ d₂ x + ε := by
    intro x s hs h1 h2
    rw [c1_lineMap, hb1, hc1] at h1; rw [c2_lineMap, hb2, hc2] at h2
    have hx1_pos : 0 < c1 P d₁ d₂ x := by nlinarith [hs.2]
    have hx1_ne : c1 P d₁ d₂ x ≠ 0 := ne_of_gt hx1_pos
    refine ⟨hx1_ne, ?_⟩
    have hs_eq : 1 - s = c1 P d₁ d₂ x / (1 + η) := by rw [eq_div_iff (ne_of_gt h1η_pos)]; linarith
    have hcalc : (1 - s) * (μ - ε) = c2 P d₁ d₂ x - ε := by linarith
    rw [hs_eq] at hcalc
    have hmul : (μ - ε) * c1 P d₁ d₂ x = (1 + η) * (c2 P d₁ d₂ x - ε) := by
      have := congrArg (· * (1 + η)) hcalc
      rw [mul_right_comm, div_mul_cancel₀ _ (ne_of_gt h1η_pos)] at this; linarith
    have hdiv : μ - ε = (1 + η) * (c2 P d₁ d₂ x - ε) / c1 P d₁ d₂ x := (eq_div_iff hx1_ne).mpr hmul
    linarith
  have hR2a : ∀ k : Fin K.n, ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      ¬ (c1 P d₁ d₂ (AffineMap.lineMap a b s) = c1 P d₁ d₂ (K.vertex k) ∧
         c2 P d₁ d₂ (AffineMap.lineMap a b s) = c2 P d₁ d₂ (K.vertex k)) := fun k s hs ⟨h1, h2⟩ =>
    hnot_S2 (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, (hab_eq (K.vertex k) s hs h1 h2).2.symm⟩)
  have hR2b : ∀ k : Fin K.n, ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      ¬ (c1 P d₁ d₂ (AffineMap.lineMap b c s) = c1 P d₁ d₂ (K.vertex k) ∧
         c2 P d₁ d₂ (AffineMap.lineMap b c s) = c2 P d₁ d₂ (K.vertex k)) := fun k s hs ⟨h1, h2⟩ =>
    hnot_S3 (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, (hbc_eq (K.vertex k) s hs h1 h2).2.symm⟩)
  have hR3 : ∀ f : Fin K.n, planarDet (b - a) (K.edge f) ≠ 0 ∧ planarDet (c - b) (K.edge f) ≠ 0 := by
    intro f
    have hdf_nz : df1 f ≠ 0 ∨ df2 f ≠ 0 := by
      by_contra h; push Not at h
      have hxy := (xy_eq_iff_coords P hD (K.vertex (finRotate K.n f)) (K.vertex f)).mpr
        ⟨sub_eq_zero.mp h.1, sub_eq_zero.mp h.2⟩
      have hnz := edge_xy_ne_zero hK f; simp only [Polygon.edge, PiLp.sub_apply] at hnz
      rcases hnz with h0 | h1
      · exact h0 (sub_eq_zero.mpr hxy.1)
      · exact h1 (sub_eq_zero.mpr hxy.2)
    constructor
    · intro hdet
      rw [show K.edge f = K.vertex (finRotate K.n f) - K.vertex f from rfl,
        planarDet_coords P hD b a] at hdet
      have h0 := (mul_eq_zero.mp hdet).resolve_left hD
      rw [hb1, ha1, hb2, ha2] at h0
      change (1 + η - 0) * df2 f - (μ - -ε) * df1 f = 0 at h0
      by_cases hdf1 : df1 f = 0
      · rw [hdf1, mul_zero, sub_zero, sub_zero] at h0
        exact hdf_nz.elim (fun h => h hdf1) (fun h => h ((mul_eq_zero.mp h0).resolve_left (ne_of_gt h1η_pos)))
      · apply hnot_S4a; refine Finset.mem_image.mpr ⟨f, Finset.mem_univ _, ?_⟩
        have h2 : μ + ε = (1 + η) * df2 f / df1 f := (eq_div_iff hdf1).mpr (by linarith)
        linarith
    · intro hdet
      rw [show K.edge f = K.vertex (finRotate K.n f) - K.vertex f from rfl,
        planarDet_coords P hD c b] at hdet
      have h0 := (mul_eq_zero.mp hdet).resolve_left hD
      rw [hc1, hb1, hc2, hb2] at h0
      change (0 - (1 + η)) * df2 f - (ε - μ) * df1 f = 0 at h0
      by_cases hdf1 : df1 f = 0
      · rw [hdf1, mul_zero, sub_zero, zero_sub, neg_mul, neg_eq_zero] at h0
        exact hdf_nz.elim (fun h => h hdf1) (fun h => h ((mul_eq_zero.mp h0).resolve_left (ne_of_gt h1η_pos)))
      · apply hnot_S4b; refine Finset.mem_image.mpr ⟨f, Finset.mem_univ _, ?_⟩
        have h2 : μ - ε = (1 + η) * df2 f / df1 f := (eq_div_iff hdf1).mpr (by linarith)
        linarith
  have hR4 : ∀ r r' : K.Position, r ≠ r' → K.SameShadow r r' →
      (∀ s ∈ Set.Ico (0 : ℝ) 1,
        ¬ (c1 P d₁ d₂ (AffineMap.lineMap a b s) = c1 P d₁ d₂ (K.point r) ∧
           c2 P d₁ d₂ (AffineMap.lineMap a b s) = c2 P d₁ d₂ (K.point r))) ∧
      (∀ s ∈ Set.Ico (0 : ℝ) 1,
        ¬ (c1 P d₁ d₂ (AffineMap.lineMap b c s) = c1 P d₁ d₂ (K.point r) ∧
           c2 P d₁ d₂ (AffineMap.lineMap b c s) = c2 P d₁ d₂ (K.point r))) := by
    intro r r' hrr' hsh
    have hr_cr : r ∈ cr := (crossing_positions_finite hK).mem_toFinset.mpr ⟨r', hrr'.symm, hsh⟩
    constructor
    · intro s hs ⟨h1, h2⟩
      rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
      · rw [AffineMap.lineMap_apply_zero] at h1 h2
        have hsh_a : K.SameShadow (i_ac, ⟨0, by norm_num⟩) r := by
          rw [Polygon.SameShadow, xy_eq_iff_coords P hD]; simpa [Polygon.point, a] using And.intro h1 h2
        by_cases hri : (i_ac, ⟨0, by norm_num⟩) = r
        · have hpos := (hK r r' hrr' hsh).1; rw [← hri] at hpos; simp at hpos
        · have hpos := (hK (i_ac, ⟨0, by norm_num⟩) r hri hsh_a).1; simp at hpos
      · exact hnot_S5a (Finset.mem_image.mpr ⟨r, hr_cr, (hab_eq (K.point r) s ⟨hs_pos, hs.2⟩ h1 h2).2.symm⟩)
    · intro s hs ⟨h1, h2⟩
      rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
      · rw [AffineMap.lineMap_apply_zero, hb1] at h1
        rw [AffineMap.lineMap_apply_zero, hb2] at h2
        exact hR1 r.1 (r.2 : ℝ) ⟨r.2.2.1, le_of_lt r.2.2.2⟩ ⟨h1.symm, h2.symm⟩
      · exact hnot_S5b (Finset.mem_image.mpr ⟨r, hr_cr, (hbc_eq (K.point r) s ⟨hs_pos, hs.2⟩ h1 h2).2.symm⟩)
  exact ⟨hR1, hR2a, hR2b, hR3, hR4⟩

private lemma affine_root_unique {F : ℝ → ℝ} {t_cap : ℝ}
    (hF : ∀ t, F t = (1 - t) * F 0 + t * F 1) (ht0 : 0 < t_cap) (hF0 : 0 < F 0) (hFc : F t_cap < 0) :
    ∃ tr ∈ Set.Ioo (0 : ℝ) t_cap, F tr = 0 ∧
      (∀ t, t < tr → 0 < F t) ∧ (∀ t, tr < t → F t < 0) ∧ (∀ t, F t = 0 → t = tr) := by
  have hsl : F 1 - F 0 < 0 := by have hc := hF t_cap; nlinarith
  have hne : F 0 - F 1 ≠ 0 := by linarith
  let tr := F 0 / (F 0 - F 1)
  have htr_mul : tr * (F 0 - F 1) = F 0 := div_mul_cancel₀ _ hne
  have hF_eq : ∀ t, F t = (tr - t) * (F 0 - F 1) := fun t => by
    calc F t = (1 - t) * F 0 + t * F 1 := hF t
      _ = F 0 - t * (F 0 - F 1) := by ring
      _ = tr * (F 0 - F 1) - t * (F 0 - F 1) := by rw [htr_mul]
      _ = (tr - t) * (F 0 - F 1) := by ring
  have htr_0 : 0 < tr := div_pos hF0 (by linarith)
  have htr_lt : tr < t_cap := by have := hF_eq t_cap; nlinarith
  refine ⟨tr, ⟨htr_0, htr_lt⟩, by rw [hF_eq tr]; ring,
    fun t ht => by rw [hF_eq t]; nlinarith,
    fun t ht => by rw [hF_eq t]; nlinarith,
    fun t ht => by rw [hF_eq t] at ht; nlinarith⟩

private noncomputable def triFab (P d₁ d₂ : Space) (ε η μ : ℝ) (x : Space) : ℝ :=
  (c2 P d₁ d₂ x - (c1 P d₁ d₂ x / (1 + η)) * μ) + (1 - c1 P d₁ d₂ x / (1 + η)) * ε

private noncomputable def triFcb (P d₁ d₂ : Space) (ε η μ : ℝ) (x : Space) : ℝ :=
  (1 - c1 P d₁ d₂ x / (1 + η)) * ε - (c2 P d₁ d₂ x - (c1 P d₁ d₂ x / (1 + η)) * μ)

private lemma triFab_add_triFcb (P d₁ d₂ : Space) (ε η μ : ℝ) (x : Space) :
    triFab P d₁ d₂ ε η μ x + triFcb P d₁ d₂ ε η μ x = 2 * (1 - c1 P d₁ d₂ x / (1 + η)) * ε := by
  unfold triFab triFcb; ring

private lemma triFab_lineMap (P d₁ d₂ w w' : Space) (ε η μ t : ℝ) :
    triFab P d₁ d₂ ε η μ (AffineMap.lineMap w w' t) =
      (1 - t) * triFab P d₁ d₂ ε η μ w + t * triFab P d₁ d₂ ε η μ w' := by
  unfold triFab; rw [c1_lineMap, c2_lineMap]; ring

private lemma triFcb_lineMap (P d₁ d₂ w w' : Space) (ε η μ t : ℝ) :
    triFcb P d₁ d₂ ε η μ (AffineMap.lineMap w w' t) =
      (1 - t) * triFcb P d₁ d₂ ε η μ w + t * triFcb P d₁ d₂ ε η μ w' := by
  unfold triFcb; rw [c1_lineMap, c2_lineMap]; ring

private lemma char_ab_aux {P d₁ d₂ a b w w' : Space} {ε η μ t_cap : ℝ}
    (hε : 0 < ε) (hη : 0 < η) (hμ_le : |μ| ≤ ε)
    (ha1 : c1 P d₁ d₂ a = 0) (ha2 : c2 P d₁ d₂ a = -ε)
    (hb1 : c1 P d₁ d₂ b = 1 + η) (hb2 : c2 P d₁ d₂ b = μ)
    (hcap_out : ∀ t ∈ Set.Icc t_cap 1,
      let y := AffineMap.lineMap w w' t
      ¬ (0 ≤ c1 P d₁ d₂ y ∧ c1 P d₁ d₂ y ≤ 1 + η ∧ |c2 P d₁ d₂ y| ≤ 2 * ε))
    {t s : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (hs : s ∈ Set.Ico (0 : ℝ) 1)
    (h1 : c1 P d₁ d₂ (AffineMap.lineMap w w' t) = c1 P d₁ d₂ (AffineMap.lineMap a b s))
    (h2 : c2 P d₁ d₂ (AffineMap.lineMap w w' t) = c2 P d₁ d₂ (AffineMap.lineMap a b s)) :
    triFab P d₁ d₂ ε η μ (AffineMap.lineMap w w' t) = 0 ∧
      0 < triFcb P d₁ d₂ ε η μ (AffineMap.lineMap w w' t) ∧
      t < t_cap ∧ s = c1 P d₁ d₂ (AffineMap.lineMap w w' t) / (1 + η) := by
  have h1η_pos : 0 < 1 + η := by linarith
  have h1η_ne : 1 + η ≠ 0 := ne_of_gt h1η_pos
  rw [c1_lineMap P d₁ d₂ a b s, ha1, hb1] at h1
  rw [c2_lineMap P d₁ d₂ a b s, ha2, hb2] at h2
  have hs_eq : s = c1 P d₁ d₂ (AffineMap.lineMap w w' t) / (1 + η) := by
    rw [eq_div_iff h1η_ne]; linarith
  have hfab_t : triFab P d₁ d₂ ε η μ (AffineMap.lineMap w w' t) = 0 := by
    unfold triFab; rw [← hs_eq, h2]; ring
  have hfcb_t : triFcb P d₁ d₂ ε η μ (AffineMap.lineMap w w' t) = 2 * (1 - s) * ε := by
    unfold triFcb; rw [← hs_eq, h2]; ring
  have hfcb_pos : 0 < triFcb P d₁ d₂ ε η μ (AffineMap.lineMap w w' t) := by
    rw [hfcb_t]; have h1ms : 0 < 1 - s := by linarith [hs.2]
    positivity
  have ht_lt : t < t_cap := by
    by_contra hge; push Not at hge
    apply hcap_out t ⟨hge, ht.2⟩
    have hc1_lo : 0 ≤ c1 P d₁ d₂ (AffineMap.lineMap w w' t) := by
      rw [h1, mul_zero, zero_add]; exact mul_nonneg hs.1 (le_of_lt h1η_pos)
    have hc1_hi : c1 P d₁ d₂ (AffineMap.lineMap w w' t) ≤ 1 + η := by
      rw [h1, mul_zero, zero_add]
      calc s * (1 + η) ≤ 1 * (1 + η) := mul_le_mul_of_nonneg_right (le_of_lt hs.2) (le_of_lt h1η_pos)
        _ = 1 + η := one_mul _
    have hc2_le : |c2 P d₁ d₂ (AffineMap.lineMap w w' t)| ≤ 2 * ε := by
      rw [h2]
      have h1' : |(1 - s) * (-ε)| ≤ ε := by
        rw [abs_mul, abs_neg, abs_of_pos hε, abs_of_nonneg (by linarith [hs.2])]
        calc (1 - s) * ε ≤ 1 * ε := mul_le_mul_of_nonneg_right (by linarith [hs.1]) (le_of_lt hε)
          _ = ε := one_mul _
      have h2' : |s * μ| ≤ ε := by
        rw [abs_mul, abs_of_nonneg hs.1]
        calc s * |μ| ≤ 1 * ε := mul_le_mul (le_of_lt hs.2) hμ_le (abs_nonneg μ) zero_le_one
          _ = ε := one_mul _
      linarith [abs_add_le ((1 - s) * (-ε)) (s * μ)]
    exact ⟨hc1_lo, hc1_hi, hc2_le⟩
  exact ⟨hfab_t, hfcb_pos, ht_lt, hs_eq⟩

private lemma char_bc_aux {P d₁ d₂ b c w w' : Space} {ε η μ t_cap : ℝ}
    (hε : 0 < ε) (hη : 0 < η) (hμ_le : |μ| ≤ ε)
    (hb1 : c1 P d₁ d₂ b = 1 + η) (hb2 : c2 P d₁ d₂ b = μ)
    (hc1 : c1 P d₁ d₂ c = 0) (hc2 : c2 P d₁ d₂ c = ε)
    (hcap_out : ∀ t ∈ Set.Icc t_cap 1,
      let y := AffineMap.lineMap w w' t
      ¬ (0 ≤ c1 P d₁ d₂ y ∧ c1 P d₁ d₂ y ≤ 1 + η ∧ |c2 P d₁ d₂ y| ≤ 2 * ε))
    (hb_off : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ¬ (c1 P d₁ d₂ (AffineMap.lineMap w w' t) = 1 + η ∧
         c2 P d₁ d₂ (AffineMap.lineMap w w' t) = μ))
    {t s : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (hs : s ∈ Set.Ico (0 : ℝ) 1)
    (h1 : c1 P d₁ d₂ (AffineMap.lineMap w w' t) = c1 P d₁ d₂ (AffineMap.lineMap b c s))
    (h2 : c2 P d₁ d₂ (AffineMap.lineMap w w' t) = c2 P d₁ d₂ (AffineMap.lineMap b c s)) :
    triFcb P d₁ d₂ ε η μ (AffineMap.lineMap w w' t) = 0 ∧
      0 < triFab P d₁ d₂ ε η μ (AffineMap.lineMap w w' t) ∧
      t < t_cap ∧ s = 1 - c1 P d₁ d₂ (AffineMap.lineMap w w' t) / (1 + η) := by
  have h1η_pos : 0 < 1 + η := by linarith
  have h1η_ne : 1 + η ≠ 0 := ne_of_gt h1η_pos
  rw [c1_lineMap P d₁ d₂ b c s, hb1, hc1] at h1
  rw [c2_lineMap P d₁ d₂ b c s, hb2, hc2] at h2
  have h1ms : 1 - s = c1 P d₁ d₂ (AffineMap.lineMap w w' t) / (1 + η) := by
    rw [eq_div_iff h1η_ne]; linarith
  have hfcb_t : triFcb P d₁ d₂ ε η μ (AffineMap.lineMap w w' t) = 0 := by
    unfold triFcb; rw [← h1ms, h2]; ring
  have hfab_t : triFab P d₁ d₂ ε η μ (AffineMap.lineMap w w' t) = 2 * s * ε := by
    unfold triFab; rw [← h1ms, h2]; ring
  have hs_pos : 0 < s := by
    rcases eq_or_lt_of_le hs.1 with rfl | hpos
    · exfalso; apply hb_off t ht; rw [h1, h2]; simp
    · exact hpos
  have hfab_pos : 0 < triFab P d₁ d₂ ε η μ (AffineMap.lineMap w w' t) := by
    rw [hfab_t]; positivity
  have ht_lt : t < t_cap := by
    by_contra hge; push Not at hge
    apply hcap_out t ⟨hge, ht.2⟩
    have hc1_lo : 0 ≤ c1 P d₁ d₂ (AffineMap.lineMap w w' t) := by
      rw [h1, mul_zero, add_zero]; exact mul_nonneg (by linarith [hs.2]) (le_of_lt h1η_pos)
    have hc1_hi : c1 P d₁ d₂ (AffineMap.lineMap w w' t) ≤ 1 + η := by
      rw [h1, mul_zero, add_zero]
      calc (1 - s) * (1 + η) ≤ 1 * (1 + η) := mul_le_mul_of_nonneg_right (by linarith [hs.1]) (le_of_lt h1η_pos)
        _ = 1 + η := one_mul _
    have hc2_le : |c2 P d₁ d₂ (AffineMap.lineMap w w' t)| ≤ 2 * ε := by
      rw [h2]
      have h1' : |(1 - s) * μ| ≤ ε := by
        rw [abs_mul, abs_of_nonneg (by linarith [hs.2])]
        calc (1 - s) * |μ| ≤ 1 * ε := mul_le_mul (by linarith [hs.1]) hμ_le (abs_nonneg μ) zero_le_one
          _ = ε := one_mul _
      have h2' : |s * ε| ≤ ε := by
        rw [abs_mul, abs_of_nonneg hs.1, abs_of_pos hε]
        calc s * ε ≤ 1 * ε := mul_le_mul_of_nonneg_right (le_of_lt hs.2) (le_of_lt hε)
          _ = ε := one_mul _
      linarith [abs_add_le ((1 - s) * μ) (s * ε)]
    exact ⟨hc1_lo, hc1_hi, hc2_le⟩
  exact ⟨hfcb_t, hfab_pos, ht_lt, by linarith⟩

lemma unique_exit_adj_edge {P d₁ d₂ a b c w w' : Space}
    {ε η μ t_cap : ℝ} (hε : 0 < ε) (hη : 0 < η) (hη1 : η ≤ 1) (hμ : |μ| < η * ε / 2)
    (ht0 : 0 < t_cap) (ht1 : t_cap < 1)
    (ha1 : c1 P d₁ d₂ a = 0) (ha2 : c2 P d₁ d₂ a = -ε)
    (hc1 : c1 P d₁ d₂ c = 0) (hc2 : c2 P d₁ d₂ c = ε)
    (hb1 : c1 P d₁ d₂ b = 1 + η) (hb2 : c2 P d₁ d₂ b = μ)
    (hw1 : c1 P d₁ d₂ w = 1) (hw2 : c2 P d₁ d₂ w = 0)
    (hcap_lo : ∀ t ∈ Set.Icc (0 : ℝ) t_cap, 1 / 2 ≤ c1 P d₁ d₂ (AffineMap.lineMap w w' t))
    (hcap_out : ∀ t ∈ Set.Icc t_cap 1,
      let y := AffineMap.lineMap w w' t
      ¬ (0 ≤ c1 P d₁ d₂ y ∧ c1 P d₁ d₂ y ≤ 1 + η ∧ |c2 P d₁ d₂ y| ≤ 2 * ε))
    (hb_off : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ¬ (c1 P d₁ d₂ (AffineMap.lineMap w w' t) = 1 + η ∧
         c2 P d₁ d₂ (AffineMap.lineMap w w' t) = μ)) :
    ∃ (t_star : ℝ) (isLeft : Bool) (s_star : ℝ),
      t_star ∈ Set.Ioo (0 : ℝ) t_cap ∧ s_star ∈ Set.Ioo (0 : ℝ) 1 ∧
      (let p_tri := if isLeft then AffineMap.lineMap a b s_star else AffineMap.lineMap b c s_star
       c1 P d₁ d₂ (AffineMap.lineMap w w' t_star) = c1 P d₁ d₂ p_tri ∧
       c2 P d₁ d₂ (AffineMap.lineMap w w' t_star) = c2 P d₁ d₂ p_tri) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Ico (0 : ℝ) 1,
        c1 P d₁ d₂ (AffineMap.lineMap w w' t) = c1 P d₁ d₂ (AffineMap.lineMap a b s) →
        c2 P d₁ d₂ (AffineMap.lineMap w w' t) = c2 P d₁ d₂ (AffineMap.lineMap a b s) →
        isLeft = true ∧ t = t_star ∧ s = s_star) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Ico (0 : ℝ) 1,
        c1 P d₁ d₂ (AffineMap.lineMap w w' t) = c1 P d₁ d₂ (AffineMap.lineMap b c s) →
        c2 P d₁ d₂ (AffineMap.lineMap w w' t) = c2 P d₁ d₂ (AffineMap.lineMap b c s) →
        isLeft = false ∧ t = t_star ∧ s = s_star) := by
  have h1η_pos : 0 < 1 + η := by linarith
  have h1η_ne : 1 + η ≠ 0 := ne_of_gt h1η_pos
  have hμ_bd : -(η * ε / 2) < μ ∧ μ < η * ε / 2 := abs_lt.mp hμ
  have hμ_le : |μ| ≤ ε := by nlinarith
  let g : ℝ → Space := AffineMap.lineMap w w'
  let fab : ℝ → ℝ := fun t => triFab P d₁ d₂ ε η μ (g t)
  let fcb : ℝ → ℝ := fun t => triFcb P d₁ d₂ ε η μ (g t)
  have hdiv1 : (1 / (1 + η)) * (1 + η) = 1 := div_mul_cancel₀ 1 h1η_ne
  have hfab_0 : 0 < fab 0 := by
    dsimp only [fab, g]; rw [AffineMap.lineMap_apply_zero]
    unfold triFab; rw [hw1, hw2]
    have hmul : ((0 - 1 / (1 + η) * μ) + (1 - 1 / (1 + η)) * ε) * (1 + η) = η * ε - μ := by
      calc ((0 - 1 / (1 + η) * μ) + (1 - 1 / (1 + η)) * ε) * (1 + η)
          = -(1 / (1 + η) * (1 + η)) * μ + (1 + η - (1 / (1 + η) * (1 + η))) * ε := by ring
        _ = η * ε - μ := by rw [hdiv1]; ring
    nlinarith [hμ_bd.2, h1η_pos]
  have hfcb_0 : 0 < fcb 0 := by
    dsimp only [fcb, g]; rw [AffineMap.lineMap_apply_zero]
    unfold triFcb; rw [hw1, hw2]
    have hmul : ((1 - 1 / (1 + η)) * ε - (0 - 1 / (1 + η) * μ)) * (1 + η) = η * ε + μ := by
      calc ((1 - 1 / (1 + η)) * ε - (0 - 1 / (1 + η) * μ)) * (1 + η)
          = (1 + η - (1 / (1 + η) * (1 + η))) * ε + (1 / (1 + η) * (1 + η)) * μ := by ring
        _ = η * ε + μ := by rw [hdiv1]; ring
    nlinarith [hμ_bd.1, h1η_pos]
  have hfab_aff : ∀ t : ℝ, fab t = (1 - t) * fab 0 + t * fab 1 := fun t => by
    dsimp only [fab, g]
    rw [AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one]; exact triFab_lineMap P d₁ d₂ w w' ε η μ t
  have hfcb_aff : ∀ t : ℝ, fcb t = (1 - t) * fcb 0 + t * fcb 1 := fun t => by
    dsimp only [fcb, g]
    rw [AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one]; exact triFcb_lineMap P d₁ d₂ w w' ε η μ t
  have hcap_neg : fab t_cap < 0 ∨ fcb t_cap < 0 := by
    by_contra h; push Not at h
    apply hcap_out t_cap ⟨le_refl _, le_of_lt ht1⟩
    have hc1_lo : 0 ≤ c1 P d₁ d₂ (g t_cap) := by linarith [hcap_lo t_cap ⟨le_of_lt ht0, le_refl _⟩]
    have hsum : fab t_cap + fcb t_cap = 2 * (1 - c1 P d₁ d₂ (g t_cap) / (1 + η)) * ε :=
      triFab_add_triFcb P d₁ d₂ ε η μ (g t_cap)
    have hγ_le : c1 P d₁ d₂ (g t_cap) / (1 + η) ≤ 1 := by nlinarith [h.1, h.2, hε]
    have hc1_hi : c1 P d₁ d₂ (g t_cap) ≤ 1 + η := (div_le_one h1η_pos).mp hγ_le
    have hγ_nn : 0 ≤ c1 P d₁ d₂ (g t_cap) / (1 + η) := div_nonneg hc1_lo (le_of_lt h1η_pos)
    have hdiff_le : |c2 P d₁ d₂ (g t_cap) - (c1 P d₁ d₂ (g t_cap) / (1 + η)) * μ| ≤
        (1 - c1 P d₁ d₂ (g t_cap) / (1 + η)) * ε := by
      rw [abs_le]; dsimp only [fab, fcb] at h; unfold triFab triFcb at h
      exact ⟨by linarith, by linarith⟩
    have hc2_le : |c2 P d₁ d₂ (g t_cap)| ≤ 2 * ε := by
      have h1 : |c2 P d₁ d₂ (g t_cap)| ≤ |c2 P d₁ d₂ (g t_cap) - (c1 P d₁ d₂ (g t_cap) / (1 + η)) * μ| +
          |(c1 P d₁ d₂ (g t_cap) / (1 + η)) * μ| := by
        simpa [sub_add_cancel] using abs_add_le (c2 P d₁ d₂ (g t_cap) - (c1 P d₁ d₂ (g t_cap) / (1 + η)) * μ)
          ((c1 P d₁ d₂ (g t_cap) / (1 + η)) * μ)
      have h2 : |(c1 P d₁ d₂ (g t_cap) / (1 + η)) * μ| ≤ ε := by
        rw [abs_mul, abs_of_nonneg hγ_nn]
        calc (c1 P d₁ d₂ (g t_cap) / (1 + η)) * |μ| ≤ 1 * ε := mul_le_mul hγ_le hμ_le (abs_nonneg μ) zero_le_one
          _ = ε := one_mul _
      have h3 : (1 - c1 P d₁ d₂ (g t_cap) / (1 + η)) * ε ≤ ε := by
        calc (1 - c1 P d₁ d₂ (g t_cap) / (1 + η)) * ε ≤ 1 * ε :=
              mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hε)
          _ = ε := one_mul _
      linarith
    exact ⟨hc1_lo, hc1_hi, hc2_le⟩
  have hnot_both_zero : ∀ t ∈ Set.Icc (0 : ℝ) 1, ¬ (fab t = 0 ∧ fcb t = 0) := by
    intro t ht ⟨h1, h2⟩; apply hb_off t ht
    have hsum := triFab_add_triFcb P d₁ d₂ ε η μ (g t)
    change fab t + fcb t = _ at hsum
    have hγ1 : c1 P d₁ d₂ (g t) / (1 + η) = 1 := by nlinarith [h1, h2, hε]
    refine ⟨(div_eq_one_iff_eq h1η_ne).mp hγ1, ?_⟩
    dsimp only [fab] at h1; unfold triFab at h1; rw [hγ1] at h1; linarith
  let Goal : Prop :=
    ∃ (t_star : ℝ) (isLeft : Bool) (s_star : ℝ),
      t_star ∈ Set.Ioo (0 : ℝ) t_cap ∧ s_star ∈ Set.Ioo (0 : ℝ) 1 ∧
      (let p_tri := if isLeft then AffineMap.lineMap a b s_star else AffineMap.lineMap b c s_star
       c1 P d₁ d₂ (g t_star) = c1 P d₁ d₂ p_tri ∧
       c2 P d₁ d₂ (g t_star) = c2 P d₁ d₂ p_tri) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Ico (0 : ℝ) 1,
        c1 P d₁ d₂ (g t) = c1 P d₁ d₂ (AffineMap.lineMap a b s) →
        c2 P d₁ d₂ (g t) = c2 P d₁ d₂ (AffineMap.lineMap a b s) →
        isLeft = true ∧ t = t_star ∧ s = s_star) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Ico (0 : ℝ) 1,
        c1 P d₁ d₂ (g t) = c1 P d₁ d₂ (AffineMap.lineMap b c s) →
        c2 P d₁ d₂ (g t) = c2 P d₁ d₂ (AffineMap.lineMap b c s) →
        isLeft = false ∧ t = t_star ∧ s = s_star)
  have hfinish_left : ∀ ts ∈ Set.Ioo (0 : ℝ) t_cap,
      fab ts = 0 → 0 < fcb ts → (∀ t, fab t = 0 → t = ts) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, fcb t = 0 → ts < t) → (∀ t, ts < t → fab t < 0) → Goal := by
    intro ts hts hfab_ts hfcb_ts huniq_ab hgt_cb hneg_ab
    let ss := c1 P d₁ d₂ (g ts) / (1 + η)
    have hss_0 : 0 < ss := div_pos (by linarith [hcap_lo ts ⟨le_of_lt hts.1, le_of_lt hts.2⟩]) h1η_pos
    have hss_1 : ss < 1 := by
      have hsum := triFab_add_triFcb P d₁ d₂ ε η μ (g ts)
      change fab ts + fcb ts = 2 * (1 - ss) * ε at hsum
      nlinarith [hfab_ts, hfcb_ts, hε]
    refine ⟨ts, true, ss, hts, ⟨hss_0, hss_1⟩, ?_, ?_, ?_⟩
    · simp only [↓reduceIte, c1_lineMap P d₁ d₂ a b ss, c2_lineMap P d₁ d₂ a b ss, ha1, ha2, hb1, hb2]
      have h1 : c1 P d₁ d₂ (g ts) = ss * (1 + η) := (div_eq_iff h1η_ne).mp rfl
      have h2 : c2 P d₁ d₂ (g ts) = (1 - ss) * (-ε) + ss * μ := by
        dsimp only [fab] at hfab_ts; unfold triFab at hfab_ts
        change (c2 P d₁ d₂ (g ts) - ss * μ) + (1 - ss) * ε = 0 at hfab_ts; linarith
      exact ⟨by linarith, by linarith⟩
    · intro t ht s hs h1 h2
      obtain ⟨hfab_t, _, _, hs_eq⟩ := char_ab_aux hε hη hμ_le ha1 ha2 hb1 hb2 hcap_out ht hs h1 h2
      have htt : t = ts := huniq_ab t hfab_t
      exact ⟨rfl, htt, by rw [hs_eq, htt]⟩
    · intro t ht s hs h1 h2
      obtain ⟨hfcb_t, hfab_pos, _, _⟩ := char_bc_aux hε hη hμ_le hb1 hb2 hc1 hc2 hcap_out hb_off ht hs h1 h2
      linarith [hneg_ab t (hgt_cb t ht hfcb_t)]
  have hfinish_right : ∀ ts ∈ Set.Ioo (0 : ℝ) t_cap,
      fcb ts = 0 → 0 < fab ts → (∀ t, fcb t = 0 → t = ts) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, fab t = 0 → ts < t) → (∀ t, ts < t → fcb t < 0) → Goal := by
    intro ts hts hfcb_ts hfab_ts huniq_cb hgt_ab hneg_cb
    let ss := 1 - c1 P d₁ d₂ (g ts) / (1 + η)
    have hss_1 : ss < 1 := by
      have : 0 < c1 P d₁ d₂ (g ts) / (1 + η) := div_pos (by linarith [hcap_lo ts ⟨le_of_lt hts.1, le_of_lt hts.2⟩]) h1η_pos
      linarith
    have hss_0 : 0 < ss := by
      have hsum := triFab_add_triFcb P d₁ d₂ ε η μ (g ts)
      change fab ts + fcb ts = 2 * (1 - c1 P d₁ d₂ (g ts) / (1 + η)) * ε at hsum
      nlinarith [hfcb_ts, hfab_ts, hε]
    refine ⟨ts, false, ss, hts, ⟨hss_0, hss_1⟩, ?_, ?_, ?_⟩
    · simp only [Bool.false_eq_true, ↓reduceIte, c1_lineMap P d₁ d₂ b c ss, c2_lineMap P d₁ d₂ b c ss, hb1, hb2, hc1, hc2]
      have h1s : 1 - ss = c1 P d₁ d₂ (g ts) / (1 + η) := by dsimp only [ss]; ring
      have h1 : c1 P d₁ d₂ (g ts) = (1 - ss) * (1 + η) := (div_eq_iff h1η_ne).mp h1s.symm
      have h2 : c2 P d₁ d₂ (g ts) = (1 - ss) * μ + ss * ε := by
        dsimp only [fcb] at hfcb_ts; unfold triFcb at hfcb_ts; rw [← h1s] at hfcb_ts; linarith
      exact ⟨by linarith, by linarith⟩
    · intro t ht s hs h1 h2
      obtain ⟨hfab_t, hfcb_pos, _, _⟩ := char_ab_aux hε hη hμ_le ha1 ha2 hb1 hb2 hcap_out ht hs h1 h2
      linarith [hneg_cb t (hgt_ab t ht hfab_t)]
    · intro t ht s hs h1 h2
      obtain ⟨hfcb_t, _, _, hs_eq⟩ := char_bc_aux hε hη hμ_le hb1 hb2 hc1 hc2 hcap_out hb_off ht hs h1 h2
      have htt : t = ts := huniq_cb t hfcb_t
      exact ⟨rfl, htt, by rw [hs_eq, htt]⟩
  by_cases h1 : fab t_cap < 0
  · obtain ⟨t1, ht1_mem, hfab_t1, hfab_pos, hfab_neg, hfab_uniq⟩ := affine_root_unique hfab_aff ht0 hfab_0 h1
    by_cases h2 : fcb t_cap < 0
    · obtain ⟨t2, ht2_mem, hfcb_t2, hfcb_pos, hfcb_neg, hfcb_uniq⟩ := affine_root_unique hfcb_aff ht0 hfcb_0 h2
      rcases lt_trichotomy t1 t2 with hlt | rfl | hgt
      · exact hfinish_left t1 ht1_mem hfab_t1 (hfcb_pos t1 hlt) hfab_uniq
          (fun t _ ht => by rw [hfcb_uniq t ht]; exact hlt) hfab_neg
      · exfalso; exact hnot_both_zero t1 ⟨le_of_lt ht1_mem.1, le_of_lt (lt_trans ht1_mem.2 ht1)⟩ ⟨hfab_t1, hfcb_t2⟩
      · exact hfinish_right t2 ht2_mem hfcb_t2 (hfab_pos t2 hgt) hfcb_uniq
          (fun t _ ht => by rw [hfab_uniq t ht]; exact hgt) hfcb_neg
    · push Not at h2
      have hfcb_pos_t1 : 0 < fcb t1 := by
        have hlin : fcb t1 * t_cap = (t_cap - t1) * fcb 0 + t1 * fcb t_cap := by
          rw [hfcb_aff t1, hfcb_aff t_cap]; ring
        have hp1 : 0 < (t_cap - t1) * fcb 0 := mul_pos (by linarith [ht1_mem.2]) hfcb_0
        have hp2 : 0 ≤ t1 * fcb t_cap := mul_nonneg (le_of_lt ht1_mem.1) h2
        nlinarith [ht0]
      exact hfinish_left t1 ht1_mem hfab_t1 hfcb_pos_t1 hfab_uniq
        (fun t ht_icc ht => by
          by_contra hle; push Not at hle
          have hlin : fcb t * t_cap = (t_cap - t) * fcb 0 + t * fcb t_cap := by
            rw [hfcb_aff t, hfcb_aff t_cap]; ring
          have hp1 : 0 < (t_cap - t) * fcb 0 := mul_pos (by linarith [ht1_mem.2]) hfcb_0
          have hp2 : 0 ≤ t * fcb t_cap := mul_nonneg ht_icc.1 h2
          rw [ht, zero_mul] at hlin; linarith) hfab_neg
  · have h2 : fcb t_cap < 0 := hcap_neg.resolve_left h1
    push Not at h1
    obtain ⟨t2, ht2_mem, hfcb_t2, _, hfcb_neg, hfcb_uniq⟩ := affine_root_unique hfcb_aff ht0 hfcb_0 h2
    have hfab_pos_t2 : 0 < fab t2 := by
      have hlin : fab t2 * t_cap = (t_cap - t2) * fab 0 + t2 * fab t_cap := by
        rw [hfab_aff t2, hfab_aff t_cap]; ring
      have hp1 : 0 < (t_cap - t2) * fab 0 := mul_pos (by linarith [ht2_mem.2]) hfab_0
      have hp2 : 0 ≤ t2 * fab t_cap := mul_nonneg (le_of_lt ht2_mem.1) h1
      nlinarith [ht0]
    exact hfinish_right t2 ht2_mem hfcb_t2 hfab_pos_t2 hfcb_uniq
      (fun t ht_icc ht => by
        by_contra hle; push Not at hle
        have hlin : fab t * t_cap = (t_cap - t) * fab 0 + t * fab t_cap := by
          rw [hfab_aff t, hfab_aff t_cap]; ring
        have hp1 : 0 < (t_cap - t) * fab 0 := mul_pos (by linarith [ht2_mem.2]) hfab_0
        have hp2 : 0 ≤ t * fab t_cap := mul_nonneg ht_icc.1 h1
        rw [ht, zero_mul] at hlin; linarith) hfcb_neg




inductive PushMode
  | high
  | close (above : Bool)
  deriving DecidableEq

def PushMode.zTarget (mode : PushMode) (M z0 δ : ℝ) : ℝ :=
  match mode with
  | .high => M
  | .close true => z0 + δ
  | .close false => z0 - δ

def PushMode.isAbove (mode : PushMode) : Bool :=
  match mode with
  | .high => true
  | .close above => above

private lemma coord_on_edge_i (K : Polygon) {e i : Fin K.n} (fwd : Bool) {p q : K.Position}
    (hq : q.1 = i) (hsh : K.SameShadow p q)
    (hD : planarDet ((if fwd then K.vertex (finRotate K.n e) else K.vertex e) - K.point p) (K.edge i) ≠ 0)
    (t : ℝ) :
    let P := K.point p
    let d₁ := (if fwd then K.vertex (finRotate K.n e) else K.vertex e) - P
    let d₂ := K.edge i
    c1 P d₁ d₂ (AffineMap.lineMap (K.vertex i) (K.vertex (finRotate K.n i)) t) = 0 ∧
    c2 P d₁ d₂ (AffineMap.lineMap (K.vertex i) (K.vertex (finRotate K.n i)) t) = t - (q.2 : ℝ) := by
  intro P d₁ d₂
  have h0 : AffineMap.lineMap (K.vertex i) (K.vertex (finRotate K.n i)) t 0 - P 0 =
      (t - (q.2 : ℝ)) * d₂ 0 := by
    have hq0 : P 0 = K.vertex i 0 + (q.2 : ℝ) * K.edge i 0 := by
      rw [hsh.1, point_coord, hq]
    simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Polygon.edge, PiLp.sub_apply, d₂] at hq0 ⊢
    linarith
  have h1 : AffineMap.lineMap (K.vertex i) (K.vertex (finRotate K.n i)) t 1 - P 1 =
      (t - (q.2 : ℝ)) * d₂ 1 := by
    have hq1 : P 1 = K.vertex i 1 + (q.2 : ℝ) * K.edge i 1 := by
      rw [hsh.2, point_coord, hq]
    simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Polygon.edge, PiLp.sub_apply, d₂] at hq1 ⊢
    linarith
  constructor
  · unfold c1 planarDet; simp only [PiLp.sub_apply]; rw [h0, h1]; ring
  · unfold c2 planarDet; simp only [PiLp.sub_apply]; rw [h0, h1]
    have hnum : d₁ 0 * ((t - (q.2 : ℝ)) * d₂ 1) - d₁ 1 * ((t - (q.2 : ℝ)) * d₂ 0) =
        (t - (q.2 : ℝ)) * (d₁ 0 * d₂ 1 - d₁ 1 * d₂ 0) := by ring
    dsimp only [planarDet] at hD
    rw [hnum, mul_div_cancel_right₀ _ hD]

private lemma c1_c2_setZ (P d₁ d₂ x : Space) (z : ℝ) :
    c1 P d₁ d₂ (setZ x z) = c1 P d₁ d₂ x ∧ c2 P d₁ d₂ (setZ x z) = c2 P d₁ d₂ x := by
  have h0 : setZ x z 0 = x 0 := by simp [setZ, mk3]
  have h1 : setZ x z 1 = x 1 := by simp [setZ, mk3]
  constructor
  · unfold c1 planarDet; simp only [PiLp.sub_apply, h0, h1]
  · unfold c2 planarDet; simp only [PiLp.sub_apply, h0, h1]

private lemma e_z_from_c1 (K : Polygon) {e i : Fin K.n} (fwd : Bool) {p : K.Position}
    (hp : p.1 = e) (hse_ne : (if fwd then 1 - (p.2 : ℝ) else -(p.2 : ℝ)) ≠ 0)
    (hD : planarDet ((if fwd then K.vertex (finRotate K.n e) else K.vertex e) - K.point p) (K.edge i) ≠ 0)
    (t : ℝ) :
    let P := K.point p
    let w := if fwd then K.vertex (finRotate K.n e) else K.vertex e
    let d₁ := w - P
    let d₂ := K.edge i
    let u := c1 P d₁ d₂ (AffineMap.lineMap (K.vertex e) (K.vertex (finRotate K.n e)) t)
    AffineMap.lineMap (K.vertex e) (K.vertex (finRotate K.n e)) t 2 = (1 - u) * P 2 + u * w 2 := by
  intro P w d₁ d₂ u
  have hu : u = (t - (p.2 : ℝ)) / (if fwd then 1 - (p.2 : ℝ) else -(p.2 : ℝ)) :=
    (coord_on_edge_e K fwd hp hse_ne hD t).1
  have hu_mul : u * (if fwd then 1 - (p.2 : ℝ) else -(p.2 : ℝ)) = t - (p.2 : ℝ) := by
    rw [hu, div_mul_cancel₀ _ hse_ne]
  have hd1 := congrArg (fun v : Space => v 2) (d1_eq_smul_edge K fwd hp)
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hd1
  have hy2 : AffineMap.lineMap (K.vertex e) (K.vertex (finRotate K.n e)) t 2 =
      P 2 + (t - (p.2 : ℝ)) * K.edge e 2 := by
    have hp2 : P 2 = K.vertex e 2 + (p.2 : ℝ) * K.edge e 2 := by rw [point_coord, hp]
    simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Polygon.edge, PiLp.sub_apply] at hp2 ⊢
    linarith
  calc AffineMap.lineMap (K.vertex e) (K.vertex (finRotate K.n e)) t 2
      = P 2 + (t - (p.2 : ℝ)) * K.edge e 2 := hy2
    _ = P 2 + u * ((if fwd then 1 - (p.2 : ℝ) else -(p.2 : ℝ)) * K.edge e 2) := by rw [← hu_mul]; ring
    _ = P 2 + u * (w 2 - P 2) := by rw [← hd1]
    _ = (1 - u) * P 2 + u * w 2 := by ring

private lemma e_c1_le_one (K : Polygon) {e i : Fin K.n} (fwd : Bool) {p : K.Position}
    (hp : p.1 = e) (hp0 : 0 < (p.2 : ℝ))
    (hD : planarDet ((if fwd then K.vertex (finRotate K.n e) else K.vertex e) - K.point p) (K.edge i) ≠ 0)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    let P := K.point p
    let d₁ := (if fwd then K.vertex (finRotate K.n e) else K.vertex e) - P
    let d₂ := K.edge i
    c1 P d₁ d₂ (AffineMap.lineMap (K.vertex e) (K.vertex (finRotate K.n e)) t) ≤ 1 := by
  intro P d₁ d₂
  have hp1 : (p.2 : ℝ) < 1 := p.2.2.2
  have hse_ne : (if fwd then 1 - (p.2 : ℝ) else -(p.2 : ℝ)) ≠ 0 := by
    cases fwd
    · simp only [Bool.false_eq_true, ↓reduceIte]; linarith
    · simp only [↓reduceIte]; linarith
  have hc1 := (coord_on_edge_e K fwd hp hse_ne hD t).1
  rw [hc1]
  cases fwd
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have : (t - (p.2 : ℝ)) / -(p.2 : ℝ) = ((p.2 : ℝ) - t) / (p.2 : ℝ) := by field_simp; ring
    rw [this, div_le_one hp0]; linarith [ht.1]
  · simp only [↓reduceIte]
    rw [div_le_one (by linarith : 0 < 1 - (p.2 : ℝ))]; linarith [ht.2]

private lemma new_edges_miss_c2_zero_le_one {P d₁ d₂ a b c : Space} {ε η μ : ℝ}
    (hε : 0 < ε) (hμ : |μ| < η * ε / 2)
    (ha1 : c1 P d₁ d₂ a = 0) (ha2 : c2 P d₁ d₂ a = -ε)
    (hb1 : c1 P d₁ d₂ b = 1 + η) (hb2 : c2 P d₁ d₂ b = μ)
    (hc1 : c1 P d₁ d₂ c = 0) (hc2 : c2 P d₁ d₂ c = ε) :
    (∀ s ∈ Set.Ico (0 : ℝ) 1,
      c2 P d₁ d₂ (AffineMap.lineMap a b s) = 0 → 1 < c1 P d₁ d₂ (AffineMap.lineMap a b s)) ∧
    (∀ s ∈ Set.Ico (0 : ℝ) 1,
      c2 P d₁ d₂ (AffineMap.lineMap b c s) = 0 → 1 < c1 P d₁ d₂ (AffineMap.lineMap b c s)) := by
  have hμ_bd := abs_lt.mp hμ
  constructor
  · intro s hs h2
    rw [c2_lineMap, ha2, hb2] at h2
    rw [c1_lineMap, ha1, hb1]
    have hs_pos : 0 < s := by
      rcases eq_or_lt_of_le hs.1 with rfl | hpos
      · linarith
      · exact hpos
    have hmul : s * (ε + μ) = ε := by linarith
    have hgt : s * (ε + μ) < s * ((1 + η) * ε) := by
      apply mul_lt_mul_of_pos_left _ hs_pos; nlinarith
    have h3 : ε < (s * (1 + η)) * ε := by linarith
    nlinarith
  · intro s hs h2
    rw [c2_lineMap, hb2, hc2] at h2
    rw [c1_lineMap, hb1, hc1]
    have h1s_pos : 0 < 1 - s := by linarith [hs.2]
    have hmul : (1 - s) * (ε - μ) = ε := by linarith
    have hgt : (1 - s) * (ε - μ) < (1 - s) * ((1 + η) * ε) := by
      apply mul_lt_mul_of_pos_left _ h1s_pos; nlinarith
    have h3 : ε < ((1 - s) * (1 + η)) * ε := by linarith
    nlinarith

private lemma new_edges_disjoint_xy {P d₁ d₂ a b c : Space} {ε η μ : ℝ}
    (hε : 0 < ε) (hη : 0 < η)
    (ha1 : c1 P d₁ d₂ a = 0) (ha2 : c2 P d₁ d₂ a = -ε)
    (hb1 : c1 P d₁ d₂ b = 1 + η) (hb2 : c2 P d₁ d₂ b = μ)
    (hc1 : c1 P d₁ d₂ c = 0) (hc2 : c2 P d₁ d₂ c = ε)
    {s₁ s₂ : ℝ} (hs1 : s₁ ∈ Set.Ico (0 : ℝ) 1) :
    ¬ (c1 P d₁ d₂ (AffineMap.lineMap a b s₁) = c1 P d₁ d₂ (AffineMap.lineMap b c s₂) ∧
       c2 P d₁ d₂ (AffineMap.lineMap a b s₁) = c2 P d₁ d₂ (AffineMap.lineMap b c s₂)) := by
  intro ⟨h1, h2⟩
  rw [c1_lineMap, ha1, hb1, c1_lineMap, hb1, hc1] at h1
  rw [c2_lineMap, ha2, hb2, c2_lineMap, hb2, hc2] at h2
  have hs_eq : s₁ = 1 - s₂ := by nlinarith
  have hs2_pos : 0 < s₂ := by linarith [hs1.2]
  have : 2 * s₂ * ε = 0 := by rw [hs_eq] at h2; linarith
  nlinarith

private lemma e_prime_lineMap_eq (K : Polygon) {e : Fin K.n} (fwd : Bool) (t : ℝ) :
    let w := if fwd then K.vertex (finRotate K.n e) else K.vertex e
    let e' := if fwd then finRotate K.n e else (finRotate K.n).symm e
    let w' := if fwd then K.vertex (finRotate K.n e') else K.vertex e'
    AffineMap.lineMap (K.vertex e') (K.vertex (finRotate K.n e')) t =
      AffineMap.lineMap w w' (if fwd then t else 1 - t) := by
  cases fwd
  · simp only [Bool.false_eq_true, ↓reduceIte, Equiv.apply_symm_apply]
    ext c; simp [AffineMap.lineMap_apply_module]; ring
  · simp only [↓reduceIte]

private lemma tri_height_and_class {K : Polygon}
    {e i : Fin K.n} (fwd : Bool) {p : K.Position}
    (hp : p.1 = e) (hp0 : 0 < (p.2 : ℝ))
    (hD : planarDet ((if fwd then K.vertex (finRotate K.n e) else K.vertex e) - K.point p) (K.edge i) ≠ 0)
    {a b c : Space} {ε η μ δ ρ M t_cap : ℝ} {mode : PushMode}
    (hε : 0 < ε) (hη : 0 < η) (hη1 : η ≤ 1) (hμ : |μ| < η * ε / 2)
    (hδ : 0 < δ) (hηρ : η < ρ)
    (htρ : t_cap ≤ ρ)
    (hL_w : |(if fwd then K.vertex (finRotate K.n e) else K.vertex e) 2 - K.point p 2| * ρ ≤ δ / 4)
    (hL_f : ∀ f : Fin K.n, |K.edge f 2| * ρ ≤ δ / 4)
    (hgap : ∀ r s : K.Position, r ≠ s → K.SameShadow r s → 2 * δ < |K.point r 2 - K.point s 2|)
    (hM : ∀ x ∈ K.carrier, x 2 < M)
    (ha1 : c1 (K.point p) ((if fwd then K.vertex (finRotate K.n e) else K.vertex e) - K.point p) (K.edge i) a = 0)
    (ha2 : c2 (K.point p) ((if fwd then K.vertex (finRotate K.n e) else K.vertex e) - K.point p) (K.edge i) a = -ε)
    (hc1 : c1 (K.point p) ((if fwd then K.vertex (finRotate K.n e) else K.vertex e) - K.point p) (K.edge i) c = 0)
    (hc2 : c2 (K.point p) ((if fwd then K.vertex (finRotate K.n e) else K.vertex e) - K.point p) (K.edge i) c = ε)
    (hb1 : c1 (K.point p) ((if fwd then K.vertex (finRotate K.n e) else K.vertex e) - K.point p) (K.edge i) b = 1 + η)
    (hb2 : c2 (K.point p) ((if fwd then K.vertex (finRotate K.n e) else K.vertex e) - K.point p) (K.edge i) b = μ)
    (ha_z : a 2 = mode.zTarget M (K.point p 2) δ)
    (hc_z : c 2 = mode.zTarget M (K.point p 2) δ)
    (hb_z : b 2 = mode.zTarget M ((if fwd then K.vertex (finRotate K.n e) else K.vertex e) 2) δ)
    (hnon : ∀ f : Fin K.n, f ≠ i → f ≠ e → f ≠ (if fwd then finRotate K.n e else (finRotate K.n).symm e) →
      (¬ ∃ r_e r_f : K.Position, r_e.1 = e ∧ r_f.1 = f ∧ r_e ≠ r_f ∧ K.SameShadow r_e r_f ∧
        (if fwd then (p.2 : ℝ) < (r_e.2 : ℝ) else (r_e.2 : ℝ) < (p.2 : ℝ))) →
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        let y := AffineMap.lineMap (K.vertex f) (K.vertex (finRotate K.n f)) t
        let P := K.point p
        let d₁ := (if fwd then K.vertex (finRotate K.n e) else K.vertex e) - P
        let d₂ := K.edge i
        ¬ (0 ≤ c1 P d₁ d₂ y ∧ c1 P d₁ d₂ y ≤ 1 + η ∧ |c2 P d₁ d₂ y| ≤ 2 * ε))
    (hcr : ∀ f : Fin K.n, f ≠ i → f ≠ e → f ≠ (if fwd then finRotate K.n e else (finRotate K.n).symm e) →
      ∀ r_e r_f : K.Position, r_e.1 = e → r_f.1 = f → r_e ≠ r_f → K.SameShadow r_e r_f →
      (if fwd then (p.2 : ℝ) < (r_e.2 : ℝ) else (r_e.2 : ℝ) < (p.2 : ℝ)) →
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        let y := AffineMap.lineMap (K.vertex f) (K.vertex (finRotate K.n f)) t
        let P := K.point p
        let d₁ := (if fwd then K.vertex (finRotate K.n e) else K.vertex e) - P
        let d₂ := K.edge i
        0 ≤ c1 P d₁ d₂ y → c1 P d₁ d₂ y ≤ 1 + η → |c2 P d₁ d₂ y| ≤ 2 * ε →
        |t - (r_f.2 : ℝ)| < ρ ∧ |c1 P d₁ d₂ y / (1 + η) - c1 P d₁ d₂ (K.point r_e)| < ρ)
    (he'_out : ∀ t ∈ Set.Icc t_cap 1,
      let w := if fwd then K.vertex (finRotate K.n e) else K.vertex e
      let e' := if fwd then finRotate K.n e else (finRotate K.n).symm e
      let w' := if fwd then K.vertex (finRotate K.n e') else K.vertex e'
      let y := AffineMap.lineMap w w' t
      let P := K.point p
      let d₁ := w - P
      let d₂ := K.edge i
      ¬ (0 ≤ c1 P d₁ d₂ y ∧ c1 P d₁ d₂ y ≤ 1 + η ∧ |c2 P d₁ d₂ y| ≤ 2 * ε))
    (he'_in : ∀ t ∈ Set.Icc (0 : ℝ) t_cap,
      let w := if fwd then K.vertex (finRotate K.n e) else K.vertex e
      let e' := if fwd then finRotate K.n e else (finRotate K.n).symm e
      let w' := if fwd then K.vertex (finRotate K.n e') else K.vertex e'
      let P := K.point p
      let d₁ := w - P
      let d₂ := K.edge i
      |1 - c1 P d₁ d₂ (AffineMap.lineMap w w' t) / (1 + η)| < ρ)
    {x : Space} (hx : x ∈ convexHull ℝ ({a, b, c} : Set Space))
    {f : Fin K.n} (hfi : f ≠ i) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hxy : let y := AffineMap.lineMap (K.vertex f) (K.vertex (finRotate K.n f)) t
           x 0 = y 0 ∧ x 1 = y 1) :
    let y := AffineMap.lineMap (K.vertex f) (K.vertex (finRotate K.n f)) t
    let e' := if fwd then finRotate K.n e else (finRotate K.n).symm e
    x 2 ≠ y 2 ∧
    (f = e ∨ f = e' → if mode.isAbove then y 2 < x 2 else x 2 < y 2) ∧
    (f ≠ e → f ≠ e' →
      ∃ r_e r_f : K.Position, r_e.1 = e ∧ r_f.1 = f ∧ r_e ≠ r_f ∧ K.SameShadow r_e r_f ∧
        (if fwd then (p.2 : ℝ) < (r_e.2 : ℝ) else (r_e.2 : ℝ) < (p.2 : ℝ)) ∧
        (mode = .high → y 2 < x 2) ∧
        (mode ≠ .high → (K.Over r_e r_f → y 2 < x 2) ∧ (K.Over r_f r_e → x 2 < y 2))) := by
  intro y e'
  set P := K.point p
  set w := if fwd then K.vertex (finRotate K.n e) else K.vertex e
  set d₁ := w - P
  set d₂ := K.edge i
  have h1η_pos : 0 < 1 + η := by linarith
  have hse_ne : (if fwd then 1 - (p.2 : ℝ) else -(p.2 : ℝ)) ≠ 0 := by
    cases fwd
    · simp only [Bool.false_eq_true, ↓reduceIte]; linarith
    · simp only [↓reduceIte]; linarith [p.2.2.2]
  have hcoords : c1 P d₁ d₂ x = c1 P d₁ d₂ y ∧ c2 P d₁ d₂ x = c2 P d₁ d₂ y :=
    (xy_eq_iff_coords P hD x y).mp hxy
  have htri := tri_bary_props hε hη hη1 hμ ha1 ha2 ha_z hc1 hc2 hc_z hb1 hb2 hb_z hx
  have hbox_y : 0 ≤ c1 P d₁ d₂ y ∧ c1 P d₁ d₂ y ≤ 1 + η ∧ |c2 P d₁ d₂ y| ≤ 2 * ε := by
    rw [← hcoords.1, ← hcoords.2]; exact ⟨htri.1, htri.2.1, htri.2.2.1⟩
  have hx2_eq : x 2 = (1 - c1 P d₁ d₂ y / (1 + η)) * a 2 + (c1 P d₁ d₂ y / (1 + η)) * b 2 := by
    rw [← hcoords.1, ha_z, hb_z]; exact htri.2.2.2.1
  have hy_car : y ∈ K.carrier := lineMap_mem_carrier K f ht.1 ht.2
  have hhigh_lt : mode = .high → y 2 < x 2 := by
    intro hm
    have haM : a 2 = M := by rw [ha_z, hm]; rfl
    have hbM : b 2 = M := by rw [hb_z, hm]; rfl
    rw [hx2_eq, haM, hbM]
    have : (1 - c1 P d₁ d₂ y / (1 + η)) * M + c1 P d₁ d₂ y / (1 + η) * M = M := by ring
    rw [this]; exact hM y hy_car
  by_cases hfe : f = e
  · have hsign : if mode.isAbove then y 2 < x 2 else x 2 < y 2 := by
      have hy2 : y 2 = (1 - c1 P d₁ d₂ y) * P 2 + c1 P d₁ d₂ y * w 2 := by
        subst hfe; exact e_z_from_c1 K fwd hp hse_ne hD t
      have hdiff_u : |c1 P d₁ d₂ y / (1 + η) - c1 P d₁ d₂ y| ≤ ρ := by
        have hcalc : c1 P d₁ d₂ y / (1 + η) - c1 P d₁ d₂ y = -(c1 P d₁ d₂ y * η / (1 + η)) := by
          field_simp [ne_of_gt h1η_pos]; ring
        rw [hcalc, abs_neg, abs_of_nonneg (div_nonneg (mul_nonneg hbox_y.1 (le_of_lt hη)) (le_of_lt h1η_pos))]
        have : c1 P d₁ d₂ y * η / (1 + η) ≤ (1 + η) * η / (1 + η) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hbox_y.2.1 (le_of_lt hη)) (le_of_lt h1η_pos)
        rw [mul_div_cancel_left₀ _ (ne_of_gt h1η_pos)] at this; linarith
      have herr : |(c1 P d₁ d₂ y / (1 + η) - c1 P d₁ d₂ y) * (w 2 - P 2)| ≤ δ / 4 := by
        rw [abs_mul, mul_comm]
        calc |w 2 - P 2| * |c1 P d₁ d₂ y / (1 + η) - c1 P d₁ d₂ y|
            ≤ |w 2 - P 2| * ρ := mul_le_mul_of_nonneg_left hdiff_u (abs_nonneg _)
          _ ≤ δ / 4 := hL_w
      have herr_bd := abs_le.mp herr
      cases mode with
      | high => simp only [PushMode.isAbove, ↓reduceIte]; exact hhigh_lt rfl
      | close above =>
        cases above
        · simp only [PushMode.isAbove, Bool.false_eq_true, ↓reduceIte]
          have ha : a 2 = P 2 - δ := ha_z
          have hb : b 2 = w 2 - δ := hb_z
          have hsub : x 2 - y 2 = -δ + (c1 P d₁ d₂ y / (1 + η) - c1 P d₁ d₂ y) * (w 2 - P 2) := by
            rw [hx2_eq, ha, hb, hy2]; ring
          linarith
        · simp only [PushMode.isAbove, ↓reduceIte]
          have ha : a 2 = P 2 + δ := ha_z
          have hb : b 2 = w 2 + δ := hb_z
          have hsub : x 2 - y 2 = δ + (c1 P d₁ d₂ y / (1 + η) - c1 P d₁ d₂ y) * (w 2 - P 2) := by
            rw [hx2_eq, ha, hb, hy2]; ring
          linarith
    refine ⟨?_, fun _ => hsign, fun h => (h hfe).elim⟩
    by_cases hab : mode.isAbove = true
    · rw [if_pos hab] at hsign; exact ne_of_gt hsign
    · rw [if_neg hab] at hsign; exact ne_of_lt hsign
  · by_cases hfe' : f = e'
    · have hsign : if mode.isAbove then y 2 < x 2 else x 2 < y 2 := by
        set t' := if fwd then t else 1 - t
        have ht'_icc : t' ∈ Set.Icc (0 : ℝ) 1 := by
          cases fwd <;> simp only [t', Bool.false_eq_true, ↓reduceIte]
          · exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
          · exact ht
        have hy_eq : y = AffineMap.lineMap w (if fwd then K.vertex (finRotate K.n e') else K.vertex e') t' := by
          dsimp only [y]; rw [hfe']; exact e_prime_lineMap_eq K fwd t
        have ht'_le : t' ≤ t_cap := by
          by_contra hgt; push Not at hgt
          exact he'_out t' ⟨le_of_lt hgt, ht'_icc.2⟩ (by rw [← hy_eq]; exact hbox_y)
        have hγ_close : |1 - c1 P d₁ d₂ y / (1 + η)| < ρ := by
          rw [hy_eq]; exact he'_in t' ⟨ht'_icc.1, ht'_le⟩
        have hy2_close : |y 2 - w 2| ≤ δ / 4 := by
          have hy2_diff : |y 2 - w 2| = t' * |K.edge e' 2| := by
            rw [hy_eq]; simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            have h1 : ((1 - t') * w 2 + t' * (if fwd then K.vertex (finRotate K.n e') else K.vertex e') 2) - w 2 =
                t' * ((if fwd then K.vertex (finRotate K.n e') else K.vertex e') 2 - w 2) := by ring
            rw [h1, abs_mul, abs_of_nonneg ht'_icc.1]
            congr 1
            cases fwd
            · simp only [Bool.false_eq_true, ↓reduceIte, Polygon.edge, PiLp.sub_apply, w, e',
                Equiv.apply_symm_apply]
              rw [← abs_neg]; congr 1; ring
            · simp only [↓reduceIte, Polygon.edge, PiLp.sub_apply, w, e']
          rw [hy2_diff]
          calc t' * |K.edge e' 2| ≤ ρ * |K.edge e' 2| := mul_le_mul_of_nonneg_right (le_trans ht'_le htρ) (abs_nonneg _)
            _ = |K.edge e' 2| * ρ := mul_comm _ _
            _ ≤ δ / 4 := hL_f e'
        have hx2_err : |(1 - c1 P d₁ d₂ y / (1 + η)) * (w 2 - P 2)| ≤ δ / 4 := by
          rw [abs_mul, mul_comm]
          calc |w 2 - P 2| * |1 - c1 P d₁ d₂ y / (1 + η)|
              ≤ |w 2 - P 2| * ρ := mul_le_mul_of_nonneg_left (le_of_lt hγ_close) (abs_nonneg _)
            _ ≤ δ / 4 := hL_w
        have hy_bd := abs_le.mp hy2_close
        have hx_bd := abs_le.mp hx2_err
        cases mode with
        | high => simp only [PushMode.isAbove, ↓reduceIte]; exact hhigh_lt rfl
        | close above =>
          cases above
          · simp only [PushMode.isAbove, Bool.false_eq_true, ↓reduceIte]
            have ha : a 2 = P 2 - δ := ha_z
            have hb : b 2 = w 2 - δ := hb_z
            have hsub : x 2 - w 2 = -δ - (1 - c1 P d₁ d₂ y / (1 + η)) * (w 2 - P 2) := by
              rw [hx2_eq, ha, hb]; ring
            linarith
          · simp only [PushMode.isAbove, ↓reduceIte]
            have ha : a 2 = P 2 + δ := ha_z
            have hb : b 2 = w 2 + δ := hb_z
            have hsub : x 2 - w 2 = δ - (1 - c1 P d₁ d₂ y / (1 + η)) * (w 2 - P 2) := by
              rw [hx2_eq, ha, hb]; ring
            linarith
      refine ⟨?_, fun _ => hsign, fun _ h => (h hfe').elim⟩
      by_cases hab : mode.isAbove = true
      · rw [if_pos hab] at hsign; exact ne_of_gt hsign
      · rw [if_neg hab] at hsign; exact ne_of_lt hsign
    · have hex : ∃ r_e r_f : K.Position, r_e.1 = e ∧ r_f.1 = f ∧ r_e ≠ r_f ∧ K.SameShadow r_e r_f ∧
          (if fwd then (p.2 : ℝ) < (r_e.2 : ℝ) else (r_e.2 : ℝ) < (p.2 : ℝ)) := by
        by_contra hno; exact hnon f hfi hfe hfe' hno t ht hbox_y
      obtain ⟨r_e, r_f, hre, hrf, hne_r, hsh_r, hord_r⟩ := hex
      obtain ⟨ht_close, hγ_close⟩ := hcr f hfi hfe hfe' r_e r_f hre hrf hne_r hsh_r hord_r t ht hbox_y.1 hbox_y.2.1 hbox_y.2.2
      have hy2_close : |y 2 - K.point r_f 2| ≤ δ / 4 := by
        have h1 : y 2 - K.point r_f 2 = (t - (r_f.2 : ℝ)) * K.edge f 2 := by
          have hr2 : K.point r_f 2 = K.vertex f 2 + (r_f.2 : ℝ) * K.edge f 2 := by rw [point_coord, hrf]
          dsimp only [y]
          simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            Polygon.edge, PiLp.sub_apply] at hr2 ⊢
          linarith
        rw [h1, abs_mul, mul_comm]
        calc |K.edge f 2| * |t - (r_f.2 : ℝ)|
            ≤ |K.edge f 2| * ρ := mul_le_mul_of_nonneg_left (le_of_lt ht_close) (abs_nonneg _)
          _ ≤ δ / 4 := hL_f f
      have hre2 : K.point r_e 2 = (1 - c1 P d₁ d₂ (K.point r_e)) * P 2 + c1 P d₁ d₂ (K.point r_e) * w 2 := by
        have hpt : K.point r_e = AffineMap.lineMap (K.vertex e) (K.vertex (finRotate K.n e)) (r_e.2 : ℝ) := by
          rw [← hre]; rfl
        rw [hpt]; exact e_z_from_c1 K fwd hp hse_ne hD (r_e.2 : ℝ)
      have hx2_err : |(c1 P d₁ d₂ y / (1 + η) - c1 P d₁ d₂ (K.point r_e)) * (w 2 - P 2)| ≤ δ / 4 := by
        rw [abs_mul, mul_comm]
        calc |w 2 - P 2| * |c1 P d₁ d₂ y / (1 + η) - c1 P d₁ d₂ (K.point r_e)|
            ≤ |w 2 - P 2| * ρ := mul_le_mul_of_nonneg_left (le_of_lt hγ_close) (abs_nonneg _)
          _ ≤ δ / 4 := hL_w
      have hy_bd := abs_le.mp hy2_close
      have hx_bd := abs_le.mp hx2_err
      have hgap_r := hgap r_e r_f hne_r hsh_r
      have hclose_rel : mode ≠ .high → (K.Over r_e r_f → y 2 < x 2) ∧ (K.Over r_f r_e → x 2 < y 2) := by
        intro hne_m
        have hsub_pm : |x 2 - K.point r_e 2| ≤ δ + δ / 4 := by
          cases mode with
          | high => exact (hne_m rfl).elim
          | close above =>
            cases above
            · have ha : a 2 = P 2 - δ := ha_z
              have hb : b 2 = w 2 - δ := hb_z
              have h1 : x 2 - K.point r_e 2 = -δ + (c1 P d₁ d₂ y / (1 + η) - c1 P d₁ d₂ (K.point r_e)) * (w 2 - P 2) := by
                rw [hx2_eq, ha, hb, hre2]; ring
              rw [h1, abs_le]; constructor <;> linarith
            · have ha : a 2 = P 2 + δ := ha_z
              have hb : b 2 = w 2 + δ := hb_z
              have h1 : x 2 - K.point r_e 2 = δ + (c1 P d₁ d₂ y / (1 + η) - c1 P d₁ d₂ (K.point r_e)) * (w 2 - P 2) := by
                rw [hx2_eq, ha, hb, hre2]; ring
              rw [h1, abs_le]; constructor <;> linarith
        have hx_pm := abs_le.mp hsub_pm
        constructor
        · intro hov
          have hlt : K.point r_f 2 < K.point r_e 2 := hov.2
          rw [abs_of_pos (by linarith)] at hgap_r
          linarith
        · intro hov
          have hlt : K.point r_e 2 < K.point r_f 2 := hov.2
          rw [abs_of_neg (by linarith)] at hgap_r
          linarith
      have hne_z : x 2 ≠ y 2 := by
        by_cases hm : mode = .high
        · exact ne_of_gt (hhigh_lt hm)
        · rcases over_or_over hne_r hsh_r with h1 | h2
          · exact ne_of_gt ((hclose_rel hm).1 h1)
          · exact ne_of_lt ((hclose_rel hm).2 h2)
      exact ⟨hne_z, fun h => h.elim (fun h1 => (hfe h1).elim) (fun h2 => (hfe' h2).elim),
        fun _ _ => ⟨r_e, r_f, hre, hrf, hne_r, hsh_r, hord_r, hhigh_lt, hclose_rel⟩⟩

private lemma c1_zero_mem_segment_ac {P d₁ d₂ a b c x : Space} {η : ℝ} (hη : 0 < η)
    (ha1 : c1 P d₁ d₂ a = 0) (hc1 : c1 P d₁ d₂ c = 0) (hb1 : c1 P d₁ d₂ b = 1 + η)
    (hx : x ∈ convexHull ℝ ({a, b, c} : Set Space)) (hc1x : c1 P d₁ d₂ x = 0) :
    x ∈ segment ℝ a c := by
  obtain ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩ := mem_convexHull_triple.mp hx
  rw [c1_comb3 P d₁ d₂ a b c hsum, ha1, hb1, hc1] at hc1x
  have hβ0 : β = 0 := by nlinarith
  subst hβ0
  refine ⟨α, γ, hα, hγ, by linarith, ?_⟩
  simp [zero_smul, add_zero]

private lemma lineMap_mem_convexHull_ab {a b c : Space} {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    AffineMap.lineMap a b s ∈ convexHull ℝ ({a, b, c} : Set Space) := by
  rw [mem_convexHull_triple]
  refine ⟨1 - s, s, 0, by linarith, hs0, le_refl _, by ring, ?_⟩
  simp [AffineMap.lineMap_apply_module]

private lemma lineMap_mem_convexHull_bc {a b c : Space} {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    AffineMap.lineMap b c s ∈ convexHull ℝ ({a, b, c} : Set Space) := by
  rw [mem_convexHull_triple]
  refine ⟨0, 1 - s, s, le_refl _, by linarith, hs0, by ring, ?_⟩
  simp [AffineMap.lineMap_apply_module]

private lemma ins_tri_isDiagram {K6 K' : Polygon} (hK6 : K6.IsDiagram)
    {P d₁ d₂ : Space} (hD : planarDet d₁ d₂ ≠ 0)
    {i_ac : Fin K6.n} {b : Space} {ε η μ : ℝ} (hε : 0 < ε) (hη : 0 < η)
    (hn'_6 : K'.n = K6.n + 1)
    (hv' : ∀ j : Fin K'.n, K'.vertex j = insVertex K6 i_ac b (j.cast hn'_6))
    (ha1 : c1 P d₁ d₂ (K6.vertex i_ac) = 0) (ha2 : c2 P d₁ d₂ (K6.vertex i_ac) = -ε)
    (hc1 : c1 P d₁ d₂ (K6.vertex (finRotate K6.n i_ac)) = 0) (hc2 : c2 P d₁ d₂ (K6.vertex (finRotate K6.n i_ac)) = ε)
    (hb1 : c1 P d₁ d₂ b = 1 + η) (hb2 : c2 P d₁ d₂ b = μ)
    (hR1 : ∀ f : Fin K6.n, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ¬ (c1 P d₁ d₂ (AffineMap.lineMap (K6.vertex f) (K6.vertex (finRotate K6.n f)) t) = 1 + η ∧
         c2 P d₁ d₂ (AffineMap.lineMap (K6.vertex f) (K6.vertex (finRotate K6.n f)) t) = μ))
    (hR2a : ∀ k : Fin K6.n, ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      ¬ (c1 P d₁ d₂ (AffineMap.lineMap (K6.vertex i_ac) b s) = c1 P d₁ d₂ (K6.vertex k) ∧
         c2 P d₁ d₂ (AffineMap.lineMap (K6.vertex i_ac) b s) = c2 P d₁ d₂ (K6.vertex k)))
    (hR2b : ∀ k : Fin K6.n, ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      ¬ (c1 P d₁ d₂ (AffineMap.lineMap b (K6.vertex (finRotate K6.n i_ac)) s) = c1 P d₁ d₂ (K6.vertex k) ∧
         c2 P d₁ d₂ (AffineMap.lineMap b (K6.vertex (finRotate K6.n i_ac)) s) = c2 P d₁ d₂ (K6.vertex k)))
    (hR3 : ∀ f : Fin K6.n, planarDet (b - K6.vertex i_ac) (K6.edge f) ≠ 0 ∧
      planarDet (K6.vertex (finRotate K6.n i_ac) - b) (K6.edge f) ≠ 0)
    (hR4 : ∀ r r' : K6.Position, r ≠ r' → K6.SameShadow r r' →
      (∀ s ∈ Set.Ico (0 : ℝ) 1,
        ¬ (c1 P d₁ d₂ (AffineMap.lineMap (K6.vertex i_ac) b s) = c1 P d₁ d₂ (K6.point r) ∧
           c2 P d₁ d₂ (AffineMap.lineMap (K6.vertex i_ac) b s) = c2 P d₁ d₂ (K6.point r))) ∧
      (∀ s ∈ Set.Ico (0 : ℝ) 1,
        ¬ (c1 P d₁ d₂ (AffineMap.lineMap b (K6.vertex (finRotate K6.n i_ac)) s) = c1 P d₁ d₂ (K6.point r) ∧
           c2 P d₁ d₂ (AffineMap.lineMap b (K6.vertex (finRotate K6.n i_ac)) s) = c2 P d₁ d₂ (K6.point r)))) :
    let isNew : Fin K'.n → Prop := fun j => (j.cast hn'_6).1 = i_ac.1 ∨ (j.cast hn'_6).1 = i_ac.1 + 1
    K'.IsDiagram ∧
    (∀ r' s' : K'.Position, r' ≠ s' → K'.SameShadow r' s' → ¬ (isNew r'.1 ∧ isNew s'.1)) ∧
    (∀ r' s' : K'.Position, r' ≠ s' → K'.SameShadow r' s' → isNew r'.1 → 0 < (r'.2 : ℝ)) := by
  intro isNew
  set a := K6.vertex i_ac
  set c := K6.vertex (finRotate K6.n i_ac)
  have hrot_cast : ∀ j : Fin K'.n, (finRotate K'.n j).cast hn'_6 = finRotate (K6.n + 1) (j.cast hn'_6) := fun j => by
    apply Fin.ext; simp only [Fin.val_cast, finRotate_val, hn'_6]
  have hpt_left : ∀ (r' : K'.Position), (r'.1.cast hn'_6).1 = i_ac.1 →
      K'.point r' = AffineMap.lineMap a b (r'.2 : ℝ) := by
    intro r' hr
    have h1 := insVertex_left K6 i_ac b (r'.1.cast hn'_6) hr
    change AffineMap.lineMap (K'.vertex r'.1) (K'.vertex (finRotate K'.n r'.1)) (r'.2 : ℝ) = _
    rw [hv' r'.1, hv' (finRotate K'.n r'.1), hrot_cast, h1.1, h1.2]
  have hpt_right : ∀ (r' : K'.Position), (r'.1.cast hn'_6).1 = i_ac.1 + 1 →
      K'.point r' = AffineMap.lineMap b c (r'.2 : ℝ) := by
    intro r' hr
    have h1 := insVertex_right K6 i_ac b (r'.1.cast hn'_6) hr
    change AffineMap.lineMap (K'.vertex r'.1) (K'.vertex (finRotate K'.n r'.1)) (r'.2 : ℝ) = _
    rw [hv' r'.1, hv' (finRotate K'.n r'.1), hrot_cast, h1.1, h1.2]
  have hedge_left : ∀ j : Fin K'.n, (j.cast hn'_6).1 = i_ac.1 → K'.edge j = b - a := by
    intro j hj
    have h1 := insVertex_left K6 i_ac b (j.cast hn'_6) hj
    change K'.vertex (finRotate K'.n j) - K'.vertex j = b - a
    rw [hv' j, hv' (finRotate K'.n j), hrot_cast, h1.1, h1.2]
  have hedge_right : ∀ j : Fin K'.n, (j.cast hn'_6).1 = i_ac.1 + 1 → K'.edge j = c - b := by
    intro j hj
    have h1 := insVertex_right K6 i_ac b (j.cast hn'_6) hj
    change K'.vertex (finRotate K'.n j) - K'.vertex j = c - b
    rw [hv' j, hv' (finRotate K'.n j), hrot_cast, h1.1, h1.2]
  let toK6 : ∀ j : Fin K'.n, ¬ isNew j → Fin K6.n := fun j _ => oldEdge i_ac (j.cast hn'_6)
  have hne_iac : ∀ j (hj : ¬ isNew j), toK6 j hj ≠ i_ac := fun j hj =>
    oldEdge_ne_of_ne (fun h => hj (Or.inl h)) (fun h => hj (Or.inr h))
  have hother : ∀ j (hj : ¬ isNew j),
      K'.vertex j = K6.vertex (toK6 j hj) ∧
      K'.vertex (finRotate K'.n j) = K6.vertex (finRotate K6.n (toK6 j hj)) := by
    intro j hj
    rw [hv' j, hv' (finRotate K'.n j), hrot_cast]
    exact insVertex_other K6 i_ac b (j.cast hn'_6) (fun h => hj (Or.inl h)) (fun h => hj (Or.inr h))
  have hpt_other : ∀ (r' : K'.Position) (hr : ¬ isNew r'.1),
      K'.point r' = K6.point (toK6 r'.1 hr, r'.2) := by
    intro r' hr; have h := hother r'.1 hr
    change AffineMap.lineMap (K'.vertex r'.1) (K'.vertex (finRotate K'.n r'.1)) (r'.2 : ℝ) = _
    rw [h.1, h.2]; rfl
  have hedge_other : ∀ j (hj : ¬ isNew j), K'.edge j = K6.edge (toK6 j hj) := by
    intro j hj; have h := hother j hj
    change K'.vertex (finRotate K'.n j) - K'.vertex j = _
    rw [h.1, h.2]; rfl
  have hinj : ∀ j₁ j₂ (h1 : ¬ isNew j₁) (h2 : ¬ isNew j₂), toK6 j₁ h1 = toK6 j₂ h2 → j₁ = j₂ := by
    intro j₁ j₂ h1 h2 heq
    have hlift := congrArg (liftEdge i_ac) heq
    rw [liftEdge_oldEdge (fun h => h1 (Or.inl h)) (fun h => h1 (Or.inr h)),
        liftEdge_oldEdge (fun h => h2 (Or.inl h)) (fun h => h2 (Or.inr h))] at hlift
    exact Fin.ext (by simpa using congrArg Fin.val hlift)
  have hno_new_new : ∀ r' s' : K'.Position, r' ≠ s' → K'.SameShadow r' s' →
      ¬ (isNew r'.1 ∧ isNew s'.1) := by
    intro r' s' hne hsh' ⟨hr, hs⟩
    have hc := (xy_eq_iff_coords P hD (K'.point r') (K'.point s')).mp hsh'
    rcases hr with hr | hr <;> rcases hs with hs | hs
    · rw [hpt_left r' hr, hpt_left s' hs, c1_lineMap, c1_lineMap, ha1, hb1] at hc
      have ht : (r'.2 : ℝ) = (s'.2 : ℝ) := by nlinarith [hc.1]
      exact hne (Prod.ext (Fin.ext (by simpa using hr.trans hs.symm)) (Subtype.ext ht))
    · rw [hpt_left r' hr, hpt_right s' hs] at hc
      exact new_edges_disjoint_xy hε hη ha1 ha2 hb1 hb2 hc1 hc2 r'.2.2 hc
    · rw [hpt_right r' hr, hpt_left s' hs] at hc
      exact new_edges_disjoint_xy hε hη ha1 ha2 hb1 hb2 hc1 hc2 s'.2.2 ⟨hc.1.symm, hc.2.symm⟩
    · rw [hpt_right r' hr, hpt_right s' hs, c1_lineMap, c1_lineMap, hb1, hc1] at hc
      have ht : (r'.2 : ℝ) = (s'.2 : ℝ) := by nlinarith [hc.1]
      exact hne (Prod.ext (Fin.ext (by simpa using hr.trans hs.symm)) (Subtype.ext ht))
  have hnew_pos : ∀ r' s' : K'.Position, r' ≠ s' → K'.SameShadow r' s' → isNew r'.1 → 0 < (r'.2 : ℝ) := by
    intro r' s' hne hsh' hr
    have hs : ¬ isNew s'.1 := fun hs => hno_new_new r' s' hne hsh' ⟨hr, hs⟩
    let s6 : K6.Position := (toK6 s'.1 hs, s'.2)
    have hps := hpt_other s' hs
    rcases eq_or_lt_of_le r'.2.2.1 with hr0 | hr_pos
    · exfalso
      rcases hr with hr | hr
      · have hpr : K'.point r' = a := by rw [hpt_left r' hr, ← hr0, AffineMap.lineMap_apply_zero]
        have hsh6 : K6.SameShadow (i_ac, ⟨0, by norm_num⟩) s6 := by
          have h0 : K6.point (i_ac, ⟨0, by norm_num⟩) = K'.point r' := by
            rw [hpr]; simp [Polygon.point, a]
          exact ⟨by rw [h0, ← hps]; exact hsh'.1, by rw [h0, ← hps]; exact hsh'.2⟩
        have hne6 : (i_ac, ⟨0, by norm_num⟩) ≠ s6 := fun h => hne_iac s'.1 hs (congrArg Prod.fst h).symm
        have hpos := (hK6 _ s6 hne6 hsh6).1; simp at hpos
      · have hpr : K'.point r' = b := by rw [hpt_right r' hr, ← hr0, AffineMap.lineMap_apply_zero]
        have hc := (xy_eq_iff_coords P hD (K'.point r') (K'.point s')).mp hsh'
        rw [hpr, hps, hb1, hb2] at hc
        exact hR1 s6.1 (s6.2 : ℝ) ⟨s6.2.2.1, le_of_lt s6.2.2.2⟩ ⟨hc.1.symm, hc.2.symm⟩
    · exact hr_pos
  have hnew_not_cr6 : ∀ r' : K'.Position, isNew r'.1 → ∀ x6 y6 : K6.Position, x6 ≠ y6 →
      K6.SameShadow x6 y6 → ¬ (K'.point r' 0 = K6.point x6 0 ∧ K'.point r' 1 = K6.point x6 1) := by
    intro r' hr x6 y6 hne6 hsh6 hxy
    have hc := (xy_eq_iff_coords P hD _ _).mp hxy
    rcases hr with hr | hr
    · rw [hpt_left r' hr] at hc; exact (hR4 x6 y6 hne6 hsh6).1 (r'.2 : ℝ) r'.2.2 hc
    · rw [hpt_right r' hr] at hc; exact (hR4 x6 y6 hne6 hsh6).2 (r'.2 : ℝ) r'.2.2 hc
  have hold_pos : ∀ r' s' : K'.Position, r' ≠ s' → K'.SameShadow r' s' →
      ¬ isNew r'.1 → isNew s'.1 → 0 < (r'.2 : ℝ) := by
    intro r' s' hne hsh' hr hs
    let r6 : K6.Position := (toK6 r'.1 hr, r'.2)
    have hs_pos : 0 < (s'.2 : ℝ) := hnew_pos s' r' hne.symm (sameShadow_symm hsh') hs
    rcases eq_or_lt_of_le r'.2.2.1 with hr0 | hr_pos
    · exfalso
      have hpr : K'.point r' = K6.vertex r6.1 := by
        rw [hpt_other r' hr]; change AffineMap.lineMap (K6.vertex r6.1) _ (r'.2 : ℝ) = _
        rw [← hr0, AffineMap.lineMap_apply_zero]
      have hc := (xy_eq_iff_coords P hD (K'.point s') (K'.point r')).mp (sameShadow_symm hsh')
      rw [hpr] at hc
      rcases hs with hs | hs
      · rw [hpt_left s' hs] at hc; exact hR2a r6.1 (s'.2 : ℝ) ⟨hs_pos, s'.2.2.2⟩ hc
      · rw [hpt_right s' hs] at hc; exact hR2b r6.1 (s'.2 : ℝ) ⟨hs_pos, s'.2.2.2⟩ hc
    · exact hr_pos
  refine ⟨?_, hno_new_new, hnew_pos⟩
  intro r' s' hne hsh'
  by_cases hr : isNew r'.1
  · have hs : ¬ isNew s'.1 := fun hs => hno_new_new r' s' hne hsh' ⟨hr, hs⟩
    let s6 : K6.Position := (toK6 s'.1 hs, s'.2)
    refine ⟨hnew_pos r' s' hne hsh' hr, hold_pos s' r' hne.symm (sameShadow_symm hsh') hs hr, ?_, ?_⟩
    · rw [hedge_other s'.1 hs]
      rcases hr with hr | hr
      · rw [hedge_left r'.1 hr]; exact (hR3 _).1
      · rw [hedge_right r'.1 hr]; exact (hR3 _).2
    · intro u' hu_sh
      by_cases hu : isNew u'.1
      · by_contra hnu; push Not at hnu; exact hno_new_new u' r' hnu.1 hu_sh ⟨hu, hr⟩
      · let u6 : K6.Position := (toK6 u'.1 hu, u'.2)
        by_cases hsu : s6 = u6
        · right; exact (Prod.ext (hinj s'.1 u'.1 hs hu (congrArg Prod.fst hsu)) (congrArg (Prod.snd : K6.Position → _) hsu)).symm
        · exfalso
          have hsh_su : K6.SameShadow s6 u6 := by
            rw [Polygon.SameShadow, ← hpt_other s' hs, ← hpt_other u' hu]
            exact sameShadow_trans (sameShadow_symm hsh') (sameShadow_symm hu_sh)
          exact hnew_not_cr6 r' hr s6 u6 hsu hsh_su (by rw [← hpt_other s' hs]; exact hsh')
  · by_cases hs : isNew s'.1
    · let r6 : K6.Position := (toK6 r'.1 hr, r'.2)
      refine ⟨hold_pos r' s' hne hsh' hr hs, hnew_pos s' r' hne.symm (sameShadow_symm hsh') hs, ?_, ?_⟩
      · rw [hedge_other r'.1 hr]
        have hanti : planarDet (K6.edge (toK6 r'.1 hr)) (K'.edge s'.1) =
            - planarDet (K'.edge s'.1) (K6.edge (toK6 r'.1 hr)) := by unfold planarDet; ring
        rw [hanti, neg_ne_zero]
        rcases hs with hs | hs
        · rw [hedge_left s'.1 hs]; exact (hR3 _).1
        · rw [hedge_right s'.1 hs]; exact (hR3 _).2
      · intro u' hu_sh
        by_cases hu : isNew u'.1
        · by_contra hnu; push Not at hnu
          exact hno_new_new u' s' hnu.2 (sameShadow_trans hu_sh hsh') ⟨hu, hs⟩
        · let u6 : K6.Position := (toK6 u'.1 hu, u'.2)
          by_cases hru : r6 = u6
          · left; exact (Prod.ext (hinj r'.1 u'.1 hr hu (congrArg Prod.fst hru)) (congrArg (Prod.snd : K6.Position → _) hru)).symm
          · exfalso
            have hsh_ru : K6.SameShadow r6 u6 := by
              rw [Polygon.SameShadow, ← hpt_other r' hr, ← hpt_other u' hu]; exact sameShadow_symm hu_sh
            exact hnew_not_cr6 s' hs r6 u6 hru hsh_ru (by rw [← hpt_other r' hr]; exact sameShadow_symm hsh')
    · let r6 : K6.Position := (toK6 r'.1 hr, r'.2)
      let s6 : K6.Position := (toK6 s'.1 hs, s'.2)
      have hne6 : r6 ≠ s6 := fun h => hne (Prod.ext (hinj r'.1 s'.1 hr hs (congrArg Prod.fst h))
        (congrArg (Prod.snd : K6.Position → _) h))
      have hsh6 : K6.SameShadow r6 s6 := by
        rw [Polygon.SameShadow, ← hpt_other r' hr, ← hpt_other s' hs]; exact hsh'
      have hdiag6 := hK6 r6 s6 hne6 hsh6
      refine ⟨hdiag6.1, hdiag6.2.1, ?_, ?_⟩
      · rw [hedge_other r'.1 hr, hedge_other s'.1 hs]; exact hdiag6.2.2.1
      · intro u' hu_sh
        by_cases hu : isNew u'.1
        · exfalso; exact hnew_not_cr6 u' hu r6 s6 hne6 hsh6
            (by rw [← hpt_other r' hr]; exact hu_sh)
        · let u6 : K6.Position := (toK6 u'.1 hu, u'.2)
          have hsh_ur : K6.SameShadow u6 r6 := by
            rw [Polygon.SameShadow, ← hpt_other r' hr, ← hpt_other u' hu]; exact hu_sh
          rcases hdiag6.2.2.2 u6 hsh_ur with h1 | h2
          · left; exact Prod.ext (hinj u'.1 r'.1 hu hr (congrArg Prod.fst h1)) (congrArg (Prod.snd : K6.Position → _) h1)
          · right; exact Prod.ext (hinj u'.1 s'.1 hu hs (congrArg Prod.fst h2)) (congrArg (Prod.snd : K6.Position → _) h2)

set_option maxHeartbeats 800000 in
lemma push_crossing_across_vertex (K : Polygon) (hK : K.IsDiagram) (hn : 3 ≤ K.n)
    (e i : Fin K.n) (fwd : Bool) (mode : PushMode) (p q : K.Position)
    (hp : p.1 = e) (hq : q.1 = i) (hie : i ≠ e)
    (hie' : i ≠ (if fwd then finRotate K.n e else (finRotate K.n).symm e))
    (hsh : K.SameShadow p q)
    (hmode : if mode.isAbove then K.Over q p else K.Over p q) :
    ∃ (K' : Polygon) (hn' : K'.n = K.n + 5)
      (oldPos : {x : K'.Position // (x.1.cast hn').1 ≠ i.1 + 2 ∧ (x.1.cast hn').1 ≠ i.1 + 3} → K.Position)
      (p_next q_next : K'.Position),
      let e' := if fwd then finRotate K.n e else (finRotate K.n).symm e
      let proj : Fin K'.n → Fin K.n := fun j => projK 5 i (j.cast hn')
      let isNew : Fin K'.n → Prop := fun j => (j.cast hn').1 = i.1 + 2 ∨ (j.cast hn').1 = i.1 + 3
      PLEqv K K' ∧
      K'.IsDiagram ∧
      Function.Injective oldPos ∧
      (∀ x, (oldPos x).1 = proj x.1.1) ∧
      (∀ x, proj x.1.1 ≠ i → (oldPos x).2 = x.1.2) ∧
      (∀ x y, K'.SameShadow x.1 y.1 ↔ K.SameShadow (oldPos x) (oldPos y)) ∧
      (∀ x y, K'.Over x.1 y.1 ↔ K.Over (oldPos x) (oldPos y)) ∧
      (∀ x y, x ≠ y → K'.SameShadow x.1 y.1 →
        (oldPos x ≠ p ∨ oldPos y ≠ q) ∧ (oldPos x ≠ q ∨ oldPos y ≠ p)) ∧
      (∀ r' s' : K'.Position, r' ≠ s' → K'.SameShadow r' s' → ¬ (isNew r'.1 ∧ isNew s'.1)) ∧
      proj p_next.1 = e' ∧
      isNew q_next.1 ∧
      p_next ≠ q_next ∧
      K'.SameShadow p_next q_next ∧
      (if mode.isAbove then K'.Over q_next p_next else K'.Over p_next q_next) ∧
      (∀ r' s' : K'.Position, r' ≠ s' → K'.SameShadow r' s' → isNew s'.1 →
        proj r'.1 ≠ i ∧
        proj r'.1 ≠ e ∧
        (proj r'.1 = e' → r' = p_next ∧ s' = q_next) ∧
        (proj r'.1 ≠ e' →
          ∃ r_e r_f : K.Position, r_e.1 = e ∧ r_f.1 = proj r'.1 ∧ r_e ≠ r_f ∧ K.SameShadow r_e r_f ∧
            (if fwd then (p.2 : ℝ) < (r_e.2 : ℝ) else (r_e.2 : ℝ) < (p.2 : ℝ)) ∧
            (mode = .high → K'.Over s' r') ∧
            (mode ≠ .high → (K.Over r_e r_f → K'.Over s' r') ∧ (K.Over r_f r_e → K'.Over r' s')))) := by
  classical
  set P := K.point p
  set w := if fwd then K.vertex (finRotate K.n e) else K.vertex e
  set e' := if fwd then finRotate K.n e else (finRotate K.n).symm e
  set w' := if fwd then K.vertex (finRotate K.n e') else K.vertex e'
  set d₁ := w - P
  set d₂ := K.edge i
  have hpq : p ≠ q := fun h => hie (by rw [← hq, ← hp, h])
  have hp0 : 0 < (p.2 : ℝ) := (hK p q hpq hsh).1
  obtain ⟨δ, hδ, hgap⟩ := exists_crossing_gap_pos hK
  obtain ⟨M, hM⟩ := exists_max_z K
  let L_max : ℝ := 1 + |w 2 - P 2| + ∑ f : Fin K.n, |K.edge f 2|
  have hL_pos : 0 < L_max := by
    have hsum : 0 ≤ ∑ f : Fin K.n, |K.edge f 2| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    have hw : 0 ≤ |w 2 - P 2| := abs_nonneg _
    dsimp only [L_max]; linarith
  have hL_w_le : |w 2 - P 2| ≤ L_max := by
    have hsum : 0 ≤ ∑ f : Fin K.n, |K.edge f 2| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    dsimp only [L_max]; linarith
  have hL_f_le : ∀ f : Fin K.n, |K.edge f 2| ≤ L_max := fun f => by
    have hmem : |K.edge f 2| ≤ ∑ g : Fin K.n, |K.edge g 2| :=
      Finset.single_le_sum (f := fun g : Fin K.n => |K.edge g 2|) (fun _ _ => abs_nonneg _) (Finset.mem_univ f)
    have hw : 0 ≤ |w 2 - P 2| := abs_nonneg _
    dsimp only [L_max]; linarith
  let ρ : ℝ := δ / (4 * L_max)
  have hρ : 0 < ρ := div_pos hδ (by linarith)
  have hρL : L_max * ρ = δ / 4 := by dsimp only [ρ]; field_simp [ne_of_gt hL_pos]
  have hL_w : |w 2 - P 2| * ρ ≤ δ / 4 := by
    calc |w 2 - P 2| * ρ ≤ L_max * ρ := mul_le_mul_of_nonneg_right hL_w_le (le_of_lt hρ)
      _ = δ / 4 := hρL
  have hL_f : ∀ f : Fin K.n, |K.edge f 2| * ρ ≤ δ / 4 := fun f => by
    calc |K.edge f 2| * ρ ≤ L_max * ρ := mul_le_mul_of_nonneg_right (hL_f_le f) (le_of_lt hρ)
      _ = δ / 4 := hρL
  obtain ⟨hD, ε_max, η_max, hε_max, hη_max, hη_max_le, hbox_all⟩ :=
    exists_edge_eps_eta K hK hn e i fwd p q hp hq hie hsh ρ hρ hie'
  let ε : ℝ := min (ε_max / 2) (ρ / 2)
  have hε : 0 < ε := lt_min (half_pos hε_max) (half_pos hρ)
  have hε_lt : ε < ε_max := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε_max)
  have hερ : ε < ρ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hρ)
  let η_cap : ℝ := min η_max ρ
  have hη_cap : 0 < η_cap := lt_min hη_max hρ
  have hη_dummy := hbox_all ε (η_cap / 2) hε hε_lt (half_pos hη_cap)
    (lt_of_lt_of_le (half_lt_self hη_cap) (min_le_left _ _))
  obtain ⟨hlo_q, hhi_q, hiso_q⟩ := hη_dummy.1
  let z_p_target : ℝ := mode.zTarget M (P 2) δ
  let z_w_target : ℝ := mode.zTarget M (w 2) δ
  have hside : (K.point p 2 < K.point (i, ⟨(q.2 : ℝ) - ε, by linarith, by linarith⟩) 2 ∧
                K.point p 2 < K.point (i, ⟨(q.2 : ℝ) + ε, by linarith, by linarith⟩) 2 ∧
                K.point p 2 < z_p_target) ∨
               (K.point (i, ⟨(q.2 : ℝ) - ε, by linarith, by linarith⟩) 2 < K.point p 2 ∧
                K.point (i, ⟨(q.2 : ℝ) + ε, by linarith, by linarith⟩) 2 < K.point p 2 ∧
                z_p_target < K.point p 2) := by
    have hdiff_m : |K.point (i, ⟨(q.2 : ℝ) - ε, by linarith, by linarith⟩) 2 - K.point q 2| ≤ δ / 4 := by
      have h1 : K.point (i, ⟨(q.2 : ℝ) - ε, by linarith, by linarith⟩) 2 - K.point q 2 = -ε * K.edge i 2 := by
        rw [point_coord, point_coord, hq]; ring
      rw [h1, abs_mul, abs_neg, abs_of_pos hε, mul_comm]
      calc |K.edge i 2| * ε ≤ |K.edge i 2| * ρ := mul_le_mul_of_nonneg_left (le_of_lt hερ) (abs_nonneg _)
        _ ≤ δ / 4 := hL_f i
    have hdiff_p : |K.point (i, ⟨(q.2 : ℝ) + ε, by linarith, by linarith⟩) 2 - K.point q 2| ≤ δ / 4 := by
      have h1 : K.point (i, ⟨(q.2 : ℝ) + ε, by linarith, by linarith⟩) 2 - K.point q 2 = ε * K.edge i 2 := by
        rw [point_coord, point_coord, hq]; ring
      rw [h1, abs_mul, abs_of_pos hε, mul_comm]
      calc |K.edge i 2| * ε ≤ |K.edge i 2| * ρ := mul_le_mul_of_nonneg_left (le_of_lt hερ) (abs_nonneg _)
        _ ≤ δ / 4 := hL_f i
    have hm_bd := abs_le.mp hdiff_m
    have hp_bd := abs_le.mp hdiff_p
    have hgap_pq := hgap p q hpq hsh
    cases mode with
    | high =>
      left
      simp only [PushMode.isAbove, ↓reduceIte] at hmode
      have hlt : P 2 < K.point q 2 := hmode.2
      rw [abs_of_neg (by linarith)] at hgap_pq
      exact ⟨by linarith, by linarith, hM P ⟨p, rfl⟩⟩
    | close above =>
      cases above
      · right
        simp only [PushMode.isAbove, Bool.false_eq_true, ↓reduceIte] at hmode
        have hlt : K.point q 2 < P 2 := hmode.2
        rw [abs_of_pos (by linarith)] at hgap_pq
        exact ⟨by linarith, by linarith, by dsimp only [z_p_target, PushMode.zTarget]; linarith⟩
      · left
        simp only [PushMode.isAbove, ↓reduceIte] at hmode
        have hlt : P 2 < K.point q 2 := hmode.2
        rw [abs_of_neg (by linarith)] at hgap_pq
        exact ⟨by linarith, by linarith, by dsimp only [z_p_target, PushMode.zTarget]; linarith⟩
  obtain ⟨K6, hn6, eqv6, hple6, hK6, heqv6_fst, heqv6_xy, heqv6_over, hK6_other, _, _,
      hv6_2, hv6_3, _, _⟩ :=
    subdivide4_and_lift K hK hn e i p q hp hq hie ε z_p_target hε hlo_q hhi_q hiso_q hside
  let i_ac : Fin K6.n := (⟨i.1 + 2, by omega⟩ : Fin (K.n + 4)).cast hn6.symm
  have hrot_iac : finRotate K6.n i_ac = (⟨i.1 + 3, by omega⟩ : Fin (K.n + 4)).cast hn6.symm := by
    apply Fin.ext; rw [finRotate_val]; dsimp only [i_ac]; simp only [Fin.val_cast]
    rw [Nat.mod_eq_of_lt (by omega)]
  set a := K6.vertex i_ac
  set c := K6.vertex (finRotate K6.n i_ac)
  have ha_eq : a = setZ (K.point (i, ⟨(q.2 : ℝ) - ε, by linarith, by linarith⟩)) z_p_target := hv6_2
  have hc_eq : c = setZ (K.point (i, ⟨(q.2 : ℝ) + ε, by linarith, by linarith⟩)) z_p_target := by
    dsimp only [c]; rw [hrot_iac]; exact hv6_3
  have ha1 : c1 P d₁ d₂ a = 0 := by
    rw [ha_eq, (c1_c2_setZ P d₁ d₂ _ _).1]
    change c1 P d₁ d₂ (AffineMap.lineMap (K.vertex i) (K.vertex (finRotate K.n i)) _) = 0
    exact (coord_on_edge_i K fwd hq hsh hD _).1
  have ha2 : c2 P d₁ d₂ a = -ε := by
    rw [ha_eq, (c1_c2_setZ P d₁ d₂ _ _).2]
    change c2 P d₁ d₂ (AffineMap.lineMap (K.vertex i) (K.vertex (finRotate K.n i)) _) = -ε
    rw [(coord_on_edge_i K fwd hq hsh hD _).2]; ring
  have hc1 : c1 P d₁ d₂ c = 0 := by
    rw [hc_eq, (c1_c2_setZ P d₁ d₂ _ _).1]
    change c1 P d₁ d₂ (AffineMap.lineMap (K.vertex i) (K.vertex (finRotate K.n i)) _) = 0
    exact (coord_on_edge_i K fwd hq hsh hD _).1
  have hc2 : c2 P d₁ d₂ c = ε := by
    rw [hc_eq, (c1_c2_setZ P d₁ d₂ _ _).2]
    change c2 P d₁ d₂ (AffineMap.lineMap (K.vertex i) (K.vertex (finRotate K.n i)) _) = ε
    rw [(coord_on_edge_i K fwd hq hsh hD _).2]; ring
  have ha_z : a 2 = z_p_target := by rw [ha_eq]; simp [setZ, mk3]
  have hc_z : c 2 = z_p_target := by rw [hc_eq]; simp [setZ, mk3]
  obtain ⟨η, ⟨hη0, hη_cap_lt⟩, μ, hμ_mem, hreg_all⟩ :=
    choose_eta_mu_regular K6 hK6 P d₁ d₂ hD i_ac ε η_cap hε hη_cap ha1 ha2 hc1 hc2
  have hη_lt : η < η_max := lt_of_lt_of_le hη_cap_lt (min_le_left _ _)
  have hηρ : η < ρ := lt_of_lt_of_le hη_cap_lt (min_le_right _ _)
  have hη1 : η ≤ 1 := le_trans (le_of_lt hη_lt) hη_max_le
  have hμ : |μ| < η * ε / 2 := abs_lt.mpr hμ_mem
  obtain ⟨_, hnon, hcr, ⟨t_cap, ht0, ht1, htρ, hcap_lo, he'_out, he'_in⟩⟩ :=
    hbox_all ε η hε hε_lt hη0 hη_lt
  let b : Space := mk3 (P 0 + (1 + η) * d₁ 0 + μ * d₂ 0) (P 1 + (1 + η) * d₁ 1 + μ * d₂ 1) z_w_target
  have hb1 : c1 P d₁ d₂ b = 1 + η := c1_mk_coords P hD (1 + η) μ z_w_target
  have hb2 : c2 P d₁ d₂ b = μ := c2_mk_coords P hD (1 + η) μ z_w_target
  have hb_z : b 2 = z_w_target := by simp [b, mk3]
  obtain ⟨hR1, hR2a, hR2b, hR3, hR4⟩ := hreg_all z_w_target
  have hnc : ¬ Collinear ℝ ({a, b, c} : Set Space) := by
    apply not_collinear_of_planarDet
    rw [planarDet_coords P hD b a c a, ha1, ha2, hb1, hb2, hc1, hc2]
    have hval : (1 + η - 0) * (ε - -ε) - (μ - -ε) * (0 - 0) = 2 * (1 + η) * ε := by ring
    rw [hval]; exact mul_ne_zero hD (by positivity)
  have hK6_i_c1_zero : ∀ f : Fin K6.n, projK 4 i (f.cast hn6) = i → ∀ t ∈ Set.Icc (0 : ℝ) 1,
      c1 P d₁ d₂ (AffineMap.lineMap (K6.vertex f) (K6.vertex (finRotate K6.n f)) t) = 0 := by
    intro f hf t _
    have hv_zero : ∀ g : Fin K6.n, projK 4 i (g.cast hn6) = i → c1 P d₁ d₂ (K6.vertex g) = 0 := by
      intro g hg
      have hxy := heqv6_xy (g, ⟨0, by norm_num⟩)
      have hfst : (eqv6 (g, ⟨0, by norm_num⟩)).1 = i := by rw [heqv6_fst, hg]
      have hpt_g : K6.point (g, ⟨0, by norm_num⟩) = K6.vertex g := by simp [Polygon.point]
      rw [hpt_g] at hxy
      rw [(xy_eq_iff_coords P hD _ _).mp hxy |>.1]
      have hpt_k : K.point (eqv6 (g, ⟨0, by norm_num⟩)) =
          AffineMap.lineMap (K.vertex i) (K.vertex (finRotate K.n i)) ((eqv6 (g, ⟨0, by norm_num⟩)).2 : ℝ) := by
        rw [← hfst]; rfl
      rw [hpt_k]; exact (coord_on_edge_i K fwd hq hsh hD _).1
    have hf_rot : c1 P d₁ d₂ (K6.vertex (finRotate K6.n f)) = 0 := by
      by_cases hrot_i : projK 4 i ((finRotate K6.n f).cast hn6) = i
      · exact hv_zero _ hrot_i
      · have hrot_val : ((finRotate K6.n f).cast hn6).1 = ((f.cast hn6).1 + 1) % (K.n + 4) := by
          have hv := finRotate_val f
          simp only [Fin.val_cast]
          rw [hv]; congr 1
        have hf_bd : i.1 ≤ (f.cast hn6).1 ∧ (f.cast hn6).1 ≤ i.1 + 4 := by
          have := congrArg Fin.val hf; rw [projK_val] at this; split_ifs at this <;> omega
        have hf_last : (f.cast hn6).1 = i.1 + 4 := by
          have hne' := hrot_i; rw [Fin.ext_iff, projK_val, hrot_val] at hne'
          by_cases hwrap : (f.cast hn6).1 + 1 < K.n + 4
          · rw [Nat.mod_eq_of_lt hwrap] at hne'; split_ifs at hne' <;> omega
          · omega
        have hrot_eq : projK 4 i ((finRotate K6.n f).cast hn6) = finRotate K.n i := by
          apply Fin.ext; rw [projK_val, hrot_val, hf_last, finRotate_val]
          by_cases hwrap : i.1 + 1 < K.n
          · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hwrap]; split_ifs <;> omega
          · have hmod1 : (i.1 + 4 + 1) % (K.n + 4) = 0 := by rw [show i.1 + 4 + 1 = K.n + 4 by omega, Nat.mod_self]
            have hmod2 : (i.1 + 1) % K.n = 0 := by rw [show i.1 + 1 = K.n by omega, Nat.mod_self]
            rw [hmod1, hmod2]; split_ifs <;> omega
        have hv_end : K6.vertex (finRotate K6.n f) = K.vertex (finRotate K.n i) := by
          rw [(hK6_other (finRotate K6.n f) hrot_i).1, hrot_eq]
        rw [hv_end]
        have h1 := (coord_on_edge_i K fwd hq hsh hD 1).1
        rw [AffineMap.lineMap_apply_one] at h1; exact h1
    rw [c1_lineMap, hv_zero f hf, hf_rot]; ring
  have hinter : convexHull ℝ ({a, b, c} : Set Space) ∩ K6.carrier = segment ℝ a c := by
    apply Set.Subset.antisymm
    · intro x ⟨hx_hull, hx_car⟩
      obtain ⟨f6, hx_seg⟩ := (mem_carrier_iff_exists_segment K6 x).mp hx_car
      rw [segment_eq_image_lineMap] at hx_seg
      obtain ⟨t, ht, hxt⟩ := hx_seg
      by_cases hfi : projK 4 i (f6.cast hn6) = i
      · apply c1_zero_mem_segment_ac hη0 ha1 hc1 hb1 hx_hull
        rw [← hxt]; exact hK6_i_c1_zero f6 hfi t ht
      · exfalso
        have hseg := hK6_other f6 hfi
        have hx_eq : x = AffineMap.lineMap (K.vertex (projK 4 i (f6.cast hn6)))
            (K.vertex (finRotate K.n (projK 4 i (f6.cast hn6)))) t := by
          rw [← hxt, hseg.1, hseg.2.1]
        have hne_z := (tri_height_and_class fwd hp hp0 hD hε hη0 hη1 hμ hδ hηρ htρ
          hL_w hL_f hgap hM ha1 ha2 hc1 hc2 hb1 hb2 ha_z hc_z hb_z hnon hcr he'_out he'_in
          hx_hull hfi ht
          ⟨congrArg (fun v : Space => v 0) hx_eq, congrArg (fun v : Space => v 1) hx_eq⟩).1
        exact hne_z (congrArg (fun v : Space => v 2) hx_eq)
    · intro x hx
      refine ⟨?_, ?_⟩
      · exact convexHull_mono (s := ({a, c} : Set Space))
          (by intro y hy; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy ⊢; tauto)
          (by rwa [convexHull_pair])
      · rw [mem_carrier_iff_exists_segment]; exact ⟨i_ac, hx⟩
  obtain ⟨K', hn'_6, hstep, hv'⟩ := mkInsPoly K6 (by omega) i_ac b hnc hinter
  have hn' : K'.n = K.n + 5 := by omega
  have hple' : PLEqv K K' := Relation.EqvGen.trans _ K6 _ hple6 (Relation.EqvGen.rel _ _ hstep)
  obtain ⟨hK', hno_new_new_6, hnew_pos_6⟩ :=
    ins_tri_isDiagram hK6 hD hε hη0 hn'_6 hv' ha1 ha2 hc1 hc2 hb1 hb2 hR1 hR2a hR2b hR3 hR4
  let j_ab : Fin K'.n := (⟨i.1 + 2, by omega⟩ : Fin (K.n + 5)).cast hn'.symm
  let j_bc : Fin K'.n := (⟨i.1 + 3, by omega⟩ : Fin (K.n + 5)).cast hn'.symm
  have hrot_cast : ∀ j : Fin K'.n, (finRotate K'.n j).cast hn'_6 = finRotate (K6.n + 1) (j.cast hn'_6) := fun j => by
    apply Fin.ext; simp only [Fin.val_cast, finRotate_val, hn'_6]
  have hisNew_eq : ∀ j : Fin K'.n,
      ((j.cast hn').1 = i.1 + 2 ∨ (j.cast hn').1 = i.1 + 3) ↔
      ((j.cast hn'_6).1 = i_ac.1 ∨ (j.cast hn'_6).1 = i_ac.1 + 1) := fun j => by
    simp [i_ac]
  have hpt_ab : ∀ (r' : K'.Position), (r'.1.cast hn').1 = i.1 + 2 →
      K'.point r' = AffineMap.lineMap a b (r'.2 : ℝ) := by
    intro r' hr
    have h1 := insVertex_left K6 i_ac b (r'.1.cast hn'_6) (by simpa [i_ac] using hr)
    change AffineMap.lineMap (K'.vertex r'.1) (K'.vertex (finRotate K'.n r'.1)) (r'.2 : ℝ) = _
    rw [hv' r'.1, hv' (finRotate K'.n r'.1), hrot_cast, h1.1, h1.2]
  have hpt_bc : ∀ (r' : K'.Position), (r'.1.cast hn').1 = i.1 + 3 →
      K'.point r' = AffineMap.lineMap b c (r'.2 : ℝ) := by
    intro r' hr
    have h1 := insVertex_right K6 i_ac b (r'.1.cast hn'_6) (by simpa [i_ac] using hr)
    change AffineMap.lineMap (K'.vertex r'.1) (K'.vertex (finRotate K'.n r'.1)) (r'.2 : ℝ) = _
    rw [hv' r'.1, hv' (finRotate K'.n r'.1), hrot_cast, h1.1, h1.2]
  let isNew : Fin K'.n → Prop := fun j => (j.cast hn').1 = i.1 + 2 ∨ (j.cast hn').1 = i.1 + 3
  let toK6_edge : ∀ j : Fin K'.n, ¬ isNew j → Fin K6.n := fun j _ => oldEdge i_ac (j.cast hn'_6)
  have htoK6_ne_iac : ∀ j (hj : ¬ isNew j), toK6_edge j hj ≠ i_ac := fun j hj =>
    oldEdge_ne_of_ne (fun h => hj (Or.inl (by simpa [i_ac] using h)))
      (fun h => hj (Or.inr (by simpa [i_ac] using h)))
  have htoK6_other : ∀ j (hj : ¬ isNew j),
      K'.vertex j = K6.vertex (toK6_edge j hj) ∧
      K'.vertex (finRotate K'.n j) = K6.vertex (finRotate K6.n (toK6_edge j hj)) := by
    intro j hj
    rw [hv' j, hv' (finRotate K'.n j), hrot_cast]
    exact insVertex_other K6 i_ac b (j.cast hn'_6)
      (fun h => hj (Or.inl (by simpa [i_ac] using h)))
      (fun h => hj (Or.inr (by simpa [i_ac] using h)))
  have htoK6_pt : ∀ (r' : K'.Position) (hr' : ¬ isNew r'.1),
      K'.point r' = K6.point (toK6_edge r'.1 hr', r'.2) := by
    intro r' hr'; have h := htoK6_other r'.1 hr'
    change AffineMap.lineMap (K'.vertex r'.1) (K'.vertex (finRotate K'.n r'.1)) (r'.2 : ℝ) = _
    rw [h.1, h.2]; rfl
  have htoK6_inj : ∀ j₁ j₂ (h1 : ¬ isNew j₁) (h2 : ¬ isNew j₂),
      toK6_edge j₁ h1 = toK6_edge j₂ h2 → j₁ = j₂ := by
    intro j₁ j₂ h1 h2 heq
    have hlift := congrArg (liftEdge i_ac) heq
    rw [liftEdge_oldEdge (fun h => h1 (Or.inl (by simpa [i_ac] using h)))
          (fun h => h1 (Or.inr (by simpa [i_ac] using h))),
        liftEdge_oldEdge (fun h => h2 (Or.inl (by simpa [i_ac] using h)))
          (fun h => h2 (Or.inr (by simpa [i_ac] using h)))] at hlift
    exact Fin.ext (by simpa using congrArg Fin.val hlift)
  have hproj_comp : ∀ j (hj : ¬ isNew j),
      projK 4 i ((toK6_edge j hj).cast hn6) = projK 5 i (j.cast hn') := by
    intro j hj
    have h1 : (toK6_edge j hj).cast hn6 = oldEdge ⟨i.1 + 2, by omega⟩ (j.cast hn') := by
      apply Fin.ext; simp only [Fin.val_cast, toK6_edge, oldEdge_val, i_ac]
    rw [h1]; exact projK_comp_oldEdge 4 i 2 (by omega) (j.cast hn')
  let oldPos : {x : K'.Position // (x.1.cast hn').1 ≠ i.1 + 2 ∧ (x.1.cast hn').1 ≠ i.1 + 3} → K.Position :=
    fun x => eqv6 (toK6_edge x.1.1 (fun h => h.elim x.2.1 x.2.2), x.1.2)
  have holdPos_inj : Function.Injective oldPos := by
    intro x y hxy
    have h6 := eqv6.injective hxy
    exact Subtype.ext (Prod.ext (htoK6_inj x.1.1 y.1.1 (fun h => h.elim x.2.1 x.2.2) (fun h => h.elim y.2.1 y.2.2) (congrArg Prod.fst h6)) (congrArg (Prod.snd : K6.Position → _) h6))
  have holdPos_fst : ∀ x, (oldPos x).1 = projK 5 i (x.1.1.cast hn') := fun x => by
    dsimp only [oldPos]; rw [heqv6_fst]; exact hproj_comp x.1.1 (fun h => h.elim x.2.1 x.2.2)
  have holdPos_snd : ∀ x, projK 5 i (x.1.1.cast hn') ≠ i → (oldPos x).2 = x.1.2 := by
    intro x hne
    have hnot : ¬ isNew x.1.1 := fun h => h.elim x.2.1 x.2.2
    have hne4 : projK 4 i ((toK6_edge x.1.1 hnot).cast hn6) ≠ i := by rw [hproj_comp x.1.1 hnot]; exact hne
    dsimp only [oldPos]
    exact congrArg Prod.snd ((hK6_other _ hne4).2.2 x.1.2).1
  have holdPos_sh : ∀ x y, K'.SameShadow x.1 y.1 ↔ K.SameShadow (oldPos x) (oldPos y) := by
    intro x y
    have hx := htoK6_pt x.1 (fun h => h.elim x.2.1 x.2.2)
    have hy := htoK6_pt y.1 (fun h => h.elim y.2.1 y.2.2)
    have hxy1 := heqv6_xy (toK6_edge x.1.1 (fun h => h.elim x.2.1 x.2.2), x.1.2)
    have hxy2 := heqv6_xy (toK6_edge y.1.1 (fun h => h.elim y.2.1 y.2.2), y.1.2)
    simp only [Polygon.SameShadow, hx, hy, hxy1.1, hxy1.2, hxy2.1, hxy2.2]; rfl
  have holdPos_over : ∀ x y, K'.Over x.1 y.1 ↔ K.Over (oldPos x) (oldPos y) := by
    intro x y
    have hx := htoK6_pt x.1 (fun h => h.elim x.2.1 x.2.2)
    have hy := htoK6_pt y.1 (fun h => h.elim y.2.1 y.2.2)
    have h1 : K'.Over x.1 y.1 ↔ K6.Over (toK6_edge x.1.1 (fun h => h.elim x.2.1 x.2.2), x.1.2)
        (toK6_edge y.1.1 (fun h => h.elim y.2.1 y.2.2), y.1.2) := by
      simp only [Polygon.Over, Polygon.SameShadow, hx, hy]
    exact h1.trans (heqv6_over _ _)
  have heqv6_mid : eqv6 (i_ac, ⟨1 / 2, by norm_num⟩) = q := by
    have hmid_xy : K6.point (i_ac, ⟨1 / 2, by norm_num⟩) 0 = K.point q 0 ∧
        K6.point (i_ac, ⟨1 / 2, by norm_num⟩) 1 = K.point q 1 := by
      change AffineMap.lineMap a c (1 / 2 : ℝ) 0 = K.point q 0 ∧
        AffineMap.lineMap a c (1 / 2 : ℝ) 1 = K.point q 1
      have ha0 : a 0 = K.vertex i 0 + ((q.2 : ℝ) - ε) * K.edge i 0 := by rw [ha_eq]; simp [setZ, mk3, point_coord]
      have ha1' : a 1 = K.vertex i 1 + ((q.2 : ℝ) - ε) * K.edge i 1 := by rw [ha_eq]; simp [setZ, mk3, point_coord]
      have hc0 : c 0 = K.vertex i 0 + ((q.2 : ℝ) + ε) * K.edge i 0 := by rw [hc_eq]; simp [setZ, mk3, point_coord]
      have hc1' : c 1 = K.vertex i 1 + ((q.2 : ℝ) + ε) * K.edge i 1 := by rw [hc_eq]; simp [setZ, mk3, point_coord]
      constructor <;> (simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, point_coord, hq]; linarith)
    have hsh_q : K.SameShadow (eqv6 (i_ac, ⟨1 / 2, by norm_num⟩)) q := by
      have hxy := heqv6_xy (i_ac, ⟨1 / 2, by norm_num⟩)
      exact ⟨hxy.1.symm.trans hmid_xy.1, hxy.2.symm.trans hmid_xy.2⟩
    have hfst_q : (eqv6 (i_ac, ⟨1 / 2, by norm_num⟩)).1 = i := by
      rw [heqv6_fst]; apply Fin.ext; rw [projK_val]; simp [i_ac]
    by_contra hne
    have hdet := (hK _ q hne hsh_q).2.2.1
    rw [hfst_q, hq] at hdet
    exact hdet (by unfold planarDet; ring)
  have holdPos_ne_q : ∀ x, oldPos x ≠ q := fun x hq' => by
    rw [← heqv6_mid] at hq'
    exact htoK6_ne_iac x.1.1 (fun h => h.elim x.2.1 x.2.2) (congrArg Prod.fst (eqv6.injective hq'))
  have holdPos_not_pq : ∀ x y, x ≠ y → K'.SameShadow x.1 y.1 →
      (oldPos x ≠ p ∨ oldPos y ≠ q) ∧ (oldPos x ≠ q ∨ oldPos y ≠ p) :=
    fun x y _ _ => ⟨Or.inr (holdPos_ne_q y), Or.inl (holdPos_ne_q x)⟩
  have hno_new_new : ∀ r' s' : K'.Position, r' ≠ s' → K'.SameShadow r' s' →
      ¬ (isNew r'.1 ∧ isNew s'.1) := fun r' s' hne hsh' ⟨hr, hs⟩ =>
    hno_new_new_6 r' s' hne hsh' ⟨(hisNew_eq r'.1).mp hr, (hisNew_eq s'.1).mp hs⟩
  -- Exit crossing (p_next, q_next) on e'
  have hw1 : c1 P d₁ d₂ w = 1 := by unfold c1; change planarDet d₁ d₂ / planarDet d₁ d₂ = 1; exact div_self hD
  have hw2 : c2 P d₁ d₂ w = 0 := by
    unfold c2; change planarDet d₁ d₁ / planarDet d₁ d₂ = 0
    have h0 : planarDet d₁ d₁ = 0 := by unfold planarDet; ring
    rw [h0, zero_div]
  let e'_K6 : Fin K6.n := (liftK 4 i e').cast hn6.symm
  have he'_K6_proj : projK 4 i (e'_K6.cast hn6) = e' := by
    have h1 : e'_K6.cast hn6 = liftK 4 i e' := by apply Fin.ext; simp [e'_K6]
    rw [h1]; exact projK_liftK 4 i e'
  have hb_off_e' : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ¬ (c1 P d₁ d₂ (AffineMap.lineMap w w' t) = 1 + η ∧ c2 P d₁ d₂ (AffineMap.lineMap w w' t) = μ) := by
    intro t ht ⟨h1, h2⟩
    have hseg := hK6_other e'_K6 (by rw [he'_K6_proj]; exact hie'.symm)
    rw [he'_K6_proj] at hseg
    have hpt : AffineMap.lineMap w w' t =
        AffineMap.lineMap (K6.vertex e'_K6) (K6.vertex (finRotate K6.n e'_K6)) (if fwd then t else 1 - t) := by
      rw [hseg.1, hseg.2.1, e_prime_lineMap_eq K fwd]; dsimp only [w, w', e']
      cases fwd
      · simp only [Bool.false_eq_true, ↓reduceIte, sub_sub_cancel]
      · simp only [↓reduceIte]
    rw [hpt] at h1 h2
    have ht'_icc : (if fwd then t else 1 - t) ∈ Set.Icc (0 : ℝ) 1 := by
      cases fwd <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
      · exact ht
    exact hR1 e'_K6 _ ht'_icc ⟨h1, h2⟩
  obtain ⟨t_star, isLeft, s_star, ht_star, hs_star, hmatch_star, huniq_ab, huniq_bc⟩ :=
    unique_exit_adj_edge hε hη0 hη1 hμ ht0 ht1 ha1 ha2 hc1 hc2 hb1 hb2 hw1 hw2 hcap_lo he'_out hb_off_e'
  let e'_K' : Fin K'.n := (liftK 5 i e').cast hn'.symm
  have he'_K'_proj : projK 5 i (e'_K'.cast hn') = e' := by
    have h1 : e'_K'.cast hn' = liftK 5 i e' := by apply Fin.ext; simp [e'_K']
    rw [h1]; exact projK_liftK 5 i e'
  have he'_not_new : ¬ isNew e'_K' := by
    intro hnew
    have hpi : projK 5 i (e'_K'.cast hn') = i := by
      apply Fin.ext; rw [projK_val]; rcases hnew with h | h <;> (split_ifs <;> omega)
    exact hie'.symm (he'_K'_proj.symm.trans hpi)
  have he'_K'_pt : ∀ s : Set.Ico (0 : ℝ) 1,
      K'.point (e'_K', s) = AffineMap.lineMap (K.vertex e') (K.vertex (finRotate K.n e')) (s : ℝ) := by
    intro s
    rw [htoK6_pt (e'_K', s) he'_not_new]
    have hproj4 : projK 4 i ((toK6_edge e'_K' he'_not_new).cast hn6) = e' := by rw [hproj_comp e'_K' he'_not_new, he'_K'_proj]
    have hseg := hK6_other (toK6_edge e'_K' he'_not_new) (by rw [hproj4]; exact hie'.symm)
    rw [hproj4] at hseg; exact (hseg.2.2 s).2
  let t_next : ℝ := if fwd then t_star else 1 - t_star
  have ht_next_mem : t_next ∈ Set.Ico (0 : ℝ) 1 := by
    cases fwd <;> simp only [t_next, Bool.false_eq_true, ↓reduceIte]
    · exact ⟨by linarith [ht_star.2, ht1], by linarith [ht_star.1]⟩
    · exact ⟨le_of_lt ht_star.1, lt_trans ht_star.2 ht1⟩
  let p_next : K'.Position := (e'_K', ⟨t_next, ht_next_mem⟩)
  let q_next : K'.Position := (if isLeft then j_ab else j_bc, ⟨s_star, le_of_lt hs_star.1, hs_star.2⟩)
  have hq_next_new : isNew q_next.1 := by cases isLeft <;> simp [q_next, isNew, j_ab, j_bc]
  have hp_next_ne : p_next ≠ q_next := fun h => he'_not_new (by have h1 : e'_K' = q_next.1 := congrArg Prod.fst h; rw [h1]; exact hq_next_new)
  have hpt_p_next : K'.point p_next = AffineMap.lineMap w w' t_star := by
    dsimp only [p_next]; rw [he'_K'_pt, e_prime_lineMap_eq K fwd]
    dsimp only [w, w', e', t_next]
    cases fwd
    · simp only [Bool.false_eq_true, ↓reduceIte, sub_sub_cancel]
    · simp only [↓reduceIte]
  have hpt_q_next : K'.point q_next =
      if isLeft then AffineMap.lineMap a b s_star else AffineMap.lineMap b c s_star := by
    cases isLeft
    · simp only [q_next, Bool.false_eq_true, ↓reduceIte]; exact hpt_bc _ (by simp [j_bc])
    · simp only [q_next, ↓reduceIte]; exact hpt_ab _ (by simp [j_ab])
  have hsh_next : K'.SameShadow p_next q_next := by
    rw [Polygon.SameShadow, xy_eq_iff_coords P hD, hpt_p_next, hpt_q_next]; exact hmatch_star
  have hnew_class : ∀ r' s' : K'.Position, r' ≠ s' → K'.SameShadow r' s' → isNew s'.1 →
      projK 5 i (r'.1.cast hn') ≠ i ∧
      projK 5 i (r'.1.cast hn') ≠ e ∧
      (projK 5 i (r'.1.cast hn') = e' → r' = p_next ∧ s' = q_next) ∧
      (projK 5 i (r'.1.cast hn') ≠ e' →
        ∃ r_e r_f : K.Position, r_e.1 = e ∧ r_f.1 = projK 5 i (r'.1.cast hn') ∧ r_e ≠ r_f ∧
          K.SameShadow r_e r_f ∧
          (if fwd then (p.2 : ℝ) < (r_e.2 : ℝ) else (r_e.2 : ℝ) < (p.2 : ℝ)) ∧
          (mode = .high → K'.Over s' r') ∧
          (mode ≠ .high → (K.Over r_e r_f → K'.Over s' r') ∧ (K.Over r_f r_e → K'.Over r' s'))) := by
    intro r' s' hne hsh' hs
    have hr_not : ¬ isNew r'.1 := fun hr => hno_new_new r' s' hne hsh' ⟨hr, hs⟩
    have hs_pos : 0 < (s'.2 : ℝ) := hnew_pos_6 s' r' hne.symm (sameShadow_symm hsh') ((hisNew_eq s'.1).mp hs)
    have hs_hull : K'.point s' ∈ convexHull ℝ ({a, b, c} : Set Space) := by
      rcases hs with hs | hs
      · rw [hpt_ab s' hs]; exact lineMap_mem_convexHull_ab s'.2.2.1 (le_of_lt s'.2.2.2)
      · rw [hpt_bc s' hs]; exact lineMap_mem_convexHull_bc s'.2.2.1 (le_of_lt s'.2.2.2)
    have hs_c1_pos : 0 < c1 P d₁ d₂ (K'.point s') := by
      have h1η : 0 < 1 + η := by linarith
      rcases hs with hs | hs
      · rw [hpt_ab s' hs, c1_lineMap, ha1, hb1, mul_zero, zero_add]
        exact mul_pos hs_pos h1η
      · rw [hpt_bc s' hs, c1_lineMap, hb1, hc1, mul_zero, add_zero]
        exact mul_pos (by linarith [s'.2.2.2]) h1η
    have hnot_i : projK 5 i (r'.1.cast hn') ≠ i := by
      intro hri
      have hr4 : projK 4 i ((toK6_edge r'.1 hr_not).cast hn6) = i := by rw [hproj_comp r'.1 hr_not, hri]
      have hc1_r : c1 P d₁ d₂ (K'.point r') = 0 := by
        rw [htoK6_pt r' hr_not]
        exact hK6_i_c1_zero _ hr4 (r'.2 : ℝ) ⟨r'.2.2.1, le_of_lt r'.2.2.2⟩
      have hc_eq := ((xy_eq_iff_coords P hD _ _).mp hsh').1
      linarith
    have hpt_r_K : K'.point r' = AffineMap.lineMap (K.vertex (projK 5 i (r'.1.cast hn')))
        (K.vertex (finRotate K.n (projK 5 i (r'.1.cast hn')))) (r'.2 : ℝ) := by
      rw [htoK6_pt r' hr_not]
      have hr4 : projK 4 i ((toK6_edge r'.1 hr_not).cast hn6) = projK 5 i (r'.1.cast hn') :=
        hproj_comp r'.1 hr_not
      have hseg := hK6_other (toK6_edge r'.1 hr_not) (by rw [hr4]; exact hnot_i)
      rw [hr4] at hseg; exact (hseg.2.2 r'.2).2
    have hnot_e : projK 5 i (r'.1.cast hn') ≠ e := by
      intro hre
      rw [hre] at hpt_r_K
      have hse_ne : (if fwd then 1 - (p.2 : ℝ) else -(p.2 : ℝ)) ≠ 0 := by
        cases fwd
        · simp only [Bool.false_eq_true, ↓reduceIte]; linarith
        · simp only [↓reduceIte]; linarith [p.2.2.2]
      have hc2_r : c2 P d₁ d₂ (K'.point r') = 0 := by
        rw [hpt_r_K]; exact (coord_on_edge_e K fwd hp hse_ne hD (r'.2 : ℝ)).2
      have hc1_r : c1 P d₁ d₂ (K'.point r') ≤ 1 := by
        rw [hpt_r_K]; exact e_c1_le_one K fwd hp hp0 hD ⟨r'.2.2.1, le_of_lt r'.2.2.2⟩
      have hc_eq := (xy_eq_iff_coords P hD (K'.point r') (K'.point s')).mp hsh'
      have hmiss := new_edges_miss_c2_zero_le_one hε hμ ha1 ha2 hb1 hb2 hc1 hc2
      rcases hs with hs | hs
      · have hgt := hmiss.1 (s'.2 : ℝ) s'.2.2 (by rw [← hpt_ab s' hs, ← hc_eq.2, hc2_r])
        rw [← hpt_ab s' hs, ← hc_eq.1] at hgt; linarith
      · have hgt := hmiss.2 (s'.2 : ℝ) s'.2.2 (by rw [← hpt_bc s' hs, ← hc_eq.2, hc2_r])
        rw [← hpt_bc s' hs, ← hc_eq.1] at hgt; linarith
    refine ⟨hnot_i, hnot_e, ?_, ?_⟩
    · intro hre'
      have hr_fst : r'.1 = e'_K' := by
        apply Fin.ext
        have h1 := liftK_projK 5 (i := i) (show projK 5 i (r'.1.cast hn') ≠ i from hnot_i)
        rw [hre'] at h1; simpa [e'_K'] using congrArg Fin.val h1.symm
      rw [hre', e_prime_lineMap_eq K fwd] at hpt_r_K
      have ht'_icc : (if fwd then (r'.2 : ℝ) else 1 - (r'.2 : ℝ)) ∈ Set.Icc (0 : ℝ) 1 := by
        cases fwd <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · exact ⟨by linarith [r'.2.2.2], by linarith [r'.2.2.1]⟩
        · exact ⟨r'.2.2.1, le_of_lt r'.2.2.2⟩
      have hc_eq := (xy_eq_iff_coords P hD (K'.point r') (K'.point s')).mp hsh'
      rw [hpt_r_K] at hc_eq
      rcases hs with hs | hs
      · rw [hpt_ab s' hs] at hc_eq
        obtain ⟨hleft, ht_eq, hs_eq'⟩ := huniq_ab _ ht'_icc (s'.2 : ℝ) s'.2.2 hc_eq.1 hc_eq.2
        have hr_snd : (r'.2 : ℝ) = t_next := by
          cases fwd <;> simp only [Bool.false_eq_true, ↓reduceIte, t_next] at ht_eq ⊢ <;> linarith
        refine ⟨Prod.ext hr_fst (Subtype.ext hr_snd), Prod.ext ?_ (Subtype.ext hs_eq')⟩
        apply Fin.ext; simp [q_next, hleft, j_ab]; simpa using hs
      · rw [hpt_bc s' hs] at hc_eq
        obtain ⟨hleft, ht_eq, hs_eq'⟩ := huniq_bc _ ht'_icc (s'.2 : ℝ) s'.2.2 hc_eq.1 hc_eq.2
        have hr_snd : (r'.2 : ℝ) = t_next := by
          cases fwd <;> simp only [Bool.false_eq_true, ↓reduceIte, t_next] at ht_eq ⊢ <;> linarith
        refine ⟨Prod.ext hr_fst (Subtype.ext hr_snd), Prod.ext ?_ (Subtype.ext hs_eq')⟩
        apply Fin.ext; simp [q_next, hleft, j_bc]; simpa using hs
    · intro hne_e'
      have htri_cls := (tri_height_and_class fwd hp hp0 hD hε hη0 hη1 hμ hδ hηρ htρ
        hL_w hL_f hgap hM ha1 ha2 hc1 hc2 hb1 hb2 ha_z hc_z hb_z hnon hcr he'_out he'_in
        hs_hull hnot_i ⟨r'.2.2.1, le_of_lt r'.2.2.2⟩
        (by rw [← hpt_r_K]; exact sameShadow_symm hsh')).2.2 hnot_e hne_e'
      obtain ⟨r_e, r_f, hre, hrf, hne_r, hsh_r, hord_r, hhi_r, hcl_r⟩ := htri_cls
      refine ⟨r_e, r_f, hre, hrf, hne_r, hsh_r, hord_r,
        fun hm => ⟨sameShadow_symm hsh', by rw [← hpt_r_K] at hhi_r; exact hhi_r hm⟩,
        fun hm => ⟨fun h1 => ⟨sameShadow_symm hsh', by rw [← hpt_r_K] at hcl_r; exact (hcl_r hm).1 h1⟩,
                   fun h2 => ⟨hsh', by rw [← hpt_r_K] at hcl_r; exact (hcl_r hm).2 h2⟩⟩⟩
  have hnext_sign : if mode.isAbove then K'.Over q_next p_next else K'.Over p_next q_next := by
    have hq_hull : K'.point q_next ∈ convexHull ℝ ({a, b, c} : Set Space) := by
      rw [hpt_q_next]; cases isLeft
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact lineMap_mem_convexHull_bc (le_of_lt hs_star.1) (le_of_lt hs_star.2)
      · simp only [↓reduceIte]
        exact lineMap_mem_convexHull_ab (le_of_lt hs_star.1) (le_of_lt hs_star.2)
    have hp_eq := he'_K'_pt ⟨t_next, ht_next_mem⟩
    have hsign := (tri_height_and_class fwd hp hp0 hD hε hη0 hη1 hμ hδ hηρ htρ
      hL_w hL_f hgap hM ha1 ha2 hc1 hc2 hb1 hb2 ha_z hc_z hb_z hnon hcr he'_out he'_in
      hq_hull hie'.symm ⟨ht_next_mem.1, le_of_lt ht_next_mem.2⟩
      (by rw [← hp_eq]; exact sameShadow_symm hsh_next)).2.1 (Or.inr rfl)
    rw [← hp_eq] at hsign
    by_cases hab : mode.isAbove = true
    · rw [if_pos hab] at hsign ⊢; exact ⟨sameShadow_symm hsh_next, hsign⟩
    · rw [if_neg hab] at hsign ⊢; exact ⟨hsh_next, hsign⟩
  exact ⟨K', hn', oldPos, p_next, q_next, hple', hK', holdPos_inj, holdPos_fst, holdPos_snd,
    holdPos_sh, holdPos_over, holdPos_not_pq, hno_new_new, he'_K'_proj, hq_next_new,
    hp_next_ne, hsh_next, hnext_sign, hnew_class⟩




private lemma finRotate_symm_val {n : ℕ} (j : Fin n) :
    (((finRotate n).symm j : Fin n) : ℕ) = if j.1 = 0 then n - 1 else j.1 - 1 := by
  have h := congrArg Fin.val ((finRotate n).apply_symm_apply j)
  rw [finRotate_val] at h
  have hlt := ((finRotate n).symm j).2
  by_cases hj : j.1 = 0
  · rw [if_pos hj]; rw [hj] at h
    by_cases h1 : ((finRotate n).symm j).1 + 1 < n
    · rw [Nat.mod_eq_of_lt h1] at h; omega
    · omega
  · rw [if_neg hj]
    by_cases h1 : ((finRotate n).symm j).1 + 1 < n
    · rw [Nat.mod_eq_of_lt h1] at h; omega
    · have : (((finRotate n).symm j).1 + 1) % n = 0 := by
        rw [show ((finRotate n).symm j).1 + 1 = n by omega, Nat.mod_self]
      omega

private lemma three_le_of_surj {n : ℕ} {seg : Fin n → Fin 3}
    (hmono : Monotone seg) (hsurj : Function.Surjective seg) : 3 ≤ n := by
  obtain ⟨j0, hj0⟩ := hsurj 0
  obtain ⟨j1, hj1⟩ := hsurj 1
  obtain ⟨j2, hj2⟩ := hsurj 2
  have h01 : j0.1 < j1.1 := by
    by_contra h; push Not at h
    have := hmono (show j1 ≤ j0 from h); rw [hj0, hj1] at this; exact absurd this (by decide)
  have h12 : j1.1 < j2.1 := by
    by_contra h; push Not at h
    have := hmono (show j2 ≤ j1 from h); rw [hj1, hj2] at this; exact absurd this (by decide)
  omega

private lemma seg_lt_imp_val_lt {n : ℕ} {seg : Fin n → Fin 3} (hmono : Monotone seg)
    {a b : Fin n} (h : seg a < seg b) : a.1 < b.1 := by
  by_contra hge; push Not at hge
  exact not_lt.mpr (hmono (show b ≤ a from hge)) h

private lemma seg_zero_eq_zero {n : ℕ} {seg : Fin n → Fin 3}
    (hmono : Monotone seg) (hsurj : Function.Surjective seg) (hn : 0 < n) :
    seg ⟨0, hn⟩ = 0 := by
  obtain ⟨j0, hj0⟩ := hsurj 0
  have hle : seg ⟨0, hn⟩ ≤ seg j0 := hmono (show (⟨0, hn⟩ : Fin n) ≤ j0 from Nat.zero_le _)
  rw [hj0] at hle; exact le_antisymm hle (Fin.zero_le _)

private lemma seg_last_eq_two {n : ℕ} {seg : Fin n → Fin 3}
    (hmono : Monotone seg) (hsurj : Function.Surjective seg) (hn : 0 < n) :
    seg ⟨n - 1, by omega⟩ = 2 := by
  obtain ⟨j2, hj2⟩ := hsurj 2
  have hle : seg j2 ≤ seg ⟨n - 1, by omega⟩ := hmono (show j2.1 ≤ n - 1 by omega)
  rw [hj2] at hle
  apply Fin.ext; have := (seg ⟨n - 1, by omega⟩).2; change 2 ≤ (seg ⟨n - 1, by omega⟩).1 at hle; omega

private lemma exists_first_seg2 {n : ℕ} {seg : Fin n → Fin 3}
    (hmono : Monotone seg) (hsurj : Function.Surjective seg) :
    ∃ e2 : Fin n, seg e2 = 2 ∧ (∀ j : Fin n, seg j = 2 ↔ e2 ≤ j) := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter (fun j => seg j = 2)
  have hne : S.Nonempty := by
    obtain ⟨j2, hj2⟩ := hsurj 2; exact ⟨j2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj2⟩⟩
  let e2 := S.min' hne
  have he2_mem : seg e2 = 2 := (Finset.mem_filter.mp (Finset.min'_mem S hne)).2
  refine ⟨e2, he2_mem, fun j => ⟨fun hj => Finset.min'_le S j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩),
    fun hle => ?_⟩⟩
  have h1 := hmono hle; rw [he2_mem] at h1
  apply Fin.ext; have := (seg j).2; change 2 ≤ (seg j).1 at h1; omega

private lemma unique_partner {K : Polygon} (hK : K.IsDiagram) {p q r : K.Position}
    (hpq : p ≠ q) (hsh_pq : K.SameShadow p q) (hrp : r ≠ p) (hsh_rp : K.SameShadow r p) :
    r = q :=
  ((hK p q hpq hsh_pq).2.2.2 r hsh_rp).resolve_left hrp

private lemma projK_eq_val_of_lt {m n : ℕ} {i : Fin n} {j : Fin (n + m)}
    (h : (projK m i j).1 < i.1) : j.1 = (projK m i j).1 := by
  rw [projK_val] at h ⊢; split_ifs at h ⊢ <;> omega

private lemma projK_eq_val_of_gt {m n : ℕ} {i : Fin n} {j : Fin (n + m)}
    (h : i.1 < (projK m i j).1) : j.1 = (projK m i j).1 + m := by
  rw [projK_val] at h ⊢; split_ifs at h ⊢ <;> omega

private lemma val_le_projK_add {m n : ℕ} (i : Fin n) (j : Fin (n + m)) :
    j.1 ≤ (projK m i j).1 + m := by
  rw [projK_val]; split_ifs <;> omega

private lemma over_not_over {K : Polygon} {p q : K.Position} (h : K.Over p q) : ¬ K.Over q p :=
  fun h2 => lt_asymm h.2 h2.2

private lemma over_ne {K : Polygon} {p q : K.Position} (h : K.Over p q) : p ≠ q :=
  fun heq => lt_irrefl _ (by rw [heq] at h; exact h.2)

/-! ### Step 1: Lift all bad (A_0, A_1) crossings backwards off A_0 -/

structure Step1Inv (k : ℕ) (K : Polygon) (seg : Fin K.n → Fin 3) (blk : Fin K.n → Fin (k + 2)) : Prop where
  hdiag : K.IsDiagram
  hmono : Monotone seg
  hsurj : Function.Surjective seg
  hblk_mono : Monotone blk
  hA0_simple : ∀ p q : K.Position, p ≠ q → seg p.1 = 0 → seg q.1 = 0 → ¬ K.SameShadow p q
  hA2_simple : ∀ p q : K.Position, p ≠ q → seg p.1 = 2 → seg q.1 = 2 → ¬ K.SameShadow p q
  h12 : ∀ p q : K.Position, seg p.1 = 1 → seg q.1 = 2 → K.SameShadow p q → K.Over p q
  h20 : ∀ p q : K.Position, seg p.1 = 2 → seg q.1 = 0 → K.SameShadow p q → K.Over p q
  h01_sign : ∀ p q : K.Position, seg p.1 = 0 → seg q.1 = 1 → K.SameShadow p q →
    if (k + 1 - (blk q.1).1) % 2 = 0 then K.Over p q else K.Over q p
  hA1_self : ∀ p q : K.Position, p ≠ q → seg p.1 = 1 → seg q.1 = 1 → K.Over p q →
    (k + 1 - (blk p.1).1) % 2 ≠ 0 ∧ (k + 1 - (blk q.1).1) % 2 = 0

private noncomputable def badSet (K : Polygon) (hK : K.IsDiagram) (seg : Fin K.n → Fin 3) :
    Finset K.Position :=
  letI := Classical.propDecidable
  (crossing_positions_finite hK).toFinset.filter (fun p =>
    seg p.1 = 0 ∧ ∃ q : K.Position, seg q.1 = 1 ∧ K.Over q p)

private lemma mem_badSet {K : Polygon} {hK : K.IsDiagram} {seg : Fin K.n → Fin 3} {p : K.Position} :
    p ∈ badSet K hK seg ↔ seg p.1 = 0 ∧ ∃ q : K.Position, seg q.1 = 1 ∧ K.Over q p := by
  classical
  simp only [badSet, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, and_iff_right_iff_imp]
  rintro ⟨_, q, _, hov⟩
  exact ⟨q, over_ne hov, sameShadow_symm hov.1⟩

private lemma step1_hop_one {k : ℕ} {K : Polygon} {seg : Fin K.n → Fin 3} {blk : Fin K.n → Fin (k + 2)}
    (inv : Step1Inv k K seg blk) (p_cur q_cur : K.Position)
    (hp_seg : seg p_cur.1 = 0) (hq_seg : seg q_cur.1 = 1) (hov : K.Over q_cur p_cur)
    (hmin : ∀ r ∈ badSet K inv.hdiag seg, posVal K p_cur ≤ posVal K r) :
    ∃ (K' : Polygon) (seg' : Fin K'.n → Fin 3) (blk' : Fin K'.n → Fin (k + 2))
      (inv' : Step1Inv k K' seg' blk'),
      PLEqv K K' ∧
      ((p_cur.1.1 = 0 ∧ (badSet K' inv'.hdiag seg').card < (badSet K inv.hdiag seg).card) ∨
       (0 < p_cur.1.1 ∧ (badSet K' inv'.hdiag seg').card ≤ (badSet K inv.hdiag seg).card ∧
        ∃ p_next q_next : K'.Position,
          p_next.1.1 = p_cur.1.1 - 1 ∧ seg' p_next.1 = 0 ∧ seg' q_next.1 = 1 ∧
          K'.Over q_next p_next ∧
          ∀ r' ∈ badSet K' inv'.hdiag seg', posVal K' p_next ≤ posVal K' r')) := by
  classical
  have hn3 : 3 ≤ K.n := three_le_of_surj inv.hmono inv.hsurj
  set e := p_cur.1
  set i := q_cur.1
  set e' := (finRotate K.n).symm e
  have hei_lt : e.1 < i.1 := seg_lt_imp_val_lt inv.hmono (by rw [hp_seg, hq_seg]; decide)
  have hie : i ≠ e := fun h => by omega
  have he'_seg : if e.1 = 0 then seg e' = 2 else seg e' = 0 ∧ e'.1 = e.1 - 1 := by
    have hv := finRotate_symm_val e
    by_cases h0 : e.1 = 0
    · rw [if_pos h0] at hv ⊢
      have he'_eq : e' = ⟨K.n - 1, by omega⟩ := Fin.ext hv
      rw [he'_eq]; exact seg_last_eq_two inv.hmono inv.hsurj (by omega)
    · rw [if_neg h0] at hv ⊢
      refine ⟨?_, hv⟩
      have hle : seg e' ≤ seg e := inv.hmono (show e'.1 ≤ e.1 by omega)
      rw [hp_seg] at hle; exact le_antisymm hle (Fin.zero_le _)
  have hie' : i ≠ e' := by
    intro h; rw [← h] at he'_seg
    by_cases h0 : e.1 = 0
    · rw [if_pos h0] at he'_seg; rw [hq_seg] at he'_seg; exact absurd he'_seg (by decide)
    · rw [if_neg h0] at he'_seg; rw [hq_seg] at he'_seg; exact absurd he'_seg.1 (by decide)
  have hbad_i : (k + 1 - (blk i).1) % 2 ≠ 0 := by
    intro h0
    have hs := inv.h01_sign p_cur q_cur hp_seg hq_seg (sameShadow_symm hov.1)
    rw [if_pos h0] at hs; exact over_not_over hov hs
  obtain ⟨K', hn', oldPos, p_next, q_next, hple', hK', holdPos_inj, holdPos_fst, _,
      holdPos_sh, holdPos_over, holdPos_not_pq, hno_nn, hp_next_proj, hq_next_new,
      hp_next_ne, hsh_next, hnext_ov, hnew_cls⟩ :=
    push_crossing_across_vertex K inv.hdiag hn3 e i false .high p_cur q_cur rfl rfl hie hie'
      (sameShadow_symm hov.1) (by simpa [PushMode.isAbove] using hov)
  let NonNew := {x : K'.Position // (x.1.cast hn').1 ≠ i.1 + 2 ∧ (x.1.cast hn').1 ≠ i.1 + 3}
  let proj : Fin K'.n → Fin K.n := fun j => projK 5 i (j.cast hn')
  let isNew : Fin K'.n → Prop := fun j => (j.cast hn').1 = i.1 + 2 ∨ (j.cast hn').1 = i.1 + 3
  let seg' : Fin K'.n → Fin 3 := fun j => seg (proj j)
  let blk' : Fin K'.n → Fin (k + 2) := fun j => blk (proj j)
  have hp_next_proj' : proj p_next.1 = e' := hp_next_proj
  have hproj_new : ∀ j : Fin K'.n, isNew j → proj j = i := fun j hj => by
    apply Fin.ext; dsimp only [proj]; rw [projK_val]
    rcases hj with h | h <;> (split_ifs <;> omega)
  have hseg_new : ∀ j : Fin K'.n, isNew j → seg' j = 1 := fun j hj => by
    dsimp only [seg']; rw [hproj_new j hj]; exact hq_seg
  have hbad_new : ∀ j : Fin K'.n, isNew j → (k + 1 - (blk' j).1) % 2 ≠ 0 := fun j hj => by
    dsimp only [blk']; rw [hproj_new j hj]; exact hbad_i
  have hproj_mono : Monotone proj := fun a b hab => projK_mono 5 i (show (a.cast hn') ≤ (b.cast hn') from hab)
  have hproj_surj : Function.Surjective proj := fun y => by
    obtain ⟨x, hx⟩ := projK_surj 5 i y
    exact ⟨x.cast hn'.symm, by dsimp only [proj]; simpa using hx⟩
  -- Helper: any crossing (r', s') with isNew s'.1 has K'.Over s' r' and respects Step1Inv
  have hnew_over : ∀ r' s' : K'.Position, r' ≠ s' → K'.SameShadow r' s' → isNew s'.1 →
      K'.Over s' r' ∧ seg' r'.1 ≠ 0 ∨ (proj r'.1 = e' ∧ r' = p_next ∧ s' = q_next ∧ K'.Over s' r') := by
    intro r' s' hne hsh' hs
    obtain ⟨_, _, h_e', h_ne'⟩ := hnew_cls r' s' hne hsh' hs
    by_cases hre' : proj r'.1 = e'
    · right; obtain ⟨rfl, rfl⟩ := h_e' hre'
      exact ⟨hre', rfl, rfl, by simpa [PushMode.isAbove] using hnext_ov⟩
    · left
      obtain ⟨r_e, r_f, hre, hrf, hne_r, hsh_r, _, hov_sr, _⟩ := h_ne' hre'
      refine ⟨hov_sr rfl, ?_⟩
      intro h0
      exact inv.hA0_simple r_e r_f hne_r (by rw [hre]; exact hp_seg) (by rw [hrf]; exact h0) hsh_r
  have hinv' : Step1Inv k K' seg' blk' := by
    refine ⟨hK', inv.hmono.comp hproj_mono, inv.hsurj.comp hproj_surj, inv.hblk_mono.comp hproj_mono,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- A0 simple
      intro r' s' hne h0r h0s hsh'
      have hr : ¬ isNew r'.1 := fun h => by rw [hseg_new r'.1 h] at h0r; exact absurd h0r (by decide)
      have hs : ¬ isNew s'.1 := fun h => by rw [hseg_new s'.1 h] at h0s; exact absurd h0s (by decide)
      let rx : {x : K'.Position // (x.1.cast hn').1 ≠ i.1 + 2 ∧ (x.1.cast hn').1 ≠ i.1 + 3} :=
        ⟨r', fun h => hr (Or.inl h), fun h => hr (Or.inr h)⟩
      let sx : {x : K'.Position // (x.1.cast hn').1 ≠ i.1 + 2 ∧ (x.1.cast hn').1 ≠ i.1 + 3} :=
        ⟨s', fun h => hs (Or.inl h), fun h => hs (Or.inr h)⟩
      have hne_old : oldPos rx ≠ oldPos sx := fun h => hne (congrArg Subtype.val (holdPos_inj h))
      exact inv.hA0_simple _ _ hne_old (by rw [holdPos_fst]; exact h0r) (by rw [holdPos_fst]; exact h0s)
        ((holdPos_sh rx sx).mp hsh')
    · -- A2 simple
      intro r' s' hne h2r h2s hsh'
      have hr : ¬ isNew r'.1 := fun h => by rw [hseg_new r'.1 h] at h2r; exact absurd h2r (by decide)
      have hs : ¬ isNew s'.1 := fun h => by rw [hseg_new s'.1 h] at h2s; exact absurd h2s (by decide)
      let rx : {x : K'.Position // (x.1.cast hn').1 ≠ i.1 + 2 ∧ (x.1.cast hn').1 ≠ i.1 + 3} :=
        ⟨r', fun h => hr (Or.inl h), fun h => hr (Or.inr h)⟩
      let sx : {x : K'.Position // (x.1.cast hn').1 ≠ i.1 + 2 ∧ (x.1.cast hn').1 ≠ i.1 + 3} :=
        ⟨s', fun h => hs (Or.inl h), fun h => hs (Or.inr h)⟩
      have hne_old : oldPos rx ≠ oldPos sx := fun h => hne (congrArg Subtype.val (holdPos_inj h))
      exact inv.hA2_simple _ _ hne_old (by rw [holdPos_fst]; exact h2r) (by rw [holdPos_fst]; exact h2s)
        ((holdPos_sh rx sx).mp hsh')
    · -- h12: 1 > 2
      intro r' s' h1r h2s hsh'
      have hne : r' ≠ s' := fun h => by rw [h] at h1r; rw [h1r] at h2s; exact absurd h2s (by decide)
      have hs : ¬ isNew s'.1 := fun h => by rw [hseg_new s'.1 h] at h2s; exact absurd h2s (by decide)
      by_cases hr : isNew r'.1
      · rcases hnew_over s' r' hne.symm (sameShadow_symm hsh') hr with ⟨hov_rs, _⟩ | ⟨_, _, _, hov_rs⟩
        · exact hov_rs
        · exact hov_rs
      · let rx : {x : K'.Position // (x.1.cast hn').1 ≠ i.1 + 2 ∧ (x.1.cast hn').1 ≠ i.1 + 3} :=
          ⟨r', fun h => hr (Or.inl h), fun h => hr (Or.inr h)⟩
        let sx : {x : K'.Position // (x.1.cast hn').1 ≠ i.1 + 2 ∧ (x.1.cast hn').1 ≠ i.1 + 3} :=
          ⟨s', fun h => hs (Or.inl h), fun h => hs (Or.inr h)⟩
        exact (holdPos_over rx sx).mpr (inv.h12 _ _ (by rw [holdPos_fst]; exact h1r)
          (by rw [holdPos_fst]; exact h2s) ((holdPos_sh rx sx).mp hsh'))
    · -- h20: 2 > 0
      intro r' s' h2r h0s hsh'
      have hr : ¬ isNew r'.1 := fun h => by rw [hseg_new r'.1 h] at h2r; exact absurd h2r (by decide)
      have hs : ¬ isNew s'.1 := fun h => by rw [hseg_new s'.1 h] at h0s; exact absurd h0s (by decide)
      let rx : {x : K'.Position // (x.1.cast hn').1 ≠ i.1 + 2 ∧ (x.1.cast hn').1 ≠ i.1 + 3} :=
        ⟨r', fun h => hr (Or.inl h), fun h => hr (Or.inr h)⟩
      let sx : {x : K'.Position // (x.1.cast hn').1 ≠ i.1 + 2 ∧ (x.1.cast hn').1 ≠ i.1 + 3} :=
        ⟨s', fun h => hs (Or.inl h), fun h => hs (Or.inr h)⟩
      exact (holdPos_over rx sx).mpr (inv.h20 _ _ (by rw [holdPos_fst]; exact h2r)
        (by rw [holdPos_fst]; exact h0s) ((holdPos_sh rx sx).mp hsh'))
    · -- h01_sign
      intro r' s' h0r h1s hsh'
      have hne : r' ≠ s' := fun h => by rw [h] at h0r; rw [h0r] at h1s; exact absurd h1s (by decide)
      have hr : ¬ isNew r'.1 := fun h => by rw [hseg_new r'.1 h] at h0r; exact absurd h0r (by decide)
      by_cases hs : isNew s'.1
      · rw [if_neg (hbad_new s'.1 hs)]
        rcases hnew_over r' s' hne hsh' hs with ⟨_, hne0⟩ | ⟨_, _, _, hov_sr⟩
        · exact (hne0 h0r).elim
        · exact hov_sr
      · let rx : {x : K'.Position // (x.1.cast hn').1 ≠ i.1 + 2 ∧ (x.1.cast hn').1 ≠ i.1 + 3} :=
          ⟨r', fun h => hr (Or.inl h), fun h => hr (Or.inr h)⟩
        let sx : {x : K'.Position // (x.1.cast hn').1 ≠ i.1 + 2 ∧ (x.1.cast hn').1 ≠ i.1 + 3} :=
          ⟨s', fun h => hs (Or.inl h), fun h => hs (Or.inr h)⟩
        have hsign := inv.h01_sign (oldPos rx) (oldPos sx) (by rw [holdPos_fst]; exact h0r)
          (by rw [holdPos_fst]; exact h1s) ((holdPos_sh rx sx).mp hsh')
        have hblk_eq : blk (oldPos sx).1 = blk' s'.1 := by rw [holdPos_fst]
        rw [hblk_eq] at hsign
        split_ifs at hsign ⊢
        · exact (holdPos_over rx sx).mpr hsign
        · exact (holdPos_over sx rx).mpr hsign
    · -- hA1_self
      intro r' s' hne h1r h1s hov'
      by_cases hr : isNew r'.1
      · have hs : ¬ isNew s'.1 := fun hs => hno_nn r' s' hne hov'.1 ⟨hr, hs⟩
        obtain ⟨_, _, _, h_ne'⟩ := hnew_cls s' r' hne.symm (sameShadow_symm hov'.1) hr
        have hs_ne_e' : proj s'.1 ≠ e' := by
          intro hse'
          have hse : seg e' = 1 := by rw [← hse']; exact h1s
          by_cases h0 : e.1 = 0
          · rw [if_pos h0] at he'_seg; rw [he'_seg] at hse; exact absurd hse (by decide)
          · rw [if_neg h0] at he'_seg; rw [he'_seg.1] at hse; exact absurd hse (by decide)
        obtain ⟨r_e, r_f, hre, hrf, _, hsh_r, hord_r, _, _⟩ := h_ne' hs_ne_e'
        simp only [Bool.false_eq_true, ↓reduceIte] at hord_r
        refine ⟨hbad_new r'.1 hr, ?_⟩
        by_contra hbad_s
        have hsign_r := inv.h01_sign r_e r_f (by rw [hre]; exact hp_seg)
          (by rw [hrf]; exact h1s) hsh_r
        have hblk_eq : blk r_f.1 = blk' s'.1 := by rw [hrf]
        rw [hblk_eq, if_neg hbad_s] at hsign_r
        have hmem_bad : r_e ∈ badSet K inv.hdiag seg :=
          mem_badSet.mpr ⟨by rw [hre]; exact hp_seg, r_f, by rw [hrf]; exact h1s, hsign_r⟩
        have hle := hmin r_e hmem_bad
        have hlt : posVal K r_e < posVal K p_cur := posVal_lt_iff.mpr (Or.inr ⟨hre, hord_r⟩)
        linarith
      · by_cases hs : isNew s'.1
        · exfalso
          rcases hnew_over r' s' hne hov'.1 hs with ⟨hov_sr, _⟩ | ⟨_, _, _, hov_sr⟩
          · exact over_not_over hov' hov_sr
          · exact over_not_over hov' hov_sr
        · let rx : {x : K'.Position // (x.1.cast hn').1 ≠ i.1 + 2 ∧ (x.1.cast hn').1 ≠ i.1 + 3} :=
            ⟨r', fun h => hr (Or.inl h), fun h => hr (Or.inr h)⟩
          let sx : {x : K'.Position // (x.1.cast hn').1 ≠ i.1 + 2 ∧ (x.1.cast hn').1 ≠ i.1 + 3} :=
            ⟨s', fun h => hs (Or.inl h), fun h => hs (Or.inr h)⟩
          have hne_old : oldPos rx ≠ oldPos sx := fun h => hne (congrArg Subtype.val (holdPos_inj h))
          have hres := inv.hA1_self _ _ hne_old (by rw [holdPos_fst]; exact h1r)
            (by rw [holdPos_fst]; exact h1s) ((holdPos_over rx sx).mp hov')
          rw [holdPos_fst, holdPos_fst] at hres; exact hres
  -- Map non-p_next bad crossings injectively into (badSet K).erase p_cur
  have hbad_old_map : ∀ r' ∈ badSet K' hinv'.hdiag seg', (e.1 = 0 ∨ r' ≠ p_next) →
      ∃ hr : (r'.1.cast hn').1 ≠ i.1 + 2 ∧ (r'.1.cast hn').1 ≠ i.1 + 3,
        oldPos ⟨r', hr⟩ ∈ (badSet K inv.hdiag seg).erase p_cur := by
    intro r' hr' hcond
    obtain ⟨h0r, s', h1s, hov_sr⟩ := mem_badSet.mp hr'
    have hr_not : ¬ isNew r'.1 := fun h => by rw [hseg_new r'.1 h] at h0r; exact absurd h0r (by decide)
    have hs_not : ¬ isNew s'.1 := by
      intro hs
      rcases hnew_over r' s' (over_ne hov_sr).symm (sameShadow_symm hov_sr.1) hs with ⟨_, hne0⟩ | ⟨hre', rfl, _, _⟩
      · exact hne0 h0r
      · rcases hcond with h0 | hne_pn
        · rw [if_pos h0] at he'_seg; dsimp only [seg'] at h0r; rw [hre', he'_seg] at h0r
          exact absurd h0r (by decide)
        · exact hne_pn rfl
    have hr_sub : (r'.1.cast hn').1 ≠ i.1 + 2 ∧ (r'.1.cast hn').1 ≠ i.1 + 3 :=
      ⟨fun h => hr_not (Or.inl h), fun h => hr_not (Or.inr h)⟩
    have hs_sub : (s'.1.cast hn').1 ≠ i.1 + 2 ∧ (s'.1.cast hn').1 ≠ i.1 + 3 :=
      ⟨fun h => hs_not (Or.inl h), fun h => hs_not (Or.inr h)⟩
    refine ⟨hr_sub, Finset.mem_erase.mpr ⟨?_, mem_badSet.mpr ⟨?_, oldPos ⟨s', hs_sub⟩, ?_, ?_⟩⟩⟩
    · intro hEq
      have hne_rs : (⟨r', hr_sub⟩ : NonNew) ≠ ⟨s', hs_sub⟩ :=
        fun h => (over_ne hov_sr).symm (congrArg Subtype.val h)
      have hsh_rs : K'.SameShadow r' s' := sameShadow_symm hov_sr.1
      have hnot := (holdPos_not_pq ⟨r', hr_sub⟩ ⟨s', hs_sub⟩ hne_rs hsh_rs).1
      have hsq : oldPos ⟨s', hs_sub⟩ = q_cur :=
        unique_partner inv.hdiag (over_ne hov).symm (sameShadow_symm hov.1)
          (fun h => over_ne ((holdPos_over ⟨s', hs_sub⟩ ⟨r', hr_sub⟩).mp hov_sr) (h.trans hEq.symm))
          (by rw [← hEq]; exact ((holdPos_sh ⟨s', hs_sub⟩ ⟨r', hr_sub⟩).mp hov_sr.1))
      exact hnot.elim (fun h => h hEq) (fun h => h hsq)
    · rw [holdPos_fst]; exact h0r
    · rw [holdPos_fst]; exact h1s
    · exact (holdPos_over ⟨s', hs_sub⟩ ⟨r', hr_sub⟩).mp hov_sr
  have hp_mem : p_cur ∈ badSet K inv.hdiag seg := mem_badSet.mpr ⟨hp_seg, q_cur, hq_seg, hov⟩
  refine ⟨K', seg', blk', hinv', hple', ?_⟩
  by_cases h0 : e.1 = 0
  · left; refine ⟨h0, ?_⟩
    have hcard_le : (badSet K' hinv'.hdiag seg').card ≤ ((badSet K inv.hdiag seg).erase p_cur).card := by
      let f_map : K'.Position → K.Position := fun r' =>
        if h : (r'.1.cast hn').1 ≠ i.1 + 2 ∧ (r'.1.cast hn').1 ≠ i.1 + 3 then oldPos ⟨r', h⟩ else p_cur
      apply Finset.card_le_card_of_injOn f_map
      · intro r' hr'
        obtain ⟨hr_sub, hmem⟩ := hbad_old_map r' hr' (Or.inl h0)
        simp only [f_map, dif_pos hr_sub]; exact Finset.mem_coe.mpr hmem
      · intro a ha b hb hab
        obtain ⟨ha_sub, _⟩ := hbad_old_map a ha (Or.inl h0)
        obtain ⟨hb_sub, _⟩ := hbad_old_map b hb (Or.inl h0)
        simp only [f_map, dif_pos ha_sub, dif_pos hb_sub] at hab
        exact congrArg Subtype.val (holdPos_inj hab)
    exact lt_of_le_of_lt hcard_le (Finset.card_erase_lt_of_mem hp_mem)
  · right
    rw [if_neg h0] at he'_seg
    have hcard_erase : ((badSet K' hinv'.hdiag seg').erase p_next).card ≤
        ((badSet K inv.hdiag seg).erase p_cur).card := by
      let f_map : K'.Position → K.Position := fun r' =>
        if h : (r'.1.cast hn').1 ≠ i.1 + 2 ∧ (r'.1.cast hn').1 ≠ i.1 + 3 then oldPos ⟨r', h⟩ else p_cur
      apply Finset.card_le_card_of_injOn f_map
      · intro r' hr'
        obtain ⟨hne_pn, hr_mem⟩ := Finset.mem_erase.mp hr'
        obtain ⟨hr_sub, hmem⟩ := hbad_old_map r' hr_mem (Or.inr hne_pn)
        simp only [f_map, dif_pos hr_sub]; exact Finset.mem_coe.mpr hmem
      · intro a ha b hb hab
        obtain ⟨ha_ne, ha_mem⟩ := Finset.mem_erase.mp ha
        obtain ⟨hb_ne, hb_mem⟩ := Finset.mem_erase.mp hb
        obtain ⟨ha_sub, _⟩ := hbad_old_map a ha_mem (Or.inr ha_ne)
        obtain ⟨hb_sub, _⟩ := hbad_old_map b hb_mem (Or.inr hb_ne)
        simp only [f_map, dif_pos ha_sub, dif_pos hb_sub] at hab
        exact congrArg Subtype.val (holdPos_inj hab)
    have hpn_seg : seg' p_next.1 = 0 := by dsimp only [seg']; rw [hp_next_proj']; exact he'_seg.1
    have hqn_seg : seg' q_next.1 = 1 := hseg_new q_next.1 hq_next_new
    have hpn_ov : K'.Over q_next p_next := by simpa [PushMode.isAbove] using hnext_ov
    have hpn_mem : p_next ∈ badSet K' hinv'.hdiag seg' := mem_badSet.mpr ⟨hpn_seg, q_next, hqn_seg, hpn_ov⟩
    have hcard_le : (badSet K' hinv'.hdiag seg').card ≤ (badSet K inv.hdiag seg).card := by
      have h1 := Finset.card_erase_add_one hpn_mem
      have h2 := Finset.card_erase_add_one hp_mem
      omega
    have hpn_val : p_next.1.1 = e.1 - 1 := by
      have hlt : (projK 5 i (p_next.1.cast hn')).1 < i.1 := by
        change (proj p_next.1).1 < i.1; rw [hp_next_proj']; omega
      have hv := projK_eq_val_of_lt hlt
      change p_next.1.1 = (proj p_next.1).1 at hv
      rw [hv, hp_next_proj', he'_seg.2]
    refine ⟨by omega, hcard_le, p_next, q_next, hpn_val, hpn_seg, hqn_seg, hpn_ov, ?_⟩
    intro r' hr'
    by_cases hreq : r' = p_next
    · rw [hreq]
    · obtain ⟨hr_sub, hmem⟩ := hbad_old_map r' hr' (Or.inr hreq)
      have hold_mem := Finset.mem_of_mem_erase hmem
      have hle_old := hmin (oldPos ⟨r', hr_sub⟩) hold_mem
      have hfst_le : e.1 ≤ (oldPos ⟨r', hr_sub⟩).1.1 := posVal_le_imp_fst_le hle_old
      have h0r := (mem_badSet.mp hr').1
      have hr_lt_i : (projK 5 i (r'.1.cast hn')).1 < i.1 :=
        seg_lt_imp_val_lt inv.hmono (by change seg' r'.1 < seg i; rw [h0r, hq_seg]; decide)
      have hr_val : r'.1.1 = (oldPos ⟨r', hr_sub⟩).1.1 := by
        rw [holdPos_fst]; exact projK_eq_val_of_lt hr_lt_i
      have hlt_fst : p_next.1 < r'.1 := show p_next.1.1 < r'.1.1 by omega
      exact le_of_lt (posVal_lt_iff.mpr (Or.inl hlt_fst))

private lemma step1_push_one {k : ℕ} :
    ∀ (d : ℕ) (K : Polygon) (seg : Fin K.n → Fin 3) (blk : Fin K.n → Fin (k + 2))
      (inv : Step1Inv k K seg blk) (p_cur q_cur : K.Position),
      p_cur.1.1 = d → seg p_cur.1 = 0 → seg q_cur.1 = 1 → K.Over q_cur p_cur →
      (∀ r ∈ badSet K inv.hdiag seg, posVal K p_cur ≤ posVal K r) →
      ∃ (K' : Polygon) (seg' : Fin K'.n → Fin 3) (blk' : Fin K'.n → Fin (k + 2))
        (inv' : Step1Inv k K' seg' blk'),
        PLEqv K K' ∧ (badSet K' inv'.hdiag seg').card < (badSet K inv.hdiag seg).card := by
  intro d
  induction d with
  | zero =>
    intro K seg blk inv p_cur q_cur hd hp_seg hq_seg hov hmin
    obtain ⟨K', seg', blk', inv', hple', hres⟩ := step1_hop_one inv p_cur q_cur hp_seg hq_seg hov hmin
    rcases hres with ⟨_, hlt⟩ | ⟨hpos, _⟩
    · exact ⟨K', seg', blk', inv', hple', hlt⟩
    · omega
  | succ d ih =>
    intro K seg blk inv p_cur q_cur hd hp_seg hq_seg hov hmin
    obtain ⟨K₁, seg₁, blk₁, inv₁, hple₁, hres⟩ := step1_hop_one inv p_cur q_cur hp_seg hq_seg hov hmin
    rcases hres with ⟨h0, _⟩ | ⟨_, hcard_le, p_next, q_next, hpn_val, hpn_seg, hqn_seg, hpn_ov, hmin₁⟩
    · omega
    · obtain ⟨K₂, seg₂, blk₂, inv₂, hple₂, hlt₂⟩ :=
        ih K₁ seg₁ blk₁ inv₁ p_next q_next (by omega) hpn_seg hqn_seg hpn_ov hmin₁
      exact ⟨K₂, seg₂, blk₂, inv₂, Relation.EqvGen.trans _ K₁ _ hple₁ hple₂, lt_of_lt_of_le hlt₂ hcard_le⟩

private lemma step1_lift_bad {k : ℕ} :
    ∀ (m : ℕ) (K : Polygon) (seg : Fin K.n → Fin 3) (blk : Fin K.n → Fin (k + 2))
      (inv : Step1Inv k K seg blk),
      (badSet K inv.hdiag seg).card ≤ m →
      ∃ (K' : Polygon) (seg' : Fin K'.n → Fin 3) (blk' : Fin K'.n → Fin (k + 2))
        (inv' : Step1Inv k K' seg' blk'),
        PLEqv K K' ∧
        (∀ p q : K'.Position, seg' p.1 = 0 → seg' q.1 = 1 → K'.SameShadow p q → K'.Over p q) := by
  intro m
  induction m with
  | zero =>
    intro K seg blk inv hcard
    refine ⟨K, seg, blk, inv, Relation.EqvGen.refl _, fun p q h0 h1 hsh => ?_⟩
    have hne : p ≠ q := fun h => by rw [h] at h0; rw [h0] at h1; exact absurd h1 (by decide)
    rcases over_or_over hne hsh with h | h
    · exact h
    · exfalso
      have hmem : p ∈ badSet K inv.hdiag seg := mem_badSet.mpr ⟨h0, q, h1, h⟩
      have hpos := Finset.card_pos.mpr ⟨p, hmem⟩
      omega
  | succ m ih =>
    intro K seg blk inv hcard
    by_cases hempty : (badSet K inv.hdiag seg).Nonempty
    · obtain ⟨p₀, hp₀_mem, hp₀_min⟩ :=
        Finset.exists_min_image (badSet K inv.hdiag seg) (posVal K) hempty
      obtain ⟨hp₀_seg, q₀, hq₀_seg, hov₀⟩ := mem_badSet.mp hp₀_mem
      obtain ⟨K₁, seg₁, blk₁, inv₁, hple₁, hlt₁⟩ :=
        step1_push_one p₀.1.1 K seg blk inv p₀ q₀ rfl hp₀_seg hq₀_seg hov₀ hp₀_min
      obtain ⟨K₂, seg₂, blk₂, inv₂, hple₂, h01⟩ := ih K₁ seg₁ blk₁ inv₁ (by omega)
      exact ⟨K₂, seg₂, blk₂, inv₂, Relation.EqvGen.trans _ K₁ _ hple₁ hple₂, h01⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hempty
      exact ih K seg blk inv (by rw [hempty]; simp)

/-! ### Step 2: Clean self-crossings of A_1 by descending block index -/

structure Step2Inv (k r_max : ℕ) (K : Polygon) (seg : Fin K.n → Fin 3)
    (blk : Fin K.n → Fin (k + 2)) (blk2 : Fin K.n → Fin (k + 1)) : Prop where
  hdiag : K.IsDiagram
  hmono : Monotone seg
  hsurj : Function.Surjective seg
  hblk_mono : Monotone blk
  hblk2_mono : Monotone blk2
  hblk2_zero : ∀ j : Fin K.n, seg j ≠ 2 → (blk2 j).1 = 0
  hblk2_lo : ∀ j : Fin K.n, seg j = 2 → min k r_max ≤ (blk2 j).1
  hA0_simple : ∀ p q : K.Position, p ≠ q → seg p.1 = 0 → seg q.1 = 0 → ¬ K.SameShadow p q
  hA2_simple : ∀ p q : K.Position, p ≠ q → seg p.1 = 2 → seg q.1 = 2 → ¬ K.SameShadow p q
  h01 : ∀ p q : K.Position, seg p.1 = 0 → seg q.1 = 1 → K.SameShadow p q → K.Over p q
  h20 : ∀ p q : K.Position, seg p.1 = 2 → seg q.1 = 0 → K.SameShadow p q → K.Over p q
  h12_sign : ∀ p q : K.Position, seg p.1 = 1 → seg q.1 = 2 → K.SameShadow p q →
    if (k - (blk2 q.1).1) % 2 = 0 then K.Over p q else K.Over q p
  hA1_le : ∀ p q : K.Position, p ≠ q → seg p.1 = 1 → seg q.1 = 1 → K.SameShadow p q →
    (blk p.1).1 ≤ r_max
  hA1_self : ∀ p q : K.Position, p ≠ q → seg p.1 = 1 → seg q.1 = 1 → K.Over p q →
    (k + 1 - (blk p.1).1) % 2 ≠ 0 ∧ (k + 1 - (blk q.1).1) % 2 = 0

private noncomputable def rCrossSet (k r_val : ℕ) (K : Polygon) (hK : K.IsDiagram)
    (seg : Fin K.n → Fin 3) (blk : Fin K.n → Fin (k + 2)) : Finset K.Position :=
  letI := Classical.propDecidable
  (crossing_positions_finite hK).toFinset.filter (fun p =>
    seg p.1 = 1 ∧ (blk p.1).1 = r_val ∧ ∃ q : K.Position, q ≠ p ∧ seg q.1 = 1 ∧ K.SameShadow p q)

private lemma mem_rCrossSet {k r_val : ℕ} {K : Polygon} {hK : K.IsDiagram}
    {seg : Fin K.n → Fin 3} {blk : Fin K.n → Fin (k + 2)} {p : K.Position} :
    p ∈ rCrossSet k r_val K hK seg blk ↔
      seg p.1 = 1 ∧ (blk p.1).1 = r_val ∧ ∃ q : K.Position, q ≠ p ∧ seg q.1 = 1 ∧ K.SameShadow p q := by
  classical
  simp only [rCrossSet, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, and_iff_right_iff_imp]
  rintro ⟨_, _, q, hne, _, hsh⟩
  exact ⟨q, hne, hsh⟩

private structure Step2Ready (k r : ℕ) (K : Polygon) (seg : Fin K.n → Fin 3)
    (blk : Fin K.n → Fin (k + 2)) (blk2 : Fin K.n → Fin (k + 1)) : Prop where
  hdiag : K.IsDiagram
  hmono : Monotone seg
  hsurj : Function.Surjective seg
  hblk_mono : Monotone blk
  hblk2_mono : Monotone blk2
  hblk2_zero : ∀ j : Fin K.n, seg j ≠ 2 → (blk2 j).1 = 0
  hblk2_lo : ∀ j : Fin K.n, seg j = 2 → r ≤ (blk2 j).1
  he2_par : ∀ j : Fin K.n, seg j = 2 → (∀ j' : Fin K.n, seg j' = 2 → j ≤ j') →
    (k - (blk2 j).1) % 2 = (k + 1 - (r + 1)) % 2
  hA0_simple : ∀ p q : K.Position, p ≠ q → seg p.1 = 0 → seg q.1 = 0 → ¬ K.SameShadow p q
  hA2_simple : ∀ p q : K.Position, p ≠ q → seg p.1 = 2 → seg q.1 = 2 → ¬ K.SameShadow p q
  h01 : ∀ p q : K.Position, seg p.1 = 0 → seg q.1 = 1 → K.SameShadow p q → K.Over p q
  h20 : ∀ p q : K.Position, seg p.1 = 2 → seg q.1 = 0 → K.SameShadow p q → K.Over p q
  h12_sign : ∀ p q : K.Position, seg p.1 = 1 → seg q.1 = 2 → K.SameShadow p q →
    if (k - (blk2 q.1).1) % 2 = 0 then K.Over p q else K.Over q p
  hA1_le : ∀ p q : K.Position, p ≠ q → seg p.1 = 1 → seg q.1 = 1 → K.SameShadow p q →
    (blk p.1).1 ≤ r + 1
  hA1_self : ∀ p q : K.Position, p ≠ q → seg p.1 = 1 → seg q.1 = 1 → K.Over p q →
    (k + 1 - (blk p.1).1) % 2 ≠ 0 ∧ (k + 1 - (blk q.1).1) % 2 = 0

private lemma step2_prep_stage {k r : ℕ} (hr : r ≤ k)
    {K : Polygon} {seg : Fin K.n → Fin 3} {blk : Fin K.n → Fin (k + 2)} {blk2 : Fin K.n → Fin (k + 1)}
    (inv : Step2Inv k (r + 1) K seg blk blk2) :
    ∃ (K' : Polygon) (seg' : Fin K'.n → Fin 3) (blk' : Fin K'.n → Fin (k + 2))
      (blk2' : Fin K'.n → Fin (k + 1)),
      PLEqv K K' ∧ Step2Ready k r K' seg' blk' blk2' := by
  classical
  rcases eq_or_lt_of_le hr with rfl | hr_lt
  · refine ⟨K, seg, blk, blk2, Relation.EqvGen.refl _,
      ⟨inv.hdiag, inv.hmono, inv.hsurj, inv.hblk_mono, inv.hblk2_mono, inv.hblk2_zero,
       fun j hj => by simpa [min_eq_left (Nat.le_succ r)] using inv.hblk2_lo j hj,
       fun j hj _ => by
         have hlo := inv.hblk2_lo j hj; simp at hlo
         have hlt := (blk2 j).2
         have heq : (blk2 j).1 = r := by omega
         rw [heq]; simp,
       inv.hA0_simple, inv.hA2_simple, inv.h01, inv.h20, inv.h12_sign, inv.hA1_le, inv.hA1_self⟩⟩
  · obtain ⟨e2, he2_seg, he2_iff⟩ := exists_first_seg2 inv.hmono inv.hsurj
    let S : Finset ℝ := ((crossing_positions_finite inv.hdiag).toFinset.filter (fun p => p.1 = e2)).image
      (fun p => (p.2 : ℝ))
    let t_cut : ℝ := if h : S.Nonempty then S.min' h / 2 else 1 / 2
    have ht0 : 0 < t_cut := by
      dsimp only [t_cut]; split_ifs with h
      · have hmem := Finset.min'_mem S h
        obtain ⟨p, hp_f, hp_eq⟩ := Finset.mem_image.mp hmem
        obtain ⟨hp_cr, _⟩ := Finset.mem_filter.mp hp_f
        obtain ⟨q, hne, hsh⟩ := (crossing_positions_finite inv.hdiag).mem_toFinset.mp hp_cr
        have hpos := (inv.hdiag p q hne.symm hsh).1
        rw [← hp_eq]; linarith
      · norm_num
    have ht1 : t_cut < 1 := by
      dsimp only [t_cut]; split_ifs with h
      · have hmem := Finset.min'_mem S h
        obtain ⟨p, _, hp_eq⟩ := Finset.mem_image.mp hmem
        have hlt := p.2.2.2; rw [← hp_eq]; linarith
      · norm_num
    have ht_lt_cr : ∀ p q : K.Position, p ≠ q → K.SameShadow p q → p.1 = e2 → t_cut < (p.2 : ℝ) := by
      intro p q hne hsh hp1
      have hp_mem : (p.2 : ℝ) ∈ S := Finset.mem_image.mpr
        ⟨p, Finset.mem_filter.mpr ⟨(crossing_positions_finite inv.hdiag).mem_toFinset.mpr ⟨q, hne.symm, hsh⟩, hp1⟩, rfl⟩
      have hS_ne : S.Nonempty := ⟨_, hp_mem⟩
      have hle : S.min' hS_ne ≤ (p.2 : ℝ) := Finset.min'_le S _ hp_mem
      have hpos := (inv.hdiag p q hne hsh).1
      dsimp only [t_cut]; rw [dif_pos hS_ne]
      have hmin_pos : 0 < S.min' hS_ne := by
        obtain ⟨p', hp'_f, hp'_eq⟩ := Finset.mem_image.mp (Finset.min'_mem S hS_ne)
        obtain ⟨q', hne', hsh'⟩ := (crossing_positions_finite inv.hdiag).mem_toFinset.mp (Finset.mem_filter.mp hp'_f).1
        rw [← hp'_eq]; exact (inv.hdiag p' q' hne'.symm hsh').1
      linarith
    have hfree : ∀ u : K.Position, u ≠ (e2, ⟨t_cut, le_of_lt ht0, ht1⟩) →
        ¬ K.SameShadow u (e2, ⟨t_cut, le_of_lt ht0, ht1⟩) := fun u hne hsh =>
      lt_irrefl t_cut (ht_lt_cr _ u hne.symm (sameShadow_symm hsh) rfl)
    obtain ⟨K', hn', eqv, hcar, hK', hv', hpt, hfst, hord⟩ :=
      subdivide_poly K inv.hdiag e2 t_cut ht0 ht1 hfree
    let oldE : Fin K'.n → Fin K.n := fun j => oldEdge e2 (j.cast hn')
    let seg' : Fin K'.n → Fin 3 := fun j => seg (oldE j)
    let blk' : Fin K'.n → Fin (k + 2) := fun j => blk (oldE j)
    let blk2' : Fin K'.n → Fin (k + 1) := fun j =>
      if (j.cast hn').1 = e2.1 then ⟨r, by omega⟩ else blk2 (oldE j)
    have holdE_mono : Monotone oldE := fun a b hab => oldEdge_mono e2 (show (a.cast hn') ≤ (b.cast hn') from hab)
    have holdE_surj : Function.Surjective oldE := fun y => by
      obtain ⟨x, hx⟩ := oldEdge_surj e2 y
      exact ⟨x.cast hn'.symm, by dsimp only [oldE]; simpa using hx⟩
    have he_new_free : ∀ p' q' : K'.Position, p' ≠ q' → K'.SameShadow p' q' → (p'.1.cast hn').1 ≠ e2.1 := by
      intro p' q' hne hsh hp1
      let e_next : Fin K'.n := (⟨e2.1 + 1, by omega⟩ : Fin (K.n + 1)).cast hn'.symm
      have heqv_next : eqv (e_next, ⟨0, by norm_num⟩) = (e2, ⟨t_cut, le_of_lt ht0, ht1⟩) := by
        apply point_inj K
        rw [← hpt]
        have h1 : K'.point (e_next, ⟨0, by norm_num⟩) = K'.vertex e_next := by simp [Polygon.point]
        rw [h1, hv' e_next]
        have hval : (e_next.cast hn').1 = e2.1 + 1 := by simp [e_next]
        exact (insVertex_right K e2 _ (e_next.cast hn') hval).1
      have hlt_pv : posVal K' p' < posVal K' (e_next, ⟨0, by norm_num⟩) :=
        posVal_lt_iff.mpr (Or.inl (show p'.1.1 < e_next.1 by simp only [e_next, Fin.val_cast] at hp1 ⊢; omega))
      have hlt_old : posVal K (eqv p') < posVal K (e2, ⟨t_cut, le_of_lt ht0, ht1⟩) := by
        rw [← heqv_next]
        exact lt_of_le_of_ne ((hord _ _).mp (le_of_lt hlt_pv)) (fun h => ne_of_lt hlt_pv (by
          have := eqv.injective (posVal_inj h); rw [this]))
      have hp_fst : (eqv p').1 = e2 := by
        rw [hfst]; apply Fin.ext; rw [oldEdge_val, if_pos (by omega)]; exact hp1
      have hp_snd : ((eqv p').2 : ℝ) < t_cut := by
        rcases posVal_lt_iff.mp hlt_old with h1 | ⟨_, h2⟩
        · rw [hp_fst] at h1; exact (lt_irrefl _ h1).elim
        · exact h2
      have hne_old : eqv p' ≠ eqv q' := fun h => hne (eqv.injective h)
      have hsh_old : K.SameShadow (eqv p') (eqv q') := by
        rw [Polygon.SameShadow, ← hpt, ← hpt]; exact hsh
      exact lt_asymm hp_snd (ht_lt_cr _ _ hne_old hsh_old hp_fst)
    have hblk2_mono' : Monotone blk2' := by
      intro a b hab
      have hab' : (a.cast hn').1 ≤ (b.cast hn').1 := hab
      dsimp only [blk2', oldE]
      split_ifs with ha hb hb
      · exact le_refl _
      · have hgt : e2.1 < (b.cast hn').1 := by omega
        have hseg_b : seg (oldEdge e2 (b.cast hn')) = 2 := by
          rw [he2_iff]; show e2.1 ≤ (oldEdge e2 (b.cast hn')).1; rw [oldEdge_val]; split_ifs <;> omega
        have hlo := inv.hblk2_lo _ hseg_b
        rw [min_eq_right (by omega : r + 1 ≤ k)] at hlo
        show r ≤ (blk2 (oldEdge e2 (b.cast hn'))).1; omega
      · have hlt : (a.cast hn').1 < e2.1 := by omega
        have hseg_a : seg (oldEdge e2 (a.cast hn')) ≠ 2 := by
          rw [ne_eq, he2_iff]; show ¬ (e2.1 ≤ (oldEdge e2 (a.cast hn')).1); rw [oldEdge_val]; split_ifs <;> omega
        have hz := inv.hblk2_zero _ hseg_a
        show (blk2 (oldEdge e2 (a.cast hn'))).1 ≤ r; omega
      · exact inv.hblk2_mono (holdE_mono hab)
    have hseg_iff_val : ∀ j : Fin K'.n, seg' j = 2 ↔ e2.1 ≤ (j.cast hn').1 := fun j => by
      dsimp only [seg', oldE]; rw [he2_iff]
      change e2.1 ≤ (oldEdge e2 (j.cast hn')).1 ↔ _; rw [oldEdge_val]; split_ifs <;> omega
    refine ⟨K', seg', blk', blk2', Relation.EqvGen.rel _ _ (Or.inl hcar),
      ⟨hK', inv.hmono.comp holdE_mono, inv.hsurj.comp holdE_surj, inv.hblk_mono.comp holdE_mono,
       hblk2_mono', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · intro j hj
      have hlt : (j.cast hn').1 < e2.1 := by have := (hseg_iff_val j).not.mp hj; omega
      dsimp only [blk2']; rw [if_neg (by omega)]; exact inv.hblk2_zero _ hj
    · intro j hj
      have hge := (hseg_iff_val j).mp hj
      dsimp only [blk2']; split_ifs with hje
      · exact le_refl _
      · have hlo := inv.hblk2_lo _ hj; rw [min_eq_right (by omega : r + 1 ≤ k)] at hlo; omega
    · intro j hj hmin_j
      have he_new_seg : seg' ((⟨e2.1, by omega⟩ : Fin (K.n + 1)).cast hn'.symm) = 2 := by
        rw [hseg_iff_val]; simp
      have hle1 := hmin_j _ he_new_seg
      have hge1 := (hseg_iff_val j).mp hj
      have hje : (j.cast hn').1 = e2.1 := by
        have hle1' : (j.cast hn').1 ≤ e2.1 := hle1
        omega
      dsimp only [blk2']; rw [if_pos hje]
      have : k + 1 - (r + 1) = k - r := by omega
      rw [this]
    · intro p' q' hne h0p h0q hsh
      exact inv.hA0_simple (eqv p') (eqv q') (fun h => hne (eqv.injective h))
        (by rw [hfst]; exact h0p) (by rw [hfst]; exact h0q) (by rw [Polygon.SameShadow, ← hpt, ← hpt]; exact hsh)
    · intro p' q' hne h2p h2q hsh
      exact inv.hA2_simple (eqv p') (eqv q') (fun h => hne (eqv.injective h))
        (by rw [hfst]; exact h2p) (by rw [hfst]; exact h2q) (by rw [Polygon.SameShadow, ← hpt, ← hpt]; exact hsh)
    · intro p' q' h0p h1q hsh
      have h := inv.h01 (eqv p') (eqv q') (by rw [hfst]; exact h0p) (by rw [hfst]; exact h1q)
        (by rw [Polygon.SameShadow, ← hpt, ← hpt]; exact hsh)
      exact ⟨hsh, by rw [hpt, hpt]; exact h.2⟩
    · intro p' q' h2p h0q hsh
      have h := inv.h20 (eqv p') (eqv q') (by rw [hfst]; exact h2p) (by rw [hfst]; exact h0q)
        (by rw [Polygon.SameShadow, ← hpt, ← hpt]; exact hsh)
      exact ⟨hsh, by rw [hpt, hpt]; exact h.2⟩
    · intro p' q' h1p h2q hsh
      have hne : p' ≠ q' := fun h => by rw [h] at h1p; rw [h1p] at h2q; exact absurd h2q (by decide)
      have hq_ne : (q'.1.cast hn').1 ≠ e2.1 := he_new_free q' p' hne.symm (sameShadow_symm hsh)
      have hsign := inv.h12_sign (eqv p') (eqv q') (by rw [hfst]; exact h1p) (by rw [hfst]; exact h2q)
        (by rw [Polygon.SameShadow, ← hpt, ← hpt]; exact hsh)
      have hblk_eq : blk2 (eqv q').1 = blk2' q'.1 := by
        rw [hfst]; dsimp only [blk2', oldE]; rw [if_neg hq_ne]
      rw [hblk_eq] at hsign
      split_ifs at hsign ⊢
      · exact ⟨hsh, by rw [hpt, hpt]; exact hsign.2⟩
      · exact ⟨sameShadow_symm hsh, by rw [hpt, hpt]; exact hsign.2⟩
    · intro p' q' hne h1p h1q hsh
      have h := inv.hA1_le (eqv p') (eqv q') (fun h => hne (eqv.injective h))
        (by rw [hfst]; exact h1p) (by rw [hfst]; exact h1q) (by rw [Polygon.SameShadow, ← hpt, ← hpt]; exact hsh)
      rw [hfst] at h; exact h
    · intro p' q' hne h1p h1q hov
      have h := inv.hA1_self (eqv p') (eqv q') (fun h => hne (eqv.injective h))
        (by rw [hfst]; exact h1p) (by rw [hfst]; exact h1q)
        ⟨by rw [Polygon.SameShadow, ← hpt, ← hpt]; exact hov.1, by rw [← hpt, ← hpt]; exact hov.2⟩
      rw [hfst, hfst] at h; exact h

private structure Step2MovingInv (k r : ℕ) (K : Polygon) (seg : Fin K.n → Fin 3)
    (blk : Fin K.n → Fin (k + 2)) (blk2 : Fin K.n → Fin (k + 1))
    (p_cur q_cur : K.Position) : Prop where
  hdiag : K.IsDiagram
  hmono : Monotone seg
  hsurj : Function.Surjective seg
  hblk_mono : Monotone blk
  hblk2_mono : Monotone blk2
  hblk2_zero : ∀ j : Fin K.n, seg j ≠ 2 → (blk2 j).1 = 0
  hblk2_lo : ∀ j : Fin K.n, seg j = 2 → r ≤ (blk2 j).1
  he2_par : ∀ j : Fin K.n, seg j = 2 → (∀ j' : Fin K.n, seg j' = 2 → j ≤ j') →
    (k - (blk2 j).1) % 2 = (k + 1 - (r + 1)) % 2
  hA0_simple : ∀ p q : K.Position, p ≠ q → seg p.1 = 0 → seg q.1 = 0 → ¬ K.SameShadow p q
  hA2_simple : ∀ p q : K.Position, p ≠ q → seg p.1 = 2 → seg q.1 = 2 → ¬ K.SameShadow p q
  h01 : ∀ p q : K.Position, seg p.1 = 0 → seg q.1 = 1 → K.SameShadow p q → K.Over p q
  h20 : ∀ p q : K.Position, seg p.1 = 2 → seg q.1 = 0 → K.SameShadow p q → K.Over p q
  h12_sign : ∀ p q : K.Position, seg p.1 = 1 → seg q.1 = 2 → K.SameShadow p q →
    if (k - (blk2 q.1).1) % 2 = 0 then K.Over p q else K.Over q p
  hp_seg : seg p_cur.1 = 1
  hq_seg : seg q_cur.1 = 1
  hq_blk_lt : (blk q_cur.1).1 < r + 1
  hqp_lt : q_cur.1 < p_cur.1
  hcur_sign : if (k + 1 - (r + 1)) % 2 = 0 then K.Over q_cur p_cur else K.Over p_cur q_cur
  hA1_max : ∀ s₁ s₂ : K.Position, s₁ ≠ s₂ → seg s₁.1 = 1 → seg s₂.1 = 1 → K.SameShadow s₁ s₂ →
    posVal K s₁ ≤ posVal K p_cur
  hA1_other_le : ∀ s₁ s₂ : K.Position, s₁ ≠ s₂ → seg s₁.1 = 1 → seg s₂.1 = 1 → K.SameShadow s₁ s₂ →
    s₁ ≠ p_cur → s₂ ≠ p_cur → (blk s₁.1).1 ≤ r + 1
  hA1_other_self : ∀ s₁ s₂ : K.Position, s₁ ≠ s₂ → seg s₁.1 = 1 → seg s₂.1 = 1 → K.Over s₁ s₂ →
    s₁ ≠ p_cur → s₂ ≠ p_cur →
    (k + 1 - (blk s₁.1).1) % 2 ≠ 0 ∧ (k + 1 - (blk s₂.1).1) % 2 = 0

set_option maxHeartbeats 600000 in
private lemma step2_hop_one {k r : ℕ}
    {K : Polygon} {seg : Fin K.n → Fin 3} {blk : Fin K.n → Fin (k + 2)} {blk2 : Fin K.n → Fin (k + 1)}
    {p_cur q_cur : K.Position} (m_inv : Step2MovingInv k r K seg blk blk2 p_cur q_cur)
    {e2 : Fin K.n} (he2_seg : seg e2 = 2) (he2_iff : ∀ j : Fin K.n, seg j = 2 ↔ e2 ≤ j) :
    ∃ (K' : Polygon) (seg' : Fin K'.n → Fin 3) (blk' : Fin K'.n → Fin (k + 2))
      (blk2' : Fin K'.n → Fin (k + 1)),
      PLEqv K K' ∧
      ((∃ inv' : Step2Ready k r K' seg' blk' blk2',
          (rCrossSet k (r + 1) K' inv'.hdiag seg' blk').card ≤
            ((rCrossSet k (r + 1) K m_inv.hdiag seg blk).erase p_cur).card) ∨
       (∃ (p_next q_next : K'.Position) (m_inv' : Step2MovingInv k r K' seg' blk' blk2' p_next q_next)
          (e2' : Fin K'.n),
          seg' e2' = 2 ∧ (∀ j : Fin K'.n, seg' j = 2 ↔ e2' ≤ j) ∧
          e2'.1 - p_next.1.1 = e2.1 - p_cur.1.1 - 1 ∧
          ((rCrossSet k (r + 1) K' m_inv'.hdiag seg' blk').erase p_next).card ≤
            ((rCrossSet k (r + 1) K m_inv.hdiag seg blk).erase p_cur).card)) := by
  classical
  have hn3 : 3 ≤ K.n := three_le_of_surj m_inv.hmono m_inv.hsurj
  set e := p_cur.1
  set i := q_cur.1
  set e' := finRotate K.n e
  have he_lt_e2 : e.1 < e2.1 := seg_lt_imp_val_lt m_inv.hmono (by rw [m_inv.hp_seg, he2_seg]; decide)
  have hi_lt_e : i.1 < e.1 := m_inv.hqp_lt
  have he'_val : e'.1 = e.1 + 1 := by
    rw [finRotate_val]; exact Nat.mod_eq_of_lt (by omega)
  have hie : i ≠ e := fun h => by omega
  have hie' : i ≠ e' := fun h => by omega
  have hsh_pq : K.SameShadow p_cur q_cur := by
    have hs := m_inv.hcur_sign
    split_ifs at hs
    · exact sameShadow_symm hs.1
    · exact hs.1
  have hpq_ne : p_cur ≠ q_cur := fun h => hie (congrArg Prod.fst h).symm
  let above : Bool := decide ((k + 1 - (r + 1)) % 2 = 0)
  have hmode : if (PushMode.close above).isAbove then K.Over q_cur p_cur else K.Over p_cur q_cur := by
    dsimp only [PushMode.isAbove, above]
    by_cases hpar : (k + 1 - (r + 1)) % 2 = 0
    · simp only [hpar, decide_true, ↓reduceIte]; have hs := m_inv.hcur_sign; rw [if_pos hpar] at hs; exact hs
    · simp only [hpar, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hs := m_inv.hcur_sign; rw [if_neg hpar] at hs; exact hs
  obtain ⟨K', hn', oldPos, p_next, q_next, hple', hK', holdPos_inj, holdPos_fst, _,
      holdPos_sh, holdPos_over, holdPos_not_pq, hno_nn, hp_next_proj, hq_next_new,
      hp_next_ne, hsh_next, hnext_ov, hnew_cls⟩ :=
    push_crossing_across_vertex K m_inv.hdiag hn3 e i true (.close above) p_cur q_cur rfl rfl hie hie'
      hsh_pq hmode
  let NonNew := {x : K'.Position // (x.1.cast hn').1 ≠ i.1 + 2 ∧ (x.1.cast hn').1 ≠ i.1 + 3}
  let proj : Fin K'.n → Fin K.n := fun j => projK 5 i (j.cast hn')
  let isNew : Fin K'.n → Prop := fun j => (j.cast hn').1 = i.1 + 2 ∨ (j.cast hn').1 = i.1 + 3
  let seg' : Fin K'.n → Fin 3 := fun j => seg (proj j)
  let blk' : Fin K'.n → Fin (k + 2) := fun j => blk (proj j)
  let blk2' : Fin K'.n → Fin (k + 1) := fun j => blk2 (proj j)
  have hp_next_proj' : proj p_next.1 = e' := hp_next_proj
  have holdPos_fst' : ∀ x : NonNew, (oldPos x).1 = proj x.1.1 := holdPos_fst
  have hproj_new : ∀ j : Fin K'.n, isNew j → proj j = i := fun j hj => by
    apply Fin.ext; dsimp only [proj]; rw [projK_val]
    rcases hj with h | h <;> (split_ifs <;> omega)
  have hseg_new : ∀ j : Fin K'.n, isNew j → seg' j = 1 := fun j hj => by
    dsimp only [seg']; rw [hproj_new j hj]; exact m_inv.hq_seg
  have hproj_mono : Monotone proj := fun a b hab => projK_mono 5 i (show (a.cast hn') ≤ (b.cast hn') from hab)
  have hproj_surj : Function.Surjective proj := fun y => by
    obtain ⟨x, hx⟩ := projK_surj 5 i y
    exact ⟨x.cast hn'.symm, by dsimp only [proj]; simpa using hx⟩
  let e2' : Fin K'.n := (liftK 5 i e2).cast hn'.symm
  have he2'_val : e2'.1 = e2.1 + 5 := by
    dsimp only [e2']; simp only [Fin.val_cast]; rw [liftK_val, if_neg (by omega)]
  have he2'_proj : proj e2' = e2 := by
    dsimp only [proj, e2']; have : ((liftK 5 i e2).cast hn'.symm).cast hn' = liftK 5 i e2 := by
      apply Fin.ext; simp
    rw [this]; exact projK_liftK 5 i e2
  have he2'_seg : seg' e2' = 2 := by dsimp only [seg']; rw [he2'_proj]; exact he2_seg
  have he2'_iff : ∀ j : Fin K'.n, seg' j = 2 ↔ e2' ≤ j := fun j => by
    dsimp only [seg', proj]; rw [he2_iff]
    change e2.1 ≤ (projK 5 i (j.cast hn')).1 ↔ e2'.1 ≤ j.1
    rw [projK_val, he2'_val]; simp only [Fin.val_cast]; split_ifs <;> omega
  -- Helper: any crossing (r', s') with isNew s'.1 and proj r'.1 ≠ e' has seg' r'.1 ≠ 1!
  have hnew_other_ne1 : ∀ r' s' : K'.Position, r' ≠ s' → K'.SameShadow r' s' → isNew s'.1 →
      proj r'.1 ≠ e' →
      seg' r'.1 ≠ 1 ∧
      (seg' r'.1 = 0 → K'.Over r' s') ∧
      (seg' r'.1 = 2 → if (k - (blk2' r'.1).1) % 2 = 0 then K'.Over s' r' else K'.Over r' s') := by
    intro r' s' hne hsh' hs hne_e'
    obtain ⟨_, _, _, h_ne'⟩ := hnew_cls r' s' hne hsh' hs
    obtain ⟨r_e, r_f, hre, hrf, hne_r, hsh_r, hord_r, _, hcl_r⟩ := h_ne' hne_e'
    simp only [↓reduceIte] at hord_r
    obtain ⟨hov_ef, hov_fe⟩ := hcl_r (by intro h; cases h)
    refine ⟨?_, ?_, ?_⟩
    · intro h1r
      have hle := m_inv.hA1_max r_e r_f hne_r (by rw [hre]; exact m_inv.hp_seg) (by rw [hrf]; exact h1r) hsh_r
      have hlt : posVal K p_cur < posVal K r_e := posVal_lt_iff.mpr (Or.inr ⟨hre.symm, hord_r⟩)
      linarith
    · intro h0r
      exact hov_fe (m_inv.h01 r_f r_e (by rw [hrf]; exact h0r) (by rw [hre]; exact m_inv.hp_seg)
        (sameShadow_symm hsh_r))
    · intro h2r
      have hsign := m_inv.h12_sign r_e r_f (by rw [hre]; exact m_inv.hp_seg) (by rw [hrf]; exact h2r) hsh_r
      have hblk_eq : blk2 r_f.1 = blk2' r'.1 := by rw [hrf]
      rw [hblk_eq] at hsign
      split_ifs at hsign ⊢
      · exact hov_ef hsign
      · exact hov_fe hsign
  -- Non-new crossing pair maps via oldPos to old crossing pair with NEITHER equal to p_cur
  have hold_ne_pcur : ∀ (x y : {z : K'.Position // (z.1.cast hn').1 ≠ i.1 + 2 ∧ (z.1.cast hn').1 ≠ i.1 + 3}),
      x ≠ y → K'.SameShadow x.1 y.1 → oldPos x ≠ p_cur ∧ oldPos y ≠ p_cur := by
    intro x y hne hsh'
    have hnot := holdPos_not_pq x y hne hsh'
    have hsh_o := (holdPos_sh x y).mp hsh'
    have hne_o : oldPos x ≠ oldPos y := fun h => hne (holdPos_inj h)
    constructor
    · intro hx
      have hy : oldPos y = q_cur :=
        unique_partner m_inv.hdiag hpq_ne hsh_pq (by rw [← hx]; exact hne_o.symm)
          (by rw [← hx]; exact sameShadow_symm hsh_o)
      exact hnot.1.elim (fun h => h hx) (fun h => h hy)
    · intro hy
      have hx : oldPos x = q_cur :=
        unique_partner m_inv.hdiag hpq_ne hsh_pq (by rw [← hy]; exact hne_o)
          (by rw [← hy]; exact hsh_o)
      exact hnot.2.elim (fun h => h hx) (fun h => h hy)
  -- Common invariants for BOTH branches (e' = e2 and e' < e2)
  have hblk2_zero' : ∀ j : Fin K'.n, seg' j ≠ 2 → (blk2' j).1 = 0 := fun j hj => m_inv.hblk2_zero (proj j) hj
  have hblk2_lo' : ∀ j : Fin K'.n, seg' j = 2 → r ≤ (blk2' j).1 := fun j hj => m_inv.hblk2_lo (proj j) hj
  have he2_par' : ∀ j : Fin K'.n, seg' j = 2 → (∀ j' : Fin K'.n, seg' j' = 2 → j ≤ j') →
      (k - (blk2' j).1) % 2 = (k + 1 - (r + 1)) % 2 := by
    intro j hj hmin_j
    have hj_eq : j = e2' := le_antisymm (hmin_j e2' he2'_seg) ((he2'_iff j).mp hj)
    rw [hj_eq]; dsimp only [blk2']; rw [he2'_proj]
    exact m_inv.he2_par e2 he2_seg (fun j' hj' => (he2_iff j').mp hj')
  have hA0_simple' : ∀ r' s' : K'.Position, r' ≠ s' → seg' r'.1 = 0 → seg' s'.1 = 0 → ¬ K'.SameShadow r' s' := by
    intro r' s' hne h0r h0s hsh'
    have hr : ¬ isNew r'.1 := fun h => by rw [hseg_new r'.1 h] at h0r; exact absurd h0r (by decide)
    have hs : ¬ isNew s'.1 := fun h => by rw [hseg_new s'.1 h] at h0s; exact absurd h0s (by decide)
    let rx : NonNew := ⟨r', fun h => hr (Or.inl h), fun h => hr (Or.inr h)⟩
    let sx : NonNew := ⟨s', fun h => hs (Or.inl h), fun h => hs (Or.inr h)⟩
    exact m_inv.hA0_simple _ _ (fun h => hne (congrArg Subtype.val (holdPos_inj h)))
      (by rw [holdPos_fst]; exact h0r) (by rw [holdPos_fst]; exact h0s) ((holdPos_sh rx sx).mp hsh')
  have hA2_simple' : ∀ r' s' : K'.Position, r' ≠ s' → seg' r'.1 = 2 → seg' s'.1 = 2 → ¬ K'.SameShadow r' s' := by
    intro r' s' hne h2r h2s hsh'
    have hr : ¬ isNew r'.1 := fun h => by rw [hseg_new r'.1 h] at h2r; exact absurd h2r (by decide)
    have hs : ¬ isNew s'.1 := fun h => by rw [hseg_new s'.1 h] at h2s; exact absurd h2s (by decide)
    let rx : NonNew := ⟨r', fun h => hr (Or.inl h), fun h => hr (Or.inr h)⟩
    let sx : NonNew := ⟨s', fun h => hs (Or.inl h), fun h => hs (Or.inr h)⟩
    exact m_inv.hA2_simple _ _ (fun h => hne (congrArg Subtype.val (holdPos_inj h)))
      (by rw [holdPos_fst]; exact h2r) (by rw [holdPos_fst]; exact h2s) ((holdPos_sh rx sx).mp hsh')
  have h01' : ∀ r' s' : K'.Position, seg' r'.1 = 0 → seg' s'.1 = 1 → K'.SameShadow r' s' → K'.Over r' s' := by
    intro r' s' h0r h1s hsh'
    have hne : r' ≠ s' := fun h => by rw [h] at h0r; rw [h0r] at h1s; exact absurd h1s (by decide)
    have hr : ¬ isNew r'.1 := fun h => by rw [hseg_new r'.1 h] at h0r; exact absurd h0r (by decide)
    by_cases hs : isNew s'.1
    · have hr_ne_e' : proj r'.1 ≠ e' := by
        intro hre'; have h0e' : seg e' = 0 := by rw [← hre']; exact h0r
        have hle : seg e ≤ seg e' := m_inv.hmono (show e.1 ≤ e'.1 by omega)
        rw [m_inv.hp_seg, h0e'] at hle; exact absurd hle (by decide)
      exact (hnew_other_ne1 r' s' hne hsh' hs hr_ne_e').2.1 h0r
    · let rx : NonNew := ⟨r', fun h => hr (Or.inl h), fun h => hr (Or.inr h)⟩
      let sx : NonNew := ⟨s', fun h => hs (Or.inl h), fun h => hs (Or.inr h)⟩
      exact (holdPos_over rx sx).mpr (m_inv.h01 _ _ (by rw [holdPos_fst]; exact h0r)
        (by rw [holdPos_fst]; exact h1s) ((holdPos_sh rx sx).mp hsh'))
  have h20' : ∀ r' s' : K'.Position, seg' r'.1 = 2 → seg' s'.1 = 0 → K'.SameShadow r' s' → K'.Over r' s' := by
    intro r' s' h2r h0s hsh'
    have hr : ¬ isNew r'.1 := fun h => by rw [hseg_new r'.1 h] at h2r; exact absurd h2r (by decide)
    have hs : ¬ isNew s'.1 := fun h => by rw [hseg_new s'.1 h] at h0s; exact absurd h0s (by decide)
    let rx : NonNew := ⟨r', fun h => hr (Or.inl h), fun h => hr (Or.inr h)⟩
    let sx : NonNew := ⟨s', fun h => hs (Or.inl h), fun h => hs (Or.inr h)⟩
    exact (holdPos_over rx sx).mpr (m_inv.h20 _ _ (by rw [holdPos_fst]; exact h2r)
      (by rw [holdPos_fst]; exact h0s) ((holdPos_sh rx sx).mp hsh'))
  have hnext_ov_par : if (k + 1 - (r + 1)) % 2 = 0 then K'.Over q_next p_next else K'.Over p_next q_next := by
    have h := hnext_ov; dsimp only [PushMode.isAbove, above] at h
    by_cases hpar : (k + 1 - (r + 1)) % 2 = 0
    · simp only [hpar, decide_true, ↓reduceIte] at h ⊢; exact h
    · simp only [hpar, decide_false, Bool.false_eq_true, ↓reduceIte] at h ⊢; exact h
  have h12_sign' : ∀ r' s' : K'.Position, seg' r'.1 = 1 → seg' s'.1 = 2 → K'.SameShadow r' s' →
      if (k - (blk2' s'.1).1) % 2 = 0 then K'.Over r' s' else K'.Over s' r' := by
    intro r' s' h1r h2s hsh'
    have hne : r' ≠ s' := fun h => by rw [h] at h1r; rw [h1r] at h2s; exact absurd h2s (by decide)
    have hs : ¬ isNew s'.1 := fun h => by rw [hseg_new s'.1 h] at h2s; exact absurd h2s (by decide)
    by_cases hr : isNew r'.1
    · by_cases hse' : proj s'.1 = e'
      · obtain ⟨hs'_eq, hr'_eq⟩ := (hnew_cls s' r' hne.symm (sameShadow_symm hsh') hr).2.2.1 hse'
        have he'_eq_e2 : e' = e2 := by
          have hge : e2 ≤ e' := (he2_iff e').mp (by rw [← hse']; exact h2s)
          exact le_antisymm (show e'.1 ≤ e2.1 by omega) hge
        have hpar_eq : (k - (blk2' s'.1).1) % 2 = (k + 1 - (r + 1)) % 2 := by
          dsimp only [blk2']; rw [hs'_eq, hp_next_proj', he'_eq_e2]
          exact m_inv.he2_par e2 he2_seg (fun j' hj' => (he2_iff j').mp hj')
        rw [hpar_eq, hs'_eq, hr'_eq]; exact hnext_ov_par
      · exact (hnew_other_ne1 s' r' hne.symm (sameShadow_symm hsh') hr hse').2.2 h2s
    · let rx : NonNew := ⟨r', fun h => hr (Or.inl h), fun h => hr (Or.inr h)⟩
      let sx : NonNew := ⟨s', fun h => hs (Or.inl h), fun h => hs (Or.inr h)⟩
      have hsign := m_inv.h12_sign (oldPos rx) (oldPos sx) (by rw [holdPos_fst]; exact h1r)
        (by rw [holdPos_fst]; exact h2s) ((holdPos_sh rx sx).mp hsh')
      have hblk_eq : blk2 (oldPos sx).1 = blk2' s'.1 := by rw [holdPos_fst]
      rw [hblk_eq] at hsign
      split_ifs at hsign ⊢
      · exact (holdPos_over rx sx).mpr hsign
      · exact (holdPos_over sx rx).mpr hsign
  -- Helper: non-moving A_1 self-crossings come from oldPos and satisfy ≤ r+1 and bad > good
  have hother_A1 : ∀ s₁' s₂' : K'.Position, s₁' ≠ s₂' → seg' s₁'.1 = 1 → seg' s₂'.1 = 1 →
      K'.SameShadow s₁' s₂' → (e' = e2 ∨ (s₁' ≠ p_next ∧ s₂' ≠ p_next)) →
      ∃ (h1 : (s₁'.1.cast hn').1 ≠ i.1 + 2 ∧ (s₁'.1.cast hn').1 ≠ i.1 + 3)
        (h2 : (s₂'.1.cast hn').1 ≠ i.1 + 2 ∧ (s₂'.1.cast hn').1 ≠ i.1 + 3),
        oldPos ⟨s₁', h1⟩ ≠ p_cur ∧ oldPos ⟨s₂', h2⟩ ≠ p_cur ∧
        oldPos ⟨s₁', h1⟩ ≠ oldPos ⟨s₂', h2⟩ ∧
        K.SameShadow (oldPos ⟨s₁', h1⟩) (oldPos ⟨s₂', h2⟩) ∧
        (blk' s₁'.1).1 ≤ r + 1 ∧
        (K'.Over s₁' s₂' → (k + 1 - (blk' s₁'.1).1) % 2 ≠ 0 ∧ (k + 1 - (blk' s₂'.1).1) % 2 = 0) := by
    intro s₁' s₂' hne h11 h12 hsh' hcond
    have hnot_new : ¬ isNew s₁'.1 ∧ ¬ isNew s₂'.1 := by
      have haux : ∀ a b : K'.Position, a ≠ b → seg' a.1 = 1 → seg' b.1 = 1 → K'.SameShadow a b →
          (e' = e2 ∨ a ≠ p_next) → ¬ isNew b.1 := by
        intro a b hab h1a _ hsh_ab ha_c hb
        by_cases hae' : proj a.1 = e'
        · rcases ha_c with heq2 | hne_pn
          · dsimp only [seg'] at h1a; rw [hae', heq2, he2_seg] at h1a; exact absurd h1a (by decide)
          · exact hne_pn ((hnew_cls a b hab hsh_ab hb).2.2.1 hae').1
        · exact (hnew_other_ne1 a b hab hsh_ab hb hae').1 h1a
      exact ⟨haux s₂' s₁' hne.symm h12 h11 (sameShadow_symm hsh') (hcond.imp id And.right),
             haux s₁' s₂' hne h11 h12 hsh' (hcond.imp id And.left)⟩
    have h1 : (s₁'.1.cast hn').1 ≠ i.1 + 2 ∧ (s₁'.1.cast hn').1 ≠ i.1 + 3 :=
      ⟨fun h => hnot_new.1 (Or.inl h), fun h => hnot_new.1 (Or.inr h)⟩
    have h2 : (s₂'.1.cast hn').1 ≠ i.1 + 2 ∧ (s₂'.1.cast hn').1 ≠ i.1 + 3 :=
      ⟨fun h => hnot_new.2 (Or.inl h), fun h => hnot_new.2 (Or.inr h)⟩
    have hne_sub : (⟨s₁', h1⟩ : NonNew) ≠ ⟨s₂', h2⟩ := fun h => hne (congrArg Subtype.val h)
    obtain ⟨hne_p1, hne_p2⟩ := hold_ne_pcur ⟨s₁', h1⟩ ⟨s₂', h2⟩ hne_sub hsh'
    have hne_o : oldPos ⟨s₁', h1⟩ ≠ oldPos ⟨s₂', h2⟩ := fun h => hne_sub (holdPos_inj h)
    have hsh_o : K.SameShadow (oldPos ⟨s₁', h1⟩) (oldPos ⟨s₂', h2⟩) := (holdPos_sh ⟨s₁', h1⟩ ⟨s₂', h2⟩).mp hsh'
    have hle_r := m_inv.hA1_other_le _ _ hne_o (by rw [holdPos_fst]; exact h11)
      (by rw [holdPos_fst]; exact h12) hsh_o hne_p1 hne_p2
    rw [holdPos_fst] at hle_r
    refine ⟨h1, h2, hne_p1, hne_p2, hne_o, hsh_o, hle_r, fun hov' => ?_⟩
    have hself := m_inv.hA1_other_self _ _ hne_o (by rw [holdPos_fst]; exact h11)
      (by rw [holdPos_fst]; exact h12) ((holdPos_over ⟨s₁', h1⟩ ⟨s₂', h2⟩).mp hov') hne_p1 hne_p2
    rw [holdPos_fst, holdPos_fst] at hself; exact hself
  -- Now split on e' = e2 vs e'.1 < e2.1
  refine ⟨K', seg', blk', blk2', hple', ?_⟩
  by_cases he2_hit : e' = e2
  · left
    have hready : Step2Ready k r K' seg' blk' blk2' :=
      ⟨hK', m_inv.hmono.comp hproj_mono, m_inv.hsurj.comp hproj_surj,
       m_inv.hblk_mono.comp hproj_mono, m_inv.hblk2_mono.comp hproj_mono,
       hblk2_zero', hblk2_lo', he2_par', hA0_simple', hA2_simple', h01', h20', h12_sign',
       fun s₁' s₂' hne h11 h12 hsh' => (hother_A1 s₁' s₂' hne h11 h12 hsh' (Or.inl he2_hit)).2.2.2.2.2.2.1,
       fun s₁' s₂' hne h11 h12 hov' => (hother_A1 s₁' s₂' hne h11 h12 hov'.1 (Or.inl he2_hit)).2.2.2.2.2.2.2 hov'⟩
    refine ⟨hready, ?_⟩
    let f_map : K'.Position → K.Position := fun s' =>
      if h : (s'.1.cast hn').1 ≠ i.1 + 2 ∧ (s'.1.cast hn').1 ≠ i.1 + 3 then oldPos ⟨s', h⟩ else p_cur
    apply Finset.card_le_card_of_injOn f_map
    · intro s₁' hs₁'
      obtain ⟨h11, hblk1, s₂', hne, h12, hsh'⟩ := mem_rCrossSet.mp hs₁'
      obtain ⟨h1, h2, hne_p1, _, hne_o, hsh_o, _, _⟩ := hother_A1 s₁' s₂' hne.symm h11 h12 hsh' (Or.inl he2_hit)
      simp only [f_map, dif_pos h1]
      exact Finset.mem_erase.mpr ⟨hne_p1, mem_rCrossSet.mpr ⟨by rw [holdPos_fst]; exact h11,
        by rw [holdPos_fst]; exact hblk1, oldPos ⟨s₂', h2⟩, hne_o.symm, by rw [holdPos_fst]; exact h12, hsh_o⟩⟩
    · intro a ha b hb hab
      obtain ⟨h1a, _, sa, hnea, h1sa, hsha⟩ := mem_rCrossSet.mp ha
      obtain ⟨h1b, _, sb, hneb, h1sb, hshb⟩ := mem_rCrossSet.mp hb
      obtain ⟨ha_sub, _⟩ := hother_A1 a sa hnea.symm h1a h1sa hsha (Or.inl he2_hit)
      obtain ⟨hb_sub, _⟩ := hother_A1 b sb hneb.symm h1b h1sb hshb (Or.inl he2_hit)
      simp only [f_map, dif_pos ha_sub, dif_pos hb_sub] at hab
      exact congrArg Subtype.val (holdPos_inj hab)
  · right
    have he'_lt_e2 : e'.1 < e2.1 := by
      have : e'.1 ≠ e2.1 := fun h => he2_hit (Fin.ext h)
      omega
    have he'_seg : seg e' = 1 := by
      have hge : seg e ≤ seg e' := m_inv.hmono (show e.1 ≤ e'.1 by omega)
      have hne2 : seg e' ≠ 2 := fun h => not_lt.mpr ((he2_iff e').mp h) he'_lt_e2
      rw [m_inv.hp_seg] at hge
      have hlt3 := (seg e').2
      apply Fin.ext; change 1 ≤ (seg e').1 at hge
      have hne2' : (seg e').1 ≠ 2 := fun h => hne2 (Fin.ext h)
      omega
    have hpn_val : p_next.1.1 = e'.1 + 5 := by
      have hgt : i.1 < (projK 5 i (p_next.1.cast hn')).1 := by
        change i.1 < (proj p_next.1).1; rw [hp_next_proj']; omega
      have hv := projK_eq_val_of_gt hgt
      change p_next.1.1 = (proj p_next.1).1 + 5 at hv
      rw [hv, hp_next_proj']
    have hqn_le : q_next.1.1 ≤ i.1 + 3 := by
      rcases hq_next_new with h | h <;> (simp only [Fin.val_cast] at h; omega)
    have hqp_lt' : q_next.1 < p_next.1 := show q_next.1.1 < p_next.1.1 by omega
    have hpn_seg : seg' p_next.1 = 1 := by dsimp only [seg']; rw [hp_next_proj']; exact he'_seg
    have hqn_seg : seg' q_next.1 = 1 := hseg_new q_next.1 hq_next_new
    have hA1_max' : ∀ s₁' s₂' : K'.Position, s₁' ≠ s₂' → seg' s₁'.1 = 1 → seg' s₂'.1 = 1 →
        K'.SameShadow s₁' s₂' → posVal K' s₁' ≤ posVal K' p_next := by
      intro s₁' s₂' hne h11 h12 hsh'
      by_cases h1eq : s₁' = p_next
      · rw [h1eq]
      · by_cases h2eq : s₂' = p_next
        · have h1qn : s₁' = q_next :=
            unique_partner hK' hp_next_ne hsh_next h1eq (by rw [← h2eq]; exact hsh')
          rw [h1qn]; exact le_of_lt (posVal_lt_iff.mpr (Or.inl hqp_lt'))
        · obtain ⟨h1, _, _, _, _, _, _, _⟩ := hother_A1 s₁' s₂' hne h11 h12 hsh' (Or.inr ⟨h1eq, h2eq⟩)
          obtain ⟨_, h2, _, _, hne_o, hsh_o, _, _⟩ := hother_A1 s₁' s₂' hne h11 h12 hsh' (Or.inr ⟨h1eq, h2eq⟩)
          have hle_old := m_inv.hA1_max (oldPos ⟨s₁', h1⟩) (oldPos ⟨s₂', h2⟩) hne_o
            (by rw [holdPos_fst]; exact h11) (by rw [holdPos_fst]; exact h12) hsh_o
          have hfst_le : (proj s₁'.1).1 ≤ e.1 := by
            rw [← holdPos_fst' ⟨s₁', h1⟩]; exact posVal_le_imp_fst_le hle_old
          have hs1_le : s₁'.1.1 ≤ (proj s₁'.1).1 + 5 := val_le_projK_add i (s₁'.1.cast hn')
          have hlt_fst : s₁'.1 < p_next.1 := show s₁'.1.1 < p_next.1.1 by omega
          exact le_of_lt (posVal_lt_iff.mpr (Or.inl hlt_fst))
    have hm_inv' : Step2MovingInv k r K' seg' blk' blk2' p_next q_next :=
      ⟨hK', m_inv.hmono.comp hproj_mono, m_inv.hsurj.comp hproj_surj,
       m_inv.hblk_mono.comp hproj_mono, m_inv.hblk2_mono.comp hproj_mono,
       hblk2_zero', hblk2_lo', he2_par', hA0_simple', hA2_simple', h01', h20', h12_sign',
       hpn_seg, hqn_seg, by dsimp only [blk']; rw [hproj_new q_next.1 hq_next_new]; exact m_inv.hq_blk_lt, hqp_lt', hnext_ov_par, hA1_max',
       fun s₁' s₂' hne h11 h12 hsh' h1ne h2ne =>
         (hother_A1 s₁' s₂' hne h11 h12 hsh' (Or.inr ⟨h1ne, h2ne⟩)).2.2.2.2.2.2.1,
       fun s₁' s₂' hne h11 h12 hov' h1ne h2ne =>
         (hother_A1 s₁' s₂' hne h11 h12 hov'.1 (Or.inr ⟨h1ne, h2ne⟩)).2.2.2.2.2.2.2 hov'⟩
    have hcard_erase : ((rCrossSet k (r + 1) K' hm_inv'.hdiag seg' blk').erase p_next).card ≤
        ((rCrossSet k (r + 1) K m_inv.hdiag seg blk).erase p_cur).card := by
      let f_map : K'.Position → K.Position := fun s' =>
        if h : (s'.1.cast hn').1 ≠ i.1 + 2 ∧ (s'.1.cast hn').1 ≠ i.1 + 3 then oldPos ⟨s', h⟩ else p_cur
      have hmem_non : ∀ s₁' ∈ (rCrossSet k (r + 1) K' hm_inv'.hdiag seg' blk').erase p_next,
          ∃ h1 : (s₁'.1.cast hn').1 ≠ i.1 + 2 ∧ (s₁'.1.cast hn').1 ≠ i.1 + 3,
            oldPos ⟨s₁', h1⟩ ∈ (rCrossSet k (r + 1) K m_inv.hdiag seg blk).erase p_cur := by
        intro s₁' hs₁'
        obtain ⟨hne_pn, hr_mem⟩ := Finset.mem_erase.mp hs₁'
        obtain ⟨h11, hblk1, s₂', hne, h12, hsh'⟩ := mem_rCrossSet.mp hr_mem
        have hs₂_ne_pn : s₂' ≠ p_next := by
          intro h2eq
          have h1qn : s₁' = q_next :=
            unique_partner hK' hp_next_ne hsh_next hne_pn (by rw [← h2eq]; exact hsh')
          rw [h1qn] at hblk1
          have hlt := hm_inv'.hq_blk_lt
          omega
        obtain ⟨h1, h2, hne_p1, _, hne_o, hsh_o, _, _⟩ :=
          hother_A1 s₁' s₂' hne.symm h11 h12 hsh' (Or.inr ⟨hne_pn, hs₂_ne_pn⟩)
        exact ⟨h1, Finset.mem_erase.mpr ⟨hne_p1, mem_rCrossSet.mpr
          ⟨by rw [holdPos_fst]; exact h11, by rw [holdPos_fst]; exact hblk1,
           oldPos ⟨s₂', h2⟩, hne_o.symm, by rw [holdPos_fst]; exact h12, hsh_o⟩⟩⟩
      apply Finset.card_le_card_of_injOn f_map
      · intro a ha; obtain ⟨ha_sub, hmem⟩ := hmem_non a ha; simp only [f_map, dif_pos ha_sub]; exact Finset.mem_coe.mpr hmem
      · intro a ha b hb hab
        obtain ⟨ha_sub, _⟩ := hmem_non a ha
        obtain ⟨hb_sub, _⟩ := hmem_non b hb
        simp only [f_map, dif_pos ha_sub, dif_pos hb_sub] at hab
        exact congrArg Subtype.val (holdPos_inj hab)
    exact ⟨p_next, q_next, hm_inv', e2', he2'_seg, he2'_iff, by omega, hcard_erase⟩


private lemma step2_push_one {k r : ℕ} :
    ∀ (d : ℕ) (K : Polygon) (seg : Fin K.n → Fin 3) (blk : Fin K.n → Fin (k + 2))
      (blk2 : Fin K.n → Fin (k + 1)) (p_cur q_cur : K.Position)
      (m_inv : Step2MovingInv k r K seg blk blk2 p_cur q_cur)
      (e2 : Fin K.n),
      seg e2 = 2 → (∀ j : Fin K.n, seg j = 2 ↔ e2 ≤ j) →
      e2.1 - p_cur.1.1 = d →
      ∃ (K' : Polygon) (seg' : Fin K'.n → Fin 3) (blk' : Fin K'.n → Fin (k + 2))
        (blk2' : Fin K'.n → Fin (k + 1)) (inv' : Step2Ready k r K' seg' blk' blk2'),
        PLEqv K K' ∧
        (rCrossSet k (r + 1) K' inv'.hdiag seg' blk').card ≤
          ((rCrossSet k (r + 1) K m_inv.hdiag seg blk).erase p_cur).card := by
  intro d
  induction d with
  | zero =>
    intro K seg blk blk2 p_cur q_cur m_inv e2 he2_seg _ hd
    exfalso
    have hlt := seg_lt_imp_val_lt m_inv.hmono (show seg p_cur.1 < seg e2 by rw [m_inv.hp_seg, he2_seg]; decide)
    omega
  | succ d ih =>
    intro K seg blk blk2 p_cur q_cur m_inv e2 he2_seg he2_iff hd
    obtain ⟨K₁, seg₁, blk₁, blk2₁, hple₁, hres⟩ := step2_hop_one m_inv he2_seg he2_iff
    rcases hres with ⟨inv₁, hle₁⟩ | ⟨p_next, q_next, m_inv₁, e2₁, he2₁_seg, he2₁_iff, hd₁, hle₁⟩
    · exact ⟨K₁, seg₁, blk₁, blk2₁, inv₁, hple₁, hle₁⟩
    · obtain ⟨K₂, seg₂, blk₂, blk2₂, inv₂, hple₂, hle₂⟩ :=
        ih K₁ seg₁ blk₁ blk2₁ p_next q_next m_inv₁ e2₁ he2₁_seg he2₁_iff (by omega)
      exact ⟨K₂, seg₂, blk₂, blk2₂, inv₂, Relation.EqvGen.trans _ K₁ _ hple₁ hple₂, le_trans hle₂ hle₁⟩

private lemma step2_clean_block_loop {k r : ℕ} (_hr : r ≤ k) :
    ∀ (m : ℕ) (K : Polygon) (seg : Fin K.n → Fin 3) (blk : Fin K.n → Fin (k + 2))
      (blk2 : Fin K.n → Fin (k + 1)) (inv : Step2Ready k r K seg blk blk2),
      (rCrossSet k (r + 1) K inv.hdiag seg blk).card ≤ m →
      ∃ (K' : Polygon) (seg' : Fin K'.n → Fin 3) (blk' : Fin K'.n → Fin (k + 2))
        (blk2' : Fin K'.n → Fin (k + 1)),
        PLEqv K K' ∧ Step2Inv k r K' seg' blk' blk2' := by
  intro m
  induction m with
  | zero =>
    intro K seg blk blk2 inv hcard
    refine ⟨K, seg, blk, blk2, Relation.EqvGen.refl _,
      ⟨inv.hdiag, inv.hmono, inv.hsurj, inv.hblk_mono, inv.hblk2_mono, inv.hblk2_zero,
       fun j hj => le_trans (min_le_right k r) (inv.hblk2_lo j hj),
       inv.hA0_simple, inv.hA2_simple, inv.h01, inv.h20, inv.h12_sign, ?_, inv.hA1_self⟩⟩
    intro p q hne h1p h1q hsh
    have hle := inv.hA1_le p q hne h1p h1q hsh
    have hne_r : (blk p.1).1 ≠ r + 1 := by
      intro heq
      have hmem : p ∈ rCrossSet k (r + 1) K inv.hdiag seg blk :=
        mem_rCrossSet.mpr ⟨h1p, heq, q, hne.symm, h1q, hsh⟩
      have hpos := Finset.card_pos.mpr ⟨p, hmem⟩
      omega
    omega
  | succ m ih =>
    intro K seg blk blk2 inv hcard
    by_cases hne_set : (rCrossSet k (r + 1) K inv.hdiag seg blk).Nonempty
    · obtain ⟨p₀, hp₀_mem, hp₀_max⟩ :=
        Finset.exists_max_image (rCrossSet k (r + 1) K inv.hdiag seg blk) (posVal K) hne_set
      obtain ⟨hp₀_seg, hp₀_blk, q₀, hq₀_ne, hq₀_seg, hsh₀⟩ := mem_rCrossSet.mp hp₀_mem
      have hq₀_blk_le : (blk q₀.1).1 ≤ r + 1 :=
        inv.hA1_le q₀ p₀ hq₀_ne hq₀_seg hp₀_seg (sameShadow_symm hsh₀)
      have hq₀_blk_ne : (blk q₀.1).1 ≠ r + 1 := by
        intro hEq
        rcases over_or_over hq₀_ne.symm hsh₀ with hov | hov
        · have ⟨h1, h2⟩ := inv.hA1_self p₀ q₀ hq₀_ne.symm hp₀_seg hq₀_seg hov
          rw [hp₀_blk] at h1; rw [hEq] at h2; exact h1 h2
        · have ⟨h1, h2⟩ := inv.hA1_self q₀ p₀ hq₀_ne hq₀_seg hp₀_seg hov
          rw [hEq] at h1; rw [hp₀_blk] at h2; exact h1 h2
      have hq₀_blk_lt : (blk q₀.1).1 < r + 1 := by omega
      have hqp_lt : q₀.1 < p₀.1 := by
        by_contra hge; push Not at hge
        have hle := inv.hblk_mono (show p₀.1 ≤ q₀.1 from hge)
        change (blk p₀.1).1 ≤ (blk q₀.1).1 at hle; omega
      have hcur_sign : if (k + 1 - (r + 1)) % 2 = 0 then K.Over q₀ p₀ else K.Over p₀ q₀ := by
        rcases over_or_over hq₀_ne.symm hsh₀ with hov | hov
        · have ⟨h1, _⟩ := inv.hA1_self p₀ q₀ hq₀_ne.symm hp₀_seg hq₀_seg hov
          rw [hp₀_blk] at h1; rw [if_neg h1]; exact hov
        · have ⟨_, h2⟩ := inv.hA1_self q₀ p₀ hq₀_ne hq₀_seg hp₀_seg hov
          rw [hp₀_blk] at h2; rw [if_pos h2]; exact hov
      have hA1_max : ∀ s₁ s₂ : K.Position, s₁ ≠ s₂ → seg s₁.1 = 1 → seg s₂.1 = 1 →
          K.SameShadow s₁ s₂ → posVal K s₁ ≤ posVal K p₀ := by
        intro s₁ s₂ hne h11 h12 hsh
        have hle_blk := inv.hA1_le s₁ s₂ hne h11 h12 hsh
        by_cases heq : (blk s₁.1).1 = r + 1
        · exact hp₀_max s₁ (mem_rCrossSet.mpr ⟨h11, heq, s₂, hne.symm, h12, hsh⟩)
        · have hlt_blk : (blk s₁.1).1 < (blk p₀.1).1 := by omega
          have hlt_fst : s₁.1 < p₀.1 := by
            by_contra hge; push Not at hge
            have := inv.hblk_mono (show p₀.1 ≤ s₁.1 from hge)
            change (blk p₀.1).1 ≤ (blk s₁.1).1 at this; omega
          exact le_of_lt (posVal_lt_iff.mpr (Or.inl hlt_fst))
      have hm_inv : Step2MovingInv k r K seg blk blk2 p₀ q₀ :=
        ⟨inv.hdiag, inv.hmono, inv.hsurj, inv.hblk_mono, inv.hblk2_mono, inv.hblk2_zero,
         inv.hblk2_lo, inv.he2_par, inv.hA0_simple, inv.hA2_simple, inv.h01, inv.h20, inv.h12_sign,
         hp₀_seg, hq₀_seg, hq₀_blk_lt, hqp_lt, hcur_sign, hA1_max,
         fun s₁ s₂ hne h11 h12 hsh _ _ => inv.hA1_le s₁ s₂ hne h11 h12 hsh,
         fun s₁ s₂ hne h11 h12 hov _ _ => inv.hA1_self s₁ s₂ hne h11 h12 hov⟩
      obtain ⟨e2, he2_seg, he2_iff⟩ := exists_first_seg2 inv.hmono inv.hsurj
      obtain ⟨K₁, seg₁, blk₁, blk2₁, inv₁, hple₁, hle₁⟩ :=
        step2_push_one (e2.1 - p₀.1.1) K seg blk blk2 p₀ q₀ hm_inv e2 he2_seg he2_iff rfl
      have hlt_card : (rCrossSet k (r + 1) K₁ inv₁.hdiag seg₁ blk₁).card <
          (rCrossSet k (r + 1) K inv.hdiag seg blk).card :=
        lt_of_le_of_lt hle₁ (Finset.card_erase_lt_of_mem hp₀_mem)
      obtain ⟨K₂, seg₂, blk₂, blk2₂, hple₂, hinv₂⟩ := ih K₁ seg₁ blk₁ blk2₁ inv₁ (by omega)
      exact ⟨K₂, seg₂, blk₂, blk2₂, Relation.EqvGen.trans _ K₁ _ hple₁ hple₂, hinv₂⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hne_set
      exact ih K seg blk blk2 inv (by rw [hne_set]; simp)

private lemma step2_clean_all {k : ℕ} :
    ∀ (r_max : ℕ), r_max ≤ k + 1 →
      ∀ (K : Polygon) (seg : Fin K.n → Fin 3) (blk : Fin K.n → Fin (k + 2))
        (blk2 : Fin K.n → Fin (k + 1)),
        Step2Inv k r_max K seg blk blk2 →
        ∃ (K' : Polygon) (seg' : Fin K'.n → Fin 3) (blk' : Fin K'.n → Fin (k + 2))
          (blk2' : Fin K'.n → Fin (k + 1)),
          PLEqv K K' ∧ Step2Inv k 0 K' seg' blk' blk2' := by
  intro r_max
  induction r_max with
  | zero =>
    intro _ K seg blk blk2 inv
    exact ⟨K, seg, blk, blk2, Relation.EqvGen.refl _, inv⟩
  | succ r ih =>
    intro hr K seg blk blk2 inv
    obtain ⟨K₁, seg₁, blk₁, blk2₁, hple₁, hready₁⟩ := step2_prep_stage (by omega) inv
    obtain ⟨K₂, seg₂, blk₂, blk2₂, hple₂, hinv₂⟩ :=
      step2_clean_block_loop (by omega) (rCrossSet k (r + 1) K₁ hready₁.hdiag seg₁ blk₁).card
        K₁ seg₁ blk₁ blk2₁ hready₁ (le_refl _)
    obtain ⟨K₃, seg₃, blk₃, blk2₃, hple₃, hinv₃⟩ := ih (by omega) K₂ seg₂ blk₂ blk2₂ hinv₂
    exact ⟨K₃, seg₃, blk₃, blk2₃,
      Relation.EqvGen.trans _ K₁ _ hple₁ (Relation.EqvGen.trans _ K₂ _ hple₂ hple₃), hinv₃⟩

theorem h2_solution : OMA.R_segment_number_three_nontrivial_knots_R1_H1_R1_H3_R1.H2 := by
  intro k Q seg f hQ hmono hsurj hself hov hf_mono hf_sign
  obtain ⟨Q₁, seg₁, blk₁, hple₁, hQ₁, hmono₁, hsurj₁, hblk₁_mono, hself₁, hov₁, hf_sign₁⟩ :=
    init_edge_blk k Q seg f hQ hmono hsurj hself hov hf_mono hf_sign
  have hinv1 : Step1Inv k Q₁ seg₁ blk₁ :=
    ⟨hQ₁, hmono₁, hsurj₁, hblk₁_mono,
     fun p q hne h0p h0q => hself₁ p q hne (by rw [h0p, h0q]),
     fun p q hne h2p h2q => hself₁ p q hne (by rw [h2p, h2q]),
     fun p q h1p h2q hsh => hov₁ p q (Or.inl ⟨h1p, h2q⟩) hsh,
     fun p q h2p h0q hsh => hov₁ p q (Or.inr ⟨h2p, h0q⟩) hsh,
     hf_sign₁,
     fun p q hne h1p h1q hov => (hself₁ p q hne (by rw [h1p, h1q]) hov.1).elim⟩
  obtain ⟨Q₂, seg₂, blk₂, inv₂, hple₂, h01₂⟩ :=
    step1_lift_bad (badSet Q₁ hinv1.hdiag seg₁).card Q₁ seg₁ blk₁ hinv1 (le_refl _)
  let blk2_init : Fin Q₂.n → Fin (k + 1) := fun j => if seg₂ j = 2 then ⟨k, by omega⟩ else ⟨0, by omega⟩
  have hblk2_mono : Monotone blk2_init := by
    intro a b hab
    dsimp only [blk2_init]
    split_ifs with ha hb hb
    · exact le_refl _
    · exfalso; have hle := inv₂.hmono hab; rw [ha] at hle
      have hlt := (seg₂ b).2; change 2 ≤ (seg₂ b).1 at hle
      exact hb (Fin.ext (by omega))
    · exact Fin.zero_le _
    · exact le_refl _
  have hinv2_init : Step2Inv k (k + 1) Q₂ seg₂ blk₂ blk2_init :=
    ⟨inv₂.hdiag, inv₂.hmono, inv₂.hsurj, inv₂.hblk_mono, hblk2_mono,
     fun j hj => by dsimp only [blk2_init]; rw [if_neg hj],
     fun j hj => by dsimp only [blk2_init]; rw [if_pos hj]; simp,
     inv₂.hA0_simple, inv₂.hA2_simple, h01₂, inv₂.h20,
     fun p q h1p h2q hsh => by
       have hval : (blk2_init q.1).1 = k := by dsimp only [blk2_init]; rw [if_pos h2q]
       rw [hval]; simp; exact inv₂.h12 p q h1p h2q hsh,
     fun p _ _ _ _ _ => by have := (blk₂ p.1).2; omega,
     inv₂.hA1_self⟩
  obtain ⟨Q', seg', blk', blk2', hple₃, hinv'⟩ :=
    step2_clean_all (k + 1) (le_refl _) Q₂ seg₂ blk₂ blk2_init hinv2_init
  refine ⟨Q', seg', fun p => blk2' p.1,
    Relation.EqvGen.trans _ Q₁ _ hple₁ (Relation.EqvGen.trans _ Q₂ _ hple₂ hple₃),
    hinv'.hdiag, hinv'.hmono, hinv'.hsurj, ?_, ?_, ?_, hinv'.h12_sign⟩
  · intro p q hne hseg hsh
    have hlt := (seg' p.1).2
    have hcases : seg' p.1 = 0 ∨ seg' p.1 = 1 ∨ seg' p.1 = 2 := by
      rcases (show (seg' p.1).1 = 0 ∨ (seg' p.1).1 = 1 ∨ (seg' p.1).1 = 2 by omega) with h | h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Or.inl (Fin.ext h))
      · exact Or.inr (Or.inr (Fin.ext h))
    rcases hcases with h0 | h1 | h2
    · exact hinv'.hA0_simple p q hne h0 (hseg.symm.trans h0) hsh
    · have hp0 : (blk' p.1).1 = 0 := Nat.eq_zero_of_le_zero (hinv'.hA1_le p q hne h1 (hseg.symm.trans h1) hsh)
      have hq0 : (blk' q.1).1 = 0 := Nat.eq_zero_of_le_zero (hinv'.hA1_le q p hne.symm (hseg.symm.trans h1) h1 (sameShadow_symm hsh))
      rcases over_or_over hne hsh with hov | hov
      · have ⟨ha, hb⟩ := hinv'.hA1_self p q hne h1 (hseg.symm.trans h1) hov
        rw [hp0] at ha; rw [hq0] at hb; exact ha hb
      · have ⟨ha, hb⟩ := hinv'.hA1_self q p hne.symm (hseg.symm.trans h1) h1 hov
        rw [hq0] at ha; rw [hp0] at hb; exact ha hb
    · exact hinv'.hA2_simple p q hne h2 (hseg.symm.trans h2) hsh
  · rintro p q (⟨h0, h1⟩ | ⟨h2, h0⟩) hsh
    · exact hinv'.h01 p q h0 h1 hsh
    · exact hinv'.h20 p q h2 h0 hsh
  · intro p q hle
    exact hinv'.hblk2_mono (posVal_le_imp_fst_le hle)


end OMA.P_segment_number_three_nontrivial_knots_R1_H1_R1_H3_R1_H2

theorem OMA.solution : OMA.R_segment_number_three_nontrivial_knots_R1_H1_R1_H3_R1.H2 :=
  OMA.P_segment_number_three_nontrivial_knots_R1_H1_R1_H3_R1_H2.h2_solution
