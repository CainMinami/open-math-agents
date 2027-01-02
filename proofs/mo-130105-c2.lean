import OMAStatements.S_mo_130105_c2

open OMA.S_mo_130105_c2

private lemma dist_le_iff_inner {d : ℕ} (x y z : EuclideanSpace ℝ (Fin d)) :
    dist x y ≤ dist x z ↔ inner ℝ (x - y) (x - y) ≤ inner ℝ (x - z) (x - z) := by
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, ← dist_eq_norm, ← dist_eq_norm]
  exact (sq_le_sq₀ dist_nonneg dist_nonneg).symm

private lemma mem_lattice {d : ℕ} (b : Fin d → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ lattice b ↔ x ∈ Submodule.span ℤ (Set.range b) := Iff.rfl

/-- If `u = v + 2 w` with `v + w` in the lattice, the cells of `u` and `v` do not meet unless `w = 0`. -/
private lemma parity_disjoint {d : ℕ} (L : Set (EuclideanSpace ℝ (Fin d)))
    (u v w x : EuclideanSpace ℝ (Fin d)) (hm : v + w ∈ L) (huv : u = v + w + w)
    (hxu : x ∈ voronoiCell L u) (hxv : x ∈ voronoiCell L v) : w = 0 := by
  have h1 := (dist_le_iff_inner x u (v + w)).mp (hxu _ hm)
  have h2 := (dist_le_iff_inner x v (v + w)).mp (hxv _ hm)
  have e1 : x - u = (x - v) - w - w := by rw [huv]; abel
  have e2 : x - (v + w) = (x - v) - w := by abel
  rw [e1, e2] at h1
  rw [e2] at h2
  set a := x - v
  simp only [inner_sub_left, inner_sub_right, real_inner_comm a w] at h1 h2
  have hw : inner ℝ w w ≤ 0 := by linarith
  have hw0 : inner ℝ w w = 0 := le_antisymm hw real_inner_self_nonneg
  exact inner_self_eq_zero.mp hw0

private lemma upper_colouring (d : ℕ) (b : Fin d → EuclideanSpace ℝ (Fin d))
    (hb : LinearIndependent ℝ b) :
    ∃ c : EuclideanSpace ℝ (Fin d) → Fin (2 ^ d), IsColouring (lattice b) c := by
  classical
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    refine ⟨fun _ => 0, ?_⟩
    intro u _ v _ hadj
    exact absurd (Subsingleton.elim u v) hadj.1
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let B := basisOfLinearIndependentOfCardEqFinrank hb (by simp)
  have hB : ∀ i, B i = b i := fun i => by simp [B]
  let c : EuclideanSpace ℝ (Fin d) → Fin (2 ^ d) :=
    fun x => finFunctionFinEquiv (fun i => ((⌊B.repr x i⌋ : ℤ) : ZMod 2))
  refine ⟨c, ?_⟩
  intro u hu v hv hadj hc
  obtain ⟨huv, ⟨x, hxu, hxv⟩, -⟩ := hadj
  obtain ⟨nu, hnu⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp ((mem_lattice b u).mp hu)
  obtain ⟨nv, hnv⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp ((mem_lattice b v).mp hv)
  have hrepr : ∀ (n : Fin d → ℤ) i, B.repr (∑ j, n j • b j) i = n i := by
    intro n i
    have : (∑ j, n j • b j) = ∑ j, ((n j : ℝ)) • B j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hB, Int.cast_smul_eq_zsmul]
    rw [this, B.repr_sum_self]
  have hcu : ∀ i, ((nu i : ℤ) : ZMod 2) = ((nv i : ℤ) : ZMod 2) := by
    intro i
    have h := congrFun (finFunctionFinEquiv.injective hc) i
    rw [← hnu, ← hnv, hrepr, hrepr, Int.floor_intCast, Int.floor_intCast] at h
    exact h
  have hq : ∀ i, ∃ q : ℤ, nu i = nv i + 2 * q := by
    intro i
    have := (ZMod.intCast_eq_intCast_iff_dvd_sub (nv i) (nu i) 2).mp (hcu i).symm
    obtain ⟨q, hq⟩ := this
    exact ⟨q, by omega⟩
  choose q hq using hq
  let w : EuclideanSpace ℝ (Fin d) := ∑ j, q j • b j
  have hwmem : w ∈ Submodule.span ℤ (Set.range b) :=
    (Submodule.mem_span_range_iff_exists_fun ℤ).mpr ⟨q, rfl⟩
  have huw : u = v + w + w := by
    rw [← hnu, ← hnv]
    simp only [w, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hq j, add_smul, mul_smul, two_smul]
    abel
  have hm : v + w ∈ lattice b := (mem_lattice b _).mpr
    (Submodule.add_mem _ ((mem_lattice b v).mp hv) hwmem)
  have hw0 := parity_disjoint (lattice b) u v w x hm huw hxu hxv
  apply huv
  rw [huw, hw0]
  simp

private noncomputable def tt (d : ℕ) : ℝ := (Real.sqrt (d + 1) - 1) / d

private lemma tt_facts (d : ℕ) (hd : 1 ≤ d) : 0 ≤ tt d ∧ (d : ℝ) * tt d ^ 2 + 2 * tt d = 1 := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hs : Real.sqrt (d + 1) ^ 2 = d + 1 := Real.sq_sqrt (by positivity)
  have hs1 : 1 ≤ Real.sqrt (d + 1) := by
    exact Real.one_le_sqrt.mpr (by linarith)
  constructor
  · unfold tt
    apply div_nonneg <;> linarith
  · unfold tt
    field_simp
    nlinarith [hs]

private noncomputable def bb (d : ℕ) (i : Fin d) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun j => (if j = i then (1 : ℝ) else 0) + tt d)

private lemma bb_apply (d : ℕ) (i j : Fin d) : (bb d i).ofLp j = (if j = i then (1 : ℝ) else 0) + tt d :=
  rfl

private lemma inner_bb (d : ℕ) (hd : 1 ≤ d) (i j : Fin d) :
    inner ℝ (bb d i) (bb d j) = (if i = j then (1 : ℝ) else 0) + 1 := by
  obtain ⟨_, ht⟩ := tt_facts d hd
  rw [PiLp.inner_apply]
  simp only [bb_apply, RCLike.inner_apply, conj_trivial]
  have h : ∀ x : Fin d, ((if x = j then (1 : ℝ) else 0) + tt d) * ((if x = i then (1 : ℝ) else 0) + tt d)
      = (if x = i then ((if i = j then (1 : ℝ) else 0) + tt d) else 0)
        + tt d * (if x = j then (1 : ℝ) else 0) + tt d ^ 2 := by
    intro x
    by_cases hxi : x = i
    · subst hxi
      by_cases hxj : x = j
      · subst hxj; simp; ring
      · simp [hxj]; ring
    · by_cases hxj : x = j
      · subst hxj; simp [hxi]; ring
      · simp [hxi, hxj]; ring
  rw [Finset.sum_congr rfl (fun x _ => h x)]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', ← Finset.mul_sum,
    Finset.sum_ite_eq']
  simp only [Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  linear_combination ht

private lemma bb_linearIndependent (d : ℕ) (hd : 1 ≤ d) : LinearIndependent ℝ (bb d) := by
  obtain ⟨ht0, _⟩ := tt_facts d hd
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hcoord : ∀ j, g j + tt d * ∑ i, g i = 0 := by
    intro j
    have := congrArg (fun z : EuclideanSpace ℝ (Fin d) => z.ofLp j) hg
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, bb_apply,
      smul_eq_mul, WithLp.ofLp_zero, Pi.zero_apply, mul_add, mul_ite, mul_one, mul_zero,
      Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true] at this
    rw [← Finset.sum_mul] at this
    linarith [this]
  have hS : ∑ i, g i = 0 := by
    have hsum := Finset.sum_congr rfl (fun j (_ : j ∈ Finset.univ) => hcoord j)
    rw [Finset.sum_add_distrib] at hsum
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    have : (∑ i, g i) * (1 + d * tt d) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · nlinarith
  intro i
  have := hcoord i
  rw [hS, mul_zero, add_zero] at this
  exact this

private lemma inner_vecZ (d : ℕ) (hd : 1 ≤ d) (n n' : Fin d → ℤ) :
    inner ℝ (∑ i, n i • bb d i) (∑ j, n' j • bb d j)
      = (((∑ i, n i * n' i) + (∑ i, n i) * (∑ j, n' j) : ℤ) : ℝ) := by
  simp only [sum_inner, inner_sum, ← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_left,
    real_inner_smul_right, inner_bb d hd]
  push_cast
  simp only [mul_add, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, if_true, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  congr 1
  · exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
  · exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => mul_comm _ _))

private lemma two_le_sq_sum (d : ℕ) (n : Fin d → ℤ) (hn : n ≠ 0) :
    2 ≤ (∑ i, n i * n i) + (∑ i, n i) * (∑ i, n i) := by
  obtain ⟨i, hi⟩ : ∃ i, n i ≠ 0 := by
    by_contra h
    push Not at h
    exact hn (funext h)
  have hnn : ∀ j, 0 ≤ n j * n j := fun j => mul_self_nonneg _
  have h1 : 1 ≤ ∑ j, n j * n j := by
    have : n i * n i ≤ ∑ j, n j * n j :=
      Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ i)
    have : 1 ≤ n i * n i := by
      rcases lt_or_gt_of_ne hi with h | h <;> nlinarith
    linarith
  have hsq : 0 ≤ (∑ j, n j) * (∑ j, n j) := mul_self_nonneg _
  by_cases h2 : 2 ≤ ∑ j, n j * n j
  · linarith
  · have hone : ∑ j, n j * n j = 1 := by omega
    have hpar : ((∑ j, n j : ℤ) : ZMod 2) = ((∑ j, n j * n j : ℤ) : ZMod 2) := by
      push_cast
      refine Finset.sum_congr rfl fun j _ => ?_
      generalize ((n j : ℤ) : ZMod 2) = x
      fin_cases x <;> rfl
    rw [hone] at hpar
    have hne : ∑ j, n j ≠ 0 := by
      intro h0
      rw [h0] at hpar
      exact absurd hpar (by decide)
    have : 1 ≤ (∑ j, n j) * (∑ j, n j) := by
      rcases lt_or_gt_of_ne hne with h | h <;> nlinarith
    linarith

private lemma lat_int (d : ℕ) (hd : 1 ≤ d) (u w : EuclideanSpace ℝ (Fin d))
    (hu : u ∈ Submodule.span ℤ (Set.range (bb d))) (hw : w ∈ Submodule.span ℤ (Set.range (bb d))) :
    ∃ z : ℤ, inner ℝ u w = z := by
  obtain ⟨n, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hu
  obtain ⟨n', rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hw
  exact ⟨_, inner_vecZ d hd n n'⟩

private lemma lat_two (d : ℕ) (hd : 1 ≤ d) (u : EuclideanSpace ℝ (Fin d))
    (hu : u ∈ Submodule.span ℤ (Set.range (bb d))) (hu0 : u ≠ 0) : 2 ≤ inner ℝ u u := by
  obtain ⟨n, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hu
  have hn : n ≠ 0 := by
    rintro rfl
    simp at hu0
  rw [inner_vecZ d hd n n]
  exact_mod_cast two_le_sq_sum d n hn

private lemma adjacent_of_min (d : ℕ) (hd : 1 ≤ d) (S : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    (hint : ∀ u ∈ S, ∀ w ∈ S, ∃ z : ℤ, inner ℝ u w = z)
    (htwo : ∀ u ∈ S, u ≠ 0 → 2 ≤ inner ℝ u u)
    (p q : EuclideanSpace ℝ (Fin d)) (hp : p ∈ S) (hq : q ∈ S)
    (hpq : inner ℝ (q - p) (q - p) = 2) :
    Adjacent (S : Set (EuclideanSpace ℝ (Fin d))) p q := by
  set v := q - p with hvdef
  have hvS : v ∈ S := S.sub_mem hq hp
  have hv0 : v ≠ 0 := by
    intro h; rw [h] at hpq; simp at hpq
  have hqv : q = p + v := by rw [hvdef]; abel
  -- points near the midpoint
  have hnear : ∀ y : EuclideanSpace ℝ (Fin d), inner ℝ y v = 0 → inner ℝ y y ≤ 1 / 64 →
      p + (1 / 2 : ℝ) • v + y ∈ voronoiCell (S : Set _) p ∩ voronoiCell (S : Set _) q := by
    intro y hyv hyy
    set x := p + (1 / 2 : ℝ) • v + y with hx
    have hcore : ∀ w ∈ S, inner ℝ (x - p) (x - p) ≤ inner ℝ (x - w) (x - w) ∧
        inner ℝ (x - q) (x - q) ≤ inner ℝ (x - w) (x - w) := by
      intro w hw
      set u := w - p with hudef
      have huS : u ∈ S := S.sub_mem hw hp
      have e1 : x - p = (1 / 2 : ℝ) • v + y := by rw [hx]; abel
      have e2 : x - q = y - (1 / 2 : ℝ) • v := by rw [hx, hqv]; module
      have e3 : x - w = (1 / 2 : ℝ) • v + y - u := by rw [hx, hudef]; abel
      rw [e1, e2, e3]
      have hyv' : inner ℝ v y = 0 := by rw [real_inner_comm]; exact hyv
      simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
        real_inner_smul_left, real_inner_smul_right, hyv, hyv', hpq, real_inner_comm u v,
        real_inner_comm u y]
      set B := inner ℝ u u
      set C := inner ℝ u v
      set D := inner ℝ u y
      set Y := inner ℝ y y
      -- the needed fact: C ≤ B - 2 D
      have hkey : 0 ≤ B - C - 2 * D := by
        have hamgm : 0 ≤ inner ℝ ((8 : ℝ) • y - u) ((8 : ℝ) • y - u) := real_inner_self_nonneg
        simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
          real_inner_comm u y] at hamgm
        have huv : 0 ≤ inner ℝ (u - v) (u - v) := real_inner_self_nonneg
        simp only [inner_sub_left, inner_sub_right, hpq, real_inner_comm u v] at huv
        by_cases hu0 : u = 0
        · have : B = 0 := by simp [B, hu0]
          have hC : C = 0 := by simp [C, hu0]
          have hD : D = 0 := by simp [D, hu0]
          linarith
        by_cases huv' : u = v
        · have hB : B = 2 := by simp only [B, huv', hpq]
          have hC : C = 2 := by simp only [C, huv', hpq]
          have hD : D = 0 := by simp only [D, huv', hyv']
          linarith
        have hB2 : 2 ≤ B := htwo u huS hu0
        obtain ⟨zB, hzB⟩ := hint u huS u huS
        obtain ⟨zC, hzC⟩ := hint u huS v hvS
        have hz1 : (1 : ℝ) ≤ B - C := by
          by_contra hlt
          push Not at hlt
          have hge : (0 : ℝ) ≤ B - C := by linarith
          have hz : zB - zC < 1 := by
            have : ((zB - zC : ℤ) : ℝ) < 1 := by push_cast; rw [← hzB, ← hzC]; exact hlt
            exact_mod_cast this
          have hz' : 0 ≤ zB - zC := by
            have : (0 : ℝ) ≤ ((zB - zC : ℤ) : ℝ) := by push_cast; rw [← hzB, ← hzC]; exact hge
            exact_mod_cast this
          have hz0 : zB - zC = 0 := by omega
          have hBC : B = C := by
            have : ((zB - zC : ℤ) : ℝ) = 0 := by rw [hz0]; simp
            push_cast at this
            simp only [B, C]
            rw [hzB, hzC]
            linarith
          have hB : B = 2 := by linarith
          have h0 : inner ℝ (u - v) (u - v) = 0 := by
            simp only [inner_sub_left, inner_sub_right, hpq, real_inner_comm u v]
            linarith
          exact huv' (sub_eq_zero.mp (inner_self_eq_zero.mp h0))
        by_cases hB7 : B ≤ 7
        · nlinarith
        · nlinarith
      constructor <;> linarith
    constructor
    · intro w hw
      rw [dist_le_iff_inner]
      exact (hcore w hw).1
    · intro w hw
      rw [dist_le_iff_inner]
      exact (hcore w hw).2
  -- every point of the intersection lies on the bisector
  have hbis : ∀ x ∈ voronoiCell (S : Set _) p ∩ voronoiCell (S : Set _) q,
      inner ℝ (x - p) v = 1 := by
    rintro x ⟨hxp, hxq⟩
    have h1 := (dist_le_iff_inner x p q).mp (hxp q hq)
    have h2 := (dist_le_iff_inner x q p).mp (hxq p hp)
    have e : x - q = (x - p) - v := by rw [hqv]; abel
    rw [e] at h1 h2
    set a := x - p
    simp only [inner_sub_left, inner_sub_right, hpq] at h1 h2
    have hc : inner ℝ v a = inner ℝ a v := real_inner_comm a v
    linarith
  have hspan : vectorSpan ℝ (voronoiCell (S : Set _) p ∩ voronoiCell (S : Set _) q)
      = (ℝ ∙ v)ᗮ := by
    apply le_antisymm
    · rw [vectorSpan_def]
      apply Submodule.span_le.mpr
      rintro z ⟨x1, hx1, x2, hx2, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right]
      show inner ℝ v (x1 - x2) = 0
      have a1 := hbis x1 hx1
      have a2 := hbis x2 hx2
      have : x1 - x2 = (x1 - p) - (x2 - p) := by abel
      rw [this, inner_sub_right, real_inner_comm (x1 - p) v, real_inner_comm (x2 - p) v, a1, a2]
      ring
    · intro y hy
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hy
      set c : ℝ := 1 / (8 * (‖y‖ + 1)) with hc
      have hcpos : 0 < c := by positivity
      have hyv : inner ℝ (c • y) v = 0 := by
        rw [real_inner_smul_left, real_inner_comm, hy, mul_zero]
      have hyy : inner ℝ (c • y) (c • y) ≤ 1 / 64 := by
        rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
        have hn := norm_nonneg y
        have hcy : c * ‖y‖ ≤ 1 / 8 := by
          rw [hc, div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
        have hcy0 : 0 ≤ c * ‖y‖ := by positivity
        nlinarith
      have m1 := hnear (c • y) hyv hyy
      have m0 := hnear 0 (by simp) (by simp)
      have hmem := vsub_mem_vectorSpan ℝ m1 m0
      rw [vsub_eq_sub, add_zero, add_sub_cancel_left] at hmem
      have : y = c⁻¹ • (c • y) := by rw [smul_smul, inv_mul_cancel₀ hcpos.ne', one_smul]
      rw [this]
      exact Submodule.smul_mem _ _ hmem
  refine ⟨?_, ⟨_, hnear 0 (by simp) (by simp)⟩, ?_⟩
  · intro h; apply hv0; rw [hvdef, h, sub_self]
  · rw [hspan]
    have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = (d - 1) + 1) :=
      ⟨by rw [finrank_euclideanSpace_fin]; omega⟩
    exact Submodule.finrank_orthogonal_span_singleton hv0

private lemma lower_bound (d : ℕ) (hd : 1 ≤ d) (k : ℕ)
    (c : EuclideanSpace ℝ (Fin d) → Fin k) (hc : IsColouring (lattice (bb d)) c) : d + 1 ≤ k := by
  classical
  set S := Submodule.span ℤ (Set.range (bb d))
  have hint : ∀ u ∈ S, ∀ w ∈ S, ∃ z : ℤ, inner ℝ u w = z := fun u hu w hw => lat_int d hd u w hu hw
  have htwo : ∀ u ∈ S, u ≠ 0 → 2 ≤ inner ℝ u u := fun u hu h0 => lat_two d hd u hu h0
  let P : Fin (d + 1) → EuclideanSpace ℝ (Fin d) := Fin.cases 0 (fun i => bb d i)
  have hPS : ∀ i, P i ∈ S := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact S.zero_mem
    · exact Submodule.subset_span ⟨j, rfl⟩
  have hPd : ∀ i j, i ≠ j → inner ℝ (P j - P i) (P j - P i) = 2 := by
    intro i j hij
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact absurd rfl hij
      | succ j =>
        simp only [P, Fin.cases_zero, Fin.cases_succ, sub_zero, inner_bb d hd]
        simp; norm_num
    | succ i =>
      induction j using Fin.cases with
      | zero =>
        simp only [P, Fin.cases_zero, Fin.cases_succ, zero_sub, inner_neg_left, inner_neg_right,
          neg_neg, inner_bb d hd]
        simp; norm_num
      | succ j =>
        have hij' : i ≠ j := fun h => hij (by rw [h])
        simp only [P, Fin.cases_succ, inner_sub_left, inner_sub_right, inner_bb d hd]
        simp [hij', Ne.symm hij']
        norm_num
  have hinj : Function.Injective (c ∘ P) := by
    intro i j hcij
    by_contra hij
    have hadj := adjacent_of_min d hd S hint htwo (P i) (P j) (hPS i) (hPS j) (hPd i j hij)
    exact hc (P i) (hPS i) (P j) (hPS j) hadj hcij
  have := Fintype.card_le_of_injective _ hinj
  simpa using this

theorem OMA.solution : type_of% @OMA.S_mo_130105_c2.main := by
  refine ⟨fun d b hb => upper_colouring d b hb, ?_⟩
  intro d hd k h
  obtain ⟨c, hc⟩ := h (bb d) (bb_linearIndependent d hd)
  exact lower_bound d hd k c hc
