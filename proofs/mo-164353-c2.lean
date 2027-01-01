import OMAStatements.S_mo_164353_c2

open Polynomial Metric OMA.S_mo_164353_c2

namespace GridProof

variable {a b : ℝ} {d : ℕ}

private theorem finitePoly (n : ℕ) : FiniteDimensional ℝ (degreeLE ℝ (n : WithBot ℕ)) := by
  have h : degreeLE ℝ (n : WithBot ℕ) = degreeLT ℝ (n+1) := by
    ext p
    rw [mem_degreeLE, mem_degreeLT]
    cases p.degree with
    | bot => simp
    | coe m => exact WithBot.coe_le_coe.trans (Nat.lt_succ_iff.symm.trans WithBot.coe_lt_coe.symm)
  rw [h]
  exact (degreeLTEquiv ℝ (n+1)).symm.finiteDimensional

private theorem solve (f : ℝ → ℝ) (S : Finset (Set.Icc a b)) :
    ∃ p r, Fit f d S p r := by
  let L : degreeLE ℝ (d : WithBot ℕ) →ₗ[ℝ] (↥S → ℝ) :=
    { toFun := fun p x => p.val.eval x.val.val
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp [eval_smul] }
  let F : ↥S → ℝ := fun x => f x.val.val
  obtain ⟨_, ⟨p, rfl⟩, hp⟩ := L.range.closed_of_finiteDimensional.exists_infDist_eq_dist
    ⟨0, L.range.zero_mem⟩ F
  refine ⟨p.val, dist F (L p), natDegree_le_iff_degree_le.mpr (mem_degreeLE.mp p.property),
    dist_nonneg, ?_, ?_⟩
  · intro x hx
    rw [dist_eq_norm]
    exact norm_le_pi_norm (F - L p) ⟨x,hx⟩
  · intro q hq t ht h
    let Q : degreeLE ℝ (d : WithBot ℕ) := ⟨q, mem_degreeLE.mpr (natDegree_le_iff_degree_le.mp hq)⟩
    rw [← hp]
    refine (infDist_le_dist_of_mem (show L Q ∈ L.range from ⟨Q,rfl⟩)).trans ?_
    rw [dist_eq_norm, pi_norm_le_iff_of_nonneg ht]
    intro x
    exact h x.val x.property

noncomputable def restrictPoly (a b : ℝ) (d : ℕ) :
    degreeLE ℝ (d : WithBot ℕ) →ₗ[ℝ] C(Set.Icc a b, ℝ) :=
  { toFun := fun p => ⟨fun x => p.val.eval x.val, p.val.continuous.comp continuous_subtype_val⟩
    map_add' := by intros; ext; simp
    map_smul' := by intros; ext; simp [eval_smul] }

private theorem control (V : Submodule ℝ C(Set.Icc a b, ℝ)) [FiniteDimensional ℝ V]
    (B e : ℝ) (hB : 0 ≤ B) (he : 0 < e) :
    ∃ δ > 0, ∀ S : Finset (Set.Icc a b), Mesh S δ →
      ∀ g : V, ∀ r : ℝ, 0 ≤ r → r ≤ B →
        (∀ y ∈ S, |g.val y| ≤ r) → ‖g.val‖ ≤ r + e := by
  let := FiniteDimensional.proper_real V
  let K := closedBall (0 : V) (B + 2*e)
  let ev : V × Set.Icc a b → ℝ := fun z => z.1.val z.2
  have hc : Continuous ev := by unfold ev; fun_prop
  have hu := ((isCompact_closedBall (0 : V) (B + 2*e)).prod
    (isCompact_univ (X := Set.Icc a b))).uniformContinuousOn_of_continuous hc.continuousOn
  obtain ⟨δ,hδ,H⟩ := Metric.uniformContinuousOn_iff.mp hu e he
  refine ⟨δ,hδ,?_⟩
  intro S hS g r hr hrB hg
  have small (w : V) (hw : ‖w‖ ≤ B + 2*e) (hs : ∀ y ∈ S, |w.val y| ≤ r) :
      ‖w.val‖ ≤ r + e := by
    apply (w.val.norm_le (by positivity : 0 ≤ r + e)).mpr
    intro x
    obtain ⟨y,hy,hxy⟩ := hS x
    have hw' : w ∈ K := by simpa [K, mem_closedBall] using hw
    have ht := H (w,x) ⟨hw',Set.mem_univ _⟩ (w,y) ⟨hw',Set.mem_univ _⟩
      (by simpa [Prod.dist_eq,hδ] using hxy)
    change dist (w.val x) (w.val y) < e at ht
    rw [Real.dist_eq] at ht
    rw [Real.norm_eq_abs]
    rcases abs_le.mp (hs y hy) with ⟨h1,h2⟩
    rcases abs_lt.mp ht with ⟨h3,h4⟩
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  by_cases h : ‖g‖ ≤ B + 2*e
  · exact small g h hg
  have hpos : 0 < ‖g‖ := by linarith
  let c := (B + 2*e) / ‖g‖
  have hc0 : 0 ≤ c := by unfold c; positivity
  have hc1 : c ≤ 1 := (div_le_one hpos).mpr (by linarith)
  have hn : ‖c • g‖ = B + 2*e := by
    change ‖c • g.val‖ = B + 2*e
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc0]
    exact div_mul_cancel₀ _ hpos.ne'
  have hw := small (c • g) hn.le (by
    intro y hy
    change |c * g.val y| ≤ r
    rw [abs_mul, abs_of_nonneg hc0]
    exact (mul_le_of_le_one_left (abs_nonneg _) hc1).trans (hg y hy))
  change ‖c • g‖ ≤ r + e at hw
  linarith

private theorem shift {f : ℝ → ℝ} {S : Finset (Set.Icc a b)} {p : ℝ[X]} {r ε : ℝ}
    (he : 0 < ε) (hp : Fit f d S p r)
    (h : ∀ x ∈ Set.Icc a b, |f x - p.eval x| ≤ r + ε / 4) :
    OptimalWithin f a b d ε (p - C (r + ε / 2)) (p + C (r + ε / 2)) := by
  obtain ⟨hd,_,_,best⟩ := hp
  refine ⟨(natDegree_sub_le ..).trans (max_le hd (by simp)),
    (natDegree_add_le ..).trans (max_le hd (by simp)), ?_, ?_⟩
  · intro x hx
    obtain ⟨h1,h2⟩ := abs_le.mp (h x hx)
    simp only [eval_sub, eval_add, eval_C]
    constructor <;> linarith
  intro q hq E hE
  constructor
  · intro hq' x hx
    have hr := best (q + C (E/2)) ((natDegree_add_le ..).trans (max_le hq (by simp)))
      (E/2) (by positivity) (by
        intro y _
        obtain ⟨h1,h2⟩ := hq' y y.property
        rw [eval_add, eval_C]
        exact abs_le.mpr ⟨by linarith, by linarith⟩)
    rw [eval_sub, eval_C]
    linarith [(abs_le.mp (h x hx)).2]
  · intro hq' x hx
    have hr := best (q - C (E/2)) ((natDegree_sub_le ..).trans (max_le hq (by simp)))
      (E/2) (by positivity) (by
        intro y _
        obtain ⟨h1,h2⟩ := hq' y y.property
        rw [eval_sub, eval_C]
        exact abs_le.mpr ⟨by linarith, by linarith⟩)
    rw [eval_add, eval_C]
    linarith [(abs_le.mp (h x hx)).1]

end GridProof

open GridProof

theorem OMA.solution : type_of% @OMA.S_mo_164353_c2.main := by
  classical
  intro f a b _ hf d ε he
  let F : C(Set.Icc a b, ℝ) := ⟨fun x => f x, continuousOn_iff_continuous_domRestrict.mp hf⟩
  let L := restrictPoly a b d
  let V := L.range ⊔ Submodule.span ℝ ({F} : Set C(Set.Icc a b, ℝ))
  let _ := finitePoly d
  let _ := LinearMap.finiteDimensional_range L
  have : FiniteDimensional ℝ V := by unfold V; infer_instance
  obtain ⟨δ,hδ,H⟩ := control V ‖F‖ (ε/4) (norm_nonneg _) (by positivity)
  refine ⟨δ,hδ,?_,?_⟩
  · obtain ⟨s,_,hs,hcover⟩ := finite_approx_of_totallyBounded
      (isCompact_univ (X := Set.Icc a b)).totallyBounded δ hδ
    refine ⟨hs.toFinset, ?_⟩
    intro x
    obtain ⟨y,hy⟩ := Set.mem_iUnion.mp (hcover (Set.mem_univ x))
    obtain ⟨hys,hxy⟩ := Set.mem_iUnion.mp hy
    exact ⟨y, hs.mem_toFinset.mpr hys, hxy⟩
  intro S hS
  refine ⟨solve f S, ?_⟩
  intro p r hp
  have hr := hp.2.2.2 0 (by simp) ‖F‖ (norm_nonneg _) (by
    intro x _
    rw [eval_zero, sub_zero]
    exact F.norm_coe_le_norm x)
  let P : degreeLE ℝ (d : WithBot ℕ) :=
    ⟨p, mem_degreeLE.mpr (natDegree_le_iff_degree_le.mp hp.1)⟩
  have hF : F ∈ V := Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton F))
  have hP : L P ∈ V := Submodule.mem_sup_left (show L P ∈ L.range from ⟨P,rfl⟩)
  have bound := H S hS ⟨F - L P,V.sub_mem hF hP⟩ r hp.2.1 hr hp.2.2.1
  apply shift he hp
  intro x hx
  exact ((F - L P).norm_coe_le_norm ⟨x,hx⟩).trans bound
