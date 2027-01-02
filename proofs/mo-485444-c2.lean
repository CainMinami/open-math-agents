import OMAStatements.S_mo_485444_c2

open OMA.S_mo_485444_c2 MvPolynomial

namespace SpeciesTables

private theorem grids : ∃ D : Grid, IsGrid D := by
  classical
  have H (r : ℕ) (d : Mesh) : ∃ T : Finset ℂ, (∀ w ∈ T, ‖w‖ ≤ (r : ℝ)) ∧
      ∀ z : ℂ, ‖z‖ ≤ (r : ℝ) → ∃ w ∈ T, dist z w ≤ d.val := by
    obtain ⟨s, hs, hf, hc⟩ := Metric.finite_approx_of_totallyBounded
      (isCompact_closedBall (0 : ℂ) (r : ℝ)).totallyBounded d.val d.property
    refine ⟨hf.toFinset, ?_, ?_⟩
    · intro w hw
      simpa [Metric.mem_closedBall] using hs (hf.mem_toFinset.mp hw)
    · intro z hz
      have h := hc (show z ∈ Metric.closedBall (0 : ℂ) (r : ℝ) by
        simpa [Metric.mem_closedBall] using hz)
      obtain ⟨w, hw, hzw⟩ := Set.mem_iUnion₂.mp h
      exact ⟨w, hf.mem_toFinset.mpr hw, (Metric.mem_ball.mp hzw).le⟩
  choose D hD using H
  exact ⟨D, hD⟩

variable {k G : Type} [Field k] [Group G]
  {t : trivialRing k G →ₐ[ℂ] ℂ} {M : RepMod k G} {z : ℂ}

/- The quotient and the restriction to the trivial-source subalgebra
are both enforced by the polynomial tests. -/
private theorem exact_of_extension (s : Green k G →ₐ[ℂ] ℂ)
    (hs : s.comp (trivialRing k G).val = t) (q : tests t) :
    eval (fun A => s (cls A)) q.val.1 = 0 := by
  rcases q.property with h | ⟨A, hA, h⟩
  · let f := s.comp (Ideal.Quotient.mkₐ ℂ (greenIdeal k G))
    change aeval (f ∘ X) q.val.1 = 0
    rw [← aeval_unique f]
    have h0 : Ideal.Quotient.mk (greenIdeal k G) q.val.1 = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨q.val, h, rfl⟩)
    change s (Ideal.Quotient.mk (greenIdeal k G) q.val.1) = 0
    rw [h0, map_zero]
  · rw [h]
    have ht : s (cls A) = t (trCls A hA) := DFunLike.congr_fun hs (trCls A hA)
    simp [ht]

private theorem extension_of_exact (x : RepMod k G → ℂ)
    (hx : ∀ q : tests t, eval x q.val.1 = 0) :
    ∃ s : Green k G →ₐ[ℂ] ℂ, s.comp (trivialRing k G).val = t ∧ ∀ A, s (cls A) = x A := by
  have hk : greenIdeal k G ≤ RingHom.ker (aeval x : MvPolynomial (RepMod k G) ℂ →ₐ[ℂ] ℂ) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨q, hq, rfl⟩
    exact hx ⟨q, Or.inl hq⟩
  let s := Ideal.Quotient.liftₐ (greenIdeal k G) (aeval x) (fun _ h => hk h)
  have he (A : RepMod k G) : s (cls A) = x A := by
    change aeval x (X A : MvPolynomial (RepMod k G) ℂ) = x A
    exact aeval_X x A
  refine ⟨s, ?_, he⟩
  unfold trivialRing at *
  apply AlgHom.adjoin_ext
  rintro _ ⟨A, hA, rfl⟩
  change s (cls A) = t (trCls A hA)
  rw [he]
  have h := hx ⟨(X A - C (t (trCls A hA)), fun _ => 1), Or.inr ⟨A, hA, rfl⟩⟩
  simpa [sub_eq_zero] using h

private theorem eval_on_coords {F : Finset (tests t)} {x y : RepMod k G → ℂ}
    (h : ∀ A ∈ coords t M F, x A = y A) (q : tests t) (hq : q ∈ F) :
    eval x q.val.1 = eval y q.val.1 := by
  classical
  have hm : q.val.1 ∈ supported ℂ (coords t M F : Set (RepMod k G)) := by
    apply mem_supported.mpr
    intro A hA
    exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨q, hq, hA⟩)
  have e : Set.EqOn (aeval x : MvPolynomial (RepMod k G) ℂ →ₐ[ℂ] ℂ)
      (aeval y) (supported ℂ (coords t M F : Set (RepMod k G))) := by
    apply AlgHom.eqOn_adjoin_iff.mpr
    rintro _ ⟨A, hA, rfl⟩
    simpa using h A hA
  exact e hm

private theorem product_error {a b c e : ℂ} {u v δ : ℝ}
    (ha : ‖a‖ ≤ u) (he : ‖e‖ ≤ v) (hac : dist a c ≤ δ) (hbe : dist b e ≤ δ) :
    dist (a*b) (c*e) ≤ δ * u + δ * v := by
  rw [dist_eq_norm, show a*b-c*e = (b-e)*a + (a-c)*e by ring]
  rw [dist_eq_norm] at hac hbe
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul]
    exact mul_le_mul hbe ha (norm_nonneg _) ((norm_nonneg _).trans hbe)
  · rw [norm_mul]
    exact mul_le_mul hac he (norm_nonneg _) ((norm_nonneg _).trans hac)

/- Rounding the module values introduces one mesh unit per summand.
In the tensor relation the two disk radii control the cross terms. -/
private theorem rounded {x y : RepMod k G → ℂ} {r : Budget k G} {d : Mesh}
    (hx : ∀ A, ‖x A‖ ≤ (r A : ℝ)) (hy : ∀ A, ‖y A‖ ≤ (r A : ℝ))
    (h : ∀ A, dist (x A) (y A) ≤ d.val)
    (q : Test k G) (hq : q ∈ tests t) (he : eval x q.1 = 0) :
    ‖eval y q.1‖ ≤ d.val * q.2 r := by
  rcases hq with (rfl | ⟨A, B, _, rfl⟩ | ⟨A, B, rfl⟩ | ⟨A, B, rfl⟩) | ⟨A, hA, rfl⟩
  all_goals
    simp only [map_sub, map_one, eval_X, eval_C, map_add, map_mul, sub_eq_zero] at he ⊢
    rw [← dist_eq_norm]
  · rw [← he, dist_comm, mul_one]
    exact h _
  · apply (dist_triangle (y A) (x A) (y B)).trans
    rw [dist_comm (y A), he]
    have ha := h A
    rw [he] at ha
    linarith [h B]
  · apply (dist_triangle (y (plus A B)) (x (plus A B)) (y A + y B)).trans
    rw [dist_comm (y (plus A B)), he]
    have hp := h (plus A B)
    rw [he] at hp
    linarith [dist_add_add_le_of_le (h A) (h B)]
  · apply (dist_triangle (y (times A B)) (x (times A B)) (y A * y B)).trans
    rw [dist_comm (y (times A B)), he]
    have hp := h (times A B)
    rw [he] at hp
    linarith [product_error (hx A) (hy B) (h A) (h B)]
  · rw [← he, dist_comm, mul_one]
    exact h A

private theorem to_disks {D : Grid} (hD : IsGrid D)
    (s : Green k G →ₐ[ℂ] ℂ) (hs : s.comp (trivialRing k G).val = t)
    (M : RepMod k G) (r : Budget k G) (hr : ∀ A, ‖s (cls A)‖ ≤ (r A : ℝ)) :
    ∀ F d, s (cls M) ∈ disks t M D r F d := by
  classical
  let x := fun A => s (cls A)
  intro F d
  choose y hy hd using fun A => (hD (r A) d).2 (x A) (hr A)
  let S := coords t M F
  let a : ∀ i : S, ↥(D (r i.val) d) := fun i => ⟨y i.val, hy i.val⟩
  have hag (A : RepMod k G) (hA : A ∈ coords t M F) :
      entries S D r d a A = y A := by
    simp [entries, a, S, hA]
  refine ⟨a, ?_, ?_⟩
  · rw [hag M (by simp [coords])]
    exact hd M
  · intro q hq
    rw [eval_on_coords hag q hq]
    exact rounded hr (fun A => (hD (r A) d).1 _ (hy A)) hd q.val q.property
      (exact_of_extension s hs q)

private theorem weight_nonneg (q : tests t) (r : Budget k G) : 0 ≤ q.val.2 r := by
  rcases q.property with (h | ⟨A, B, _, h⟩ | ⟨A, B, h⟩ | ⟨A, B, h⟩) | ⟨A, hA, h⟩
  all_goals rw [h]; dsimp; positivity

private theorem small {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (h : ∀ d : Mesh, a ≤ d.val * c) : a = 0 := by
  by_contra hn
  have hp := lt_of_le_of_ne ha (Ne.symm hn)
  have h' := h ⟨a / (c+1), by positivity⟩
  change a ≤ a / (c+1) * c at h'
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < c+1)] at h'
  linarith

/- In the fixed product of disks every finite collection of tolerances
can be met using a single table, even though different tables need not
be compatible. Compactness supplies one simultaneous limiting point. -/
private theorem of_disks {D : Grid} (hD : IsGrid D) (r : Budget k G)
    (B : Set ℂ) (hB : IsClosed B)
    (h : ∀ F d, ∃ z ∈ B, z ∈ disks t M D r F d) :
    ∃ z ∈ B, z ∈ boundedValues t M r := by
  classical
  let K := {x : RepMod k G → ℂ | ∀ A, x A ∈ Metric.closedBall (0 : ℂ) (r A : ℝ)}
  have hK : IsCompact K := isCompact_pi_infinite
    (s := fun A : RepMod k G => Metric.closedBall (0 : ℂ) (r A : ℝ))
    (fun _ => isCompact_closedBall _ _)
  let L := Metric.closedBall (0 : ℂ) ((r M : ℝ) + 1) ∩ B
  have hL : IsCompact L := (isCompact_closedBall _ _).inter_right hB
  let U : Finset (tests t) × Mesh → Set ((RepMod k G → ℂ) × ℂ) := fun i =>
    {w | dist w.2 (w.1 M) ≤ i.2.val ∧
      ∀ q ∈ i.1, ‖eval w.1 q.val.1‖ ≤ i.2.val * q.val.2 r}
  have hU (i) : IsClosed (U i) := by
    unfold U
    simp only [Set.ofPred_and, Set.ofPred_forall]
    refine IsClosed.inter (isClosed_le
      (continuous_snd.dist ((continuous_apply M).comp continuous_fst))
      continuous_const) (isClosed_iInter fun q => isClosed_iInter fun _ => ?_)
    exact isClosed_le ((MvPolynomial.continuous_eval q.val.1).comp continuous_fst).norm
      continuous_const
  have hf (u : Finset (Finset (tests t) × Mesh)) :
      (K ×ˢ L ∩ ⋂ i ∈ u, U i).Nonempty := by
    let j₀ : Finset (tests t) × Mesh := (∅, ⟨1, one_pos⟩)
    obtain ⟨j, _, hj⟩ := (insert j₀ u).exists_min_image (fun i => i.2.val)
      (Finset.insert_nonempty _ _)
    have h1 : j.2.val ≤ 1 := hj j₀ (Finset.mem_insert_self _ _)
    let F := u.biUnion Prod.fst
    obtain ⟨z, hBz, a, hz, ha⟩ := h F j.2
    let y := entries (coords t M F) D r j.2 a
    have hy : y ∈ K := by
      intro A
      rw [Metric.mem_closedBall, dist_zero_right]
      dsimp only [y, entries]
      split
      · exact (hD _ _).1 _ (Subtype.property _)
      · simp
    refine ⟨(y, z), ⟨hy, ?_, hBz⟩, Set.mem_iInter₂.mpr fun i hi => ?_⟩
    · apply Metric.mem_closedBall.mpr
      apply (dist_triangle z (y M) 0).trans
      rw [add_comm (r M : ℝ)]
      exact add_le_add (hz.trans h1) (Metric.mem_closedBall.mp (hy M))
    · have hji := hj i (Finset.mem_insert_of_mem hi)
      refine ⟨hz.trans hji, fun q hq => ?_⟩
      exact (ha q (Finset.mem_biUnion.mpr ⟨i, hi, hq⟩)).trans
        (mul_le_mul_of_nonneg_right hji (weight_nonneg q r))
  obtain ⟨⟨x, z⟩, ⟨hx, _, hz⟩, hu⟩ := (hK.prod hL).inter_iInter_nonempty U hU hf
  have he := Set.mem_iInter.mp hu
  have hex (q : tests t) : eval x q.val.1 = 0 := by
    apply norm_eq_zero.mp
    exact small (norm_nonneg _) (weight_nonneg q r) fun d =>
      (he ({q}, d)).2 q (Finset.mem_singleton_self _)
  have hxe : x M = z := by
    symm
    apply dist_eq_zero.mp
    apply small dist_nonneg (show (0 : ℝ) ≤ 1 by norm_num)
    intro d
    rw [mul_one]
    exact (he (∅, d)).1
  obtain ⟨s, hs, hv⟩ := extension_of_exact x hex
  refine ⟨z, hz, s, hs, (hv M).trans hxe, fun A => ?_⟩
  rw [hv]
  simpa [Metric.mem_closedBall] using hx A

end SpeciesTables

open SpeciesTables

theorem OMA.solution : type_of% @OMA.S_mo_485444_c2.main := by
  refine ⟨grids, ?_⟩
  intro k G _ _ _ _ p _ _ _ t M D hD
  constructor
  · ext z
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter]
    constructor
    · rintro ⟨s, hs, rfl⟩
      choose r hr using fun A => exists_nat_ge ‖s (cls A)‖
      exact ⟨r, to_disks hD s hs M r hr⟩
    · rintro ⟨r, hr⟩
      obtain ⟨w, hw, s, hs, he, _⟩ := of_disks (t := t) (M := M) hD r {z}
        isClosed_singleton (fun F d => ⟨z, rfl, hr F d⟩)
      exact ⟨s, hs, he.trans (Set.mem_singleton_iff.mp hw)⟩
  · intro r U hU
    constructor
    · intro h
      by_contra! hn
      have hc (F d) : ∃ z ∈ Uᶜ, z ∈ disks t M D r F d := by
        obtain ⟨z, hz, hzu⟩ := Set.not_subset.mp (hn F d)
        exact ⟨z, hzu, hz⟩
      obtain ⟨z, hz, hb⟩ := of_disks hD r Uᶜ hU.isClosed_compl hc
      exact hz (h hb)
    · rintro ⟨F, d, h⟩ _ ⟨s, hs, rfl, hr⟩
      exact h (to_disks hD s hs M r hr F d)
