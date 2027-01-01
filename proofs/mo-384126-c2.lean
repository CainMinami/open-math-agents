import OMAStatements.S_mo_384126_c2
open OMA.S_mo_384126_c2
open scoped Manifold ContDiff
open Metric

private lemma splitStep {Y : Type} [MetricSpace Y] {D : Set Y} (h : Segments D)
    {x y : Y} (hx : x ∈ D) (hy : y ∈ D) {n : ℕ} (hd : dist x y ≤ (n : ℝ) + 1) :
    ∃ z ∈ D, dist x z ≤ 1 ∧ dist z y ≤ n := by
  by_cases hxy : dist x y ≤ 1
  · exact ⟨y, hy, hxy, by simp⟩
  obtain ⟨f, h0, he, hm, hi⟩ := h x hx y hy
  have h1 : (1 : ℝ) ∈ Set.Icc 0 (dist x y) := ⟨zero_le_one, le_of_not_ge hxy⟩
  have ha := hi 0 ⟨le_rfl, dist_nonneg⟩ 1 h1
  have hb := hi 1 h1 _ ⟨dist_nonneg, le_rfl⟩
  rw [h0, zero_sub, abs_neg, abs_one] at ha
  rw [he, abs_of_nonpos (sub_nonpos.mpr h1.2)] at hb
  exact ⟨f 1, hm 1 h1, ha.le, by linarith⟩

section
variable {G X : Type} [Group G] [MetricSpace X] [MulAction G X] [IsIsometricSMul G X]
  {Γ : Subgroup G} {C : Set X} {o : X}

private lemma coverRadius [TopologicalSpace G] [ContinuousSMul G X]
    (hc : IsCompact (Quotient.mk (MulAction.orbitRel Γ X) '' C)) (o : X) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ x ∈ C, ∃ a : Γ, dist ((a : G) • o) x ≤ R := by
  let q := Quotient.mk (MulAction.orbitRel Γ X)
  let U := fun r : ℝ => q '' ball o r
  have hop : IsOpenMap q := MulAction.isOpenQuotientMap_quotientMk.isOpenMap
  have hcov : q '' C ⊆ ⋃ r, U r := by
    rintro _ ⟨x, _, rfl⟩
    exact Set.mem_iUnion.mpr ⟨dist x o + 1, x, mem_ball.mpr (by linarith), rfl⟩
  have hm : Monotone U := fun _ _ h => Set.image_mono (ball_subset_ball h)
  obtain ⟨r, hr⟩ := hc.elim_directed_cover U (fun _ => hop _ isOpen_ball) hcov
    (fun i j => ⟨max i j, hm (le_max_left _ _), hm (le_max_right _ _)⟩)
  refine ⟨max r 0, le_max_right _ _, ?_⟩
  intro x hx
  obtain ⟨y, hy, he⟩ := hr ⟨x, hx, rfl⟩
  have hor : MulAction.orbitRel Γ X x y := Quotient.exact he.symm
  obtain ⟨a, ha⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp hor)
  change (a : G) • y = x at ha
  refine ⟨a, ?_⟩
  rw [← ha, dist_smul, dist_comm]
  exact (mem_ball.mp hy).le.trans (le_max_left _ _)

private lemma moveDist (a b : Γ) (o : X) :
    dist (((a⁻¹ * b : Γ) : G) • o) o = dist ((a : G) • o) ((b : G) • o) := by
  rw [← dist_smul (a : G), ← mul_smul, Subgroup.coe_mul, Subgroup.coe_inv,
    mul_inv_cancel_left, dist_comm]

private lemma chainWords (hc : Segments C) {R : ℝ}
    (hd : ∀ x ∈ C, ∃ a : Γ, dist ((a : G) • o) x ≤ R)
    (S : Set Γ) {M : ℝ}
    (hs : ∀ a : Γ, dist ((a : G) • o) o ≤ 2 * R + 1 →
      ∃ k ∈ words S a, (k : ℝ) ≤ M)
    (n : ℕ) (x y : X) (hx : x ∈ C) (hy : y ∈ C) (hxy : dist x y ≤ n)
    (a b : Γ) (ha : dist ((a : G) • o) x ≤ R) (hb : dist ((b : G) • o) y ≤ R) :
    ∃ k ∈ words S (a⁻¹ * b), (k : ℝ) ≤ (n + 1 : ℝ) * M := by
  induction n generalizing x a with
  | zero =>
    simp only [Nat.cast_zero, zero_add, one_mul] at hxy ⊢
    apply hs
    rw [moveDist]
    rw [dist_comm] at hb
    linarith [dist_triangle4 ((a : G) • o) x y ((b : G) • o)]
  | succ n ih =>
    rw [Nat.cast_succ] at hxy
    obtain ⟨z, hz, hxz, hzy⟩ := splitStep hc hx hy hxy
    obtain ⟨c, hcz⟩ := hd z hz
    have hstep : dist (((a⁻¹ * c : Γ) : G) • o) o ≤ 2 * R + 1 := by
      rw [moveDist]
      linarith [dist_triangle4 ((a : G) • o) x z ((c : G) • o),
        dist_comm z ((c : G) • o)]
    obtain ⟨i, ⟨l, hl, el, lenl⟩, hi⟩ := hs _ hstep
    obtain ⟨j, ⟨m, hm, em, lenm⟩, hj⟩ := ih z hz hzy c hcz
    refine ⟨i + j, ⟨l ++ m, ?_, ?_, by simp [lenl, lenm]⟩, ?_⟩
    · intro d hd'
      exact (List.mem_append.mp hd').elim (hl d) (hm d)
    · rw [List.prod_append, el, em, mul_assoc, mul_inv_cancel_left]
    · push_cast
      linarith
end

section
variable {G X : Type} [Group G] [MetricSpace G] [IsIsometricSMul G G]
  [MetricSpace X] [MulAction G X] [IsIsometricSMul G X]

private lemma groupStep (a b : G) : dist (a⁻¹ * b) 1 = dist a b := by
  rw [← dist_mul_left a, mul_inv_cancel_left, mul_one, dist_comm]

private lemma orbitBound [ProperSpace G] (hg : Segments (Set.univ : Set G)) (o : X)
    (hp : IsProperMap (fun g : G => g • o)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ a b : G, dist (a • o) (b • o) ≤ (dist a b + 1) * B := by
  obtain ⟨B, hB⟩ := ((isCompact_closedBall (1 : G) 1).image
    hp.continuous).isBounded.subset_closedBall o
  have step (a b : G) (h : dist a b ≤ 1) : dist (a • o) (b • o) ≤ B := by
    have hm : a⁻¹ * b ∈ closedBall (1 : G) 1 := mem_closedBall.mpr ((groupStep a b).trans_le h)
    have ht : dist ((a⁻¹ * b) • o) o ≤ B := mem_closedBall.mp (hB ⟨_, hm, rfl⟩)
    rw [← dist_smul a, ← mul_smul, mul_inv_cancel_left, dist_comm] at ht
    exact ht
  have hpos : 0 ≤ B := dist_nonneg.trans (step 1 1 (by simp))
  refine ⟨B, hpos, ?_⟩
  intro a b
  have aux (n : ℕ) (x : G) (hx : dist x b ≤ n) : dist (x • o) (b • o) ≤ n * B := by
    induction n generalizing x with
    | zero =>
      have h : x = b := dist_le_zero.mp (by simpa using hx)
      simp [h]
    | succ n ih =>
      rw [Nat.cast_succ] at hx ⊢
      obtain ⟨z, _, hz, hb⟩ := splitStep hg (Set.mem_univ x) (Set.mem_univ b) hx
      linarith [dist_triangle (x • o) (z • o) (b • o), step x z hz, ih z hb]
  exact (aux _ a (Nat.le_ceil _)).trans
    (mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one dist_nonneg).le hpos)

private lemma wordBound {Γ : Subgroup G} {S : Set Γ} (hs : Generators S) :
    ∃ A : ℝ, ∀ a b : Γ, dist (a : G) (b : G) ≤ wordDist S a b * A := by
  obtain ⟨A, hA⟩ := (hs.1.image (fun s : Γ => dist (s : G) 1)).bddAbove
  have aux (l : List Γ) (hl : ∀ a ∈ l, a ∈ S) :
      dist (l.prod : G) 1 ≤ (l.length : ℝ) * A := by
    induction l with
    | nil => simp
    | cons a l ih =>
      have ha : dist (a : G) 1 ≤ A := hA ⟨a, hl a (by simp), rfl⟩
      have ht := ih (fun b hb => hl b (List.mem_cons_of_mem _ hb))
      rw [List.prod_cons, Subgroup.coe_mul, List.length_cons, Nat.cast_succ]
      have he : dist ((a : G) * (l.prod : G)) (a : G) = dist (l.prod : G) 1 := by
        simpa using dist_mul_left (a : G) (l.prod : G) 1
      linarith [dist_triangle ((a : G) * (l.prod : G)) (a : G) 1]
  refine ⟨A, ?_⟩
  intro a b
  obtain ⟨l, hl, he, hn⟩ := Nat.sInf_mem (hs.2.2 (a⁻¹ * b))
  have ht := aux l hl
  rw [he, hn, Subgroup.coe_mul, Subgroup.coe_inv, groupStep] at ht
  exact ht
end

theorem OMA.solution : type_of% @OMA.S_mo_384126_c2.main := by
  intro E G X _ _ _ _ _ _ _ _ _ _ _ _ _ _ Γ _ C o hg hp ho hc hi hq
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  obtain ⟨R, hR, hd⟩ := coverRadius hq o
  let T : Set Γ := {a | dist ((a : G) • o) o ≤ 2 * R + 1}
  have hfin : T.Finite := by
    have he := (Subgroup.isClosed_of_discrete (H := Γ)).isClosedEmbedding_subtypeVal
    exact (he.isCompact_preimage
      (hp.isCompact_preimage (isCompact_closedBall o (2 * R + 1)))).finite_of_discrete
  have chain (S : Set Γ) (M : ℝ) (hM : 0 ≤ M)
      (hs : ∀ a ∈ T, ∃ k ∈ words S a, (k : ℝ) ≤ M) (a b : Γ) :
      ∃ k ∈ words S (a⁻¹ * b), (k : ℝ) ≤ (dist ((a : G) • o) ((b : G) • o) + 2) * M := by
    obtain ⟨k, hk, hle⟩ := chainWords hc hd S hs _ _ _ (hi a o ho) (hi b o ho)
      (Nat.le_ceil _) a b (by simpa using hR) (by simpa using hR)
    refine ⟨k, hk, hle.trans (mul_le_mul_of_nonneg_right ?_ hM)⟩
    linarith [Nat.ceil_lt_add_one (dist_nonneg (x := (a : G) • o) (y := (b : G) • o))]
  constructor
  · refine ⟨T, hfin, ?_, ?_⟩
    · intro a ha
      change dist ((a : G) • o) o ≤ 2 * R + 1 at ha
      change dist (((a⁻¹ : Γ) : G) • o) o ≤ 2 * R + 1
      rw [Subgroup.coe_inv, ← dist_smul (a : G), smul_inv_smul, dist_comm]
      exact ha
    · intro g
      have ht : ∀ a ∈ T, ∃ k ∈ words T a, (k : ℝ) ≤ 1 := by
        intro a ha
        exact ⟨1, ⟨[a], by simpa using ha, by simp, rfl⟩, by simp⟩
      obtain ⟨k, hk, _⟩ := chain T 1 zero_le_one ht 1 g
      exact ⟨k, by simpa using hk⟩
  intro S hs
  obtain ⟨A, hA⟩ := wordBound hs
  obtain ⟨B, hB, hor⟩ := orbitBound hg o hp
  obtain ⟨m, hm⟩ := (hfin.image (fun a => ((sInf (words S a) : ℕ) : ℝ))).bddAbove
  let M := max m 0
  have hM : 0 ≤ M := le_max_right _ _
  have ht : ∀ a ∈ T, ∃ k ∈ words S a, (k : ℝ) ≤ M := by
    intro a ha
    exact ⟨_, Nat.sInf_mem (hs.2.2 a), (hm ⟨a, ha, rfl⟩).trans (le_max_left _ _)⟩
  let L := max 1 (max A ((B + 2) * M))
  have hL : 1 ≤ L := le_max_left _ _
  refine ⟨L, hL, ?_⟩
  intro a b
  constructor
  · obtain ⟨k, hk, hk'⟩ := chain S M hM ht a b
    rw [sub_le_iff_le_add, div_le_iff₀ (by linarith : 0 < L)]
    calc
      wordDist S a b ≤ (k : ℝ) := Nat.cast_le.mpr (Nat.sInf_le hk)
      _ ≤ _ := hk'
      _ ≤ ((dist (a : G) (b : G) + 1) * (B + 2)) * M := by
        apply mul_le_mul_of_nonneg_right _ hM
        linarith [hor (a : G) (b : G), dist_nonneg (x := (a : G)) (y := (b : G))]
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          ((le_max_right _ _).trans (le_max_right _ _)) (by positivity)
  · have hw : 0 ≤ wordDist S a b := by unfold wordDist; positivity
    have ha : A ≤ L := (le_max_left _ _).trans (le_max_right _ _)
    linarith [hA a b, mul_le_mul_of_nonneg_left ha hw]

