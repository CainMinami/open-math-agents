import OMAStatements.S_mo_437730_c2

open OMA.S_mo_437730_c2 Set Filter

variable {d : ℕ} {K : Type} [CommSemiring K]

private theorem finiteSupportSet (S : Finset (MvPolynomial (Fin d) K)) :
    (exponents (S : Set (MvPolynomial (Fin d) K))).Finite := by
  let f : (Fin d →₀ ℕ) → Fin d → ℝ := fun a j => a j
  apply (S.finite_toSet.biUnion (fun p _ => p.support.finite_toSet.image f)).subset
  rintro x ⟨p, hp, a, ha, rfl⟩
  exact mem_iUnion₂.mpr ⟨p, hp, a, ha, rfl⟩

private theorem finiteOfBounded (S : Set (MvPolynomial (Fin d) K))
    (h : Bornology.IsBounded (exponents S)) : (exponents S).Finite := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp h
  obtain ⟨n, hn⟩ := exists_nat_gt R
  let t : Set ℝ := (fun k : ℕ => (k : ℝ)) '' (Iio n)
  have ht : t.Finite := (finite_Iio n).image _
  apply (Set.Finite.pi' (fun _ : Fin d => ht)).subset
  intro x hx j
  have hnorm : ‖x‖ ≤ R := by simpa using Metric.mem_closedBall.mp (hR hx)
  have hj := lt_of_le_of_lt ((norm_le_pi_norm x j).trans hnorm) hn
  obtain ⟨p, _, a, _, rfl⟩ := hx
  refine ⟨a j, ?_, rfl⟩
  simpa [Real.norm_eq_abs] using hj

private theorem capture {X : Type} {s : Set X} (hs : s.Finite)
    (E : ℕ → Set X) (hm : Monotone E) (h : s ⊆ ⋃ i, E i) :
    ∃ n, s ⊆ E n := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨0, empty_subset _⟩
  | @insert a s _ _ ih =>
    obtain ⟨i, hi⟩ := mem_iUnion.mp (h (mem_insert a s))
    obtain ⟨j, hj⟩ := ih ((subset_insert a s).trans h)
    exact ⟨max i j, insert_subset (hm (le_max_left i j) hi)
      (hj.trans (hm (le_max_right i j)))⟩

theorem OMA.solution : type_of% @OMA.S_mo_437730_c2.main := by
  intro d K inst A hA
  let E := fun i => exponents (A i : Set (MvPolynomial (Fin d) K))
  let S := ⋃ i, (A i : Set (MvPolynomial (Fin d) K))
  have hm : Monotone E := by
    intro i j hij x hx
    obtain ⟨p, hp, ha⟩ := hx
    exact ⟨p, hA hij hp, ha⟩
  have hu : exponents S = ⋃ i, E i := by
    ext x
    constructor
    · rintro ⟨p, hp, ha⟩
      obtain ⟨i, hi⟩ := mem_iUnion.mp hp
      exact mem_iUnion.mpr ⟨i, p, hi, ha⟩
    · intro hx
      obtain ⟨i, p, hp, ha⟩ := mem_iUnion.mp hx
      exact ⟨p, mem_iUnion.mpr ⟨i, hp⟩, ha⟩
  have hN : Monotone (fun i => newton (A i)) :=
    fun _ _ hij => convexHull_mono (hm hij)
  have he : ∀ i, E i ⊆ exponents S := fun i => hu.symm ▸ subset_iUnion E i
  have hc : convexHull ℝ (exponents S) = ⋃ i, newton (A i) := by
    apply Subset.antisymm
    · apply convexHull_min
      · rw [hu]
        exact iUnion_mono fun i => subset_convexHull ℝ (E i)
      · exact hN.directed_le.convex_iUnion (fun {i} => convex_convexHull ℝ (E i))
    · exact iUnion_subset fun i => convexHull_mono (he i)
  have hl : limitBody A = closure (⋃ i, newton (A i)) := congrArg closure hc
  have hb : Bornology.IsBounded (limitBody A) ↔ (exponents S).Finite := by
    constructor
    · intro h
      exact finiteOfBounded S (h.subset ((subset_convexHull ℝ _).trans subset_closure))
    · intro h
      unfold limitBody
      rw [(h.isCompact_convexHull ℝ).isClosed.closure_eq]
      exact (h.isCompact_convexHull ℝ).isBounded
  refine ⟨isClosed_closure, (convex_convexHull ℝ (exponents S)).closure, hl, ?_, hb, ?_⟩
  · intro x
    rw [hl]
    have lower : x ∈ closure (⋃ i, newton (A i)) → ∀ ε : ℝ, 0 < ε →
        ∀ᶠ i in atTop, ∃ y ∈ newton (A i), dist x y < ε := by
      intro hx ε hε
      obtain ⟨y, hy, hd⟩ := Metric.mem_closure_iff.mp hx ε hε
      obtain ⟨j, hj⟩ := mem_iUnion.mp hy
      exact (eventually_ge_atTop j).mono fun i hi => ⟨y, hN hi hj, hd⟩
    have upper : (∀ ε : ℝ, 0 < ε →
        ∃ᶠ i in atTop, ∃ y ∈ newton (A i), dist x y < ε) →
        x ∈ closure (⋃ i, newton (A i)) := by
      intro h
      apply Metric.mem_closure_iff.mpr
      intro ε hε
      obtain ⟨i, y, hy, hd⟩ := (h ε hε).exists
      exact ⟨y, mem_iUnion.mpr ⟨i, hy⟩, hd⟩
    exact ⟨⟨lower, fun h => upper fun ε hε => (h ε hε).frequently⟩,
      ⟨fun h ε hε => (lower h ε hε).frequently, upper⟩⟩
  · constructor
    · intro h
      have hf := hb.mp h
      obtain ⟨N, hN'⟩ := capture hf E hm hu.le
      refine ⟨N, fun i hi => ?_⟩
      have eq : E i = exponents S := Subset.antisymm (he i) (hN'.trans (hm hi))
      change convexHull ℝ (E i) = closure (convexHull ℝ (exponents S))
      rw [eq, (hf.isCompact_convexHull ℝ).isClosed.closure_eq]
    · rintro ⟨N, h⟩
      rw [← h N le_rfl]
      exact ((finiteSupportSet (A N)).isCompact_convexHull ℝ).isBounded
