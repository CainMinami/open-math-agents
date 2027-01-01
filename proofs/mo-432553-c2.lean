import OMAStatements.S_mo_432553_c2

open OMA.S_mo_432553_c2 Filter Topology

private theorem packing {X : Type} [MetricSpace X] {M : Set X} {e : ℝ} {k : ℕ}
    (h : CoverLE M e k) : CapacityLE M (2*e) k := by
  classical
  obtain ⟨F, hk, hF⟩ := h
  intro P hp sep
  have ht : ∀ x : X, ∃ y : X, x ∈ P → y ∈ F ∧ dist x y < e := by
    intro x
    by_cases hx : x ∈ P
    · obtain ⟨y, hy⟩ := hF x (hp hx)
      exact ⟨y, fun _ => hy⟩
    · exact ⟨x, fun h => (hx h).elim⟩
  choose f hf using ht
  refine le_trans (Finset.card_le_card_of_injOn f (fun x hx => (hf x hx).1) ?_) hk
  intro x hx y hy he
  by_contra hn
  have h1 := (hf x hx).2
  have h2 := (hf y hy).2
  rw [he] at h1
  linarith [sep x hx y hy hn, dist_triangle_right x y (f y)]

private theorem covering {X : Type} [MetricSpace X] {M : Set X} {e : ℝ} {k : ℕ}
    (he : 0 < e) (h : CapacityLE M e k) : CoverLE M e k := by
  classical
  by_contra hn
  have build : ∀ m : ℕ, m ≤ k+1 → ∃ P : Finset X, P.card = m ∧ (↑P : Set X) ⊆ M ∧
      ∀ x ∈ P, ∀ y ∈ P, x ≠ y → e ≤ dist x y := by
    intro m
    induction m with
    | zero => intro; exact ⟨∅, by simp⟩
    | succ m ih =>
      intro hm
      obtain ⟨P, hc, hp, hs⟩ := ih (by omega)
      have miss : ¬ Net M e P := fun ht => hn ⟨P, by omega, ht⟩
      unfold Net at miss
      push Not at miss
      obtain ⟨z, hz, far⟩ := miss
      have hzp : z ∉ P := fun hh => not_le.mpr he (by simpa using far z hh)
      refine ⟨insert z P, by simp [hzp, hc], ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hz
        · exact hp hx
      · intro x hx y hy hne
        rcases Finset.mem_insert.mp hx with hxx | hxp <;>
          rcases Finset.mem_insert.mp hy with hyy | hyp
        · exact (hne (hxx.trans hyy.symm)).elim
        · rw [hxx]; exact far y hyp
        · rw [hyy, dist_comm]; exact far x hxp
        · exact hs x hxp y hyp hne
  obtain ⟨P, hc, hp, hs⟩ := build (k+1) le_rfl
  have := h P hp hs
  omega

private theorem grid (b : ℕ) : ∃ M : Set ℝ, M.Finite ∧
    (∀ e : ℝ, 0 < e → WidthLT M 1 e) ∧ ¬ EntropyLE M 1 b := by
  let f : ℕ → ℝ := fun i => 2 * (i : ℝ)
  have step : ∀ i j, i < j → f i + 2 ≤ f j := by
    intro i j hij
    have h : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hij
    unfold f
    linarith
  have inj : Function.Injective f := by
    intro i j h
    rcases lt_trichotomy i j with h' | h' | h'
    · linarith [step i j h']
    · exact h'
    · linarith [step j i h']
  let P := (Finset.range (2^b+1)).image f
  refine ⟨↑P, P.finite_toSet, ?_, ?_⟩
  · intro e he
    refine ⟨e/2, by linarith, by linarith, {1}, by simp, fun x _ => ⟨x, ?_, by simp [he]⟩⟩
    rw [Finset.coe_singleton, Submodule.mem_span_singleton]
    exact ⟨x, by simp⟩
  · intro h
    have bound := packing h P (Set.Subset.refl _) (by
      intro x hx y hy hne
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
      rw [Real.dist_eq]
      rcases lt_trichotomy i j with hij | hij | hij
      · linarith [step i j hij, neg_le_abs (f i - f j)]
      · exact (hne (congrArg f hij)).elim
      · linarith [step j i hij, le_abs_self (f i - f j)])
    simp [P, Finset.card_image_of_injective _ inj] at bound

private theorem transfer {Y : Type} [NormedAddCommGroup Y] {C : Set Y}
    {f A : Y → Y} {e : ℝ} {b : ℕ} (ha : Accurate C f A e)
    (h : EntropyLE (A '' C) e b) : EntropyLE (f '' C) (2*e) b := by
  obtain ⟨F, hk, hn⟩ := h
  refine ⟨F, hk, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨y, hy, hd⟩ := hn _ ⟨x, hx, rfl⟩
  exact ⟨y, hy, by linarith [dist_triangle (f x) (A x) y, ha x hx]⟩

theorem OMA.solution : type_of% @OMA.S_mo_432553_c2.main := by
  classical
  refine ⟨fun _ _ _ _ he _ => ⟨packing, covering he⟩, ?_, ?_, grid, ?_⟩
  · intro Y _ _ M e he b h d hd
    obtain ⟨F, hk, hn⟩ := h
    refine ⟨e, he, hd, F, hk, ?_⟩
    intro x hx
    obtain ⟨y, hy, hyx⟩ := hn x hx
    exact ⟨y, Submodule.subset_span hy, hyx⟩
  · intro Y _ _ M n e R hw hR
    obtain ⟨r, _, hr, F, hk, hn⟩ := hw
    refine ⟨F, hk, ?_⟩
    intro d k hc
    obtain ⟨P, hp, hP⟩ := hc
    refine ⟨P, hp, ?_⟩
    intro x hx
    obtain ⟨y, hy, hd⟩ := hn x hx
    have hb : ‖y‖ ≤ R + e := by
      have ht := dist_triangle 0 x y
      rw [dist_zero_left, dist_zero_left] at ht
      linarith [hR x hx]
    obtain ⟨z, hz, hyz⟩ := hP y ⟨hy, hb⟩
    exact ⟨z, hz, by linarith [dist_triangle x y z]⟩
  · intro Y _ _ _ _ S _ C hC L U bounds T hT
    refine ⟨?_, ?_, ?_⟩
    · intro A ha e he
      filter_upwards [ha e he] with j hj
      refine ⟨fun b hb => (bounds T hT _ (by positivity : 0 < 2*e)).1 b
        (transfer hj hb), transfer ?_ (bounds T hT e he).2⟩
      intro x hx
      rw [dist_comm]
      exact hj x hx
    · intro A b hb ha e he
      filter_upwards [ha e he] with j hj
      obtain ⟨F, hk, hf⟩ := hb j
      apply (bounds T hT e he).1
      refine ⟨F, hk, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨A j x, hf x hx, hj x hx⟩
    · intro δ hd ht
      constructor
      · have approx : ∀ j, ∃ a : Y → Y, Budget C a (U T (δ j)) ∧ Accurate C (S T) a (δ j) := by
          intro j
          obtain ⟨F, hk, hn⟩ := (bounds T hT _ (hd j)).2
          have point : ∀ x, ∃ y, x ∈ C → y ∈ F ∧ dist (S T x) y < δ j := by
            intro x
            by_cases hx : x ∈ C
            · obtain ⟨y, hy⟩ := hn _ ⟨x, hx, rfl⟩
              exact ⟨y, fun _ => hy⟩
            · exact ⟨x, fun h => (hx h).elim⟩
          choose a ha using point
          exact ⟨a, ⟨F, hk, fun x hx => (ha x hx).1⟩, fun x hx => (ha x hx).2⟩
        choose A hA using approx
        refine ⟨A, hA, ?_⟩
        intro e he
        filter_upwards [ht.eventually (gt_mem_nhds he)] with j hj
        exact fun x hx => lt_trans ((hA j).2 x hx) hj
      · obtain ⟨x, hx⟩ := hC
        obtain ⟨y, hy⟩ := exists_ne (S T x)
        refine ⟨fun _ _ => y, fun j => ⟨{y}, ?_, by simp⟩, ?_⟩
        · rw [Finset.card_singleton]
          exact Nat.one_le_pow _ _ (by decide)
        · intro h
          obtain ⟨j, hj⟩ := (h _ (dist_pos.mpr hy.symm)).exists
          exact lt_irrefl _ (hj x hx)
