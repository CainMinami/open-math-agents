import OMAStatements.S_mo_344653_c2
import Mathlib

namespace CR344653

open OMA.S_mo_344653_c2 Topology Filter

lemma two_iff {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (A : Set X) (B : Set Y) :
    ContRed (twoClass A) (twoClass B) ↔
      ∃ f : X → Y, Continuous f ∧ (f ⁻¹' B = A ∨ f ⁻¹' B = Aᶜ) := by
  constructor
  · rintro ⟨f, hf, h⟩
    refine ⟨f, hf, ?_⟩
    by_cases hx : ∃ x, x ∈ A ∧ f x ∉ B
    · obtain ⟨x, h1, h2⟩ := hx
      right; ext y
      have := h x y
      simp only [twoClass, Set.mem_preimage, Set.mem_compl_iff] at *
      tauto
    · push Not at hx
      by_cases hy : ∃ y, y ∉ A ∧ f y ∈ B
      · obtain ⟨y, h1, h2⟩ := hy
        right; ext z
        have := h y z
        simp only [twoClass, Set.mem_preimage, Set.mem_compl_iff] at *
        tauto
      · push Not at hy
        left; ext z
        exact ⟨fun hz => by_contra fun h' => hy z h' hz, hx z⟩
  · rintro ⟨f, hf, h | h⟩
    · exact ⟨f, hf, fun x y => by rw [← h]; rfl⟩
    · refine ⟨f, hf, fun x y => ?_⟩
      have hx : f x ∈ B ↔ x ∉ A := Set.ext_iff.1 h x
      have hy : f y ∈ B ↔ y ∉ A := Set.ext_iff.1 h y
      simp only [twoClass, hx, hy]; tauto

lemma clopen_iff (X : Type) [TopologicalSpace X] (E : X → X → Prop) :
    ContRed E (fun a b : ℕ → Bool => a = b) ↔
      ∃ U : ℕ → Set X, (∀ n, IsClopen (U n)) ∧ ∀ x y, E x y ↔ ∀ n, (x ∈ U n ↔ y ∈ U n) := by
  classical
  constructor
  · rintro ⟨f, hf, h⟩
    refine ⟨fun n => (fun x => f x n) ⁻¹' {true},
      fun n => (isClopen_discrete _).preimage ((continuous_apply n).comp hf), fun x y => ?_⟩
    refine (h x y).trans (funext_iff.trans ?_)
    refine forall_congr' fun n => ?_
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact Bool.eq_iff_iff
  · rintro ⟨U, hU, h⟩
    refine ⟨fun x n => decide (x ∈ U n), continuous_pi fun n => ?_, fun x y => ?_⟩
    · refine continuous_discrete_rng.2 fun b => ?_
      cases b
      · convert (hU n).compl.isOpen using 1; ext x; simp
      · convert (hU n).isOpen using 1; ext x; simp
    · refine (h x y).trans (Iff.trans ?_ funext_iff.symm); simp

lemma mem0 (x : ℕ → ℕ) : x ∈ level 0 ↔ x 0 = 0 := Iff.rfl
lemma mem1 (x : ℕ → ℕ) : x ∈ level 1 ↔ ∀ n, x n = 0 := Iff.rfl
lemma mem2 (x : ℕ → ℕ) : x ∈ level 2 ↔ ∃ N, ∀ n ≥ N, x n = 0 := Iff.rfl

lemma zero_mem (i : Fin 3) : (fun _ => 0) ∈ level i := by
  fin_cases i
  · exact rfl
  · exact fun _ => rfl
  · exact ⟨0, fun _ _ => rfl⟩

lemma one_notMem (i : Fin 3) : (fun _ => 1) ∉ level i := by
  fin_cases i
  · exact one_ne_zero
  · exact fun h => one_ne_zero (h 0)
  · rintro ⟨N, h⟩; exact one_ne_zero (h N le_rfl)

lemma closed_coord (n : ℕ) : IsClosed {x : ℕ → ℕ | x n = 0} :=
  isClosed_eq (continuous_apply n) continuous_const

lemma closed1 : IsClosed (level 1) := by
  have : level 1 = ⋂ n, {x : ℕ → ℕ | x n = 0} := by ext x; simp [mem1]
  rw [this]; exact isClosed_iInter closed_coord

lemma meas (i : Fin 3) : @MeasurableSet (ℕ → ℕ) (borel (ℕ → ℕ)) (level i) := by
  letI : MeasurableSpace (ℕ → ℕ) := borel _
  haveI : BorelSpace (ℕ → ℕ) := ⟨rfl⟩
  fin_cases i
  · exact (closed_coord 0).measurableSet
  · exact closed1.measurableSet
  · have : level 2 = ⋃ N, ⋂ n, ⋂ (_ : n ≥ N), {x : ℕ → ℕ | x n = 0} := by ext x; simp [mem2]
    show MeasurableSet (level 2)
    rw [this]
    exact MeasurableSet.iUnion fun N =>
      (isClosed_iInter fun n => isClosed_iInter fun _ => closed_coord n).measurableSet

lemma borelRed (i j : Fin 3) : BorelRed (twoClass (level i)) (twoClass (level j)) := by
  classical
  letI : MeasurableSpace (ℕ → ℕ) := borel _
  refine ⟨fun x => if x ∈ level i then fun _ => 0 else fun _ => 1,
    Measurable.ite (meas i) measurable_const measurable_const, fun x y => ?_⟩
  have h0 := zero_mem j; have h1 := one_notMem j
  unfold twoClass
  by_cases hx : x ∈ level i <;> by_cases hy : y ∈ level i <;> simp [hx, hy, h0, h1]

/-- Every basic neighbourhood contains the sequence that agrees up to `n` and is constant after. -/
lemma tail_lim (x : ℕ → ℕ) (c : ℕ) :
    Tendsto (fun n k => if k < n then x k else c) atTop (𝓝 x) := by
  refine tendsto_pi_nhds.2 fun k => tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop k] with n hn
  simp [hn]

lemma dense2 : Dense (level 2) := fun x => mem_closure_of_tendsto (tail_lim x 0)
  (Eventually.of_forall fun n => ⟨n, fun k hk => by simp [not_lt.2 hk]⟩)

lemma dense2c : Dense (level 2)ᶜ := fun x => mem_closure_of_tendsto (tail_lim x 1)
  (Eventually.of_forall fun n => by
    rintro ⟨N, hN⟩
    have := hN (max n N) (le_max_right _ _)
    simp at this)

lemma not_open1 : ¬ IsOpen (level 1) := fun h => by
  have h1 := tail_lim (fun _ => 0) 1
  obtain ⟨n, hn⟩ := (h1.eventually (h.mem_nhds (zero_mem 1))).exists
  have := hn n
  simp at this

lemma red01 : ContRed (twoClass (level 0)) (twoClass (level 1)) := by
  rw [two_iff]
  refine ⟨fun x _ => x 0, continuous_pi fun _ => continuous_apply 0, Or.inl ?_⟩
  ext x; simp [mem1, mem0]

lemma red12 : ContRed (twoClass (level 1)) (twoClass (level 2)) := by
  rw [two_iff]
  refine ⟨fun x n => ∑ i ∈ Finset.range (n + 1), x i,
    continuous_pi fun n => continuous_finsetSum _ fun i _ => continuous_apply i, Or.inl ?_⟩
  ext x
  simp only [Set.mem_preimage, mem1, mem2]
  constructor
  · rintro ⟨N, hN⟩ n
    have := hN (max n N) (le_max_right _ _)
    exact (Finset.sum_eq_zero_iff.1 this) n (Finset.mem_range.2 (by omega))
  · intro h; exact ⟨0, fun n _ => Finset.sum_eq_zero fun i _ => h i⟩

lemma ctrans {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {E : X → X → Prop} {F : Y → Y → Prop} {G : Z → Z → Prop} (h : ContRed E F) (h' : ContRed F G) :
    ContRed E G := by
  obtain ⟨f, hf, h1⟩ := h; obtain ⟨g, hg, h2⟩ := h'
  exact ⟨g ∘ f, hg.comp hf, fun x y => (h1 x y).trans (h2 _ _)⟩

lemma not10 : ¬ ContRed (twoClass (level 1)) (twoClass (level 0)) := by
  rw [two_iff]
  rintro ⟨f, hf, h⟩
  have hc : IsClopen (f ⁻¹' level 0) :=
    (isClopen_discrete ({0} : Set ℕ)).preimage ((continuous_apply 0).comp hf)
  rcases h with h | h <;> rw [h] at hc
  · exact not_open1 hc.isOpen
  · exact not_open1 (isClopen_compl_iff.1 hc).isOpen

lemma not21 : ¬ ContRed (twoClass (level 2)) (twoClass (level 1)) := by
  rw [two_iff]
  rintro ⟨f, hf, h⟩
  have hc : IsClosed (f ⁻¹' level 1) := closed1.preimage hf
  rcases h with h | h <;> rw [h] at hc
  · have := hc.closure_eq ▸ dense2.closure_eq
    exact one_notMem 2 (this ▸ Set.mem_univ _)
  · have := hc.closure_eq ▸ dense2c.closure_eq
    exact (this ▸ Set.mem_univ (fun _ => 0) : (fun _ => 0) ∈ (level 2)ᶜ) (zero_mem 2)

end CR344653

open CR344653 OMA.S_mo_344653_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_344653_c2.main := by
  refine ⟨fun X _ E => clopen_iff X E, fun X Y _ _ A B => two_iff A B, fun i j => ⟨borelRed i j, ?_⟩⟩
  have hr : ∀ i : Fin 3, ContRed (twoClass (level i)) (twoClass (level i)) := fun i =>
    ⟨id, continuous_id, fun _ _ => Iff.rfl⟩
  have h02 := ctrans red01 red12
  have n20 : ¬ ContRed (twoClass (level 2)) (twoClass (level 0)) := fun h => not21 (ctrans h red01)
  fin_cases i <;> fin_cases j
  · exact iff_of_true (hr 0) (by decide)
  · exact iff_of_true red01 (by decide)
  · exact iff_of_true h02 (by decide)
  · exact iff_of_false not10 (by decide)
  · exact iff_of_true (hr 1) (by decide)
  · exact iff_of_true red12 (by decide)
  · exact iff_of_false n20 (by decide)
  · exact iff_of_false not21 (by decide)
  · exact iff_of_true (hr 2) (by decide)
