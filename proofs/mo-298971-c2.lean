import OMAStatements.S_mo_298971_c2
import Mathlib

namespace W298971

open OMA.S_mo_298971_c2

variable {A : Type*}

theorem stage_mono (f : Operation A) (S : Set A) {i j : ℕ} (h : i ≤ j) :
    stage f S i ⊆ stage f S j := by
  induction h with
  | refl => exact Set.Subset.rfl
  | step _ ih => exact ih.trans Set.subset_union_left

theorem subset_closure (f : Operation A) (S : Set A) : S ⊆ OMA.S_mo_298971_c2.closure f S :=
  fun _ ha => Set.mem_iUnion.mpr ⟨0, ha⟩

theorem closed_closure (f : Operation A) (S : Set A) : ClosedUnder f (OMA.S_mo_298971_c2.closure f S) := by
  intro x hx
  have h : ∀ j, ∃ i, x j ∈ stage f S i := fun j => Set.mem_iUnion.mp (hx j)
  choose N hN using h
  refine Set.mem_iUnion.mpr ⟨Finset.univ.sup N + 1, Or.inr ⟨x, fun j => ?_, rfl⟩⟩
  exact stage_mono f S (Finset.le_sup (Finset.mem_univ j)) (hN j)

theorem closure_least (f : Operation A) {S U : Set A} (hS : S ⊆ U) (hU : ClosedUnder f U) :
    OMA.S_mo_298971_c2.closure f S ⊆ U := by
  have key : ∀ i, stage f S i ⊆ U := by
    intro i
    induction i with
    | zero => exact hS
    | succ i ih =>
      intro a ha
      have ha' : a ∈ stage f S i ∪
          {a | ∃ x : Fin f.1 → A, (∀ j, x j ∈ stage f S i) ∧ f.2 x = a} := ha
      rcases ha' with h | ⟨x, hx, rfl⟩
      · exact ih h
      · exact hU x fun j => ih (hx j)
  intro a ha
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ha
  exact key i hi

theorem closure_mono (f : Operation A) {S T : Set A} (h : S ⊆ T) : OMA.S_mo_298971_c2.closure f S ⊆ OMA.S_mo_298971_c2.closure f T :=
  closure_least f (h.trans (subset_closure f T)) (closed_closure f T)

theorem closure_eq (f : Operation A) {S : Set A} (h : ClosedUnder f S) : OMA.S_mo_298971_c2.closure f S = S :=
  Set.Subset.antisymm (closure_least f Set.Subset.rfl h) (subset_closure f S)

theorem closed_nullary (c : A) (T : Set A) : ClosedUnder (nullary c) T ↔ c ∈ T :=
  ⟨fun h => h (fun i => i.elim0) (fun i => i.elim0), fun h _ _ => h⟩

theorem closed_unary (u : A → A) (T : Set A) : ClosedUnder (unary u) T ↔ ∀ a ∈ T, u a ∈ T :=
  ⟨fun h a ha => h (fun _ => a) (fun _ => ha), fun h x hx => h (x (0 : Fin 1)) (hx (0 : Fin 1))⟩

theorem closed_binary (b : A → A → A) (T : Set A) :
    ClosedUnder (binary b) T ↔ ∀ a ∈ T, ∀ c ∈ T, b a c ∈ T := by
  constructor
  · intro h a ha c hc
    have h2 : ∀ j : Fin 2, (![a, c] : Fin 2 → A) j ∈ T := by
      intro j; fin_cases j <;> simpa
    have := h ![a, c] h2
    simpa [binary] using this
  · intro h x hx
    exact h (x (0 : Fin 2)) (hx (0 : Fin 2)) (x (1 : Fin 2)) (hx (1 : Fin 2))

/-- Part 1. -/
theorem suff (f g : Operation A) (h : Exchange f g) (S : Set A) (hS : ClosedUnder g S) :
    ClosedUnder g (OMA.S_mo_298971_c2.closure f S) := by
  have key : ∀ k : ℕ, ∀ y : Fin g.1 → A, (∀ l : Fin g.1, l.val < k → y l ∈ OMA.S_mo_298971_c2.closure f S) →
      (∀ l : Fin g.1, k ≤ l.val → y l ∈ S) → g.2 y ∈ OMA.S_mo_298971_c2.closure f S := by
    intro k
    induction k with
    | zero =>
      intro y _ h2
      exact subset_closure f S (hS y fun l => h2 l (Nat.zero_le _))
    | succ k ih =>
      intro y h1 h2
      by_cases hk : k < g.1
      · have hU : OMA.S_mo_298971_c2.closure f S ⊆
            {a | a ∈ OMA.S_mo_298971_c2.closure f S ∧ g.2 (Function.update y ⟨k, hk⟩ a) ∈ OMA.S_mo_298971_c2.closure f S} := by
          apply closure_least
          · intro a ha
            refine ⟨subset_closure f S ha, ih _ ?_ ?_⟩
            · intro l hl
              have hne : l ≠ ⟨k, hk⟩ := by
                intro e; rw [e] at hl; exact lt_irrefl _ hl
              rw [Function.update_of_ne hne]
              exact h1 l (Nat.lt_succ_of_lt hl)
            · intro l hl
              by_cases e : l = ⟨k, hk⟩
              · rw [e, Function.update_self]; exact ha
              · rw [Function.update_of_ne e]
                apply h2
                have : l.val ≠ k := fun e' => e (Fin.ext e')
                omega
          · intro x hx
            refine ⟨closed_closure f S x fun j => (hx j).1, ?_⟩
            refine closure_least f ?_ (closed_closure f S) (h y ⟨k, hk⟩ x)
            rintro a ((⟨j, rfl⟩ | ⟨l, _, rfl⟩) | ⟨j, rfl⟩)
            · exact (hx j).1
            · by_cases hlt : l.val < k + 1
              · exact h1 l hlt
              · exact subset_closure f S (h2 l (by omega))
            · exact (hx j).2
        have h3 := (hU (h1 ⟨k, hk⟩ (Nat.lt_succ_self k))).2
        rwa [Function.update_eq_self] at h3
      · refine ih y (fun l _ => h1 l ?_) (fun l _ => ?_)
        · have := l.isLt; omega
        · exfalso; have := l.isLt; omega
  intro y hy
  refine key g.1 y (fun l _ => hy l) (fun l hl => ?_)
  exfalso; have := l.isLt; omega

theorem fold_closed (g : Operation A) : ∀ (fs : List (Operation A)) (S : Set A),
    ClosedUnder g S → (∀ f ∈ fs, Exchange f g) →
      ClosedUnder g (fs.foldl (fun T f => OMA.S_mo_298971_c2.closure f T) S)
  | [], _, h, _ => h
  | f :: fs, S, h, hE =>
    fold_closed g fs _ (suff f g (hE f (by simp)) S h) fun f' hf' => hE f' (by simp [hf'])

theorem subset_fold : ∀ (fs : List (Operation A)) (S : Set A),
    S ⊆ fs.foldl (fun T f => OMA.S_mo_298971_c2.closure f T) S
  | [], _ => Set.Subset.rfl
  | f :: fs, S => (subset_closure f S).trans (subset_fold fs _)

theorem fold_least : ∀ (fs : List (Operation A)) (S U : Set A), S ⊆ U →
    (∀ g ∈ fs, ClosedUnder g U) → fs.foldl (fun T f => OMA.S_mo_298971_c2.closure f T) S ⊆ U
  | [], _, _, h, _ => h
  | f :: fs, _, U, h, hU =>
    fold_least fs _ U (closure_least f h (hU f (by simp))) fun g hg => hU g (by simp [hg])

theorem fold_all : ∀ (fs : List (Operation A)), fs.Pairwise (fun g f => Exchange f g) →
    ∀ (S : Set A), ∀ g ∈ fs, ClosedUnder g (fs.foldl (fun T f => OMA.S_mo_298971_c2.closure f T) S)
  | [], _, _, g, hg => by simp at hg
  | f :: fs, hp, S, g, hg => by
    rw [List.pairwise_cons] at hp
    rcases List.mem_cons.mp hg with rfl | hg'
    · exact fold_closed g fs _ (closed_closure g S) hp.1
    · exact fold_all fs hp.2 _ g hg'

/-- Part 3. -/
theorem crit (f g : Operation A) :
    (∀ S : Set A, ClosedUnder g S → ClosedUnder g (OMA.S_mo_298971_c2.closure f S)) ↔
      ∀ S : Set A, OMA.S_mo_298971_c2.closure g (OMA.S_mo_298971_c2.closure f S) ⊆ OMA.S_mo_298971_c2.closure f (OMA.S_mo_298971_c2.closure g S) := by
  constructor
  · intro h S
    exact closure_least g (closure_mono f (subset_closure g S)) (h _ (closed_closure g S))
  · intro h S hS
    have h1 := h S
    rw [closure_eq g hS] at h1
    have h2 : OMA.S_mo_298971_c2.closure g (OMA.S_mo_298971_c2.closure f S) = OMA.S_mo_298971_c2.closure f S :=
      Set.Subset.antisymm h1 (subset_closure g _)
    rw [← h2]
    exact closed_closure g _

/-- Part 4. -/
theorem exch_of_perm (f g : Operation A)
    (h : ∀ (y : Fin g.1 → A) (i : Fin g.1) (x : Fin f.1 → A), ∃ τ : Fin f.1 → Fin f.1,
      g.2 (Function.update y i (f.2 x)) = f.2 fun j => g.2 (Function.update y i (x (τ j)))) :
    Exchange f g := by
  intro y i x
  obtain ⟨τ, hτ⟩ := h y i x
  rw [hτ]
  exact closed_closure f _ _ fun j => subset_closure f _ (Or.inr ⟨τ j, rfl⟩)

theorem exch_null (f : Operation A) (c : A) : Exchange f (nullary c) :=
  fun _ i => i.elim0

theorem exch_group (G : Type*) [Group G] :
    Exchange (binary fun a b : G => a * b) (unary fun a : G => a⁻¹) := by
  apply exch_of_perm
  intro (y : Fin 1 → G) (i : Fin 1) (x : Fin 2 → G)
  refine ⟨(![1, 0] : Fin 2 → Fin 2), ?_⟩
  have hi : i = 0 := Subsingleton.elim _ _
  subst hi
  show (Function.update y 0 (x 0 * x 1) 0)⁻¹ =
    (Function.update y 0 (x ((![1, 0] : Fin 2 → Fin 2) 0)) 0)⁻¹ *
      (Function.update y 0 (x ((![1, 0] : Fin 2 → Fin 2) 1)) 0)⁻¹
  simp

theorem exch_dist (σ μ : A → A → A) (h1 : ∀ a b c, μ a (σ b c) = σ (μ a b) (μ a c))
    (h2 : ∀ a b c, μ (σ a b) c = σ (μ a c) (μ b c)) : Exchange (binary σ) (binary μ) := by
  apply exch_of_perm
  intro (y : Fin 2 → A) (i : Fin 2) (x : Fin 2 → A)
  refine ⟨id, ?_⟩
  show μ (Function.update y i (σ (x 0) (x 1)) 0) (Function.update y i (σ (x 0) (x 1)) 1) =
    σ (μ (Function.update y i (x 0) 0) (Function.update y i (x 0) 1))
      (μ (Function.update y i (x 1) 0) (Function.update y i (x 1) 1))
  fin_cases i
  · simp [h2]
  · simp [h1]

theorem group_eq (G : Type*) [Group G] (S : Set G) :
    OMA.S_mo_298971_c2.closure (binary fun a b : G => a * b)
        (OMA.S_mo_298971_c2.closure (unary fun a : G => a⁻¹) (OMA.S_mo_298971_c2.closure (nullary (1 : G)) S)) =
      (Subgroup.closure S : Set G) := by
  have hp : ([nullary (1 : G), unary fun a : G => a⁻¹, binary fun a b : G => a * b] :
      List (Operation G)).Pairwise (fun g f => Exchange f g) := by
    refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.Pairwise.cons ?_ List.Pairwise.nil))
    · intro f _; exact exch_null f 1
    · intro f hf
      rw [List.mem_singleton] at hf
      subst hf; exact exch_group G
    · intro f hf; simp at hf
  have hc := fold_all _ hp S
  have hs := subset_fold
    ([nullary (1 : G), unary fun a : G => a⁻¹, binary fun a b : G => a * b] : List (Operation G)) S
  apply Set.Subset.antisymm
  · refine fold_least
      ([nullary (1 : G), unary fun a : G => a⁻¹, binary fun a b : G => a * b] : List (Operation G))
      S _ Subgroup.subset_closure ?_
    intro g hg
    rcases List.mem_cons.mp hg with rfl | hg
    · exact (closed_nullary _ _).mpr (Subgroup.closure S).one_mem
    rcases List.mem_cons.mp hg with rfl | hg
    · exact (closed_unary _ _).mpr fun a ha => (Subgroup.closure S).inv_mem ha
    rw [List.mem_singleton] at hg
    subst hg
    exact (closed_binary _ _).mpr fun a ha c hc => (Subgroup.closure S).mul_mem ha hc
  · let H : Subgroup G :=
      { carrier := ([nullary (1 : G), unary fun a : G => a⁻¹, binary fun a b : G => a * b] :
          List (Operation G)).foldl (fun T f => OMA.S_mo_298971_c2.closure f T) S
        mul_mem' := fun {a b} ha hb =>
          (closed_binary _ _).mp (hc _ (by simp)) a ha b hb
        one_mem' := (closed_nullary _ _).mp (hc _ (by simp))
        inv_mem' := fun {a} ha => (closed_unary _ _).mp (hc _ (by simp)) a ha }
    exact (Subgroup.closure_le H).mpr hs

theorem semiring_eq (R : Type*) [Semiring R] (S : Set R) :
    OMA.S_mo_298971_c2.closure (binary fun a b : R => a + b)
        (OMA.S_mo_298971_c2.closure (binary fun a b : R => a * b)
          (OMA.S_mo_298971_c2.closure (nullary (1 : R)) (OMA.S_mo_298971_c2.closure (nullary (0 : R)) S))) =
      (Subsemiring.closure S : Set R) := by
  have hp : ([nullary (0 : R), nullary (1 : R), binary fun a b : R => a * b,
      binary fun a b : R => a + b] : List (Operation R)).Pairwise (fun g f => Exchange f g) := by
    refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.Pairwise.cons ?_
      (List.Pairwise.cons ?_ List.Pairwise.nil)))
    · intro f _; exact exch_null f 0
    · intro f _; exact exch_null f 1
    · intro f hf
      rw [List.mem_singleton] at hf
      subst hf
      exact exch_dist _ _ (fun a b c => mul_add a b c) (fun a b c => add_mul a b c)
    · intro f hf; simp at hf
  have hc := fold_all _ hp S
  have hs := subset_fold
    ([nullary (0 : R), nullary (1 : R), binary fun a b : R => a * b,
      binary fun a b : R => a + b] : List (Operation R)) S
  apply Set.Subset.antisymm
  · refine fold_least
      ([nullary (0 : R), nullary (1 : R), binary fun a b : R => a * b,
        binary fun a b : R => a + b] : List (Operation R))
      S _ Subsemiring.subset_closure ?_
    intro g hg
    rcases List.mem_cons.mp hg with rfl | hg
    · exact (closed_nullary _ _).mpr (Subsemiring.closure S).zero_mem
    rcases List.mem_cons.mp hg with rfl | hg
    · exact (closed_nullary _ _).mpr (Subsemiring.closure S).one_mem
    rcases List.mem_cons.mp hg with rfl | hg
    · exact (closed_binary _ _).mpr fun a ha c hc => (Subsemiring.closure S).mul_mem ha hc
    rw [List.mem_singleton] at hg
    subst hg
    exact (closed_binary _ _).mpr fun a ha c hc => (Subsemiring.closure S).add_mem ha hc
  · let H : Subsemiring R :=
      { carrier := ([nullary (0 : R), nullary (1 : R), binary fun a b : R => a * b,
          binary fun a b : R => a + b] : List (Operation R)).foldl (fun T f => OMA.S_mo_298971_c2.closure f T) S
        mul_mem' := fun {a b} ha hb =>
          (closed_binary _ _).mp (hc (binary fun a b : R => a * b) (by simp)) a ha b hb
        one_mem' := (closed_nullary _ _).mp (hc (nullary (1 : R)) (by simp))
        add_mem' := fun {a b} ha hb =>
          (closed_binary _ _).mp (hc (binary fun a b : R => a + b) (by simp)) a ha b hb
        zero_mem' := (closed_nullary _ _).mp (hc (nullary (0 : R)) (by simp)) }
    exact (Subsemiring.closure_le (t := H)).mpr hs

/-- Part 8. -/
theorem not_nec : ∃ f g : Operation (Fin 3),
    (∀ S : Set (Fin 3), ClosedUnder g S → ClosedUnder g (OMA.S_mo_298971_c2.closure f S)) ∧ ¬ Exchange f g := by
  refine ⟨unary fun a => if a = 0 then 1 else a, unary fun a => if a = 2 then 2 else a + 1,
    ?_, ?_⟩
  · intro S hS
    have hf : ClosedUnder (unary fun a : Fin 3 => if a = 0 then 1 else a) S := by
      rw [closed_unary]
      intro a ha
      by_cases h : a = 0
      · subst h
        have := (closed_unary _ _).mp hS 0 ha
        simpa using this
      · simpa [h] using ha
    rw [closure_eq _ hf]
    exact hS
  · intro h
    have h1 : (2 : Fin 3) ∈ OMA.S_mo_298971_c2.closure (unary fun a : Fin 3 => if a = 0 then 1 else a)
        ((Set.range fun _ : Fin 1 => (0 : Fin 3)) ∪
          {a | ∃ l : Fin 1, l ≠ 0 ∧ (fun _ : Fin 1 => (0 : Fin 3)) l = a} ∪
          Set.range fun _ : Fin 1 => (1 : Fin 3)) :=
      h (fun _ => (0 : Fin 3)) (0 : Fin 1) (fun _ => (0 : Fin 3))
    have h2 := closure_least _ (U := {a : Fin 3 | a ≠ 2}) ?_ ?_ h1
    · exact h2 rfl
    · rintro a ((⟨j, rfl⟩ | ⟨l, _, rfl⟩) | ⟨j, rfl⟩)
      · show (0 : Fin 3) ≠ 2
        decide
      · show (0 : Fin 3) ≠ 2
        decide
      · show (1 : Fin 3) ≠ 2
        decide
    · rw [closed_unary]
      intro a ha
      fin_cases a <;> simp_all

end W298971

theorem OMA.solution : type_of% @OMA.S_mo_298971_c2.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro A f g h S hS
    exact W298971.suff f g h S hS
  · intro A fs hp S
    exact ⟨W298971.subset_fold fs S, W298971.fold_all fs hp S,
      fun U hU hc => W298971.fold_least fs S U hU hc⟩
  · intro A f g
    exact W298971.crit f g
  · intro A f g h
    exact W298971.exch_of_perm f g h
  · intro G _
    exact ⟨W298971.exch_group G, W298971.group_eq G⟩
  · intro R _
    exact ⟨W298971.exch_dist _ _ (fun a b c => mul_add a b c) (fun a b c => add_mul a b c),
      W298971.semiring_eq R⟩
  · intro A σ μ h1 h2
    exact W298971.exch_dist σ μ h1 h2
  · exact W298971.not_nec
