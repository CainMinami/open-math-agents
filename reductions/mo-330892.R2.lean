import OMAStatements.S_mo_330892

-- Credit: @PythonProgrammer77
-- A reduction to a binary matrix, with the coordinate topology isolated as H2.
-- The consistency construction motivating H1 is in the paper linked from
-- Left to Solve note 3432076. The ZFC existence of the matrix remains open.

namespace OMA.R_mo_330892_R2

open Set TopologicalSpace

/-- A binary array v with distinguished zero and triangular rows. A countable
set of columns can be avoided. Countable requests reflect to a countable set
of representatives, and any unbounded family of distinct distinguished rows
admits a copy on the requested columns of some member. No topology is used. -/
def H1 : Prop :=
  ∃ (I X : Type) (_ : LinearOrder I) (v : X → I → Bool) (r : I → X) (o : X),
    Function.Injective v ∧
    (∀ t, v o t = false) ∧ (∀ i t, i ≤ t → v (r i) t = true) ∧
    (∀ S : Set I, S.Countable → ∃ i, ∀ t ∈ S, v (r i) t = false) ∧
    (∀ f : X → Set I, (∀ x, (f x).Countable) →
      ∃ S : Set I, S.Countable ∧ ∃ B : Set X, B.Countable ∧
        (∀ b ∈ B, f b ⊆ S) ∧ ∀ x, ∃ b ∈ B, EqOn (v b) (v x) S) ∧
    (∀ B : Set I, ¬ BddAbove B → InjOn r B →
      ∀ f : I → Set I, (∀ i, (f i).Countable) →
        ∃ i ∈ B, ∃ j ∈ B, i ≠ j ∧ EqOn (v (r i)) (v (r j)) (f i))

/-- Countable-coordinate cylinders give a Hausdorff P-space on any
injectively coded set. No ordering or reflection assumption is needed. -/
def H2 : Prop :=
  ∀ (I X : Type) (v : X → I → Bool), Function.Injective v →
    ∃ (_ : TopologicalSpace X) (_ : T2Space X),
      (∀ U : Set X, IsGδ U → IsOpen U) ∧
      ∀ U : Set X, IsOpen U ↔
        ∀ x ∈ U, ∃ S : Set I, S.Countable ∧ ∀ y, EqOn (v x) (v y) S → y ∈ U

theorem main : H1 → H2 → type_of% @OMA.S_mo_330892.main := by
  classical
  rintro ⟨I, X, lo, v, r, o, hv, ho, ht, hz, hR, hC⟩ htop
  letI := lo
  obtain ⟨τ, hT, hP, hopen⟩ := htop I X v hv
  letI := τ
  letI := hT
  have hl : LindelofSpace X := by
    refine ⟨isLindelof_iff_countable_subcover.mpr ?_⟩
    intro ι U hu hc
    choose k hk using fun x => mem_iUnion.mp (hc (mem_univ x))
    choose f hf hF using fun x => (hopen _).mp (hu (k x)) x (hk x)
    obtain ⟨S, _, B, hb, hsub, hmatch⟩ := hR f hf
    refine ⟨k '' B, hb.image _, ?_⟩
    intro x _
    obtain ⟨b, h, e⟩ := hmatch x
    exact mem_iUnion₂.mpr ⟨k b, ⟨b, h, rfl⟩, hF b x (e.mono (hsub b h))⟩
  refine ⟨X, τ, hT, hl, hP, range r, o, ⟨?_, ?_⟩, ?_⟩
  · refine mem_closure_iff.mpr ?_
    intro U hu hx
    obtain ⟨S, hs, hS⟩ := (hopen _).mp hu o hx
    obtain ⟨i, hi⟩ := hz S hs
    exact ⟨r i, hS _ (fun t h => (ho t).trans (hi t h).symm), i, rfl⟩
  · rintro ⟨i, hi⟩
    have h := ht i i le_rfl
    rw [hi, ho] at h
    contradiction
  · intro D hD hd h
    choose j hj using fun x : D => hD x.property
    have inj : InjOn r (range j) := by
      rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ e
      rw [hj, hj] at e
      exact congrArg j (Subtype.ext e)
    have sep : ∀ i, ∃ S : Set I, S.Countable ∧
        (i ∈ range j → ∀ k ∈ range j, EqOn (v (r i)) (v (r k)) S → i = k) := by
      intro i
      by_cases hi : i ∈ range j
      · obtain ⟨x, rfl⟩ := hi
        have hx : r (j x) ∈ D := (hj x).symm ▸ x.property
        obtain ⟨U, hu, huD⟩ := isDiscrete_iff_forall_mem_exists_isOpen.mp hd _ hx
        have hU : r (j x) ∈ U ∩ D := huD.symm ▸ mem_singleton _
        obtain ⟨S, hs, hS⟩ := (hopen U).mp hu _ hU.1
        refine ⟨S, hs, ?_⟩
        rintro _ _ ⟨y, rfl⟩ e
        have hy : r (j y) ∈ D := (hj y).symm ▸ y.property
        have hxy : r (j y) ∈ U ∩ D := ⟨hS _ e, hy⟩
        rw [huD, mem_singleton_iff] at hxy
        exact inj (mem_range_self x) (mem_range_self y) hxy.symm
      · exact ⟨∅, countable_empty, fun h' => (hi h').elim⟩
    choose f hf hsep using sep
    have hb : BddAbove (range j) := by
      by_contra hn
      obtain ⟨a, ha, b, hb, hne, e⟩ := hC (range j) hn inj f hf
      exact hne (hsep a ha b hb e)
    obtain ⟨t, hbound⟩ := hb
    have hU : IsOpen {x | v x t = false} := by
      refine (hopen _).mpr ?_
      intro x hx
      exact ⟨{t}, countable_singleton _, fun _ e => (e (mem_singleton t)).symm.trans hx⟩
    obtain ⟨x, hx, hxd⟩ := mem_closure_iff.mp h _ hU (ho t)
    let y : D := ⟨x, hxd⟩
    have ht' := ht (j y) t (hbound (mem_range_self y))
    rw [hj y] at ht'
    exact Bool.false_ne_true ((show v x t = false from hx).symm.trans ht')

end OMA.R_mo_330892_R2
