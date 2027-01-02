import OMAStatements.S_mo_439903_c2

open OMA.S_mo_439903_c2
noncomputable section

private def empirical (X : Type) :
    (X → Samples X → ℚ) →ₗ[Samples X → ℚ] (Samples X → ℚ) where
  toFun f d := (∑ x ∈ d.val, f x d) / (d.val.card : ℚ)
  map_add' f g := by
    funext d
    simp [Finset.sum_add_distrib, add_div]
  map_smul' a f := by
    funext d
    simp [← Finset.mul_sum, mul_div_assoc]

private theorem faithful (X : Type) : FaithfulMean (empirical X) := by
  constructor
  · funext d
    have h : (d.val.card : ℚ) ≠ 0 := by
      exact_mod_cast (Finset.card_pos.mpr d.property).ne'
    simp [empirical, h]
  · intro A
    constructor
    · intro h
      apply Set.eq_empty_of_forall_notMem
      intro x hx
      have e := congrFun h (⟨{x}, Finset.singleton_nonempty x⟩ : Samples X)
      simp [empirical, ind, hx] at e
    · rintro rfl
      have z : (ind (∅ : Set X) : X → Samples X → ℚ) = 0 := by
        funext x
        simp [ind]
      rw [z, map_zero]

variable {X R : Type} [CommRing R] {L : (X → R) →ₗ[R] R}

private theorem levels (h : FaithfulMean L) (i : ℕ) (B : Set (ℕ → X)) (s : ℕ → X) :
    (expect L i (ind B) s ≠ 0 ↔ ∃ x, Function.update s i x ∈ B) ∧
    (expect L i (ind B) s = 1 ↔ ∀ x, Function.update s i x ∈ B) := by
  let C : Set X := {x | Function.update s i x ∈ B}
  change (L (ind C) ≠ 0 ↔ C.Nonempty) ∧ (L (ind C) = 1 ↔ ∀ x, x ∈ C)
  have hc : (ind Cᶜ : X → R) = 1 - ind C := by
    funext x
    by_cases hx : x ∈ C <;> simp [ind, hx]
  constructor
  · rw [Ne, h.2, Set.nonempty_iff_ne_empty]
  · rw [eq_comm, ← sub_eq_zero, ← h.1, ← map_sub, ← hc, h.2]
    simp [Set.ext_iff]

private theorem innerRect {A : Set (ℕ → X)} (h : Finitary A) (i : ℕ) (s : ℕ → X) :
    ∃ B, Rectangle B ∧ B ⊆ A ∧ ∀ x, Function.update s i x ∈ A →
      Function.update s i x ∈ B := by
  obtain ⟨d, hd⟩ := h
  let p : ℕ → Set X := fun j => if j = i then {x | Function.update s i x ∈ A} else {s j}
  refine ⟨{t | ∀ j ∈ insert i d, t j ∈ p j}, ⟨insert i d, p, rfl⟩, ?_, ?_⟩
  · intro t ht
    have hi := ht i (Finset.mem_insert_self _ _)
    simp [p] at hi
    apply (hd t (Function.update s i (t i)) ?_).mpr hi
    intro j hj
    have hj' := ht j (Finset.mem_insert_of_mem hj)
    by_cases e : j = i
    · simp [e]
    · simpa [p, e] using hj'
  · intro x hx j _
    by_cases e : j = i <;> simp [p, e, hx]

theorem OMA.solution : type_of% @OMA.S_mo_439903_c2.main := by
  constructor
  · intro X _
    exact ⟨empirical X, faithful X, fun _ _ => rfl⟩
  intro X R _ _ _ L h i
  constructor
  · intro f g
    funext s
    have e := L.map_smul (expect L i g s) (fun x => f (Function.update s i x))
    simp only [expect, Pi.mul_apply, Function.update_idem]
    rw [mul_comm]
    refine e.symm.trans (congrArg L ?_)
    funext x
    exact mul_comm _ _
  intro A ha
  constructor <;> ext s <;> simp only [project, Set.mem_iUnion, Set.mem_ofPred_eq]
  · constructor
    · rintro ⟨B, _, sub, hb⟩
      obtain ⟨x, hx⟩ := (levels h i B s).1.mp hb
      exact ⟨x, sub hx⟩
    · rintro ⟨x, hx⟩
      obtain ⟨B, rect, sub, incl⟩ := innerRect ha i s
      exact ⟨B, rect, sub, (levels h i B s).1.mpr ⟨x, incl x hx⟩⟩
  · constructor
    · rintro ⟨B, _, sub, hb⟩ x
      exact sub ((levels h i B s).2.mp hb x)
    · intro hall
      obtain ⟨B, rect, sub, incl⟩ := innerRect ha i s
      exact ⟨B, rect, sub, (levels h i B s).2.mpr fun x => incl x (hall x)⟩
end
