import OMAStatements.S_mo_115479_c2

namespace OMA.S_mo_115479_c2
variable {n : ℕ}

private lemma memF {s : Finset (Row n)} :
    s ∈ maximalSections n ↔ s.Nonempty ∧ separates s ∧ Maximal sectionOfCube s := by
  classical
  simp [maximalSections]

private lemma memZ {k : Coeff n} {r : Row n} :
    r ∈ zeros k ↔ ∑ i, k i * sign (r i) = 0 := by
  simp [zeros]

private lemma compress (s : Finset (Row n)) (hs : s.Nonempty) :
    ∃ r : Fin n → ↥s, ∀ P : (Fin n → ℚ) → Prop,
      P 0 → (∀ x y, P x → P y → P (x + y)) →
      (∀ (a : ℚ) x, P x → P (a • x)) →
      (∀ j, P (fun i => (sign ((r j).val i) : ℚ))) →
      ∀ t : ↥s, P (fun i => (sign (t.val i) : ℚ)) := by
  classical
  let v : ↥s → Fin n → ℚ := fun t i => sign (t.val i)
  obtain ⟨κ, a, ha, he, hi⟩ := exists_linearIndependent' ℚ v
  let := Fintype.ofInjective a ha
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card κ ≤ Fintype.card (Fin n) by
      simpa using hi.fintype_card_le_finrank)
  obtain ⟨t, ht⟩ := hs
  let r := Function.extend e a (fun _ => (⟨t, ht⟩ : ↥s))
  refine ⟨r, ?_⟩
  intro P h0 hadd hmul hr u
  have hu : v u ∈ Submodule.span ℚ (Set.range (v ∘ a)) := by
    rw [he]
    exact Submodule.subset_span (Set.mem_range_self u)
  change P (v u)
  refine Submodule.span_induction (p := fun x _ => P x) ?_ h0
    (fun x y _ _ => hadd x y) (fun c x _ => hmul c x) hu
  rintro _ ⟨i, rfl⟩
  have h : P (v (r (e i))) := hr _
  rw [show r (e i) = a i from e.injective.extend_apply a _ i] at h
  exact h

private lemma lower {T : Finset (Coeff n)} (h : tests T) :
    (maximalSections n).card ≤ T.card := by
  classical
  suffices maximalSections n ⊆ T.image zeros from
    (Finset.card_le_card this).trans Finset.card_image_le
  intro s hs
  obtain ⟨hne, sep, hm⟩ := memF.mp hs
  obtain ⟨r, hr⟩ := compress s hne
  let x : Fin n → Fin n → ℤ := fun i j => sign ((r j).val i)
  have hx : Function.Injective x := by
    intro i l hil
    apply sep
    intro t ht
    have eq := hr (fun y => y i = y l) rfl
      (fun y z hy hz => by simp [hy, hz])
      (fun c y hy => by simp [hy])
      (fun j => by dsimp only; exact_mod_cast (show sign ((r j).val i) = sign ((r j).val l)
        from congrFun hil j)) ⟨t, ht⟩
    change (sign (t i) : ℚ) = sign (t l) at eq
    cases hi : t i <;> cases hl : t l <;> try rfl
    all_goals norm_num [sign, hi, hl] at eq
  obtain ⟨k, hk, he⟩ := hm.1
  obtain ⟨w, hw, hwx⟩ := h.2 x hx
    (fun i j => by simp [x, sign])
    ⟨k, hk, fun j => memZ.mp (he.symm ▸ (r j).property : (r j).val ∈ zeros k)⟩
  have sub : s ≤ zeros w := by
    intro t ht
    apply memZ.mpr
    have eq := hr (fun y => ∑ i, (w i : ℚ) * y i = 0)
      (by simp)
      (fun y z hy hz => by simp [mul_add, Finset.sum_add_distrib, hy, hz])
      (fun c y hy => by simp [mul_left_comm (w _ : ℚ) c, ← Finset.mul_sum, hy])
      (fun j => by dsimp [x] at hwx; dsimp only; exact_mod_cast hwx j) ⟨t, ht⟩
    dsimp at eq
    exact_mod_cast eq
  exact Finset.mem_image.mpr ⟨w, hw, le_antisymm (hm.2 ⟨w, h.1 w hw, rfl⟩ sub) sub⟩


private lemma upper (n : ℕ) :
    ∃ T : Finset (Coeff n), tests T ∧ T.card ≤ (maximalSections n).card := by
  classical
  have reps : ∀ s : ↥(maximalSections n), ∃ k : Coeff n, k ≠ 0 ∧ zeros k = s.val :=
    fun s => (memF.mp s.property).2.2.1
  choose f hf using reps
  refine ⟨Finset.univ.image f, ⟨?_, ?_⟩, Finset.card_image_le.trans (by simp)⟩
  · intro k hk
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hk
    exact (hf s).1
  intro x hx hb hd
  obtain ⟨k, hk, hzero⟩ := hd
  let r : Fin n → Row n := fun j i => decide (x i j = 1)
  have hr (i j : Fin n) : sign (r j i) = x i j := by
    rcases hb i j with h | h <;> norm_num [r, sign, h]
  have hmem (j : Fin n) : r j ∈ zeros k := by
    apply memZ.mpr
    simp_rw [hr]
    exact hzero j
  let U := Finset.univ.filter fun s : Finset (Row n) => sectionOfCube s ∧ zeros k ≤ s
  have hu (s : Finset (Row n)) : s ∈ U ↔ sectionOfCube s ∧ zeros k ≤ s := by simp [U]
  obtain ⟨s, hs, hmax⟩ := U.exists_max_image Finset.card
    ⟨zeros k, (hu _).mpr ⟨⟨k, hk, rfl⟩, le_rfl⟩⟩
  obtain ⟨hsec, hsub⟩ := (hu _).mp hs
  have hsf : s ∈ maximalSections n := by
    apply memF.mpr
    refine ⟨?_, ?_, hsec, ?_⟩
    · obtain ⟨j, _⟩ := Function.ne_iff.mp hk
      exact ⟨r j, hsub (hmem j)⟩
    · intro i l hil
      apply hx
      funext j
      rw [← hr i j, ← hr l j, hil _ (hsub (hmem j))]
    · intro t ht hst
      exact (Finset.eq_of_subset_of_card_le hst
        (hmax t ((hu _).mpr ⟨ht, hsub.trans hst⟩))).symm.le
  let u : ↥(maximalSections n) := ⟨s, hsf⟩
  refine ⟨f u, Finset.mem_image_of_mem _ (Finset.mem_univ u), fun j => ?_⟩
  have hz : r j ∈ zeros (f u) := by rw [(hf u).2]; exact hsub (hmem j)
  simpa only [hr] using memZ.mp hz

end OMA.S_mo_115479_c2

open OMA.S_mo_115479_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_115479_c2.main := by
  intro n
  obtain ⟨T, hT, hc⟩ := upper n
  refine ⟨⟨T, hT, le_antisymm hc (lower hT)⟩, ?_⟩
  rintro _ ⟨S, hS, rfl⟩
  exact lower hS
