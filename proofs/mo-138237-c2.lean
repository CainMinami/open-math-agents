import OMAStatements.S_mo_138237_c2

open OMA.S_mo_138237_c2

variable {V : Type}

/-- 去掉所有出现在阴性测试中的点。 -/
private def remaining (F Y : Set (Set V)) : Set V :=
  (⋃₀ (F \ Y))ᶜ

private theorem subset_remaining (F : Set (Set V)) (P : Set V) :
    P ⊆ remaining F (outcome F P) := by
  intro x hx hneg
  obtain ⟨Q, hQ, hxQ⟩ := Set.mem_sUnion.mp hneg
  exact hQ.2 ⟨hQ.1, x, hxQ, hx⟩

private theorem outcome_remaining (F : Set (Set V)) (P : Set V) :
    outcome F (remaining F (outcome F P)) = outcome F P := by
  apply Set.Subset.antisymm
  · rintro Q ⟨hQ, x, hxQ, hx⟩
    by_contra hn
    exact hx (Set.mem_sUnion.mpr ⟨Q, ⟨hQ, hn⟩, hxQ⟩)
  · rintro Q ⟨hQ, x, hxQ, hx⟩
    exact ⟨hQ, x, hxQ, subset_remaining F P hx⟩

private theorem greatest_iff (F : Set (Set V)) (C : Set V) :
    IsGreatest {P | outcome F P = outcome F C} C ↔
      remaining F (outcome F C) = C := by
  constructor
  · intro h
    have hm : remaining F (outcome F C) ∈ {P | outcome F P = outcome F C} :=
      outcome_remaining F C
    exact Set.Subset.antisymm (h.2 hm) (subset_remaining F C)
  · intro h
    refine ⟨rfl, ?_⟩
    intro P hP
    change outcome F P = outcome F C at hP
    have hp := subset_remaining F P
    rw [hP, h] at hp
    exact hp

private theorem basis_iff_recovery (E F : Set (Set V)) :
    IsSetBasis E F ↔ ∀ C ∈ candidates E, remaining F (outcome F C) = C := by
  constructor
  · intro h C hC
    obtain ⟨G, hGF, hG⟩ := h Cᶜ hC
    refine Set.Subset.antisymm ?_ (subset_remaining F C)
    intro x hx
    by_contra hxC
    have hxG : x ∈ ⋃₀ G := by
      rw [hG]
      exact hxC
    obtain ⟨Q, hQ, hxQ⟩ := Set.mem_sUnion.mp hxG
    apply hx
    refine Set.mem_sUnion.mpr ⟨Q, ⟨hGF hQ, ?_⟩, hxQ⟩
    rintro ⟨_, y, hyQ, hyC⟩
    have hy : y ∈ Cᶜ := by
      rw [← hG]
      exact Set.mem_sUnion.mpr ⟨Q, hQ, hyQ⟩
    exact hy hyC
  · intro h e he
    refine ⟨F \ outcome F eᶜ, fun _ hQ => hQ.1, ?_⟩
    have hc := h eᶜ (by simpa [candidates] using he)
    simpa only [remaining, compl_compl] using congrArg (fun S : Set V => Sᶜ) hc

private theorem recovery_iff_strict (D F : Set (Set V)) (hd : IsLowerSet D) :
    (∀ C ∈ D, remaining F (outcome F C) = C) ↔ IsStrictDesign D F := by
  classical
  constructor
  · intro h
    refine ⟨fun Y => if remaining F Y ∈ D then some (remaining F Y) else none, ?_⟩
    intro P C
    by_cases hp : P ∈ D
    · simp [h P hp, hp]
    · have hn : remaining F (outcome F P) ∉ D :=
        fun hr => hp (hd (subset_remaining F P) hr)
      simp [hn, hp]
  · rintro ⟨decode, h⟩ C hC
    have hdec : decode (outcome F (remaining F (outcome F C))) = some C := by
      rw [outcome_remaining]
      exact (h C C).mpr ⟨hC, rfl⟩
    exact ((h _ C).mp hdec).2

theorem OMA.solution : type_of% @OMA.S_mo_138237_c2.main := by
  classical
  intro V E
  have hs (hd : IsLowerSet (candidates E)) (F : Set (Set V)) :
      IsSetBasis E F ↔ IsStrictDesign (candidates E) F :=
    (basis_iff_recovery E F).trans (recovery_iff_strict _ F hd)
  refine ⟨?_, hs, ?_⟩
  · intro F
    simp only [greatest_iff, basis_iff_recovery]
  · intro hV
    have hE : IsSetBasis E E := by
      intro e he
      exact ⟨{e}, Set.singleton_subset_iff.mpr he, Set.sUnion_singleton e⟩
    have hex : ∃ n, n ∈ sizes (IsSetBasis E) :=
      ⟨E.ncard, E, Set.toFinite E, hE, rfl⟩
    have hmin : IsLeast (sizes (IsSetBasis E)) (Nat.find hex) :=
      ⟨Nat.find_spec hex, fun _ hm => Nat.find_min' hex hm⟩
    refine ⟨_, hmin, ?_⟩
    intro hd
    have heq : IsSetBasis E = IsStrictDesign (candidates E) :=
      funext fun F => propext (hs hd F)
    rw [← heq]
    exact hmin
