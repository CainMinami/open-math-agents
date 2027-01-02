import OMAStatements.S_mo_354445_c2

namespace OMA.S_mo_354445_c2

private theorem inside {n k : ℕ} (a : ↥(layer n k)) :
    supportOf a.val ⊆ Finset.Icc 1 n := by
  have ha := Finset.mem_powerset.mp (Finset.mem_filter.mp a.property).1
  intro p hp
  obtain ⟨hpr, hd, _⟩ := Nat.mem_primeFactors.mp hp
  obtain ⟨x, hx, hpx⟩ := (hpr.prime.dvd_finsetProd_iff (fun x : ℕ => x)).mp hd
  have h := Finset.mem_Icc.mp (ha hx)
  exact Finset.mem_Icc.mpr ⟨hpr.pos, (Nat.le_of_dvd h.1 hpx).trans h.2⟩

private theorem smaller {n k : ℕ} (a : ↥(layer n (k + 1))) :
    ∃ b : ↥(layer n k), supportOf b.val ⊆ supportOf a.val := by
  have hc := (Finset.mem_filter.mp a.property).2
  obtain ⟨s, hs, he⟩ := Finset.exists_subset_card_eq
    (show k ≤ (supportOf a.val).card by omega)
  have eq : supportOf s = s :=
    Nat.primeFactors_prod fun _ hp => (Nat.mem_primeFactors.mp (hs hp)).1
  exact ⟨⟨s, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
    (hs.trans (inside a)), by rw [eq, he]⟩⟩, by change supportOf s ⊆ _; rwa [eq]⟩

private noncomputable def space (n : ℕ) : DeltaComplex n where
  cells := layer n
  bounded := by
    intro k hk
    apply Finset.eq_empty_of_forall_notMem
    intro A ha
    have h := Finset.card_le_card (inside (n := n) (k := k) ⟨A, ha⟩)
    change (supportOf A).card ≤ _ at h
    rw [(Finset.mem_filter.mp ha).2, Nat.card_Icc] at h
    omega
  face _ _ a := (smaller a).choose
  identity _ _ _ _ _ := rfl

end OMA.S_mo_354445_c2

open OMA.S_mo_354445_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_354445_c2.main := by
  constructor
  · intro n
    exact ⟨space n, rfl, rfl, fun _ _ a => (smaller a).choose_spec⟩
  · have h : (Finset.Icc 1 1 : Finset ℕ).powerset = {∅, {1}} := by decide
    unfold alternating layer
    rw [h]
    simp only [Finset.sum_range_succ, Finset.filter_insert, Finset.filter_singleton]
    norm_num [supportOf]
