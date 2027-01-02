import OMAStatements.S_mo_514710_c2

open OMA.S_mo_514710_c2

namespace LocalProof

variable {L V I : Type} [Order.Frame L]

private theorem cutImp (u a b : L) :
    u ⊓ (u ⊓ a ⇨ u ⊓ b) = u ⊓ (a ⇨ b) := by
  apply le_antisymm
  · refine le_inf inf_le_left (le_himp_iff.mpr ?_)
    rw [inf_comm u, inf_assoc]
    exact himp_inf_le.trans inf_le_right
  · refine le_inf inf_le_left (le_himp_iff.mpr (le_inf ?_ ?_))
    · exact inf_le_right.trans inf_le_left
    · exact (inf_le_inf inf_le_right inf_le_right).trans himp_inf_le

private theorem restrictTerm (u : L) (x : V → L) (t : Term V) :
    t.atOpen u x = u ⊓ t.atOpen ⊤ x := by
  induction t with
  | var i => simp [Term.atOpen]
  | one => simp [Term.atOpen]
  | zero => simp [Term.atOpen]
  | meet a b ha hb =>
    simp only [Term.atOpen, ha, hb]
    rw [inf_inf_inf_comm, inf_idem]
  | join a b ha hb =>
    simp only [Term.atOpen, ha, hb, inf_sup_left]
  | imp a b ha hb =>
    simp only [Term.atOpen, ha, hb, top_inf_eq]
    exact cutImp _ _ _

private theorem localLe (u : L) (x : V → L) (a b : Term V) :
    a.atOpen u x ≤ b.atOpen u x ↔ u ≤ (a.atOpen ⊤ x ⇨ b.atOpen ⊤ x) := by
  rw [restrictTerm u x a, restrictTerm u x b, le_himp_iff]
  exact ⟨fun h => h.trans inf_le_right, fun h => le_inf inf_le_left h⟩

theorem criterion (p : Law V I) : p.internal L ↔ p.test L := by
  constructor
  · intro h x
    let u := ⨅ i, ((p.lhs i).atOpen ⊤ x ⇨ (p.rhs i).atOpen ⊤ x)
    apply (localLe u x _ _).mp
    apply h
    intro i
    exact (localLe u x _ _).mpr (iInf_le _ i)
  · intro h u x hx
    apply (localLe u x _ _).mpr
    exact (le_iInf fun i => (localLe u x _ _).mp (hx i)).trans (h x)

end LocalProof

theorem OMA.solution : type_of% @OMA.S_mo_514710_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro C _ _ c X S I f
    constructor
    · intro hf s t h
      apply hf
      funext i
      have e : topFibre c (f s i) = topFibre c (f t i) := congrFun h i
      rw [← c.χ_pullback_obj_mk_truth_arrow (f s i),
          ← c.χ_pullback_obj_mk_truth_arrow (f t i)]
      unfold topFibre at e
      unfold CategoryTheory.Subobject.Classifier.truth_as_subobject
      rw [e]
    · intro hf s t h
      apply hf
      simp only [h]
  · intro V I L _ p
    exact ⟨LocalProof.criterion p, fun h => h ⊤⟩
  · intro L _
    rw [LocalProof.criterion]
    simp [Law.test, booleanLaw, Term.atOpen]
    exact ⟨fun h x => h (fun _ => x), fun h x => h (x ())⟩
