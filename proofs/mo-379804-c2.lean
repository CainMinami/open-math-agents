import OMAStatements.S_mo_379804_c2

open OMA.S_mo_379804_c2

namespace LineageProof

variable {X : Type}

private def alt : Lin X → Lin X → Lin X
  | none, b => b
  | some A, none => some A
  | some A, some B => some (A ∪ B)

private def joint : Lin X → Lin X → Lin X
  | some A, some B => some (A ∪ B)
  | _, _ => none

private theorem joint_comm (a b : Lin X) : joint a b = joint b a := by
  cases a <;> cases b <;> simp [joint, Set.union_comm]

private theorem joint_alt (a b c : Lin X) :
    joint a (alt b c) = alt (joint a b) (joint a c) := by
  cases a <;> cases b <;> cases c <;> simp [alt, joint]
  ext x
  simp only [Set.mem_union]
  tauto

private abbrev linSemiring (X : Type) : CommSemiring (Lin X) where
  zero := none
  one := some ∅
  add := alt
  mul := joint
  nsmul := by
    letI : Zero (Lin X) := ⟨none⟩
    letI : Add (Lin X) := ⟨alt⟩
    exact nsmulRec
  zero_add a := by cases a <;> rfl
  add_zero a := by cases a <;> rfl
  add_comm a b := by
    change alt a b = alt b a
    cases a <;> cases b <;> simp [alt, Set.union_comm]
  add_assoc a b c := by
    change alt (alt a b) c = alt a (alt b c)
    cases a <;> cases b <;> cases c <;> simp [alt, Set.union_assoc]
  zero_mul a := by cases a <;> rfl
  mul_zero a := by cases a <;> rfl
  one_mul a := by
    change joint (some ∅) a = a
    cases a <;> simp [joint]
  mul_one a := by
    change joint a (some ∅) = a
    cases a <;> simp [joint]
  mul_comm := joint_comm
  mul_assoc a b c := by
    change joint (joint a b) c = joint a (joint b c)
    cases a <;> cases b <;> cases c <;> simp [joint, Set.union_assoc]
  left_distrib := joint_alt
  right_distrib a b c := by
    change joint (alt a b) c = alt (joint a c) (joint b c)
    rw [joint_comm, joint_alt, joint_comm c a, joint_comm c b]

private theorem noWitness : lineage (∅ : Set (Set X)) = none := by
  simp [lineage]

private theorem singleWitness (A : Set X) : lineage {A} = some A := by
  simp [lineage]

private theorem onto : Function.Surjective (lineage (X := X)) := by
  rintro (_ | A)
  · exact ⟨∅, noWitness⟩
  · exact ⟨{A}, singleWitness A⟩

private theorem mapAlt (W V : Set (Set X)) :
    lineage (W ∪ V) = alt (lineage W) (lineage V) := by
  rcases W.eq_empty_or_nonempty with rfl | hW
  · simp [noWitness, alt]
  rcases V.eq_empty_or_nonempty with rfl | hV
  · simp [lineage, hW, alt]
  have h : (W ∪ V).Nonempty := hW.mono Set.subset_union_left
  simp [lineage, h, hW, hV, alt, Set.sUnion_union]

/- 两侧都有见证时，每个贡献符号都能随某次联合推导出现。
   反过来，联合推导中的符号必来自一侧。 -/
private theorem contributors {W V : Set (Set X)} (hW : W.Nonempty) (hV : V.Nonempty) :
    ⋃₀ (jointWitnesses W V) = (⋃₀ W) ∪ (⋃₀ V) := by
  ext x
  constructor
  · intro hx
    obtain ⟨C, hC, hxC⟩ := Set.mem_sUnion.mp hx
    obtain ⟨A, hA, B, hB, rfl⟩ := hC
    rcases hxC with hxA | hxB
    · exact Or.inl (Set.mem_sUnion.mpr ⟨A, hA, hxA⟩)
    · exact Or.inr (Set.mem_sUnion.mpr ⟨B, hB, hxB⟩)
  · rintro (hx | hx)
    · obtain ⟨A, hA, hxA⟩ := Set.mem_sUnion.mp hx
      obtain ⟨B, hB⟩ := hV
      exact Set.mem_sUnion.mpr ⟨A ∪ B, ⟨A, hA, B, hB, rfl⟩, Or.inl hxA⟩
    · obtain ⟨B, hB, hxB⟩ := Set.mem_sUnion.mp hx
      obtain ⟨A, hA⟩ := hW
      exact Set.mem_sUnion.mpr ⟨A ∪ B, ⟨A, hA, B, hB, rfl⟩, Or.inr hxB⟩

private theorem mapJoint (W V : Set (Set X)) :
    lineage (jointWitnesses W V) = joint (lineage W) (lineage V) := by
  rcases W.eq_empty_or_nonempty with rfl | hW
  · have h : jointWitnesses ∅ V = ∅ := by ext x; simp [jointWitnesses]
    rw [h, noWitness]
    cases lineage V <;> rfl
  rcases V.eq_empty_or_nonempty with rfl | hV
  · have h : jointWitnesses W ∅ = ∅ := by ext x; simp [jointWitnesses]
    rw [h, noWitness]
    cases lineage W <;> rfl
  have h : (jointWitnesses W V).Nonempty := by
    obtain ⟨A, hA⟩ := hW
    obtain ⟨B, hB⟩ := hV
    exact ⟨A ∪ B, A, hA, B, hB, rfl⟩
  simp only [lineage, if_pos h, if_pos hW, if_pos hV, joint, contributors hW hV]

private theorem identify (op : Lin X → Lin X → Lin X) :
    (∀ W V : Set (Set X), lineage (jointWitnesses W V) = op (lineage W) (lineage V)) ↔
      op = joint := by
  constructor
  · intro hop
    funext a b
    obtain ⟨W, rfl⟩ := onto a
    obtain ⟨V, rfl⟩ := onto b
    exact (hop W V).symm.trans (mapJoint W V)
  · rintro rfl
    exact mapJoint

private theorem slideExample (X : Type) :
    ∀ r s : X, alt (alt (joint (some {r}) (some {r})) (joint (some {r}) (some {s})))
      (joint (some {r}) (some {r})) = some {r, s} := by
  intro r s
  simp only [joint, alt, Option.some.injEq]
  ext x
  simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_insert_iff]
  tauto

end LineageProof

open LineageProof

theorem OMA.solution : type_of% @OMA.S_mo_379804_c2.main := by
  intro X
  refine ⟨linSemiring X, rfl, rfl, fun _ _ => rfl, onto, noWitness, singleWitness ∅,
    mapAlt, identify, fun _ _ => rfl, ?_, slideExample X⟩
  intro L
  cases L <;> exact ⟨rfl, rfl⟩
