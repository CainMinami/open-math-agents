import OMAStatements.S_mo_309299_c2

open scoped ENNReal
namespace OMA.S_mo_309299_c2
variable {V : Type} (w : V → V → ℝ≥0∞) (A : Set V) (v y : V)

private lemma splitPath {z : V} {p : List V} :
    (∀ t ∈ z :: p, t ∈ A) ↔ z ∈ A ∧ ∀ t ∈ p, t ∈ A := by
  simp

-- 第二个归纳结论保留尚未合并的入边，以处理连续多次经过 v 的情形。
private lemma compressPath (p : List V) (hp : ∀ t ∈ p, t ∈ insert v A) :
    (∀ x, ∃ q, (∀ t ∈ q, t ∈ A) ∧
      walkCost (shortcut w v) x y q ≤ walkCost w x y p) ∧
    (∀ x, ∃ q, (∀ t ∈ q, t ∈ A) ∧
      walkCost (shortcut w v) x y q ≤ w x v + walkCost w v y p) := by
  induction p with
  | nil =>
    exact ⟨fun x => ⟨[], by simp, min_le_left _ _⟩,
           fun x => ⟨[], by simp, min_le_right _ _⟩⟩
  | cons z p ih =>
    obtain ⟨hz, ht⟩ := (splitPath (insert v A)).mp hp
    obtain ⟨normal, via⟩ := ih ht
    rcases hz with h | h
    · subst z
      refine ⟨via, fun x => ?_⟩
      obtain ⟨q, hq, hc⟩ := via x
      exact ⟨q, hq, hc.trans (add_le_add le_rfl (le_add_self))⟩
    · obtain ⟨q, hq, hc⟩ := normal z
      have valid := (splitPath A).mpr ⟨h, hq⟩
      constructor
      · intro x
        exact ⟨z :: q, valid, add_le_add (min_le_left _ _) hc⟩
      · intro x
        refine ⟨z :: q, valid, ?_⟩
        simp only [walkCost, ← add_assoc]
        exact add_le_add (min_le_right _ _) hc

private lemma expandPath (p : List V) (hp : ∀ t ∈ p, t ∈ A) (x : V) :
    ∃ q, (∀ t ∈ q, t ∈ insert v A) ∧
      walkCost w x y q ≤ walkCost (shortcut w v) x y p := by
  induction p generalizing x with
  | nil =>
    rcases le_total (w x y) (w x v + w v y) with h | h
    · exact ⟨[], by simp, by simp [walkCost, shortcut, min_eq_left h]⟩
    · exact ⟨[v], by simp, by simp [walkCost, shortcut, min_eq_right h]⟩
  | cons z p ih =>
    obtain ⟨hz, ht⟩ := (splitPath A).mp hp
    obtain ⟨q, hq, hc⟩ := ih ht z
    have valid := (splitPath (insert v A)).mpr ⟨Set.mem_insert_of_mem v hz, hq⟩
    rcases le_total (w x z) (w x v + w v z) with h | h
    · refine ⟨z :: q, valid, ?_⟩
      simp only [walkCost, shortcut, min_eq_left h]
      exact add_le_add le_rfl hc
    · refine ⟨v :: z :: q, (splitPath _).mpr ⟨by simp, valid⟩, ?_⟩
      simp only [walkCost, shortcut, min_eq_right h, ← add_assoc]
      exact add_le_add le_rfl hc

private lemma stepDist (x : V) :
    distOn A (shortcut w v) x y = distOn (insert v A) w x y := by
  unfold distOn
  apply le_antisymm
  · refine le_iInf fun p => le_iInf fun hp => ?_
    obtain ⟨q, hq, hc⟩ := (compressPath w A v y p hp).1 x
    exact iInf_le_of_le q (iInf_le_of_le hq hc)
  · refine le_iInf fun p => le_iInf fun hp => ?_
    obtain ⟨q, hq, hc⟩ := expandPath w A v y p hp x
    exact iInf_le_of_le q (iInf_le_of_le hq hc)

private lemma restrictDist (x b : A) :
    distOn Set.univ (contract w [] A) x b = distOn A w x.val b.val := by
  have cost (q : List A) (a : A) :
      walkCost (contract w [] A) a b q = walkCost w a.val b.val (q.map Subtype.val) := by
    induction q generalizing a with
    | nil => rfl
    | cons z q ih =>
      simp only [List.map_cons, walkCost, ih]
      rfl
  unfold distOn
  apply le_antisymm
  · refine le_iInf fun p => le_iInf fun hp => ?_
    have liftPath : ∃ q : List A, q.map Subtype.val = p := by
      induction p with
      | nil => exact ⟨[], rfl⟩
      | cons z p ih =>
        obtain ⟨hz, ht⟩ := (splitPath A).mp hp
        obtain ⟨q, hq⟩ := ih ht
        exact ⟨⟨z, hz⟩ :: q, by simp [hq]⟩
    obtain ⟨q, rfl⟩ := liftPath
    exact iInf_le_of_le q (iInf_le_of_le (by simp) (cost q x).le)
  · refine le_iInf fun q => le_iInf fun _ => ?_
    have valid : ∀ t ∈ q.map Subtype.val, t ∈ A := by
      intro t ht
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp ht
      exact a.property
    exact iInf_le_of_le _ (iInf_le_of_le valid (cost q x).ge)

private lemma allSteps (order : List V) (x b : A) :
    distOn Set.univ (contract w order A) x b =
      distOn {t | t ∈ A ∨ t ∈ order} w x.val b.val := by
  induction order generalizing w with
  | nil =>
    simpa using restrictDist w A x b
  | cons z p ih =>
    have sets : {t | t ∈ A ∨ t ∈ z :: p} = insert z {t | t ∈ A ∨ t ∈ p} := by
      ext t
      simp only [Set.mem_setOf_eq, Set.mem_insert_iff, List.mem_cons]
      tauto
    rw [sets, ← stepDist]
    exact ih (shortcut w z)

end OMA.S_mo_309299_c2

open OMA.S_mo_309299_c2

theorem OMA.solution : type_of% @OMA.S_mo_309299_c2.main := by
  intro V _ w S _ _ connected order _ covers x y
  have sets : {t | t ∈ S ∨ t ∈ order} = Set.univ := by
    ext t
    simp only [Set.mem_setOf_eq, covers, Set.mem_univ, iff_true]
    exact em _
  have eq := allSteps w S order x y
  rw [sets] at eq
  refine ⟨?_, eq⟩
  rw [eq]
  obtain ⟨p, hp⟩ := connected x.val y.val
  exact lt_of_le_of_lt (iInf_le_of_le p (iInf_le_of_le (by simp) le_rfl)) hp
