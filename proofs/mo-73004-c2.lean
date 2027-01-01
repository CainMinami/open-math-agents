import OMAStatements.S_mo_73004_c2

namespace OMA.S_mo_73004_c2

variable {n : ℕ} (G : GroupN n) {x y : Word n}

lemma memO : y ∈ orbit G x ↔ ∃ p ∈ G, move p x = y := by
  classical
  simp [orbit]

lemma selfO (z : Word n) : z ∈ orbit G z :=
  (memO G).mpr ⟨1, G.one_mem, rfl⟩

lemma sameO (h : y ∈ orbit G x) : orbit G y = orbit G x := by
  obtain ⟨p, hp, rfl⟩ := (memO G).mp h
  ext z
  rw [memO, memO]
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨p*q, G.mul_mem hp hq, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    refine ⟨p⁻¹*q, G.mul_mem (G.inv_mem hp) hq, ?_⟩
    change move (p * (p⁻¹ * q)) x = _
    rw [mul_inv_cancel_left]

lemma cmem (z : Word n) : canon G z ∈ orbit G z := Finset.min'_mem _ _
lemma cle (h : y ∈ orbit G x) : canon G x ≤ y := Finset.min'_le _ _ h

lemma ceq : canon G x = canon G y ↔ y ∈ orbit G x := by
  constructor
  · intro h
    have e := sameO G (cmem G x)
    rw [h, sameO G (cmem G y)] at e
    rw [← e]
    exact selfO G y
  · intro h
    apply le_antisymm
    · apply cle
      rw [← sameO G h]
      exact cmem G y
    · apply cle
      rw [sameO G h]
      exact cmem G x


lemma fixed (z : Word n) : canon G (canon G z) = canon G z :=
  ((ceq G).mpr (cmem G z)).symm

lemma only (k : ℕ) (h : x ∈ reps G k) : canon G x = x := by
  induction k with
  | zero =>
    rw [reps, Finset.mem_singleton] at h
    subst x
    exact fixed G _
  | succ k ih =>
    rw [reps, Finset.mem_union] at h
    rcases h with h | h
    · exact ih h
    obtain ⟨z, _, hz⟩ := Finset.mem_biUnion.mp h
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
    exact fixed G _

lemma grow (s : Finset (Fin n)) : canon G (bits s) ∈ reps G s.card := by
  induction s using Finset.induction_on with
  | empty => simp [reps]
  | @insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi, reps]
    refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨_, ih, ?_⟩)
    obtain ⟨p, hp, he⟩ := (memO G).mp (cmem G (bits s))
    refine Finset.mem_image.mpr ⟨p.symm i, Finset.mem_univ _, ?_⟩
    symm
    apply (ceq G).mpr
    refine (memO G).mpr ⟨p, hp, ?_⟩
    rw [← he]
    apply ofLex.injective
    funext j
    by_cases hj : j = p.symm i
    · subst j
      simp [move, bits, raiseBit]
    · have hj' : p j ≠ i := fun e => hj (p.eq_symm_apply.mpr e)
      simp [move, bits, raiseBit, hj, hj']

lemma nested : Monotone (reps G) := by
  apply monotone_nat_of_le_succ
  intro k
  rw [reps]
  exact Finset.subset_union_left

lemma budget :
    (∑ k ∈ Finset.range n, (reps G k).card * n) ≤ n * ((reps G n).card * n) := by
  calc
    _ ≤ ∑ _k ∈ Finset.range n, (reps G n).card * n := by
      apply Finset.sum_le_sum
      intro k hk
      exact Nat.mul_le_mul_right n (Finset.card_le_card
        (nested G (Nat.le_of_lt (Finset.mem_range.mp hk))))
    _ = _ := by simp

lemma cover (z : Word n) : canon G z ∈ reps G n := by
  let s := Finset.univ.filter fun i => ofLex z i = true
  have e : bits s = z := by
    apply ofLex.injective
    funext i
    apply Bool.eq_iff_iff.mpr
    change decide (i ∈ s) = true ↔ ofLex z i = true
    rw [decide_eq_true_eq]
    exact Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))
  have h : s.card ≤ n := by simpa using Finset.card_le_univ s
  rw [← e]
  exact nested G h (grow G s)

lemma sizeO (z : Word n) : weight G z = (orbit G z).card := by
  classical
  let : MulAction Gᵐᵒᵖ (Word n) := {
    smul := fun p x => move p.unop.val x
    one_smul := fun _ => rfl
    mul_smul := fun _ _ _ => rfl }
  have h : MulAction.orbit Gᵐᵒᵖ z = ↑(orbit G z) := by
    ext a
    rw [Finset.mem_coe, memO]
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨_, p.unop.property, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨MulOpposite.op (⟨p,hp⟩ : G), rfl⟩
  have hs : Nat.card {p : G // move p.val z = z} =
      Nat.card (MulAction.stabilizer Gᵐᵒᵖ z) := by
    apply Nat.card_congr
    exact ⟨fun p => ⟨MulOpposite.op p.val, p.property⟩,
      fun p => ⟨p.val.unop, p.property⟩, fun _ => rfl, fun _ => rfl⟩
  let : Fintype Gᵐᵒᵖ := Fintype.ofEquiv G MulOpposite.opEquiv
  let : Fintype (MulAction.stabilizer Gᵐᵒᵖ z) := Fintype.ofFinite _
  have he := MulAction.card_orbit_mul_card_stabilizer_eq_card_group Gᵐᵒᵖ z
  simp only [← Nat.card_eq_fintype_card] at he
  unfold weight
  rw [hs, Nat.card_congr (MulOpposite.opEquiv : G ≃ Gᵐᵒᵖ), ← he,
    Nat.mul_div_cancel _ Nat.card_pos, h]
  simp


variable (f : Word n → ℝ) (hf : ∀ x y, y ∈ orbit G x → f y = f x)
include hf

lemma fibers (a : ℝ) :
    (bucket G f a).biUnion (orbit G) = Finset.univ.filter fun y => f y = a := by
  classical
  ext z
  rw [Finset.mem_biUnion, Finset.mem_filter, and_iff_right (Finset.mem_univ _)]
  constructor
  · rintro ⟨r, hr, hz⟩
    exact (hf r z hz).trans (Finset.mem_filter.mp hr).2
  · intro hz
    exact ⟨canon G z, Finset.mem_filter.mpr ⟨cover G z, (hf _ _ (cmem G z)).trans hz⟩,
      (ceq G).mp (fixed G z)⟩

lemma countF (a : ℝ) :
    (∑ r ∈ bucket G f a, weight G r) = (Finset.univ.filter fun y => f y = a).card := by
  classical
  rw [← fibers G f hf a, Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun r _ => sizeO G r
  · intro r hr s hs hrs
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    apply hrs
    calc
      r = canon G r := (only G n (Finset.mem_filter.mp hr).1).symm
      _ = canon G z := (ceq G).mpr hz
      _ = canon G s := ((ceq G).mpr hz').symm
      _ = s := only G n (Finset.mem_filter.mp hs).1

lemma rowSpec (a : ℝ) (ha : a ∈ (reps G n).image f) :
    f (row G f a ha).1 = a ∧
    (∀ y, f y = a → (row G f a ha).1 ≤ y) ∧
    (row G f a ha).2 = (Finset.univ.filter fun y => f y = a).card := by
  classical
  have hb : (bucket G f a).Nonempty := by
    obtain ⟨x, hx, h⟩ := Finset.mem_image.mp ha
    exact ⟨x, Finset.mem_filter.mpr ⟨hx, h⟩⟩
  unfold row
  refine ⟨(Finset.mem_filter.mp (Finset.min'_mem (bucket G f a) hb)).2, ?_, countF G f hf a⟩
  intro y hy
  exact le_trans (Finset.min'_le (bucket G f a) (canon G y)
    (Finset.mem_filter.mpr ⟨cover G y, (hf _ _ (cmem G y)).trans hy⟩)) (cle G (selfO G y))

lemma tableSpec (z : Word n) (m : ℕ) :
    (z,m) ∈ table G f ↔
      (∀ y, f y = f z → z ≤ y) ∧ m = (Finset.univ.filter fun y => f y = f z).card := by
  classical
  rw [table, Finset.mem_image]
  constructor
  · rintro ⟨a, _, e⟩
    have h := rowSpec G f hf a.val a.property
    rw [e] at h
    change f z = a.val ∧ (∀ y, f y = a.val → z ≤ y) ∧
      m = (Finset.univ.filter fun y => f y = a.val).card at h
    rw [h.1]
    exact h.2
  · rintro ⟨hl, hm⟩
    have ha : f z ∈ (reps G n).image f :=
      Finset.mem_image.mpr ⟨_, cover G z, hf _ _ (cmem G z)⟩
    obtain ⟨h, l, c⟩ := rowSpec G f hf (f z) ha
    exact ⟨⟨f z, ha⟩, Finset.mem_attach _ _, Prod.ext
      (le_antisymm (l z rfl) (hl _ h)) (c.trans hm.symm)⟩
end OMA.S_mo_73004_c2

open OMA.S_mo_73004_c2

theorem OMA.solution : type_of% @OMA.S_mo_73004_c2.main := by
  classical
  intro n P f hinv G
  have hg : ∀ p ∈ Subgroup.closure P, ∀ z, f (move p z) = f z := by
    intro p hp
    induction hp using Subgroup.closure_induction with
    | mem p h => exact hinv p h
    | one => exact fun _ => rfl
    | mul p q _ _ ihp ihq =>
      intro z
      exact (ihq (move p z)).trans (ihp z)
    | inv p _ ih =>
      intro z
      have he := ih (move p⁻¹ z)
      change f (move (p⁻¹ * p) z) = _ at he
      rw [inv_mul_cancel] at he
      exact he.symm
  have hf : ∀ x y, y ∈ orbit G x → f y = f x := by
    intro x y h
    obtain ⟨p, hp, rfl⟩ := (memO G).mp h
    exact hg p hp x
  refine ⟨fun _ _ => ceq G, fun x => ⟨cmem G x, fun _ h => cle G h, sizeO G x⟩,
    ?_, budget G, ?_, tableSpec G f hf⟩
  · intro x
    exact ⟨only G n, fun h => h ▸ cover G x⟩
  · intro x
    rw [Finset.sum_eq_single (canon G x)]
    · rw [if_pos ((ceq G).mp (fixed G x))]
      exact (hf _ _ (cmem G x)).symm
    · intro r hr hne
      exact if_neg fun hx => hne ((only G n hr).symm.trans ((ceq G).mpr hx))
    · exact fun h => (h (cover G x)).elim
