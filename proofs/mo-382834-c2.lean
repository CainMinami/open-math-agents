import OMAStatements.S_mo_382834_c2

namespace OMA.S_mo_382834_c2
open Finset
open scoped Nat
noncomputable section
open Classical
variable {d : ℕ}

private theorem refines (s t : P d) (R : Part d) :
    orbits s t ≤ R ↔ ∀ i, R i (s i) ∧ R i (t i) := by
  constructor
  · intro h i
    exact ⟨h (Relation.EqvGen.rel _ _ (Or.inl rfl)),
      h (Relation.EqvGen.rel _ _ (Or.inr rfl))⟩
  · intro h
    apply Setoid.eqvGen_le
    rintro i j (rfl | rfl)
    · exact (h i).1
    · exact (h i).2

private def fiber (s : P d) (b c : Multiset ℕ) (R : Part d) : Finset (P d) :=
  univ.filter fun t => t.cycleType = b ∧ (s*t).cycleType = c ∧ orbits s t = R

private theorem allParts (R : Part d) : R ∈ partitions d := by simp [partitions]

private theorem count (s : P d) (b c : Multiset ℕ) (R : Part d) :
    connected s b c R = (fiber s b c R).card := by
  let lower := fun T : Part d => (partitions d).filter (· < T)
  induction R using (measure fun T => (lower T).card).wf.induction with
  | h R ih =>
    have step (Q : Part d) (hq : Q ∈ lower R) :
        connected s b c Q = (fiber s b c Q).card := by
      apply ih Q
      apply Finset.card_lt_card
      refine ⟨fun x hx => mem_filter.mpr ⟨allParts x,
        lt_trans (mem_filter.mp hx).2 (mem_filter.mp hq).2⟩, ?_⟩
      intro hsub
      exact lt_irrefl Q (mem_filter.mp (hsub hq)).2
    rw [connected, sub_eq_iff_eq_add]
    let U := univ.filter fun t : P d => t.cycleType = b ∧ (s*t).cycleType = c ∧
      ∀ i, R i (s i) ∧ R i (t i)
    have hu (t : P d) (ht : t ∈ U) : orbits s t ∈ insert R (lower R) := by
      have le := (refines s t R).mpr (mem_filter.mp ht).2.2.2
      exact mem_insert.mpr (le.eq_or_lt.imp_right fun h => mem_filter.mpr ⟨allParts _, h⟩)
    have he (Q : Part d) (hq : Q ≤ R) :
        U.filter (fun t => orbits s t = Q) = fiber s b c Q := by
      ext t
      simp only [U, fiber, mem_filter, mem_univ, true_and, ← refines]
      exact ⟨fun h => ⟨h.1.1, h.1.2.1, h.2⟩,
        fun h => ⟨⟨h.1, h.2.1, h.2.2.le.trans hq⟩, h.2.2⟩⟩
    have hn : R ∉ lower R := by simp [lower]
    unfold blockCount
    rw [card_eq_sum_card_fiberwise (s := U) (t := insert R (lower R))
      (f := orbits s) (fun i hi => hu i hi), sum_insert hn, he R le_rfl,
      Nat.cast_add, Nat.cast_sum]
    congr 1
    apply sum_congr rfl
    intro Q hq
    have lt : Q < R := (mem_filter.mp hq).2
    rw [he Q lt.le, dif_pos lt, step Q hq]

private theorem transport (g s t : P d) (h : orbits s t = ⊤) :
    orbits (MulAut.conj g s) (MulAut.conj g t) = ⊤ := by
  let R := orbits (MulAut.conj g s) (MulAut.conj g t)
  have hr := (refines (MulAut.conj g s) (MulAut.conj g t) R).mp le_rfl
  have le : orbits s t ≤ Setoid.comap g R := by
    apply (refines _ _ _).mpr
    intro i
    change R (g i) (g (s i)) ∧ R (g i) (g (t i))
    simpa [MulAut.conj_apply, Equiv.Perm.mul_apply] using hr (g i)
  rw [h] at le
  apply top_unique
  intro x y _
  obtain ⟨i, rfl⟩ := g.surjective x
  obtain ⟨j, rfl⟩ := g.surjective y
  exact le (show (⊤ : Part d) i j from trivial)

private theorem sameType (g s : P d) : (MulAut.conj g s).cycleType = s.cycleType :=
  (Equiv.Perm.isConj_iff_cycleType_eq.mp (isConj_iff.mpr ⟨g, rfl⟩)).symm

private theorem move (g s t : P d) (b c : Multiset ℕ) (ht : t ∈ fiber s b c ⊤) :
    MulAut.conj g t ∈ fiber (MulAut.conj g s) b c ⊤ := by
  obtain ⟨hb, hc, ho⟩ := (mem_filter.mp ht).2
  exact mem_filter.mpr ⟨mem_univ _, (sameType g t).trans hb,
    by rw [← map_mul, sameType, hc], transport g s t ho⟩

private theorem constantFiber (s r : P d) (b c : Multiset ℕ)
    (h : s.cycleType = r.cycleType) :
    (fiber s b c ⊤).card = (fiber r b c ⊤).card := by
  obtain ⟨g, hg⟩ := isConj_iff.mp (Equiv.Perm.isConj_iff_cycleType_eq.mpr h)
  change MulAut.conj g s = r at hg
  subst r
  apply card_bij' (fun t _ => MulAut.conj g t) (fun t _ => MulAut.conj g⁻¹ t)
  · exact fun t ht => move g s t b c ht
  · intro t ht
    simpa [MulAut.conj_apply, mul_assoc] using move g⁻¹ (MulAut.conj g s) t b c ht
  · intro t _
    simp [MulAut.conj_apply, mul_assoc]
  · intro t _
    simp [MulAut.conj_apply, mul_assoc]

end
end OMA.S_mo_382834_c2

open OMA.S_mo_382834_c2 Finset
open scoped Nat

theorem OMA.solution : type_of% @OMA.S_mo_382834_c2.main := by
  classical
  intro d a b c ha _ _ _ s hs
  let A := univ.filter fun r : P d => r.cycleType = a
  let U := univ.filter fun u : P d × P d =>
    u.1.cycleType = a ∧ u.2.cycleType = b ∧ (u.1*u.2).cycleType = c ∧
      orbits u.1 u.2 = ⊤
  have hz : A.card * z d a = (d+1)! := by
    unfold valid at ha
    simpa only [A, z, Fintype.card_fin, if_pos ha] using Equiv.Perm.card_of_cycleType_mul_eq (Fin (d+1)) a
  have hu : U.card = A.card * (fiber s b c ⊤).card := by
    have hm : Set.MapsTo Prod.fst (U : Set (P d × P d)) (A : Set (P d)) :=
      fun u h => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2.1⟩
    rw [card_eq_sum_card_fiberwise hm, ← smul_eq_mul, ← sum_const]
    apply sum_congr rfl
    intro r hr
    have er := (mem_filter.mp hr).2
    rw [constantFiber s r b c (hs.trans er.symm)]
    refine card_bij' (fun u _ => u.2) (fun t _ => (r,t)) ?_ ?_ ?_ ?_
    · rintro ⟨x,t⟩ ht
      simp only [U, mem_filter, mem_univ, true_and] at ht
      rw [← ht.2]
      exact mem_filter.mpr ⟨mem_univ _, ht.1.2⟩
    · intro t ht
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, er, (mem_filter.mp ht).2⟩, rfl⟩
    · intro u h
      exact Prod.ext (mem_filter.mp h).2.symm rfl
    · intro t _
      rfl
  have hn : (A.card : ℚ) ≠ 0 := by
    exact_mod_cast (card_pos.mpr ⟨s, mem_filter.mpr ⟨mem_univ _, hs⟩⟩ : 0 < A.card).ne'
  unfold hurwitz
  rw [hu, count, ← hz, Nat.cast_mul, Nat.cast_mul, mul_div_mul_left _ _ hn]
