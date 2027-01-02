import OMAStatements.S_mo_466308_c2

open OMA.S_mo_466308_c2
open Finset
noncomputable section
variable {n : ℕ} (A : Graph n) (m : Mode) (b : Bool)

private def factorAt (x : Cell n) : ℤ :=
  1 + sign b * (weight A x.1 x.2 *
    weight A (reflect m x).1 (reflect m x).2)

private lemma entry (x : Cell n) :
    (A x.1 x.2 ↔ if b then ¬ A (reflect m x).1 (reflect m x).2
      else A (reflect m x).1 (reflect m x).2) ↔
    factorAt A m b x = 2 ∧
    weight A x.1 x.2 = sign b * weight A (reflect m x).1 (reflect m x).2 := by
  cases b <;> by_cases h : A x.1 x.2 <;>
    by_cases k : A (reflect m x).1 (reflect m x).2 <;>
    norm_num [factorAt, sign, weight, h, k]

private lemma expandScore :
    score A m b = ∑ e : Equiv.Perm (Fin n),
      ∏ x : Cell n, factorAt (relabel A e) m b x := by
  unfold score correlation
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  unfold factorAt
  rw [prod_one_add]
  refine sum_congr rfl fun S _ => ?_
  rw [← prod_const, ← prod_mul_distrib]
  rfl

private lemma invariant (q : Equiv.Perm (Fin n)) :
    score (relabel A q) m b = score A m b := by
  rw [expandScore, expandScore]
  exact Equiv.sum_comp (Equiv.mulLeft q) (fun e : Equiv.Perm (Fin n) =>
    ∏ x : Cell n, factorAt (relabel A e) m b x)

private lemma vanishes (h : ¬ identityHolds A m b) :
    ∏ x : Cell n, factorAt A m b x = 0 := by
  unfold identityHolds at h
  obtain ⟨x, hx⟩ := not_forall.mp h
  apply prod_eq_zero (mem_univ x)
  cases b <;> by_cases u : A x.1 x.2 <;>
    by_cases v : A (reflect m x).1 (reflect m x).2 <;>
    (simp [u, v] at hx <;> norm_num [factorAt, sign, weight, u, v])

private lemma criterion :
    (∃ e : Equiv.Perm (Fin n), identityHolds (relabel A e) m b) ↔
      0 < score A m b := by
  rw [expandScore]
  constructor
  · rintro ⟨e, he⟩
    have pos (q : Equiv.Perm (Fin n)) (hq : identityHolds (relabel A q) m b) :
        0 < ∏ x : Cell n, factorAt (relabel A q) m b x := by
      apply prod_pos
      intro x _
      rw [((entry _ _ _ x).mp (hq x)).1]
      decide
    refine sum_pos' ?_ ⟨e, mem_univ _, pos e he⟩
    intro q _
    by_cases h : identityHolds (relabel A q) m b
    · exact (pos q h).le
    · exact le_of_eq (vanishes _ _ _ h).symm
  · intro h
    by_contra hn
    push Not at hn
    exact (ne_of_gt h) (sum_eq_zero fun q _ => vanishes _ _ _ (hn q))

private lemma fixedFree (h : identityHolds A m b) (hb : b = true) :
    ∀ x : Cell n, reflect m x ≠ x := by
  subst b
  intro x hx
  have hh := h x
  simp only [hx, if_true] at hh
  exact iff_not_self hh

private lemma revSum (f : Fin n → ℤ) : ∑ j : Fin n, f j.rev = ∑ j, f j :=
  Equiv.sum_comp Fin.revPerm f

private lemma degrees (h : identityHolds A m b) : degreeLaw A m b := by
  have row (i : Fin n) : outD A i = sign b *
      ∑ j : Fin n, weight A (reflect m (i,j)).1 (reflect m (i,j)).2 := by
    rw [mul_sum]
    exact sum_congr rfl fun j _ => ((entry A m b (i,j)).mp (h (i,j))).2
  have col (i : Fin n) : inD A i = sign b *
      ∑ j : Fin n, weight A (reflect m (j,i)).1 (reflect m (j,i)).2 := by
    rw [mul_sum]
    exact sum_congr rfl fun j _ => ((entry A m b (j,i)).mp (h (j,i))).2
  have inv : Function.Involutive (Fin.revPerm : Equiv.Perm (Fin n)) :=
    fun i => Fin.rev_rev i
  cases m with
  | transpose => exact ⟨1, fun _ => rfl, fun i => ⟨row i, col i⟩⟩
  | rows =>
    refine ⟨Fin.revPerm, inv, fun i => ⟨row i, ?_⟩⟩
    exact (col i).trans (congrArg (sign b * ·) (revSum (fun j => weight A j i)))
  | columns =>
    refine ⟨Fin.revPerm, inv, fun i => ⟨?_, col i⟩⟩
    exact (row i).trans (congrArg (sign b * ·) (revSum (weight A i)))
  | both =>
    refine ⟨Fin.revPerm, inv, fun i => ⟨?_, ?_⟩⟩
    · exact (row i).trans (congrArg (sign b * ·) (revSum (weight A i.rev)))
    · exact (col i).trans (congrArg (sign b * ·) (revSum (fun j => weight A j i.rev)))
  | antiDiagonal =>
    refine ⟨Fin.revPerm, inv, fun i => ⟨?_, ?_⟩⟩
    · exact (row i).trans (congrArg (sign b * ·) (revSum (fun j => weight A j i.rev)))
    · exact (col i).trans (congrArg (sign b * ·) (revSum (weight A i.rev)))

private lemma transport (e : Equiv.Perm (Fin n)) (h : degreeLaw (relabel A e) m b) :
    degreeLaw A m b := by
  obtain ⟨p, hp, hd⟩ := h
  have ho (i : Fin n) : outD (relabel A e) i = outD A (e i) :=
    Equiv.sum_comp e (weight A (e i))
  have hi (i : Fin n) : inD (relabel A e) i = inD A (e i) :=
    Equiv.sum_comp e (fun j => weight A j (e i))
  refine ⟨(e.symm.trans p).trans e, ?_, ?_⟩
  · intro i
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply, hp _, Equiv.apply_symm_apply]
  · intro i
    have hi' := hd (e.symm i)
    cases m <;> simpa only [ho, hi, Equiv.apply_symm_apply, Equiv.trans_apply] using hi'

theorem OMA.solution : type_of% @OMA.S_mo_466308_c2.main := by
  intro n A m b
  refine ⟨invariant A m b, criterion A m b, ?_⟩
  intro hs
  obtain ⟨e, he⟩ := (criterion A m b).mpr hs
  exact ⟨transport A m b e (degrees _ _ _ he), fixedFree _ _ _ he⟩

end
