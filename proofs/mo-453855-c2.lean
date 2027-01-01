import OMAStatements.S_mo_453855_c2

open Finset OMA.S_mo_453855_c2

namespace ExamQueue

variable {n k : ℕ}

private lemma afterHead (s u : Tasks n) (f : Fin k → Tasks n) (i : Fin k) :
    remaining s (Fin.cons u f : Fin (k+1) → Tasks n) i.succ =
      remaining (s \ u) f i := by
  ext a
  simp [remaining, Fin.forall_fin_succ, and_assoc]

private lemma atHead (s : Tasks n) (f : Fin (k+1) → Tasks n) :
    remaining s f 0 = s := by
  ext a
  simp [remaining]

private def score (s : Tasks n) (k : ℕ) (c : ℚ) : ℚ :=
  ∑ f : Fin k → Tasks n,
    (∏ i, weight (remaining s f i) (f i)) * (c + ∑ i, duration (remaining s f i))

private lemma splitScore (s : Tasks n) (c : ℚ) :
    score s (k+1) c = (∑ u ∈ batches s, score (s \ u) k (c + duration s)) /
      (batches s).card := by
  unfold score
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (k+1) => Tasks n)),
    Fintype.sum_prod_type, Finset.sum_div]
  symm
  refine Eq.trans ?_ (Finset.sum_subset (Finset.subset_univ (batches s)) ?_)
  · refine sum_congr rfl fun u hu => ?_
    rw [Finset.sum_div]
    refine sum_congr rfl fun f _ => ?_
    change _ = (∏ i, weight (remaining s (Fin.cons u f : Fin (k+1) → Tasks n) i)
      ((Fin.cons u f : Fin (k+1) → Tasks n) i)) *
      (c + ∑ i, duration (remaining s (Fin.cons u f : Fin (k+1) → Tasks n) i))
    rw [Fin.prod_univ_succ, Fin.sum_univ_succ]
    simp only [atHead, Fin.cons_zero, Fin.cons_succ, afterHead]
    rw [show weight s u = 1 / (batches s).card by simp [weight, hu]]
    ring
  · intro u _ hu
    apply sum_eq_zero
    intro f _
    rw [Fin.prod_univ_succ]
    simp [atHead, Fin.consEquiv, weight, hu]

private lemma recurrenceSum {f g : ℕ → ℝ} {d b x : ℝ}
    (hf : ∀ t, 0 ≤ f t) (hg : ∀ t, 0 ≤ g t) (hd : 1 < d)
    (h0 : f 0 = 1) (step : ∀ t, f (t+1) = (f t + g t) / d)
    (hb : HasSum g b) (hx : (x - 1) * d = x + b) : HasSum f x := by
  have dp : 0 < d := by linarith
  have bp : 0 ≤ b := by
    rw [← hb.tsum_eq]
    exact tsum_nonneg hg
  have xp : 0 ≤ x := by
    apply nonneg_of_mul_nonneg_left _ (sub_pos.mpr hd)
    nlinarith
  have hs : Summable f := by
    apply summable_of_sum_range_le hf (c := x)
    intro m
    induction m with
    | zero => simpa using xp
    | succ m ih =>
      have gb : ∑ i ∈ range m, g i ≤ b := by
        rw [← hb.tsum_eq]
        exact hb.summable.sum_le_tsum _ fun i _ => hg i
      rw [sum_range_succ', h0]
      simp only [step, ← Finset.sum_div, Finset.sum_add_distrib]
      rw [← le_sub_iff_add_le, div_le_iff₀ dp, hx]
      exact add_le_add ih gb
  have ht := (hasSum_nat_add_iff' (f := f) 1).mpr hs.hasSum
  simp only [sum_range_one, h0, step] at ht
  have he := ht.unique ((hs.hasSum.add hb).div_const d)
  have eq := (eq_div_iff dp.ne').mp he
  have heq : ∑' i, f i = x := by
    apply mul_right_cancel₀ (sub_pos.mpr hd).ne'
    linarith
  exact heq ▸ hs.hasSum

private lemma nonnegTail (t : ℕ) (s : Tasks n) : 0 ≤ survival t s := by
  induction t generalizing s with
  | zero => by_cases h : s = ∅ <;> simp [survival, h]
  | succ t ih =>
    rw [survival]
    split
    · exact le_rfl
    · exact div_nonneg (add_nonneg (ih s) (sum_nonneg fun u _ => ih _)) (by positivity)

private lemma emptyScore (c : ℚ) : score (∅ : Tasks n) k c = c := by
  induction k with
  | zero => simp [score]
  | succ k ih => rw [splitScore]; simp [batches, duration, ih]

private lemma fewer {s u : Tasks n} (hu : u ∈ moves s) : (s \ u).card < s.card := by
  obtain ⟨hne, hm⟩ := mem_erase.mp hu
  obtain ⟨a, ha⟩ := nonempty_iff_ne_empty.mpr hne
  have ha' : a ∈ s := (mem_filter.mp (mem_powerset.mp hm ha)).1
  apply card_lt_card
  exact ⟨sdiff_subset, fun h => (mem_sdiff.mp (h ha')).2 ha⟩

private lemma mass (s : Tasks n) :
    (moves s).card + 1 = 2 ^ (ready s).card := by
  rw [← card_powerset]
  exact card_erase_add_one (mem_powerset.mpr (empty_subset _))

private lemma available {s : Tasks n} (hs : s ≠ ∅) : 0 < (moves s).card := by
  obtain ⟨a, ha⟩ := exists_minimal (nonempty_iff_ne_empty.mpr hs)
  have h : a ∈ ready s := mem_filter.mpr ⟨ha.1, fun b hb hle => ha.2 hb hle⟩
  exact card_pos.mpr ⟨{a}, mem_erase.mpr ⟨singleton_ne_empty _,
    mem_powerset.mpr (singleton_subset_iff.mpr h)⟩⟩

private lemma scoreIdentity (s : Tasks n) (hs : s ≠ ∅) (c : ℚ) (k : ℕ) :
    ((score s (k+1) c - c) - 1) * 2 ^ (ready s).card =
      (score s (k+1) c - c) + ∑ u ∈ moves s,
        (score (s \ u) k (c + duration s) - (c + duration s)) := by
  have hm : (0 : ℚ) < (moves s).card := by exact_mod_cast available hs
  have hd : (2 : ℚ) ^ (ready s).card = (moves s).card + 1 := by
    exact_mod_cast (mass s).symm
  rw [splitScore, batches, if_neg hs, sum_sub_distrib, sum_const, nsmul_eq_mul]
  simp only [duration, if_neg hs, hd]
  field_simp
  ring

private lemma emptyTail (k : ℕ) (c : ℚ) :
    HasSum (fun t => survival t (∅ : Tasks n)) ((score (∅ : Tasks n) k c - c : ℚ) : ℝ) := by
  rw [emptyScore, sub_self, Rat.cast_zero]
  have hz : (fun t => survival t (∅ : Tasks n)) = fun _ => (0 : ℝ) := by
    funext t
    cases t <;> simp [survival]
  rw [hz]
  exact hasSum_zero

private lemma evaluate (k : ℕ) (s : Tasks n) (c : ℚ) (h : s.card ≤ k) :
    HasSum (fun t => survival t s) ((score s k c - c : ℚ) : ℝ) := by
  induction k generalizing s c with
  | zero =>
    have he := card_eq_zero.mp (Nat.eq_zero_of_le_zero h)
    subst s
    exact emptyTail _ _
  | succ k ih =>
    by_cases hs : s = ∅
    · subst s
      exact emptyTail _ _
    have hb := hasSum_sum (s := moves s)
      (f := fun u t => survival t (s \ u))
      (a := fun u => ((score (s \ u) k (c + duration s) - (c + duration s) : ℚ) : ℝ))
      (fun u hu => ih (s \ u) (c + duration s) (by have := fewer hu; omega))
    refine recurrenceSum (d := (2 : ℝ) ^ (ready s).card)
      (fun t => nonnegTail t s) (fun t => sum_nonneg fun u _ => nonnegTail _ _)
      ?_ ?_ ?_ hb ?_
    · have ht : 1 < 2 ^ (ready s).card := by rw [← mass]; have := available hs; omega
      exact_mod_cast ht
    · simp [survival, hs]
    · intro t
      rw [survival, if_neg hs]
    · exact_mod_cast scoreIdentity s hs c k

end ExamQueue

theorem OMA.solution : type_of% @OMA.S_mo_453855_c2.main := by
  intro n
  simpa [ExamQueue.score, formula] using
    ExamQueue.evaluate (n * n) (univ : Tasks n) 0 (by simp)
