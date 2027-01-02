import OMAStatements.S_mo_441881_c2
import Mathlib

namespace W4_441881

open OMA.S_mo_441881_c2

instance reach_finite (n : ℕ) : Finite (Reach n) := by
  refine Finite.of_injective (fun r : Reach n => fun i : Fin n => (⟨r.1 i, ?_⟩ : Fin (n + 1))) ?_
  · have := (r.2.2.1 i i.2).2; omega
  · intro r s h
    apply Subtype.ext
    funext i
    by_cases hi : i < n
    · have := congrFun h ⟨i, hi⟩
      simpa using this
    · rw [r.2.2.2 i (by omega), s.2.2.2 i (by omega)]

lemma exists_ret (n : ℕ) (r : Reach (n + 1)) : ∃ i, r.1 i = i + 1 := by
  refine ⟨n, ?_⟩
  have := r.2.2.1 n (by omega)
  omega

/-- The first return: the least `i` with `r i = i + 1`. -/
noncomputable def ret (n : ℕ) (r : Reach (n + 1)) : Fin (n + 1) :=
  ⟨Nat.find (exists_ret n r), by
    have := Nat.find_min' (exists_ret n r) (show r.1 n = n + 1 by
      have := r.2.2.1 n (by omega); omega)
    omega⟩

lemma ret_spec (n : ℕ) (r : Reach (n + 1)) : r.1 (ret n r) = (ret n r : ℕ) + 1 :=
  Nat.find_spec (exists_ret n r)

lemma ret_min (n : ℕ) (r : Reach (n + 1)) (i : ℕ) (hi : i < ret n r) : i + 2 ≤ r.1 i := by
  have h1 : r.1 i ≠ i + 1 := Nat.find_min (exists_ret n r) hi
  have h2 := (r.2.2.1 i (by have := (ret n r).2; omega)).1
  omega

/-- Left part of a reach function whose first return is at `a`. -/
def leftPart (a : ℕ) (r : ℕ → ℕ) : ℕ → ℕ := fun i => if i < a then r i - 1 else 0

/-- Right part of a reach function whose first return is at `a`. -/
def rightPart (n a : ℕ) (r : ℕ → ℕ) : ℕ → ℕ :=
  fun i => if i < n - a then r (a + 1 + i) - (a + 1) else 0

/-- Gluing a left and a right part at the return point `a`. -/
def glue (n a : ℕ) (l m : ℕ → ℕ) : ℕ → ℕ := fun i =>
  if i < a then l i + 1 else if i = a then a + 1 else if i ≤ n then m (i - a - 1) + a + 1 else 0

lemma left_isReach (n : ℕ) (r : Reach (n + 1)) (a : Fin (n + 1)) (ha : ret n r = a) :
    IsReach a (leftPart a r.1) := by
  obtain ⟨hmono, hb, hz⟩ := r.2
  have hra : r.1 a = a + 1 := by rw [← ha]; exact ret_spec n r
  have hmin : ∀ i, i < (a : ℕ) → i + 2 ≤ r.1 i := fun i hi => ret_min n r i (by rw [ha]; exact hi)
  have ha' := a.2
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij hj
    simp only [leftPart, if_pos hj, if_pos (lt_of_le_of_lt hij hj)]
    have := hmono i j hij (by omega)
    omega
  · intro i hi
    simp only [leftPart, if_pos hi]
    have h1 := hmin i hi
    have h2 := hmono i a (by omega) (by omega)
    omega
  · intro i hi
    simp only [leftPart, if_neg (show ¬ i < (a : ℕ) by omega)]

lemma right_isReach (n : ℕ) (r : Reach (n + 1)) (a : Fin (n + 1)) (ha : ret n r = a) :
    IsReach (n - a) (rightPart n a r.1) := by
  obtain ⟨hmono, hb, hz⟩ := r.2
  have hra : r.1 a = a + 1 := by rw [← ha]; exact ret_spec n r
  have ha' := a.2
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij hj
    simp only [rightPart, if_pos hj, if_pos (lt_of_le_of_lt hij hj)]
    have := hmono (a + 1 + i) (a + 1 + j) (by omega) (by omega)
    omega
  · intro i hi
    simp only [rightPart, if_pos hi]
    have h1 := hb (a + 1 + i) (by omega)
    omega
  · intro i hi
    simp only [rightPart, if_neg (show ¬ i < n - (a : ℕ) by omega)]

lemma glue_isReach (n : ℕ) (a : Fin (n + 1)) (l : Reach a) (m : Reach (n - a)) :
    IsReach (n + 1) (glue n a l.1 m.1) := by
  obtain ⟨lmono, lb, lz⟩ := l.2
  obtain ⟨mmono, mb, mz⟩ := m.2
  have ha' := a.2
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij hj
    simp only [glue]
    split_ifs <;> first
      | omega
      | (have := lmono i j (by omega) (by omega); omega)
      | (have := (lb i (by omega)).2; omega)
      | (have := mmono (i - a - 1) (j - a - 1) (by omega) (by omega); omega)
  · intro i hi
    simp only [glue]
    split_ifs <;> first
      | omega
      | (have := lb i (by omega); omega)
      | (have := mb (i - a - 1) (by omega); omega)
  · intro i hi
    simp only [glue]
    split_ifs <;> omega

lemma ret_glue (n : ℕ) (a : Fin (n + 1)) (l : Reach a) (m : Reach (n - a)) :
    ret n ⟨glue n a l.1 m.1, glue_isReach n a l m⟩ = a := by
  apply Fin.ext
  simp only [ret]
  rw [Nat.find_eq_iff]
  refine ⟨?_, ?_⟩
  · simp [glue]
  · intro i hi
    simp only [glue, if_pos hi]
    have := (l.2.2.1 i hi).1
    omega

/-- The fibre of the first-return map over `a` is a product. -/
noncomputable def fiberEquiv (n : ℕ) (a : Fin (n + 1)) :
    {r : Reach (n + 1) // ret n r = a} ≃ Reach a × Reach (n - a) where
  toFun r := (⟨leftPart a r.1.1, left_isReach n r.1 a r.2⟩,
    ⟨rightPart n a r.1.1, right_isReach n r.1 a r.2⟩)
  invFun p := ⟨⟨glue n a p.1.1 p.2.1, glue_isReach n a p.1 p.2⟩, ret_glue n a p.1 p.2⟩
  left_inv r := by
    obtain ⟨⟨r, hr⟩, ha⟩ := r
    have hra : r a = a + 1 := by rw [← ha]; exact ret_spec n ⟨r, hr⟩
    have hmin : ∀ i, i < (a : ℕ) → i + 2 ≤ r i :=
      fun i hi => ret_min n ⟨r, hr⟩ i (by rw [ha]; exact hi)
    have ha' := a.2
    apply Subtype.ext; apply Subtype.ext
    funext i
    simp only [glue, leftPart, rightPart]
    split_ifs with h1 h2 h3 h4
    · have := hmin i h1; omega
    · subst h2; exact hra.symm
    · have e : (a : ℕ) + 1 + (i - a - 1) = i := by omega
      rw [e]
      have := (hr.2.1 i (by omega)).1
      omega
    · omega
    · exact (hr.2.2 i (by omega)).symm
  right_inv p := by
    obtain ⟨⟨l, hl⟩, ⟨m, hm⟩⟩ := p
    have ha' := a.2
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · funext i
      simp only [glue, leftPart]
      split_ifs with h1
      · omega
      · exact (hl.2.2 i (by omega)).symm
    · funext i
      simp only [glue, rightPart]
      split_ifs with h1 h2 h3 h4
      · omega
      · omega
      · have e : (a : ℕ) + 1 + i - a - 1 = i := by omega
        rw [e]; omega
      · omega
      · exact (hm.2.2 i (by omega)).symm

lemma card_zero : Nat.card (Reach 0) = 1 := by
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun r s => Subtype.ext (funext fun i => by rw [r.2.2.2 i (by omega),
    s.2.2.2 i (by omega)])⟩, ⟨⟨fun _ => 0, ?_⟩⟩⟩
  refine ⟨fun i j _ hj => by omega, fun i hi => by omega, fun i _ => rfl⟩

lemma card_succ (n : ℕ) :
    Nat.card (Reach (n + 1)) = ∑ a : Fin (n + 1), Nat.card (Reach a) * Nat.card (Reach (n - a)) := by
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv (ret n)), Nat.card_sigma]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Nat.card_congr (fiberEquiv n a), Nat.card_prod]

end W4_441881

theorem OMA.solution : type_of% @OMA.S_mo_441881_c2.main := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => rw [W4_441881.card_zero, catalan_zero]
    | succ n =>
      rw [W4_441881.card_succ, catalan_succ]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [ih a (by omega), ih (n - a) (by omega)]
