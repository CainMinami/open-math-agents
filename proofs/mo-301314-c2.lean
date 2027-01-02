import OMAStatements.S_mo_301314_c2

namespace ReLUBox
open OMA.S_mo_301314_c2
variable {r m n : ℕ}

lemma parts (X : Mat m n) : X = pos X - pos (-X) := by
  ext
  exact (max_zero_sub_eq_self _).symm

lemma formula (U : Mat r m) (X : Mat m n) (i : Fin r) (j : Fin n) :
    comm U X i j = -min ((U * pos X) i j) ((U * pos (-X)) i j) := by
  have e : U * X = U * pos X - U * pos (-X) := by
    rw [← Matrix.mul_sub, ← parts]
  show max ((U * X) i j) 0 - (U * pos X) i j = _
  rw [e, Matrix.sub_apply, max_def, min_def]
  split_ifs <;> linarith

lemma graph (U : Mat r m) (X : Mat m n) (Z : Mat r n) :
    comm U X = Z ↔ ∃ A D : Mat m n, ∃ s t, X = A - D ∧ region U A D Z s t := by
  constructor
  · rintro rfl
    refine ⟨pos X, pos (-X), fun k j => decide (0 ≤ X k j),
      fun i j => decide ((U * pos X) i j ≤ (U * pos (-X)) i j), parts X, ?_, ?_⟩
    · intro k j
      simp [pos, max_def]
      split_ifs <;> simp_all <;> linarith
    · intro i j
      simp only [formula, decide_eq_true_eq, min_def]
      split_ifs <;> simp_all <;> linarith
  · rintro ⟨A,D,s,t,rfl,h,g⟩
    have both (k j) : pos (A - D) k j = A k j ∧ pos (-(A - D)) k j = D k j := by
      obtain ⟨ha, hd, e⟩ := h k j
      rcases ite_prop_iff_or.1 e with ⟨-, e⟩ | ⟨-, e⟩ <;> simp [pos, e, ha, hd]
    ext i j
    rw [formula, show pos (A - D) = A by ext k j; exact (both k j).1,
      show pos (-(A - D)) = D by ext k j; exact (both k j).2]
    have e := g i j
    dsimp only at e
    split at e <;> simp [e]

lemma criterion (U : Mat r m) (X : Mat m n) (i : Fin r) (j : Fin n) (L : ℝ) :
    |comm U X i j| ≤ L ↔
    -L ≤ (∑ k, U i k * max (X k j) 0) ∧ -L ≤ (∑ k, U i k * max (-X k j) 0) ∧
    min (∑ k, U i k * max (X k j) 0) (∑ k, U i k * max (-X k j) 0) ≤ L := by
  rw [formula, abs_neg, abs_le, le_min_iff, and_assoc]
  rfl

lemma upper (u x b : ℝ) (h : |x| ≤ b) :
    u * max x 0 ≤ max u 0 * b :=
  mul_le_mul (le_max_left _ _) (max_le (le_of_abs_le h) ((abs_nonneg _).trans h))
    (le_max_right _ _) (le_max_right _ _)

lemma pick (u x : ℝ) : u * max (if 0 ≤ u then x else 0) 0 = max u 0 * max x 0 := by
  split_ifs with h
  · rw [max_eq_left h]
  · simp [(not_le.1 h).le]

end ReLUBox

open ReLUBox in
theorem OMA.solution : type_of% @OMA.S_mo_301314_c2.main := by
  intro r m n U
  refine ⟨graph U, fun X => graph U X 0, fun hn B hb L => ⟨fun h i => ?_, fun ht X hx i j => ?_⟩,
    fun X a b hu hx i j => ?_⟩
  · have key (v : Fin m → ℝ) (hv : ∀ k, |v k| ≤ B k) :=
      (criterion U (.of fun k _ => v k) i ⟨0, hn⟩ L).mp (h _ (fun k _ => hv k) i _)
    constructor
    · have e := (key (fun k => if 0 ≤ -U i k then B k else 0) fun k => by
        split <;> simp [abs_of_nonneg, hb k]).1
      rw [neg_le, ← Finset.sum_neg_distrib] at e
      simpa only [Matrix.of_apply, ← neg_mul, pick, max_eq_left (hb _)] using e
    · intro s
      refine le_trans (le_of_eq ?_) (key (fun k => if 0 ≤ U i k then (if s k then B k else -B k) else 0)
        fun k => by split_ifs <;> simp [abs_of_nonneg, hb k]).2.2
      congr 1 <;> refine Finset.sum_congr rfl fun k _ => ?_ <;>
        cases h : s k <;> simp [h, neg_ite, pick, hb k]
  · obtain ⟨a,b⟩ := ht i
    have low (x : Fin m → ℝ) (h : ∀ k, |x k| ≤ B k) : -L ≤ ∑ k, U i k * max (x k) 0 := by
      refine (neg_le_neg a).trans ?_
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum fun k _ => by linarith [upper (-U i k) _ _ (h k)]
    have h' k : |-X k j| ≤ B k := (abs_neg _).trans_le (hx k j)
    refine (criterion U X i j L).mpr ⟨low _ (hx · j), low _ h',
      (min_le_min ?_ ?_).trans (b fun k => decide (0 ≤ X k j))⟩
    all_goals
      refine Finset.sum_le_sum fun k _ => ?_
      simp only [decide_eq_true_eq]
      split_ifs <;> first
        | exact upper _ _ _ (h' k)
        | exact upper _ _ _ (hx k j)
        | (rw [max_eq_right, mul_zero]; linarith)
  · have bound (x : Fin m → ℝ) (h : ∀ k, |x k| ≤ b) :
        |∑ k, U i k * max (x k) 0| ≤ (m : ℝ) * (a * b) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_card_nsmul _ _ (a * b) fun k _ => ?_).trans_eq (by simp))
      rw [abs_mul, abs_of_nonneg (le_max_right (x k) 0)]
      exact mul_le_mul (hu i k) (max_le (le_of_abs_le (h k)) ((abs_nonneg _).trans (h k)))
        (le_max_right _ _) ((abs_nonneg _).trans (hu i k))
    have p := abs_le.mp (bound _ (hx · j))
    have q := abs_le.mp (bound (fun k => -X k j) fun k => (abs_neg _).trans_le (hx k j))
    exact (criterion U X i j _).mpr ⟨p.1, q.1, (min_le_left _ _).trans p.2⟩
