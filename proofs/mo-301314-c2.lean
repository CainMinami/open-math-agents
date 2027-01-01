import OMAStatements.S_mo_301314_c2

open OMA.S_mo_301314_c2
namespace ReLUBox
variable {r m n : ℕ}

lemma formula (U : Mat r m) (X : Mat m n) (i : Fin r) (j : Fin n) :
    comm U X i j = -min ((U * pos X) i j) ((U * pos (-X)) i j) := by
  have h : X = pos X - pos (-X) := by
    ext k l
    simp [pos, max_def]
    split_ifs <;> linarith
  have e : U * X = U * pos X - U * pos (-X) := by
    rw [← Matrix.mul_sub, ← h]
  unfold OMA.S_mo_301314_c2.comm
  rw [e]
  have scalar (a b : ℝ) : max (a-b) 0 - a = -min a b := by
    simp only [max_def, min_def]
    split_ifs <;> linarith
  exact scalar ((U * pos X) i j) ((U * pos (-X)) i j)

lemma graph (U : Mat r m) (X : Mat m n) (Z : Mat r n) :
    comm U X = Z ↔ ∃ A D : Mat m n, ∃ s t, X = A - D ∧ region U A D Z s t := by
  constructor
  · rintro rfl
    refine ⟨pos X, pos (-X), fun k j => decide (0 ≤ X k j),
      fun i j => decide ((U * pos X) i j ≤ (U * pos (-X)) i j), ?_, ?_, ?_⟩
    · ext k j
      simp [pos, max_def]
      split_ifs <;> linarith
    · intro k j
      simp [pos, max_def]
      split_ifs <;> simp_all <;> linarith
    · intro i j
      simp only [formula, decide_eq_true_eq, min_def]
      split_ifs <;> simp_all <;> linarith
  · rintro ⟨A,D,s,t,rfl,h,g⟩
    have p : pos (A - D) = A ∧ pos (-(A - D)) = D := by
      have aux (a d : ℝ) (ha : 0 ≤ a) (hd : 0 ≤ d) (e : d = 0 ∨ a = 0) :
          max (a-d) 0 = a ∧ max (-(a-d)) 0 = d := by
        rcases e with rfl | rfl <;> simp [max_eq_left ha, max_eq_left hd,
          max_eq_right (neg_nonpos.mpr ha), max_eq_right (neg_nonpos.mpr hd)]
      have both (k : Fin m) (j : Fin n) := aux (A k j) (D k j) (h k j).1 (h k j).2.1 (by
        have e := (h k j).2.2
        split at e <;> simp [e])
      constructor
      · ext k j; exact (both k j).1
      · ext k j; exact (both k j).2
    ext i j
    rw [formula, p.1, p.2]
    have e := g i j
    dsimp only at e
    split at e
    · rw [min_eq_left e.1, e.2]
    · rw [min_eq_right e.1, e.2]

lemma criterion (U : Mat r m) (X : Mat m n) (i : Fin r) (j : Fin n) (L : ℝ) :
    |comm U X i j| ≤ L ↔
    -L ≤ (∑ k, U i k * max (X k j) 0) ∧ -L ≤ (∑ k, U i k * max (-X k j) 0) ∧
    min (∑ k, U i k * max (X k j) 0) (∑ k, U i k * max (-X k j) 0) ≤ L := by
  rw [formula, abs_neg, abs_le, le_min_iff, and_assoc]
  simp only [Matrix.mul_apply, pos, Matrix.map_apply, Matrix.neg_apply]

lemma lower (u x B : Fin m → ℝ) (hx : ∀ k, |x k| ≤ B k) :
    -(∑ k, max (-u k) 0 * B k) ≤ ∑ k, u k * max (x k) 0 := by
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_le_sum
  intro k _
  have h := hx k
  have e := mul_le_mul (le_max_left (-u k) 0)
    (show max (x k) 0 ≤ B k from max_le ((le_abs_self _).trans h) ((abs_nonneg _).trans h))
    (le_max_right _ _) (le_max_right _ _)
  linarith

lemma upper (u x b : ℝ) (h : |x| ≤ b) :
    u * max x 0 ≤ max u 0 * b :=
  mul_le_mul (le_max_left _ _) (max_le ((le_abs_self _).trans h) ((abs_nonneg _).trans h))
    (le_max_right _ _) (le_max_right _ _)

end ReLUBox
open ReLUBox

theorem OMA.solution : type_of% @OMA.S_mo_301314_c2.main := by
  intro r m n U
  refine ⟨graph U, fun X => graph U X 0, ?_, ?_⟩
  · intro hn B hb L
    constructor
    · intro h i
      let j : Fin n := ⟨0, hn⟩
      constructor
      · let X : Mat m n := Matrix.of fun k _ => if U i k ≤ 0 then B k else 0
        have hx : ∀ k l, |X k l| ≤ B k := by
          intro k l
          simp only [X, Matrix.of_apply]
          split <;> simp [abs_of_nonneg (hb k), hb k]
        have e := ((criterion U X i j L).mp (h X hx i j)).1
        rw [neg_le] at e
        refine le_trans (le_of_eq ?_) e
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro k _
        simp only [X, Matrix.of_apply]
        split
        · rw [max_eq_left (hb k), max_eq_left (by linarith : 0 ≤ -U i k), neg_mul]
        · rw [max_eq_right (by linarith : -U i k ≤ 0)]
          simp
      · intro s
        let X : Mat m n := Matrix.of fun k _ =>
          if 0 ≤ U i k then (if s k then B k else -B k) else 0
        have hx : ∀ k l, |X k l| ≤ B k := by
          intro k l
          simp only [X, Matrix.of_apply]
          split_ifs <;> simp [abs_of_nonneg (hb k), hb k]
        refine le_trans (le_of_eq ?_) ((criterion U X i j L).mp (h X hx i j)).2.2
        congr 1 <;> apply Finset.sum_congr rfl <;> intro k _ <;>
          simp only [X, Matrix.of_apply] <;>
          by_cases hu : 0 ≤ U i k <;> cases hs : s k <;>
            simp [hu, max_eq_left (hb k), max_eq_right (neg_nonpos.mpr (hb k)),
              max_def, hb k] <;> intros <;> first | ring1 | linarith [hb k]
    · intro ht X hx i j
      obtain ⟨a,b⟩ := ht i
      apply (criterion U X i j L).mpr
      refine ⟨(neg_le_neg a).trans (lower (U i) (fun k => X k j) B (fun k => hx k j)),
        (neg_le_neg a).trans (lower (U i) (fun k => -X k j) B (fun k => by
          simpa using hx k j)), ?_⟩
      refine le_trans (min_le_min ?_ ?_) (b (fun k => decide (0 ≤ X k j)))
      · apply Finset.sum_le_sum
        intro k _
        simp only [decide_eq_true_eq]
        split
        · exact upper _ _ _ (hx k j)
        · rw [max_eq_right (by linarith : X k j ≤ 0), mul_zero]
      · apply Finset.sum_le_sum
        intro k _
        simp only [decide_eq_true_eq]
        split
        · rw [max_eq_right (by linarith : -X k j ≤ 0), mul_zero]
        · exact upper _ _ _ (by simpa using hx k j)
  · intro X a b hu hx i j
    have bound (x : Fin m → ℝ) (h : ∀ k, |x k| ≤ b) :
        |∑ k, U i k * max (x k) 0| ≤ (m : ℝ) * (a * b) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ _k : Fin m, a * b := by
          apply Finset.sum_le_sum
          intro k _
          rw [abs_mul, abs_of_nonneg (le_max_right (x k) 0)]
          exact mul_le_mul (hu i k) (max_le ((le_abs_self _).trans (h k))
            ((abs_nonneg _).trans (h k))) (le_max_right _ _) ((abs_nonneg _).trans (hu i k))
        _ = _ := by simp
    have p := abs_le.mp (bound (fun k => X k j) (fun k => hx k j))
    have q := abs_le.mp (bound (fun k => -X k j) (fun k => by simpa using hx k j))
    exact (criterion U X i j _).mpr ⟨p.1, q.1, (min_le_left _ _).trans p.2⟩
