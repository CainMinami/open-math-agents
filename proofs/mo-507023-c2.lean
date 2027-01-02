import OMAStatements.S_mo_507023_c2

open OMA.S_mo_507023_c2 Real Finset
namespace Bound
variable {q m n : ℕ}

abbrev Policy (q m : ℕ) := Word q m → Fin q

noncomputable def w (a b : Fin q) : ℝ := 1/2 + if b = a then 1/2 else 0

noncomputable def env (f : Policy q m) : {n : ℕ} → Word q m → Word q n → ℝ
  | 0, _, _ => 1
  | n + 1, x, y => w (f x) (y 0) * env f (n := n) (shift x (y 0)) (Fin.tail y)

lemma range_env (f : Policy q m) (x : Word q m) (y : Word q n) :
    0 ≤ env f x y ∧ env f x y ≤ 1 := by
  induction n generalizing x with
  | zero => simp [env]
  | succ n ih =>
    rw [env]
    have h := ih (shift x (y 0)) (Fin.tail y)
    unfold w
    split <;> constructor <;> linarith

lemma dominates [NeZero q] (P : Kernel q m) :
    ∃ f : Policy q m, ∀ x : Word q m, ∀ y : Word q n, pathProb P x y ≤ env f x y := by
  choose f _ hf using fun x => exists_max_image univ (P.prob x) univ_nonempty
  have hw (x : Word q m) (a : Fin q) : P.prob x a ≤ w (f x) a := by
    unfold w
    split
    · have h := single_le_sum (f := P.prob x) (fun b _ => P.nonneg x b) (mem_univ a)
      linarith [P.row_sum x]
    · rename_i ha
      have h := sum_le_sum_of_subset_of_nonneg (f := P.prob x)
        (subset_univ ({a, f x} : Finset (Fin q))) (fun b _ _ => P.nonneg x b)
      rw [sum_pair ha, P.row_sum] at h
      linarith [hf x a (mem_univ a)]
  refine ⟨f, ?_⟩
  intro x y
  induction n generalizing x with
  | zero => simp [pathProb, env]
  | succ n ih =>
    rw [pathProb, env]
    exact (mul_le_mul_of_nonneg_left (ih _ _) (P.nonneg _ _)).trans
      (mul_le_mul_of_nonneg_right (hw _ _) (range_env _ _ _).1)

lemma mass (hq : 2 ≤ q) (f : Policy q m) (x : Word q m) (n : ℕ) :
    (∑ y : Word q n, env f x y) ≤ (3/4 * (q : ℝ))^n := by
  induction n generalizing x with
  | zero => simp [env, Word]
  | succ n ih =>
    let e := Fin.consEquiv (n := n) (fun _ => Fin q)
    rw [← e.sum_comp (env f x), Fintype.sum_prod_type]
    have hr : ∑ a : Fin q, w (f x) a ≤ 3/4 * (q : ℝ) := by
      simp [w, sum_add_distrib]
      linarith [show (2 : ℝ) ≤ q by exact_mod_cast hq]
    calc
      _ ≤ ∑ a : Fin q, w (f x) a * (3/4 * (q : ℝ))^n := by
        apply sum_le_sum
        intro a _
        change (∑ y : Word q n, env f x (Fin.cons a y)) ≤ _
        simp only [env, Fin.cons_zero, Fin.tail_cons, ← mul_sum]
        exact mul_le_mul_of_nonneg_left (ih _) (by unfold w; split <;> norm_num)
      _ ≤ _ := by
        rw [← sum_mul, pow_succ']
        exact mul_le_mul_of_nonneg_right hr (by positivity)

noncomputable def t (n : ℕ) := (n : ℝ) * log (4/3)

lemma moment (hq : 2 ≤ q) (f : Policy q m) (x : Word q m) (n : ℕ) :
    (∑ y : Word q n, exp (t n * env f x y)) ≤ 2 * (Fintype.card (Word q n) : ℝ) := by
  calc
    _ ≤ ∑ y : Word q n, (exp (t n) * env f x y + 1) := by
      apply sum_le_sum
      intro y _
      obtain ⟨ha,hb⟩ := range_env f x y
      have h := convexOn_exp.2 (Set.mem_univ (t n)) (Set.mem_univ 0)
        ha (sub_nonneg.mpr hb) (by ring)
      simp only [smul_eq_mul, mul_zero, add_zero, exp_zero, mul_one] at h
      rw [mul_comm (t n)]
      linarith
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul, mul_one]
      have h := mul_le_mul_of_nonneg_left (mass hq f x n) (exp_pos (t n)).le
      have he : exp (t n) * (3/4 * (q : ℝ))^n = (Fintype.card (Word q n) : ℝ) := by
        rw [t, exp_nat_mul, exp_log (by norm_num : (0:ℝ) < 4/3), ← mul_pow]
        simp [Word, show (4:ℝ)/3 * (3/4 * q) = q by ring]
      rw [he] at h
      linarith

variable [NeZero q]

private theorem hasKernel (q m : ℕ) [NeZero q] : Nonempty (Kernel q m) :=
  ⟨⟨fun _ a => if a = 0 then 1 else 0, by intros; split <;> norm_num, by simp⟩⟩

lemma best (Y : Targets q m n) :
    ∃ f : Policy q m, optimalScore Y * (Fintype.card (Word q m) : ℝ) ≤
      ∑ x, env f x (Y x) := by
  let := hasKernel q m
  obtain ⟨f, _, hf⟩ := exists_max_image univ
    (fun g : Policy q m => ∑ x, env g x (Y x)) univ_nonempty
  refine ⟨f, (le_div_iff₀ (by positivity : (0:ℝ) < Fintype.card (Word q m))).mp ?_⟩
  apply ciSup_le
  intro P
  obtain ⟨g,hg⟩ := dominates (n := n) P
  exact div_le_div_of_nonneg_right
    ((sum_le_sum (fun x _ => hg x (Y x))).trans (hf g (mem_univ g))) (by positivity)

lemma trivialBound (q m n : ℕ) [NeZero q] : expectedScore q m n ≤ 1 := by
  unfold expectedScore
  apply (div_le_iff₀ (by positivity)).mpr
  calc
    _ ≤ ∑ _Y : Targets q m n, (1 : ℝ) := by
      apply sum_le_sum
      intro Y _
      obtain ⟨f,hf⟩ := best Y
      apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < Fintype.card (Word q m))
      exact hf.trans ((sum_le_sum (s := univ) (fun x _ => (range_env f x (Y x)).2)).trans
        (by simp))
    _ = _ := by simp

lemma total (hq : 2 ≤ q) (m n : ℕ) :
    (∑ Y : Targets q m n, exp (t n * (optimalScore Y * Fintype.card (Word q m)))) ≤
      (Fintype.card (Targets q m n) : ℝ) *
        exp ((Fintype.card (Word q m) : ℝ) * log (2 * (q : ℝ))) := by
  let A (f : Policy q m) (x : Word q m) (y : Word q n) := exp (t n * env f x y)
  have ht : 0 ≤ t n := mul_nonneg (by positivity) (log_nonneg (by norm_num))
  calc
    _ ≤ ∑ Y : Targets q m n, ∑ f : Policy q m, ∏ x, A f x (Y x) := by
      apply sum_le_sum
      intro Y _
      obtain ⟨f,hf⟩ := best Y
      have h := exp_le_exp.mpr (mul_le_mul_of_nonneg_left hf ht)
      rw [mul_sum, exp_sum] at h
      exact h.trans (single_le_sum (f := fun g : Policy q m => ∏ x, A g x (Y x))
        (fun g _ => prod_nonneg fun _ _ => (exp_pos _).le) (mem_univ f))
    _ ≤ ∑ _f : Policy q m, (2 * (Fintype.card (Word q n) : ℝ)) ^ Fintype.card (Word q m) := by
      rw [sum_comm]
      apply sum_le_sum
      intro f _
      rw [← Fintype.prod_sum (κ := fun _ : Word q m => Word q n) (A f)]
      exact (prod_le_prod (fun _ _ => sum_nonneg fun _ _ => (exp_pos _).le)
        (fun x _ => moment hq f x n)).trans (by simp)
    _ = _ := by
      rw [sum_const, card_univ, nsmul_eq_mul, exp_nat_mul, exp_log (by positivity)]
      simp only [Policy, Targets, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, mul_pow]
      ring

lemma avgBound (hq : 2 ≤ q) (m n : ℕ) :
    t n * expectedScore q m n ≤ log (2 * (q : ℝ)) := by
  let N : ℝ := Fintype.card (Word q m)
  let L := log (2 * (q : ℝ))
  let D : ℝ := Fintype.card (Targets q m n)
  have hN : 0 < N := by unfold N; positivity
  have hD : 0 < D := by unfold D; positivity
  have h : (∑ Y : Targets q m n, (t n * (optimalScore Y * N) - N * L + 1)) ≤ D := by
    apply le_of_mul_le_mul_right _ (exp_pos (N * L))
    rw [sum_mul]
    refine le_trans (sum_le_sum ?_) (total hq m n)
    intro Y _
    refine (mul_le_mul_of_nonneg_right (add_one_le_exp _) (exp_pos _).le).trans ?_
    rw [← exp_add, sub_add_cancel]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, sum_const, sum_const,
    card_univ, nsmul_eq_mul, nsmul_eq_mul] at h
  change t n * ((∑ Y : Targets q m n, optimalScore Y) / D) ≤ L
  rw [← mul_div_assoc, div_le_iff₀ hD]
  apply le_of_mul_le_mul_right _ hN
  unfold D
  linarith

end Bound

open Bound

theorem OMA.solution : type_of% @OMA.S_mo_507023_c2.main := by
  intro q hq
  let _ : NeZero q := ⟨by omega⟩
  let K := log (2 * (q : ℝ)) / log (4/3)
  have hlog : 0 < log (4/3) := log_pos (by norm_num)
  have hK : 0 < K := div_pos (log_pos (by
    linarith [show (2:ℝ) ≤ q by exact_mod_cast hq])) hlog
  have inv (m n : ℕ) : (n : ℝ) * expectedScore q m n ≤ K := by
    apply (le_div_iff₀ hlog).mpr
    have h := avgBound hq m n
    unfold t at h
    linarith
  refine ⟨K, hK, inv, ?_⟩
  intro b hb _
  refine ⟨exp (-(b*b/K)), exp_pos _, exp_lt_one_iff.mpr (by
    exact neg_neg_of_pos (by positivity)), ?_⟩
  intro m n
  rw [← exp_nat_mul]
  by_cases h : K < (n : ℝ) * b
  · have hn : 0 < (n : ℝ) := pos_of_mul_pos_left (hK.trans h) hb.le
    exact le_trans (le_of_mul_le_mul_left ((inv m n).trans h.le) hn)
      (le_add_of_nonneg_right (exp_pos _).le)
  · have ha : (n : ℝ) * (b*b/K) ≤ b := by
      rw [← mul_div_assoc, div_le_iff₀ hK]
      nlinarith [mul_le_mul_of_nonneg_right (le_of_not_gt h) hb.le]
    linarith [trivialBound q m n, add_one_le_exp ((n : ℝ) * (-(b*b/K)))]
