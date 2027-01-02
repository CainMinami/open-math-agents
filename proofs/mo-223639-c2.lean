import OMAStatements.S_mo_223639_c2
open OMA.S_mo_223639_c2

variable {n : ℕ}

private lemma mass_nn (p : Terms n) : 0 ≤ mass p := by
  induction p with
  | nil => simp [mass]
  | cons t p ih =>
    change 0 ≤ |t.1| + mass p
    exact add_nonneg (abs_nonneg _) ih

private lemma product_bound (x : Fin n → ℝ) (l : List (Fin n)) :
    |(l.map x).prod| ≤ ‖x‖ ^ l.length := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.prod_cons, abs_mul, List.length_cons, pow_succ']
    exact mul_le_mul (by simpa using norm_le_pi_norm x i) ih (abs_nonneg _) (norm_nonneg _)

private lemma bound (x : Fin n → ℝ) (p : Terms n) (k : ℕ)
    (h : ∀ t ∈ p, ‖x‖ ^ t.2.length ≤ ‖x‖ ^ k) :
    |eval p x| ≤ mass p * ‖x‖ ^ k := by
  induction p with
  | nil => simp [eval, mass]
  | cons t p ih =>
    change |t.1 * (t.2.map x).prod + eval p x| ≤ (|t.1| + mass p) * _
    rw [add_mul]
    refine (abs_add_le _ _).trans (add_le_add ?_ (ih fun s hs => h s (List.mem_cons_of_mem _ hs)))
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((product_bound x _).trans
      (h t (by simp))) (abs_nonneg _)

theorem OMA.solution : type_of% @OMA.S_mo_223639_c2.main := by
  intro n k lo hi hk he hl hh htop
  have ml := mass_nn lo
  have mh := mass_nn hi
  let A := 1 + mass lo + mass hi
  have ha : 0 ≤ A := by unfold A; positivity
  have lower (x : Fin n → ℝ) : ‖x‖ ^ k ≤ ∑ i, x i ^ k := by
    by_cases hn : Nonempty (Fin n)
    · obtain ⟨i, _, hi'⟩ := Finset.exists_max_image Finset.univ (fun j => |x j|)
        (Finset.univ_nonempty)
      have hxi : ‖x‖ ≤ |x i| := by
        apply (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2
        intro j
        simpa using hi' j (Finset.mem_univ j)
      refine (pow_le_pow_left₀ (norm_nonneg _) hxi k).trans ?_
      rw [he.pow_abs]
      exact Finset.single_le_sum (f := fun j => x j ^ k)
        (fun j _ => he.pow_nonneg _) (Finset.mem_univ i)
    · haveI : IsEmpty (Fin n) := not_nonempty_iff.mp hn
      have hx : x = 0 := funext fun i => isEmptyElim i
      simp [hx, hk.ne']
  have inside (r : ℝ) (hr : 0 ≤ r) (hr1 : r ≤ 1) (x : Fin n → ℝ) (hx : ‖x‖ ≤ r) :
      0 ≤ approx k lo hi x - eval (lo ++ hi) x ∧
      approx k lo hi x - eval (lo ++ hi) x ≤ errorBound k lo hi r := by
    have hb := bound x hi k fun t ht =>
      pow_le_pow_of_le_one (norm_nonneg _) (hx.trans hr1) (hh t ht)
    have hu : ∑ i, x i ^ k ≤ (n : ℝ) * r ^ k := by
      calc
        _ ≤ ∑ _i : Fin n, r ^ k := by
          apply Finset.sum_le_sum
          intro i _
          rw [← he.pow_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (by simpa using (norm_le_pi_norm x i).trans hx) _
        _ = _ := by simp
    have happ : eval (lo ++ hi) x = eval lo x + eval hi x := by
      simp [eval]
    rw [happ, approx, errorBound]
    constructor
    · have h := mul_le_mul_of_nonneg_left (lower x) ha
      have h' := mul_le_mul_of_nonneg_right (show mass hi ≤ A by unfold A; linarith)
        (pow_nonneg (norm_nonneg x) k)
      unfold A at h h'
      linarith [ (le_abs_self _).trans hb ]
    · have h := mul_le_mul_of_nonneg_left hu ha
      unfold A at h
      linarith [(neg_le_abs _).trans (hb.trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx k) mh))]
  constructor
  · intro x hx
    change approx k lo hi x ≤ 0 at hx
    change eval (lo ++ hi) x ≤ 0
    by_cases h : ‖x‖ ≤ 1
    · linarith [(inside 1 zero_le_one le_rfl x h).1]
    have h1 := lt_of_not_ge h
    have hb := bound x lo k fun t ht => pow_le_pow_right₀ h1.le (hl t ht).le
    have hp := mul_le_mul_of_nonneg_left (lower x) ha
    unfold A at hp
    unfold approx at hx
    linarith [(neg_le_abs _).trans hb, pow_pos (zero_lt_one.trans h1) k,
      mul_nonneg mh (pow_nonneg (norm_nonneg x) k)]
  · intro r hr hr1
    refine ⟨inside r hr hr1, ?_⟩
    rintro x ⟨hx, h⟩
    change approx k lo hi x ≤ 0
    linarith [(inside r hr hr1 x hx).2]
