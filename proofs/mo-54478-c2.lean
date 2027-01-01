import OMAStatements.S_mo_54478_c2

open OMA.S_mo_54478_c2 Function

private lemma small {a : ℝ} (ha : 0 < a) : ∃ n : ℕ, (1/2 : ℝ)^(n+1) < a := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one ha (show (1/2 : ℝ) < 1 by norm_num)
  exact ⟨n, lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num) (by norm_num)
    (Nat.le_succ n)) hn⟩

private lemma mem (x : ℝ) (r : ℕ → ℚ) : x ∈ cover r ↔
    ∀ n : ℕ, ∃ k : ℕ, |x - (r k : ℝ)| < (1/2 : ℝ)^(n+1) * (1/2 : ℝ)^(k+1) := by
  simp only [cover, Set.mem_iInter, Set.mem_iUnion, Metric.mem_ball, Real.dist_eq,
    pow_add (1/2 : ℝ) (_+1) (_+1), mul_comm]

private lemma closeSeq (x : ℝ) (d : ℕ → ℝ) (hd : ∀ n, 0 < d n) :
    ∃ f : ℕ → ℚ, Injective f ∧ ∀ n, |x - (f n : ℝ)| < d n := by
  let P := fun n (q : ℚ) => x < (q : ℝ) ∧ (q : ℝ) < x + d n
  obtain ⟨a, ha⟩ := exists_rat_btwn (show x < x + d 0 by linarith [hd 0])
  have step (n : ℕ) (q : {q // P n q}) : ∃ b : {b // P (n+1) b}, b.val < q.val := by
    obtain ⟨b, hb, hb'⟩ := exists_rat_btwn (lt_min q.property.1
      (show x < x + d (n+1) by linarith [hd (n+1)]))
    exact ⟨⟨b, hb, (lt_min_iff.mp hb').2⟩, by exact_mod_cast (lt_min_iff.mp hb').1⟩
  choose nxt hn using step
  let s : (n : ℕ) → {q // P n q} := Nat.rec ⟨a, ha⟩ nxt
  have h : StrictAnti (fun n => (s n).val) := strictAnti_nat_of_succ_lt fun n => hn n (s n)
  refine ⟨_, h.injective, fun n => ?_⟩
  obtain ⟨h1,h2⟩ := (s n).property
  rw [abs_lt]
  constructor <;> linarith [hd n]

private lemma exclude (x : ℝ) (hx : Irrational x) : ∃ r : ℕ ≃ ℚ, x ∉ cover r := by
  let R := fun (k : ℕ) (q : ℚ) => (1/2 : ℝ)^(k+1) ≤ |x - (q : ℝ)|
  obtain ⟨a, ha⟩ := exists_rat_gt (x+1)
  let f := fun n : ℕ => a + (n : ℚ)
  have hf : Injective f := by intro i j h; simpa [f] using h
  have h1 (k : ℕ) : R k (f k) := by
    apply le_trans (pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) (n := k+1))
    apply le_trans _ (neg_le_abs _)
    simp only [f, Rat.cast_add, Rat.cast_natCast]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  choose m hm using fun q : ℚ => small (abs_pos.mpr (sub_ne_zero.mpr (hx.ne_rat q)))
  let e := Denumerable.eqv ℚ
  let t : ℕ → ℕ := Nat.rec (m (e.symm 0)) (fun i b => max (b+1) (m (e.symm (i+1))))
  have ht : StrictMono t := strictMono_nat_of_lt_succ fun i =>
    lt_of_lt_of_le (Nat.lt_succ_self (t i)) (le_max_left _ _)
  have bound (i : ℕ) : m (e.symm i) ≤ t i := by
    cases i with
    | zero => exact le_rfl
    | succ i => exact le_max_right _ _
  have h2 (q : ℚ) : R ((t ∘ e) q) q := by
    have b := bound (e q)
    rw [e.symm_apply_apply] at b
    exact le_trans (pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (Nat.succ_le_succ b)) (hm q).le
  obtain ⟨r, hr, h⟩ := Embedding.schroeder_bernstein_of_rel hf
    (ht.injective.comp e.injective) R h1 h2
  refine ⟨Equiv.ofBijective r hr, fun H => ?_⟩
  obtain ⟨k,hk⟩ := (mem x r).mp H 0
  exact (h k).not_gt (lt_of_lt_of_le hk (mul_le_of_le_one_left (by positivity) (by norm_num)))

theorem OMA.solution : type_of% @OMA.S_mo_54478_c2.main := by
  intro x hx
  refine ⟨?_, ?_, exclude x hx⟩
  · intro r _
    rw [mem]
    constructor
    · intro H ε he N
      induction N generalizing ε with
      | zero =>
        obtain ⟨n, hn⟩ := small he
        obtain ⟨k, hk⟩ := H n
        exact ⟨k, Nat.zero_le _, hk.trans (mul_lt_mul_of_pos_right hn (by positivity))⟩
      | succ N ih =>
        have hp := abs_pos.mpr (sub_ne_zero.mpr (hx.ne_rat (r N)))
        obtain ⟨k, hN, hk⟩ := ih _ (lt_min he hp)
        refine ⟨k, ?_, hk.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))⟩
        apply Nat.lt_of_le_of_ne hN
        intro eq
        subst k
        exact (hk.trans_le ((mul_le_of_le_one_right (lt_min he hp).le
          (pow_le_one₀ (by norm_num) (by norm_num))).trans (min_le_right _ _))).false
    · intro H n
      obtain ⟨k, _, hk⟩ := H ((1/2 : ℝ)^(n+1)) (by positivity) 0
      exact ⟨k,hk⟩
  · obtain ⟨f,hf,h⟩ := closeSeq x (fun k => (1/2 : ℝ)^(k+1) * (1/2 : ℝ)^(k+1))
      (fun _ => by positivity)
    let g := fun q : ℚ => 2 * Denumerable.eqv ℚ q + 1
    have hg : Injective g := by
      intro p q he
      apply (Denumerable.eqv ℚ).injective
      unfold g at he
      omega
    obtain ⟨r,hr,hr'⟩ := Embedding.schroeder_bernstein_of_rel hf hg
      (fun k q => k % 2 = 0 → q = f k) (fun _ _ => rfl) (by intro q; unfold g; omega)
    refine ⟨Equiv.ofBijective r hr, (mem x r).mpr fun n => ⟨2*n, ?_⟩⟩
    rw [hr' (2*n) (by omega)]
    exact (h (2*n)).trans_le (mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) (by positivity))
