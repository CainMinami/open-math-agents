import OMAStatements.S_oeis_a033485_c2

open OMA.S_oeis_a033485_c2 Filter Topology Real

private def b (k : ℕ) : ℝ := a (2*k-1)

private lemma posA (k : ℕ) (hk : 0 < k) : 0 < (a k : ℝ) := by
  suffices 0 < a k by exact_mod_cast this
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp [a]
    | succ k => rw [a]; exact Nat.add_pos_left (ih (by omega)) _

private lemma steps (k : ℕ) (hk : 0 < k) :
    (a (2*k) : ℝ) = b k + a k ∧ b (k+1) = b k + 2 * a k := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  unfold b
  rw [show 2*(j+1+1)-1 = 2*j+2+1 by omega,
      show 2*(j+1) = 2*j+2 by omega,
      show 2*j+2-1 = 2*j+1 by omega]
  have recA (i : ℕ) : a (i+2) = a (i+1) + a ((i+2)/2) := by rw [a]
  rw [recA (2*j+1), recA (2*j), show (2*j+1+2)/2 = j+1 by omega,
      show (2*j+2)/2 = j+1 by omega]
  push_cast
  constructor <;> ring

private lemma smallLog (x : ℝ) (hx : 10000 ≤ x) : log x ≤ x / 100 + 100 := by
  have h := log_le_sub_one_of_pos (show 0 < x/100 by linarith)
  rw [log_div (by linarith) (by norm_num)] at h
  linarith [log_le_sub_one_of_pos (show (0:ℝ) < 100 by norm_num)]

private lemma posB (k : ℕ) (hk : 0 < k) : 0 < b k :=
  posA _ (by omega)

private lemma block (t d : ℕ) (ht : 0 < t) (hd : 3 ≤ d) (hu : d ≤ 5)
    (h : ∀ k : ℕ, t ≤ k → 1.6 * (k : ℝ) * a k ≤ b k * log k) :
    log (b ((d+1)*t)) - log (b (d*t)) ≤ 1.25 * log (↑(6*t : ℕ)) / d := by
  have dt : 0 < d*t := Nat.mul_pos (by omega) ht
  have dt' : 0 < (↑(d*t : ℕ) : ℝ) := by exact_mod_cast dt
  let C := 1.25 * log (↑(6*t : ℕ)) / (↑(d*t : ℕ) : ℝ)
  have aux (i : ℕ) (hi : i ≤ t) :
      log (b (d*t+i)) - log (b (d*t)) ≤ i*C := by
    induction i with
    | zero => simp
    | succ i ih =>
      let k := d*t+i
      have lo := Nat.mul_le_mul_right t hd
      have up := Nat.mul_le_mul_right t hu
      have kt : t ≤ k := by unfold k; omega
      have kp : 0 < k := by omega
      have bp := posB k kp
      have bp' := posB (k+1) (by omega)
      have l := log_le_sub_one_of_pos (div_pos bp' bp)
      rw [log_div bp'.ne' bp.ne', (steps k kp).2] at l
      have r : (b k + 2 * a k) / b k - 1 ≤ C := by
        rw [sub_le_iff_le_add, div_le_iff₀ bp]
        unfold C
        rw [add_mul, one_mul, add_comm _ (b k), add_le_add_iff_left,
            div_mul_eq_mul_div, le_div_iff₀ dt']
        have p := mul_le_mul_of_nonneg_right
          (show (↑(d*t : ℕ) : ℝ) ≤ k by exact_mod_cast (show d*t ≤ k by unfold k; omega))
          (posA k kp).le
        have q := mul_le_mul_of_nonneg_left
          (log_le_log (show (0:ℝ) < k by exact_mod_cast kp)
            (show (k : ℝ) ≤ ↑(6*t : ℕ) by exact_mod_cast (show k ≤ 6*t by unfold k; omega))) bp.le
        linarith only [p,q,h k kt]
      rw [← (steps k kp).2] at l r
      rw [Nat.cast_succ, add_mul, one_mul]
      change log (b (k+1)) - log (b (d*t)) ≤ _
      have prev : log (b k) - log (b (d*t)) ≤ i*C := ih (by omega)
      linarith only [prev,l,r]
  rw [Nat.add_mul, one_mul]
  apply (aux t le_rfl).trans
  unfold C
  push_cast
  have tp : (0:ℝ) < t := by exact_mod_cast ht
  have dp : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  exact le_of_eq (by field_simp)

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a033485_c2.main) := by
  rintro ⟨⟨c,hc,_,lim⟩,_⟩
  have large : ∀ᶠ k : ℕ in atTop, 10000 ≤ log (k : ℝ) :=
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop _)
  obtain ⟨t,H⟩ := eventually_atTop.1
    (((lim.eventually (eventually_gt_nhds (show 1.63 < c by linarith))).and large).and
      (eventually_ge_atTop 1))
  have ht : 0 < t := (H t le_rfl).2
  have h (k : ℕ) (hk : t ≤ k) : 1.6 * (k : ℝ) * a k ≤ b k * log k := by
    obtain ⟨⟨r,s⟩,p⟩ := H k hk
    change 1.63 < (a (2*k) : ℝ) / a k * log k / k at r
    have kp : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    rw [lt_div_iff₀ kp, div_mul_eq_mul_div, lt_div_iff₀ (posA k p), (steps k p).1] at r
    have big : (10000:ℝ) ≤ k := by linarith [log_le_sub_one_of_pos kp]
    have sm : log k ≤ 0.03 * (k:ℝ) := by linarith [smallLog k big]
    linarith only [r, mul_le_mul_of_nonneg_right sm (posA k p).le]
  have upper : log (b (6*t)) - log (b (3*t)) ≤ 47/48 * log (↑(6*t : ℕ)) := by
    have u := block t 3 ht (by decide) (by decide) h
    have v := block t 4 ht (by decide) (by decide) h
    have w := block t 5 ht (by decide) (by decide) h
    norm_num only [Nat.cast_ofNat, Nat.reduceAdd] at u v w
    linarith only [u,v,w]
  let n := 6*t
  have hn : t ≤ n := by unfold n; omega
  have np : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have L : 10000 ≤ log (n:ℝ) := (H n hn).1.2
  have lp : 0 < log (n:ℝ) := by linarith
  have bp := posB (3*t) (by omega)
  have ab : b (3*t) ≤ (a n : ℝ) := by
    rw [show n = 2*(3*t) by unfold n; omega, (steps _ (by omega)).1]
    exact le_add_of_nonneg_right (by positivity)
  have low : (n:ℝ) * b (3*t) ≤ b n * log n := by
    apply le_trans _ (h n hn)
    exact mul_le_mul (by linarith) ab bp.le (by positivity)
  have ll := log_le_log (mul_pos np bp) low
  rw [log_mul np.ne' bp.ne', log_mul (posB n (by omega)).ne' lp.ne'] at ll
  change log (b n) - log (b (3*t)) ≤ 47/48 * log (n:ℝ) at upper
  linarith only [ll, upper, smallLog _ L, L]
