import OMAStatements.S_mo_248252_c2

open Real Filter Topology Finset OMA.S_mo_248252_c2

namespace Recovery

private lemma abel (u w : ℕ → ℝ) (M : ℝ)
    (hu : ∀ n, |∑ i ∈ range n, u i| ≤ M)
    (hw : Antitone w) (hp : ∀ n, 0 ≤ w n) (n : ℕ) :
    |∑ i ∈ range n, u i * w i| ≤ M * w 0 := by
  have aux (k : ℕ) :
      |(∑ i ∈ range k, u i * w i) - (∑ i ∈ range k, u i) * w k| ≤
        M * (w 0 - w k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h := hw (Nat.le_succ k)
      rw [sum_range_succ, sum_range_succ]
      set s := ∑ i ∈ range k, u i
      set r := ∑ i ∈ range k, u i * w i
      rw [show r + u k * w k - (s + u k) * w (k+1) =
        (r - s * w k) + (s + u k) * (w k - w (k+1)) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr h)]
      have hs : |s + u k| ≤ M := by simpa [sum_range_succ, s] using hu (k+1)
      exact (add_le_add ih (mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr h))).trans
        (by apply le_of_eq; ring)
  set s := ∑ i ∈ range n, u i
  set r := ∑ i ∈ range n, u i * w i
  calc
    |r| = |(r - s * w n) + s * w n| := by rw [sub_add_cancel]
    _ ≤ _ := abs_add_le _ _
    _ ≤ M * w 0 := by
      rw [abs_mul, abs_of_nonneg (hp n)]
      exact (add_le_add (aux n) (mul_le_mul_of_nonneg_right (hu n) (hp n))).trans
        (by apply le_of_eq; ring)

private def Series (g : ℝ → ℝ) (a d : ℕ → ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → Tendsto (fun m => ∑ i ∈ range m, a i * exp (-d i * t))
    atTop (𝓝 (g t))

private lemma dropHead {u : ℕ → ℝ} {b : ℝ}
    (h : Tendsto (fun m => ∑ i ∈ range m, u i) atTop (𝓝 b)) :
    Tendsto (fun m => ∑ i ∈ range m, u (i+1)) atTop (𝓝 (b - u 0)) := by
  simpa [Function.comp_def, sum_range_succ'] using
    (h.comp (tendsto_add_atTop_nat 1)).sub_const (u 0)

private lemma leading {g : ℝ → ℝ} {a d : ℕ → ℝ} (h : Series g a d)
    (hd : StrictMono d) :
    Tendsto (fun t => g t * exp (d 0 * t)) atTop (𝓝 (a 0)) := by
  let u := fun i : ℕ => a (i+1) * exp (-d (i+1) * 1)
  obtain ⟨M, hM⟩ := (dropHead (h 1 one_pos)).abs.bddAbove_range
  have bound (m : ℕ) : |∑ i ∈ range m, u i| ≤ M := hM ⟨m, rfl⟩
  let w := fun (t : ℝ) (i : ℕ) => exp (d 0 * t - d (i+1) * (t-1))

  have hw : Tendsto (fun t => w t 0) atTop (𝓝 0) := by
    have hn : d 0 - d 1 < 0 := sub_neg.mpr (hd Nat.zero_lt_one)
    apply tendsto_exp_atBot.comp (f := fun t : ℝ => d 0 * t - d (0+1) * (t-1))
    exact (tendsto_atBot_add_const_right _ (d 1)
      (tendsto_id.const_mul_atTop_of_neg hn)).congr ( fun t => by
        simp only [id_eq, Nat.zero_add]; ring)
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
    (show Tendsto (fun t => M * w t 0) atTop (𝓝 0) by simpa using hw.const_mul M)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  have mono : Antitone (w t) := by
    intro i j hij
    exact exp_le_exp.mpr (sub_le_sub_left
      (mul_le_mul_of_nonneg_right (hd.monotone (Nat.add_le_add_right hij 1))
        (sub_nonneg.mpr ht)) _)
  have lim := (dropHead (h t (by linarith))).mul_const (exp (d 0 * t))
  rw [sub_mul, mul_assoc, ← exp_add, show -d 0 * t + d 0 * t = 0 by ring,
    exp_zero, mul_one] at lim
  rw [Real.dist_eq]
  apply le_of_tendsto lim.abs
  refine Eventually.of_forall fun m => ?_
  rw [sum_mul]
  refine le_trans (le_of_eq ?_) (abel u (w t) M bound mono (fun _ => (exp_pos _).le) m)
  apply congrArg abs
  apply sum_congr rfl
  intro i _
  dsimp [u, w]
  rw [mul_assoc, mul_assoc, ← exp_add, ← exp_add]
  congr 2
  ring

private noncomputable def diff (q : ℝ) (g : ℝ → ℝ) (t : ℝ) :=
  g (t+1) - q * g t

private lemma shiftSeries {g : ℝ → ℝ} {a d : ℕ → ℝ} (h : Series g a d) :
    Series (diff (exp (-d 0)) g)
      (fun i => a (i+1) * (exp (-d (i+1)) - exp (-d 0))) (fun i => d (i+1)) := by
  intro t ht
  have lim := dropHead (u := fun i => a i * exp (-d i * (t+1)) -
    exp (-d 0) * (a i * exp (-d i * t))) (b := diff (exp (-d 0)) g t) (by
      simp only [sum_sub_distrib, ← mul_sum]
      exact (h (t+1) (by linarith)).sub ((h t ht).const_mul _))
  simp only [mul_add, mul_one, exp_add, diff] at lim
  have eq (i : ℕ) : a i * (exp (-d i * t) * exp (-d i)) -
      exp (-d 0) * (a i * exp (-d i * t)) =
      a i * (exp (-d i) - exp (-d 0)) * exp (-d i * t) := by ring
  simpa only [eq, sub_self, mul_zero, zero_mul, sub_zero, diff] using lim

private def Close (G g : ℝ → ℝ) : Prop :=
  ∀ c : ℝ, Tendsto (fun t => (G t - g t) * exp (c*t)) atTop (𝓝 0)

private lemma transfer {G g : ℝ → ℝ} {a d : ℕ → ℝ}
    (h : Series g a d) (hd : StrictMono d) (hc : Close G g) :
    Tendsto (fun t => G t * exp (d 0 * t)) atTop (𝓝 (a 0)) := by
  simpa only [sub_mul, sub_add_cancel, zero_add] using (hc (d 0)).add (leading h hd)

private lemma shiftClose {G g : ℝ → ℝ} (hc : Close G g) (q : ℝ) :
    Close (diff q G) (diff q g) := by
  intro c
  have lim := (((hc c).comp (tendsto_atTop_add_const_right _ 1 tendsto_id)).mul_const
    (exp (-c))).sub ((hc c).const_mul q)
  rw [zero_mul, mul_zero, sub_zero] at lim
  apply lim.congr
  intro t
  simp only [Function.comp_apply, id_eq, diff]
  rw [mul_assoc (G (t+1) - g (t+1)), ← exp_add, show c * (t+1) + -c = c*t by ring]
  ring

private lemma ratio {G : ℝ → ℝ} {p r q A B : ℝ}
    (hG : Tendsto (fun t => G t * exp (p*t)) atTop (𝓝 A))
    (hD : Tendsto (fun t => diff q G t * exp (r*t)) atTop (𝓝 B))
    (hA : A ≠ 0) :
    Tendsto (fun t => (G (t+1) / G t - q) * exp ((r-p)*t)) atTop (𝓝 (B/A)) := by
  apply (hD.div hG hA).congr'
  filter_upwards [hG.eventually_ne hA] with t ht
  have nz : G t ≠ 0 := left_ne_zero_of_mul ht
  dsimp [diff]
  rw [sub_mul r p, exp_sub]
  field_simp

private lemma rapid {F : ℝ → ℝ} {b k : ℝ} (hk : 0 < k)
    (h : Tendsto (fun t => F t * exp (k*t)) atTop (𝓝 b)) (c : ℝ) :
    Tendsto (fun t : ℝ => F (t^2) * exp (c*t)) atTop (𝓝 0) := by
  have sq : Tendsto (fun t : ℝ => t^2) atTop atTop := by
    simpa [sq] using (tendsto_id (α := ℝ)).atTop_mul_atTop₀ tendsto_id
  have lim : Tendsto (fun t : ℝ => exp ((-k*t+c)*t)) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp ((tendsto_atBot_add_const_right _ c
      (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hk))).atBot_mul_atTop₀ tendsto_id)
  have v := (h.comp sq).mul lim
  rw [mul_zero] at v
  apply v.congr
  intro t
  simp only [Function.comp_apply]
  rw [mul_assoc, ← exp_add, show k * t^2 + (-k*t+c)*t = c*t by ring]

private lemma recover (n : ℕ) {G g : ℝ → ℝ} {a d : ℕ → ℝ}
    (h : Series g a d) (hd : StrictMono d) (hc : Close G g)
    (ha : ∀ i ≤ n, a i ≠ 0) :
    Tendsto (fun t => -log ((step^[n] G) (t+1) / (step^[n] G) t))
      atTop (𝓝 (d n)) := by
  induction n generalizing G g a d
  all_goals
    let q := exp (-d 0)
    have hs := shiftSeries h
    have hm : StrictMono (fun i : ℕ => d (i+1)) :=
      fun _ _ hij => hd (Nat.add_lt_add_right hij 1)
    have hdif := shiftClose hc q
    have hG := transfer h hd hc
    have hD := transfer hs hm hdif
    have hr := ratio hG hD (ha 0 (Nat.zero_le _))
    have hk : 0 < d 1 - d 0 := sub_pos.mpr (hd Nat.zero_lt_one)

  case zero =>
    have decay : Tendsto (fun t : ℝ => exp (-(d 1 - d 0)*t)) atTop (𝓝 0) :=
      tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hk))
    have lim := (hr.mul decay).add_const q
    simp only [mul_zero, zero_add] at lim
    have rat : Tendsto (fun t => G (t+1) / G t) atTop (𝓝 q) := by
      apply lim.congr
      intro t
      rw [mul_assoc, ← exp_add, neg_mul, add_neg_cancel, exp_zero, mul_one, sub_add_cancel]
    simpa [q] using (rat.log (exp_pos _).ne').neg
  case succ n ih =>
    have next : Close (step G) (diff q g) := by
      intro c
      have err := rapid (F := fun t => G (t+1) / G t - q) hk hr (c - d 0)
      have lim := (hdif c).sub (err.mul hG)
      rw [zero_mul, sub_zero] at lim
      apply lim.congr
      intro t
      dsimp only [diff, step]
      rw [mul_mul_mul_comm (G (t^2+1) / G (t^2) - q) _ (G t), ← exp_add,
          show (c - d 0)*t + d 0*t = c*t by ring]
      ring
    simp only [Function.iterate_succ_apply]
    refine ih hs hm next ?_
    intro i hi
    exact mul_ne_zero (ha (i+1) (Nat.succ_le_succ hi))
      (sub_ne_zero.mpr (ne_of_lt (exp_lt_exp.mpr (neg_lt_neg (hd (Nat.succ_pos i))))))

end Recovery

open Recovery

theorem OMA.solution : type_of% @OMA.S_mo_248252_c2.main := by
  constructor
  · rintro f a d ⟨hd, hx⟩ N ha n hn
    have h : Series (fun t => f (exp (-t))) a d := by
      intro t ht
      have lim := hx (exp (-t)) ⟨exp_pos _, exp_lt_one_iff.mpr (neg_neg_of_pos ht)⟩
      apply lim.congr
      intro m
      apply sum_congr rfl
      intro i _
      rw [rpow_def_of_pos (exp_pos _), log_exp, neg_mul, neg_mul, mul_comm t]
    exact recover n h hd (fun c => by simp) (fun i hi => ha i (hi.trans hn))
  · let a : ℕ → ℝ := fun i => if i = 1 then 1 else 0
    let d : ℝ → ℕ → ℝ := fun b i => if i = 0 then b else (i : ℝ)
    have ex (b : ℝ) (hb : b < 1) : Expansion id a (d b) := by
      constructor
      · apply strictMono_nat_of_lt_succ
        intro i
        cases i with
        | zero => simpa [d]
        | succ i => simp [d]
      · intro x _
        apply tendsto_const_nhds.congr'
        filter_upwards [eventually_gt_atTop (1 : ℕ)] with m hm
        rw [sum_eq_single_of_mem 1 (mem_range.mpr hm)]
        · simp [a, d]
        · intro i _ hi
          simp [a, hi]
    exact ⟨id, a, d 0, d (-1), ex 0 zero_lt_one, ex (-1) (by norm_num),
      by simp [a], by simp [a], by norm_num [d]⟩
