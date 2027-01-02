import OMAStatements.S_mo_481027

/-!
The logarithmic increment has difference quotients between zero and one.
Thus subtracting the corresponding multiple of a unit vector gives a
nonexpansive Euclidean map. Averaging the client maps preserves this
property. Comparing the orbit to a point at distance proportional to the
square root of time on a separating ray bounds its norm. Its successive
increments have nonincreasing norm and lie in a common cone. Projecting
onto the separating ray controls each current scalar increment by the
average progress to date. The scalar equation then bounds each original
coordinate, also for the initial times when an increment may still be large.
-/

noncomputable section

open OMA.S_mo_481027 Real Filter
open scoped RealInnerProductSpace

def h (s q : ℝ) := q + (exp q - 1) * exp (-s)

theorem h_strict (s : ℝ) : StrictMono (h s) :=
  strictMono_id.add_monotone fun _ _ _ => by gcongr

theorem step_spec {η : ℝ} (hη : 0 ≤ η) (s : ℝ) :
    logIncrement η s + (exp (logIncrement η s) - 1) * exp (-s) = η :=
  Function.invFun_eq (f := h s) <|
    (intermediate_value_Icc (f := h s) hη (by unfold h; fun_prop) ⟨by simpa [h],
      le_add_of_nonneg_right <| mul_nonneg (sub_nonneg.2 <| one_le_exp hη) (exp_pos _).le⟩).imp
      fun _ => And.right

theorem step_nonneg {η : ℝ} (hη : 0 ≤ η) (s : ℝ) : 0 ≤ logIncrement η s :=
  (h_strict s).le_iff_le.1 <| by simpa [h, step_spec hη s]

theorem step_le_exp {η : ℝ} (hη : 0 ≤ η) (s : ℝ) : logIncrement η s ≤ η * exp s := by
  rw [← div_le_iff₀ (exp_pos s), div_eq_mul_inv, ← exp_neg]
  nlinarith [step_nonneg hη s, step_spec hη s, add_one_le_exp (logIncrement η s), exp_pos (-s)]

theorem step_slopes {η s u : ℝ} (hη : 0 ≤ η) (hsu : s ≤ u) :
    logIncrement η s ≤ logIncrement η u ∧ logIncrement η u ≤ logIncrement η s + (u - s) := by
  have hm := exp_le_exp.2 (neg_le_neg hsu)
  constructor <;> apply (h_strict u).le_iff_le.1 <;> unfold h <;> rw [step_spec hη u]
  · nlinarith [step_spec hη s, one_le_exp (step_nonneg hη s)]
  · have := step_spec hη s
    rw [sub_mul, ← exp_add] at this ⊢
    ring_nf at this ⊢
    linarith

def coeff (c g t : ℝ) := logIncrement (c * g^2) (g * t) / g

theorem coeff_nonneg {c g : ℝ} (hc : 0 < c) (hg : 0 < g) (t : ℝ) : 0 ≤ coeff c g t :=
  div_nonneg (step_nonneg (by positivity) _) hg.le

theorem coeff_mono {c g : ℝ} (hc : 0 < c) (hg : 0 < g) :
    Monovary (coeff c g) fun t => t - coeff c g t := by
  refine Monotone.monovary (fun s u h => ?_) fun s u h => ?_
  all_goals
    have := step_slopes (η := c*g^2) (by positivity) (mul_le_mul_of_nonneg_left h hg.le)
    simp only [coeff]
    field_simp
    ring_nf at this ⊢
    linarith [this.1, this.2]

variable {M d : ℕ} {c : ℝ} {g : Fin M → ℝ} {w : Fin M → Space d}

variable (c g w) in
def shift (z : Space d) := (M : ℝ)⁻¹ • ∑ i, coeff c (g i) ⟪w i,z⟫ • w i

variable (c g w) in
def advance (z : Space d) := z - shift c g w z

theorem shift_norm (hc : 0 < c) (hg : ∀ i, 0 < g i ∧ g i ≤ 1) (hw : ∀ i, ‖w i‖ = 1) (z : Space d) :
    ‖shift c g w z‖ ≤ (M : ℝ)⁻¹ * ∑ i, coeff c (g i) ⟪w i,z⟫ := by
  rw [shift, norm_smul_of_nonneg (by positivity)]
  gcongr
  exact (norm_sum_le _ _).trans_eq <| Finset.sum_congr rfl fun i _ => by
    rw [norm_smul_of_nonneg (coeff_nonneg hc (hg i).1 _), hw, mul_one]

theorem advance_nonexp (hM : 0 < M) (hc : 0 < c) (hg : ∀ i, 0 < g i ∧ g i ≤ 1) (hw : ∀ i, ‖w i‖ = 1) :
    LipschitzWith 1 (advance c g w) := by
  refine .mk_one fun z y => ?_
  have e (x : Space d) : advance c g w x = (M:ℝ)⁻¹ • ∑ i, (x - coeff c (g i) ⟪w i,x⟫ • w i) := by
    simp [advance, shift, smul_sub, Finset.sum_sub_distrib, ← Nat.cast_smul_eq_nsmul ℝ, hM.ne']
  rw [dist_eq_norm, dist_eq_norm, e, e, ← smul_sub, ← Finset.sum_sub_distrib,
    norm_smul_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity)]
  refine (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun i _ => ?_).trans_eq
    (show ∑ _i : Fin M, ‖z - y‖ = _ by simp)
  have := (coeff_mono hc (hg i).1).sub_mul_sub_nonneg ⟪w i,y⟫ ⟪w i,z⟫
  rw [sub_sub_sub_comm, ← sub_smul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_sq_real,
    real_inner_smul_right, real_inner_comm (w i), inner_sub_right, norm_smul, hw, mul_one,
    Real.norm_eq_abs, sq_abs]
  nlinarith

theorem radial_progress {f : Space d → Space d} (hf : LipschitzWith 1 f) {v : Space d}
    (hcone : ∀ z, ‖z - f z‖ ≤ ⟪v, z - f z⟫) (t : ℕ) :
    t * ‖f^[t] 0 - f (f^[t] 0)‖ ≤ ‖v‖ * ‖f^[t] 0‖ := by
  have anti : Antitone fun n => ‖f^[n] 0 - f^[n+1] 0‖ := antitone_nat_of_succ_le fun n => by
    simpa [Function.iterate_succ_apply', dist_eq_norm] using hf.dist_le_mul (f^[n] 0) (f^[n+1] 0)
  have := Finset.card_nsmul_le_sum (Finset.range t) (fun n => ⟪v, f^[n] 0 - f^[n+1] 0⟫)
    ‖f^[t] 0 - f^[t+1] 0‖ fun n hn => (anti (Finset.mem_range.1 hn).le).trans <| by
      simpa only [Function.iterate_succ_apply'] using hcone (f^[n] 0)
  rw [← inner_sum, Finset.sum_range_sub' fun n => f^[n] (0 : Space d)] at this
  simp only [Finset.card_range, nsmul_eq_mul, Function.iterate_succ_apply'] at this
  exact this.trans ((real_inner_le_norm _ _).trans_eq (by simp))

theorem orbit_growth (hM : 0 < M) (hc : 0 < c) (hg : ∀ i, 0 < g i ∧ g i ≤ 1)
    (hw : ∀ i, ‖w i‖ = 1) {e : Space d} (he : ∀ i, 1 ≤ g i * ⟪w i,e⟫) (t : ℕ) :
    ‖(advance c g w)^[t] 0‖ ≤ (2 * ‖e‖ + c) * √t := by
  have hr : 0 ≤ √t := sqrt_nonneg t
  set y := (-√t) • e with hy
  have hny : ‖y‖ = √t * ‖e‖ := by rw [hy, neg_smul, norm_neg, norm_smul_of_nonneg hr]
  have hshift : ‖shift c g w y‖ ≤ c * exp (-√t) := by
    apply (shift_norm hc hg hw _).trans
    rw [inv_mul_le_iff₀ (by positivity)]
    refine (Finset.sum_le_sum fun i _ => ?_).trans_eq
      (show ∑ _i : Fin M, c * exp (-√t) = _ by simp)
    apply (div_le_iff₀ (hg i).1).2
    have hs : g i * ⟪w i,y⟫ ≤ -√t := by
      rw [hy, real_inner_smul_right]
      nlinarith [mul_le_mul_of_nonneg_left (he i) hr]
    refine (step_le_exp (by positivity) _).trans <| (mul_le_mul (mul_le_mul_of_nonneg_left
      (pow_le_of_le_one (hg i).1.le (hg i).2 two_ne_zero) hc.le) (exp_le_exp.2 hs) (exp_pos _).le
      (mul_pos hc (hg i).1).le).trans_eq (by ring)
  have hf := advance_nonexp hM hc hg hw
  have h1 : dist ((advance c g w)^[t] 0) ((advance c g w)^[t] y) ≤ dist 0 y := by
    simpa using (hf.iterate t).dist_le_mul 0 y
  have h2 : dist y ((advance c g w)^[t] y) ≤ ∑ _k ∈ Finset.range t, dist y (advance c g w y) :=
    dist_le_range_sum_of_dist_le (f := fun k => (advance c g w)^[k] y) t fun _ => by
      simpa using hf.dist_iterate_succ_le_geometric y _
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, advance, dist_self_sub_right] at h2
  have h3 := dist_triangle4 ((advance c g w)^[t] 0) ((advance c g w)^[t] y) y 0
  rw [dist_zero_right, dist_zero_right, dist_comm _ y] at h3
  rw [dist_zero_left] at h1
  have hrem : √t * exp (-√t) ≤ 1 := by
    rw [exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos _)]
    linarith [add_one_le_exp (√t)]
  have ht : t * exp (-√t) ≤ √t := by
    have := mul_le_of_le_one_right hr hrem
    rwa [← mul_assoc, mul_self_sqrt (Nat.cast_nonneg t)] at this
  nlinarith [mul_le_mul_of_nonneg_left hshift (Nat.cast_nonneg t : (0:ℝ) ≤ t),
    mul_le_mul_of_nonneg_left ht hc.le]

theorem coordinate_estimate {η L K s r : ℝ} (hη : 0 < η) (hL : 0 ≤ L) (hr : 0 < r) (hs : s ≤ L*r)
    (hq : r * logIncrement η s ≤ K) :
    r * exp s ≤ 2 * exp η / η * K + 2*K/η * exp (L * (2*K/η)) := by
  have hq0 := step_nonneg hη.le s
  have hK : 0 ≤ K := (mul_nonneg hr.le hq0).trans hq
  by_cases hh : logIncrement η s ≤ η/2
  · have h1 : (η - logIncrement η s) * exp s = exp (logIncrement η s) - 1 := by
      rw [sub_eq_of_eq_add' (step_spec hη.le s).symm, mul_assoc, ← exp_add, neg_add_cancel,
        exp_zero, mul_one]
    have h2 := mul_le_mul_of_nonneg_right (add_one_le_exp (-logIncrement η s))
      (exp_pos (logIncrement η s)).le
    rw [← exp_add, neg_add_cancel, exp_zero] at h2
    have h3 : exp s ≤ 2 * exp η / η * logIncrement η s := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hη]
      nlinarith [mul_le_mul_of_nonneg_left
        (exp_le_exp.2 (show logIncrement η s ≤ η by linarith)) hq0,
        mul_le_mul_of_nonneg_right (show η/2 ≤ η - logIncrement η s by linarith) (exp_pos s).le]
    calc r * exp s ≤ 2 * exp η / η * (r * logIncrement η s) := by
          rw [mul_left_comm]; gcongr
      _ ≤ 2 * exp η / η * K := by gcongr
      _ ≤ _ := le_add_of_nonneg_right (by positivity)
  · have hrB : r ≤ 2*K/η := (le_div_iff₀ hη).2 (by
      nlinarith [mul_le_mul_of_nonneg_left (le_of_not_ge hh) hr.le])
    exact (mul_le_mul hrB (exp_le_exp.2 (hs.trans (mul_le_mul_of_nonneg_left hrB hL)))
      (exp_pos _).le (by positivity)).trans (le_add_of_nonneg_left (by positivity))

variable (c g w) in
theorem orbit_coordinates (t : ℕ) (i : Fin M) :
    trajectory c g (fun k j => ⟪w k,w j⟫) t i = exp (g i * ⟪w i, (advance c g w)^[t] 0⟫) := by
  induction t generalizing i with
  | zero => simp [trajectory]
  | succ n ih =>
    simp only [Function.iterate_succ_apply', trajectory, ih, log_exp, advance, shift,
      inner_sub_right, inner_sum, real_inner_smul_right, coeff, ← exp_add]
    congr 1
    simp_rw [mul_comm (logIncrement _ _ / _)]
    ring

theorem total_rate (hM : 0 < M) (hc : 0 < c) {a : Fin M → ℝ} (hg : ∀ i, 0 < g i ∧ g i ≤ 1)
    (ha : ∀ i, 0 ≤ a i) (hw : ∀ i, ‖w i‖ = 1) (hv : ∀ i, 0 < ⟪∑ j, a j • w j,w i⟫)
    (t : ℕ) (ht : 0 < t) :
    ∑ i, |trajectory c g (fun i j => ⟪w i,w j⟫) t i| ≤
      prefactor c g (fun i j => ⟪w i,w j⟫) / √t := by
  have hr : 0 < √t := sqrt_pos.2 (by exact_mod_cast ht)
  set m := fun i => g i * ⟪w i, ∑ j, a j • w j⟫
  have hm i : 0 < m i := mul_pos (hg i).1 (by simpa [real_inner_comm] using hv i)
  have hS : 0 ≤ ∑ k, (m k)⁻¹ := Finset.sum_nonneg fun k _ => (inv_pos.2 (hm k)).le
  set u := fun j => (∑ k, (m k)⁻¹) * a j
  have hu i : 1 ≤ g i * ∑ j, u j * ⟪w i,w j⟫ := by
    have : ∑ j, u j * ⟪w i,w j⟫ = (∑ k, (m k)⁻¹) * ⟪w i, ∑ j, a j • w j⟫ := by
      simp only [u, inner_sum, real_inner_smul_right, Finset.mul_sum (s := Finset.univ), mul_assoc]
    rw [this, mul_left_comm]
    calc 1 = (m i)⁻¹ * m i := (inv_mul_cancel₀ (hm i).ne').symm
      _ ≤ (∑ k, (m k)⁻¹) * m i := mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun k _ => (inv_pos.2 (hm k)).le) (Finset.mem_univ i)) (hm i).le
  set S : Set ℝ := {s | ∃ u : Fin M → ℝ, (∀ j, 0 ≤ u j) ∧
    (∀ i, 1 ≤ g i * ∑ j, u j * ⟪w i,w j⟫) ∧ ∑ j, u j = s}
  obtain ⟨_, ⟨b, hb, hsep, rfl⟩, hbound⟩ := exists_lt_of_csInf_lt (s := S)
    ⟨_, u, fun j => mul_nonneg hS (ha j), hu, rfl⟩ (lt_one_add _)
  set e := ∑ k, b k • w k
  have hR : ‖e‖ ≤ separatorSize g (fun i j => ⟪w i,w j⟫) :=
    (norm_sum_le _ _).trans <| (Finset.sum_congr rfl fun i _ => by
      rw [norm_smul_of_nonneg (hb i), hw, mul_one]).trans_le hbound.le
  have he i : 1 ≤ g i * ⟪w i,e⟫ := by simpa [e, inner_sum, real_inner_smul_right] using hsep i
  have hraw i : 1 ≤ ⟪e,w i⟫ := by
    have hp : 0 ≤ ⟪w i,e⟫ := (pos_of_mul_pos_right (one_pos.trans_le (he i)) (hg i).1.le).le
    rw [real_inner_comm]
    exact (he i).trans (mul_le_of_le_one_left hp (hg i).2)
  set R := separatorSize g (fun i j => ⟪w i,w j⟫) with hR'
  have hR0 : 0 ≤ R := (norm_nonneg e).trans hR
  set z := (advance c g w)^[t] 0 with hz'
  have hz : ‖z‖ ≤ (2*R+c) * √t := (orbit_growth hM hc hg hw he t).trans (by gcongr)
  have margin (x : Space d) : (M:ℝ)⁻¹ * ∑ i, coeff c (g i) ⟪w i,x⟫ ≤ ⟪e, shift c g w x⟫ := by
    rw [shift, real_inner_smul_right, inner_sum]
    gcongr with j
    rw [real_inner_smul_right]
    exact le_mul_of_one_le_right (coeff_nonneg hc (hg j).1 _) (hraw j)
  have hrad := radial_progress (advance_nonexp hM hc hg hw) (v := e)
    (fun x => by
      rw [advance, sub_sub_cancel]
      exact (shift_norm hc hg hw x).trans (margin x)) t
  rw [← hz', advance, sub_sub_cancel] at hrad
  rw [le_div_iff₀ hr, mul_comm, prefactor, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [orbit_coordinates c g w t i, abs_exp, ← hz', ← hR']
  have hk : coeff c (g i) ⟪w i,z⟫ ≤ M * ⟪e, shift c g w z⟫ := by
    apply (Finset.single_le_sum (f := fun j => coeff c (g j) ⟪w j,z⟫)
      (fun j _ => coeff_nonneg hc (hg j).1 _) (Finset.mem_univ i)).trans
    rw [← inv_mul_le_iff₀ (by positivity)]
    exact margin z
  have hq : logIncrement (c * g i^2) (g i * ⟪w i,z⟫) ≤ coeff c (g i) ⟪w i,z⟫ :=
    le_div_self (step_nonneg (by positivity) _) (hg i).1 (hg i).2
  have hqk := (hq.trans hk).trans
    (mul_le_mul_of_nonneg_left (real_inner_le_norm e _) (Nat.cast_nonneg M))
  refine coordinate_estimate (mul_pos hc (pow_pos (hg i).1 2)) (by positivity) hr ?_ ?_
  · have hu : ⟪w i,z⟫ ≤ ‖z‖ := by simpa [hw] using real_inner_le_norm (w i) z
    exact (mul_le_mul_of_nonneg_left hu (hg i).1.le).trans
      ((mul_le_of_le_one_left (norm_nonneg z) (hg i).2).trans hz)
  · refine le_of_mul_le_mul_left ?_ hr
    rw [← mul_assoc, mul_self_sqrt (Nat.cast_nonneg t)]
    calc (t:ℝ) * _ ≤ M * ‖e‖^2 * ‖z‖ := by
          nlinarith [mul_le_mul_of_nonneg_left hqk (Nat.cast_nonneg t),
            mul_le_mul_of_nonneg_left hrad (show 0 ≤ (M:ℝ) * ‖e‖ by positivity)]
      _ ≤ M * R^2 * ((2*R+c) * √t) := by gcongr
      _ = _ := by ring

theorem OMA.solution : type_of% @OMA.S_mo_481027.main := by
  intro M d hM c hc g a w hg ha hw hv
  have hb := total_rate hM hc hg ha hw hv
  refine ⟨fun i => ?_, hb⟩
  apply squeeze_zero' (g := fun t : ℕ => prefactor c g (fun i j => ⟪w i,w j⟫) / √t)
  · exact .of_forall fun t => (orbit_coordinates c g w t i) ▸ (exp_pos _).le
  · filter_upwards [eventually_gt_atTop 0] with t ht
    exact (le_abs_self _).trans ((Finset.single_le_sum (fun _ _ => abs_nonneg _)
      (Finset.mem_univ i)).trans (hb t ht))
  · exact tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

end
