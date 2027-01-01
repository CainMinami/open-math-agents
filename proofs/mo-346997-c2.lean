import OMAStatements.S_mo_346997_c2

open Finset Real Chebyshev
open ArithmeticFunction hiding log id
noncomputable section
namespace SelbergMO

def A (f : ArithmeticFunction ℝ) (F : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ n ∈ Ioc 0 ⌊x⌋₊, f n * F (x / n)

lemma assocA (f g : ArithmeticFunction ℝ) (F : ℝ → ℝ) (x : ℝ) :
    A (f * g) F x = A f (A g F) x := by
  unfold A
  simp only [Nat.floor_div_natCast, ArithmeticFunction.mul_apply, sum_mul]
  let N := ⌊x⌋₊
  trans ∑ p ∈ Ioc 0 N ×ˢ Ioc 0 N with p.1 * p.2 ≤ N,
    f p.1 * g p.2 * F (x / ↑(p.1 * p.2))
  · trans ∑ n ∈ Ioc 0 N, ∑ p ∈ Ioc 0 N ×ˢ Ioc 0 N with p.1 * p.2 = n,
      f p.1 * g p.2 * F (x / ↑(p.1 * p.2))
    · refine sum_congr rfl fun n hn ↦ ?_
      obtain ⟨h1,h2⟩ := mem_Ioc.mp hn
      rw [Nat.divisorsAntidiagonal_eq_prod_filter_of_le h1.ne' h2]
      refine sum_congr rfl fun p hp ↦ ?_
      rw [(mem_filter.mp hp).2]
    · simp_rw [sum_filter]
      rw [sum_comm]
      exact sum_congr rfl fun p hp ↦ by simp_all [N]
  · rw [sum_filter, sum_product]
    refine sum_congr rfl fun n hn ↦ ?_
    have he : {m ∈ Ioc 0 N | n * m ≤ N} = Ioc 0 (N / n) := by
      ext m
      have h := (mem_Ioc.mp hn).1
      simp only [mem_filter, mem_Ioc, Nat.mul_comm n m, ← Nat.le_div_iff_mul_le h]
      have := Nat.div_le_self N n
      omega
    simp only [sum_ite, not_le, sum_const_zero, add_zero, he, mul_sum,
      Nat.cast_mul, mul_assoc]
    simp [N, div_eq_mul_inv, mul_assoc,
      mul_left_comm, mul_comm]

lemma zA (F : ℝ → ℝ) (x : ℝ) :
    A zeta F x = ∑ n ∈ Ioc 0 ⌊x⌋₊, F (x / n) := by
  refine sum_congr rfl fun n hn ↦ ?_
  simp [natCoe_apply, zeta_apply, (mem_Ioc.mp hn).1.ne']

lemma invA (F : ℝ → ℝ) (x : ℝ) (hx : 1 ≤ x) :
    F x * log x + A Λ F x = A moebius (fun t ↦ log t * A zeta F t) x := by
  have h (t : ℝ) (ht : 0 < t) :
      log t * A zeta F t = A ArithmeticFunction.log F t + A zeta (fun y ↦ F y * log y) t := by
    rw [zA, zA, mul_sum, A, ← sum_add_distrib]
    refine sum_congr rfl fun n hn ↦ ?_
    have hn0 := (mem_Ioc.mp hn).1
    rw [log_apply, log_div ht.ne' (by positivity)]
    ring
  have e : A moebius (fun t ↦ log t * A zeta F t) x =
      A moebius (A ArithmeticFunction.log F) x + A moebius (A zeta (fun y ↦ F y * log y)) x := by
    simp only [A, ← sum_add_distrib]
    refine sum_congr rfl fun n hn ↦ ?_
    have hn0 := (mem_Ioc.mp hn).1
    rw [← mul_add]
    exact congrArg (fun a : ℝ ↦ (moebius n : ℝ) * a) (h (x / n) (by positivity))
  rw [e, ← assocA, ← assocA, moebius_mul_log_eq_vonMangoldt,
    coe_moebius_mul_coe_zeta, add_comm]
  congr 1
  have h1 : 1 ≤ ⌊x⌋₊ := Nat.floor_pos.mpr hx
  simp [A, one_apply, ite_mul, h1]

/- 对数差的一次、二次矩。截断点从 n 移至 x 时，每项增加相同的量。 -/
def M (n : ℕ) (x : ℝ) := ∑ i ∈ Ioc 0 n, (log x - log i)
def Q (n : ℕ) (x : ℝ) := ∑ i ∈ Ioc 0 n, (log x - log i)^2

lemma log_step {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a * (log b - log a) ≤ b - a := by
  rw [← log_div hb.ne' ha.ne']
  have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hb ha)) ha.le
  rwa [mul_sub, mul_div_cancel₀ _ ha.ne', mul_one] at h

lemma moveM (n : ℕ) (x : ℝ) :
    M n x = M n n + n * (log x - log n) := by
  simp [M, sum_sub_distrib]
  ring

lemma moveQ (n : ℕ) (hn : 0 < n) (x : ℝ) (ha : ↑n ≤ x) (hb : x ≤ ↑n + 1)
    (h : M n n ≤ n) : Q n x ≤ Q n n + 4 := by
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  have hd := log_step hp (hp.trans_le ha)
  have hd0 := log_le_log hp ha
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hm : M n x ≤ 2 * n := by rw [moveM]; linarith
  calc
    Q n x ≤ Q n n + 2 * (log x - log n) * M n x := by
      rw [Q, Q, M, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun i _ ↦ ?_
      nlinarith [sq_nonneg (log x - log n)]
    _ ≤ Q n n + 4 := by
      linarith [mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr hd0)]

lemma nat_moments (n : ℕ) (hn : 0 < n) :
    ↑n - 1 - log n ≤ M n n ∧ M n n ≤ n ∧ Q n n ≤ 4 * n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [M, Q]
  | succ n hn ih =>
    have hp : (0 : ℝ) < n := by exact_mod_cast hn
    have h1 := log_step hp (show 0 < (n : ℝ) + 1 by positivity)
    have h2 := log_step (show 0 < (n : ℝ) + 1 by positivity) hp
    have h3 := moveQ n hn (↑n + 1) (by linarith) le_rfl ih.2.1
    have h4 := moveM n (↑n + 1)
    have em : M (n+1) (n+1 : ℕ) = M n (↑n+1) := by
      simp [M, sum_Ioc_succ_top (Nat.zero_le n)]
    have eq : Q (n+1) (n+1 : ℕ) = Q n (↑n+1) := by
      simp [Q, sum_Ioc_succ_top (Nat.zero_le n)]
    rw [em, eq, Nat.cast_add_one]
    obtain ⟨hl, hu, _⟩ := ih
    refine ⟨?_, ?_, ?_⟩ <;> linarith

lemma moments {x : ℝ} (hx : 1 ≤ x) :
    x - 2 - log x ≤ M ⌊x⌋₊ x ∧ M ⌊x⌋₊ x ≤ 2*x ∧ Q ⌊x⌋₊ x ≤ 8*x := by
  have hn := Nat.floor_pos.mpr hx
  have hp : (0 : ℝ) < ⌊x⌋₊ := by exact_mod_cast hn
  have ha := Nat.floor_le (show 0 ≤ x by linarith)
  have hb := Nat.lt_floor_add_one x
  obtain ⟨hl,hu,hq⟩ := nat_moments _ hn
  have hd := log_step hp (hp.trans_le ha)
  have hd0 := log_le_log hp ha
  have h := moveQ _ hn _ ha hb.le hu
  rw [moveM]
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith

lemma harmonic_error {x : ℝ} (hx : 1 ≤ x) :
    |x * ((harmonic ⌊x⌋₊ : ℝ) - log x - eulerMascheroniConstant)| ≤ 2 := by
  let n := ⌊x⌋₊
  have hn : 0 < n := Nat.floor_pos.mpr hx
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have ha : (n : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hb : x < (n : ℝ) + 1 := Nat.lt_floor_add_one x
  have lo := eulerMascheroniSeq_lt_eulerMascheroniConstant n
  have hi := eulerMascheroniConstant_lt_eulerMascheroniSeq' n
  rw [eulerMascheroniSeq] at lo
  rw [eulerMascheroniSeq', if_neg hn.ne'] at hi
  have hlog := log_le_log hp ha
  have hlog' := log_le_log (hp.trans_le ha) hb.le
  have hstep := log_step hp (show (0 : ℝ) < ↑n + 1 by positivity)
  have hbound : x * (log (↑n + 1) - log n) ≤ 2 := by
    have ht : x ≤ 2 * n := by linarith
    linarith [mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr (hlog.trans hlog'))]
  change |x * ((harmonic n : ℝ) - log x - eulerMascheroniConstant)| ≤ 2
  rw [abs_mul, abs_of_pos (hp.trans_le ha)]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (hp.trans_le ha).le) hbound
  rw [abs_le]
  constructor <;> linarith

lemma harmonic_sum (x : ℝ) :
    (∑ n ∈ Ioc 0 ⌊x⌋₊, x / n) = x * (harmonic ⌊x⌋₊ : ℝ) := by
  have he : Ioc 0 ⌊x⌋₊ = Icc 1 ⌊x⌋₊ := by ext i; simp [Nat.succ_le_iff]
  simp only [he, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast,
    mul_sum, div_eq_mul_inv]

lemma double_count (x : ℝ) :
    A zeta ψ x = (∑ i ∈ Ioc 0 ⌊x⌋₊, log i) ∧
    (∑ i ∈ Ioc 0 ⌊x⌋₊, Λ i * ↑⌊x / i⌋₊) = ∑ i ∈ Ioc 0 ⌊x⌋₊, log i := by
  constructor
  · have h := sum_Ioc_mul_eq_sum_sum (zeta : ArithmeticFunction ℝ) Λ ⌊x⌋₊
    rw [zeta_mul_vonMangoldt] at h
    simpa only [A, psi, Nat.floor_div_natCast, log_apply] using h.symm
  · have h := sum_Ioc_mul_zeta_eq_sum Λ ⌊x⌋₊
    rw [vonMangoldt_mul_zeta] at h
    simpa only [Nat.floor_div_natCast, log_apply] using h.symm

def R (x : ℝ) : ℝ := ψ x - x + (1 + eulerMascheroniConstant)

lemma small_sum {x : ℝ} (hx : 1 ≤ x) :
    |A zeta R x| ≤ 2 * log x + 6 := by
  have hc := (double_count x).1
  rw [zA] at hc
  have he : A zeta R x = ↑⌊x⌋₊ * log x - M ⌊x⌋₊ x -
      x * (harmonic ⌊x⌋₊ : ℝ) + ↑⌊x⌋₊ * (1 + eulerMascheroniConstant) := by
    rw [zA]
    simp only [R, sum_add_distrib, sum_sub_distrib, hc, harmonic_sum, M, sum_const,
      Nat.card_Ioc, tsub_zero, nsmul_eq_mul]
    ring
  have ha := Nat.floor_le (show 0 ≤ x by linarith)
  have hb := Nat.lt_floor_add_one x
  have hlog := log_nonneg hx
  have hgamma := one_half_lt_eulerMascheroniConstant
  have hgamma' := eulerMascheroniConstant_lt_two_thirds
  have hm := (moments hx).1
  have hu : M ⌊x⌋₊ x ≤ x := by
    have hn := Nat.floor_pos.mpr hx
    have hp : (0 : ℝ) < ⌊x⌋₊ := by exact_mod_cast hn
    rw [moveM]
    linarith [(nat_moments _ hn).2.1, log_step hp (hp.trans_le ha)]
  obtain ⟨hl,hr⟩ := abs_le.mp (harmonic_error hx)
  rw [he, abs_le]
  have hpos : 0 ≤ log x + 1 + eulerMascheroniConstant := by linarith
  constructor <;> linarith [mul_le_mul_of_nonneg_right ha hpos,
    mul_le_mul_of_nonneg_right hb.le hpos]

lemma quotient_ge_one {x : ℝ} (hx : 1 ≤ x) {n : ℕ} (hn : n ∈ Ioc 0 ⌊x⌋₊) :
    1 ≤ x / n := by
  obtain ⟨hn0,hle⟩ := mem_Ioc.mp hn
  exact (one_le_div (by positivity)).mpr ((Nat.le_floor_iff (by linarith : 0 ≤ x)).mp hle)

/- 反演后的每项只需用 |μ| ≤ 1。二次矩估计保证求和后的误差仍为线性。 -/
lemma remainder {x : ℝ} (hx : 1 ≤ x) :
    |R x * log x + A Λ R x| ≤ 28*x := by
  rw [invA R x hx, A]
  have hm := (moments hx).2
  calc
    _ ≤ ∑ n ∈ Ioc 0 ⌊x⌋₊, |(moebius n : ℝ) * (log (x / n) * A zeta R (x / n))| := by
      simpa only [intCoe_apply] using abs_sum_le_sum_abs
        (fun n : ℕ ↦ (moebius n : ℝ) * (log (x / n) * A zeta R (x / n))) (Ioc 0 ⌊x⌋₊)
    _ ≤ ∑ n ∈ Ioc 0 ⌊x⌋₊, (2 * (log x - log n)^2 + 6 * (log x - log n)) := by
      refine sum_le_sum fun n hn ↦ ?_
      have hn0 := (mem_Ioc.mp hn).1
      have ht := quotient_ge_one hx hn
      have hl := log_nonneg ht
      have hμ : |(moebius n : ℝ)| ≤ 1 := by exact_mod_cast (abs_moebius_le_one (n := n))
      rw [abs_mul, abs_mul, abs_of_nonneg hl]
      calc
        _ ≤ 1 * (log (x / n) * (2 * log (x / n) + 6)) := by
          gcongr
          exact small_sum ht
        _ = _ := by rw [log_div (by positivity) (by positivity)]; ring
    _ = 2 * Q ⌊x⌋₊ x + 6 * M ⌊x⌋₊ x := by rw [sum_add_distrib, ← mul_sum, ← mul_sum]; rfl
    _ ≤ _ := by linarith [hm.1, hm.2]

lemma psi_bound {x : ℝ} (hx : 1 ≤ x) : ψ x ≤ 7 * x := by
  refine (psi_le_const_mul_self (by linarith : 0 ≤ x)).trans ?_
  have hl := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
  exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)

/- 用 ⌊x/n⌋ 代替 x/n 的代价至多为 ψ(x)。 -/
lemma weighted {x : ℝ} (hx : 1 ≤ x) :
    |A Λ (fun t ↦ t) x - x * log x| ≤ 7*x := by
  let S := ∑ i ∈ Ioc 0 ⌊x⌋₊, log i
  have hl : S ≤ A Λ (fun t ↦ t) x := by
    dsimp [S, A]
    rw [← (double_count x).2]
    refine sum_le_sum fun n hn ↦ mul_le_mul_of_nonneg_left ?_ vonMangoldt_nonneg
    exact Nat.floor_le (by positivity)
  have hu : A Λ (fun t ↦ t) x ≤ S + ψ x := by
    dsimp [S, A, psi]
    rw [← (double_count x).2, ← sum_add_distrib]
    refine sum_le_sum fun n hn ↦ ?_
    simpa only [mul_add, mul_one] using
      mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one (x / n)).le
        (vonMangoldt_nonneg (n := n))
  have he : M ⌊x⌋₊ x = ↑⌊x⌋₊ * log x - S := by simp [M, S, sum_sub_distrib]
  have h0 : 0 ≤ M ⌊x⌋₊ x := by
    refine sum_nonneg fun n hn ↦ sub_nonneg.mpr ?_
    have hn0 := (mem_Ioc.mp hn).1
    exact log_le_log (by positivity) ((Nat.le_floor_iff (by linarith : 0 ≤ x)).mp
      (mem_Ioc.mp hn).2)
  have ha := Nat.floor_le (show 0 ≤ x by linarith)
  have hb := Nat.lt_floor_add_one x
  have hlog := log_nonneg hx
  rw [abs_le]
  constructor <;> linarith [(moments hx).2.1, psi_bound hx,
    mul_le_mul_of_nonneg_right ha hlog, mul_le_mul_of_nonneg_right hb.le hlog,
    log_le_sub_one_of_pos (show 0 < x by linarith)]

lemma symmetry (x : ℝ) (hx : 1 ≤ x) :
    |ψ x * log x + A Λ ψ x - 2 * x * log x| ≤ 100 * x := by
  have he : A Λ R x = A Λ ψ x - A Λ (fun t ↦ t) x + ψ x * (1 + eulerMascheroniConstant) := by
    simp only [A, R, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, psi, sum_mul]
  have h := remainder hx
  rw [he, R] at h
  obtain ⟨hl, hu⟩ := abs_le.mp h
  obtain ⟨wl, wu⟩ := abs_le.mp (weighted hx)
  have hgamma := one_half_lt_eulerMascheroniConstant
  have hgamma' := eulerMascheroniConstant_lt_two_thirds
  have hlog := log_nonneg hx
  have hψ := psi_nonneg x
  have hc : 0 ≤ 1 + eulerMascheroniConstant := by linarith
  have hsum : 0 ≤ log x + ψ x := by linarith
  have hh : log x + ψ x ≤ 8*x := by
    linarith [psi_bound hx, log_le_sub_one_of_pos (show 0 < x by linarith)]
  have hmax := mul_le_mul (show 1 + eulerMascheroniConstant ≤ 2 by linarith) hh hsum (by norm_num)
  rw [abs_le]
  constructor <;> linarith [mul_nonneg hc hsum]

end SelbergMO
open SelbergMO

theorem OMA.solution : type_of% @OMA.S_mo_346997_c2.main := by
  refine ⟨?_, symmetry⟩
  intro F x hx
  have h := invA F x hx
  simp only [zA] at h
  exact h
