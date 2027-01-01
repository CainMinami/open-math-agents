import OMAStatements.S_mo_463756_c2

namespace OMA.S_mo_463756_c2

open Polynomial Filter
open scoped Nat Topology

/-! 先将反证应用于真正的全称证明，再应用于原帖构造的假证明。
一旦 test 返回 some，解释器就跳过后续推导。 -/

theorem refutes {ψ : ℕ → Prop} (r : Refute ψ) : ¬ ∀ i, ψ i := by
  intro h
  induction r with
  | stop e => exact e
  | ask i _ ih => exact ih (h i)

theorem throws {ψ : ℕ → Prop} (r : Refute ψ) (A : Type) (f : ℕ → Option A)
    (hf : ∀ i, f i = none → ψ i) :
    ∃ (l : List ℕ) (j : ℕ) (a : A),
      r.run f hf = (l ++ [j], a) ∧ (∀ i ∈ l, f i = none) ∧ f j = some a := by
  induction r with
  | stop e => exact e.elim
  | ask i k ih =>
    cases he : f i with
    | some a => exact ⟨[], i, a, by rw [Refute.run]; split <;> grind, by simp, he⟩
    | none =>
      obtain ⟨l,j,a,h,g,t⟩ := ih (hf i he)
      refine ⟨i :: l, j, a, ?_, ?_, t⟩
      · rw [Refute.run]; split <;> grind
      · simpa using And.intro he g

theorem hasName (x y : ℝ) : ∃ u, Name x y u := by
  have h (i : ℕ) : ∃ q : ℚ, |x - y - (q : ℝ)| ≤ 1 / (4 * (2 : ℝ) ^ i) := by
    have hp : 0 < 1 / (4 * (2 : ℝ) ^ i) := by positivity
    obtain ⟨q, h₁, h₂⟩ := exists_rat_btwn (lt_add_of_pos_right (x-y) hp)
    exact ⟨q, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  exact Classical.skolem.mp h

theorem located {x y : ℝ} (u : ℕ → ℚ) (hu : Name x y u) :
    Locates x y (probe u) := by
  have aux (i : ℕ) :
      (probe u i = none → Near x y i) ∧
      (∀ b, probe u i = some b → Signed x y b) := by
    have h := abs_le.mp (hu i)
    let t := 1 / (2 * (2 : ℚ) ^ i)
    have ht : (t : ℝ) = 2 * (1 / (4 * (2 : ℝ) ^ i)) := by
      unfold t
      push_cast
      ring
    have ht' : 1 / (2 : ℝ) ^ i = 4 * (1 / (4 * (2 : ℝ) ^ i)) := by ring
    have hp : 0 < 1 / (4 * (2 : ℝ) ^ i) := by positivity
    dsimp only [probe]
    by_cases h₁ : u i < -t
    · have hr : (u i : ℝ) < -(t : ℝ) := by exact_mod_cast h₁
      have lt : x < y := by linarith
      rw [if_pos h₁]
      simp [Signed, lt]
    by_cases h₂ : t < u i
    · have hr : (t : ℝ) < (u i : ℝ) := by exact_mod_cast h₂
      have lt : y < x := by linarith
      rw [if_neg h₁, if_pos h₂]
      simp [Signed, lt]
    have h₃ : -(t : ℝ) ≤ (u i : ℝ) := by exact_mod_cast le_of_not_gt h₁
    have h₄ : (u i : ℝ) ≤ (t : ℝ) := by exact_mod_cast le_of_not_gt h₂
    have hn : Near x y i := by
      rw [Near, ht', abs_lt]
      constructor <;> linarith
    rw [if_neg h₁, if_neg h₂]
    simp [hn]
  exact ⟨fun i => (aux i).1, fun i => (aux i).2⟩

theorem sign_of_signed {x y : ℝ} {b : Bool} (h : Signed x y b) : x < y ∨ y < x := by
  cases b
  · exact Or.inr h
  · exact Or.inl h

theorem analytic {x y : ℝ} (r : Refute (Near x y)) : x < y ∨ y < x := by
  obtain ⟨u, hu⟩ := hasName x y
  have hf := located u hu
  obtain ⟨_, j, a, _, _, t⟩ := throws r Bool (probe u) hf.1
  exact sign_of_signed (hf.2 j a t)

theorem representation (x y : ℝ) : x ≠ y ↔ Nonempty (Refute (Near x y)) := by
  constructor
  · intro h
    have hp := abs_pos.mpr (sub_ne_zero.mpr h)
    obtain ⟨i,hi⟩ := pow_unbounded_of_one_lt (1 / |x - y|) (by norm_num : (1:ℝ) < 2)
    have hh : ¬ Near x y i := by
      rw [Near, not_lt, div_le_iff₀ (by positivity)]
      rw [div_lt_iff₀ hp] at hi
      rw [mul_comm]; exact hi.le
    exact ⟨.ask i (fun e => .stop (hh e))⟩
  · rintro ⟨r⟩ rfl
    exact refutes r (fun i => by simp only [Near, sub_self, abs_zero]; positivity)

theorem weakenNear {x y : ℝ} (k i : ℕ) (h : Near x y (i+k)) : Near x y i := by
  unfold Near at *
  exact lt_of_lt_of_le h (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right i k)))

theorem unique_sign {x y : ℝ} {a b : Bool} (ha : Signed x y a) (hb : Signed x y b) : a = b := by
  cases a <;> cases b <;> simp [Signed] at * <;> linarith

theorem extract_of_step (x y : ℝ) (z : ℤ) (m : ℕ) (hz : z ≠ 0)
    (step : Near x y m → z = 0) : Extract x y z m := by
  refine ⟨hz, step, ?_⟩
  let r := fromInteger (ψ := Near x y) hz step
  refine ⟨refutes r, analytic r, ?_⟩
  intro f hf
  cases he : f m with
  | none => exact (hz (step (hf.1 m he))).elim
  | some b =>
    have hb := hf.2 m b he
    refine ⟨b, ?_, rfl, hb, ?_⟩
    · rw [fromInteger, discrete, Refute.pull, Refute.run]
      split <;> grind
    intro k
    refine ⟨weakenNear k, ?_⟩
    have hk : f (m+k) = some b := by
      cases hh : f (m+k) with
      | none => exact (hz (step (weakenNear k m (hf.1 _ hh)))).elim
      | some c => exact congrArg some (unique_sign (hf.2 _ _ hh) hb)
    refine ⟨?_, hk⟩
    rw [fromInteger, discrete, Refute.pull, Refute.pull, Refute.run]
    split <;> grind

theorem precision_bound {B : ℕ} {x y : ℝ} (h : Near x y (bits B)) :
    (B : ℝ) * |x - y| < 1 := by
  have hb : (B : ℝ) < 2 ^ bits B := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) B
  rw [Near, lt_div_iff₀ (by positivity)] at h
  rw [mul_comm]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hb.le (abs_nonneg _)) h

theorem integer_zero {z : ℤ} (h : |(z : ℝ)| < 1) : z = 0 :=
  Int.abs_lt_one_iff.mp (by exact_mod_cast h)

theorem num_eq (q : ℚ) : (q.num : ℝ) = (q : ℝ) * q.den := by
  have hd : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  rw [Rat.cast_def, div_mul_cancel₀ _ hd]

theorem square_nonzero (q : ℚ) : squareGap q ≠ 0 := by
  intro h
  have hd : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  apply Nat.prime_two.not_isSquare
  apply Rat.isSquare_natCast_iff.mp
  refine ⟨q, ?_⟩
  rw [← sq, ← Rat.num_div_den q, div_pow, eq_div_iff (pow_ne_zero 2 hd)]
  exact_mod_cast sub_eq_zero.mp h

theorem square_step (q : ℚ) (h : Near (Real.sqrt 2) q (bits (squareCost q))) :
    squareGap q = 0 := by
  have hp := precision_bound h
  have hd : (0 : ℝ) ≤ q.den := by positivity
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hs' : Real.sqrt 2 ≤ 2 := by nlinarith [Real.sqrt_nonneg 2]
  have he : (squareGap q : ℝ) =
      (Real.sqrt 2 * q.den + q.num) * q.den * (Real.sqrt 2 - q) := by
    unfold squareGap
    push_cast
    rw [num_eq]
    linear_combination -(q.den : ℝ) ^ 2 * hs
  apply integer_zero
  rw [he, abs_mul, abs_mul, abs_of_nonneg hd]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)) hp
  unfold squareCost
  push_cast
  rw [Nat.cast_natAbs, Int.cast_abs, mul_comm (q.den : ℝ)]
  apply mul_le_mul_of_nonneg_right _ hd
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg (show 0 ≤ Real.sqrt 2 * q.den by positivity)]
  gcongr

theorem power_nonzero (q : ℚ) : powerGap q ≠ 0 := by
  intro he
  have h : (3 : ℕ) ^ q.den = 2 ^ q.num.toNat := by
    exact_mod_cast sub_eq_zero.mp he
  have h₃ : 3 ∣ 2 ^ q.num.toNat := h ▸ dvd_pow_self 3 q.den_ne_zero
  exact (by decide : ¬ 3 ∣ (2 : ℕ)) (Nat.prime_three.dvd_of_dvd_pow h₃)

theorem exp_diff_le (u v : ℝ) :
    |Real.exp u - Real.exp v| ≤ (Real.exp u + Real.exp v) * |u - v| := by
  have aux (x y : ℝ) : Real.exp x - Real.exp y ≤ Real.exp x * |x - y| := by
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (y-x)) (Real.exp_pos x).le
    rw [← Real.exp_add, sub_add_cancel] at h
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_abs_self _) (Real.exp_pos x).le)
    linarith
  rw [abs_sub_le_iff]
  constructor
  · exact (aux u v).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (Real.exp_pos v).le) (abs_nonneg _))
  · rw [abs_sub_comm u v]
    exact (aux v u).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (Real.exp_pos u).le) (abs_nonneg _))

theorem power_step (q : ℚ) (h : Near (Real.logb 2 3) q (bits (powerCost q))) :
    powerGap q = 0 := by
  have hp := precision_bound h
  have hd : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hu : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  by_cases hq : 0 ≤ q.num
  · have hm : (q.num.toNat : ℝ) = (q : ℝ) * q.den := by
      rw [← num_eq]; exact_mod_cast Int.toNat_of_nonneg hq
    have he : (q.den : ℝ) * Real.log 3 - q.num.toNat * Real.log 2 =
        Real.log 2 * (q.den * (Real.logb 2 3 - q)) := by
      rw [hm, Real.logb]
      field_simp
    have hlip := exp_diff_le ((q.den : ℝ) * Real.log 3) (q.num.toNat * Real.log 2)
    rw [Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ) < 3),
      Real.exp_log (by norm_num : (0:ℝ) < 2), he, abs_mul, abs_of_pos hl,
      abs_mul, abs_of_pos hd] at hlip
    apply integer_zero
    unfold powerGap
    push_cast
    refine lt_of_le_of_lt hlip (lt_of_le_of_lt ?_ hp)
    unfold powerCost
    push_cast
    calc
      _ ≤ ((3:ℝ) ^ q.den + 2 ^ q.num.toNat) *
          (q.den * |Real.logb 2 3 - (q:ℝ)|) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_of_le_one_left (by positivity) hu
      _ = _ := by ring
  · have hq' : (q : ℝ) < 0 := by
      rw [Rat.cast_def]
      exact div_neg_of_neg_of_pos (by exact_mod_cast lt_of_not_ge hq) hd
    have h₁ : 1 ≤ Real.logb 2 3 := by
      rw [Real.logb, le_div_iff₀ hl, one_mul]
      exact Real.log_le_log (by norm_num) (by norm_num)
    have h₂ : (1:ℝ) ≤ powerCost q := by
      have : 0 < powerCost q := by unfold powerCost; have := q.den_pos; positivity
      exact_mod_cast this
    have h₃ : 1 ≤ |Real.logb 2 3 - (q:ℝ)| :=
      (show 1 ≤ Real.logb 2 3 - (q:ℝ) by linarith).trans (le_abs_self _)
    exact (hp.not_ge (one_le_mul_of_one_le_of_one_le h₂ h₃)).elim

theorem forms (p : ℤ[X]) (hp : p ≠ 0) :
    ∃ (s d : ℕ) (a : ℤ) (v : Fin d → ℤ), a ≠ 0 ∧ p = form s a v := by
  obtain ⟨q, e, h⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp 0
  simp only [C_0, sub_zero, X_dvd_iff] at e h
  refine ⟨rootMultiplicity 0 p, q.natDegree, q.coeff 0, fun i => q.coeff (i.val+1), h, ?_⟩
  refine e.trans ?_
  unfold form
  apply congrArg (fun r : ℤ[X] => X ^ rootMultiplicity 0 p * r)
  have hq := q.as_sum_range_C_mul_X_pow
  rw [Finset.sum_range_succ', pow_zero, mul_one, add_comm] at hq
  rw [← Fin.sum_univ_eq_sum_range (fun i => C (q.coeff (i+1)) * X ^ (i+1))] at hq
  exact hq

/-! 辅助多项式的根为 1 到 d。将复数估计转为实数估计的思路参考
https://github.com/Kuberwastaken/pi-plus-e/blob/main/research/claude/lean/Transcendence/Hermite.lean
这里保留严格误差界，使后续有理数证书检查可以在有限阶截断时成功。 -/

theorem simultaneous (d B : ℕ) :
    ∃ (p : ℕ) (n : ℤ) (g : Fin d → ℤ), B < p ∧ p.Prime ∧ ¬ (p : ℤ) ∣ n ∧
      ∀ i : Fin d,
        |(n : ℝ) * Real.exp 1 ^ (i.val + 1) - (p : ℝ) * (g i : ℝ)| * (B : ℝ) < 1 := by
  let f : ℤ[X] := ∏ i : Fin d, (X - C ((i.val + 1 : ℕ) : ℤ))
  have hf : f.eval 0 ≠ 0 := by
    unfold f
    rw [eval_prod, Finset.prod_ne_zero_iff]
    intro i _
    simp only [eval_sub, eval_X, eval_C]
    omega
  obtain ⟨c, bound⟩ := LindemannWeierstrass.exp_polynomial_approx f hf
  have hlim := (FloorSemiring.tendsto_pow_div_factorial_atTop |c|).const_mul
    (|c| * (B : ℝ))
  rw [mul_zero] at hlim
  obtain ⟨m, hm⟩ := eventually_atTop.1 (hlim.eventually_lt_const one_pos)
  obtain ⟨p, hsize, hprime⟩ := Nat.exists_infinite_primes
    (m + (f.eval 0).natAbs + B + 1)
  obtain ⟨n, hn, G, _, hG⟩ := bound p (by omega) hprime
  refine ⟨p, n, fun i => G.eval ((i.val + 1 : ℕ) : ℤ), by omega, hprime, hn, ?_⟩
  intro i
  let k := i.val + 1
  have hr : (k : ℂ) ∈ f.aroots ℂ := by
    rw [mem_aroots]
    refine ⟨fun h => hf (by rw [h, eval_zero]), ?_⟩
    unfold f
    rw [map_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [k]
  have h := hG hr
  have hx : Complex.exp (k : ℂ) = ((Real.exp 1 ^ k : ℝ) : ℂ) := by
    rw [Real.exp_one_pow, Complex.ofReal_exp, Complex.ofReal_natCast]
  have hy : aeval (k : ℂ) G = ((G.eval (k : ℤ) : ℤ) : ℂ) := by
    simpa using aeval_algebraMap_apply ℂ (k : ℤ) G
  rw [hx, hy, zsmul_eq_mul, nsmul_eq_mul] at h
  have hc : (n : ℂ) * ((Real.exp 1 ^ k : ℝ) : ℂ) - (p : ℂ) * ((G.eval (k : ℤ) : ℤ) : ℂ) =
      (((n : ℝ) * Real.exp 1 ^ k - (p : ℝ) * ((G.eval (k : ℤ) : ℤ) : ℝ) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hc, Complex.norm_real, Real.norm_eq_abs] at h
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg B)) ?_
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (le_abs_self _) (by positivity)) (Nat.cast_nonneg B)) ?_
  rw [abs_pow, show |c| ^ p = |c| ^ (p-1) * |c| by
    rw [← pow_succ, Nat.sub_add_cancel hprime.pos]]
  convert hm (p-1) (by omega) using 1
  ring

theorem taylor_error (k t : ℕ) (h : 2 * k ≤ t) :
    |Real.exp 1 ^ k - (taylor k t : ℝ)| ≤ (tailBound k t : ℝ) := by
  have hl : ‖(k : ℂ)‖ / (t.succ : ℝ) ≤ 1 / 2 := by
    rw [Complex.norm_natCast, div_le_div_iff₀ (by positivity) (by norm_num), one_mul, mul_comm]
    exact_mod_cast h.trans (Nat.le_succ _)
  have hb := Complex.exp_bound' hl
  have he : Complex.exp (k : ℂ) - ∑ i ∈ Finset.range t, (k : ℂ) ^ i / i.factorial =
      ((Real.exp 1 ^ k - (taylor k t : ℝ) : ℝ) : ℂ) := by
    rw [Real.exp_one_pow]
    unfold taylor
    push_cast
    simp
  rw [he, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast] at hb
  unfold tailBound
  push_cast
  exact hb

theorem check_real {d B : ℕ} {n : ℤ} {p : ℕ} {g : Fin d → ℤ} {t : ℕ} :
    accepts d B (n,p,g,t) = true ↔
     B < p ∧ p.Prime ∧ ¬ (p : ℤ) ∣ n ∧ 2 * d ≤ t ∧
      ∀ i : Fin d, (|(n : ℝ) * (taylor (i.val + 1) t : ℝ) - (p : ℝ) * (g i : ℝ)| +
        |(n : ℝ)| * (tailBound (i.val + 1) t : ℝ)) * (B : ℝ) < 1 := by
  simp only [accepts, decide_eq_true_eq]
  norm_cast

theorem residual (n r : ℝ) (k t : ℕ) (h : 2 * k ≤ t) :
    |n * Real.exp 1 ^ k - r| ≤ |n * (taylor k t : ℝ) - r| + |n| * (tailBound k t : ℝ) ∧
    |n * (taylor k t : ℝ) - r| + |n| * (tailBound k t : ℝ) ≤
      |n * Real.exp 1 ^ k - r| + 2 * |n| * (tailBound k t : ℝ) := by
  have hi := abs_sub_abs_le_abs_sub (n * Real.exp 1 ^ k - r) (n * (taylor k t : ℝ) - r)
  rw [sub_sub_sub_cancel_right, ← mul_sub, abs_mul] at hi
  have hj := abs_sub_abs_le_abs_sub (n * (taylor k t : ℝ) - r) (n * Real.exp 1 ^ k - r)
  rw [sub_sub_sub_cancel_right, ← mul_sub, abs_mul, abs_sub_comm (taylor k t : ℝ)] at hj
  have h' := mul_le_mul_of_nonneg_left (taylor_error k t h) (abs_nonneg n)
  constructor <;> linarith

theorem terminates (d B : ℕ) : ∃ w, accepts d B w = true := by
  obtain ⟨p,n,g,hp,prime,hn,h⟩ := simultaneous d B
  have ev : ∀ᶠ t : ℕ in atTop, ∀ i : Fin d,
      (|(n : ℝ) * Real.exp 1 ^ (i.val + 1) - (p : ℝ) * (g i : ℝ)| +
        2 * |(n : ℝ)| * (tailBound (i.val + 1) t : ℝ)) * (B : ℝ) < 1 := by
    apply eventually_all.mpr
    intro i
    have ht : Tendsto (fun t : ℕ => (tailBound (i.val + 1) t : ℝ)) atTop (𝓝 0) := by
      unfold tailBound
      push_cast
      simpa using (FloorSemiring.tendsto_pow_div_factorial_atTop ((i.val : ℝ) + 1)).mul_const 2
    have hi := (((ht.const_mul (2 * |(n:ℝ)|)).const_add
      (|(n : ℝ) * Real.exp 1 ^ (i.val + 1) - (p : ℝ) * (g i : ℝ)|)).mul_const (B : ℝ))
    rw [mul_zero, add_zero] at hi
    exact hi.eventually_lt_const (h i)
  obtain ⟨t, ht, he⟩ := ((eventually_ge_atTop (2*d)).and ev).exists
  refine ⟨(n,p,g,t), check_real.mpr ⟨hp, prime, hn, ht, ?_⟩⟩
  intro i
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (residual n ((p:ℝ) * g i) (i.val + 1) t (by omega)).2 (Nat.cast_nonneg B)) (he i)

theorem obstruction_ne {d : ℕ} {a : ℤ} {v : Fin d → ℤ} {w : Ticket d} (ha : a ≠ 0)
    (h : accepts d (budget a v) w = true) : obstruction a v w ≠ 0 := by
  rcases w with ⟨n,p,g,t⟩
  obtain ⟨hp, prime, hn, _, _⟩ := check_real.mp h
  intro he
  simp only [obstruction] at he
  have hd : (p : ℤ) ∣ n * a := by
    rw [eq_neg_of_add_eq_zero_left he]
    exact dvd_neg.mpr (dvd_mul_right _ _)
  have ha' := (Int.Prime.dvd_mul' prime hd).resolve_left hn
  have hl := Nat.le_of_dvd (Int.natAbs_pos.mpr ha) (Int.natCast_dvd.mp ha')
  unfold budget at hp
  omega

noncomputable def value {d : ℕ} (a : ℤ) (v : Fin d → ℤ) : ℝ :=
  a + ∑ i, (v i : ℝ) * Real.exp 1 ^ (i.val + 1)

theorem obstruction_error {d : ℕ} {a : ℤ} {v : Fin d → ℤ} {w : Ticket d}
    (h : accepts d (budget a v) w = true) :
    2 * |(w.1 : ℝ) * value a v - (obstruction a v w : ℝ)| < 1 := by
  rcases w with ⟨n,p,g,t⟩
  obtain ⟨_, _, _, ht, hgood⟩ := check_real.mp h
  let err (i : Fin d) := (n : ℝ) * Real.exp 1 ^ (i.val+1) - (p : ℝ) * (g i : ℝ)
  let B := budget a v
  have hi (i : Fin d) : |err i| * (B : ℝ) < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (residual n ((p:ℝ) * g i) (i.val+1) t (by omega)).1 (Nat.cast_nonneg B)) (hgood i)
  have eq : (n : ℝ) * value a v - (obstruction a v (n,p,g,t) : ℝ) =
      ∑ i, (v i : ℝ) * err i := by
    simp only [value, obstruction]
    push_cast
    rw [mul_add, add_sub_add_left_eq_sub, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold err
    ring
  change 2 * |(n : ℝ) * value a v - (obstruction a v (n,p,g,t) : ℝ)| < 1
  rw [eq]
  have hs : |∑ i, (v i : ℝ) * err i| * (B : ℝ) ≤ ∑ i, |(v i : ℝ)| := by
    refine le_trans (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _)
      (Nat.cast_nonneg B)) ?_
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    rw [abs_mul, mul_assoc]
    exact mul_le_of_le_one_right (abs_nonneg _) (hi i).le
  have hb : 2 * (∑ i, |(v i : ℝ)|) < (B : ℝ) := by
    unfold B budget
    push_cast
    simp only [Nat.cast_natAbs, Int.cast_abs]
    linarith [abs_nonneg (a : ℝ)]
  have hB : 0 < (B : ℝ) := by
    unfold B budget
    positivity
  apply lt_of_mul_lt_mul_right _ hB.le
  rw [one_mul, mul_assoc]
  linarith only [hs, hb]

theorem form_eval {d : ℕ} (s : ℕ) (a : ℤ) (v : Fin d → ℤ) :
    aeval (Real.exp 1) (form s a v) = Real.exp 1 ^ s * value a v := by
  simp [form, value, map_sum]

theorem e_step {d : ℕ} (s : ℕ) {a : ℤ} {v : Fin d → ℤ} {w : Ticket d}
    (h : accepts d (budget a v) w = true)
    (hclose : Near (aeval (Real.exp 1) (form s a v)) 0 (bits (2 * w.1.natAbs))) :
    obstruction a v w = 0 := by
  have hc := precision_bound hclose
  rw [form_eval, sub_zero, abs_mul, abs_of_pos (pow_pos (Real.exp_pos _) _)] at hc
  push_cast at hc
  rw [Nat.cast_natAbs, Int.cast_abs] at hc
  have hone : 1 ≤ Real.exp 1 ^ s := one_le_pow₀ (Real.one_le_exp (by norm_num))
  have hsmall : 2 * |(w.1 : ℝ) * value a v| < 1 := by
    rw [abs_mul, ← mul_assoc]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left (abs_nonneg _) hone) (by positivity)) hc
  have herr := obstruction_error h
  apply integer_zero
  have ht := abs_sub_le (obstruction a v w : ℝ) ((w.1 : ℝ) * value a v) 0
  rw [sub_zero, sub_zero, abs_sub_comm] at ht
  linarith only [ht, herr, hsmall]

/-! 具体构造满足 Locates 的程序。两个二分过程只需比较有理数或整数。 -/

theorem bisect_bound (below : ℚ → Bool) (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 2)
    (cut : ∀ v : ℚ, 0 ≤ (v : ℝ) → (below v = true ↔ (v : ℝ) < x)) (i : ℕ) :
    1 / (2 : ℝ) ^ i ≤ (bisect below i : ℝ) ∧
    |x - (bisect below i : ℝ)| ≤ 1 / (2 : ℝ) ^ i := by
  induction i with
  | zero =>
    simp only [bisect, Rat.cast_one, pow_zero, div_one, le_refl, true_and, abs_le]
    constructor <;> linarith
  | succ i ih =>
    have h := abs_le.mp ih.2
    have hh : 1 / (2 : ℝ) ^ i = 2 * (1 / (2 : ℝ) ^ (i+1)) := by rw [pow_succ]; ring
    have hv : 0 ≤ (bisect below i : ℝ) := le_trans (by positivity) ih.1
    have ht := cut _ hv
    rw [bisect]
    split
    · next he =>
      have := ht.mp he
      push_cast
      rw [abs_le]
      have hp : 0 < 1 / (2:ℝ) ^ (i+1) := by positivity
      constructor
      · linarith
      · constructor <;> linarith
    · next he =>
      have := le_of_not_gt (mt ht.mpr he)
      push_cast
      rw [abs_le]
      constructor
      · linarith [ih.1]
      · constructor <;> linarith

theorem bisect_name (below : ℚ → Bool) (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 2)
    (cut : ∀ v : ℚ, 0 ≤ (v : ℝ) → (below v = true ↔ (v : ℝ) < x)) (q : ℚ) :
    Name x q (fun i => bisect below (i+2) - q) := by
  intro i
  rw [Rat.cast_sub, sub_sub_sub_cancel_right]
  refine (bisect_bound below x hx hx' cut (i+2)).2.trans ?_
  rw [pow_add, mul_comm, show (2:ℝ)^2 = 4 by norm_num]

theorem square_name (q : ℚ) : Name (Real.sqrt 2) q (squareName q) := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hp := Real.sqrt_nonneg 2
  apply bisect_name (fun v => decide (v ^ 2 < 2)) _ hp (by nlinarith)
  intro v hv
  rw [decide_eq_true_eq, ← sq_lt_sq₀ hv hp, h]
  norm_cast

theorem power_name (q : ℚ) : Name (Real.logb 2 3) q (powerName q) := by
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hx : 0 ≤ Real.logb 2 3 := div_nonneg (Real.log_pos (by norm_num : (1:ℝ) < 3)).le hl.le
  have hx' : Real.logb 2 3 ≤ 2 := by
    have h := Real.log_le_log (by norm_num : (0:ℝ) < 3) (by norm_num : (3:ℝ) ≤ 2 ^ (2:ℕ))
    rw [Real.log_pow] at h
    rw [Real.logb, div_le_iff₀ hl]
    norm_num at h
    exact h
  apply bisect_name (fun v => decide ((2:ℕ) ^ v.num.toNat < 3 ^ v.den)) _ hx hx'
  intro v hv
  have hd : (0:ℝ) < v.den := by exact_mod_cast v.den_pos
  have hn : 0 ≤ (v.num : ℝ) := by rw [num_eq]; positivity
  have hm : (v : ℝ) * v.den = v.num.toNat := by
    rw [← num_eq]
    exact_mod_cast (Int.toNat_of_nonneg (show 0 ≤ v.num by exact_mod_cast hn)).symm
  rw [decide_eq_true_eq, Real.logb, lt_div_iff₀ hl, ← mul_lt_mul_iff_right₀ hd,
    ← mul_assoc, mul_comm (v.den : ℝ) (v : ℝ), hm, ← Real.exp_lt_exp,
    Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ) < 2),
    Real.exp_log (by norm_num : (0:ℝ) < 3)]
  norm_cast

theorem tail_zero (k : ℕ) : Tendsto (fun t : ℕ => (tailBound k t : ℝ)) atTop (𝓝 0) := by
  unfold tailBound
  push_cast
  simpa using (FloorSemiring.tendsto_pow_div_factorial_atTop (k : ℝ)).mul_const 2

theorem ready (s : ℕ) {d : ℕ} (a : ℤ) (v : Fin d → ℤ) : Ready s a v := by
  intro j
  have lim : Tendsto (fun t => (errorSum s a v t : ℝ)) atTop (𝓝 0) := by
    have hs := tendsto_finsetSum (Finset.univ : Finset (Fin d)) (fun i _ =>
      (tail_zero (s + (i.val+1))).const_mul |(v i : ℝ)|)
    have h := ((tail_zero s).const_mul |(a : ℝ)|).add hs
    simp only [mul_zero, Finset.sum_const_zero, add_zero] at h
    unfold errorSum
    push_cast
    exact h
  obtain ⟨t, ht, hlt⟩ := ((eventually_ge_atTop (2 * (s + d))).and
    (lim.eventually_lt_const (show (0:ℝ) < 1 / (4 * 2 ^ j) by positivity))).exists
  refine ⟨t, ht, ?_⟩
  rw [← Rat.cast_lt (K := ℝ)]
  push_cast
  exact hlt

theorem exp_name (s : ℕ) {d : ℕ} (a : ℤ) (v : Fin d → ℤ) (h : Ready s a v) :
    Name (aeval (Real.exp 1) (form s a v)) 0 (expName s a v h) := by
  intro j
  let t := Nat.find (h j)
  have ht : 2 * (s+d) ≤ t := (Nat.find_spec (h j)).1
  have hbound : (errorSum s a v t : ℝ) < 1 / (4 * (2:ℝ)^j) := by
    have hx := (Nat.find_spec (h j)).2
    rw [← Rat.cast_lt (K := ℝ)] at hx
    push_cast at hx
    exact hx
  have eq : aeval (Real.exp 1) (form s a v) =
      (a : ℝ) * Real.exp 1 ^ s + ∑ i, (v i : ℝ) * Real.exp 1 ^ (s + (i.val+1)) := by
    rw [form_eval, value, mul_add, mul_comm _ (a:ℝ), Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_add]
    ring
  refine le_trans ?_ hbound.le
  rw [eq, sub_zero]
  simp only [expName, errorSum]
  push_cast
  rw [add_sub_add_comm, ← Finset.sum_sub_distrib]
  have term (b : ℤ) (k : ℕ) (hk : 2*k ≤ t) :
      |(b:ℝ) * Real.exp 1 ^ k - (b:ℝ) * (taylor k t : ℝ)| ≤
        |(b:ℝ)| * (tailBound k t : ℝ) := by
    rw [← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_left (taylor_error k t hk) (abs_nonneg _)
  refine (abs_add_le _ _).trans (add_le_add (term a s (by omega)) ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  exact term (v i) (s + (i.val+1)) (by omega)

/-! 三个可执行入口都返回查询轨迹和布尔值。true 表示左侧较小。
expRun 的系数输入表示 X^s 乘以常数项非零的多项式，证书搜索只使用有理数和整数运算。 -/

def sqrtRun (q : ℚ) : List ℕ × Bool :=
  (fromInteger (ψ := Near (Real.sqrt 2) q) (square_nonzero q) (square_step q)).run
    (probe (squareName q)) (located _ (square_name q)).1

def logRun (q : ℚ) : List ℕ × Bool :=
  (fromInteger (ψ := Near (Real.logb 2 3) q) (power_nonzero q) (power_step q)).run
    (probe (powerName q)) (located _ (power_name q)).1

def expRun (s : ℕ) {d : ℕ} (a : ℤ) (v : Fin d → ℤ) (ha : a ≠ 0) : List ℕ × Bool :=
  let h := terminates d (budget a v)
  have hw : accepts d (budget a v) (search d (budget a v) h) = true := Encodable.choose_spec h
  (fromInteger (ψ := Near (aeval (Real.exp 1) (form s a v)) 0)
    (obstruction_ne ha hw) (e_step s hw)).run (probe (expName s a v (ready s a v)))
    (located _ (exp_name s a v (ready s a v))).1

theorem exp_extract (s d : ℕ) (a : ℤ) (v : Fin d → ℤ) (ha : a ≠ 0) :
    ∃ h : ∃ w, accepts d (budget a v) w = true,
      let w := search d (budget a v) h
      accepts d (budget a v) w = true ∧
      Extract (aeval (Real.exp 1) (form s a v)) 0 (obstruction a v w)
        (bits (2 * w.1.natAbs)) := by
  have h := terminates d (budget a v)
  have hw : accepts d (budget a v) (search d (budget a v) h) = true := Encodable.choose_spec h
  exact ⟨h, hw, extract_of_step _ _ _ _ (obstruction_ne ha hw) (e_step s hw)⟩

end OMA.S_mo_463756_c2

open OMA.S_mo_463756_c2

theorem OMA.solution : type_of% @OMA.S_mo_463756_c2.main := by
  refine ⟨fun _ r => ⟨refutes r, throws r⟩, ?_, ?_, ?_, forms, ?_, ?_⟩
  · intro x y
    refine ⟨representation x y, ?_, hasName x y, located⟩
    intro h
    obtain ⟨r⟩ := (representation x y).mp h
    exact analytic r
  · intro q
    exact ⟨square_name q, extract_of_step _ _ _ _ (square_nonzero q) (square_step q)⟩
  · intro q
    exact ⟨power_name q, extract_of_step _ _ _ _ (power_nonzero q) (power_step q)⟩
  · intro s d a v ha
    exact ⟨⟨ready s a v, exp_name s a v _⟩, exp_extract s d a v ha⟩
  · intro p hp
    obtain ⟨s,d,a,v,ha,rfl⟩ := forms p hp
    obtain ⟨_, _, _, _, _, sign, _⟩ := exp_extract s d a v ha
    exact sign
