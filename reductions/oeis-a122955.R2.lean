import OMAStatements.S_oeis_a122955

/-!
# A lag criterion for A122955

Source: https://oeis.org/A122955
-- Credit: @winsid96
-- Credit: @para1lel (length estimates from PR #257636)

Use relatively dense return times for the length increments. On the
digit-sum side it suffices to control unweighted correlations from above
on arbitrarily long intervals of lags. The pair estimate remains open.
-/

namespace OMA.R_oeis_a122955_R2

open Filter Topology Finset
open OMA.S_oeis_a122955 (IsTerm termCount)

section

lemma small_tail (C ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, C ≤ ε*N := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (C/ε))] with N h
  exact (div_le_iff₀' hε).mp h

/-- Dropping a fixed prefix costs two short boundary sums. -/
lemma boundary (f : ℕ → ℝ) (hf : ∀ k, |f k| ≤ 1) (h N : ℕ) :
    |(∑ k ∈ range N, f (h+k)) - ∑ k ∈ range N, f k| ≤ 2*(h:ℝ) := by
  have hsum (g : ℕ → ℝ) (hg : ∀ k, |g k| ≤ 1) :
      |∑ k ∈ range h, g k| ≤ (h:ℝ) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    simpa using (sum_le_sum (s:=range h) (fun k _ => hg k))
  have ht : (∑ k ∈ range N, f (h+k)) - ∑ k ∈ range N, f k =
      (∑ k ∈ range h, f (N+k)) - ∑ k ∈ range h, f k := by
    have := congrArg (fun t => ∑ k ∈ range t, f k) (add_comm h N)
    rw [sum_range_add,sum_range_add] at this
    linarith
  rw [ht]
  apply (abs_sub _ _).trans
  rw [two_mul]
  exact add_le_add (hsum (fun k => f (N+k)) (fun k => hf _)) (hsum f hf)

lemma pair_bound (w v : ℕ → ℝ) (hw : ∀ k, |w k| ≤ 1) (hv : ∀ k, |v k| ≤ 1)
    (h k : ℕ) : |w k * v (h+k)| ≤ 1 := by
  rw [abs_mul]
  simpa using mul_le_mul (hw k) (hv (h+k)) (abs_nonneg _) zero_le_one

lemma moved_weight (w v : ℕ → ℝ) (hw : ∀ k, |w k| ≤ 1) (hv : ∀ k, |v k| ≤ 1)
    (ε : ℝ) (hε : 0 < ε) (h : ℕ)
    (wh : ∀ᶠ N : ℕ in atTop, (∑ k ∈ range N, |w (h+k)-w k|) ≤ ε/2*N) :
    ∀ᶠ N : ℕ in atTop,
      |(∑ k ∈ range N, w k*v k) - ∑ k ∈ range N, w k*v (h+k)| ≤ ε*N := by
  filter_upwards [wh,small_tail (2*h) (ε/2) (by positivity)] with N h₁ h₂
  have b := boundary (fun k => w k*v k) (by simpa using pair_bound w v hw hv 0) h N
  have s : |(∑ k ∈ range N, w (h+k)*v (h+k)) - ∑ k ∈ range N, w k*v (h+k)| ≤ ε/2*N := by
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ h₁)
    apply sum_le_sum
    intro k _
    rw [← sub_mul,abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hv _)
  rw [abs_sub_comm] at b
  exact (abs_sub_le _ _ _).trans ((add_le_add (b.trans h₂) s).trans (by linarith))

lemma moved_pair (v : ℕ → ℝ) (hv : ∀ k, |v k| ≤ 1)
    (η : ℝ) (hp : 0 < η) (t h : ℕ) (ht : h ≤ t)
    (he : ∀ᶠ N : ℕ in atTop, (∑ k ∈ range N, v k*v (t-h+k)) ≤ η/2*N) :
    ∀ᶠ N : ℕ in atTop, (∑ k ∈ range N, v (h+k)*v (t+k)) ≤ η*N := by
  filter_upwards [he,small_tail (2*h) (η/2) (by positivity)] with N h₁ h₂
  have b := boundary (fun k => v k*v (t-h+k)) (pair_bound v v hv hv (t-h)) h N
  simp only [← Nat.add_assoc,Nat.sub_add_cancel ht] at b
  linarith [(le_abs_self _).trans b]
/-- Add one translate at a time. The last clause records how big a
lag interval must be to control all cross terms with a future translate. -/
lemma sparse (w v : ℕ → ℝ) (hw : ∀ k, |w k| ≤ 1) (hv : ∀ k, |v k| ≤ 1)
    (recurs : ∀ δ : ℝ, 0 < δ → ∃ L : ℕ, ∀ H : ℕ, ∃ h : ℕ, H ≤ h ∧ h ≤ H+L ∧
      ∀ᶠ N : ℕ in atTop, (∑ k ∈ range N, |w (h+k)-w k|) ≤ δ*N)
    (quiet : ∀ δ : ℝ, 0 < δ → ∀ B : ℕ, ∃ A : ℕ, ∀ d : ℕ, A ≤ d → d ≤ A+B →
      ∀ᶠ N : ℕ in atTop, (∑ k ∈ range N, v k*v (d+k)) ≤ δ*N)
    (ε : ℝ) (hε : 0 < ε) (m : ℕ) :
    ∃ (F : ℕ → ℝ) (R : ℕ),
      (∀ᶠ N : ℕ in atTop, (∑ k ∈ range N, (F k)^2) ≤ 3*(m:ℝ)*N) ∧
      (∀ᶠ N : ℕ in atTop,
        |(m:ℝ)*(∑ k ∈ range N, w k*v k) - ∑ k ∈ range N, w k*F k| ≤ m*ε*N) ∧
      ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℕ, R ≤ t →
        (∀ d : ℕ, t-R ≤ d → d ≤ t →
          ∀ᶠ N : ℕ in atTop, (∑ k ∈ range N, v k*v (d+k)) ≤ δ*N) →
        ∀ᶠ N : ℕ in atTop, (∑ k ∈ range N, F k*v (t+k)) ≤ η*N := by
  induction m with
  | zero =>
    refine ⟨fun _ => 0,0,?_,?_,?_⟩
    · exact Eventually.of_forall fun N => by simp
    · exact Eventually.of_forall fun N => by simp
    · intro η hη
      exact ⟨1,one_pos,fun _ _ _ => Eventually.of_forall fun N => by
        simp only [zero_mul,sum_const_zero]; positivity⟩
  | succ m ih =>
    obtain ⟨F,R,en,err,room⟩ := ih
    obtain ⟨δ,hδ,ctrl⟩ := room 1 one_pos
    obtain ⟨L,hL⟩ := recurs (ε/2) (by positivity)
    obtain ⟨A,hA⟩ := quiet δ hδ (R+L)
    obtain ⟨h,hl,hu,hw'⟩ := hL (A+R)
    have cross := ctrl h (by omega) (fun d hd hd' => hA d (by omega) (by omega))
    refine ⟨fun k => F k + v (h+k),h,?_,?_,?_⟩
    · filter_upwards [en,cross] with N h₁ h₂
      have sq : (∑ k ∈ range N, v (h+k)^2) ≤ (N:ℝ) := by
        have aux (k : ℕ) : v (h+k)^2 ≤ 1 := by
          simpa [pow_two] using pair_bound v v hv hv 0 (h+k)
        simpa using sum_le_sum (s:=range N) fun k _ => aux k
      simp only [add_sq, sum_add_distrib,mul_assoc,← mul_sum,Nat.cast_succ]
      linarith
    · filter_upwards [err,moved_weight w v hw hv ε hε h hw'] with N h₁ h₂
      simp only [mul_add,sum_add_distrib,Nat.cast_succ]
      rw [abs_le] at h₁ h₂ ⊢
      constructor <;> linarith
    · intro η hη
      obtain ⟨a,ha,hc⟩ := room (η/2) (by positivity)
      refine ⟨min a (η/4),by positivity,?_⟩
      intro t ht good
      have hF := hc t (by omega) fun d hd hu' =>
        (good d (by omega) hu').mono fun N hn =>
          hn.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg N))
      have hV := moved_pair v hv (η/2) (by positivity) t h ht
        ((good (t-h) le_rfl (by omega)).mono fun N hn =>
          hn.trans (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (by linarith)) (Nat.cast_nonneg N)))
      filter_upwards [hF,hV] with N h₁ h₂
      simp only [add_mul,sum_add_distrib]
      linarith

lemma cancellation (w v : ℕ → ℝ) (hw : ∀ k, |w k| ≤ 1) (hv : ∀ k, |v k| ≤ 1)
    (recurs : ∀ δ : ℝ, 0 < δ → ∃ L : ℕ, ∀ H : ℕ, ∃ h : ℕ, H ≤ h ∧ h ≤ H+L ∧
      ∀ᶠ N : ℕ in atTop, (∑ k ∈ range N, |w (h+k)-w k|) ≤ δ*N)
    (quiet : ∀ δ : ℝ, 0 < δ → ∀ B : ℕ, ∃ A : ℕ, ∀ d : ℕ, A ≤ d → d ≤ A+B →
      ∀ᶠ N : ℕ in atTop, (∑ k ∈ range N, v k*v (d+k)) ≤ δ*N) :
    Tendsto (fun N : ℕ => (∑ k ∈ range N, w k*v k) / (N:ℝ)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε/3
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨m,hm⟩ := exists_nat_gt (3 / δ^2)
  have hm' : (0:ℝ) < m := lt_trans (by positivity) hm
  obtain ⟨F,R,en,err,_⟩ := sparse w v hw hv recurs quiet δ hδ m
  filter_upwards [en,err,eventually_gt_atTop (0:ℕ)] with N h₁ h₂ hN
  have hn : (0:ℝ) < N := by positivity
  have hsq (k : ℕ) : w k ^ 2 ≤ 1 := by
    simpa [pow_two] using pair_bound w w hw hw 0 k
  have hs : (∑ k ∈ range N, w k^2) ≤ (N:ℝ) := by
    simpa using sum_le_sum (s:=range N) fun k _ => hsq k
  have cs := (sum_mul_sq_le_sq_mul_sq (range N) w F).trans
    (mul_le_mul hs h₁ (by positivity) hn.le)
  have hh : |∑ k ∈ range N, w k*F k| ≤ m*δ*N := by
    have hs' := mul_le_mul_of_nonneg_right ((div_lt_iff₀ (by positivity)).mp hm).le
      (show (0:ℝ) ≤ m*N^2 by positivity)
    have hsq' : (∑ k ∈ range N, w k*F k)^2 ≤ ((m:ℝ)*δ*N)^2 := by
      linarith only [cs,hs']
    exact le_of_sq_le_sq (by rwa [sq_abs]) (by positivity)
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos hn,div_lt_iff₀ hn]
  apply lt_of_mul_lt_mul_left _ hm'.le
  rw [← abs_of_pos hm',← abs_mul,abs_of_pos hm']
  rw [abs_le] at hh h₂
  rw [abs_lt]
  have big : (0:ℝ) < m*ε*N := by positivity
  dsimp only [δ] at hh h₂
  constructor <;> linarith

end

/-- The logarithmic length bounds use the argument of @para1lel
in the R1 submission, PR #257636. -/
lemma length_bounds (N : ℕ) :
    let g := fun k : ℕ => (Nat.digits 10 (5^k)).length
    let α := Real.log 5 / Real.log 10
    (N:ℝ)*α < g N ∧ (g N:ℝ) ≤ N*α+1 := by
  intro g α
  have hb : 1 < (10 : ℕ) := by decide
  have hlog : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have hlow := Nat.lt_base_pow_length_digits (b := 10) (m := 5 ^ N) hb
  have hu := Nat.base_pow_length_digits_le 10 (5 ^ N) hb (by positivity)
  have hl' : (5 : ℝ) ^ N < (10 : ℝ) ^ g N := by exact_mod_cast hlow
  have hu' : (10 : ℝ) ^ g N ≤ 10 * (5 : ℝ) ^ N := by exact_mod_cast hu
  have hl := Real.log_lt_log (by positivity) hl'
  have hu := Real.log_le_log (by positivity) hu'
  rw [Real.log_pow, Real.log_pow] at hl
  rw [Real.log_pow, Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hu
  dsimp [α]
  rw [← mul_div_assoc]
  refine ⟨(div_lt_iff₀ hlog).2 hl, ?_⟩
  rw [← sub_le_iff_le_add, le_div_iff₀ hlog]
  nlinarith only [hu]

lemma length_step (k : ℕ) :
    let g := fun k : ℕ => (Nat.digits 10 (5^k)).length
    g k ≤ g (k+1) ∧ g (k+1) ≤ g k + 1 := by
  intro g
  have hb : 1 < (10 : ℕ) := by decide
  refine ⟨Nat.le_length_digits_le 10 _ _ (Nat.pow_le_pow_right (by decide) (Nat.le_succ k)),?_⟩
  apply (Nat.digits_length_le_iff hb _).2
  have h := Nat.lt_base_pow_length_digits (b := 10) (m := 5 ^ k) hb
  change 5 ^ k < 10 ^ g k at h
  rw [pow_succ, pow_succ]
  exact (Nat.mul_lt_mul_of_pos_right h (by decide : 0 < 5)).trans_le
    (Nat.mul_le_mul_left _ (by decide : 5 ≤ 10))

/-- The item with index k+1 contributes twice its indicator. -/
lemma split_terms (N : ℕ) :
  let g := fun k : ℕ => (Nat.digits 10 (5^k)).length
  let s := fun k : ℕ => (Nat.digits 10 (5^k)).sum
  let w := fun k : ℕ => (g (k+1):ℝ) - g k
  let v := fun k : ℕ => if s (k+1) < s k then (1:ℝ) else -1
  2*(termCount N:ℝ) = ((g N:ℝ)-1) + ∑ k ∈ range N, w k*v k := by
  classical
  intro g s w v
  have he : (g N:ℝ)-1 = ∑ k ∈ range N, w k := by
    have h0 : g 0 = 1 := by decide
    dsimp only [w]
    rw [sum_range_sub (fun k => (g k:ℝ)),h0,Nat.cast_one]
  unfold termCount
  rw [he, natCast_card_filter, sum_range_succ']
  have hz : ¬IsTerm 0 := by simp [IsTerm]
  rw [if_neg hz, add_zero, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro k _
  have ht : IsTerm (k+1) ↔ g k < g (k+1) ∧ s (k+1) < s k := by
    simp [IsTerm,g,s]
  rw [if_congr ht rfl rfl]
  have hstep : g k ≤ g (k+1) ∧ g (k+1) ≤ g k+1 := length_step k
  by_cases hj : g k < g (k+1)
  · have hw : w k = 1 := by
      dsimp only [w]
      rw [show g (k+1) = g k+1 by omega]
      push_cast
      ring
    by_cases hd : s (k+1) < s k <;> norm_num [hw,v,hj,hd]
  · have hw : w k = 0 := by simp only [w,show g (k+1) = g k by omega,sub_self]
    simp [hw,hj]

/-- The digit-length increments have relatively dense approximate
return times in mean. This concerns only decimal length. -/
def H1 : Prop :=
  let g := fun k : ℕ => (Nat.digits 10 (5^k)).length
  let w := fun k : ℕ => (g (k+1):ℝ) - g k
  ∀ δ : ℝ, 0 < δ → ∃ L : ℕ, ∀ H : ℕ, ∃ h : ℕ, H ≤ h ∧ h ≤ H+L ∧
    ∀ᶠ N : ℕ in atTop, (∑ k ∈ range N, |w (h+k)-w k|) ≤ δ*N

/-- The open input. For arbitrarily long intervals of lags the
unweighted autocorrelations of digit-sum directions have a small upper
bound. Negative correlations need no lower bound. -/
def H2 : Prop :=
  let s := fun k : ℕ => (Nat.digits 10 (5^k)).sum
  let v := fun k : ℕ => if s (k+1) < s k then (1:ℝ) else -1
  ∀ δ : ℝ, 0 < δ → ∀ B : ℕ, ∃ A : ℕ, ∀ d : ℕ, A ≤ d → d ≤ A+B →
    ∀ᶠ N : ℕ in atTop, (∑ k ∈ range N, v k*v (d+k)) ≤ δ*N

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a122955.main := by
  intro h₁ h₂
  let g := fun k : ℕ => (Nat.digits 10 (5^k)).length
  let s := fun k : ℕ => (Nat.digits 10 (5^k)).sum
  let w := fun k : ℕ => (g (k+1):ℝ) - g k
  let v := fun k : ℕ => if s (k+1) < s k then (1:ℝ) else -1
  let α := Real.log 5 / Real.log 10
  have hw (k : ℕ) : |w k| ≤ 1 := by
    have h : g k ≤ g (k+1) ∧ g (k+1) ≤ g k+1 := length_step k
    have hl : (g k:ℝ) ≤ g (k+1) := by exact_mod_cast h.1
    have hr : (g (k+1):ℝ) ≤ g k+1 := by exact_mod_cast h.2
    dsimp only [w]
    rw [abs_le]
    constructor <;> linarith
  have hv (k : ℕ) : |v k| ≤ 1 := by dsimp [v]; split <;> norm_num
  have hh := cancellation w v hw hv h₁ h₂
  have hlow : Tendsto (fun N : ℕ => α - 1 / (N:ℝ)) atTop (𝓝 α) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ))
  have hlen : Tendsto (fun N : ℕ => ((g N:ℝ)-1) / (N:ℝ)) atTop (𝓝 α) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    all_goals
      filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
      have hn : (0:ℝ) < N := by positivity
      have h : (N:ℝ)*α < g N ∧ (g N:ℝ) ≤ N*α+1 := length_bounds N
    · rw [le_div_iff₀ hn, sub_mul, div_mul_cancel₀ _ hn.ne']
      linarith [h.1]
    · rw [div_le_iff₀ hn]
      linarith [h.2]
  have hden : Real.log 5 / Real.log 100 = (α+0)/2 := by
    rw [show (100:ℝ) = 10^2 by norm_num,Real.log_pow]
    dsimp [α]
    ring
  rw [hden]
  refine ((hlen.add hh).div_const (2:ℝ)).congr' (Eventually.of_forall fun N => ?_)
  have ht : 2*(termCount N:ℝ) = ((g N:ℝ)-1) + ∑ k ∈ range N, w k*v k := split_terms N
  dsimp only
  rw [← add_div,← ht]
  ring

end OMA.R_oeis_a122955_R2
