import OMAStatements.S_mo_166285_c2

-- Problem: An apparently simple question (behaviour at infinity of a power series)
-- Upstream: open-math-agents statements/mo-166285-c2.lean (declaration OMA.S_mo_166285_c2.main)
-- Credit: @csp233
-- Source: https://mathoverflow.net/questions/166285 and comment 423697 on answer 167326.
-- A parallel plan with the same delayed damping idea was posted by @vavo.

open Filter Finset
open scoped Topology

namespace Prefix

lemma sparse (R : ℝ) (hR : 0 < R) (m : ℕ) (hm : 0 < m) :
    ∃ a : ℕ → ℝ, (∀ x : ℝ, HasSum (fun k => a k * x ^ k) (Real.exp (-((x / R) ^ m)))) ∧
      a 0 = 1 ∧ (∀ k, 0 < k → k < m → a k = 0) ∧ (∀ k, |a k| * R ^ k ≤ 1) := by
  let a : ℕ → ℝ := fun k => if m ∣ k then
    (-1 : ℝ) ^ (k / m) / (Nat.factorial (k / m) : ℝ) / R ^ k else 0
  refine ⟨a, ?_, by simp [a], ?_, ?_⟩
  · intro x
    have inj : Function.Injective (fun j : ℕ => m * j) :=
      fun _ _ h => Nat.eq_of_mul_eq_mul_left hm h
    refine (inj.hasSum_iff ?_).mp ?_
    · intro k hk
      have nd : ¬ m ∣ k := fun ⟨j,hj⟩ => hk ⟨j,hj.symm⟩
      simp [a, nd]
    · rw [Real.exp_eq_exp_ℝ]
      refine (NormedSpace.expSeries_div_hasSum_exp (-((x / R) ^ m))).congr_fun ?_
      intro j
      simp only [Function.comp_apply, a, dvd_mul_right, if_true, Nat.mul_div_cancel_left _ hm,
        div_pow]
      ring
  · intro k hk hkm
    exact if_neg (fun d => (Nat.not_le.mpr hkm) (Nat.le_of_dvd hk d))
  · intro k
    dsimp only [a]
    split
    · rw [abs_div, abs_div, abs_pow, abs_neg, abs_one, one_pow,
        abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos (pow_pos hR k),
        div_mul_cancel₀ _ (pow_pos hR k).ne']
      exact div_le_self (by norm_num) (by exact_mod_cast Nat.factorial_pos (k / m))
    · simp

lemma small (r δ : ℝ) (hr : 0 < r) (hd : 0 < δ) :
    ∃ R : ℝ, r ≤ R ∧ ∀ m n : ℕ, 0 < m → 0 < n → ∀ x : ℝ, 0 ≤ x →
      |(1 - Real.exp (-((x / R) ^ m))) * Real.exp (-((x / r) ^ n))| ≤ δ := by
  let B := 1 + 1 / δ
  have hb : 1 ≤ B := le_add_of_nonneg_right (by positivity)
  have bp : 0 < B := lt_of_lt_of_le zero_lt_one hb
  have bd : 1 / B ≤ δ := by
    apply (div_le_iff₀ bp).mpr
    dsimp [B]
    rw [mul_add, mul_one, mul_one_div, div_self hd.ne']
    linarith
  have rb : r ≤ r * B := le_mul_of_one_le_right hr.le hb
  have rr : r * B ≤ r * B * B := le_mul_of_one_le_right (by positivity) hb
  refine ⟨r * B * B, rb.trans rr, ?_⟩
  intro m n hm hn x hx
  have u : 0 ≤ (x / (r * B * B)) ^ m := by positivity
  have v : 0 ≤ (x / r) ^ n := by positivity
  have ep : 0 ≤ 1 - Real.exp (-((x / (r * B * B)) ^ m)) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr u))
  rw [abs_of_nonneg (mul_nonneg ep (Real.exp_pos _).le)]
  rcases le_total x (r * B) with h | h
  · refine (mul_le_of_le_one_right ep (Real.exp_le_one_iff.mpr (neg_nonpos.mpr v))).trans ?_
    have ht : x / (r * B * B) ≤ 1 / B := by
      rw [div_le_div_iff₀ (by positivity) bp, one_mul]
      exact mul_le_mul_of_nonneg_right h bp.le
    have hp := pow_le_of_le_one (show 0 ≤ x / (r * B * B) by positivity)
      (ht.trans (div_le_one_of_le₀ hb bp.le)) hm.ne'
    exact (show 1 - Real.exp (-((x / (r * B * B)) ^ m)) ≤ (x / (r * B * B)) ^ m by
      linarith [Real.add_one_le_exp (-((x / (r * B * B)) ^ m))]).trans
        (hp.trans (ht.trans bd))
  · refine (mul_le_of_le_one_left (Real.exp_pos _).le (sub_le_self _ (Real.exp_pos _).le)).trans ?_
    have ht : B ≤ x / r := (le_div_iff₀ hr).mpr (by rwa [mul_comm])
    have hp : x / r ≤ (x / r) ^ n := le_self_pow₀ (hb.trans ht) hn.ne'
    rw [Real.exp_neg, ← one_div]
    apply le_trans _ bd
    exact one_div_le_one_div_of_le bp ((ht.trans hp).trans
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)))

lemma decay (R : ℝ) (hr : 0 < R) (m : ℕ) (hm : 0 < m) :
    Tendsto (fun x : ℝ => Real.exp (-((x / R) ^ m))) atTop (𝓝 0) := by
  exact Real.tendsto_exp_atBot.comp
    (tendsto_neg_atTop_atBot.comp ((tendsto_pow_atTop hm.ne').comp
      (tendsto_id.atTop_div_const hr)))

lemma mulSeries (a b : ℕ → ℝ) (f g : ℝ → ℝ)
    (ha : ∀ x : ℝ, HasSum (fun k => a k * x ^ k) (f x))
    (hb : ∀ x : ℝ, HasSum (fun k => b k * x ^ k) (g x))
    (R : ℝ) (hR : 0 < R) (u v : ℕ)
    (au : ∀ k, k ≤ u → a k = 0)
    (bv : ∀ k, 0 < k → k ≤ v → b k = 0) (b0 : b 0 = 1)
    (aa : ∀ k, |a k| * R ^ k ≤ 1) (bb : ∀ k, |b k| * R ^ k ≤ 1) :
    ∃ c : ℕ → ℝ, (∀ x : ℝ, HasSum (fun k => c k * x ^ k) (f x * g x)) ∧
      (∀ k, k ≤ u → c k = 0) ∧ (∀ k, k ≤ v → c k = a k) ∧
      (∀ k, |c k| * R ^ k ≤ (k : ℝ) + 1) := by
  refine ⟨fun k => ∑ i ∈ range (k + 1), a i * b (k - i), ?_, ?_, ?_, ?_⟩
  · intro x
    have h := hasSum_sum_range_mul_of_summable_norm
      (ha x).summable.norm (hb x).summable.norm
    rw [(ha x).tsum_eq, (hb x).tsum_eq] at h
    refine h.congr_fun ?_
    intro k
    symm
    simp only [Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro i hi
    have hle : i ≤ k := Nat.le_of_lt_succ (mem_range.mp hi)
    calc
      a i * x ^ i * (b (k - i) * x ^ (k - i)) =
          a i * b (k - i) * (x ^ i * x ^ (k - i)) := by ring
      _ = a i * b (k - i) * x ^ k := by rw [← pow_add, Nat.add_sub_of_le hle]
  · intro k hk
    refine Finset.sum_eq_zero ?_
    intro i hi
    rw [au i ((Nat.le_of_lt_succ (mem_range.mp hi)).trans hk), zero_mul]
  · intro k hk
    change (∑ i ∈ range (k + 1), a i * b (k - i)) = a k
    rw [Finset.sum_eq_single k]
    · rw [Nat.sub_self, b0, mul_one]
    · intro i hi hne
      have hle := mem_range.mp hi
      rw [bv (k - i) (by omega) (by omega), mul_zero]
    · simp
  · intro k
    calc
      |∑ i ∈ range (k + 1), a i * b (k - i)| * R ^ k ≤
          (∑ i ∈ range (k + 1), |a i * b (k - i)|) * R ^ k :=
        mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (pow_nonneg hR.le _)
      _ ≤ ∑ _i ∈ range (k + 1), (1 : ℝ) := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum ?_
        intro i hi
        have hle : i ≤ k := Nat.le_of_lt_succ (mem_range.mp hi)
        calc
          |a i * b (k - i)| * R ^ k =
              (|a i| * R ^ i) * (|b (k - i)| * R ^ (k - i)) := by
                rw [abs_mul, mul_mul_mul_comm (|a i|) (R ^ i), ← pow_add, Nat.add_sub_of_le hle]
          _ ≤ 1 * 1 := mul_le_mul (aa i) (bb (k-i)) (by positivity) (by norm_num)
          _ = 1 := one_mul _
      _ = (k : ℝ) + 1 := by simp

lemma joint (a : ℕ → ℕ → ℝ)
    (hs : ∀ i : ℕ, ∀ x : ℝ, Summable fun k => a i k * x ^ k)
    (hz : ∀ i k, k ≤ i → a i k = 0)
    (hb : ∀ i k : ℕ, |a i k| * (8 * ((i : ℝ) + 1)) ^ k ≤ (k : ℝ) + 1)
    (x : ℝ) : Summable (Function.uncurry (fun i k => a i k * x ^ k)) := by
  have hg : Summable fun k : ℕ => (1 / 2 : ℝ) ^ k :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  apply Summable.of_norm
  apply (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
  refine ⟨fun i => (hs i x).norm, ?_⟩
  apply Summable.of_norm_bounded_eventually (hg.mul_right (∑' k : ℕ, (1 / 2 : ℝ) ^ k))
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |x|)] with i hi
  change ‖∑' k : ℕ, ‖a i k * x ^ k‖‖ ≤ (1 / 2 : ℝ) ^ i * ∑' k : ℕ, (1 / 2 : ℝ) ^ k
  rw [Real.norm_eq_abs, abs_of_nonneg (tsum_nonneg (fun _ => norm_nonneg _)),
    ← hg.tsum_mul_left]
  refine ((hs i x).norm).tsum_le_tsum (fun k => ?_) (hg.mul_left _)
  by_cases h : k ≤ i
  · simp only [hz i k h, zero_mul, norm_zero]
    positivity
  have hpow : (k : ℝ) + 1 ≤ (2 : ℝ) ^ k := by
    exact_mod_cast (show k + 1 ≤ 2 ^ k from Nat.lt_two_pow_self)
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  calc
    _ ≤ |a i k| * ((8 * ((i : ℝ) + 1)) * (1 / 8)) ^ k :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (by linarith) k) (abs_nonneg _)
    _ = |a i k| * (8 * ((i : ℝ) + 1)) ^ k * (1 / 8) ^ k := by rw [mul_pow, mul_assoc]
    _ ≤ 2 ^ k * (1 / 8 : ℝ) ^ k :=
      mul_le_mul_of_nonneg_right ((hb i k).trans hpow) (by positivity)
    _ = (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k := by rw [← mul_pow, ← mul_pow]; norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_of_not_ge h)) (by positivity)

abbrev Rule := (n : ℕ) → (Fin (n + 1) → ℝ) → ℝ

def Correct (c : Rule) : Prop :=
  ∀ (a : ℕ → ℝ) (L : ℝ), (∀ x : ℝ, Summable fun k => a k * x ^ k) →
    Tendsto (fun x : ℝ => ∑' k, a k * x ^ k) atTop (𝓝 L) →
    Tendsto (fun n => c n (fun k => a k.val)) atTop (𝓝 L)

structure Stage where
  a : ℕ → ℝ
  f : ℝ → ℝ
  cut : ℕ
  hs : ∀ x : ℝ, HasSum (fun k => a k * x ^ k) (f x)
  lim : Tendsto f atTop (𝓝 0)

def Next (c : Rule) (i : ℕ) (s t : Stage) : Prop :=
  s.cut < t.cut ∧
  1 / 2 < c t.cut (fun k => t.a k.val) ∧
  (∀ k, k ≤ max s.cut i → t.a k = s.a k) ∧
  (∀ k, |t.a k - s.a k| * (8 * ((i : ℝ) + 1)) ^ k ≤ (k : ℝ) + 1) ∧
  ∀ x : ℝ, 0 ≤ x → |t.f x - s.f x| ≤ (1 / 2 : ℝ) ^ i

-- Force a prediction using a continuation with limit one. Damping it only
-- after the selected degree restores limit zero without changing the prediction.
lemma advance (c : Rule) (hc : Correct c) (i : ℕ) (s : Stage) :
    ∃ t, Next c i s t := by
  let r : ℝ := 8 * ((i : ℝ) + 1)
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨R, hrR, hsmall⟩ := small r ((1 / 2 : ℝ) ^ i) hr (by positivity)
  have hR := hr.trans_le hrR
  let m := max s.cut i + 1
  have hm : 0 < m := Nat.succ_pos _
  obtain ⟨b, hb, hb0, hbz, hbb⟩ := sparse R hR m hm
  let d := fun k : ℕ => (if k = 0 then (1 : ℝ) else 0) - b k
  let g := fun x : ℝ => 1 - Real.exp (-((x / R) ^ m))
  have hd : ∀ x : ℝ, HasSum (fun k => d k * x ^ k) (g x) := by
    intro x
    have h : HasSum (fun k : ℕ => (if k = 0 then (1 : ℝ) else 0) * x ^ k) 1 := by
      simpa using (hasSum_single (f := fun k : ℕ =>
        (if k = 0 then (1 : ℝ) else 0) * x ^ k) 0 (by intro k hk; simp [hk]))
    simpa only [d, g, sub_mul] using h.sub (hb x)
  have hdz : ∀ k, k ≤ max s.cut i → d k = 0 := by
    intro k hk
    by_cases h : k = 0
    · simp [d, h, hb0]
    simp [d, h, hbz k (Nat.pos_of_ne_zero h) (Nat.lt_succ_of_le hk)]
  have hdb : ∀ k, |d k| * r ^ k ≤ 1 := by
    intro k
    by_cases h : k = 0
    · simp [h, d, hb0]
    simp only [d, if_neg h, zero_sub, abs_neg]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hrR k)
      (abs_nonneg _)).trans (hbb k)
  have hsum (x : ℝ) : HasSum (fun k => (s.a k + d k) * x ^ k) (s.f x + g x) := by
    simpa only [add_mul] using (s.hs x).add (hd x)
  have hl : Tendsto (fun x => s.f x + g x) atTop (𝓝 1) := by
    simpa only [g, sub_zero, zero_add] using
      s.lim.add (tendsto_const_nhds (x := (1 : ℝ)) |>.sub (decay R hR m hm))
  have hp := hc (fun k => s.a k + d k) 1 (fun x => (hsum x).summable)
    (by simpa only [fun x => (hsum x).tsum_eq] using hl)
  obtain ⟨n, hn, hsn⟩ := ((hp.eventually (lt_mem_nhds (by norm_num : (1 : ℝ) / 2 < 1))).and
    (eventually_gt_atTop s.cut)).exists
  obtain ⟨b', hb', hb0', hbz', hbb'⟩ := sparse r hr (n+1) (Nat.succ_pos _)
  obtain ⟨e, he, hez, heq, heb⟩ := mulSeries d b' g _ hd hb' r hr (max s.cut i) n
    hdz (fun k hk hkn => hbz' k hk (Nat.lt_succ_of_le hkn)) hb0' hdb hbb'
  let t : Stage := {
    a := fun k => s.a k + e k
    f := fun x => s.f x + g x * Real.exp (-((x / r) ^ (n+1)))
    cut := n
    hs := fun x => by simpa only [add_mul] using (s.hs x).add (he x)
    lim := by
      simpa only [g, sub_zero, one_mul, zero_add] using
        s.lim.add ((tendsto_const_nhds (x := (1 : ℝ)) |>.sub (decay R hR m hm)).mul
          (decay r hr (n+1) (Nat.succ_pos _))) }
  refine ⟨t, hsn, ?_, ?_, ?_, ?_⟩
  · change 1 / 2 < c n (fun k => s.a k.val + e k.val)
    rwa [show (fun k : Fin (n+1) => s.a k.val + e k.val) =
      (fun k => s.a k.val + d k.val) from funext fun k => by
        rw [heq k.val (Nat.le_of_lt_succ k.isLt)]]
  · intro k hk
    simp [t, hez k hk]
  · intro k
    simpa only [t, add_sub_cancel_left] using heb k
  · intro x hx
    simpa only [t, g, add_sub_cancel_left] using hsmall m (n+1) hm (Nat.succ_pos _) x hx

-- The coefficients stabilize exactly. Absolute convergence on each disk
-- lets us sum by degree, and the independent uniform bound controls infinity.
set_option maxHeartbeats 1800000 in
lemma impossible (c : Rule) (hc : Correct c) : False := by
  choose step hstep using advance c hc
  let z : Stage := ⟨fun _ => 0, fun _ => 0, 0, fun x => by simp, tendsto_const_nhds⟩
  let s : ℕ → Stage := Nat.rec z step
  have h (i : ℕ) : Next c i (s i) (s (i+1)) := hstep i (s i)
  have inc : StrictMono (fun i => (s i).cut) :=
    strictMono_nat_of_lt_succ fun i => (h i).1
  let a (i k : ℕ) := (s (i+1)).a k - (s i).a k
  let f (i : ℕ) (x : ℝ) := (s (i+1)).f x - (s i).f x
  have hs (i : ℕ) (x : ℝ) : HasSum (fun k => a i k * x ^ k) (f i x) := by
    simpa only [a, f, sub_mul] using ((s (i+1)).hs x).sub ((s i).hs x)
  have hz (i k : ℕ) (hk : k ≤ i) : a i k = 0 :=
    sub_eq_zero.mpr ((h i).2.2.1 k (le_max_of_le_right hk))
  let A := fun k => ∑' i, a i k
  have hA (x : ℝ) : HasSum (fun k => A k * x ^ k) (∑' i, f i x) := by
    have hj := joint a (fun i y => (hs i y).summable) hz (fun i => (h i).2.2.2.1) x
    have hj' : Summable (fun p : ℕ × ℕ => a p.2 p.1 * x ^ p.1) :=
      hj.prod_symm
    have he (k : ℕ) : (∑' i, a i k * x ^ k) = A k * x ^ k := by
      simp only [A, tsum_mul_right]
    have hcomm : (∑' k, ∑' i, a i k * x ^ k) = ∑' i, ∑' k, a i k * x ^ k :=
      Summable.tsum_comm (f := fun i k => a i k * x ^ k) hj
    simp only [he, fun i => (hs i x).tsum_eq] at hcomm
    exact hcomm ▸ (by simpa only [he] using hj'.prod.hasSum :
      HasSum (fun k => A k * x ^ k) (∑' k, A k * x ^ k))
  have hl : Tendsto (fun x : ℝ => ∑' i, f i x) atTop (𝓝 0) := by
    have hf (i : ℕ) : Tendsto (fun x => f i x) atTop (𝓝 0) := by
      simpa only [f, sub_zero] using (s (i+1)).lim.sub (s i).lim
    have hb : ∀ᶠ x : ℝ in atTop, ∀ i : ℕ, ‖f i x‖ ≤ (1 / 2 : ℝ) ^ i := by
      filter_upwards [eventually_ge_atTop 0] with x hx i
      rw [Real.norm_eq_abs]
      exact (h i).2.2.2.2 x hx
    simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence
      (f := fun x i => f i x) (g := fun _ => (0 : ℝ))
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)) hf hb
  have hlim := hc A 0 (fun x => (hA x).summable)
    (by simpa only [fun x => (hA x).tsum_eq] using hl)
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  have hfix (k : ℕ) (hk : k ≤ (s (N+1)).cut) : A k = (s (N+1)).a k := by
    unfold A
    rw [tsum_eq_sum (s := range (N+1))]
    · have h0 : (s 0).a k = 0 := rfl
      simpa only [a, h0, sub_zero] using
        (Finset.sum_range_sub (fun i => (s i).a k) (N+1))
    · intro i hi
      have hi' : N + 1 ≤ i := le_of_not_gt (fun e => hi (mem_range.mpr e))
      exact sub_eq_zero.mpr ((h i).2.2.1 k (le_max_of_le_left (hk.trans (inc.monotone hi'))))
  have hlow := hN (s (N+1)).cut (le_trans (Nat.le_succ N) (inc.id_le (N+1)))
  have heq : (fun k : Fin ((s (N+1)).cut+1) => A k.val) =
      (fun k => (s (N+1)).a k.val) :=
    funext fun k => hfix k.val (Nat.le_of_lt_succ k.isLt)
  change c (s (N+1)).cut (fun k => A k.val) < 1 / 2 at hlow
  rw [heq] at hlow
  exact (not_lt_of_ge (h N).2.1.le) hlow

end Prefix

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_166285_c2.main) := by
  rintro ⟨c, hc⟩
  exact Prefix.impossible c hc
