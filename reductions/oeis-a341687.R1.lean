import OMAStatements.S_oeis_a341687

-- Reduction oeis-a341687.R1 of A341687: Expansion of the 7-adic integer Sum_{k>=0} k!.
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a341687_R1

open Filter Topology Finset OMA.S_oeis_a341687

/-- At dyadic sample sizes count ordered pairs of starting positions whose next
    r blocks of k digits coincide. Only an upper bound twice the uniform value
    is needed, for arbitrarily large r. Blocks may extend past the last start. -/
def H1 : Prop :=
  ∀ k M : ℕ, ∃ r > M, ∀ᶠ m : ℕ in atTop,
    let N := 2^m
    let B (i : ℕ) (j : Fin r) (l : Fin k) :=
      let t := i + j.val*k + l.val
      Fin.ofNat 7 ((∑ u ∈ range (7*(t+1)), u.factorial) / 7^t)
    (7^k)^r * (∑ i ∈ range N, ((range N).filter fun a => B i = B a).card) ≤ 2*N^2

/-- E d H separates the leading term from every lower term combined.
    The multiplier u and precision n can depend on the leading magnitude b.
    Each minimum measures the distance to the nearest multiple of 7^n.
    This asks for the degree step outside the range certified below. -/
def H2 : Prop :=
  let E := fun d H : ℕ => ∀ b : ℕ, 1 ≤ b → b ≤ H → ∃ n u : ℕ,
    let r (j : ℕ) := u * (∑ t ∈ range (7*n), t.factorial)^j % 7^n
    let y := b * r d % 7^n
    H * (∑ j ∈ range d, min (r j) (7^n - r j)) < min y (7^n - y)
  ∀ d H : ℕ, 1 ≤ d → 7^6 < (d+1).factorial * H^(d+1) → E d H → E (d+1) H

/- Every group of seven consecutive factorial factors supplies a factor of 7. -/
lemma enoughFactors (m n : ℕ) (h : 7*m ≤ n) : 7^m ∣ n.factorial := by
  induction m generalizing n with
  | zero => simp
  | succ m ih =>
    apply dvd_trans _ (Nat.factorial_dvd_factorial h)
    rw [show 7*(m+1) = 7*m+6+1 by omega, Nat.factorial_succ, pow_succ']
    exact Nat.mul_dvd_mul (by omega) (ih _ (by omega))

lemma converges : Summable (fun k : ℕ => (k.factorial : ℤ_[7])) := by
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero, Nat.cofinite_eq_atTop]
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one he (show ((↑(7:ℕ)) : ℝ)⁻¹ < 1 by norm_num)
  filter_upwards [eventually_ge_atTop (7*m)] with n hn
  rw [dist_zero_right]
  apply lt_of_le_of_lt _ hm
  rw [inv_pow, ← zpow_natCast, ← zpow_neg]
  exact (PadicInt.norm_le_pow_iff_mem_span_pow _ m).mpr (by
    rw [Ideal.mem_span_singleton, ← Nat.cast_pow]
    obtain ⟨a, ha⟩ := enoughFactors m n hn
    exact ⟨a, by rw [ha, Nat.cast_mul]⟩)

lemma project (m : ℕ) :
    PadicInt.toZModPow m c = ((∑ k ∈ range (7*m), k.factorial : ℕ) : ZMod (7^m)) := by
  have ht : Tendsto (fun n => ∑ k ∈ range n, (k.factorial : ℤ_[7])) atTop (𝓝 c) :=
    converges.hasSum.tendsto_sum_nat
  obtain ⟨n,h,h'⟩ := ((Metric.tendsto_nhds.mp ht _ (show 0 < ((↑(7:ℕ)) : ℝ)^(-(m:ℤ)) by positivity)).and
    (eventually_ge_atTop (7*m))).exists
  change dist (∑ k ∈ range n, (k.factorial : ℤ_[7])) c < _ at h
  replace h := h.le
  rw [dist_eq_norm, PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow,
    RingHom.mem_ker, map_sub, sub_eq_zero] at h
  rw [← h, ← sum_range_add_sum_Ico _ h', map_add, map_sum, map_sum, Nat.cast_sum]
  simp only [map_natCast]
  rw [sum_eq_zero (s := Ico (7*m) n), add_zero]
  intro k hk
  exact (ZMod.natCast_eq_zero_iff _ _).mpr (enoughFactors m k (mem_Ico.mp hk).1)

/- On the full set of r-tuples the cross terms vanish by centering. -/
lemma moment {A : Type} [Fintype A] (f : A → ℝ) (hf : ∑ x, f x = 0)
    (hb : ∀ x, |f x| ≤ 1) (r : ℕ) :
    ∑ w : Fin r → A, (∑ j, f (w j))^2 ≤ (r:ℝ) * (Fintype.card A : ℝ)^r := by
  induction r with
  | zero => simp
  | succ r ih =>
    let e : (A × (Fin r → A)) ≃ (Fin (r+1) → A) := Fin.consEquiv (fun _ => A)
    rw [← e.sum_comp (fun w => (∑ j, f (w j))^2), Fintype.sum_prod_type, sum_comm]
    have hv : ∑ x, (f x)^2 ≤ (Fintype.card A : ℝ) := by
      calc
        _ ≤ ∑ _x : A, (1:ℝ) := sum_le_sum fun x _ => by nlinarith [abs_le.mp (hb x) |>.1, abs_le.mp (hb x) |>.2]
        _ = _ := by simp
    simp only [e, Fin.consEquiv_apply, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
      add_sq, sum_add_distrib, ← sum_mul, ← mul_sum, hf, mul_zero, zero_mul, add_zero,
      sum_const, card_univ, nsmul_eq_mul, Fintype.card_fun, Fintype.card_fin]
    push_cast
    rw [pow_succ]
    nlinarith only [mul_le_mul_of_nonneg_left hv (show 0 ≤ (Fintype.card A:ℝ)^r by positivity),
      mul_le_mul_of_nonneg_left ih (show 0 ≤ (Fintype.card A:ℝ) by positivity)]

/- Cauchy–Schwarz compares empirical multiplicities with the uniform second moment. -/
lemma empirical {W : Type} [Fintype W] [DecidableEq W] (b : ℕ → W) (f : W → ℝ) (n : ℕ) :
    (∑ i ∈ range n, f (b i))^2 ≤
      (∑ w, (((range n).filter fun i => b i = w).card : ℝ)^2) * ∑ w, f w ^ 2 := by
  let a (w : W) : ℝ := ((range n).filter fun i => b i = w).card
  have h : (∑ i ∈ range n, f (b i)) = ∑ w, a w * f w := by
    unfold a
    simp only [← nsmul_eq_mul, ← sum_const, sum_filter]
    rw [sum_comm]
    simp
  rw [h]
  exact sum_mul_sq_le_sq_mul_sq _ a f

lemma shift (g : ℕ → ℝ) (hg : ∀ i, |g i| ≤ 1) (n m : ℕ) :
    |(∑ i ∈ range n, g (i+m)) - ∑ i ∈ range n, g i| ≤ 2 * (m : ℝ) := by
  have h : (∑ i ∈ range n, g (i+m)) - ∑ i ∈ range n, g i =
      (∑ i ∈ range m, g (n+i)) - ∑ i ∈ range m, g i := by
    have hv := sum_range_add g m n
    simp only [add_comm m] at hv
    linarith [sum_range_add g n m]
  rw [h, two_mul]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · exact (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun i _ => hg (n+i)).trans (by simp))
  · exact (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun i _ => hg i).trans (by simp))

/- Count identical pairs by their word, then round a sample size up to a power of two. -/
lemma pairIdentity {W : Type} [Fintype W] [DecidableEq W] (b : ℕ → W) (N : ℕ) :
    (∑ w, ((range N).filter fun i => b i = w).card ^ 2) =
    ∑ i ∈ range N, ((range N).filter fun a => b i = b a).card := by
  let f w := ((range N).filter fun i => b i = w).card
  calc
    _ = ∑ w, ∑ i ∈ (range N).filter (fun i => b i = w), f w := by
      simp only [sum_const, smul_eq_mul, sq, f]
    _ = ∑ i ∈ range N, f (b i) := by
      simp only [sum_filter]
      rw [sum_comm]
      simp
    _ = _ := by simp only [f, eq_comm]

lemma dyadic {W : Type} [Fintype W] [DecidableEq W] (b : ℕ → W) (D : ℕ)
    (h : ∀ᶠ m : ℕ in atTop, D * (∑ i ∈ range (2^m), ((range (2^m)).filter fun a => b i = b a).card)
      ≤ 2*(2^m)^2) :
    ∀ᶠ n : ℕ in atTop, (D:ℝ) * (∑ w, (((range n).filter fun i => b i = w).card : ℝ)^2)
      ≤ 8 * (n:ℝ)^2 := by
  obtain ⟨M,hM⟩ := eventually_atTop.1 h
  filter_upwards [eventually_ge_atTop (2^M)] with n hn
  have hp : 0 < n := lt_of_lt_of_le (by positivity) hn
  let m := Nat.log 2 n + 1
  have hm : M ≤ m := Nat.le_succ_of_le ((Nat.le_log_iff_pow_le (by decide) hp.ne').mpr hn)
  have hhi : n ≤ 2^m := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le
  have hlo : 2^m ≤ n*2 := by
    unfold m
    rw [pow_succ]
    exact Nat.mul_le_mul_right _ (Nat.pow_log_le_self 2 hp.ne')
  have h0 := hM m hm
  rw [← pairIdentity] at h0
  have h1 : (∑ w, ((range n).filter fun i => b i = w).card^2) ≤
      ∑ w, ((range (2^m)).filter fun i => b i = w).card^2 := by
    apply sum_le_sum
    intro w _
    exact Nat.pow_le_pow_left (card_le_card (filter_subset_filter _ (range_mono hhi))) _
  have h2 := (Nat.mul_le_mul_left D h1).trans h0
  have h3 : 2*(2^m)^2 ≤ 8*n^2 := by
    apply (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hlo 2)).trans
    exact le_of_eq (by ring)
  exact_mod_cast h2.trans h3

/- The resulting loss is at most a factor four. Summing over disjoint k-blocks
   gives a second moment linear in r, while the signal is multiplied by r. -/
lemma collisionBound {A : Type} [Fintype A] [DecidableEq A]
    (b : ℕ → A) (k r n : ℕ) (f : A → ℝ) (hf : ∑ x, f x = 0)
    (hb : ∀ x, |f x| ≤ 1)
    (hc : (Fintype.card A : ℝ)^r *
      (∑ w : Fin r → A, (((range n).filter fun i => (fun j : Fin r => b (i+j.val*k)) = w).card : ℝ)^2)
      ≤ 8 * (n:ℝ)^2) :
    (∑ i ∈ range n, ∑ j : Fin r, f (b (i+j.val*k)))^2 ≤
      8 * (n:ℝ)^2 * (r:ℝ) := by
  let z (i : ℕ) (j : Fin r) := b (i+j.val*k)
  let L (w : Fin r → A) : ℝ := ∑ j, f (w j)
  let E : ℝ := ∑ w, (((range n).filter fun i => z i = w).card : ℝ)^2
  change (Fintype.card A : ℝ)^r * E ≤ _ at hc
  have hp : 0 ≤ E := sum_nonneg fun _ _ => sq_nonneg _
  calc
    _ ≤ E * ∑ w, L w ^ 2 := empirical z L n
    _ ≤ E * ((r:ℝ) * (Fintype.card A : ℝ)^r) := mul_le_mul_of_nonneg_left (moment f hf hb r) hp
    _ = (Fintype.card A : ℝ)^r * E * r := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (by positivity)

lemma boundary (g : ℕ → ℝ) (hg : ∀ i, |g i| ≤ 1) (k r n : ℕ) :
    |(∑ i ∈ range n, ∑ j : Fin r, g (i+j.val*k)) - (r:ℝ) * ∑ i ∈ range n, g i| ≤
      (r:ℝ) * (2 * (r:ℝ) * k) := by
  rw [sum_comm, show (r:ℝ) * (∑ i ∈ range n, g i) = ∑ _j : Fin r, ∑ i ∈ range n, g i by simp,
    ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ _j : Fin r, (2 * (r:ℝ) * k) := by
      apply sum_le_sum
      intro j _
      apply (shift g hg n (j.val*k)).trans
      rw [Nat.cast_mul, ← mul_assoc]
      have hj : (j.val:ℝ) ≤ r := by exact_mod_cast j.isLt.le
      gcongr
    _ = _ := by simp

lemma closeMean {S U ε r n k : ℝ} (he : 0 < ε) (hr : 0 < r) (hn : 0 < n)
    (hR : 32 < r * ε^2) (hN : 4*r*k < n*ε)
    (hU : U^2 ≤ 8*n^2*r) (hb : |U - r*S| ≤ r*(2*r*k)) :
    |S/n| < ε := by
  have h1 : |U| < r*n*ε/2 := by
    have t : U^2 < (r*n*ε/2)^2 := by
      nlinarith only [hU, mul_lt_mul_of_pos_right hR (show 0 < r*n^2 by positivity)]
    nlinarith only [t, sq_abs U, abs_nonneg U, show 0 < r*n*ε/2 by positivity]
  rw [abs_div, abs_of_pos hn, div_lt_iff₀ hn]
  apply lt_of_mul_lt_mul_left _ hr.le
  rw [← abs_of_pos hr, ← abs_mul]
  have t := abs_add_le (r*S-U) U
  rw [sub_add_cancel, abs_sub_comm] at t
  rw [abs_of_pos hr]
  nlinarith only [h1, hb, t, mul_lt_mul_of_pos_left hN hr]

lemma fromCollisions {A : Type} [Fintype A] [DecidableEq A]
    (b : ℕ → A) (k : ℕ) (f : A → ℝ) (hf : ∑ x, f x = 0)
    (hb : ∀ x, |f x| ≤ 1)
    (h : ∀ M : ℕ, ∃ r > M, ∀ᶠ n : ℕ in atTop, (Fintype.card A : ℝ)^r *
      (∑ w : Fin r → A, (((range n).filter fun i => (fun j : Fin r => b (i+j.val*k)) = w).card : ℝ)^2)
      ≤ 8 * (n:ℝ)^2) :
    Tendsto (fun n : ℕ => (∑ i ∈ range n, f (b i)) / n) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨M,hM⟩ := exists_nat_gt (32 / ε^2)
  obtain ⟨r,hr,hc⟩ := h M
  have hr' : 0 < (r:ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hR : 32 < (r:ℝ) * ε^2 := (div_lt_iff₀ (by positivity : 0 < ε^2)).mp
    (hM.trans (by exact_mod_cast hr))
  obtain ⟨N,hN⟩ := exists_nat_gt (4*(r:ℝ)*k/ε)
  filter_upwards [hc, eventually_gt_atTop N] with n hcn hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [Real.dist_eq, sub_zero]
  exact closeMean he hr' hn' hR ((div_lt_iff₀ he).mp (hN.trans (by exact_mod_cast hn)))
    (collisionBound b k r n f hf hb hcn)
    (boundary (fun i => f (b i)) (fun i => hb (b i)) k r n)

/- Apply the centered bound to the indicator of one fixed word. -/
lemma counts {A : Type} [Fintype A] [DecidableEq A]
    (b : ℕ → A) (k : ℕ) (a : A)
    (h : ∀ M : ℕ, ∃ r > M, ∀ᶠ n : ℕ in atTop, (Fintype.card A : ℝ)^r *
      (∑ w : Fin r → A, (((range n).filter fun i => (fun j : Fin r => b (i+j.val*k)) = w).card : ℝ)^2)
      ≤ 8 * (n:ℝ)^2) :
    Tendsto (fun n : ℕ => (((range n).filter fun i => b i = a).card : ℝ) / n) atTop
      (𝓝 (1 / (Fintype.card A : ℝ))) := by
  let p := 1 / (Fintype.card A : ℝ)
  let f (x : A) := (if x = a then (1:ℝ) else 0) - p
  have ha : 1 ≤ (Fintype.card A : ℝ) := by
    have : Nonempty A := ⟨a⟩
    exact_mod_cast Fintype.card_pos (α := A)
  have hp : 0 < (Fintype.card A : ℝ) := by linarith
  have hf : ∑ x, f x = 0 := by
    simp [f, sum_sub_distrib, p, hp.ne']
  have hb : ∀ x, |f x| ≤ 1 := by
    have h0 : 0 ≤ p := by unfold p; positivity
    have h1 : p ≤ 1 := (div_le_iff₀ hp).mpr (by linarith)
    intro x
    unfold f
    split <;> rw [abs_le] <;> constructor <;> linarith
  have ht := (fromCollisions b k f hf hb h).add (tendsto_const_nhds (x := p))
  rw [zero_add] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [f, sum_sub_distrib, ← sum_filter, sum_const, nsmul_eq_mul, card_range, mul_one]
  have hn' : (n : ℝ) ≠ 0 := by positivity
  field_simp
  ring

lemma trueCounts {A : Type} [DecidableEq A] (b : ℕ → A) (k : ℕ) (a : A) (p : ℝ)
    (h : Tendsto (fun n : ℕ => (((range n).filter fun i => b i = a).card : ℝ) / n) atTop (𝓝 p)) :
    Tendsto (fun n : ℕ => (((range n).filter fun i => i+k ≤ n ∧ b i = a).card : ℝ) / n) atTop (𝓝 p) := by
  have h0 : Tendsto (fun n : ℕ => (k:ℝ) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have ht := h.sub h0
  rw [sub_zero] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' ht h
  · filter_upwards with n
    simp only [← sub_div]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    rw [sub_le_iff_le_add]
    have hin : ((range n).filter fun i => b i = a) ⊆
        ((range n).filter fun i => i+k ≤ n ∧ b i = a) ∪ Ico (n-k) n := by
      intro i hi
      simp only [mem_filter, mem_range, mem_union, mem_Ico] at *
      rcases hi with ⟨hi, hb⟩
      by_cases ht : i+k ≤ n
      · exact Or.inl ⟨hi, ht, hb⟩
      · exact Or.inr ⟨by omega, hi⟩
    exact_mod_cast (card_le_card hin).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left (show (Ico (n-k) n).card ≤ k by rw [Nat.card_Ico]; omega) _))
  · filter_upwards with n
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply Nat.cast_le.mpr
    apply card_le_card
    intro i hi
    exact mem_filter.mpr ⟨(mem_filter.mp hi).1, (mem_filter.mp hi).2.2⟩

lemma asDigit (t : ℕ) : digit t =
    (Fin.ofNat 7 ((∑ u ∈ range (7*(t+1)), u.factorial) / 7^t)).val := by
  rw [digit, project, ZMod.val_natCast, pow_succ, Nat.mod_mul_right_div_self]
  rfl

lemma normal (h : H1) :
    ∀ s : List ℕ, (∀ d ∈ s, d < 7) →
      Tendsto (fun n : ℕ => (occ s n : ℝ) / n) atTop (𝓝 (1 / (7 : ℝ) ^ s.length)) := by
  intro s hs
  let b (i : ℕ) (j : Fin s.length) :=
    let t := i + j.val
    Fin.ofNat 7 ((∑ u ∈ range (7*(t+1)), u.factorial) / 7^t)
  let a (j : Fin s.length) : Fin 7 := ⟨s[j.val], hs _ (List.getElem_mem j.isLt)⟩
  have ht := counts b s.length a (by
    intro M
    obtain ⟨r,hr,he⟩ := h s.length M
    refine ⟨r,hr,?_⟩
    have ha := dyadic (fun i (j : Fin r) => b (i+j.val*s.length)) ((7^s.length)^r) he
    simpa only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] using ha)
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] at ht
  have ht' := trueCounts b s.length a _ ht
  apply ht'.congr'
  filter_upwards with n
  have hi (i : ℕ) : b i = a ↔ ∀ j ∈ range s.length, digit (i+j) = s.getD j 0 := by
    constructor
    · intro H j hj
      rw [List.getD_eq_getElem _ _ (mem_range.mp hj), asDigit]
      exact congrArg Fin.val (congrFun H ⟨j, mem_range.mp hj⟩)
    · intro H
      funext j
      apply Fin.ext
      have hh := H j.val (mem_range.mpr j.isLt)
      rw [List.getD_eq_getElem _ _ j.isLt, asDigit] at hh
      exact hh
  simp only [occ, hi]

/- Normality gives a 1 as far out as desired with an arbitrarily long zero run after it.
   The resulting prefix is large but small compared with the modulus. -/
lemma occurs (hn : ∀ s : List ℕ, (∀ d ∈ s, d < 7) →
      Tendsto (fun n : ℕ => (occ s n : ℝ) / n) atTop (𝓝 (1 / (7 : ℝ) ^ s.length))) (s : List ℕ) (hs : ∀ d ∈ s, d < 7) :
    ∃ i, ∀ j ∈ range s.length, digit (i+j) = s.getD j 0 := by
  obtain ⟨n,hh⟩ := ((hn s hs).eventually (eventually_gt_nhds (by positivity : (0:ℝ) < 1 / 7^s.length))).exists
  have hp : 0 < occ s n := by
    by_contra! h
    have hx : occ s n = 0 := by omega
    simp [hx] at hh
  obtain ⟨i,hi⟩ := card_pos.mp hp
  exact ⟨i, (mem_filter.mp hi).2.2⟩

lemma digit_step (m : ℕ) :
    (PadicInt.toZModPow (m+1) c).val =
    (PadicInt.toZModPow m c).val + 7^m * digit m := by
  have hv : (PadicInt.toZModPow (m+1) c).val % 7^m = (PadicInt.toZModPow m c).val := by
    let π : ZMod (7^(m+1)) →+* ZMod (7^m) := ZMod.castHom (pow_dvd_pow 7 (Nat.le_succ m)) _
    have hπ : π (PadicInt.toZModPow (m+1) c) = PadicInt.toZModPow m c :=
      DFunLike.congr_fun (PadicInt.zmod_cast_comp_toZModPow m (m+1) (Nat.le_succ m)) c
    rw [← hπ, ← ZMod.val_natCast, ← map_natCast π, ZMod.natCast_zmod_val]
  rw [digit, ← hv, Nat.mod_add_div]

lemma runZeros (m l : ℕ) (hz : ∀ j < l, digit (m+j) = 0) :
    (PadicInt.toZModPow (m+l) c).val = (PadicInt.toZModPow m c).val := by
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [← add_assoc, digit_step, hz l (Nat.lt_succ_self _), mul_zero, add_zero]
    exact ih fun j hj => hz j (by omega)

lemma isolated (hn : ∀ s : List ℕ, (∀ d ∈ s, d < 7) →
      Tendsto (fun n : ℕ => (occ s n : ℝ) / n) atTop (𝓝 (1 / (7 : ℝ) ^ s.length))) (l : ℕ) :
    ∃ m ≥ l, digit m = 1 ∧ ∀ j < l, digit (m+1+j) = 0 := by
  let s := List.ofFn (fun j : Fin (l+1+l) => if j.val = l then (1:ℕ) else 0)
  have hlen : s.length = l+1+l := List.length_ofFn
  have hs : ∀ d ∈ s, d < 7 := by
    intro d hd
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hd
    split <;> decide
  obtain ⟨i,hi⟩ := occurs hn s hs
  have hd (j : ℕ) (hj : j < l+1+l) : digit (i+j) = if j = l then 1 else 0 := by
    have hj' : j < s.length := hlen.symm ▸ hj
    rw [hi j (mem_range.mpr hj'), List.getD_eq_getElem _ _ hj']
    simp [s]
  refine ⟨i+l, by omega, ?_, ?_⟩
  · simpa using hd l (by omega)
  · intro j hj
    rw [show i+l+1+j = i+(l+1+j) by omega, hd _ (by omega), if_neg (by omega)]

lemma linearGap (hn : ∀ s : List ℕ, (∀ d ∈ s, d < 7) →
      Tendsto (fun n : ℕ => (occ s n : ℝ) / n) atTop (𝓝 (1 / (7 : ℝ) ^ s.length))) (H : ℕ) :
    ∃ n : ℕ, 0 < n ∧ H < (PadicInt.toZModPow n c).val ∧
      H * (1 + (PadicInt.toZModPow n c).val) < 7^n := by
  let l := H+1
  have hl : H < 7^l :=
    lt_trans (show H < l by omega) (lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left (by decide) l))
  obtain ⟨m,hm,ho,hz⟩ := isolated hn l
  have h7 : 0 < 7^(m+1) := by positivity
  refine ⟨m+1+l, by omega, ?_, ?_⟩
  · rw [runZeros _ _ hz, digit_step, ho, mul_one]
    exact (hl.trans_le (Nat.pow_le_pow_right (by decide : 0 < 7) hm)).trans_le (Nat.le_add_left _ _)
  · rw [runZeros _ _ hz, pow_add 7 (m+1) l, mul_comm (7^(m+1))]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left H (show 1+(PadicInt.toZModPow (m+1) c).val ≤ 7^(m+1)
      by have := (PadicInt.toZModPow (m+1) c).val_lt; omega)) (Nat.mul_lt_mul_of_pos_right hl h7)

/- Center each lower residue before summing the terms with their signed coefficients. -/
lemma coeffBound (a : ℕ → ℤ) (r : ℕ → ℕ) (H d q : ℕ)
    (h : ∀ i < d, (a i).natAbs ≤ H) (hr : ∀ i, r i < q) :
    ∃ x : ℤ, (q:ℤ) ∣ x - ∑ i ∈ range d, a i * (r i:ℤ) ∧
      x.natAbs ≤ H * ∑ i ∈ range d, min (r i) (q-r i) := by
  induction d with
  | zero => exact ⟨0, by simp⟩
  | succ d ih =>
    obtain ⟨x,hx,hb⟩ := ih fun i hi => h i (by omega)
    have hv : ∃ y : ℤ, (q:ℤ) ∣ y - (r d:ℤ) ∧ y.natAbs = min (r d) (q-r d) := by
      have hh := hr d
      by_cases ht : r d ≤ q-r d
      · exact ⟨r d, by simp [min_eq_left ht]⟩
      · refine ⟨(r d:ℤ)-q, ?_, by omega⟩
        rw [sub_right_comm, sub_self, zero_sub]
        exact dvd_neg.mpr (dvd_refl _)
    obtain ⟨y,hy,he⟩ := hv
    refine ⟨x + a d*y, ?_, ?_⟩
    · rw [sum_range_succ, add_sub_add_comm, ← mul_sub]
      exact dvd_add hx (dvd_mul_of_dvd_right hy _)
    · rw [sum_range_succ, mul_add]
      refine (Int.natAbs_add_le _ _).trans (Nat.add_le_add hb ?_)
      rw [Int.natAbs_mul, he]
      exact Nat.mul_le_mul_right _ (h d (by omega))

lemma modularRelation (P : Polynomial ℤ) (h : Polynomial.aeval c P = 0) (n u : ℕ) :
    (↑(7^n : ℕ) : ℤ) ∣ (∑ i ∈ range (P.natDegree+1), P.coeff i *
      ((u * (∑ t ∈ range (7*n), t.factorial)^i % 7^n : ℕ) : ℤ)) := by
  rw [Polynomial.aeval_eq_sum_range] at h
  have hq := congrArg (PadicInt.toZModPow n) h
  simp only [map_sum, zsmul_eq_mul, map_mul, map_intCast, map_pow, project, map_zero] at hq
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow]
  rw [← mul_zero (u : ZMod (7^n)), ← hq, mul_sum]
  exact sum_congr rfl fun i _ => by ring

lemma gapOne (hn : ∀ s : List ℕ, (∀ d ∈ s, d < 7) →
      Tendsto (fun n : ℕ => (occ s n : ℝ) / n) atTop (𝓝 (1 / (7 : ℝ) ^ s.length))) :
    (fun d : ℕ => ∀ H : ℕ, ∃ n u : ℕ,
      let r (j : ℕ) := u * (∑ t ∈ range (7*n), t.factorial)^j % 7^n
      H * (∑ j ∈ range d, r j) < r d ∧ H * (∑ j ∈ range (d+1), r j) < 7^n) 1 := by
  intro H
  obtain ⟨n, hpos, hlo, hhi⟩ := linearGap hn H
  use n, 1
  rw [project, ZMod.val_natCast] at hlo hhi
  have hq : 1 < 7^n := one_lt_pow₀ (by decide) hpos.ne'
  simp only [sum_range_succ, sum_range_zero, zero_add, pow_zero, one_mul, pow_one,
    Nat.mod_eq_of_lt hq, mul_one]
  exact ⟨hlo, hhi⟩

lemma gapZero : (fun d : ℕ => ∀ H : ℕ, ∃ n u : ℕ,
      let r (j : ℕ) := u * (∑ t ∈ range (7*n), t.factorial)^j % 7^n
      H * (∑ j ∈ range d, r j) < r d ∧ H * (∑ j ∈ range (d+1), r j) < 7^n) 0 := by
  intro H
  have hl : H < 7^(H+1) :=
    lt_trans (show H < H+1 by omega) (lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left (by decide) _))
  have hq : 1 < 7^(H+1) := one_lt_pow₀ (by decide) (by omega)
  use H+1, 1
  simp only [sum_range_succ, sum_range_zero, zero_add, pow_zero, one_mul,
    Nat.mod_eq_of_lt hq, mul_one, mul_zero]
  exact ⟨by decide, hl⟩

/- Compute all 112 factorial terms by a single recursion in the kernel. -/
lemma blockValue : (∑ t ∈ range (7*16), t.factorial) =
    1778980729486533678573419456962168467705082581460273939970144469708327701531525115009451618026143469687912815672898363300786295777452351993716082075486248652556442336528920420940314 := by
  let step : ℕ → ℕ × ℕ → ℕ × ℕ := fun k z => ((k+1)*z.1, z.2+z.1)
  have hv (m : ℕ) : Nat.rec (motive := fun _ => ℕ × ℕ) (1,0) step m =
      (m.factorial, ∑ t ∈ range m, t.factorial) := by
    induction m with
    | zero => simp
    | succ m ih =>
      simp only [ih, step, Nat.factorial_succ, sum_range_succ]
  have hh := congrArg Prod.snd (hv (7*16))
  rw [← show _ = ∑ t ∈ range (7*16), t.factorial from hh]
  unfold step
  decide +kernel

/- One common multiplier per degree suffices for this finite region.
   The two inequalities prevent cancellation and wraparound, respectively. -/
lemma smallGaps (d H u : ℕ)
    (h : (d = 2 ∧ H = 242 ∧ u = 35670087) ∨
        (d = 3 ∧ H = 26 ∧ u = 677652857) ∨
        (d = 4 ∧ H = 8 ∧ u = 6695379796) ∨
        (d = 5 ∧ H = 3 ∧ u = 1007351212) ∨
        (d = 6 ∧ H = 2 ∧ u = 64123017) ∨
        (d = 7 ∧ H = 1 ∧ u = 100349538093) ∨
        (d = 8 ∧ H = 1 ∧ u = 149180647)) :
    let r (j : ℕ) := u * (∑ t ∈ range (7*16), t.factorial)^j % 7^16
    H * (∑ j ∈ range d, r j) < r d ∧ H * (∑ j ∈ range (d+1), r j) < 7^16 := by
  rw [blockValue]
  rcases h with ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ <;>
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add] <;>
    decide +kernel

lemma fromGap {d H L n u : ℕ} (hL : H ≤ L)
    (gap : let r (j : ℕ) := u * (∑ t ∈ range (7*n), t.factorial)^j % 7^n
           L * (∑ j ∈ range d, r j) < r d ∧ L * (∑ j ∈ range (d+1), r j) < 7^n) :
    (fun d H : ℕ => ∀ b : ℕ, 1 ≤ b → b ≤ H → ∃ n u : ℕ,
    let r (j : ℕ) := u * (∑ t ∈ range (7*n), t.factorial)^j % 7^n
    let y := b * r d % 7^n
    H * (∑ j ∈ range d, min (r j) (7^n - r j)) < min y (7^n - y)) d H := by
  intro b hb hb'
  refine ⟨n,u,?_⟩
  let r (j : ℕ) := u * (∑ t ∈ range (7*n), t.factorial)^j % 7^n
  change L * (∑ j ∈ range d, r j) < r d ∧ L * (∑ j ∈ range (d+1), r j) < 7^n at gap
  change H * (∑ j ∈ range d, min (r j) (7^n - r j)) < min (b*r d % 7^n) (7^n - b*r d % 7^n)
  refine lt_of_le_of_lt (Nat.mul_le_mul_left H (sum_le_sum (fun j _ => min_le_left (r j) (7^n - r j)))) ?_
  obtain ⟨hl,hu⟩ := gap
  rw [sum_range_succ, mul_add] at hu
  have h0 := Nat.mul_le_mul_right (∑ j ∈ range d, r j) hL
  have h1 := Nat.mul_le_mul_right (r d) (hb'.trans hL)
  have h2 : r d ≤ b*r d := by simpa using Nat.mul_le_mul_right (r d) hb
  rw [Nat.mod_eq_of_lt (show b*r d < 7^n by omega)]
  omega

/- For positive heights the inequality e! H^e ≤ 7^6 leaves degrees at most eight. -/
lemma escapeSmall (d H : ℕ) (hd : 1 ≤ d)
    (hH : (d+1).factorial * H^(d+1) ≤ 7^6) :
    (fun d H : ℕ => ∀ b : ℕ, 1 ≤ b → b ≤ H → ∃ n u : ℕ,
    let r (j : ℕ) := u * (∑ t ∈ range (7*n), t.factorial)^j % 7^n
    let y := b * r d % 7^n
    H * (∑ j ∈ range d, min (r j) (7^n - r j)) < min y (7^n - y)) (d+1) H := by
  by_cases h0 : H = 0
  · intro b hb hb'
    omega
  have hu : d < 8 := by
    by_contra! he
    have hv : 9 ≤ d+1 := by omega
    have hw : (9 : ℕ).factorial * 1^(d+1) ≤ (d+1).factorial * H^(d+1) :=
      Nat.mul_le_mul (Nat.factorial_le hv) (Nat.pow_le_pow_left (by omega) _)
    rw [one_pow, mul_one] at hw
    exact (by decide : ¬(9 : ℕ).factorial ≤ 7^6) (hw.trans hH)
  interval_cases d
  · have ht : H ≤ 242 := by
      by_contra! hz
      have hm := Nat.mul_le_mul_left ((2 : ℕ).factorial) (Nat.pow_le_pow_left hz 2)
      exact (by decide : ¬(2 : ℕ).factorial * (242+1)^2 ≤ 7^6) (hm.trans hH)
    apply fromGap (L := 242) (n := 16) (u := 35670087) ht
    exact smallGaps _ _ _ (by decide)
  · have ht : H ≤ 26 := by
      by_contra! hz
      have hm := Nat.mul_le_mul_left ((3 : ℕ).factorial) (Nat.pow_le_pow_left hz 3)
      exact (by decide : ¬(3 : ℕ).factorial * (26+1)^3 ≤ 7^6) (hm.trans hH)
    apply fromGap (L := 26) (n := 16) (u := 677652857) ht
    exact smallGaps _ _ _ (by decide)
  · have ht : H ≤ 8 := by
      by_contra! hz
      have hm := Nat.mul_le_mul_left ((4 : ℕ).factorial) (Nat.pow_le_pow_left hz 4)
      exact (by decide : ¬(4 : ℕ).factorial * (8+1)^4 ≤ 7^6) (hm.trans hH)
    apply fromGap (L := 8) (n := 16) (u := 6695379796) ht
    exact smallGaps _ _ _ (by decide)
  · have ht : H ≤ 3 := by
      by_contra! hz
      have hm := Nat.mul_le_mul_left ((5 : ℕ).factorial) (Nat.pow_le_pow_left hz 5)
      exact (by decide : ¬(5 : ℕ).factorial * (3+1)^5 ≤ 7^6) (hm.trans hH)
    apply fromGap (L := 3) (n := 16) (u := 1007351212) ht
    exact smallGaps _ _ _ (by decide)
  · have ht : H ≤ 2 := by
      by_contra! hz
      have hm := Nat.mul_le_mul_left ((6 : ℕ).factorial) (Nat.pow_le_pow_left hz 6)
      exact (by decide : ¬(6 : ℕ).factorial * (2+1)^6 ≤ 7^6) (hm.trans hH)
    apply fromGap (L := 2) (n := 16) (u := 64123017) ht
    exact smallGaps _ _ _ (by decide)
  · have ht : H ≤ 1 := by
      by_contra! hz
      have hm := Nat.mul_le_mul_left ((7 : ℕ).factorial) (Nat.pow_le_pow_left hz 7)
      exact (by decide : ¬(7 : ℕ).factorial * (1+1)^7 ≤ 7^6) (hm.trans hH)
    apply fromGap (L := 1) (n := 16) (u := 100349538093) ht
    exact smallGaps _ _ _ (by decide)
  · have ht : H ≤ 1 := by
      by_contra! hz
      have hm := Nat.mul_le_mul_left ((8 : ℕ).factorial) (Nat.pow_le_pow_left hz 8)
      exact (by decide : ¬(8 : ℕ).factorial * (1+1)^8 ≤ 7^6) (hm.trans hH)
    apply fromGap (L := 1) (n := 16) (u := 149180647) ht
    exact smallGaps _ _ _ (by decide)

/- A polynomial relation forces the leading residue back within reach of the lower terms. -/
lemma nearMultiple (x : ℤ) (y q : ℕ) (hq : 0 < q) (hd : (q:ℤ) ∣ x + y) :
    min (y%q) (q - y%q) ≤ x.natAbs := by
  have hq' : (0:ℤ) < q := by exact_mod_cast hq
  have hy : y%q < q := Nat.mod_lt _ hq
  have hd' : (q:ℤ) ∣ x + ↑(y%q) := by
    obtain ⟨z,hz⟩ := hd
    refine ⟨z - (y:ℤ)/q, ?_⟩
    rw [Int.natCast_mod, mul_sub, ← hz]
    linarith [Int.emod_add_mul_ediv (y:ℤ) (q:ℤ)]
  by_cases hx : x + (↑(y%q) : ℤ) ≤ 0
  · omega
  · have h := Int.le_of_dvd (by omega : 0 < x + (↑(y%q) : ℤ)) hd'
    omega

lemma nearMultipleSigned (x a : ℤ) (y q : ℕ) (hq : 0 < q) (hd : (q:ℤ) ∣ x + a*y) :
    min (a.natAbs*y%q) (q - a.natAbs*y%q) ≤ x.natAbs := by
  rcases le_total 0 a with h|h
  · apply nearMultiple x _ _ hq
    rwa [Nat.cast_mul, Int.natAbs_of_nonneg h]
  · rw [← Int.natAbs_neg x, ← Int.natAbs_neg a]
    apply nearMultiple (-x) _ _ hq
    rw [Nat.cast_mul, Int.natAbs_of_nonneg (neg_nonneg.mpr h), neg_mul, ← neg_add]
    exact dvd_neg.mpr hd

lemma noRoot (P : Polynomial ℤ) (hp : P ≠ 0)
    (H : ℕ) (hH : ∀ i < P.natDegree+1, (P.coeff i).natAbs ≤ H)
    (hg : (fun d H : ℕ => ∀ b : ℕ, 1 ≤ b → b ≤ H → ∃ n u : ℕ,
    let r (j : ℕ) := u * (∑ t ∈ range (7*n), t.factorial)^j % 7^n
    let y := b * r d % 7^n
    H * (∑ j ∈ range d, min (r j) (7^n - r j)) < min y (7^n - y)) P.natDegree H) :
    Polynomial.aeval c P ≠ 0 := by
  let d := P.natDegree
  have hd : P.coeff d ≠ 0 := by
    unfold d
    rw [Polynomial.coeff_natDegree]
    exact Polynomial.leadingCoeff_ne_zero.mpr hp
  obtain ⟨n,u,hw⟩ := hg (P.coeff d).natAbs (Int.natAbs_pos.mpr hd) (hH d (by omega))
  intro hz
  have hv := modularRelation P hz n u
  rw [sum_range_succ] at hv
  let r (j : ℕ) := u * (∑ t ∈ range (7*n), t.factorial)^j % 7^n
  obtain ⟨x,hx,hb⟩ := coeffBound P.coeff r H d (7^n) (fun i hi => hH i (by omega))
    (fun _ => Nat.mod_lt _ (by positivity))
  have he : (↑(7^n:ℕ) : ℤ) ∣ x + P.coeff d * (r d : ℤ) := by
    have h := dvd_add hx hv
    rw [← add_assoc, sub_add_cancel] at h
    exact h
  exact (not_le_of_gt hw) ((nearMultipleSigned _ _ _ _ (by positivity) he).trans hb)

/- Degree one follows from the digit law. Only the larger nonlinear cases use H2. -/
lemma degreeStep (h2 : H2) (hn : ∀ s : List ℕ, (∀ d ∈ s, d < 7) →
      Tendsto (fun n : ℕ => (occ s n : ℝ) / n) atTop (𝓝 (1 / (7 : ℝ) ^ s.length))) (e H : ℕ) :
    (fun d H : ℕ => ∀ b : ℕ, 1 ≤ b → b ≤ H → ∃ n u : ℕ,
    let r (j : ℕ) := u * (∑ t ∈ range (7*n), t.factorial)^j % 7^n
    let y := b * r d % 7^n
    H * (∑ j ∈ range d, min (r j) (7^n - r j)) < min y (7^n - y)) e H := by
  induction e with
  | zero =>
    obtain ⟨n,u,hh⟩ := gapZero H
    exact fromGap (le_refl _) hh
  | succ d ih =>
    by_cases hd : d = 0
    · subst d
      obtain ⟨n,u,hh⟩ := gapOne hn H
      exact fromGap (le_refl _) hh
    · by_cases ht : (d+1).factorial * H^(d+1) ≤ 7^6
      · exact escapeSmall d H (by omega) ht
      · exact h2 d H (by omega) (by omega) ih

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a341687.main := by
  intro h1 h2
  have hn := normal h1
  refine ⟨?_, hn⟩
  rintro ⟨P,hp,hz⟩
  let H := (range (P.natDegree+1)).sup (fun i => (P.coeff i).natAbs)
  have hH (i : ℕ) (hi : i < P.natDegree+1) : (P.coeff i).natAbs ≤ H :=
    Finset.le_sup (f := fun j => (P.coeff j).natAbs) (mem_range.mpr hi)
  exact noRoot P hp H hH (degreeStep h2 hn P.natDegree H) hz

end OMA.R_oeis_a341687_R1
