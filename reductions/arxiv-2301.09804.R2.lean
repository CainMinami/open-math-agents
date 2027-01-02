import OMAStatements.S_arxiv_2301_09804

-- Credit: @Qwert-ly

/-!
# From surviving indecomposables to arbitrary representations

Peel off one surviving indecomposable at a time. To bound the terms with
fewer than N copies of either factor in the binomial expansion, halve the
corresponding growth rate and multiply by 2^N. Both errors then decay
geometrically after normalization by the sum of the rates.

H1 is the sequence form of the power bound from Fekete's lemma, applied to
negative logarithms. H2 asks for the finite tensor and decomposition facts,
including deletion of negligible blocks when only one survivor remains.
H3 is the upper growth inequality for complementary invariant subspaces.
H4 is the uniform estimate restricted to a single surviving indecomposable.

The proof recovers the reverse growth inequality and multiplies the two
lower bounds on the normalized liminf with no loss in the constant.
-/

namespace OMA.R_arxiv_2301_09804_R2

open Filter OMA.S_arxiv_2301_09804
open scoped Topology

private lemma small_power {x : ℝ} (hx : 0 < x) {i N : ℕ} (hi : i ≤ N) :
    x ^ i ≤ 2 ^ N * (x / 2) ^ i := by
  calc
    x ^ i = 2 ^ i * (x / 2) ^ i := by
      rw [← mul_pow, show 2 * (x / 2) = x by ring]
    _ ≤ 2 ^ N * (x / 2) ^ i :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hi) (by positivity)

/- Outside the central range the corrected weight is nonpositive. -/
private lemma weight_bound {x y a b : ℝ} (hx : 0 < x) (hy : 0 < y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) {N i j : ℕ} {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hi : N ≤ i → a * x ^ i ≤ u) (hj : N ≤ j → b * y ^ j ≤ v) :
    a * b * (x ^ i * y ^ j - 2 ^ N * ((x / 2) ^ i * y ^ j) -
      2 ^ N * (x ^ i * (y / 2) ^ j)) ≤ u * v := by
  have leftErr : 0 ≤ (2 : ℝ) ^ N * ((x / 2) ^ i * y ^ j) := by positivity
  have rightErr : 0 ≤ (2 : ℝ) ^ N * (x ^ i * (y / 2) ^ j) := by positivity
  by_cases li : N ≤ i
  · by_cases lj : N ≤ j
    · calc
        _ ≤ a * b * (x ^ i * y ^ j) :=
          mul_le_mul_of_nonneg_left
            ((sub_le_self _ rightErr).trans (sub_le_self _ leftErr)) (mul_nonneg ha hb)
        _ = a * x ^ i * (b * y ^ j) := by ring
        _ ≤ u * v := mul_le_mul (hi li) (hj lj) (by positivity) hu
    · have h := mul_le_mul_of_nonneg_left (small_power hy (le_of_not_ge lj))
        (pow_nonneg hx.le i)
      rw [mul_left_comm (x ^ i) ((2 : ℝ) ^ N)] at h
      exact (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg ha hb)
        (sub_nonpos.mpr ((sub_le_self _ leftErr).trans h))).trans (mul_nonneg hu hv)
  · have h := mul_le_mul_of_nonneg_right (small_power hx (le_of_not_ge li))
      (pow_nonneg hy.le j)
    rw [mul_assoc ((2 : ℝ) ^ N)] at h
    exact (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg ha hb)
      ((sub_le_self _ rightErr).trans (sub_nonpos.mpr h))).trans (mul_nonneg hu hv)

private lemma binomial_bound {f g h : ℕ → ℕ} {x y a b : ℝ}
    (hx : 0 < x) (hy : 0 < y) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (N : ℕ) (hf : ∀ i ≥ N, a * x ^ i ≤ (f i : ℝ))
    (hg : ∀ j ≥ N, b * y ^ j ≤ (g j : ℝ))
    (n : ℕ) (hs : (∑ i ∈ Finset.range (n + 1),
      (f i : ℝ) * g (n - i) * n.choose i) ≤ (h n : ℝ)) :
    a * b * ((x + y) ^ n - 2 ^ N * (x / 2 + y) ^ n -
      2 ^ N * (x + y / 2) ^ n) ≤ (h n : ℝ) := by
  refine le_trans ?_ hs
  rw [add_pow x y, add_pow (x / 2) y, add_pow x (y / 2),
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hw := weight_bound hx hy ha hb (show 0 ≤ (f i : ℝ) by positivity)
    (show 0 ≤ (g (n - i) : ℝ) by positivity) (hf i) (hg (n - i))
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hw
    (show 0 ≤ (n.choose i : ℝ) by positivity))
  ring

private lemma eventual_product {f g h : ℕ → ℕ} {x y a b : ℝ}
    (hx : 0 < x) (hy : 0 < y) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : ∀ᶠ i in atTop, a < (f i : ℝ) / x ^ i)
    (hg : ∀ᶠ j in atTop, b < (g j : ℝ) / y ^ j)
    (hs : ∀ n : ℕ, (∑ i ∈ Finset.range (n + 1),
      (f i : ℝ) * g (n - i) * n.choose i) ≤ (h n : ℝ)) :
    ∀ t < a * b, ∀ᶠ n in atTop, t < (h n : ℝ) / (x + y) ^ n := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hf.and hg)
  have hxy := add_pos hx hy
  have hl := tendsto_pow_atTop_nhds_zero_of_lt_one
    (show 0 ≤ (x / 2 + y) / (x + y) by positivity) ((div_lt_one hxy).2 (by linarith only [hx]))
  have hr := tendsto_pow_atTop_nhds_zero_of_lt_one
    (show 0 ≤ (x + y / 2) / (x + y) by positivity) ((div_lt_one hxy).2 (by linarith only [hy]))
  have ht : Tendsto (fun n : ℕ => a * b * (1 -
      2 ^ N * ((x / 2 + y) / (x + y)) ^ n -
      2 ^ N * ((x + y / 2) / (x + y)) ^ n)) atTop (𝓝 (a * b)) := by
    simpa only [mul_zero, sub_zero, mul_one] using
      (((tendsto_const_nhds (x := (1 : ℝ))).sub (hl.const_mul ((2 : ℝ) ^ N))).sub
        (hr.const_mul ((2 : ℝ) ^ N))).const_mul (a * b)
  intro t ht'
  filter_upwards [ht.eventually (eventually_gt_nhds ht')] with n hn
  have hbin := binomial_bound (f := f) (g := g) (h := h) hx hy ha hb N
    (fun i hi => (le_div_iff₀ (pow_pos hx i)).mp (hN i hi).1.le)
    (fun j hj => (le_div_iff₀ (pow_pos hy j)).mp (hN j hj).2.le) n (hs n)
  have hdiv := div_le_div_of_nonneg_right hbin (pow_pos hxy n).le
  rw [mul_div_assoc, sub_div, sub_div, div_self (pow_pos hxy n).ne',
    mul_div_assoc, mul_div_assoc, ← div_pow, ← div_pow] at hdiv
  exact lt_of_lt_of_le hn hdiv

/- First normalize by x + y. If z were smaller, the power bound would force
the normalized sequence to zero, contradicting the positive product bound. -/
private lemma combine_rates {f g h : ℕ → ℕ} {x y z C : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hu : z ≤ x + y)
    (hpow : ∀ n, (h n : ℝ) ≤ z ^ n)
    (hs : ∀ n : ℕ, (∑ i ∈ Finset.range (n + 1),
      (f i : ℝ) * g (n - i) * n.choose i) ≤ (h n : ℝ))
    (hf : Real.exp (-C * x) ≤ liminf (fun n => (f n : ℝ) / x ^ n) atTop)
    (hg : Real.exp (-C * y) ≤ liminf (fun n => (g n : ℝ) / y ^ n) atTop) :
    Real.exp (-C * z) ≤ liminf (fun n => (h n : ℝ) / z ^ n) atTop := by
  have hxy := add_pos hx hy
  have hcap (n : ℕ) : (h n : ℝ) / (x + y) ^ n ≤ (z / (x + y)) ^ n := by
    rw [div_pow]
    exact div_le_div_of_nonneg_right (hpow n) (pow_pos hxy n).le
  have hupper : IsBoundedUnder (· ≤ ·) atTop (fun n => (h n : ℝ) / (x + y) ^ n) :=
    isBoundedUnder_of_eventually_le (a := 1) (Eventually.of_forall fun n =>
      (div_le_one (pow_pos hxy n)).2 ((hpow n).trans (pow_le_pow_left₀ hz.le hu n)))
  have hlow : ∀ᶠ n in atTop, 0 ≤ (h n : ℝ) / (x + y) ^ n :=
    Eventually.of_forall fun _ => by positivity
  have hprod : Real.exp (-C * x) * Real.exp (-C * y) ≤
      liminf (fun n => (h n : ℝ) / (x + y) ^ n) atTop := by
    apply mul_le_of_forall_lt_of_nonneg (Real.exp_pos _).le
      (le_liminf_of_le hupper.isCoboundedUnder_ge hlow)
    intro a ha ha' b hb hb'
    refine (le_liminf_iff hupper.isCoboundedUnder_ge
      (isBoundedUnder_of_eventually_ge hlow)).2 ?_
    refine eventual_product (f := f) (g := g) (h := h) hx hy ha hb ?_ ?_ hs
    · exact eventually_lt_of_lt_liminf (ha'.trans_le hf)
        (isBoundedUnder_of_eventually_ge (a := 0) (Eventually.of_forall fun _ => by positivity))
    · exact eventually_lt_of_lt_liminf (hb'.trans_le hg)
        (isBoundedUnder_of_eventually_ge (a := 0) (Eventually.of_forall fun _ => by positivity))
  have heq : z = x + y := by
    refine le_antisymm hu (le_of_not_gt ?_)
    intro hlt
    have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hz.le hxy.le)
      ((div_lt_one hxy).2 hlt)
    have hpos := (mul_pos (Real.exp_pos _) (Real.exp_pos _)).trans_le hprod
    obtain ⟨t, ht₀, ht₁⟩ := exists_between hpos
    obtain ⟨n, hn, hn'⟩ := ((eventually_lt_of_lt_liminf ht₁
      (isBoundedUnder_of_eventually_ge hlow)).and
        (ht.eventually (eventually_lt_nhds ht₀))).exists
    exact (hn.trans_le (hcap n)).not_ge hn'.le
  rw [heq, mul_add, Real.exp_add]
  exact hprod

def H1 : Prop :=
  ∀ (f : ℕ → ℕ) (M : ℕ), 1 ≤ f 1 →
    (∀ i j, f i * f j ≤ f (i + j)) → (∀ n, f n ≤ M ^ n) →
    let L := limUnder atTop (fun n : ℕ => (f n : ℝ) ^ ((1 : ℝ) / (n : ℝ)))
    0 < L ∧ ∀ n, (f n : ℝ) ≤ L ^ n

def H2 : Prop :=
  ∀ (p : ℕ), p.Prime →
    ∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k p] (G : Type) [Group G]
      (V : Type) [AddCommGroup V] [Module k V] [FiniteDimensional k V]
      (ρ : Representation k G V), 1 ≤ d ρ p 1 →
      (∀ i j, d ρ p i * d ρ p j ≤ d ρ p (i + j)) ∧
      (∀ n, d ρ p n ≤ Module.finrank k V ^ n) ∧
      ∃ (U : Submodule k V) (σ : Representation k G U),
        IsIndecSub σ 1 ⊤ ∧ ¬ p ∣ Module.finrank k U ∧ d σ p 1 = 1 ∧
        (∀ (s : G) (u : U), (σ s u : V) = ρ s (u : V)) ∧
        (d ρ p = d σ p ∨
          ∃ (W : Submodule k V) (τ : Representation k G W),
            IsCompl U W ∧ (∀ (s : G) (w : W), (τ s w : V) = ρ s (w : V)) ∧
            1 ≤ d τ p 1 ∧ d τ p 1 < d ρ p 1 ∧
            ∀ n : ℕ, (∑ i ∈ Finset.range (n + 1),
              (d σ p i : ℝ) * d τ p (n - i) * n.choose i) ≤ (d ρ p n : ℝ))

def H3 : Prop :=
  ∀ (p : ℕ), p.Prime →
    ∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k p] (G : Type) [Group G]
      (V : Type) [AddCommGroup V] [Module k V] [FiniteDimensional k V]
      (ρ : Representation k G V) (U W : Submodule k V)
      (σ : Representation k G U) (τ : Representation k G W),
      IsCompl U W →
      (∀ (s : G) (u : U), (σ s u : V) = ρ s (u : V)) →
      (∀ (s : G) (w : W), (τ s w : V) = ρ s (w : V)) →
      1 ≤ d σ p 1 → 1 ≤ d τ p 1 → delta ρ p ≤ delta σ p + delta τ p

def H4 : Prop :=
  ∀ (p : ℕ), p.Prime → ∃ C : ℝ,
    ∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k p] (G : Type) [Group G]
      (V : Type) [AddCommGroup V] [Module k V] [FiniteDimensional k V]
      (ρ : Representation k G V), IsIndecSub ρ 1 ⊤ → ¬ p ∣ Module.finrank k V →
      Real.exp (-C * delta ρ p) ≤ cconst ρ p

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_arxiv_2301_09804.main := by
  intro hlim hsplit hadd hblock p hp
  obtain ⟨C, hC⟩ := hblock p hp
  refine ⟨C, ?_⟩
  intro k _ _ _ G _
  have aux : ∀ m : ℕ, ∀ (V : Type) [AddCommGroup V] [Module k V] [FiniteDimensional k V]
      (ρ : Representation k G V), 1 ≤ d ρ p 1 → d ρ p 1 ≤ m →
      0 < delta ρ p ∧ Real.exp (-C * delta ρ p) ≤ cconst ρ p := by
    intro m
    induction m with
    | zero =>
      intro V _ _ _ ρ hs hm
      exact False.elim (Nat.not_succ_le_zero 0 (hs.trans hm))
    | succ m ih =>
      intro V _ _ _ ρ hs hm
      obtain ⟨hmul, hdim, U, σ, hind, hdimU, hone, hU, hrest⟩ :=
        hsplit p hp k G V ρ hs
      obtain ⟨hpos, hpow⟩ := hlim (d ρ p) (Module.finrank k V) hs hmul hdim
      refine ⟨hpos, ?_⟩
      have hσ := hC k G U σ hind hdimU
      rcases hrest with heq | ⟨W, τ, hcomp, hW, ht, hlt, hsum⟩
      · unfold cconst delta
        rw [heq]
        exact hσ
      · have hsU : 1 ≤ d σ p 1 := hone.ge
        obtain ⟨hmulU, hboundU, _⟩ := hsplit p hp k G U σ hsU
        have hposU := (hlim (d σ p) (Module.finrank k U) hsU hmulU hboundU).1
        obtain ⟨hposW, hτ⟩ := ih W τ ht (Nat.le_of_lt_succ (hlt.trans_le hm))
        have hu := hadd p hp k G V ρ U W σ τ hcomp hU hW hsU ht
        exact combine_rates (f := d σ p) (g := d τ p) (h := d ρ p)
          (x := delta σ p) (y := delta τ p) (z := delta ρ p) (C := C)
          hposU hposW hpos hu hpow hsum hσ hτ
  intro V _ _ _ ρ hs
  have he := (aux (d ρ p 1) V ρ hs le_rfl).2
  refine ⟨(Real.exp_pos _).trans_le he, ?_⟩
  have hlog := Real.log_le_log (Real.exp_pos _) he
  rw [Real.log_exp, neg_mul] at hlog
  rw [Real.log_inv]
  exact neg_le.mp hlog

end OMA.R_arxiv_2301_09804_R2
