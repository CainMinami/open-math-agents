import OMAStatements.S_mo_345726_c2

open OMA.S_mo_345726_c2 Finset
open scoped Classical

namespace QuadraticCount

variable {d : ℕ} {x y : ℝ}

private def Rep (d : ℕ) (x : ℝ) : Prop :=
  ∃ a b : ℤ, NormOneOrNeg d a b ∧ x = value d a b

/- 模 2 的范数方程保证乘积的两个坐标仍可除以 2。 -/
private lemma parity {a b : ℤ} (h : NormOneOrNeg d a b) :
    (a : ZMod 2) = (d : ZMod 2) * b := by
  have key : ∀ u v w : ZMod 2, u^2 - w * v^2 = 4 ∨ u^2 - w * v^2 = -4 →
      u = w * v := by decide
  apply key
  rcases h with h | h
  · left
    simpa only [Int.cast_sub, Int.cast_pow, Int.cast_mul, Int.cast_natCast,
      Int.cast_ofNat] using congrArg (fun z : ℤ => (z : ZMod 2)) h
  · right
    simpa only [Int.cast_sub, Int.cast_pow, Int.cast_mul, Int.cast_natCast,
      Int.cast_neg, Int.cast_ofNat] using congrArg (fun z : ℤ => (z : ZMod 2)) h

private lemma rep_mul (hx : Rep d x) (hy : Rep d y) : Rep d (x*y) := by
  obtain ⟨a,b,ha,rfl⟩ := hx
  obtain ⟨c,e,hc,rfl⟩ := hy
  have htwo : (2 : ZMod 2) = 0 := by decide
  have hm : (2 : ℤ) ∣ a*c + (d : ℤ)*b*e := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
    push_cast
    rw [parity ha, parity hc]
    have hd : (d : ZMod 2)^2 = (d : ZMod 2) := by
      exact (by decide : ∀ z : ZMod 2, z^2 = z) _
    linear_combination (b * (e : ZMod 2)) * hd + ((d : ZMod 2)*b*e) * htwo
  have hn : (2 : ℤ) ∣ a*e+b*c := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
    push_cast
    rw [parity ha, parity hc]
    linear_combination ((d : ZMod 2)*b*e) * htwo
  obtain ⟨m,hm⟩ := hm
  obtain ⟨n,hn⟩ := hn
  refine ⟨m,n,?_,?_⟩
  · have eq : 4 * (m^2 - (d : ℤ)*n^2) =
        (a^2 - (d : ℤ)*b^2)*(c^2 - (d : ℤ)*e^2) := by
      calc
        _ = (2*m)^2 - (d : ℤ)*(2*n)^2 := by ring
        _ = _ := by rw [← hm, ← hn]; ring
    unfold NormOneOrNeg
    rcases ha with ha|ha <;> rcases hc with hc|hc <;> rw [ha,hc] at eq <;> omega
  · have hm' : (a : ℝ)*c + d*(b : ℝ)*e = 2*m := by exact_mod_cast hm
    have hn' : (a : ℝ)*e + b*(c : ℝ) = 2*n := by exact_mod_cast hn
    unfold value
    linear_combination hm'/4 + Real.sqrt d * hn'/4 +
      (b : ℝ)*e/4 * Real.sq_sqrt (Nat.cast_nonneg d)

private lemma norm_real {a b : ℤ} (h : NormOneOrNeg d a b) :
    (a : ℝ)^2 - (b * Real.sqrt d)^2 = 4 ∨
    (a : ℝ)^2 - (b * Real.sqrt d)^2 = -4 := by
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d), mul_comm ((b : ℝ)^2)]
  unfold NormOneOrNeg at h
  exact_mod_cast h

private lemma rep_inv (hx : Rep d x) : Rep d x⁻¹ := by
  obtain ⟨a,b,h,rfl⟩ := hx
  rcases norm_real h with h'|h'
  · refine ⟨a,-b,by simpa [NormOneOrNeg] using h,?_⟩
    apply inv_eq_of_mul_eq_one_right
    unfold value
    push_cast
    linear_combination h'/4
  · refine ⟨-a,b,by simpa [NormOneOrNeg] using h,?_⟩
    apply inv_eq_of_mul_eq_one_right
    unfold value
    push_cast
    linear_combination -h'/4

private lemma rep_pow (hx : Rep d x) (n : ℕ) : Rep d (x^n) := by
  induction n with
  | zero => exact ⟨2,0, by left; norm_num, by simp [value]⟩
  | succ n ih => rw [pow_succ]; exact rep_mul ih hx

/- 共轭 u 满足 xu = ±1。由 |u| < 1 得到整数坐标的正性和搜索界。 -/
private lemma coords (hd : 8 ≤ d) (hx : PositiveUnit d x) :
    ∃ a b : ℤ, 1 ≤ a ∧ 1 ≤ b ∧ (a : ℝ) < 2*x ∧ (b : ℝ) < 2*x ∧
      NormOneOrNeg d a b ∧ x = value d a b ∧
      ∃ u : ℝ, u = a - x ∧ u^2 < 1 ∧ (x*u = 1 ∨ x*u = -1) ∧
        (b : ℝ)^2 * d = (x-u)^2 := by
  obtain ⟨hx,a,b,h,he⟩ := hx
  unfold value at he
  let u : ℝ := a - x
  have ha : (a : ℝ) = x+u := by unfold u; ring
  have hb : (b : ℝ)*Real.sqrt d = x-u := by unfold u; linarith
  have hu : x*u = 1 ∨ x*u = -1 := by
    have hh := norm_real h
    rw [ha,hb] at hh
    rcases hh with h'|h'
    · left; linear_combination h'/4
    · right; linear_combination h'/4
  have lo : -1 < u := by
    by_contra! h'
    rcases hu with hu|hu <;> nlinarith
  have hi : u < 1 := by
    by_contra! h'
    rcases hu with hu|hu <;> nlinarith
  have hr : 1 ≤ Real.sqrt d := by
    have hd' : (8 : ℝ) ≤ d := by exact_mod_cast hd
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg d), Real.sqrt_nonneg (d : ℝ)]
  have hap : (0 : ℝ) < a := by linarith
  have hbp : (0 : ℝ) < b := by
    by_contra! h'
    nlinarith [Real.sqrt_nonneg (d : ℝ)]
  refine ⟨a,b,?_,?_,by linarith,by nlinarith,h,he,u,rfl,by nlinarith,hu,?_⟩
  · exact Int.add_one_le_of_lt (by exact_mod_cast hap : (0 : ℤ) < a)
  · exact Int.add_one_le_of_lt (by exact_mod_cast hbp : (0 : ℤ) < b)
  · rw [← hb, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]

/- 当 d ≥ 8 时，d ≤ (x − u)² 先给出 x² > 5，再给出 d < 7x²/5。 -/
private lemma estimates (hd : 8 ≤ d) (hx : PositiveUnit d x) :
    (d : ℝ)^2 < x^5 ∧ x ≠ d ∧
      (x^2 < d → ∃ a : ℕ, d = a^2 + 4) := by
  obtain ⟨a,b,ha,hb,_,_,_,_,u,hu,hu2,hxu,he⟩ := coords hd hx
  have h1 := hx.1
  have hd' : (8 : ℝ) ≤ d := by exact_mod_cast hd
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hle : (d : ℝ) ≤ (x-u)^2 := by
    rw [← he]
    exact le_mul_of_one_le_left (by positivity) (by nlinarith)
  have hbig : 5 < x^2 := by rcases hxu with hxu|hxu <;> nlinarith
  have h2 : 2 < x := by nlinarith
  refine ⟨?_,?_,?_⟩
  · have hu' : u^2 < 1/4 := by
      have h1' : -1/2 < u := by
        by_contra! h'
        rcases hxu with hxu|hxu <;> nlinarith
      have h2' : u < 1/2 := by
        by_contra! h'
        rcases hxu with hxu|hxu <;> nlinarith
      nlinarith
    have hdx : (d : ℝ) < 7/5 * x^2 := by rcases hxu with hxu|hxu <;> nlinarith
    have hs := (sq_lt_sq₀ (Nat.cast_nonneg d) (by positivity)).2 hdx
    nlinarith only [hs, mul_lt_mul_of_pos_right h2 (show 0 < x^4 by positivity),
      show 0 < x^4 by positivity]
  · intro hx'
    have hz : ((a : ℝ) - d)^2 < 1 := by rw [← hx', ← hu]; exact hu2
    have hz' : (a - (d : ℤ))^2 < 1 := by exact_mod_cast hz
    have heq : a = (d : ℤ) := by
      rcases lt_trichotomy a (d : ℤ) with hh|hh|hh
      · nlinarith [show a + 1 ≤ (d : ℤ) by omega]
      · exact hh
      · nlinarith [show (d : ℤ) + 1 ≤ a by omega]
    rw [heq, Int.cast_natCast, hx', sub_self] at hu
    rcases hxu with hxu|hxu <;> simp [hu] at hxu
  · intro hs
    have hb1 : b = 1 := by
      by_contra hne
      have hb2 : (2 : ℝ) ≤ b := by exact_mod_cast (show (2 : ℤ) ≤ b by omega)
      have h4 : 4 * (d : ℝ) ≤ (x-u)^2 := by
        rw [← he]
        exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      rcases hxu with hxu|hxu <;> nlinarith
    subst b
    refine ⟨a.toNat, ?_⟩
    have han : (a.toNat : ℤ) = a := Int.toNat_of_nonneg (by omega)
    have hh : (d : ℤ) = (a.toNat : ℤ)^2 + 4 := by
      rw [han]
      rcases hxu with hxu|hxu
      · exfalso; nlinarith
      · have hreal : (a : ℝ)^2 - d = -4 := by
          norm_num at he
          rw [show (a : ℝ) = x + u by linarith]
          nlinarith
        have hint : a^2 - (d : ℤ) = -4 := by exact_mod_cast hreal
        omega
    exact_mod_cast hh

private lemma small_unit (hd : 5 ≤ d) (ha : ∃ a : ℕ, d = a^2 + 4) :
    ∃ x, PositiveUnit d x ∧ x^2 < d := by
  obtain ⟨a,rfl⟩ := ha
  have h : a ≠ 0 := by intro h; simp [h] at hd
  let r := Real.sqrt ((a^2+4 : ℕ) : ℝ)
  have hr : r^2 = (a : ℝ)^2 + 4 := by
    unfold r
    rw [Real.sq_sqrt (by positivity)]
    push_cast
    rfl
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hap : (0 : ℝ) < a := by positivity
  have he : value (a^2+4) a 1 = ((a : ℝ)+r)/2 := by
    unfold value
    rw [Int.cast_one, one_mul, Int.cast_natCast]
  refine ⟨value (a^2+4) a 1, ⟨?_,a,1,?_,rfl⟩,?_⟩
  · rw [he]; nlinarith
  · right; push_cast; ring
  · rw [he]
    push_cast
    nlinarith [show (a : ℝ) < r by nlinarith, sq_nonneg (r - (a : ℝ))]

private noncomputable def window (d k : ℕ) : Finset ℝ :=
  (pellValues d).filter fun z => 1 < z ∧ z ^ k < (d : ℝ)^2

private lemma mem_window (hd : 8 ≤ d) {k : ℕ} (hk : 1 ≤ k) :
    x ∈ window d k ↔ PositiveUnit d x ∧ x^k < (d : ℝ)^2 := by
  constructor
  · intro h
    obtain ⟨hm,hx,hl⟩ := mem_filter.mp h
    obtain ⟨⟨a,b⟩,hp,rfl⟩ := mem_image.mp hm
    exact ⟨⟨hx,a,b,(mem_filter.mp hp).2,rfl⟩,hl⟩
  · rintro ⟨hx,hl⟩
    have hlt : x < (d : ℝ)^2 := by
      simpa using lt_of_le_of_lt (pow_le_pow_right₀ hx.1.le hk) hl
    obtain ⟨a,b,ha,hb,ha',hb',hn,he,_⟩ := coords hd hx
    have ha'' : a ≤ 2*(d : ℤ)^2 := by
      exact_mod_cast (show (a : ℝ) ≤ 2*(d : ℝ)^2 by linarith)
    have hb'' : b ≤ 2*(d : ℤ)^2 := by
      exact_mod_cast (show (b : ℝ) ≤ 2*(d : ℝ)^2 by linarith)
    refine mem_filter.mpr ⟨?_,hx.1,hl⟩
    exact mem_image.mpr ⟨(a,b),mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_Icc.mpr ⟨ha,ha''⟩,mem_Icc.mpr ⟨hb,hb''⟩⟩,hn⟩,he.symm⟩

/- 取 εⁿ ≤ x < εⁿ⁺¹。若左侧严格，则 x/εⁿ 与 ε 的最小性矛盾。 -/
private lemma generated {ε : ℝ} (hε : IsLeast {z | PositiveUnit d z} ε)
    (hx : PositiveUnit d x) : ∃ n : ℕ, 1 ≤ n ∧ x = ε^n := by
  have hu : PositiveUnit d ε := hε.1
  obtain ⟨n,hn,hn'⟩ := exists_nat_pow_near hx.1.le hu.1
  have hp : 0 < ε^n := pow_pos (lt_trans zero_lt_one hu.1) _
  have he : x = ε^n := by
    by_contra hne
    have hdiv : PositiveUnit d (x/ε^n) := by
      refine ⟨(one_lt_div hp).2 (lt_of_le_of_ne hn (Ne.symm hne)),?_⟩
      rw [div_eq_mul_inv]
      exact rep_mul hx.2 (rep_inv (rep_pow hu.2 n))
    have hh := (le_div_iff₀ hp).mp (hε.2 hdiv)
    rw [pow_succ, mul_comm] at hn'
    exact (not_lt_of_ge hh) hn'
  refine ⟨n,?_,he⟩
  by_contra! h
  rw [show n = 0 by omega, pow_zero] at he
  exact (ne_of_gt hx.1) he

private def multiples (m k : ℕ) : Finset ℕ :=
  (Icc 1 4).filter fun n => n*k < m

private lemma window_card (hd : 8 ≤ d) {ε : ℝ} (he : IsLeast {x | PositiveUnit d x} ε)
    {m : ℕ} (hm : m ≤ 5) (cut : ∀ n : ℕ, ε^n < (d : ℝ)^2 ↔ n < m)
    (k : ℕ) (hk : 1 ≤ k) :
    (window d k).card = (multiples m k).card := by
  have hu : PositiveUnit d ε := he.1
  have hs : window d k = (multiples m k).image fun n => ε^n := by
    ext z
    rw [mem_window hd hk, mem_image]
    constructor
    · rintro ⟨hz,hz'⟩
      obtain ⟨n,hn,rfl⟩ := generated he hz
      rw [← pow_mul, cut] at hz'
      have hn' : n ≤ n*k := Nat.le_mul_of_pos_right n hk
      exact ⟨n,mem_filter.mpr ⟨mem_Icc.mpr ⟨hn,by omega⟩,hz'⟩,rfl⟩
    · rintro ⟨n,hn,rfl⟩
      obtain ⟨hb,hl⟩ := mem_filter.mp hn
      have hn' := (mem_Icc.mp hb).1
      exact ⟨⟨one_lt_pow₀ hu.1 (by omega), rep_pow hu.2 n⟩,
        by rw [← pow_mul, cut]; exact hl⟩
  rw [hs, card_image_of_injective]
  exact (show StrictMono (fun n : ℕ => ε^n) from
    fun _ _ h => pow_lt_pow_right₀ hu.1 h).injective

/- m 是第一个越过严格上界的指数。对 m = 2, 3, 4, 5 逐一消去重复幂。 -/
private lemma arithmetic (m : ℕ) (hl : 2 ≤ m) (hh : m ≤ 5) :
    (if 2 < m then 0 else 1) + 2 * (multiples m 2).card + (multiples m 3).card =
    (multiples m 1).card + (if 4 < m then 1 else 0) := by
  interval_cases m <;> decide

/- 只在窗口非空时构造最小单位，无需预设 Pell 方程有解。 -/
private lemma least_below (hd : 8 ≤ d)
    (ht : ∃ x, PositiveUnit d x ∧ x < (d : ℝ)^2) :
    ∃ ε, IsLeast {x | PositiveUnit d x} ε ∧ ε < (d : ℝ)^2 := by
  have hmem : ∀ x, x ∈ window d 1 ↔ PositiveUnit d x ∧ x < (d : ℝ)^2 :=
    fun x => by rw [mem_window hd le_rfl, pow_one]
  obtain ⟨x,hx⟩ := ht
  have hne : (window d 1).Nonempty := ⟨x,(hmem x).2 hx⟩
  let ε := (window d 1).min' hne
  have he := (hmem ε).1 (min'_mem _ hne)
  refine ⟨ε,⟨he.1,?_⟩,he.2⟩
  intro z hz
  by_cases h : z < (d : ℝ)^2
  · exact min'_le _ z ((hmem z).2 ⟨hz,h⟩)
  · exact he.2.le.trans (le_of_not_gt h)

private lemma local_count (hd : 8 ≤ d) :
    (if Moderate d then 1 else 0) + 2 * (window d 2).card + (window d 3).card =
    (window d 1).card + (if ∃ a : ℕ, d = a^2 + 4 then 1 else 0) := by
  have hd' : (8 : ℝ) ≤ d := by exact_mod_cast hd
  by_cases ht : ∃ x, PositiveUnit d x ∧ x < (d : ℝ)^2
  · obtain ⟨ε,he,hlt⟩ := least_below hd ht
    have hu : PositiveUnit d ε := he.1
    have hp : 0 < ε := lt_trans zero_lt_one hu.1
    obtain ⟨h5,hne,hform⟩ := estimates hd hu
    have hex : ∃ n : ℕ, (d : ℝ)^2 ≤ ε^n := ⟨5,h5.le⟩
    let m := Nat.find hex
    have hm : m ≤ 5 := Nat.find_min' hex h5.le
    have cut (n : ℕ) : ε^n < (d : ℝ)^2 ↔ n < m := by
      constructor
      · intro h
        by_contra! h'
        exact h.not_ge ((Nat.find_spec hex).trans (pow_le_pow_right₀ hu.1.le h'))
      · intro h
        exact lt_of_not_ge (Nat.find_min hex h)
    have hm' : 2 ≤ m := (cut 1).mp (by simpa)
    have hmod : Moderate d ↔ ¬ 2 < m := by
      rw [← cut, sq_lt_sq₀ hp.le (by positivity), not_lt]
      constructor
      · rintro ⟨z,hz,hz',_⟩
        exact hz'.le.trans (hz.2 he.1)
      · intro h
        exact ⟨ε,he,lt_of_le_of_ne h (Ne.symm hne),hlt⟩
    have hcorr : (∃ a : ℕ, d = a^2 + 4) ↔ 4 < m := by
      rw [← cut, show ε^4 = (ε^2)^2 by ring, sq_lt_sq₀ (sq_nonneg ε) (by positivity)]
      refine ⟨?_,hform⟩
      intro ha
      obtain ⟨z,hz,hz'⟩ := small_unit (by omega : 5 ≤ d) ha
      exact lt_of_le_of_lt (pow_le_pow_left₀ hp.le (he.2 hz) 2) hz'
    simp only [hmod, ite_not, hcorr, window_card hd he hm cut 1 le_rfl,
      window_card hd he hm cut 2 (by decide), window_card hd he hm cut 3 (by decide)]
    exact arithmetic m hm' hm
  · have hmod : ¬ Moderate d := by
      rintro ⟨z,hz,_,hz'⟩
      exact ht ⟨z,hz.1,hz'⟩
    have hcorr : ¬ ∃ a : ℕ, d = a^2 + 4 := by
      intro ha
      obtain ⟨z,hz,hz'⟩ := small_unit (by omega : 5 ≤ d) ha
      exact ht ⟨z,hz,by nlinarith [hz.1]⟩
    have hempty (k : ℕ) (hk : 1 ≤ k) : window d k = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro z hz
      obtain ⟨hu,hl⟩ := (mem_window hd hk).mp hz
      apply ht
      exact ⟨z,hu,by simpa using lt_of_le_of_lt (pow_le_pow_right₀ hu.1.le hk) hl⟩
    simp [hmod,hcorr,hempty 1 le_rfl,hempty 2 (by decide),hempty 3 (by decide)]

private lemma moderate_ge (hf : Fundamental d) (hm : Moderate d) : 8 ≤ d := by
  have hne : d ≠ 5 := by
    intro h
    subst d
    obtain ⟨z,hz,hz'⟩ := small_unit (d := 5) le_rfl ⟨1,by decide⟩
    obtain ⟨ε,he,hl,_⟩ := hm
    have hle := he.2 hz
    norm_num at hl hz'
    nlinarith
  rcases hf with ⟨h,⟨h1,_⟩|⟨m,h2,h3,_⟩⟩ <;> omega

private lemma original (X : ℕ) :
    count X = (((Icc 8 X).filter Fundamental).filter Moderate).card := by
  unfold count
  congr 1
  ext d
  simp only [mem_filter, mem_Icc]
  constructor
  · rintro ⟨⟨_,h⟩,hf,hm⟩
    exact ⟨⟨⟨moderate_ge hf hm,h⟩,hf⟩,hm⟩
  · rintro ⟨⟨⟨hl,h⟩,hf⟩,hm⟩
    exact ⟨⟨by omega,h⟩,hf,hm⟩

private lemma error_bound (X : ℕ) : correction X ≤ Nat.sqrt X := by
  let s := ((Icc 8 X).filter Fundamental).filter fun d => ∃ a : ℕ, d = a^2 + 4
  have hs : s ⊆ (Icc 1 (Nat.sqrt X)).image (fun a => a^2 + 4) := by
    intro d hd
    obtain ⟨hd,a,rfl⟩ := mem_filter.mp hd
    obtain ⟨hl,hu⟩ := mem_Icc.mp (mem_filter.mp hd).1
    refine mem_image.mpr ⟨a,mem_Icc.mpr ⟨?_,Nat.le_sqrt.mpr ?_⟩,rfl⟩
    · by_contra! h
      rw [show a = 0 by omega] at hl
      norm_num at hl
    · rw [← sq]; omega
  exact (card_le_card hs).trans (card_image_le.trans (by rw [Nat.card_Icc]; omega))

private theorem formula (X : ℕ) :
    count X + 2 * pellCount X 2 + pellCount X 3 = pellCount X 1 + correction X ∧
    correction X ≤ Nat.sqrt X := by
  refine ⟨?_, error_bound X⟩
  rw [original]
  unfold pellCount correction
  rw [card_filter Moderate, card_filter (fun d => ∃ a : ℕ, d = a^2 + 4),
    mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro d hd
  exact local_count (mem_Icc.mp (mem_filter.mp hd).1).1

end QuadraticCount

theorem OMA.solution : type_of% @OMA.S_mo_345726_c2.main := QuadraticCount.formula

