import OMAStatements.S_mo_444674_c2

namespace OMA.P444674c2

open Matrix Complex

noncomputable def pt {n : ℕ} (ev y₀ : Fin n → ℂ) (t : ℂ) : Fin n → ℂ :=
  fun i => Complex.exp (t * ev i) * y₀ i

def TY {n : ℕ} (a : Fin n → ℤ) (y₀ : Fin n → ℂ) : Set (Fin n → ℂ) :=
  {y | (∀ i, y i ≠ 0) ∧ ∏ i, y i ^ a i = ∏ i, y₀ i ^ a i}

def PY {n : ℕ} (a : Fin n → ℤ) (y₀ : Fin n → ℂ) : Set (Fin n → ℂ) :=
  {y | (∏ i, y i ^ (a i).toNat) * (∏ i, y₀ i ^ (-a i).toNat) =
    (∏ i, y₀ i ^ (a i).toNat) * ∏ i, y i ^ (-a i).toNat}

theorem prod_exp_mul {n : ℕ} (a : Fin n → ℤ) (s y₀ : Fin n → ℂ) :
    ∏ i, (Complex.exp (s i) * y₀ i) ^ a i =
      Complex.exp (∑ i, (a i : ℂ) * s i) * ∏ i, y₀ i ^ a i := by
  rw [Complex.exp_sum]
  simp only [mul_zpow, Finset.prod_mul_distrib, Complex.exp_int_mul]

theorem memT_iff {n : ℕ} (a : Fin n → ℤ) (s y₀ : Fin n → ℂ) (h₀ : ∀ i, y₀ i ≠ 0) :
    (fun i => Complex.exp (s i) * y₀ i) ∈ TY a y₀ ↔
      Complex.exp (∑ i, (a i : ℂ) * s i) = 1 := by
  have hp : ∏ i, y₀ i ^ a i ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (h₀ i)
  simp only [TY, Set.mem_ofPred_eq, prod_exp_mul]
  constructor
  · rintro ⟨-, h⟩
    exact (mul_eq_right₀ hp).mp h
  · intro h
    exact ⟨fun i => mul_ne_zero (Complex.exp_ne_zero _) (h₀ i), by rw [h, one_mul]⟩

theorem as_exp {n : ℕ} (y y₀ : Fin n → ℂ) (h₀ : ∀ i, y₀ i ≠ 0) (hy : ∀ i, y i ≠ 0) :
    y = fun i => Complex.exp (Complex.log (y i / y₀ i)) * y₀ i := by
  funext i
  rw [Complex.exp_log (div_ne_zero (hy i) (h₀ i)), div_mul_cancel₀ _ (h₀ i)]

theorem orb_sub {n : ℕ} (ev y₀ : Fin n → ℂ) (a : Fin n → ℤ) (h₀ : ∀ i, y₀ i ≠ 0)
    (hrel : ∑ i, (a i : ℂ) * ev i = 0) : Set.range (pt ev y₀) ⊆ TY a y₀ := by
  rintro _ ⟨t, rfl⟩
  have := (memT_iff a (fun i => t * ev i) y₀ h₀).mpr (by
    have : ∑ i, (a i : ℂ) * (t * ev i) = t * ∑ i, (a i : ℂ) * ev i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [this, hrel, mul_zero, Complex.exp_zero])
  exact this

theorem zpow_split (z : ℂ) (k : ℤ) : z ^ k = z ^ k.toNat / z ^ (-k).toNat := by
  rcases Int.eq_nat_or_neg k with ⟨m, rfl | rfl⟩
  · simp
  · simp [_root_.zpow_neg]

theorem prod_split {n : ℕ} (a : Fin n → ℤ) (y : Fin n → ℂ) :
    ∏ i, y i ^ a i = (∏ i, y i ^ (a i).toNat) / ∏ i, y i ^ (-a i).toNat := by
  rw [← Finset.prod_div_distrib]
  exact Finset.prod_congr rfl fun i _ => zpow_split _ _

theorem T_sub_P {n : ℕ} (a : Fin n → ℤ) (y₀ : Fin n → ℂ) (h₀ : ∀ i, y₀ i ≠ 0) :
    TY a y₀ ⊆ PY a y₀ := by
  rintro y ⟨hy, h⟩
  have n1 : ∏ i, y i ^ (-a i).toNat ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hy i)
  have n2 : ∏ i, y₀ i ^ (-a i).toNat ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (h₀ i)
  rw [prod_split, prod_split, div_eq_div_iff n1 n2] at h
  show _ = _
  linear_combination h

theorem P_sub_T {n : ℕ} (a : Fin n → ℤ) (y₀ y : Fin n → ℂ) (h₀ : ∀ i, y₀ i ≠ 0)
    (hy : ∀ i, y i ≠ 0) (h : y ∈ PY a y₀) : y ∈ TY a y₀ := by
  have n1 : ∏ i, y i ^ (-a i).toNat ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hy i)
  have n2 : ∏ i, y₀ i ^ (-a i).toNat ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (h₀ i)
  refine ⟨hy, ?_⟩
  rw [prod_split, prod_split, div_eq_div_iff n1 n2]
  have h' := h
  simp only [PY, Set.mem_ofPred_eq] at h'
  linear_combination h'

/-- An injective real family in the torus level set moving only coordinates `k` and `l`. -/
theorem uncountable_slice {n : ℕ} (a : Fin n → ℤ) (y₀ : Fin n → ℂ) (h₀ : ∀ i, y₀ i ≠ 0)
    (k l : Fin n) (hkl : k ≠ l) :
    ¬ {y | y ∈ TY a y₀ ∧ ∀ i, i ≠ k → i ≠ l → y i = y₀ i}.Countable := by
  obtain ⟨c, hc, hsupp, m, hm⟩ : ∃ c : Fin n → ℤ, ∑ i, a i * c i = 0 ∧
      (∀ i, i ≠ k → i ≠ l → c i = 0) ∧ ∃ m, c m ≠ 0 := by
    by_cases hl : a l = 0
    · refine ⟨Pi.single l 1, ?_, ?_, l, by simp⟩
      · simp [Pi.single_apply, hl]
      · intro i _ hil; simp [Pi.single_apply, hil]
    · refine ⟨Pi.single k (a l) - Pi.single l (a k), ?_, ?_, k, ?_⟩
      · simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, Pi.single_apply,
          mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        ring
      · intro i hik hil; simp [Pi.single_apply, hik, hil]
      · simp [Pi.single_apply, hkl, hl]
  intro hcount
  let g : ℝ → Fin n → ℂ := fun σ i => Complex.exp (((σ * c i : ℝ)) : ℂ) * y₀ i
  have hg : ∀ σ, g σ ∈ {y | y ∈ TY a y₀ ∧ ∀ i, i ≠ k → i ≠ l → y i = y₀ i} := by
    intro σ
    refine ⟨(memT_iff a _ y₀ h₀).mpr ?_, ?_⟩
    · have : ∑ i, (a i : ℂ) * ((σ * c i : ℝ) : ℂ) = ((σ * ((∑ i, a i * c i : ℤ) : ℝ) : ℝ) : ℂ) := by
        push_cast
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [this, hc]; simp
    · intro i hik hil
      simp [g, hsupp i hik hil]
  have hinj : Function.Injective g := by
    intro σ₁ σ₂ h
    have := congrFun h m
    simp only [g] at this
    have e := mul_right_cancel₀ (h₀ m) this
    rw [← Complex.ofReal_exp, ← Complex.ofReal_exp, Complex.ofReal_inj] at e
    have e2 := Real.exp_injective e
    have hm' : (c m : ℝ) ≠ 0 := by exact_mod_cast hm
    exact mul_right_cancel₀ hm' e2
  have : (Set.range g).Countable := hcount.mono (by rintro _ ⟨σ, rfl⟩; exact hg σ)
  have hu : (Set.univ : Set ℝ).Countable := by
    have := (this.image (Function.invFun g))
    refine this.mono ?_
    intro σ _
    exact ⟨g σ, ⟨σ, rfl⟩, Function.leftInverse_invFun hinj σ⟩
  exact Cardinal.not_countable_real hu

theorem countable_slice {n : ℕ} (ev y₀ : Fin n → ℂ) (j : Fin n) (hj : ev j ≠ 0)
    (h₀ : ∀ i, y₀ i ≠ 0) :
    {y | y ∈ Set.range (pt ev y₀) ∧ y j = y₀ j}.Countable := by
  refine (Set.countable_range fun m : ℤ => pt ev y₀ (m * (2 * Real.pi * I) / ev j)).mono ?_
  rintro _ ⟨⟨t, rfl⟩, h⟩
  simp only [pt] at h
  have h1 : Complex.exp (t * ev j) = 1 := by
    have := h
    rwa [mul_eq_right₀ (h₀ j)] at this
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h1
  refine ⟨m, ?_⟩
  simp only
  congr 1
  rw [← hm, mul_div_cancel_right₀ _ hj]

theorem orb_zero {n : ℕ} (ev y₀ : Fin n → ℂ) (hev : ev = 0) :
    Set.range (pt ev y₀) ⊆ {y₀} := by
  rintro _ ⟨t, rfl⟩
  subst hev
  funext i
  simp [pt]

end OMA.P444674c2
namespace OMA.P444674c2

open Matrix Complex

theorem exp_lin {n : ℕ} (b : Fin n → ℤ) (x s : Fin n → ℂ)
    (h : ∀ i, Complex.exp (x i) = Complex.exp (s i)) :
    Complex.exp (∑ i, (b i : ℂ) * x i) = Complex.exp (∑ i, (b i : ℂ) * s i) := by
  simp only [Complex.exp_sum, Complex.exp_int_mul, h]

theorem three_ne {n : ℕ} (hn : 3 ≤ n) (ev y₀ : Fin n → ℂ) (a : Fin n → ℤ)
    (h₀ : ∀ i, y₀ i ≠ 0) : Set.range (pt ev y₀) ≠ TY a y₀ := by
  intro hEq
  obtain ⟨j, hC⟩ : ∃ j, {y | y ∈ Set.range (pt ev y₀) ∧ y j = y₀ j}.Countable := by
    by_cases h : ∃ j, ev j ≠ 0
    · obtain ⟨j, hj⟩ := h
      exact ⟨j, countable_slice ev y₀ j hj h₀⟩
    · push Not at h
      have hev : ev = 0 := funext h
      exact ⟨⟨0, by omega⟩,
        (Set.countable_singleton y₀).mono fun y hy => orb_zero ev y₀ hev hy.1⟩
  have hcard : 1 < (Finset.univ.erase j).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨k, hk, l, hl, hkl⟩ := Finset.one_lt_card.mp hcard
  apply uncountable_slice a y₀ h₀ k l hkl
  refine hC.mono ?_
  rintro y ⟨hyT, hy⟩
  exact ⟨hEq ▸ hyT, hy j (Finset.ne_of_mem_erase hk).symm (Finset.ne_of_mem_erase hl).symm⟩

theorem two_T_iff (ev y₀ : Fin 2 → ℂ) (a : Fin 2 → ℤ) (h₀ : ∀ i, y₀ i ≠ 0) (ha : a ≠ 0)
    (hrel : ∑ i, (a i : ℂ) * ev i = 0) :
    Set.range (pt ev y₀) = TY a y₀ ↔ ev ≠ 0 ∧ Int.gcd (a 0) (a 1) = 1 := by
  rw [Fin.sum_univ_two] at hrel
  have hB := Int.gcd_eq_gcd_ab (a 0) (a 1)
  set g0 := Int.gcdA (a 0) (a 1)
  set g1 := Int.gcdB (a 0) (a 1)
  constructor
  · intro h
    constructor
    · intro hev
      apply uncountable_slice a y₀ h₀ 0 1 (by decide)
      refine (Set.countable_singleton y₀).mono ?_
      rintro y ⟨hyT, -⟩
      exact orb_zero ev y₀ hev (h ▸ hyT)
    · by_contra hd
      set d := Int.gcd (a 0) (a 1) with hd_def
      have hd0 : d ≠ 0 := by
        intro h0
        rw [hd_def, Int.gcd_eq_zero_iff] at h0
        apply ha; funext i; fin_cases i
        · exact h0.1
        · exact h0.2
      obtain ⟨b0, hb0⟩ := Int.gcd_dvd_left (a 0) (a 1)
      obtain ⟨b1, hb1⟩ := Int.gcd_dvd_right (a 0) (a 1)
      have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast hd0
      let s : Fin 2 → ℂ := ![2 * Real.pi * I * g0 / d, 2 * Real.pi * I * g1 / d]
      have hz : (fun i => Complex.exp (s i) * y₀ i) ∈ TY a y₀ := by
        rw [memT_iff a s y₀ h₀, Fin.sum_univ_two]
        have hBC : (d : ℂ) = (a 0 : ℂ) * g0 + (a 1 : ℂ) * g1 := by exact_mod_cast hB
        have : (a 0 : ℂ) * s 0 + (a 1 : ℂ) * s 1 = 2 * Real.pi * I := by
          simp only [s, Matrix.cons_val_zero, Matrix.cons_val_one]
          rw [show (a 0 : ℂ) * (2 * Real.pi * I * g0 / d) + (a 1 : ℂ) * (2 * Real.pi * I * g1 / d)
              = 2 * Real.pi * I * (((a 0 : ℂ) * g0 + (a 1 : ℂ) * g1) / d) by ring, ← hBC,
            div_self hdC, mul_one]
        rw [this, Complex.exp_two_pi_mul_I]
      rw [← h] at hz
      obtain ⟨t, ht⟩ := hz
      have hx : ∀ i, Complex.exp (t * ev i) = Complex.exp (s i) := fun i =>
        mul_right_cancel₀ (h₀ i) (congrFun ht i)
      have e := exp_lin ![b0, b1] (fun i => t * ev i) s hx
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at e
      have hb0C : (a 0 : ℂ) = d * b0 := by exact_mod_cast hb0
      have hb1C : (a 1 : ℂ) = d * b1 := by exact_mod_cast hb1
      have l1 : (b0 : ℂ) * (t * ev 0) + (b1 : ℂ) * (t * ev 1) = 0 := by
        have : (d : ℂ) * ((b0 : ℂ) * ev 0 + (b1 : ℂ) * ev 1) = 0 := by
          linear_combination hrel - ev 0 * hb0C - ev 1 * hb1C
        have := (mul_eq_zero.mp this).resolve_left hdC
        linear_combination t * this
      have hBC : (d : ℂ) = (a 0 : ℂ) * g0 + (a 1 : ℂ) * g1 := by exact_mod_cast hB
      have l2 : (b0 : ℂ) * s 0 + (b1 : ℂ) * s 1 = 2 * Real.pi * I / d := by
        simp only [s, Matrix.cons_val_zero, Matrix.cons_val_one]
        have hbg : (b0 : ℂ) * g0 + b1 * g1 = 1 := by
          have : (d : ℂ) * ((b0 : ℂ) * g0 + b1 * g1 - 1) = 0 := by
            linear_combination hBC.symm - g0 * hb0C - g1 * hb1C
          linear_combination (mul_eq_zero.mp this).resolve_left hdC
        rw [show (b0 : ℂ) * (2 * Real.pi * I * g0 / d) + (b1 : ℂ) * (2 * Real.pi * I * g1 / d)
            = 2 * Real.pi * I * ((b0 : ℂ) * g0 + b1 * g1) / d by ring, hbg, mul_one]
      rw [l1, l2, Complex.exp_zero] at e
      obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp e.symm
      have hpi : (2 * Real.pi * I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have h1 : (1 : ℂ) = m * d := by
        have h2 := hm
        rw [div_eq_iff hdC] at h2
        exact mul_right_cancel₀ hpi (by linear_combination h2)
      have h1' : (d : ℤ) * m = 1 := by
        have : ((m * d : ℤ) : ℂ) = 1 := by push_cast; exact h1.symm
        have := (Int.cast_eq_one).mp this
        linarith
      exact hd (by exact_mod_cast Int.eq_one_of_mul_eq_one_right (by positivity) h1')
  · rintro ⟨hev, hg⟩
    apply le_antisymm (orb_sub ev y₀ a h₀ (by rw [Fin.sum_univ_two]; exact hrel))
    rintro y ⟨hy, hyT⟩
    have hrep := as_exp y y₀ h₀ hy
    set S : Fin 2 → ℂ := fun i => Complex.log (y i / y₀ i)
    have hmem : (fun i => Complex.exp (S i) * y₀ i) ∈ TY a y₀ := hrep ▸ ⟨hy, hyT⟩
    rw [memT_iff a S y₀ h₀, Fin.sum_univ_two] at hmem
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hmem
    have hBC : (1 : ℂ) = (a 0 : ℂ) * g0 + (a 1 : ℂ) * g1 := by
      have : ((Int.gcd (a 0) (a 1) : ℤ) : ℂ) = ((a 0 * g0 + a 1 * g1 : ℤ) : ℂ) := by
        rw [← hB]
      rw [hg] at this; push_cast at this; exact this
    set μ : ℂ := ev 1 * g0 - ev 0 * g1
    have e0 : ev 0 = -(a 1 : ℂ) * μ := by linear_combination ev 0 * hBC + g0 * hrel
    have e1 : ev 1 = (a 0 : ℂ) * μ := by linear_combination ev 1 * hBC + g1 * hrel
    have hμ : μ ≠ 0 := by
      intro h0; apply hev; funext i; fin_cases i
      · simp [e0, h0]
      · simp [e1, h0]
    set N : ℂ := -(g1 : ℂ) * S 0 + g0 * S 1
    refine ⟨N / μ, ?_⟩
    rw [hrep]
    funext i
    simp only [pt]
    congr 1
    rw [Complex.exp_eq_exp_iff_exists_int]
    have hN : N / μ * μ = N := div_mul_cancel₀ _ hμ
    fin_cases i
    · refine ⟨-(g0 * m), ?_⟩
      simp only [Fin.zero_eta, Fin.isValue]
      rw [e0]; push_cast
      linear_combination (-(a 1 : ℂ)) * hN - g0 * hm - S 0 * hBC
    · refine ⟨-(g1 * m), ?_⟩
      simp only [Fin.mk_one, Fin.isValue]
      rw [e1]; push_cast
      linear_combination ((a 0 : ℂ)) * hN - g1 * hm - S 1 * hBC

end OMA.P444674c2
namespace OMA.P444674c2

open Matrix Complex OMA.S_mo_444674_c2

theorem pt_ne {n : ℕ} (ev y₀ : Fin n → ℂ) (h₀ : ∀ i, y₀ i ≠ 0) (t : ℂ) (i : Fin n) :
    pt ev y₀ t i ≠ 0 :=
  mul_ne_zero (Complex.exp_ne_zero _) (h₀ i)

theorem zero_mem_P {n : ℕ} (a : Fin n → ℤ) (y₀ : Fin n → ℂ) (i j : Fin n)
    (hi : (a i).toNat ≠ 0) (hj : (-a j).toNat ≠ 0) : (0 : Fin n → ℂ) ∈ PY a y₀ := by
  have h1 : ∏ k, (0 : Fin n → ℂ) k ^ (a k).toNat = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (by simp [zero_pow hi])
  have h2 : ∏ k, (0 : Fin n → ℂ) k ^ (-a k).toNat = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ j) (by simp [zero_pow hj])
  show _ = _
  rw [h1, h2, zero_mul, mul_zero]

theorem update_mem_P {n : ℕ} (a : Fin n → ℤ) (y₀ : Fin n → ℂ) (i : Fin n) (hi : a i = 0) :
    Function.update y₀ i 0 ∈ PY a y₀ := by
  have key : ∀ e : Fin n → ℕ, e i = 0 →
      ∏ k, (Function.update y₀ i 0) k ^ e k = ∏ k, y₀ k ^ e k := by
    intro e he
    refine Finset.prod_congr rfl fun k _ => ?_
    by_cases hk : k = i
    · subst hk; simp [he]
    · simp [Function.update_of_ne hk]
  show _ = _
  rw [key (fun k => (a k).toNat) (by simp [hi]), key (fun k => (-a k).toNat) (by simp [hi])]

theorem two_P_iff (ev y₀ : Fin 2 → ℂ) (a : Fin 2 → ℤ) (h₀ : ∀ i, y₀ i ≠ 0) (ha : a ≠ 0)
    (hrel : ∑ i, (a i : ℂ) * ev i = 0) :
    Set.range (pt ev y₀) = PY a y₀ ↔
      ev ≠ 0 ∧ Int.gcd (a 0) (a 1) = 1 ∧ 0 < a 0 * a 1 := by
  constructor
  · intro h
    have hT : Set.range (pt ev y₀) = TY a y₀ :=
      le_antisymm (orb_sub ev y₀ a h₀ hrel) (h ▸ T_sub_P a y₀ h₀)
    obtain ⟨hev, hg⟩ := (two_T_iff ev y₀ a h₀ ha hrel).mp hT
    refine ⟨hev, hg, ?_⟩
    by_contra hs
    have bad : ∃ y ∈ PY a y₀, ∃ i, y i = 0 := by
      by_cases h0 : a 0 = 0
      · exact ⟨_, update_mem_P a y₀ 0 h0, 0, by simp⟩
      by_cases h1 : a 1 = 0
      · exact ⟨_, update_mem_P a y₀ 1 h1, 1, by simp⟩
      rcases lt_or_gt_of_ne h0 with h0' | h0' <;> rcases lt_or_gt_of_ne h1 with h1' | h1'
      · exact absurd (mul_pos_of_neg_of_neg h0' h1') hs
      · exact ⟨0, zero_mem_P a y₀ 1 0 (by omega) (by omega), 0, rfl⟩
      · exact ⟨0, zero_mem_P a y₀ 0 1 (by omega) (by omega), 0, rfl⟩
      · exact absurd (mul_pos h0' h1') hs
    obtain ⟨y, hy, i, hi⟩ := bad
    rw [← h] at hy
    obtain ⟨t, rfl⟩ := hy
    exact pt_ne ev y₀ h₀ t i hi
  · rintro ⟨hev, hg, hs⟩
    rw [(two_T_iff ev y₀ a h₀ ha hrel).mpr ⟨hev, hg⟩]
    refine le_antisymm (T_sub_P a y₀ h₀) fun y hy => P_sub_T a y₀ y h₀ ?_ hy
    intro i hi
    have hy' := hy
    simp only [PY, Set.mem_ofPred_eq] at hy'
    have hpos0 : ∏ k, y₀ k ^ (a k).toNat ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k _ => pow_ne_zero _ (h₀ k)
    have hneg0 : ∏ k, y₀ k ^ (-a k).toNat ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k _ => pow_ne_zero _ (h₀ k)
    have hboth : (∀ k, 0 < a k) ∨ (∀ k, a k < 0) := by
      rcases lt_trichotomy (a 0) 0 with h0 | h0 | h0 <;>
        rcases lt_trichotomy (a 1) 0 with h1 | h1 | h1
      · right; intro k; fin_cases k <;> assumption
      · simp [h1] at hs
      · nlinarith
      · simp [h0] at hs
      · simp [h0] at hs
      · simp [h0] at hs
      · nlinarith
      · simp [h1] at hs
      · left; intro k; fin_cases k <;> assumption
    rcases hboth with hp | hn
    · have e1 : ∀ z : Fin 2 → ℂ, ∏ k, z k ^ (-a k).toNat = 1 := fun z =>
        Finset.prod_eq_one fun k _ => by rw [show (-a k).toNat = 0 by have := hp k; omega, pow_zero]
      have hz : ∏ k, y k ^ (a k).toNat = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i)
          (by rw [hi]; exact zero_pow (by have := hp i; omega))
      rw [e1, e1, hz] at hy'
      exact hpos0 (by simpa using hy'.symm)
    · have e1 : ∀ z : Fin 2 → ℂ, ∏ k, z k ^ (a k).toNat = 1 := fun z =>
        Finset.prod_eq_one fun k _ => by rw [show (a k).toNat = 0 by have := hn k; omega, pow_zero]
      have hz : ∏ k, y k ^ (-a k).toNat = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i)
          (by rw [hi]; exact zero_pow (by have := hn i; omega))
      rw [e1, e1, hz] at hy'
      exact hneg0 (by simpa using hy')

theorem flow {n : ℕ} (V : Matrix (Fin n) (Fin n) ℂ) (hV : IsUnit V) (ev x₀ : Fin n → ℂ)
    (t : ℂ) :
    V⁻¹ *ᵥ (NormedSpace.exp (t • (V * diagonal ev * V⁻¹)) *ᵥ x₀) = pt ev (V⁻¹ *ᵥ x₀) t := by
  have hdet : IsUnit V.det := (Matrix.isUnit_iff_isUnit_det V).mp hV
  have hd : diagonal (fun i => t * ev i) = t • diagonal ev := by
    ext i j
    by_cases h : i = j
    · subst h; simp
    · simp [Matrix.diagonal_apply_ne _ h]
  have e1 : t • (V * diagonal ev * V⁻¹) = V * diagonal (fun i => t * ev i) * V⁻¹ := by
    rw [hd, Matrix.mul_smul, Matrix.smul_mul]
  rw [e1, Matrix.exp_conj _ _ hV, Matrix.exp_diagonal, Pi.exp_def]
  simp only [← Complex.exp_eq_exp_ℂ]
  rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul, ← Matrix.mulVec_mulVec]
  funext i
  simp [pt, Matrix.mulVec_diagonal]

theorem f_surj {n : ℕ} (V : Matrix (Fin n) (Fin n) ℂ) (hV : IsUnit V) :
    Function.Surjective fun x => V⁻¹ *ᵥ x := by
  have hdet : IsUnit V.det := (Matrix.isUnit_iff_isUnit_det V).mp hV
  intro y
  refine ⟨V *ᵥ y, ?_⟩
  simp only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

theorem f_inj {n : ℕ} (V : Matrix (Fin n) (Fin n) ℂ) (hV : IsUnit V) :
    Function.Injective fun x => V⁻¹ *ᵥ x := by
  have hdet : IsUnit V.det := (Matrix.isUnit_iff_isUnit_det V).mp hV
  intro x y h
  have := congrArg (fun z => V *ᵥ z) h
  simpa only [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec] using this

theorem transfer {n : ℕ} (V : Matrix (Fin n) (Fin n) ℂ) (hV : IsUnit V) (ev x₀ : Fin n → ℂ) :
    orbit (V * diagonal ev * V⁻¹) x₀ =
      (fun x => V⁻¹ *ᵥ x) ⁻¹' Set.range (pt ev (V⁻¹ *ᵥ x₀)) := by
  ext x
  simp only [orbit, Set.mem_range, Set.mem_preimage]
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨t, (flow V hV ev x₀ t).symm⟩
  · rintro ⟨t, ht⟩
    exact ⟨t, f_inj V hV (by simp only; rw [flow V hV ev x₀ t, ht])⟩

theorem torus_eq {n : ℕ} (W : Matrix (Fin n) (Fin n) ℂ) (a : Fin n → ℤ) (x₀ : Fin n → ℂ) :
    torusLevel W a x₀ = (fun x => W *ᵥ x) ⁻¹' TY a (W *ᵥ x₀) := rfl

theorem poly_eq {n : ℕ} (W : Matrix (Fin n) (Fin n) ℂ) (a : Fin n → ℤ) (x₀ : Fin n → ℂ) :
    polyLevel W a x₀ = (fun x => W *ᵥ x) ⁻¹' PY a (W *ᵥ x₀) := rfl

end OMA.P444674c2

open OMA.P444674c2 in
theorem OMA.solution : type_of% @OMA.S_mo_444674_c2.main := by
  refine ⟨fun n hn V ev a x₀ hV h₀ ha hrel => ?_, fun V ev a x₀ hV h₀ ha hrel => ?_⟩
  · have hinj := Set.preimage_injective.mpr (f_surj V hV)
    rw [transfer V hV ev x₀, torus_eq, poly_eq]
    refine ⟨fun h => three_ne hn ev _ a h₀ (hinj h), fun h => ?_⟩
    apply three_ne hn ev _ a h₀
    have hP := hinj h
    exact le_antisymm (orb_sub ev _ a h₀ hrel) (hP ▸ T_sub_P a _ h₀)
  · have hinj := Set.preimage_injective.mpr (f_surj V hV)
    rw [transfer V hV ev x₀, torus_eq, poly_eq, hinj.eq_iff, hinj.eq_iff]
    exact ⟨two_T_iff ev _ a h₀ ha hrel, two_P_iff ev _ a h₀ ha hrel⟩
