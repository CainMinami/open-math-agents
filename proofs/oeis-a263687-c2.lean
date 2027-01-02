import OMAStatements.S_oeis_a263687_c2

-- Problem: oeis-a263687-c2

-- Upstream: open-math-agents statements/oeis-a263687-c2.lean (declaration OMA.S_oeis_a263687_c2.main)
-- Credit: @kkvirani (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
We establish the cycle-counting Stirling recursion via `Equiv.Perm.decomposeFin` and orbit
bijections on `Quotient (Equiv.Perm.SameCycle.setoid σ)`, expand `∏_{i < n} (x + i)` in terms
of unsigned Stirling numbers, evaluate at `x = ±√2`, and use `irrational_sqrt_two` to obtain
unique integer coefficients and both closed forms of `b`.
-/

namespace OMA.P1

open OMA.S_oeis_a263687_c2

private noncomputable def uStirling (n k : ℕ) : ℕ :=
  (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => cycles σ = k).card

private lemma sameCycle_step {α : Type*} (f : Equiv.Perm α) (x : α) :
    f.SameCycle x (f x) :=
  ⟨1, by simp⟩

private lemma sameCycle_of_pow {α : Type*} (f : Equiv.Perm α) {x y : α} (m : ℕ)
    (h : (f ^ m) x = y) : f.SameCycle x y :=
  ⟨(m : ℤ), by simpa using h⟩

private lemma cycles_decompose_zero {n : ℕ} (e : Equiv.Perm (Fin n)) :
    cycles (Equiv.Perm.decomposeFin.symm (0, e)) = cycles e + 1 := by
  set σ₀ : Equiv.Perm (Fin (n + 1)) := Equiv.Perm.decomposeFin.symm (0, e)
  have h0 : σ₀ 0 = 0 := Equiv.Perm.decomposeFin_symm_apply_zero 0 e
  have hsucc : ∀ x : Fin n, σ₀ x.succ = (e x).succ := by
    intro x
    simp [σ₀, Equiv.Perm.decomposeFin_symm_apply_succ]
  have hpow0 : ∀ m : ℕ, (σ₀ ^ m) 0 = 0 := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, h0]
  have hpow_succ : ∀ (m : ℕ) (x : Fin n), (σ₀ ^ m) x.succ = ((e ^ m) x).succ := by
    intro m x
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih, hsucc, pow_succ', Equiv.Perm.mul_apply]
  have hnot_0_succ : ∀ y : Fin n, ¬ σ₀.SameCycle 0 y.succ := by
    intro y hy
    obtain ⟨m, _, _, hm⟩ := Equiv.Perm.SameCycle.exists_pow_eq σ₀ hy
    rw [hpow0 m] at hm
    exact Fin.succ_ne_zero y hm.symm
  have hnot_succ_0 : ∀ x : Fin n, ¬ σ₀.SameCycle x.succ 0 := by
    intro x hx
    exact hnot_0_succ x hx.symm
  have hsucc_iff : ∀ x y : Fin n, σ₀.SameCycle x.succ y.succ ↔ e.SameCycle x y := by
    intro x y
    constructor
    · intro hxy
      obtain ⟨m, _, _, hm⟩ := Equiv.Perm.SameCycle.exists_pow_eq σ₀ hxy
      rw [hpow_succ m x] at hm
      exact sameCycle_of_pow e m (Fin.succ_injective _ hm)
    · intro hxy
      obtain ⟨m, _, _, hm⟩ := Equiv.Perm.SameCycle.exists_pow_eq e hxy
      exact sameCycle_of_pow σ₀ m (by rw [hpow_succ m x, hm])
  let sσ := Equiv.Perm.SameCycle.setoid σ₀
  let se := Equiv.Perm.SameCycle.setoid e
  let toF : Quotient sσ → Option (Quotient se) :=
    Quotient.lift (Fin.cases none (fun x => some (@Quotient.mk _ se x))) (by
      intro u v huv
      cases u using Fin.cases with
      | zero =>
        cases v using Fin.cases with
        | zero => rfl
        | succ y => exact False.elim (hnot_0_succ y huv)
      | succ x =>
        cases v using Fin.cases with
        | zero => exact False.elim (hnot_succ_0 x huv)
        | succ y =>
          simp only [Fin.cases_succ]
          exact congrArg some (@Quotient.sound _ se x y ((hsucc_iff x y).mp huv)))
  let invF : Option (Quotient se) → Quotient sσ
    | none => @Quotient.mk _ sσ 0
    | some q =>
      Quotient.liftOn q (fun x => @Quotient.mk _ sσ x.succ) (fun x y hxy =>
        @Quotient.sound _ sσ x.succ y.succ ((hsucc_iff x y).mpr hxy))
  have equiv₀ : Quotient sσ ≃ Option (Quotient se) :=
    { toFun := toF
      invFun := invF
      left_inv := fun q => Quotient.inductionOn q (fun w => by
        cases w using Fin.cases <;> rfl)
      right_inv := fun o => by
        cases o with
        | none => rfl
        | some q => exact Quotient.inductionOn q (fun _ => rfl) }
  let _ : Fintype (Quotient se) := Fintype.ofFinite _
  rw [cycles, cycles, Nat.card_congr equiv₀, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Fintype.card_option]

private lemma cycles_decompose_succ {n : ℕ} (a : Fin n) (e : Equiv.Perm (Fin n)) :
    cycles (Equiv.Perm.decomposeFin.symm (a.succ, e)) = cycles e := by
  set σ : Equiv.Perm (Fin (n + 1)) := Equiv.Perm.decomposeFin.symm (a.succ, e)
  have h0 : σ 0 = a.succ := Equiv.Perm.decomposeFin_symm_apply_zero a.succ e
  have hsucc : ∀ x : Fin n, σ x.succ = Equiv.swap 0 a.succ (e x).succ :=
    fun x => Equiv.Perm.decomposeFin_symm_apply_succ e a.succ x
  let proj : Fin (n + 1) → Fin n := Fin.cases a id
  have hproj_step : ∀ w : Fin (n + 1), e.SameCycle (proj w) (proj (σ w)) := by
    intro w
    cases w using Fin.cases with
    | zero =>
      rw [h0]
      exact Equiv.Perm.SameCycle.refl e a
    | succ u =>
      simp only [proj, Fin.cases_succ, id_eq]
      rw [hsucc u]
      by_cases he : e u = a
      · rw [he, Equiv.swap_apply_right]
        simpa [Fin.cases_zero, he] using sameCycle_step e u
      · have hne0 : (e u).succ ≠ (0 : Fin (n + 1)) := Fin.succ_ne_zero _
        have hnea : (e u).succ ≠ a.succ := fun h => he (Fin.succ_injective _ h)
        rw [Equiv.swap_apply_of_ne_of_ne hne0 hnea, Fin.cases_succ]
        exact sameCycle_step e u
  have hproj_pow : ∀ (m : ℕ) (w : Fin (n + 1)), e.SameCycle (proj w) (proj ((σ ^ m) w)) := by
    intro m
    induction m with
    | zero => intro w; exact Equiv.Perm.SameCycle.refl e (proj w)
    | succ m ih =>
      intro w
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact (ih w).trans (hproj_step ((σ ^ m) w))
  have hsucc_step : ∀ u : Fin n, σ.SameCycle u.succ (e u).succ := by
    intro u
    by_cases he : e u = a
    · have h1 : σ u.succ = 0 := by rw [hsucc u, he, Equiv.swap_apply_right]
      have sc1 : σ.SameCycle u.succ 0 := by
        have := sameCycle_step σ u.succ; rwa [h1] at this
      have sc2 : σ.SameCycle 0 (e u).succ := by
        have := sameCycle_step σ 0; rwa [h0, ← he] at this
      exact sc1.trans sc2
    · have hne0 : (e u).succ ≠ (0 : Fin (n + 1)) := Fin.succ_ne_zero _
      have hnea : (e u).succ ≠ a.succ := fun h => he (Fin.succ_injective _ h)
      have h1 : σ u.succ = (e u).succ := by
        rw [hsucc u, Equiv.swap_apply_of_ne_of_ne hne0 hnea]
      have := sameCycle_step σ u.succ; rwa [h1] at this
  have hsucc_pow : ∀ (m : ℕ) (u : Fin n), σ.SameCycle u.succ ((e ^ m) u).succ := by
    intro m
    induction m with
    | zero => intro u; exact Equiv.Perm.SameCycle.refl σ u.succ
    | succ m ih =>
      intro u
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact (ih u).trans (hsucc_step ((e ^ m) u))
  have hw_proj : ∀ w : Fin (n + 1), σ.SameCycle w (proj w).succ := by
    intro w
    cases w using Fin.cases with
    | zero =>
      simp only [proj, Fin.cases_zero]
      have := sameCycle_step σ 0
      rwa [h0] at this
    | succ u =>
      simp only [proj, Fin.cases_succ, id_eq]
      exact Equiv.Perm.SameCycle.refl σ u.succ
  let sσ := Equiv.Perm.SameCycle.setoid σ
  let se := Equiv.Perm.SameCycle.setoid e
  have equiv_succ : Quotient sσ ≃ Quotient se :=
    { toFun := Quotient.lift (fun w => @Quotient.mk _ se (proj w)) (fun w₁ w₂ h => by
        obtain ⟨m, _, _, hm⟩ := Equiv.Perm.SameCycle.exists_pow_eq σ h
        exact @Quotient.sound _ se _ _ (by rw [← hm]; exact hproj_pow m w₁))
      invFun := Quotient.lift (fun x => @Quotient.mk _ sσ x.succ) (fun x₁ x₂ h => by
        obtain ⟨m, _, _, hm⟩ := Equiv.Perm.SameCycle.exists_pow_eq e h
        exact @Quotient.sound _ sσ _ _ (by rw [← hm]; exact hsucc_pow m x₁))
      left_inv := fun q => Quotient.inductionOn q (fun w =>
        @Quotient.sound _ sσ _ _ (hw_proj w).symm)
      right_inv := fun q => Quotient.inductionOn q (fun _ => rfl) }
  exact Nat.card_congr equiv_succ

private lemma uStirling_zero_zero : uStirling 0 0 = 1 := by
  unfold uStirling
  have hempty : ∀ σ : Equiv.Perm (Fin 0), cycles σ = 0 := by
    intro σ
    have _ : IsEmpty (Quotient (Equiv.Perm.SameCycle.setoid σ)) :=
      ⟨fun q => Quotient.inductionOn q (fun x => Fin.elim0 x)⟩
    simp [cycles]
  simp [hempty]

private lemma uStirling_succ_eq (n k : ℕ) :
    uStirling (n + 1) k =
      (Finset.univ.filter fun e : Equiv.Perm (Fin n) => cycles e + 1 = k).card +
      n * uStirling n k := by
  unfold uStirling
  have hbij : (Finset.univ.filter fun σ : Equiv.Perm (Fin (n + 1)) => cycles σ = k).card =
      (Finset.univ.filter fun pe : Fin (n + 1) × Equiv.Perm (Fin n) =>
        cycles (Equiv.Perm.decomposeFin.symm pe) = k).card := by
    refine Finset.card_bij (fun σ _ => Equiv.Perm.decomposeFin σ) ?_ ?_ ?_
    · intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      simpa using hσ
    · intro σ₁ _ σ₂ _ h
      exact Equiv.Perm.decomposeFin.injective h
    · intro pe hpe
      refine ⟨Equiv.Perm.decomposeFin.symm pe, ?_, Equiv.Perm.decomposeFin.apply_symm_apply pe⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hpe ⊢
      exact hpe
  rw [hbij, ← Finset.univ_product_univ, Finset.card_filter, Finset.sum_product, Fin.sum_univ_succ]
  congr 1
  · simp_rw [cycles_decompose_zero]
    rw [Finset.card_filter]
  · simp_rw [cycles_decompose_succ, ← Finset.card_filter]
    simp [Finset.sum_const]

private lemma uStirling_succ_zero (n : ℕ) : uStirling (n + 1) 0 = 0 := by
  induction n with
  | zero =>
    rw [uStirling_succ_eq]
    simp
  | succ m ih =>
    rw [uStirling_succ_eq, ih, mul_zero]
    simp

private lemma uStirling_succ_succ (n k : ℕ) :
    uStirling (n + 1) (k + 1) = uStirling n k + n * uStirling n (k + 1) := by
  rw [uStirling_succ_eq]
  congr 1
  unfold uStirling
  congr 1
  ext e
  simp

private lemma uStirling_eq_zero_of_lt : ∀ n k : ℕ, n < k → uStirling n k = 0
  | 0, k + 1, _ => by
    unfold uStirling
    have hempty : ∀ σ : Equiv.Perm (Fin 0), cycles σ = 0 := by
      intro σ
      have _ : IsEmpty (Quotient (Equiv.Perm.SameCycle.setoid σ)) :=
        ⟨fun q => Quotient.inductionOn q (fun x => Fin.elim0 x)⟩
      simp [cycles]
    have hflt : (Finset.univ.filter fun σ : Equiv.Perm (Fin 0) => cycles σ = k + 1) = ∅ := by
      ext σ; simp [hempty σ]
    rw [hflt, Finset.card_empty]
  | n + 1, k + 1, hlt => by
    rw [uStirling_succ_succ, uStirling_eq_zero_of_lt n k (by omega),
      uStirling_eq_zero_of_lt n (k + 1) (by omega)]
    omega

private lemma rising_eq_sum (n : ℕ) (x : ℝ) :
    ∏ i ∈ Finset.range n, (x + (i : ℝ)) =
      ∑ k ∈ Finset.range (n + 1), (uStirling n k : ℝ) * x ^ k := by
  induction n with
  | zero =>
    simp [uStirling_zero_zero]
  | succ n ih =>
    rw [Finset.prod_range_succ, ih]
    have hmul0 : (n : ℝ) * (uStirling n 0 : ℝ) = 0 := by
      cases n with
      | zero => simp
      | succ m => simp [uStirling_succ_zero]
    have hshift : (n : ℝ) * (∑ k ∈ Finset.range (n + 1), (uStirling n (k + 1) : ℝ) * x ^ (k + 1)) =
        (n : ℝ) * (∑ k ∈ Finset.range (n + 1), (uStirling n k : ℝ) * x ^ k) := by
      have htop : ∑ k ∈ Finset.range (n + 2), (uStirling n k : ℝ) * x ^ k =
          ∑ k ∈ Finset.range (n + 1), (uStirling n k : ℝ) * x ^ k := by
        rw [Finset.sum_range_succ, uStirling_eq_zero_of_lt n (n + 1) (by omega)]
        simp
      have hbot : ∑ k ∈ Finset.range (n + 2), (uStirling n k : ℝ) * x ^ k =
          (∑ k ∈ Finset.range (n + 1), (uStirling n (k + 1) : ℝ) * x ^ (k + 1)) +
          (uStirling n 0 : ℝ) * x ^ 0 := Finset.sum_range_succ' _ (n + 1)
      have heq : (∑ k ∈ Finset.range (n + 1), (uStirling n (k + 1) : ℝ) * x ^ (k + 1)) +
          (uStirling n 0 : ℝ) = ∑ k ∈ Finset.range (n + 1), (uStirling n k : ℝ) * x ^ k := by
        simpa [pow_zero, mul_one] using hbot.symm.trans htop
      calc (n : ℝ) * (∑ k ∈ Finset.range (n + 1), (uStirling n (k + 1) : ℝ) * x ^ (k + 1))
          = (n : ℝ) * ((∑ k ∈ Finset.range (n + 1), (uStirling n (k + 1) : ℝ) * x ^ (k + 1)) +
              (uStirling n 0 : ℝ)) := by rw [mul_add, hmul0, add_zero]
        _ = (n : ℝ) * (∑ k ∈ Finset.range (n + 1), (uStirling n k : ℝ) * x ^ k) := by rw [heq]
    rw [Finset.sum_range_succ' _ (n + 1), uStirling_succ_zero]
    simp only [CharP.cast_eq_zero, zero_mul, add_zero]
    have hrec : ∑ k ∈ Finset.range (n + 1), (uStirling (n + 1) (k + 1) : ℝ) * x ^ (k + 1) =
        (∑ k ∈ Finset.range (n + 1), (uStirling n k : ℝ) * (x ^ k * x)) +
        (n : ℝ) * (∑ k ∈ Finset.range (n + 1), (uStirling n (k + 1) : ℝ) * x ^ (k + 1)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [uStirling_succ_succ, pow_succ]
      push_cast
      ring
    rw [hrec, hshift, mul_add, Finset.sum_mul, mul_comm _ (n : ℝ)]
    congr 1
    refine Finset.sum_congr rfl fun k _ => by ring

private lemma sum_even_odd (m : ℕ) (f : ℕ → ℝ) :
    ∑ k ∈ Finset.range (m + 1), f k =
      (∑ j ∈ Finset.range (m / 2 + 1), f (2 * j)) +
      (∑ j ∈ Finset.range ((m + 1) / 2), f (2 * j + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases hpar : m % 2 = 0
    · have h1 : (m + 1) / 2 + 1 = m / 2 + 1 := by omega
      have h2 : (m + 2) / 2 = (m + 1) / 2 + 1 := by omega
      have h3 : 2 * ((m + 1) / 2) + 1 = m + 1 := by omega
      rw [h1, h2, Finset.sum_range_succ (fun j => f (2 * j + 1)) ((m + 1) / 2), h3, add_assoc]
    · have h1 : (m + 1) / 2 + 1 = (m / 2 + 1) + 1 := by omega
      have h2 : (m + 2) / 2 = (m + 1) / 2 := by omega
      have h3 : 2 * (m / 2 + 1) = m + 1 := by omega
      rw [h1, h2, Finset.sum_range_succ (fun j => f (2 * j)) (m / 2 + 1), h3]
      ring

private lemma sqrt2_pow_even (k : ℕ) : (Real.sqrt 2) ^ (2 * k) = (2 : ℝ) ^ k := by
  rw [pow_mul, Real.sq_sqrt (by norm_num)]

private lemma neg_sqrt2_pow_even (k : ℕ) : (-Real.sqrt 2) ^ (2 * k) = (2 : ℝ) ^ k := by
  rw [pow_mul, neg_sq, Real.sq_sqrt (by norm_num)]

private lemma sqrt2_linear_unique {u v b c : ℤ}
    (h : (u : ℝ) + (v : ℝ) * Real.sqrt 2 = (b : ℝ) + (c : ℝ) * Real.sqrt 2) :
    u = b ∧ v = c := by
  have hvc : v = c := by
    by_contra hne
    have hneR : (v : ℝ) - (c : ℝ) ≠ 0 := by
      have : ((v - c : ℤ) : ℝ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hne
      simpa using this
    have hmul : ((v : ℝ) - (c : ℝ)) * Real.sqrt 2 = (b : ℝ) - (u : ℝ) := by
      linarith
    have hrat : Real.sqrt 2 = ((((b - u : ℤ) : ℚ) / ((v - c : ℤ) : ℚ) : ℚ) : ℝ) := by
      push_cast
      exact eq_div_of_mul_eq hneR (by rw [mul_comm]; exact hmul)
    exact irrational_sqrt_two.ne_rat (((b - u : ℤ) : ℚ) / ((v - c : ℤ) : ℚ)) hrat
  subst hvc
  have hubR : (u : ℝ) = (b : ℝ) := by linarith
  exact ⟨by exact_mod_cast hubR, rfl⟩

theorem sol_aux : ∀ n : ℕ, ∃ b c : ℤ,
    (∀ u v : ℤ, (∏ i ∈ Finset.range n, (Real.sqrt 2 + (i : ℝ))) =
        (u : ℝ) + (v : ℝ) * Real.sqrt 2 ↔ u = b ∧ v = c) ∧
    (b : ℝ) = (-1 : ℝ) ^ n * (binom (-Real.sqrt 2) n + binom (Real.sqrt 2) n) *
      (n.factorial : ℝ) / 2 ∧
    b = (-1 : ℤ) ^ n *
      ∑ k ∈ Finset.range (n / 2 + 1), Stirling1 n (2 * k) * 2 ^ k := by
  intro n
  let b : ℤ := ∑ k ∈ Finset.range (n / 2 + 1), (uStirling n (2 * k) : ℤ) * 2 ^ k
  let c : ℤ := ∑ k ∈ Finset.range ((n + 1) / 2), (uStirling n (2 * k + 1) : ℤ) * 2 ^ k
  have hpos : (∏ i ∈ Finset.range n, (Real.sqrt 2 + (i : ℝ))) =
      (b : ℝ) + (c : ℝ) * Real.sqrt 2 := by
    rw [rising_eq_sum n (Real.sqrt 2),
      sum_even_odd n (fun k => (uStirling n k : ℝ) * (Real.sqrt 2) ^ k)]
    congr 1
    · dsimp only [b]
      push_cast
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [sqrt2_pow_even]
    · dsimp only [c]
      push_cast
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [pow_succ, sqrt2_pow_even, mul_assoc]
  have hneg : (∏ i ∈ Finset.range n, (-Real.sqrt 2 + (i : ℝ))) =
      (b : ℝ) - (c : ℝ) * Real.sqrt 2 := by
    rw [rising_eq_sum n (-Real.sqrt 2),
      sum_even_odd n (fun k => (uStirling n k : ℝ) * (-Real.sqrt 2) ^ k)]
    rw [sub_eq_add_neg]
    congr 1
    · dsimp only [b]
      push_cast
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [neg_sqrt2_pow_even]
    · dsimp only [c]
      push_cast
      rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [pow_succ, neg_sqrt2_pow_even]
      ring
  have hbinom_flip : ∀ y : ℝ,
      (-1 : ℝ) ^ n * (binom y n * (n.factorial : ℝ)) =
        ∏ i ∈ Finset.range n, (-y + (i : ℝ)) := by
    intro y
    have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    unfold binom
    rw [div_mul_cancel₀ _ hfac]
    have hprod : (∏ i ∈ Finset.range n, (y - (i : ℝ))) =
        (∏ _i ∈ Finset.range n, (-1 : ℝ)) * ∏ i ∈ Finset.range n, (-y + (i : ℝ)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      ring
    rw [hprod, Finset.prod_const, Finset.card_range, ← mul_assoc, ← mul_pow]
    norm_num
  refine ⟨b, c, ?_, ?_, ?_⟩
  · intro u v
    rw [hpos]
    exact ⟨fun h => sqrt2_linear_unique h.symm, fun ⟨hu, hv⟩ => by subst hu hv; rfl⟩
  · have hadd : (-1 : ℝ) ^ n * (binom (-Real.sqrt 2) n + binom (Real.sqrt 2) n) *
        (n.factorial : ℝ) =
        (-1 : ℝ) ^ n * (binom (-Real.sqrt 2) n * (n.factorial : ℝ)) +
        (-1 : ℝ) ^ n * (binom (Real.sqrt 2) n * (n.factorial : ℝ)) := by ring
    rw [hadd, hbinom_flip (-Real.sqrt 2), hbinom_flip (Real.sqrt 2), neg_neg, hpos, hneg]
    ring
  · dsimp only [b]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    unfold Stirling1 uStirling
    have hle : 2 * k ≤ n := by omega
    have hexp : n + (n - 2 * k) = 2 * (n - k) := by omega
    have hsign : (-1 : ℤ) ^ n * (-1 : ℤ) ^ (n - 2 * k) = 1 := by
      rw [← pow_add, hexp, pow_mul]
      norm_num
    calc ((Finset.univ.filter fun σ : Equiv.Perm (Fin n) => cycles σ = 2 * k).card : ℤ) * 2 ^ k
        = ((-1 : ℤ) ^ n * (-1 : ℤ) ^ (n - 2 * k)) *
            ((Finset.univ.filter fun σ : Equiv.Perm (Fin n) => cycles σ = 2 * k).card : ℤ) *
            2 ^ k := by rw [hsign, one_mul]
      _ = (-1 : ℤ) ^ n *
            ((-1 : ℤ) ^ (n - 2 * k) *
              ((Finset.univ.filter fun σ : Equiv.Perm (Fin n) => cycles σ = 2 * k).card : ℤ) *
              2 ^ k) := by ring


end OMA.P1

theorem OMA.solution : type_of% @OMA.S_oeis_a263687_c2.main := OMA.P1.sol_aux
