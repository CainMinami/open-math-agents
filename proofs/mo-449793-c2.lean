import OMAStatements.S_mo_449793_c2

namespace OMA449793

open OMA.S_mo_449793_c2
open scoped BigOperators Classical

private lemma card_cube (n : ℕ) : Fintype.card (Cube n) = 2 ^ n := by
  simp [Cube]

private lemma card_maps (n : ℕ) : Fintype.card (Cube n → Cube n) = (2 ^ n) ^ (2 ^ n) := by
  simp [Cube]

private lemma card_outside {n : ℕ} (S : Finset (Cube n)) :
    Fintype.card {x : Cube n // x ∉ S} = 2 ^ n - S.card := by
  have h1 : Fintype.card {x : Cube n // x ∉ S} = (Sᶜ : Finset (Cube n)).card := by
    rw [Fintype.card_of_subtype Sᶜ (fun x => by simp)]
  rw [h1, Finset.card_compl, card_cube]

private lemma card_outside_maps {n : ℕ} (S : Finset (Cube n)) :
    Fintype.card ({x : Cube n // x ∉ S} → Cube n) = (2 ^ n) ^ (2 ^ n - S.card) := by
  rw [Fintype.card_fun, card_cube, card_outside]

private lemma chi_sq {n : ℕ} (β x : Cube n) : chi β x ^ 2 = 1 := by
  rw [chi, ← pow_mul, mul_comm _ 2, pow_mul]; norm_num

private lemma chi_eq_one_or_neg_one {n : ℕ} (β x : Cube n) : chi β x = 1 ∨ chi β x = -1 := by
  simp only [chi]
  exact neg_one_pow_eq_or ℝ _

private lemma chi_zero_left {n : ℕ} (x : Cube n) : chi (zeroVec n) x = 1 := by
  simp [chi, zeroVec]

private lemma chi_zero_right {n : ℕ} (β : Cube n) : chi β (zeroVec n) = 1 := by
  simp [chi, zeroVec]

private lemma chi_mul_eq_chi_xor {n : ℕ} (α β x : Cube n) :
    chi α x * chi β x = chi (fun i => xor (α i) (β i)) x := by
  simp only [chi, ← pow_add]
  have hparity :
      ((Finset.univ.filter fun i : Fin n => α i = true ∧ x i = true).card +
       (Finset.univ.filter fun i : Fin n => β i = true ∧ x i = true).card) % 2 =
      (Finset.univ.filter fun i : Fin n => xor (α i) (β i) = true ∧ x i = true).card % 2 := by
    have hcard : ∀ (s : Finset (Fin n)),
        s.card = ∑ i : Fin n, if i ∈ s then 1 else 0 := fun s => by
      simp [Finset.sum_boole]
    rw [hcard, hcard, hcard, ← Finset.sum_add_distrib]
    have hmod : ∀ (s : Finset (Fin n)) (f : Fin n → ℕ),
        (∑ i ∈ s, f i) % 2 = (∑ i ∈ s, f i % 2) % 2 := fun s f => by
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
        rw [Finset.sum_cons, Finset.sum_cons]
        omega
    rw [hmod, hmod]
    congr 1; refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    cases α i <;> cases β i <;> cases x i <;> decide
  exact (neg_one_pow_eq_pow_mod_two _).trans (by rw [hparity, ← neg_one_pow_eq_pow_mod_two])

private lemma chi_mul_right_eq_chi_xor {n : ℕ} (β x y : Cube n) :
    chi β x * chi β y = chi β (fun i => xor (x i) (y i)) := by
  have hcomm : ∀ a b : Cube n, chi a b = chi b a := fun a b => by
    simp only [chi]; congr 2; ext i; simp [and_comm]
  rw [hcomm β x, hcomm β y, chi_mul_eq_chi_xor, hcomm]

private lemma sum_chi_eq_zero {n : ℕ} {α : Cube n} (hα : α ≠ zeroVec n) :
    ∑ x : Cube n, chi α x = 0 := by
  have hex : ∃ i : Fin n, α i = true := by
    by_contra hall; push_neg at hall
    apply hα; ext i
    cases h : α i
    · rfl
    · exact absurd h (hall i)
  obtain ⟨i₀, hi₀⟩ := hex
  let flip : Cube n ≃ Cube n :=
    { toFun := fun x => Function.update x i₀ (!x i₀)
      invFun := fun x => Function.update x i₀ (!x i₀)
      left_inv := fun x => by ext i; by_cases h : i = i₀ <;> simp [h]
      right_inv := fun x => by ext i; by_cases h : i = i₀ <;> simp [h] }
  have hneg : ∀ x : Cube n, chi α (flip x) = -chi α x := by
    intro x
    let S₁ := Finset.univ.filter fun i : Fin n => α i = true ∧ x i = true
    let S₂ := Finset.univ.filter fun i : Fin n => α i = true ∧ flip x i = true
    change (-1 : ℝ) ^ S₂.card = -((-1 : ℝ) ^ S₁.card)
    cases hx : x i₀
    · have hS2 : S₂ = insert i₀ S₁ := by
        ext i; simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, flip]
        by_cases h : i = i₀
        · subst h; simp [hi₀, hx]
        · simp [h]
      have hni : i₀ ∉ S₁ := by simp [S₁, hx]
      rw [hS2, Finset.card_insert_of_notMem hni, pow_succ]; ring
    · have hS1 : S₁ = insert i₀ S₂ := by
        ext i; simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, flip]
        by_cases h : i = i₀
        · subst h; simp [hi₀, hx]
        · simp [h]
      have hni : i₀ ∉ S₂ := by simp [S₂, flip, hx]
      rw [hS1, Finset.card_insert_of_notMem hni, pow_succ]; ring
  have hsum : ∑ x : Cube n, chi α x = -(∑ x : Cube n, chi α x) := by
    conv_lhs => rw [← Equiv.sum_comp flip]
    simp_rw [hneg, Finset.sum_neg_distrib]
  linarith

private lemma sum_chi_mul_eq {n : ℕ} (α α' : Cube n) :
    ∑ x : Cube n, chi α x * chi α' x = if α = α' then (2 ^ n : ℝ) else 0 := by
  by_cases h : α = α'
  · subst h; simp_rw [show ∀ x, chi α x * chi α x = 1 from fun x => by rw [← sq]; exact chi_sq α x]; simp [card_cube]
  · rw [if_neg h]
    simp_rw [chi_mul_eq_chi_xor]
    apply sum_chi_eq_zero
    intro hzero; apply h; ext i
    have hi := congrFun hzero i
    simp only [zeroVec] at hi
    cases h1 : α i <;> cases h2 : α' i <;> simp [h1, h2] at hi ⊢

private lemma sum_chi_mul_right_eq {n : ℕ} (x y : Cube n) :
    ∑ β : Cube n, chi β x * chi β y = if x = y then (2 ^ n : ℝ) else 0 := by
  have hcomm : ∀ a b : Cube n, chi a b = chi b a := fun a b => by
    simp only [chi]; congr 2; ext i; simp [and_comm]
  simp_rw [hcomm _ x, hcomm _ y]
  exact sum_chi_mul_eq x y

private lemma walsh_zero_left {n : ℕ} (f : Cube n → Cube n) (β : Cube n) :
    walsh f (zeroVec n) β = if β = zeroVec n then 1 else 0 := by
  simp only [walsh, chi_zero_left, one_mul]
  by_cases h : β = zeroVec n
  · subst h; simp [chi_zero_left, card_cube]
  · rw [if_neg h, sum_chi_eq_zero h, zero_div]

private lemma parseval {n : ℕ} (f : Cube n → Cube n) (α : Cube n) :
    ∑ β : Cube n, walsh f α β ^ 2 = 1 := by
  simp only [walsh, div_pow, ← Finset.sum_div]
  have hpos : (2 ^ n : ℝ) ≠ 0 := by positivity
  rw [div_eq_one_iff_eq (pow_ne_zero 2 hpos)]
  calc ∑ β : Cube n, (∑ x : Cube n, chi α (f x) * chi β x) ^ 2
      = ∑ β : Cube n, ∑ x : Cube n, ∑ y : Cube n,
          chi α (f x) * chi α (f y) * (chi β x * chi β y) := by
        refine Finset.sum_congr rfl fun β _ => ?_
        rw [sq, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    _ = ∑ x : Cube n, ∑ y : Cube n, chi α (f x) * chi α (f y) *
          (∑ β : Cube n, chi β x * chi β y) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.mul_sum]
    _ = ∑ x : Cube n, chi α (f x) ^ 2 * (2 ^ n : ℝ) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        simp [sum_chi_mul_right_eq, sq]
    _ = (2 ^ n : ℝ) ^ 2 := by
        simp_rw [chi_sq]; simp [card_cube, sq]

private lemma card_chi_pos_neg {n : ℕ} {α : Cube n} (hα : α ≠ zeroVec n) :
    ((Finset.univ.filter fun y : Cube n => chi α y = 1).card : ℝ) = (2 ^ n : ℝ) / 2 ∧
    ((Finset.univ.filter fun y : Cube n => chi α y = -1).card : ℝ) = (2 ^ n : ℝ) / 2 := by
  let P := Finset.univ.filter fun y : Cube n => chi α y = 1
  let N := Finset.univ.filter fun y : Cube n => chi α y = -1
  have hsum_card : (P.card : ℝ) + (N.card : ℝ) = (2 ^ n : ℝ) := by
    have hdisj : Disjoint P N := Finset.disjoint_filter.mpr fun y _ h1 h2 => by linarith
    have hunion : P ∪ N = Finset.univ := by
      ext y; simp only [Finset.mem_union, P, N, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact chi_eq_one_or_neg_one α y
    have := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, card_cube] at this
    exact_mod_cast this.symm
  have hdiff_card : (P.card : ℝ) - (N.card : ℝ) = 0 := by
    have h0 := sum_chi_eq_zero hα
    have hsplit : ∑ y : Cube n, chi α y = (P.card : ℝ) - (N.card : ℝ) := by
      have hdisj : Disjoint P N := Finset.disjoint_filter.mpr fun y _ h1 h2 => by linarith
      have hunion : P ∪ N = Finset.univ := by
        ext y; simp only [Finset.mem_union, P, N, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact chi_eq_one_or_neg_one α y
      rw [← hunion, Finset.sum_union hdisj]
      have hP : ∑ y ∈ P, chi α y = (P.card : ℝ) := by
        calc ∑ y ∈ P, chi α y = ∑ _y ∈ P, (1 : ℝ) :=
              Finset.sum_congr rfl fun y hy => (Finset.mem_filter.mp hy).2
          _ = P.card := by simp
      have hN : ∑ y ∈ N, chi α y = -(N.card : ℝ) := by
        calc ∑ y ∈ N, chi α y = ∑ _y ∈ N, (-1 : ℝ) :=
              Finset.sum_congr rfl fun y hy => (Finset.mem_filter.mp hy).2
          _ = -(N.card : ℝ) := by simp
      linarith
    linarith
  exact ⟨by linarith, by linarith⟩

private lemma sum_exp_mul_chi {n : ℕ} {α : Cube n} (hα : α ≠ zeroVec n) (a : ℝ) :
    ∑ y : Cube n, Real.exp (a * chi α y) = (2 ^ n : ℝ) * Real.cosh a := by
  let P := Finset.univ.filter fun y : Cube n => chi α y = 1
  let N := Finset.univ.filter fun y : Cube n => chi α y = -1
  have hdisj : Disjoint P N := Finset.disjoint_filter.mpr fun y _ h1 h2 => by linarith
  have hunion : P ∪ N = Finset.univ := by
    ext y; simp only [Finset.mem_union, P, N, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact chi_eq_one_or_neg_one α y
  rw [← hunion, Finset.sum_union hdisj]
  have hP : ∑ y ∈ P, Real.exp (a * chi α y) = (P.card : ℝ) * Real.exp a := by
    calc ∑ y ∈ P, Real.exp (a * chi α y) = ∑ _y ∈ P, Real.exp a :=
          Finset.sum_congr rfl fun y hy => by rw [(Finset.mem_filter.mp hy).2, mul_one]
      _ = (P.card : ℝ) * Real.exp a := by simp
  have hN : ∑ y ∈ N, Real.exp (a * chi α y) = (N.card : ℝ) * Real.exp (-a) := by
    calc ∑ y ∈ N, Real.exp (a * chi α y) = ∑ _y ∈ N, Real.exp (-a) :=
          Finset.sum_congr rfl fun y hy => by rw [(Finset.mem_filter.mp hy).2, mul_neg, mul_one]
      _ = (N.card : ℝ) * Real.exp (-a) := by simp
  obtain ⟨hcP, hcN⟩ := card_chi_pos_neg hα
  rw [hP, hN, hcP, hcN, Real.cosh_eq]
  ring

private lemma two_pow_mul_fact_le_two_mul_fact : ∀ k : ℕ, 2 ^ k * k.factorial ≤ (2 * k).factorial
  | 0 => by simp
  | k + 1 => by
    have ih := two_pow_mul_fact_le_two_mul_fact k
    have hstep : (2 * (k + 1)).factorial = (2 * k + 2) * (2 * k + 1) * (2 * k).factorial := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
      ring
    rw [hstep, pow_succ, Nat.factorial_succ]
    have hle : 2 * (k + 1) ≤ (2 * k + 2) * (2 * k + 1) := by nlinarith
    calc 2 ^ k * 2 * ((k + 1) * k.factorial)
        = (2 * (k + 1)) * (2 ^ k * k.factorial) := by ring
      _ ≤ ((2 * k + 2) * (2 * k + 1)) * (2 * k).factorial := Nat.mul_le_mul hle ih

private lemma cosh_le_exp_half_sq (a : ℝ) : Real.cosh a ≤ Real.exp (a ^ 2 / 2) := by
  have h1 : HasSum (fun k : ℕ => a ^ (2 * k) / ((2 * k).factorial : ℝ)) (Real.cosh a) := by
    have hexp_pos : HasSum (fun m : ℕ => a ^ m / (m.factorial : ℝ)) (Real.exp a) := by
      simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp a
    have hexp_neg : HasSum (fun m : ℕ => (-a) ^ m / (m.factorial : ℝ)) (Real.exp (-a)) := by
      simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (-a)
    have havg := (hexp_pos.add hexp_neg).div_const 2
    rw [← Real.cosh_eq] at havg
    have heven : ∀ m : ℕ, (a ^ m / (m.factorial : ℝ) + (-a) ^ m / (m.factorial : ℝ)) / 2 =
        if Even m then a ^ m / (m.factorial : ℝ) else 0 := fun m => by
      by_cases hm : Even m
      · rw [if_pos hm, hm.neg_pow]; ring
      · rw [if_neg hm, (Nat.not_even_iff_odd.mp hm).neg_pow]; ring
    have havg' : HasSum (fun m : ℕ => if Even m then a ^ m / (m.factorial : ℝ) else 0) (Real.cosh a) :=
      havg.congr_fun fun m => (heven m).symm
    have hinj : Function.Injective (fun k : ℕ => 2 * k) := fun _ _ h => by dsimp only at h; omega
    have hsub := (hinj.hasSum_iff (f := fun m : ℕ => if Even m then a ^ m / (m.factorial : ℝ) else 0) ?_).mpr havg'
    · exact hsub.congr_fun fun k => by simp [even_two_mul]
    · intro m hm
      have hodd : ¬Even m := by
        rintro ⟨k, rfl⟩; exact hm ⟨k, by ring⟩
      simp [hodd]
  have h2 : HasSum (fun k : ℕ => (a ^ 2 / 2) ^ k / (k.factorial : ℝ)) (Real.exp (a ^ 2 / 2)) := by
    simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (a ^ 2 / 2)
  refine le_of_tendsto_of_tendsto h1 h2 (Filter.Eventually.of_forall fun s => Finset.sum_le_sum fun k _ => ?_)
  have heq : (a ^ 2 / 2) ^ k / (k.factorial : ℝ) = a ^ (2 * k) / ((2 ^ k * k.factorial : ℕ) : ℝ) := by
    rw [div_pow, ← pow_mul]; push_cast; ring
  rw [heq]
  have hnum : 0 ≤ a ^ (2 * k) := by rw [pow_mul]; positivity
  have hden_pos : (0 : ℝ) < ((2 ^ k * k.factorial : ℕ) : ℝ) := by positivity
  have hden_le : ((2 ^ k * k.factorial : ℕ) : ℝ) ≤ ((2 * k).factorial : ℝ) := by
    exact_mod_cast two_pow_mul_fact_le_two_mul_fact k
  exact div_le_div_of_nonneg_left hnum hden_pos hden_le

-- General average of a sum over an arbitrary finite index type ι of iid uniform Cube n variables
private lemma avg_prod_eq_prod_avg {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : ι → Cube n → ℝ) :
    (∑ g : ι → Cube n, ∏ i : ι, F i (g i)) / (Fintype.card (ι → Cube n) : ℝ) =
      ∏ i : ι, (∑ y : Cube n, F i y) / (2 ^ n : ℝ) := by
  have hcard : (Fintype.card (ι → Cube n) : ℝ) = ∏ _i : ι, (2 ^ n : ℝ) := by
    rw [Fintype.card_fun, card_cube, Finset.prod_const, Finset.card_univ]; push_cast; rfl
  rw [hcard, ← Fintype.prod_sum, ← Finset.prod_div_distrib]

private lemma avg_chi_single {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : Cube n} (hα : α ≠ zeroVec n) (i₀ : ι) :
    (∑ g : ι → Cube n, chi α (g i₀)) / (Fintype.card (ι → Cube n) : ℝ) = 0 := by
  have h := avg_prod_eq_prod_avg (n := n) (ι := ι) (fun i y => if i = i₀ then chi α y else 1)
  have hlhs : ∀ g : ι → Cube n, (∏ i : ι, if i = i₀ then chi α (g i) else 1) = chi α (g i₀) :=
    fun g => by simp
  simp_rw [hlhs] at h
  rw [h]
  refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
  simp [sum_chi_eq_zero hα]

private lemma avg_chi_cube_single {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : Cube n} (hα : α ≠ zeroVec n) (i₀ : ι) :
    (∑ g : ι → Cube n, chi α (g i₀) ^ 3) / (Fintype.card (ι → Cube n) : ℝ) = 0 := by
  have heq : ∀ g : ι → Cube n, chi α (g i₀) ^ 3 = chi α (g i₀) := fun g => by
    have := chi_sq α (g i₀); linear_combination chi α (g i₀) * this
  simp_rw [heq]; exact avg_chi_single hα i₀

private lemma avg_chi_mul_indep {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α α' : Cube n} (hα : α ≠ zeroVec n) (i j : ι) :
    (∑ g : ι → Cube n, chi α (g i) * chi α' (g j)) / (Fintype.card (ι → Cube n) : ℝ) =
      if i = j ∧ α = α' then 1 else 0 := by
  by_cases hij : i = j
  · subst hij
    have h := avg_prod_eq_prod_avg (n := n) (ι := ι)
      (fun k y => if k = i then chi α y * chi α' y else 1)
    have hlhs : ∀ g : ι → Cube n,
        (∏ k : ι, if k = i then chi α (g k) * chi α' (g k) else 1) = chi α (g i) * chi α' (g i) :=
      fun g => by simp
    simp_rw [hlhs] at h
    rw [h]
    have hfac : ∀ k : ι, k ≠ i → (∑ y : Cube n, (1 : ℝ)) / (2 ^ n : ℝ) = 1 := fun k _ => by
      simp [card_cube]
    rw [Finset.prod_eq_single i (fun k _ hk => by simp [hk, card_cube]) (fun hi => absurd (Finset.mem_univ i) hi)]
    simp only [↓reduceIte, sum_chi_mul_eq]
    by_cases ha : α = α'
    · simp [ha]
    · simp [ha]
  · have h := avg_prod_eq_prod_avg (n := n) (ι := ι)
      (fun k y => if k = i then chi α y else if k = j then chi α' y else 1)
    have hlhs : ∀ g : ι → Cube n,
        (∏ k : ι, if k = i then chi α (g k) else if k = j then chi α' (g k) else 1) =
          chi α (g i) * chi α' (g j) := fun g => by
      have : (∏ k : ι, if k = i then chi α (g k) else if k = j then chi α' (g k) else 1) =
          (if i = i then chi α (g i) else if i = j then chi α' (g i) else 1) *
          (if j = i then chi α (g j) else if j = j then chi α' (g j) else 1) := by
        rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
        rw [← Finset.prod_erase_mul _ _ (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)]
        have hrest : ∏ k ∈ (Finset.univ.erase i).erase j,
            (if k = i then chi α (g k) else if k = j then chi α' (g k) else 1) = 1 :=
          Finset.prod_eq_one fun k hk => by
            simp [(Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1, (Finset.mem_erase.mp hk).1]
        rw [hrest, one_mul, mul_comm]
      rw [this]; simp [Ne.symm hij]
    simp_rw [hlhs] at h
    rw [h, if_neg (by tauto)]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp [sum_chi_eq_zero hα]

private lemma avg_sum_chi_mul_sum_chi {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α α' : Cube n} (hα : α ≠ zeroVec n) (c d : ι → ℝ) :
    (∑ g : ι → Cube n, (∑ i : ι, c i * chi α (g i)) * (∑ j : ι, d j * chi α' (g j))) /
      (Fintype.card (ι → Cube n) : ℝ) =
      if α = α' then ∑ i : ι, c i * d i else 0 := by
  have hexp : ∀ g : ι → Cube n,
      (∑ i : ι, c i * chi α (g i)) * (∑ j : ι, d j * chi α' (g j)) =
        ∑ i : ι, ∑ j : ι, (c i * d j) * (chi α (g i) * chi α' (g j)) := fun g => by
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp_rw [hexp]
  rw [Finset.sum_comm]
  have hswap_all :
      (∑ i : ι, ∑ g : ι → Cube n, ∑ j : ι, c i * d j * (chi α (g i) * chi α' (g j))) =
      (∑ i : ι, ∑ j : ι, ∑ g : ι → Cube n, c i * d j * (chi α (g i) * chi α' (g j))) :=
    Finset.sum_congr rfl fun i _ => Finset.sum_comm
  rw [hswap_all]
  rw [Finset.sum_div]
  have hterm : ∀ i : ι,
      (∑ j : ι, ∑ g : ι → Cube n, c i * d j * (chi α (g i) * chi α' (g j))) /
        (Fintype.card (ι → Cube n) : ℝ) =
      if α = α' then c i * d i else 0 := fun i => by
    rw [Finset.sum_div]
    have hinner : ∀ j : ι,
        (∑ g : ι → Cube n, c i * d j * (chi α (g i) * chi α' (g j))) /
          (Fintype.card (ι → Cube n) : ℝ) =
        c i * d j * (if i = j ∧ α = α' then 1 else 0) := fun j => by
      rw [← Finset.mul_sum, mul_div_assoc, avg_chi_mul_indep hα i j]
    simp_rw [hinner]
    by_cases ha : α = α'
    · subst ha; simp
    · simp [ha]
  simp_rw [hterm]
  by_cases ha : α = α' <;> simp [ha]

private lemma avg_sum_chi_fourth {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : Cube n} (hα : α ≠ zeroVec n) (c : ι → ℝ) (hc : ∀ i, c i ^ 2 = 1) :
    (∑ g : ι → Cube n, (∑ i : ι, c i * chi α (g i)) ^ 4) / (Fintype.card (ι → Cube n) : ℝ) =
      3 * (Fintype.card ι : ℝ) ^ 2 - 2 * (Fintype.card ι : ℝ) := by
  suffices hgen : ∀ (s : Finset ι),
      (∑ g : ι → Cube n, (∑ i ∈ s, c i * chi α (g i)) ^ 4) / (Fintype.card (ι → Cube n) : ℝ) =
        3 * (s.card : ℝ) ^ 2 - 2 * (s.card : ℝ) by
    simpa [Finset.card_univ] using hgen Finset.univ
  intro s
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    have hsplit : ∀ g : ι → Cube n,
        (∑ i ∈ Finset.cons a s ha, c i * chi α (g i)) ^ 4 =
          let u := c a * chi α (g a)
          let v := ∑ i ∈ s, c i * chi α (g i)
          1 + 4 * u * v ^ 3 + 6 * v ^ 2 + 4 * u * v + v ^ 4 := by
      intro g
      rw [Finset.sum_cons]
      have hu2 : (c a * chi α (g a)) ^ 2 = 1 := by rw [mul_pow, hc a, chi_sq, mul_one]
      linear_combination ((c a * chi α (g a)) ^ 2 + 6 * (∑ i ∈ s, c i * chi α (g i)) ^ 2 +
        4 * (c a * chi α (g a)) * (∑ i ∈ s, c i * chi α (g i)) + 1) * hu2
    simp_rw [hsplit]
    have hcard_pos : (Fintype.card (ι → Cube n) : ℝ) ≠ 0 := by
      have : 0 < Fintype.card (ι → Cube n) := by rw [Fintype.card_fun, card_cube]; positivity
      exact_mod_cast this.ne'
    have h1 : (∑ _g : ι → Cube n, (1 : ℝ)) / (Fintype.card (ι → Cube n) : ℝ) = 1 := by
      simp [hcard_pos]
    have hodd : ∀ (P : (ι → Cube n) → ℝ),
        (∀ g y, P (Function.update g a y) = P g) →
        (∑ g : ι → Cube n, (c a * chi α (g a)) * P g) / (Fintype.card (ι → Cube n) : ℝ) = 0 := by
      intro P hP
      let e : (ι → Cube n) ≃ Cube n × ({i : ι // i ≠ a} → Cube n) :=
        { toFun := fun g => (g a, fun i => g i.1)
          invFun := fun ⟨y, h⟩ i => if hi : i = a then y else h ⟨i, hi⟩
          left_inv := fun g => by ext i; by_cases hi : i = a <;> simp [hi]
          right_inv := fun ⟨y, h⟩ => Prod.ext (by simp) (funext fun ⟨i, hi⟩ => by simp [hi]) }
      have hsum : ∑ g : ι → Cube n, c a * chi α (g a) * P g = 0 := by
        rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type_right]
        refine Finset.sum_eq_zero fun h _ => ?_
        have hconst : ∀ y : Cube n, P (e.symm (y, h)) = P (e.symm (zeroVec n, h)) := by
          intro y
          have hupd : Function.update (e.symm (zeroVec n, h)) a y = e.symm (y, h) := by
            ext i; by_cases hi : i = a <;> simp [e, hi]
          rw [← hupd, hP]
        calc ∑ y : Cube n, c a * chi α (e.symm (y, h) a) * P (e.symm (y, h))
            = c a * P (e.symm (zeroVec n, h)) * ∑ y : Cube n, chi α y := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun y _ => by
                rw [hconst y]; simp [e]; ring
          _ = 0 := by rw [sum_chi_eq_zero hα, mul_zero]
      rw [hsum, zero_div]
    have hP3 : ∀ g y, (∑ i ∈ s, c i * chi α (Function.update g a y i)) ^ 3 =
        (∑ i ∈ s, c i * chi α (g i)) ^ 3 := fun g y => by
      congr 1; refine Finset.sum_congr rfl fun i hi => by
        rw [Function.update_of_ne (fun heq => ha (by subst heq; exact hi))]
    have hP1 : ∀ g y, (∑ i ∈ s, c i * chi α (Function.update g a y i)) =
        (∑ i ∈ s, c i * chi α (g i)) := fun g y =>
      Finset.sum_congr rfl fun i hi => by
        rw [Function.update_of_ne (fun heq => ha (by subst heq; exact hi))]
    have hv2 : (∑ g : ι → Cube n, (∑ i ∈ s, c i * chi α (g i)) ^ 2) /
        (Fintype.card (ι → Cube n) : ℝ) = (s.card : ℝ) := by
      let cs : ι → ℝ := fun i => if i ∈ s then c i else 0
      have heq : ∀ g : ι → Cube n, (∑ i ∈ s, c i * chi α (g i)) ^ 2 =
          (∑ i : ι, cs i * chi α (g i)) * (∑ j : ι, cs j * chi α (g j)) := fun g => by
        rw [sq]; congr 1 <;> (simp [cs, Finset.sum_ite, Finset.filter_mem_eq_inter])
      simp_rw [heq]
      rw [avg_sum_chi_mul_sum_chi hα cs cs, if_pos rfl]
      have hsum_cs : ∑ i : ι, cs i * cs i = (s.card : ℝ) := by
        calc ∑ i : ι, cs i * cs i = ∑ i ∈ s, c i ^ 2 := by
              simp [cs, sq, Finset.sum_ite, Finset.filter_mem_eq_inter]
          _ = ∑ _i ∈ s, (1 : ℝ) := Finset.sum_congr rfl fun i _ => hc i
          _ = s.card := by simp
      exact hsum_cs
    have h41 := hodd (fun g => (∑ i ∈ s, c i * chi α (g i)) ^ 3) hP3
    have h42 := hodd (fun g => ∑ i ∈ s, c i * chi α (g i)) hP1
    have hsplit_sum :
        (∑ g : ι → Cube n,
          (1 + 4 * (c a * chi α (g a)) * (∑ i ∈ s, c i * chi α (g i)) ^ 3 +
           6 * (∑ i ∈ s, c i * chi α (g i)) ^ 2 +
           4 * (c a * chi α (g a)) * (∑ i ∈ s, c i * chi α (g i)) +
           (∑ i ∈ s, c i * chi α (g i)) ^ 4)) / (Fintype.card (ι → Cube n) : ℝ) =
        (∑ _g : ι → Cube n, (1 : ℝ)) / (Fintype.card (ι → Cube n) : ℝ) +
        4 * ((∑ g : ι → Cube n, (c a * chi α (g a)) * (∑ i ∈ s, c i * chi α (g i)) ^ 3) /
          (Fintype.card (ι → Cube n) : ℝ)) +
        6 * ((∑ g : ι → Cube n, (∑ i ∈ s, c i * chi α (g i)) ^ 2) /
          (Fintype.card (ι → Cube n) : ℝ)) +
        4 * ((∑ g : ι → Cube n, (c a * chi α (g a)) * (∑ i ∈ s, c i * chi α (g i))) /
          (Fintype.card (ι → Cube n) : ℝ)) +
        (∑ g : ι → Cube n, (∑ i ∈ s, c i * chi α (g i)) ^ 4) /
          (Fintype.card (ι → Cube n) : ℝ) := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, add_div, mul_div_assoc, mul_assoc]
    rw [hsplit_sum, h1, h41, h42, hv2, ih, Finset.card_cons]
    push_cast; ring

-- Sub-Gaussian tail bound for ∑ i : ι, c i * chi α (g i) with |c i| = 1
private lemma tail_sum_chi {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : Cube n} (hα : α ≠ zeroVec n) (c : ι → ℝ) (hc : ∀ i, c i ^ 2 = 1)
    (hcard_pos : 0 < Fintype.card ι) {u : ℝ} (hu : 0 < u) :
    ((Finset.univ.filter fun g : ι → Cube n => u ≤ |∑ i : ι, c i * chi α (g i)|).card : ℝ) /
      (Fintype.card (ι → Cube n) : ℝ) ≤
      2 * Real.exp (-(u ^ 2 / (2 * (Fintype.card ι : ℝ)))) := by
  have hMGF : ∀ (s : ℝ),
      (∑ g : ι → Cube n, Real.exp (s * ∑ i : ι, c i * chi α (g i))) /
        (Fintype.card (ι → Cube n) : ℝ) ≤ Real.exp ((Fintype.card ι : ℝ) * s ^ 2 / 2) := by
    intro s
    have hprod_eq : ∀ g : ι → Cube n,
        Real.exp (s * ∑ i : ι, c i * chi α (g i)) =
          ∏ i : ι, Real.exp ((s * c i) * chi α (g i)) := fun g => by
      rw [Finset.mul_sum, Real.exp_sum]
      refine Finset.prod_congr rfl fun i _ => by ring_nf
    simp_rw [hprod_eq]
    rw [avg_prod_eq_prod_avg (F := fun i y => Real.exp ((s * c i) * chi α y))]
    calc ∏ i : ι, (∑ y : Cube n, Real.exp ((s * c i) * chi α y)) / (2 ^ n : ℝ)
        = ∏ i : ι, Real.cosh (s * c i) := by
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [sum_exp_mul_chi hα]; field_simp
      _ ≤ ∏ i : ι, Real.exp ((s * c i) ^ 2 / 2) := by
          refine Finset.prod_le_prod (fun i _ => (Real.cosh_pos _).le)
            (fun i _ => cosh_le_exp_half_sq _)
      _ = Real.exp (∑ i : ι, (s * c i) ^ 2 / 2) := (Real.exp_sum _ _).symm
      _ = Real.exp ((Fintype.card ι : ℝ) * s ^ 2 / 2) := by
          congr 1
          have : ∀ i : ι, (s * c i) ^ 2 / 2 = s ^ 2 / 2 := fun i => by
            rw [mul_pow, hc i, mul_one]
          simp_rw [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have honeside : ∀ (c' : ι → ℝ), (∀ i, c' i ^ 2 = 1) →
      ((Finset.univ.filter fun g : ι → Cube n => u ≤ ∑ i : ι, c' i * chi α (g i)).card : ℝ) /
        (Fintype.card (ι → Cube n) : ℝ) ≤
        Real.exp (-(u ^ 2 / (2 * (Fintype.card ι : ℝ)))) := by
    intro c' hc'
    have hMGF' : ∀ (s : ℝ),
        (∑ g : ι → Cube n, Real.exp (s * ∑ i : ι, c' i * chi α (g i))) /
          (Fintype.card (ι → Cube n) : ℝ) ≤ Real.exp ((Fintype.card ι : ℝ) * s ^ 2 / 2) := by
      intro s
      have hprod_eq : ∀ g : ι → Cube n,
          Real.exp (s * ∑ i : ι, c' i * chi α (g i)) =
            ∏ i : ι, Real.exp ((s * c' i) * chi α (g i)) := fun g => by
        rw [Finset.mul_sum, Real.exp_sum]
        refine Finset.prod_congr rfl fun i _ => by ring_nf
      simp_rw [hprod_eq]
      rw [avg_prod_eq_prod_avg (F := fun i y => Real.exp ((s * c' i) * chi α y))]
      calc ∏ i : ι, (∑ y : Cube n, Real.exp ((s * c' i) * chi α y)) / (2 ^ n : ℝ)
          = ∏ i : ι, Real.cosh (s * c' i) := by
            refine Finset.prod_congr rfl fun i _ => ?_
            rw [sum_exp_mul_chi hα]; field_simp
        _ ≤ ∏ i : ι, Real.exp ((s * c' i) ^ 2 / 2) :=
            Finset.prod_le_prod (fun i _ => (Real.cosh_pos _).le)
              (fun i _ => cosh_le_exp_half_sq _)
        _ = Real.exp (∑ i : ι, (s * c' i) ^ 2 / 2) := (Real.exp_sum _ _).symm
        _ = Real.exp ((Fintype.card ι : ℝ) * s ^ 2 / 2) := by
            congr 1
            have : ∀ i : ι, (s * c' i) ^ 2 / 2 = s ^ 2 / 2 := fun i => by
              rw [mul_pow, hc' i, mul_one]
            simp_rw [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    let m : ℝ := Fintype.card ι
    have hm_pos : 0 < m := by dsimp only [m]; exact_mod_cast hcard_pos
    let s : ℝ := u / m
    have hs_pos : 0 < s := div_pos hu hm_pos
    let E := Finset.univ.filter fun g : ι → Cube n => u ≤ ∑ i : ι, c' i * chi α (g i)
    have hmarkov : (E.card : ℝ) * Real.exp (s * u) ≤
        ∑ g : ι → Cube n, Real.exp (s * ∑ i : ι, c' i * chi α (g i)) := by
      calc (E.card : ℝ) * Real.exp (s * u)
          = ∑ _g ∈ E, Real.exp (s * u) := by simp
        _ ≤ ∑ g ∈ E, Real.exp (s * ∑ i : ι, c' i * chi α (g i)) :=
            Finset.sum_le_sum fun g hg =>
              Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hg).2 hs_pos.le)
        _ ≤ ∑ g : ι → Cube n, Real.exp (s * ∑ i : ι, c' i * chi α (g i)) :=
            Finset.sum_le_univ_sum_of_nonneg fun g => (Real.exp_pos _).le
    have hcard_g_pos : (0 : ℝ) < (Fintype.card (ι → Cube n) : ℝ) := by
      rw [Fintype.card_fun, card_cube]; positivity
    have hdiv : (E.card : ℝ) / (Fintype.card (ι → Cube n) : ℝ) * Real.exp (s * u) ≤
        Real.exp (m * s ^ 2 / 2) := by
      rw [div_mul_eq_mul_div]
      exact (div_le_div_of_nonneg_right hmarkov hcard_g_pos.le).trans (hMGF' s)
    calc (E.card : ℝ) / (Fintype.card (ι → Cube n) : ℝ)
        ≤ Real.exp (m * s ^ 2 / 2) / Real.exp (s * u) :=
          (le_div_iff₀ (Real.exp_pos _)).mpr hdiv
      _ = Real.exp (m * s ^ 2 / 2 - s * u) := (Real.exp_sub _ _).symm
      _ = Real.exp (-(u ^ 2 / (2 * m))) := by
          congr 1; dsimp only [s]; field_simp [hm_pos.ne']; ring
  have hpos_t := honeside c hc
  have hneg_t := honeside (fun i => -c i) (fun i => by rw [neg_sq, hc i])
  let E := Finset.univ.filter fun g : ι → Cube n => u ≤ |∑ i : ι, c i * chi α (g i)|
  let E₁ := Finset.univ.filter fun g : ι → Cube n => u ≤ ∑ i : ι, c i * chi α (g i)
  let E₂ := Finset.univ.filter fun g : ι → Cube n => u ≤ ∑ i : ι, (-c i) * chi α (g i)
  have hsub : E ⊆ E₁ ∪ E₂ := by
    intro g hg
    simp only [E, Finset.mem_filter, Finset.mem_univ, true_and, le_abs] at hg
    simp only [Finset.mem_union, E₁, E₂, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hg with h | h
    · left; exact h
    · right; simpa [neg_mul, Finset.sum_neg_distrib] using h
  have hcard_le : (E.card : ℝ) ≤ (E₁.card : ℝ) + (E₂.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le E₁ E₂)
  have hcard_g_pos : (0 : ℝ) < (Fintype.card (ι → Cube n) : ℝ) := by
    rw [Fintype.card_fun, card_cube]; positivity
  calc (E.card : ℝ) / (Fintype.card (ι → Cube n) : ℝ)
      ≤ ((E₁.card : ℝ) + (E₂.card : ℝ)) / (Fintype.card (ι → Cube n) : ℝ) :=
        div_le_div_of_nonneg_right hcard_le hcard_g_pos.le
    _ = (E₁.card : ℝ) / (Fintype.card (ι → Cube n) : ℝ) +
        (E₂.card : ℝ) / (Fintype.card (ι → Cube n) : ℝ) := add_div _ _ _
    _ ≤ Real.exp (-(u ^ 2 / (2 * (Fintype.card ι : ℝ)))) +
        Real.exp (-(u ^ 2 / (2 * (Fintype.card ι : ℝ)))) := add_le_add hpos_t hneg_t
    _ = 2 * Real.exp (-(u ^ 2 / (2 * (Fintype.card ι : ℝ)))) := by ring

-- Spike mean, covariance, variance, energy, DC comparison, and tail
private lemma spike_walsh_split {n : ℕ} (S : Finset (Cube n)) (y₀ α β : Cube n)
    (g : {x : Cube n // x ∉ S} → Cube n) :
    walsh (spikeMap S y₀ g) α β =
      chi α y₀ * (∑ x ∈ S, chi β x) / (2 ^ n : ℝ) +
      (∑ x : {x : Cube n // x ∉ S}, chi β x.1 * chi α (g x)) / (2 ^ n : ℝ) := by
  rw [walsh, ← add_div]
  congr 1
  have hsplit : ∑ x : Cube n, chi α (spikeMap S y₀ g x) * chi β x =
      (∑ x ∈ S, chi α (spikeMap S y₀ g x) * chi β x) +
      (∑ x ∈ Sᶜ, chi α (spikeMap S y₀ g x) * chi β x) := by
    rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
  rw [hsplit]
  congr 1
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx => by simp [spikeMap, hx]
  · rw [← Finset.sum_coe_sort (s := Sᶜ)]
    refine Finset.sum_bij (fun (x : ↥(Sᶜ)) _ => (⟨x.1, Finset.mem_compl.mp x.2⟩ : {x : Cube n // x ∉ S}))
      (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ h => Subtype.ext (congrArg (fun z : {x : Cube n // x ∉ S} => z.1) h))
      (fun b _ => ⟨⟨b.1, Finset.mem_compl.mpr b.2⟩, Finset.mem_univ _, rfl⟩)
      (fun x _ => by
        have hx : x.1 ∉ S := Finset.mem_compl.mp x.2
        simp [spikeMap, hx, mul_comm])

private lemma spikeAvg_walsh {n : ℕ} (S : Finset (Cube n)) (y₀ α β : Cube n)
    (hα : α ≠ zeroVec n) :
    spikeAvg S y₀ (fun f => walsh f α β) =
      chi α y₀ * (∑ x ∈ S, chi β x) / (2 ^ n : ℝ) := by
  rw [spikeAvg]
  simp_rw [spike_walsh_split S y₀ α β]
  have hpos : (Fintype.card ({x : Cube n // x ∉ S} → Cube n) : ℝ) ≠ 0 := by
    rw [card_outside_maps]; positivity
  rw [Finset.sum_add_distrib, add_div, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_div_cancel_left₀ _ hpos]
  suffices h0 : (∑ g : {x : Cube n // x ∉ S} → Cube n,
      (∑ x : {x : Cube n // x ∉ S}, chi β x.1 * chi α (g x)) / (2 ^ n : ℝ)) /
      (Fintype.card ({x : Cube n // x ∉ S} → Cube n) : ℝ) = 0 by linarith
  rw [← Finset.sum_div, div_div, mul_comm (2 ^ n : ℝ), ← div_div, Finset.sum_comm, Finset.sum_div]
  have hzero : ∀ x : {x : Cube n // x ∉ S},
      (∑ g : {x : Cube n // x ∉ S} → Cube n, chi β x.1 * chi α (g x)) /
        (Fintype.card ({x : Cube n // x ∉ S} → Cube n) : ℝ) = 0 := fun x => by
    rw [← Finset.mul_sum, mul_div_assoc, avg_chi_single hα x, mul_zero]
  rw [Finset.sum_congr rfl fun x _ => hzero x, Finset.sum_const_zero, zero_div]

private lemma spikeAvg_cov {n : ℕ} (S : Finset (Cube n)) (y₀ α α' β β' : Cube n)
    (hα : α ≠ zeroVec n) :
    spikeAvg S y₀ (fun f =>
      (walsh f α β - spikeAvg S y₀ (fun h => walsh h α β)) *
      (walsh f α' β' - spikeAvg S y₀ (fun h => walsh h α' β'))) =
      (if α = α' then (∑ x ∈ Sᶜ, chi β x * chi β' x) / (2 ^ n : ℝ) ^ 2 else 0) := by
  by_cases hα' : α' = zeroVec n
  · subst hα'
    have hne : α ≠ zeroVec n := hα
    rw [if_neg hne, spikeAvg]
    have hzero : ∀ f, walsh f (zeroVec n) β' - spikeAvg S y₀ (fun h => walsh h (zeroVec n) β') = 0 := by
      intro f
      have hcard_pos : (Fintype.card ({x : Cube n // x ∉ S} → Cube n) : ℝ) ≠ 0 := by
        rw [card_outside_maps]; positivity
      simp only [spikeAvg, walsh_zero_left, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hcard_pos, sub_self]
    simp [hzero]
  · rw [spikeAvg, spikeAvg_walsh S y₀ α β hα, spikeAvg_walsh S y₀ α' β' hα']
    simp_rw [spike_walsh_split S y₀ α β, spike_walsh_split S y₀ α' β', add_sub_cancel_left]
    have hpull : ∀ g : {x : Cube n // x ∉ S} → Cube n,
        (∑ x : {x : Cube n // x ∉ S}, chi β x.1 * chi α (g x)) / (2 ^ n : ℝ) *
        ((∑ x : {x : Cube n // x ∉ S}, chi β' x.1 * chi α' (g x)) / (2 ^ n : ℝ)) =
        ((∑ x : {x : Cube n // x ∉ S}, chi β x.1 * chi α (g x)) *
         (∑ x : {x : Cube n // x ∉ S}, chi β' x.1 * chi α' (g x))) / (2 ^ n : ℝ) ^ 2 :=
      fun _ => by ring
    simp_rw [hpull]
    rw [← Finset.sum_div, div_div, mul_comm ((2 ^ n : ℝ) ^ 2), ← div_div]
    rw [avg_sum_chi_mul_sum_chi (ι := {x : Cube n // x ∉ S}) hα
      (fun x => chi β x.1) (fun x => chi β' x.1)]
    by_cases ha : α = α'
    · subst ha; simp only [↓reduceIte]; congr 1
      rw [← Finset.sum_coe_sort Sᶜ]
      refine Finset.sum_bij (fun (x : {x : Cube n // x ∉ S}) _ => ⟨x.1, Finset.mem_compl.mpr x.2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ h => Subtype.ext (congrArg (fun z : ↥(Sᶜ) => z.1) h))
        (fun b _ => ⟨⟨b.1, Finset.mem_compl.mp b.2⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    · simp [ha]

private lemma sum_chi_sq_card {n : ℕ} (S : Finset (Cube n)) :
    ∑ γ : Cube n, (∑ x ∈ S, chi γ x) ^ 2 = (S.card : ℝ) * (2 ^ n : ℝ) := by
  calc ∑ γ : Cube n, (∑ x ∈ S, chi γ x) ^ 2
      = ∑ γ : Cube n, ∑ x ∈ S, ∑ y ∈ S, chi γ x * chi γ y := by
        refine Finset.sum_congr rfl fun γ _ => by rw [sq, Finset.sum_mul_sum]
    _ = ∑ x ∈ S, ∑ y ∈ S, ∑ γ : Cube n, chi γ x * chi γ y := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => by rw [Finset.sum_comm]
    _ = ∑ x ∈ S, (2 ^ n : ℝ) := by
        refine Finset.sum_congr rfl fun x hx => by
          simp [sum_chi_mul_right_eq, hx]
    _ = (S.card : ℝ) * (2 ^ n : ℝ) := by simp

private lemma card_cube_weight {n k : ℕ} :
    (Finset.univ.filter fun β : Cube n => weight β = k).card = Nat.choose n k := by
  let e : Cube n ≃ Finset (Fin n) :=
    { toFun := fun β => Finset.univ.filter fun i => β i = true
      invFun := fun s i => decide (i ∈ s)
      left_inv := fun β => by ext i; simp
      right_inv := fun s => by ext i; simp }
  have hcard : (Finset.univ.filter fun β : Cube n => weight β = k).card =
      (Finset.powersetCard k (Finset.univ : Finset (Fin n))).card := by
    refine Finset.card_bij (fun β _ => e β)
      (fun β hβ => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hβ).2⟩)
      (fun a _ b _ h => e.injective h)
      (fun s hs => ⟨e.symm s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        change (e (e.symm s)).card = k
        rw [e.apply_symm_apply]
        exact (Finset.mem_powersetCard.mp hs).2⟩, e.apply_symm_apply s⟩)
  rw [hcard, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma sum_weight_var (n : ℕ) :
    ∑ β : Cube n, ((weight β : ℝ) - (n : ℝ) / 2) ^ 2 = (2 ^ n : ℝ) * ((n : ℝ) / 4) := by
  have hwt : ∀ β : Cube n, (weight β : ℝ) - (n : ℝ) / 2 =
      -(1 / 2 : ℝ) * ∑ i : Fin n, (if β i then (-1 : ℝ) else 1) := by
    intro β
    have h1 : (∑ i : Fin n, (if β i then (-1 : ℝ) else 1)) =
        (n : ℝ) - 2 * (weight β : ℝ) := by
      have : ∀ i : Fin n, (if β i then (-1 : ℝ) else 1) = 1 - 2 * (if β i = true then (1 : ℝ) else 0) :=
        fun i => by cases β i <;> norm_num
      simp_rw [this, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Finset.sum_boole]
      rfl
    rw [h1]; ring
  simp_rw [hwt, mul_pow]
  rw [← Finset.mul_sum]
  have hsum : ∑ β : Cube n, (∑ i : Fin n, (if β i then (-1 : ℝ) else 1)) ^ 2 =
      (n : ℝ) * (2 ^ n : ℝ) := by
    let e_i : Fin n → Cube n := fun i j => decide (j = i)
    have hchi_ei : ∀ (i : Fin n) (β : Cube n), chi (e_i i) β = if β i then (-1 : ℝ) else 1 := by
      intro i β
      have hfilt : (Finset.univ.filter fun j : Fin n => e_i i j = true ∧ β j = true) =
          if β i = true then {i} else ∅ := by
        ext j; by_cases hj : j = i <;> cases hβ : β i <;> simp [e_i, hj, hβ]
      simp only [chi, hfilt]
      cases β i <;> simp
    simp_rw [← hchi_ei]
    calc ∑ β : Cube n, (∑ i : Fin n, chi (e_i i) β) ^ 2
        = ∑ β : Cube n, ∑ i : Fin n, ∑ j : Fin n, chi (e_i i) β * chi (e_i j) β := by
          refine Finset.sum_congr rfl fun β _ => by rw [sq, Finset.sum_mul_sum]
      _ = ∑ i : Fin n, ∑ j : Fin n, ∑ β : Cube n, chi (e_i i) β * chi (e_i j) β := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => by rw [Finset.sum_comm]
      _ = ∑ i : Fin n, (2 ^ n : ℝ) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have hinj : Function.Injective e_i := fun a b hab => by
            have := congrFun hab a; simp [e_i] at this; exact this
          simp [sum_chi_mul_eq, hinj.eq_iff]
      _ = (n : ℝ) * (2 ^ n : ℝ) := by simp
  rw [hsum]; ring

private lemma uniformAvg_eq_spikeAvg_empty {n : ℕ} (Φ : (Cube n → Cube n) → ℝ) :
    uniformAvg Φ = spikeAvg ∅ (zeroVec n) Φ := by
  let e : (Cube n → Cube n) ≃ ({x : Cube n // x ∉ (∅ : Finset (Cube n))} → Cube n) :=
    { toFun := fun f x => f x.1
      invFun := fun g x => g ⟨x, Finset.notMem_empty x⟩
      left_inv := fun f => rfl
      right_inv := fun g => rfl }
  have hcard : Fintype.card (Cube n → Cube n) =
      Fintype.card ({x : Cube n // x ∉ (∅ : Finset (Cube n))} → Cube n) := Fintype.card_congr e
  have hsum : ∑ f : Cube n → Cube n, Φ f =
      ∑ g : {x : Cube n // x ∉ (∅ : Finset (Cube n))} → Cube n,
        Φ (spikeMap ∅ (zeroVec n) g) := by
    rw [← Equiv.sum_comp e.symm]
    refine Finset.sum_congr rfl fun g _ => ?_
    rfl
  rw [uniformAvg, spikeAvg, hsum, hcard]

private lemma uniformProb_eq_spikeProb_empty {n : ℕ} (P : (Cube n → Cube n) → Prop) :
    uniformProb P = spikeProb ∅ (zeroVec n) P := by
  let e : (Cube n → Cube n) ≃ ({x : Cube n // x ∉ (∅ : Finset (Cube n))} → Cube n) :=
    { toFun := fun f x => f x.1
      invFun := fun g x => g ⟨x, Finset.notMem_empty x⟩
      left_inv := fun f => rfl
      right_inv := fun g => rfl }
  have hcard_tot : Fintype.card (Cube n → Cube n) =
      Fintype.card ({x : Cube n // x ∉ (∅ : Finset (Cube n))} → Cube n) := Fintype.card_congr e
  have hcard_filt :
      (Finset.univ.filter P).card =
      (Finset.univ.filter fun g : {x : Cube n // x ∉ (∅ : Finset (Cube n))} → Cube n =>
        P (spikeMap ∅ (zeroVec n) g)).card := by
    refine Finset.card_bij (fun f _ => e f)
      (fun f hf => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have hEq : spikeMap ∅ (zeroVec n) (e f) = f := by ext x; simp [e, spikeMap]
        rw [hEq]; exact (Finset.mem_filter.mp hf).2⟩)
      (fun a _ b _ h => e.injective h)
      (fun g hg => ⟨e.symm g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have hEq : e.symm g = spikeMap ∅ (zeroVec n) g := by ext x; simp [e, spikeMap]
        rw [hEq]; exact (Finset.mem_filter.mp hg).2⟩, e.apply_symm_apply g⟩)
  rw [uniformProb, spikeProb, hcard_filt, hcard_tot]

private lemma spike_tail {n : ℕ} (S : Finset (Cube n)) (y₀ α β : Cube n)
    (hα : α ≠ zeroVec n) {t : ℝ} (ht : 0 < t) :
    spikeProb S y₀ (fun f => t ≤ |walsh f α β - spikeAvg S y₀ (fun h => walsh h α β)|) ≤
      if S.card < 2 ^ n then
        2 * Real.exp (-((2 ^ n : ℝ) ^ 2 * t ^ 2) / (2 * ((2 ^ n - S.card : ℕ) : ℝ)))
      else 0 := by
  rw [spikeProb, spikeAvg_walsh S y₀ α β hα]
  simp_rw [spike_walsh_split S y₀ α β, add_sub_cancel_left]
  by_cases hlt : S.card < 2 ^ n
  · rw [if_pos hlt]
    have hcard_out : 0 < Fintype.card {x : Cube n // x ∉ S} := by
      rw [card_outside]; omega
    have hden_pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
    have hfilt : (Finset.univ.filter fun g : {x : Cube n // x ∉ S} → Cube n =>
        t ≤ |(∑ x : {x : Cube n // x ∉ S}, chi β x.1 * chi α (g x)) / (2 ^ n : ℝ)|) =
        Finset.univ.filter fun g : {x : Cube n // x ∉ S} → Cube n =>
          (2 ^ n : ℝ) * t ≤ |∑ x : {x : Cube n // x ∉ S}, chi β x.1 * chi α (g x)| := by
      ext g; simp only [Finset.mem_filter, Finset.mem_univ, true_and, abs_div,
        abs_of_pos hden_pos, le_div_iff₀ hden_pos, mul_comm t]
    rw [hfilt]
    have htl := tail_sum_chi (ι := {x : Cube n // x ∉ S}) hα (fun x => chi β x.1)
      (fun x => chi_sq β x.1) hcard_out (mul_pos hden_pos ht)
    have hcast : (Fintype.card {x : Cube n // x ∉ S} : ℝ) = ((2 ^ n - S.card : ℕ) : ℝ) := by
      rw [card_outside]
    rw [hcast] at htl
    refine htl.trans_eq ?_
    congr 2; rw [neg_div]; congr 1; ring
  · rw [if_neg hlt]
    have hfull : Fintype.card {x : Cube n // x ∉ S} = 0 := by rw [card_outside]; omega
    have hemp_t : IsEmpty {x : Cube n // x ∉ S} := Fintype.card_eq_zero_iff.mp hfull
    have hemp : (Finset.univ.filter fun g : {x : Cube n // x ∉ S} → Cube n =>
        t ≤ |(∑ x : {x : Cube n // x ∉ S}, chi β x.1 * chi α (g x)) / (2 ^ n : ℝ)|) = ∅ := by
      ext g; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rw [Finset.sum_eq_zero (fun x _ => (hemp_t.false x).elim)]
      simp [not_le.mpr ht]
    rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div]

end OMA449793

open OMA.S_mo_449793_c2 in
open scoped BigOperators Classical in
theorem OMA.solution : type_of% @OMA.S_mo_449793_c2.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1: α = 0 deterministic
    intro n f β
    exact OMA449793.walsh_zero_left f β
  · -- Part 2: Parseval
    intro n f α
    exact OMA449793.parseval f α
  · -- Part 3: Unspiked moments and sub-Gaussian tail
    intro n α α' β β' hα hα'
    have hmean : uniformAvg (fun f => walsh f α β) = 0 := by
      rw [OMA449793.uniformAvg_eq_spikeAvg_empty, OMA449793.spikeAvg_walsh ∅ (zeroVec n) α β hα]
      simp
    have hcov : uniformAvg (fun f => walsh f α β * walsh f α' β') =
        if α = α' ∧ β = β' then (1 : ℝ) / (2 ^ n : ℝ) else 0 := by
      rw [OMA449793.uniformAvg_eq_spikeAvg_empty]
      have h0 : ∀ α₀ β₀, α₀ ≠ zeroVec n →
          spikeAvg ∅ (zeroVec n) (fun h => walsh h α₀ β₀) = 0 := fun α₀ β₀ ha => by
        rw [OMA449793.spikeAvg_walsh ∅ (zeroVec n) α₀ β₀ ha]; simp
      have hstep := OMA449793.spikeAvg_cov ∅ (zeroVec n) α α' β β' hα
      rw [h0 α β hα, h0 α' β' hα'] at hstep
      simp only [sub_zero, Finset.compl_empty] at hstep ⊢
      have horth : ∑ x : Cube n, chi β x * chi β' x = if β = β' then (2 ^ n : ℝ) else 0 :=
        OMA449793.sum_chi_mul_eq β β'
      by_cases ha : α = α' <;> by_cases hb : β = β'
      · simp [ha, hb, horth] at hstep ⊢
        rw [hstep, show ∑ x : Cube n, chi β' x * chi β' x = (2 ^ n : ℝ) by
          simp_rw [← sq, OMA449793.chi_sq]; simp [OMA449793.card_cube]]
        field_simp
      · simp [ha, hb, horth] at hstep ⊢; exact hstep
      · simp [ha, hb] at hstep ⊢; exact hstep
      · simp [ha, hb] at hstep ⊢; exact hstep
    have h4 : uniformAvg (fun f => walsh f α β ^ 4) =
        (3 * (2 ^ n : ℝ) - 2) / (2 ^ n : ℝ) ^ 3 := by
      rw [OMA449793.uniformAvg_eq_spikeAvg_empty, spikeAvg]
      have hsp : ∀ g : {x : Cube n // x ∉ (∅ : Finset (Cube n))} → Cube n,
          walsh (spikeMap ∅ (zeroVec n) g) α β ^ 4 =
            (∑ x : {x : Cube n // x ∉ (∅ : Finset (Cube n))}, chi β x.1 * chi α (g x)) ^ 4 /
              (2 ^ n : ℝ) ^ 4 := fun g => by
        rw [OMA449793.spike_walsh_split ∅ (zeroVec n) α β g]; simp [div_pow]
      simp_rw [hsp]
      rw [← Finset.sum_div, div_div, mul_comm ((2 ^ n : ℝ) ^ 4), ← div_div]
      rw [OMA449793.avg_sum_chi_fourth (ι := {x : Cube n // x ∉ (∅ : Finset (Cube n))})
        hα (fun x => chi β x.1) (fun x => OMA449793.chi_sq β x.1)]
      have hcard : (Fintype.card {x : Cube n // x ∉ (∅ : Finset (Cube n))} : ℝ) = (2 ^ n : ℝ) := by
        rw [OMA449793.card_outside]; simp
      rw [hcard]; field_simp
    have htail : ∀ t : ℝ, 0 < t →
        uniformProb (fun f => t ≤ |walsh f α β|) ≤ 2 * Real.exp (-((2 ^ n : ℝ) * t ^ 2 / 2)) := by
      intro t ht
      rw [OMA449793.uniformProb_eq_spikeProb_empty]
      have h0 : spikeAvg ∅ (zeroVec n) (fun h => walsh h α β) = 0 := by
        rw [OMA449793.spikeAvg_walsh ∅ (zeroVec n) α β hα]; simp
      have hst := OMA449793.spike_tail ∅ (zeroVec n) α β hα ht
      rw [h0] at hst
      simp only [sub_zero, Finset.card_empty, Nat.sub_zero, Nat.cast_pow, Nat.cast_ofNat] at hst
      have hpos : 0 < 2 ^ n := by positivity
      rw [if_pos hpos] at hst
      refine hst.trans_eq ?_
      congr 2; field_simp
    exact ⟨hmean, hcov, h4, htail⟩
  · -- Part 4: Weight-k energy and concentration around n / 2
    intro n α hα
    have hvar : ∀ β : Cube n, uniformAvg (fun f => walsh f α β ^ 2) = (1 : ℝ) / (2 ^ n : ℝ) := by
      intro β
      rw [OMA449793.uniformAvg_eq_spikeAvg_empty]
      have h0 : spikeAvg ∅ (zeroVec n) (fun h => walsh h α β) = 0 := by
        rw [OMA449793.spikeAvg_walsh ∅ (zeroVec n) α β hα]; simp
      have hst := OMA449793.spikeAvg_cov ∅ (zeroVec n) α α β β hα
      rw [h0] at hst
      simp only [sub_zero, ← sq, ↓reduceIte, Finset.compl_empty] at hst
      rw [hst]
      have hsq : ∑ x : Cube n, chi β x ^ 2 = (2 ^ n : ℝ) := by
        simp [OMA449793.chi_sq, OMA449793.card_cube]
      rw [hsq]; field_simp
    constructor
    · intro k
      rw [uniformAvg, Finset.sum_comm, Finset.sum_div]
      have hswap : ∀ β ∈ Finset.univ.filter (fun β : Cube n => weight β = k),
          (∑ f : Cube n → Cube n, walsh f α β ^ 2) / (Fintype.card (Cube n → Cube n) : ℝ) =
            (1 : ℝ) / (2 ^ n : ℝ) := fun β _ => hvar β
      rw [Finset.sum_congr rfl hswap, Finset.sum_const, nsmul_eq_mul, OMA449793.card_cube_weight]
      ring
    · intro ε hn hε
      let B := Finset.univ.filter fun β : Cube n => ε * (n : ℝ) ≤ |(weight β : ℝ) - (n : ℝ) / 2|
      rw [uniformAvg, Finset.sum_comm, Finset.sum_div]
      have hswap : ∀ β ∈ B,
          (∑ f : Cube n → Cube n, walsh f α β ^ 2) / (Fintype.card (Cube n → Cube n) : ℝ) =
            (1 : ℝ) / (2 ^ n : ℝ) := fun β _ => hvar β
      rw [Finset.sum_congr rfl hswap, Finset.sum_const, nsmul_eq_mul]
      have hmarkov : (B.card : ℝ) * (ε * (n : ℝ)) ^ 2 ≤ (2 ^ n : ℝ) * ((n : ℝ) / 4) := by
        calc (B.card : ℝ) * (ε * (n : ℝ)) ^ 2
            = ∑ _β ∈ B, (ε * (n : ℝ)) ^ 2 := by simp
          _ ≤ ∑ β ∈ B, ((weight β : ℝ) - (n : ℝ) / 2) ^ 2 :=
              Finset.sum_le_sum fun β hβ => by
                have hge : ε * (n : ℝ) ≤ |(weight β : ℝ) - (n : ℝ) / 2| := (Finset.mem_filter.mp hβ).2
                have hnn : 0 ≤ ε * (n : ℝ) := by positivity
                calc (ε * (n : ℝ)) ^ 2 ≤ |(weight β : ℝ) - (n : ℝ) / 2| ^ 2 :=
                      pow_le_pow_left₀ hnn hge 2
                  _ = ((weight β : ℝ) - (n : ℝ) / 2) ^ 2 := sq_abs _
          _ ≤ ∑ β : Cube n, ((weight β : ℝ) - (n : ℝ) / 2) ^ 2 :=
              Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
          _ = (2 ^ n : ℝ) * ((n : ℝ) / 4) := OMA449793.sum_weight_var n
      have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have h2pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
      have hden_pos : (0 : ℝ) < (ε * (n : ℝ)) ^ 2 := by positivity
      have hcard_le : (B.card : ℝ) ≤ (2 ^ n : ℝ) * ((n : ℝ) / 4) / (ε * (n : ℝ)) ^ 2 :=
        (le_div_iff₀ hden_pos).mpr hmarkov
      calc (B.card : ℝ) * (1 / (2 ^ n : ℝ))
          ≤ ((2 ^ n : ℝ) * ((n : ℝ) / 4) / (ε * (n : ℝ)) ^ 2) * (1 / (2 ^ n : ℝ)) :=
            mul_le_mul_of_nonneg_right hcard_le (by positivity)
        _ = 1 / (4 * (n : ℝ) * ε ^ 2) := by
            field_simp [h2pos.ne', hnpos.ne', hε.ne']
  · -- Part 5: Planted spike
    intro n S y₀ α α' β β' hα hα'
    have hmean := OMA449793.spikeAvg_walsh S y₀ α β hα
    have hmean0 : spikeAvg S y₀ (fun f => walsh f α (zeroVec n)) =
        chi α y₀ * (S.card : ℝ) / (2 ^ n : ℝ) := by
      rw [OMA449793.spikeAvg_walsh S y₀ α (zeroVec n) hα]
      simp [OMA449793.chi_zero_left]
    have hcov := OMA449793.spikeAvg_cov S y₀ α α' β β' hα
    have hvar : spikeAvg S y₀ (fun f =>
        (walsh f α β - spikeAvg S y₀ (fun h => walsh h α β)) ^ 2) =
        ((2 ^ n - S.card : ℕ) : ℝ) / (2 ^ n : ℝ) ^ 2 := by
      have hv := OMA449793.spikeAvg_cov S y₀ α α β β hα
      simp only [← sq, ↓reduceIte] at hv
      rw [hv]; congr 1
      have hsum : ∑ x ∈ Sᶜ, chi β x ^ 2 = (Sᶜ.card : ℝ) := by
        simp [OMA449793.chi_sq]
      rw [hsum, Finset.card_compl, OMA449793.card_cube]
    have hbias : ∑ γ : Cube n, spikeAvg S y₀ (fun f => walsh f α γ) ^ 2 =
        (S.card : ℝ) / (2 ^ n : ℝ) := by
      have hterm : ∀ γ : Cube n, spikeAvg S y₀ (fun f => walsh f α γ) ^ 2 =
          (∑ x ∈ S, chi γ x) ^ 2 / (2 ^ n : ℝ) ^ 2 := fun γ => by
        rw [OMA449793.spikeAvg_walsh S y₀ α γ hα, div_pow, mul_pow, OMA449793.chi_sq, one_mul]
      simp_rw [hterm]
      rw [← Finset.sum_div, OMA449793.sum_chi_sq_card]
      have h2pos : (2 ^ n : ℝ) ≠ 0 := by positivity
      field_simp [h2pos]
    have hms0 : spikeAvg S y₀ (fun f => walsh f α (zeroVec n) ^ 2) =
        ((S.card : ℝ) ^ 2 + ((2 ^ n - S.card : ℕ) : ℝ)) / (2 ^ n : ℝ) ^ 2 := by
      have hvar0 : spikeAvg S y₀ (fun f =>
          (walsh f α (zeroVec n) - spikeAvg S y₀ (fun h => walsh h α (zeroVec n))) ^ 2) =
          ((2 ^ n - S.card : ℕ) : ℝ) / (2 ^ n : ℝ) ^ 2 := by
        have hv := OMA449793.spikeAvg_cov S y₀ α α (zeroVec n) (zeroVec n) hα
        simp only [← sq, ↓reduceIte] at hv
        rw [hv]; congr 1
        simp [OMA449793.chi_sq, Finset.card_compl, OMA449793.card_cube]
      have hcard_pos : (Fintype.card ({x : Cube n // x ∉ S} → Cube n) : ℝ) ≠ 0 := by
        rw [OMA449793.card_outside_maps]; positivity
      have hdecomp : ∀ (μ : ℝ),
          spikeAvg S y₀ (fun f => (walsh f α (zeroVec n) - μ) ^ 2) =
            spikeAvg S y₀ (fun f => walsh f α (zeroVec n) ^ 2) -
            2 * μ * spikeAvg S y₀ (fun f => walsh f α (zeroVec n)) + μ ^ 2 := fun μ => by
        simp only [spikeAvg]
        have : ∀ g, (walsh (spikeMap S y₀ g) α (zeroVec n) - μ) ^ 2 =
            walsh (spikeMap S y₀ g) α (zeroVec n) ^ 2 -
            2 * μ * walsh (spikeMap S y₀ g) α (zeroVec n) + μ ^ 2 := fun _ => by ring
        simp_rw [this]
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul, add_div, sub_div,
          mul_div_assoc, mul_div_cancel_left₀ _ hcard_pos]
      have hd := hdecomp (spikeAvg S y₀ (fun h => walsh h α (zeroVec n)))
      rw [hvar0, hmean0] at hd
      have hmsq : (chi α y₀ * (S.card : ℝ) / (2 ^ n : ℝ)) ^ 2 = (S.card : ℝ) ^ 2 / (2 ^ n : ℝ) ^ 2 := by
        rw [div_pow, mul_pow, OMA449793.chi_sq, one_mul]
      rw [add_div]; linarith [hd, hmsq]
    have hgt : 2 ≤ S.card →
        1 / (2 ^ n : ℝ) < spikeAvg S y₀ (fun f => walsh f α (zeroVec n) ^ 2) := by
      intro h2
      rw [hms0]
      have hle : S.card ≤ 2 ^ n := (Finset.card_le_univ S).trans_eq (OMA449793.card_cube n)
      have h2pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
      have hsub_cast : ((2 ^ n - S.card : ℕ) : ℝ) = (2 ^ n : ℝ) - (S.card : ℝ) := by rw [Nat.cast_sub hle, Nat.cast_pow, Nat.cast_ofNat]
      rw [hsub_cast, show 1 / (2 ^ n : ℝ) = (2 ^ n : ℝ) / (2 ^ n : ℝ) ^ 2 by field_simp [h2pos.ne']]
      refine div_lt_div_of_pos_right ?_ (sq_pos_of_pos h2pos)
      have h2r : (2 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast h2
      nlinarith [h2r]
    have htail : ∀ t : ℝ, 0 < t →
        spikeProb S y₀ (fun f => t ≤ |walsh f α β - spikeAvg S y₀ (fun h => walsh h α β)|) ≤
          if S.card < 2 ^ n then
            2 * Real.exp (-((2 ^ n : ℝ) ^ 2 * t ^ 2) / (2 * ((2 ^ n - S.card : ℕ) : ℝ)))
          else 0 := fun t ht => OMA449793.spike_tail S y₀ α β hα ht
    exact ⟨hmean, hmean0, hcov, hvar, hbias, hms0, hgt, htail⟩
  · -- Part 6: Original n = 1 rational identity of mo-449793
    let e2 : Bool × Bool ≃ (Fin 2 → Bool) :=
      { toFun := fun p => ![p.1, p.2]
        invFun := fun f => (f 0, f 1)
        left_inv := fun _ => rfl
        right_inv := fun f => by ext i; fin_cases i <;> rfl }
    constructor <;>
    · rw [← Equiv.sum_comp e2, Fintype.sum_prod_type]
      simp only [Fintype.sum_bool]
      have h00 : e2 (false, false) = ![false, false] := rfl
      have h01 : e2 (false, true) = ![false, true] := rfl
      have h10 : e2 (true, false) = ![true, false] := rfl
      have h11 : e2 (true, true) = ![true, true] := rfl
      rw [h00, h01, h10, h11]
      norm_num
