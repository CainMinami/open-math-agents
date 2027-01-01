import OMAStatements.S_mo_462247_c2

open PowerSeries OMA.S_mo_462247_c2
open Polynomial (aeval)

noncomputable section
namespace Filling

/- 取 Y 次数最小的关系。特征为零，故偏导在 F 处不消失。 -/
private lemma simple_relation (F : PowerSeries ℂ) (h : IsAlgebraic (Polynomial ℂ) F) :
    ∃ P : Polynomial (Polynomial ℂ), P ≠ 0 ∧ aeval F P = 0 ∧ aeval F P.derivative ≠ 0 := by
  classical
  have ex : ∃ d : ℕ, ∃ P : Polynomial (Polynomial ℂ),
      P ≠ 0 ∧ aeval F P = 0 ∧ P.natDegree = d := by
    obtain ⟨P, hp, he⟩ := h
    exact ⟨_, P, hp, he, rfl⟩
  obtain ⟨P, hp, he, hd⟩ := Nat.find_spec ex
  refine ⟨P, hp, he, ?_⟩
  have hn : P.derivative ≠ 0 := by
    intro hz
    have hc := Polynomial.eq_C_of_derivative_eq_zero hz
    rw [hc, Polynomial.aeval_C, PowerSeries.algebraMap_apply'] at he
    change PowerSeries.map (RingHom.id ℂ) (P.coeff 0 : PowerSeries ℂ) = 0 at he
    rw [PowerSeries.map_id, id_eq] at he
    have h0 : P.coeff 0 = 0 := Polynomial.coe_injective ℂ (by simpa using he)
    exact hp (hc.trans (by rw [h0, map_zero]))
  intro he'
  have hle := Nat.find_min' ex ⟨P.derivative, hn, he', rfl⟩
  rw [← hd] at hle
  exact (Polynomial.natDegree_derivative_lt (Polynomial.derivative_ne_zero.mp hn)).not_ge hle

/- 在 F 处对截断作 Taylor 展开。余项含 x^(2n)，故不影响第 k+n 项。 -/
private lemma prefix_coeff (F : PowerSeries ℂ) (P : Polynomial (Polynomial ℂ))
    (k n : ℕ) (hk : ∀ j < k, coeff j (aeval F P.derivative) = 0) (hn : k < n) :
    coeff (k + n) (aeval (F.trunc n : PowerSeries ℂ) P) =
      coeff (k + n) (aeval F P) - coeff k (aeval F P.derivative) * coeff n F := by
  let T := mk fun i => coeff (i + n) F
  have ht : F + -(X ^ n * T) = (F.trunc n : PowerSeries ℂ) := by
    have hx : F = X ^ n * T + (F.trunc n : PowerSeries ℂ) := eq_X_pow_mul_shift_add_trunc n F
    exact sub_eq_iff_eq_add.mpr (hx.trans (add_comm _ _))
  obtain ⟨c, hc⟩ := (P.map (algebraMap (Polynomial ℂ) (PowerSeries ℂ))).exists_mul_sq_add_linear_part_eq_eval_add
    F (-(X ^ n * T))
  rw [ht, Polynomial.derivative_map] at hc
  simp only [Polynomial.eval_map_algebraMap] at hc
  obtain ⟨G, hG⟩ := X_pow_dvd_iff.mpr hk
  have hquad : coeff (k + n) (c * (-(X ^ n * T)) ^ 2) = 0 := by
    rw [show c * (-(X ^ n * T)) ^ 2 = X ^ (n + n) * (c * T ^ 2) by rw [pow_add]; ring,
      coeff_X_pow_mul', if_neg (by omega)]
  have hlin : coeff (k + n) (aeval F P.derivative * -(X ^ n * T)) =
      -(coeff k (aeval F P.derivative) * coeff n F) := by
    rw [hG, show X ^ k * G * -(X ^ n * T) = -(X ^ (k + n) * (G * T)) by rw [pow_add]; ring,
      map_neg, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
      coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, coeff_zero_eq_constantCoeff_apply,
      map_mul, coeff_zero_eq_constantCoeff_apply]
    rw [← coeff_zero_eq_constantCoeff_apply T, show coeff 0 T = coeff n F by simp only [T, coeff_mk, zero_add]]
  rw [← hc, map_add, map_add, hquad, hlin]
  ring

private lemma algebraic_iff (F : PowerSeries ℂ) :
    IsAlgebraic (Polynomial ℂ) F ↔ ConvolutionRecurrence F := by
  constructor
  · intro h
    obtain ⟨P, hp, he, hd⟩ := simple_relation F h
    let k := (aeval F P.derivative).order.toNat
    have hk : ∀ j < k, coeff j (aeval F P.derivative) = 0 :=
      fun j hj => coeff_of_lt_order_toNat j hj
    refine ⟨P, k, _, hp, coeff_order hd, hk, rfl, by simp [he], ?_⟩
    intro n hn
    rw [eq_div_iff (coeff_order hd), prefix_coeff F P k n hk hn, he, map_zero]
    ring
  · rintro ⟨P, k, u, hp, hu, hk, he, hinit, hr⟩
    refine ⟨P, hp, ?_⟩
    ext j
    rw [map_zero]
    by_cases hj : j ≤ k + k
    · exact hinit j hj
    have hn : k < j - k := by omega
    have h := (eq_div_iff hu).mp (hr _ hn)
    rw [prefix_coeff F P k _ hk hn, he, Nat.add_sub_of_le (by omega : k ≤ j)] at h
    linear_combination h

/- 对以 n 为行、以移位 i 为列的矩阵，取多项式系数的列关系。
逐列乘有理函数时统一清分母，无需排除任何初始行。 -/
private def Relation (v : ℕ → ℕ → ℂ) : Prop :=
  ∃ (s : Finset ℕ) (p : ℕ → Polynomial ℂ), (∃ i ∈ s, p i ≠ 0) ∧
    ∀ n : ℕ, ∑ i ∈ s, (p i).eval (n : ℂ) * v n i = 0

private lemma rescale_relation {v w : ℕ → ℕ → ℂ} (hv : Relation v)
    (A B : ℕ → Polynomial ℂ) (g : ℕ → ℂ)
    (ha : ∀ i, A i ≠ 0) (hb : ∀ i, B i ≠ 0)
    (hw : ∀ n i : ℕ, (A i).eval (n : ℂ) * w n i =
      (B i).eval (n : ℂ) * v n i * g n) : Relation w := by
  obtain ⟨s, p, ⟨j, hj, hp⟩, h⟩ := hv
  refine ⟨s, fun i => p i * A i * ∏ l ∈ s.erase i, B l, ⟨j, hj, ?_⟩, ?_⟩
  · exact mul_ne_zero (mul_ne_zero hp (ha j)) (Finset.prod_ne_zero_iff.mpr fun l _ => hb l)
  intro n
  calc
    _ = (∑ i ∈ s, (p i).eval (n : ℂ) * v n i) * g n *
        (∏ l ∈ s, B l).eval (n : ℂ) := by
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [← Finset.mul_prod_erase s B hi]
      simp only [Polynomial.eval_mul]
      linear_combination (p i).eval (n : ℂ) * (∏ l ∈ s.erase i, B l).eval (n : ℂ) * hw n i
    _ = 0 := by rw [h, zero_mul, zero_mul]

private def rising (a k : ℕ) : Polynomial ℂ :=
  ∏ j ∈ Finset.range k, (Polynomial.C (a : ℂ) * Polynomial.X + 1 + Polynomial.C (j : ℂ))

private lemma rising_eval (a k n : ℕ) :
    (rising a k).eval (n : ℂ) = ((n * a + 1).ascFactorial k : ℂ) := by
  induction k with
  | zero => simp [rising]
  | succ k ih =>
    unfold rising at *
    rw [Finset.prod_range_succ, Polynomial.eval_mul, ih, Nat.ascFactorial_succ]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_one, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
    ring

private lemma rising_ne (a k : ℕ) : rising a k ≠ 0 := by
  intro h
  have he := rising_eval a k 0
  rw [h, Polynomial.eval_zero] at he
  exact (Nat.cast_ne_zero.mpr (Nat.ascFactorial_pos (0 * a) k).ne' :
    (((0 * a + 1).ascFactorial k : ℕ) : ℂ) ≠ 0) he.symm

private lemma theta_coeff (F : PowerSeries ℂ) (n : ℕ) :
    coeff n (theta F) = (n : ℂ) * coeff n F := by
  unfold theta
  rw [← pow_one (X : PowerSeries ℂ)]
  cases n with
  | zero => simp
  | succ n =>
    rw [coeff_X_pow_mul, coeff_derivative, Nat.cast_succ, mul_comm]

private lemma act_coeff (p : Polynomial ℂ) (F : PowerSeries ℂ) (n : ℕ) :
    coeff n (act p F) = p.eval (n : ℂ) * coeff n F := by
  have hp (j : ℕ) : coeff n (theta^[j] F) = (n : ℂ)^j * coeff n F := by
    induction j with
    | zero => simp
    | succ j ih => rw [Function.iterate_succ_apply', theta_coeff, ih, pow_succ']; ring
  rw [act, map_sum, Polynomial.eval_eq_sum, Polynomial.sum_def, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by rw [coeff_C_mul, hp, mul_assoc]

private lemma ode (F : PowerSeries ℂ) (h : Relation fun n i => coeff (n + i) F) :
    DFinite F := by
  have h' : Relation fun n i => coeff n ((derivative ℂ)^[i] F) := by
    refine rescale_relation h (fun _ => 1) (rising 1) (fun _ => 1)
      (fun _ => one_ne_zero) (rising_ne 1) ?_
    intro n i
    simp [rising_eval, coeff_iterate_derivative]
  obtain ⟨s, p, hp, he⟩ := h'
  refine ⟨s, p, hp, ?_⟩
  ext n
  rw [map_sum, map_zero]
  simp only [act_coeff]
  exact he n

/- 对从各状态开始的长度计数向量取常系数线性关系。
按首字母分拆表明它在任意移位后仍成立。 -/
private def count {α : Type} (L : Language α) (n : ℕ) : ℂ :=
  (Nat.card {w : Fin n → α // List.ofFn w ∈ L} : ℂ)

private lemma count_step {α σ : Type} [Fintype α] (M : DFA α σ) (q : σ) (n : ℕ) :
    count (M.acceptsFrom q) (n+1) =
      ∑ a : α, count (M.acceptsFrom (M.step q a)) n := by
  classical
  have formula (r : σ) (k : ℕ) :
      count (M.acceptsFrom r) k =
        ∑ w : Fin k → α, if M.evalFrom r (List.ofFn w) ∈ M.accept then (1 : ℂ) else 0 := by
    unfold count
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.sum_boole]
    rfl
  simp only [formula]
  rw [← Equiv.sum_comp (Fin.consEquiv (n := n) fun _ => α), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun w _ => ?_
  simp [List.ofFn_succ, DFA.evalFrom_cons]

private lemma regular_relation {α : Type} [Fintype α] {L : Language α} (hl : L.IsRegular) :
    Relation fun n i => count L (n+i) := by
  obtain ⟨σ, inst, M, rfl⟩ := hl
  let v : ℕ → σ → ℂ := fun i q => count (M.acceptsFrom q) i
  obtain ⟨s, c, h, j, hj, hc⟩ := not_linearIndependent_iff.mp
    (Module.Finite.not_linearIndependent_of_infinite (R := ℂ) v)
  have shift (n : ℕ) (q : σ) : ∑ i ∈ s, c i * count (M.acceptsFrom q) (n+i) = 0 := by
    induction n generalizing q with
    | zero =>
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, zero_add, v]
        using congrFun h q
    | succ n ih =>
      simp only [Nat.succ_add, count_step, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun a _ => ih (M.step q a)
  refine ⟨s, fun i => Polynomial.C (c i), ⟨j, hj, by simpa using hc⟩, ?_⟩
  intro n
  simp only [Polynomial.eval_C]
  exact shift n M.start


/- 轨道的计数是二项式。下面对任意移位 i 一次性计算阶乘之比。 -/
private def ways (a b n : ℕ) := (n * b + n * a).choose (n * a)

private lemma ways_shift (a b n i : ℕ) :
    ((n * b + 1).ascFactorial (i * b) * (n * a + 1).ascFactorial (i * a)) *
      ways a b (n+i) = (n * (a+b) + 1).ascFactorial (i * (a+b)) * ways a b n := by
  have fact (m : ℕ) : ways a b m * (m * b).factorial * (m * a).factorial =
      (m * (a+b)).factorial := by
    rw [Nat.mul_add, Nat.add_comm (m * a)]
    exact Nat.add_choose_mul_factorial_mul_factorial _ _
  have shift (r : ℕ) : (n * r).factorial * (n * r + 1).ascFactorial (i * r) =
      ((n+i) * r).factorial := by rw [Nat.factorial_mul_ascFactorial, Nat.add_mul]
  apply mul_right_cancel₀ (mul_ne_zero (Nat.factorial_ne_zero (n*b)) (Nat.factorial_ne_zero (n*a)))
  calc
    _ = ways a b (n+i) * ((n*b).factorial * (n*b+1).ascFactorial (i*b)) *
        ((n*a).factorial * (n*a+1).ascFactorial (i*a)) := by ring
    _ = ((n+i) * (a+b)).factorial := by rw [shift, shift, fact]
    _ = (ways a b n * (n*b).factorial * (n*a).factorial) *
        (n*(a+b)+1).ascFactorial (i*(a+b)) := by rw [fact, shift]
    _ = _ := by ring

private lemma append_track (a b : ℕ) (f : ℕ → ℂ)
    (h : Relation fun n i => f (n+i)) :
    Relation fun n i => f (n+i) * (ways a b (n+i) : ℂ) := by
  refine rescale_relation h (fun i => rising b (i*b) * rising a (i*a))
    (fun i => rising (a+b) (i*(a+b))) (fun n => (ways a b n : ℂ))
    (fun _ => mul_ne_zero (rising_ne _ _) (rising_ne _ _)) (fun _ => rising_ne _ _) ?_
  intro n i
  simp only [Polynomial.eval_mul, rising_eval]
  have hw := congrArg (Nat.cast : ℕ → ℂ) (ways_shift a b n i)
  simp only [Nat.cast_mul] at hw
  linear_combination f (n+i) * hw

private lemma tracks {α ι : Type} [Fintype α] {L : Language α} (hl : L.IsRegular)
    (a b : ι → ℕ) (t : Finset ι) :
    Relation fun n i => count L (n+i) * ∏ j ∈ t, (ways (a j) (b j) (n+i) : ℂ) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty, mul_one] using regular_relation hl
  | @insert j t hj ih =>
    have h := append_track (a j) (b j)
      (fun m => count L m * ∏ l ∈ t, (ways (a l) (b l) m : ℂ)) ih
    simp only [Finset.prod_insert hj, mul_assoc] at h ⊢
    simpa only [mul_left_comm, mul_comm, mul_assoc] using h

private lemma length_coeff {α ι : Type} [Fintype α] [Fintype ι]
    (L : Language α) (a b : ι → ℕ) (n : ℕ) :
    coeff n (lengthSeries α ι L a b) =
      count L n * ∏ j, (ways (a j) (b j) n : ℂ) := by
  classical
  rw [lengthSeries, coeff_mk, Words, Nat.card_prod, Nat.card_pi, Nat.cast_mul, Nat.cast_prod]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_finset_len, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin, Nat.mul_add, Nat.add_comm (n * a j)]
  rfl

theorem language_ode {α ι : Type} [Fintype α] [Fintype ι]
    {L : Language α} (hl : L.IsRegular) (a b : ι → ℕ) :
    DFinite (lengthSeries α ι L a b) := by
  apply ode
  simp only [length_coeff]
  exact tracks hl a b Finset.univ

end Filling
end

theorem OMA.solution : type_of% @OMA.S_mo_462247_c2.main := by
  constructor
  · exact Filling.algebraic_iff
  · intro α ι _ _ L hl a b
    exact Filling.language_ode hl a b
