import OMAStatements.S_mo_335696_c2

open Finset
open scoped Matrix

namespace CircleBound

variable {I : Type}

/-!
三维截圆上的三个不同格点给出一个整法向量。用它与各格点作叉积，
得到等长且共面的整数向量。设其 Gram 矩阵为 T，对角元为 N。

对每个恰好整除 N 的素数幂 p^e，按一个矩阵元的截断 p 进赋值分为
至多 e+1 类。三阶子式为零保证同类的 x、y 满足 p^e ∣ 2 T x y。
合并所有素数的分类后，类数至多为 N 的正约数个数。每类选两个参考向量，
各内积只有五种可能值，故该类至多有 25 个点。
-/

/- 对称矩阵的行 i,j,x 和列 i,j,y 所成子式展开式。 -/
private def Minor (N : ℤ) (T : I → I → ℤ) : Prop :=
  ∀ i j x y, T i j ^ 2 * T x y =
    T i j * (T i x * T j y + T i y * T j x) +
    N * (N * T x y - T i x * T i y - T j x * T j y)

private def level (p : ℤ) (e : ℕ) (a : ℤ) : Fin (e+1) :=
  ⟨Nat.findGreatest (fun k => p^k ∣ a) e, Nat.lt_succ_of_le (Nat.findGreatest_le _)⟩

private lemma transfer {p a b c : ℤ} (hp : Prime p) {e : ℕ}
    (h : p^e ∣ a * c) (hl : level p e a = level p e b) : p^e ∣ b * c := by
  let k := (level p e a).val
  have hv (z : ℤ) : p^(level p e z).val ∣ z :=
    Nat.findGreatest_spec (P := fun n => p^n ∣ z) (Nat.zero_le e) (by simp)
  have hb : p^k ∣ b := by unfold k; rw [hl]; exact hv b
  by_cases hk : k = e
  · rw [← hk]; exact dvd_mul_of_dvd_left hb _
  obtain ⟨u, hu⟩ := (show p^k ∣ a from hv a)
  have hnu : ¬ p ∣ u := by
    intro hpu
    have ht : k < e := lt_of_le_of_ne (Nat.le_of_lt_succ (level p e a).isLt) hk
    apply Nat.findGreatest_is_greatest (P := fun n => p^n ∣ a)
      (show k < k+1 from Nat.lt_succ_self _) (show k+1 ≤ e from ht)
    rw [hu, pow_succ]
    exact mul_dvd_mul_left _ hpu
  rw [hu, mul_right_comm] at h
  exact (hp.pow_dvd_of_dvd_mul_right e hnu h).trans (mul_dvd_mul_right hb _)

/- 若所有矩阵元都被 p 整除，先约去 p。否则选择模 p 非零的 T i j，
再由 x = y 时的子式恒等式推出 p^e ∣ T i x * (2 * T j x)。 -/
private lemma localColors (p : ℤ) (hp : Prime p) (e : ℕ) (N : ℤ) (T : I → I → ℤ)
    (hd : ∀ x, T x x = N) (hm : Minor N T) (hn : p ^ e ∣ N) :
    ∃ f : I → Fin (e+1), ∀ x y, f x = f y → p ^ e ∣ 2 * T x y := by
  induction e generalizing N T with
  | zero => exact ⟨fun _ => 0, by simp⟩
  | succ e ih =>
    by_cases hall : ∀ i j, p ∣ T i j
    · choose U hu using hall
      obtain ⟨M, hM⟩ := (dvd_pow_self p (Nat.succ_ne_zero e)).trans hn
      have hd' (x) : U x x = M := by
        apply mul_left_cancel₀ hp.ne_zero
        rw [← hu, hd, hM]
      have hm' : Minor M U := by
        intro i j x y
        have h := hm i j x y
        simp only [hu, hM] at h
        apply mul_left_cancel₀ (pow_ne_zero 3 hp.ne_zero)
        linear_combination h
      rw [hM, pow_succ'] at hn
      obtain ⟨f, hf⟩ := ih M U hd' hm' ((mul_dvd_mul_iff_left hp.ne_zero).mp hn)
      refine ⟨fun x => (f x).castSucc, fun x y h => ?_⟩
      rw [hu, pow_succ', mul_left_comm]
      exact mul_dvd_mul_left _ (hf x y (Fin.castSucc_injective _ h))
    · push Not at hall
      obtain ⟨i, j, hij⟩ := hall
      have ha (x) : p^(e+1) ∣ T i x * (2 * T j x) := by
        apply hp.pow_dvd_of_dvd_mul_left _ hij
        have h := hm i j x x
        rw [hd] at h
        rw [show T i j * (T i x * (2 * T j x)) =
          T i j ^ 2 * N - N * (N*N - T i x*T i x - T j x*T j x) by linear_combination -h]
        exact dvd_sub (dvd_mul_of_dvd_right hn _) (dvd_mul_of_dvd_left hn _)
      refine ⟨fun x => level p (e+1) (T i x), fun x y h => ?_⟩
      have h₁ := transfer hp (ha x) (show level p (e+1) (T i x) = level p (e+1) (T i y) from h)
      have h₂ := transfer hp (ha y) (Eq.symm h)
      apply hp.pow_dvd_of_dvd_mul_left _ (show ¬ p ∣ T i j ^ 2 from
        fun h' => hij (hp.dvd_of_dvd_pow h'))
      rw [show T i j ^ 2 * (2 * T x y) =
          T i j * (T i y * (2 * T j x) + T i x * (2 * T j y)) +
          N * (2 * (N * T x y - T i x * T i y - T j x * T j y)) by
            linear_combination 2 * hm i j x y]
      exact dvd_add (dvd_mul_of_dvd_right (dvd_add h₁ h₂) _) (dvd_mul_of_dvd_left hn _)

/- 若所有向量共线，只需一个参考向量。 -/
private lemma oneColor (N : ℤ) (hn : 0 < N) (T : I → I → ℤ)
    (hd : ∀ x, T x x = N) (hm : Minor N T)
    (hb : ∀ x y, -N ≤ T x y ∧ T x y ≤ N)
    (he : ∀ x y, T x y = N → x = y)
    (s : Finset I) (hs : ∀ x ∈ s, ∀ y ∈ s, N ∣ 2 * T x y) : s.card ≤ 25 := by
  classical
  obtain h | h := s.eq_empty_or_nonempty
  · simp [h]
  obtain ⟨a, ha⟩ := h
  have key : ∃ i ∈ s, ∃ j ∈ s, ∀ x ∈ s, ∀ y ∈ s,
      T i x = T i y → T j x = T j y → x = y := by
    by_cases ht : ∃ i ∈ s, ∃ j ∈ s, T i j ^ 2 ≠ N ^ 2
    · obtain ⟨i, hi, j, hj, hne⟩ := ht
      refine ⟨i, hi, j, hj, fun x _ y _ hx hy => he x y ?_⟩
      have h₁ := hm i j x x
      have h₂ := hm i j x y
      rw [hd] at h₁
      rw [← hx, ← hy] at h₂
      apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
      linear_combination h₂ - h₁
    · push Not at ht
      refine ⟨a, ha, a, ha, fun x hx y hy hxy _ => he x y ?_⟩
      have h₂ := hm a x y y
      rw [hd, ht a ha x hx, hxy] at h₂
      have hz : N * (T x y - N)^2 = 0 := by
        linear_combination h₂ + (2 * T x y - N) * ht a ha y hy
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hz).resolve_left hn.ne'))
  obtain ⟨i, hi, j, hj, hk⟩ := key
  let B := Icc (-2 : ℤ) 2
  let f (x : I) := (2 * T i x / N, 2 * T j x / N)
  have valEq (u) (hu : u ∈ s) (x) (hx : x ∈ s) :
      2 * T u x / N * N = 2 * T u x := Int.ediv_mul_cancel (hs u hu x hx)
  have memB (u) (hu : u ∈ s) (x) (hx : x ∈ s) : 2 * T u x / N ∈ B := by
    have hv := valEq u hu x hx
    have h₁ := hb u x
    apply mem_Icc.mpr
    constructor
    · apply le_of_mul_le_mul_right _ hn
      linarith
    · apply le_of_mul_le_mul_right _ hn
      linarith
  have hc : (B ×ˢ B).card = 25 := by rw [card_product]; decide
  rw [← hc]
  apply card_le_card_of_injOn f
  · exact fun x hx => mem_product.mpr ⟨memB i hi x hx, memB j hj x hx⟩
  · intro x hx y hy hf
    obtain ⟨hu, hv⟩ := Prod.mk.inj hf
    apply hk x hx y hy
    · have h := valEq i hi x hx
      rw [hu, valEq i hi y hy] at h
      omega
    · have h := valEq j hj x hx
      rw [hv, valEq j hj y hy] at h
      omega

private lemma gramCount (N : ℤ) (hn : 0 < N) (T : I → I → ℤ)
    (hd : ∀ x, T x x = N) (hm : Minor N T)
    (hb : ∀ x y, -N ≤ T x y ∧ T x y ≤ N)
    (he : ∀ x y, T x y = N → x = y) (s : Finset I) :
    s.card ≤ 25 * N.natAbs.divisors.card := by
  classical
  let n := N.natAbs
  have hn' : n ≠ 0 := Int.natAbs_ne_zero.mpr hn.ne'
  have loc (p : ↥n.primeFactors) : ∃ f : I → Fin (n.factorization p.val + 1),
      ∀ x y, f x = f y → (p.val : ℤ) ^ n.factorization p.val ∣ 2 * T x y := by
    apply localColors _ _ _ N T hd hm
    · rw [← Nat.cast_pow, Int.natCast_dvd]
      exact Nat.ordProj_dvd n _
    · rw [Int.prime_iff_natAbs_prime, Int.natAbs_natCast]
      exact Nat.prime_of_mem_primeFactors p.property
  choose f hf using loc
  let A := (p : ↥n.primeFactors) → Fin (n.factorization p.val + 1)
  let g (x : I) : A := fun p => f p x
  have hc : (univ : Finset A).card = n.divisors.card := by
    rw [card_univ, Fintype.card_pi, Nat.card_divisors hn']
    simp only [Fintype.card_fin]
    exact prod_coe_sort n.primeFactors (fun p => n.factorization p + 1)
  change s.card ≤ 25 * n.divisors.card
  rw [← hc]
  apply card_le_mul_card_image_of_maps_to (f := g) (fun _ _ => mem_univ _) 25
  intro b _
  apply oneColor N hn T hd hm hb he
  intro x hx y hy
  have hxy : g x = g y := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
  rw [← Int.natAbs_dvd_natAbs, Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p k hp hk
  by_cases h : k = 0
  · simp [h]
  have hpn : p ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, (dvd_pow_self p h).trans hk, hn'⟩
  apply dvd_trans (pow_dvd_pow p ((hp.pow_dvd_iff_le_factorization hn').mp hk))
  rw [← Int.natCast_dvd, Nat.cast_pow]
  exact hf ⟨p, hpn⟩ x y (congrFun hxy ⟨p, hpn⟩)


/- 对大素数直接用 k+1 ≤ 2^k。有限多个小素数的额外因子并入常数。 -/
open Filter in
private lemma divisorBound {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, n ≠ 0 → (n.divisors.card : ℝ) ≤ C * (n : ℝ)^δ := by
  obtain ⟨L, hL⟩ := exists_nat_gt ((2 : ℝ) ^ δ⁻¹)
  have hlim := tendsto_pow_const_div_const_pow_of_one_lt 1 (Real.one_lt_rpow (by norm_num : (1:ℝ) < 2) hδ)
  obtain ⟨M, hM⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)))
  let A : ℝ := M + 2
  have hA : 1 ≤ A := by unfold A; linarith [Nat.cast_nonneg (α := ℝ) M]
  refine ⟨A^L, one_le_pow₀ hA, fun n hn => ?_⟩
  have each (p : ℕ) (hp : p ∈ n.primeFactors) (k : ℕ) :
      (k : ℝ) + 1 ≤ (if p < L then A else 1) * ((p : ℝ)^k)^δ := by
    have hp2 : (2:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have hr : 1 ≤ (p : ℝ)^δ := Real.one_le_rpow (by linarith) hδ.le
    rw [← Real.rpow_natCast_mul (by positivity), mul_comm (k : ℝ),
      Real.rpow_mul_natCast (by positivity)]
    split_ifs with h
    · by_cases hk : M ≤ k
      · have hmk := hM k hk
        simp only [pow_one] at hmk
        have hx := (div_lt_one (by positivity : 0 < ((2:ℝ)^δ)^k)).mp hmk
        have hy := pow_le_pow_left₀ (by positivity) (Real.rpow_le_rpow (by norm_num) hp2 hδ.le) k
        have ha : 2 ≤ A := by unfold A; simp
        nlinarith [one_le_pow₀ (n := k) hr]
      · exact le_trans (show (k:ℝ)+1 ≤ A by
          unfold A; linarith [show (k:ℝ) ≤ M by exact_mod_cast le_of_not_ge hk])
          (le_mul_of_one_le_right (by linarith) (one_le_pow₀ hr))
    · rw [one_mul]
      have h2 : 2 ≤ (p:ℝ)^δ := by
        calc
          (2:ℝ) = ((2:ℝ)^δ⁻¹)^δ := (Real.rpow_inv_rpow (by norm_num) hδ.ne').symm
          _ ≤ _ := Real.rpow_le_rpow (by positivity)
            (hL.le.trans (by exact_mod_cast le_of_not_gt h)) hδ.le
      apply le_trans _ (pow_le_pow_left₀ (by norm_num) h2 k)
      exact_mod_cast (show k + 1 ≤ 2 ^ k from Nat.lt_two_pow_self)
  have prodPow (s : Finset ℕ) :
      (∏ p ∈ s, ((p:ℝ)^n.factorization p)^δ) = (∏ p ∈ s, (p:ℝ)^n.factorization p)^δ := by
    exact Real.finsetProd_rpow _ _ (fun i _ => by positivity) _
  rw [Nat.card_divisors hn, Nat.cast_prod]
  simp only [Nat.cast_add, Nat.cast_one]
  apply le_trans (prod_le_prod (fun i _ => by positivity) (fun p hp => each p hp (n.factorization p)))
  rw [prod_mul_distrib, prodPow, ← prod_filter, prod_const]
  have hp : (∏ p ∈ n.primeFactors, (p:ℝ)^n.factorization p) = n := by
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization hn).symm
  rw [hp]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply pow_le_pow_right₀ hA
  simpa using card_le_card (show n.primeFactors.filter (· < L) ⊆ range L from
    fun p h => mem_range.mpr (mem_filter.mp h).2)


private abbrev V := Fin 3 → ℤ

private lemma nn (x : V) : 0 ≤ x ⬝ᵥ x :=
  sum_nonneg (fun i _ => mul_self_nonneg (x i))

private lemma minorOfCross (w : V) (u : I → V) (N : ℤ)
    (hd : ∀ x, (w ⨯₃ u x) ⬝ᵥ (w ⨯₃ u x) = N) :
    Minor N (fun x y => (w ⨯₃ u x) ⬝ᵥ (w ⨯₃ u y)) := by
  let v (i : I) := w ⨯₃ u i
  intro i j x y
  have hz : (v i ⨯₃ v j) ⬝ᵥ v x = 0 := by
    unfold v
    rw [cross_cross_eq_smul_sub_smul, dot_self_cross, zero_smul, zero_sub,
      neg_dotProduct, smul_dotProduct, dot_self_cross, smul_zero, neg_zero]
  have h := cross_dot_cross (v i ⨯₃ v j) (v x) (v i ⨯₃ v j) (v y)
  rw [dotProduct_comm (v x) (v i ⨯₃ v j), hz, mul_zero, sub_zero,
    cross_dot_cross (v i) (v j) (v i) (v j), dotProduct_comm (v j) (v i), cross_cross_eq_smul_sub_smul,
    cross_cross_eq_smul_sub_smul] at h
  simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, dotProduct_comm (v j) (v i)] at h
  simp only [v, hd] at h
  dsimp only
  linear_combination h


private lemma diffPos {a b : V} (h : a ≠ b) : 0 < (a-b) ⬝ᵥ (a-b) :=
  (nn _).lt_of_ne (Ne.symm (mt dotProduct_self_eq_zero.mp (sub_ne_zero.mpr h)))

private lemma notCollinear {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hb : b ⬝ᵥ b = a ⬝ᵥ a) (hc : c ⬝ᵥ c = a ⬝ᵥ a) :
    (b-a) ⨯₃ (c-a) ≠ 0 := by
  let u := b - a
  let v := c - a
  have hu : 0 < u ⬝ᵥ u := diffPos hab.symm
  have hv : 0 < v ⬝ᵥ v := diffPos hac.symm
  have ha : 2 * (u ⬝ᵥ a) = -(u ⬝ᵥ u) := by
    simp only [u, sub_dotProduct, dotProduct_sub, hb, dotProduct_comm a b]; ring
  have ha' : 2 * (v ⬝ᵥ a) = -(v ⬝ᵥ v) := by
    simp only [v, sub_dotProduct, dotProduct_sub, hc, dotProduct_comm a c]; ring
  intro h
  have ht := cross_cross_eq_smul_sub_smul u v a
  rw [show u ⨯₃ v = 0 from h, map_zero, LinearMap.zero_apply, eq_comm,
    sub_eq_zero] at ht
  have d (z : V) : (u ⬝ᵥ u) * (v ⬝ᵥ z) = (v ⬝ᵥ v) * (u ⬝ᵥ z) := by
    have hh := congrArg (fun r => r ⬝ᵥ z) ht
    simp only [smul_dotProduct, smul_eq_mul] at hh
    linear_combination -2 * hh + (v ⬝ᵥ z) * ha - (u ⬝ᵥ z) * ha'
  have e₁ : v ⬝ᵥ u = v ⬝ᵥ v := by
    apply mul_left_cancel₀ hu.ne'
    rw [d u, mul_comm]
  have e₂ : u ⬝ᵥ v = u ⬝ᵥ u := by
    apply mul_left_cancel₀ hv.ne'
    rw [← d v, mul_comm]
  have huv : u - v = 0 := by
    apply dotProduct_self_eq_zero.mp
    rw [sub_dotProduct, dotProduct_sub u u v, dotProduct_sub v u v, e₁, e₂]
    ring
  exact hbc (sub_left_inj.mp (show b - a = c - a from sub_eq_zero.mp huv))

private lemma coplanar {α u v z : Fin 3 → ℝ} (hα : α ≠ 0)
    (hu : α ⬝ᵥ u = 0) (hv : α ⬝ᵥ v = 0) (hz : α ⬝ᵥ z = 0) :
    (u ⨯₃ v) ⬝ᵥ z = 0 := by
  have he : (u ⨯₃ v) ⨯₃ α = 0 := by
    rw [cross_cross_eq_smul_sub_smul, dotProduct_comm u α, dotProduct_comm v α,
      hu, hv, zero_smul, zero_smul, sub_zero]
  have h := cross_dot_cross (u ⨯₃ v) α z α
  rw [he, zero_dotProduct, hz, mul_zero, sub_zero] at h
  exact (mul_eq_zero.mp h.symm).resolve_right (mt dotProduct_self_eq_zero.mp hα)

private lemma planeNormal {α : Fin 3 → ℝ} (hα : α ≠ 0)
    {a b c x : V} {n : ℝ}
    (ha : (∑ i, α i * (a i : ℝ)) = n) (hb : (∑ i, α i * (b i : ℝ)) = n)
    (hc : (∑ i, α i * (c i : ℝ)) = n) (hx : (∑ i, α i * (x i : ℝ)) = n) :
    ((b-a) ⨯₃ (c-a)) ⬝ᵥ x = ((b-a) ⨯₃ (c-a)) ⬝ᵥ a := by
  let r (y : V) (i : Fin 3) : ℝ := y i
  have aux (y : V) (hy : (∑ i, α i * (y i : ℝ)) = n) :
      α ⬝ᵥ (r y - r a) = 0 := by
    rw [dotProduct_sub]
    exact sub_eq_zero.mpr (hy.trans ha.symm)
  have h := coplanar hα (aux b hb) (aux c hc) (aux x hx)
  rw [← sub_eq_zero, ← dotProduct_sub]
  apply Int.cast_injective (α := ℝ)
  simpa only [cross_apply, Matrix.vec3_dotProduct, Matrix.cons_val, Pi.sub_apply, r,
    Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_zero] using h


private lemma diffBound {a b : V} (hb : b ⬝ᵥ b = a ⬝ᵥ a) :
    (b-a) ⬝ᵥ (b-a) ≤ 4 * (a ⬝ᵥ a) := by
  have h := nn (b+a)
  simp only [add_dotProduct, dotProduct_add, hb] at h
  simp only [sub_dotProduct, dotProduct_sub, hb]
  linarith

private lemma crossBound (a b : V) :
    (a ⨯₃ b) ⬝ᵥ (a ⨯₃ b) ≤ (a ⬝ᵥ a) * (b ⬝ᵥ b) := by
  rw [cross_dot_cross, dotProduct_comm b a]
  exact sub_le_self _ (mul_self_nonneg _)

private lemma dotCast (a : V) : ((a ⬝ᵥ a : ℤ) : ℝ) = ∑ i, (a i : ℝ)^2 := by
  simp [dotProduct, sq]


/- 与整法向量 w 作叉积可消去公共的法向分量，并保留整坐标。 -/
private lemma sectionCount (R m : ℝ) (hm : m ≤ R^2)
    (α : Fin 3 → ℝ) (hα : α ≠ 0) (n : ℝ) (s : Finset V)
    (hs : ∀ x ∈ s, (∑ i, (x i : ℝ)^2) = m ∧ (∑ i, α i * (x i : ℝ)) = n)
    (hcard : 2 < s.card) :
    ∃ k : ℕ, k ≠ 0 ∧ (k:ℝ) ≤ 16 * R^6 ∧ s.card ≤ 25 * k.divisors.card := by
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := two_lt_card.mp hcard
  have normEq (x) (hx : x ∈ s) : x ⬝ᵥ x = a ⬝ᵥ a := by
    apply Int.cast_injective (α := ℝ)
    rw [dotCast, dotCast, (hs x hx).1, (hs a ha).1]
  let w := (b-a) ⨯₃ (c-a)
  have hw : w ≠ 0 := notCollinear hab hac hbc (normEq b hb) (normEq c hc)
  have hw' : 0 < w ⬝ᵥ w := (nn w).lt_of_ne (Ne.symm (mt dotProduct_self_eq_zero.mp hw))
  have proj (x : ↥s) : w ⬝ᵥ x.val = w ⬝ᵥ a :=
    planeNormal hα (hs a ha).2 (hs b hb).2 (hs c hc).2 (hs x.val x.property).2
  let v (x : ↥s) := w ⨯₃ x.val
  let T (x y : ↥s) := v x ⬝ᵥ v y
  let N := (w ⨯₃ a) ⬝ᵥ (w ⨯₃ a)
  have hd (x : ↥s) : T x x = N := by
    unfold T v N
    rw [cross_dot_cross, cross_dot_cross w a w a, normEq _ x.property, dotProduct_comm x.val w,
      proj x, dotProduct_comm a w]
  have he (x y : ↥s) (h : T x y = N) : x = y := by
    unfold T v N at h
    rw [cross_dot_cross, cross_dot_cross w a w a, dotProduct_comm x.val w, proj x,
      proj y, dotProduct_comm a w] at h
    have hxy := mul_left_cancel₀ hw'.ne' (sub_left_inj.mp h)
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply dotProduct_self_eq_zero.mp
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, normEq _ x.property,
      normEq _ y.property, dotProduct_comm y.val x.val, hxy]
    ring
  have ht (x y : ↥s) : -N ≤ T x y ∧ T x y ≤ N := by
    have h₁ := nn (v x - v y)
    have h₂ := nn (v x + v y)
    simp only [sub_dotProduct, dotProduct_sub, add_dotProduct, dotProduct_add,
      dotProduct_comm (v y) (v x)] at h₁ h₂
    change -N ≤ v x ⬝ᵥ v y ∧ v x ⬝ᵥ v y ≤ N
    have hx : v x ⬝ᵥ v x = N := hd x
    have hy : v y ⬝ᵥ v y = N := hd y
    constructor <;> linarith
  have hn : 0 < N := by
    have h := ht ⟨a,ha⟩ ⟨b,hb⟩
    by_contra! hn
    exact hab (congrArg Subtype.val (he ⟨a,ha⟩ ⟨b,hb⟩ (by linarith)))
  refine ⟨N.natAbs, Int.natAbs_ne_zero.mpr hn.ne', ?_, ?_⟩
  · have hN : N ≤ 16 * (a ⬝ᵥ a)^3 := by
      calc
        N ≤ (w ⬝ᵥ w) * (a ⬝ᵥ a) := crossBound w a
        _ ≤ ((4 * (a ⬝ᵥ a)) * (4 * (a ⬝ᵥ a))) * (a ⬝ᵥ a) :=
          mul_le_mul_of_nonneg_right ((crossBound _ _).trans
            (mul_le_mul (diffBound (normEq b hb)) (diffBound (normEq c hc))
              (nn _) (mul_nonneg (by norm_num) (nn _)))) (nn _)
        _ = _ := by ring
    have hN' : (N:ℝ) ≤ 16 * ((a ⬝ᵥ a : ℤ):ℝ)^3 := by exact_mod_cast hN
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg hn.le]
    apply hN'.trans
    rw [show R^6 = (R^2)^3 by ring]
    have hq : ((a ⬝ᵥ a : ℤ):ℝ) ≤ R^2 := by rw [dotCast, (hs a ha).1]; exact hm
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by exact_mod_cast nn a) hq 3) (by norm_num)
  · rw [← card_attach (s := s)]
    exact gramCount N hn T hd (minorOfCross w (fun x : ↥s => x.val) N hd) ht he s.attach


/- 固定一个坐标后，截面半径的平方 m 可能减小。归纳中始终保留原半径上界 R。 -/
private def Estimate (d : ℕ) (ε C : ℝ) : Prop :=
  ∀ R : ℝ, 1 ≤ R → ∀ m : ℝ, m ≤ R^2 →
    ∀ α : Fin (d+3) → ℝ, α ≠ 0 → ∀ (n : ℝ) (s : Finset (Fin (d+3) → ℤ)),
      (∀ x ∈ s, (∑ i, (x i : ℝ)^2) = m ∧ (∑ i, α i * (x i : ℝ)) = n) →
      (s.card : ℝ) ≤ C * R^d * R^ε

private lemma base {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, 0 < C ∧ Estimate 0 ε C := by
  let δ := ε / 6
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨A, hA, hdiv⟩ := divisorBound hδ
  let C := 25 * A * (16:ℝ)^δ
  have hC : 2 ≤ C := by
    have h := Real.one_le_rpow (by norm_num : (1:ℝ) ≤ 16) hδ.le
    unfold C
    nlinarith
  refine ⟨C, by linarith, ?_⟩
  intro R hR m hm α hα n s hs
  rw [pow_zero, mul_one]
  by_cases hc : s.card ≤ 2
  · exact (show (s.card:ℝ) ≤ 2 by exact_mod_cast hc).trans
      (hC.trans (le_mul_of_one_le_right (by linarith) (Real.one_le_rpow hR hε.le)))
  obtain ⟨k, hk, hkR, hsk⟩ := sectionCount R m hm α hα n s hs (lt_of_not_ge hc)
  have hr : 0 ≤ R := by linarith
  calc
    (s.card : ℝ) ≤ 25 * (k.divisors.card : ℝ) := by exact_mod_cast hsk
    _ ≤ 25 * (A * (k:ℝ)^δ) := by gcongr; exact hdiv k hk
    _ ≤ 25 * (A * (16 * R^6)^δ) := by gcongr
    _ = C * R^ε := by
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 16) (by positivity),
        ← Real.rpow_natCast_mul hr 6, show (↑(6:ℕ):ℝ) * δ = ε by unfold δ; ring]
      unfold C
      ring

private lemma sliceRange {l : ℕ} (x : Fin l → ℤ) (i : Fin l) (R : ℝ) (hR : 1 ≤ R)
    (hx : (∑ j, (x j : ℝ)^2) ≤ R^2) :
    x i ∈ Icc (-⌊R⌋) ⌊R⌋ := by
  have hi : (x i : ℝ)^2 ≤ R^2 :=
    (single_le_sum (f := fun j => (x j : ℝ)^2) (fun j _ => sq_nonneg _) (mem_univ i)).trans hx
  apply mem_Icc.mpr
  rw [neg_le, Int.le_floor, Int.le_floor, Int.cast_neg]
  constructor <;> nlinarith

private lemma rangeSize {R : ℝ} (hR : 1 ≤ R) :
    ((Icc (-⌊R⌋) ⌊R⌋).card : ℝ) ≤ 3 * R := by
  have h : 0 ≤ ⌊R⌋ := Int.floor_nonneg.mpr (by linarith)
  rw [Int.card_Icc, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
  push_cast
  linarith [Int.floor_le R]


private lemma step {d : ℕ} {ε C : ℝ} (hC : 0 < C) (ih : Estimate d ε C) :
    Estimate (d+1) ε (3*C) := by
  classical
  intro R hR m hm α hα n s hs
  have hr : 0 < R := by linarith
  obtain ⟨j, hj⟩ : ∃ j, α j ≠ 0 := by
    by_contra! h
    exact hα (funext h)
  obtain ⟨i, hi⟩ := exists_ne j
  obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hi.symm
  let β : Fin (d+3) → ℝ := fun l => α (i.succAbove l)
  have hβ : β ≠ 0 := by
    intro h
    have h' : α (i.succAbove k) = 0 := congrFun h k
    exact hj (hk ▸ h')
  let proj (x : Fin (d+1+3) → ℤ) (l : Fin (d+3)) := x (i.succAbove l)
  let fiber (t : ℤ) := s.filter fun x => x i = t
  have slice (t : ℤ) : ((fiber t).card : ℝ) ≤ C * R^d * R^ε := by
    have inj : Set.InjOn proj (fiber t : Set (Fin (d+1+3) → ℤ)) := by
      intro x hx y hy h
      funext l
      by_cases hli : l = i
      · subst l
        exact (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
      obtain ⟨q, rfl⟩ := Fin.exists_succAbove_eq hli
      exact congrFun h q
    rw [← card_image_of_injOn inj]
    apply ih R hR (m - (t:ℝ)^2) (by nlinarith [sq_nonneg (t:ℝ)]) β hβ (n - α i * t)
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    obtain ⟨hx, ht⟩ := mem_filter.mp hx
    obtain ⟨h₁, h₂⟩ := hs x hx
    rw [Fin.sum_univ_succAbove _ i, ht] at h₁ h₂
    exact ⟨eq_sub_of_add_eq' h₁, eq_sub_of_add_eq' h₂⟩
  let B := Icc (-⌊R⌋) ⌊R⌋
  have hB : Set.MapsTo (fun x : Fin (d+1+3) → ℤ => x i) (↑s) (↑B) :=
    fun x hx => sliceRange x i R hR ((hs x hx).1.le.trans hm)
  rw [card_eq_sum_card_fiberwise hB, Nat.cast_sum]
  calc
    _ ≤ ∑ _t ∈ B, C * R^d * R^ε := sum_le_sum (fun t _ => slice t)
    _ = (B.card : ℝ) * (C * R^d * R^ε) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (3*R) * (C * R^d * R^ε) :=
      mul_le_mul_of_nonneg_right (rangeSize hR) (by positivity)
    _ = 3*C * R^(d+1) * R^ε := by rw [pow_succ]; ring

private lemma allDims (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ Estimate d ε C := by
  induction d with
  | zero => exact base hε
  | succ d ih =>
    obtain ⟨C, hC, h⟩ := ih
    exact ⟨3*C, by positivity, step hC h⟩

end CircleBound

theorem OMA.solution : type_of% @OMA.S_mo_335696_c2.main := by
  intro d ε hε
  obtain ⟨C, hC, h⟩ := CircleBound.allDims d hε
  exact ⟨C, hC, fun R hR => h R hR (R^2) le_rfl⟩

