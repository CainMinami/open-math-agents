import OMAStatements.S_mo_303857_c2
import Mathlib

namespace P303857
open OMA.S_mo_303857_c2 MeasureTheory Filter

/-! ### Deterministic chaining -/

lemma descend {f : ℝ → ℝ} {K r : ℝ} (hr : 0 < r) (hK : 0 ≤ K)
    (h : ∀ n j : ℕ, j < 2 ^ n → |f ((j + 1 : ℕ) / 2 ^ n) - f (j / 2 ^ n)| ≤ K * r ^ n) (n d : ℕ) :
    ∀ i : ℕ, i ≤ 2 ^ (n + d) →
      |f (i / 2 ^ (n + d)) - f ((i / 2 ^ d : ℕ) / 2 ^ n)| ≤ K * r ^ n * ∑ l ∈ Finset.range d, r ^ (l + 1) := by
  induction d with
  | zero => intro i _; simp
  | succ d ih =>
    intro i hi
    have hi' : i / 2 ≤ 2 ^ (n + d) := by
      have : 2 ^ (n + (d + 1)) = 2 * 2 ^ (n + d) := by ring
      omega
    have h1 := ih (i / 2) hi'
    rw [Nat.div_div_eq_div_mul, ← pow_succ'] at h1
    have h2 : |f (i / 2 ^ (n + (d + 1))) - f ((i / 2 : ℕ) / 2 ^ (n + d))| ≤ K * r ^ (n + (d + 1)) := by
      have e : ((i / 2 : ℕ) : ℝ) / 2 ^ (n + d) = ((2 * (i / 2) : ℕ) : ℝ) / 2 ^ (n + (d + 1)) := by
        push_cast
        rw [← add_assoc, pow_succ]
        field_simp
      rw [e]
      rcases Nat.even_or_odd i with he | ho
      · rw [Nat.two_mul_div_two_of_even he, sub_self, abs_zero]
        positivity
      · have h3 := h (n + (d + 1)) (2 * (i / 2)) (by
          have := Nat.two_mul_div_two_add_one_of_odd ho; omega)
        rwa [Nat.two_mul_div_two_add_one_of_odd ho] at h3
    rw [Finset.sum_range_succ, mul_add]
    have h4 : K * r ^ n * r ^ (d + 1) = K * r ^ (n + (d + 1)) := by ring
    rw [h4]
    have := abs_sub_le (f (i / 2 ^ (n + (d + 1)))) (f ((i / 2 : ℕ) / 2 ^ (n + d))) (f ((i / 2 ^ (d + 1) : ℕ) / 2 ^ n))
    linarith

lemma chain_lt {f : ℝ → ℝ} {K γ : ℝ} (hγ : 0 < γ) (hK : 0 ≤ K)
    (h : ∀ n j : ℕ, j < 2 ^ n → |f ((j + 1 : ℕ) / 2 ^ n) - f (j / 2 ^ n)| ≤ K * ((2 : ℝ) ^ (-γ)) ^ n)
    (m i i' : ℕ) (hi : i < i') (hi' : i' ≤ 2 ^ m) :
    |f (i' / 2 ^ m) - f (i / 2 ^ m)| ≤
      K * (1 + 2 * (1 - (2 : ℝ) ^ (-γ))⁻¹) * (2 : ℝ) ^ γ * |(i' : ℝ) / 2 ^ m - i / 2 ^ m| ^ γ := by
  set r : ℝ := (2 : ℝ) ^ (-γ) with hrdef
  have hr : 0 < r := by positivity
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  obtain ⟨d, hd1, hd2, hdm⟩ : ∃ d, i' - i ≤ 2 ^ d ∧ 2 ^ d ≤ 2 * (i' - i) ∧ d ≤ m := by
    refine ⟨Nat.clog 2 (i' - i), Nat.le_pow_clog (by norm_num) _, ?_,
      (Nat.clog_le_iff_le_pow (by norm_num)).2 (by omega)⟩
    rcases Nat.lt_or_ge 1 (i' - i) with h1 | h1
    · have h2 := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) h1
      have h3 := Nat.clog_pos (b := 2) (by norm_num) h1
      obtain ⟨t, ht⟩ : ∃ t, Nat.clog 2 (i' - i) = t + 1 := ⟨_, (Nat.succ_pred_eq_of_pos h3).symm⟩
      rw [ht] at h2 ⊢
      rw [Nat.pred_succ] at h2
      rw [pow_succ]; omega
    · rw [Nat.clog_of_right_le_one h1]; simp; omega
  obtain ⟨n, rfl⟩ : ∃ n, m = n + d := ⟨m - d, by omega⟩
  have hgeo : ∑ l ∈ Finset.range d, r ^ (l + 1) ≤ (1 - r)⁻¹ := by
    calc ∑ l ∈ Finset.range d, r ^ (l + 1) ≤ ∑ l ∈ Finset.range d, r ^ l :=
          Finset.sum_le_sum fun l _ => pow_le_pow_of_le_one hr.le hr1.le (Nat.le_succ l)
      _ ≤ ∑' l, r ^ l := (summable_geometric_of_lt_one hr.le hr1).sum_le_tsum _ (fun _ _ => by positivity)
      _ = _ := tsum_geometric_of_lt_one hr.le hr1
  have hp : 0 < 2 ^ d := by positivity
  have a1 := (descend hr hK h n d i' hi').trans (mul_le_mul_of_nonneg_left hgeo (by positivity))
  have a2 := (descend hr hK h n d i (by omega)).trans (mul_le_mul_of_nonneg_left hgeo (by positivity))
  have a3 : |f ((i' / 2 ^ d : ℕ) / 2 ^ n) - f ((i / 2 ^ d : ℕ) / 2 ^ n)| ≤ K * r ^ n := by
    have l1 : i / 2 ^ d ≤ i' / 2 ^ d := Nat.div_le_div_right hi.le
    have l2 : i' / 2 ^ d ≤ i / 2 ^ d + 1 := by
      rw [← Nat.add_div_right _ hp]; exact Nat.div_le_div_right (by omega)
    have l3 : i' / 2 ^ d ≤ 2 ^ n := by
      rw [pow_add] at hi'
      exact Nat.div_le_of_le_mul (by rw [mul_comm]; exact hi')
    rcases Nat.eq_or_lt_of_le l1 with e | e
    · rw [← e, sub_self, abs_zero]; positivity
    · have e2 : i' / 2 ^ d = i / 2 ^ d + 1 := by omega
      rw [e2] at l3 ⊢
      exact h n _ (by omega)
  have tri : |f (i' / 2 ^ (n + d)) - f (i / 2 ^ (n + d))| ≤ K * r ^ n * (1 + 2 * (1 - r)⁻¹) := by
    rw [abs_le] at *
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]
  have hrn : r ^ n ≤ (2 : ℝ) ^ γ * |(i' : ℝ) / 2 ^ (n + d) - i / 2 ^ (n + d)| ^ γ := by
    have hii : (i : ℝ) < i' := by exact_mod_cast hi
    have e : (i' : ℝ) / 2 ^ (n + d) - i / 2 ^ (n + d) = (i' - i) / 2 ^ (n + d) := by ring
    have hc : ((2 : ℝ) ^ d) ≤ 2 * (i' - i) := by
      have : ((2 ^ d : ℕ) : ℝ) ≤ ((2 * (i' - i) : ℕ) : ℝ) := by exact_mod_cast hd2
      rw [Nat.cast_mul, Nat.cast_sub hi.le] at this
      simpa using this
    rw [e, abs_of_nonneg (div_nonneg (by linarith) (by positivity)),
      ← Real.mul_rpow (by norm_num) (div_nonneg (by linarith) (by positivity))]
    have e2 : r ^ n = ((1 / 2 : ℝ) ^ n) ^ γ := by
      rw [hrdef, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast (1 / 2),
        ← Real.rpow_mul (by norm_num), one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
      congr 1; ring
    rw [e2]
    refine Real.rpow_le_rpow (by positivity) ?_ hγ.le
    rw [one_div, inv_pow, pow_add, mul_div_assoc', le_div_iff₀ (by positivity), ← mul_assoc,
      inv_mul_cancel₀ (by positivity), one_mul]
    exact hc
  have hnn : 0 ≤ 1 + 2 * (1 - r)⁻¹ := by
    have : 0 < (1 - r)⁻¹ := inv_pos.2 (by linarith)
    linarith
  calc _ ≤ K * r ^ n * (1 + 2 * (1 - r)⁻¹) := tri
    _ = (K * (1 + 2 * (1 - r)⁻¹)) * r ^ n := by ring
    _ ≤ (K * (1 + 2 * (1 - r)⁻¹)) * ((2 : ℝ) ^ γ * |(i' : ℝ) / 2 ^ (n + d) - i / 2 ^ (n + d)| ^ γ) :=
        mul_le_mul_of_nonneg_left hrn (by positivity)
    _ = _ := by ring

lemma chain {f : ℝ → ℝ} {γ : ℝ} (hγ : 0 < γ)
    (h : ∀ᶠ n : ℕ in atTop, ∀ j : ℕ, j < 2 ^ n →
      |f ((j + 1 : ℕ) / 2 ^ n) - f (j / 2 ^ n)| ≤ ((2 : ℝ) ^ (-γ)) ^ n) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ dyadics, ∀ y ∈ dyadics, |f x - f y| ≤ K * |x - y| ^ γ := by
  set r : ℝ := (2 : ℝ) ^ (-γ) with hrdef
  have hr : 0 < r := by positivity
  obtain ⟨n0, hn0⟩ := eventually_atTop.1 h
  let g : ℕ → ℕ → ℝ := fun n j => |f ((j + 1 : ℕ) / 2 ^ n) - f (j / 2 ^ n)| / r ^ n
  let K0 : ℝ := 1 + ∑ n ∈ Finset.range n0, ∑ j ∈ Finset.range (2 ^ n), g n j
  have gnn : ∀ n j, 0 ≤ g n j := fun n j => by positivity
  have hK0 : 1 ≤ K0 := by
    have := Finset.sum_nonneg (s := Finset.range n0) fun n _ =>
      Finset.sum_nonneg (s := Finset.range (2 ^ n)) fun j _ => gnn n j
    simp only [K0]; linarith
  have hall : ∀ n j : ℕ, j < 2 ^ n → |f ((j + 1 : ℕ) / 2 ^ n) - f (j / 2 ^ n)| ≤ K0 * r ^ n := by
    intro n j hj
    rcases Nat.lt_or_ge n n0 with hn | hn
    · rw [← div_le_iff₀ (by positivity)]
      have h1 : g n j ≤ ∑ j ∈ Finset.range (2 ^ n), g n j :=
        Finset.single_le_sum (fun j _ => gnn n j) (Finset.mem_range.2 hj)
      have h2 : ∑ j ∈ Finset.range (2 ^ n), g n j ≤ ∑ n ∈ Finset.range n0, ∑ j ∈ Finset.range (2 ^ n), g n j :=
        Finset.single_le_sum (f := fun n => ∑ j ∈ Finset.range (2 ^ n), g n j)
          (fun n _ => Finset.sum_nonneg fun j _ => gnn n j) (Finset.mem_range.2 hn)
      change g n j ≤ K0
      simp only [K0]; linarith
    · exact (hn0 n hn j hj).trans (le_mul_of_one_le_left (by positivity) hK0)
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hinv : 0 < (1 - r)⁻¹ := inv_pos.2 (by linarith)
  have hKnn : 0 ≤ K0 * (1 + 2 * (1 - r)⁻¹) * (2 : ℝ) ^ γ := by positivity
  refine ⟨K0 * (1 + 2 * (1 - r)⁻¹) * (2 : ℝ) ^ γ, hKnn, ?_⟩
  rintro x ⟨m, i, hi, rfl⟩ y ⟨m', i', hi', rfl⟩
  have e1 : (i : ℝ) / 2 ^ m = ((i * 2 ^ m' : ℕ) : ℝ) / 2 ^ (m + m') := by
    push_cast; rw [pow_add]; field_simp
  have e2 : (i' : ℝ) / 2 ^ m' = ((i' * 2 ^ m : ℕ) : ℝ) / 2 ^ (m + m') := by
    push_cast; rw [pow_add]; field_simp
  have b1 : i * 2 ^ m' ≤ 2 ^ (m + m') := by rw [pow_add]; exact Nat.mul_le_mul_right _ hi
  have b2 : i' * 2 ^ m ≤ 2 ^ (m + m') := by rw [pow_add, mul_comm (2 ^ m)]; exact Nat.mul_le_mul_right _ hi'
  rw [e1, e2]
  rcases lt_trichotomy (i * 2 ^ m') (i' * 2 ^ m) with hl | hl | hl
  · rw [abs_sub_comm, abs_sub_comm (((i * 2 ^ m' : ℕ) : ℝ) / 2 ^ (m + m'))]
    exact chain_lt hγ (by linarith) hall _ _ _ hl b2
  · rw [hl, sub_self, abs_zero]
    positivity
  · exact chain_lt hγ (by linarith) hall _ _ _ hl b1

/-! ### The maximal inequality -/

section prob
variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℕ mΩ}

lemma int_mul {X Y : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) : Integrable (fun ω => X ω * Y ω) P :=
  hX.integrable_mul hY

lemma pull {Z : ℕ → Ω → ℝ} (hZ : Martingale Z F P) (h2 : ∀ k, MemLp (Z k) 2 P) (k : ℕ) :
    P[Z k * Z (k + 1) | F k] =ᵐ[P] Z k * Z k := by
  refine (condExp_mul_of_stronglyMeasurable_left (hZ.1 k) ((h2 k).integrable_mul (h2 (k + 1)))
    (hZ.integrable _)).trans ?_
  filter_upwards [hZ.2 k (k + 1) (Nat.le_succ k)] with ω h
  simp only [Pi.mul_apply, h]

lemma second_moment {Z : ℕ → Ω → ℝ} (hZ : Martingale Z F P) (h2 : ∀ k, MemLp (Z k) 2 P) (h0 : Z 0 = 0) (N : ℕ) :
    ∫ ω, Z N ω ^ 2 ∂P = ∫ ω, bracket Z Z N ω ∂P := by
  have hi : ∀ k, Integrable (fun ω => (Z (k + 1) ω - Z k ω) * (Z (k + 1) ω - Z k ω)) P := fun k =>
    int_mul ((h2 (k + 1)).sub (h2 k)) ((h2 (k + 1)).sub (h2 k))
  unfold bracket
  induction N with
  | zero => simp [h0]
  | succ N ih =>
    simp_rw [Finset.sum_range_succ]
    rw [integral_add (integrable_finsetSum _ fun k _ => hi k) (hi N), ← ih]
    have e1 : ∫ ω, Z N ω * Z (N + 1) ω ∂P = ∫ ω, Z N ω * Z N ω ∂P := by
      have := integral_congr_ae (pull hZ h2 N)
      rw [integral_condExp (F.le N)] at this
      exact this
    have i1 := int_mul (h2 (N + 1)) (h2 (N + 1))
    have i2 := int_mul (h2 N) (h2 (N + 1))
    have i3 := int_mul (h2 N) (h2 N)
    have e2 : (fun ω => (Z (N + 1) ω - Z N ω) * (Z (N + 1) ω - Z N ω)) =
        fun ω => (Z (N + 1) ω * Z (N + 1) ω - 2 * (Z N ω * Z (N + 1) ω)) + Z N ω * Z N ω := by
      funext ω; ring
    have i12 : Integrable (fun ω => Z (N + 1) ω * Z (N + 1) ω - 2 * (Z N ω * Z (N + 1) ω)) P :=
      i1.sub (i2.const_mul 2)
    rw [e2, integral_add i12 i3, integral_sub i1 (i2.const_mul 2), integral_const_mul, e1]
    simp_rw [pow_two]
    ring

lemma sq_sub {Z : ℕ → Ω → ℝ} (hZ : Martingale Z F P) (h2 : ∀ k, MemLp (Z k) 2 P) :
    Submartingale (fun k ω => Z k ω ^ 2) F P := by
  have hint : ∀ k, Integrable (fun ω => Z k ω ^ 2) P := fun k => (h2 k).integrable_sq
  refine submartingale_nat (fun k => (hZ.1 k).pow 2) hint fun k => ?_
  have i2 := (h2 k).integrable_mul (h2 (k + 1))
  have i3 := (h2 k).integrable_mul (h2 k)
  have h1 : P[(2 : ℝ) • (Z k * Z (k + 1)) - Z k * Z k | F k] ≤ᵐ[P] P[fun ω => Z (k + 1) ω ^ 2 | F k] := by
    refine condExp_mono ((i2.smul (2 : ℝ)).sub i3) (hint _) (Eventually.of_forall fun ω => ?_)
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
    nlinarith [sq_nonneg (Z (k + 1) ω - Z k ω)]
  have h3 := condExp_sub (i2.smul (2 : ℝ)) i3 (F k)
  have h4 := condExp_smul (μ := P) (2 : ℝ) (Z k * Z (k + 1)) (F k)
  have h5 : P[Z k * Z k | F k] = Z k * Z k :=
    condExp_of_stronglyMeasurable (F.le k) ((hZ.1 k).mul (hZ.1 k)) i3
  filter_upwards [h1, h3, h4, pull hZ h2 k] with ω a b c d
  rw [b, Pi.sub_apply, c, h5, Pi.smul_apply, d] at a
  simp only [Pi.mul_apply, smul_eq_mul] at a
  simp only [pow_two] at a ⊢
  linarith

lemma maximal {Z : ℕ → Ω → ℝ} (hZ : Martingale Z F P) (h2 : ∀ k, MemLp (Z k) 2 P) (N : ℕ) {r : ℝ} (hr : 0 < r) :
    P.real {ω | ∃ k ≤ N, r ≤ |Z k ω|} ≤ (∫ ω, Z N ω ^ 2 ∂P) / r ^ 2 := by
  have h := maximal_ineq (sq_sub hZ h2) (fun k ω => sq_nonneg _) (ε := ⟨r ^ 2, by positivity⟩) N
  set S := {ω | ((⟨r ^ 2, by positivity⟩ : NNReal) : ℝ) ≤
    (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one fun k => Z k ω ^ 2} with hS
  have hsub : {ω | ∃ k ≤ N, r ≤ |Z k ω|} ⊆ S := by
    rintro ω ⟨k, hk, hk2⟩
    change r ^ 2 ≤ _
    refine le_trans ?_ (Finset.le_sup' (fun k => Z k ω ^ 2) (Finset.mem_range.2 (Nat.lt_succ_of_le hk)))
    rw [← sq_abs (Z k ω)]
    exact pow_le_pow_left₀ hr.le hk2 2
  have hle : ∫ ω in S, Z N ω ^ 2 ∂P ≤ ∫ ω, Z N ω ^ 2 ∂P :=
    setIntegral_le_integral (h2 N).integrable_sq (Eventually.of_forall fun ω => sq_nonneg _)
  have h3 := h.trans (ENNReal.ofReal_le_ofReal hle)
  have h4 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h3
  rw [ENNReal.toReal_ofReal (integral_nonneg fun ω => sq_nonneg _), ENNReal.toReal_mul] at h4
  rw [le_div_iff₀ (by positivity), mul_comm]
  refine le_trans ?_ h4
  exact mul_le_mul_of_nonneg_left (measureReal_mono hsub) (by positivity)

end prob
end P303857

open P303857 OMA.S_mo_303857_c2 MeasureTheory Filter in
theorem OMA.solution : type_of% @OMA.S_mo_303857_c2.main := by
  intro Ω _ P _ F M hM h2 h0 N C β hβ hbr
  have tailb : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, ∀ r : ℝ, 0 < r →
      P.real {ω | ∃ k ≤ N, r ≤ |M x k ω - M y k ω|} ≤ C * |x - y| ^ (1 + β) / r ^ 2 := by
    intro x hx y hy r hr
    have hZ : Martingale (M x - M y) F P := (hM x).sub (hM y)
    have hZ2 : ∀ k, MemLp ((M x - M y) k) 2 P := fun k => (h2 x k).sub (h2 y k)
    refine (maximal hZ hZ2 N hr).trans ?_
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [second_moment hZ hZ2 (by simp [h0])]
    refine le_trans (le_of_eq ?_) (hbr x hx y hy)
    congr 1
    funext ω
    unfold bracket
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Pi.sub_apply]
    ring
  refine ⟨tailb, ?_⟩
  intro γ hγ hγβ
  have hC : 0 ≤ C := by
    have := (measureReal_nonneg (μ := P)).trans (tailb 0 (by simp) 1 (by simp) 1 one_pos)
    simpa using this
  set r : ℝ := (2 : ℝ) ^ (-γ) with hrdef
  have hr : 0 < r := by positivity
  let A : ℕ → Set Ω := fun n => ⋃ j ∈ Finset.range (2 ^ n),
    {ω | ∃ k ≤ N, r ^ n ≤ |M ((j + 1 : ℕ) / 2 ^ n) k ω - M (j / 2 ^ n) k ω|}
  let q : ℝ := (2 : ℝ) ^ (2 * γ - β)
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hA : ∀ n, P.real (A n) ≤ C * q ^ n := by
    intro n
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    have hj : ∀ j ∈ Finset.range (2 ^ n),
        P.real {ω | ∃ k ≤ N, r ^ n ≤ |M ((j + 1 : ℕ) / 2 ^ n) k ω - M (j / 2 ^ n) k ω|} ≤
          C * ((1 / 2 : ℝ) ^ n) ^ (1 + β) / (r ^ n) ^ 2 := by
      intro j hj
      have hj' := Finset.mem_range.1 hj
      have c1 : ((j + 1 : ℕ) : ℝ) ≤ 2 ^ n := by exact_mod_cast hj'
      have c2 : (j : ℝ) ≤ 2 ^ n := by exact_mod_cast hj'.le
      have := tailb (((j + 1 : ℕ) : ℝ) / 2 ^ n) ⟨by positivity, (div_le_one (by positivity)).2 c1⟩
        ((j : ℝ) / 2 ^ n) ⟨by positivity, (div_le_one (by positivity)).2 c2⟩ (r ^ n) (by positivity)
      have e : |((j + 1 : ℕ) : ℝ) / 2 ^ n - (j : ℝ) / 2 ^ n| = (1 / 2 : ℝ) ^ n := by
        rw [← sub_div]
        push_cast
        rw [add_sub_cancel_left, abs_of_pos (by positivity), one_div_pow]
      rwa [e] at this
    refine (Finset.sum_le_sum hj).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have e1 : ((1 / 2 : ℝ) ^ n) ^ (1 + β) = (2 : ℝ) ^ (-(n * (1 + β))) := by
      rw [one_div, inv_pow, Real.inv_rpow (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        Real.rpow_neg (by norm_num)]
    have e2 : (r ^ n) ^ 2 = (2 : ℝ) ^ (-(2 * γ * n)) := by
      rw [← pow_mul, hrdef, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      congr 1; push_cast; ring
    have e3 : q ^ n = (2 : ℝ) ^ ((2 * γ - β) * n) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    have e4 : ((2 ^ n : ℕ) : ℝ) = (2 : ℝ) ^ (n : ℝ) := by
      push_cast; rw [Real.rpow_natCast]
    rw [e1, e2, e3, e4, mul_div_assoc, ← Real.rpow_sub (by norm_num), mul_left_comm, ← Real.rpow_add (by norm_num)]
    congr 2; ring
  have hsum : ∑' n, P (A n) ≠ ⊤ := by
    have hs : Summable fun n => C * q ^ n := (summable_geometric_of_lt_one hq0.le hq1).mul_left C
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := ∑' n, C * q ^ n)) ?_
    rw [ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hs]
    refine ENNReal.tsum_le_tsum fun n => ?_
    rw [← ofReal_measureReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal (hA n)
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  have hk : ∀ k, k ≤ N → ∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ dyadics, ∀ y ∈ dyadics,
      |M x k ω - M y k ω| ≤ K * |x - y| ^ γ := by
    intro k hk
    refine chain (f := fun x => M x k ω) hγ ?_
    filter_upwards [hω] with n hn j hj
    by_contra hc
    exact hn (Set.mem_biUnion (Finset.mem_range.2 hj) ⟨k, hk, (not_le.1 hc).le⟩)
  choose! K hK0 hK using hk
  refine ⟨∑ k ∈ Finset.range (N + 1), K k, fun k hk x hx y hy => (hK k hk x hx y hy).trans ?_⟩
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact Finset.single_le_sum (fun k hk => hK0 k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)))
    (Finset.mem_range.2 (Nat.lt_succ_of_le hk))
