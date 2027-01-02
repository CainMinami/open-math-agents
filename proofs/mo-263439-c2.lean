import OMAStatements.S_mo_263439_c2

/-!
反例取两条闭圆盘在原点相交的空间，方程为 XY = 0。紧群由两个
独立的 ℤ₃ 参数给出，非对角条目分别为 sX/3 和 tY/3。
限制到任一坐标轴后，幂有界性约束一次项系数。两支在原点共用
同一个换基矩阵，这些约束将与它的可逆性矛盾。
-/

namespace Crossing

open OMA.S_mo_263439_c2 MvPowerSeries

noncomputable section

local instance primeThree : Fact (Nat.Prime 3) := ⟨by decide⟩

abbrev K := ℚ_[3]
abbrev T := Tate K Bool

def v (i : Bool) : T :=
  ⟨X i, isRestricted_monomial _ _ _⟩

def c : K →+* T :=
  C.codRestrict _ (fun a => isRestricted_C _ a)

def J : Ideal T := Ideal.span {v false * v true}
abbrev A := T ⧸ J
abbrev q := Ideal.Quotient.mk J

def ct : T →+* K :=
  constantCoeff.comp (IsRestricted.subring (R := K) (fun _ : Bool => (1 : ℝ))).subtype

@[simp] lemma ct_v (i : Bool) : ct (v i) = 0 := constantCoeff_X i
@[simp] lemma ct_c (a : K) : ct (c a) = a := constantCoeff_C (σ := Bool) a

def atZero : A →+* K := Ideal.Quotient.lift J ct (by
  intro f hf
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hf
  simp)

@[simp] lemma atZero_q (f : T) : atZero (q f) = ct f := rfl

/-- 相差 XY 倍数的两个代表元具有相同的纯幂系数。 -/
lemma axis_eq (f g : T) (h : q f = q g) (i : Bool) (m : ℕ) :
    coeff (Finsupp.single i m) f.val = coeff (Finsupp.single i m) g.val := by
  rw [← sub_eq_zero, ← map_sub]
  change coeff _ (f - g : T).val = 0
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp h)
  rw [hr]
  change coeff _ ((X false * X true) * r.val) = 0
  have aux (j : Bool) (hne : i ≠ j) (s : MvPowerSeries Bool K) :
      coeff (Finsupp.single i m) (X j * s) = 0 := by
    rw [X_def, coeff_monomial_mul, if_neg]
    intro hle
    have hh := hle j
    simp [Ne.symm hne] at hh
  cases i
  · rw [mul_comm (X false), mul_assoc]
    exact aux true (by decide) _
  · rw [mul_assoc]
    exact aux false (by decide) _

/-- (Xᵢa)ᵐ 的 Xᵢᵐ 系数为 a(0)ᵐ，故幂有界推出 ‖a(0)‖ ≤ 1。 -/
lemma axis_bound (i : Bool) (a : A) (h : PowerBounded J (q (v i) * a)) :
    ‖atZero a‖ ≤ 1 := by
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [atZero_q]
  obtain ⟨B, hB⟩ := h
  by_contra! hgt
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt B hgt
  obtain ⟨f, hf, hle⟩ := hB m
  have heq : q f = q (v i ^ m * g ^ m) := by
    rw [map_mul, map_pow, map_pow, ← mul_pow]
    exact hf
  specialize hle (Finsupp.single i m)
  rw [axis_eq f _ heq i m] at hle
  change ‖coeff _ ((X i : MvPowerSeries Bool K) ^ m * g.val ^ m)‖ ≤ B at hle
  rw [X_pow_eq, coeff_monomial_mul, if_pos le_rfl, tsub_self, one_mul,
    coeff_zero_eq_constantCoeff_apply, map_pow, norm_pow] at hle
  exact hm.not_ge hle

def u (i : Bool) (s : ℤ_[3]) : A := q (v i * c ((s : K) / 3))

lemma small (i : Bool) (a b : A) (h : PowerBounded J (a * u i 1 * b)) :
    ‖atZero a * atZero b‖ ≤ 1 / 3 := by
  have eq : a * u i 1 * b = q (v i) * (q (c (1 / 3)) * (a * b)) := by
    unfold u
    rw [PadicInt.coe_one, map_mul]
    ring
  rw [eq] at h
  have hb := axis_bound _ _ h
  rw [map_mul, atZero_q, ct_c, map_mul, norm_mul, norm_div, norm_one] at hb
  have hp : ‖(3 : K)‖ = (3 : ℝ)⁻¹ := by simpa using (Padic.norm_p (p := 3))
  rw [hp] at hb
  linarith

lemma u_add (i : Bool) (s t : ℤ_[3]) : u i (s + t) = u i s + u i t := by
  simp only [u, PadicInt.coe_add, add_div, map_add, mul_add]

@[simp] lemma u_zero (i : Bool) : u i 0 = 0 := by
  simp [u]

lemma cross (s t : ℤ_[3]) : u false s * u true t = 0 := by
  unfold u
  rw [← map_mul, mul_mul_mul_comm]
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)

abbrev P := ℤ_[3] × ℤ_[3]
abbrev M := Matrix (Fin 2) (Fin 2) A
abbrev G := Matrix.GeneralLinearGroup (Fin 2) A

def mat (z : P) : M := !![1, u false z.1; u true z.2, 1]

@[simp] lemma mat_zero : mat 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat]

lemma mat_mul (z w : P) : mat z * mat w = mat (z + w) := by
  have hc (a b : ℤ_[3]) : u true a * u false b = 0 := by rw [mul_comm, cross]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mat, Matrix.mul_apply, Fin.sum_univ_two, u_add, cross, hc, add_comm]

def elt (z : P) : G :=
  ⟨mat z, mat (-z), by rw [mat_mul, add_neg_cancel, mat_zero],
    by rw [mat_mul, neg_add_cancel, mat_zero]⟩

def L : Subgroup G where
  carrier := Set.range elt
  one_mem' := ⟨0, Units.ext mat_zero⟩
  mul_mem' := by
    rintro _ _ ⟨z, rfl⟩ ⟨w, rfl⟩
    exact ⟨z + w, Units.ext (mat_mul z w).symm⟩
  inv_mem' := by
    rintro _ ⟨z, rfl⟩
    exact ⟨-z, Units.ext rfl⟩

local instance topA : TopologicalSpace A := affinoidTopology J

lemma continuous_u (i : Bool) : Continuous (u i) := by
  apply continuous_generateFrom_iff.mpr
  intro U hU
  apply Metric.isOpen_iff.mpr
  intro s hs
  obtain ⟨ε, hε, hb⟩ := hU (u i s) hs
  have hp : 0 < ‖(3 : K)‖ := norm_pos_iff.mpr (by norm_num)
  refine ⟨ε * ‖(3 : K)‖, by positivity, ?_⟩
  intro t ht
  rw [Metric.mem_ball, dist_eq_norm] at ht
  have ht' : ‖((↑(t - s) : K) / 3)‖ < ε := by
    rw [norm_div, div_lt_iff₀ (by positivity)]
    exact ht
  have hmem : u i s + u i (t - s) ∈ U := by
    apply hb
    intro d
    change ‖coeff d (X i * C ((↑(t - s) : K) / 3))‖ < ε
    rw [mul_comm, coeff_C_mul, coeff_X]
    split
    · rwa [mul_one]
    · simpa using hε
  rw [← u_add, add_sub_cancel] at hmem
  exact hmem

lemma continuous_mat : Continuous mat := by
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j
  · exact continuous_const
  · exact (continuous_u false).comp continuous_fst
  · exact (continuous_u true).comp continuous_snd
  · exact continuous_const

lemma compact_L : IsCompact (L : Set G) := by
  change IsCompact (Set.range elt)
  apply isCompact_range
  exact Units.continuous_iff.mpr ⟨continuous_mat, continuous_mat.comp continuous_neg⟩

lemma upper (g : G) (i j : Fin 2) (hne : i ≠ j) :
    (g * elt (1, 0) * g⁻¹).val i j = g.val i 0 * u false 1 * g.inv 1 j := by
  have eq : (g.val * mat (1, 0) * g.inv) i j =
      (g.val * g.inv) i j + g.val i 0 * u false 1 * g.inv 1 j := by
    simp [Matrix.mul_apply, Fin.sum_univ_two, mat]
    ring
  rw [g.val_inv, Matrix.one_apply, if_neg hne, zero_add] at eq
  exact eq

lemma lower (g : G) (i j : Fin 2) (hne : i ≠ j) :
    (g * elt (0, 1) * g⁻¹).val i j = g.val i 1 * u true 1 * g.inv 0 j := by
  have eq : (g.val * mat (0, 1) * g.inv) i j =
      (g.val * g.inv) i j + g.val i 1 * u true 1 * g.inv 0 j := by
    simp [Matrix.mul_apply, Fin.sum_univ_two, mat]
    ring
  rw [g.val_inv, Matrix.one_apply, if_neg hne, zero_add] at eq
  exact eq

lemma small_sq (x y z : K) (h : x ^ 2 = y * z)
    (hy : ‖y‖ ≤ 1 / 3) (hz : ‖z‖ ≤ 1 / 3) : ‖x‖ ≤ 1 / 3 := by
  have hs : ‖x‖ ^ 2 ≤ (1 / 3 : ℝ) * (1 / 3) := by
    rw [← norm_pow, h, norm_mul]
    exact mul_le_mul hy hz (norm_nonneg _) (by norm_num)
  nlinarith

/-- 设原点处的换基矩阵为 [[a,b],[d,e]]，逆矩阵为 [[r,s],[t,w]]。
四个非对角条目给出的界迫使 ar 和 bt 的范数均至多为 1/3，与 ar + bt = 1 矛盾。 -/
lemma impossible (a b d e r s t w : K)
    (h₁ : a * r + b * t = 1) (h₂ : d * s + e * w = 1) (h₃ : r * a + s * d = 1)
    (ha : ‖a * w‖ ≤ 1 / 3) (hd : ‖d * t‖ ≤ 1 / 3)
    (hb : ‖b * s‖ ≤ 1 / 3) (he : ‖e * r‖ ≤ 1 / 3) : False := by
  have h₄ : a * r = e * w := by linear_combination h₃ - h₂
  have h₅ : b * t = d * s := by linear_combination h₁ - h₃
  have h₆ := small_sq (a * r) _ _ (by linear_combination a * r * h₄) ha he
  have h₇ := small_sq (b * t) _ _ (by linear_combination b * t * h₅) hb hd
  have h := norm_add_le (a * r) (b * t)
  rw [h₁, norm_one] at h
  linarith

lemma no_conjugator (g : G)
    (hg : ∀ h ∈ L, ∀ i j, PowerBounded J ((g * h * g⁻¹).val i j)) : False := by
  have hu (i j : Fin 2) (hne : i ≠ j) :
      ‖atZero (g.val i 0) * atZero (g.inv 1 j)‖ ≤ 1 / 3 := by
    apply small false
    rw [← upper g i j hne]
    exact hg _ ⟨(1, 0), rfl⟩ _ _
  have hl (i j : Fin 2) (hne : i ≠ j) :
      ‖atZero (g.val i 1) * atZero (g.inv 0 j)‖ ≤ 1 / 3 := by
    apply small true
    rw [← lower g i j hne]
    exact hg _ ⟨(0, 1), rfl⟩ _ _
  have h₁ := congrArg (fun B : M => atZero (B 0 0)) g.val_inv
  have h₂ := congrArg (fun B : M => atZero (B 1 1)) g.val_inv
  have h₃ := congrArg (fun B : M => atZero (B 0 0)) g.inv_val
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq, map_one, map_add,
    map_mul] at h₁ h₂ h₃
  exact impossible _ _ _ _ _ _ _ _ h₁ h₂ h₃ (hu 0 1 (by decide)) (hu 1 0 (by decide))
    (hl 0 1 (by decide)) (hl 1 0 (by decide))

end
end Crossing

open Crossing in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_263439_c2.main) := by
  intro h
  let _ : Fact (Nat.Prime 3) := primeThree
  obtain ⟨g, hg⟩ := h 3 K Bool J 2 L compact_L
  exact no_conjugator g hg
