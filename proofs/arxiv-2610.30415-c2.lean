import OMAStatements.S_arxiv_2610_30415_c2
import Mathlib

namespace Lane3KA.Arxiv261030415

open OMA.S_arxiv_2610_30415_c2

lemma deriv_profile (A l κ t : ℝ) (ht : 0 < l + t) :
    deriv (profile A l κ) t = -(A * κ) * (l + t) ^ (-κ - 1) := by
  have h : HasDerivAt (fun t => l + t) 1 t := (hasDerivAt_id t).const_add l
  have h2 := h.rpow_const (p := -κ) (Or.inl (ne_of_gt ht))
  have h3 := h2.const_mul A
  have : profile A l κ = fun y => A * (l + y) ^ (-κ) := rfl
  rw [this, h3.deriv]
  ring

lemma inner_eq (A l κ p t : ℝ) (hA : 0 < A) (hκ : 0 < κ) (ht : 0 < l + t) :
    |deriv (profile A l κ) t| ^ (p - 2) * deriv (profile A l κ) t =
      -((A * κ) ^ (p - 1) * (l + t) ^ (-((κ + 1) * (p - 1)))) := by
  rw [deriv_profile A l κ t ht]
  have hx : 0 < A * κ * (l + t) ^ (-κ - 1) := by positivity
  set x := A * κ * (l + t) ^ (-κ - 1) with hxdef
  have hneg : -(A * κ) * (l + t) ^ (-κ - 1) = -x := by rw [hxdef]; ring
  rw [hneg, abs_neg, abs_of_pos hx]
  have h1 : x ^ (p - 2) * -x = -(x ^ (p - 2 + 1)) := by
    rw [Real.rpow_add_one (ne_of_gt hx)]
    ring
  rw [h1, show p - 2 + 1 = p - 1 by ring, hxdef,
    Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul ht.le]
  congr 3
  ring

/-- Closed form of `radialPLap` on the profiles. -/
lemma radialPLap_profile (M : ℕ) (A l κ p r : ℝ) (hA : 0 < A) (hl : 0 < l) (hκ : 0 < κ)
    (hr : 0 < r) :
    radialPLap (M + 2) p (profile A l κ) r =
      (A * κ) ^ (p - 1) * (l + r) ^ (-((κ + 1) * (p - 1)) - 1) *
        (((M + 2 : ℕ) : ℝ) - 1) * l / r +
      (A * κ) ^ (p - 1) * (l + r) ^ (-((κ + 1) * (p - 1)) - 1) *
        ((((M + 2 : ℕ) : ℝ) - 1) - (κ + 1) * (p - 1)) := by
  set C := (A * κ) ^ (p - 1) with hC
  set β := (κ + 1) * (p - 1) with hβ
  have hlr : 0 < l + r := by linarith
  set H : ℝ → ℝ := fun t => -C * (t ^ (M + 1) * (l + t) ^ (-β)) with hH
  have hEq : (fun t => t ^ (M + 2 - 1) *
      (|deriv (profile A l κ) t| ^ (p - 2) * deriv (profile A l κ) t)) =ᶠ[nhds r] H := by
    have hmem : Set.Ioi (-l) ∈ nhds r := Ioi_mem_nhds (by linarith)
    filter_upwards [hmem] with t ht
    have ht' : 0 < l + t := by simp only [Set.mem_Ioi] at ht; linarith
    rw [inner_eq A l κ p t hA hκ ht', hH]
    simp only [show M + 2 - 1 = M + 1 by omega]
    ring
  have hd1 : HasDerivAt (fun t : ℝ => t ^ (M + 1)) (((M + 1 : ℕ) : ℝ) * r ^ M) r := by
    simpa using hasDerivAt_pow (M + 1) r
  have hd2 : HasDerivAt (fun t : ℝ => (l + t) ^ (-β)) (1 * (-β) * (l + r) ^ (-β - 1)) r :=
    ((hasDerivAt_id r).const_add l).rpow_const (Or.inl (ne_of_gt hlr))
  have hd3 : HasDerivAt H (-C * (((M + 1 : ℕ) : ℝ) * r ^ M * (l + r) ^ (-β) +
      r ^ (M + 1) * (1 * (-β) * (l + r) ^ (-β - 1)))) r :=
    (hd1.mul hd2).const_mul (-C)
  unfold radialPLap
  rw [hEq.deriv_eq, hd3.deriv]
  have hsplit : (l + r) ^ (-β) = (l + r) ^ (-β - 1) * (l + r) := by
    rw [← Real.rpow_add_one (ne_of_gt hlr)]
    congr 1
    ring
  rw [hsplit, show M + 2 - 1 = M + 1 by omega]
  have hrne : r ≠ 0 := ne_of_gt hr
  push_cast
  field_simp
  ring

lemma profile_pow (A l κ q r : ℝ) (hA : 0 < A) (hlr : 0 < l + r) :
    profile A l κ r ^ q = A ^ q * (l + r) ^ (-κ * q) := by
  unfold profile
  rw [Real.mul_rpow hA.le (by positivity), ← Real.rpow_mul hlr.le]

end Lane3KA.Arxiv261030415

open Lane3KA.Arxiv261030415 OMA.S_arxiv_2610_30415_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2610_30415_c2.main := by
  intro N p q hp hpN
  have hN2 : 2 ≤ N := by
    have : (1 : ℝ) < N := lt_trans hp hpN
    exact_mod_cast this
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 2 := ⟨N - 2, by omega⟩
  have hNc : (((M + 2 : ℕ) : ℝ)) = (M : ℝ) + 2 := by push_cast; ring
  set Nr : ℝ := ((M + 2 : ℕ) : ℝ) with hNr
  have hp1 : 0 < p - 1 := by linarith
  have hk1 : 0 < kappa (M + 2) p := div_pos (by linarith) hp1
  set k1 := kappa (M + 2) p with hk1def
  have hk1rel : (p - 1) * k1 = Nr - p := by
    rw [hk1def, kappa]
    field_simp
    rw [hNr]
  refine ⟨?_, ?_⟩
  · intro hq A l κ hA hl hκ
    set C := (A * κ) ^ (p - 1) with hC
    set β := (κ + 1) * (p - 1) with hβ
    have hCpos : 0 < C := by positivity
    have hAq : 0 < A ^ q := by positivity
    set e := β + 1 - κ * q with he
    set Dk := Nr - 1 - β with hDk
    have hDk' : Dk = (p - 1) * (k1 - κ) := by
      rw [hDk, hβ]
      linarith [hk1rel]
    have hqk : q * k1 = Nr := by
      rw [hq]
      field_simp
    have he' : e * k1 = p * (k1 - κ) := by
      rw [he, hβ]
      nlinarith [hk1rel, hqk]
    -- reduce the claim at a point r to a comparison of the brackets
    have hred : ∀ r : ℝ, 0 < r → C * ((Nr - 1) * l / r + Dk) < A ^ q * (l + r) ^ e →
        radialPLap (M + 2) p (profile A l κ) r < profile A l κ r ^ q := by
      intro r hr hlt
      have hlr : 0 < l + r := by linarith
      rw [radialPLap_profile M A l κ p r hA hl hκ hr, profile_pow A l κ q r hA hlr]
      have hsplit : (l + r) ^ (-κ * q) = (l + r) ^ (-β - 1) * (l + r) ^ e := by
        rw [← Real.rpow_add hlr]
        congr 1
        rw [he]
        ring
      rw [hsplit]
      have hP : 0 < (l + r) ^ (-β - 1) := Real.rpow_pos_of_pos hlr _
      have key := mul_lt_mul_of_pos_left hlt hP
      rw [hDk] at key
      have : C * (l + r) ^ (-β - 1) * (Nr - 1) * l / r + C * (l + r) ^ (-β - 1) * (Nr - 1 - β) =
          (l + r) ^ (-β - 1) * (C * ((Nr - 1) * l / r + (Nr - 1 - β))) := by
        field_simp
      rw [hβ] at this
      rw [this]
      calc (l + r) ^ (-β - 1) * (C * ((Nr - 1) * l / r + (Nr - 1 - β)))
          < (l + r) ^ (-β - 1) * (A ^ q * (l + r) ^ e) := key
        _ = A ^ q * ((l + r) ^ (-β - 1) * (l + r) ^ e) := by ring
    have hN1 : 0 ≤ Nr - 1 := by
      rw [hNc]
      have : (0 : ℝ) ≤ M := Nat.cast_nonneg M
      linarith
    rcases lt_trichotomy κ k1 with hlt | heq | hgt
    · -- κ < κ₁: the right side grows like (l + r)^e with e > 0
      have hepos : 0 < e := by
        have : 0 < e * k1 := by rw [he']; exact mul_pos (by linarith) (by linarith)
        exact pos_of_mul_pos_left this hk1.le
      have hDpos : 0 < Dk := by rw [hDk']; exact mul_pos hp1 (by linarith)
      set K := C * ((Nr - 1) + Dk) / A ^ q with hK
      have ht : Filter.Tendsto (fun r : ℝ => (l + r) ^ e) Filter.atTop Filter.atTop :=
        (tendsto_rpow_atTop hepos).comp (Filter.tendsto_atTop_add_const_left _ l Filter.tendsto_id)
      obtain ⟨r, hr1, hr2⟩ := ((ht.eventually_gt_atTop K).and
        (Filter.eventually_ge_atTop (max l 1))).exists
      have hr : 0 < r := lt_of_lt_of_le (by norm_num) (le_trans (le_max_right l 1) hr2)
      have hlr : l ≤ r := le_trans (le_max_left l 1) hr2
      refine ⟨r, hr, hred r hr ?_⟩
      have hb : (Nr - 1) * l / r ≤ Nr - 1 := by
        rw [div_le_iff₀ hr]
        exact mul_le_mul_of_nonneg_left hlr hN1
      have h1 : C * ((Nr - 1) * l / r + Dk) ≤ C * ((Nr - 1) + Dk) :=
        mul_le_mul_of_nonneg_left (by linarith) hCpos.le
      have h2 : C * ((Nr - 1) + Dk) < A ^ q * (l + r) ^ e := by
        have := hr1
        rw [hK, div_lt_iff₀ hAq] at this
        linarith
      linarith
    · -- κ = κ₁: e = 0 and Dk = 0
      have he0 : e = 0 := by
        have : e * k1 = 0 := by rw [he', heq]; ring
        rcases mul_eq_zero.mp this with h | h
        · exact h
        · exact absurd h hk1.ne'
      have hD0 : Dk = 0 := by rw [hDk', heq]; ring
      set r := 2 * C * (Nr - 1) * l / A ^ q + 1 with hrdef
      have hr : 0 < r := by
        have : 0 ≤ 2 * C * (Nr - 1) * l / A ^ q := by positivity
        linarith
      refine ⟨r, hr, hred r hr ?_⟩
      rw [he0, Real.rpow_zero, hD0, add_zero, mul_one]
      have hnum : 0 ≤ C * (Nr - 1) * l := by positivity
      have hAqne : A ^ q ≠ 0 := ne_of_gt hAq
      have hrr : A ^ q * r = 2 * C * (Nr - 1) * l + A ^ q := by
        rw [hrdef, mul_add, mul_div_assoc', mul_comm (A ^ q) (2 * C * (Nr - 1) * l),
          mul_div_assoc, div_self hAqne]
        ring
      rw [mul_div_assoc', div_lt_iff₀ hr]
      nlinarith
    · -- κ > κ₁: the bracket is eventually negative
      have hDneg : Dk < 0 := by rw [hDk']; exact mul_neg_of_pos_of_neg hp1 (by linarith)
      set r := 2 * (Nr - 1) * l / (-Dk) + 1 with hrdef
      have hr : 0 < r := by
        have : 0 ≤ 2 * (Nr - 1) * l / (-Dk) := div_nonneg (by positivity) (by linarith)
        linarith
      refine ⟨r, hr, hred r hr ?_⟩
      have hlr : 0 < l + r := by linarith
      have hE : 0 < A ^ q * (l + r) ^ e := mul_pos hAq (Real.rpow_pos_of_pos hlr _)
      have hbr : (Nr - 1) * l / r + Dk < 0 := by
        have hDne : -Dk ≠ 0 := by linarith
        have hrr : (-Dk) * r = 2 * (Nr - 1) * l + (-Dk) := by
          rw [hrdef, mul_add, mul_div_assoc', mul_comm (-Dk) (2 * (Nr - 1) * l),
            mul_div_assoc, div_self hDne]
          ring
        have hnum : 0 ≤ (Nr - 1) * l := by positivity
        have : (Nr - 1) * l / r < -Dk := by
          rw [div_lt_iff₀ hr]
          nlinarith
        linarith
      have : C * ((Nr - 1) * l / r + Dk) < 0 := mul_neg_of_pos_of_neg hCpos hbr
      linarith
  · intro hq
    have hqk : Nr < q * k1 := by
      have := (div_lt_iff₀ hk1).mp hq
      linarith
    have hq1 : 0 < q - p + 1 := by nlinarith [hk1rel]
    have hlow : p / (q - p + 1) < k1 := by
      rw [div_lt_iff₀ hq1]
      nlinarith [hk1rel]
    set κ := (p / (q - p + 1) + k1) / 2 with hκdef
    have hκlow : p / (q - p + 1) < κ := by rw [hκdef]; linarith
    have hκhigh : κ < k1 := by rw [hκdef]; linarith
    have hκpos : 0 < κ := lt_trans (div_pos (by linarith) hq1) hκlow
    set β := (κ + 1) * (p - 1) with hβ
    set Dk := Nr - 1 - β with hDk
    have hDpos : 0 < Dk := by
      have : Dk = (p - 1) * (k1 - κ) := by rw [hDk, hβ]; linarith [hk1rel]
      rw [this]
      exact mul_pos hp1 (by linarith)
    set X := κ ^ (p - 1) * Dk with hX
    have hXpos : 0 < X := by positivity
    set A := X ^ (q - p + 1)⁻¹ with hAdef
    have hApos : 0 < A := by positivity
    have hAq : A ^ q = (A * κ) ^ (p - 1) * Dk := by
      have h1 : A ^ q = A ^ (p - 1) * A ^ (q - p + 1) := by
        rw [← Real.rpow_add hApos]
        congr 1
        ring
      have h2 : A ^ (q - p + 1) = X := by
        rw [hAdef]
        exact Real.rpow_inv_rpow hXpos.le hq1.ne'
      rw [h1, h2, Real.mul_rpow hApos.le hκpos.le, hX]
      ring
    refine ⟨A, 1, κ, hApos, one_pos, hκpos, ?_⟩
    intro r hr
    have hlr : 0 < 1 + r := by linarith
    rw [radialPLap_profile M A 1 κ p r hApos one_pos hκpos hr, profile_pow A 1 κ q r hApos hlr]
    set e := β + 1 - κ * q with he
    have heneg : e ≤ 0 := by
      have : κ * (q - p + 1) > p := by
        have := (div_lt_iff₀ hq1).mp hκlow
        linarith
      rw [he, hβ]
      nlinarith
    have hsplit : (1 + r) ^ (-κ * q) = (1 + r) ^ (-β - 1) * (1 + r) ^ e := by
      rw [← Real.rpow_add hlr]
      congr 1
      rw [he]
      ring
    have hE : (1 + r) ^ e ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) heneg
    have hP : 0 < (1 + r) ^ (-β - 1) := Real.rpow_pos_of_pos hlr _
    have hC : 0 < (A * κ) ^ (p - 1) := by positivity
    have hN1 : 0 ≤ Nr - 1 := by
      rw [hNc]
      have : (0 : ℝ) ≤ M := Nat.cast_nonneg M
      linarith
    have hfirst : 0 ≤ (A * κ) ^ (p - 1) * (1 + r) ^ (-((κ + 1) * (p - 1)) - 1) * (Nr - 1) * 1 / r := by
      positivity
    rw [hsplit, hAq]
    rw [← hβ]
    have h3 : (A * κ) ^ (p - 1) * Dk * ((1 + r) ^ (-β - 1) * (1 + r) ^ e) ≤
        (A * κ) ^ (p - 1) * (1 + r) ^ (-β - 1) * (Nr - 1 - β) := by
      rw [← hDk]
      have := mul_le_mul_of_nonneg_left hE (le_of_lt (mul_pos (mul_pos hC hDpos) hP))
      nlinarith
    rw [← hβ] at hfirst
    linarith
