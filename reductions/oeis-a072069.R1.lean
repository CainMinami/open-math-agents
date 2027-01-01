import OMAStatements.S_oeis_a072069
import Mathlib

/-!
First reduction of OEIS A072069 (Tunnell's criterion for odd congruent numbers, conditional on the
weak Birch and Swinnerton-Dyer conjecture).  For odd squarefree m put E_m : y^2 = x^3 - m^2 x.

H1 (Hecke; Deuring): E_m has complex multiplication by Z[i], so its L-function is entire: there
is an entire L with L s = E_m.LSeries s for re s > 3/2 (Hecke, Eine neue Art von Zetafunctionen,
Math. Z. 6 (1920); Deuring, Die Typen der Multiplikatorenringe elliptischer Funktionenkoerper,
Abh. Math. Sem. Univ. Hamburg 14 (1941) 197-272).
H2 (Tunnell, Invent. Math. 72 (1983) 323-334, via Waldspurger's theorem): for odd squarefree m
there is c > 0 such that every entire L with L s = E_m.LSeries s for re s > 3/2 satisfies
L 1 = c * (B_m - 2 A_m)^2, with A_m = #{2x^2+y^2+32z^2 = m} and B_m = #{2x^2+y^2+8z^2 = m}.

main: under weak BSD the meromorphic L of weak BSD agrees with the entire L of H1 on the half
plane re s > 3/2, hence everywhere (identity theorem for meromorphic functions on the connected
set C), so both have the same order at 1; when 2 A_m = B_m the order of the entire L at 1 is
positive, so finrank Z E_m(Q) > 0, and a rational point (x, y) with y != 0 gives the right
triangle of area m with sides |(x^2-m^2)/y|, |2mx/y|, |(x^2+m^2)/y|.
-/

namespace OMA.R_oeis_a072069_R1

open OMA.S_oeis_a072069
open scoped Topology

/-- Hecke/Deuring: the L-series of `y^2 = x^3 - m^2 x` is entire in `s`. -/
def H1 : Prop :=
  ∀ m : ℕ, 1 ≤ m → Odd m → Squarefree m →
    ∃ L : ℂ → ℂ, Differentiable ℂ L ∧
      ∀ s : ℂ, 3 / 2 < s.re →
        L s = (WeierstrassCurve.LSeries
          ({ a₁ := 0, a₂ := 0, a₃ := 0, a₄ := -((m : ℚ) ^ 2), a₆ := 0 } :
            WeierstrassCurve.Affine ℚ) s)

/-- Tunnell-Waldspurger: `L(E_m, 1) = c * (B_m - 2 A_m)^2` with `c > 0`. -/
def H2 : Prop :=
  ∀ m : ℕ, 1 ≤ m → Odd m → Squarefree m →
    ∃ c : ℝ, 0 < c ∧
      ∀ L : ℂ → ℂ, Differentiable ℂ L →
        (∀ s : ℂ, 3 / 2 < s.re →
          L s = (WeierstrassCurve.LSeries
            ({ a₁ := 0, a₂ := 0, a₃ := 0, a₄ := -((m : ℚ) ^ 2), a₆ := 0 } :
              WeierstrassCurve.Affine ℚ) s)) →
        L 1 = (c : ℂ) * ((countSolutions 8 m : ℂ) - 2 * (countSolutions 32 m : ℂ)) ^ 2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a072069.main := by
  intro h1 h2 hBSD n hn1 hsq heq
  -- m = 2n-1 is positive, odd and squarefree
  have hmpos_nat : 0 < 2 * n - 1 := by omega
  have hodd : Odd (2 * n - 1) := ⟨n - 1, by omega⟩
  have hmpos : (0 : ℚ) < ((2 * n - 1 : ℕ) : ℚ) := by exact_mod_cast hmpos_nat
  have hmne : ((2 * n - 1 : ℕ) : ℚ) ≠ 0 := ne_of_gt hmpos
  -- the curve E_m : y^2 = x^3 - m^2 x
  let E : WeierstrassCurve.Affine ℚ :=
    { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := -(((2 * n - 1 : ℕ) : ℚ) ^ 2), a₆ := 0 }
  have hEll : E.IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero]
    have hDelta : E.Δ = 64 * (((2 * n - 1 : ℕ) : ℚ)) ^ 6 := by
      simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈, E]
      ring
    rw [hDelta]
    exact ne_of_gt (by positivity)
  haveI : E.IsElliptic := hEll
  -- weak BSD for E_m
  obtain ⟨L, ⟨hLmero, hLagree⟩, hLord⟩ := hBSD E
  -- H1: the entire L-function
  obtain ⟨F, hFdiff, hFagree⟩ := h1 (2 * n - 1) (by omega) hodd hsq
  -- identity theorem: L = F, so the orders at 1 agree
  have h_ident : meromorphicOrderAt L 1 = meromorphicOrderAt F 1 := by
    let h : ℂ → ℂ := fun s => L s - F s
    have hh_mero : MeromorphicOn h Set.univ := by
      intro x _
      exact (hLmero x).sub ((hFdiff.analyticAt x).meromorphicAt)
    haveI : PreconnectedSpace (Set.univ : Set ℂ) := Subtype.preconnectedSpace isPreconnected_univ
    have hcl : IsClopen {u : (Set.univ : Set ℂ) | meromorphicOrderAt h u = ⊤} :=
      MeromorphicOn.isClopen_setOfPred_meromorphicOrderAt_eq_top hh_mero
    have hne : ({u : (Set.univ : Set ℂ) | meromorphicOrderAt h u = ⊤}).Nonempty := by
      refine ⟨⟨(2 : ℂ), Set.mem_univ _⟩, ?_⟩
      change meromorphicOrderAt h (2 : ℂ) = ⊤
      rw [meromorphicOrderAt_eq_top_iff]
      have hball : ∀ᶠ z in 𝓝 (2 : ℂ), h z = 0 := by
        filter_upwards [Metric.ball_mem_nhds (2 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)]
          with z hz
        have hb : |z.re - 2| ≤ ‖z - 2‖ := Complex.abs_re_le_norm (z - 2)
        rw [Metric.mem_ball, Complex.dist_eq] at hz
        have hb2 : |z.re - 2| < 1 / 2 := lt_of_le_of_lt hb hz
        rw [abs_lt] at hb2
        have hre : 3 / 2 < z.re := by linarith [hb2.1, hb2.2]
        have hFe : F z = E.LSeries z := hFagree z hre
        simp only [h, hLagree z hre, hFe, sub_self]
      exact hball.filter_mono nhdsWithin_le_nhds
    have hS : {u : (Set.univ : Set ℂ) | meromorphicOrderAt h u = ⊤} = Set.univ :=
      (isClopen_iff.mp hcl).resolve_left hne.ne_empty
    have h1top : meromorphicOrderAt h 1 = ⊤ := by
      have hmem : (⟨(1 : ℂ), Set.mem_univ _⟩ : (Set.univ : Set ℂ)) ∈
          {u : (Set.univ : Set ℂ) | meromorphicOrderAt h u = ⊤} := by
        rw [hS]; exact Set.mem_univ _
      exact hmem
    rw [meromorphicOrderAt_eq_top_iff] at h1top
    have hEqF : L =ᶠ[𝓝[≠] (1 : ℂ)] F := by
      filter_upwards [h1top] with z hz
      exact sub_eq_zero.mp hz
    exact meromorphicOrderAt_congr hEqF
  -- H2 and 2 A = B give F 1 = 0
  obtain ⟨c, hcpos, hcform⟩ := h2 (2 * n - 1) (by omega) hodd hsq
  have hF1 : F 1 = (c : ℂ) * (((countSolutions 8 (2 * n - 1) : ℕ) : ℂ) -
      2 * ((countSolutions 32 (2 * n - 1) : ℕ) : ℂ)) ^ 2 :=
    hcform F hFdiff hFagree
  have hAB : ((countSolutions 8 (2 * n - 1) : ℕ) : ℂ) -
      2 * ((countSolutions 32 (2 * n - 1) : ℕ) : ℂ) = 0 := by
    have h := congrArg (fun k : ℕ => (k : ℂ)) heq
    push_cast at h
    linear_combination -h
  have hF1z : F 1 = 0 := by rw [hF1, hAB]; ring
  -- the order of the entire F at 1 is positive
  have hFpos : 0 < meromorphicOrderAt F 1 := by
    have hFana : AnalyticAt ℂ F 1 := hFdiff.analyticAt 1
    rw [hFana.meromorphicOrderAt_eq]
    have hne0 : analyticOrderAt F 1 ≠ 0 := (hFana.analyticOrderAt_ne_zero).2 hF1z
    cases h : analyticOrderAt F 1 with
    | top => simp
    | coe k =>
        have hk : 0 < k := by
          by_contra hk0
          have hkz : k = 0 := by omega
          subst hkz
          exact hne0 h
        simp only [ENat.map_coe]
        exact WithTop.coe_lt_coe.mpr (by exact_mod_cast hk)
  have hLpos : 0 < meromorphicOrderAt L 1 := by rw [h_ident]; exact hFpos
  -- so the Mordell-Weil rank is positive
  have hfin : 0 < Module.finrank ℤ E.Point := by
    rw [hLord] at hLpos
    by_contra hcon
    have h0 : Module.finrank ℤ E.Point = 0 := by omega
    rw [h0] at hLpos
    simp at hLpos
  -- a point of infinite order, hence a rational point with y != 0
  have hnotall : ¬ ∀ Q : E.Point, ∃ a : ℤ, a ≠ 0 ∧ a • Q = 0 := by
    intro hall
    have hrank0 : Module.rank ℤ E.Point = 0 := rank_eq_zero_iff.2 hall
    have hfr0 : Module.finrank ℤ E.Point = 0 := Module.finrank_eq_zero_of_rank_eq_zero hrank0
    omega
  push_neg at hnotall
  obtain ⟨P, hP⟩ := hnotall
  have hP0 : P ≠ 0 := by
    rintro rfl
    exact hP 1 one_ne_zero (one_smul ℤ (0 : E.Point))
  have hP2 : (2 : ℤ) • P ≠ 0 := hP 2 (by norm_num)
  rcases P with _ | ⟨x, y, hns⟩
  · exact absurd rfl hP0
  · have hy : y ≠ 0 := by
      intro hy0
      apply hP2
      rw [two_zsmul]
      have hy' : y = E.negY x y := by
        simp only [WeierstrassCurve.Affine.negY, E, hy0]
        norm_num
      exact WeierstrassCurve.Affine.Point.add_self_of_Y_eq (W := E) hy'
    have hEq := (WeierstrassCurve.Affine.equation_iff (W := E) x y).1 hns.1
    have hxy : y ^ 2 = x ^ 3 - (((2 * n - 1 : ℕ) : ℚ) ^ 2) * x := by
      simp only [E] at hEq
      linarith
    -- the sides of the triangle
    have hxc : x * (x ^ 2 - (((2 * n - 1 : ℕ) : ℚ) ^ 2)) ≠ 0 := by
      intro hzero
      have hy2 : y ^ 2 = x * (x ^ 2 - (((2 * n - 1 : ℕ) : ℚ) ^ 2)) := by
        rw [hxy]; ring
      exact hy (sq_eq_zero_iff.mp (by rw [hy2, hzero]))
    have hyne : y ≠ 0 := hy
    have hxne : x ≠ 0 := fun hzero => hxc (by rw [hzero]; ring)
    have hx2ne : x ^ 2 - (((2 * n - 1 : ℕ) : ℚ) ^ 2) ≠ 0 :=
      fun hzero => hxc (by rw [hzero, mul_zero])
    rw [IsCongruentNumber]
    refine ⟨|(x ^ 2 - (((2 * n - 1 : ℕ) : ℚ) ^ 2)) / y|,
      |2 * (((2 * n - 1 : ℕ) : ℚ)) * x / y|,
      |(x ^ 2 + (((2 * n - 1 : ℕ) : ℚ) ^ 2)) / y|, ?_, ?_, ?_, ?_, ?_⟩
    · exact abs_pos.mpr (div_ne_zero hx2ne hyne)
    · exact abs_pos.mpr (div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hmne) hxne) hyne)
    · refine abs_pos.mpr (div_ne_zero ?_ hyne)
      positivity
    · simp only [sq_abs]
      field_simp
      ring
    · rw [← abs_mul]
      have hprod : ((x ^ 2 - (((2 * n - 1 : ℕ) : ℚ) ^ 2)) / y) *
          (2 * (((2 * n - 1 : ℕ) : ℚ)) * x / y) = 2 * (((2 * n - 1 : ℕ) : ℚ)) := by
        rw [div_mul_div_comm, ← sq, hxy, show x ^ 3 - (((2 * n - 1 : ℕ) : ℚ) ^ 2) * x =
          x * (x ^ 2 - (((2 * n - 1 : ℕ) : ℚ) ^ 2)) by ring]
        field_simp
      rw [hprod, abs_of_pos (by positivity)]

end OMA.R_oeis_a072069_R1
