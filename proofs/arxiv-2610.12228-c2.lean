import OMAStatements.S_arxiv_2610_12228_c2
open OMA.S_arxiv_2610_12228_c2
open scoped ComplexConjugate

private theorem lengthSq (z : ℂ) (v : ℝ) :
    (Real.sqrt (‖z‖^2 + v^2) : ℂ)^2 = z * conj z + (v : ℂ)^2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity), Complex.ofReal_add,
    Complex.ofReal_pow, Complex.ofReal_pow, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    Complex.ofReal_pow]

private theorem scaleCore (z : ℂ) (v d : ℝ) (hv : 0 ≤ v) (hd : 0 ≤ d)
    (hne : d ≠ 0) (h : (d : ℂ)^2 = z * conj z + (v : ℂ)^2) :
    normalized (z / d) (v / d) := by
  refine ⟨div_nonneg hv hd, ?_⟩
  rw [map_div₀, Complex.conj_ofReal, Complex.ofReal_div]
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hne
  field_simp
  linear_combination -h

set_option maxHeartbeats 8000000 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2610_12228_c2.main := by
  intro r hr
  constructor
  · rintro u v ⟨hv, hu⟩
    intro d hd
    refine ⟨scaleCore _ _ d hv (Real.sqrt_nonneg _) hd (lengthSq _ _), ?_⟩
    have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [topCore, topPartner, Matrix.mul_apply, Fin.sum_univ_succ] <;>
      field_simp <;> first | ring1 | linear_combination hu - hr
  · rintro g u c v s hg ⟨hv, hu⟩ ⟨hs, hc⟩
    intro p n
    refine ⟨?_, ?_⟩
    · simp only [map_mul, map_neg, starRingEnd_self_apply]
      linear_combination g * conj g * hr + hg
    have hn := lengthSq p v
    change (n : ℂ)^2 = _ at hn
    by_cases hz : n = 0
    · have he : ‖p‖^2 + v^2 = 0 := by
        rw [← Real.sq_sqrt (show 0 ≤ ‖p‖^2 + v^2 by positivity)]
        change n^2 = 0
        rw [hz, zero_pow (by decide : 2 ≠ 0)]
      have hp : p = 0 := norm_eq_zero.mp (by nlinarith [sq_nonneg v])
      have h0 : v = 0 := by nlinarith [sq_nonneg ‖p‖]
      have h := (mul_eq_zero.mp hp).resolve_left (neg_ne_zero.mpr (show r ≠ 0 by
        intro e
        simp [e] at hr))
      simp only [if_pos hz, h0]
      simp [h0] at hu
      refine ⟨by simp [normalized], ⟨le_rfl, ?_⟩, ?_⟩
      · simp
        linear_combination u * conj u * hr + hu
      · ext i j
        fin_cases i <;> fin_cases j <;>
          simp [topPartner, botCore, topCore, botPartner, Matrix.mul_apply, Fin.sum_univ_succ] <;>
          first | ring1 | linear_combination -r * s * h
                | linear_combination conj r * s * g * h - conj r * s * conj c * u * hg
                | linear_combination r * hc - r * conj c * h
                | linear_combination -conj u * hr
                | linear_combination conj r * u * hc - conj r * c * g * h +
                    conj r * c * conj c * u * hg
    · simp only [if_neg hz]
      refine ⟨scaleCore p v n hv (Real.sqrt_nonneg _) hz hn,
        ⟨mul_nonneg hs (Real.sqrt_nonneg _), ?_⟩, ?_⟩
      · simp [p] at hn ⊢
        linear_combination
          ((s : ℂ)^2) * hn +
          ((conj c)^2*(conj g)*c^2*g +
          (conj c)*(conj g)*(conj u)*c*g*(s : ℂ)^2*u +
          (conj c)*c*(s : ℂ)^2 +
          (conj u)*(s : ℂ)^4*u) * hr +
          ((conj c)^2*c^2 +
          (conj c)*(conj u)*c*(s : ℂ)^2*u) * hg +
          ((conj c)*c +
          (conj u)*(s : ℂ)^2*u +
          1) * hc +
          ((s : ℂ)^2) * hu
      · have hnz : (n : ℂ) ≠ 0 := by exact_mod_cast hz
        simp [p] at hn
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [topPartner, botCore, topCore, botPartner, Matrix.mul_apply, Fin.sum_univ_succ, p] <;>
          field_simp <;> try ring1
        · linear_combination
            (-(conj c)*(conj g)*(conj r)*g*(s : ℂ)*u -
            (conj r)*c*g*(s : ℂ)) * hr +
            (-(conj c)*(conj r)*(s : ℂ)*u) * hg
        · linear_combination
            (-(conj c)^2*(conj g)*r*u +
            r*(s : ℂ)^2) * hn +
            ((conj c)^4*(conj g)^3*(conj r)*g*r^2*u^2 +
            (conj c)^4*(conj g)^3*g*r*u^2 -
            (conj c)^4*(conj g)^2*r*u^2 +
            2*(conj c)^3*(conj g)^2*(conj r)*c*g*r^2*u -
            (conj c)^3*(conj g)^2*(conj u)*c*g*r*u^2 +
            2*(conj c)^3*(conj g)^2*c*g*r*u -
            (conj c)^3*(conj g)*c*r*u -
            (conj c)^2*(conj g)^2*(conj r)*(conj u)*g*r^2*(s : ℂ)^2*u^2 -
            (conj c)^2*(conj g)^2*(conj u)*g*r*(s : ℂ)^2*u^2 +
            (conj c)^2*(conj g)*(conj r)*c^2*g*r^2 -
            (conj c)^2*(conj g)*(conj u)*c^2*g*r*u +
            (conj c)^2*(conj g)*c^2*g*r +
            (conj c)^2*(conj g)*r*(s : ℂ)^2*u -
            2*(conj c)*(conj g)*(conj r)*(conj u)*c*g*r^2*(s : ℂ)^2*u -
            (conj c)*(conj g)*(conj u)*c*g*r*(s : ℂ)^2*u +
            (conj c)*c*r*(s : ℂ)^2 -
            (conj r)*(conj u)*c^2*g*r^2*(s : ℂ)^2) * hr +
            ((conj c)^4*(conj g)^2*r*u^2 -
            (conj c)^3*(conj g)*(conj u)*c*r*u^2 +
            2*(conj c)^3*(conj g)*c*r*u -
            (conj c)^2*(conj g)*(conj u)*r*(s : ℂ)^2*u^2 -
            (conj c)^2*(conj u)*c^2*r*u +
            (conj c)^2*c^2*r -
            (conj c)*(conj u)*c*r*(s : ℂ)^2*u) * hg +
            (-(conj c)^2*(conj g)*(conj u)*r*u^2 +
            (conj c)^2*(conj g)*r*u -
            (conj c)*(conj u)*c*r*u +
            (conj c)*c*r -
            (conj u)*r*u +
            r) * hc +
            (-(conj c)^2*(conj g)*r*u +
            r*(s : ℂ)^2 -
            r) * hu
        · linear_combination
            ((conj c)*(conj g)*r*(v : ℂ)) * hn +
            ((conj c)^2*(conj g)^2*(conj u)*c*g*r*u*(v : ℂ) +
            (conj c)*(conj g)*(conj u)*c^2*g*r*(v : ℂ) +
            (conj c)*(conj g)*(conj u)*r*(s : ℂ)^2*u*(v : ℂ) -
            (conj c)*(conj g)*r*(v : ℂ) -
            (conj g)*(conj u)*c*g*r*(v : ℂ) +
            (conj u)*c*r*(s : ℂ)^2*(v : ℂ)) * hr +
            ((conj c)^2*(conj g)*(conj u)*c*r*u*(v : ℂ) +
            (conj c)*(conj u)*c^2*r*(v : ℂ) -
            (conj u)*c*r*(v : ℂ)) * hg +
            ((conj c)*(conj g)*(conj u)*r*u*(v : ℂ) +
            (conj u)*c*r*(v : ℂ)) * hc +
            ((conj c)*(conj g)*r*(v : ℂ)) * hu
        · linear_combination
            ((conj c)*(v : ℂ)) * hn +
            (-(conj c)^3*(conj g)^2*(conj r)*g*r*u*(v : ℂ) -
            (conj c)^3*(conj g)^2*g*u*(v : ℂ) +
            (conj c)^3*(conj g)*u*(v : ℂ) -
            (conj c)^2*(conj g)*(conj r)*c*g*r*(v : ℂ) +
            (conj c)^2*(conj g)*(conj u)*c*g*u*(v : ℂ) -
            (conj c)^2*(conj g)*c*g*(v : ℂ) +
            (conj c)^2*c*(v : ℂ) +
            (conj c)*(conj g)*(conj r)*(conj u)*g*r*(s : ℂ)^2*u*(v : ℂ) +
            (conj c)*(conj g)*(conj u)*g*(s : ℂ)^2*u*(v : ℂ) +
            (conj c)*(conj u)*c^2*g*(v : ℂ) -
            (conj c)*(v : ℂ) +
            (conj r)*(conj u)*c*g*r*(s : ℂ)^2*(v : ℂ) +
            (conj u)*c*g*(s : ℂ)^2*(v : ℂ) -
            (conj u)*c*g*(v : ℂ)) * hr +
            (-(conj c)^3*(conj g)*u*(v : ℂ) +
            (conj c)^2*(conj u)*c*u*(v : ℂ) -
            (conj c)^2*c*(v : ℂ) +
            (conj c)*(conj u)*(s : ℂ)^2*u*(v : ℂ)) * hg +
            ((conj c)*(conj u)*u*(v : ℂ) +
            (conj u)*c*g*(v : ℂ)) * hc +
            ((conj c)*(v : ℂ)) * hu
        · linear_combination
            ((conj u)) * hn +
            (-(conj c)^2*(conj g)*(conj r)*r +
            (conj c)^2*(conj g)*(conj u)*u +
            (conj c)^2*(conj g)*(v : ℂ)^2 -
            (conj c)^2*(conj g) -
            2*(conj c)*(conj g)*(conj r)*(conj u)*c*g*r +
            (conj c)*(conj g)*(conj u)^2*c*g*u -
            2*(conj c)*(conj g)*(conj u)*c*g +
            (conj c)*(conj u)*c -
            (conj g)*(conj r)*(conj u)^2*c^2*g^2*r -
            (conj g)*(conj u)^2*c^2*g^2 +
            (conj u)^2*c^2*g -
            (conj u)*(s : ℂ)^2*(v : ℂ)^2) * hr +
            ((conj c)*(conj u)^2*c*u -
            2*(conj c)*(conj u)*c -
            (conj u)^2*c^2*g) * hg +
            ((conj u)^2*u -
            (conj u)) * hc +
            ((conj c)^2*(conj g) -
            (conj u)*(s : ℂ)^2 +
            (conj u)) * hu
