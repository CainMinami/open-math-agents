import OMAStatements.S_arxiv_2007_14674_c2
import Mathlib

namespace PfC14674
open OMA.S_arxiv_2007_14674_c2 ContinuousLinearMap

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma le_of_sq {R B : H →L[ℂ] H} (hR : 0 ≤ R) (hB : 0 ≤ B) (h : B ^ 2 ≤ R ^ 2) : B ≤ R := by
  have := CFC.sqrt_le_sqrt _ _ h
  rwa [CFC.sqrt_sq B hB, CFC.sqrt_sq R hR] at this

lemma quarter {T : H →L[ℂ] H} (h : T.IsPositive) : QuarterAccretive T := by
  intro x
  have h1 := h.inner_nonneg_right x
  rw [Complex.le_def] at h1
  have h2 := h1.2
  have h3 := h1.1
  simp only [Complex.zero_re, Complex.zero_im] at h2 h3
  rw [← h2]; simpa using h3

lemma adj_re (T : H →L[ℂ] H) (x : H) : (inner ℂ x (star T x)).re = (inner ℂ x (T x)).re := by
  rw [star_eq_adjoint, adjoint_inner_right, ← inner_conj_symm, Complex.conj_re]

lemma pos_of {T : H →L[ℂ] H} (hs : star T = T) (h : Accretive T) : 0 ≤ T := by
  rw [nonneg_iff_isPositive, isPositive_iff_complex]
  intro x
  have h1 : (inner ℂ (T x) x : ℂ) = inner ℂ x (T x) := by
    nth_rewrite 1 [← hs]
    rw [star_eq_adjoint, adjoint_inner_left]
  have h2 : (starRingEnd ℂ) (inner ℂ (T x) x) = inner ℂ (T x) x := by
    rw [inner_conj_symm, ← h1]
  refine ⟨?_, ?_⟩
  · exact Complex.conj_eq_iff_re.1 h2
  · rw [h1]; exact h x

lemma main1 (B C S : H →L[ℂ] H) (hB : B.IsPositive) (hS : Accretive S) (h : S ^ 2 = B ^ 2 + C)
    (hC : Accretive C) : Accretive (S - B) := by
  have hBs : star B = B := hB.isSelfAdjoint
  have hR : 0 ≤ (S + star S) := by
    apply pos_of
    · simp [add_comm]
    · intro x
      have := adj_re S x
      have := hS x
      simp only [add_apply, inner_add_right, Complex.add_re]; linarith
  have h2B : 0 ≤ 2 * B := by
    rw [two_mul]
    have := (nonneg_iff_isPositive B).2 hB
    exact add_nonneg this this
  have key : (S + star S) ^ 2 - (2 * B) ^ 2 = (C + star C) + (C + star C) + star (S - star S) * (S - star S) := by
    have h1 : C = S ^ 2 - B ^ 2 := by rw [h]; abel
    rw [h1]
    simp only [star_sub, star_pow, star_star, hBs]
    noncomm_ring
  have hCC : 0 ≤ C + star C := by
    apply pos_of
    · simp [add_comm]
    · intro x
      have := adj_re C x
      have := hC x
      simp only [add_apply, inner_add_right, Complex.add_re]; linarith
  have hle : (2 * B) ≤ S + star S := by
    apply le_of_sq hR h2B
    rw [← sub_nonneg, key]
    exact add_nonneg (add_nonneg hCC hCC) (star_mul_self_nonneg _)
  intro x
  have h3 := ((le_def _ _).1 hle).re_inner_nonneg_right x
  have h4 := adj_re S x
  rw [two_mul] at h3
  simp only [sub_apply, add_apply, inner_sub_right, inner_add_right, map_sub, map_add] at h3 ⊢
  simp only [RCLike.re_to_complex, Complex.sub_re] at h3 ⊢
  linarith

lemma inner_scalar (c x : ℂ) : inner ℂ x (scalar c x) = c * (Complex.normSq x : ℂ) := by
  simp only [scalar, smul_apply, id_apply, smul_eq_mul, RCLike.inner_apply]
  rw [mul_assoc, Complex.mul_conj]

lemma acc_scalar (c : ℂ) : Accretive (scalar c) ↔ 0 ≤ c.re := by
  constructor
  · intro h
    have := h 1
    rw [inner_scalar] at this; simpa using this
  · intro h x
    rw [inner_scalar, Complex.re_mul_ofReal]
    exact mul_nonneg h (Complex.normSq_nonneg _)

lemma quarter_scalar (c : ℂ) : QuarterAccretive (scalar c) ↔ |c.im| ≤ c.re := by
  constructor
  · intro h
    have := h 1
    rw [inner_scalar] at this; simpa using this
  · intro h x
    rw [inner_scalar, Complex.re_mul_ofReal, Complex.im_mul_ofReal, abs_mul, abs_of_nonneg (Complex.normSq_nonneg x)]
    exact mul_le_mul_of_nonneg_right h (Complex.normSq_nonneg _)

lemma scalar_inj {a b : ℂ} (h : scalar a = scalar b) : a = b := by
  have := DFunLike.congr_fun h (1 : ℂ)
  simpa [scalar] using this

lemma scalar_add (a b : ℂ) : scalar a + scalar b = scalar (a + b) := by ext; simp [scalar]
lemma scalar_sub (a b : ℂ) : scalar a - scalar b = scalar (a - b) := by ext; simp [scalar]
lemma scalar_sq (a : ℂ) : scalar a ^ 2 = scalar (a ^ 2) := by
  ext; simp [scalar, pow_two]

lemma neg_Z (a b : ℂ) : -Z₂ (scalar a) (scalar b) = scalar (b - a) := by
  rw [Z₂, neg_sub, scalar_sub]

lemma crit (b : ℝ) (c s : ℂ) (hb : 0 < b) (hc : 0 ≤ c.re) (hs : 0 ≤ s.re) (h : s ^ 2 = (b : ℂ) ^ 2 + c) :
    |(s - b).im| ≤ (s - b).re ↔ |c.im| ≤ c.re + c.re ^ 2 / (2 * b ^ 2) := by
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp [pow_two] at h1 h2
  obtain ⟨p, q⟩ := s
  obtain ⟨u, v⟩ := c
  simp at h1 h2 hs hc ⊢
  have hu : u = p * p - q * q - b * b := by linarith
  have hv : v = 2 * p * q := by linarith
  have hpb : b ≤ p := by nlinarith [mul_self_nonneg q]
  have hv' : |v| = 2 * p * |q| := by rw [hv, abs_mul, abs_of_nonneg (by positivity)]
  have hq : q * q = |q| * |q| := (abs_mul_abs_self q).symm
  rw [hv', hu, hq]
  have ht : 0 ≤ |q| := abs_nonneg q
  rw [hq] at hu
  generalize |q| = t at *
  obtain ⟨d, rfl⟩ : ∃ d, p = b + d := ⟨p - b, by ring⟩
  have hd : 0 ≤ d := by linarith
  have e : (b + d) * (b + d) - t * t - b * b + ((b + d) * (b + d) - t * t - b * b) ^ 2 / (2 * b ^ 2)
      - 2 * (b + d) * t = (d - t) * ((2 * b + d - t) * (2 * b ^ 2 + 2 * b * d + 2 * b * t + (d + t) ^ 2) / (2 * b ^ 2)) := by
    field_simp; ring
  have ht2 : t < 2 * b + d := by nlinarith
  have hpos : 0 < (2 * b + d - t) * (2 * b ^ 2 + 2 * b * d + 2 * b * t + (d + t) ^ 2) / (2 * b ^ 2) := by
    have : 0 < 2 * b + d - t := by linarith
    positivity
  rw [← sub_nonneg (b := 2 * (b + d) * t), e, add_sub_cancel_left]
  constructor
  · intro h; exact mul_nonneg (by linarith) hpos.le
  · intro h
    have := nonneg_of_mul_nonneg_left h hpos
    linarith

section alg
variable {A : Type} [Ring A] [Algebra ℂ A]

lemma unit_anti (q m : A) : IsUnit (!![0, -1; q, m] : Matrix (Fin 2) (Fin 2) A) ↔ IsUnit q := by
  constructor
  · intro h
    obtain ⟨N, h1, h2⟩ := isUnit_iff_exists.1 h
    have a1 := congrFun (congrFun h1 0) 0
    have a2 := congrFun (congrFun h1 0) 1
    have a3 := congrFun (congrFun h1 1) 1
    have b1 := congrFun (congrFun h2 0) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two] at a1 a2 a3 b1
    rw [a2] at a3
    exact isUnit_iff_exists.2 ⟨N 0 1, by simpa using a3, b1⟩
  · rintro h
    obtain ⟨r, h1, h2⟩ := isUnit_iff_exists.1 h
    refine isUnit_iff_exists.2 ⟨!![r * m, r; -1, 0], ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, ← mul_assoc, h1]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, h2]

lemma lin_spec (B C : A) (l : ℂ) : l ∈ spectrum ℂ (linearized B C) ↔ ¬ IsUnit (Q B C l) := by
  rw [spectrum.mem_iff, not_iff_not]
  let a : A := algebraMap ℂ A l
  have hU : IsUnit (!![1, 0; a, 1] : Matrix (Fin 2) (Fin 2) A) := by
    refine isUnit_iff_exists.2 ⟨!![1, 0; -a, 1], ?_, ?_⟩ <;>
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have key : (algebraMap ℂ (Matrix (Fin 2) (Fin 2) A) l - linearized B C) * !![1, 0; a, 1]
      = !![0, -1; Q B C l, a - 2 * B] := by
    have e : Q B C l = a * a - 2 * B * a - C := by
      have h1 : B * a = a * B := (Algebra.commutes l B).symm
      rw [mul_assoc, h1, Q]
      simp only [a, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_smul, pow_two, mul_smul_comm, two_mul,
        add_smul, smul_add]
    rw [e]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [linearized, Matrix.mul_apply, Fin.sum_univ_two, Matrix.algebraMap_matrix_apply, a]
    noncomm_ring
  rw [← unit_anti (Q B C l) (a - 2 * B), ← key]
  exact (hU.unit.isUnit_mul_units _).symm

lemma lin_comm (B C S : A) (h : S ^ 2 = B ^ 2 + C) (hc : Commute B S) :
    spectrum ℂ (linearized B C) = spectrum ℂ (Z₁ B S) ∪ spectrum ℂ (Z₂ B S) := by
  ext l
  rw [lin_spec, Set.mem_union, spectrum.mem_iff, spectrum.mem_iff, ← not_and_or, not_iff_not]
  have hC : C = S ^ 2 - B ^ 2 := by rw [h]; abel
  let a : A := algebraMap ℂ A l
  have ha : ∀ x, a * x = x * a := Algebra.commutes l
  have e : Q B C l = (a - Z₁ B S) * (a - Z₂ B S) := by
    have h0 : Q B C l = a * a - 2 * (a * B) - C := by
      rw [Q]
      simp only [a, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_smul, pow_two, mul_smul_comm, two_mul,
        add_smul, smul_add]
    have h1 : B * S = S * B := hc
    rw [h0, hC, Z₁, Z₂]
    have : (a - (B + S)) * (a - (B - S)) = a * a - (a * B + B * a) + (a * S - S * a) + B * B - S * S - (B * S - S * B) := by
      noncomm_ring
    rw [this, h1, ← ha B, ← ha S]
    noncomm_ring
  rw [e]
  refine Commute.isUnit_mul_iff ?_
  have h1 : Commute a (B + S) := ha _
  have h2 : Commute a (B - S) := ha _
  have h3 : Commute (B + S) (B - S) :=
    ((Commute.refl B).add_left hc.symm).sub_right (hc.add_left (Commute.refl S))
  exact ((Commute.refl a).sub_right h2).sub_left (h1.symm.sub_right h3)
end alg

lemma acc_add {S T : H →L[ℂ] H} (h1 : Accretive S) (h2 : Accretive T) : Accretive (S + T) := by
  intro x
  have := h1 x
  have := h2 x
  simp only [add_apply, inner_add_right, Complex.add_re]; linarith

lemma acc_pos {T : H →L[ℂ] H} (h : T.IsPositive) : Accretive T := fun x =>
  (abs_nonneg _).trans (quarter h x)

lemma scalar_part (b : ℝ) (c s : ℂ) (hb : 0 < b) (hc : 0 ≤ c.re) (hs : Accretive (scalar s))
    (h : scalar s ^ 2 = scalar b ^ 2 + scalar c) :
    (QuarterAccretive (-Z₂ (scalar b) (scalar s)) ↔ |c.im| ≤ c.re + c.re ^ 2 / (2 * b ^ 2)) := by
  rw [neg_Z, quarter_scalar]
  refine crit b c s hb hc ((acc_scalar s).1 hs) (scalar_inj ?_)
  rw [← scalar_sq, h, scalar_sq, scalar_add]

end PfC14674

open PfC14674 OMA.S_arxiv_2007_14674_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2007_14674_c2.main := by
  refine ⟨?_, scalar_part, ?_, ?_, ?_⟩
  · intro H _ _ _ B C S hB hS h
    have e : -Z₂ B S = S - B := by rw [Z₂, neg_sub]
    refine ⟨fun hC => ⟨acc_add (acc_pos hB) hS, e ▸ main1 B C S hB hS h hC⟩, fun hC hS' => ?_⟩
    have h0 : (S - B).IsPositive := by
      rw [← ContinuousLinearMap.le_def]
      refine le_of_sq ((ContinuousLinearMap.nonneg_iff_isPositive _).2 hS')
        ((ContinuousLinearMap.nonneg_iff_isPositive _).2 hB) ?_
      rw [h]
      exact le_add_of_nonneg_right ((ContinuousLinearMap.nonneg_iff_isPositive _).2 hC)
    rw [e]
    exact ⟨h0, quarter (hB.add hS'), quarter h0⟩
  · intro s hs h hq
    have := (scalar_part 1 Complex.I s one_pos (by simp) hs (by simpa using h)).1 (by simpa using hq)
    norm_num at this
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [quarter_scalar]; simp
    · rw [scalar_sq, acc_scalar]; simp [pow_two]
    · rw [acc_scalar]; simp
    · rw [acc_scalar]; simp
    · rw [scalar_sq, scalar_sq, scalar_add]; congr 1
      ring_nf; simp
    · rw [neg_Z, acc_scalar]; norm_num
  · intro H _ _ _ B C S
    exact ⟨lin_spec B C, lin_comm B C S⟩
