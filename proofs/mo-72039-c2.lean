import OMAStatements.S_mo_72039_c2
import Mathlib

/-!
Proof of mo-72039-c2. Source of the relation: the question https://mathoverflow.net/questions/72039 and its answer, which
reads it off the Marchenko-Pastur equation. The argument below proves the equation itself by the classical resolvent
method (Marchenko-Pastur, Silverstein-Bai), written here for a general positive semidefinite P.

With R the square root of P, r_j = R f_j for the columns f_j of F, G = (sum_j r_j r_j^* - z)^(-1), t = tr G / n and
D = (1 + t P)^(-1), the rank one formula gives the exact identity
  z tr G + tr D = sum_j (1 + r_j^* G_j r_j)^(-1) (r_j^* G_j D r_j - tr(D P G) / n),
G_j being the resolvent without the column j. Each bracket is a centred quadratic form in f_j, whose matrix is
independent of f_j, up to an error of order 1/n; its variance is of order 1/n. The prefactors are bounded by |z| / Im z.
Finally t^2 + S_P(-1/t) / z = (t / z) (z tr G + tr D) / n.
-/

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder
namespace W

/-- Euclidean norm of a coordinate vector. -/
noncomputable def nv {n : ℕ} (v : Fin n → ℂ) : ℝ := ‖(WithLp.toLp 2 v : EuclideanSpace ℂ (Fin n))‖

lemma nv_nonneg {n : ℕ} (v : Fin n → ℂ) : 0 ≤ nv v := norm_nonneg _

lemma nv_sq {n : ℕ} (v : Fin n → ℂ) : nv v ^ 2 = ∑ i, ‖v i‖ ^ 2 := by
  simp [nv, EuclideanSpace.norm_sq_eq]

lemma dot_self {n : ℕ} (v : Fin n → ℂ) : star v ⬝ᵥ v = ((nv v ^ 2 : ℝ) : ℂ) := by
  rw [nv_sq]
  simp only [dotProduct, Pi.star_apply, RCLike.star_def]
  push_cast
  exact Finset.sum_congr rfl fun i _ => by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl

lemma cs {n : ℕ} (u v : Fin n → ℂ) : ‖star u ⬝ᵥ v‖ ≤ nv u * nv v := by
  have h := norm_inner_le_norm (𝕜 := ℂ) (WithLp.toLp 2 u : EuclideanSpace ℂ (Fin n)) (WithLp.toLp 2 v)
  rw [EuclideanSpace.inner_eq_star_dotProduct] at h
  rw [dotProduct_comm]
  exact h

lemma nv_mulVec {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) : nv (M *ᵥ v) ≤ ‖M‖ * nv v :=
  Matrix.l2_opNorm_mulVec M (WithLp.toLp 2 v)

lemma norm_le_of {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ v, nv (M *ᵥ v) ≤ c * nv v) : ‖M‖ ≤ c := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun v => ?_
  exact h v.ofLp

lemma quad_le {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (u v : Fin n → ℂ) :
    ‖star u ⬝ᵥ (M *ᵥ v)‖ ≤ ‖M‖ * nv u * nv v := by
  calc _ ≤ nv u * nv (M *ᵥ v) := cs _ _
    _ ≤ nv u * (‖M‖ * nv v) := by gcongr; exact nv_nonneg _; exact nv_mulVec _ _
    _ = _ := by ring

lemma coercive {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (c : ℝ) (hc : 0 < c)
    (h : ∀ v, c * nv v ^ 2 ≤ ‖star v ⬝ᵥ (M *ᵥ v)‖) : IsUnit M.det ∧ ‖M⁻¹‖ ≤ c⁻¹ := by
  have key : ∀ v, c * nv v ≤ nv (M *ᵥ v) := by
    intro v
    rcases (nv_nonneg v).eq_or_lt with h0 | h0
    · rw [← h0, mul_zero]; exact nv_nonneg _
    · have h1 := (h v).trans (cs v (M *ᵥ v))
      nlinarith
  have hz : ∀ v : Fin n → ℂ, nv v = 0 → v = 0 := by
    intro v hv
    have : (WithLp.toLp 2 v : EuclideanSpace ℂ (Fin n)) = 0 := norm_eq_zero.1 hv
    simpa using congrArg WithLp.ofLp this
  have hu : IsUnit M := by
    rw [← Matrix.mulVec_injective_iff_isUnit]
    intro u v huv
    have h1 := key (u - v)
    have h2 : M *ᵥ (u - v) = 0 := by rw [Matrix.mulVec_sub]; simpa [sub_eq_zero] using huv
    have h3 : nv (M *ᵥ (u - v)) = 0 := by rw [h2]; simp [nv]
    have h4 := nv_nonneg (u - v)
    have h5 : nv (u - v) = 0 := by nlinarith
    exact sub_eq_zero.1 (hz _ h5)
  have hd := (Matrix.isUnit_iff_isUnit_det _).1 hu
  refine ⟨hd, norm_le_of _ _ (by positivity) fun v => ?_⟩
  have h1 := key (M⁻¹ *ᵥ v)
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hd, Matrix.one_mulVec] at h1
  rw [inv_mul_eq_div, le_div_iff₀ hc]; linarith

lemma psd_quad {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.PosSemidef) (v : Fin n → ℂ) :
    ∃ h : ℝ, 0 ≤ h ∧ star v ⬝ᵥ (H *ᵥ v) = (h : ℂ) := by
  have := hH.dotProduct_mulVec_nonneg v
  rw [Complex.nonneg_iff] at this
  exact ⟨_, this.1, Complex.ext (by simp) (by simp [← this.2])⟩

lemma res_quad {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) (z : ℂ) (v : Fin n → ℂ) :
    star v ⬝ᵥ ((H - z • 1) *ᵥ v) = star v ⬝ᵥ (H *ᵥ v) - z * ((nv v ^ 2 : ℝ) : ℂ) := by
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, dot_self]
  rfl

lemma res {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.PosSemidef) {z : ℂ} (hz : 0 < z.im) :
    IsUnit (H - z • 1).det ∧ ‖(H - z • 1)⁻¹‖ ≤ z.im⁻¹ := by
  refine coercive _ _ hz fun v => ?_
  obtain ⟨h, h0, h1⟩ := psd_quad hH v
  rw [res_quad, h1]
  refine le_trans ?_ (Complex.abs_im_le_norm _)
  have : ((h : ℂ) - z * ((nv v ^ 2 : ℝ) : ℂ)).im = -(z.im * nv v ^ 2) := by
    rw [Complex.sub_im, Complex.im_mul_ofReal, Complex.ofReal_im]; ring
  rw [this, abs_neg]; exact le_abs_self _

lemma res_im {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.PosSemidef) {z : ℂ} (hz : 0 < z.im)
    (r : Fin n → ℂ) :
    (star r ⬝ᵥ ((H - z • 1)⁻¹ *ᵥ r)).im = z.im * nv ((H - z • 1)⁻¹ *ᵥ r) ^ 2 ∧
    0 ≤ (z * (star r ⬝ᵥ ((H - z • 1)⁻¹ *ᵥ r))).im := by
  obtain ⟨hd, -⟩ := res hH hz
  set u := (H - z • 1)⁻¹ *ᵥ r with hu
  have hr : r = (H - z • 1) *ᵥ u := by
    rw [hu, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hd, Matrix.one_mulVec]
  obtain ⟨h, h0, h1⟩ := psd_quad hH u
  have h2 : star r ⬝ᵥ u = (h : ℂ) - star z * ((nv u ^ 2 : ℝ) : ℂ) := by
    have h3 : star r ⬝ᵥ u = star (star u ⬝ᵥ r) := by
      rw [Matrix.star_dotProduct]
    rw [h3]
    conv_lhs => rw [hr]
    rw [res_quad, h1]
    simp
  rw [h2]
  constructor
  · simp [-Complex.ofReal_pow]
  · have : z * ((h : ℂ) - star z * ((nv u ^ 2 : ℝ) : ℂ)) = (h:ℂ) * z - ((Complex.normSq z * nv u ^ 2 : ℝ) : ℂ) := by
      rw [mul_sub, ← mul_assoc, RCLike.star_def, Complex.mul_conj]; push_cast; ring
    rw [this, Complex.sub_im, Complex.ofReal_im, Complex.im_ofReal_mul, sub_zero]
    positivity

lemma dres {n : ℕ} {P : Matrix (Fin n) (Fin n) ℂ} (hP : P.PosSemidef) {z t : ℂ} (hz : 0 < z.im)
    (ht : 0 ≤ (z * t).im) :
    IsUnit (1 + t • P).det ∧ ‖(1 + t • P)⁻¹‖ ≤ ‖z‖ / z.im := by
  have hz0 : 0 < ‖z‖ := norm_pos_iff.2 (by rintro rfl; simp at hz)
  have := coercive (1 + t • P) (z.im / ‖z‖) (by positivity) fun v => ?_
  · rwa [inv_div] at this
  obtain ⟨h, h0, h1⟩ := psd_quad hP v
  have h2 : star v ⬝ᵥ ((1 + t • P) *ᵥ v) = ((nv v ^ 2 : ℝ) : ℂ) + t * h := by
    rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, dot_self, h1]
    rfl
  rw [h2, div_mul_eq_mul_div, div_le_iff₀ hz0, ← norm_mul]
  refine le_trans ?_ (Complex.abs_im_le_norm _)
  refine le_trans ?_ (le_abs_self _)
  have : (((nv v ^ 2 : ℝ) : ℂ) + t * h) * z = ((nv v ^ 2 : ℝ) : ℂ) * z + (h:ℂ) * (z * t) := by ring
  rw [this, Complex.add_im, Complex.im_ofReal_mul, Complex.im_ofReal_mul]
  nlinarith [mul_nonneg h0 ht]

lemma one_add_lb {z b : ℂ} (hz : 0 < z.im) (hb : 0 ≤ (z * b).im) :
    1 + b ≠ 0 ∧ ‖(1 + b)⁻¹‖ ≤ ‖z‖ / z.im := by
  have hz0 : 0 < ‖z‖ := norm_pos_iff.2 (by rintro rfl; simp at hz)
  have h1 : z.im ≤ ‖z‖ * ‖1 + b‖ := by
    rw [← norm_mul]
    refine le_trans ?_ (Complex.abs_im_le_norm _)
    refine le_trans ?_ (le_abs_self _)
    rw [mul_add, mul_one, Complex.add_im]; linarith
  have h2 : 0 < ‖1 + b‖ := by
    by_contra h
    have : ‖1 + b‖ = 0 := le_antisymm (not_lt.1 h) (norm_nonneg _)
    rw [this] at h1; linarith
  refine ⟨norm_pos_iff.1 h2, ?_⟩
  rw [norm_inv, inv_le_comm₀ h2 (by positivity), inv_div, div_le_iff₀ hz0]; linarith

lemma trace_quad {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    M.trace = ∑ a, star (Pi.single a (1:ℂ)) ⬝ᵥ (M *ᵥ (Pi.single a 1)) := by
  simp [Matrix.trace]

lemma nv_single {n : ℕ} (a : Fin n) : nv (Pi.single a (1:ℂ)) = 1 := by
  have h : nv (Pi.single a (1:ℂ)) ^ 2 = 1 := by
    rw [nv_sq, Finset.sum_eq_single a] <;> simp +contextual
  nlinarith [nv_nonneg (Pi.single a (1:ℂ) : Fin n → ℂ)]

lemma trace_le {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) : ‖M.trace‖ ≤ n * ‖M‖ := by
  rw [trace_quad]
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ ‖M‖ fun a _ => ?_).trans (by simp)
  have := quad_le M (Pi.single a 1) (Pi.single a 1)
  rwa [nv_single, mul_one, mul_one] at this

lemma frob_le {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) : ∑ a, ∑ b, ‖M a b‖ ^ 2 ≤ n * ‖M‖ ^ 2 := by
  rw [Finset.sum_comm]
  refine (Finset.sum_le_card_nsmul _ _ (‖M‖ ^ 2) fun b _ => ?_).trans (by simp)
  have h := nv_mulVec M (Pi.single b 1)
  rw [nv_single, mul_one] at h
  have h2 : nv (M *ᵥ (Pi.single b 1)) ^ 2 = ∑ a, ‖M a b‖ ^ 2 := by rw [nv_sq]; simp
  rw [← h2]; exact pow_le_pow_left₀ (nv_nonneg _) h 2

lemma trace_vmv {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (r : Fin n → ℂ) :
    (M * vecMulVec r (star r)).trace = star r ⬝ᵥ (M *ᵥ r) := by
  rw [Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm]

lemma trace_res_im {n : ℕ} (hn : 0 < n) {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.PosSemidef) {z : ℂ} (hz : 0 < z.im) :
    (H - z • 1)⁻¹.trace ≠ 0 ∧ 0 ≤ (z * (H - z • 1)⁻¹.trace).im := by
  obtain ⟨hd, -⟩ := res hH hz
  rw [trace_quad]
  constructor
  · intro h
    have h1 := congrArg Complex.im h
    rw [Complex.im_sum, Complex.zero_im] at h1
    have h2 : ∀ a ∈ Finset.univ, 0 ≤ (star (Pi.single a (1:ℂ) : Fin n → ℂ) ⬝ᵥ ((H - z • 1)⁻¹ *ᵥ (Pi.single a 1))).im := by
      intro a _
      rw [(res_im hH hz _).1]; positivity
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg h2).1 h1 ⟨0, hn⟩ (Finset.mem_univ _)
    rw [(res_im hH hz _).1] at h3
    have h4 : nv ((H - z • 1)⁻¹ *ᵥ (Pi.single ⟨0, hn⟩ 1)) = 0 := by
      rcases mul_eq_zero.1 h3 with h | h
      · exact absurd h hz.ne'
      · exact pow_eq_zero_iff (two_ne_zero) |>.1 h
    have h5 := nv_mulVec (H - z • 1) ((H - z • 1)⁻¹ *ᵥ (Pi.single ⟨0, hn⟩ 1))
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hd, Matrix.one_mulVec, h4, nv_single] at h5
    norm_num at h5
  · rw [Finset.mul_sum, Complex.im_sum]
    exact Finset.sum_nonneg fun a _ => (res_im hH hz _).2

/-- rank one perturbation -/
lemma sm {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.PosSemidef) {z : ℂ} (hz : 0 < z.im)
    (r : Fin n → ℂ) (K : Matrix (Fin n) (Fin n) ℂ) (hK : K = H + vecMulVec r (star r)) (hKp : K.PosSemidef)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    star r ⬝ᵥ (((K - z • 1)⁻¹ * A) *ᵥ r) =
      (1 + star r ⬝ᵥ ((H - z • 1)⁻¹ *ᵥ r))⁻¹ * (star r ⬝ᵥ (((H - z • 1)⁻¹ * A) *ᵥ r)) ∧
    (A * ((H - z • 1)⁻¹ - (K - z • 1)⁻¹)).trace =
      (1 + star r ⬝ᵥ ((H - z • 1)⁻¹ *ᵥ r))⁻¹ * (star r ⬝ᵥ (((H - z • 1)⁻¹ * A * (H - z • 1)⁻¹) *ᵥ r)) := by
  obtain ⟨hd, -⟩ := res hH hz
  obtain ⟨hd', -⟩ := res hKp hz
  set G := (H - z • 1)⁻¹ with hG
  set G' := (K - z • 1)⁻¹ with hG'
  have h0 := (one_add_lb hz (res_im hH hz r).2).1
  rw [← hG] at h0
  have h1 : G - G' = G * vecMulVec r (star r) * G' := by
    have : vecMulVec r (star r) = (K - z • 1) - (H - z • 1) := by rw [hK]; abel
    rw [this, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hd',
      Matrix.nonsing_inv_mul _ hd, Matrix.mul_one, Matrix.one_mul]
  have h2 : ∀ B : Matrix (Fin n) (Fin n) ℂ, star r ⬝ᵥ ((G * B) *ᵥ r) =
      (1 + star r ⬝ᵥ (G *ᵥ r)) * (star r ⬝ᵥ ((G' * B) *ᵥ r)) := by
    intro B
    have h3 : G * B = G' * B + G * vecMulVec r (star r) * (G' * B) := by
      rw [← Matrix.mul_assoc, ← h1]; noncomm_ring
    have h4 : star r ⬝ᵥ ((G * vecMulVec r (star r) * (G' * B)) *ᵥ r) =
        (star r ⬝ᵥ (G *ᵥ r)) * (star r ⬝ᵥ ((G' * B) *ᵥ r)) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      rw [Matrix.vecMulVec_mulVec]
      simp [Matrix.mulVec_smul, dotProduct_smul, mul_comm]
    rw [h3, Matrix.add_mulVec, dotProduct_add, h4]; ring
  have h5 : ∀ B : Matrix (Fin n) (Fin n) ℂ, star r ⬝ᵥ ((G' * B) *ᵥ r) =
      (1 + star r ⬝ᵥ (G *ᵥ r))⁻¹ * (star r ⬝ᵥ ((G * B) *ᵥ r)) := by
    intro B; rw [h2 B, inv_mul_cancel_left₀ h0]
  refine ⟨h5 A, ?_⟩
  rw [h1, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, trace_vmv,
    Matrix.mul_assoc G' A G, h5, Matrix.mul_assoc]

end W
namespace W

lemma trace_swap {n : ℕ} (X Y : Matrix (Fin n) (Fin n) ℂ) {z : ℂ} (hz : z ≠ 0)
    (h2 : IsUnit (Y * X - z • 1).det) :
    ((X * Y - z • 1)⁻¹).trace = ((Y * X - z • 1)⁻¹).trace := by
  set Q := (Y * X - z • 1)⁻¹ with hQ
  have e1 : (Y * X - z • 1) * Q = 1 := Matrix.mul_nonsing_inv _ h2
  have e2 : Y * X * Q = 1 + z • Q := by
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul] at e1
    rw [← e1]; abel
  have e3 : (X * Y - z • 1)⁻¹ = z⁻¹ • (X * Q * Y - 1) := by
    apply Matrix.inv_eq_right_inv
    have : (X * Y - z • 1) * (X * Q * Y - 1) = z • 1 := by
      calc _ = X * (Y * X * Q) * Y - X * Y - z • (X * Q * Y) + z • 1 := by
            simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
            abel
        _ = _ := by
            rw [e2]
            simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one]
            abel
    rw [Matrix.mul_smul, this, smul_smul, inv_mul_cancel₀ hz, one_smul]
  rw [e3, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_mul_comm, ← Matrix.mul_assoc, e2,
    Matrix.trace_add, Matrix.trace_smul, add_sub_cancel_left, smul_eq_mul, smul_eq_mul, inv_mul_cancel_left₀ hz]

/-- The matrix built from the columns outside `j`. -/
noncomputable def Hj {n : ℕ} (R : Matrix (Fin n) (Fin n) ℂ) (f : Fin n → Fin n → ℂ) (j : Fin n) :
    Matrix (Fin n) (Fin n) ℂ :=
  ∑ k ∈ Finset.univ.erase j, vecMulVec (R *ᵥ f k) (star (R *ᵥ f k))

noncomputable def Gj {n : ℕ} (R : Matrix (Fin n) (Fin n) ℂ) (z : ℂ) (f : Fin n → Fin n → ℂ) (j : Fin n) :
    Matrix (Fin n) (Fin n) ℂ := (Hj R f j - z • 1)⁻¹

noncomputable def Aj {n : ℕ} (R : Matrix (Fin n) (Fin n) ℂ) (z : ℂ) (f : Fin n → Fin n → ℂ) (j : Fin n) :
    Matrix (Fin n) (Fin n) ℂ :=
  R * Gj R z f j * (1 + ((Gj R z f j).trace / n) • (R * R))⁻¹ * R

noncomputable def qq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → ℂ) : ℂ :=
  star x ⬝ᵥ (A *ᵥ x) - A.trace / n

lemma Hj_psd {n : ℕ} (R : Matrix (Fin n) (Fin n) ℂ) (f : Fin n → Fin n → ℂ) (j : Fin n) :
    (Hj R f j).PosSemidef :=
  Matrix.posSemidef_sum _ fun k _ => Matrix.posSemidef_vecMulVec_self_star _

lemma t_im {n : ℕ} {z T : ℂ} (h : 0 ≤ (z * T).im) : 0 ≤ (z * (T / n)).im := by
  rw [← mul_div_assoc, Complex.div_natCast_im]; positivity

lemma Aj_norm {n : ℕ} (hn : 0 < n) {R : Matrix (Fin n) (Fin n) ℂ} (hR : (R * R).PosSemidef) {z : ℂ} (hz : 0 < z.im)
    (f : Fin n → Fin n → ℂ) (j : Fin n) {m : ℝ} (hm : ‖R‖ ≤ m) :
    ‖Aj R z f j‖ ≤ m * z.im⁻¹ * (‖z‖ / z.im) * m := by
  have h1 := (res (Hj_psd R f j) hz).2
  have h2 := (dres hR hz (t_im (n := n) (trace_res_im hn (Hj_psd R f j) hz).2)).2
  have hm0 : 0 ≤ m := (norm_nonneg _).trans hm
  unfold Aj Gj
  refine (Matrix.l2_opNorm_mul _ _).trans ?_
  refine mul_le_mul ?_ hm (norm_nonneg _) (by positivity)
  refine (Matrix.l2_opNorm_mul _ _).trans ?_
  refine mul_le_mul ?_ h2 (norm_nonneg _) (by positivity)
  refine (Matrix.l2_opNorm_mul _ _).trans ?_
  exact mul_le_mul hm h1 (norm_nonneg _) (by positivity)

/-- the exact identity -/
lemma exact_id {n : ℕ} (hn : 0 < n) {P : Matrix (Fin n) (Fin n) ℂ} (hP : P.PosSemidef) {z : ℂ} (hz : 0 < z.im)
    (r : Fin n → Fin n → ℂ) (H : Matrix (Fin n) (Fin n) ℂ) (hH : H = ∑ k, vecMulVec (r k) (star (r k)))
    (hj : Fin n → Matrix (Fin n) (Fin n) ℂ)
    (hhj : ∀ j, hj j = ∑ k ∈ Finset.univ.erase j, vecMulVec (r k) (star (r k))) 
    (G D : Matrix (Fin n) (Fin n) ℂ) (hG : G = (H - z • 1)⁻¹) (hD : D = (1 + (G.trace / n) • P)⁻¹) :
    z * G.trace + D.trace = ∑ j, (1 + star (r j) ⬝ᵥ ((hj j - z • 1)⁻¹ *ᵥ r j))⁻¹ *
      (star (r j) ⬝ᵥ (((hj j - z • 1)⁻¹ * D) *ᵥ r j) - (D * P * G).trace / n) := by
  have hHp : H.PosSemidef := by
    rw [hH]; exact Matrix.posSemidef_sum _ fun k _ => Matrix.posSemidef_vecMulVec_self_star _
  have hjp : ∀ j, (hj j).PosSemidef := by
    intro j; rw [hhj]; exact Matrix.posSemidef_sum _ fun k _ => Matrix.posSemidef_vecMulVec_self_star _
  have hsum : ∀ j, H = hj j + vecMulVec (r j) (star (r j)) := by
    intro j; rw [hH, hhj, Finset.sum_erase_add _ _ (Finset.mem_univ j)]
  have hS := fun j A => (sm (hjp j) hz (r j) H (hsum j) hHp A).1
  rw [← hG] at hS
  have hdG := (res hHp hz).1
  have hdD := (dres hP hz (t_im (n := n) (trace_res_im hn hHp hz).2)).1
  rw [← hG] at hdD
  have e1 : G * H = 1 + z • G := by
    have : G * (H - z • 1) = 1 := by rw [hG]; exact Matrix.nonsing_inv_mul _ hdG
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one] at this
    rw [← this]; abel
  have e1' : H * G = 1 + z • G := by
    have : (H - z • 1) * G = 1 := by rw [hG]; exact Matrix.mul_nonsing_inv _ hdG
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul] at this
    rw [← this]; abel
  have e2 : D + (G.trace / n) • (D * P) = 1 := by
    have : D * (1 + (G.trace / n) • P) = 1 := by rw [hD]; exact Matrix.nonsing_inv_mul _ hdD
    rwa [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul] at this
  have tr : ∀ A : Matrix (Fin n) (Fin n) ℂ, (A * H).trace = ∑ j, star (r j) ⬝ᵥ (A *ᵥ r j) := by
    intro A; rw [hH, Finset.mul_sum, Matrix.trace_sum]
    exact Finset.sum_congr rfl fun j _ => trace_vmv _ _
  have s1 : ∑ j, (1 + star (r j) ⬝ᵥ ((hj j - z • 1)⁻¹ *ᵥ r j))⁻¹ = -(z * G.trace) := by
    have h1 := tr G
    have h2 : ∀ j, star (r j) ⬝ᵥ (G *ᵥ r j) = 1 - (1 + star (r j) ⬝ᵥ ((hj j - z • 1)⁻¹ *ᵥ r j))⁻¹ := by
      intro j
      have h3 := hS j 1
      rw [Matrix.mul_one, Matrix.mul_one] at h3
      have h0 := (one_add_lb hz (res_im (hjp j) hz (r j)).2).1
      rw [h3]; field_simp; ring
    rw [e1, Matrix.trace_add, Matrix.trace_one, Fintype.card_fin, Matrix.trace_smul, smul_eq_mul,
      Finset.sum_congr rfl fun j _ => h2 j, Finset.sum_sub_distrib] at h1
    simp at h1
    linear_combination h1
  have s2 : ∑ j, (1 + star (r j) ⬝ᵥ ((hj j - z • 1)⁻¹ *ᵥ r j))⁻¹ *
      (star (r j) ⬝ᵥ (((hj j - z • 1)⁻¹ * D) *ᵥ r j)) = D.trace + z * (D * G).trace := by
    rw [← Finset.sum_congr rfl fun j _ => hS j D, ← tr, Matrix.mul_assoc, Matrix.trace_mul_comm,
      Matrix.mul_assoc, e1', Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
  have s3 : G.trace = (D * G).trace + G.trace / n * (D * P * G).trace := by
    have := congrArg (fun X => (X * G).trace) e2
    simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul] at this
    exact this.symm
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib, s2, ← Finset.sum_mul, s1]
  linear_combination z * s3

lemma err {n : ℕ} (hn : 0 < n) {R : Matrix (Fin n) (Fin n) ℂ} (hRh : R.IsHermitian) (hP : (R * R).PosSemidef)
    {z : ℂ} (hz : 0 < z.im) {m : ℝ} (hm : ‖R‖ ≤ m) 
    (f : Fin n → Fin n → ℂ) (j : Fin n) (H : Matrix (Fin n) (Fin n) ℂ)
    (hH : H = Hj R f j + vecMulVec (R *ᵥ f j) (star (R *ᵥ f j))) (hHp : H.PosSemidef)
    (G D : Matrix (Fin n) (Fin n) ℂ) (hG : G = (H - z • 1)⁻¹) (hD : D = (1 + (G.trace / n) • (R * R))⁻¹) :
    ‖star (R *ᵥ f j) ⬝ᵥ ((Gj R z f j * D) *ᵥ (R *ᵥ f j)) - (D * (R * R) * G).trace / n‖ ≤
      ‖qq (Aj R z f j) (f j)‖ + ((‖z‖ / z.im) ^ 3 * z.im⁻¹ ^ 3 * m ^ 6 + (‖z‖ / z.im) ^ 2 * z.im⁻¹ ^ 2 * m ^ 4)
        * (nv (f j) ^ 2 + nv (f j) ^ 4) / n := by
  set a := ‖z‖ / z.im with ha
  set b := z.im⁻¹ with hb
  set P := R * R with hPdef
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have ha0 : 0 ≤ a := by positivity
  have hb0 : 0 ≤ b := by positivity
  have hm0 : 0 ≤ m := (norm_nonneg _).trans hm
  have hPn : ‖P‖ ≤ m ^ 2 := by
    rw [hPdef]; refine (Matrix.l2_opNorm_mul _ _).trans ?_
    rw [pow_two]; exact mul_le_mul hm hm (norm_nonneg _) hm0
  set r := R *ᵥ f j with hr
  have hrn : nv r ^ 2 ≤ m ^ 2 * nv (f j) ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (nv_nonneg _) ((nv_mulVec _ _).trans (mul_le_mul_of_nonneg_right hm (nv_nonneg _))) 2
  set E := Gj R z f j with hE
  have hjp := Hj_psd R f j
  set τ := E.trace / n with hτ
  set D' := (1 + τ • P)⁻¹ with hD'
  have hEn : ‖E‖ ≤ b := (res hjp hz).2
  have hGn : ‖G‖ ≤ b := by rw [hG]; exact (res hHp hz).2
  have htE := t_im (n := n) (trace_res_im hn hjp hz).2
  have htG := t_im (n := n) (trace_res_im hn hHp hz).2
  rw [← hG] at htG
  have hDn : ‖D‖ ≤ a := by rw [hD]; exact (dres hP hz htG).2
  have hD'n : ‖D'‖ ≤ a := (dres hP hz htE).2
  have hS := fun A => (sm hjp hz r H hH hHp A).2
  rw [← hG] at hS
  change ∀ A, (A * (E - G)).trace = _ * (star r ⬝ᵥ ((E * A * E) *ᵥ r)) at hS
  have hβ := (one_add_lb hz (res_im hjp hz r).2).2
  have hq : ∀ A : Matrix (Fin n) (Fin n) ℂ, ∀ c, ‖A‖ ≤ c → ‖star r ⬝ᵥ (A *ᵥ r)‖ ≤ c * (m ^ 2 * nv (f j) ^ 2) := by
    intro A c hc
    have hc0 := (norm_nonneg _).trans hc
    refine (quad_le A r r).trans ?_
    rw [mul_assoc, ← pow_two]; gcongr
  have hTr : ∀ A c, ‖A‖ ≤ c → ‖(A * (E - G)).trace‖ ≤ a * ((b * c * b) * (m ^ 2 * nv (f j) ^ 2)) := by
    intro A c hc
    have hc0 := (norm_nonneg _).trans hc
    rw [hS, norm_mul]
    refine mul_le_mul hβ (hq _ _ ?_) (norm_nonneg _) ha0
    refine (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul ?_ hEn (norm_nonneg _) (by positivity))
    exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul hEn hc (norm_nonneg _) hb0)
  have h1n : ‖(1 : Matrix (Fin n) (Fin n) ℂ)‖ ≤ 1 :=
    norm_le_of _ _ zero_le_one fun v => by rw [Matrix.one_mulVec, one_mul]
  have ht : ‖τ - G.trace / n‖ ≤ a * b ^ 2 * m ^ 2 * nv (f j) ^ 2 / n := by
    have h1 := hTr 1 1 h1n
    rw [Matrix.one_mul, Matrix.trace_sub] at h1
    rw [hτ, ← sub_div, norm_div, Complex.norm_natCast]
    refine div_le_div_of_nonneg_right (h1.trans (le_of_eq ?_)) hn'.le
    ring
  have hDD : D - D' = (τ - G.trace / n) • (D' * P * D) := by
    have e1 : D' * (1 + τ • P) = 1 := Matrix.nonsing_inv_mul _ (dres hP hz htE).1
    have e2 : (1 + (G.trace / n) • P) * D = 1 := by rw [hD]; exact Matrix.mul_nonsing_inv _ (dres hP hz htG).1
    calc D - D' = (D' * (1 + τ • P)) * D - D' * ((1 + (G.trace / n) • P) * D) := by rw [e1, e2, Matrix.one_mul, Matrix.mul_one]
      _ = _ := by
        rw [sub_smul]
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
        abel
  have hDDn : ‖D - D'‖ ≤ (a * b ^ 2 * m ^ 2 * nv (f j) ^ 2 / n) * (a * m ^ 2 * a) := by
    rw [hDD, norm_smul]
    refine mul_le_mul ht ?_ (norm_nonneg _) (by positivity)
    refine (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul ?_ hDn (norm_nonneg _) (by positivity))
    exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul hD'n hPn (norm_nonneg _) ha0)
  have hA : star (f j) ⬝ᵥ (Aj R z f j *ᵥ f j) = star r ⬝ᵥ ((E * D') *ᵥ r) := by
    have : Aj R z f j = R * (E * D') * R := by simp only [Aj, Matrix.mul_assoc]; rfl
    rw [this, hr, Matrix.star_mulVec, hRh.eq, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      ← Matrix.mul_assoc]
  have hAt : (Aj R z f j).trace = (D' * P * E).trace := by
    have : Aj R z f j = R * (E * D' * R) := by simp only [Aj, Matrix.mul_assoc]; rfl
    rw [this, Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm]
  have key : star r ⬝ᵥ ((E * D) *ᵥ r) - (D * P * G).trace / n = qq (Aj R z f j) (f j)
      + star r ⬝ᵥ ((E * (D - D')) *ᵥ r) + ((D' * P * (E - G)).trace / n - ((D - D') * (P * G)).trace / n) := by
    unfold qq
    rw [hA, hAt, Matrix.mul_sub E, Matrix.sub_mulVec, dotProduct_sub, Matrix.mul_sub, Matrix.trace_sub,
      Matrix.sub_mul, Matrix.trace_sub, Matrix.mul_assoc D P G, Matrix.mul_assoc D' P G]
    ring
  rw [key]
  have b1 := hq (E * (D - D')) _ ((Matrix.l2_opNorm_mul _ _).trans (mul_le_mul hEn hDDn (norm_nonneg _) hb0))
  have b2 : ‖(D' * P * (E - G)).trace / n‖ ≤ a * ((b * (a * m ^ 2) * b) * (m ^ 2 * nv (f j) ^ 2)) / n := by
    rw [norm_div, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (hTr _ _ ((Matrix.l2_opNorm_mul _ _).trans (mul_le_mul hD'n hPn (norm_nonneg _) ha0))) hn'.le
  have b3 : ‖((D - D') * (P * G)).trace / n‖ ≤ ((a * b ^ 2 * m ^ 2 * nv (f j) ^ 2 / n) * (a * m ^ 2 * a)) * (m ^ 2 * b) := by
    rw [norm_div, Complex.norm_natCast, div_le_iff₀ hn', mul_comm _ (n:ℝ)]
    refine (trace_le _).trans (mul_le_mul_of_nonneg_left ?_ hn'.le)
    refine (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul hDDn ?_ (norm_nonneg _) (by positivity))
    exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul hPn hGn (norm_nonneg _) (by positivity))
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add (norm_add_le _ _) (norm_sub_le _ _)).trans ?_
  have hx : 0 ≤ a ^ 2 * b ^ 2 * m ^ 4 * nv (f j) ^ 4 / n := by positivity
  have hfin : ‖qq (Aj R z f j) (f j)‖ + (a ^ 3 * b ^ 3 * m ^ 6 + a ^ 2 * b ^ 2 * m ^ 4) * (nv (f j) ^ 2 + nv (f j) ^ 4) / n
     = ‖qq (Aj R z f j) (f j)‖ + b * ((a * b ^ 2 * m ^ 2 * nv (f j) ^ 2 / n) * (a * m ^ 2 * a)) * (m ^ 2 * nv (f j) ^ 2)
      + (a * ((b * (a * m ^ 2) * b) * (m ^ 2 * nv (f j) ^ 2)) / n + ((a * b ^ 2 * m ^ 2 * nv (f j) ^ 2 / n) * (a * m ^ 2 * a)) * (m ^ 2 * b))
      + a ^ 2 * b ^ 2 * m ^ 4 * nv (f j) ^ 4 / n := by ring
  rw [hfin]
  linarith

end W
namespace W
open MeasureTheory ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

lemma int_add3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g h : Ω → E} (hf : Integrable f μ) (hg : Integrable g μ)
    (hh : Integrable h μ) : ∫ ω, (f ω + g ω + h ω) ∂μ = ∫ ω, f ω ∂μ + ∫ ω, g ω ∂μ + ∫ ω, h ω ∂μ := by
  rw [← integral_add hf hg]; exact integral_add (hf.add hg) hh

lemma add_sq' {U V : Ω → ℂ} (hU : MemLp U 2 μ) (hV : MemLp V 2 μ) (h : ∫ ω, star (U ω) * V ω ∂μ = 0) :
    ∫ ω, ‖U ω + V ω‖ ^ 2 ∂μ = ∫ ω, ‖U ω‖ ^ 2 ∂μ + ∫ ω, ‖V ω‖ ^ 2 ∂μ := by
  have hI : Integrable (fun ω => star (U ω) * V ω) μ := MemLp.integrable_mul (p := 2) (q := 2) hU.star hV
  have e : ∀ ω, ‖U ω + V ω‖ ^ 2 = ‖U ω‖ ^ 2 + ‖V ω‖ ^ 2 + 2 * (star (U ω) * V ω).re := by
    intro ω
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_add]
    simp
  simp_rw [e]
  have i1 := hU.integrable_norm_pow (two_ne_zero)
  have i2 := hV.integrable_norm_pow (two_ne_zero)
  have i3 : Integrable (fun ω => 2 * (star (U ω) * V ω).re) μ := hI.re.const_mul 2
  have h4 : ∫ ω, (star (U ω) * V ω).re ∂μ = 0 := by
    have := integral_re hI
    simp only [RCLike.re_eq_complex_re] at this
    rw [this, h]; simp
  rw [int_add3 i1 i2 i3, integral_const_mul, h4]; ring

variable [IsProbabilityMeasure μ]

lemma indepZ {ι : Type*} [DecidableEq ι] [Fintype ι] {X : ι → Ω → ℂ} (hI : iIndepFun X μ) (hm : ∀ i, Measurable (X i))
    {c : ι} {s : Finset ι} (hc : c ∉ s) :
    IndepFun (X c) (fun ω i => if i ∈ s then X i ω else 0) μ := by
  have h := hI.indepFun_finset {c} s (by simpa using hc) hm
  have h1 : Measurable (fun y : (({c} : Finset ι) → ℂ) => y ⟨c, by simp⟩) := measurable_pi_apply _
  have h2 : Measurable (fun (y : (s → ℂ)) (i : ι) => if h : i ∈ s then y ⟨i, h⟩ else 0) := by
    refine measurable_pi_lambda _ fun i => ?_
    by_cases h : i ∈ s
    · simp only [h, dite_true]; exact measurable_pi_apply _
    · simp only [h, dite_false]; exact measurable_const
  exact h.comp h1 h2

lemma var_sum {ι : Type*} [DecidableEq ι] [Fintype ι] {X : ι → Ω → ℂ} (hI : iIndepFun X μ) (hm : ∀ i, Measurable (X i))
    (h2 : ∀ i, MemLp (X i) 2 μ) (h0 : ∀ i, ∫ ω, X i ω ∂μ = 0) {v : ℝ} (hv : ∀ i, ∫ ω, ‖X i ω‖ ^ 2 ∂μ = v)
    (c : ι → ℂ) (s : Finset ι) :
    ∫ ω, ‖∑ b ∈ s, c b * X b ω‖ ^ 2 ∂μ = v * ∑ b ∈ s, ‖c b‖ ^ 2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hind := indepZ hI hm ha
    have hL : MemLp (fun ω => ∑ b ∈ s, c b * X b ω) 2 μ := memLp_finsetSum _ fun b _ => (h2 b).const_mul _
    have hV : MemLp (fun ω => c a * X a ω) 2 μ := (h2 a).const_mul _
    simp_rw [Finset.sum_insert ha, add_comm (c a * _)]
    rw [add_sq' hL hV, ih]
    · simp_rw [norm_mul, mul_pow]; rw [integral_const_mul, hv]; ring
    · have hi2 : IndepFun (X a) (fun ω => star (∑ b ∈ s, c b * X b ω) * c a) μ := by
        have hψ : Measurable (fun y : ι → ℂ => star (∑ b ∈ s, c b * y b) * c a) := by fun_prop
        have := hind.comp measurable_id hψ
        have e1 : ∀ ω, ∑ b ∈ s, c b * (if b ∈ s then X b ω else 0) = ∑ b ∈ s, c b * X b ω := fun ω =>
          Finset.sum_congr rfl fun b hb => by rw [if_pos hb]
        have e2 : ((fun y : ι → ℂ => star (∑ b ∈ s, c b * y b) * c a) ∘ fun ω i => if i ∈ s then X i ω else 0)
            = fun ω => star (∑ b ∈ s, c b * X b ω) * c a := by
          ext ω; simp only [Function.comp_apply]; rw [e1]
        rw [e2] at this
        exact this
      have := hi2.integral_mul_eq_mul_integral (h2 a).1 (by fun_prop)
      simp only [Pi.mul_apply, h0, zero_mul] at this
      rw [← this]; congr 1; ext ω; ring

lemma three_sq (a b c : ℂ) : ‖a + b + c‖ ^ 2 ≤ 3 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2) := by
  have h1 : ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ := norm_add₃_le
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖a‖ - ‖c‖), sq_nonneg (‖b‖ - ‖c‖)]

instance h442 : ENNReal.HolderTriple 4 4 2 := ⟨by
  have h : (4:ENNReal) = 2 * 2 := by norm_num
  rw [h, ENNReal.mul_inv (by simp) (by simp), ← mul_add, ENNReal.inv_two_add_inv_two, mul_one]⟩

lemma quad_var {ι : Type*} [DecidableEq ι] [Fintype ι] {X : ι → Ω → ℂ} (hI : iIndepFun X μ) (hm : ∀ i, Measurable (X i))
    (h4 : ∀ i, MemLp (X i) 4 μ) (h0 : ∀ i, ∫ ω, X i ω ∂μ = 0) {v κ : ℝ} (hv : ∀ i, ∫ ω, ‖X i ω‖ ^ 2 ∂μ = v)
    (hκ : ∀ i, ∫ ω, ‖X i ω‖ ^ 4 ∂μ ≤ κ) (hvκ : v ^ 2 ≤ κ) 
    (A : ι → ι → ℂ) (s : Finset ι) :
    MemLp (fun ω => ∑ a ∈ s, ∑ b ∈ s, star (X a ω) * A a b * X b ω - v * ∑ a ∈ s, A a a) 2 μ ∧
    ∫ ω, ‖∑ a ∈ s, ∑ b ∈ s, star (X a ω) * A a b * X b ω - v * ∑ a ∈ s, A a a‖ ^ 2 ∂μ
      ≤ 3 * κ * ∑ a ∈ s, ∑ b ∈ s, ‖A a b‖ ^ 2 := by
  have h2 : ∀ i, MemLp (X i) 2 μ := fun i => (h4 i).mono_exponent (by norm_num)
  induction s using Finset.induction_on with
  | empty => simp
  | insert c s hc ih =>
    obtain ⟨ihm, ihb⟩ := ih
    have hind := indepZ hI hm hc
    set Q : Ω → ℂ := fun ω => ∑ a ∈ s, ∑ b ∈ s, star (X a ω) * A a b * X b ω - v * ∑ a ∈ s, A a a with hQ
    set L : Ω → ℂ := fun ω => ∑ b ∈ s, A c b * X b ω with hL
    set L' : Ω → ℂ := fun ω => ∑ a ∈ s, star (X a ω) * A a c with hL'
    have mL : MemLp L 4 μ := memLp_finsetSum _ fun b _ => (h4 b).const_mul _
    have mL' : MemLp L' 4 μ := memLp_finsetSum _ fun b _ => (h4 b).star.mul_const _
    set V1 : Ω → ℂ := fun ω => A c c * (star (X c ω) * X c ω - v) with hV1
    set V2 : Ω → ℂ := fun ω => star (X c ω) * L ω with hV2
    set V3 : Ω → ℂ := fun ω => X c ω * L' ω with hV3
    have m1 : MemLp V1 2 μ := by
      have : MemLp (fun ω => star (X c ω) * X c ω) 2 μ := (h4 c).mul (h4 c).star
      exact (this.sub (memLp_const _)).const_mul _
    have m2 : MemLp V2 2 μ := mL.mul (h4 c).star
    have m3 : MemLp V3 2 μ := mL'.mul (h4 c)
    have mV : MemLp (fun ω => V1 ω + V2 ω + V3 ω) 2 μ := (m1.add m2).add m3
    have hrec : ∀ ω, ∑ a ∈ insert c s, ∑ b ∈ insert c s, star (X a ω) * A a b * X b ω - v * ∑ a ∈ insert c s, A a a
        = Q ω + (V1 ω + V2 ω + V3 ω) := by
      intro ω
      simp only [Finset.sum_insert hc, Finset.sum_add_distrib, hQ, hV1, hV2, hV3, hL, hL', Finset.mul_sum]
      have e1 : ∑ b ∈ s, star (X c ω) * A c b * X b ω = ∑ b ∈ s, star (X c ω) * (A c b * X b ω) :=
        Finset.sum_congr rfl fun b _ => by ring
      have e2 : ∑ b ∈ s, star (X b ω) * A b c * X c ω = ∑ b ∈ s, X c ω * (star (X b ω) * A b c) :=
        Finset.sum_congr rfl fun b _ => by ring
      rw [e1, e2, ← Finset.mul_sum s (fun x => A x x) (v:ℂ)]
      ring
    simp_rw [hrec]
    refine ⟨ihm.add mV, ?_⟩
    have iQ : ∀ (φ : ℂ → ℂ) (ψ : (ι → ℂ) → ℂ) (Ψ : Ω → ℂ), Measurable φ → Measurable ψ →
        (∀ ω, ψ (fun i => if i ∈ s then X i ω else 0) = Ψ ω) → ∫ ω, φ (X c ω) ∂μ = 0 →
        ∫ ω, φ (X c ω) * Ψ ω ∂μ = 0 := by
      intro φ ψ Ψ hφ hψ he hz
      have h1 := hind.comp hφ hψ
      have h2 : (ψ ∘ fun ω i => if i ∈ s then X i ω else 0) = Ψ := by ext ω; exact he ω
      rw [h2] at h1
      have hΨ : Measurable Ψ := by
        rw [← h2]; refine hψ.comp (measurable_pi_lambda _ fun i => ?_)
        by_cases h : i ∈ s
        · simp only [h, if_true]; exact hm i
        · simp only [h, if_false]; exact measurable_const
      have := h1.integral_mul_eq_mul_integral (hφ.comp (hm c)).aestronglyMeasurable hΨ.aestronglyMeasurable
      simp only [Pi.mul_apply, Function.comp, hz, zero_mul] at this
      exact this
    have sc : ∀ (ω : Ω) (g : ι → ι → ℂ → ℂ → ℂ), ∑ a ∈ s, ∑ b ∈ s, g a b (if a ∈ s then X a ω else 0) (if b ∈ s then X b ω else 0)
        = ∑ a ∈ s, ∑ b ∈ s, g a b (X a ω) (X b ω) := fun ω g =>
      Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => by rw [if_pos ha, if_pos hb]
    have sc1 : ∀ (ω : Ω) (g : ι → ℂ → ℂ), ∑ a ∈ s, g a (if a ∈ s then X a ω else 0)
        = ∑ a ∈ s, g a (X a ω) := fun ω g =>
      Finset.sum_congr rfl fun a ha => by rw [if_pos ha]
    have mQ : Measurable (fun y : ι → ℂ => star (∑ a ∈ s, ∑ b ∈ s, star (y a) * A a b * y b - v * ∑ a ∈ s, A a a)) := by
      fun_prop
    have sq_c : ∀ x : ℂ, star x * x = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
      intro x; rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have n2 : Integrable (fun ω => ‖X c ω‖ ^ 2) μ := (h2 c).integrable_norm_pow two_ne_zero
    have n4 : Integrable (fun ω => ‖X c ω‖ ^ 4) μ := (h4 c).integrable_norm_pow (p := 4) (by norm_num)
    have z1 : ∫ ω, A c c * (star (X c ω) * X c ω - v) ∂μ = 0 := by
      rw [integral_const_mul]
      have : ∫ ω, (star (X c ω) * X c ω - (v:ℂ)) ∂μ = 0 := by
        simp_rw [sq_c]
        rw [integral_sub n2.ofReal (integrable_const _), integral_complex_ofReal, hv]; simp
      rw [this, mul_zero]
    have z2 : ∫ ω, star (X c ω) ∂μ = 0 := by
      have := integral_conj (μ := μ) (f := X c)
      rw [h0 c] at this; simpa using this
    have cross : ∫ ω, star (Q ω) * (V1 ω + V2 ω + V3 ω) ∂μ = 0 := by
      have c1 := iQ (fun x => A c c * (star x * x - v)) _ (fun ω => star (Q ω)) (by fun_prop) mQ
        (fun ω => by simp only [hQ]; rw [sc ω (fun a b x y => star x * A a b * y)]) z1
      have c2 := iQ (fun x => star x) (fun y => star (∑ a ∈ s, ∑ b ∈ s, star (y a) * A a b * y b - v * ∑ a ∈ s, A a a) * ∑ b ∈ s, A c b * y b)
        (fun ω => star (Q ω) * L ω) (by fun_prop) (by fun_prop)
        (fun ω => by simp only [hQ, hL]; rw [sc ω (fun a b x y => star x * A a b * y), sc1 ω (fun b y => A c b * y)]) z2
      have c3 := iQ (fun x => x) (fun y => star (∑ a ∈ s, ∑ b ∈ s, star (y a) * A a b * y b - v * ∑ a ∈ s, A a a) * ∑ b ∈ s, star (y b) * A b c)
        (fun ω => star (Q ω) * L' ω) (by fun_prop) (by fun_prop)
        (fun ω => by simp only [hQ, hL']; rw [sc ω (fun a b x y => star x * A a b * y), sc1 ω (fun b y => star y * A b c)]) (h0 c)
      have j1 : Integrable (fun ω => star (Q ω) * V1 ω) μ := MemLp.integrable_mul (p := 2) (q := 2) ihm.star m1
      have j2 : Integrable (fun ω => star (Q ω) * V2 ω) μ := MemLp.integrable_mul (p := 2) (q := 2) ihm.star m2
      have j3 : Integrable (fun ω => star (Q ω) * V3 ω) μ := MemLp.integrable_mul (p := 2) (q := 2) ihm.star m3
      have : ∀ ω, star (Q ω) * (V1 ω + V2 ω + V3 ω) = star (Q ω) * V1 ω + star (Q ω) * V2 ω + star (Q ω) * V3 ω := fun ω => by ring
      simp_rw [this]
      rw [int_add3 j1 j2 j3]
      have d1 : ∫ ω, star (Q ω) * V1 ω ∂μ = 0 := by rw [← c1]; congr 1; ext ω; simp only [hV1]; ring
      have d2 : ∫ ω, star (Q ω) * V2 ω ∂μ = 0 := by rw [← c2]; congr 1; ext ω; simp only [hV2]; ring
      have d3 : ∫ ω, star (Q ω) * V3 ω ∂μ = 0 := by rw [← c3]; congr 1; ext ω; simp only [hV3]; ring
      rw [d1, d2, d3]; simp
    rw [add_sq' ihm mV cross]
    have k1 : ∫ ω, ‖V1 ω‖ ^ 2 ∂μ ≤ κ * ‖A c c‖ ^ 2 := by
      have e : ∀ ω, ‖V1 ω‖ ^ 2 = ‖A c c‖ ^ 2 * (‖X c ω‖ ^ 4 - 2 * v * ‖X c ω‖ ^ 2 + v ^ 2) := by
        intro ω
        simp only [hV1, norm_mul, mul_pow]
        rw [sq_c, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]; ring
      simp_rw [e]
      have e' : ∀ ω, (‖X c ω‖ ^ 4 - 2 * v * ‖X c ω‖ ^ 2 + v ^ 2) = (‖X c ω‖ ^ 4 + (-(2 * v)) * ‖X c ω‖ ^ 2 + v ^ 2) := fun ω => by ring
      simp_rw [e']
      rw [integral_const_mul, int_add3 n4 (n2.const_mul _) (integrable_const _), integral_const_mul, hv]
      simp only [integral_const, probReal_univ, one_smul]
      rw [mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      nlinarith [hκ c, sq_nonneg v]
    have ind2 : ∀ (ψ : (ι → ℂ) → ℂ) (Ψ : Ω → ℂ), Measurable ψ →
        (∀ ω, ψ (fun i => if i ∈ s then X i ω else 0) = Ψ ω) → 
        ∫ ω, ‖X c ω‖ ^ 2 * ‖Ψ ω‖ ^ 2 ∂μ = v * ∫ ω, ‖Ψ ω‖ ^ 2 ∂μ := by
      intro ψ Ψ hψ he
      have h1 := hind.comp (φ := fun x : ℂ => ‖x‖ ^ 2) (ψ := fun y => ‖ψ y‖ ^ 2) (by fun_prop) (by fun_prop)
      have h2 : ((fun y => ‖ψ y‖ ^ 2) ∘ fun ω i => if i ∈ s then X i ω else 0) = fun ω => ‖Ψ ω‖ ^ 2 := by
        ext ω; simp only [Function.comp]; rw [he ω]
      have hmZ : Measurable (fun ω i => if i ∈ s then X i ω else 0) := by
        refine measurable_pi_lambda _ fun i => ?_
        by_cases h : i ∈ s
        · simp only [h, if_true]; exact hm i
        · simp only [h, if_false]; exact measurable_const
      have h3 : AEStronglyMeasurable (fun ω => ‖Ψ ω‖ ^ 2) μ := by
        rw [← h2]; exact (Measurable.comp (by fun_prop) hmZ).aestronglyMeasurable
      rw [h2] at h1
      have := h1.integral_mul_eq_mul_integral n2.1 h3
      simp only [Pi.mul_apply, Function.comp, hv] at this
      exact this
    have v0 : 0 ≤ v := by rw [← hv c]; positivity
    have k2 : ∫ ω, ‖V2 ω‖ ^ 2 ∂μ ≤ κ * ∑ b ∈ s, ‖A c b‖ ^ 2 := by
      have e : ∀ ω, ‖V2 ω‖ ^ 2 = ‖X c ω‖ ^ 2 * ‖L ω‖ ^ 2 := by intro ω; simp only [hV2, norm_mul, mul_pow, norm_star]
      simp_rw [e]
      rw [ind2 (fun y => ∑ b ∈ s, A c b * y b) L (by fun_prop) (fun ω => sc1 ω (fun b y => A c b * y)),
        var_sum hI hm h2 h0 hv, ← mul_assoc, ← pow_two]
      gcongr
    have k3 : ∫ ω, ‖V3 ω‖ ^ 2 ∂μ ≤ κ * ∑ b ∈ s, ‖A b c‖ ^ 2 := by
      have e : ∀ ω, ‖V3 ω‖ ^ 2 = ‖X c ω‖ ^ 2 * ‖L' ω‖ ^ 2 := by intro ω; simp only [hV3, norm_mul, mul_pow]
      simp_rw [e]
      rw [ind2 (fun y => ∑ b ∈ s, star (y b) * A b c) L' (by fun_prop) (fun ω => sc1 ω (fun b y => star y * A b c))]
      have e2 : ∀ ω, ‖L' ω‖ ^ 2 = ‖∑ b ∈ s, star (A b c) * X b ω‖ ^ 2 := by
        intro ω; rw [← norm_star]; simp only [hL', star_sum, star_mul, star_star]
      simp_rw [e2]
      rw [var_sum hI hm h2 h0 hv, ← mul_assoc, ← pow_two]
      simp_rw [norm_star]
      gcongr
    have i1 := m1.integrable_norm_pow two_ne_zero
    have i2 := m2.integrable_norm_pow two_ne_zero
    have i3 := m3.integrable_norm_pow two_ne_zero
    have k : ∫ ω, ‖V1 ω + V2 ω + V3 ω‖ ^ 2 ∂μ ≤ 3 * (∫ ω, ‖V1 ω‖ ^ 2 ∂μ + ∫ ω, ‖V2 ω‖ ^ 2 ∂μ + ∫ ω, ‖V3 ω‖ ^ 2 ∂μ) := by
      rw [← int_add3 i1 i2 i3, ← integral_const_mul]
      exact integral_mono (mV.integrable_norm_pow two_ne_zero) (((i1.add i2).add i3).const_mul 3) fun ω => three_sq _ _ _
    have fin : ∑ a ∈ insert c s, ∑ b ∈ insert c s, ‖A a b‖ ^ 2 = ‖A c c‖ ^ 2 + ∑ b ∈ s, ‖A c b‖ ^ 2 + (∑ b ∈ s, ‖A b c‖ ^ 2
        + ∑ a ∈ s, ∑ b ∈ s, ‖A a b‖ ^ 2) := by
      simp only [Finset.sum_insert hc, Finset.sum_add_distrib]
    rw [fin]
    linarith

lemma dec {E E' : Type*} [MeasurableSpace E] [MeasurableSpace E'] {X : Ω → E} {Y : Ω → E'} (hX : Measurable X) (hY : Measurable Y)
    (hI : IndepFun X Y μ) (g : E × E' → ℝ) (hg : Measurable g) (h0 : ∀ p, 0 ≤ g p) (c : ℝ)
    (h : ∀ y, Integrable (fun ω => g (X ω, y)) μ ∧ ∫ ω, g (X ω, y) ∂μ ≤ c) :
    Integrable (fun ω => g (X ω, Y ω)) μ ∧ ∫ ω, g (X ω, Y ω) ∂μ ≤ c := by
  have hp := (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable).1 hI
  have hb : ∫⁻ ω, ENNReal.ofReal (g (X ω, Y ω)) ∂μ ≤ ENNReal.ofReal c := by
    have hm : Measurable fun p => ENNReal.ofReal (g p) := hg.ennreal_ofReal
    have e1 : ∫⁻ ω, ENNReal.ofReal (g (X ω, Y ω)) ∂μ = ∫⁻ p, ENNReal.ofReal (g p) ∂(μ.map fun ω => (X ω, Y ω)) :=
      (lintegral_map hm (hX.prodMk hY)).symm
    have := Measure.isProbabilityMeasure_map (μ := μ) hX.aemeasurable
    have := Measure.isProbabilityMeasure_map (μ := μ) hY.aemeasurable
    rw [e1, hp, lintegral_prod_symm _ hm.aemeasurable]
    calc _ ≤ ∫⁻ _, ENNReal.ofReal c ∂(μ.map Y) := by
          refine lintegral_mono fun y => ?_
          have e2 := lintegral_map (μ := μ) (f := fun x => ENNReal.ofReal (g (x, y)))
            (hm.comp (measurable_id.prodMk measurable_const)) hX
          rw [e2]
          rw [← ofReal_integral_eq_lintegral_ofReal (h y).1 (Filter.Eventually.of_forall fun _ => h0 _)]
          exact ENNReal.ofReal_le_ofReal (h y).2
      _ = _ := by simp
  have hmm : Measurable fun ω => g (X ω, Y ω) := hg.comp (hX.prodMk hY)
  have hint : Integrable (fun ω => g (X ω, Y ω)) μ :=
    (lintegral_ofReal_ne_top_iff_integrable hmm.aestronglyMeasurable (Filter.Eventually.of_forall fun _ => h0 _)).1
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hb)
  refine ⟨hint, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun _ => h0 _)] at hb
  by_cases hc : 0 ≤ c
  · exact (ENNReal.ofReal_le_ofReal_iff hc).1 hb
  · push Not at hc
    obtain ⟨ω⟩ : Nonempty Ω := nonempty_of_isProbabilityMeasure μ
    exact absurd ((h (Y ω)).2.trans_lt hc) (not_lt.2 (integral_nonneg fun _ => h0 _))

end W
namespace W
open Matrix
lemma stieltjes_eq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) (w : ℂ)
    (hu : IsUnit (A - w • 1).det) : OMA.S_mo_72039_c2.stieltjes hA w = (1 / (n : ℂ)) * ((A - w • 1)⁻¹).trace := by
  unfold OMA.S_mo_72039_c2.stieltjes
  congr 1
  set U : Matrix (Fin n) (Fin n) ℂ := (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) with hU
  have h1 : star U * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have h2 : U * star U = 1 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have h3 : A = U * diagonal (fun i => (hA.eigenvalues i : ℂ)) * star U := by
    conv_lhs => rw [hA.spectral_theorem, Unitary.conjStarAlgAut_apply]
    rfl
  have h4 : A - w • 1 = U * diagonal (fun i => (hA.eigenvalues i : ℂ) - w) * star U := by
    have : diagonal (fun i => (hA.eigenvalues i : ℂ) - w) = diagonal (fun i => (hA.eigenvalues i : ℂ)) - w • 1 := by
      ext i j; by_cases h : i = j <;> simp [h]
    rw [this, Matrix.mul_sub, Matrix.sub_mul, ← h3]; simp [h2]
  have h5 : ∀ i, (hA.eigenvalues i : ℂ) - w ≠ 0 := by
    have h6 : (A - w • 1).det = ∏ i, ((hA.eigenvalues i : ℂ) - w) := by
      rw [h4, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, h2, Matrix.det_one, one_mul, Matrix.det_diagonal]
    rw [h6] at hu
    intro i
    exact Finset.prod_ne_zero_iff.1 hu.ne_zero i (Finset.mem_univ _)
  have h7 : (A - w • 1)⁻¹ = U * diagonal (fun i => 1 / ((hA.eigenvalues i : ℂ) - w)) * star U := by
    apply Matrix.inv_eq_right_inv
    rw [h4]
    calc _ = U * diagonal (fun i => (hA.eigenvalues i : ℂ) - w) * (star U * U) * diagonal (fun i => 1 / ((hA.eigenvalues i : ℂ) - w)) * star U := by
            noncomm_ring
      _ = 1 := by
            rw [h1, Matrix.mul_one, Matrix.mul_assoc U, Matrix.diagonal_mul_diagonal]
            have : (fun i => ((hA.eigenvalues i : ℂ) - w) * (1 / ((hA.eigenvalues i : ℂ) - w))) = fun _ => 1 := by
              ext i; exact mul_one_div_cancel (h5 i)
            rw [this, Matrix.diagonal_one, Matrix.mul_one, h2]
  rw [h7, Matrix.trace_mul_comm, ← Matrix.mul_assoc, h1, Matrix.one_mul, Matrix.trace_diagonal]
end W
namespace W
open MeasureTheory ProbabilityTheory OMA.S_mo_72039_c2

lemma norm_diag_le {n : ℕ} (d : Fin n → ℂ) (c : ℝ) (hc : 0 ≤ c) (h : ∀ i, ‖d i‖ ≤ c) : ‖diagonal d‖ ≤ c := by
  rw [Matrix.l2_opNorm_diagonal]; exact (pi_norm_le_iff_of_nonneg hc).2 h

lemma sqrt_ex {n : ℕ} {P : Matrix (Fin n) (Fin n) ℂ} (hP : P.PosSemidef) {M : ℝ}
    (hM : ∀ i, hP.isHermitian.eigenvalues i ≤ M) :
    ∃ R : Matrix (Fin n) (Fin n) ℂ, R.IsHermitian ∧ R * R = P ∧ ‖R‖ ≤ √(max M 0) := by
  set hA := hP.isHermitian
  set U : Matrix (Fin n) (Fin n) ℂ := (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) with hU
  have h1 : star U * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have h3 : P = U * diagonal (fun i => (hA.eigenvalues i : ℂ)) * star U := by
    conv_lhs => rw [hA.spectral_theorem, Unitary.conjStarAlgAut_apply]
    rfl
  have h1n : ‖(1 : Matrix (Fin n) (Fin n) ℂ)‖ ≤ 1 :=
    norm_le_of _ _ zero_le_one fun v => by rw [Matrix.one_mulVec, one_mul]
  have hUn : ‖U‖ ≤ 1 := by
    have h := Matrix.l2_opNorm_conjTranspose_mul_self U
    rw [← Matrix.star_eq_conjTranspose, h1] at h
    nlinarith [norm_nonneg U]
  have hUn' : ‖star U‖ ≤ 1 := by rwa [Matrix.star_eq_conjTranspose, Matrix.l2_opNorm_conjTranspose]
  set d : Fin n → ℂ := fun i => ((√(hA.eigenvalues i) : ℝ) : ℂ) with hd
  refine ⟨U * diagonal d * star U, ?_, ?_, ?_⟩
  · have hdd : (diagonal d)ᴴ = diagonal d := by
      rw [Matrix.diagonal_conjTranspose]; congr 1; ext i; simp [hd]
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hdd, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  · calc _ = U * diagonal d * (star U * U) * diagonal d * star U := by noncomm_ring
      _ = U * (diagonal d * diagonal d) * star U := by rw [h1, Matrix.mul_one, Matrix.mul_assoc U]
      _ = _ := by
        conv_rhs => rw [h3]
        rw [Matrix.diagonal_mul_diagonal]
        congr 3; ext i
        simp only [hd]; rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hP.eigenvalues_nonneg i)]
  · have hdn : ‖diagonal d‖ ≤ √(max M 0) := by
      refine norm_diag_le _ _ (Real.sqrt_nonneg _) fun i => ?_
      simp only [hd, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_sqrt ((hM i).trans (le_max_left _ _))
    calc _ ≤ ‖U‖ * ‖diagonal d‖ * ‖star U‖ :=
          (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
      _ ≤ 1 * √(max M 0) * 1 := by gcongr
      _ = _ := by ring

lemma mul_self_decomp {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ) :
    B * Bᴴ = ∑ k, vecMulVec (fun i => B i k) (star fun i => B i k) := by
  ext i j
  simp [Matrix.mul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply]

noncomputable def C0 (z : ℂ) (m : ℝ) : ℝ :=
  (‖z‖ / z.im) ^ 3 * z.im⁻¹ ^ 3 * m ^ 6 + (‖z‖ / z.im) ^ 2 * z.im⁻¹ ^ 2 * m ^ 4

noncomputable def BB {n : ℕ} (R : Matrix (Fin n) (Fin n) ℂ) (z : ℂ) (m : ℝ) (f : Fin n → Fin n → ℂ) (j : Fin n) : ℝ :=
  1 + n * ‖qq (Aj R z f j) (f j)‖ ^ 2 + C0 z m * (1 + 2 * nv (f j) ^ 4)

lemma pw {n : ℕ} (hn : 0 < n) {P R : Matrix (Fin n) (Fin n) ℂ} (hP : P.PosSemidef) (hRh : R.IsHermitian)
    (hRR : R * R = P) {z : ℂ} (hz : 0 < z.im) {m : ℝ} (hm : ‖R‖ ≤ m) (F : Matrix (Fin n) (Fin n) ℂ)
    (hF : (Fᴴ * P * F).IsHermitian) :
    ‖stieltjes hF z ^ 2 + 1 / z * stieltjes hP.isHermitian (-1 / stieltjes hF z)‖ ≤
      (z.im⁻¹ / ‖z‖ * (‖z‖ / z.im)) * (1 / √n) * ((1 / n) * ∑ j, BB R z m (fun j i => F i j) j) := by
  have hz00 : z ≠ 0 := by rintro rfl; simp at hz
  have hz0 : 0 < ‖z‖ := norm_pos_iff.2 hz00
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hnC : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hPs := hP
  rw [← hRR] at hPs
  set f : Fin n → Fin n → ℂ := fun j i => F i j with hf
  set H := R * F * (R * F)ᴴ with hH
  have hHp : H.PosSemidef := Matrix.posSemidef_self_mul_conjTranspose _
  have hHd : H = ∑ k, vecMulVec (R *ᵥ f k) (star (R *ᵥ f k)) := by rw [hH, mul_self_decomp]; rfl
  have hHj : ∀ j, H = Hj R f j + vecMulVec (R *ᵥ f j) (star (R *ᵥ f j)) := by
    intro j; rw [hHd, Hj, Finset.sum_erase_add _ _ (Finset.mem_univ j)]
  set G := (H - z • 1)⁻¹ with hG
  have hFp : (Fᴴ * P * F).PosSemidef := hP.conjTranspose_mul_mul_same F
  have ht : stieltjes hF z = G.trace / n := by
    rw [stieltjes_eq hF z (res hFp hz).1]
    have e1 : Fᴴ * P * F = (R * F)ᴴ * (R * F) := by
      rw [Matrix.conjTranspose_mul, hRh.eq, ← hRR]; simp only [Matrix.mul_assoc]
    rw [e1, trace_swap _ _ hz00 (res hHp hz).1]; ring
  rw [ht]
  set t := G.trace / n with htdef
  have hT := trace_res_im hn hHp hz
  rw [← hG] at hT
  have ht0 : t ≠ 0 := div_ne_zero hT.1 hnC
  have hti := t_im (n := n) hT.2
  set D := (1 + t • (R * R))⁻¹ with hD
  have hDd := (dres hPs hz hti).1
  have hSP : stieltjes hP.isHermitian (-1 / t) = t * (D.trace / n) := by
    have e1 : P - (-1 / t) • (1 : Matrix (Fin n) (Fin n) ℂ) = t⁻¹ • (1 + t • (R * R)) := by
      rw [smul_add, smul_smul, inv_mul_cancel₀ ht0, one_smul, hRR, neg_div, neg_smul, sub_neg_eq_add, one_div, add_comm]
    have e2 : IsUnit (P - (-1 / t) • (1 : Matrix (Fin n) (Fin n) ℂ)).det := by
      rw [e1, Matrix.det_smul]
      exact ((isUnit_iff_ne_zero.2 (inv_ne_zero ht0)).pow _).mul hDd
    have e3 : (P - (-1 / t) • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹ = t • D := by
      apply Matrix.inv_eq_right_inv
      rw [e1, Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ ht0, one_smul, hD, Matrix.mul_nonsing_inv _ hDd]
    rw [stieltjes_eq _ _ e2, e3, Matrix.trace_smul, smul_eq_mul]; ring
  rw [hSP]
  have e : t ^ 2 + 1 / z * (t * (D.trace / n)) = (t / z) * ((z * G.trace + D.trace) / n) := by
    rw [htdef]; field_simp
  have hid := exact_id hn hPs hz (fun k => R *ᵥ f k) H hHd (Hj R f) (fun j => rfl) G D hG rfl
  have htn : ‖t‖ ≤ z.im⁻¹ := by
    rw [htdef, norm_div, Complex.norm_natCast, div_le_iff₀ hn', mul_comm]
    exact (trace_le G).trans (mul_le_mul_of_nonneg_left (res hHp hz).2 hn'.le)
  have hs : (1:ℝ) ≤ √n := by rw [Real.one_le_sqrt]; exact_mod_cast hn
  have hs2 : √(n:ℝ) ^ 2 = n := Real.sq_sqrt hn'.le
  have hm0 : 0 ≤ m := (norm_nonneg _).trans hm
  have hC0 : 0 ≤ C0 z m := by unfold C0; positivity
  have hj : ∀ j, ‖(1 + star (R *ᵥ f j) ⬝ᵥ ((Hj R f j - z • 1)⁻¹ *ᵥ (R *ᵥ f j)))⁻¹ *
      (star (R *ᵥ f j) ⬝ᵥ (((Hj R f j - z • 1)⁻¹ * D) *ᵥ (R *ᵥ f j)) - (D * (R * R) * G).trace / n)‖ ≤
      (‖z‖ / z.im) * ((1 / √n) * BB R z m f j) := by
    intro j
    rw [norm_mul]
    refine mul_le_mul (one_add_lb hz (res_im (Hj_psd R f j) hz _).2).2 ?_ (norm_nonneg _) (by positivity)
    refine (err hn hRh hPs hz hm f j H (hHj j) hHp G D hG rfl).trans ?_
    unfold BB
    change _ + C0 z m * _ / _ ≤ _
    set x := ‖qq (Aj R z f j) (f j)‖ with hx
    set y := nv (f j) with hy
    have hy0 : 0 ≤ y := nv_nonneg _
    have a1 : x ≤ 1 / √n * (1 + n * x ^ 2) := by
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
      have h9 : (n:ℝ) * x ^ 2 = (x * √n) ^ 2 := by rw [mul_pow, hs2]; ring
      rw [h9]
      nlinarith [sq_nonneg (x * √n - 1), sq_nonneg (x * √n)]
    have a2 : C0 z m * (y ^ 2 + y ^ 4) / n ≤ 1 / √n * (C0 z m * (1 + 2 * y ^ 4)) := by
      rw [div_mul_eq_mul_div, one_mul]
      refine div_le_div₀ (by positivity) ?_ (by positivity) ?_
      · refine mul_le_mul_of_nonneg_left ?_ hC0
        nlinarith [sq_nonneg (y ^ 2 - 1), sq_nonneg (y ^ 2)]
      · nlinarith [hs2, hs]
    calc _ ≤ 1 / √n * (1 + n * x ^ 2) + 1 / √n * (C0 z m * (1 + 2 * y ^ 4)) := add_le_add a1 a2
      _ = _ := by ring
  rw [e, norm_mul, norm_div t z, norm_div (z * G.trace + D.trace) (n:ℂ), Complex.norm_natCast, hid]
  calc _ ≤ z.im⁻¹ / ‖z‖ * ((∑ j, (‖z‖ / z.im) * ((1 / √n) * BB R z m f j)) / n) := by
        refine mul_le_mul (div_le_div_of_nonneg_right htn (norm_nonneg _)) (div_le_div_of_nonneg_right ?_ hn'.le)
          (by positivity) (by positivity)
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hj j)
    _ = _ := by rw [← Finset.mul_sum, ← Finset.mul_sum]; ring

lemma cont_inv {n : ℕ} {E : Type*} [TopologicalSpace E] {M : E → Matrix (Fin n) (Fin n) ℂ} (hM : Continuous M)
    (h : ∀ y, IsUnit (M y).det) : Continuous fun y => (M y)⁻¹ := by
  simp_rw [Matrix.inv_def, Ring.inverse_eq_inv']
  exact (hM.matrix_det.inv₀ fun y => (h y).ne_zero).smul hM.matrix_adjugate

lemma cont_Aj {n : ℕ} (hn : 0 < n) {R : Matrix (Fin n) (Fin n) ℂ} (hR : (R * R).PosSemidef) {z : ℂ} (hz : 0 < z.im) (j : Fin n) :
    Continuous fun f : Fin n → Fin n → ℂ => Aj R z f j := by
  have h1 : Continuous fun f : Fin n → Fin n → ℂ => Hj R f j := by
    unfold Hj
    refine continuous_finsetSum _ fun k _ => ?_
    have : Continuous fun f : Fin n → Fin n → ℂ => R *ᵥ f k := Continuous.matrix_mulVec continuous_const (continuous_apply k)
    exact this.matrix_vecMulVec this.star
  have h2 : Continuous fun f : Fin n → Fin n → ℂ => Gj R z f j :=
    cont_inv (h1.sub continuous_const) fun f => (res (Hj_psd R f j) hz).1
  have h3 : Continuous fun f : Fin n → Fin n → ℂ => (1 + ((Gj R z f j).trace / n) • (R * R))⁻¹ := by
    refine cont_inv ?_ fun f => (dres hR hz (t_im (n := n) (trace_res_im hn (Hj_psd R f j) hz).2)).1
    exact continuous_const.add (((h2.matrix_trace).div_const _).smul continuous_const)
  exact ((continuous_const.matrix_mul h2).matrix_mul h3).matrix_mul continuous_const

lemma qq_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → ℂ) :
    qq A x = ∑ a, ∑ b, star (x a) * A a b * x b - ((1 / n : ℝ) : ℂ) * ∑ a, A a a := by
  unfold qq
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Pi.star_apply, Matrix.trace, Matrix.diag_apply, mul_assoc]
  push_cast
  rw [← Finset.mul_sum]; ring

lemma nv4 {n : ℕ} (x : Fin n → ℂ) : nv x ^ 4 ≤ n * ∑ i, ‖x i‖ ^ 4 := by
  have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => ‖x i‖ ^ 2)
  rw [← nv_sq] at h
  simp only [Finset.card_univ, Fintype.card_fin, ← pow_mul] at h
  exact h

lemma expect {n : ℕ} (hn : 0 < n) {R : Matrix (Fin n) (Fin n) ℂ} (hR : (R * R).PosSemidef) {z : ℂ} (hz : 0 < z.im)
    {m : ℝ} (hm : ‖R‖ ≤ m) {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {K : ℝ}
    {F : Ω → Matrix (Fin n) (Fin n) ℂ} (hF : GaussianLike μ K F) (j : Fin n) :
    Integrable (fun ω => BB R z m (fun j i => F ω i j) j) μ ∧
    ∫ ω, BB R z m (fun j i => F ω i j) j ∂μ ≤
      1 + 3 * (K + 1) * (m * z.im⁻¹ * (‖z‖ / z.im) * m) ^ 2 + C0 z m * (1 + 2 * K) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hm0 : 0 ≤ m := (norm_nonneg _).trans hm
  have hC0 : 0 ≤ C0 z m := by unfold C0; positivity
  set α := m * z.im⁻¹ * (‖z‖ / z.im) * m with hα
  have hK : 0 ≤ K := by
    have h1 := hF.fourth j j
    have h2 : 0 ≤ ∫ ω, ‖F ω j j‖ ^ 4 ∂μ := by positivity
    have h3 := h2.trans h1
    by_contra hc
    push Not at hc
    have : K / (n:ℝ) ^ 2 < 0 := div_neg_of_neg_of_pos hc (by positivity)
    linarith
  set X : Ω → (Fin n → ℂ) := fun ω i => F ω i j with hX
  set Y : Ω → (Fin n → Fin n → ℂ) := fun ω k i => if k = j then 0 else F ω i k with hY
  have mX : Measurable X := measurable_pi_lambda _ fun i => hF.measurable i j
  have mY : Measurable Y := by
    refine measurable_pi_lambda _ fun k => measurable_pi_lambda _ fun i => ?_
    by_cases h : k = j
    · simp only [hY, h, if_true]; exact measurable_const
    · simp only [hY, h, if_false]; exact hF.measurable i k
  have hXY : IndepFun X Y μ := by
    have h := hF.indep.indepFun_finset (Finset.univ.filter fun p => p.2 = j) (Finset.univ.filter fun p => ¬ p.2 = j)
      (Finset.disjoint_filter_filter_not _ _ _) (fun p => hF.measurable p.1 p.2)
    have h1 : Measurable (fun (y : ((Finset.univ.filter fun p : Fin n × Fin n => p.2 = j) → ℂ)) (i : Fin n) => y ⟨(i, j), by simp⟩) :=
      measurable_pi_lambda _ fun i => measurable_pi_apply _
    have h2 : Measurable (fun (y : ((Finset.univ.filter fun p : Fin n × Fin n => ¬ p.2 = j) → ℂ)) (k i : Fin n) =>
        if h : k = j then (0:ℂ) else y ⟨(i, k), by simp [h]⟩) := by
      refine measurable_pi_lambda _ fun k => measurable_pi_lambda _ fun i => ?_
      by_cases h : k = j
      · simp only [h, dite_true]; exact measurable_const
      · simp only [h, dite_false]; exact measurable_pi_apply _
    have h3 := h.comp h1 h2
    have e2 : ((fun (y : ((Finset.univ.filter fun p : Fin n × Fin n => ¬ p.2 = j) → ℂ)) (k i : Fin n) =>
        if h : k = j then (0:ℂ) else y ⟨(i, k), by simp [h]⟩) ∘ fun ω (p : (Finset.univ.filter fun p : Fin n × Fin n => ¬ p.2 = j)) => F ω p.1.1 p.1.2) = Y := by
      ext ω k i
      simp only [Function.comp_apply, hY]
      by_cases h : k = j <;> simp [h]
    rw [e2] at h3
    exact h3
  have hAY : ∀ ω, Aj R z (Y ω) j = Aj R z (fun j i => F ω i j) j := by
    intro ω
    have : Hj R (Y ω) j = Hj R (fun j i => F ω i j) j := by
      unfold Hj
      refine Finset.sum_congr rfl fun k hk => ?_
      have : Y ω k = fun i => F ω i k := by ext i; simp [hY, Finset.ne_of_mem_erase hk]
      rw [this]
    unfold Aj Gj
    rw [this]
  have hIc : iIndepFun (fun i ω => F ω i j) μ :=
    hF.indep.precomp (g := fun i : Fin n => (i, j)) fun a b h => (Prod.ext_iff.1 h).1
  have hq := dec mX mY hXY (fun p => ‖qq (Aj R z p.2 j) p.1‖ ^ 2) (by
      have hc := (cont_Aj hn hR hz j).comp (continuous_snd (X := Fin n → ℂ) (Y := Fin n → Fin n → ℂ))
      have : Continuous fun p : (Fin n → ℂ) × (Fin n → Fin n → ℂ) => qq (Aj R z p.2 j) p.1 :=
        ((continuous_fst.star).dotProduct (hc.matrix_mulVec continuous_fst)).sub (hc.matrix_trace.div_const _)
      exact (this.norm.pow 2).measurable) (fun p => by positivity) (3 * (K + 1) * α ^ 2 / n) (by
      intro y
      have h := quad_var hIc (fun i => hF.measurable i j) (fun i => hF.memLp i j) (fun i => hF.mean i j) (v := 1 / n)
        (κ := (K + 1) / n ^ 2) (fun i => hF.variance i j)
        (fun i => (hF.fourth i j).trans (by gcongr; linarith)) (by rw [div_pow, one_pow]; gcongr; linarith)
        (Aj R z y j) Finset.univ
      have h' : MemLp (fun ω => qq (Aj R z y j) (X ω)) 2 μ ∧ ∫ ω, ‖qq (Aj R z y j) (X ω)‖ ^ 2 ∂μ ≤
          3 * ((K + 1) / n ^ 2) * ∑ a, ∑ b, ‖Aj R z y j a b‖ ^ 2 := by
        simp_rw [qq_eq]; exact h
      refine ⟨h'.1.integrable_norm_pow two_ne_zero, h'.2.trans ?_⟩
      have h5 := (frob_le (Aj R z y j)).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (Aj_norm hn hR hz y j hm) 2) hn'.le)
      calc _ ≤ 3 * ((K + 1) / n ^ 2) * (n * α ^ 2) := by gcongr
        _ = _ := by field_simp)
  simp only [hAY] at hq
  have i4 : ∀ i, Integrable (fun ω => ‖F ω i j‖ ^ 4) μ := fun i => (hF.memLp i j).integrable_norm_pow (p := 4) (by norm_num)
  have hN : Integrable (fun ω => nv (X ω) ^ 4) μ ∧ ∫ ω, nv (X ω) ^ 4 ∂μ ≤ K := by
    have i5 : Integrable (fun ω => (n:ℝ) * ∑ i, ‖F ω i j‖ ^ 4) μ := (integrable_finsetSum _ fun i _ => i4 i).const_mul _
    have i6 : Integrable (fun ω => nv (X ω) ^ 4) μ := by
      refine i5.mono' ?_ (Filter.Eventually.of_forall fun ω => ?_)
      · have : Continuous fun x : Fin n → ℂ => nv x ^ 4 := by unfold nv; fun_prop
        exact (this.measurable.comp mX).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (by have := nv_nonneg (X ω); positivity)]; exact nv4 _
    refine ⟨i6, (integral_mono i6 i5 fun ω => nv4 _).trans ?_⟩
    rw [integral_const_mul, integral_finsetSum _ fun i _ => i4 i]
    calc _ ≤ (n:ℝ) * ∑ i : Fin n, K / n ^ 2 := by gcongr with i; exact hF.fourth i j
      _ = K := by simp; field_simp
  have j1 : Integrable (fun _ : Ω => (1:ℝ)) μ := integrable_const _
  have j2 := hq.1.const_mul (n:ℝ)
  have j3 : Integrable (fun ω => C0 z m * (1 + 2 * nv (X ω) ^ 4)) μ := (j1.add (hN.1.const_mul 2)).const_mul _
  refine ⟨(j1.add j2).add j3, ?_⟩
  have e := int_add3 j1 j2 j3
  have e3 : ∫ ω, (1 + 2 * nv (X ω) ^ 4) ∂μ = 1 + 2 * ∫ ω, nv (X ω) ^ 4 ∂μ := by
    rw [integral_add j1 (hN.1.const_mul 2), integral_const_mul]; simp
  unfold BB
  refine e.le.trans ?_
  rw [integral_const_mul, integral_const_mul, e3]
  simp only [integral_const, probReal_univ, one_smul]
  have h6 : (n:ℝ) * ∫ ω, ‖qq (Aj R z (fun j i => F ω i j) j) (X ω)‖ ^ 2 ∂μ ≤ 3 * (K + 1) * α ^ 2 := by
    calc _ ≤ (n:ℝ) * (3 * (K + 1) * α ^ 2 / n) := by gcongr; exact hq.2
      _ = _ := by field_simp
  have h7 := hN.2
  gcongr

theorem bound (z : ℂ) (hz : 0 < z.im) (K M : ℝ) :
    ∃ C : ℝ, ∀ (n : ℕ), 0 < n → ∀ (P : Matrix (Fin n) (Fin n) ℂ) (hP : P.PosSemidef),
      (∀ i, hP.isHermitian.eigenvalues i ≤ M) →
      ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (F : Ω → Matrix (Fin n) (Fin n) ℂ), GaussianLike μ K F →
        ∫⁻ ω, ‖stieltjes (isHermitian_conjTranspose_mul_mul (F ω) hP.isHermitian) z ^ 2
            + 1 / z * stieltjes hP.isHermitian
              (-1 / stieltjes (isHermitian_conjTranspose_mul_mul (F ω) hP.isHermitian) z)‖ₑ ∂μ
          ≤ ENNReal.ofReal (C / √n) := by
  set m := √(max M 0) with hm
  refine ⟨(z.im⁻¹ / ‖z‖ * (‖z‖ / z.im)) * (1 + 3 * (K + 1) * (m * z.im⁻¹ * (‖z‖ / z.im) * m) ^ 2 + C0 z m * (1 + 2 * K)), ?_⟩
  intro n hn P hP hM Ω _ μ _ F hF
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  obtain ⟨R, hRh, hRR, hRn⟩ := sqrt_ex hP hM
  have hPs := hP
  rw [← hRR] at hPs
  have hE := fun j => expect hn hPs hz hRn hF j
  have hi : Integrable (fun ω => (z.im⁻¹ / ‖z‖ * (‖z‖ / z.im)) * (1 / √n) * ((1 / n) * ∑ j, BB R z m (fun j i => F ω i j) j)) μ :=
    ((integrable_finsetSum _ fun j _ => (hE j).1).const_mul _).const_mul _
  have hpw := fun ω => pw hn hP hRh hRR hz hRn (F ω) (isHermitian_conjTranspose_mul_mul (F ω) hP.isHermitian)
  calc _ ≤ ∫⁻ ω, ENNReal.ofReal ((z.im⁻¹ / ‖z‖ * (‖z‖ / z.im)) * (1 / √n) * ((1 / n) * ∑ j, BB R z m (fun j i => F ω i j) j)) ∂μ := by
        refine lintegral_mono fun ω => ?_
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (hpw ω)
    _ = ENNReal.ofReal (∫ ω, (z.im⁻¹ / ‖z‖ * (‖z‖ / z.im)) * (1 / √n) * ((1 / n) * ∑ j, BB R z m (fun j i => F ω i j) j) ∂μ) :=
        (ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun ω => (norm_nonneg _).trans (hpw ω))).symm
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [integral_const_mul, integral_const_mul, integral_finsetSum _ fun j _ => (hE j).1]
        set c := 1 + 3 * (K + 1) * (m * z.im⁻¹ * (‖z‖ / z.im) * m) ^ 2 + C0 z m * (1 + 2 * K)
        calc _ ≤ (z.im⁻¹ / ‖z‖ * (‖z‖ / z.im)) * (1 / √n) * ((1 / n) * ∑ j : Fin n, c) := by
              gcongr with j; exact (hE j).2
          _ = _ := by simp; field_simp

end W

theorem OMA.solution : type_of% @OMA.S_mo_72039_c2.main := by
  intro z hz K M
  exact W.bound z hz K M
