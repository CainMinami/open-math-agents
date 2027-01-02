import OMAStatements.S_mo_445819_c2
import Mathlib

namespace VeroneseProof
open OMA.S_mo_445819_c2 Metric

/-- The rank one matrix `a bᵀ`. -/
noncomputable def T {m : ℕ} (a b : E m) : Mat m := WithLp.toLp 2 fun p => a p.1 * b p.2

/-- The identity matrix. -/
noncomputable def J (m : ℕ) : Mat m := WithLp.toLp 2 fun p => if p.1 = p.2 then 1 else 0

lemma inner_E {m : ℕ} (a b : E m) : inner ℝ a b = ∑ i, a i * b i := by
  simp [PiLp.inner_apply, mul_comm]

lemma inner_TT {m : ℕ} (a b c d : E m) : inner ℝ (T a b) (T c d) = inner ℝ a c * inner ℝ b d := by
  rw [inner_E, inner_E, Finset.sum_mul_sum, PiLp.inner_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [T]; ring

lemma inner_TJ {m : ℕ} (a b : E m) : inner ℝ (T a b) (J m) = inner ℝ a b := by
  rw [inner_E, PiLp.inner_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [T, J]

lemma inner_JT {m : ℕ} (a b : E m) : inner ℝ (J m) (T a b) = inner ℝ a b := by
  rw [real_inner_comm, inner_TJ]

lemma inner_JJ (m : ℕ) : inner ℝ (J m) (J m) = (m : ℝ) := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  simp [J]

lemma T_add_left {m : ℕ} (a b c : E m) : T (a + b) c = T a c + T b c := by
  ext p; simp [T, add_mul]
lemma T_add_right {m : ℕ} (a b c : E m) : T a (b + c) = T a b + T a c := by
  ext p; simp [T, mul_add]
lemma T_smul_left {m : ℕ} (r : ℝ) (a b : E m) : T (r • a) b = r • T a b := by
  ext p; simp [T, mul_assoc]
lemma T_smul_right {m : ℕ} (r : ℝ) (a b : E m) : T a (r • b) = r • T a b := by
  ext p; simp [T, mul_left_comm]

/-- The scaling constant. -/
noncomputable def co (n : ℕ) : ℝ := Real.sqrt ((n + 1) / n)

lemma ver_eq (n : ℕ) (x : E (n + 1)) :
    veronese n x = co n • (T x x - (1 / (n + 1 : ℝ)) • J (n + 1)) := by
  ext p
  by_cases h : p.1 = p.2 <;> simp [veronese, T, J, co, h]

lemma co_sq {n : ℕ} (hn : 1 ≤ n) : co n * co n = (n + 1) / n := by
  unfold co; exact Real.mul_self_sqrt (by positivity)

lemma co_pos {n : ℕ} (hn : 1 ≤ n) : 0 < co n := by
  have : (0 : ℝ) < n := by exact_mod_cast hn
  unfold co; positivity

lemma ver_smooth (n : ℕ) : ContDiff ℝ ⊤ (veronese n) := by
  rw [contDiff_euclidean]
  intro p
  unfold veronese
  simp only
  fun_prop

lemma ver_fderiv (n : ℕ) (x w : E (n + 1)) :
    fderiv ℝ (veronese n) x w = co n • (T x w + T w x) := by
  have hd : DifferentiableAt ℝ (veronese n) x := (ver_smooth n).differentiable (by simp) x
  rw [← hd.lineDeriv_eq_fderiv]
  have h : HasDerivAt (fun t : ℝ => veronese n x + (t • (co n • (T x w + T w x)) + (t * t) • (co n • T w w)))
      (0 + ((1 : ℝ) • (co n • (T x w + T w x)) + ((1 : ℝ) * 0 + 0 * 1) • (co n • T w w))) 0 :=
    (hasDerivAt_const _ _).add (((hasDerivAt_id (0 : ℝ)).smul_const _).add
      (((hasDerivAt_id (0 : ℝ)).mul (hasDerivAt_id (0 : ℝ))).smul_const _))
  have he : (fun t : ℝ => veronese n (x + t • w)) =
      fun t : ℝ => veronese n x + (t • (co n • (T x w + T w x)) + (t * t) • (co n • T w w)) := by
    funext t
    simp only [ver_eq, T_add_left, T_add_right, T_smul_left, T_smul_right]
    module
  unfold lineDeriv
  rw [he, h.deriv]
  module

/-- The image of a great circle is a round circle `a + cos 2t p + sin 2t q`. -/
lemma gamma_eq (n : ℕ) (x v : E (n + 1)) :
    γ (veronese n) x v = fun t => (co n • ((1 / 2 : ℝ) • (T x x + T v v) - (1 / (n + 1 : ℝ)) • J (n + 1))) +
      (Real.cos (2 * t) • ((co n / 2) • (T x x - T v v)) + Real.sin (2 * t) • ((co n / 2) • (T x v + T v x))) := by
  funext t
  have h1 : Real.cos t * Real.cos t = 1 / 2 + Real.cos (2 * t) / 2 := by
    rw [Real.cos_two_mul]; ring
  have h2 : Real.sin t * Real.sin t = 1 / 2 - Real.cos (2 * t) / 2 := by
    rw [Real.cos_two_mul]; nlinarith [Real.sin_sq_add_cos_sq t]
  have h3 : Real.sin (2 * t) = 2 * (Real.sin t * Real.cos t) := by rw [Real.sin_two_mul]; ring
  have key : T (Real.cos t • x + Real.sin t • v) (Real.cos t • x + Real.sin t • v) =
      (Real.cos t * Real.cos t) • T x x + (Real.sin t * Real.sin t) • T v v
        + (Real.sin t * Real.cos t) • (T x v + T v x) := by
    simp only [T_add_left, T_add_right, T_smul_left, T_smul_right]
    module
  simp only [γ]
  rw [ver_eq, key, h1, h2, h3]
  module

lemma circle_deriv {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (a p q : F) :
    deriv (fun t : ℝ => a + (Real.cos (2 * t) • p + Real.sin (2 * t) • q)) =
      fun t => 0 + (Real.cos (2 * t) • ((2 : ℝ) • q) + Real.sin (2 * t) • ((-2 : ℝ) • p)) := by
  funext t
  have h2 : HasDerivAt (fun t : ℝ => 2 * t) 2 t := by simpa using (hasDerivAt_id t).const_mul 2
  have := (hasDerivAt_const t a).add ((h2.cos.smul_const p).add (h2.sin.smul_const q))
  refine this.deriv.trans ?_
  module

lemma infDist_eq {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (U : Submodule ℝ F) (z k : F)
    (hk : k ∈ U) (ho : ∀ u ∈ U, inner ℝ (z - k) u = 0) : infDist z (U : Set F) = ‖z - k‖ := by
  apply le_antisymm
  · rw [← dist_eq_norm]; exact infDist_le_dist_of_mem hk
  · rw [le_infDist ⟨k, hk⟩]
    intro u hu
    rw [dist_eq_norm]
    have h0 := ho (k - u) (U.sub_mem hk hu)
    have h1 : z - u = (z - k) + (k - u) := by abel
    have h2 := norm_add_sq_real (z - k) (k - u)
    rw [← h1, h0] at h2
    nlinarith [norm_nonneg (z - u), norm_nonneg (z - k), sq_nonneg ‖k - u‖]

lemma ver_norm {n : ℕ} (hn : 1 ≤ n) (x : E (n + 1)) (hx : ‖x‖ = 1) : ‖veronese n x‖ = 1 := by
  have hxx : inner ℝ x x = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hx]; norm_num
  have h0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h : ‖veronese n x‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, ver_eq]
    simp only [inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right, inner_TT, inner_TJ,
      inner_JT, inner_JJ, hxx, RCLike.conj_to_real]
    push_cast
    trans (co n * co n) * (1 - 1 / (n + 1 : ℝ) - 1 / (n + 1 : ℝ) * (1 - 1 / (n + 1 : ℝ) * (n + 1)))
    · ring
    rw [co_sq hn]
    field_simp
    ring
  nlinarith [norm_nonneg (veronese n x)]

lemma ver_embedding {n : ℕ} (hn : 1 ≤ n) : IsRPEmbedding (veronese n) := by
  have hc := co_pos hn
  refine ⟨ver_smooth n, fun x hx => ver_norm hn x (by simpa using hx), ?_, ?_⟩
  · intro x hx y hy
    have hx1 : ‖x‖ = 1 := by simpa using hx
    have hy1 : ‖y‖ = 1 := by simpa using hy
    have hxx : inner ℝ x x = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hx1]; norm_num
    constructor
    · intro h
      rw [ver_eq, ver_eq] at h
      have h1 := smul_right_injective _ hc.ne' h
      have h2 : T x x = T y y := sub_left_injective h1
      have h3 : inner ℝ (T x x) (T x x) = inner ℝ (T x x) (T y y) := by rw [← h2]
      rw [inner_TT, inner_TT, hxx] at h3
      have h4 : (inner ℝ x y - 1) * (inner ℝ x y + 1) = (0 : ℝ) := by linarith
      rcases mul_eq_zero.1 h4 with h5 | h5
      · left
        have h6 : inner ℝ x y = (1 : ℝ) := by linarith
        exact ((inner_eq_one_iff_of_norm_eq_one hx1 hy1).1 h6).symm
      · right
        have h6 : inner ℝ x (-y) = (1 : ℝ) := by rw [inner_neg_right]; linarith
        rw [(inner_eq_one_iff_of_norm_eq_one hx1 (by simpa using hy1)).1 h6]; simp
    · rintro (rfl | rfl)
      · rfl
      · ext p; simp [veronese]
  · intro x hx v hv h
    have hx1 : ‖x‖ = 1 := by simpa using hx
    have hxx : inner ℝ x x = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hx1]; norm_num
    rw [ver_fderiv] at h
    have h1 := (smul_eq_zero.1 h).resolve_left hc.ne'
    have h2 : inner ℝ (T x v) (T x v + T v x) = (0 : ℝ) := by rw [h1]; simp
    rw [inner_add_right, inner_TT, inner_TT, hxx, hv] at h2
    have h3 : inner ℝ v v = (0 : ℝ) := by linarith
    exact inner_self_eq_zero.1 h3

lemma ver_curv {n : ℕ} (hn : 1 ≤ n) (x v : E (n + 1)) (hx : ‖x‖ = 1) (hv : ‖v‖ = 1)
    (hxv : inner ℝ x v = (0 : ℝ)) :
    normalCurvature (veronese n) x v = Real.sqrt (((n : ℝ) - 1) / (n + 1)) := by
  have hxx : inner ℝ x x = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hx]; norm_num
  have hvv : inner ℝ v v = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hv]; norm_num
  have hvx : inner ℝ v x = (0 : ℝ) := by rw [real_inner_comm]; exact hxv
  have h0 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hc := co_sq hn
  have d1 : deriv (γ (veronese n) x v) 0 = co n • (T x v + T v x) := by
    rw [gamma_eq, circle_deriv]; simp; module
  have d2 : deriv (deriv (γ (veronese n) x v)) 0 = (-2 * co n) • (T x x - T v v) := by
    rw [gamma_eq, circle_deriv, circle_deriv]; simp; module
  have n1 : ‖deriv (γ (veronese n) x v) 0‖ ^ 2 = 2 * ((n + 1) / n) := by
    rw [d1, ← real_inner_self_eq_norm_sq]
    simp only [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, inner_TT, hxx, hvv, hxv,
      hvx, RCLike.conj_to_real]
    linear_combination (2 : ℝ) * hc
  have hi : infDist (deriv (deriv (γ (veronese n) x v)) 0) (K (veronese n) x : Set (Mat (n + 1))) =
      ‖(-2 * co n) • (T x x - T v v) - (-(2 * ((n + 1) / n) : ℝ)) • veronese n x‖ := by
    rw [d2]
    apply infDist_eq
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr rfl))
    · intro u hu
      unfold K at hu
      induction hu using Submodule.span_induction with
      | mem u hu =>
        rcases hu with ⟨w, hw, rfl⟩ | hu
        · have hxw : inner ℝ x w = (0 : ℝ) := hw
          have hwx : inner ℝ w x = (0 : ℝ) := by rw [real_inner_comm]; exact hxw
          rw [ver_fderiv, ver_eq]
          simp only [inner_smul_left, inner_smul_right, inner_add_right, inner_sub_left, inner_TT, inner_JT,
            hxx, hvv, hxv, hvx, hxw, hwx, RCLike.conj_to_real]
          ring
        · rw [Set.mem_singleton_iff.1 hu, inner_sub_left, inner_smul_left, inner_smul_left,
            real_inner_self_eq_norm_sq, ver_norm hn x hx, ver_eq]
          simp only [inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right, inner_TT, inner_TJ,
            hxx, hvv, hxv, hvx, RCLike.conj_to_real]
          linear_combination (-2 : ℝ) * hc
      | zero => simp
      | add a b _ _ ha hb => rw [inner_add_right, ha, hb]; simp
      | smul r a _ ha => rw [inner_smul_right, ha]; simp
  have n2 : ‖(-2 * co n) • (T x x - T v v) - (-(2 * ((n + 1) / n) : ℝ)) • veronese n x‖ ^ 2 =
      4 * ((n + 1) * (n - 1) / n ^ 2) := by
    rw [norm_sub_sq_real, norm_smul (-(2 * ((n + 1) / n) : ℝ)), ver_norm hn x hx, ← real_inner_self_eq_norm_sq, ver_eq]
    simp only [inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right, inner_TT, inner_TJ,
      hxx, hvv, hxv, hvx, RCLike.conj_to_real, mul_one, Real.norm_eq_abs, sq_abs]
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    have : co n ^ 2 = (n + 1) / n := by rw [← hc]; ring
    ring_nf
    rw [this]
    field_simp
    ring
  unfold normalCurvature
  rw [hi, n1]
  symm
  have hnn := norm_nonneg ((-2 * co n) • (T x x - T v v) - (-(2 * ((n + 1) / n) : ℝ)) • veronese n x)
  rw [Real.sqrt_eq_iff_mul_self_eq (div_nonneg (by linarith) (by linarith)) (by positivity)]
  rw [← sq, div_pow, n2]
  field_simp
  ring

end VeroneseProof

theorem OMA.solution : type_of% @OMA.S_mo_445819_c2.main :=
  fun _ hn => ⟨VeroneseProof.ver_embedding hn, fun x v hx hv h => VeroneseProof.ver_curv hn x v hx hv h⟩
