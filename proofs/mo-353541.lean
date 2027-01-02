import OMAStatements.S_mo_353541

namespace ZerothOrderProximal

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {F : E → ℝ} {μ L θ : ℝ}

theorem potential_step (hμ : 0<μ) (hL : 0<L)
    (θ0 : 0≤θ) (θ1 : θ≤1) (s : θ^2*L=μ) {x y v z p r e : E}
    (mix : x=(1+θ) • y-θ • v) (pr : p=y-L⁻¹ • r) (c : certified F μ L y p r e) :
    let w := (1-θ) • v+θ • y
    let v' := w-(θ/μ) • r
    potential F μ z p v' ≤ (1-θ)*potential F μ z x v-θ*⟪e,v'-z⟫_ℝ := by
  intro w v'
  have t : θ*(θ/μ)=L⁻¹ := by field_simp; linarith
  have h : (1-θ) • (y-x)+θ • (y-z) = θ • (w-z) := by simp only [w,mix]; module
  have u : (1-θ) • (x-p)+θ • (z-p) = -(θ • (v'-z)) := by
    simp only [pr,mix,← t,v',w]; module
  have h1 := congrArg (inner ℝ r) h
  have h2 := congrArg (inner ℝ e) u
  simp only [inner_add_right,inner_neg_right,real_inner_smul_right] at *
  have wb : ‖w-z‖^2 = (1-θ)*‖v-z‖^2+θ*‖y-z‖^2-θ*(1-θ)*‖v-y‖^2 := by
    simp [w,norm_sub_sq_real,norm_add_sq_real,norm_smul,mul_pow,inner_add_left,
      real_inner_smul_left,real_inner_smul_right]
    ring
  have sn : μ/2*‖v'-z‖^2 = μ/2*‖w-z‖^2-θ*⟪r,w-z⟫_ℝ+‖r‖^2/(2*L) := by
    dsimp only [v']
    rw [sub_right_comm,norm_sub_sq_real,norm_smul,mul_pow,
      real_inner_smul_right,real_inner_comm,Real.norm_eq_abs,sq_abs]
    field_simp
    rw [← s]
    ring
  have d := sub_nonneg.2 θ1
  have : 0≤μ*((1-θ)*‖x-y‖^2+θ*(1-θ)*‖v-y‖^2) := by positivity
  simp only [potential,sn,wb,norm_sub_rev y z]
  linarith [mul_le_mul_of_nonneg_left (c x) d,mul_le_mul_of_nonneg_left (c z) θ0]

theorem root_response {u a c : ℝ} (a0 : 0≤a) (c0 : 0≤c) (h : u^2≤a^2+c*u) : u≤a+c := by
  nlinarith

theorem root_potential_step (hμ : 0<μ) (hL : 0<L)
    (θ0 : 0≤θ) (θ1 : θ≤1) (s : θ^2*L=μ) {x y v z p r e : E} (m : ∀ u, F z≤F u)
    (mix : x=(1+θ) • y-θ • v) (pr : p=y-L⁻¹ • r) (c : certified F μ L y p r e) :
    let v' := (1-θ) • v+θ • y-(θ/μ) • r
    √(potential F μ z p v') ≤ √(1-θ)*√(potential F μ z x v)+√(2/L)*‖e‖ := by
  intro v'
  set a := potential F μ z x v
  set b := potential F μ z p v'
  have raw : b≤(1-θ)*a-θ*⟪e,v'-z⟫_ℝ := potential_step hμ hL θ0 θ1 s mix pr c
  have a0 : 0≤a := add_nonneg (sub_nonneg.2 (m x)) (by positivity)
  have en : μ/2*‖v'-z‖^2≤b := le_add_of_nonneg_left (sub_nonneg.2 (m p))
  have b0 : 0≤b := en.trans' (by positivity)
  have size : θ*‖v'-z‖≤√(2/L)*√b := by
    rw [← Real.sqrt_mul (by positivity)]
    apply Real.le_sqrt_of_sq_le
    field_simp
    rw [← s] at en
    linarith
  refine root_response (by positivity) (by positivity) ?_
  simp [mul_pow,a0,b0,θ1] at size ⊢
  linarith [mul_le_mul_of_nonneg_left ((neg_le_abs _).trans (abs_real_inner_le_norm e (v'-z))) θ0,
    mul_le_mul_of_nonneg_left size (norm_nonneg e)]

theorem geometric_bound {q C : ℝ} {u : ℕ→ℝ} (q0 : 0≤q) (q1 : q<1) (C0 : 0≤C)
    (h : ∀ k, u (k+1)≤q*u k+C) : ∀ k, u k ≤ q^k*u 0+C/(1-q) := by
  have d := sub_pos.2 q1
  have b : q*(C/(1-q))+C = C/(1-q) := by field_simp; ring
  intro k
  induction k with
  | zero => simp; positivity
  | succ k ih => rw [pow_succ']; linarith [h k,mul_le_mul_of_nonneg_left ih q0]

end ZerothOrderProximal

open ZerothOrderProximal in
theorem OMA.solution : type_of% @OMA.S_mo_353541.main :=
  by
  refine ⟨?_,?_,fun I _ _ _ h => (Finset.sum_le_sum fun i _ =>
      sq_le_sq.2 ((h i).trans (le_abs_self _))).trans_eq (by simp),?_,@potential_step,@root_potential_step,?_,
    fun θ h => le_sub_comm.1 (Real.sqrt_le_iff.2 ⟨by linarith,by nlinarith [sq_nonneg θ]⟩)⟩
  · intros
    rw [centered,abs_le] at *
    casesm* _∧_
    constructor <;> field_simp <;> linarith
  · intros
    rw [centered]
    field_simp
    ring
  · intro E _ _ f R μ L hL y p r e g s pr bal st sm sup u
    obtain rfl := eq_sub_of_add_eq bal
    have : L/2*(L⁻¹*‖r‖)^2 = L⁻¹*‖r‖^2-‖r‖^2/(2*L) := by field_simp; ring
    have := st u
    have := sup u
    simp [pr,norm_smul,abs_of_pos hL,inner_sub_left,inner_sub_right,real_inner_smul_right] at *
    linarith
  · intro E _ _ F μ L θ hμ hL θ0 θ1 s z m x v y r er B _ bd mix pr aux cert
    exact geometric_bound (by positivity) (by rw [Real.sqrt_lt'] <;> linarith) (by positivity) fun k =>
      aux k ▸ (root_potential_step hμ hL θ0.le θ1 s m (mix k) (pr k) (cert k)).trans (by gcongr; apply bd)
