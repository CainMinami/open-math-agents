import OMAStatements.S_arxiv_2308_02649_c2
import Mathlib

/-!
Proof of arxiv-2308.02649-c2. Source of the result: D. Barrera Salazar, A. Graham, C. Williams,
https://arxiv.org/abs/2308.02649, Corollary 9.3: the twisted local zeta integral vanishes when P is not
contained in the (n,n)-parabolic. The equivariance computation for diag(x,1) u t and the support argument are
those of the paper; the vanishing is then obtained directly, without Gauss sums.

If P is not contained in Q then the positions n and n+1 lie in the same block of P, so t = t_P^beta has the
same entry there. On the support of x -> W(diag(x,1) u t) the entry of x in row 1 and column n is then a p-adic
integer, by invariance of phi under the unipotent matrices with integral entries. Hence translating x on
the right by diag(1,...,1,z), with z a unit, does not change W(diag(x,1) u t), while chi(det x) is multiplied by
chi(z). Choosing z with chi(z) different from 1 makes each integral vanish. The shells are handled in the
same way, and convergence on them holds because the integrand is continuous with compact support there.
-/

open MeasureTheory Matrix OMA.S_arxiv_2308_02649_c2 Topology Filter

namespace OMAProof

section alg

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem diagPair_mul (a b c d : GL (Fin n) ℚ_[p]) :
    diagPair a b * diagPair c d = diagPair (a * c) (b * d) := by
  apply Units.ext
  simp [diagPair, fromBlocks_multiply]

theorem diagPair_one : diagPair (1 : GL (Fin n) ℚ_[p]) 1 = 1 := by
  apply Units.ext
  simp [diagPair]

theorem unip_mul (X Y : Matrix (Fin n) (Fin n) ℚ_[p]) : unip X * unip Y = unip (X + Y) := by
  apply Units.ext
  simp [unip, fromBlocks_multiply, add_comm]

theorem diagPair_unip (x : GL (Fin n) ℚ_[p]) (X : Matrix (Fin n) (Fin n) ℚ_[p]) :
    diagPair x 1 * unip X = unip (x.val * X) * diagPair x 1 := by
  apply Units.ext
  simp [unip, diagPair, fromBlocks_multiply]

/-- A diagonal element. -/
noncomputable def tor {ι : Type} [Fintype ι] [DecidableEq ι] (d : ι → ℚ_[p]ˣ) : GL ι ℚ_[p] where
  val := diagonal fun a => (d a).val
  inv := diagonal fun a => (d a).inv
  val_inv := by simp [diagonal_mul_diagonal]
  inv_val := by simp [diagonal_mul_diagonal]

theorem tor_mul {ι : Type} [Fintype ι] [DecidableEq ι] (d e : ι → ℚ_[p]ˣ) :
    tor d * tor e = tor (d * e) := by
  apply Units.ext
  simp [tor, diagonal_mul_diagonal]

theorem tor_comm {ι : Type} [Fintype ι] [DecidableEq ι] (d e : ι → ℚ_[p]ˣ) :
    tor d * tor e = tor e * tor d := by
  rw [tor_mul, tor_mul, mul_comm]

theorem tor_pow {ι : Type} [Fintype ι] [DecidableEq ι] (d : ι → ℚ_[p]ˣ) (k : ℕ) :
    tor d ^ k = tor (d ^ k) := by
  induction k with
  | zero => apply Units.ext; simp [tor]
  | succ k ih => rw [pow_succ, ih, tor_mul, pow_succ]

theorem diagPair_tor (d : Fin n → ℚ_[p]ˣ) :
    diagPair (tor d) 1 = tor (Sum.elim d 1) := by
  apply Units.ext
  ext a b
  rcases a with a | a <;> rcases b with b | b <;>
    simp [diagPair, tor, diagonal_apply, Matrix.one_apply]

/-- `p` as a unit. -/
noncomputable def pU (p : ℕ) [Fact p.Prime] : ℚ_[p]ˣ :=
  Units.mk0 (p : ℚ_[p]) (by exact_mod_cast (Fact.out : p.Prime).ne_zero)

theorem tP_eq (c : Composition (n + n)) :
    tP p c = tor fun a => pU p ^ (c.length - 1 - blockOf c a) := by
  apply Units.ext
  simp [tP, tor, pU]

theorem tor_unip (d : Fin n ⊕ Fin n → ℚ_[p]ˣ) (i j : Fin n) (y : ℚ_[p]) :
    tor d * unip (single j i y) =
      unip (single j i ((d (Sum.inl j)).val * y * (d (Sum.inr i)).inv)) * tor d := by
  apply Units.ext
  ext a b
  rcases a with a | a <;> rcases b with b | b <;>
    simp [unip, tor, Matrix.one_apply, single_apply, diagonal_mul, mul_diagonal]
  all_goals split_ifs with h
  all_goals first
    | rfl
    | (obtain ⟨rfl, rfl⟩ := h; simp)
    | rw [h]

end alg

section shalika

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
  {π : Representation ℂ (G p n) V} {η : ℚ_[p]ˣ →* ℂˣ} {ψ : AddChar ℚ_[p] ℂ}
  {S : V →ₗ[ℂ] (G p n → ℂ)}

theorem S_unip (hS : IsShalikaIntertwining π η ψ S) (φ : V) (X : Matrix (Fin n) (Fin n) ℚ_[p])
    (g : G p n) : S φ (unip X * g) = ψ (trace X) * S φ g := by
  have := hS.2 1 X φ g
  simpa [diagPair_one] using this

theorem S_inv (hS : IsShalikaIntertwining π η ψ S) {φ : V} (hφ : ∀ k ∈ iwahori p n, π k φ = φ)
    (g k : G p n) (hk : k ∈ iwahori p n) : S φ (g * k) = S φ g := by
  rw [← hS.1, hφ k hk]

theorem unip_mem (i j : Fin n) (y : ℚ_[p]) (hy : ‖y‖ ≤ 1) :
    (unip (single j i y) : G p n) ∈ iwahori p n := by
  refine ⟨?_, ?_, ?_⟩
  · rintro (a | a) (b | b) <;> simp [unip, Matrix.one_apply, single_apply] <;> split_ifs <;> simp [hy]
  · rintro (a | a) (b | b) <;> simp [unip, Matrix.one_apply, single_apply] <;> split_ifs <;> simp [hy]
  · rintro (a | a) (b | b) h
    · have : a ≠ b := by rintro rfl; exact lt_irrefl _ h
      simp [unip, this]
    · exfalso
      simp [Fin.lt_def] at h
      omega
    · simp [unip]
    · have : a ≠ b := by rintro rfl; exact lt_irrefl _ h
      simp [unip, this]

theorem tor_mem (d : Fin n → ℚ_[p]ˣ) (hd : ∀ i, ‖(d i).val‖ = 1) :
    (diagPair (tor d) 1 : G p n) ∈ iwahori p n := by
  refine ⟨?_, ?_, ?_⟩
  · rintro (a | a) (b | b) <;> simp [diagPair, tor, diagonal_apply, Matrix.one_apply] <;>
      split_ifs <;> simp [hd]
  · rintro (a | a) (b | b) <;> simp [diagPair, tor, diagonal_apply, Matrix.one_apply] <;>
      split_ifs <;> simp [hd]
  · rintro a b h
    have : a ≠ b := by rintro rfl; exact lt_irrefl _ h
    rw [diagPair_tor]
    simp [tor, this]

theorem support (hS : IsShalikaIntertwining π η ψ S) (hψ : HasConductorZp ψ) {φ : V}
    (hφ : ∀ k ∈ iwahori p n, π k φ = φ) (d : Fin n ⊕ Fin n → ℚ_[p]ˣ) (x : GL (Fin n) ℚ_[p])
    (h : S φ (diagPair x 1 * tor d) ≠ 0) (i j : Fin n) :
    ‖x.val i j * ((d (Sum.inl j)).val * (d (Sum.inr i)).inv)‖ ≤ 1 := by
  rw [← hψ]
  intro y hy
  have h1 := S_inv hS hφ (diagPair x 1 * tor d) _ (unip_mem i j y hy)
  rw [mul_assoc, tor_unip, ← mul_assoc, diagPair_unip, mul_assoc, S_unip hS] at h1
  have h2 := mul_right_cancel₀ h (h1.trans (one_mul _).symm)
  rw [← h2, trace_mul_single]
  congr 1
  simp; ring

/-- The function `x ↦ W(diag(x,1) u t)`. -/
theorem W_eq (hS : IsShalikaIntertwining π η ψ S) (φ : V) (d : Fin n ⊕ Fin n → ℚ_[p]ˣ)
    (x : GL (Fin n) ℚ_[p]) :
    S (π (u p n * tor d) φ) (diagPair x 1) =
      ψ (trace (x.val * -wLong p n)) * S φ (diagPair x 1 * tor d) := by
  rw [hS.1, ← mul_assoc, u, diagPair_unip, mul_assoc, S_unip hS]

theorem W_translate (hS : IsShalikaIntertwining π η ψ S) {φ : V}
    (hφ : ∀ k ∈ iwahori p n, π k φ = φ) (d : Fin n ⊕ Fin n → ℚ_[p]ˣ)
    (x : GL (Fin n) ℚ_[p]) (a : Fin n → ℚ_[p]ˣ) (ha : ∀ i, ‖(a i).val‖ = 1) :
    S φ (diagPair (x * tor a) 1 * tor d) = S φ (diagPair x 1 * tor d) := by
  have : diagPair (x * tor a) 1 * tor d = diagPair x 1 * tor d * diagPair (tor a) 1 := by
    rw [mul_assoc, diagPair_tor, ← tor_comm, ← diagPair_tor, ← mul_assoc, diagPair_mul, mul_one]
  rw [this, S_inv hS hφ _ _ (tor_mem a ha)]

/-- The key translation identity. -/
theorem key (hS : IsShalikaIntertwining π η ψ S) (hψ : HasConductorZp ψ) {φ : V}
    (hφ : ∀ k ∈ iwahori p n, π k φ = φ) (d : Fin n ⊕ Fin n → ℚ_[p]ˣ) (i₀ : Fin n)
    (hd : d (Sum.inl i₀) = d (Sum.inr (Fin.rev i₀))) (x : GL (Fin n) ℚ_[p]) (z : ℚ_[p]ˣ)
    (hz : ‖z.val‖ = 1) :
    S (π (u p n * tor d) φ) (diagPair (x * tor (Function.update 1 i₀ z)) 1) =
      S (π (u p n * tor d) φ) (diagPair x 1) := by
  have ha : ∀ i, ‖((Function.update 1 i₀ z : Fin n → ℚ_[p]ˣ) i).val‖ = 1 := by
    intro i
    by_cases h : i = i₀
    · subst h; simpa using hz
    · simp [h]
  rw [W_eq hS, W_eq hS, W_translate hS hφ d x _ ha]
  by_cases h : S φ (diagPair x 1 * tor d) = 0
  · simp [h]
  congr 1
  have h1 := support hS hψ hφ d x h (Fin.rev i₀) i₀
  rw [hd] at h1
  have h2 : ‖x.val (Fin.rev i₀) i₀‖ ≤ 1 := by simpa using h1
  have h3 : trace ((x * tor (Function.update 1 i₀ z)).val * -wLong p n) =
      trace (x.val * -wLong p n) + x.val (Fin.rev i₀) i₀ * (1 - z.val) := by
    have e1 : ∀ M : Matrix (Fin n) (Fin n) ℚ_[p], trace (M * -wLong p n) =
        -∑ i, M (Fin.rev i) i := by
      intro M
      rw [trace_mul_comm]
      simp [trace, Matrix.mul_apply, wLong, Finset.sum_neg_distrib]
    have e2 : ∀ i, (x * tor (Function.update 1 i₀ z)).val (Fin.rev i) i =
        x.val (Fin.rev i) i - (if i = i₀ then x.val (Fin.rev i₀) i₀ * (1 - z.val) else 0) := by
      intro i
      have : (x * tor (Function.update 1 i₀ z)).val (Fin.rev i) i =
          x.val (Fin.rev i) i * ((Function.update 1 i₀ z : Fin n → ℚ_[p]ˣ) i).val := by
        change (x.val * diagonal fun i => ((Function.update 1 i₀ z : Fin n → ℚ_[p]ˣ) i).val)
          (Fin.rev i) i = _
        rw [mul_diagonal]
      rw [this]
      by_cases h : i = i₀
      · subst h; simp; ring
      · simp [h]
    rw [e1, e1]
    simp_rw [e2]
    rw [Finset.sum_sub_distrib]
    simp
    ring
  rw [h3, AddChar.map_add_eq_mul, (hψ _).2 h2, mul_one]
  rw [sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (by simp [hz])

end shalika

section measure

theorem integral_zero {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [LocallyCompactSpace H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    (μ : Measure H) [μ.IsHaarMeasure] (F : H → ℂ) (E : Set H) (a : H)
    (hE : (fun x => x * a) ⁻¹' E = E) (z : ℂ) (hz : z ≠ 1) (N : ℕ) (hN : N ≠ 0) (hzN : z ^ N = 1)
    (hF : ∀ x, F (x * a) = z * F x) : ∫ x in E, F x ∂μ = 0 := by
  by_contra hI
  have h1 := Measure.isMulLeftInvariant_eq_smul (Measure.map (fun x => x * a) μ) μ
  set κ := Measure.haarScalarFactor (Measure.map (fun x => x * a) μ) μ
  have h2 : ∫ x in E, F x ∂(Measure.map (fun x => x * a) μ) = z * ∫ x in E, F x ∂μ := by
    rw [(measurableEmbedding_mulRight a).setIntegral_map, hE]
    simp_rw [hF]
    rw [integral_const_mul]
  rw [h1, Measure.restrict_smul, integral_smul_nnreal_measure] at h2
  have h3 : ((κ : ℝ) : ℂ) = z := by
    apply mul_right_cancel₀ hI
    rw [← h2]
    simp [NNReal.smul_def]
  have h4 : ‖z‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hzN hN
  rw [← h3] at h4
  have h5 : (κ : ℝ) = 1 := by simpa using h4
  apply hz
  rw [← h3, h5]
  simp

end measure

section cont

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem continuous_diagPair :
    Continuous fun x : GL (Fin n) ℚ_[p] => (diagPair x 1 : G p n) := by
  rw [Units.continuous_iff]
  constructor
  · exact Continuous.matrix_fromBlocks Units.continuous_val continuous_const continuous_const
      continuous_const
  · exact Continuous.matrix_fromBlocks Units.continuous_coe_inv continuous_const continuous_const
      continuous_const

theorem iwahori_nhds : iwahori p n ∈ 𝓝 (1 : G p n) := by
  have hv : ∀ a b, Continuous fun g : G p n => g.val a b := fun a b =>
    Units.continuous_val.matrix_elem a b
  have hi : ∀ a b, Continuous fun g : G p n => g.inv a b := fun a b =>
    Units.continuous_coe_inv.matrix_elem a b
  have h0 : ∀ a b : Fin n ⊕ Fin n, ‖(1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℚ_[p]) a b‖ ≤ 1 := by
    intro a b
    rw [Matrix.one_apply]; split_ifs <;> simp
  have hb : ∀ y : ℚ_[p], ‖y‖ ≤ 1 → {z : ℚ_[p] | ‖z‖ ≤ 1} ∈ 𝓝 y := by
    intro y hy
    have : IsOpen (Metric.closedBall (0 : ℚ_[p]) 1) := IsUltrametricDist.isOpen_closedBall _ one_ne_zero
    have h2 := this.mem_nhds (x := y) (by simpa using hy)
    filter_upwards [h2] with z hz using by simpa using hz
  have e1 : ∀ᶠ g : G p n in 𝓝 1, ∀ a b, ‖g.val a b‖ ≤ 1 := by
    rw [eventually_all]; intro a; rw [eventually_all]; intro b
    exact (hv a b).continuousAt.eventually (hb _ (by simpa using h0 a b))
  have e2 : ∀ᶠ g : G p n in 𝓝 1, ∀ a b, ‖g.inv a b‖ ≤ 1 := by
    rw [eventually_all]; intro a; rw [eventually_all]; intro b
    exact (hi a b).continuousAt.eventually (hb _ (by simpa using h0 a b))
  have e3 : ∀ᶠ g : G p n in 𝓝 1, ∀ a b : Fin n ⊕ Fin n,
      finSumFinEquiv b < finSumFinEquiv a → ‖g.val a b‖ < 1 := by
    rw [eventually_all]; intro a; rw [eventually_all]; intro b
    by_cases h : finSumFinEquiv b < finSumFinEquiv a
    · have hab : a ≠ b := by rintro rfl; exact lt_irrefl _ h
      have h10 : ‖((1 : G p n).val) a b‖ < 1 := by
        rw [Units.val_one, Matrix.one_apply_ne hab, norm_zero]; exact one_pos
      have := ((hv a b).norm.continuousAt (x := 1)).eventually (gt_mem_nhds h10)
      filter_upwards [this] with g hg _ using hg
    · exact Eventually.of_forall fun g h' => absurd h' h
  filter_upwards [e1, e2, e3] with g h1 h2 h3 using ⟨h1, h2, h3⟩

theorem continuous_of_eventually_eq {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (h : ∀ x, ∀ᶠ y in 𝓝 x, f y = f x) : Continuous f :=
  continuous_iff_continuousAt.2 fun x => continuousAt_const.congr ((h x).mono fun _ hy => hy.symm)

theorem continuous_W {V : Type} [AddCommGroup V] [Module ℂ V]
    {π : Representation ℂ (G p n) V} {η : ℚ_[p]ˣ →* ℂˣ} {ψ : AddChar ℚ_[p] ℂ}
    {S : V →ₗ[ℂ] (G p n → ℂ)} (hS : IsShalikaIntertwining π η ψ S) {φ : V}
    (hφ : ∀ k ∈ iwahori p n, π k φ = φ) (T : G p n) :
    Continuous fun x : GL (Fin n) ℚ_[p] => S (π T φ) (diagPair x 1) := by
  apply continuous_of_eventually_eq
  intro x
  have hc : Continuous fun y : GL (Fin n) ℚ_[p] => T⁻¹ * diagPair (x⁻¹ * y) 1 * T :=
    (continuous_const.mul (continuous_diagPair.comp (continuous_const.mul continuous_id))).mul
      continuous_const
  have h1 : ∀ᶠ y in 𝓝 x, T⁻¹ * diagPair (x⁻¹ * y) 1 * T ∈ iwahori p n := by
    apply hc.continuousAt.eventually
    simpa [diagPair_one] using iwahori_nhds
  filter_upwards [h1] with y hy
  rw [hS.1, hS.1]
  refine Eq.trans ?_ (S_inv hS hφ (diagPair x 1 * T) _ hy)
  congr 1
  have : diagPair y 1 = diagPair x 1 * diagPair (x⁻¹ * y) 1 := by
    rw [diagPair_mul]; simp
  rw [this]
  group

theorem continuous_det : Continuous fun x : GL (Fin n) ℚ_[p] => (GeneralLinearGroup.det x).val := by
  have : Continuous fun x : GL (Fin n) ℚ_[p] => x.val.det := Units.continuous_val.matrix_det
  exact this

theorem continuous_chi {χ : ℚ_[p]ˣ →* ℂˣ} {β : ℕ} (hβ : 1 ≤ β) (hχβ : HasConductor χ β) :
    Continuous fun x : GL (Fin n) ℚ_[p] => (χ (GeneralLinearGroup.det x) : ℂ) := by
  apply continuous_of_eventually_eq
  intro x
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hc : Continuous fun y : GL (Fin n) ℚ_[p] => ‖(GeneralLinearGroup.det (x⁻¹ * y)).val - 1‖ :=
    ((continuous_det.comp (continuous_const.mul continuous_id)).sub continuous_const).norm
  have h1 : ∀ᶠ y in 𝓝 x, ‖(GeneralLinearGroup.det (x⁻¹ * y)).val - 1‖ < (p : ℝ) ^ (-(β : ℤ)) := by
    refine (hc.continuousAt (x := x)).eventually (gt_mem_nhds ?_)
    simp only [inv_mul_cancel, map_one, Units.val_one, sub_self, norm_zero]
    positivity
  filter_upwards [h1] with y hy
  have h2 : ‖(GeneralLinearGroup.det (x⁻¹ * y)).val - 1‖ < 1 := by
    refine hy.trans_le ?_
    apply zpow_le_one_of_nonpos₀ hp.le
    omega
  have h3 : ‖(GeneralLinearGroup.det (x⁻¹ * y)).val‖ = 1 := by
    have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
      (x := (GeneralLinearGroup.det (x⁻¹ * y)).val - 1) (y := (1 : ℚ_[p])) (by simpa using h2.ne)
    rw [sub_add_cancel] at this
    rw [this, norm_one, max_eq_right h2.le]
  have h4 := hχβ.1 _ h3 hy.le
  have h5 : y = x * (x⁻¹ * y) := by group
  rw [h5, map_mul, map_mul, h4, mul_one]

theorem continuous_integrand {V : Type} [AddCommGroup V] [Module ℂ V]
    {π : Representation ℂ (G p n) V} {η : ℚ_[p]ˣ →* ℂˣ} {ψ : AddChar ℚ_[p] ℂ}
    {S : V →ₗ[ℂ] (G p n → ℂ)} (hS : IsShalikaIntertwining π η ψ S) {φ : V}
    (hφ : ∀ k ∈ iwahori p n, π k φ = φ) (T : G p n)
    {χ : ℚ_[p]ˣ →* ℂˣ} {β : ℕ} (hβ : 1 ≤ β) (hχβ : HasConductor χ β) (s : ℂ) :
    Continuous (integrand χ (S (π T φ)) s) := by
  refine ((continuous_W hS hφ T).mul (continuous_chi hβ hχβ)).mul ?_
  rw [continuous_iff_continuousAt]
  intro x
  have h1 : Continuous fun x : GL (Fin n) ℚ_[p] => ((‖(GeneralLinearGroup.det x).val‖ : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp continuous_det.norm
  refine ContinuousAt.cpow h1.continuousAt continuousAt_const ?_
  rw [Complex.ofReal_mem_slitPlane]
  exact norm_pos_iff.2 (Units.ne_zero _)

theorem shell_closed (m : ℤ) : IsClosed (shell p n m) :=
  isClosed_eq continuous_det.norm continuous_const

/-- Bounded matrices with determinant on a fixed shell lie in a compact subset of `GL_n`. -/
theorem exists_compact (R : ℝ) (m : ℤ) : ∃ K : Set (GL (Fin n) ℚ_[p]), IsCompact K ∧
    ∀ x ∈ shell p n m, (∀ i j, ‖x.val i j‖ ≤ R) → x ∈ K := by
  let K0 : Set (Matrix (Fin n) (Fin n) ℚ_[p]) :=
    Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => Metric.closedBall 0 R
  have hK0 : IsCompact K0 :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  let K1 : Set (Matrix (Fin n) (Fin n) ℚ_[p]) :=
    (fun q : ℚ_[p] × Matrix (Fin n) (Fin n) ℚ_[p] => q.1 • q.2.adjugate) ''
      (Metric.closedBall 0 (((p : ℝ) ^ m)⁻¹) ×ˢ K0)
  have hK1 : IsCompact K1 :=
    ((isCompact_closedBall _ _).prod hK0).image
      (continuous_fst.smul continuous_snd.matrix_adjugate)
  refine ⟨Units.embedProduct _ ⁻¹' (K0 ×ˢ (MulOpposite.unop ⁻¹' K1)), ?_, ?_⟩
  · apply Units.isClosedEmbedding_embedProduct.isCompact_preimage
    apply hK0.prod
    exact MulOpposite.opHomeomorph.symm.isClosedEmbedding.isCompact_preimage hK1
  · intro x hx hR
    have h0 : x.val ∈ K0 := fun i _ j _ => by
      rw [mem_closedBall_zero_iff]
      exact hR i j
    refine ⟨h0, ⟨((GeneralLinearGroup.det x).val⁻¹, x.val), ⟨?_, h0⟩, ?_⟩⟩
    · have : ‖(GeneralLinearGroup.det x).val‖ = (p : ℝ) ^ m := hx
      change _ ∈ Metric.closedBall 0 _
      rw [mem_closedBall_zero_iff, norm_inv, this]
    · change (x.val.det)⁻¹ • x.val.adjugate = (x⁻¹).val
      rw [Matrix.coe_units_inv, Matrix.inv_def, Ring.inverse_eq_inv']

end cont

section final

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem index_mono (c : Composition n) {i j : Fin n} (h : i ≤ j) : c.index i ≤ c.index j := by
  by_contra hlt
  rw [not_le] at hlt
  have h1 := c.lt_sizeUpTo_index_succ j
  have h2 := c.sizeUpTo_index_le i
  have h3 : c.sizeUpTo (c.index j).succ ≤ c.sizeUpTo (c.index i) :=
    c.monotone_sizeUpTo (by exact_mod_cast hlt)
  have h4 : (i : ℕ) ≤ j := h
  omega

theorem exists_middle (c : Composition (n + n)) (h : ¬ parabolic p c ⊆ parabolicQ p n) :
    ∃ i₀ : Fin n, blockOf c (Sum.inl i₀) = blockOf c (Sum.inr (Fin.rev i₀)) := by
  rw [Set.not_subset] at h
  obtain ⟨g, hg, hgQ⟩ := h
  simp only [parabolicQ, Set.mem_ofPred_eq, not_forall] at hgQ
  obtain ⟨i, j, hij⟩ := hgQ
  have h1 : blockOf c (Sum.inr i) ≤ blockOf c (Sum.inl j) := by
    by_contra hlt
    exact hij (hg _ _ (not_le.1 hlt))
  have hn : 0 < n := i.pos
  refine ⟨⟨n - 1, by omega⟩, ?_⟩
  unfold blockOf at h1 ⊢
  have a1 : c.index (finSumFinEquiv (Sum.inl j)) ≤
      c.index (finSumFinEquiv (Sum.inl (⟨n - 1, by omega⟩ : Fin n))) := by
    apply index_mono
    simp [Fin.le_def]; omega
  have a2 : c.index (finSumFinEquiv (Sum.inl (⟨n - 1, by omega⟩ : Fin n))) ≤
      c.index (finSumFinEquiv (Sum.inr (Fin.rev (⟨n - 1, by omega⟩ : Fin n)))) := by
    apply index_mono
    simp [Fin.le_def]; omega
  have a3 : c.index (finSumFinEquiv (Sum.inr (Fin.rev (⟨n - 1, by omega⟩ : Fin n)))) ≤
      c.index (finSumFinEquiv (Sum.inr i)) := by
    apply index_mono
    simp [Fin.le_def, Fin.val_rev]; omega
  simp only [Fin.le_def] at a1 a2 a3
  omega

end final

end OMAProof

open OMAProof

theorem OMA.solution : type_of% @OMA.S_arxiv_2308_02649_c2.main := by
  intro p _ n _ _ μ _ c V _ _ π η ψ hψ S hS χ hχ β hβ hχβ
  obtain ⟨d, hdT, hd⟩ : ∃ d : Fin n ⊕ Fin n → ℚ_[p]ˣ, tP p c ^ β = tor d ∧
      ∀ a b, blockOf c a = blockOf c b → d a = d b := by
    refine ⟨_, by rw [tP_eq, tor_pow], ?_⟩
    intro a b hab
    simp [hab]
  rw [hdT]
  have : LocallyCompactSpace (Matrix (Fin n) (Fin n) ℚ_[p]) :=
    inferInstanceAs (LocallyCompactSpace (Fin n → Fin n → ℚ_[p]))
  have : SecondCountableTopology (Matrix (Fin n) (Fin n) ℚ_[p]) :=
    inferInstanceAs (SecondCountableTopology (Fin n → Fin n → ℚ_[p]))
  have : SecondCountableTopology (Matrix (Fin n) (Fin n) ℚ_[p])ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.isEmbedding.secondCountableTopology
  have : SecondCountableTopology (GL (Fin n) ℚ_[p]) :=
    Units.isEmbedding_embedProduct.secondCountableTopology
  -- vanishing on every translation invariant set
  have hvan : ¬ parabolic p c ⊆ parabolicQ p n → ∀ φ : V, (∀ k ∈ iwahori p n, π k φ = φ) →
      ∀ (s : ℂ) (E : Set (GL (Fin n) ℚ_[p])),
      (∀ a : GL (Fin n) ℚ_[p], ‖(GeneralLinearGroup.det a).val‖ = 1 → (fun x => x * a) ⁻¹' E = E) →
      ∫ x in E, integrand χ (S (π (u p n * tor d) φ)) s x ∂μ = 0 := by
    intro hP φ hφ s E hE
    obtain ⟨i₀, hi₀⟩ := exists_middle c hP
    obtain ⟨z, hz1, -, hz2⟩ := hχβ.2 0 (by omega)
    obtain ⟨N, hN, hχN⟩ := isOfFinOrder_iff_pow_eq_one.1 hχ
    have hdet : GeneralLinearGroup.det (tor (Function.update 1 i₀ z) : GL (Fin n) ℚ_[p]) = z := by
      apply Units.ext
      change (diagonal _).det = _
      rw [det_diagonal, Finset.prod_eq_single i₀]
      · simp
      · intro b _ hb; simp [hb]
      · simp
    refine integral_zero μ _ E (tor (Function.update 1 i₀ z)) (hE _ (by rw [hdet, hz1]))
      (χ z : ℂ) (by simpa using hz2) N hN.ne' ?_ ?_
    · have := congrArg (fun f => ((f z : ℂˣ) : ℂ)) hχN
      simpa using this
    · intro x
      unfold integrand
      rw [key hS hψ hφ d i₀ (hd _ _ hi₀) x z hz1, map_mul GeneralLinearGroup.det, hdet, map_mul χ]
      simp only [Units.val_mul, norm_mul, hz1, mul_one]
      ring
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨φ, hφ, Z, ⟨hZ, σ, hσ⟩, s, hs⟩
    by_contra hP
    apply hs
    have hzero : ∀ s : ℂ, σ < s.re → Z s = 0 := by
      intro s hs
      rw [(hσ s hs).2, ← setIntegral_univ]
      exact hvan hP φ hφ s Set.univ (fun _ _ => rfl)
    have hA : AnalyticOnNhd ℂ Z Set.univ := fun x _ => hZ.analyticAt x
    have hE := hA.eq_of_eventuallyEq (g := fun _ => 0) (z₀ := ((σ + 1 : ℝ) : ℂ))
      (fun x _ => analyticAt_const) (by
        have : ∀ᶠ s : ℂ in 𝓝 ((σ + 1 : ℝ) : ℂ), σ < s.re :=
          Complex.continuous_re.continuousAt.eventually (lt_mem_nhds (by simp))
        filter_upwards [this] with s hs using hzero s hs)
    rw [hE]
  · intro φ hφ s m
    -- a bound for the entries on the support
    obtain ⟨R, hR⟩ : ∃ R : ℝ, ∀ i j : Fin n,
        ‖((d (Sum.inl j)).val * (d (Sum.inr i)).inv)⁻¹‖ ≤ R := by
      obtain ⟨R, hR⟩ := (Set.finite_range fun q : Fin n × Fin n =>
        ‖((d (Sum.inl q.2)).val * (d (Sum.inr q.1)).inv)⁻¹‖).bddAbove
      exact ⟨R, fun i j => hR ⟨(i, j), rfl⟩⟩
    obtain ⟨K, hK, hKmem⟩ := exists_compact (p := p) (n := n) R m
    have hcont := continuous_integrand hS hφ (u p n * tor d) hβ hχβ s
    refine IntegrableOn.of_forall_sdiff_eq_zero (s := K)
      (hcont.continuousOn.integrableOn_compact hK) (shell_closed m).measurableSet ?_
    rintro x ⟨hx, hxK⟩
    by_contra hne
    apply hxK
    apply hKmem x hx
    intro i j
    have h1 : S φ (diagPair x 1 * tor d) ≠ 0 := by
      intro h0
      apply hne
      unfold integrand
      rw [W_eq hS, h0]
      simp
    have h2 := support hS hψ hφ d x h1 i j
    have hne0 : (d (Sum.inl j)).val * (d (Sum.inr i)).inv ≠ 0 :=
      mul_ne_zero (Units.ne_zero _) (Units.ne_zero (d (Sum.inr i))⁻¹)
    calc ‖x.val i j‖ = ‖x.val i j * ((d (Sum.inl j)).val * (d (Sum.inr i)).inv)‖ *
          ‖((d (Sum.inl j)).val * (d (Sum.inr i)).inv)⁻¹‖ := by
            rw [← norm_mul, mul_assoc, mul_inv_cancel₀ hne0, mul_one]
      _ ≤ 1 * R := mul_le_mul h2 (hR i j) (norm_nonneg _) zero_le_one
      _ = R := one_mul R
  · rintro ⟨φ, hφ, s, m, hs⟩
    by_contra hP
    apply hs
    apply hvan hP φ hφ s
    intro a ha
    ext x
    have ha' : ‖a.val.det‖ = 1 := ha
    simp [shell, ha']
