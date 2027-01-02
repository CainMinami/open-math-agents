import OMAStatements.S_mo_252659_c2

open OMA.S_mo_252659_c2 Filter Topology ComplexConjugate

/-!
在穿孔复平面上取所有 z ↦ az 和 z ↦ a/z，其中 a 非零。
在球面上用共轭系数给出同一群的 Möbius 作用。
反演固定 1 且交换 0 与无穷远，所以 f(1) 必为有限非零值。
缩放等变性迫使 f(z) = conj(z) * f(1)，与 1 处的复可微性矛盾。
-/
namespace Counterexample

abbrev X := ↥({0}ᶜ : Set ℂ)
instance : ConnectedSpace X := isConnected_iff_connectedSpace.mp
  (isConnected_compl_singleton_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num) 0)

noncomputable def chart : OpenPartialHomeomorph X ℂ :=
  Topology.IsOpenEmbedding.toOpenPartialHomeomorph _
    (isOpen_compl_singleton (x := (0 : ℂ))).isOpenEmbedding_subtypeVal

lemma src (x : X) : x ∈ chart.source := by
  exact Set.mem_univ _

lemma local_inv (x : X) : ∀ᶠ z in 𝓝 (x : ℂ), (chart.symm z : ℂ) = z := by
  filter_upwards [chart.open_target.mem_nhds (chart.map_source (src x))] with z hz
  exact chart.right_inv hz

lemma atlas : ComplexAtlas (fun _ => chart) := by
  refine ⟨src, fun _ _ p _ _ => ?_⟩
  exact differentiableAt_id.congr_of_eventuallyEq (local_inv p)

lemma anti (h : DifferentiableAt ℂ (fun z : ℂ => conj z) 1) : False := by
  have eq := (h.hasFDerivAt.restrictScalars ℝ).unique
    (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt)
  let L := fderiv ℂ (fun z : ℂ => conj z) 1
  have leq (z : ℂ) : L z = conj z := DFunLike.congr_fun eq z
  have hi := leq Complex.I
  rw [show L Complex.I = Complex.I * L 1 by
        simpa using L.map_smul Complex.I (1 : ℂ), leq, map_one, mul_one, Complex.conj_I] at hi
  exact Complex.I_ne_zero (by linear_combination hi / 2)

abbrev Index := Bool × X

lemma nz (x : X) : (x : ℂ) ≠ 0 := x.property

def one : X := ⟨1, one_ne_zero⟩
def two : X := ⟨2, by show (2 : ℂ) ≠ 0; norm_num⟩

noncomputable def act (i : Index) (x : X) : X :=
  ⟨(i.2 : ℂ) * (if i.1 then (x : ℂ)⁻¹ else x.val), by
    show _ ≠ (0 : ℂ)
    split <;> simp [nz]⟩

noncomputable def mob (i : Index) : Sphere → Sphere
  | none => if i.1 then some 0 else none
  | some z => if i.1 then
      (if z = 0 then none else some (conj (i.2 : ℂ) * z⁻¹))
    else some (conj (i.2 : ℂ) * z)

lemma mobius (i : Index) : Mobius (mob i) := by
  rcases i with ⟨b,a⟩
  cases b
  · exact ⟨conj (a : ℂ), 0, 0, 1, by simp [nz], by simp [mob], by simp [mob]⟩
  · exact ⟨0, conj (a : ℂ), 1, 0, by simp [nz], by simp [mob], by simp [mob, div_eq_mul_inv]⟩

lemma holo (i : Index) : Holomorphic (fun _ => chart) (act i) := by
  constructor
  · apply Continuous.subtype_mk
    rcases i with ⟨b,a⟩
    cases b
    · exact continuous_const.mul continuous_subtype_val
    · exact continuous_const.mul (continuous_subtype_val.inv₀ nz)
  · intro x
    have hd : DifferentiableAt ℂ
        (fun z : ℂ => (i.2 : ℂ) * (if i.1 then z⁻¹ else z)) (x : ℂ) := by
      apply DifferentiableAt.const_mul
      cases i.1
      · exact differentiableAt_id
      · exact differentiableAt_id.inv (nz x)
    apply hd.congr_of_eventuallyEq
    filter_upwards [local_inv x] with z hz
    change (i.2 : ℂ) * (if i.1 then (chart.symm z).val⁻¹ else (chart.symm z).val) = _
    rw [hz]

lemma mob_inj : Function.Injective mob := by
  rintro ⟨b,a⟩ ⟨d,c⟩ e
  have h := congrFun e none
  have k := congrFun e (some 1)
  cases b <;> cases d <;> simp [mob] at h k ⊢ <;> exact Subtype.ext ((starRingEnd ℂ).injective k)

lemma act_inj : Function.Injective act := by
  rintro ⟨b,a⟩ ⟨d,c⟩ e
  have k := congrArg Subtype.val (congrFun e one)
  have ac : a = c := by
    apply Subtype.ext
    simpa [act, one] using k
  subst c
  have t := mul_left_cancel₀ (nz a)
    (show (a : ℂ) * (if b then (2 : ℂ)⁻¹ else 2) =
        (a : ℂ) * (if d then (2 : ℂ)⁻¹ else 2) from
      congrArg Subtype.val (congrFun e two))
  cases b <;> cases d <;> first | rfl | norm_num at t

def unitIndex : Index := (false, one)

lemma ident : mob unitIndex = id ∧ act unitIndex = id := by
  constructor
  · funext z
    cases z <;> simp [unitIndex, mob, one]
  · funext x
    apply Subtype.ext
    simp [unitIndex, act, one]

noncomputable def prod (i j : Index) : Index := (xor i.1 j.1, act i j.2)

lemma comp (i j : Index) :
    mob (prod i j) = mob i ∘ mob j ∧ act (prod i j) = act i ∘ act j := by
  rcases i with ⟨b,a⟩
  rcases j with ⟨d,c⟩
  constructor
  · funext z
    cases z with
    | none => cases b <;> cases d <;> simp [mob, prod]
    | some z =>
      by_cases hz : z = 0 <;> cases b <;> cases d <;>
        simp [mob, prod, act, hz, nz, mul_comm, mul_left_comm]
  · funext x
    apply Subtype.ext
    cases b <;> cases d <;> simp [prod, act, mul_assoc, mul_comm, mul_left_comm]

lemma actions : FaithfulActions (fun _ => chart) mob act := by
  refine ⟨mob_inj, act_inj, mobius, holo, ⟨unitIndex, ident⟩,
    fun i j => ⟨prod i j, comp i j⟩, ?_⟩
  rintro ⟨b,a⟩
  let j : Index := (b, if b then a else ⟨(a : ℂ)⁻¹, inv_ne_zero (nz a)⟩)
  refine ⟨j, ?_⟩
  have e : prod j (b,a) = unitIndex := by
    apply Prod.ext
    · cases b <;> rfl
    · apply Subtype.ext
      cases b <;> simp [prod, j, unitIndex, act, one, nz]
  rw [← (comp j (b,a)).1, ← (comp j (b,a)).2, e]
  exact ident

end Counterexample

open Counterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_252659_c2.main) := by
  intro h
  obtain ⟨f, hf, eq⟩ := h X (fun _ => chart) atlas Index mob act actions
  have fix := eq (true, one) one
  have r : act (true, one) one = one := by
    apply Subtype.ext
    simp [act, one]
  rw [r] at fix
  obtain ⟨w, hw, hw0⟩ : ∃ w : ℂ, f one = some w ∧ w ≠ 0 := by
    cases he : f one with
    | none => simp [he, mob] at fix
    | some w =>
      refine ⟨w, rfl, ?_⟩
      intro e
      subst w
      simp [he, mob] at fix
  have form (x : X) : f x = some (conj (x : ℂ) * w) := by
    have t := eq (false, x) one
    have xr : act (false, x) one = x := by
      apply Subtype.ext
      simp [act, one]
    rw [xr, hw] at t
    exact t
  obtain ⟨u, du, hu | ⟨zero, hu⟩⟩ := hf one
  · apply anti
    apply (du.div_const w).congr_of_eventuallyEq
    filter_upwards [hu, local_inv one] with z hz ez
    rw [form, ez] at hz
    change conj z = u z / w
    rw [← Option.some.inj hz, mul_div_cancel_right₀ _ hw0]
  · have p := hu.self_of_nhds
    rw [chart.left_inv (src one), hw, zero, if_pos rfl] at p
    contradiction
