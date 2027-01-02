import OMAStatements.S_mo_337009_c2

open OMA.S_mo_337009_c2
open Set

noncomputable section
namespace Punctures

/- 反例取射影直线中的开集 X = ℂ 不含原点的部分，D 为单点 {-1}。 -/
abbrev Star := {z : ℂ // z ≠ 0}
def puncture : Star := ⟨-1, by norm_num⟩
def D : Set Star := {puncture}
def line (z : ℂ) (i : Fin 2) : ℂ := if i = 0 then 1 else z
def v (x : Star) := line x.val

lemma line_one (z : ℂ) : line z 1 = z := rfl
lemma line_eq {z w : ℂ} : line z = line w ↔ z = w :=
  ⟨fun h => congrFun h 1, congrArg line⟩

lemma in_patch (x : Star) : x ∈ patch v 0 := one_ne_zero
lemma coord_eq (x : Star) : coord v 0 x = line x.val := by
  funext j
  exact div_one _

lemma mem_D (x : Star) : x ∈ D ↔ x.val = -1 := Subtype.ext_iff

lemma line_diff : Differentiable ℂ line := by
  apply differentiable_pi.mpr
  intro i
  fin_cases i
  · exact differentiable_const _
  · exact differentiable_id

lemma locus (i : Fin 2) (c : ℂ) : algebraic {w : Fin 2 → ℂ | w i = c} := by
  refine ⟨{MvPolynomial.X i - MvPolynomial.C c}, ?_⟩
  intro w
  simp [sub_eq_zero]

lemma chart : projectiveChart v D 0 := by
  refine ⟨?_, ?_, {w | w 0 = 1}, {w | w 1 = 0}, {w | w 1 = -1},
    locus 0 1, locus 1 0, locus 1 (-1), ?_, ?_⟩
  · rw [show patch v 0 = univ from eq_univ_of_forall in_patch]
    exact isOpen_univ
  · simp_rw [coord_eq]
    apply Topology.IsEmbedding.of_comp (g := fun w : Fin 2 → ℂ => w 1)
      (line_diff.continuous.comp (continuous_subtype_val.comp continuous_subtype_val))
      (continuous_apply 1)
    exact Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal
  · ext w
    constructor
    · rintro ⟨x, -, rfl⟩
      rw [coord_eq]
      exact ⟨rfl, x.property⟩
    · rintro ⟨h, hn⟩
      refine ⟨⟨w 1, hn⟩, in_patch _, ?_⟩
      rw [coord_eq]
      funext i
      fin_cases i
      · exact Eq.symm h
      · rfl
  · intro x _
    rw [coord_eq]
    exact mem_D x

lemma image_D (z : ℂ) : line z ∈ coord v 0 '' (patch v 0 ∩ D) ↔ z = -1 := by
  constructor
  · rintro ⟨y, ⟨_, hy⟩, e⟩
    rw [coord_eq, line_eq] at e
    exact e.symm.trans ((mem_D y).mp hy)
  · rintro rfl
    exact ⟨puncture, ⟨in_patch _, rfl⟩, coord_eq _⟩

lemma local_param (x : Star) : ∃ U f, adapted v D 0 x 0 U f := by
  let f : Model 0 → Fin 2 → ℂ := fun u => line (u.1 + x.val)
  let g : (Fin 2 → ℂ) → Model 0 := fun w => (w 1 - x.val, 0)
  let V : Set (Fin 2 → ℂ) := {w | w 1 ≠ 0} ∩ {w | x ∈ D ∨ w 1 ≠ -1}
  have d : Differentiable ℂ f :=
    line_diff.comp (differentiable_fst.add_const x.val)
  have dg : Differentiable ℂ g := by unfold g; fun_prop
  have vo : IsOpen V := by
    refine (isOpen_ne_fun (continuous_apply 1) continuous_const).inter ?_
    change IsOpen ({_w : Fin 2 → ℂ | x ∈ D} ∪ {w | w 1 ≠ -1})
    exact (isOpen_const).union (isOpen_ne_fun (continuous_apply 1) continuous_const)
  have fx : f 0 = coord v 0 x := by simp [f, coord_eq]
  refine ⟨f ⁻¹' V, f, in_patch _, vo.preimage d.continuous, ?_, fx, d.differentiableOn,
    V, g, vo, dg.differentiableOn, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mem_preimage, fx, coord_eq]
    exact ⟨x.property, by rw [mem_D]; exact em _⟩
  · intro u hu
    exact ⟨hu, ⟨⟨u.1 + x.val, hu.1⟩, in_patch _, coord_eq _⟩⟩
  · rintro _ ⟨hw, y, _, rfl⟩
    rw [mem_preimage, show f (g (coord v 0 y)) = coord v 0 y by
      simp [coord_eq, f, g, line_one]]
    exact hw
  · intro u _
    exact Prod.ext (add_sub_cancel_right _ _) (Subsingleton.elim _ _)
  · rintro _ ⟨_, y, _, rfl⟩
    simp [coord_eq, f, g, line_one]
  · intro u hu
    rw [image_D]
    constructor
    · intro e
      have hx : x ∈ D := hu.2.resolve_right (not_not.mpr e)
      exact ⟨hx, add_right_cancel (e.trans (by rw [zero_add, (mem_D x).mp hx]))⟩
    · rintro ⟨hx, h⟩
      rw [h, zero_add, (mem_D x).mp hx]

abbrev expStar : C(ℂ, Star) := ⟨_, Complex.isCoveringMap_exp.continuous⟩

lemma geometry : logSmoothPair v D 0 := by
  refine ⟨Function.Surjective.connectedSpace (f := expStar) ?_ expStar.continuous,
    isConnected_singleton, ?_⟩
  · intro z
    exact ⟨Complex.log z.val, Subtype.ext (Complex.exp_log z.property)⟩
  · intro x
    obtain ⟨U, f, h⟩ := local_param x
    exact ⟨0, U, f, chart, h⟩

/- 把指数覆盖限制到补空间，得到 Y 到补空间的覆盖。由覆盖诱导的单射将
π₁(Y, 0) 嵌入所考察的核，因为到 X 的复合映射经过单连通的 ℂ。 -/
abbrev Y := ↥(expStar ⁻¹' Dᶜ)
def origin : Y := ⟨0, fun h => by
  have he : Complex.exp 0 = -1 := (mem_D _).mp h
  norm_num at he⟩

def cover : C(Y, ↥(Dᶜ)) := ⟨_, Complex.isCoveringMap_exp.restrictPreimage Dᶜ |>.continuous⟩
def forget : C(Y, ℂ) := ⟨Subtype.val, continuous_subtype_val⟩

lemma into_kernel (l : FundamentalGroup Y origin) :
    FundamentalGroup.map cover origin l ∈
      (FundamentalGroup.map (inclusion D) (cover origin)).ker := by
  apply MonoidHom.mem_ker.mpr
  have h : FundamentalGroup.map forget origin l = 1 := Subsingleton.elim _ _
  change (l.toPath.map cover).map (inclusion D) = _
  rw [← Path.Homotopic.Quotient.map_comp]
  change l.toPath.map (expStar.comp forget) = _
  rw [Path.Homotopic.Quotient.map_comp]
  change FundamentalGroup.map expStar (forget origin) (FundamentalGroup.map forget origin l) = _
  rw [h, map_one]
  rfl

lemma cyclic_upstairs (h : IsCyclic (FundamentalGroup.map (inclusion D) (cover origin)).ker) :
    IsCyclic (FundamentalGroup Y origin) := by
  let j := (FundamentalGroup.map cover origin).codRestrict _ into_kernel
  apply isCyclic_of_injective j
  intro l k e
  exact (Complex.isCoveringMap_exp.restrictPreimage Dᶜ).injective_path_homotopic_map
    origin origin (congrArg Subtype.val e)

open Complex
open scoped Real

structure Center where
  z : ℂ
  hole : exp z = -1
  size : ‖z‖ = π

lemma Center.ne (a : Center) : a.z ≠ 0 :=
  norm_pos_iff.mp (a.size.symm ▸ Real.pi_pos : 0 < ‖a.z‖)

def pos : Center := ⟨π * I, exp_pi_mul_I, by simp [Real.pi_pos.le]⟩
def neg : Center := ⟨-(π * I), by rw [exp_neg, exp_pi_mul_I]; norm_num,
  by rw [norm_neg]; exact pos.size⟩

def turn (t : unitInterval) : ℂ := 2 * π * I * (t.val : ℂ)
def unit (t : unitInterval) := exp (turn t)

lemma turn_cont : Continuous turn := by unfold turn; fun_prop
lemma unit_cont : Continuous unit := continuous_exp.comp turn_cont
@[simp] lemma turn_zero : turn 0 = 0 := by simp [turn]
@[simp] lemma turn_one : turn 1 = 2 * π * I := by simp [turn]
@[simp] lemma unit_zero : unit 0 = 1 := by simp [unit]
@[simp] lemma unit_one : unit 1 = 1 := by simp [unit, exp_two_pi_mul_I]

lemma unit_norm (t : unitInterval) : ‖unit t‖ = 1 := by
  unfold unit turn
  rw [mul_right_comm _ I, norm_exp]
  simp

lemma avoids (a : Center) (t : unitInterval) : exp (a.z * (1 - unit t)) ≠ -1 := by
  rw [← a.hole]
  intro e
  obtain ⟨n, h⟩ := exp_eq_exp_iff_exists_int.mp e
  have eq : -(a.z * unit t) = (n : ℂ) * (2 * π * I) := by
    linear_combination h
  have hn := congrArg norm eq
  rw [norm_neg, norm_mul, a.size, unit_norm, mul_one, norm_mul, norm_intCast,
    norm_mul, norm_I, mul_one, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos] at hn
  norm_num at hn
  have na : (1 : ℝ) = |(n : ℝ)| * 2 := by
    apply mul_right_cancel₀ Real.pi_ne_zero
    rw [one_mul, mul_assoc]
    exact hn
  have ni : (1 : ℤ) = |n| * 2 := by exact_mod_cast na
  omega

def around (a : Center) : Path origin origin where
  toFun t := ⟨a.z * (1 - unit t), fun h => avoids a t ((mem_D _).mp h)⟩
  continuous_toFun := by
    exact (continuous_const.mul (continuous_const.sub unit_cont)).subtype_mk _
  source' := Subtype.ext (by change a.z * (1 - unit 0) = 0; simp)
  target' := Subtype.ext (by change a.z * (1 - unit 1) = 0; simp)

def observe (a : Center) : C(Y, Star) where
  toFun y := ⟨1 - y.val / a.z, by
    intro h
    have he : y.val = a.z := by
      simpa using (div_eq_iff a.ne).mp (sub_eq_zero.mp h).symm
    apply y.property
    apply (mem_D _).mpr
    change exp y.val = -1
    rw [he, a.hole]⟩
  continuous_toFun := by fun_prop

/- 利用指数覆盖的单值作用计算绕数。目标群为指数覆盖的覆盖变换群，
采用与基点环路合成次序相容的乘法记号。 -/
abbrev Deck := (Multiplicative (AddSubgroup.zmultiples (2 * π * I)))ᵐᵒᵖ

def initial (a : Center) : ↥(expStar ⁻¹' {observe a origin}) :=
  ⟨0, Subtype.ext (by change exp 0 = 1 - 0 / a.z; simp)⟩

def winding (a : Center) : FundamentalGroup Y origin →* Deck :=
  (isAddQuotientCoveringMap_exp.fundamentalGroupToMulOpposite
    (x := observe a origin) (initial a)).comp (FundamentalGroup.map (observe a) origin)

def loop (b : Center) : FundamentalGroup Y origin :=
  FundamentalGroup.fromPath (.mk (around b))

lemma winding_test (a b : Center) {w : ℂ} (p : Path 0 w)
    (hp : ∀ t, exp (p t) = (observe a (around b t)).val) :
    winding a (loop b) = 1 ↔ w = 0 := by
  have hw : expStar w = observe a origin := by
    apply Subtype.ext
    change exp w = (observe a origin).val
    simpa using hp 1
  let last : ↥(expStar ⁻¹' {observe a origin}) := ⟨w, hw⟩
  let γ := FundamentalGroup.map (observe a) origin (loop b)
  have hm : isCoveringMap_exp.monodromy γ.toPath (initial a) = last := by
    apply isCoveringMap_exp.monodromy_eq_of_map_eq
      (ex := initial a) (ey := last) (Path.Homotopic.Quotient.mk p)
    change (Path.Homotopic.Quotient.mk p).map expStar =
      ((Path.Homotopic.Quotient.mk (around b)).map (observe a)).cast _ _
    erw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_map,
      ← Path.Homotopic.Quotient.mk_cast]
    apply congrArg Path.Homotopic.Quotient.mk
    ext t
    exact hp t
  change isAddQuotientCoveringMap_exp.fundamentalGroupToMulOpposite
    (x := observe a origin) (initial a) γ = 1 ↔ _
  erw [isAddQuotientCoveringMap_exp.fundamentalGroupToMulOpposite_eq_one_iff]
  change isCoveringMap_exp.monodromy γ.toPath (initial a) = initial a ↔ _
  rw [hm]
  exact Subtype.ext_iff

lemma winding_self (a : Center) : winding a (loop a) ≠ 1 := by
  let p : Path (0 : ℂ) (2 * π * I) :=
    ⟨⟨turn, turn_cont⟩, turn_zero, turn_one⟩
  have hp : ∀ t, exp (p t) = (observe a (around a t)).val := by
    intro t
    change unit t = 1 - a.z * (1 - unit t) / a.z
    rw [mul_div_cancel_left₀ _ a.ne, sub_sub_cancel]
  rw [Ne, winding_test a a p hp]
  exact mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero

lemma right_half (t : unitInterval) : 0 < (2 - unit t).re := by
  have h := (re_le_norm (unit t)).trans_eq (unit_norm t)
  rw [sub_re]
  norm_num
  linarith

lemma winding_other : winding pos (loop neg) = 1 := by
  have hc : Continuous (fun t => log (2 - unit t)) :=
    (continuous_const.sub unit_cont).clog (fun t => mem_slitPlane_iff.mpr (.inl (right_half t)))
  let p : Path (0 : ℂ) 0 :=
    ⟨⟨_, hc⟩, by change log (2 - unit 0) = 0; rw [unit_zero]; norm_num,
      by change log (2 - unit 1) = 0; rw [unit_one]; norm_num⟩
  apply (winding_test pos neg p ?_).mpr rfl
  intro t
  change exp (log (2 - unit t)) = 1 - (-pos.z) * (1 - unit t) / pos.z
  have hn : 2 - unit t ≠ 0 := fun h => by
    have := right_half t
    rw [h, zero_re] at this
    exact lt_irrefl _ this
  rw [exp_log hn, neg_mul, neg_div, mul_div_cancel_left₀ _ pos.ne]
  ring

/- 两条环路分别绕 πi 和 -πi。若基本群循环，则到无挠群的非平凡同态必单射。
然而第一处的绕数消去第二条环路，第二处的绕数又证明这条环路非平凡。 -/
lemma noncyclic : ¬ IsCyclic (FundamentalGroup Y origin) := by
  intro hc
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := FundamentalGroup Y origin)
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp (hg (loop pos))
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (hg (loop neg))
  have h : winding pos g ≠ 1 := by
    intro e
    apply winding_self pos
    rw [← hn, map_zpow, e, one_zpow]
  have hzero : m = 0 := by
    apply (IsMulTorsionFree.zpow_eq_one_iff_right h).mp
    rw [← map_zpow, hm, winding_other]
  apply winding_self neg
  rw [← hm, hzero, zpow_zero, map_one]

end Punctures

open Punctures

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_337009_c2.main) := by
  intro h
  obtain ⟨f, _, hf⟩ := (h Star 2 0 v D geometry (cover origin)).2
  apply noncyclic
  apply cyclic_upstairs
  rw [hf]
  exact isCyclic_of_surjective f.rangeRestrict f.rangeRestrict_surjective

end
