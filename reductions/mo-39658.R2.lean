import OMAStatements.S_mo_39658
import Mathlib

/-!
# A two-sector walk criterion for the Burnside Laplacian

Reduce maximality to tests on scalar square-summable functions. The
matrix-coefficient argument needs only the identity column of a self-adjoint
operator. It does not assume convergence on all vectors or bounds on the
approximating polynomials.
-/
-- Credit: @kumagi
-- The kernel criterion was suggested in @alinamuliak’s notes on MO 39658.
-- For the double-centralizer setup see also @para1lel, PR #260639.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/260639

namespace OMA.R_mo_39658_R2
open OMA.S_mo_39658
open scoped InnerProductSpace ComplexConjugate
open scoped Classical

variable {G : Type} [Group G]

set_option maxHeartbeats 800000 in
lemma reindex {G : Type} (σ : Equiv.Perm G) :
    ∃ U : L2 G →L[ℂ] L2 G, ∀ (f : L2 G) (h : G), U f h = f (σ h) := by
  have hp : 0 < (2 : ENNReal).toReal := by norm_num
  let U : L2 G →ₗᵢ[ℂ] L2 G :=
    { toFun := fun f => ⟨fun h => f (σ h), memℓp_gen <|
        (σ.summable_iff (f := fun i => ‖f i‖ ^ (2 : ENNReal).toReal)).mpr
          (Memℓp.summable hp (lp.memℓp f))⟩
      map_add' := fun _ _ => lp.ext rfl
      map_smul' := fun _ _ => lp.ext rfl
      norm_map' := by
        intro f
        rw [lp.norm_eq_tsum_rpow hp, lp.norm_eq_tsum_rpow hp f]
        exact congrArg (fun r : ℝ => r ^ (1 / (2 : ENNReal).toReal))
          (σ.tsum_eq fun h => ‖f h‖ ^ (2 : ENNReal).toReal) }
  exact ⟨U.toContinuousLinearMap, fun _ _ => rfl⟩

lemma leftPair (g : G) :
    ∃ U : L2 G →L[ℂ] L2 G, IsLeftTranslation g U ∧ IsLeftTranslation g⁻¹ (star U) := by
  obtain ⟨U, hu⟩ := reindex (Equiv.mulLeft g⁻¹)
  obtain ⟨V, hv⟩ := reindex (Equiv.mulLeft g)
  change ∀ (f : L2 G) (h : G), U f h = f (g⁻¹ * h) at hu
  change ∀ (f : L2 G) (h : G), V f h = f (g * h) at hv
  have h : star U = V := by
    apply ContinuousLinearMap.ext
    intro f
    apply ext_inner_right ℂ
    intro x
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left,
      lp.inner_eq_tsum, lp.inner_eq_tsum, ← (Equiv.mulLeft g).tsum_eq
        (fun i => ⟪f i, U x i⟫_ℂ)]
    simp only [hu, hv, show ∀ h, Equiv.mulLeft g h = g * h from fun _ => rfl, inv_mul_cancel_left]
  refine ⟨U, hu, ?_⟩
  rw [h, IsLeftTranslation, inv_inv]
  exact hv

variable [DecidableEq G]

lemma rightShift (g : G) :
    ∃ R : L2 G →L[ℂ] L2 G,
      (∀ (f : L2 G) (h : G), R f h = f (h * g⁻¹)) ∧
      R (lp.single 2 1 1) = lp.single 2 g 1 ∧
      ∀ X ∈ groupVN G, Commute R X := by
  obtain ⟨R, hr⟩ := reindex (Equiv.mulRight g⁻¹)
  change ∀ (f : L2 G) (h : G), R f h = f (h * g⁻¹) at hr
  refine ⟨R, hr, ?_, ?_⟩
  · apply lp.ext
    funext h
    simp only [hr, lp.single_apply, Pi.single_apply, mul_inv_eq_one]
  · intro X hx
    apply hx R
    rintro U ⟨a, ha⟩
    apply ContinuousLinearMap.ext
    intro v
    apply lp.ext
    funext i
    simp only [mul_apply_eq_comp, ha v, ha (R v), hr,
      mul_assoc]

lemma delta_ext {G : Type} [DecidableEq G] {A B : L2 G →L[ℂ] L2 G}
    (h : ∀ i : G, A (lp.single 2 i 1) = B (lp.single 2 i 1)) : A = B := by
  apply lp.ext_continuousLinearMap (by norm_num : (2 : ENNReal) ≠ ⊤)
  intro i
  apply ContinuousLinearMap.ext
  intro z
  change A (lp.single 2 i z) = B (lp.single 2 i z)
  have hz : lp.single (E := fun _ : G => ℂ) 2 i z = z • lp.single 2 i 1 := by
    rw [← lp.single_smul, smul_eq_mul, mul_one]
  rw [hz, map_smul, map_smul, h]

lemma column {X : L2 G →L[ℂ] L2 G} (hx : X ∈ groupVN G) (i j : G) :
    X (lp.single 2 i 1) j = X (lp.single 2 1 1) (j * i⁻¹) := by
  obtain ⟨R, hr, hd, hc⟩ := rightShift i
  rw [← hd, ← hr]
  exact congrArg (fun A : L2 G →L[ℂ] L2 G => A (lp.single 2 1 1) j) (hc X hx).symm.eq

lemma hermitian {X : L2 G →L[ℂ] L2 G} (hx : X ∈ groupVN G) (hs : star X = X) (i : G) :
    X (lp.single 2 1 1) i = conj (X (lp.single 2 1 1) i⁻¹) := by
  have h := ContinuousLinearMap.adjoint_inner_left X
    (lp.single 2 1 1) (lp.single 2 i 1)
  rw [← ContinuousLinearMap.star_eq_adjoint, hs, lp.inner_single_right, lp.inner_single_left,
    column hx i 1, one_mul] at h
  simpa [RCLike.inner_apply] using h.symm

/-- A one-column criterion. Moving the self-adjoint powers to the other
side of the inner product avoids applying a sequence of operators to
a vector outside the cyclic subspace. -/
lemma matrix_test {T X : L2 G →L[ℂ] L2 G}
    (ht : T ∈ groupVN G) (hst : star T = T)
    (hx : X ∈ groupVN G) (hsx : star X = X)
    (h : X (lp.single 2 1 1) ∈
      closure (Submodule.span ℝ (Set.range fun n : ℕ => (T ^ n) (lp.single 2 1 1)) :
        Set (L2 G))) :
    X ∈ Set.centralizer (Set.centralizer {T}) := by
  intro Y hy
  have hc : Commute T Y := hy T rfl
  apply delta_ext
  intro i
  apply lp.ext
  funext j
  obtain ⟨A, _, ha, ca⟩ := rightShift i
  obtain ⟨B, _, hb, cb⟩ := rightShift j
  let d : L2 G := lp.single 2 1 1
  let P := fun v : L2 G => ⟪B d, Y (A v)⟫_ℂ = ⟪B v, Y (A d)⟫_ℂ
  have test (Z : L2 G →L[ℂ] L2 G) (hs : star Z = Z)
      (ha' : Commute A Z) (hb' : Commute B Z) :
      P (Z d) ↔ ⟪B d, Y (Z (A d))⟫_ℂ = ⟪B d, Z (Y (A d))⟫_ℂ := by
    have hmove := ContinuousLinearMap.adjoint_inner_left Z (Y (A d)) (B d)
    rw [← ContinuousLinearMap.star_eq_adjoint, hs] at hmove
    unfold P
    rw [← mul_apply_eq_comp A Z, ha'.eq, mul_apply_eq_comp, ← mul_apply_eq_comp B,
      hb'.eq, mul_apply_eq_comp, hmove]
  have hclosed : IsClosed {v | P v} := by
    unfold P
    exact isClosed_eq (by fun_prop) (by fun_prop)
  have hx' : P (X d) := by
    apply closure_minimal _ hclosed h
    intro v hv
    change P v
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨n, rfl⟩ := hv
      apply (test (T ^ n) (by rw [star_pow, hst]) ((ca T ht).pow_right n)
        ((cb T ht).pow_right n)).mpr
      rw [← mul_apply_eq_comp Y, (hc.pow_left n).symm.eq, mul_apply_eq_comp]
    | zero => simp [P]
    | add a b _ _ h₁ h₂ =>
      unfold P at *
      rw [map_add, map_add, map_add, inner_add_right, inner_add_left, h₁, h₂]
    | smul r v _ hv =>
      unfold P at *
      have hr : r • v = (r : ℂ) • v := by
        apply lp.ext
        funext g
        simp only [lp.coeFn_smul, Pi.smul_apply, Complex.real_smul, smul_eq_mul]
      rw [hr, map_smul, map_smul, map_smul, inner_smul_left,
        inner_smul_right, Complex.conj_ofReal, hv]
  have eq := (test X hsx (ca X hx) (cb X hx)).mp hx'
  unfold d at eq
  rw [ha, hb, lp.inner_single_left, lp.inner_single_left] at eq
  simpa [RCLike.inner_apply, mul_apply_eq_comp] using eq

/-- The inversion-odd sector of the left-minus-right walk has zero kernel. -/
def H1 : Prop :=
  let a : Burnside := PresentedGroup.of 0
  let b : Burnside := PresentedGroup.of 1
  ∀ f : L2 Burnside, (∀ g, f (a⁻¹ * g) + f (a * g) + f (b⁻¹ * g) + f (b * g) =
      f (g * a⁻¹) + f (g * a) + f (g * b⁻¹) + f (g * b)) →
    (∀ g, f g⁻¹ = -f g) → f = 0

/-- In the real inversion-even sector every solution can be approximated
in square norm by real linear combinations of walk-count vectors. -/
def H2 : Prop :=
  let a : Burnside := PresentedGroup.of 0
  let b : Burnside := PresentedGroup.of 1
  ∀ w : ℕ → L2 Burnside, w 0 = lp.single 2 1 1 →
    (∀ n g, w (n+1) g = w n (a⁻¹ * g) + w n (a * g) + w n (b⁻¹ * g) + w n (b * g)) →
    ∀ f : L2 Burnside, (∀ g, f (a⁻¹ * g) + f (a * g) + f (b⁻¹ * g) + f (b * g) =
      f (g * a⁻¹) + f (g * a) + f (g * b⁻¹) + f (g * b)) →
    (∀ g, f g⁻¹ = f g) → (∀ g, conj (f g) = f g) →
    f ∈ closure (Submodule.span ℝ (Set.range w) : Set (L2 Burnside))

lemma translate_delta {g : G} {U : L2 G →L[ℂ] L2 G} (hu : IsLeftTranslation g U) :
    U (lp.single 2 1 1) = lp.single 2 g 1 := by
  apply lp.ext
  funext h
  rw [hu]
  simp only [lp.single_apply, Pi.single_apply, inv_mul_eq_one, eq_comm (a := g)]

lemma symmetric (ho : H1) (f : L2 Burnside)
    (hf : let a : Burnside := PresentedGroup.of 0
          let b : Burnside := PresentedGroup.of 1
          ∀ g, f (a⁻¹ * g) + f (a * g) + f (b⁻¹ * g) + f (b * g) =
            f (g * a⁻¹) + f (g * a) + f (g * b⁻¹) + f (g * b)) :
    ∀ g, f g⁻¹ = f g := by
  obtain ⟨J, hj⟩ := reindex (Equiv.inv Burnside)
  change ∀ (v : L2 Burnside) (g : Burnside), J v g = v g⁻¹ at hj
  have hz : J f - f = 0 := by
    apply ho
    · intro g
      simp only [lp.coeFn_sub, Pi.sub_apply, hj, mul_inv_rev, inv_inv]
      linear_combination -hf g⁻¹ - hf g
    · intro g
      simp only [lp.coeFn_sub, Pi.sub_apply, hj, inv_inv, neg_sub]
  intro g
  rw [← hj, sub_eq_zero.mp hz]

lemma single_column (ho : H1) (he : H2)
    (U V W Z : L2 Burnside →L[ℂ] L2 Burnside)
    (hu : IsLeftTranslation (PresentedGroup.of 0 : Burnside) U)
    (hv : IsLeftTranslation (PresentedGroup.of 0 : Burnside)⁻¹ V)
    (hw : IsLeftTranslation (PresentedGroup.of 1 : Burnside) W)
    (hz : IsLeftTranslation (PresentedGroup.of 1 : Burnside)⁻¹ Z) :
    let T := U + V + W + Z
    ∀ X ∈ groupVN Burnside, star X = X → Commute T X →
      X (lp.single 2 1 1) ∈ closure (Submodule.span ℝ
        (Set.range fun n : ℕ => (T ^ n) (lp.single 2 1 1)) : Set (L2 Burnside)) := by
  intro T X hx hs hc
  let d : L2 Burnside := lp.single 2 1 1
  let f := X d
  let a : Burnside := PresentedGroup.of 0
  let b : Burnside := PresentedGroup.of 1
  have action (v : L2 Burnside) (g : Burnside) :
      T v g = v (a⁻¹ * g) + v (a * g) + v (b⁻¹ * g) + v (b * g) := by
    simp only [T, add_apply, lp.coeFn_add, Pi.add_apply]
    rw [hu, hv, hw, hz, inv_inv, inv_inv]
  have eq : ∀ g, f (a⁻¹ * g) + f (a * g) + f (b⁻¹ * g) + f (b * g) =
      f (g * a⁻¹) + f (g * a) + f (g * b⁻¹) + f (g * b) := by
    intro g
    rw [← action, show T f = X (T d) from congrArg
      (fun A : L2 Burnside →L[ℂ] L2 Burnside => A d) hc.eq]
    simp only [T, add_apply, d, translate_delta hu, translate_delta hv,
      translate_delta hw, translate_delta hz, map_add, lp.coeFn_add, Pi.add_apply,
      column hx _ g, inv_inv]
    rfl
  have sy := symmetric ho f eq
  apply he (fun n => (T ^ n) d) (by simp [d]) _ f eq sy
  · intro g
    rw [← sy g]
    exact (hermitian hx hs g).symm.trans (sy g).symm
  · intro n g
    rw [pow_succ', mul_apply_eq_comp]
    exact action _ _

/-- Testing the self-adjoint part suffices for any abelian extension. -/
lemma star_test {G : Type} [Group G] {T : L2 G →L[ℂ] L2 G}
    (ht : T ∈ groupVN G) (hs : star T = T)
    (test : ∀ X ∈ groupVN G, star X = X → Commute T X →
      X ∈ Set.centralizer (Set.centralizer {T})) :
    IsMASA (Set.centralizer (Set.centralizer {T})) (groupVN G) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · refine ⟨StarSubalgebra.centralizer ℂ (StarSubalgebra.centralizer ℂ
      ({T} : Set (L2 G →L[ℂ] L2 G)) : Set (L2 G →L[ℂ] L2 G)), ?_⟩
    rw [StarSubalgebra.coe_centralizer_centralizer, Set.star_singleton, hs, Set.union_self]
  · exact Set.centralizer_centralizer_comm_of_comm
      (by rintro x (rfl : x = T) y (rfl : y = x); rfl)
  · intro X hx Y hy
    exact hx Y (by rintro Z (rfl : Z = T); exact (ht Y hy).symm)
  · rintro B ⟨⟨A, rfl⟩, hab⟩ hTA hAM X hX
    have htA : T ∈ A := hTA (Set.subset_centralizer_centralizer (Set.mem_singleton T))
    have claim (Z : L2 G →L[ℂ] L2 G) (hz : Z ∈ A) (hzs : star Z = Z) :=
      test Z (hAM hz) hzs (hab T htA Z hz)
    have h₁ := claim (X + star X) (A.add_mem hX (A.star_mem' hX)) (by simp [add_comm])
    have h₂ := claim (Complex.I • (X - star X))
      (A.smul_mem (A.sub_mem hX (A.star_mem' hX)) Complex.I)
      (by simp [star_smul, neg_smul, smul_sub]; abel)
    intro Y hy
    have c₁ : Commute Y (X + star X) := h₁ Y hy
    have c₂ : Commute Y (Complex.I • (X - star X)) := h₂ Y hy
    have c₃ := c₂.smul_right (-Complex.I)
    rw [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul] at c₃
    have c := (c₁.add_right c₃).smul_right ((2 : ℂ)⁻¹)
    rw [show X + star X + (X - star X) = (2 : ℂ) • X by rw [two_smul]; abel,
      inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0)] at c
    exact c.eq

theorem main : H1 → H2 → type_of% @OMA.S_mo_39658.main := by
  intro ho he
  obtain ⟨U, hu, hv⟩ := leftPair (PresentedGroup.of 0 : Burnside)
  obtain ⟨W, hw, hz⟩ := leftPair (PresentedGroup.of 1 : Burnside)
  refine ⟨U, star U, W, star W, hu, hv, hw, hz, ?_⟩
  let T := U + star U + W + star W
  have hs : star T = T := by simp only [T, star_add, star_star]; abel
  have ht : T ∈ groupVN Burnside := by
    intro Y hy
    have c (g : Burnside) (A : L2 Burnside →L[ℂ] L2 Burnside) (ha : IsLeftTranslation g A) :
        Commute Y A := Eq.symm (hy A ⟨g, ha⟩)
    exact ((((c _ _ hu).add_right (c _ _ hv)).add_right (c _ _ hw)).add_right (c _ _ hz)).eq
  apply star_test ht hs
  intro X hx hsx hc
  exact matrix_test ht hs hx hsx (single_column ho he _ _ _ _ hu hv hw hz X hx hsx hc)

end OMA.R_mo_39658_R2

