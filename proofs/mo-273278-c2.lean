import OMAStatements.S_mo_273278_c2

open OMA.S_mo_273278_c2 ContinuousLinearMap
open NormedSpace (inclusionInDoubleDual inclusionInDoubleDualLi)

namespace DirectRange
noncomputable section

variable {𝕜 : Type} [RCLike 𝕜] {A : Type} [NonUnitalNormedRing A] [NormedSpace 𝕜 A]
  {X : Type} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  {Q : Type} [NormedAddCommGroup Q] [NormedSpace 𝕜 Q]

/- 在 E = L(X,Q) 上用预合成反转作用次序，再在 Y = E* 上转置一次。
   从而 X 上的左右作用分别给出 Y 上的左右作用。 -/
def induced (Q : Type) [NormedAddCommGroup Q] [NormedSpace 𝕜 Q]
    (S : A →L[𝕜] X →L[𝕜] X) :
    A →L[𝕜] ((X →L[𝕜] Q) →L[𝕜] 𝕜) →L[𝕜] ((X →L[𝕜] Q) →L[𝕜] 𝕜) :=
  (compL 𝕜 (X →L[𝕜] Q) (X →L[𝕜] Q) 𝕜).flip.comp
    ((compL 𝕜 X X Q).flip.comp S)

lemma induced_apply (S : A →L[𝕜] X →L[𝕜] X) (a : A)
    (y : ((X →L[𝕜] Q) →L[𝕜] 𝕜)) (u : X →L[𝕜] Q) :
    induced Q S a y u = y (u.comp (S a)) := rfl

lemma induced_bimodule (L R : A →L[𝕜] X →L[𝕜] X) (h : IsBimodule L R) :
    IsBimodule (𝕜 := 𝕜) (A := A) (X := (X →L[𝕜] Q) →L[𝕜] 𝕜)
      (induced Q L) (induced Q R) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b y
    ext u
    simp only [induced_apply]
    congr 1
    ext x
    simp only [comp_apply, h.1]
  · intro a b y
    ext u
    simp only [induced_apply]
    congr 1
    ext x
    simp only [comp_apply, h.2.1]
  · intro a b y
    ext u
    simp only [induced_apply]
    congr 1
    ext x
    simp only [comp_apply, h.2.2]

/- 对每个 f ∈ Q*，映射 x ↦ (u ↦ f (u x)) 与双模作用相容。 -/
def point (𝕜 X Q : Type) [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Q] [NormedSpace 𝕜 Q] :
    X →L[𝕜] (Q →L[𝕜] 𝕜) →L[𝕜] ((X →L[𝕜] Q) →L[𝕜] 𝕜) :=
  (compL 𝕜 (X →L[𝕜] Q) Q 𝕜).flip.comp (ContinuousLinearMap.apply 𝕜 Q)

lemma point_action (S : A →L[𝕜] X →L[𝕜] X) (a : A) (x : X) (f : (Q →L[𝕜] 𝕜)) :
    induced Q S a (point 𝕜 X Q x f) = point 𝕜 X Q (S a x) f := by
  ext u
  rfl

/- 将取值于 E 的导子嵌入 E**，应用 amenability，再在上述点值泛函上求值。
   这样只需一次内性，就得到一个有界的 F，而无需开映射定理。 -/
set_option maxHeartbeats 800000 in
lemma factor (ha : Amenable 𝕜 A) (L R : A →L[𝕜] X →L[𝕜] X) (h : IsBimodule L R)
    (B : A →L[𝕜] X →L[𝕜] Q)
    (hB : ∀ a b x, B (a * b) x = B b (R a x) + B a (L b x)) :
    ∃ F : X →L[𝕜] ((Q →L[𝕜] 𝕜) →L[𝕜] 𝕜),
      ∀ a x, F (L a x - R a x) = inclusionInDoubleDual 𝕜 Q (B a x) := by
  let E := X →L[𝕜] Q
  let Y := (E →L[𝕜] 𝕜)
  let D : A →L[𝕜] Y →L[𝕜] 𝕜 := (inclusionInDoubleDual 𝕜 E).comp B
  have hD : ∀ a b y, D (a * b) y = D b (induced Q R a y) + D a (induced Q L b y) := by
    intro a b y
    have e : B (a * b) = (B b).comp (R a) + (B a).comp (L b) := by
      ext x
      exact hB a b x
    change y (B (a * b)) = y ((B b).comp (R a)) + y ((B a).comp (L b))
    rw [e, map_add]
  obtain ⟨φ, hφ⟩ := ha Y _ _ (induced_bimodule (Q := Q) L R h) D hD
  let F := (compL 𝕜 (Q →L[𝕜] 𝕜) Y 𝕜 φ).comp (point 𝕜 X Q)
  refine ⟨F, fun a x => ?_⟩
  rw [map_sub]
  ext f
  have e := hφ a (point 𝕜 X Q x f)
  rw [point_action, point_action] at e
  exact e.symm

variable {T : Type} [NormedAddCommGroup T] [NormedSpace 𝕜 T] [CompleteSpace T]

/- 商映射在纯张量上满足导子恒等式，因为两边经 d 映射后相等。 -/
omit [CompleteSpace T] in
lemma quotient_identity (L R : A →L[𝕜] X →L[𝕜] X) (h : IsBimodule L R)
    (τ : A →L[𝕜] X →L[𝕜] T) (d : T →L[𝕜] X)
    (hd : ∀ a x, d (τ a x) = L a x - R a x) (a b : A) (x : X) :
    d.ker.mkQL (τ (a * b) x) =
      d.ker.mkQL (τ b (R a x)) + d.ker.mkQL (τ a (L b x)) := by
  rw [← map_add]
  apply (Submodule.Quotient.eq d.ker).mpr
  change d (τ (a * b) x - (τ b (R a x) + τ a (L b x))) = 0
  rw [map_sub, map_add, hd, hd, hd, h.1, h.2.1, h.2.2]
  abel

/- F ∘ d 与商映射进入双对偶后的复合相同，故商上的单射有下界。 -/
lemma closed_of_factor (d : T →L[𝕜] X) [IsClosed (d.ker : Set T)]
    {Z : Type} [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]
    (F : X →L[𝕜] Z) (J : (T ⧸ d.ker) →ₗᵢ[𝕜] Z)
    (hF : F.comp d = J.toContinuousLinearMap.comp d.ker.mkQL) :
    IsClosed (Set.range d) := by
  let j := d.ker.liftQL d le_rfl
  have onto : Function.Surjective d.ker.mkQL := d.ker.mkQ_surjective
  have hj : AntilipschitzWith ‖F‖₊ j := by
    apply j.antilipschitz_of_bound
    intro q
    obtain ⟨t, rfl⟩ := onto q
    change ‖d.ker.mkQL t‖ ≤ ‖F‖ * ‖d t‖
    calc
      _ = ‖J (d.ker.mkQL t)‖ := (J.norm_map _).symm
      _ = ‖F (d t)‖ := congrArg norm (DFunLike.congr_fun hF t).symm
      _ ≤ _ := F.le_opNorm _
  have hr : Set.range d = Set.range j := by
    ext x
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨d.ker.mkQL t, rfl⟩
    · rintro ⟨q, rfl⟩
      obtain ⟨t, rfl⟩ := onto q
      exact ⟨t, rfl⟩
  rw [hr]
  exact hj.isClosed_range j.uniformContinuous

end
end DirectRange

open DirectRange

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_273278_c2.main := by
  intro 𝕜 _ A _ _ _ _ ha X _ _ _ L R h T _ _ _ τ hτ
  obtain ⟨d, hd, _, _⟩ := hτ.2 X (L - R)
  change ∀ a x, d (τ a x) = L a x - R a x at hd
  refine ⟨d, hd, ?_⟩
  have : IsClosed (d.ker : Set T) := d.isClosed_ker
  let Q := T ⧸ d.ker
  let B : A →L[𝕜] X →L[𝕜] Q := (compL 𝕜 X T Q d.ker.mkQL).comp τ
  obtain ⟨F, hF⟩ := factor ha L R h B (quotient_identity L R h τ d hd)
  refine closed_of_factor d (Z := (Q →L[𝕜] 𝕜) →L[𝕜] 𝕜) F (inclusionInDoubleDualLi 𝕜) ?_
  let J := inclusionInDoubleDual 𝕜 Q
  obtain ⟨g, _, _, uniq⟩ := hτ.2 ((Q →L[𝕜] 𝕜) →L[𝕜] 𝕜) ((compL 𝕜 X Q _ J).comp B)
  refine (uniq (F.comp d) ?_).trans (uniq (J.comp d.ker.mkQL) ?_).symm
  · intro a x
    rw [comp_apply, hd]
    exact hF a x
  · intro a x
    rfl
