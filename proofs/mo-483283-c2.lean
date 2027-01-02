import OMAStatements.S_mo_483283_c2
open OMA.S_mo_483283_c2 MeasureTheory Filter Topology TensorProduct
noncomputable section
namespace Resolution

variable {V W : Vec}

/- Alternating insertion of the unit, starting with the augmentation. -/
def delta (e : V) : ∀ n, tensors V n →ₗ[ℂ] tensors V (n+1)
  | 0 => TensorProduct.mk ℂ V ℂ e
  | n+1 => TensorProduct.mk ℂ V (tensors V (n+1)) e -
      TensorProduct.map (LinearMap.id (R := ℂ) (M := V)) (delta e n)

theorem delta_step (e : V) (n : ℕ) (a : tensors V (n+1)) :
    delta e (n+1) a = e ⊗ₜ[ℂ] a -
      TensorProduct.map (LinearMap.id (R := ℂ) (M := V)) (delta e n) a := by
  rw [delta]
  rfl

theorem square (e : V) (n : ℕ) (a : tensors V n) :
    delta e (n+1) (delta e n a) = 0 := by
  induction n with
  | zero =>
    rw [delta_step]
    change e ⊗ₜ[ℂ] (e ⊗ₜ[ℂ] (a : ℂ)) -
      TensorProduct.map (LinearMap.id (R := ℂ) (M := V)) (delta e 0) (e ⊗ₜ[ℂ] (a : ℂ)) = 0
    rw [map_tmul, LinearMap.id_apply]
    exact sub_self _
  | succ n ih =>
    rw [delta_step, delta_step e n a, map_sub, map_tmul, LinearMap.id_apply, TensorProduct.map_map]
    have hz : (delta e (n+1)).comp (delta e n) = 0 := by
      apply LinearMap.ext
      exact ih
    rw [hz, map_zero_right, LinearMap.zero_apply, sub_zero, ← delta_step, sub_self]

theorem on_step (p : V →ₗ[ℂ] W) (n : ℕ) : onTensors p (n+1) =
    TensorProduct.map p (onTensors p n) := by rw [onTensors]

theorem natural (p : V →ₗ[ℂ] W) (e : V) (n : ℕ) (a : tensors V n) :
    onTensors p (n+1) (delta e n a) = delta (p e) n (onTensors p n a) := by
  induction n with
  | zero =>
    change TensorProduct.map p (onTensors p 0) (e ⊗ₜ[ℂ] (a : ℂ)) = _
    rw [map_tmul]
    rfl
  | succ n ih =>
    rw [delta_step, delta_step, map_sub, on_step p (n+1), map_tmul]
    congr 1
    rw [on_step p n, TensorProduct.map_map, TensorProduct.map_map]
    have hh : (onTensors p (n+1)).comp (delta e n) =
        (delta (p e) n).comp (onTensors p n) := by
      apply LinearMap.ext
      exact ih
    rw [on_step p n] at hh
    rw [hh]
    rfl

theorem onto (p : V →ₗ[ℂ] W) (hp : Function.Surjective p) (n : ℕ) :
    Function.Surjective (onTensors p n) := by
  induction n with
  | zero => exact fun a => ⟨a, rfl⟩
  | succ n ih => exact TensorProduct.map_surjective hp ih

def contract (l : V →ₗ[ℂ] ℂ) (n : ℕ) : tensors V (n+1) →ₗ[ℂ] tensors V n :=
  (TensorProduct.lid ℂ (tensors V n)).toLinearMap.comp
    (TensorProduct.map l LinearMap.id)

theorem contract_pure (l : V →ₗ[ℂ] ℂ) (n : ℕ) (v : V) (a : tensors V n) :
    contract l n (v ⊗ₜ[ℂ] a) = l v • a := by
  simp [contract]

theorem contraction (l : V →ₗ[ℂ] ℂ) (e : V) (hl : l e = 1) (n : ℕ)
    (a : tensors V (n+1)) :
    contract l (n+1) (delta e (n+1) a) = a - delta e n (contract l n a) := by
  rw [delta_step, map_sub, contract_pure, hl, one_smul]
  congr 1
  induction a using TensorProduct.induction_on with
  | zero => simp
  | tmul v a => rw [map_tmul, LinearMap.id_apply, contract_pure, contract_pure, map_smul]
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]

section Global

variable {X E : Type} [TopologicalSpace X] [AddCommGroup E] [Module ℂ E]

def Cutoffs (N : X → Submodule ℂ E) : Prop :=
  ∀ x : X, ∀ U ∈ 𝓝 x, ∃ T : E →ₗ[ℂ] E,
    (∀ y, ∀ a ∈ N y, T a ∈ N y) ∧
    (∀ᶠ y in 𝓝 x, ∀ a, T a - a ∈ N y) ∧
    (∀ y ∉ U, ∀ᶠ z in 𝓝 y, ∀ a, T a ∈ N z)

variable {N : X → Submodule ℂ E}

def pointMap (T : E →ₗ[ℂ] E) : (X → E) →ₗ[ℂ] (X → E) where
  toFun f y := T (f y)
  map_add' _ _ := funext fun _ => map_add T _ _
  map_smul' _ _ := funext fun _ => map_smul T _ _

theorem nextCut (h : Cutoffs N) : Cutoffs (godementNull N) := by
  intro x U hU
  obtain ⟨T, hT, hi, hz⟩ := h x U hU
  refine ⟨pointMap T, ?_, ?_, ?_⟩
  · rintro y f ⟨a, ha⟩
    refine ⟨T a, ?_⟩
    filter_upwards [ha] with z hza
    change T (f z) - T a ∈ N z
    rw [← map_sub]
    exact hT z _ hza
  · filter_upwards [eventually_eventually_nhds.mpr hi] with y hy f
    refine ⟨0, ?_⟩
    filter_upwards [hy] with z hza
    rw [sub_zero]
    exact hza (f z)
  · intro y hy
    filter_upwards [eventually_eventually_nhds.mpr (hz y hy)] with z hza f
    refine ⟨0, ?_⟩
    filter_upwards [hza] with w hw
    rw [sub_zero]
    exact hw (f w)

/- Enlarge the set of points where a representative is correct without
losing any point where it already worked. -/
theorem patch [CompactSpace X] (h : Cutoffs N) : globalLift N := by
  intro f hf
  let P : Set X → Prop := fun S => ∀ a : E, ∃ b : E, ∀ y,
    y ∈ S ∨ f y - a ∈ N y → f y - b ∈ N y
  suffices hP : P Set.univ by
    obtain ⟨b, hb⟩ := hP 0
    exact ⟨b, fun y => hb y (Or.inl trivial)⟩
  refine isCompact_univ.induction_on (p := P) ?_ ?_ ?_ ?_
  · exact fun a => ⟨a, fun _ hy => hy.resolve_left (by simp)⟩
  · intro S T hST hT a
    obtain ⟨b, hb⟩ := hT a
    exact ⟨b, fun y hy => hb y (hy.imp_left (@hST y))⟩
  · intro S T hS hT a
    obtain ⟨b, hb⟩ := hS a
    obtain ⟨c, hc⟩ := hT b
    refine ⟨c, fun y hy => hc y ?_⟩
    rcases hy with (hs | ht) | ha
    · exact Or.inr (hb y (Or.inl hs))
    · exact Or.inl ht
    · exact Or.inr (hb y (Or.inr ha))
  · intro x _
    obtain ⟨u, hu⟩ := hf x
    obtain ⟨T, hT, hi, hz⟩ := h x {y | f y - u ∈ N y} hu
    refine ⟨{y | (∀ a, T a - a ∈ N y) ∧ f y - u ∈ N y},
      mem_nhdsWithin_of_mem_nhds (hi.and hu), ?_⟩
    intro a
    refine ⟨a + T (u-a), ?_⟩
    intro y hy
    rcases hy with ⟨hid, hu'⟩ | ha
    · convert (N y).sub_mem hu' (hid (u-a)) using 1
      abel
    · rw [← sub_sub]
      refine (N y).sub_mem ha ?_
      by_cases hyu : f y - u ∈ N y
      · apply hT
        convert (N y).sub_mem ha hyu using 1
        abel
      · exact (hz y hyu).self_of_nhds _

theorem acyclic [CompactSpace X] (h : Cutoffs N) (k : ℕ) : vanishing k N := by
  induction k generalizing E with
  | zero => exact patch (nextCut h)
  | succ k ih => exact ih (nextCut h)

end Global

/- A cutoff need only act on the first tensor factor. -/
def first (T : V →ₗ[ℂ] V) (n : ℕ) : tensors V (n+1) →ₗ[ℂ] tensors V (n+1) :=
  TensorProduct.map T (LinearMap.id (M := tensors V n) (R := ℂ))

theorem intertwine (p : V →ₗ[ℂ] W) (T : V →ₗ[ℂ] V) (S : W →ₗ[ℂ] W)
    (h : ∀ a, p (T a) = S (p a)) (n : ℕ) (a : tensors V (n+1)) :
    onTensors p (n+1) (first T n a) = first S n (onTensors p (n+1) a) := by
  have hh : p.comp T = S.comp p := LinearMap.ext h
  rw [on_step, first, first, TensorProduct.map_map, TensorProduct.map_map, hh]
  rfl

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] (μ : Measure X)

/- Lift germs linearly at x. For each fixed finite tensor the lifted
representative agrees with the original throughout some neighbourhood. -/
theorem local_lift (x : X) (s : stalk μ x →ₗ[ℂ] functions μ)
    (hs : (germ μ x).comp s = LinearMap.id) (n : ℕ)
    (a : tensors (functions μ) n) :
    ∀ᶠ y in 𝓝 x, onTensors (germ μ y) n a =
      onTensors ((germ μ y).comp s) n (onTensors (germ μ x) n a) := by
  induction n with
  | zero => exact Eventually.of_forall fun _ => rfl
  | succ n ih =>
    induction a using TensorProduct.induction_on with
    | zero => exact Eventually.of_forall fun _ => by simp
    | add a b ha hb =>
      filter_upwards [ha, hb] with y hya hyb
      rw [map_add, map_add, map_add, hya, hyb]
    | tmul f a =>
      have hf : f - s (germ μ x f) ∈ localNull μ x := by
        apply (Submodule.Quotient.eq (localNull μ x)).mp
        change germ μ x f = ((germ μ x).comp s) (germ μ x f)
        rw [hs, LinearMap.id_apply]
      obtain ⟨U, hU, hu⟩ := hf
      filter_upwards [ih a, eventually_eventually_nhds.mpr
        (show ∀ᶠ y in 𝓝 x, y ∈ U from hU)] with y hya hy
      have he : germ μ y f = ((germ μ y).comp s) (germ μ x f) :=
        (Submodule.Quotient.eq (localNull μ y)).mpr ⟨U, hy, hu⟩
      rw [on_step, on_step, on_step, map_tmul, map_tmul, map_tmul, he, hya]

theorem local_zero (n : ℕ) (x : X) (a : tensors (functions μ) n)
    (ha : a ∈ nullAt μ n x) : ∀ᶠ y in 𝓝 x, a ∈ nullAt μ n y := by
  obtain ⟨s, hs⟩ := (germ μ x).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (localNull μ x).mkQ_surjective)
  filter_upwards [local_lift μ x s hs n a] with y hy
  rw [nullAt, LinearMap.mem_ker] at ha ⊢
  rw [hy, ha, map_zero]

def mask (A : Set X) (hA : MeasurableSet A) : functions μ →ₗ[ℂ] functions μ where
  toFun f := ⟨A.indicator f.val, MemLp.indicator hA f.property⟩
  map_add' f g := by
    apply Subtype.ext
    funext y
    change A.indicator (f.val + g.val) y = A.indicator f.val y + A.indicator g.val y
    by_cases h : y ∈ A <;> simp [h]
  map_smul' c f := by
    apply Subtype.ext
    funext y
    change A.indicator (c • f.val) y = c • A.indicator f.val y
    by_cases h : y ∈ A <;> simp [h]

theorem mask_null (A : Set X) (hA : MeasurableSet A) (x : X) :
    localNull μ x ≤ (localNull μ x).comap (mask μ A hA) := by
  rintro f ⟨U, hU, hf⟩
  change mask μ A hA f ∈ localNull μ x
  refine ⟨U, hU, ?_⟩
  filter_upwards [hf] with y hy h
  change A.indicator f.val y = 0
  by_cases ha : y ∈ A <;> simp [ha, hy h]

theorem fine [T2Space X] [CompactSpace X] [BorelSpace X] (n : ℕ) :
    Cutoffs (nullAt μ (n+1)) := by
  intro x U hU
  obtain ⟨A, hAx, hAc, hAU⟩ := exists_mem_nhds_isClosed_subset hU
  let T := mask μ A hAc.measurableSet
  refine ⟨first T n, ?_, ?_, ?_⟩
  · intro y a ha
    let S : stalk μ y →ₗ[ℂ] stalk μ y :=
      (localNull μ y).mapQ (localNull μ y) T (mask_null μ A hAc.measurableSet y)
    rw [nullAt, LinearMap.mem_ker] at ha ⊢
    rw [intertwine (germ μ y) T S (fun _ => rfl), ha, map_zero]
  · filter_upwards [eventually_eventually_nhds.mpr (show ∀ᶠ y in 𝓝 x, y ∈ A from hAx)]
      with y hy a
    have he : ∀ f, germ μ y (T f) = LinearMap.id (R := ℂ) (germ μ y f) := by
      intro f
      apply (Submodule.Quotient.eq (localNull μ y)).mpr
      refine ⟨A, hy, Eventually.of_forall ?_⟩
      intro z hz
      change A.indicator f.val z - f.val z = 0
      rw [Set.indicator_of_mem hz, sub_self]
    rw [nullAt, LinearMap.mem_ker, map_sub, intertwine _ _ _ he, first,
      TensorProduct.map_id, LinearMap.id_apply, sub_self]
  · intro y hy
    have hya : y ∈ Aᶜ := fun h => hy (hAU h)
    filter_upwards [hAc.isOpen_compl.eventually_mem hya] with z hz a
    have he : ∀ f, germ μ z (T f) = (0 : stalk μ z →ₗ[ℂ] stalk μ z) (germ μ z f) := by
      intro f
      apply (Submodule.Quotient.mk_eq_zero (localNull μ z)).mpr
      refine ⟨Aᶜ, hAc.isOpen_compl.mem_nhds hz, Eventually.of_forall ?_⟩
      intro w hw
      exact Set.indicator_of_notMem hw f.val
    rw [nullAt, LinearMap.mem_ker, intertwine _ _ _ he, first, map_zero_left,
      LinearMap.zero_apply]

variable [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]

theorem unit_ne (x : X) : germ μ x (unitSection μ) ≠ 0 := by
  intro he
  obtain ⟨U, hU, hu⟩ := (Submodule.Quotient.mk_eq_zero (localNull μ x)).mp he
  obtain ⟨V, hVU, hV, hx⟩ := mem_nhds_iff.mp hU
  have hzero : μ V = 0 := by
    apply measure_mono_null _ (ae_iff.mp hu)
    exact fun y hy h => one_ne_zero (h (hVU hy))
  exact (hV.measure_pos μ ⟨x, hx⟩).ne' hzero

theorem exact_germ (n : ℕ) (x : X) (a : tensors (functions μ) (n+1)) :
    delta (unitSection μ) (n+1) a ∈ nullAt μ (n+2) x ↔
      ∃ b, a - delta (unitSection μ) n b ∈ nullAt μ (n+1) x := by
  let p := germ μ x
  let e := unitSection μ
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one ℂ (unit_ne μ x)
  constructor
  · intro ha
    rw [nullAt, LinearMap.mem_ker, natural] at ha
    obtain ⟨b, hb⟩ := onto p (localNull μ x).mkQ_surjective n
      (contract l n (onTensors p (n+1) a))
    refine ⟨b, ?_⟩
    rw [nullAt, LinearMap.mem_ker, map_sub, natural, hb,
      ← contraction l (p e) hl, ha, map_zero]
  · rintro ⟨b, hb⟩
    rw [nullAt, LinearMap.mem_ker, map_sub, sub_eq_zero, natural] at hb
    rw [nullAt, LinearMap.mem_ker, natural, hb, square]

end Resolution

open Resolution

theorem OMA.solution : type_of% @OMA.S_mo_483283_c2.main := by
  intro X _ _ _ _ _ μ _ _ _
  refine ⟨delta (unitSection μ), rfl, local_zero μ, ?_, ?_, exact_germ μ,
    fun n k => acyclic (fine μ n) k⟩
  · intro n x a ha
    rw [nullAt, LinearMap.mem_ker] at ha ⊢
    rw [natural, ha, map_zero]
  · intro x a ha
    rw [nullAt, LinearMap.mem_ker, natural] at ha
    obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one ℂ (unit_ne μ x)
    have hh := congrArg (contract l 0) ha
    change contract l 0 (germ μ x (unitSection μ) ⊗ₜ[ℂ] a) = contract l 0 0 at hh
    rwa [contract_pure, hl, one_smul, map_zero] at hh

end
