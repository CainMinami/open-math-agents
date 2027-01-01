import OMAStatements.S_mo_384876_c2

open Set OMA.S_mo_384876_c2
open scoped ENNReal

namespace MartinProof

variable {X : Type} (w : Walk X)

-- Restrict paths to those that visit x at time n.
private theorem via (o x y : X) (n m : ℕ) :
    step w n o x * step w m x y ≤ step w (n + m) o y := by
  classical
  induction m generalizing y with
  | zero =>
    by_cases h : x = y
    · subst y
      simp [step]
    · simp [step, h]
  | succ m ih =>
    rw [Nat.add_succ]
    simp only [step, ← ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum
    intro z
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (ih z) bot_le

private theorem bound (hi : ∀ x y, ∃ n, 0 < step w n x y)
    (ht : ∀ x y, green w x y < ⊤) (i : X ⊕ X) :
    ∃ c : ℝ, ∀ y, coords w y i ∈ Icc 0 c := by
  classical
  cases i with
  | inr x =>
    exact ⟨1, fun y => by by_cases h : x = y <;> simp [coords, h]⟩
  | inl x =>
    obtain ⟨n, hn⟩ := hi w.base x
    have hs : step w n w.base x ≤ green w w.base x := ENNReal.le_tsum n
    have hp := ENNReal.toReal_pos hn.ne' (hs.trans_lt (ht _ _)).ne
    refine ⟨1 / (step w n w.base x).toReal, fun y => ?_⟩
    obtain ⟨k, hk⟩ := hi w.base y
    have hy : 0 < green w w.base y := hk.trans_le (ENNReal.le_tsum k)
    have hd := ENNReal.toReal_pos hy.ne' (ht _ _).ne
    have h : step w n w.base x * green w x y ≤ green w w.base y := by
      unfold green
      rw [← ENNReal.tsum_mul_left]
      exact (ENNReal.tsum_le_tsum (via w w.base x y n)).trans
        (ENNReal.tsum_comp_le_tsum_of_injective (f := fun m => n + m)
          (fun _ _ h => Nat.add_left_cancel h) (fun m => step w m w.base y))
    have hr := (ENNReal.toReal_le_toReal (h.trans_lt (ht _ _)).ne (ht _ _).ne).mpr h
    rw [ENNReal.toReal_mul] at hr
    change (green w x y).toReal / (green w w.base y).toReal ∈ _
    refine ⟨div_nonneg ENNReal.toReal_nonneg hd.le, (div_le_div_iff₀ hd hp).mpr ?_⟩
    rwa [one_mul, mul_comm]

private theorem compact (hi : ∀ x y, ∃ n, 0 < step w n x y)
    (ht : ∀ x y, green w x y < ⊤) : CompactSpace (Martin w) := by
  choose c hc using bound w hi ht
  have box := isCompact_pi_infinite (s := fun i => Icc (0 : ℝ) (c i)) (fun _ => isCompact_Icc)
  apply isCompact_iff_compactSpace.mp
  apply box.of_isClosed_subset isClosed_closure
  apply closure_minimal _ box.isClosed
  rintro _ ⟨y, rfl⟩ i
  exact hc i y

private theorem dense : DenseRange (vertex w) := by
  intro z
  rw [closure_subtype, ← range_comp]
  exact z.property

private theorem inj : Function.Injective (vertex w) := by
  classical
  intro x y h
  by_contra hxy
  have e := congrArg (fun z : Martin w => z.val (Sum.inr x)) h
  simp [vertex, coords, hxy] at e

private theorem isolated (x : X) : IsOpen ({vertex w x} : Set (Martin w)) := by
  classical
  let U := {z : Martin w | z.val (Sum.inr x) ≠ 0}
  have ho : IsOpen U :=
    isOpen_ne_fun ((continuous_apply _).comp continuous_subtype_val) continuous_const
  suffices U = {vertex w x} by rwa [← this]
  apply Subset.antisymm
  · intro z hz
    by_contra hn
    obtain ⟨y, hy, hne⟩ := (dense w).exists_mem_open
      (ho.inter (isClosed_singleton (x := vertex w x)).isOpen_compl) ⟨z, hz, hn⟩
    have hxy : x ≠ y := fun e => hne (by rw [e]; exact rfl)
    simp [U, vertex, coords, hxy] at hy
  · simp [singleton_subset_iff, U, vertex, coords]

private theorem inducing :
    @IsUniformInducing X (Martin w) (UniformSpace.comap (coords w) inferInstance) _
      (vertex w) := by
  let : UniformSpace X := UniformSpace.comap (coords w) inferInstance
  refine IsUniformInducing.mk (f := vertex w) ?_
  rw [uniformity_subtype, Filter.comap_comap]
  rfl

end MartinProof

open MartinProof

-- Adapt the extension argument of mo-384876 to the concrete Green closures.
theorem OMA.solution : type_of% @OMA.S_mo_384876_c2.main := by
  intro X Y _ _ mx dx my dy a b ia ta ib tb f
  let : CompactSpace (Martin a) := MartinProof.compact a ia ta
  let : CompactSpace (Martin b) := MartinProof.compact b ib tb
  let : UniformSpace X := UniformSpace.comap (coords a) inferInstance
  let : UniformSpace Y := UniformSpace.comap (coords b) inferInstance
  have ha := inducing a
  have hb := inducing b
  constructor
  · rintro ⟨F, hc, he, hbd⟩
    constructor
    · apply hb.uniformContinuous_iff.mpr
      have eq : vertex b ∘ f = F ∘ vertex a := funext fun x => (he x).symm
      rw [eq]
      exact (CompactSpace.uniformContinuous_of_continuous hc).comp ha.uniformContinuous
    · intro y
      let s := F ⁻¹' {vertex b y}
      have hs : IsCompact s := (isClosed_singleton.preimage hc).isCompact
      have hv : s ⊆ range (vertex a) := by
        intro z hz
        by_contra h
        exact hbd h ⟨y, (show F z = vertex b y from hz).symm⟩
      have hf := hs.finite (isDiscrete_iff_forall_mem_exists_isOpen.mpr (by
        intro z hz
        obtain ⟨x, rfl⟩ := hv hz
        exact ⟨_, isolated a x, inter_eq_left.mpr (singleton_subset_iff.mpr hz)⟩))
      apply Set.Finite.of_finite_image (f := vertex a) _ (inj a).injOn
      apply hf.subset
      rintro _ ⟨x, hx, rfl⟩
      change F (vertex a x) = vertex b y
      rw [he, show f x = y from hx]
  · rintro ⟨hu, hf⟩
    have h := hb.uniformContinuous_iff.mp hu
    let d := ha.isDenseInducing (MartinProof.dense a)
    let F := d.extend (vertex b ∘ f)
    have hc : Continuous F :=
      (uniformContinuous_uniformly_extend ha (MartinProof.dense a) h).continuous
    have he : ∀ x, F (vertex a x) = vertex b (f x) := d.extend_eq h.continuous
    refine ⟨F, hc, he, ?_⟩
    intro z hz hm
    obtain ⟨y, hy⟩ := hm
    let t := vertex a '' (f ⁻¹' {y})
    have ht : IsClosed t := ((hf y).image (vertex a)).isClosed
    have ho := ((isolated b y).preimage hc).inter ht.isOpen_compl
    have hz' : z ∈ (F ⁻¹' {vertex b y}) ∩ tᶜ :=
      ⟨hy.symm, fun ⟨x, _, hx⟩ => hz ⟨x, hx⟩⟩
    obtain ⟨x, hx, hn⟩ := (MartinProof.dense a).exists_mem_open ho ⟨z, hz'⟩
    exact hn ⟨x, inj b ((he x).symm.trans hx), rfl⟩
