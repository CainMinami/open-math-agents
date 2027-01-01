import OMAStatements.S_mo_226692_c2

open scoped ContDiff Manifold Pointwise
open MulAction TopologicalSpace OMA.S_mo_226692_c2

section
variable {G X Y : Type} [Group G] [MulAction G X] [MulAction G Y]

/-- 由稳定子包含关系可将轨道映射沿另一条轨道映射下降。 -/
private theorem projection [IsPretransitive G X] [IsPretransitive G Y]
    (x : X) (y : Y) (hle : stabilizer G x ≤ stabilizer G y) :
    ∃ p : X → Y, p x = y ∧ Function.Surjective p ∧ ∀ g : G, ∀ a, p (g • a) = g • p a := by
  choose r hr using fun a : X ↦ exists_smul_eq G x a
  let p : X → Y := fun a ↦ r a • y
  have hp (g : G) : p (g • x) = g • y := by
    have hx : g⁻¹ * r (g • x) ∈ stabilizer G x := by
      rw [mem_stabilizer_iff, mul_smul, hr, inv_smul_smul]
    have hy := mem_stabilizer_iff.mp (hle hx)
    rw [mul_smul, inv_smul_eq_iff] at hy
    exact hy
  refine ⟨p, by simpa using hp 1, ?_, ?_⟩
  · intro b
    obtain ⟨g, rfl⟩ := exists_smul_eq G y b
    exact ⟨g • x, hp g⟩
  · intro g a
    obtain ⟨k, rfl⟩ := exists_smul_eq G x a
    rw [← mul_smul, hp, hp, mul_smul]

/-- 由两个轨道映射的开放性，投影是连续开映射。 -/
private theorem projectionTopology [TopologicalSpace G] [IsTopologicalGroup G]
    [SigmaCompactSpace G] [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] [T2Space Y] [BaireSpace X] [BaireSpace Y]
    [ContinuousSMul G X] [ContinuousSMul G Y] [IsPretransitive G X] [IsPretransitive G Y]
    (x : X) (p : X → Y) (he : ∀ g : G, ∀ a, p (g • a) = g • p a) :
    Continuous p ∧ IsOpenMap p := by
  let q : G → X := fun g ↦ g • x
  have hq : Function.Surjective q := fun a ↦ exists_smul_eq G x a
  have cq : Continuous q := continuous_id.smul continuous_const
  have oq : IsOpenMap q := isOpenMap_smul_of_sigmaCompact x
  have hcomp : p ∘ q = fun g : G ↦ g • p x := funext fun g ↦ he g x
  constructor
  · rw [(oq.isQuotientMap cq hq).continuous_iff, hcomp]
    exact continuous_id.smul continuous_const
  · intro U hU
    have ho : IsOpenMap (p ∘ q) := hcomp.symm ▸ isOpenMap_smul_of_sigmaCompact (p x)
    have h := ho _ (hU.preimage cq)
    rwa [Set.image_comp, hq.image_preimage] at h

private theorem moveFibre (p : X → Y) (he : ∀ g : G, ∀ a, p (g • a) = g • p a)
    (g : G) (y : Y) : g • (p ⁻¹' {y}) = p ⁻¹' {g • y} := by
  ext a
  rw [Set.mem_smul_set_iff_inv_smul_mem]
  change p (g⁻¹ • a) = y ↔ p a = g • y
  rw [he, inv_smul_eq_iff]

private theorem fibreStabilizer (p : X → Y) (he : ∀ g : G, ∀ a, p (g • a) = g • p a)
    (x : X) : stabilizer G (p ⁻¹' {p x}) = stabilizer G (p x) := by
  ext g
  rw [mem_stabilizer_iff, mem_stabilizer_iff, moveFibre p he]
  constructor
  · intro h
    have hx : x ∈ p ⁻¹' {g • p x} := h.symm ▸ (show x ∈ p ⁻¹' {p x} from rfl)
    exact Eq.symm (show p x = g • p x from hx)
  · intro h
    rw [h]
end

section
variable {G X Y : Type} [Group G] [MulAction G X]

/-- 纤维构成一条集合轨道时，任一群元将同一纤维上的点送到同一纤维。 -/
private theorem preserveFibres (p : X → Y) (x : X)
    (ho : orbit G (p ⁻¹' {p x}) = Set.range (fun y : Y ↦ p ⁻¹' {y})) :
    ∀ (g : G) (a b : X), p a = p b → p (g • a) = p (g • b) := by
  intro g a b hab
  have h : p ⁻¹' {p b} ∈ orbit G (p ⁻¹' {p x}) := by
    rw [ho]
    exact ⟨p b, rfl⟩
  obtain ⟨k, hk⟩ := mem_orbit_iff.mp h
  have hg : g • (p ⁻¹' {p b}) ∈ Set.range (fun y : Y ↦ p ⁻¹' {y}) := by
    rw [← ho]
    exact mem_orbit_iff.mpr ⟨g * k, by rw [mul_smul, hk]⟩
  obtain ⟨y, hy⟩ := hg
  change p ⁻¹' {y} = g • (p ⁻¹' {p b}) at hy
  have step (z : X) (hz : p z = p b) : p (g • z) = y := by
    change g • z ∈ p ⁻¹' {y}
    rw [hy, Set.smul_mem_smul_set_iff]
    exact hz
  exact (step a hab).trans (step b rfl).symm

private theorem transitiveOfFibres (p : X → Y) (x : X)
    (ho : orbit G (p ⁻¹' {p x}) = Set.range (fun y : Y ↦ p ⁻¹' {y}))
    (ht : ∀ a ∈ p ⁻¹' {p x}, ∃ g ∈ stabilizer G (p ⁻¹' {p x}), g • x = a) :
    IsPretransitive G X := by
  have reach (a : X) : ∃ g : G, g • x = a := by
    have h : p ⁻¹' {p a} ∈ orbit G (p ⁻¹' {p x}) := by
      rw [ho]
      exact ⟨p a, rfl⟩
    obtain ⟨g, hg⟩ := mem_orbit_iff.mp h
    have ha : g⁻¹ • a ∈ p ⁻¹' {p x} := by
      rw [← Set.mem_smul_set_iff_inv_smul_mem, hg]
      exact rfl
    obtain ⟨k, _, hk⟩ := ht _ ha
    exact ⟨g * k, by rw [mul_smul, hk, smul_inv_smul]⟩
  constructor
  intro a b
  obtain ⟨g, rfl⟩ := reach a
  obtain ⟨k, rfl⟩ := reach b
  exact ⟨k * g⁻¹, by rw [mul_smul, inv_smul_smul]⟩
end

theorem OMA.solution : type_of% @OMA.S_mo_226692_c2.main := by
  intro m n X Y tX tY hX hY cX cY aX aY mX mY
  constructor
  · rintro ⟨d, G, grp, tG, hG, cG, aG, lg, actX, actY, sx, sy, tx, ty,
      x, y, hle, lx, ly⟩
    obtain ⟨p, hxy, surj, he⟩ := projection x y hle
    have : IsTopologicalGroup G := topologicalGroup_of_lieGroup (𝓡 d) ∞
    have : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin d)) G
    have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin m)) X
    have : LocallyCompactSpace Y := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) Y
    have : ContinuousSMul G X :=
      ContMDiffSMul.continuousSMul (I := 𝓡 d) (I' := 𝓡 m) ∞
    have : ContinuousSMul G Y :=
      ContMDiffSMul.continuousSMul (I := 𝓡 d) (I' := 𝓡 n) ∞
    obtain ⟨cp, op⟩ := projectionTopology x p he
    refine ⟨d, G, grp, tG, hG, cG, aG, lg, actX, p, x, sx, cp, op, surj,
      ?_, ?_, ?_, lx, ?_⟩
    · ext A
      constructor
      · intro hA
        obtain ⟨g, rfl⟩ := mem_orbit_iff.mp hA
        exact ⟨g • p x, (moveFibre p he g (p x)).symm⟩
      · rintro ⟨b, rfl⟩
        obtain ⟨g, rfl⟩ := exists_smul_eq G (p x) b
        exact mem_orbit_iff.mpr ⟨g, moveFibre p he g (p x)⟩
    · intro a ha
      obtain ⟨g, rfl⟩ := exists_smul_eq G x a
      refine ⟨g, ?_, rfl⟩
      rw [fibreStabilizer p he x, mem_stabilizer_iff, ← he]
      exact ha
    · intro s hs
      have hfun : (fun z : G × Y ↦ p (z.1 • s z.2)) = fun z ↦ z.1 • z.2 := by
        funext z
        rw [he, hs z.2]
      rw [hfun]
      exact sy.contMDiff_smul
    · rw [fibreStabilizer p he x, hxy]
      exact ly
  · rintro ⟨d, G, grp, tG, hG, cG, aG, lg, actX, p, x, sx, _, _, surj,
      ho, ht, smooth, lx, lb⟩
    have tx := transitiveOfFibres p x ho ht
    have compat := preserveFibres p x ho
    obtain ⟨s, hs⟩ := surj.hasRightInverse
    -- 选一条集合截面来定义作用。纤维相容性给出乘法公理和等变性。
    let actY : MulAction G Y := {
      smul g y := p (g • s y)
      one_smul y := by
        change p ((1 : G) • s y) = y
        rw [one_smul, hs y]
      mul_smul g k y := by
        change p ((g * k) • s y) = p (g • s (p (k • s y)))
        rw [mul_smul]
        exact compat g _ _ (hs _).symm }
    have he (g : G) (a : X) : p (g • a) = g • p a := compat g a (s (p a)) (hs _).symm
    have sy : ContMDiffSMul (𝓡 d) (𝓡 n) ∞ G Y := ⟨smooth s hs⟩
    have ty : IsPretransitive G Y := by
      constructor
      intro a b
      obtain ⟨u, rfl⟩ := surj a
      obtain ⟨v, rfl⟩ := surj b
      obtain ⟨g, rfl⟩ := exists_smul_eq G u v
      exact ⟨g, (he g u).symm⟩
    refine ⟨d, G, grp, tG, hG, cG, aG, lg, actX, actY, sx, sy, tx, ty,
      x, p x, ?_, lx, ?_⟩
    · intro g hg
      rw [mem_stabilizer_iff, ← he, mem_stabilizer_iff.mp hg]
    · rw [← fibreStabilizer p he x]
      exact lb
