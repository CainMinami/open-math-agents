import OMAStatements.S_mo_281844_c2

open scoped Topology unitInterval
open Set Filter

namespace OMA.Mo281844Proof

/-! ### Part 1: Fiberwise trivializations over arbitrary subsets and gluing -/

/-- A fiberwise trivialization of `p : E' → B'` over a subset `S ⊆ B'` with fiber `F`. -/
structure SubTriv {E' B' F : Type} [TopologicalSpace E'] [TopologicalSpace B']
    [TopologicalSpace F] (p : E' → B') (S : Set B') where
  toHomeomorph : (p ⁻¹' S) ≃ₜ (S × F)
  proj_toFun : ∀ z : p ⁻¹' S, (toHomeomorph z).1.1 = p z.1

lemma SubTriv.proj_symm {E' B' F : Type} [TopologicalSpace E'] [TopologicalSpace B']
    [TopologicalSpace F] {p : E' → B'} {S : Set B'} (τ : SubTriv (F := F) p S)
    (b : S) (y : F) : p (τ.toHomeomorph.symm (b, y)).1 = b.1 := by
  have h := τ.proj_toFun (τ.toHomeomorph.symm (b, y))
  simp only [Homeomorph.apply_symm_apply] at h
  exact h.symm

lemma SubTriv.mem_preimage_symm {E' B' F : Type} [TopologicalSpace E'] [TopologicalSpace B']
    [TopologicalSpace F] {p : E' → B'} {S T : Set B'} (τ : SubTriv (F := F) p S)
    {b : S} (hb : b.1 ∈ T) (y : F) : (τ.toHomeomorph.symm (b, y)).1 ∈ p ⁻¹' T := by
  rw [mem_preimage, τ.proj_symm]
  exact hb

/-- Restrict a `SubTriv` to a smaller subset `T ⊆ S`. -/
def SubTriv.restrict {E' B' F : Type} [TopologicalSpace E'] [TopologicalSpace B']
    [TopologicalSpace F] {p : E' → B'} {S T : Set B'} (τ : SubTriv (F := F) p S)
    (hTS : T ⊆ S) : SubTriv (F := F) p T where
  toHomeomorph :=
    { toFun := fun z =>
        (⟨p z.1, z.2⟩, (τ.toHomeomorph ⟨z.1, hTS z.2⟩).2)
      invFun := fun q =>
        ⟨(τ.toHomeomorph.symm (⟨q.1.1, hTS q.1.2⟩, q.2)).1,
          τ.mem_preimage_symm q.1.2 q.2⟩
      left_inv := fun z => by
        apply Subtype.ext
        have h1 : (⟨p z.1, hTS z.2⟩ : S) = (τ.toHomeomorph ⟨z.1, hTS z.2⟩).1 :=
          Subtype.ext (τ.proj_toFun ⟨z.1, hTS z.2⟩).symm
        change (τ.toHomeomorph.symm (⟨p z.1, hTS z.2⟩, (τ.toHomeomorph ⟨z.1, hTS z.2⟩).2)).1 = z.1
        rw [h1, Prod.mk.eta, Homeomorph.symm_apply_apply]
      right_inv := fun ⟨b, y⟩ => by
        apply Prod.ext
        · apply Subtype.ext
          exact τ.proj_symm ⟨b.1, hTS b.2⟩ y
        · change (τ.toHomeomorph ⟨(τ.toHomeomorph.symm (⟨b.1, hTS b.2⟩, y)).1, _⟩).2 = y
          have hsub : (⟨(τ.toHomeomorph.symm (⟨b.1, hTS b.2⟩, y)).1,
              hTS (τ.mem_preimage_symm b.2 y)⟩ : p ⁻¹' S) =
              τ.toHomeomorph.symm (⟨b.1, hTS b.2⟩, y) := Subtype.ext rfl
          rw [hsub, Homeomorph.apply_symm_apply]
      continuous_toFun := by
        apply Continuous.prodMk
        · exact Continuous.subtype_mk
            (by
              have : (fun z : p ⁻¹' T => p z.1) =
                  fun z : p ⁻¹' T => (τ.toHomeomorph ⟨z.1, hTS z.2⟩).1.1 := by
                ext z; exact (τ.proj_toFun ⟨z.1, hTS z.2⟩).symm
              rw [this]
              exact (continuous_subtype_val.comp continuous_fst).comp
                (τ.toHomeomorph.continuous.comp (Continuous.subtype_mk continuous_subtype_val _))) _
        · exact continuous_snd.comp
            (τ.toHomeomorph.continuous.comp (Continuous.subtype_mk continuous_subtype_val _))
      continuous_invFun := by
        apply Continuous.subtype_mk
        exact continuous_subtype_val.comp
          (τ.toHomeomorph.symm.continuous.comp
            ((Continuous.subtype_mk (continuous_subtype_val.comp continuous_fst) _).prodMk
              continuous_snd)) }
  proj_toFun := fun _ => rfl

/-- Pasting lemma for two closed sets covering a topological space. -/
lemma continuous_of_closed_cover {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    {s t : Set Y} (hs : IsClosed s) (ht : IsClosed t) (hst : s ∪ t = Set.univ)
    {f : Y → Z} (hf1 : ContinuousOn f s) (hf2 : ContinuousOn f t) : Continuous f := by
  rw [← continuousOn_univ, ← hst]
  exact hf1.union_of_isClosed hf2 hs ht

/-- Closed subinterval of `I = [0, 1]`. -/
def segI (a b : ℝ) : Set I := {t : I | a ≤ (t : ℝ) ∧ (t : ℝ) ≤ b}

/-- Glue two `SubTriv` over `W ×ˢ segI a c` and `W ×ˢ segI c b` (with `0 ≤ a ≤ c ≤ b ≤ 1`). -/
noncomputable def SubTriv.glueI {E' X F : Type} [TopologicalSpace E'] [TopologicalSpace X]
    [TopologicalSpace F] {p : E' → X × I} (hp : Continuous p) {W : Set X}
    {a c b : ℝ} (ha0 : 0 ≤ a) (hac : a ≤ c) (hcb : c ≤ b) (hb1 : b ≤ 1)
    (α : SubTriv (F := F) p (W ×ˢ segI a c))
    (β : SubTriv (F := F) p (W ×ˢ segI c b)) :
    SubTriv (F := F) p (W ×ˢ segI a b) := by
  classical
  let cI : I := ⟨c, ha0.trans hac, hcb.trans hb1⟩
  let g : W × F → F := fun q =>
    let z := β.toHomeomorph.symm (⟨(q.1.1, cI), ⟨q.1.2, le_rfl, hcb⟩⟩, q.2)
    (α.toHomeomorph ⟨z.1, β.mem_preimage_symm (T := W ×ˢ segI a c) ⟨q.1.2, hac, le_rfl⟩ q.2⟩).2
  let gInv : W × F → F := fun q =>
    let z := α.toHomeomorph.symm (⟨(q.1.1, cI), ⟨q.1.2, hac, le_rfl⟩⟩, q.2)
    (β.toHomeomorph ⟨z.1, α.mem_preimage_symm (T := W ×ˢ segI c b) ⟨q.1.2, le_rfl, hcb⟩ q.2⟩).2
  have hg_cont : Continuous g := by
    apply continuous_snd.comp
    apply α.toHomeomorph.continuous.comp
    apply Continuous.subtype_mk
    apply continuous_subtype_val.comp
    apply β.toHomeomorph.symm.continuous.comp
    apply Continuous.prodMk _ continuous_snd
    apply Continuous.subtype_mk
    exact (continuous_subtype_val.comp continuous_fst).prodMk continuous_const
  have hgInv_cont : Continuous gInv := by
    apply continuous_snd.comp
    apply β.toHomeomorph.continuous.comp
    apply Continuous.subtype_mk
    apply continuous_subtype_val.comp
    apply α.toHomeomorph.symm.continuous.comp
    apply Continuous.prodMk _ continuous_snd
    apply Continuous.subtype_mk
    exact (continuous_subtype_val.comp continuous_fst).prodMk continuous_const
  have hg_left : ∀ x : W, ∀ y : F, gInv (x, g (x, y)) = y := by
    intro x y
    dsimp only [g, gInv]
    set z := β.toHomeomorph.symm (⟨(x.1, cI), ⟨x.2, le_rfl, hcb⟩⟩, y) with hz_def
    have hpz : p z.1 = (x.1, cI) := β.proj_symm _ _
    set zA : p ⁻¹' (W ×ˢ segI a c) :=
      ⟨z.1, β.mem_preimage_symm (T := W ×ˢ segI a c) ⟨x.2, hac, le_rfl⟩ y⟩
    have h1 : (⟨(x.1, cI), ⟨x.2, hac, le_rfl⟩⟩ : W ×ˢ segI a c) = (α.toHomeomorph zA).1 := by
      apply Subtype.ext; exact ((α.proj_toFun zA).trans hpz).symm
    have h2 : α.toHomeomorph.symm (⟨(x.1, cI), ⟨x.2, hac, le_rfl⟩⟩, (α.toHomeomorph zA).2) = zA := by
      rw [h1, Prod.mk.eta, Homeomorph.symm_apply_apply]
    have h3 : (⟨(α.toHomeomorph.symm (⟨(x.1, cI), ⟨x.2, hac, le_rfl⟩⟩, (α.toHomeomorph zA).2)).1,
        α.mem_preimage_symm (T := W ×ˢ segI c b) ⟨x.2, le_rfl, hcb⟩ _⟩ : p ⁻¹' (W ×ˢ segI c b)) = z := by
      apply Subtype.ext; exact congrArg (Subtype.val : p ⁻¹' (W ×ˢ segI a c) → E') h2
    rw [h3, hz_def, Homeomorph.apply_symm_apply]
  have hg_right : ∀ x : W, ∀ y : F, g (x, gInv (x, y)) = y := by
    intro x y
    dsimp only [g, gInv]
    set z := α.toHomeomorph.symm (⟨(x.1, cI), ⟨x.2, hac, le_rfl⟩⟩, y) with hz_def
    have hpz : p z.1 = (x.1, cI) := α.proj_symm _ _
    set zB : p ⁻¹' (W ×ˢ segI c b) :=
      ⟨z.1, α.mem_preimage_symm (T := W ×ˢ segI c b) ⟨x.2, le_rfl, hcb⟩ y⟩
    have h1 : (⟨(x.1, cI), ⟨x.2, le_rfl, hcb⟩⟩ : W ×ˢ segI c b) = (β.toHomeomorph zB).1 := by
      apply Subtype.ext; exact ((β.proj_toFun zB).trans hpz).symm
    have h2 : β.toHomeomorph.symm (⟨(x.1, cI), ⟨x.2, le_rfl, hcb⟩⟩, (β.toHomeomorph zB).2) = zB := by
      rw [h1, Prod.mk.eta, Homeomorph.symm_apply_apply]
    have h3 : (⟨(β.toHomeomorph.symm (⟨(x.1, cI), ⟨x.2, le_rfl, hcb⟩⟩, (β.toHomeomorph zB).2)).1,
        β.mem_preimage_symm (T := W ×ˢ segI a c) ⟨x.2, hac, le_rfl⟩ _⟩ : p ⁻¹' (W ×ˢ segI a c)) = z := by
      apply Subtype.ext; exact congrArg (Subtype.val : p ⁻¹' (W ×ˢ segI c b) → E') h2
    rw [h3, hz_def, Homeomorph.apply_symm_apply]
  let toF : (p ⁻¹' (W ×ˢ segI a b)) → (W ×ˢ segI a b) × F := fun z =>
    if hle : ((p z.1).2 : ℝ) ≤ c then
      (⟨p z.1, z.2⟩, (α.toHomeomorph ⟨z.1, ⟨z.2.1, z.2.2.1, hle⟩⟩).2)
    else
      let hge : c ≤ ((p z.1).2 : ℝ) := le_of_not_ge hle
      (⟨p z.1, z.2⟩, g (⟨(p z.1).1, z.2.1⟩, (β.toHomeomorph ⟨z.1, ⟨z.2.1, hge, z.2.2.2⟩⟩).2))
  let invF : (W ×ˢ segI a b) × F → p ⁻¹' (W ×ˢ segI a b) := fun q =>
    if hle : ((q.1.1.2 : ℝ) ≤ c) then
      ⟨(α.toHomeomorph.symm (⟨q.1.1, ⟨q.1.2.1, q.1.2.2.1, hle⟩⟩, q.2)).1,
        α.mem_preimage_symm q.1.2 q.2⟩
    else
      let hge : c ≤ (q.1.1.2 : ℝ) := le_of_not_ge hle
      ⟨(β.toHomeomorph.symm (⟨q.1.1, ⟨q.1.2.1, hge, q.1.2.2.2⟩⟩,
          gInv (⟨q.1.1.1, q.1.2.1⟩, q.2))).1,
        β.mem_preimage_symm q.1.2 _⟩
  have hto_eq : ∀ z : p ⁻¹' (W ×ˢ segI a b), ∀ hle : ((p z.1).2 : ℝ) ≤ c,
      ∀ hge : c ≤ ((p z.1).2 : ℝ),
      g (⟨(p z.1).1, z.2.1⟩, (β.toHomeomorph ⟨z.1, ⟨z.2.1, hge, z.2.2.2⟩⟩).2) =
      (α.toHomeomorph ⟨z.1, ⟨z.2.1, z.2.2.1, hle⟩⟩).2 := by
    intro z hle hge
    have htc : (p z.1).2 = cI := Subtype.ext (le_antisymm hle hge)
    have hpz : ((p z.1).1, cI) = p z.1 := by rw [← htc]
    dsimp only [g]
    set zB : p ⁻¹' (W ×ˢ segI c b) := ⟨z.1, ⟨z.2.1, hge, z.2.2.2⟩⟩
    have h1 : (⟨((p z.1).1, cI), ⟨z.2.1, le_rfl, hcb⟩⟩ : W ×ˢ segI c b) =
        (β.toHomeomorph zB).1 := by
      apply Subtype.ext; exact hpz.trans (β.proj_toFun zB).symm
    have h2 : β.toHomeomorph.symm (⟨((p z.1).1, cI), ⟨z.2.1, le_rfl, hcb⟩⟩, (β.toHomeomorph zB).2) = zB := by
      rw [h1, Prod.mk.eta, Homeomorph.symm_apply_apply]
    have h3 : (⟨(β.toHomeomorph.symm (⟨((p z.1).1, cI), ⟨z.2.1, le_rfl, hcb⟩⟩, (β.toHomeomorph zB).2)).1,
        β.mem_preimage_symm (T := W ×ˢ segI a c) ⟨z.2.1, hac, le_rfl⟩ _⟩ : p ⁻¹' (W ×ˢ segI a c)) =
        ⟨z.1, ⟨z.2.1, z.2.2.1, hle⟩⟩ := by
      apply Subtype.ext; exact congrArg (Subtype.val : p ⁻¹' (W ×ˢ segI c b) → E') h2
    rw [h3]
  have hinv_eq : ∀ q : (W ×ˢ segI a b) × F, ∀ hle : (q.1.1.2 : ℝ) ≤ c,
      ∀ hge : c ≤ (q.1.1.2 : ℝ),
      (β.toHomeomorph.symm (⟨q.1.1, ⟨q.1.2.1, hge, q.1.2.2.2⟩⟩,
        gInv (⟨q.1.1.1, q.1.2.1⟩, q.2))).1 =
      (α.toHomeomorph.symm (⟨q.1.1, ⟨q.1.2.1, q.1.2.2.1, hle⟩⟩, q.2)).1 := by
    intro q hle hge
    have htc : q.1.1.2 = cI := Subtype.ext (le_antisymm hle hge)
    have hq1 : (q.1.1.1, cI) = q.1.1 := by rw [← htc]
    dsimp only [gInv]
    set zA := α.toHomeomorph.symm (⟨(q.1.1.1, cI), ⟨q.1.2.1, hac, le_rfl⟩⟩, q.2)
    have hpz : p zA.1 = q.1.1 := (α.proj_symm _ _).trans hq1
    set zB : p ⁻¹' (W ×ˢ segI c b) :=
      ⟨zA.1, α.mem_preimage_symm (T := W ×ˢ segI c b) ⟨q.1.2.1, le_rfl, hcb⟩ q.2⟩
    have h1 : (⟨q.1.1, ⟨q.1.2.1, hge, q.1.2.2.2⟩⟩ : W ×ˢ segI c b) = (β.toHomeomorph zB).1 := by
      apply Subtype.ext; exact ((β.proj_toFun zB).trans hpz).symm
    rw [h1, Prod.mk.eta, Homeomorph.symm_apply_apply]
    have hsub2 : (⟨(q.1.1.1, cI), ⟨q.1.2.1, hac, le_rfl⟩⟩ : W ×ˢ segI a c) =
        ⟨q.1.1, ⟨q.1.2.1, q.1.2.2.1, hle⟩⟩ := Subtype.ext hq1
    change zA.1 = _
    simp only [zA, hsub2]
  refine ⟨{
    toFun := toF
    invFun := invF
    left_inv := fun z => by
      apply Subtype.ext
      dsimp only [toF, invF]
      split_ifs with hle
      · change (α.toHomeomorph.symm (⟨p z.1, ⟨z.2.1, z.2.2.1, hle⟩⟩,
            (α.toHomeomorph ⟨z.1, ⟨z.2.1, z.2.2.1, hle⟩⟩).2)).1 = z.1
        have h1 : (⟨p z.1, ⟨z.2.1, z.2.2.1, hle⟩⟩ : W ×ˢ segI a c) =
            (α.toHomeomorph ⟨z.1, ⟨z.2.1, z.2.2.1, hle⟩⟩).1 :=
          Subtype.ext (α.proj_toFun ⟨z.1, ⟨z.2.1, z.2.2.1, hle⟩⟩).symm
        rw [h1, Prod.mk.eta, Homeomorph.symm_apply_apply]
      · have hge : c ≤ ((p z.1).2 : ℝ) := le_of_not_ge hle
        change (β.toHomeomorph.symm (⟨p z.1, ⟨z.2.1, hge, z.2.2.2⟩⟩,
            gInv (⟨(p z.1).1, z.2.1⟩,
              g (⟨(p z.1).1, z.2.1⟩, (β.toHomeomorph ⟨z.1, ⟨z.2.1, hge, z.2.2.2⟩⟩).2)))).1 = z.1
        rw [hg_left]
        have h1 : (⟨p z.1, ⟨z.2.1, hge, z.2.2.2⟩⟩ : W ×ˢ segI c b) =
            (β.toHomeomorph ⟨z.1, ⟨z.2.1, hge, z.2.2.2⟩⟩).1 :=
          Subtype.ext (β.proj_toFun ⟨z.1, ⟨z.2.1, hge, z.2.2.2⟩⟩).symm
        rw [h1, Prod.mk.eta, Homeomorph.symm_apply_apply]
    right_inv := fun q => by
      dsimp only [toF, invF]
      split_ifs with hle hle' hle'
      · apply Prod.ext
        · apply Subtype.ext; exact α.proj_symm _ _
        · set zA := α.toHomeomorph.symm (⟨q.1.1, ⟨q.1.2.1, q.1.2.2.1, hle⟩⟩, q.2)
          have hsub : (⟨zA.1, ⟨(mem_preimage.mp (α.mem_preimage_symm (T := W ×ˢ segI a b) q.1.2 q.2)).1,
              (mem_preimage.mp (α.mem_preimage_symm (T := W ×ˢ segI a b) q.1.2 q.2)).2.1, hle'⟩⟩ :
              p ⁻¹' (W ×ˢ segI a c)) = zA := Subtype.ext rfl
          change (α.toHomeomorph ⟨zA.1, _⟩).2 = q.2
          exact congrArg Prod.snd ((congrArg α.toHomeomorph hsub).trans
            (α.toHomeomorph.apply_symm_apply (⟨q.1.1, ⟨q.1.2.1, q.1.2.2.1, hle⟩⟩, q.2)))
      · exfalso; apply hle'; rw [α.proj_symm]; exact hle
      · exfalso; apply hle; rw [β.proj_symm] at hle'; exact hle'
      · have hge : c ≤ (q.1.1.2 : ℝ) := le_of_not_ge hle
        apply Prod.ext
        · apply Subtype.ext; exact β.proj_symm _ _
        · set y0 := gInv (⟨q.1.1.1, q.1.2.1⟩, q.2)
          set zB := β.toHomeomorph.symm (⟨q.1.1, ⟨q.1.2.1, hge, q.1.2.2.2⟩⟩, y0)
          have hp1 : (p zB.1).1 = q.1.1.1 := by rw [β.proj_symm]
          have hsub : (⟨zB.1, ⟨(mem_preimage.mp (β.mem_preimage_symm (T := W ×ˢ segI a b) q.1.2 y0)).1,
              le_of_not_ge hle',
              (mem_preimage.mp (β.mem_preimage_symm (T := W ×ˢ segI a b) q.1.2 y0)).2.2⟩⟩ :
              p ⁻¹' (W ×ˢ segI c b)) = zB := Subtype.ext rfl
          have h2 : (β.toHomeomorph ⟨zB.1,
              ⟨(mem_preimage.mp (β.mem_preimage_symm (T := W ×ˢ segI a b) q.1.2 y0)).1,
               le_of_not_ge hle',
               (mem_preimage.mp (β.mem_preimage_symm (T := W ×ˢ segI a b) q.1.2 y0)).2.2⟩⟩).2 = y0 := by
            rw [hsub, Homeomorph.apply_symm_apply]
          have hx : (⟨(p zB.1).1, (mem_preimage.mp (β.mem_preimage_symm (T := W ×ˢ segI a b) q.1.2 y0)).1⟩ : W) =
              ⟨q.1.1.1, q.1.2.1⟩ := Subtype.ext hp1
          change g (⟨(p zB.1).1, _⟩, (β.toHomeomorph ⟨zB.1, _⟩).2) = q.2
          rw [h2, hx, hg_right]
    continuous_toFun := by
      let s1 : Set (p ⁻¹' (W ×ˢ segI a b)) := {z | ((p z.1).2 : ℝ) ≤ c}
      let s2 : Set (p ⁻¹' (W ×ˢ segI a b)) := {z | c ≤ ((p z.1).2 : ℝ)}
      have hpc : Continuous (fun z : p ⁻¹' (W ×ˢ segI a b) => ((p z.1).2 : ℝ)) :=
        continuous_subtype_val.comp (continuous_snd.comp (hp.comp continuous_subtype_val))
      have hs1 : IsClosed s1 := isClosed_le hpc continuous_const
      have hs2 : IsClosed s2 := isClosed_le continuous_const hpc
      have hs12 : s1 ∪ s2 = Set.univ := by
        ext z; simp only [mem_union, mem_univ, iff_true, s1, s2, mem_setOf_eq]
        exact le_total _ _
      apply continuous_of_closed_cover hs1 hs2 hs12
      · have hcont1 : Continuous (fun z : s1 =>
            ((⟨p z.1.1, z.1.2⟩ : W ×ˢ segI a b),
              (α.toHomeomorph ⟨z.1.1, ⟨z.1.2.1, z.1.2.2.1, z.2⟩⟩).2)) := by
          apply Continuous.prodMk
          · exact Continuous.subtype_mk (hp.comp (continuous_subtype_val.comp continuous_subtype_val)) _
          · exact continuous_snd.comp (α.toHomeomorph.continuous.comp
              (Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _))
        rw [continuousOn_iff_continuous_restrict]
        convert hcont1 using 1
        funext ⟨z, hz⟩
        change toF z = _
        dsimp only [toF]
        exact dif_pos hz
      · have hcont2 : Continuous (fun z : s2 =>
            ((⟨p z.1.1, z.1.2⟩ : W ×ˢ segI a b),
              g (⟨(p z.1.1).1, z.1.2.1⟩,
                (β.toHomeomorph ⟨z.1.1, ⟨z.1.2.1, z.2, z.1.2.2.2⟩⟩).2))) := by
          apply Continuous.prodMk
          · exact Continuous.subtype_mk (hp.comp (continuous_subtype_val.comp continuous_subtype_val)) _
          · apply hg_cont.comp
            apply Continuous.prodMk
            · exact Continuous.subtype_mk
                (continuous_fst.comp (hp.comp (continuous_subtype_val.comp continuous_subtype_val))) _
            · exact continuous_snd.comp (β.toHomeomorph.continuous.comp
                (Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _))
        rw [continuousOn_iff_continuous_restrict]
        convert hcont2 using 1
        funext ⟨z, hz⟩
        change toF z = _
        dsimp only [toF]
        split_ifs with hle
        · exact Prod.ext rfl (hto_eq z hle hz).symm
        · rfl
    continuous_invFun := by
      let t1 : Set ((W ×ˢ segI a b) × F) := {q | (q.1.1.2 : ℝ) ≤ c}
      let t2 : Set ((W ×ˢ segI a b) × F) := {q | c ≤ (q.1.1.2 : ℝ)}
      have hqc : Continuous (fun q : (W ×ˢ segI a b) × F => (q.1.1.2 : ℝ)) :=
        continuous_subtype_val.comp (continuous_snd.comp (continuous_subtype_val.comp continuous_fst))
      have ht1 : IsClosed t1 := isClosed_le hqc continuous_const
      have ht2 : IsClosed t2 := isClosed_le continuous_const hqc
      have ht12 : t1 ∪ t2 = Set.univ := by
        ext q; simp only [mem_union, mem_univ, iff_true, t1, t2, mem_setOf_eq]
        exact le_total _ _
      apply continuous_of_closed_cover ht1 ht2 ht12
      · have hcont1 : Continuous (fun q : t1 =>
            (⟨(α.toHomeomorph.symm (⟨q.1.1.1, ⟨q.1.1.2.1, q.1.1.2.2.1, q.2⟩⟩, q.1.2)).1,
              α.mem_preimage_symm q.1.1.2 q.1.2⟩ : p ⁻¹' (W ×ˢ segI a b))) := by
          apply Continuous.subtype_mk
          apply continuous_subtype_val.comp
          apply α.toHomeomorph.symm.continuous.comp
          apply Continuous.prodMk _ (continuous_snd.comp continuous_subtype_val)
          exact Continuous.subtype_mk (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)) _
        rw [continuousOn_iff_continuous_restrict]
        convert hcont1 using 1
        funext ⟨q, hq⟩
        change invF q = _
        dsimp only [invF]
        exact dif_pos hq
      · have hcont2 : Continuous (fun q : t2 =>
            (⟨(β.toHomeomorph.symm (⟨q.1.1.1, ⟨q.1.1.2.1, q.2, q.1.1.2.2.2⟩⟩,
                gInv (⟨q.1.1.1.1, q.1.1.2.1⟩, q.1.2))).1,
              β.mem_preimage_symm q.1.1.2 _⟩ : p ⁻¹' (W ×ˢ segI a b))) := by
          apply Continuous.subtype_mk
          apply continuous_subtype_val.comp
          apply β.toHomeomorph.symm.continuous.comp
          apply Continuous.prodMk
          · exact Continuous.subtype_mk
              (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)) _
          · apply hgInv_cont.comp
            apply Continuous.prodMk
            · exact Continuous.subtype_mk
                (continuous_fst.comp (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))) _
            · exact continuous_snd.comp continuous_subtype_val
        rw [continuousOn_iff_continuous_restrict]
        convert hcont2 using 1
        funext ⟨q, hq⟩
        change invF q = _
        dsimp only [invF]
        split_ifs with hle
        · exact Subtype.ext (hinv_eq q hle hq).symm
        · rfl
  }, ?_⟩
  intro z; change (toF z).1.1 = p z.1; dsimp only [toF]; split_ifs <;> rfl

/-- Glue `n + 1` consecutive trivializations over `[k/(n+1), (k+1)/(n+1)]` into `W ×ˢ univ`. -/
lemma exists_subTriv_cylinder_of_stack {E' X F : Type} [TopologicalSpace E'] [TopologicalSpace X]
    [TopologicalSpace F] {p : E' → X × I} (hp : Continuous p) {W : Set X} (n : ℕ)
    (h : ∀ k : Fin (n + 1),
      Nonempty (SubTriv (F := F) p (W ×ˢ segI ((k : ℝ) / (n + 1)) (((k : ℝ) + 1) / (n + 1))))) :
    Nonempty (SubTriv (F := F) p (W ×ˢ Set.univ)) := by
  have hpos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have hstep : ∀ m : ℕ, (hm : m ≤ n) →
      Nonempty (SubTriv (F := F) p (W ×ˢ segI 0 (((m : ℝ) + 1) / (n + 1)))) := by
    intro m
    induction m with
    | zero =>
      intro _
      have h0 := h ⟨0, Nat.succ_pos n⟩
      simpa using h0
    | succ m ih =>
      intro hm
      have ⟨α⟩ := ih (Nat.le_of_succ_le hm)
      have ⟨β⟩ := h ⟨m + 1, Nat.lt_succ_of_le hm⟩
      have hc : 0 ≤ ((m : ℝ) + 1) / (n + 1) := by positivity
      have hcb : ((m : ℝ) + 1) / (n + 1) ≤ ((m + 1 : ℕ) + 1 : ℝ) / (n + 1) := by
        apply div_le_div_of_nonneg_right _ hpos.le
        push_cast; linarith
      have hb1 : ((m + 1 : ℕ) + 1 : ℝ) / (n + 1) ≤ 1 := by
        rw [div_le_one hpos]
        have : (m + 1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hm
        push_cast; linarith
      have β' : SubTriv (F := F) p
          (W ×ˢ segI (((m : ℝ) + 1) / (n + 1)) (((m + 1 : ℕ) + 1 : ℝ) / (n + 1))) := by
        convert β using 2
        ext ⟨x, t⟩; simp [segI]
      exact ⟨SubTriv.glueI hp le_rfl hc hcb hb1 α β'⟩
  have ⟨τ⟩ := hstep n le_rfl
  have heq : W ×ˢ Set.univ ⊆ W ×ˢ segI 0 (((n : ℝ) + 1) / (n + 1)) := by
    rw [div_self hpos.ne']
    rintro ⟨x, t⟩ ⟨hx, _⟩
    exact ⟨hx, t.2.1, t.2.2⟩
  exact ⟨τ.restrict heq⟩

/-- Glue trivializations over pairwise disjoint open sets `{V s}` into one over `(⋃ s, V s) ×ˢ univ`. -/
lemma exists_subTriv_disjoint_union {E' X F α : Type} [TopologicalSpace E'] [TopologicalSpace X]
    [TopologicalSpace F] {p : E' → X × I} (hp : Continuous p)
    (V : α → Set X) (hopen : ∀ a, IsOpen (V a))
    (hdisj : Pairwise fun a b => Disjoint (V a) (V b))
    (htriv : ∀ a, Nonempty (SubTriv (F := F) p (V a ×ˢ Set.univ))) :
    Nonempty (SubTriv (F := F) p ((⋃ a, V a) ×ˢ Set.univ)) := by
  classical
  let τ : ∀ a, SubTriv (F := F) p (V a ×ˢ Set.univ) := fun a => (htriv a).some
  let W : Set X := ⋃ a, V a
  have pick : ∀ x : W, {a : α // x.1 ∈ V a} := fun x =>
    ⟨(mem_iUnion.mp x.2).choose, (mem_iUnion.mp x.2).choose_spec⟩
  have pick_unique : ∀ {x : X} {a b : α}, x ∈ V a → x ∈ V b → a = b := by
    intro x a b ha hb
    by_contra hne
    exact Set.disjoint_left.mp (hdisj hne) ha hb
  have snd_eq : ∀ {a b : α} (hab : a = b) (e : E')
      (ha : e ∈ p ⁻¹' (V a ×ˢ Set.univ)) (hb : e ∈ p ⁻¹' (V b ×ˢ Set.univ)),
      ((τ a).toHomeomorph ⟨e, ha⟩).2 = ((τ b).toHomeomorph ⟨e, hb⟩).2 := by
    intro a b hab e ha hb; subst hab; rfl
  have symm_eq : ∀ {a b : α} (hab : a = b) (q : X × I) (y : F)
      (ha : q ∈ V a ×ˢ Set.univ) (hb : q ∈ V b ×ˢ Set.univ),
      ((τ a).toHomeomorph.symm (⟨q, ha⟩, y)).1 = ((τ b).toHomeomorph.symm (⟨q, hb⟩, y)).1 := by
    intro a b hab q y ha hb; subst hab; rfl
  let toF : p ⁻¹' (W ×ˢ Set.univ) → (W ×ˢ Set.univ) × F := fun z =>
    let a := (pick ⟨(p z.1).1, z.2.1⟩).1
    let ha := (pick ⟨(p z.1).1, z.2.1⟩).2
    (⟨p z.1, z.2⟩, ((τ a).toHomeomorph ⟨z.1, ⟨ha, trivial⟩⟩).2)
  let invF : (W ×ˢ Set.univ) × F → p ⁻¹' (W ×ˢ Set.univ) := fun q =>
    let a := (pick ⟨q.1.1.1, q.1.2.1⟩).1
    let ha := (pick ⟨q.1.1.1, q.1.2.1⟩).2
    ⟨((τ a).toHomeomorph.symm (⟨q.1.1, ⟨ha, trivial⟩⟩, q.2)).1,
      (τ a).mem_preimage_symm q.1.2 q.2⟩
  refine ⟨⟨{
    toFun := toF
    invFun := invF
    left_inv := fun z => by
      apply Subtype.ext
      dsimp only [toF, invF]
      set a := (pick ⟨(p z.1).1, z.2.1⟩).1
      set ha := (pick ⟨(p z.1).1, z.2.1⟩).2
      have h1 : (⟨p z.1, ⟨ha, trivial⟩⟩ : V a ×ˢ Set.univ) =
          ((τ a).toHomeomorph ⟨z.1, ⟨ha, trivial⟩⟩).1 :=
        Subtype.ext ((τ a).proj_toFun ⟨z.1, ⟨ha, trivial⟩⟩).symm
      rw [h1, Prod.mk.eta, Homeomorph.symm_apply_apply]
    right_inv := fun q => by
      dsimp only [toF, invF]
      set a := (pick ⟨q.1.1.1, q.1.2.1⟩).1
      set ha := (pick ⟨q.1.1.1, q.1.2.1⟩).2
      set e := (τ a).toHomeomorph.symm (⟨q.1.1, ⟨ha, trivial⟩⟩, q.2)
      have hp1 : p e.1 = q.1.1 := (τ a).proj_symm _ _
      apply Prod.ext
      · apply Subtype.ext; exact hp1
      · have hmemW : (p e.1).1 ∈ W := by rw [hp1]; exact q.1.2.1
        have hpick : (pick ⟨(p e.1).1, hmemW⟩).1 = a := by
          have hx : (p e.1).1 = q.1.1.1 := congrArg Prod.fst hp1
          apply pick_unique (x := (p e.1).1)
          · exact (pick ⟨(p e.1).1, hmemW⟩).2
          · rw [hx]; exact ha
        rw [snd_eq hpick e.1 ⟨(pick ⟨(p e.1).1, hmemW⟩).2, trivial⟩ e.2]
        exact congrArg Prod.snd ((τ a).toHomeomorph.apply_symm_apply (⟨q.1.1, ⟨ha, trivial⟩⟩, q.2))
    continuous_toFun := by
      rw [continuous_iff_continuousAt]
      intro z
      set a := (pick ⟨(p z.1).1, z.2.1⟩).1
      set ha := (pick ⟨(p z.1).1, z.2.1⟩).2
      let U : Set (p ⁻¹' (W ×ˢ Set.univ)) := {w | (p w.1).1 ∈ V a}
      have hU_open : IsOpen U :=
        (hopen a).preimage (continuous_fst.comp (hp.comp continuous_subtype_val))
      let gU : p ⁻¹' (W ×ˢ Set.univ) → (W ×ˢ Set.univ) × F := fun w =>
        (⟨p w.1, w.2⟩,
          if hw : (p w.1).1 ∈ V a then ((τ a).toHomeomorph ⟨w.1, ⟨hw, trivial⟩⟩).2
          else ((τ a).toHomeomorph ⟨z.1, ⟨ha, trivial⟩⟩).2)
      have hcont_on : ContinuousOn gU U := by
        rw [continuousOn_iff_continuous_restrict]
        have h1 : Continuous (fun w : U =>
            ((⟨p w.1.1, w.1.2⟩ : W ×ˢ Set.univ),
              ((τ a).toHomeomorph ⟨w.1.1, ⟨w.2, trivial⟩⟩).2)) := by
          apply Continuous.prodMk
          · exact Continuous.subtype_mk (hp.comp (continuous_subtype_val.comp continuous_subtype_val)) _
          · exact continuous_snd.comp ((τ a).toHomeomorph.continuous.comp
              (Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _))
        convert h1 using 1
        funext ⟨w, hw⟩
        change gU w = _
        dsimp only [gU]
        exact Prod.ext rfl (dif_pos hw)
      have heq_on : ∀ w ∈ U, toF w = gU w := by
        intro w hw
        change (p w.1).1 ∈ V a at hw
        dsimp only [toF, gU]
        rw [dif_pos hw]
        have hpa : (pick ⟨(p w.1).1, w.2.1⟩).1 = a :=
          pick_unique (pick ⟨(p w.1).1, w.2.1⟩).2 hw
        exact Prod.ext rfl (snd_eq hpa w.1 _ _)
      exact (hcont_on.congr heq_on).continuousAt (hU_open.mem_nhds ha)
    continuous_invFun := by
      rw [continuous_iff_continuousAt]
      intro q
      set a := (pick ⟨q.1.1.1, q.1.2.1⟩).1
      set ha := (pick ⟨q.1.1.1, q.1.2.1⟩).2
      let U : Set ((W ×ˢ (Set.univ : Set I)) × F) := {r | r.1.1.1 ∈ V a}
      have hU_open : IsOpen U :=
        (hopen a).preimage (continuous_fst.comp (continuous_subtype_val.comp continuous_fst))
      let gU : (W ×ˢ Set.univ) × F → p ⁻¹' (W ×ˢ Set.univ) := fun r =>
        if hr : r.1.1.1 ∈ V a then
          ⟨((τ a).toHomeomorph.symm (⟨r.1.1, ⟨hr, trivial⟩⟩, r.2)).1,
            (τ a).mem_preimage_symm r.1.2 r.2⟩
        else invF q
      have hcont_on : ContinuousOn gU U := by
        rw [continuousOn_iff_continuous_restrict]
        have h1 : Continuous (fun r : U =>
            (⟨((τ a).toHomeomorph.symm (⟨r.1.1.1, ⟨r.2, trivial⟩⟩, r.1.2)).1,
              (τ a).mem_preimage_symm r.1.1.2 r.1.2⟩ : p ⁻¹' (W ×ˢ Set.univ))) := by
          apply Continuous.subtype_mk
          apply continuous_subtype_val.comp
          apply (τ a).toHomeomorph.symm.continuous.comp
          apply Continuous.prodMk _ (continuous_snd.comp continuous_subtype_val)
          exact Continuous.subtype_mk
            (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)) _
        convert h1 using 1
        funext ⟨r, hr⟩
        change gU r = _
        dsimp only [gU]
        exact dif_pos hr
      have heq_on : ∀ r ∈ U, invF r = gU r := by
        intro r hr
        change r.1.1.1 ∈ V a at hr
        dsimp only [invF, gU]
        rw [dif_pos hr]
        have hpa : (pick ⟨r.1.1.1, r.1.2.1⟩).1 = a :=
          pick_unique (pick ⟨r.1.1.1, r.1.2.1⟩).2 hr
        exact Subtype.ext (symm_eq hpa r.1.1 r.2 _ _)
      exact (hcont_on.congr heq_on).continuousAt (hU_open.mem_nhds ha)
  }, fun _ => rfl⟩⟩

/-! ### Part 2: Continuity of compact infimum, finite sup/inf, and Dold's cylinder refinement -/

lemma continuous_sInf_compact {X K : Type*} [TopologicalSpace X] [TopologicalSpace K]
    [CompactSpace K] [Nonempty K] {f : X × K → ℝ} (hf : Continuous f) :
    Continuous (fun x : X => sInf (Set.range fun t : K => f (x, t))) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [Metric.continuousAt_iff']
  intro ε hε
  have hbdd : ∀ x, BddBelow (Set.range fun t : K => f (x, t)) := fun x =>
    (isCompact_univ.image (hf.comp (continuous_const.prodMk continuous_id))).bddBelow.mono
      (by rintro _ ⟨t, rfl⟩; exact ⟨t, mem_univ _, rfl⟩)
  obtain ⟨t₀, _, ht₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
    (hf.comp (continuous_const.prodMk continuous_id)).continuousOn
  have hval : sInf (Set.range fun t : K => f (x₀, t)) = f (x₀, t₀) := by
    apply le_antisymm
    · exact csInf_le (hbdd x₀) ⟨t₀, rfl⟩
    · exact le_csInf (Set.range_nonempty _) (by rintro _ ⟨t, rfl⟩; exact ht₀ (mem_univ t))
  have hU1_open : IsOpen {x : X | f (x, t₀) < f (x₀, t₀) + ε} :=
    isOpen_lt (hf.comp (continuous_id.prodMk continuous_const)) continuous_const
  have hx0_U1 : x₀ ∈ {x : X | f (x, t₀) < f (x₀, t₀) + ε} := by
    change f (x₀, t₀) < f (x₀, t₀) + ε; linarith
  have hN_open : IsOpen {p : X × K | f (x₀, t₀) - ε / 2 < f p} :=
    isOpen_lt continuous_const hf
  have hsub : ({x₀} : Set X) ×ˢ (Set.univ : Set K) ⊆ {p : X × K | f (x₀, t₀) - ε / 2 < f p} := by
    rintro ⟨x, t⟩ ⟨hx, _⟩
    simp only [mem_singleton_iff] at hx
    rw [hx]
    change f (x₀, t₀) - ε / 2 < f (x₀, t)
    have hmin : f (x₀, t₀) ≤ f (x₀, t) := ht₀ (mem_univ t)
    linarith
  obtain ⟨U2, V2, hU2_open, _, hx0_U2, hV2, hUV⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ hN_open hsub
  filter_upwards [(hU1_open.inter hU2_open).mem_nhds ⟨hx0_U1, hx0_U2 rfl⟩] with x ⟨hx1, hx2⟩
  change f (x, t₀) < f (x₀, t₀) + ε at hx1
  rw [Real.dist_eq, abs_lt, hval]
  constructor
  · have hge : f (x₀, t₀) - ε / 2 ≤ sInf (Set.range fun t : K => f (x, t)) := by
      apply le_csInf (Set.range_nonempty _)
      rintro _ ⟨t, rfl⟩
      exact le_of_lt (hUV ⟨hx2, hV2 (mem_univ t)⟩)
    linarith
  · have hle : sInf (Set.range fun t : K => f (x, t)) ≤ f (x, t₀) :=
      csInf_le (hbdd x) ⟨t₀, rfl⟩
    linarith

lemma continuous_finsum_of_locallyFinite {X α : Type*} [TopologicalSpace X]
    {f : α → X → ℝ} (hcont : ∀ a, Continuous (f a))
    (hlf : LocallyFinite fun a => Function.support (f a)) :
    Continuous (fun x => ∑ᶠ a, f a x) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  obtain ⟨t, ht, hfin⟩ := hlf x₀
  have hEq : (fun x => ∑ᶠ a, f a x) =ᶠ[𝓝 x₀] (fun x => ∑ a ∈ hfin.toFinset, f a x) := by
    filter_upwards [ht] with x hx
    rw [finsum_eq_sum_of_support_subset]
    intro a ha
    simp only [Finset.mem_coe, Set.Finite.mem_toFinset]
    exact ⟨x, ha, hx⟩
  exact (continuous_finsetSum _ fun a _ => hcont a).continuousAt.congr hEq.symm

lemma continuous_finset_sup' {X α : Type*} [TopologicalSpace X]
    (s : Finset α) (hs : s.Nonempty) (f : α → X → ℝ) (hf : ∀ a ∈ s, Continuous (f a)) :
    Continuous (fun x => s.sup' hs (fun a => f a x)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa using hf a (Finset.mem_singleton_self a)
  | cons a s ha hs' ih =>
    have hfun : (fun x => (s.cons a ha).sup' ⟨a, Finset.mem_cons_self a s⟩ (fun b => f b x)) =
        fun x => max (f a x) (s.sup' hs' (fun b => f b x)) := by
      funext x
      rw [Finset.sup'_cons hs']
    rw [hfun]
    exact (hf a (Finset.mem_cons_self a s)).max
      (ih fun b hb => hf b (Finset.mem_cons_of_mem hb))

lemma continuous_finset_inf' {X α : Type*} [TopologicalSpace X]
    (s : Finset α) (hs : s.Nonempty) (f : α → X → ℝ) (hf : ∀ a ∈ s, Continuous (f a)) :
    Continuous (fun x => s.inf' hs (fun a => f a x)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa using hf a (Finset.mem_singleton_self a)
  | cons a s ha hs' ih =>
    have hfun : (fun x => (s.cons a ha).inf' ⟨a, Finset.mem_cons_self a s⟩ (fun b => f b x)) =
        fun x => min (f a x) (s.inf' hs' (fun b => f b x)) := by
      funext x
      rw [Finset.inf'_cons hs']
    rw [hfun]
    exact (hf a (Finset.mem_cons_self a s)).min
      (ih fun b hb => hf b (Finset.mem_cons_of_mem hb))

noncomputable def maxZero {α : Type*} (F : Finset α) (h : α → ℝ) : ℝ :=
  if hne : F.Nonempty then max 0 (F.sup' hne h) else 0

lemma iSup_eq_maxZero {α : Type*} (F : Finset α) (h : α → ℝ)
    (hnn : ∀ a, 0 ≤ h a) (hzero : ∀ a, a ∉ F → h a = 0) :
    iSup h = maxZero F h := by
  classical
  by_cases hne : F.Nonempty
  · have hα : Nonempty α := ⟨hne.choose⟩
    have hbdd : BddAbove (Set.range h) := by
      refine ⟨max 0 (F.sup' hne h), ?_⟩
      rintro _ ⟨a, rfl⟩
      by_cases ha : a ∈ F
      · exact le_trans (Finset.le_sup' h ha) (le_max_right _ _)
      · rw [hzero a ha]; exact le_max_left _ _
    simp only [maxZero, dif_pos hne]
    apply le_antisymm
    · apply ciSup_le
      intro a
      by_cases ha : a ∈ F
      · exact le_trans (Finset.le_sup' h ha) (le_max_right _ _)
      · rw [hzero a ha]; exact le_max_left _ _
    · apply max_le
      · exact le_trans (hnn hne.choose) (le_ciSup hbdd hne.choose)
      · exact Finset.sup'_le _ _ fun a _ => le_ciSup hbdd a
  · simp only [maxZero, dif_neg hne]
    have hall : ∀ a, h a = 0 := fun a => hzero a (fun ha => hne ⟨a, ha⟩)
    by_cases hα : Nonempty α
    · have hfun : h = fun _ => 0 := funext hall
      rw [hfun, ciSup_const]
    · rw [not_nonempty_iff] at hα
      rw [iSup, Set.range_eq_empty, Real.sSup_empty]

lemma continuous_maxZero {X α : Type*} [TopologicalSpace X] (F : Finset α)
    (f : α → X → ℝ) (hf : ∀ a ∈ F, Continuous (f a)) :
    Continuous (fun x => maxZero F (fun a => f a x)) := by
  classical
  by_cases hne : F.Nonempty
  · simp only [maxZero, dif_pos hne]
    exact continuous_const.max (continuous_finset_sup' F hne f hf)
  · simp only [maxZero, dif_neg hne]
    exact continuous_const

lemma continuous_iSup_of_locallyFinite {X α : Type*} [TopologicalSpace X]
    {f : α → X → ℝ} (hcont : ∀ a, Continuous (f a)) (hnn : ∀ a x, 0 ≤ f a x)
    (hlf : LocallyFinite fun a => Function.support (f a)) :
    Continuous (fun x => iSup fun a => f a x) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  obtain ⟨t, ht, hfin⟩ := hlf x₀
  have hEq : (fun x => iSup fun a => f a x) =ᶠ[𝓝 x₀]
      (fun x => maxZero hfin.toFinset (fun a => f a x)) := by
    filter_upwards [ht] with x hx
    apply iSup_eq_maxZero _ _ (fun a => hnn a x)
    intro a ha
    by_contra hne
    exact ha (hfin.mem_toFinset.mpr ⟨x, hne, hx⟩)
  exact (continuous_maxZero _ _ fun a _ => hcont a).continuousAt.congr hEq.symm

lemma exists_nhds_finset_I {X ι : Type*} [TopologicalSpace X]
    {u : ι → X × I → ℝ} (hlf : LocallyFinite fun i => Function.support (u i)) (x₀ : X) :
    ∃ (N : Set X) (F₀ : Finset ι), IsOpen N ∧ x₀ ∈ N ∧
      ∀ i ∉ F₀, ∀ x ∈ N, ∀ t : I, u i (x, t) = 0 := by
  classical
  have hloc : ∀ t : I, ∃ (Nt : Set X) (Jt : Set I),
      IsOpen Nt ∧ IsOpen Jt ∧ x₀ ∈ Nt ∧ t ∈ Jt ∧
      {i : ι | (Function.support (u i) ∩ (Nt ×ˢ Jt)).Nonempty}.Finite := by
    intro t
    obtain ⟨W, hW, hfin⟩ := hlf (x₀, t)
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hW
    obtain ⟨A, hA, B, hB, hAB⟩ := hW
    obtain ⟨Nt, hNtA, hNt_open, hxNt⟩ := mem_nhds_iff.mp hA
    obtain ⟨Jt, hJtB, hJt_open, htJt⟩ := mem_nhds_iff.mp hB
    refine ⟨Nt, Jt, hNt_open, hJt_open, hxNt, htJt, hfin.subset ?_⟩
    rintro i ⟨q, hq1, hq2⟩
    exact ⟨q, hq1, hAB ⟨hNtA hq2.1, hJtB hq2.2⟩⟩
  choose Nt Jt hNt_open hJt_open hxNt htJt hfin using hloc
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover Jt hJt_open
    (fun t _ => mem_iUnion.mpr ⟨t, htJt t⟩)
  refine ⟨⋂ t ∈ s, Nt t, s.biUnion (fun t => (hfin t).toFinset),
    isOpen_biInter_finset (fun t _ => hNt_open t),
    mem_iInter₂.mpr (fun t _ => hxNt t), ?_⟩
  intro i hi x hx t
  have ht_mem : t ∈ ⋃ r ∈ s, Jt r := hs (mem_univ t)
  simp only [mem_iUnion, exists_prop] at ht_mem
  obtain ⟨r, hrs, htr⟩ := ht_mem
  by_contra hne
  apply hi
  rw [Finset.mem_biUnion]
  refine ⟨r, hrs, (hfin r).mem_toFinset.mpr ?_⟩
  exact ⟨(x, t), hne, mem_iInter₂.mp hx r hrs, htr⟩

/-- Step 2 (Dold's cylinder refinement): From a numerable trivializing cover of `X × I`,
produce a locally finite partition of unity on `X` whose supports have trivial cylinders `W ×ˢ univ`. -/
lemma exists_numerable_cylinder_cover {E' X F ι : Type} [TopologicalSpace E']
    [TopologicalSpace X] [TopologicalSpace F]
    {p : E' → X × I} (hp : Continuous p)
    (u : ι → X × I → ℝ) (hu_cont : ∀ i, Continuous (u i)) (hu_nn : ∀ i q, 0 ≤ u i q)
    (hu_lf : LocallyFinite fun i => Function.support (u i))
    (hu_sum : ∀ q, ∑ᶠ i, u i q = 1)
    (U : ι → Set (X × I)) (hsub : ∀ i, Function.support (u i) ⊆ U i)
    (htriv : ∀ i, Nonempty (SubTriv (F := F) p (U i))) :
    ∃ (J : Type) (ψ : J → X → ℝ),
      (∀ j, Continuous (ψ j)) ∧
      (∀ j x, 0 ≤ ψ j x) ∧
      (LocallyFinite fun j => Function.support (ψ j)) ∧
      (∀ x, ∑ᶠ j, ψ j x = 1) ∧
      (∀ j, Nonempty (SubTriv (F := F) p (Function.support (ψ j) ×ˢ Set.univ))) := by
  classical
  let segFin (m : ℕ) (k : Fin (m + 1)) : Set I :=
    segI ((k : ℝ) / (m + 1)) (((k : ℝ) + 1) / (m + 1))
  have hseg_compact : ∀ m (k : Fin (m + 1)), CompactSpace (segFin m k) := fun m k => by
    have hcl : IsClosed (segFin m k) := by
      exact (isClosed_le continuous_const continuous_subtype_val).inter
        (isClosed_le continuous_subtype_val continuous_const)
    exact isCompact_iff_compactSpace.mp hcl.isCompact
  have hseg_ne : ∀ m (k : Fin (m + 1)), Nonempty (segFin m k) := fun m k => by
    have hpos : (0 : ℝ) < (m + 1 : ℝ) := by positivity
    have h0 : (0 : ℝ) ≤ (k : ℝ) / (m + 1) := by positivity
    have h1 : (k : ℝ) / (m + 1) ≤ 1 := by
      rw [div_le_one hpos]
      have : (k : ℕ) ≤ m := Nat.lt_succ_iff.mp k.2
      exact_mod_cast (by omega : (k : ℕ) ≤ m + 1)
    have hle : (k : ℝ) / (m + 1) ≤ ((k : ℝ) + 1) / (m + 1) :=
      div_le_div_of_nonneg_right (by linarith) hpos.le
    exact ⟨⟨⟨(k : ℝ) / (m + 1), h0, h1⟩, le_rfl, hle⟩⟩
  let infSeg (m : ℕ) (k : Fin (m + 1)) (i : ι) (x : X) : ℝ :=
    sInf (Set.range fun t : segFin m k => u i (x, t.1))
  have hinf_cont : ∀ m k i, Continuous (infSeg m k i) := fun m k i => by
    haveI := hseg_compact m k
    haveI := hseg_ne m k
    exact continuous_sInf_compact ((hu_cont i).comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd)))
  have hinf_nn : ∀ m k i x, 0 ≤ infSeg m k i x := fun m k i x => by
    haveI := hseg_ne m k
    exact le_csInf (Set.range_nonempty _) (by rintro _ ⟨t, rfl⟩; exact hu_nn i (x, t.1))
  have hinf_le : ∀ m k i x (t : segFin m k), infSeg m k i x ≤ u i (x, t.1) := fun m k i x t =>
    csInf_le (⟨0, by rintro _ ⟨s, rfl⟩; exact hu_nn i (x, s.1)⟩ : BddBelow _) ⟨t, rfl⟩
  have hinf_pos : ∀ m k i x, (∀ t ∈ segFin m k, 0 < u i (x, t)) → 0 < infSeg m k i x := by
    intro m k i x hpos_u
    haveI := hseg_compact m k
    haveI := hseg_ne m k
    obtain ⟨t₀, _, ht₀⟩ := (isCompact_univ (X := segFin m k)).exists_isMinOn Set.univ_nonempty
      ((hu_cont i).comp (continuous_const.prodMk continuous_subtype_val)).continuousOn
    have hge : u i (x, t₀.1) ≤ infSeg m k i x :=
      le_csInf (Set.range_nonempty _) (by rintro _ ⟨t, rfl⟩; exact ht₀ (mem_univ t))
    exact lt_of_lt_of_le (hpos_u t₀.1 t₀.2) hge
  let v (m : ℕ) (α : Fin (m + 1) → ι) (x : X) : ℝ :=
    ∏ k : Fin (m + 1), infSeg m k (α k) x
  have hv_cont : ∀ m α, Continuous (v m α) := fun m α =>
    continuous_finset_prod _ fun k _ => hinf_cont m k (α k)
  have hv_nn : ∀ m α x, 0 ≤ v m α x := fun m α x =>
    Finset.prod_nonneg fun k _ => hinf_nn m k (α k) x
  have hv_lf : ∀ m, LocallyFinite fun α : Fin (m + 1) → ι => Function.support (v m α) := by
    intro m x₀
    obtain ⟨N, F₀, hN_open, hxN, hF₀⟩ := exists_nhds_finset_I hu_lf x₀
    refine ⟨N, hN_open.mem_nhds hxN, ?_⟩
    have hsub_fin : {α : Fin (m + 1) → ι | (Function.support (v m α) ∩ N).Nonempty} ⊆
        (Fintype.piFinset (fun _ : Fin (m + 1) => F₀) : Set (Fin (m + 1) → ι)) := by
      rintro α ⟨x, hx_supp, hx_N⟩
      simp only [Finset.mem_coe, Fintype.mem_piFinset]
      intro k
      by_contra hnot
      have h0 : infSeg m k (α k) x = 0 := by
        have t0 : segFin m k := (hseg_ne m k).some
        exact le_antisymm
          (le_trans (hinf_le m k (α k) x t0) (le_of_eq (hF₀ (α k) hnot x hx_N t0.1)))
          (hinf_nn m k (α k) x)
      have hv0 : v m α x = 0 := Finset.prod_eq_zero (Finset.mem_univ k) h0
      exact hx_supp hv0
    exact (Finset.finite_toSet _).subset hsub_fin
  let g (m : ℕ) (x : X) : ℝ := ∑ᶠ α : Fin (m + 1) → ι, v m α x
  have hg_cont : ∀ m, Continuous (g m) := fun m =>
    continuous_finsum_of_locallyFinite (hv_cont m) (hv_lf m)
  have hg_nn : ∀ m x, 0 ≤ g m x := fun m x =>
    finsum_nonneg fun α => hv_nn m α x
  have hg_le_one : ∀ m x, g m x ≤ 1 := by
    intro m x
    obtain ⟨N, F₀, _, hxN, hF₀⟩ := exists_nhds_finset_I hu_lf x
    let Fpi : Finset (Fin (m + 1) → ι) := Fintype.piFinset (fun _ => F₀)
    have hsupp : Function.support (fun α => v m α x) ⊆ (Fpi : Set (Fin (m + 1) → ι)) := by
      intro α hα
      simp only [Finset.mem_coe, Fpi, Fintype.mem_piFinset]
      intro k
      by_contra hnot
      have t0 := (hseg_ne m k).some
      have h0 : infSeg m k (α k) x = 0 := le_antisymm
        (le_trans (hinf_le m k (α k) x t0) (le_of_eq (hF₀ (α k) hnot x hxN t0.1)))
        (hinf_nn m k (α k) x)
      exact hα (Finset.prod_eq_zero (Finset.mem_univ k) h0)
    have hsum_eq : g m x = ∑ α ∈ Fpi, ∏ k : Fin (m + 1), infSeg m k (α k) x :=
      finsum_eq_sum_of_support_subset _ hsupp
    have hprod_sum : (∑ α ∈ Fpi, ∏ k : Fin (m + 1), infSeg m k (α k) x) =
        ∏ k : Fin (m + 1), ∑ i ∈ F₀, infSeg m k i x := by
      have h1 : (∏ k : Fin (m + 1), ∑ i ∈ F₀, infSeg m k i x) =
          ∏ k : Fin (m + 1), ∑ i : F₀, infSeg m k i.1 x := by
        congr 1; funext k; exact (Finset.sum_coe_sort F₀ _).symm
      rw [h1, Fintype.prod_sum]
      refine Finset.sum_bij (fun α hα => fun k => (⟨α k, (Fintype.mem_piFinset.mp hα) k⟩ : F₀))
        (fun _ _ => Finset.mem_univ _)
        (fun α₁ _ α₂ _ h => by funext k; exact congrArg Subtype.val (congrFun h k))
        (fun β _ => ⟨fun k => (β k).1, Fintype.mem_piFinset.mpr fun k => (β k).2, rfl⟩)
        (fun _ _ => rfl)
    rw [hsum_eq, hprod_sum]
    refine Finset.prod_le_one (fun k _ => Finset.sum_nonneg fun i _ => hinf_nn m k i x) ?_
    intro k _
    have t0 := (hseg_ne m k).some
    calc ∑ i ∈ F₀, infSeg m k i x
        ≤ ∑ i ∈ F₀, u i (x, t0.1) := Finset.sum_le_sum fun i _ => hinf_le m k i x t0
      _ = ∑ᶠ i, u i (x, t0.1) := by
          symm
          apply finsum_eq_sum_of_support_subset
          intro i hi
          by_contra hnot
          exact hi (hF₀ i hnot x hxN t0.1)
      _ = 1 := hu_sum (x, t0.1)
  have hg_cover : ∀ x : X, ∃ m : ℕ, 0 < g m x := by
    intro x
    let O : ι → Set I := fun i => {t : I | 0 < u i (x, t)}
    have hO_open : ∀ i, IsOpen (O i) := fun i =>
      isOpen_lt continuous_const ((hu_cont i).comp (continuous_const.prodMk continuous_id))
    have hO_cov : (Set.univ : Set I) ⊆ ⋃ i, O i := by
      intro t _
      have h1 : ∑ᶠ i, u i (x, t) = 1 := hu_sum (x, t)
      have hne : ∃ i, u i (x, t) ≠ 0 := by
        by_contra hall
        push_neg at hall
        have : ∑ᶠ i, u i (x, t) = 0 := by simp [hall]
        linarith
      obtain ⟨i, hi⟩ := hne
      exact mem_iUnion.mpr ⟨i, lt_of_le_of_ne (hu_nn i (x, t)) hi.symm⟩
    obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_univ hO_open hO_cov
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
    have hpos : (0 : ℝ) < (m + 1 : ℝ) := by positivity
    have hchoice : ∀ k : Fin (m + 1), ∃ i : ι, ∀ t ∈ segFin m k, 0 < u i (x, t) := by
      intro k
      have hk0 : (0 : ℝ) ≤ (k : ℝ) / (m + 1) := by positivity
      have hk1 : (k : ℝ) / (m + 1) ≤ 1 := by
        rw [div_le_one hpos]
        have : (k : ℕ) ≤ m := Nat.lt_succ_iff.mp k.2
        exact_mod_cast (by omega : (k : ℕ) ≤ m + 1)
      let tk : I := ⟨(k : ℝ) / (m + 1), hk0, hk1⟩
      obtain ⟨i, hi⟩ := hleb tk (mem_univ tk)
      refine ⟨i, fun t ht => hi ?_⟩
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
      have h1 : (k : ℝ) / (m + 1) ≤ (t : ℝ) := ht.1
      have h2 : (t : ℝ) ≤ ((k : ℝ) + 1) / (m + 1) := ht.2
      have hdiff : (t : ℝ) - (k : ℝ) / (m + 1) ≤ 1 / (m + 1 : ℝ) := by
        have : ((k : ℝ) + 1) / (m + 1) - (k : ℝ) / (m + 1) = 1 / (m + 1 : ℝ) := by ring
        linarith
      constructor <;> linarith
    choose α hα using hchoice
    have hv_pos : 0 < v m α x :=
      Finset.prod_pos fun k _ => hinf_pos m k (α k) x (hα k)
    refine ⟨m, lt_of_lt_of_le hv_pos ?_⟩
    obtain ⟨N, F₀, _, hxN, hF₀⟩ := exists_nhds_finset_I hu_lf x
    let Fpi : Finset (Fin (m + 1) → ι) := Fintype.piFinset (fun _ => F₀)
    have hsupp : Function.support (fun β => v m β x) ⊆ (Fpi : Set (Fin (m + 1) → ι)) := by
      intro β hβ
      simp only [Finset.mem_coe, Fpi, Fintype.mem_piFinset]
      intro k
      by_contra hnot
      have t0 := (hseg_ne m k).some
      have h0 : infSeg m k (β k) x = 0 := le_antisymm
        (le_trans (hinf_le m k (β k) x t0) (le_of_eq (hF₀ (β k) hnot x hxN t0.1)))
        (hinf_nn m k (β k) x)
      exact hβ (Finset.prod_eq_zero (Finset.mem_univ k) h0)
    have hα_mem : α ∈ Fpi := hsupp (ne_of_gt hv_pos)
    rw [show g m x = ∑ β ∈ Fpi, v m β x from finsum_eq_sum_of_support_subset _ hsupp]
    exact Finset.single_le_sum (fun β _ => hv_nn m β x) hα_mem
  have hv_triv : ∀ m (α : Fin (m + 1) → ι),
      Nonempty (SubTriv (F := F) p (Function.support (v m α) ×ˢ Set.univ)) := by
    intro m α
    apply exists_subTriv_cylinder_of_stack hp m
    intro k
    have hsub_k : Function.support (v m α) ×ˢ segFin m k ⊆ U (α k) := by
      rintro ⟨x, t⟩ ⟨hx, ht⟩
      apply hsub (α k)
      have hv_pos : 0 < v m α x := lt_of_le_of_ne (hv_nn m α x) (Ne.symm hx)
      have hinf_k_pos : 0 < infSeg m k (α k) x := by
        by_contra hle
        have h0 : infSeg m k (α k) x = 0 := le_antisymm (le_of_not_gt hle) (hinf_nn m k (α k) x)
        have : v m α x = 0 := Finset.prod_eq_zero (Finset.mem_univ k) h0
        linarith
      exact ne_of_gt (lt_of_lt_of_le hinf_k_pos (hinf_le m k (α k) x ⟨t, ht⟩))
    exact ⟨(htriv (α k)).some.restrict hsub_k⟩
  -- Dold shrinking across m : ℕ
  let s (m : ℕ) (x : X) : ℝ :=
    max 0 (g m x - (m + 1 : ℝ) * ∑ r ∈ Finset.range m, g r x)
  have hs_cont : ∀ m, Continuous (s m) := fun m =>
    continuous_const.max ((hg_cont m).sub
      (continuous_const.mul (continuous_finsetSum _ fun r _ => hg_cont r)))
  have hs_nn : ∀ m x, 0 ≤ s m x := fun m x => le_max_left _ _
  have hs_lf : LocallyFinite fun m : ℕ => Function.support (s m) := by
    intro x₀
    obtain ⟨m₀, hm₀⟩ := hg_cover x₀
    let ε : ℝ := g m₀ x₀ / 2
    have hε : 0 < ε := by positivity
    let U₀ : Set X := {x : X | ε < g m₀ x}
    have hU₀_open : IsOpen U₀ := isOpen_lt continuous_const (hg_cont m₀)
    have hx₀_U₀ : x₀ ∈ U₀ := by change g m₀ x₀ / 2 < g m₀ x₀; linarith
    obtain ⟨M, hM⟩ := exists_nat_gt (1 / ε)
    let N : ℕ := max (m₀ + 1) M
    refine ⟨U₀, hU₀_open.mem_nhds hx₀_U₀, ?_⟩
    have hsubN : {m : ℕ | (Function.support (s m) ∩ U₀).Nonempty} ⊆ (Finset.range N : Set ℕ) := by
      rintro m ⟨x, hx_supp, hx_U₀⟩
      rw [Finset.mem_coe, Finset.mem_range]
      by_contra hge
      push_neg at hge
      have hm0_lt : m₀ < m := lt_of_lt_of_le (Nat.lt_of_succ_le (le_max_left _ _)) hge
      have hM_le : (M : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) hge
      have hsum_ge : ε < ∑ r ∈ Finset.range m, g r x :=
        lt_of_lt_of_le hx_U₀ (Finset.single_le_sum (fun r _ => hg_nn r x)
          (Finset.mem_range.mpr hm0_lt))
      have h1_lt : (1 : ℝ) < (m + 1 : ℝ) * ∑ r ∈ Finset.range m, g r x := by
        have h1 : 1 < (M : ℝ) * ε := (div_lt_iff₀ hε).mp hM
        have h2 : (M : ℝ) * ε < (m + 1 : ℝ) * ∑ r ∈ Finset.range m, g r x := by
          have : (M : ℝ) ≤ (m + 1 : ℝ) := by linarith
          nlinarith
        linarith
      have hs0 : s m x = 0 := max_eq_left (by linarith [hg_le_one m x])
      exact hx_supp hs0
    exact (Finset.finite_toSet _).subset hsubN
  let J := Σ m : ℕ, Fin (m + 1) → ι
  let w (q : J) (x : X) : ℝ := s q.1 x * v q.1 q.2 x
  have hw_cont : ∀ q, Continuous (w q) := fun q => (hs_cont q.1).mul (hv_cont q.1 q.2)
  have hw_nn : ∀ q x, 0 ≤ w q x := fun q x => mul_nonneg (hs_nn q.1 x) (hv_nn q.1 q.2 x)
  have hw_lf : LocallyFinite fun q : J => Function.support (w q) := by
    intro x₀
    obtain ⟨U₁, hU₁, hfin_s⟩ := hs_lf x₀
    obtain ⟨N, F₀, hN_open, hxN, hF₀⟩ := exists_nhds_finset_I hu_lf x₀
    refine ⟨U₁ ∩ N, Filter.inter_mem hU₁ (hN_open.mem_nhds hxN), ?_⟩
    let Sfin : Finset J := hfin_s.toFinset.sigma
      (fun m => Fintype.piFinset (fun _ : Fin (m + 1) => F₀))
    have hsubS : {q : J | (Function.support (w q) ∩ (U₁ ∩ N)).Nonempty} ⊆ (Sfin : Set J) := by
      rintro ⟨m, α⟩ ⟨x, hwx, hxU1, hxN'⟩
      rw [Finset.mem_coe, Finset.mem_sigma]
      have hs_ne : s m x ≠ 0 := left_ne_zero_of_mul hwx
      have hv_ne : v m α x ≠ 0 := right_ne_zero_of_mul hwx
      refine ⟨hfin_s.mem_toFinset.mpr ⟨x, hs_ne, hxU1⟩, ?_⟩
      rw [Fintype.mem_piFinset]
      intro k
      by_contra hnot
      have t0 := (hseg_ne m k).some
      have h0 : infSeg m k (α k) x = 0 := le_antisymm
        (le_trans (hinf_le m k (α k) x t0) (le_of_eq (hF₀ (α k) hnot x hxN' t0.1)))
        (hinf_nn m k (α k) x)
      exact hv_ne (Finset.prod_eq_zero (Finset.mem_univ k) h0)
    exact (Finset.finite_toSet _).subset hsubS
  let Ssum (x : X) : ℝ := ∑ᶠ q : J, w q x
  have hS_cont : Continuous Ssum := continuous_finsum_of_locallyFinite hw_cont hw_lf
  have hS_pos : ∀ x : X, 0 < Ssum x := by
    intro x
    let m₀ := Nat.find (hg_cover x)
    have hm₀_pos : 0 < g m₀ x := Nat.find_spec (hg_cover x)
    have hm₀_min : ∀ r < m₀, g r x = 0 := fun r hr =>
      le_antisymm (le_of_not_gt (Nat.find_min (hg_cover x) hr)) (hg_nn r x)
    have hs_pos : 0 < s m₀ x := by
      have hsum0 : ∑ r ∈ Finset.range m₀, g r x = 0 :=
        Finset.sum_eq_zero fun r hr => hm₀_min r (Finset.mem_range.mp hr)
      simp only [s, hsum0, mul_zero, sub_zero, max_eq_right (le_of_lt hm₀_pos)]
      exact hm₀_pos
    have hex_α : ∃ α : Fin (m₀ + 1) → ι, 0 < v m₀ α x := by
      by_contra hall
      push_neg at hall
      have h0 : ∀ α, v m₀ α x = 0 := fun α => le_antisymm (hall α) (hv_nn m₀ α x)
      have : g m₀ x = 0 := by simp [g, h0]
      linarith
    obtain ⟨α, hα⟩ := hex_α
    have hw_pos : 0 < w ⟨m₀, α⟩ x := mul_pos hs_pos hα
    obtain ⟨t, ht, hfin⟩ := hw_lf x
    have hx_t : x ∈ t := mem_of_mem_nhds ht
    have hsupp : Function.support (fun q => w q x) ⊆ (hfin.toFinset : Set J) := fun q hq => by
      simp only [Finset.mem_coe, Set.Finite.mem_toFinset]
      exact ⟨x, hq, hx_t⟩
    have hmem : (⟨m₀, α⟩ : J) ∈ hfin.toFinset := hsupp (ne_of_gt hw_pos)
    rw [show Ssum x = ∑ q ∈ hfin.toFinset, w q x from finsum_eq_sum_of_support_subset _ hsupp]
    exact lt_of_lt_of_le hw_pos (Finset.single_le_sum (fun q _ => hw_nn q x) hmem)
  let ψ (q : J) (x : X) : ℝ := w q x / Ssum x
  refine ⟨J, ψ, ?_, ?_, ?_, ?_, ?_⟩
  · intro q; exact (hw_cont q).div hS_cont (fun x => ne_of_gt (hS_pos x))
  · intro q x; exact div_nonneg (hw_nn q x) (le_of_lt (hS_pos x))
  · intro x₀
    obtain ⟨t, ht, hfin⟩ := hw_lf x₀
    refine ⟨t, ht, hfin.subset ?_⟩
    rintro q ⟨x, hx_supp, hxt⟩
    refine ⟨x, ?_, hxt⟩
    intro hw0
    exact hx_supp (by simp [ψ, hw0])
  · intro x
    obtain ⟨t, ht, hfin⟩ := hw_lf x
    have hx_t : x ∈ t := mem_of_mem_nhds ht
    have hsupp_w : Function.support (fun q => w q x) ⊆ (hfin.toFinset : Set J) := fun q hq => by
      simp only [Finset.mem_coe, Set.Finite.mem_toFinset]
      exact ⟨x, hq, hx_t⟩
    have hsupp_ψ : Function.support (fun q => ψ q x) ⊆ (hfin.toFinset : Set J) := fun q hq =>
      hsupp_w (fun hw0 => hq (by simp [ψ, hw0]))
    rw [finsum_eq_sum_of_support_subset _ hsupp_ψ]
    simp only [ψ, ← Finset.sum_div]
    rw [← finsum_eq_sum_of_support_subset _ hsupp_w]
    exact div_self (ne_of_gt (hS_pos x))
  · intro ⟨m, α⟩
    have hsub_v : Function.support (ψ ⟨m, α⟩) ×ˢ (Set.univ : Set I) ⊆
        Function.support (v m α) ×ˢ (Set.univ : Set I) := by
      rintro ⟨x, t⟩ ⟨hx, _⟩
      refine ⟨?_, trivial⟩
      intro hv0
      exact hx (by simp [ψ, w, hv0])
    exact ⟨(hv_triv m α).some.restrict hsub_v⟩

/-! ### Part 3: Milnor's countable locally finite partition of unity with shrunk supports -/

lemma exists_countable_shrunk_cover {E' X F J : Type} [TopologicalSpace E']
    [TopologicalSpace X] [TopologicalSpace F]
    {p : E' → X × I} (hp : Continuous p)
    (ψ : J → X → ℝ) (hψ_cont : ∀ j, Continuous (ψ j)) (hψ_nn : ∀ j x, 0 ≤ ψ j x)
    (hψ_lf : LocallyFinite fun j => Function.support (ψ j))
    (hψ_sum : ∀ x, ∑ᶠ j, ψ j x = 1)
    (htriv : ∀ j, Nonempty (SubTriv (F := F) p (Function.support (ψ j) ×ˢ Set.univ))) :
    ∃ (φ : ℕ → X → ℝ) (W : ℕ → Set X),
      (∀ m, Continuous (φ m)) ∧
      (∀ m x, 0 ≤ φ m x) ∧
      (LocallyFinite fun m => Function.support (φ m)) ∧
      (∀ x, ∑ᶠ m, φ m x = 1) ∧
      (∀ m, IsOpen (W m)) ∧
      (∀ m, tsupport (φ m) ⊆ W m) ∧
      (∀ m, Nonempty (SubTriv (F := F) p (W m ×ˢ Set.univ))) := by
  classical
  let Idx := {S : Finset J // S.Nonempty}
  let outside (S : Idx) (k : J) (x : X) : ℝ := if k ∈ S.1 then 0 else ψ k x
  let supOut (S : Idx) (x : X) : ℝ := iSup fun k : J => outside S k x
  have hsupOut_cont : ∀ S : Idx, Continuous (supOut S) := by
    intro S
    apply continuous_iSup_of_locallyFinite
    · intro k; dsimp only [outside]; split_ifs
      · exact continuous_const
      · exact hψ_cont k
    · intro k x; dsimp only [outside]; split_ifs
      · exact le_rfl
      · exact hψ_nn k x
    · intro x₀
      obtain ⟨t, ht, hfin⟩ := hψ_lf x₀
      refine ⟨t, ht, hfin.subset ?_⟩
      rintro k ⟨x, hkx, hxt⟩
      refine ⟨x, ?_, hxt⟩
      dsimp only [outside] at hkx
      split_ifs at hkx
      · exact False.elim (hkx rfl)
      · exact hkx
  have hsupOut_le : ∀ S : Idx, ∀ x : X, ∀ k ∉ S.1, ψ k x ≤ supOut S x := by
    intro S x k hk
    obtain ⟨t, ht, hfin⟩ := hψ_lf x
    have hxt := mem_of_mem_nhds ht
    have hbdd : BddAbove (Set.range fun j : J => outside S j x) := by
      refine ⟨maxZero hfin.toFinset (fun j => outside S j x), ?_⟩
      rintro _ ⟨j, rfl⟩
      dsimp only [maxZero]
      split_ifs with hne
      · by_cases hj : j ∈ hfin.toFinset
        · exact le_trans (Finset.le_sup' (fun j => outside S j x) hj) (le_max_right _ _)
        · have h0 : outside S j x = 0 := by
            dsimp only [outside]; split_ifs
            · rfl
            · by_contra hne'; exact hj (hfin.mem_toFinset.mpr ⟨x, hne', hxt⟩)
          rw [h0]; exact le_max_left _ _
      · have h0 : outside S j x = 0 := by
          dsimp only [outside]; split_ifs
          · rfl
          · by_contra hne'; exact hne ⟨j, hfin.mem_toFinset.mpr ⟨x, hne', hxt⟩⟩
        rw [h0]
    have h1 := le_ciSup hbdd k
    simpa [outside, hk] using h1
  let fS (S : Idx) (x : X) : ℝ :=
    max 0 (S.1.inf' S.2 (fun j => ψ j x) - supOut S x)
  have hfS_cont : ∀ S : Idx, Continuous (fS S) := fun S =>
    continuous_const.max
      ((continuous_finset_inf' S.1 S.2 ψ fun j _ => hψ_cont j).sub (hsupOut_cont S))
  have hfS_nn : ∀ S x, 0 ≤ fS S x := fun S x => le_max_left _ _
  have hsupOut_nn : ∀ S x, 0 ≤ supOut S x := by
    intro S x
    obtain ⟨t, ht, hfin⟩ := hψ_lf x
    have hxt := mem_of_mem_nhds ht
    rw [show supOut S x = maxZero hfin.toFinset (fun j => outside S j x) from
      iSup_eq_maxZero hfin.toFinset _
        (fun j => by dsimp only [outside]; split_ifs; exact le_rfl; exact hψ_nn j x)
        (fun j hj => by
          dsimp only [outside]; split_ifs
          · rfl
          · by_contra hne; exact hj (hfin.mem_toFinset.mpr ⟨x, hne, hxt⟩))]
    dsimp only [maxZero]; split_ifs
    · exact le_max_left _ _
    · exact le_rfl
  have hfS_mem_supp : ∀ S : Idx, ∀ x, 0 < fS S x → ∀ j ∈ S.1, 0 < ψ j x := by
    intro S x hpos j hj
    have h1 : supOut S x < S.1.inf' S.2 (fun i => ψ i x) := by
      have : 0 < S.1.inf' S.2 (fun i => ψ i x) - supOut S x := by
        by_contra hle; push_neg at hle
        have : fS S x = 0 := max_eq_left hle
        linarith
      linarith
    have h2 : S.1.inf' S.2 (fun i => ψ i x) ≤ ψ j x := Finset.inf'_le (fun i => ψ i x) hj
    linarith [hsupOut_nn S x]
  have hfS_lf : LocallyFinite fun S : Idx => Function.support (fS S) := by
    intro x₀
    obtain ⟨t, ht, hfin⟩ := hψ_lf x₀
    refine ⟨t, ht, ?_⟩
    let Fpow : Finset Idx := hfin.toFinset.powerset.attach.filterMap
      (fun s => if hs : s.1.Nonempty then some ⟨s.1, hs⟩ else none)
      (by
        intro a b c ha hb
        simp only [Option.mem_def] at ha hb
        split_ifs at ha hb with ha' hb'
        · injection ha with ha1; injection hb with hb1
          have : a.1 = b.1 := congrArg (Subtype.val : Idx → Finset J) (ha1.trans hb1.symm)
          exact Subtype.ext this)
    have hsub : {S : Idx | (Function.support (fS S) ∩ t).Nonempty} ⊆ (Fpow : Set Idx) := by
      rintro ⟨S, hSne⟩ ⟨x, hx_supp, hxt⟩
      rw [Finset.mem_coe, Finset.mem_filterMap]
      have hpos : 0 < fS ⟨S, hSne⟩ x := lt_of_le_of_ne (hfS_nn _ x) (Ne.symm hx_supp)
      have hSsub : S ⊆ hfin.toFinset := fun j hj =>
        hfin.mem_toFinset.mpr ⟨x, ne_of_gt (hfS_mem_supp ⟨S, hSne⟩ x hpos j hj), hxt⟩
      refine ⟨⟨S, Finset.mem_powerset.mpr hSsub⟩, Finset.mem_attach _ _, ?_⟩
      simp [hSne]
    exact (Finset.finite_toSet _).subset hsub
  have hfS_cover : ∀ x : X, ∃ S : Idx, 0 < fS S x := by
    intro x
    obtain ⟨t, ht, hfin⟩ := hψ_lf x
    have hxt := mem_of_mem_nhds ht
    let S₀ : Finset J := hfin.toFinset.filter (fun j => 0 < ψ j x)
    have hS₀_ne : S₀.Nonempty := by
      have h1 : ∑ᶠ j, ψ j x = 1 := hψ_sum x
      have hne : ∃ j, ψ j x ≠ 0 := by
        by_contra hall; push_neg at hall
        have : ∑ᶠ j, ψ j x = 0 := by simp [hall]
        linarith
      obtain ⟨j, hj⟩ := hne
      refine ⟨j, Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr ⟨x, hj, hxt⟩,
        lt_of_le_of_ne (hψ_nn j x) hj.symm⟩⟩
    refine ⟨⟨S₀, hS₀_ne⟩, ?_⟩
    have hinf_pos : 0 < S₀.inf' hS₀_ne (fun j => ψ j x) := by
      rw [Finset.lt_inf'_iff]
      intro j hj
      exact (Finset.mem_filter.mp hj).2
    have hout0 : supOut ⟨S₀, hS₀_ne⟩ x = 0 := by
      have hall0 : ∀ k : J, outside ⟨S₀, hS₀_ne⟩ k x = 0 := by
        intro k
        dsimp only [outside]
        split_ifs with hk
        · rfl
        · by_contra hne
          have hpos : 0 < ψ k x := lt_of_le_of_ne (hψ_nn k x) (Ne.symm hne)
          exact hk (Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr ⟨x, hne, hxt⟩, hpos⟩)
      simp [supOut, hall0]
    simp only [fS, hout0, sub_zero, max_eq_right (le_of_lt hinf_pos)]
    exact hinf_pos
  have hfS_disj : ∀ {S₁ S₂ : Idx}, S₁.1.card = S₂.1.card → S₁ ≠ S₂ →
      Disjoint (Function.support (fS S₁)) (Function.support (fS S₂)) := by
    intro S₁ S₂ hcard hne
    rw [Set.disjoint_left]
    intro x hx1 hx2
    have hpos1 : 0 < fS S₁ x := lt_of_le_of_ne (hfS_nn S₁ x) (Ne.symm hx1)
    have hpos2 : 0 < fS S₂ x := lt_of_le_of_ne (hfS_nn S₂ x) (Ne.symm hx2)
    have hne1 : S₁.1 ≠ S₂.1 := fun h => hne (Subtype.ext h)
    have hex1 : ∃ j ∈ S₁.1, j ∉ S₂.1 := by
      by_contra hsub
      push_neg at hsub
      exact hne1 (Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm))
    have hex2 : ∃ k ∈ S₂.1, k ∉ S₁.1 := by
      by_contra hsub
      push_neg at hsub
      exact hne1 (Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard)).symm
    obtain ⟨j, hj1, hj2⟩ := hex1
    obtain ⟨k, hk2, hk1⟩ := hex2
    have h1 : supOut S₁ x < S₁.1.inf' S₁.2 (fun i => ψ i x) := by
      by_contra hle; push_neg at hle
      have : fS S₁ x = 0 := max_eq_left (sub_nonpos.mpr hle)
      linarith
    have h2 : supOut S₂ x < S₂.1.inf' S₂.2 (fun i => ψ i x) := by
      by_contra hle; push_neg at hle
      have : fS S₂ x = 0 := max_eq_left (sub_nonpos.mpr hle)
      linarith
    have hkj : ψ k x < ψ j x := calc
      ψ k x ≤ supOut S₁ x := hsupOut_le S₁ x k hk1
      _ < S₁.1.inf' S₁.2 (fun i => ψ i x) := h1
      _ ≤ ψ j x := Finset.inf'_le (fun i => ψ i x) hj1
    have hjk : ψ j x < ψ k x := calc
      ψ j x ≤ supOut S₂ x := hsupOut_le S₂ x j hj2
      _ < S₂.1.inf' S₂.2 (fun i => ψ i x) := h2
      _ ≤ ψ k x := Finset.inf'_le (fun i => ψ i x) hk2
    linarith
  -- Maximum M(x) = iSup_S fS S x and shrinking gS S x = max 0 (fS S x - M x / 2)
  let M (x : X) : ℝ := iSup fun S : Idx => fS S x
  have hM_cont : Continuous M := continuous_iSup_of_locallyFinite hfS_cont hfS_nn hfS_lf
  have hM_attained : ∀ x : X, ∃ S : Idx, M x = fS S x ∧ 0 < M x := by
    intro x
    obtain ⟨S₀, hS₀⟩ := hfS_cover x
    obtain ⟨t, ht, hfin⟩ := hfS_lf x
    have hxt := mem_of_mem_nhds ht
    have hS₀_mem : S₀ ∈ hfin.toFinset := hfin.mem_toFinset.mpr ⟨x, ne_of_gt hS₀, hxt⟩
    have hne : hfin.toFinset.Nonempty := ⟨S₀, hS₀_mem⟩
    have hMeq : M x = maxZero hfin.toFinset (fun S => fS S x) :=
      iSup_eq_maxZero hfin.toFinset (fun S => fS S x) (fun S => hfS_nn S x)
        (fun S hS => by by_contra hne'; exact hS (hfin.mem_toFinset.mpr ⟨x, hne', hxt⟩))
    obtain ⟨Smax, hSmax_mem, hSmax_ge⟩ :=
      Finset.exists_max_image hfin.toFinset (fun S => fS S x) hne
    have hsup_eq : hfin.toFinset.sup' hne (fun S => fS S x) = fS Smax x := by
      apply le_antisymm
      · exact Finset.sup'_le _ _ fun S hS => hSmax_ge S hS
      · exact Finset.le_sup' (fun S => fS S x) hSmax_mem
    have hMval : M x = fS Smax x := by
      rw [hMeq, maxZero, dif_pos hne, hsup_eq, max_eq_right (hfS_nn Smax x)]
    have hMpos : 0 < M x := by
      rw [hMval]; exact lt_of_lt_of_le hS₀ (hSmax_ge S₀ hS₀_mem)
    exact ⟨Smax, hMval, hMpos⟩
  let gS (S : Idx) (x : X) : ℝ := max 0 (fS S x - M x / 2)
  have hgS_cont : ∀ S, Continuous (gS S) := fun S =>
    continuous_const.max ((hfS_cont S).sub (hM_cont.div_const 2))
  have hgS_nn : ∀ S x, 0 ≤ gS S x := fun S x => le_max_left _ _
  have hgS_tsupp : ∀ S : Idx, tsupport (gS S) ⊆ Function.support (fS S) := by
    intro S x hx
    have hcl : IsClosed {y : X | M y / 2 ≤ fS S y} :=
      isClosed_le (hM_cont.div_const 2) (hfS_cont S)
    have hsub : Function.support (gS S) ⊆ {y : X | M y / 2 ≤ fS S y} := by
      intro y hy
      change M y / 2 ≤ fS S y
      by_contra hlt; push_neg at hlt
      exact hy (max_eq_left (by linarith))
    have hmem : M x / 2 ≤ fS S x := (hcl.closure_subset_iff.mpr hsub) hx
    obtain ⟨_, _, hMpos⟩ := hM_attained x
    exact ne_of_gt (by linarith)
  -- Group by cardinality m + 1
  let IdxM (m : ℕ) := {S : Idx // S.1.card = m + 1}
  let W (m : ℕ) : Set X := ⋃ S : IdxM m, Function.support (fS S.1)
  have hW_open : ∀ m, IsOpen (W m) := fun m =>
    isOpen_iUnion fun S => isOpen_ne_fun (hfS_cont S.1) continuous_const
  have hW_triv : ∀ m, Nonempty (SubTriv (F := F) p (W m ×ˢ Set.univ)) := by
    intro m
    apply exists_subTriv_disjoint_union hp (fun S : IdxM m => Function.support (fS S.1))
    · intro S; exact isOpen_ne_fun (hfS_cont S.1) continuous_const
    · intro S₁ S₂ hne
      exact hfS_disj (S₁.2.trans S₂.2.symm) (fun h => hne (Subtype.ext h))
    · intro S
      let j₀ := S.1.2.choose
      have hj₀ : j₀ ∈ S.1.1 := S.1.2.choose_spec
      have hsub : Function.support (fS S.1) ×ˢ (Set.univ : Set I) ⊆
          Function.support (ψ j₀) ×ˢ (Set.univ : Set I) := by
        rintro ⟨x, t⟩ ⟨hx, _⟩
        refine ⟨ne_of_gt (hfS_mem_supp S.1 x (lt_of_le_of_ne (hfS_nn _ x) (Ne.symm hx)) j₀ hj₀),
          trivial⟩
      exact ⟨(htriv j₀).some.restrict hsub⟩
  let φRaw (m : ℕ) (x : X) : ℝ := ∑ᶠ S : IdxM m, gS S.1 x
  have hgS_m_lf : ∀ m, LocallyFinite fun S : IdxM m => Function.support (gS S.1) := by
    intro m x₀
    obtain ⟨t, ht, hfin⟩ := hfS_lf x₀
    refine ⟨t, ht, ?_⟩
    have hsub : {S : IdxM m | (Function.support (gS S.1) ∩ t).Nonempty} ⊆
        (Subtype.val ⁻¹' {S : Idx | (Function.support (fS S) ∩ t).Nonempty}) := by
      rintro S ⟨x, hgx, hxt⟩
      exact ⟨x, hgS_tsupp S.1 (subset_closure hgx), hxt⟩
    exact (hfin.preimage Subtype.val_injective.injOn).subset hsub
  have hφRaw_cont : ∀ m, Continuous (φRaw m) := fun m =>
    continuous_finsum_of_locallyFinite (fun S => hgS_cont S.1) (hgS_m_lf m)
  have hφRaw_nn : ∀ m x, 0 ≤ φRaw m x := fun m x =>
    finsum_nonneg fun S => hgS_nn S.1 x
  have hφRaw_lf : LocallyFinite fun m : ℕ => Function.support (φRaw m) := by
    intro x₀
    obtain ⟨t, ht, hfin⟩ := hfS_lf x₀
    refine ⟨t, ht, ?_⟩
    let N : ℕ := hfin.toFinset.sup (fun S => S.1.card)
    have hsub : {m : ℕ | (Function.support (φRaw m) ∩ t).Nonempty} ⊆ (Finset.range N : Set ℕ) := by
      rintro m ⟨x, hx_supp, hxt⟩
      rw [Finset.mem_coe, Finset.mem_range]
      have hex : ∃ S : IdxM m, gS S.1 x ≠ 0 := by
        by_contra hall; push_neg at hall
        exact hx_supp (by simp [φRaw, hall])
      obtain ⟨S, hS⟩ := hex
      have hS_in : S.1 ∈ hfin.toFinset :=
        hfin.mem_toFinset.mpr ⟨x, hgS_tsupp S.1 (subset_closure hS), hxt⟩
      have hle : S.1.1.card ≤ N := Finset.le_sup (f := fun T : Idx => T.1.card) hS_in
      omega
    exact (Finset.finite_toSet _).subset hsub
  have hφRaw_tsupp : ∀ m, tsupport (φRaw m) ⊆ W m := by
    intro m x hx
    by_contra hxW
    obtain ⟨t, ht, hfin⟩ := hgS_m_lf m x
    obtain ⟨U₀, hU₀t, hU₀_open, hxU₀⟩ := mem_nhds_iff.mp ht
    have hdisj_each : ∀ S ∈ hfin.toFinset, x ∉ tsupport (gS S.1) := fun S _ hmem =>
      hxW (mem_iUnion.mpr ⟨S, hgS_tsupp S.1 hmem⟩)
    have hopen_each : ∀ S ∈ hfin.toFinset, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧
        ∀ y ∈ V, gS S.1 y = 0 := by
      intro S hS
      have h1 : x ∈ (tsupport (gS S.1))ᶜ := hdisj_each S hS
      refine ⟨(tsupport (gS S.1))ᶜ, (isClosed_tsupport _).isOpen_compl, h1, fun y hy => ?_⟩
      by_contra hne
      exact hy (subset_closure hne)
    choose V hV_open hxV hV0 using hopen_each
    let U : Set X := U₀ ∩ ⋂ S ∈ hfin.toFinset.attach, V S.1 S.2
    have hU_open : IsOpen U :=
      hU₀_open.inter (isOpen_biInter_finset fun S _ => hV_open S.1 S.2)
    have hxU : x ∈ U := ⟨hxU₀, mem_iInter₂.mpr fun S _ => hxV S.1 S.2⟩
    have hzeroU : ∀ y ∈ U, φRaw m y = 0 := by
      intro y hy
      have hall : ∀ S : IdxM m, gS S.1 y = 0 := by
        intro S
        by_cases hS : S ∈ hfin.toFinset
        · exact hV0 S hS y (mem_iInter₂.mp hy.2 ⟨S, hS⟩ (Finset.mem_attach _ _))
        · by_contra hne
          exact hS (hfin.mem_toFinset.mpr ⟨y, hne, hU₀t hy.1⟩)
      simp [φRaw, hall]
    have hdisjU : Disjoint (Function.support (φRaw m)) U := by
      rw [Set.disjoint_left]
      intro y hy_supp hyU
      exact hy_supp (hzeroU y hyU)
    exact Set.disjoint_left.mp (hdisjU.closure_left hU_open) hx hxU
  let Ssum (x : X) : ℝ := ∑ᶠ m : ℕ, φRaw m x
  have hS_cont : Continuous Ssum := continuous_finsum_of_locallyFinite hφRaw_cont hφRaw_lf
  have hS_pos : ∀ x : X, 0 < Ssum x := by
    intro x
    obtain ⟨Smax, hMval, hMpos⟩ := hM_attained x
    have hg_pos : 0 < gS Smax x := by
      have : fS Smax x - M x / 2 = M x / 2 := by linarith
      simp only [gS, this, max_eq_right (by linarith : (0 : ℝ) ≤ M x / 2)]
      linarith
    have hcard_pos : 0 < Smax.1.card := Finset.card_pos.mpr Smax.2
    let m := Smax.1.card - 1
    have hm : Smax.1.card = m + 1 := by omega
    have hφ_pos : 0 < φRaw m x := by
      obtain ⟨t, ht, hfin⟩ := hgS_m_lf m x
      have hxt := mem_of_mem_nhds ht
      have hsupp : Function.support (fun S : IdxM m => gS S.1 x) ⊆ (hfin.toFinset : Set (IdxM m)) :=
        fun S hS => by simp only [Finset.mem_coe, Set.Finite.mem_toFinset]; exact ⟨x, hS, hxt⟩
      have hmem : (⟨Smax, hm⟩ : IdxM m) ∈ hfin.toFinset := hsupp (ne_of_gt hg_pos)
      rw [show φRaw m x = ∑ S ∈ hfin.toFinset, gS S.1 x from finsum_eq_sum_of_support_subset _ hsupp]
      exact lt_of_lt_of_le hg_pos (Finset.single_le_sum (fun S _ => hgS_nn S.1 x) hmem)
    obtain ⟨t, ht, hfin⟩ := hφRaw_lf x
    have hxt := mem_of_mem_nhds ht
    have hsupp : Function.support (fun r => φRaw r x) ⊆ (hfin.toFinset : Set ℕ) :=
      fun r hr => by simp only [Finset.mem_coe, Set.Finite.mem_toFinset]; exact ⟨x, hr, hxt⟩
    have hmem : m ∈ hfin.toFinset := hsupp (ne_of_gt hφ_pos)
    rw [show Ssum x = ∑ r ∈ hfin.toFinset, φRaw r x from finsum_eq_sum_of_support_subset _ hsupp]
    exact lt_of_lt_of_le hφ_pos (Finset.single_le_sum (fun r _ => hφRaw_nn r x) hmem)
  let φ (m : ℕ) (x : X) : ℝ := φRaw m x / Ssum x
  have hsupp_eq : ∀ m, Function.support (φ m) = Function.support (φRaw m) := by
    intro m; ext x
    simp only [Function.mem_support, φ, div_ne_zero_iff]
    exact ⟨fun h => h.1, fun h => ⟨h, ne_of_gt (hS_pos x)⟩⟩
  refine ⟨φ, W, ?_, ?_, ?_, ?_, hW_open, ?_, hW_triv⟩
  · intro m; exact (hφRaw_cont m).div hS_cont (fun x => ne_of_gt (hS_pos x))
  · intro m x; exact div_nonneg (hφRaw_nn m x) (le_of_lt (hS_pos x))
  · intro x₀
    obtain ⟨t, ht, hfin⟩ := hφRaw_lf x₀
    refine ⟨t, ht, ?_⟩
    simpa only [hsupp_eq] using hfin
  · intro x
    obtain ⟨t, ht, hfin⟩ := hφRaw_lf x
    have hxt := mem_of_mem_nhds ht
    have hsupp : Function.support (fun m => φRaw m x) ⊆ (hfin.toFinset : Set ℕ) :=
      fun m hm => by simp only [Finset.mem_coe, Set.Finite.mem_toFinset]; exact ⟨x, hm, hxt⟩
    have hsupp' : Function.support (fun m => φ m x) ⊆ (hfin.toFinset : Set ℕ) := by
      intro m hm
      apply hsupp
      have h1 : x ∈ Function.support (φ m) := hm
      rw [hsupp_eq m] at h1
      exact h1
    rw [finsum_eq_sum_of_support_subset _ hsupp']
    simp only [φ, ← Finset.sum_div]
    rw [← finsum_eq_sum_of_support_subset _ hsupp]
    exact div_self (ne_of_gt (hS_pos x))
  · intro m
    have : tsupport (φ m) = tsupport (φRaw m) := by simp only [tsupport, hsupp_eq]
    rw [this]
    exact hφRaw_tsupp m

/-! ### Part 4: Cumulative sliding isomorphism between t = 0 and t = 1 -/

/-- A single fiberwise sliding homeomorphism from graph `c1` to graph `c2` using a trivialization
`τ` over `W ×ˢ univ`, where `c1` and `c2` agree outside a closed set `K ⊆ W`. -/
noncomputable def slideStep {E' X F : Type} [TopologicalSpace E'] [TopologicalSpace X] [TopologicalSpace F]
    {p : E' → X × I} (hp : Continuous p)
    {c1 c2 : X → I} (hc1 : Continuous c1) (hc2 : Continuous c2)
    {W K : Set X} (hW_open : IsOpen W) (hK_closed : IsClosed K) (hKW : K ⊆ W)
    (heq : ∀ x ∉ K, c2 x = c1 x)
    (τ : SubTriv (F := F) p (W ×ˢ Set.univ)) :
    {e : E' // (p e).2 = c1 (p e).1} ≃ₜ {e : E' // (p e).2 = c2 (p e).1} := by
  classical
  let toF : {e : E' // (p e).2 = c1 (p e).1} → {e : E' // (p e).2 = c2 (p e).1} := fun q =>
    if hW : (p q.1).1 ∈ W then
      let y := (τ.toHomeomorph ⟨q.1, ⟨hW, trivial⟩⟩).2
      ⟨(τ.toHomeomorph.symm (⟨((p q.1).1, c2 (p q.1).1), ⟨hW, trivial⟩⟩, y)).1,
        by rw [τ.proj_symm]⟩
    else
      ⟨q.1, by rw [q.2, heq _ (fun h => hW (hKW h))]⟩
  let invF : {e : E' // (p e).2 = c2 (p e).1} → {e : E' // (p e).2 = c1 (p e).1} := fun q =>
    if hW : (p q.1).1 ∈ W then
      let y := (τ.toHomeomorph ⟨q.1, ⟨hW, trivial⟩⟩).2
      ⟨(τ.toHomeomorph.symm (⟨((p q.1).1, c1 (p q.1).1), ⟨hW, trivial⟩⟩, y)).1,
        by rw [τ.proj_symm]⟩
    else
      ⟨q.1, by rw [q.2, heq _ (fun h => hW (hKW h))]⟩
  have hto_id : ∀ q : {e : E' // (p e).2 = c1 (p e).1}, (p q.1).1 ∉ K → (toF q).1 = q.1 := by
    intro q hnot
    dsimp only [toF]
    split_ifs with hW
    · have hceq : ((p q.1).1, c2 (p q.1).1) = p q.1 := by rw [heq _ hnot, ← q.2]
      have h1 : (⟨((p q.1).1, c2 (p q.1).1), ⟨hW, trivial⟩⟩ : W ×ˢ Set.univ) =
          (τ.toHomeomorph ⟨q.1, ⟨hW, trivial⟩⟩).1 :=
        Subtype.ext (hceq.trans (τ.proj_toFun ⟨q.1, ⟨hW, trivial⟩⟩).symm)
      change (τ.toHomeomorph.symm (⟨((p q.1).1, c2 (p q.1).1), ⟨hW, trivial⟩⟩,
        (τ.toHomeomorph ⟨q.1, ⟨hW, trivial⟩⟩).2)).1 = q.1
      rw [h1, Prod.mk.eta, Homeomorph.symm_apply_apply]
    · rfl
  have hinv_id : ∀ q : {e : E' // (p e).2 = c2 (p e).1}, (p q.1).1 ∉ K → (invF q).1 = q.1 := by
    intro q hnot
    dsimp only [invF]
    split_ifs with hW
    · have hceq : ((p q.1).1, c1 (p q.1).1) = p q.1 := by rw [← heq _ hnot, ← q.2]
      have h1 : (⟨((p q.1).1, c1 (p q.1).1), ⟨hW, trivial⟩⟩ : W ×ˢ Set.univ) =
          (τ.toHomeomorph ⟨q.1, ⟨hW, trivial⟩⟩).1 :=
        Subtype.ext (hceq.trans (τ.proj_toFun ⟨q.1, ⟨hW, trivial⟩⟩).symm)
      change (τ.toHomeomorph.symm (⟨((p q.1).1, c1 (p q.1).1), ⟨hW, trivial⟩⟩,
        (τ.toHomeomorph ⟨q.1, ⟨hW, trivial⟩⟩).2)).1 = q.1
      rw [h1, Prod.mk.eta, Homeomorph.symm_apply_apply]
    · rfl
  refine
    { toFun := toF
      invFun := invF
      left_inv := fun q => by
        apply Subtype.ext
        by_cases hW : (p q.1).1 ∈ W
        · set y := (τ.toHomeomorph ⟨q.1, ⟨hW, trivial⟩⟩).2
          set e' := τ.toHomeomorph.symm (⟨((p q.1).1, c2 (p q.1).1), ⟨hW, trivial⟩⟩, y)
          have hto : (toF q).1 = e'.1 := by dsimp only [toF]; rw [dif_pos hW]
          have hp' : p e'.1 = ((p q.1).1, c2 (p q.1).1) := τ.proj_symm _ _
          have hW' : (p (toF q).1).1 ∈ W := by rw [hto, hp']; exact hW
          have hinv : (invF (toF q)).1 = (τ.toHomeomorph.symm
              (⟨((p (toF q).1).1, c1 (p (toF q).1).1), ⟨hW', trivial⟩⟩,
                (τ.toHomeomorph ⟨(toF q).1, ⟨hW', trivial⟩⟩).2)).1 := by
            dsimp only [invF]; rw [dif_pos hW']
          rw [hinv]
          have hsub : (⟨(toF q).1, ⟨hW', trivial⟩⟩ : p ⁻¹' (W ×ˢ Set.univ)) = e' :=
            Subtype.ext hto
          have hy' : (τ.toHomeomorph ⟨(toF q).1, ⟨hW', trivial⟩⟩).2 = y := by
            rw [hsub, Homeomorph.apply_symm_apply]
          have hpe : ((p (toF q).1).1, c1 (p (toF q).1).1) = p q.1 := by
            rw [hto, hp', ← q.2]
          have h1 : (⟨((p (toF q).1).1, c1 (p (toF q).1).1), ⟨hW', trivial⟩⟩ : W ×ˢ Set.univ) =
              (τ.toHomeomorph ⟨q.1, ⟨hW, trivial⟩⟩).1 :=
            Subtype.ext (hpe.trans (τ.proj_toFun ⟨q.1, ⟨hW, trivial⟩⟩).symm)
          rw [hy', h1, Prod.mk.eta, Homeomorph.symm_apply_apply]
        · have hnot : (p q.1).1 ∉ K := fun h => hW (hKW h)
          have hto : (toF q).1 = q.1 := hto_id q hnot
          have hnot' : (p (toF q).1).1 ∉ K := by rw [hto]; exact hnot
          exact (hinv_id (toF q) hnot').trans hto
      right_inv := fun q => by
        apply Subtype.ext
        by_cases hW : (p q.1).1 ∈ W
        · set y := (τ.toHomeomorph ⟨q.1, ⟨hW, trivial⟩⟩).2
          set e' := τ.toHomeomorph.symm (⟨((p q.1).1, c1 (p q.1).1), ⟨hW, trivial⟩⟩, y)
          have hinv : (invF q).1 = e'.1 := by dsimp only [invF]; rw [dif_pos hW]
          have hp' : p e'.1 = ((p q.1).1, c1 (p q.1).1) := τ.proj_symm _ _
          have hW' : (p (invF q).1).1 ∈ W := by rw [hinv, hp']; exact hW
          have hto : (toF (invF q)).1 = (τ.toHomeomorph.symm
              (⟨((p (invF q).1).1, c2 (p (invF q).1).1), ⟨hW', trivial⟩⟩,
                (τ.toHomeomorph ⟨(invF q).1, ⟨hW', trivial⟩⟩).2)).1 := by
            dsimp only [toF]; rw [dif_pos hW']
          rw [hto]
          have hsub : (⟨(invF q).1, ⟨hW', trivial⟩⟩ : p ⁻¹' (W ×ˢ Set.univ)) = e' :=
            Subtype.ext hinv
          have hy' : (τ.toHomeomorph ⟨(invF q).1, ⟨hW', trivial⟩⟩).2 = y := by
            rw [hsub, Homeomorph.apply_symm_apply]
          have hpe : ((p (invF q).1).1, c2 (p (invF q).1).1) = p q.1 := by
            rw [hinv, hp', ← q.2]
          have h1 : (⟨((p (invF q).1).1, c2 (p (invF q).1).1), ⟨hW', trivial⟩⟩ : W ×ˢ Set.univ) =
              (τ.toHomeomorph ⟨q.1, ⟨hW, trivial⟩⟩).1 :=
            Subtype.ext (hpe.trans (τ.proj_toFun ⟨q.1, ⟨hW, trivial⟩⟩).symm)
          rw [hy', h1, Prod.mk.eta, Homeomorph.symm_apply_apply]
        · have hnot : (p q.1).1 ∉ K := fun h => hW (hKW h)
          have hinv : (invF q).1 = q.1 := hinv_id q hnot
          have hnot' : (p (invF q).1).1 ∉ K := by rw [hinv]; exact hnot
          exact (hto_id (invF q) hnot').trans hinv
      continuous_toFun := by
        rw [continuous_iff_continuousAt]
        intro q₀
        by_cases hW : (p q₀.1).1 ∈ W
        · let U : Set {e : E' // (p e).2 = c1 (p e).1} := {q | (p q.1).1 ∈ W}
          have hU_open : IsOpen U :=
            hW_open.preimage (continuous_fst.comp (hp.comp continuous_subtype_val))
          have hcont_on : ContinuousOn toF U := by
            rw [continuousOn_iff_continuous_restrict]
            have h1 : Continuous (fun q : U =>
                (⟨(τ.toHomeomorph.symm
                  (⟨((p q.1.1).1, c2 (p q.1.1).1), ⟨q.2, trivial⟩⟩,
                    (τ.toHomeomorph ⟨q.1.1, ⟨q.2, trivial⟩⟩).2)).1,
                  by rw [τ.proj_symm]⟩ : {e : E' // (p e).2 = c2 (p e).1})) := by
              apply Continuous.subtype_mk
              apply continuous_subtype_val.comp
              apply τ.toHomeomorph.symm.continuous.comp
              apply Continuous.prodMk
              · apply Continuous.subtype_mk
                have hx_cont : Continuous (fun q : U => (p q.1.1).1) :=
                  continuous_fst.comp (hp.comp (continuous_subtype_val.comp continuous_subtype_val))
                exact hx_cont.prodMk (hc2.comp hx_cont)
              · exact continuous_snd.comp (τ.toHomeomorph.continuous.comp
                  (Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _))
            convert h1 using 1
            funext ⟨q, hq⟩
            apply Subtype.ext
            change (p q.1).1 ∈ W at hq
            change (toF q).1 = _
            dsimp only [toF]
            rw [dif_pos hq]
          exact hcont_on.continuousAt (hU_open.mem_nhds hW)
        · have hnot : (p q₀.1).1 ∉ K := fun h => hW (hKW h)
          let U : Set {e : E' // (p e).2 = c1 (p e).1} := {q | (p q.1).1 ∉ K}
          have hU_open : IsOpen U :=
            hK_closed.isOpen_compl.preimage (continuous_fst.comp (hp.comp continuous_subtype_val))
          have hcont_on : ContinuousOn toF U := by
            rw [continuousOn_iff_continuous_restrict]
            have h1 : Continuous (fun q : U =>
                (⟨q.1.1, by rw [q.1.2, heq _ q.2]⟩ : {e : E' // (p e).2 = c2 (p e).1})) :=
              Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _
            convert h1 using 1
            funext ⟨q, hq⟩
            exact Subtype.ext (hto_id q hq)
          exact hcont_on.continuousAt (hU_open.mem_nhds hnot)
      continuous_invFun := by
        rw [continuous_iff_continuousAt]
        intro q₀
        by_cases hW : (p q₀.1).1 ∈ W
        · let U : Set {e : E' // (p e).2 = c2 (p e).1} := {q | (p q.1).1 ∈ W}
          have hU_open : IsOpen U :=
            hW_open.preimage (continuous_fst.comp (hp.comp continuous_subtype_val))
          have hcont_on : ContinuousOn invF U := by
            rw [continuousOn_iff_continuous_restrict]
            have h1 : Continuous (fun q : U =>
                (⟨(τ.toHomeomorph.symm
                  (⟨((p q.1.1).1, c1 (p q.1.1).1), ⟨q.2, trivial⟩⟩,
                    (τ.toHomeomorph ⟨q.1.1, ⟨q.2, trivial⟩⟩).2)).1,
                  by rw [τ.proj_symm]⟩ : {e : E' // (p e).2 = c1 (p e).1})) := by
              apply Continuous.subtype_mk
              apply continuous_subtype_val.comp
              apply τ.toHomeomorph.symm.continuous.comp
              apply Continuous.prodMk
              · apply Continuous.subtype_mk
                have hx_cont : Continuous (fun q : U => (p q.1.1).1) :=
                  continuous_fst.comp (hp.comp (continuous_subtype_val.comp continuous_subtype_val))
                exact hx_cont.prodMk (hc1.comp hx_cont)
              · exact continuous_snd.comp (τ.toHomeomorph.continuous.comp
                  (Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _))
            convert h1 using 1
            funext ⟨q, hq⟩
            apply Subtype.ext
            change (p q.1).1 ∈ W at hq
            change (invF q).1 = _
            dsimp only [invF]
            rw [dif_pos hq]
          exact hcont_on.continuousAt (hU_open.mem_nhds hW)
        · have hnot : (p q₀.1).1 ∉ K := fun h => hW (hKW h)
          let U : Set {e : E' // (p e).2 = c2 (p e).1} := {q | (p q.1).1 ∉ K}
          have hU_open : IsOpen U :=
            hK_closed.isOpen_compl.preimage (continuous_fst.comp (hp.comp continuous_subtype_val))
          have hcont_on : ContinuousOn invF U := by
            rw [continuousOn_iff_continuous_restrict]
            have h1 : Continuous (fun q : U =>
                (⟨q.1.1, by rw [q.1.2, heq _ q.2]⟩ : {e : E' // (p e).2 = c1 (p e).1})) :=
              Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _
            convert h1 using 1
            funext ⟨q, hq⟩
            exact Subtype.ext (hinv_id q hq)
          exact hcont_on.continuousAt (hU_open.mem_nhds hnot) }

lemma slideStep_proj {E' X F : Type} [TopologicalSpace E'] [TopologicalSpace X] [TopologicalSpace F]
    {p : E' → X × I} (hp : Continuous p)
    {c1 c2 : X → I} (hc1 : Continuous c1) (hc2 : Continuous c2)
    {W K : Set X} (hW_open : IsOpen W) (hK_closed : IsClosed K) (hKW : K ⊆ W)
    (heq : ∀ x ∉ K, c2 x = c1 x) (τ : SubTriv (F := F) p (W ×ˢ Set.univ))
    (q : {e : E' // (p e).2 = c1 (p e).1}) :
    (p (slideStep hp hc1 hc2 hW_open hK_closed hKW heq τ q).1).1 = (p q.1).1 := by
  dsimp [slideStep]
  split_ifs with hW
  · rw [τ.proj_symm]
  · rfl

lemma slideStep_eq_self {E' X F : Type} [TopologicalSpace E'] [TopologicalSpace X]
    [TopologicalSpace F] {p : E' → X × I} (hp : Continuous p)
    {c1 c2 : X → I} (hc1 : Continuous c1) (hc2 : Continuous c2)
    {W K : Set X} (hW_open : IsOpen W) (hK_closed : IsClosed K) (hKW : K ⊆ W)
    (heq : ∀ x ∉ K, c2 x = c1 x) (τ : SubTriv (F := F) p (W ×ˢ Set.univ))
    (q : {e : E' // (p e).2 = c1 (p e).1}) (hnot : (p q.1).1 ∉ K) :
    (slideStep hp hc1 hc2 hW_open hK_closed hKW heq τ q).1 = q.1 := by
  dsimp [slideStep]
  split_ifs with hW
  · have hceq : ((p q.1).1, c2 (p q.1).1) = p q.1 := by rw [heq _ hnot, ← q.2]
    have h1 : (⟨((p q.1).1, c2 (p q.1).1), ⟨hW, trivial⟩⟩ : W ×ˢ Set.univ) =
        (τ.toHomeomorph ⟨q.1, ⟨hW, trivial⟩⟩).1 :=
      Subtype.ext (hceq.trans (τ.proj_toFun ⟨q.1, ⟨hW, trivial⟩⟩).symm)
    change (τ.toHomeomorph.symm (⟨((p q.1).1, c2 (p q.1).1), ⟨hW, trivial⟩⟩,
      (τ.toHomeomorph ⟨q.1, ⟨hW, trivial⟩⟩).2)).1 = q.1
    rw [h1, Prod.mk.eta, Homeomorph.symm_apply_apply]
  · rfl

lemma exists_iso_ends_of_countable {E' X F : Type} [TopologicalSpace E'] [TopologicalSpace X]
    [TopologicalSpace F] {p : E' → X × I} (hp : Continuous p)
    (φ : ℕ → X → ℝ) (hφ_cont : ∀ m, Continuous (φ m)) (hφ_nn : ∀ m x, 0 ≤ φ m x)
    (hφ_lf : LocallyFinite fun m => Function.support (φ m))
    (hφ_sum : ∀ x, ∑ᶠ m, φ m x = 1)
    (W : ℕ → Set X) (hW_open : ∀ m, IsOpen (W m)) (hW_sub : ∀ m, tsupport (φ m) ⊆ W m)
    (htriv : ∀ m, Nonempty (SubTriv (F := F) p (W m ×ˢ Set.univ))) :
    ∃ ψ : {e : E' // (p e).2 = 0} ≃ₜ {e : E' // (p e).2 = 1},
      ∀ e : {e : E' // (p e).2 = 0}, (p (ψ e).1).1 = (p e.1).1 := by
  classical
  let τ : ∀ m, SubTriv (F := F) p (W m ×ˢ Set.univ) := fun m => (htriv m).some
  have hloc_N : ∀ x₀ : X, ∃ (U : Set X) (N : ℕ), IsOpen U ∧ x₀ ∈ U ∧
      ∀ m ≥ N, ∀ x ∈ U, x ∉ tsupport (φ m) := by
    intro x₀
    obtain ⟨t, ht, hfin⟩ := hφ_lf x₀
    obtain ⟨U, hUt, hU_open, hxU⟩ := mem_nhds_iff.mp ht
    let N : ℕ := hfin.toFinset.sup id + 1
    refine ⟨U, N, hU_open, hxU, ?_⟩
    intro m hm x hxU' hmem
    have hdisj : Disjoint (Function.support (φ m)) U := by
      rw [Set.disjoint_left]
      intro y hy_supp hyU
      have hm_in : m ∈ hfin.toFinset := hfin.mem_toFinset.mpr ⟨y, hy_supp, hUt hyU⟩
      have hle : m ≤ hfin.toFinset.sup id := Finset.le_sup (f := id) hm_in
      omega
    exact Set.disjoint_left.mp (hdisj.closure_left hU_open) hmem hxU'
  have hc_bound : ∀ m x, ∑ r ∈ Finset.range m, φ r x ≤ 1 := by
    intro m x
    obtain ⟨U, N, _, hxU, hN⟩ := hloc_N x
    let K := max m N
    have hsupp : Function.support (fun r => φ r x) ⊆ (Finset.range K : Set ℕ) := by
      intro r hr
      rw [Finset.mem_coe, Finset.mem_range]
      by_contra hge
      have hge' : K ≤ r := Nat.le_of_not_lt hge
      exact hN r (le_trans (le_max_right m N) hge') x hxU (subset_closure hr)
    calc ∑ r ∈ Finset.range m, φ r x
        ≤ ∑ r ∈ Finset.range K, φ r x :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_max_left m N))
            (fun r _ _ => hφ_nn r x)
      _ = ∑ᶠ r, φ r x := (finsum_eq_sum_of_support_subset _ hsupp).symm
      _ = 1 := hφ_sum x
  let c (m : ℕ) (x : X) : I :=
    ⟨∑ r ∈ Finset.range m, φ r x,
      Finset.sum_nonneg fun r _ => hφ_nn r x,
      hc_bound m x⟩
  have hc_cont : ∀ m, Continuous (c m) := fun m =>
    Continuous.subtype_mk (continuous_finsetSum _ fun r _ => hφ_cont r) _
  have hc_zero : ∀ x, c 0 x = 0 := fun x => Subtype.ext (by simp [c])
  have hc_step_eq : ∀ m x, x ∉ tsupport (φ m) → c (m + 1) x = c m x := by
    intro m x hx
    have h0 : φ m x = 0 := by
      by_contra hne; exact hx (subset_closure hne)
    apply Subtype.ext
    simp [c, Finset.sum_range_succ, h0]
  have hc_eq_one : ∀ N x, (∀ m ≥ N, x ∉ tsupport (φ m)) → c N x = 1 := by
    intro N x hN
    apply Subtype.ext
    change ∑ r ∈ Finset.range N, φ r x = 1
    have hsupp : Function.support (fun r => φ r x) ⊆ (Finset.range N : Set ℕ) := by
      intro r hr
      rw [Finset.mem_coe, Finset.mem_range]
      by_contra hge
      exact hN r (Nat.le_of_not_lt hge) (subset_closure hr)
    rw [← finsum_eq_sum_of_support_subset _ hsupp, hφ_sum x]
  let Slice (m : ℕ) : Type := {e : E' // (p e).2 = c m (p e).1}
  let step (m : ℕ) : Slice m ≃ₜ Slice (m + 1) :=
    slideStep hp (hc_cont m) (hc_cont (m + 1)) (hW_open m) (isClosed_tsupport _) (hW_sub m)
      (hc_step_eq m) (τ m)
  have hstep_proj : ∀ m (q : Slice m), (p (step m q).1).1 = (p q.1).1 := fun m q =>
    slideStep_proj hp (hc_cont m) (hc_cont (m + 1)) (hW_open m) (isClosed_tsupport _) (hW_sub m)
      (hc_step_eq m) (τ m) q
  have hstep_id : ∀ m (q : Slice m), (p q.1).1 ∉ tsupport (φ m) → (step m q).1 = q.1 := fun m q h =>
    slideStep_eq_self hp (hc_cont m) (hc_cont (m + 1)) (hW_open m) (isClosed_tsupport _) (hW_sub m)
      (hc_step_eq m) (τ m) q h
  let iterStep : ∀ n : ℕ, Slice 0 ≃ₜ Slice n :=
    Nat.rec (Homeomorph.refl _) (fun n acc => acc.trans (step n))
  have hiter_proj : ∀ n (q : Slice 0), (p (iterStep n q).1).1 = (p q.1).1 := by
    intro n q
    induction n with
    | zero => rfl
    | succ n ih => exact (hstep_proj n (iterStep n q)).trans ih
  have hiter_symm_proj : ∀ n (q : Slice n), (p ((iterStep n).symm q).1).1 = (p q.1).1 := by
    intro n q
    have h := hiter_proj n ((iterStep n).symm q)
    simp only [Homeomorph.apply_symm_apply] at h
    exact h.symm
  have hiter_stable : ∀ (q : Slice 0) (N M : ℕ), N ≤ M →
      (∀ m ≥ N, (p q.1).1 ∉ tsupport (φ m)) →
      (iterStep M q).1 = (iterStep N q).1 := by
    intro q N M hNM hN
    induction M, hNM using Nat.le_induction with
    | base => rfl
    | succ k hk ih =>
      change (step k (iterStep k q)).1 = (iterStep N q).1
      rw [hstep_id k (iterStep k q) (by rw [hiter_proj]; exact hN k hk)]
      exact ih
  have hiter_symm_stable : ∀ (e : E') (N M : ℕ) (hNM : N ≤ M)
      (hN : ∀ m ≥ N, (p e).1 ∉ tsupport (φ m))
      (heN : (p e).2 = c N (p e).1) (heM : (p e).2 = c M (p e).1),
      ((iterStep M).symm ⟨e, heM⟩).1 = ((iterStep N).symm ⟨e, heN⟩).1 := by
    intro e N M hNM hN heN heM
    have h1 : (iterStep M ((iterStep N).symm ⟨e, heN⟩)).1 = e := by
      rw [hiter_stable ((iterStep N).symm ⟨e, heN⟩) N M hNM
        (by rw [hiter_symm_proj]; exact hN)]
      exact congrArg Subtype.val ((iterStep N).apply_symm_apply ⟨e, heN⟩)
    have h2 : iterStep M ((iterStep N).symm ⟨e, heN⟩) = ⟨e, heM⟩ := Subtype.ext h1
    have h3 : (iterStep M).symm ⟨e, heM⟩ = (iterStep N).symm ⟨e, heN⟩ := by
      rw [← h2, Homeomorph.symm_apply_apply]
    exact congrArg Subtype.val h3
  let getN (x : X) : ℕ := (hloc_N x).choose_spec.choose
  have hgetN : ∀ x : X, ∀ m ≥ getN x, x ∉ tsupport (φ m) := fun x =>
    let h := (hloc_N x).choose_spec.choose_spec
    fun m hm => h.2.2 m hm x h.2.1
  let toOne : Slice 0 → {e : E' // (p e).2 = 1} := fun q =>
    let N := getN (p q.1).1
    ⟨(iterStep N q).1, by
      rw [(iterStep N q).2, hiter_proj N q, hc_eq_one N _ (hgetN (p q.1).1)]⟩
  let fromOne : {e : E' // (p e).2 = 1} → Slice 0 := fun q =>
    let N := getN (p q.1).1
    (iterStep N).symm ⟨q.1, by rw [q.2, hc_eq_one N _ (hgetN (p q.1).1)]⟩
  have htoOne_eq : ∀ (q : Slice 0) (M : ℕ),
      (∀ m ≥ M, (p q.1).1 ∉ tsupport (φ m)) →
      (toOne q).1 = (iterStep M q).1 := by
    intro q M hM
    let N := getN (p q.1).1
    let K := max N M
    have h1 : (iterStep K q).1 = (iterStep N q).1 :=
      hiter_stable q N K (le_max_left N M) (hgetN (p q.1).1)
    have h2 : (iterStep K q).1 = (iterStep M q).1 :=
      hiter_stable q M K (le_max_right N M) hM
    exact h1.symm.trans h2
  have hfromOne_eq : ∀ (q : {e : E' // (p e).2 = 1}) (M : ℕ)
      (hM : ∀ m ≥ M, (p q.1).1 ∉ tsupport (φ m)),
      (fromOne q).1 = ((iterStep M).symm ⟨q.1, by rw [q.2, hc_eq_one M _ hM]⟩).1 := by
    intro q M hM
    let N := getN (p q.1).1
    let K := max N M
    have hK : ∀ m ≥ K, (p q.1).1 ∉ tsupport (φ m) := fun m hm => hM m (le_trans (le_max_right N M) hm)
    have h1 := hiter_symm_stable q.1 N K (le_max_left N M) (hgetN (p q.1).1)
      (by rw [q.2, hc_eq_one N _ (hgetN (p q.1).1)]) (by rw [q.2, hc_eq_one K _ hK])
    have h2 := hiter_symm_stable q.1 M K (le_max_right N M) hM
      (by rw [q.2, hc_eq_one M _ hM]) (by rw [q.2, hc_eq_one K _ hK])
    exact h1.symm.trans h2
  have htoOne_proj : ∀ q : Slice 0, (p (toOne q).1).1 = (p q.1).1 := fun q =>
    hiter_proj (getN (p q.1).1) q
  let isoSlice : Slice 0 ≃ₜ {e : E' // (p e).2 = 1} :=
    { toFun := toOne
      invFun := fromOne
      left_inv := fun q => by
        apply Subtype.ext
        let N := getN (p q.1).1
        have hN : ∀ m ≥ N, (p (toOne q).1).1 ∉ tsupport (φ m) := by
          rw [htoOne_proj]; exact hgetN (p q.1).1
        rw [hfromOne_eq (toOne q) N hN]
        have hsub : (⟨(toOne q).1, by rw [(toOne q).2, hc_eq_one N _ hN]⟩ : Slice N) =
            iterStep N q := Subtype.ext rfl
        rw [hsub, Homeomorph.symm_apply_apply]
      right_inv := fun q => by
        apply Subtype.ext
        let N := getN (p q.1).1
        have hN : ∀ m ≥ N, (p (fromOne q).1).1 ∉ tsupport (φ m) := by
          change ∀ m ≥ N, (p ((iterStep N).symm _).1).1 ∉ tsupport (φ m)
          rw [hiter_symm_proj]; exact hgetN (p q.1).1
        rw [htoOne_eq (fromOne q) N hN]
        exact congrArg Subtype.val ((iterStep N).apply_symm_apply _)
      continuous_toFun := by
        rw [continuous_iff_continuousAt]
        intro q₀
        obtain ⟨U, N, hU_open, hxU, hN⟩ := hloc_N (p q₀.1).1
        let V : Set (Slice 0) := {q | (p q.1).1 ∈ U}
        have hV_open : IsOpen V :=
          hU_open.preimage (continuous_fst.comp (hp.comp continuous_subtype_val))
        have hcont_on : ContinuousOn toOne V := by
          rw [continuousOn_iff_continuous_restrict]
          have h1 : Continuous (fun q : V =>
              (⟨(iterStep N q.1).1, by
                rw [(iterStep N q.1).2, hiter_proj N q.1, hc_eq_one N _ (fun m hm => hN m hm _ q.2)]⟩ :
                {e : E' // (p e).2 = 1})) :=
            Continuous.subtype_mk
              (continuous_subtype_val.comp ((iterStep N).continuous.comp continuous_subtype_val)) _
          convert h1 using 1
          funext ⟨q, hq⟩
          exact Subtype.ext (htoOne_eq q N (fun m hm => hN m hm _ hq))
        exact hcont_on.continuousAt (hV_open.mem_nhds hxU)
      continuous_invFun := by
        rw [continuous_iff_continuousAt]
        intro q₀
        obtain ⟨U, N, hU_open, hxU, hN⟩ := hloc_N (p q₀.1).1
        let V : Set {e : E' // (p e).2 = 1} := {q | (p q.1).1 ∈ U}
        have hV_open : IsOpen V :=
          hU_open.preimage (continuous_fst.comp (hp.comp continuous_subtype_val))
        have hcont_on : ContinuousOn fromOne V := by
          rw [continuousOn_iff_continuous_restrict]
          have h1 : Continuous (fun q : V =>
              (iterStep N).symm ⟨q.1.1, by
                rw [q.1.2, hc_eq_one N _ (fun m hm => hN m hm _ q.2)]⟩) :=
            (iterStep N).symm.continuous.comp
              (Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _)
          convert h1 using 1
          funext ⟨q, hq⟩
          exact Subtype.ext (hfromOne_eq q N (fun m hm => hN m hm _ hq))
        exact hcont_on.continuousAt (hV_open.mem_nhds hxU) }
  let e0 : {e : E' // (p e).2 = 0} ≃ₜ Slice 0 :=
    { toFun := fun q => ⟨q.1, by rw [q.2, hc_zero]⟩
      invFun := fun q => ⟨q.1, by rw [q.2, hc_zero]⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by apply Continuous.subtype_mk; exact continuous_subtype_val
      continuous_invFun := by apply Continuous.subtype_mk; exact continuous_subtype_val }
  refine ⟨e0.trans isoSlice, fun q => ?_⟩
  exact htoOne_proj (e0 q)

/-! ### Part 5: Pullback along homotopy and final assembly -/

def pullbackSubTriv {E B F X : Type} [TopologicalSpace E] [TopologicalSpace B]
    [TopologicalSpace F] [TopologicalSpace X]
    {π : E → B} (H : C(X × I, B)) (e : Bundle.Trivialization F π) :
    SubTriv (F := F) (fun q : OMA.S_mo_281844_c2.Pullback π H => q.1.1) (H ⁻¹' e.baseSet) := by
  let p : OMA.S_mo_281844_c2.Pullback π H → X × I := fun q => q.1.1
  let toF : (p ⁻¹' (H ⁻¹' e.baseSet)) → (H ⁻¹' e.baseSet) × F := fun z =>
    (⟨z.1.1.1, z.2⟩, (e.toOpenPartialHomeomorph z.1.1.2).2)
  have hmem_src : ∀ z : p ⁻¹' (H ⁻¹' e.baseSet), z.1.1.2 ∈ e.source := by
    intro z
    rw [e.mem_source, ← z.1.2]
    exact z.2
  have hmem_tgt : ∀ q : (H ⁻¹' e.baseSet) × F, (H q.1.1, q.2) ∈ e.target := by
    intro q
    rw [e.mem_target]
    exact q.1.2
  let invF : (H ⁻¹' e.baseSet) × F → p ⁻¹' (H ⁻¹' e.baseSet) := fun q =>
    let y := e.toOpenPartialHomeomorph.symm (H q.1.1, q.2)
    have hsrc : y ∈ e.source := e.toOpenPartialHomeomorph.map_target (hmem_tgt q)
    have hπy : H q.1.1 = π y := by
      have h1 := e.proj_toFun y hsrc
      have h2 := e.toOpenPartialHomeomorph.right_inv (hmem_tgt q)
      rw [h2] at h1
      exact h1
    ⟨⟨(q.1.1, y), hπy⟩, q.1.2⟩
  refine ⟨{
    toFun := toF
    invFun := invF
    left_inv := fun z => by
      apply Subtype.ext; apply Subtype.ext; apply Prod.ext
      · rfl
      · dsimp only [toF, invF]
        have hsrc := hmem_src z
        have h1 : (H z.1.1.1, (e.toOpenPartialHomeomorph z.1.1.2).2) =
            e.toOpenPartialHomeomorph z.1.1.2 := by
          apply Prod.ext
          · rw [e.proj_toFun _ hsrc, z.1.2]
          · rfl
        rw [h1, e.toOpenPartialHomeomorph.left_inv hsrc]
    right_inv := fun q => by
      apply Prod.ext
      · rfl
      · dsimp only [toF, invF]
        have h2 := e.toOpenPartialHomeomorph.right_inv (hmem_tgt q)
        exact congrArg Prod.snd h2
    continuous_toFun := by
      apply Continuous.prodMk
      · exact Continuous.subtype_mk
          (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)) _
      · have hcont : ContinuousOn (fun x => (e.toOpenPartialHomeomorph x).2) e.source :=
          continuous_snd.comp_continuousOn e.toOpenPartialHomeomorph.continuousOn
        exact hcont.comp_continuous
          (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)) hmem_src
    continuous_invFun := by
      apply Continuous.subtype_mk
      apply Continuous.subtype_mk
      apply Continuous.prodMk
      · exact continuous_subtype_val.comp continuous_fst
      · exact e.toOpenPartialHomeomorph.continuousOn_symm.comp_continuous
          ((H.continuous.comp (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd)
          hmem_tgt
  }, fun _ => rfl⟩

end OMA.Mo281844Proof

theorem OMA.solution : type_of% @OMA.S_mo_281844_c2.main := by
  intro E B F X _ _ _ _ π ⟨hπ_cont, ι, ρ, triv, hsub⟩ f g ⟨H⟩
  let Hswap : C(X × I, B) :=
    ⟨fun q => H (q.2, q.1), H.continuous.comp (continuous_snd.prodMk continuous_fst)⟩
  let p : OMA.S_mo_281844_c2.Pullback π Hswap → X × I := fun q => q.1.1
  have hp : Continuous p := continuous_fst.comp continuous_subtype_val
  let u : ι → X × I → ℝ := fun i q => ρ i (Hswap q)
  have hu_cont : ∀ i, Continuous (u i) := fun i => (ρ i).continuous.comp Hswap.continuous
  have hu_nn : ∀ i q, 0 ≤ u i q := fun i q => ρ.nonneg i (Hswap q)
  have hu_lf : LocallyFinite fun i => Function.support (u i) := by
    intro q
    obtain ⟨t, ht, hfin⟩ := ρ.locallyFinite (Hswap q)
    refine ⟨Hswap ⁻¹' t, Hswap.continuous.continuousAt.preimage_mem_nhds ht, hfin.subset ?_⟩
    rintro i ⟨q', hq'1, hq'2⟩
    exact ⟨Hswap q', hq'1, hq'2⟩
  have hu_sum : ∀ q, ∑ᶠ i, u i q = 1 := fun q => ρ.sum_eq_one (Set.mem_univ (Hswap q))
  have hu_sub : ∀ i, Function.support (u i) ⊆ Hswap ⁻¹' (triv i).baseSet := fun i q hq =>
    hsub i hq
  have hu_triv : ∀ i, Nonempty (OMA.Mo281844Proof.SubTriv (F := F) p (Hswap ⁻¹' (triv i).baseSet)) :=
    fun i => ⟨OMA.Mo281844Proof.pullbackSubTriv Hswap (triv i)⟩
  obtain ⟨J, ψ, hψ_cont, hψ_nn, hψ_lf, hψ_sum, hψ_triv⟩ :=
    OMA.Mo281844Proof.exists_numerable_cylinder_cover hp u hu_cont hu_nn hu_lf hu_sum
      (fun i => Hswap ⁻¹' (triv i).baseSet) hu_sub hu_triv
  obtain ⟨φ, W, hφ_cont, hφ_nn, hφ_lf, hφ_sum, hW_open, hW_sub, hW_triv⟩ :=
    OMA.Mo281844Proof.exists_countable_shrunk_cover hp ψ hψ_cont hψ_nn hψ_lf hψ_sum hψ_triv
  obtain ⟨iso, hiso_proj⟩ :=
    OMA.Mo281844Proof.exists_iso_ends_of_countable hp φ hφ_cont hφ_nn hφ_lf hφ_sum
      W hW_open hW_sub hW_triv
  let e0 : OMA.S_mo_281844_c2.Pullback π f ≃ₜ
      {q : OMA.S_mo_281844_c2.Pullback π Hswap // (p q).2 = 0} :=
    { toFun := fun q => ⟨⟨((q.1.1, 0), q.1.2), by
        change H (0, q.1.1) = π q.1.2
        rw [H.apply_zero, q.2]⟩, rfl⟩
      invFun := fun q => ⟨(q.1.1.1.1, q.1.1.2), by
        have h1 : H (q.1.1.1.2, q.1.1.1.1) = π q.1.1.2 := q.1.2
        rw [q.2, H.apply_zero] at h1
        exact h1⟩
      left_inv := fun _ => rfl
      right_inv := fun ⟨⟨⟨⟨x, t⟩, e⟩, he⟩, ht⟩ => by
        cases ht; rfl
      continuous_toFun := by
        apply Continuous.subtype_mk
        apply Continuous.subtype_mk
        exact ((continuous_fst.comp continuous_subtype_val).prodMk continuous_const).prodMk
          (continuous_snd.comp continuous_subtype_val)
      continuous_invFun := by
        apply Continuous.subtype_mk
        exact (continuous_fst.comp (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val))).prodMk
          (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)) }
  let e1 : {q : OMA.S_mo_281844_c2.Pullback π Hswap // (p q).2 = 1} ≃ₜ
      OMA.S_mo_281844_c2.Pullback π g :=
    { toFun := fun q => ⟨(q.1.1.1.1, q.1.1.2), by
        have h1 : H (q.1.1.1.2, q.1.1.1.1) = π q.1.1.2 := q.1.2
        rw [q.2, H.apply_one] at h1
        exact h1⟩
      invFun := fun q => ⟨⟨((q.1.1, 1), q.1.2), by
        change H (1, q.1.1) = π q.1.2
        rw [H.apply_one, q.2]⟩, rfl⟩
      left_inv := fun ⟨⟨⟨⟨x, t⟩, e⟩, he⟩, ht⟩ => by
        cases ht; rfl
      right_inv := fun _ => rfl
      continuous_toFun := by
        apply Continuous.subtype_mk
        exact (continuous_fst.comp (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val))).prodMk
          (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val))
      continuous_invFun := by
        apply Continuous.subtype_mk
        apply Continuous.subtype_mk
        exact ((continuous_fst.comp continuous_subtype_val).prodMk continuous_const).prodMk
          (continuous_snd.comp continuous_subtype_val) }
  refine ⟨(e0.trans iso).trans e1, fun q => ?_⟩
  exact hiso_proj (e0 q)

