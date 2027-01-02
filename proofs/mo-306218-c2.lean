import OMAStatements.S_mo_306218_c2

open OMA.S_mo_306218_c2 Set Ordinal
open scoped Topology

namespace DeletedPlank

private abbrev J := ↥(Iic (ω₁ : Ordinal.{0}))
private noncomputable def a : J := ⟨ω₁, mem_Iic.mpr le_rfl⟩
private noncomputable def b : J := ⟨ω, omega0_lt_omega_one.le⟩
private noncomputable def step (n : ℕ) : J :=
  ⟨n, ((natCast_lt_omega0 n).trans omega0_lt_omega_one).le⟩

private theorem step_lt (n : ℕ) : step n < b := natCast_lt_omega0 n

/-- 可数多个小于 ω₁ 的序数有一个仍小于 ω₁ 的共同严格上界。 -/
private theorem commonBound (f : ℕ → J) (hf : ∀ n, f n < a) :
    ∃ x : J, x < a ∧ ∀ n, f n < x := by
  let g : ℕ → Ordinal.{0} := fun n => (f n).val
  have h : (⨆ n, g n + 1) < ω₁ :=
    iSup_lt_omega_one (fun n => (Cardinal.isSuccLimit_omega 1).add_one_lt
      (show g n < ω₁ from hf n))
  exact ⟨⟨_, h.le⟩, h, fun n => lt_iSup_add_one g n⟩

/-- ω 的任一邻域都包含某个有限序数。 -/
private theorem hitsStep {S : Set J} (hs : IsOpen S) (hb : b ∈ S) :
    ∃ n, step n ∈ S := by
  obtain ⟨l, hl, hsub⟩ := exists_Ioc_subset_of_mem_nhds (hs.mem_nhds hb)
    ⟨step 0, step_lt 0⟩
  obtain ⟨n, hn⟩ := lt_omega0.mp (isSuccLimit_omega0.add_one_lt
    (show l.val < ω from hl))
  refine ⟨n, hsub ⟨?_, (step_lt n).le⟩⟩
  change l.val < (n : Ordinal.{0})
  rw [← hn]
  exact lt_add_one _

/-- 在序数正方形中去掉 (ω₁, ω)。沿两条截线分别取开邻域，它们必相交。 -/
private theorem obstruction {X : Type} [TopologicalSpace X] [T2Space X]
    (e : J ≃ₜ X) :
    ¬ largeIndLT 3 (↥{p : Fin 2 → X | p 0 = e a → p 1 ≠ e b}) := by
  let Y := {p : Fin 2 → X | p 0 = e a → p 1 ≠ e b}
  let A : Set Y := {p | p.val 0 = e a}
  let B : Set Y := {p | p.val 1 = e b}
  have hA : IsClosed A :=
    isClosed_eq ((continuous_apply 0).comp continuous_subtype_val) continuous_const
  have hB : IsClosed B :=
    isClosed_eq ((continuous_apply 1).comp continuous_subtype_val) continuous_const
  have hAB : Disjoint A B := Set.disjoint_left.mpr fun p hp hq => p.property hp hq
  intro h
  rw [largeIndLT] at h
  obtain ⟨U, V, hu, hv, hau, hbv, huv, _⟩ := h A B hA hB hAB
  let point (x y : J) (hxy : x = a → y ≠ b) : Y :=
    ⟨fun i => if i = 0 then e x else e y, by
      change (if (0 : Fin 2) = 0 then e x else e y) = e a →
        (if (1 : Fin 2) = 0 then e x else e y) ≠ e b
      simpa using hxy⟩
  have hc (f g : J → J) (hf : Continuous f) (hg : Continuous g)
      (hfg : ∀ z, f z = a → g z ≠ b) :
      Continuous (fun z => point (f z) (g z) (hfg z)) := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    by_cases hi : i = 0
    · simpa only [Function.comp_def, hi, if_true] using e.continuous.comp hf
    · simpa only [Function.comp_def, hi, if_false] using e.continuous.comp hg
  -- 对每个有限高度，U 包含该行的一个尾段。
  let row (n : ℕ) (x : J) := point x (step n) (fun _ => (step_lt n).ne)
  have tails (n : ℕ) : ∃ l < a, Ioc l a ⊆ row n ⁻¹' U := by
    have hr : Continuous (row n) :=
      hc id (fun _ => step n) continuous_id continuous_const (fun _ _ => (step_lt n).ne)
    have ha : a ∈ row n ⁻¹' U := hau (show row n a ∈ A from rfl)
    exact exists_Ioc_subset_of_mem_nhds ((hu.preimage hr).mem_nhds ha)
      ⟨b, omega0_lt_omega_one⟩
  choose f hf hrow using tails
  obtain ⟨x, hx, hfx⟩ := commonBound f hf
  -- 这条竖线上所有有限高度均在 U 中，而高度 ω 在 V 中。
  let col (y : J) := point x y (fun he => (hx.ne he).elim)
  have hcol : Continuous col :=
    hc (fun _ => x) id continuous_const continuous_id (fun _ he => (hx.ne he).elim)
  have hb : b ∈ col ⁻¹' V := hbv (show col b ∈ B from rfl)
  obtain ⟨n, hn⟩ := hitsStep (hv.preimage hcol) hb
  exact Set.disjoint_left.mp huv (show row n x ∈ U from hrow n ⟨hfx n, hx.le⟩) hn

end DeletedPlank

open DeletedPlank

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_306218_c2.main) := by
  intro h
  -- 将序数区间按序同构搬到 Type 中，保持序拓扑和紧性。
  have : CompactSpace J := isCompact_iff_compactSpace.mp (by
    simpa only [Icc_bot] using (isCompact_Icc (a := (⊥ : Ordinal.{0})) (b := ω₁)))
  let X := Shrink.{0} J
  let : TopologicalSpace X := Preorder.topology X
  have : OrderTopology X := ⟨rfl⟩
  let e : J ≃ₜ X := (orderIsoShrink.{0} J).toHomeomorph
  have : CompactSpace X := e.compactSpace
  exact obstruction e (h 2 (fun _ => X) {p | p 0 = e a → p 1 ≠ e b}).1
