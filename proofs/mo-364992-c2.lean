import OMAStatements.S_mo_364992_c2
import Mathlib

/-!
Maximise `(x, y) ↦ ⟪x - y, v⟫` over the compact set `L₁ × L₂` at `(x₀, y₀)` and shift by
`w = x₀ - y₀`. Then `x₀` is a common point, `⟪x, v⟫ ≤ ⟪x₀, v⟫ ≤ ⟪y + w, v⟫` for `x ∈ L₁`, `y ∈ L₂`,
and a further shift by `t • v` adds `t ‖v‖² > 0` to the right side.
-/

theorem OMA.solution : type_of% @OMA.S_mo_364992_c2.main := by
  intro n L₁ L₂ v h₁ h₂ hn₁ hn₂ hv
  have hc : IsCompact (L₁ ×ˢ L₂) := h₁.prod h₂
  have hcont : Continuous fun p : EuclideanSpace ℝ (Fin (2 * n)) × EuclideanSpace ℝ (Fin (2 * n)) =>
      inner ℝ (p.1 - p.2) v :=
    (continuous_fst.sub continuous_snd).inner continuous_const
  obtain ⟨⟨x₀, y₀⟩, ⟨hx₀, hy₀⟩, hmax⟩ := hc.exists_isMaxOn (hn₁.prod hn₂) hcont.continuousOn
  have key : ∀ x ∈ L₁, ∀ y ∈ L₂, inner ℝ (x - y) v ≤ inner ℝ (x₀ - y₀) v :=
    fun x hx y hy => hmax (Set.mk_mem_prod hx hy)
  have left : ∀ x ∈ L₁, inner ℝ x v ≤ inner ℝ x₀ v := by
    intro x hx
    have := key x hx y₀ hy₀
    rw [inner_sub_left, inner_sub_left] at this
    linarith
  have right : ∀ y ∈ L₂, inner ℝ x₀ v ≤ inner ℝ (y + (x₀ - y₀)) v := by
    intro y hy
    have := key x₀ hx₀ y hy
    rw [inner_sub_left, inner_sub_left] at this
    rw [inner_add_left, inner_sub_left]
    linarith
  have hvv : 0 < inner ℝ v v := real_inner_self_pos.mpr hv
  refine ⟨x₀ - y₀, inner ℝ x₀ v, ⟨x₀, hx₀, y₀, hy₀, add_sub_cancel y₀ x₀⟩, left, right, ?_⟩
  intro t ht
  rw [Set.disjoint_left]
  rintro z hz ⟨y, hy, rfl⟩
  have h1 := left _ hz
  have h2 := right y hy
  have e : inner ℝ (y + (x₀ - y₀ + t • v)) v = inner ℝ (y + (x₀ - y₀)) v + t * inner ℝ v v := by
    rw [← add_assoc, inner_add_left, real_inner_smul_left]
  have : 0 < t * inner ℝ v v := mul_pos ht hvv
  linarith
