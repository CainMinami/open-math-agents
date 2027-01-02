import OMAStatements.S_mo_309672_c2
import Mathlib

namespace W10_mo309672

open Filter Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem affine_sum (T : E →ᴬ[ℝ] E) (s : Finset ℕ) (c : ℝ) (v : ℕ → E) (hc : ∑ _i ∈ s, c = 1) :
    T (c • ∑ i ∈ s, v i) = c • ∑ i ∈ s, T (v i) := by
  have hT : ∀ u : E, T u = T.contLinear u + T 0 := by
    intro u
    have := T.map_vadd 0 u
    simpa using this
  rw [hT, map_smul, map_sum]
  simp only [hT (v _), Finset.sum_add_distrib, smul_add]
  congr 1
  have hc' : c * (s.card : ℝ) = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul] at hc; linarith
  rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, hc', one_smul]

/-- One continuous affine self-map of a compact convex set has a fixed point. -/
theorem single (T : E →ᴬ[ℝ] E) (K : Set E) (hK : IsCompact K) (hc : Convex ℝ K)
    (hne : K.Nonempty) (hT : Set.MapsTo T K K) : ∃ x ∈ K, T x = x := by
  obtain ⟨y, hy⟩ := hne
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  have hit : ∀ k, (⇑T)^[k] y ∈ K := fun k => hT.iterate k hy
  set x : ℕ → E := fun n => ((n : ℝ) + 1)⁻¹ • ∑ k ∈ Finset.range (n + 1), (⇑T)^[k] y with hx
  have hpos : ∀ n : ℕ, (0 : ℝ) < (n : ℝ) + 1 := fun n => by positivity
  have hw : ∀ n : ℕ, ∑ _k ∈ Finset.range (n + 1), ((n : ℝ) + 1)⁻¹ = 1 := by
    intro n
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    field_simp
  have hxK : ∀ n, x n ∈ K := by
    intro n
    simp only [hx, Finset.smul_sum]
    exact hc.sum_mem (fun _ _ => (inv_pos.mpr (hpos n)).le) (hw n) (fun k _ => hit k)
  have hdiff : ∀ n, T (x n) - x n = ((n : ℝ) + 1)⁻¹ • ((⇑T)^[n + 1] y - y) := by
    intro n
    simp only [hx]
    rw [affine_sum T _ _ _ (hw n), ← smul_sub, ← Finset.sum_sub_distrib]
    congr 1
    have := Finset.sum_range_sub (fun k => (⇑T)^[k] y) (n + 1)
    rw [Function.iterate_zero_apply] at this
    rw [← this]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Function.iterate_succ_apply']
  have hbound : ∀ n, ‖T (x n) - x n‖ ≤ 2 * R / ((n : ℝ) + 1) := by
    intro n
    rw [hdiff, norm_smul, norm_inv, Real.norm_of_nonneg (hpos n).le]
    have h1 : ‖(⇑T)^[n + 1] y - y‖ ≤ 2 * R := by
      calc ‖(⇑T)^[n + 1] y - y‖ ≤ ‖(⇑T)^[n + 1] y‖ + ‖y‖ := norm_sub_le _ _
        _ ≤ R + R := add_le_add (hR _ (hit _)) (hR _ hy)
        _ = 2 * R := by ring
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left h1 (inv_pos.mpr (hpos n)).le
  obtain ⟨a, haK, φ, hφ, hlim⟩ := hK.tendsto_subseq hxK
  refine ⟨a, haK, ?_⟩
  have h1 : Tendsto (fun n => T (x (φ n)) - x (φ n)) atTop (𝓝 (T a - a)) :=
    ((T.continuous.tendsto a).comp hlim).sub hlim
  have h2 : Tendsto (fun n => T (x (φ n)) - x (φ n)) atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun n => hbound (φ n))
    have h3 : Tendsto (fun n : ℕ => 2 * R / ((n : ℝ) + 1)) atTop (𝓝 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul (2 * R)
      simp only [mul_zero] at this
      refine this.congr (fun n => ?_)
      ring
    exact h3.comp hφ.tendsto_atTop
  have := tendsto_nhds_unique h1 h2
  exact sub_eq_zero.mp this

theorem affine_two (T : E →ᴬ[ℝ] E) (x y : E) (a b : ℝ) (hab : a + b = 1) :
    T (a • x + b • y) = a • T x + b • T y := by
  have hT : ∀ u : E, T u = T.contLinear u + T 0 := by
    intro u
    have := T.map_vadd 0 u
    simpa using this
  rw [hT, hT x, hT y, map_add, map_smul, map_smul, smul_add, smul_add]
  have : a • T 0 + b • T 0 = T 0 := by rw [← add_smul, hab, one_smul]
  rw [add_add_add_comm, this, add_assoc]

theorem finite_common {G : Type} [CommGroup G] (act : G → E →ᴬ[ℝ] E) (K : Set E)
    (hK : IsCompact K) (hc : Convex ℝ K) (hne : K.Nonempty)
    (hmaps : ∀ g, Set.MapsTo (act g) K K)
    (hmul : ∀ g h x, act (g * h) x = act g (act h x)) (u : Finset G) :
    IsCompact (K ∩ ⋂ g ∈ u, {x | act g x = x}) ∧ Convex ℝ (K ∩ ⋂ g ∈ u, {x | act g x = x}) ∧
      (K ∩ ⋂ g ∈ u, {x | act g x = x}).Nonempty := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using ⟨hK, hc, hne⟩
  | insert g u hg ih =>
    obtain ⟨hK', hc', hne'⟩ := ih
    set L := K ∩ ⋂ h ∈ u, {x | act h x = x} with hL
    have hcomm : ∀ h x, act g (act h x) = act h (act g x) := by
      intro h x; rw [← hmul, ← hmul, mul_comm]
    have hmapsL : Set.MapsTo (act g) L L := by
      intro x hx
      refine ⟨hmaps g hx.1, ?_⟩
      have hx2 := hx.2
      simp only [Set.mem_iInter, Set.mem_setOf_eq] at hx2 ⊢
      intro h hh
      rw [← hcomm, hx2 h hh]
    have hclosed : IsClosed {x | act g x = x} :=
      isClosed_eq (act g).continuous continuous_id
    have heq : K ∩ ⋂ h ∈ insert g u, {x | act h x = x} = L ∩ {x | act g x = x} := by
      ext x
      simp only [hL, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_insert, Set.mem_setOf_eq]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨⟨h1, fun h hh => h2 h (Or.inr hh)⟩, h2 g (Or.inl rfl)⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨h1, fun h hh => hh.elim (fun e => e ▸ h3) (h2 h)⟩
    rw [heq]
    refine ⟨hK'.inter_right hclosed, ?_, ?_⟩
    · refine hc'.inter ?_
      intro x hx y hy a b ha hb hab
      simp only [Set.mem_setOf_eq] at hx hy ⊢
      rw [affine_two _ x y a b hab, hx, hy]
    · obtain ⟨x, hxL, hfx⟩ := single (act g) L hK' hc' hne' hmapsL
      exact ⟨x, hxL, hfx⟩

end W10_mo309672

theorem OMA.solution : type_of% @OMA.S_mo_309672_c2.main := by
  intro E _ _ G _ act K hK hc hne hmaps hmul
  have h := hK.inter_iInter_nonempty (fun g => {x | act g x = x})
    (fun g => isClosed_eq (act g).continuous continuous_id)
    (fun u => (W10_mo309672.finite_common act K hK hc hne hmaps hmul u).2.2)
  obtain ⟨x, hxK, hx⟩ := h
  simp only [Set.mem_iInter, Set.mem_setOf_eq] at hx
  exact ⟨x, hxK, hx⟩
