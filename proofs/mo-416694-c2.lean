import OMAStatements.S_mo_416694_c2
import Mathlib

namespace Y1_416694
open OMA.S_mo_416694_c2

lemma seg {P E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f w : P → E}
    (hf : f ∈ properEmb P E) (hw : ∀ p, w p ∈ Metric.ball (0 : E) 1)
    (h : ∀ p q, p ≠ q → ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 → a • (f p - f q) + b • (w p - w q) ≠ 0) :
    JoinedIn (properEmb P E) f w := by
  refine JoinedIn.of_segment_subset ?_
  rintro _ ⟨a, b, ha, hb, hab, rfl⟩
  refine ⟨fun p q hpq => ?_, fun p => ?_⟩
  · by_contra hne
    refine h p q hne a b ha hb hab ?_
    have : a • f p + b • w p = a • f q + b • w q := by simpa using hpq
    rw [smul_sub, smul_sub, sub_add_sub_comm, this, sub_self]
  · exact (convex_ball (0 : E) 1) (hf.2 p) (hw p) ha hb hab

lemma generic {P E : Type} [Finite P] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hE : 1 < Module.finrank ℝ E) (f g : P → E) :
    ∃ w : P → E, (∀ p, w p ∈ Metric.ball (0 : E) 1) ∧
      ∀ p q, p ≠ q → w p - w q ∉ Submodule.span ℝ {f p - f q} ∧ w p - w q ∉ Submodule.span ℝ {g p - g q} := by
  classical
  have := Fintype.ofFinite P
  let D : P → P → (P → E) →ₗ[ℝ] E := fun p q => (LinearMap.proj (R := ℝ) (φ := fun _ : P => E) p) - LinearMap.proj (R := ℝ) (φ := fun _ : P => E) q
  let S : {x : P × P // x.1 ≠ x.2} × Bool → Submodule ℝ (P → E) := fun x =>
    (Submodule.span ℝ {cond x.2 (f x.1.1.1 - f x.1.1.2) (g x.1.1.1 - g x.1.1.2)}).comap (D x.1.1.1 x.1.1.2)
  have hS : ∀ x, S x ≠ ⊤ := by
    rintro ⟨⟨⟨p, q⟩, hpq⟩, b⟩ htop
    have hpq' : p ≠ q := hpq
    obtain ⟨v, hv⟩ : ∃ v : E, v ∉ Submodule.span ℝ {cond b (f p - f q) (g p - g q)} := by
      by_contra hcon
      push Not at hcon
      have h1 : Submodule.span ℝ {cond b (f p - f q) (g p - g q)} = ⊤ := by
        ext v; simp [hcon v]
      have h2 := finrank_span_le_card (R := ℝ) ({cond b (f p - f q) (g p - g q)} : Set E)
      rw [h1, finrank_top, Set.toFinset_card, Set.card_singleton] at h2
      omega
    have h3 : (Pi.single p v : P → E) ∈ S ⟨⟨⟨p, q⟩, hpq⟩, b⟩ := by rw [htop]; trivial
    apply hv
    simpa [S, D, Pi.single_apply, hpq'.symm] using h3
  obtain ⟨w, hw⟩ : ∃ w : P → E, ∀ x, w ∉ S x := by
    have h := Subspace.biUnion_ne_univ_of_top_notMem (k := ℝ) (s := Finset.univ.image S)
      (by simpa using hS)
    obtain ⟨w, hw⟩ := (Set.ne_univ_iff_exists_notMem _).1 h
    refine ⟨w, fun x hx => hw ?_⟩
    simp only [Set.mem_iUnion]
    exact ⟨S x, by simp, hx⟩
  have hpos : 0 < 1 + ‖w‖ := by positivity
  refine ⟨(1 + ‖w‖)⁻¹ • w, fun p => ?_, fun p q hpq => ?_⟩
  · rw [mem_ball_zero_iff, Pi.smul_apply, norm_smul, norm_inv, Real.norm_of_nonneg hpos.le,
      inv_mul_lt_iff₀ hpos]
    have := norm_le_pi_norm w p
    linarith
  · have key : ∀ T : Submodule ℝ E, w p - w q ∉ T →
        ((1 + ‖w‖)⁻¹ • w) p - ((1 + ‖w‖)⁻¹ • w) q ∉ T := by
      intro T hT h
      rw [Pi.smul_apply, Pi.smul_apply, ← smul_sub] at h
      exact hT ((T.smul_mem_iff (inv_ne_zero hpos.ne')).1 h)
    exact ⟨key _ (hw ⟨⟨⟨p, q⟩, hpq⟩, true⟩), key _ (hw ⟨⟨⟨p, q⟩, hpq⟩, false⟩)⟩

lemma avoid {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {u v : E} (hu : u ≠ 0)
    (hv : v ∉ Submodule.span ℝ {u}) (a b : ℝ) (hab : a + b = 1) : a • u + b • v ≠ 0 := by
  intro h
  by_cases hb : b = 0
  · subst hb
    have : a = 1 := by linarith
    subst this
    simp [hu] at h
  · apply hv
    rw [← Submodule.smul_mem_iff _ hb, show b • v = (-a) • u by
      rw [neg_smul]; exact eq_neg_of_add_eq_zero_right h]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self u)

lemma order {P : Type} {f g : P → ℝ} (h : JoinedIn (properEmb P ℝ) f g) (p q : P)
    (hpq : f p < f q) : g p < g q := by
  obtain ⟨γ, hγ⟩ := h
  by_contra hcon
  have hc : Continuous fun t => γ t q - γ t p :=
    ((continuous_apply q).comp γ.continuous).sub ((continuous_apply p).comp γ.continuous)
  have h0 : (0 : ℝ) ∈ Set.Icc (γ 1 q - γ 1 p) (γ 0 q - γ 0 p) := by
    rw [γ.source, γ.target]
    constructor <;> linarith
  obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge hc ⟨1, h0.1⟩ ⟨0, h0.2⟩
  have : q = p := (hγ t).1 (sub_eq_zero.1 ht)
  subst this
  exact lt_irrefl _ hpq

end Y1_416694

open OMA.S_mo_416694_c2 Y1_416694 in
theorem OMA.solution : type_of% @OMA.S_mo_416694_c2.main := by
  intro P _
  have B : ∀ f ∈ properEmb P ℝ, ∀ g ∈ properEmb P ℝ,
      (JoinedIn (properEmb P ℝ) f g ↔ ∀ p q, f p < f q ↔ g p < g q) := by
    intro f hf g hg
    refine ⟨fun h p q => ⟨order h p q, order h.symm p q⟩, fun h => seg hf hg.2 ?_⟩
    intro p q hpq a b ha hb hab h0
    simp only [smul_eq_mul] at h0
    rcases lt_or_gt_of_ne (fun e => hpq (hf.1 e)) with h1 | h1
    · have h2 := (h p q).1 h1
      rcases ha.eq_or_lt with rfl | ha'
      · have : b = 1 := by linarith
        subst this; linarith
      · nlinarith [mul_pos ha' (sub_pos.2 h1), mul_nonneg hb (sub_pos.2 h2).le]
    · have h2 := (h q p).1 h1
      rcases ha.eq_or_lt with rfl | ha'
      · have : b = 1 := by linarith
        subst this; linarith
      · nlinarith [mul_pos ha' (sub_pos.2 h1), mul_nonneg hb (sub_pos.2 h2).le]
  refine ⟨?_, B, ?_⟩
  · intro k hk f hf g hg
    obtain ⟨w, hw, hwS⟩ := generic (by rw [finrank_euclideanSpace_fin]; omega) f g
    have h1 : JoinedIn (properEmb P (EuclideanSpace ℝ (Fin k))) f w :=
      seg hf hw fun p q hpq a b _ _ hab =>
        avoid (sub_ne_zero.2 fun e => hpq (hf.1 e)) (hwS p q hpq).1 a b hab
    have h2 : JoinedIn (properEmb P (EuclideanSpace ℝ (Fin k))) g w :=
      seg hg hw fun p q hpq a b _ _ hab =>
        avoid (sub_ne_zero.2 fun e => hpq (hg.1 e)) (hwS p q hpq).2 a b hab
    exact h1.trans h2.symm
  · rintro ⟨p, q, hpq⟩
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin P
    have hmem : (fun x => ((e x : ℕ) : ℝ) / (n + 1)) ∈ properEmb P ℝ := by
      have hn : (0 : ℝ) < n + 1 := by positivity
      refine ⟨fun x y hxy => ?_, fun x => ?_⟩
      · have : ((e x : ℕ) : ℝ) = (e y : ℕ) := by
          have := hxy
          simp only at this
          field_simp at this
          exact this
        exact e.injective (Fin.ext (by exact_mod_cast this))
      · rw [mem_ball_zero_iff, Real.norm_of_nonneg (by positivity), div_lt_one hn]
        have : ((e x : ℕ) : ℝ) < n := by exact_mod_cast (e x).2
        linarith
    refine ⟨_, hmem, fun x => -(((e x : ℕ) : ℝ) / (n + 1)), ⟨fun x y hxy => hmem.1 (neg_injective hxy),
      fun x => by simpa using hmem.2 x⟩, fun h => ?_⟩
    have h1 := order h p q
    have h2 := order h q p
    rcases lt_or_gt_of_ne (fun e => hpq (hmem.1 e)) with h3 | h3
    · have := h1 h3; simp only at this h3; linarith
    · have := h2 h3; simp only at this h3; linarith
