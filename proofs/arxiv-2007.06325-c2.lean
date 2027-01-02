import OMAStatements.S_arxiv_2007_06325_c2
import Mathlib

namespace GW2007

open OMA.S_arxiv_2007_06325_c2

variable {d : ℕ}

/-- the functional `x ↦ a · x` -/
noncomputable def dotL (a : Fin d → ℝ) : (Fin d → ℝ) →ₗ[ℝ] ℝ where
  toFun x := a ⬝ᵥ x
  map_add' x y := dotProduct_add _ _ _
  map_smul' r x := by simp [dotProduct_smul]

theorem poly_convex (A : ℕ → Fin d → ℝ) (n : ℕ) (t : ℝ) : Convex ℝ (Poly A n t) := by
  have : Poly A n t = ⋂ i : ℕ, ⋂ _ : i < n, {x | dotL (A i) x ≤ t} := by
    ext x; simp only [Set.mem_iInter]; rfl
  rw [this]
  exact convex_iInter fun i => convex_iInter fun _ => convex_halfSpace_le (dotL (A i)).isLinear t

/-- Cutting lemma: if the closed convex set `K` contains all points of `S` below level 1, and on every
segment from a point below to a point of level at least 1 it contains some point of level at least 1,
then it contains the part of `conv S` below level 1. -/
theorem cutting (a : (Fin d → ℝ) →ₗ[ℝ] ℝ) (S K : Set (Fin d → ℝ)) (hKc : IsClosed K)
    (hK : Convex ℝ K) (hL : ∀ u ∈ S, a u < 1 → u ∈ K)
    (hX : ∀ u ∈ S, ∀ w ∈ S, a u < 1 → 1 ≤ a w → ∃ x ∈ segment ℝ u w, 1 ≤ a x ∧ x ∈ K)
    (hne : ∃ u ∈ S, a u < 1) :
    ∀ y ∈ convexHull ℝ S, a y ≤ 1 → y ∈ K := by
  intro y hy hay
  by_contra hyK
  obtain ⟨f, γ, hfK, hfy⟩ := geometric_hahn_banach_closed_point hK hKc hyK
  have hslope : ∀ u ∈ S, ∀ w ∈ S, a u < 1 → 1 ≤ a w →
      (f w - γ) * (1 - a u) ≤ (γ - f u) * (a w - 1) := by
    intro u hu w hw hau haw
    obtain ⟨x, ⟨s, t, hs, ht, hst, rfl⟩, hx1, hxK⟩ := hX u hu w hw hau haw
    have h1 := hfK _ hxK
    have h2 := hfK _ (hL u hu hau)
    simp only [map_add, map_smul, smul_eq_mul] at h1 hx1
    obtain rfl : s = 1 - t := by linarith
    have ht0 : 0 < t := by
      rcases ht.eq_or_lt with h | h
      · rw [← h] at hx1; linarith
      · exact h
    -- t (a w - 1) ≥ (1 - t) (1 - a u), t (f w - γ) ≤ (1 - t) (γ - f u)
    have h3 : t * (f w - γ) ≤ (1 - t) * (γ - f u) := by nlinarith
    have h4 : (1 - t) * (1 - a u) ≤ t * (a w - 1) := by nlinarith
    have h5 : t * ((f w - γ) * (1 - a u)) ≤ t * ((γ - f u) * (a w - 1)) := by
      have h6 := mul_le_mul_of_nonneg_right h3 (by linarith : (0 : ℝ) ≤ 1 - a u)
      have h7 := mul_le_mul_of_nonneg_left h4 (by linarith : (0 : ℝ) ≤ γ - f u)
      nlinarith
    exact le_of_mul_le_mul_left h5 ht0
  obtain ⟨u₀, hu₀, hau₀⟩ := hne
  -- a common slope
  obtain ⟨τ, hτ0, hτ1, hτ2⟩ : ∃ τ : ℝ, 0 ≤ τ ∧ (∀ u ∈ S, a u < 1 → τ * (1 - a u) ≤ γ - f u) ∧
      (∀ w ∈ S, 1 < a w → f w - γ ≤ τ * (a w - 1)) := by
    obtain ⟨τ, h1, h2⟩ := exists_between_of_forall_le
      (s := insert (0 : ℝ) {r | ∃ w ∈ S, 1 < a w ∧ r = (f w - γ) / (a w - 1)})
      (t := {r | ∃ u ∈ S, a u < 1 ∧ r = (γ - f u) / (1 - a u)})
      ⟨0, Set.mem_insert _ _⟩ ⟨_, u₀, hu₀, hau₀, rfl⟩ (by
        rintro r (rfl | ⟨w, hw, haw, rfl⟩) q ⟨u, hu, hau, rfl⟩
        · have := hfK _ (hL u hu hau)
          exact div_nonneg (by linarith) (by linarith)
        · rw [div_le_div_iff₀ (by linarith) (by linarith)]
          exact hslope u hu w hw hau haw.le)
    refine ⟨τ, h1 (Set.mem_insert _ _), fun u hu hau => ?_, fun w hw haw => ?_⟩
    · have := h2 ⟨u, hu, hau, rfl⟩
      rwa [le_div_iff₀ (by linarith)] at this
    · have := h1 (Set.mem_insert_of_mem _ ⟨w, hw, haw, rfl⟩)
      rwa [div_le_iff₀ (by linarith)] at this
  have hall : S ⊆ {v | (f.toLinearMap - τ • a) v ≤ γ - τ} := by
    intro v hv
    simp only [Set.mem_setOf_eq, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      ContinuousLinearMap.coe_coe]
    rcases lt_trichotomy (a v) 1 with h | h | h
    · have := hτ1 v hv h; linarith
    · have := hslope u₀ hu₀ v hv hau₀ h.ge
      rw [h] at this ⊢
      have h3 : f v - γ ≤ 0 := by
        by_contra h4
        have := mul_pos (not_le.1 h4) (by linarith : (0 : ℝ) < 1 - a u₀)
        linarith
      linarith
    · have := hτ2 v hv h; linarith
  have := convexHull_min hall (convex_halfSpace_le (LinearMap.isLinear _) _) hy
  simp only [Set.mem_setOf_eq, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      ContinuousLinearMap.coe_coe] at this
  nlinarith

theorem step_correct (A : ℕ → Fin d → ℝ) (ε : ℝ) (hε : 0 ≤ ε) (n : ℕ) (V V' : Set (Node d))
    (hf : V.Finite) (hV : Correct A ε n V) (hs : Step A ε n V V') (hR : SkipsHarmless A ε n V V') :
    V'.Finite ∧ Correct A ε (n + 1) V' := by
  obtain ⟨Vm, V0, Vp, c, hun, -, -, -, hne, hm, hp, h0, hc, hV'⟩ := hs
  have hmV : Vm ⊆ V := hun ▸ fun v hv => Or.inl (Or.inl hv)
  have h0V : V0 ⊆ V := hun ▸ fun v hv => Or.inl (Or.inr hv)
  have hpV : Vp ⊆ V := hun ▸ fun v hv => Or.inr hv
  have hfin : V'.Finite := by
    rw [hV']
    refine ((hf.subset hmV).union (((hf.subset h0V).image fun v => (v.1, insert n v.2)).subset ?_)).union
      ((Set.Finite.image2 (fun u w : Node d => (c u w, insert n (u.2 ∩ w.2))) (hf.subset hmV)
        (hf.subset hpV)).subset ?_)
    · rintro v ⟨w, hw, rfl⟩; exact ⟨w, hw, rfl⟩
    · rintro v ⟨u, hu, w, hw, -, rfl⟩; exact ⟨u, hu, w, hw, rfl⟩
  have hmK : ∀ v ∈ Vm, v.1 ∈ convexHull ℝ (Prod.fst '' V') := fun v hv =>
    subset_convexHull ℝ _ ⟨v, by rw [hV']; exact Or.inl (Or.inl hv), rfl⟩
  have h0K : ∀ v ∈ V0, v.1 ∈ convexHull ℝ (Prod.fst '' V') := fun v hv =>
    subset_convexHull ℝ _ ⟨(v.1, insert n v.2), by rw [hV']; exact Or.inl (Or.inr ⟨v, hv, rfl⟩), rfl⟩
  have hsplit : ∀ v ∈ V, v ∈ Vm ∨ v ∈ V0 ∨ v ∈ Vp := by
    intro v hv; rw [← hun] at hv
    rcases hv with (h | h) | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  refine ⟨hfin, ?_, ?_⟩
  · intro y hy
    have hyn : y ∈ Poly A n 1 := fun i hi => hy i (Nat.lt_succ_of_lt hi)
    have hay : dotL (A n) y ≤ 1 := hy n (Nat.lt_succ_self n)
    by_cases hlow : ∃ u ∈ Prod.fst '' V, dotL (A n) u < 1
    · refine cutting (dotL (A n)) (Prod.fst '' V) _ ((hfin.image _).isClosed_convexHull ℝ)
        (convex_convexHull ℝ _) ?_ ?_ hlow y (hV.1 hyn) hay
      · rintro _ ⟨u, hu, rfl⟩ hau
        have hau' : A n ⬝ᵥ u.1 < 1 := hau
        rcases hsplit u hu with h | h | h
        · exact hmK u h
        · exact h0K u h
        · have := hp u h; linarith
      · rintro _ ⟨u, hu, rfl⟩ _ ⟨w, hw, rfl⟩ hau haw
        have hau' : A n ⬝ᵥ u.1 < 1 := hau
        have haw' : 1 ≤ A n ⬝ᵥ w.1 := haw
        have hum : u ∈ Vm := by
          rcases hsplit u hu with h | h | h
          · exact h
          · have := (h0 u h).1; linarith
          · have := hp u h; linarith
        rcases hsplit w hw with h | h | h
        · exact ⟨w.1, right_mem_segment ℝ _ _, haw, hmK w h⟩
        · exact ⟨w.1, right_mem_segment ℝ _ _, haw, h0K w h⟩
        · by_cases hcard : d - 1 ≤ (u.2 ∩ w.2).card
          · obtain ⟨h1, h2, -⟩ := hc u hum w h hcard
            refine ⟨c u w, h1, h2, subset_convexHull ℝ _ ⟨(c u w, insert n (u.2 ∩ w.2)), ?_, rfl⟩⟩
            rw [hV']; exact Or.inr ⟨u, hum, w, h, hcard, rfl⟩
          · exact hR u hu w hw hau' (hp w h) (not_le.1 hcard)
    · -- no node below level 1: then `y` is a convex combination of nodes of level exactly 1
      push Not at hlow
      have hlow' : ∀ v ∈ V, 1 ≤ A n ⬝ᵥ v.1 := fun v hv => hlow _ ⟨v, hv, rfl⟩
      have hyV := hV.1 hyn
      obtain ⟨ι, hι, w, z, hw0, hw1, hz, hzy⟩ := mem_convexHull_iff_exists_fintype.1 hyV
      have hsum : ∑ i, w i * (dotL (A n) (z i) - 1) ≤ 0 := by
        have : dotL (A n) y = ∑ i, w i * dotL (A n) (z i) := by
          rw [← hzy, map_sum]; simp
        simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hw1]
        linarith
      have hnn : ∀ i ∈ Finset.univ, 0 ≤ w i * (dotL (A n) (z i) - 1) := fun i _ =>
        mul_nonneg (hw0 i) (by have := hlow _ (hz i); linarith)
      have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnn).1
        (le_antisymm hsum (Finset.sum_nonneg hnn))
      have hK := convex_convexHull ℝ (Prod.fst '' V')
      obtain ⟨v₁, hv₁⟩ := hne
      let z' : ι → Fin d → ℝ := fun i => if w i = 0 then v₁.1 else z i
      have hz' : ∀ i, z' i ∈ convexHull ℝ (Prod.fst '' V') := by
        intro i
        by_cases hi : w i = 0
        · simp only [z', hi, if_true]; exact hmK _ hv₁
        · simp only [z', hi, if_false]
          have h1 : dotL (A n) (z i) = 1 := by
            have := (mul_eq_zero.1 (hzero i (Finset.mem_univ _))).resolve_left hi
            linarith
          obtain ⟨v, hv, hvz⟩ := hz i
          have h2 : A n ⬝ᵥ v.1 = 1 := by rw [hvz]; exact h1
          rw [← hvz]
          rcases hsplit v hv with h | h | h
          · exact hmK v h
          · exact h0K v h
          · have := hp v h; linarith
      have : y = ∑ i, w i • z' i := by
        rw [← hzy]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : w i = 0
        · simp [hi]
        · simp [z', hi]
      rw [this]
      exact hK.sum_mem (fun i _ => hw0 i) hw1 fun i _ => hz' i
  · refine convexHull_min ?_ (poly_convex A _ _)
    have hold : ∀ v ∈ V, v.1 ∈ Poly A n (1 + ε) := fun v hv =>
      hV.2 (subset_convexHull ℝ _ ⟨v, hv, rfl⟩)
    have hext : ∀ x : Fin d → ℝ, x ∈ Poly A n (1 + ε) → A n ⬝ᵥ x ≤ 1 + ε → x ∈ Poly A (n + 1) (1 + ε) := by
      intro x hx hx' i hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
      · exact hx i h
      · exact hx'
    rintro _ ⟨v, hv, rfl⟩
    rw [hV'] at hv
    rcases hv with (hv | ⟨w, hw, rfl⟩) | ⟨u, hu, w, hw, hcard, rfl⟩
    · exact hext _ (hold v (hmV hv)) (by have := hm v hv; linarith)
    · exact hext _ (hold w (h0V hw)) (h0 w hw).2
    · obtain ⟨h1, -, h3⟩ := hc u hu w hw hcard
      exact hext _ ((poly_convex A n (1 + ε)).segment_subset (hold u (hmV hu)) (hold w (hpV hw)) h1) h3

theorem init_correct (A : ℕ → Fin d → ℝ) (ε : ℝ) (hε : 0 ≤ ε) (V : Set (Node d)) (h : Init A ε V) :
    V.Finite ∧ Correct A ε (d + 1) V := by
  obtain ⟨u, -, hS, -, rfl⟩ := h
  have him : Prod.fst '' (Set.range fun j : Fin (d + 1) => (u j, (Finset.range (d + 1)).erase (j : ℕ)))
      = Set.range u := by rw [← Set.range_comp]; rfl
  refine ⟨Set.finite_range _, ?_, ?_⟩
  · rw [him, ← hS]; intro x hx i hi; have := hx i hi; linarith
  · rw [him, ← hS]; intro x hx i hi; have := hx i hi; linarith

theorem init_no_skip (A : ℕ → Fin d → ℝ) (ε : ℝ) (i : ℕ) (V V' : Set (Node d)) (h : Init A ε V) :
    SkipsHarmless A ε i V V' := by
  obtain ⟨u, -, -, -, rfl⟩ := h
  rintro _ ⟨j, rfl⟩ _ ⟨k, rfl⟩ - - hcard
  exfalso
  have h1 : ((Finset.range (d + 1)).erase (j : ℕ)).erase (k : ℕ) ⊆
      (Finset.range (d + 1)).erase (j : ℕ) ∩ (Finset.range (d + 1)).erase (k : ℕ) := by
    intro x hx; simp only [Finset.mem_inter, Finset.mem_erase] at hx ⊢; tauto
  have h2 := Finset.card_le_card h1
  have h3 := Finset.pred_card_le_card_erase (s := (Finset.range (d + 1)).erase (j : ℕ)) (a := (k : ℕ))
  have h4 := Finset.pred_card_le_card_erase (s := Finset.range (d + 1)) (a := (j : ℕ))
  rw [Finset.card_range] at h4
  simp only at hcard
  omega

theorem run_ge {A : ℕ → Fin d → ℝ} {ε : ℝ} {R : ℕ → Set (Node d) → Set (Node d) → Prop} {n : ℕ}
    {V : Set (Node d)} (h : Run A ε R n V) : d + 1 ≤ n := by
  induction h with
  | init => exact le_rfl
  | step _ _ _ _ _ _ ih => exact Nat.le_succ_of_le ih

end GW2007

open GW2007 OMA.S_arxiv_2007_06325_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2007_06325_c2.main := by
  intro d _ A ε hε
  constructor
  · intro V h
    generalize hn : d + 2 = n at h
    cases h with
    | init _ h => omega
    | step m W _ hW hs _ =>
      obtain rfl : m = d + 1 := by omega
      generalize hm : d + 1 = m at hW
      cases hW with
      | init _ hI =>
        obtain ⟨hf, hc⟩ := init_correct A ε hε W hI
        exact (step_correct A ε hε _ W V hf hc hs (init_no_skip A ε _ W V hI)).2
      | step m' W' _ hW' _ _ => have := run_ge hW'; omega
  · intro n V h
    have : V.Finite ∧ Correct A ε n V := by
      induction h with
      | init V h => exact init_correct A ε hε V h
      | step n V V' _ hs hR ih => exact step_correct A ε hε n V V' ih.1 ih.2 hs hR
    exact this.2
