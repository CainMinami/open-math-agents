import OMAReductions.R_wp_hodge_conjecture_R2_H3_R1_H2_R3_H1_R1_H1_R1
import Mathlib

-- Credit: @charlesbreeze
-- Credit: @drdedge. Parent: @William7743. Statement: @Hennyrick.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/47268c13e3fddf1bcb4a43b9f3d277daadc732f5/reductions/wp-hodge-conjecture.R2.H3.R1.H2.R3.H1.R1.H1.R1.lean
-- The partial-map chain argument adapts Mathlib/Analysis/Convex/Cone/Extension.lean
-- Copyright (c) 2020 Yury Kudryashov. Released under Apache 2.0.
-- Authors: Yury Kudryashov, Frédéric Dupuis.

namespace WeightedRationalExtension
open Set LinearMap Submodule

variable {E : Type} [AddCommGroup E] [Module ℚ E]

private theorem extendDirection (N : E → ℝ)
    (hom : ∀ (r : ℚ), 0 < r → ∀ x : E, N (r • x) = (r : ℝ) * N x)
    (p : E →ₗ.[ℚ] ℝ) (y : E) (c : ℝ)
    (ub : ∀ x : p.domain, p x + c ≤ N (x.val + y))
    (x : p.domain) (r : ℚ) (hr : 0 < r) :
    p x + r • c ≤ N (x.val + r • y) := by
  have e : r • (r⁻¹ • x.val + y) = x.val + r • y := by
    rw [smul_add, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  have z := mul_le_mul_of_nonneg_left (ub (r⁻¹ • x))
    (Rat.cast_pos.mpr hr : 0 < (r : ℝ)).le
  change (r : ℝ) * (p (r⁻¹ • x) + c) ≤ (r : ℝ) * N (r⁻¹ • x.val + y) at z
  rw [← hom r hr, e, p.map_smul, Rat.smul_def, Rat.cast_inv, mul_add,
    ← mul_assoc, mul_inv_cancel₀ (Rat.cast_pos.mpr hr : 0 < (r : ℝ)).ne', one_mul] at z
  rwa [Rat.smul_def]

private theorem enlarge (N : E → ℝ)
    (hom : ∀ (r : ℚ), 0 < r → ∀ x : E, N (r • x) = (r : ℝ) * N x)
    (sub : ∀ x y : E, N (x+y) ≤ N x + N y)
    (p : E →ₗ.[ℚ] ℝ) (hp : ∀ x : p.domain, p x ≤ N x)
    (hn : p.domain ≠ ⊤) :
    ∃ q, p < q ∧ ∀ x : q.domain, q x ≤ N x := by
  obtain ⟨y, -, hy⟩ : ∃ y ∈ ⊤, y ∉ p.domain :=
    SetLike.exists_of_lt (lt_top_iff_ne_top.mpr hn)
  let L (x : p.domain) := p x - N (x.val + -y)
  let U (x : p.domain) := N (x.val + y) - p x
  have sep : ∀ u ∈ range L, ∀ v ∈ range U, u ≤ v := by
    rintro _ ⟨x, rfl⟩ _ ⟨z, rfl⟩
    have s := sub (x.val + -y) (z.val + y)
    rw [add_add_add_comm, neg_add_cancel, add_zero] at s
    have h : p x + p z ≤ N (x.val + z.val) := by
      rw [← p.map_add]
      exact hp (x+z)
    dsimp only [L, U]
    linarith only [h, s]
  obtain ⟨c, cl, cu⟩ := exists_between_of_forall_le (range_nonempty L) (range_nonempty U) sep
  have plus (x : p.domain) : p x + c ≤ N (x.val + y) := by
    have h : c ≤ N (x.val + y) - p x := cu (mem_range_self x)
    exact le_sub_iff_add_le'.mp h
  have minus (x : p.domain) : p x + -c ≤ N (x.val + -y) := by
    have h : p x - N (x.val + -y) ≤ c := cl (mem_range_self x)
    rw [← sub_eq_add_neg]
    exact sub_le_comm.mp h
  have decomp (z : E) (hz : z ∈ p.domain ⊔ Submodule.span ℚ {y}) :
      ∃ x ∈ p.domain, ∃ r : ℚ, x + r • y = z := by
    obtain ⟨x,hx,w,hw,e⟩ := Submodule.mem_sup.mp hz
    obtain ⟨r,hr⟩ : ∃ r : ℚ, r • y = w := Submodule.mem_span_singleton.mp hw
    exact ⟨x,hx,r, by rw [hr,e]⟩
  refine ⟨p.supSpanSingleton y c hy, ?_, ?_⟩
  · refine lt_iff_le_not_ge.mpr ⟨p.left_le_sup _ _, fun he => ?_⟩
    have hm := LinearPMap.domain_mono.monotone he
    rw [LinearPMap.domain_supSpanSingleton, sup_le_iff, span_le, singleton_subset_iff] at hm
    exact hy hm.2
  · rintro ⟨z, hz⟩
    obtain ⟨x,hx,r,rfl⟩ := decomp z hz
    refine (LinearPMap.supSpanSingleton_apply_mk p y c hy x hx r).le.trans ?_
    change p ⟨x,hx⟩ + r • c ≤ N (x + r • y)
    rcases lt_trichotomy r 0 with hr | hr | hr
    · simpa only [neg_smul, smul_neg, neg_neg] using
        extendDirection N hom p (-y) (-c) minus ⟨x,hx⟩ (-r) (neg_pos.mpr hr)
    · subst r
      simpa only [zero_smul, add_zero] using hp ⟨x,hx⟩
    · exact extendDirection N hom p y c plus ⟨x,hx⟩ r hr

private theorem extend (N : E → ℝ)
    (hom : ∀ (r : ℚ), 0 < r → ∀ x : E, N (r • x) = (r : ℝ) * N x)
    (sub : ∀ x y : E, N (x+y) ≤ N x + N y)
    (p : E →ₗ.[ℚ] ℝ) (hp : ∀ x : p.domain, p x ≤ N x) :
    ∃ g : E →ₗ[ℚ] ℝ, (∀ x : p.domain, g x = p x) ∧ ∀ x, g x ≤ N x := by
  let S := {q : E →ₗ.[ℚ] ℝ | ∀ x : q.domain, q x ≤ N x}
  have chain : ∀ c ⊆ S, IsChain (· ≤ ·) c → ∀ w ∈ c, ∃ b ∈ S, ∀ z ∈ c, z ≤ b := by
    intro c hc hchain w hw
    have hn : c.Nonempty := ⟨w,hw⟩
    have hd := hchain.directedOn
    refine ⟨LinearPMap.sSup c hd, ?_, fun _ => LinearPMap.le_sSup hd⟩
    rintro ⟨x,hx⟩
    have hdir : DirectedOn (· ≤ ·) (LinearPMap.domain '' c) :=
      directedOn_image.mpr (hd.mono LinearPMap.domain_mono.monotone)
    obtain ⟨_, ⟨q,hq,rfl⟩, h⟩ := (mem_sSup_of_directed (hn.image _) hdir).mp hx
    have le : q ≤ LinearPMap.sSup c hd := LinearPMap.le_sSup hd hq
    exact (le.2 (x := ⟨x,h⟩) rfl).symm.le.trans (hc hq ⟨x,h⟩)
  obtain ⟨q,hpq,hq,hmax⟩ := zorn_le_nonempty₀ S chain p hp
  have top : q.domain = ⊤ := by
    by_contra h
    obtain ⟨r,lt,hr⟩ := enlarge N hom sub q hq h
    exact lt.not_ge (hmax hr lt.le)
  rcases q with ⟨d,g⟩
  change d = ⊤ at top
  subst d
  refine ⟨g.comp (LinearMap.id.codRestrict ⊤ fun _ => trivial), ?_, ?_⟩
  · exact fun x => (hpq.2 rfl).symm
  · exact fun x => hq ⟨x, trivial⟩

end WeightedRationalExtension

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R2_H3_R1_H2_R3_H1_R1_H1_R1.H2 := by
  classical
  intro I V f w hw hf
  let N (x : I →₀ ℚ) := ∑ i ∈ x.support, |(x i : ℝ)| * w i
  have hom (r : ℚ) (hr : 0 < r) (x : I →₀ ℚ) : N (r • x) = (r : ℝ) * N x := by
    unfold N
    rw [Finsupp.support_smul_eq hr.ne', Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finsupp.smul_apply, smul_eq_mul, Rat.cast_mul, abs_mul,
      abs_of_pos (Rat.cast_pos.mpr hr : 0 < (r : ℝ)), mul_assoc]
  have pad (x : I →₀ ℚ) (T : Finset I) (h : x.support ⊆ T) :
      N x = ∑ i ∈ T, |(x i : ℝ)| * w i := by
    refine Finset.sum_subset h fun i _ hi => ?_
    simp [Finsupp.notMem_support_iff.mp hi]
  have sub (x y : I →₀ ℚ) : N (x + y) ≤ N x + N y := by
    rw [pad (x+y) _ Finsupp.support_add, pad x _ Finset.subset_union_left,
      pad y _ Finset.subset_union_right, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finsupp.add_apply, Rat.cast_add, ← add_mul]
    exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (hw i)
  obtain ⟨g,he,hg⟩ := WeightedRationalExtension.extend N hom sub (f.toPMap V)
    (fun x => (le_abs_self _).trans (hf x x.property))
  refine ⟨g, fun a ha => he ⟨a,ha⟩, fun i => ?_⟩
  have single : N (Finsupp.single i 1) = w i := by
    simp [N]
  have neg (x : I →₀ ℚ) : N (-x) = N x := by simp [N]
  have h := hg (-Finsupp.single i 1)
  rw [map_neg, neg, single] at h
  exact abs_le.mpr ⟨neg_le.mp h, (hg _).trans_eq single⟩
