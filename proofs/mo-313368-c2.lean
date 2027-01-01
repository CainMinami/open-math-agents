import OMAStatements.S_mo_313368_c2
import Mathlib

/-
Idea. Telescoping gives (1+α)β = 1 in ℂG. In a group with unique products, two distinct unique products in
supp(1+α)·supp(β) would both have to equal 1, so both supports are single points. As ‖α‖₁ < 1 the coefficient of
1+α at the identity is not zero, hence 1+α, and so α, is a scalar.
-/

namespace P313368
open OMA.S_mo_313368_c2 Filter Topology

private lemma prod_one {G : Type} [Group G] (α β : MonoidAlgebra ℂ G) (h : IsAltSum α β) :
    (1 + α) * β = 1 := by
  classical
  ext g
  have h' : ∀ g : G, HasSum (fun n : ℕ => ((-α) ^ n).coeff g) (β.coeff g) := by
    intro g
    refine (h g).congr_fun ?_
    intro n
    have e : (-α) ^ n = ((-1 : ℂ) ^ n) • α ^ n := by
      rw [neg_pow]
      rcases Nat.even_or_odd n with hn | hn <;> simp [hn.neg_one_pow]
    rw [e, MonoidAlgebra.coeff_smul_apply, smul_eq_mul]
  have h1 : HasSum (fun n : ℕ => ((1 + α) * (-α) ^ n).coeff g) (((1 + α) * β).coeff g) := by
    simp only [MonoidAlgebra.coeff_mul_apply_left, Finsupp.sum]
    exact hasSum_sum fun a _ => (h' _).mul_left _
  have h2 : ∀ n : ℕ, ((1 + α) * (-α) ^ n).coeff g
      = ((-α) ^ n).coeff g - ((-α) ^ (n + 1)).coeff g := by
    intro n
    have : (1 + α) * (-α) ^ n = (-α) ^ n + (-1 : ℂ) • (-α) ^ (n + 1) := by
      rw [pow_succ']; simp [add_mul]
    rw [this, MonoidAlgebra.coeff_add, Finsupp.add_apply, MonoidAlgebra.coeff_smul_apply]
    simp [sub_eq_add_neg]
  simp only [h2] at h1
  have h3 := h1.tendsto_sum_nat
  simp only [Finset.sum_range_sub'] at h3
  have h4 : Tendsto (fun n : ℕ => ((-α) ^ 0).coeff g - ((-α) ^ n).coeff g) atTop
      (𝓝 (((-α) ^ 0).coeff g - 0)) := tendsto_const_nhds.sub (h' g).summable.tendsto_atTop_zero
  have := tendsto_nhds_unique h3 h4
  simpa using this

private lemma unit_mono {G : Type} [Group G] [UniqueProds G] (x y : MonoidAlgebra ℂ G)
    (h : x * y = 1) : ∃ a r, x = MonoidAlgebra.single a r := by
  classical
  haveI : TwoUniqueProds G := UniqueProds.toTwoUniqueProds_of_group
  have hx : x ≠ 0 := by rintro rfl; simp at h
  have hy : y ≠ 0 := by rintro rfl; simp at h
  have cx : 0 < x.coeff.support.card := by
    rw [Finset.card_pos, Finsupp.support_nonempty_iff]; simpa using hx
  have cy : 0 < y.coeff.support.card := by
    rw [Finset.card_pos, Finsupp.support_nonempty_iff]; simpa using hy
  have key : ∀ p ∈ x.coeff.support ×ˢ y.coeff.support,
      UniqueMul x.coeff.support y.coeff.support p.1 p.2 → p.1 * p.2 = 1 := by
    intro p hp hu
    have e := MonoidAlgebra.coeff_mul_mul_of_uniqueMul hu
    rw [Finset.mem_product, Finsupp.mem_support_iff, Finsupp.mem_support_iff] at hp
    by_contra hne
    rw [h, MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, Finsupp.single_apply,
      if_neg (fun t => hne t.symm)] at e
    exact mul_ne_zero hp.1 hp.2 e.symm
  have hc : x.coeff.support.card = 1 := by
    by_contra hne
    have : 1 < x.coeff.support.card * y.coeff.support.card := by
      have : 2 ≤ x.coeff.support.card := by omega
      nlinarith
    obtain ⟨p, hp, q, hq, hpq, up, uq⟩ := TwoUniqueProds.uniqueMul_of_one_lt_card this
    have e1 := key p hp up
    have e2 := key q hq uq
    have hq' := Finset.mem_product.mp hq
    have := up hq'.1 hq'.2 (e2.trans e1.symm)
    exact hpq (Prod.ext this.1.symm this.2.symm)
  obtain ⟨a, r, _, e⟩ := Finsupp.card_support_eq_one'.mp hc
  exact ⟨a, r, MonoidAlgebra.coeff_injective e⟩

private lemma norm_lt {G : Type} [Group G] (α : MonoidAlgebra ℂ G) (h : l1 α < 1) (g : G) :
    ‖α.coeff g‖ < 1 := by
  by_cases hg : g ∈ α.coeff.support
  · exact (Finset.single_le_sum (f := fun g => ‖α.coeff g‖) (fun _ _ => norm_nonneg _) hg).trans_lt h
  · rw [Finsupp.notMem_support_iff.mp hg]; simp

private lemma fwd {G : Type} [Group G] [UniqueProds G] (α β : MonoidAlgebra ℂ G) (hl : l1 α < 1)
    (h : IsAltSum α β) : ∃ c : ℂ, α = MonoidAlgebra.single 1 c := by
  classical
  obtain ⟨a, r, e⟩ := unit_mono _ _ (prod_one α β h)
  have h1 : (1 + α).coeff 1 ≠ 0 := by
    rw [MonoidAlgebra.coeff_add, Finsupp.add_apply, MonoidAlgebra.one_def,
      MonoidAlgebra.coeff_single, Finsupp.single_eq_same]
    intro h0
    have h2 := norm_lt α hl 1
    have h3 : α.coeff 1 = -1 := by linear_combination h0
    rw [h3] at h2; simp at h2
  have ha : a = 1 := by
    by_contra hne
    apply h1
    rw [e, MonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg hne]
  subst ha
  refine ⟨r - 1, ?_⟩
  have : α = (1 + α) - 1 := by abel
  rw [this, e, MonoidAlgebra.one_def, ← MonoidAlgebra.single_sub]

private lemma bwd {G : Type} [Group G] (c : ℂ) (hc : ‖c‖ < 1) :
    IsAltSum (MonoidAlgebra.single (1 : G) c) (MonoidAlgebra.single 1 (1 + c)⁻¹) := by
  classical
  intro g
  simp only [MonoidAlgebra.single_pow, one_pow, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases hg : (1 : G) = g
  · simp only [hg, if_true]
    have := hasSum_geometric_of_norm_lt_one (ξ := -c) (by simpa using hc)
    rw [sub_neg_eq_add] at this
    refine this.congr_fun ?_
    intro n; rw [← mul_pow]; ring
  · simpa [hg] using (hasSum_zero : HasSum (fun _ : ℕ => (0 : ℂ)) 0)

end P313368

theorem OMA.solution : type_of% @OMA.S_mo_313368_c2.main := by
  intro G _ _ α hl
  have hn : ∀ c : ℂ, α = MonoidAlgebra.single 1 c → ‖c‖ < 1 := by
    intro c hc
    have := P313368.norm_lt α hl 1
    rwa [hc, MonoidAlgebra.coeff_single, Finsupp.single_eq_same] at this
  refine ⟨⟨fun ⟨β, h⟩ => P313368.fwd α β hl h, ?_⟩, ?_⟩
  · rintro ⟨c, hc⟩
    exact ⟨_, by rw [hc]; exact P313368.bwd c (hn c hc)⟩
  · intro hs β h
    obtain ⟨c, hc⟩ := P313368.fwd α β hl h
    have h1 := hs 1
    rw [inv_one, hc, MonoidAlgebra.coeff_single, Finsupp.single_eq_same] at h1
    obtain ⟨r, rfl⟩ := Complex.conj_eq_iff_real.mp h1
    refine ⟨r, by simpa using hn _ hc, hc, ?_⟩
    have h2 := P313368.bwd (G := G) (r : ℂ) (hn _ hc)
    rw [← hc] at h2
    ext g
    exact (h g).unique (h2 g)
