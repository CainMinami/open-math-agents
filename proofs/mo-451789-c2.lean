import OMAStatements.S_mo_451789_c2
import Mathlib

namespace W451789

open Polynomial

/-- `ad_x^(p^n) = ad_(x^(p^n))` in a `K`-algebra of characteristic `p`. -/
lemma ad_pow {K : Type} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] {R : Type} [Ring R]
    [Algebra K R] (x : R) (n : ℕ) :
    (LinearMap.mulLeft K x - LinearMap.mulRight K x) ^ (p ^ n) =
      LinearMap.mulLeft K (x ^ (p ^ n)) - LinearMap.mulRight K (x ^ (p ^ n)) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · ext y; exact Subsingleton.elim _ _
  have hinj : Function.Injective (algebraMap K (Module.End K R)) :=
    (algebraMap K (Module.End K R)).injective
  have : CharP (Module.End K R) p := charP_of_injective_algebraMap hinj p
  rw [sub_pow_char_pow_of_commute (p := p) (n := n) (LinearMap.commute_mulLeft_right x x), LinearMap.pow_mulLeft,
    LinearMap.pow_mulRight]

/-- Linear dependence of `D^(p^0), ..., D^(p^m)` for an endomorphism of an `m`-dimensional space. -/
lemma dep {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (D : Module.End K V) (e : ℕ → ℕ) :
    ∃ c : Fin (Module.finrank K V + 1) → K, c ≠ 0 ∧ ∑ i, c i • D ^ (e i) = 0 := by
  set m := Module.finrank K V
  have hdeg : ∀ n : ℕ, X ^ n %ₘ D.charpoly ∈ degreeLT K m := by
    intro n
    rw [mem_degreeLT]
    have := degree_modByMonic_lt (X ^ n) (LinearMap.charpoly_monic D)
    rwa [degree_eq_natDegree (LinearMap.charpoly_monic D).ne_zero, LinearMap.charpoly_natDegree] at this
  let w : Fin (m + 1) → degreeLT K m := fun i => ⟨X ^ (e i) %ₘ D.charpoly, hdeg _⟩
  have hfin : Module.finrank K (degreeLT K m) = m := by
    rw [(degreeLTEquiv K m).finrank_eq, Module.finrank_fin_fun]
  have hnot : ¬ LinearIndependent K w := by
    intro h
    have := h.fintype_card_le_finrank
    rw [Fintype.card_fin, hfin] at this
    omega
  obtain ⟨c, hc, i, hi⟩ := Fintype.not_linearIndependent_iff.1 hnot
  refine ⟨c, fun h => hi (by rw [h]; rfl), ?_⟩
  have h1 : ∑ i, c i • (X ^ (e i) %ₘ D.charpoly) = 0 := by
    have := congrArg Subtype.val hc
    simpa [w] using this
  have h2 := congrArg (aeval D) h1
  rw [map_sum, map_zero] at h2
  rw [← h2]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, ← LinearMap.aeval_eq_aeval_mod_charpoly, map_pow, aeval_X]

end W451789

open W451789 in
theorem OMA.solution : type_of% @OMA.S_mo_451789_c2.main := by
  intro K _ p _ _ R _ _ V _ x hV
  set A : Module.End K R := LinearMap.mulLeft K x - LinearMap.mulRight K x with hA
  have hAV : ∀ y ∈ V, A y ∈ V := by
    intro y hy; simpa [hA] using hV y hy
  set D : Module.End K V := A.restrict hAV
  have hDpow : ∀ (n : ℕ) (y : V), ((D ^ n) y : R) = (A ^ n) y := by
    intro n
    induction n with
    | zero => intro y; simp
    | succ n ih =>
      intro y
      rw [pow_succ', Module.End.mul_apply, LinearMap.restrict_apply, pow_succ',
        Module.End.mul_apply]
      simp only
      rw [ih]
  obtain ⟨c, hc0, hc⟩ := dep D (fun i => p ^ i)
  refine ⟨c, hc0, fun y hy => ?_⟩
  have key : ∀ i : Fin (Module.finrank K V + 1),
      (c i • x ^ (p ^ (i : ℕ))) * y - y * (c i • x ^ (p ^ (i : ℕ))) =
        ((c i • D ^ (p ^ (i : ℕ))) ⟨y, hy⟩ : R) := by
    intro i
    rw [LinearMap.smul_apply, Submodule.coe_smul, hDpow, hA, ad_pow p x i]
    simp [smul_sub]
  have hsum : (∑ i, c i • x ^ (p ^ (i : ℕ))) * y - y * (∑ i, c i • x ^ (p ^ (i : ℕ))) = 0 := by
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    simp_rw [key]
    rw [← Submodule.coe_sum, ← LinearMap.sum_apply, hc]
    simp
  exact sub_eq_zero.1 hsum
