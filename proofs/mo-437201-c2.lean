import OMAStatements.S_mo_437201_c2
import Mathlib.Tactic

/-! Pick `t ∈ K` so that `ℓ(z) = ∑ zⱼ tʲ` separates the points of `S` (possible since `K` is infinite).
With `z = y - g(x)`, take `F₀ = ∏_{s∈S} (ℓ(z) - ℓ(s))` and, for `i ≠ 0`, `Fᵢ = zᵢ - qᵢ(ℓ(z))`,
where `qᵢ` is the Lagrange interpolant with `qᵢ(ℓ(s)) = sᵢ`. -/

open MvPolynomial

namespace OMA.Sol437201

variable {K : Type} [Field K]

noncomputable def lin {m : ℕ} (t : K) (z : Fin m → K) : K := ∑ j, z j * t ^ (j : ℕ)

noncomputable def dpoly {m : ℕ} (s s' : Fin m → K) : Polynomial K :=
  ∑ j, Polynomial.C (s j - s' j) * Polynomial.X ^ (j : ℕ)

lemma dpoly_eval {m : ℕ} (s s' : Fin m → K) (t : K) :
    (dpoly s s').eval t = lin t s - lin t s' := by
  simp [dpoly, lin, Polynomial.eval_finsetSum, ← Finset.sum_sub_distrib, sub_mul]

lemma dpoly_ne_zero {m : ℕ} {s s' : Fin m → K} (h : s ≠ s') : dpoly s s' ≠ 0 := by
  obtain ⟨j0, hj0⟩ : ∃ j, s j ≠ s' j := by
    by_contra hc; push Not at hc; exact h (funext hc)
  intro h0
  have hc := congrArg (fun p => Polynomial.coeff p (j0 : ℕ)) h0
  simp only [dpoly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_zero] at hc
  rw [Finset.sum_eq_single j0] at hc
  · simp at hc; exact hj0 (sub_eq_zero.mp hc)
  · intro b _ hb; rw [if_neg]; intro hv; exact hb (Fin.ext hv).symm
  · simp

lemma exists_sep [Infinite K] {m : ℕ} (S : Finset (Fin m → K)) :
    ∃ t : K, Set.InjOn (lin t) (S : Set (Fin m → K)) := by
  classical
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset
    (((S ×ˢ S).filter (fun p => p.1 ≠ p.2)).biUnion (fun p => (dpoly p.1 p.2).roots.toFinset))
  refine ⟨t, fun s hs s' hs' he => ?_⟩
  by_contra hne
  apply ht
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_product, Multiset.mem_toFinset]
  refine ⟨(s, s'), ⟨⟨hs, hs'⟩, hne⟩, ?_⟩
  rw [Polynomial.mem_roots (dpoly_ne_zero hne), Polynomial.IsRoot, dpoly_eval, he, sub_self]

end OMA.Sol437201

open OMA.Sol437201 in
theorem OMA.solution : type_of% @OMA.S_mo_437201_c2.main := by
  classical
  intro K _ _ d m hm g S
  obtain ⟨t, ht⟩ := exists_sep (K := K) S
  let Z : Fin m → MvPolynomial (Fin d ⊕ Fin m) K := fun i => X (Sum.inr i) - rename Sum.inl (g i)
  let L : MvPolynomial (Fin d ⊕ Fin m) K := ∑ j, Z j * C (t ^ (j : ℕ))
  let q : Fin m → Polynomial K := fun i => Lagrange.interpolate S (lin t) (fun s => s i)
  let i0 : Fin m := ⟨0, hm⟩
  refine ⟨fun i => if i = i0 then ∏ s ∈ S, (L - C (lin t s)) else Z i - Polynomial.aeval L (q i), ?_⟩
  intro x y
  set z : Fin m → K := fun i => y i - eval x (g i) with hz
  have hZ : ∀ i, eval (Sum.elim x y) (Z i) = z i := by
    intro i; simp [Z, z, eval_rename]
  have hL : eval (Sum.elim x y) L = lin t z := by
    simp [L, lin, hZ]
  have hA : ∀ p : Polynomial K, eval (Sum.elim x y) (Polynomial.aeval L p) = p.eval (lin t z) := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, hp, hq, Polynomial.eval_add]
    | monomial n a => simp [Polynomial.aeval_monomial, hL, MvPolynomial.algebraMap_eq]
  simp only []
  constructor
  · intro h
    have h0 := h i0
    rw [if_pos rfl, eval_prod, Finset.prod_eq_zero_iff] at h0
    obtain ⟨s, hs, hs0⟩ := h0
    rw [map_sub, eval_C, hL, sub_eq_zero] at hs0
    have hcoord : ∀ i, i ≠ i0 → z i = s i := by
      intro i hi
      have := h i
      rw [if_neg hi, map_sub, hZ, hA, sub_eq_zero, hs0] at this
      rw [this]
      exact Lagrange.eval_interpolate_at_node _ ht hs
    have hzs : z = s := by
      funext i
      by_cases hi : i = i0
      · subst hi
        have hd : lin t z - lin t s = (z i0 - s i0) := by
          unfold lin
          rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i0]
          · simp [i0]
          · intro b _ hb; rw [hcoord b hb]; ring
          · simp
        have : z i0 - s i0 = 0 := by rw [← hd, hs0, sub_self]
        exact sub_eq_zero.mp this
      · exact hcoord i hi
    rw [← hzs] at hs; exact hs
  · intro hs i
    by_cases hi : i = i0
    · rw [if_pos hi, eval_prod, Finset.prod_eq_zero_iff]
      exact ⟨z, hs, by rw [map_sub, eval_C, hL, sub_self]⟩
    · rw [if_neg hi, map_sub, hZ, hA]
      rw [Lagrange.eval_interpolate_at_node _ ht hs, sub_self]
