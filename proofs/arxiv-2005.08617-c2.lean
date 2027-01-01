import OMAStatements.S_arxiv_2005_08617_c2
import Mathlib

namespace StrR
open MvPolynomial OMA.S_arxiv_2005_08617_c2

variable {K : Type} [Field K]

theorem scale {A : Type} [CommRing A] [Algebra K A] {n d : ℕ} {f : MvPolynomial (Fin n) K}
    (hf : f.IsHomogeneous d) (t : A) (c : Fin n → A) :
    aeval (fun i => t * c i) f = t ^ d * aeval c f := by
  rw [aeval_def, aeval_def, eval₂_eq', eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have h1 : ∑ i, m i = d := by
    have := hf.degree_eq_sum_deg_support hm
    rw [this]
    exact (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by simpa using hi).symm
  rw [← h1, ← Finset.prod_pow_eq_pow_sum]
  simp only [mul_pow, Finset.prod_mul_distrib]
  ring

/-- A homogeneous polynomial in at least two variables has a nontrivial zero. -/
theorem exists_zero [IsAlgClosed K] {m d : ℕ} (hd : 0 < d) {f : MvPolynomial (Fin (m + 2)) K}
    (hf : f.IsHomogeneous d) : ∃ p : Fin (m + 2) → K, p ≠ 0 ∧ aeval p f = 0 := by
  let P : K → K → Fin (m + 2) → K := fun s t => Fin.cons s (Fin.cons t 0)
  classical
  by_contra hcon
  push Not at hcon
  have step : ∀ (G : Fin (m + 2) → Polynomial K),
      (∀ s : K, (fun i => Polynomial.aeval s (G i) : Fin (m + 2) → K) ≠ 0) →
      ∃ c : K, c ≠ 0 ∧ ∀ s : K, aeval (fun i => Polynomial.aeval s (G i) : Fin (m + 2) → K) f = c := by
    intro G hG
    have he : ∀ s : K, Polynomial.aeval s (aeval G f) = aeval (fun i => Polynomial.aeval s (G i) : Fin (m + 2) → K) f :=
      fun s => comp_aeval_apply (R := K) G (Polynomial.aeval s) f
    by_cases h0 : (aeval G f).degree = 0
    · rw [Polynomial.eq_C_of_degree_eq_zero h0] at he
      refine ⟨(aeval G f).coeff 0, ?_, fun s => by rw [← he s, Polynomial.aeval_C]; simp⟩
      intro hc
      have h1 := Polynomial.eq_C_of_degree_eq_zero h0
      rw [hc, map_zero] at h1
      rw [h1] at h0
      simp at h0
    · obtain ⟨s, hs⟩ := IsAlgClosed.exists_root _ h0
      exact absurd ((he s).symm.trans (by rw [Polynomial.coe_aeval_eq_eval]; exact hs)) (hcon _ (hG s))
  obtain ⟨c, hc, h1⟩ := step (Fin.cons Polynomial.X (Fin.cons 1 0)) (fun s h => by
    have := congrFun h (Fin.succ 0)
    simp only [Fin.cons_succ, Fin.cons_zero, map_one] at this
    exact one_ne_zero this)
  obtain ⟨c', hc', h2⟩ := step (Fin.cons 1 (Fin.cons Polynomial.X 0)) (fun s h => by
    have := congrFun h 0
    simp at this)
  have h1' : ∀ s, aeval (P s 1) f = c := fun s => by
    rw [← h1 s]; congr 2; funext i
    refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i <;> simp [P]
  have h2' : ∀ s, aeval (P 1 s) f = c' := fun s => by
    rw [← h2 s]; congr 2; funext i
    refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i <;> simp [P]
  have hcc : c = c' := by rw [← h1' 1, ← h2' 1]
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset K)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq t hd
  have hs0 : s ≠ 0 := by rintro rfl; rw [zero_pow hd.ne'] at hs; exact ht.1 hs.symm
  have h3 := scale hf s (P 1 s⁻¹)
  have h4 : (fun i => s * P 1 s⁻¹ i) = P s 1 := by
    funext i
    refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i <;> simp [P, hs0]
  rw [h4, h1', h2', hs, hcc] at h3
  exact ht.2 (mul_right_cancel₀ hc' (by rw [one_mul]; exact h3.symm))

theorem comp_mul {n i : ℕ} (g l : MvPolynomial (Fin n) K) (hl : l.IsHomogeneous 1) :
    homogeneousComponent (i + 1) (g * l) = homogeneousComponent i g * l := by
  letI : GradedAlgebra (homogeneousSubmodule (Fin n) K) := MvPolynomial.gradedAlgebra
  have := DirectSum.coe_decompose_mul_add_of_right_mem (homogeneousSubmodule (Fin n) K)
    (a := g) (b := l) (i := i) (j := 1) hl
  rw [← decomposition.decompose'_apply, ← decomposition.decompose'_apply]
  exact this

theorem slice_of_zero {m d : ℕ} (hd : 0 < d) {f : MvPolynomial (Fin (m + 2)) K}
    (hf : f.IsHomogeneous d) {p : Fin (m + 2) → K} (hp : p ≠ 0) (h0 : aeval p f = 0) :
    HasSlice d f (m + 1) := by
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hp
  simp only [Pi.zero_apply] at hk
  let c : Fin (m + 2) → K := fun i => (p k)⁻¹ * p i
  have hck : c k = 1 := inv_mul_cancel₀ hk
  have hc0 : aeval c f = 0 := by rw [scale hf, h0, mul_zero]
  let l : Fin (m + 1) → MvPolynomial (Fin (m + 2)) K := fun i => X (k.succAbove i) - C (c (k.succAbove i)) * X k
  have hl : ∀ i, (l i).IsHomogeneous 1 := fun i =>
    (isHomogeneous_X _ _).sub (by simpa using (isHomogeneous_C _ (c (k.succAbove i))).mul (isHomogeneous_X _ k))
  let I := Ideal.span (Set.range l)
  have hmem : f ∈ I := by
    have hhom : (Ideal.Quotient.mkₐ K I) = (Ideal.Quotient.mkₐ K I).comp
        (aeval (fun i => X k * algebraMap K (MvPolynomial (Fin (m + 2)) K) (c i))) := by
      apply MvPolynomial.algHom_ext
      intro i
      rw [AlgHom.comp_apply, aeval_X]
      refine Ideal.Quotient.eq.2 ?_
      by_cases hi : i = k
      · subst hi; rw [hck]; simp
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
        have : X (k.succAbove j) - X k * algebraMap K (MvPolynomial (Fin (m + 2)) K) (c (k.succAbove j)) = l j := by
          simp only [l, algebraMap_eq]; ring
        rw [this]
        exact Ideal.subset_span ⟨j, rfl⟩
    have h1 := congrArg (fun φ => φ f) hhom
    simp only [AlgHom.comp_apply] at h1
    rw [scale hf, show (fun i => algebraMap K (MvPolynomial (Fin (m + 2)) K) (c i)) =
      algebraMap K (MvPolynomial (Fin (m + 2)) K) ∘ c from rfl, aeval_algebraMap_apply, hc0, map_zero,
      mul_zero, map_zero] at h1
    exact Ideal.Quotient.eq_zero_iff_mem.1 h1
  obtain ⟨g, hg⟩ := Ideal.mem_span_range_iff_exists_fun.1 hmem
  refine ⟨l, fun i => homogeneousComponent (d - 1) (g i),
    fun i => ⟨hl i, homogeneousComponent_isHomogeneous _ _⟩, ?_⟩
  have h2 := congrArg (homogeneousComponent d) hg
  rw [homogeneousComponent_eq_self hf, map_sum] at h2
  rw [← h2]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  rw [comp_mul _ _ (hl i), mul_comm]; rfl

theorem strength_of_slice {n d r : ℕ} (hd : 2 ≤ d) {f : MvPolynomial (Fin n) K} (h : HasSlice d f r) :
    HasStrength d f r := by
  obtain ⟨l, g, h1, h2⟩ := h
  exact ⟨fun _ => 1, l, g, fun i => ⟨one_pos, hd, h1 i⟩, h2⟩

theorem slice_of_strength {n d r : ℕ} (hd : d = 2 ∨ d = 3) {f : MvPolynomial (Fin n) K}
    (h : HasStrength d f r) : HasSlice d f r := by
  obtain ⟨e, a, b, h1, h2⟩ := h
  refine ⟨fun i => if e i = 1 then a i else b i, fun i => if e i = 1 then b i else a i, fun i => ?_, ?_⟩
  · obtain ⟨h3, h4, h5, h6⟩ := h1 i
    by_cases h : e i = 1
    · simp only [h, if_true] at *
      exact ⟨h5, h6⟩
    · simp only [h, if_false]
      have h7 : d = 3 ∧ e i = 2 := by omega
      obtain ⟨rfl, h8⟩ := h7
      rw [h8] at h5 h6
      exact ⟨h6, h5⟩
  · rw [h2]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : e i = 1
    · simp only [h, if_true]
    · simp only [h, if_false]; ring

theorem slice_exists [IsAlgClosed K] {m d : ℕ} (hd : 2 ≤ d) {f : MvPolynomial (Fin (m + 2)) K}
    (hf : f.IsHomogeneous d) : HasSlice d f (m + 1) := by
  obtain ⟨p, hp, h0⟩ := exists_zero (by omega) hf
  exact slice_of_zero (by omega) hf hp h0

theorem not_one {n d : ℕ} {f : MvPolynomial (Fin n) K} (hf : Irreducible f) : ¬ HasStrength d f 1 := by
  rintro ⟨e, a, b, h1, h2⟩
  rw [Fin.sum_univ_one] at h2
  obtain ⟨h3, h4, h5, h6⟩ := h1 0
  have key : ∀ (u : MvPolynomial (Fin n) K) (j : ℕ), 0 < j → u.IsHomogeneous j → ¬ IsUnit u := by
    intro u j hj hu hun
    have h7 := hu.totalDegree hun.ne_zero
    have h8 := (MvPolynomial.isUnit_iff_totalDegree_of_isReduced.1 hun).2
    omega
  rcases hf.isUnit_or_isUnit h2 with h | h
  · exact key _ _ h3 h5 h
  · exact key _ _ (by omega) h6 h

theorem not_zero {n d : ℕ} {f : MvPolynomial (Fin n) K} (hf : f ≠ 0) : ¬ HasStrength d f 0 := by
  rintro ⟨e, a, b, -, h2⟩
  exact hf (by simpa using h2)

/-- Both ranks equal `r` when `r` is attained by slices and nothing smaller is a strength. -/
theorem both {n d r : ℕ} (hd : 2 ≤ d) {f : MvPolynomial (Fin n) K} (h : HasSlice d f r)
    (hlow : ∀ s < r, ¬ HasStrength d f s) : strength d f = r ∧ sliceRank d f = r := by
  constructor
  · refine le_antisymm (Nat.sInf_le (strength_of_slice hd h)) ?_
    exact le_csInf ⟨r, strength_of_slice hd h⟩ fun s hs => not_lt.1 fun hlt => hlow s hlt hs
  · refine le_antisymm (Nat.sInf_le h) ?_
    exact le_csInf ⟨r, h⟩ fun s hs => not_lt.1 fun hlt => hlow s hlt (strength_of_slice hd hs)

end StrR

open StrR in
theorem OMA.solution : type_of% @OMA.S_arxiv_2005_08617_c2.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K _ n d f hd _
    unfold OMA.S_arxiv_2005_08617_c2.strength OMA.S_arxiv_2005_08617_c2.sliceRank
    congr 1; ext r
    exact ⟨slice_of_strength hd, strength_of_slice (by omega)⟩
  · intro K _ _ n d f hn hd hf
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    have h := slice_exists hd hf
    exact ⟨h, Nat.sInf_le (strength_of_slice hd (Nat.sInf_mem (s := {r | OMA.S_arxiv_2005_08617_c2.HasSlice d f r}) ⟨_, h⟩))⟩
  · intro K _ _ d f hd hf h0
    refine both hd (slice_exists (m := 0) hd hf) fun s hs => ?_
    obtain rfl : s = 0 := by omega
    exact not_zero h0
  · intro K _ _ d f hd hf hi
    refine both hd (slice_exists (m := 1) hd hf) fun s hs => ?_
    obtain rfl | rfl : s = 0 ∨ s = 1 := by omega
    · exact not_zero hi.ne_zero
    · exact not_one hi
