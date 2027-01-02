import OMAStatements.S_arxiv_2010_01458_c2
import Mathlib

namespace W2FN
open Filter Topology

lemma hd (k : ℕ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (max 0 s) ^ (k + 2)) ((k + 2 : ℝ) * (max 0 t) ^ (k + 1)) t := by
  rcases lt_trichotomy t 0 with h | h | h
  · have e : (fun s : ℝ => (max 0 s) ^ (k + 2)) =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds h] with s hs
      simp [max_eq_left (le_of_lt (Set.mem_Iio.1 hs))]
    rw [e.hasDerivAt_iff, max_eq_left h.le]
    simpa using hasDerivAt_const t (0 : ℝ)
  · subst h
    have h1 : HasDerivWithinAt (fun s : ℝ => (max 0 s) ^ (k + 2)) 0 (Set.Iic 0) 0 := by
      refine (hasDerivWithinAt_const (0 : ℝ) (Set.Iic 0) (0 : ℝ)).congr (fun s hs => ?_) (by simp)
      simp [max_eq_left (Set.mem_Iic.1 hs)]
    have h2 : HasDerivWithinAt (fun s : ℝ => (max 0 s) ^ (k + 2)) 0 (Set.Ici 0) 0 := by
      have := ((hasDerivAt_pow (k + 2) (0 : ℝ)).hasDerivWithinAt (s := Set.Ici 0))
      simp only [zero_pow (show k + 2 - 1 ≠ 0 by omega), mul_zero] at this
      refine this.congr (fun s hs => ?_) (by simp)
      simp [max_eq_right (Set.mem_Ici.1 hs)]
    have := h1.union h2
    rw [Set.Iic_union_Ici, hasDerivWithinAt_univ] at this
    simpa using this
  · have e : (fun s : ℝ => (max 0 s) ^ (k + 2)) =ᶠ[𝓝 t] fun s => s ^ (k + 2) := by
      filter_upwards [Ioi_mem_nhds h] with s hs
      simp [max_eq_right (le_of_lt (Set.mem_Ioi.1 hs))]
    rw [e.hasDerivAt_iff, max_eq_right h.le]
    simpa [add_comm] using hasDerivAt_pow (k + 2) t

lemma cd : ∀ n : ℕ, ContDiff ℝ n (fun s : ℝ => (max 0 s) ^ (n + 1))
  | 0 => by
    simp only [CharP.cast_eq_zero, contDiff_zero]
    fun_prop
  | n + 1 => by
    rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 by norm_cast, contDiff_succ_iff_deriv]
    have hder : deriv (fun s : ℝ => (max 0 s) ^ (n + 1 + 1)) =
        fun s => (n + 2 : ℝ) * (max 0 s) ^ (n + 1) := by
      funext s; exact (hd n s).deriv
    refine ⟨fun s => (hd n s).differentiableAt, by simp, ?_⟩
    rw [hder]
    exact contDiff_const.mul (cd n)

end W2FN

open OMA.S_arxiv_2010_01458_c2 W2FN in
theorem OMA.solution : type_of% @OMA.S_arxiv_2010_01458_c2.main := by
  intro d k N c w b
  refine ⟨?_, fun S x hS hS' => ?_⟩
  · unfold net
    refine ContDiff.sum fun i _ => contDiff_const.mul ((cd k).comp ?_)
    fun_prop
  · unfold net
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [max_eq_right (hS i hi)]
    · intro i _ hi
      rw [max_eq_left (hS' i hi)]
      simp
