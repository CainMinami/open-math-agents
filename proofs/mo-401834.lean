-- Credit: @zhibuzhibu
import OMAStatements.S_mo_401834

namespace OMA.Work

def coeff : Fin 10 → Fin 5 → ℤ :=
  ![![3, 4, 0, 0, 0], ![4, -3, 0, 0, 0],
    ![0, 3, 4, 0, 0], ![0, 4, -3, 0, 0],
    ![0, 0, 3, 4, 0], ![0, 0, 4, -3, 0],
    ![0, 0, 0, 3, 4], ![0, 0, 0, 4, -3],
    ![4, 0, 0, 0, 3], ![-3, 0, 0, 0, 4]]

noncomputable def vec (i : Fin 10) : EuclideanSpace ℝ (Fin 5) :=
  WithLp.toLp 2 (fun j => (coeff i j : ℝ) / 5)

def dot (i j : Fin 10) : ℤ := ∑ k : Fin 5, coeff i k * coeff j k

lemma coeff_injective : Function.Injective coeff := by decide

lemma dot_self : ∀ i : Fin 10, dot i i = 25 := by decide

lemma dot_triples : ∀ i j k : Fin 10, i ≠ j → j ≠ k → i ≠ k →
    dot i j = 0 ∨ dot j k = 0 ∨ dot i k = 0 := by decide

lemma inner_dot (i j : Fin 10) :
    inner ℝ (vec i) (vec j) = (dot i j : ℝ) / 25 := by
  simp [vec, dot, PiLp.inner_apply, Fin.sum_univ_succ]
  ring

lemma vec_injective : Function.Injective vec := by
  intro i j h
  apply coeff_injective
  funext k
  have hk := congrArg (fun x : EuclideanSpace ℝ (Fin 5) => x k) h
  change (coeff i k : ℝ) / 5 = (coeff j k : ℝ) / 5 at hk
  have hc : (coeff i k : ℝ) = (coeff j k : ℝ) := by linarith
  exact_mod_cast hc

lemma vec_unit (i : Fin 10) : ‖vec i‖ = 1 := by
  have h : inner ℝ (vec i) (vec i) = 1 := by
    rw [inner_dot, dot_self]
    norm_num
  have hs := real_inner_self_eq_norm_sq (vec i)
  have hn := norm_nonneg (vec i)
  nlinarith

lemma vec_triples : OMA.S_mo_401834.OrthogonalPairInTriples vec := by
  intro i j k hij hjk hik
  rcases dot_triples i j k hij hjk hik with h | h | h
  · left
    rw [inner_dot, h]
    norm_num
  · right; left
    rw [inner_dot, h]
    norm_num
  · right; right
    rw [inner_dot, h]
    norm_num

lemma inner_nonzero (i j : Fin 10) (h : dot i j ≠ 0) :
    inner ℝ (vec i) (vec j) ≠ 0 := by
  rw [inner_dot]
  exact div_ne_zero (by exact_mod_cast h) (by norm_num)

lemma no_bases : ¬ OMA.S_mo_401834.TwoOrthonormalBases vec := by
  classical
  rintro ⟨S, _, hs, hc⟩
  have alternate : ∀ i j : Fin 10, i ≠ j → dot i j ≠ 0 →
      (i ∈ S ↔ j ∉ S) := by
    intro i j hij hd
    have hn := inner_nonzero i j hd
    constructor
    · intro hi hj
      exact hn (hs i hi j hj hij)
    · intro hj
      by_contra hi
      exact hn (hc i hi j hj hij)
  have h02 := alternate 0 2 (by decide) (by decide)
  have h24 := alternate 2 4 (by decide) (by decide)
  have h46 := alternate 4 6 (by decide) (by decide)
  have h68 := alternate 6 8 (by decide) (by decide)
  have h80 := alternate 8 0 (by decide) (by decide)
  tauto

end OMA.Work

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_401834.main) := by
  intro h
  exact OMA.Work.no_bases
    (h 5 OMA.Work.vec OMA.Work.vec_injective OMA.Work.vec_unit OMA.Work.vec_triples)
