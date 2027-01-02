import OMAStatements.S_mo_130917
import Mathlib

-- The growth estimate follows @Genbox (#27229), and the endpoint
-- absolute-value bound follows @etaubman (#21152).

open Set

open scoped NNReal

lemma local_bound (q : ℝ) :
    ∃ K : ℝ≥0, ∀ t : ℝ, |t| ≤ 1/2 → |(t+1)^q-1| ≤ K*|t| := by
  have hd : ContDiffOn ℝ 1 (fun u : ℝ => u^q) (Icc (1/2) (3/2)) :=
    contDiffOn_id.rpow_const_of_ne fun u hu => by change u ≠ 0; linarith [hu.1]
  obtain ⟨K,h⟩ := hd.exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) isCompact_Icc
  refine ⟨K, fun t ht => ?_⟩
  have hu : t+1 ∈ Icc (1/2:ℝ) (3/2) := by
    obtain ⟨hl,hr⟩ := abs_le.mp ht
    constructor <;> linarith
  simpa [Real.dist_eq] using h.dist_le_mul (t+1) hu 1 (by norm_num)

noncomputable def scale (p : ℝ) : ℝ :=
  p*(((local_bound (p-1)).choose : ℝ)+3^(p-1)+2)

noncomputable def slopeTerm (p t : ℝ) : ℝ :=
  p*(|t+1|^(p-2)*(t+1))-p

lemma scale_nonneg {p : ℝ} (hp : 1 < p) : 0 ≤ scale p := by
  unfold scale
  have hp0 : 0 ≤ p := by linarith
  positivity

lemma slope_bound {p : ℝ} (hp : 1 < p) (t : ℝ) :
    |slopeTerm p t| ≤ scale p*(|t|+|t|^(p-1)) := by
  have hp0 : 0 < p := by linarith
  have hq : 0 < p-1 := by linarith
  have hK := (local_bound (p-1)).choose.coe_nonneg
  have h3 : 0 ≤ (3:ℝ)^(p-1) := by positivity
  have hT : 0 ≤ |t|^(p-1) := by positivity
  by_cases ht : |t| ≤ 1/2
  · have hz : 0 < t+1 := by linarith [(abs_le.mp ht).1]
    have he : |t+1|^(p-2)*(t+1) = (t+1)^(p-1) := by
      rw [abs_of_pos hz,← Real.rpow_add_one hz.ne']
      congr 1
      ring
    have hb := (local_bound (p-1)).choose_spec t ht
    unfold slopeTerm scale
    rw [he,← mul_sub_one,abs_mul,abs_of_pos hp0,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hp0.le
    apply hb.trans
    apply mul_le_mul <;> linarith [abs_nonneg t]
  · have hz : |t+1| ≤ 3*|t| := by
      linarith [abs_add_le t 1, abs_one (α:=ℝ)]
    have hpow : |t+1|^(p-1) ≤ (3:ℝ)^(p-1)*|t|^(p-1) := by
      rw [← Real.mul_rpow (by norm_num) (abs_nonneg t)]
      exact Real.rpow_le_rpow (abs_nonneg _) hz hq.le
    have habs : abs (|t+1|^(p-2)*(t+1)) = |t+1|^(p-1) := by
      rw [abs_mul,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
        ← Real.rpow_add_one' (y:=p-2) (abs_nonneg _) (by linarith)]
      congr 1
      ring
    unfold slopeTerm
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_of_pos hp0,habs,← mul_add_one]
    unfold scale
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hp0.le
    have hX : 0 ≤ |t| := abs_nonneg _
    nlinarith only [hpow,lt_of_not_ge ht,mul_nonneg hK hX,mul_nonneg hK hT,
      mul_nonneg h3 hX,hT]

theorem OMA.solution : type_of% @OMA.S_mo_130917.main := by
  intro p hp
  refine ⟨scale p, ?_⟩
  intro x y
  let F : ℝ → ℝ := fun t => |t+1|^p-p*t
  let C : ℝ := scale p*(|x|+|y|+|x|^(p-1)+|y|^(p-1))
  have hF (t : ℝ) : HasDerivAt F (slopeTerm p t) t := by
    have h := ((hasDerivAt_abs_rpow (t+1) hp).comp t ((hasDerivAt_id t).add_const 1)).sub
      ((hasDerivAt_id t).const_mul p)
    simpa [F,slopeTerm,mul_assoc,Function.comp_def,Pi.sub_def] using h
  have hf (t : ℝ) (ht : t ∈ uIcc y x) : ‖deriv F t‖ ≤ C := by
    rw [(hF t).deriv,Real.norm_eq_abs]
    refine (slope_bound hp t).trans ?_
    have htmax : |t| ≤ max |x| |y| := by
      rcases Set.mem_uIcc.mp ht with h | h
      · simpa [max_comm] using abs_le_max_abs_abs h.1 h.2
      · exact abs_le_max_abs_abs h.1 h.2
    have hpow := Real.rpow_le_rpow (abs_nonneg t) htmax (by linarith : 0 ≤ p-1)
    apply mul_le_mul_of_nonneg_left _ (scale_nonneg hp)
    rcases max_choice |x| |y| with h|h <;> rw [h] at htmax hpow <;>
      linarith [abs_nonneg x,abs_nonneg y,Real.rpow_nonneg (abs_nonneg x) (p-1),Real.rpow_nonneg (abs_nonneg y) (p-1)]

  have h := (convex_Icc (min y x) (max y x)).norm_image_sub_le_of_norm_deriv_le
    (fun t _ => (hF t).differentiableAt) hf (left_mem_uIcc : y ∈ uIcc y x) (right_mem_uIcc : x ∈ uIcc y x)
  have he : F x-F y = (|x+1|^p-|y+1|^p)-p*(x-y) := by dsimp [F]; ring
  simpa [C,Real.norm_eq_abs,he] using h

