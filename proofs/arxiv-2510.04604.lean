import OMAStatements.S_arxiv_2510_04604

namespace OMA.S_arxiv_2510_04604

variable {m n : ℕ} {p : IntervalData m n} {s : Fin n → Bool} {x : Fin n → ℝ}
  {f f' : (Fin n → ℝ) → Prop} {g g' : (Fin n → ℝ) → ℝ}

theorem centered_bound {a c r : ℝ} (h : |a - c| ≤ r) (x : ℝ) : |a * x - c * x| ≤ r * |x| := by
  rw [← sub_mul, abs_mul]
  gcongr

@[simp] theorem abs_sign' (b : Bool) : |sign b| = 1 := by cases b <;> simp [sign]

theorem sign_abs (h : inOrthant s x) (j : Fin n) : sign (s j) * x j = |x j| := by
  rw [← abs_of_nonneg (h j), abs_mul, abs_sign', one_mul]

theorem own_orthant (x : Fin n → ℝ) : ∃ s, inOrthant s x :=
  ⟨fun j => decide (0 ≤ x j), fun j => by
    by_cases h : 0 ≤ x j <;> simp [sign, h]
    linarith⟩

theorem orthant_eq (p : IntervalData m n) (hx : inOrthant s x) :
    (optimisticLP p s x ↔ optimistic p x) ∧ optimisticLPScore p s x = optimisticScore p x := by
  constructor <;> simp [optimisticLP, optimisticLPScore, optimistic, optimisticScore, hx,
    sub_mul, add_mul, mul_assoc, sign_abs hx]

theorem optimistic_bounds (a : Scenario p) (x) (hx : scenarioFeasible a x) :
    optimistic p x ∧ score a.c x ≤ optimisticScore p x :=
  ⟨fun i => le_trans (Finset.sum_le_sum fun j _ => by
      nlinarith [(abs_le.1 (centered_bound (a.hA i j) (x j))).1, (a.hD i j).2, abs_nonneg (x j)])
        ((hx i).trans (a.hb i).2),
    Finset.sum_le_sum fun j _ => by linarith [(abs_le.1 (centered_bound (a.hc j) (x j))).2]⟩

theorem robust_bounds (a : Scenario p) (x) (hx : robust p x) :
    scenarioFeasible a x ∧ robustScore p x ≤ score a.c x :=
  ⟨fun i => le_trans (Finset.sum_le_sum fun j _ => by
      nlinarith [(abs_le.1 (centered_bound (a.hA i j) (x j))).2, (a.hD i j).1, abs_nonneg (x j)])
        ((hx i).trans (a.hb i).1),
    Finset.sum_le_sum fun j _ => by linarith [(abs_le.1 (centered_bound (a.hc j) (x j))).1]⟩

theorem le_opt {r : ℝ} (hx : f x) (h : r ≤ g x) : (r : EReal) ≤ optimalValue f g :=
  le_iSup_of_le ⟨x, hx⟩ (EReal.coe_le_coe_iff.2 h)

theorem opt_mono (h : ∀ x, f x → f' x ∧ g x ≤ g' x) : optimalValue f g ≤ optimalValue f' g' :=
  iSup_le fun y => le_opt (h _ y.2).1 (h _ y.2).2

end OMA.S_arxiv_2510_04604

open OMA.S_arxiv_2510_04604 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2510_04604.main := by
  intro m n p
  have hbest : best p = optimalValue (optimistic p) (optimisticScore p) := by
    refine le_antisymm (iSup_le fun a => opt_mono (optimistic_bounds a)) (iSup_le fun ⟨x, hx⟩ => ?_)
    obtain ⟨s, hs⟩ := own_orthant x
    refine le_iSup_of_le ⟨fun i j => p.Ac i j - p.Ar i j * sign (s j), p.bHi,
      fun j => p.cC j + p.cR j * sign (s j), p.dHi,
      fun i j => by simp [abs_of_nonneg, p.hAr i j], fun i => ⟨p.hb i, le_rfl⟩,
      fun j => by simp [abs_of_nonneg, p.hcR j], fun i j => ⟨p.hd i j, le_rfl⟩⟩
      (le_opt (x := x) ?_ ?_)
    all_goals simp [scenarioFeasible, score, optimistic, optimisticScore, sub_mul, add_mul,
      mul_assoc, sign_abs hs, sub_sub] at hx ⊢
    exact hx
  have hlower := le_iInf fun a : Scenario p => opt_mono (robust_bounds a)
  refine ⟨hbest, hbest.trans (le_antisymm (iSup_le fun ⟨x, hx⟩ => ?_)
    (iSup_le fun s => opt_mono fun x h => ?_)), hlower, fun s a hb hd hA hc _ ⟨y, hy, hf, hval⟩ => ?_⟩
  · obtain ⟨s, hs⟩ := own_orthant x
    have e := orthant_eq p hs
    exact le_iSup_of_le s (le_opt (e.1.2 hx) e.2.ge)
  · have e := orthant_eq p h.1
    exact ⟨e.1.1 h, e.2.le⟩
  · refine le_antisymm (((iInf_le _ a).trans_eq hval).trans (le_opt (x := y) ?_ ?_)) hlower
    all_goals simp [scenarioFeasible, score, robust, robustScore, hb, hd, hA, hc, add_mul,
      sub_mul, mul_assoc, sign_abs hy, add_sub_assoc] at hf ⊢
    exact hf
