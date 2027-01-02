import OMAStatements.S_mo_46708_c2

open OMA.S_mo_46708_c2 Polynomial
open scoped Classical
noncomputable section
namespace Certificate
variable {q d B : ℕ} {f : Parameter} {m : Word q d → ℝ}

lemma decrease (h : m ∈ Feasible q d B f) (u t : Word q d) : m (u + t) ≤ m t := by
  induction u using Multiset.induction_on with
  | empty => simp
  | @cons a u ih =>
    rw [Multiset.cons_add]
    obtain ⟨i,b⟩ := a
    apply le_trans _ ih
    rw [← h.2.2.1 i (u+t)]
    cases b
    · exact le_add_of_nonneg_left (h.2.1 _)
    · exact le_add_of_nonneg_right (h.2.1 _)

set_option maxHeartbeats 800000 in
lemma compact (q d B : ℕ) (f : Parameter) : IsCompact (Feasible q d B f) := by
  have hc : IsClosed (Feasible q d B f) := by
    unfold Feasible
    simp only [Set.ofPred_and, Set.ofPred_forall]
    refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ ?_))
    · exact isClosed_eq (continuous_apply 0) continuous_const
    · apply isClosed_iInter
      intro t
      exact isClosed_le continuous_const (continuous_apply t)
    · apply isClosed_iInter
      intro i
      apply isClosed_iInter
      intro t
      apply isClosed_eq
      · exact (continuous_apply _).add (continuous_apply _)
      · exact continuous_apply t
    apply isClosed_iInter
    intro n
    apply isClosed_iInter
    intro G
    apply isClosed_iInter
    intro x
    apply isClosed_iInter
    intro t
    apply isClosed_eq
    · unfold rows
      exact continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ =>
        continuous_const.mul (continuous_apply _)
    · exact continuous_const.mul (continuous_apply t)
  apply (isCompact_pi_infinite (fun _ : Word q d => isCompact_Icc (a := (0 : ℝ)) (b := 1))).of_isClosed_subset hc
  intro m h t
  exact ⟨h.2.1 t, by simpa [h.1] using decrease h t 0⟩

def condM (m : Word q d → ℝ) (a : Coord q d × Bool) (t : Word q d) :=
  m (a ::ₘ t) / m {a}

/- Conditioning preserves every graph row because the rows are required at all shifts. -/
lemma condition (h : m ∈ Feasible q d B f) (a : Coord q d × Bool) (ha : 0 < m {a}) :
    condM m a ∈ Feasible q d B f := by
  refine ⟨div_self ha.ne', fun t => div_nonneg (h.2.1 _) ha.le, ?_, ?_⟩
  · intro i t
    unfold condM
    rw [← add_div, Multiset.cons_swap a (i,true), Multiset.cons_swap a (i,false), h.2.2.1]
  · intro n G x t
    unfold rows condM
    simp only [← Multiset.cons_add, ← mul_div_assoc, ← Finset.sum_div]
    exact congrArg (fun z => z / m {a}) (h.2.2.2 n G x (a ::ₘ t))

lemma vanish (h : m ∈ Feasible q d B f) {a : Coord q d × Bool}
    (ha : ¬ 0 < m {a}) (t : Word q d) : m (a ::ₘ t) = 0 := by
  apply le_antisymm _ (h.2.1 _)
  simpa [add_comm t] using (decrease h t {a}).trans (le_of_not_gt ha)

/- At an extreme point both conditional distributions of positive mass must coincide. -/
lemma factor (h : m ∈ (Feasible q d B f).extremePoints ℝ)
    (i : Coord q d) (t : Word q d) :
    m ((i,true) ::ₘ t) = m {(i,true)} * m t := by
  have hs : m {(i,true)} + m {(i,false)} = 1 := by
    simpa using (h.1.2.2.1 i 0).trans h.1.1
  by_cases hp : 0 < m {(i,true)}
  · by_cases hn : 0 < m {(i,false)}
    · have he : condM m (i,true) = m := by
        apply h.2 (condition h.1 _ hp) (condition h.1 _ hn)
        refine ⟨_, _, hp, hn, hs, ?_⟩
        funext u
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, condM,
          mul_div_cancel₀ _ hp.ne', mul_div_cancel₀ _ hn.ne']
        exact h.1.2.2.1 i u
      exact (div_eq_iff hp.ne').mp (congrFun he t) |>.trans (mul_comm _ _)
    · have hz := le_antisymm (le_of_not_gt hn) (h.1.2.1 _)
      rw [hz, add_zero] at hs
      simpa [hs, vanish h.1 hn t] using h.1.2.2.1 i t
  · rw [vanish h.1 hp t, le_antisymm (le_of_not_gt hp) (h.1.2.1 _), zero_mul]

def moment (p : Coord q d × Bool → ℝ) (t : Word q d) := (t.map p).prod

lemma independent (h : m ∈ (Feasible q d B f).extremePoints ℝ) :
    m = moment (fun a => m {a}) := by
  funext t
  induction t using Multiset.induction_on with
  | empty => simp [moment, h.1.1]
  | @cons a t ih =>
    rw [show moment (fun a => m {a}) (a ::ₘ t) = m {a} * moment (fun a => m {a}) t by
          simp [moment], ← ih]
    obtain ⟨i,b⟩ := a
    cases b
    · have hs : m {(i,true)} + m {(i,false)} = 1 := by
        simpa using (h.1.2.2.1 i 0).trans h.1.1
      linear_combination h.1.2.2.1 i t - factor h i t - m t * hs
    · exact factor h i t

def kernel (B : ℕ) (p : Coord q d × Bool → ℝ) (i : Sym2 (Fin q)) : ℝ[X] :=
  ∑ a : Fin d × Bool,
    C ((if a.2 then (B : ℝ) else -(B : ℝ)) * p ((i,a.1),a.2)) * X ^ a.1.val

lemma eval_kernel (B : ℕ) (p : Coord q d × Bool → ℝ) (i : Sym2 (Fin q)) (x : ℝ) :
    eval x (kernel B p i) =
    ∑ a : Fin d × Bool, term B x a * p ((i,a.1),a.2) := by
  unfold kernel
  rw [eval_finsetSum]
  apply Finset.sum_congr rfl
  intro a _
  simp only [eval_mul, eval_C, eval_pow, eval_X, term]
  ring

lemma expansion (B : ℕ) (p : Coord q d × Bool → ℝ) {n : ℕ}
    (G : SimpleGraph (Fin n)) (x : ℝ) (t : Word q d) :
    rows B (moment p) G x t = eval x (spin (kernel B p) G) * moment p t := by
  unfold rows spin
  rw [eval_finsetSum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro l _
  rw [eval_prod]
  simp_rw [eval_kernel]
  rw [Fintype.prod_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.prod_mul_distrib]
  unfold moment marks
  rw [Multiset.map_add, Multiset.prod_add, Multiset.map_map]
  rw [mul_assoc, mul_comm _ (Multiset.map p t).prod]
  rfl

lemma recover (h : (Feasible q d B f).Nonempty) : HasModel q f := by
  obtain ⟨m, hm⟩ := (compact q d B f).extremePoints_nonempty h
  let p : Coord q d × Bool → ℝ := fun a => m {a}
  refine ⟨kernel B p, fun n G => Polynomial.funext fun x => ?_⟩
  have hh := hm.1.2.2.2 n G x 0
  rw [show m = moment p from independent hm, expansion] at hh
  simpa [moment] using hh

lemma construct (p : Coord q d × Bool → ℝ) (hp : ∀ a, 0 ≤ p a)
    (hs : ∀ i, p (i,true) + p (i,false) = 1)
    (hw : ∀ n G, spin (kernel B p) G = f n G) : moment p ∈ Feasible q d B f := by
  refine ⟨by simp [moment], ?_, ?_, ?_⟩
  · intro t
    induction t using Multiset.induction_on with
    | empty => simp [moment]
    | @cons a t ih => simpa [moment] using mul_nonneg (hp a) ih
  · intro i t
    simp only [moment, Multiset.map_cons, Multiset.prod_cons, ← add_mul, hs, one_mul]
  · intro n G x t
    rw [expansion, hw]


/- A common finite degree cutoff and coefficient bound suffice for all label pairs. -/
lemma decompose (W : Sym2 (Fin q) → ℝ[X]) :
    ∃ (d B : ℕ) (p : Coord q d × Bool → ℝ), (∀ a, 0 ≤ p a) ∧
      (∀ i, p (i,true) + p (i,false) = 1) ∧ kernel B p = W := by
  obtain ⟨D,hD⟩ := (Set.finite_range fun i => (W i).natDegree).bddAbove
  let d := D+1
  have hd (i) : (W i).natDegree < d := Nat.lt_succ_of_le (hD ⟨i,rfl⟩)
  let c : Coord q d → ℝ := fun i => (W i.1).coeff i.2.val
  obtain ⟨M,hM⟩ := (Set.finite_range fun i => |c i|).bddAbove
  obtain ⟨B,hB⟩ := exists_nat_gt (max M 0)
  have hb : 0 < (B : ℝ) := (le_max_right M 0).trans_lt hB
  have hc (i) : |c i| ≤ (B : ℝ) :=
    (hM (show |c i| ∈ Set.range (fun j => |c j|) from ⟨i,rfl⟩)).trans
      ((le_max_left M 0).trans hB.le)
  let p : Coord q d × Bool → ℝ := fun a =>
    ((B : ℝ) + if a.2 then c a.1 else -c a.1) / (2 * B)
  refine ⟨d, B, p, ?_, ?_, ?_⟩
  · rintro ⟨i,b⟩
    apply div_nonneg _ (by positivity)
    obtain ⟨hl,hu⟩ := abs_le.mp (hc i)
    cases b <;> simp <;> linarith
  · intro i
    simp only [p, if_true, Bool.false_eq_true, if_false]
    field_simp
    ring
  · funext i
    apply Polynomial.funext
    intro x
    rw [eval_kernel, Fintype.sum_prod_type]
    conv_rhs => rw [(W i).as_sum_range_C_mul_X_pow' (hd i), eval_finsetSum,
      ← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro k _
    rw [Fintype.sum_bool]
    simp only [term, p, if_true, Bool.false_eq_true, if_false, eval_mul, eval_pow,
      eval_C, eval_X, c]
    field_simp
    ring

def subsetEquiv (n : ℕ) : (Fin n → Fin 2) ≃ Finset (Fin n) where
  toFun l := Finset.univ.filter fun v => l v = 1
  invFun S v := if v ∈ S then 1 else 0
  left_inv l := by
    funext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    generalize l v = a
    fin_cases a <;> decide
  right_inv S := by
    ext v
    simp

lemma inducedModel : HasModel 2 induced := by
  let W : Sym2 (Fin 2) → ℝ[X] := Sym2.lift
    ⟨fun i j => if i = 1 ∧ j = 1 then X else 1, by
      intro i j
      by_cases hi : i = 1 <;> simp [hi]⟩
  refine ⟨W, fun n G => ?_⟩
  unfold spin induced
  rw [← Equiv.sum_comp (subsetEquiv n)]
  apply Finset.sum_congr rfl
  intro l _
  rw [← Finset.prod_const, Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro e _
  simp [W, subsetEquiv]

end Certificate
open Certificate

theorem OMA.solution : type_of% @OMA.S_mo_46708_c2.main := by
  refine ⟨?_, inducedModel⟩
  intro q f
  constructor
  · rintro ⟨W,hW⟩
    obtain ⟨d,B,p,hp,hs,he⟩ := decompose W
    exact ⟨d,B,_,construct p hp hs (by rw [he]; exact hW)⟩
  · rintro ⟨d,B,h⟩
    exact recover h
