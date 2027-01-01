import OMAStatements.S_mo_291466_c2

open OMA.S_mo_291466_c2
namespace CacheProof
variable {V O : Type} [Fintype V] [Fintype O]
variable (w : V → O → ℝ) (l : V → V → ℝ) (u C : V → ℝ)

private theorem direction (x dx : V → O → ℝ) (y dy z : V → V → O → ℝ)
    (h : ∀ i, 0 < gain w l u x y i) :
    HasDerivAt (fun t => lag w l u (fun i k => x i k + dx i k * t)
      (fun i j k => y i j k + dy i j k * t) z)
      ((∑ i, -(gain w l 0 dx dy i / gain w l u x y i)) +
        ∑ i, ∑ j, ∑ k, z i j k * (dy i j k - dx j k)) 0 := by
  have line (a b : ℝ) : HasDerivAt (fun t => a + b * t) b 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul b).const_add a
  unfold lag utility
  apply HasDerivAt.add
  · apply HasDerivAt.fun_sum
    intro i _
    have d : HasDerivAt (fun t => gain w l u (fun j k => x j k + dx j k * t)
        (fun j m k => y j m k + dy j m k * t) i) (gain w l 0 dx dy i) 0 := by
      unfold gain
      simp only [Pi.zero_apply, sub_zero]
      apply HasDerivAt.sub_const
      apply HasDerivAt.add
      · apply HasDerivAt.fun_sum
        intro k _
        exact (line _ _).const_mul _
      · apply HasDerivAt.fun_sum
        intro k _
        apply HasDerivAt.fun_sum
        intro j _
        exact (line _ _).const_mul _
    simpa using (d.log (by simpa using (h i).ne')).fun_neg
  · apply HasDerivAt.fun_sum
    intro i _
    apply HasDerivAt.fun_sum
    intro j _
    apply HasDerivAt.fun_sum
    intro k _
    exact ((line _ _).sub (line _ _)).const_mul _

set_option maxHeartbeats 800000 in
theorem partials [DecidableEq V] [DecidableEq O]
    (x : V → O → ℝ) (y z : V → V → O → ℝ) (a b : V) (c : O)
    (h : ∀ i, 0 < gain w l u x y i) :
    HasDerivAt (fun t => lag w l u
      (fun i k => x i k + if i = a ∧ k = c then t else 0) y z)
      (-(w a c / gain w l u x y a) - ∑ i, z i a c) 0 ∧
    (0 < l a b → HasDerivAt (fun t => lag w l u x
      (fun i j k => y i j k + if i = a ∧ j = b ∧ k = c then t else 0) z)
      (-((w a c / l a b) / gain w l u x y a) + z a b c) 0) := by
  constructor
  · have d := direction w l u x (fun i k => if i = a ∧ k = c then 1 else 0) y 0 z h
    simpa [gain, ite_and, mul_ite, ite_mul, ite_div, Finset.sum_ite_irrel,
      Finset.sum_neg_distrib, sub_eq_add_neg] using d
  · intro hl
    have d := direction w l u x 0 y (fun i j k => if i = a ∧ j = b ∧ k = c then 1 else 0) z h
    simpa [gain, ite_and, mul_ite, ite_mul, ite_div, Finset.sum_ite_irrel,
      Finset.sum_neg_distrib, show rate w l a b c = w a c / l a b by simp [rate, hl]] using d

private theorem minimize {A : Type} [Fintype A] (P : A → Prop) (f : A → ℝ)
    (h : ∃ a, P a) : ∃ a, P a ∧ ∀ b, P b → f a ≤ f b := by
  classical
  obtain ⟨a, ha⟩ := h
  obtain ⟨b, hb, hm⟩ := Finset.exists_min_image (Finset.univ.filter P) f
    ⟨a, by simp [ha]⟩
  exact ⟨b, (Finset.mem_filter.mp hb).2, fun c hc => hm c (by simp [hc])⟩

omit [Fintype O] in
private theorem rows (p : X V O) (i : V) (k : O) :
    ∃ r, rowOK l p i k r ∧ ∀ s, rowOK l p i k s → value w l i k s ≤ value w l i k r := by
  classical
  -- 每行只比较不检索和各个可用节点。
  let ok : Option V → Prop
    | none => True
    | some j => 0 < l i j ∧ p j k = true
  let score : Option V → ℝ
    | none => 0
    | some j => rate w l i j k
  obtain ⟨a, ha, hm⟩ := minimize ok (fun b => -score b) ⟨none, trivial⟩
  have hn : 0 ≤ score a := neg_le_neg_iff.mp (hm none trivial)
  have bound (s : V → Bool) (hs : rowOK l p i k s) : value w l i k s ≤ score a := by
    calc
      _ ≤ ∑ j, score a * bit (s j) := by
        apply Finset.sum_le_sum
        intro j _
        cases hj : s j with
        | false => simp [bit]
        | true =>
          simpa [bit] using (show rate w l i j k ≤ score a from
            neg_le_neg_iff.mp (hm (some j) (hs.2 j hj)))
      _ ≤ score a := by
        rw [← Finset.mul_sum]
        exact mul_le_of_le_one_right hn hs.1
  cases a with
  | none =>
    refine ⟨fun _ => false, by simp [rowOK, bit], fun s hs => ?_⟩
    simpa [value, bit, score] using bound s hs
  | some j =>
    refine ⟨fun m => decide (m = j), ?_, fun s hs => ?_⟩
    · simp [rowOK, bit, show 0 < l i j ∧ p j k = true from ha]
    · simpa [value, bit, score, mul_ite] using bound s hs

private theorem relaxedMin (h : ∃ p q, feasible w l u C p q) (z : V → V → O → ℝ) :
    ∃ p q, relaxed w l u C p q ∧
      ∀ s t, relaxed w l u C s t → L w l u z p q ≤ L w l u z s t := by
  classical
  obtain ⟨a,b,hab⟩ := h
  obtain ⟨⟨p,q⟩, hp, hm⟩ := minimize
    (fun r : X V O × Y V O => relaxed w l u C r.1 r.2)
    (fun r => L w l u z r.1 r.2) ⟨(a,b), hab.1⟩
  exact ⟨p,q,hp,fun s t => hm (s,t)⟩
end CacheProof

open CacheProof
theorem OMA.solution : type_of% @OMA.S_mo_291466_c2.main := by
  classical
  intro V O _ _ w l u C _ _
  refine ⟨partials w l u, ?_, ?_⟩
  · choose r hr hm using rows w l (O := O) (V := V)
    let R : X V O → Y V O := fun p i j k => r p i k j
    have improve (p : X V O) (q : Y V O) (h : feasible w l u C p q) :
        feasible w l u C p (R p) ∧ cost w l u p (R p) ≤ cost w l u p q := by
      obtain ⟨⟨hc, hs, hl, hg⟩, hx⟩ := h
      have dom (i : V) : gain w l u (localX p) (remoteY q) i ≤
          gain w l u (localX p) (remoteY (R p)) i := by
        unfold gain
        apply sub_le_sub _ le_rfl
        apply add_le_add le_rfl
        apply Finset.sum_le_sum
        intro k _
        apply hm p i k (fun j => q i j k)
        refine ⟨hs i k, fun j hj => ⟨hl i j k hj, ?_⟩⟩
        have hh := hx i j k
        by_contra hv
        norm_num [remoteY, localX, bit, hj, hv] at hh
      refine ⟨⟨⟨hc, fun i k => (hr p i k).1, fun i j k hj =>
        ((hr p i k).2 j hj).1, fun i => (hg i).trans_le (dom i)⟩, ?_⟩, ?_⟩
      · intro i j k
        by_cases hj : R p i j k = true
        · have hp := ((hr p i k).2 j hj).2
          simp [remoteY, localX, hj, hp, bit]
        · simp [remoteY, localX, hj, bit]
          split <;> norm_num
      · exact Finset.sum_le_sum fun i _ => neg_le_neg (Real.log_le_log (hg i) (dom i))
    refine ⟨R, fun p i k => ⟨hr p i k, hm p i k⟩, improve, ?_⟩
    rintro ⟨a,b,hab⟩
    obtain ⟨p,hp,hmin⟩ := minimize (fun s => feasible w l u C s (R s))
      (fun s => cost w l u s (R s)) ⟨a, (improve a b hab).1⟩
    exact ⟨p,hp,fun s t ht => (hmin s (improve s t ht).1).trans (improve s t ht).2⟩
  · intro h z hz
    obtain ⟨p,q,hpq,hmin⟩ := relaxedMin w l u C h z
    refine ⟨p,q,hpq,hmin,?_,?_⟩
    · intro s t ht
      apply (hmin s t ht.1).trans
      apply add_le_of_nonpos_right
      exact Finset.sum_nonpos fun i _ => Finset.sum_nonpos fun j _ =>
        Finset.sum_nonpos fun k _ => mul_nonpos_of_nonneg_of_nonpos (hz i j k)
          (sub_nonpos.mpr (ht.2 i j k))
    · intro μ
      obtain ⟨s,t,hst,hμ⟩ := relaxedMin w l u C h μ
      refine ⟨s,t,hst,hμ,(hμ p q hpq).trans ?_⟩
      simp only [L, lag, sub_mul, Finset.sum_sub_distrib]
      exact le_of_eq (by ring)
