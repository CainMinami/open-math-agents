import OMAStatements.S_mo_296239_c2

open OMA.S_mo_296239_c2
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [G.LocallyFinite]

private theorem expandVisits (t : ℕ) (S : Finset V) (v : V) :
    visits G t S v =
      (∑ i ∈ Finset.range (t+1), Q G ^ i) (1 : Values V) (S,v) := by
  induction t generalizing S v with
  | zero => simp [visits]
  | succ t ih =>
    rw [Finset.sum_range_succ', pow_zero, add_comm _ (1 : Module.End ℝ (Values V)), visits]
    simp_rw [pow_succ']
    rw [← Finset.mul_sum _ _ (Q G)]
    change 1 + _ = 1 + Q G ((∑ i ∈ Finset.range (t+1), Q G ^ i) (1 : Values V)) (S,v)
    simp_rw [ih]
    rfl

private theorem vanishes [Fintype V] (t : ℕ) (f : Values V) (S : Finset V) (v : V)
    (h : Fintype.card V < S.card + t) : (Q G ^ t) f (S,v) = 0 := by
  induction t generalizing S v with
  | zero => have := Finset.card_le_univ S; omega
  | succ t ih =>
    rw [pow_succ']
    change (∑ u ∈ G.neighborFinset v \ S,
      (G.degree v : ℝ)⁻¹ * (Q G ^ t) f (insert u S,u)) = 0
    apply Finset.sum_eq_zero
    intro u hu
    rw [ih, mul_zero]
    rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hu).2]
    omega

private theorem green {R : Type} [Ring R] (x : R) (n : ℕ) (h : x ^ n = 0) :
    Ring.inverse (1 - x) = ∑ i ∈ Finset.range n, x ^ i := by
  let u : Rˣ :=
    ⟨1 - x, ∑ i ∈ Finset.range n, x ^ i, by
      rw [← neg_sub, neg_mul, mul_geom_sum, h, zero_sub, neg_neg], by
      rw [← neg_sub, mul_neg, geom_sum_mul, h, zero_sub, neg_neg]⟩
  exact Ring.inverse_unit u

private theorem increasing (S : Finset V) (v : V) :
    Monotone fun t => visits G t S v := by
  apply monotone_nat_of_le_succ
  intro t
  induction t generalizing S v with
  | zero =>
    simp only [visits]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => by positivity)
  | succ t ih =>
    simp only [visits]
    exact add_le_add le_rfl (Finset.sum_le_sum fun u _ =>
      mul_le_mul_of_nonneg_left (ih (insert u S) u) (by positivity))

theorem OMA.solution : type_of% @OMA.S_mo_296239_c2.main := by
  intro V _ G _
  constructor
  · intro v
    unfold mean
    simp_rw [expandVisits]
  intro inst
  have nil : Q G ^ (Fintype.card V + 1) = 0 := by
    apply LinearMap.ext
    intro f
    funext p
    exact vanishes G _ f p.1 p.2 (by omega)
  have stable (t : ℕ) (ht : Fintype.card V ≤ t) (v : V) :
      visits G t {v} v = closed G v := by
    unfold closed
    rw [expandVisits, green (Q G) (t+1) (pow_eq_zero_of_le (Nat.succ_le_succ ht) nil)]
  refine ⟨nil, green (Q G) _ nil, ?_, fun t ht => ⟨stable t ht, ?_⟩⟩
  · intro v
    unfold mean
    apply le_antisymm
    · apply iSup_le
      intro t
      apply ENNReal.ofReal_le_ofReal
      rw [← stable (max t (Fintype.card V)) (le_max_right _ _) v]
      exact increasing G {v} v (le_max_left _ _)
    · rw [← stable (Fintype.card V) le_rfl v]
      exact le_iSup (fun t => ENNReal.ofReal (visits G t {v} v)) _
  · simp_rw [stable t ht]
