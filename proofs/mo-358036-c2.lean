import OMAStatements.S_mo_358036_c2

open OMA.S_mo_358036_c2 PiTensorProduct
open scoped TensorProduct

variable {k A M : Type} [CommRing k] [Ring A] [Algebra k A] [AddCommGroup M] [Module k M]

private theorem point_iff (a : A) (G : Series k A) : Point a G ↔ G = powers k a := by
  have hp : Point a (powers k a) := by
    refine ⟨?_, rfl, ?_⟩
    · unfold powers
      congr 1
      funext i
      exact Fin.elim0 i
    · intro p q
      rw [LinearEquiv.symm_apply_eq]
      have h := TensorPower.tprod_mul_tprod k (fun _ : Fin p => a) (fun _ : Fin q => a)
      rw [TensorPower.gMul_def] at h
      unfold powers
      rw [h]
      congr 1
      funext i
      refine Fin.addCases ?_ ?_ i <;> intro j <;> simp
  refine ⟨fun h => ?_, fun e => e.symm ▸ hp⟩
  funext n
  induction n with
  | zero => exact h.1.trans hp.1.symm
  | succ n ih =>
    apply (TensorPower.mulEquiv (R := k) (M := A) (n := n) (m := 1)).symm.injective
    rw [h.2.2 n 1, hp.2.2 n 1, ih, h.2.1, hp.2.1]

private theorem bar_iff (D : Data k A M) (a : A) :
    (∀ n, boundary D a n = 0) ↔ D.dA a + a*a = 0 := by
  constructor
  · intro h
    have e := congrArg (subsingletonEquiv (R := k) (s := fun _ => A) (0 : Fin 1)) (h 1)
    simp [boundary, unary, binary, before, sign,
      subsingletonEquiv_apply_tprod] at e
    exact neg_injective (by simpa [neg_add, add_comm] using e)
  · intro h n
    have ha : -D.dA a = a*a := by rw [eq_neg_of_add_eq_zero_left h, neg_neg]
    simp [boundary, unary, binary, before, sign, ha, Finset.sum_neg_distrib]

/- Push the bar boundary through the linear extension of the cochain.
The two terms belong to successive Hochschild equations. -/
private theorem cancelBar (D : Data k A M) (a : A) (h : ∀ n, boundary D a n = 0)
    (f : Cochains k A M) (n : ℕ) :
    binary (f n) (fun _ => 1) (fun _ => a) =
      -unary D (f n) (fun _ => 1) (fun _ => a) := by
  have e := congrArg (lift (f n)) (h n)
  apply eq_neg_of_add_eq_zero_left
  rw [add_comm]
  simpa only [boundary, unary, binary, map_add, map_sum, map_smul, lift.tprod, map_zero] using e

private theorem closedEval (D : Data k A M) (a : A) (ha : a ∈ D.GA 1)
    (h : ∀ n, boundary D a n = 0) (f : Cochains k A M)
    (hc : ∀ n (g : Fin n → ℤ) (x : Fin n → A), (∀ i, x i ∈ D.GA (g i)) →
        coboundary D f n g x = 0)
    (N : ℕ) (hf : f N = 0) :
    twisted D a (∑ n ∈ Finset.range N, f n (fun _ => a)) = 0 := by
  let v := fun n => f n (fun _ => a)
  let u := fun n => unary D (f n) (fun _ => 1) (fun _ => a)
  have partialSum (t : ℕ) :
      twisted D a (∑ n ∈ Finset.range t, v n) = u t - D.dM (v t) := by
    induction t with
    | zero =>
      have e := hc 0 (fun _ => 1) (fun _ => a) (fun _ => ha)
      rw [coboundary] at e
      have e' : D.dM (v 0) = u 0 := sub_eq_zero.mp e
      simp [twisted, e']
    | succ t ih =>
      have e := hc (t+1) (fun _ => 1) (fun _ => a) (fun _ => ha)
      rw [coboundary, cancelBar D a h f t] at e
      simp only [sub_self, Finset.sum_const_zero, show sign k 0 = 1 by simp [sign],
        one_smul, sub_neg_eq_add] at e
      change D.dM (v (t+1)) - u (t+1) + u t + D.l a (v t) - D.r (v t) a = 0 at e
      rw [Finset.sum_range_succ]
      unfold twisted at ih ⊢
      rw [map_add, map_add, map_add, LinearMap.add_apply]
      rw [← sub_eq_zero, ← e]
      rw [← sub_eq_zero] at ih
      calc
        _ = (D.dM (∑ n ∈ Finset.range t, v n) + D.l a (∑ n ∈ Finset.range t, v n)
            - D.r (∑ n ∈ Finset.range t, v n) a - (u t - D.dM (v t))) +
            (D.dM (v (t+1)) - u (t+1) + u t + D.l a (v t) - D.r (v t) a) := by abel
        _ = _ := by rw [ih, zero_add]
  exact (partialSum N).trans (by simp [v, u, hf, unary])

theorem OMA.solution : type_of% @OMA.S_mo_358036_c2.main := by
  intro k A M _ _ _ _ _ D a ha
  refine ⟨point_iff a, bar_iff D a, ?_⟩
  intro h G hG f hd N hf hc
  rw [(point_iff a G).mp hG]
  simp only [pairing, powers, lift.tprod]
  refine ⟨trivial, ?_, closedEval D a ha ((bar_iff D a).mpr h) f hc N (hf N le_rfl)⟩
  apply Submodule.sum_mem
  intro n _
  simpa using hd n (fun _ => 1) (fun _ => a) (fun _ => ha)
