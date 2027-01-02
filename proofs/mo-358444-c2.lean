import OMAStatements.S_mo_358444_c2

noncomputable section
open Polynomial Filter Topology
namespace OMA.S_mo_358444_c2
variable {n : ℕ} {s : Fin n → Site} {a : Site → ℝ}
  {N K : Matrix (Fin n) (Fin n) Poly} {d : Poly}

private lemma liftEq (ht : Transcendental ℤ Real.pi) {p q : Poly} (h : value p = value q) : p = q :=
  (transcendental_iff_injective.mp ht) h

private lemma harmonic {P : Matrix (Fin n) (Fin n) ℝ} (hr : Returns s P)
    (i : Fin n) (f : Site → ℝ) (hb : ∃ M : ℝ, ∀ x, |f x| ≤ M)
    (hf : ∀ x, x ∉ Set.range s → step f x = f x) :
    (∑ j, P i j * f (s j)) = step f (s i) := by
  have he (m : ℕ) : stopped s f m = f := by
    induction m with
    | zero => rfl
    | succ m ih =>
      funext x
      simp only [stopped, ih]
      split
      · rfl
      · exact hf x ‹_›
  have h := hr i f hb
  simp_rw [he] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

private def R (N : Matrix (Fin n) (Fin n) Poly) (d : Poly) (i j : Fin n) :=
  N i j - if i = j then d else 0

private lemma row (ht : Transcendental ℤ Real.pi) (h : Represents s N d) (i : Fin n) :
    ∑ j, R N d i j = 0 := by
  have e := harmonic h.2.2 i (fun _ => 1) ⟨1, by simp⟩ (by intros; norm_num [step])
  simp only [Matrix.of_apply, mul_one, ← Finset.sum_div] at e
  norm_num [step] at e
  simp only [R, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  apply sub_eq_zero.mpr
  apply liftEq ht
  simp only [value, map_sum]
  exact (div_eq_iff h.1).mp e |>.trans (one_mul _)

/-- Apply the stopped walk to a difference of potential columns. The
Poisson sources produce the factor X after clearing the denominator. -/
private lemma equation (ht : Transcendental ℤ Real.pi) (hs : Function.Injective s) (ha : Potential a)
    (h : Represents s N d) (hk : ∀ i j, value (K i j) = Real.pi * a (s i - s j))
    (i j k : Fin n) :
    ∑ l, R N d i l * (K l j - K l k) =
      X * d * ((if i = j then 1 else 0) - (if i = k then 1 else 0)) := by
  let f := fun x => a (x - s j) - a (x - s k)
  have ef (x : Site) : step f x = f x +
      ((if x = s j then 1 else 0) - (if x = s k then 1 else 0)) := by
    have eq : step f x = step (fun z => a (z - s j)) x - step (fun z => a (z - s k)) x := by
      unfold step f
      ring
    rw [eq, ha.2.1, ha.2.1]
    unfold f
    ring
  have e := harmonic h.2.2 i f (ha.2.2 _ _) (by
    intro x hx
    rw [ef, if_neg (show x ≠ s j from fun t => hx ⟨j,t.symm⟩),
      if_neg (show x ≠ s k from fun t => hx ⟨k,t.symm⟩)]
    ring)
  simp only [ef, hs.eq_iff] at e
  simp only [Matrix.of_apply, div_mul_eq_mul_div, ← Finset.sum_div] at e
  have e' := (div_eq_iff h.1).mp e
  simp only [R, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
  apply liftEq ht
  unfold value at hk e' ⊢
  simp only [map_sub, map_sum, map_mul, hk, aeval_X, apply_ite (aeval (R := ℤ) Real.pi),
    map_one, map_zero, ← mul_sub]
  unfold f at e'
  simp_rw [mul_left_comm _ Real.pi, ← Finset.mul_sum]
  rw [e']
  ring

private lemma criterion (ht : Transcendental ℤ Real.pi) (hs : Function.Injective s) (ha : Potential a)
    (h : Represents s N d) (sym : K.IsSymm)
    (hk : ∀ i j, value (K i j) = Real.pi * a (s i - s j)) :
    AtIdentity N d ↔ Nondegenerate K := by
  have eqn := equation ht hs ha h hk
  constructor
  · intro hid w hw hker i
    have hz (l : Fin n) : (R N d i l).eval 0 = 0 := by
      unfold AtIdentity at hid
      by_cases t : i = l <;> simp [R, hid, t]
    -- At identity R(0) vanishes. Differentiating gives an inverse
    -- on zero-sum charges, up to the nonzero scalar d(0).
    let u := fun l => (derivative (R N d i l)).eval 0
    have hu : ∑ l, u l = 0 := by
      have t := congrArg (fun p : Poly => (derivative p).eval 0) (row ht h i)
      simpa [derivative_sum, eval_finsetSum] using t
    have hd (j : Fin n) :
        ∑ l, u l * ((K l j).eval 0 - (K l i).eval 0) =
          d.eval 0 * ((if i = j then 1 else 0) - 1) := by
      have t := congrArg (fun p : Poly => (derivative p).eval 0) (eqn i j i)
      by_cases hij : i = j <;>
        simpa [derivative_sum, derivative_mul, eval_finsetSum, hz, hij, u] using t
    have hm (l : Fin n) :
        ∑ j, w j * ((K l j).eval 0 - (K l i).eval 0) =
        ∑ j, w j * (K j i).eval 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw, zero_mul, sub_zero]
      have t := hker l i
      simp only [mul_sub, Finset.sum_sub_distrib, sub_eq_zero] at t
      rw [← t]
      exact Finset.sum_congr rfl fun j _ => by rw [sym.apply j l]
    have tt : d.eval 0 * w i = 0 := by
      calc
        _ = ∑ j, w j * (d.eval 0 * ((if i = j then 1 else 0) - 1)) := by
          simp [mul_sub, Finset.sum_sub_distrib, mul_ite, ← Finset.sum_mul, hw]
          ring
        _ = ∑ l, u l * (∑ j, w j * ((K l j).eval 0 - (K l i).eval 0)) := by
          simp_rw [← hd, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => by ring
        _ = 0 := by simp_rw [hm, ← Finset.sum_mul, hu, zero_mul]
    exact (mul_eq_zero.mp tt).resolve_left h.2.1
  · intro nd i j
    -- At zero every row of R lies in the radical of the restricted form.
    have h0 := nd (fun l => (R N d i l).eval 0)
      (by simpa [eval_finsetSum] using congrArg (eval 0) (row ht h i))
      (by
        intro b c
        simpa [eval_finsetSum] using congrArg (eval 0) (eqn i b c)) j
    by_cases e : i = j <;> simpa [R, e, sub_eq_zero] using h0
end OMA.S_mo_358444_c2

open OMA.S_mo_358444_c2

private def threeKernel : Matrix (Fin 3) (Fin 3) Poly :=
  !![0, X, 4; X, 0, 8-X; 4, 8-X, 0]

private lemma threeKernel_nd : Nondegenerate threeKernel := by
  intro w hw he i
  have entry (i j : Fin 3) :
      eval 0 (threeKernel i j) =
        if i = 2 then (if j = 0 then 4 else if j = 1 then 8 else 0)
        else if j = 2 then (if i = 0 then 4 else 8) else 0 := by
    fin_cases i <;> fin_cases j <;>
      norm_num [threeKernel, eval_ofNat, Fin.ext_iff]
  have h1 := he 0 1
  have h2 := he 0 2
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  norm_num [Fin.sum_univ_three, entry, h02, h12, Ne.symm h02, Ne.symm h12] at hw h1 h2
  fin_cases i <;> simp <;> omega

theorem OMA.solution : type_of% @OMA.S_mo_358444_c2.main := by
  intro ht
  refine ⟨fun _ _ hs _ ha _ _ _ h sym hk => criterion ht hs ha h sym hk, ?_, ?_⟩
  · intro a ha N d h hsymm hv
    have h00 : a (0,0) = 0 := ha.1
    have h10 : a (1,0) = 1 := by
      have e := ha.2.1 (0,0) 0
      norm_num [step, Prod.mk_add_mk, h00] at e
      have r := (hsymm 1 0).1
      have t := (hsymm 0 1).1
      norm_num at r t
      linarith [(hsymm 1 0).2]
    have h21 : Real.pi * a (2,1) = 8 - Real.pi := by
      have e := ha.2.1 (1,1) 0
      norm_num [step, Prod.mk_add_mk, (hsymm 2 1).2, (hsymm 1 0).2, h10] at e
      linarith [congrArg (fun x => Real.pi * x) e]
    let K := threeKernel
    have hs : Function.Injective triple := by
      intro i j
      fin_cases i <;> fin_cases j <;> decide
    have sym : K.IsSymm := by
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    have hk : ∀ i j, value (K i j) = Real.pi * a (triple i - triple j) := by
      intro i j
      have r := (hsymm 1 0).1
      norm_num at r
      fin_cases i <;> fin_cases j <;>
        norm_num [value, K, threeKernel, map_ofNat, triple, Prod.mk_sub_mk, ha.1, h10, hv, h21,
          r, (hsymm 1 1).1, (hsymm 2 1).1]
    apply (criterion ht hs ha h sym hk).mpr
    exact threeKernel_nd
  · rintro ⟨N,d,h,hid⟩
    let f : Site → ℝ := fun x => if x = (0,0) then 1 else 0
    have hb : ∃ M : ℝ, ∀ x, |f x| ≤ M := by
      refine ⟨1, fun x => ?_⟩
      unfold f
      split <;> norm_num
    have he (m : ℕ) (i : Fin 5) : stopped cross f m (cross i) = f (cross i) := by
      cases m with
      | zero => rfl
      | succ m => simp [stopped]
    have hz (m : ℕ) : step (stopped cross f m) (cross 0) = 0 := by
      change (stopped cross f m (cross 1) + stopped cross f m (cross 2) +
        stopped cross f m (cross 3) + stopped cross f m (cross 4)) / 4 = 0
      simp_rw [he]
      change (f (1,0) + f (-1,0) + f (0,1) + f (0,-1)) / 4 = 0
      norm_num [f]
    have t := h.2.2 0 f hb
    simp_rw [hz] at t
    have e := tendsto_nhds_unique t tendsto_const_nhds
    norm_num [Fin.sum_univ_succ, cross, f, div_eq_zero_iff, h.1] at e
    have z : N 0 0 = 0 := liftEq ht (by simpa [value] using e)
    exact h.2.1 (by simpa [z] using (hid 0 0).symm)
