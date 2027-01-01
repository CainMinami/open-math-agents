import OMAStatements.S_mo_334778_c2

namespace OMA.S_mo_334778_c2

variable {N : ℕ}

private theorem entry (M : ℕ) (β : Fin N → ℂ) (θ : Fin N → Fin N → ℝ)
    (hs : ∀ i j, θ i j = θ j i) (hd : ∀ i, θ i i = 0) (i j : Fin N) :
    phaseMatrix N M β θ i j = edge M β θ i j := by
  have ht : θ (min i j) (max i j) = θ i j := by
    rcases le_total i j with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h, hs j i]
  unfold phaseMatrix edge
  rw [Matrix.diagonal_mul, Matrix.of_apply, ht]
  let q := Complex.exp (-Complex.I * Real.pi * θ i j)
  have hp (m : ℕ) :
      Complex.exp (-(m : ℂ) * Complex.I * Real.pi * θ i j) = q ^ m := by
    unfold q
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  simp only [hp]
  change β i * (∑ m ∈ Finset.range M, q ^ m) =
    β i * (if i = j ∨ q = 1 then (M : ℂ) else (q ^ M - 1) / (q - 1))
  by_cases h : q = 1
  · simp [h]
  · have hij : i ≠ j := by
      rintro rfl
      exact h (by simp [q, hd])
    simp [hij, h, geom_sum_eq h]

private theorem paths (A : Matrix (Fin N) (Fin N) ℂ) (w : Fin N → Fin N → ℂ)
    (hw : ∀ i j, A i j = w i j) (n : ℕ) (i j : Fin N) :
    (A ^ (n + 1)) i j =
      ∑ v : Fin n → Fin N,
        let l := List.ofFn v
        (List.zipWith w (i :: l) (l ++ [j])).prod := by
  induction n generalizing i with
  | zero => simp [hw]
  | succ n ih =>
    let e := Fin.consEquiv (n := n) (fun _ => Fin N)
    have he (a : Fin N) (v : Fin n → Fin N) :
        List.ofFn (e (a, v)) = a :: List.ofFn v := by
      rw [List.ofFn_succ]
      simp [e, Fin.consEquiv]
    rw [pow_succ', Matrix.mul_apply, ← Equiv.sum_comp e, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hw, ih, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [he, List.cons_append, List.zipWith_cons_cons, List.prod_cons]

end OMA.S_mo_334778_c2

open OMA.S_mo_334778_c2

theorem OMA.solution : type_of% @OMA.S_mo_334778_c2.main := by
  intro N M k β θ hk hs hd
  cases k with
  | zero => omega
  | succ n =>
    unfold Matrix.trace
    refine Finset.sum_congr rfl fun i _ => ?_
    exact paths _ _ (entry M β θ hs hd) n i i
