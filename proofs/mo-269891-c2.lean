import OMAStatements.S_mo_269891_c2

open Polynomial Matrix OMA.S_mo_269891_c2
open scoped BigOperators

private lemma moment {N : ℕ} (a p : ℕ) (ha : a < N) :
    (∑ r : Fin N, (if r.val = a then (1 : ℂ) else 0) * (r.val : ℂ)^p) = (a : ℂ)^p := by
  rw [Finset.sum_eq_single (⟨a, ha⟩ : Fin N)]
  · simp
  · intro r _ hr
    simp [show r.val ≠ a from fun h => hr (Fin.ext h)]
  · simp

private lemma rowSum {N : ℕ} (d e b p : ℕ) (he : e < d) (hb : b + d < N) :
    (∑ r : Fin N, (if r.val ∈ Set.Icc b (b + d) then
      (X^d - X^e - 1 : ℂ[X]).coeff (r.val - b) else 0) * (r.val : ℂ)^p) =
    ∑ t : Fin 3, (weight t : ℂ) * (pick d e b t : ℂ)^p := by
  have h (r : Fin N) :
      (if r.val ∈ Set.Icc b (b + d) then
        (X^d - X^e - 1 : ℂ[X]).coeff (r.val - b) else 0) =
      (if r.val = b + d then (1 : ℂ) else 0) -
      (if r.val = b + e then 1 else 0) - (if r.val = b then 1 else 0) := by
    simp only [Set.mem_Icc, coeff_sub, coeff_X_pow, coeff_one]
    split_ifs <;> first | rfl | omega | ring
  simp only [h, sub_mul, Finset.sum_sub_distrib, moment _ _ hb,
    moment (N := N) (b + e) p (by omega), moment (N := N) b p (by omega)]
  norm_num [Fin.sum_univ_succ, pick, weight, show (2 : Fin 3) ≠ 1 by decide]
  ring

private lemma expandRows {N : ℕ} (u : Fin N → Fin 3 → ℕ) :
    (Matrix.of fun k l : Fin N =>
      ∑ t : Fin 3, (weight t : ℂ) * (u k t : ℂ)^l.val).det =
    ∑ w : Fin N → Fin 3, (∏ k, (weight (w k) : ℂ)) *
      differences (fun k => u k (w k)) := by
  let A := (Matrix.detRowAlternating (R := ℂ) (n := Fin N)).toMultilinearMap
  let rows (k : Fin N) (t : Fin 3) (l : Fin N) := (weight t : ℂ) * (u k t : ℂ)^l.val
  have h : (Matrix.of fun k l : Fin N =>
      ∑ t : Fin 3, (weight t : ℂ) * (u k t : ℂ)^l.val).det =
      A (fun k => ∑ t, rows k t) := by
    change _ = (Matrix.of fun k => ∑ t, rows k t).det
    congr 1
  rw [h, MultilinearMap.map_sum (α := fun _ => Fin 3) A rows]
  refine Finset.sum_congr rfl fun w _ => ?_
  let v : Fin N → ℂ := fun k => u k (w k)
  change (Matrix.of fun k l => (weight (w k) : ℂ) * vandermonde v k l).det = _
  rw [Matrix.det_mul_column, Matrix.det_vandermonde]
  rfl

theorem OMA.solution : type_of% @OMA.S_mo_269891_c2.main := by
  intro n s i j hs hj f g
  let v : Fin (n + i) → ℂ := fun k => k.val
  have hv : Function.Injective v := by
    intro a b h
    apply Fin.ext
    exact_mod_cast (show (a.val : ℂ) = b.val from h)
  have hd : differences (fun k : Fin (n + i) => k.val) = (vandermonde v).det := by
    rw [Matrix.det_vandermonde]
    rfl
  rw [hd, eq_div_iff (Matrix.det_vandermonde_ne_zero_iff.mpr hv),
    Polynomial.resultant, ← Matrix.det_transpose (f.sylvester g n i),
    ← Matrix.det_mul, ← expandRows (exponent n s i j)]
  congr 1
  ext k l
  rw [Matrix.mul_apply, Matrix.of_apply]
  induction k using Fin.addCases with
  | left a =>
    simp only [transpose_apply, sylvester, Matrix.of_apply, Fin.addCases_left,
      vandermonde_apply, v, exponent]
    exact rowSum i j a.val l.val hj (by omega)
  | right a =>
    simp only [transpose_apply, sylvester, Matrix.of_apply, Fin.addCases_right,
      vandermonde_apply, v, exponent]
    exact rowSum n s a.val l.val hs (by omega)
