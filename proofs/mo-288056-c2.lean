import OMAStatements.S_mo_288056_c2

namespace OMA.S_mo_288056_c2

private def mass (μ : List ℕ) (q : ℚ) (ts : List Chain) : ℚ :=
  ((ts.filter fun t => t.2 = μ).map fun t => q / degreeProduct t).sum

private theorem branch (μ a : List ℕ) (q : ℚ) (ts : List Chain) :
    mass μ q (ts.map fun t => (a :: t.1, t.2)) =
      mass μ (q / (addable a).length) ts := by
  induction ts with
  | nil => simp [mass]
  | cons t ts ih =>
    unfold mass degreeProduct at *
    by_cases h : t.2 = μ <;>
      simp [h, ih, div_mul_eq_div_div]

private theorem splitMass (μ a : List ℕ) (q : ℚ) (n : ℕ) (is : List ℕ) :
    mass μ q (is.flatMap fun i =>
      (chains n (addBox a i)).map fun t => (a :: t.1, t.2)) =
    (is.map fun i => mass μ (q / (addable a).length) (chains n (addBox a i))).sum := by
  induction is with
  | nil => simp [mass]
  | cons i is ih =>
    rw [List.flatMap_cons, List.map_cons, List.sum_cons, ← ih, ← branch μ a]
    simp [mass]

private theorem expandWalk (μ : List ℕ) (n : ℕ) (d : List (List ℕ × ℚ)) :
    (((step^[n] d).filter fun p => p.1 = μ).map Prod.snd).sum =
    (d.map fun p => mass μ p.2 (chains n p.1)).sum := by
  induction n generalizing d with
  | zero =>
    simp only [Function.iterate_zero_apply]
    induction d with
    | nil => simp
    | cons p d ih =>
      by_cases h : p.1 = μ <;> simp [h, ih, chains, mass, degreeProduct]
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih]
    induction d with
    | nil => simp [step]
    | cons p d hd =>
      rw [List.map_cons, List.sum_cons, chains, splitMass, ← hd]
      simp [step, Function.comp_def]

end OMA.S_mo_288056_c2

open OMA.S_mo_288056_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_288056_c2.main := by
  intro n μ
  simpa [walkProb, tableaux, mass] using expandWalk μ n [([], 1)]
