import OMAStatements.S_mo_81741_c2

open scoped Matrix ComplexConjugate
open OMA.S_mo_81741_c2

namespace MatchProof

variable {n : ℕ}

private lemma traceE (A : Mat n) : energy A = (A * Aᴴ).trace.re := by
  simp [energy, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum,
    Complex.mul_conj]

private lemma preserve (Q B : Mat n) (h : Q * Qᴴ = 1) :
    energy (Q * B * Qᵀ) = energy B := by
  have h' : Qᴴ * Q = 1 := mul_eq_one_comm.mp h
  have ht : Qᵀ * Qᵀᴴ = 1 := by
    rw [Matrix.transpose_conjTranspose, ← Matrix.conjTranspose_transpose,
      ← Matrix.transpose_mul, h', Matrix.transpose_one]
  rw [traceE, traceE, Matrix.conjTranspose_mul, ← Matrix.mul_assoc,
    Matrix.mul_assoc (Q * B), ht, Matrix.mul_one, Matrix.conjTranspose_mul,
    ← Matrix.mul_assoc, Matrix.trace_mul_cycle, ← Matrix.mul_assoc, h', Matrix.one_mul]

private lemma entry (B : Mat n) (p : Perm n) (i j : Fin n) :
    orbit B p i j = B (p i) (p j) := by
  unfold orbit
  rw [← Matrix.transpose_transpose (p.permMatrix ℂ * B * _),
    Matrix.transpose_mul, Matrix.transpose_transpose]
  simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul,
    Matrix.transpose_apply, Matrix.submatrix_apply, id_eq]

private lemma triangle (f : Fin n → Fin n → ℝ) (hf : ∀ i j, f i j = f j i) :
    (∑ i, ∑ j, if i < j then 2 * f i j else if i = j then f i j else 0) =
      ∑ i, ∑ j, f i j := by
  let g := fun i j => if i < j then 2 * f i j else if i = j then f i j else 0
  change (∑ i, ∑ j, g i j) = _
  have h : (∑ i, ∑ j, g i j) + (∑ j, ∑ i, g i j) = 2 * ∑ i, ∑ j, f i j := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases lt_trichotomy i j with a | a | a
    · simp [g, a, a.not_gt, a.ne']
    · subst j
      simp [g, two_mul]
    · simp [g, a, a.not_gt, a.ne', hf i j]
  rw [Finset.sum_comm (f := fun j i => g i j)] at h
  linarith only [h]

private lemma formula (Q B : Mat n) (hu : Q * Qᴴ = 1) (hs : Bᵀ = B)
    (p : Perm n) :
    energy (Q * B * Qᵀ - orbit B p) =
      2 * (energy B - weight (Q * B * Qᵀ) B p) := by
  let T := Q * B * Qᵀ
  have ht : Tᵀ = T := by simp [T, Matrix.transpose_mul, hs, Matrix.mul_assoc]
  have hp : energy (orbit B p) = energy B := by
    apply preserve
    rw [Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul, inv_mul_cancel,
      Matrix.permMatrix_one]
  have hw : weight T B p = ∑ i, ∑ j, (T i j * conj (orbit B p i j)).re := by
    simp only [entry]
    apply triangle (fun i j => (T i j * conj (B (p i) (p j))).re)
    intro i j
    have t : T i j = T j i := congrArg (fun A : Mat n => A j i) ht
    have b : B (p i) (p j) = B (p j) (p i) :=
      congrArg (fun A : Mat n => A (p j) (p i)) hs
    rw [t, b]
  have he : energy (T - orbit B p) = energy T + energy (orbit B p) - 2 * weight T B p := by
    rw [hw]
    simp only [energy, Matrix.sub_apply, Complex.normSq_sub, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hp, show energy T = energy B from preserve Q B hu] at he
  change energy (T - orbit B p) = 2 * (energy B - weight T B p)
  linarith only [he]

private lemma scan {α : Type} (w : α → ℝ) (l : List α) (a : α) :
    let b := l.foldl (fun p q => if w p < w q then q else p) a
    w a ≤ w b ∧ ∀ x ∈ l, w x ≤ w b := by
  induction l generalizing a with
  | nil => simp
  | cons c l ih =>
    let d := if w a < w c then c else a
    have hd : w a ≤ w d ∧ w c ≤ w d := by
      unfold d
      split <;> constructor <;> grind
    obtain ⟨ha,hb⟩ := ih d
    simp only [List.foldl_cons, List.mem_cons]
    refine ⟨hd.1.trans ha, fun x hx => ?_⟩
    rcases hx with rfl | h
    · exact hd.2.trans ha
    · exact hb x h

private lemma best (Q B : Mat n) (hu : Q * Qᴴ = 1) (hs : Bᵀ = B) :
    let T := Q * B * Qᵀ
    let p := project T B
    energy (T - orbit B p) = 2 * (energy B - weight T B p) ∧
    (∀ q, energy (T - orbit B p) ≤ energy (T - orbit B q)) ∧
    (∀ q, (∀ r, energy (T - orbit B q) ≤ energy (T - orbit B r)) ↔
      weight T B q = weight T B p) := by
  intro T p
  have h (q : Perm n) : weight T B q ≤ weight T B p :=
    (scan (weight T B) Finset.univ.toList 1).2 q (by simp)
  have f (q : Perm n) : energy (T - orbit B q) = 2 * (energy B - weight T B q) :=
    formula Q B hu hs q
  refine ⟨f p, fun q => ?_, fun q => ⟨fun k => ?_, fun k r => ?_⟩⟩
  · linarith only [f p, f q, h q]
  · linarith only [f q, f p, k p, h q]
  · linarith only [f q, f r, k, h r]

private lemma two (q : Perm 2) : q = 1 ∨ q = Equiv.swap 0 1 := by
  have h : ∀ a b : Fin 2, a ≠ b → (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by decide
  rcases h (q 0) (q 1) (q.injective.ne (by decide)) with ⟨a,b⟩ | ⟨a,b⟩
  · left
    ext i
    fin_cases i <;> simp [a,b]
  · right
    ext i
    fin_cases i <;> simp [a,b]

end MatchProof

open MatchProof

theorem OMA.solution : type_of% @OMA.S_mo_81741_c2.main := by
  refine ⟨fun _ Q B hu hs => best Q B hu hs, ?_⟩
  let Q : Mat 2 := !![Complex.I, 0; 0, 1]
  let B : Mat 2 := !![2, 0; 0, 1]
  let s : Perm 2 := Equiv.swap 0 1
  have hu : Q * Qᴴ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Q, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  have hs : Bᵀ = B := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  refine ⟨Q, B, hu, hs, ?_⟩
  intro T p
  have ht : T = !![-2, 0; 0, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [T, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply] <;>
      norm_num [Q, B, mul_right_comm Complex.I (2 : ℂ) Complex.I]
  have hm : s.permMatrix ℂ = !![0, 1; 1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [s, Equiv.Perm.permMatrix, PEquiv.toMatrix, Equiv.toPEquiv_apply]
  have h0 : orbit B 1 = B := by simp [orbit]
  have h1 : orbit B s = !![1, 0; 0, 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [orbit, hm, B, Matrix.mul_apply, Fin.sum_univ_two]
  have d0 : energy (T - B) = 16 := by
    norm_num [ht, energy, B, Fin.sum_univ_two, Complex.normSq_apply]
  have d1 : energy (T - orbit B s) = 10 := by
    norm_num [ht, h1, energy, Fin.sum_univ_two, Complex.normSq_apply]
  refine ⟨?_, ?_, ?_⟩
  · intro q hq
    have eq : q = s := (two q).resolve_left hq
    rw [eq, hm]
    norm_num [Q, energy, Fin.sum_univ_two, Complex.normSq_apply, Matrix.one_apply]
  · have h : energy (T - orbit B p) ≤ energy (T - orbit B s) := (best Q B hu hs).2.1 s
    linarith only [h, d0, d1]
  · intro q
    rcases two q with e | e
    · refine ⟨s, ?_⟩
      rw [e, h0, d1, d0, h1]
      norm_num [energy, B, Fin.sum_univ_two, Complex.normSq_apply]
    · change q = s at e
      refine ⟨1, ?_⟩
      rw [e, h0, d1, d0, h1]
      norm_num [energy, B, Fin.sum_univ_two, Complex.normSq_apply]
