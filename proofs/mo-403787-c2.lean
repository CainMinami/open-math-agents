import OMAStatements.S_mo_403787_c2

open OMA.S_mo_403787_c2

namespace DegreeProof

variable {n : ℕ}

private def steps (p : Paths n) (i : Fin (n/2)) (b : Bool) (s : Fin n) : Bool :=
  decide (p.val i b (s.val+1) = p.val i b s.val)

private theorem steps_inj : Function.Injective (steps (n := n)) := by
  intro p q he
  apply Subtype.ext
  funext i b s
  have aux (t : ℕ) (ht : t ≤ n) : p.val i b t = q.val i b t := by
    induction t with
    | zero => rw [p.property.1, q.property.1]
    | succ t ih =>
      have eq := congrFun (congrFun (congrFun he i) b) ⟨t, ht⟩
      simp only [steps, decide_eq_decide] at eq
      have := ih (by omega)
      rcases p.property.2.1 i b t with hp | hp <;>
        rcases q.property.2.1 i b t with hq | hq <;> omega
  by_cases hs : s ≤ n
  · exact aux s hs
  · have hr : radius n i ≤ n := Nat.sub_le _ _
    rw [p.property.2.2.1 i b s (by omega), q.property.2.2.1 i b s (by omega)]
    exact aux _ hr

private abbrev Bits (n : ℕ) := Fin (n/4) → Fin (n/8) → Bool

private def bit (u : Bits n) (i : Fin (n/2)) (k : ℕ) : Bool :=
  if hi : i.val < n/4 then
    if hk : k < n/8 then u ⟨i.val, hi⟩ ⟨k, hk⟩ else false
  else false

/- In each block of four steps, omit the second or third rise.
Over any displacement of at least two, even across different paths,
the height strictly increases. -/
private def rise (f : ℕ → Bool) (s : ℕ) : ℕ :=
  s - (s+1)/4 - (if s%4 = 2 ∧ f (s/4) = true then 1 else 0)

private theorem next_rise (f : ℕ → Bool) (s : ℕ) :
    rise f (s+1) = rise f s ∨ rise f (s+1) = rise f s + 1 := by
  unfold rise
  split_ifs <;> omega

private theorem gap (f g : ℕ → Bool) (s t : ℕ) (h : s+2 ≤ t) :
    rise f s < rise g t := by
  unfold rise
  split_ifs <;> omega

private def family (u : Bits n) : Paths n := by
  refine ⟨fun i _ s => rise (bit u i) (min s (radius n i)), ?_, ?_, ?_, ?_, ?_⟩
  · intros
    simp [rise]
  · intro i b s
    dsimp only
    by_cases h : s < radius n i
    · rw [min_eq_left (show s+1 ≤ radius n i by omega), min_eq_left h.le]
      exact next_rise _ _
    · left
      rw [min_eq_right (by omega), min_eq_right (by omega)]
  · intro i b s hs
    dsimp only
    rw [min_eq_right hs, min_self]
  · intro i
    rfl
  · intro i j hij b d hd
    dsimp only
    rw [min_eq_left (Nat.sub_le _ _), min_eq_left (Nat.sub_le _ _)]
    apply gap
    unfold radius at *
    omega

private theorem read_bit (u : Bits n) (i : Fin (n/4)) (k : Fin (n/8)) :
    (family u).val ⟨i.val, by omega⟩ false (4*k.val+2) =
    4*k.val+2 - k.val - (if u i k = true then 1 else 0) := by
  let j : Fin (n/2) := ⟨i.val, by omega⟩
  have h : 4*k.val+2 ≤ radius n j := by
    simp only [radius, j]
    omega
  change rise (bit u j) (min _ (radius n j)) = _
  rw [min_eq_left h]
  have hb : bit u j k.val = u i k := by simp [bit, j, i.isLt, k.isLt]
  unfold rise
  rw [show (4*k.val+2+1)/4 = k.val by omega,
    show (4*k.val+2)%4 = 2 by omega, show (4*k.val+2)/4 = k.val by omega, hb]
  simp

private theorem family_inj : Function.Injective (family (n := n)) := by
  intro u v h
  funext i k
  have eq := read_bit u i k
  rw [h, read_bit] at eq
  cases hu : u i k <;> cases hv : v i k <;> simp [hu, hv] at eq ⊢ <;> omega

theorem bounds (n : ℕ) : 2^(n-1 + (n/4)*(n/8)) ≤ soDegree n ∧
    soDegree n ≤ 2^(n-1 + (n/2)*2*n) := by
  let : Finite (Paths n) := Finite.of_injective steps steps_inj
  have lo := Nat.card_le_card_of_injective family (family_inj (n := n))
  have hi := Nat.card_le_card_of_injective steps (steps_inj (n := n))
  simp only [Bits, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, ← pow_mul] at lo hi
  rw [soDegree, pow_add, pow_add]
  constructor
  · apply Nat.mul_le_mul_left
    rw [Nat.mul_comm]
    exact lo
  · apply Nat.mul_le_mul_left
    rw [Nat.mul_comm _ n, Nat.mul_comm (n/2) 2, ← mul_assoc]
    exact hi

open Filter

private theorem bounded_constant {m : ℕ} (p : MvPolynomial (Fin m) ℝ)
    (hp : ∀ x, |MvPolynomial.eval x p| ≤ 1) :
    p = MvPolynomial.C (MvPolynomial.eval 0 p) := by
  apply MvPolynomial.funext
  intro x
  let g := fun i => Polynomial.C (x i) * Polynomial.X
  let q : Polynomial ℝ := MvPolynomial.eval₂ Polynomial.C g p
  have line (t : ℝ) : q.eval t = MvPolynomial.eval (fun i => x i * t) p := by
    change Polynomial.evalRingHom t (MvPolynomial.eval₂ Polynomial.C g p) = _
    rw [MvPolynomial.eval₂_comp_left]
    have hc : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id ℝ := by
      ext a
      simp
    have hg : (Polynomial.evalRingHom t) ∘ g = fun i => x i * t := by
      funext i
      simp [g]
    rw [hc, hg]
    rfl
  have hd : q.degree ≤ 0 := by
    apply q.isBoundedUnder_abs_atTop_iff.mp
    refine ⟨1, eventually_map.mpr (Eventually.of_forall fun t => ?_)⟩
    change |q.eval t| ≤ 1
    rw [line]
    exact hp _
  have h : q.eval 1 = q.eval 0 := by
    rw [Polynomial.eq_C_of_degree_le_zero hd, Polynomial.eval_C, Polynomial.eval_C]
  rw [line, line] at h
  simpa [Pi.zero_def] using h

private theorem impossible (k D : ℕ) : ¬ CanParametrize ℝ (k+2) D := by
  rintro ⟨m, p, _, ortho, surj⟩
  have bound (x : Fin m → ℝ) : |MvPolynomial.eval x (p 0 0)| ≤ 1 := by
    let A := p.map (MvPolynomial.eval x)
    have hs : (∑ i, A i 0 * A i 0) = 1 := by
      have hx : A.transpose * A = 1 := (ortho x).1
      simpa [Matrix.mul_apply] using congrArg (fun B => B 0 0) hx
    have h := Finset.single_le_sum (f := fun i => A i 0 * A i 0)
      (fun i _ => mul_self_nonneg _) (Finset.mem_univ (0 : Fin (k+2)))
    rw [hs] at h
    change |A 0 0| ≤ 1
    rw [abs_le]
    constructor <;> nlinarith
  have hc := bounded_constant _ bound
  let d : Fin (k+2) → AlgebraicClosure ℝ := fun i => if i.val < 2 then -1 else 1
  have orth : (Matrix.diagonal d).transpose * Matrix.diagonal d = 1 := by
    rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    have hd : (fun i => d i * d i) = fun _ => (1 : AlgebraicClosure ℝ) := by
      funext i
      unfold d
      split <;> simp
    rw [hd, Matrix.diagonal_one]
  have det : (Matrix.diagonal d).det = 1 := by
    rw [Matrix.det_diagonal, Fin.prod_univ_succ, Fin.prod_univ_succ]
    simp [d]
  obtain ⟨x, hx⟩ := surj 1 (by simp) (by simp)
  obtain ⟨y, hy⟩ := surj _ orth det
  have eq : (1 : Matrix (Fin (k+2)) (Fin (k+2)) (AlgebraicClosure ℝ)) 0 0 = Matrix.diagonal d 0 0 := by
    rw [← hx, ← hy, Matrix.map_apply, Matrix.map_apply, hc,
      MvPolynomial.eval₂_C, MvPolynomial.eval₂_C]
  norm_num [d] at eq

end DegreeProof

theorem OMA.solution : type_of% @OMA.S_mo_403787_c2.main := by
  refine ⟨DegreeProof.bounds, ℝ, inferInstance, inferInstance, ?_⟩
  intro n hn D
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hn
  rw [hk, Nat.add_comm]
  exact DegreeProof.impossible k D
