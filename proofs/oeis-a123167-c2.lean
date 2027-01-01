import OMAStatements.S_oeis_a123167_c2

open OMA.S_oeis_a123167_c2 Real
namespace A123167
noncomputable section

def a := Real.sqrt 2 / 2
lemma ap : 0 < a := by unfold a; positivity
lemma sq : a ^ 2 = 1/2 := by
  unfold a
  rw [div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  norm_num

def p (x : ℝ) := 1/2 - x^2
def f (n : ℕ) (x : ℝ) := exp x * p x ^ n
def J (n : ℕ) := ∫ x in -a..a, f n x
lemma fc (n : ℕ) : Continuous (f n) := by unfold f p; fun_prop
lemma fi (n : ℕ) : IntervalIntegrable (f n) MeasureTheory.volume (-a) a :=
  (fc n).intervalIntegrable _ _
def F (n : ℕ) (x : ℝ) :=
  exp x * (p x ^ (n+1) + 2 * (n+1:ℝ) * x * p x ^ n)

lemma dp (x : ℝ) : HasDerivAt p (-2*x) x := by
  convert ((hasDerivAt_id' x).pow 2).const_sub (1/2 : ℝ) using 1
  all_goals try rfl
  all_goals norm_num

lemma df (n : ℕ) (x : ℝ) :
    HasDerivAt (F (n+1)) (f (n+2) x + 2*((n:ℝ)+2)*(2*n+3)*f (n+1) x -
      2*((n:ℝ)+1)*(n+2)*f n x) x := by
  convert (Real.hasDerivAt_exp x).mul (((dp x).pow (n+2)).add
    (((hasDerivAt_id' x).const_mul (2*((↑(n+1:ℕ):ℝ)+1))).mul ((dp x).pow (n+1)))) using 1
  all_goals try rfl
  simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply, show n+2-1 = n+1 by omega,
    Nat.add_sub_cancel, f, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, pow_succ, p]
  ring

lemma jp (n : ℕ) : 0 < J n := by
  have h := ap
  apply intervalIntegral.integral_pos (by linarith : -a < a) (fc n).continuousOn
  · intro x hx
    have hp : 0 ≤ p x := by
      unfold p
      nlinarith [sq, mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hx.1.le)]
    unfold f
    positivity
  · refine ⟨0, ⟨by linarith, by linarith⟩, ?_⟩
    simp only [f, p, zero_pow (by decide : 2 ≠ 0), sub_zero]
    positivity

lemma recJ (n : ℕ) :
    J (n+2) + 2*((n:ℝ)+2)*(2*n+3)*J (n+1) - 2*((n:ℝ)+1)*(n+2)*J n = 0 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := F (n+1)) (a := -a) (b := a)
    (f' := fun x => f (n+2) x + 2*((n:ℝ)+2)*(2*n+3)*f (n+1) x -
      2*((n:ℝ)+1)*(n+2)*f n x)
    (fun x _ => df n x)
    (((fi _).add ((fi _).const_mul _)).sub ((fi _).const_mul _))
  rw [intervalIntegral.integral_sub ((fi _).add ((fi _).const_mul _)) ((fi _).const_mul _),
    intervalIntegral.integral_add (fi _) ((fi _).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h
  simpa [F, p, neg_sq, sq, J] using h

lemma initJ : J 1 + 2 * J 0 = 2*a*(exp a + exp (-a)) := by
  have d (x : ℝ) : HasDerivAt (F 0) (f 1 x + 2 * f 0 x) x := by
    unfold F f
    convert (Real.hasDerivAt_exp x).mul ((dp x).add ((hasDerivAt_id' x).const_mul 2)) using 1
    all_goals try rfl
    any_goals funext y
    all_goals simp <;> ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := F 0) (a := -a) (b := a) (f' := fun x => f 1 x + 2*f 0 x)
    (fun x _ => d x) ((fi _).add ((fi _).const_mul _))
  rw [intervalIntegral.integral_add (fi _) ((fi _).const_mul _),
    intervalIntegral.integral_const_mul] at h
  unfold J
  rw [h]
  simp [F,p,sq]
  ring


def r (n : ℕ) := J (n+1) / (((n:ℝ)+1)*J n)
def T (n : ℕ) := 4*(n:ℝ)+2+r n

lemma rp (n : ℕ) : 0 < r n :=
  div_pos (jp _) (mul_pos (by positivity) (jp _))

lemma step (n : ℕ) : r n * T (n+1) = 2 := by
  have h := (jp n).ne'
  have g := (jp (n+1)).ne'
  unfold T r
  push_cast
  field_simp
  linarith [recJ n]

lemma small (n : ℕ) : r n < 1 := by
  have h : 2 < T (n+1) := by
    unfold T
    push_cast
    linarith [rp (n+1), Nat.cast_nonneg (α := ℝ) n]
  nlinarith [step n, rp n]

lemma base : c = T 0 := by
  have j : J 0 = exp a - exp (-a) := by
    simp only [J, f, pow_zero, mul_one]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => Real.hasDerivAt_exp x) (Real.continuous_exp.intervalIntegrable _ _)
  have e : exp (Real.sqrt 2) = exp a * exp a := by
    rw [← Real.exp_add, show a + a = Real.sqrt 2 by unfold a; ring]
  have u := Real.exp_pos a
  have v : 0 < exp a * exp a - 1 := by
    rw [← e]
    exact sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
  have g := jp 0
  calc
    c = 2*a*(exp a + exp (-a)) / J 0 := by
      unfold c
      rw [e, show Real.sqrt 2 = 2*a by unfold a; ring, j, Real.exp_neg]
      rw [j, Real.exp_neg] at g
      field_simp
    _ = T 0 := by
      rw [← initJ]
      simp only [T, r, Nat.cast_zero, zero_add, mul_zero, one_mul]
      field_simp
      ring
lemma evenFloor (k : ℕ) : ⌊T (2*k)⌋ = (8*(k:ℤ)+2) := by
  apply Int.floor_eq_iff.mpr
  unfold T
  push_cast
  constructor <;> linarith [rp (2*k), small (2*k)]

lemma oddFloor (k : ℕ) : ⌊T (2*k+1)/2⌋ = (4*(k:ℤ)+3) := by
  apply Int.floor_eq_iff.mpr
  unfold T
  push_cast
  constructor <;> linarith [rp (2*k+1), small (2*k+1)]

lemma nextOdd (k : ℕ) (h : tail (2*k) = T (2*k)) :
    tail (2*k+1) = T (2*k+1)/2 := by
  rw [tail, h, evenFloor, show T (2*k) - ((8*(k:ℤ)+2:ℤ):ℝ) = r (2*k) by
    unfold T; push_cast; ring]
  have := rp (2*k)
  field_simp
  linarith [step (2*k)]

lemma evenT (k : ℕ) : tail (2*k) = T (2*k) := by
  induction k with
  | zero => exact base
  | succ k ih =>
    rw [show 2*(k+1) = 2*k+1+1 by omega, tail, nextOdd k ih, oddFloor,
      show T (2*k+1)/2 - ((4*(k:ℤ)+3:ℤ):ℝ) = r (2*k+1)/2 by
        unfold T; push_cast; ring]
    have := rp (2*k+1)
    field_simp
    linarith [step (2*k+1)]

lemma cop (m n : ℕ) (h : n ∣ m+1) : Nat.Coprime m n := by
  apply Nat.Coprime.of_dvd_right h
  simp

lemma num (m n : ℕ) (hn : 0 < n) (h : Nat.Coprime m n) :
    ((m:ℚ)/n).num = (m:ℤ) := by
  simpa using Rat.num_div_eq_of_coprime (a := (m:ℤ)) (b := (n:ℤ))
    (by exact_mod_cast hn) (by simpa using h)

lemma numOdd (k : ℕ) :
    (4 / (↑(2*k+1:ℕ):ℚ) - 2 / (↑(2*k+1:ℕ):ℚ)^2).num = 8*(k:ℤ)+2 := by
  have h : Nat.Coprime (8*k+2) ((2*k+1)^2) := by
    apply Nat.Coprime.pow_right
    rw [show 8*k+2 = 2*(4*k+1) by omega]
    exact (Nat.coprime_two_left.mpr ⟨k, rfl⟩).mul_left
      (cop _ _ ⟨2, by omega⟩)
  rw [show (4 / (↑(2*k+1:ℕ):ℚ) - 2 / (↑(2*k+1:ℕ):ℚ)^2) =
    (↑(8*k+2:ℕ):ℚ) / ↑((2*k+1:ℕ)^2) by
      push_cast; field_simp; ring, num _ _ (by positivity) h]
  simp

lemma numEven (k : ℕ) :
    (4 / (↑(2*k+2:ℕ):ℚ) - 2 / (↑(2*k+2:ℕ):ℚ)^2).num = 4*(k:ℤ)+3 := by
  have h : Nat.Coprime (4*k+3) (2*(k+1)^2) := by
    apply Nat.Coprime.mul_right
    · exact (Nat.coprime_two_left.mpr ⟨2*k+1, by omega⟩).symm
    · exact (cop (4*k+3) (k+1) ⟨4, by omega⟩).pow_right _
  rw [show (4 / (↑(2*k+2:ℕ):ℚ) - 2 / (↑(2*k+2:ℕ):ℚ)^2) =
    (↑(4*k+3:ℕ):ℚ) / ↑(2*(k+1:ℕ)^2:ℕ) by
      push_cast; field_simp; ring, num _ _ (by positivity) h]
  simp

end
end A123167

open A123167 in
theorem OMA.solution : type_of% @OMA.S_oeis_a123167_c2.main := by
  intro n hn
  obtain ⟨k, hk | hk⟩ : ∃ k : ℕ, n = 2*k+1 ∨ n = 2*k+2 :=
    ⟨(n-1)/2, by omega⟩
  · subst n
    rw [Nat.add_sub_cancel, evenT, evenFloor, numOdd]
    refine ⟨rfl, ?_⟩
    unfold T
    push_cast
    linarith [rp (2*k)]
  · subst n
    rw [show 2*k+2-1 = 2*k+1 by omega, nextOdd k (evenT k), oddFloor, numEven]
    refine ⟨rfl, ?_⟩
    unfold T
    push_cast
    linarith [rp (2*k+1)]
