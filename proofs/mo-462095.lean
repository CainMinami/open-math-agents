import OMAStatements.S_mo_462095

/-!
Six colors suffice. The slope below uses the smaller root of 19r²−9r+1.
The discriminant five gives a large separation bound for long blocks,
while the first four possible lengths can be excluded by an interval.
-/

private lemma separation (l : ℕ) (hl : 2 ≤ l) (z : ℤ) :
    let r : ℝ := (9-Real.sqrt 5)/38
    1/3 ≤ |r*l-z| * (l-1 : ℝ) := by
  intro r
  let d : ℝ := r*l-z
  have h : (2 : ℝ) ≤ l := by exact_mod_cast hl
  have sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have lo : 11/5 < Real.sqrt 5 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hi : Real.sqrt 5 < 9/4 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  by_contra! small
  change |d| * (l-1 : ℝ) < 1/3 at small
  have a : |d| < 1/3 := by nlinarith [abs_nonneg d]
  by_cases short : (l:ℝ) ≤ 5
  · have rlo : 17/100 < r := by dsimp [r]; linarith
    have rhi : r < 9/50 := by dsimp [r]; linarith
    have zp : 0 < (z:ℝ) := by
      have := (abs_lt.mp a).2
      dsimp [d] at this
      nlinarith
    have zn : (z:ℝ) < 1 := by
      have q := neg_le_abs d
      dsimp [d] at q
      nlinarith only [small, mul_le_mul_of_nonneg_right q (by linarith : 0 ≤ (l:ℝ)-1),
        mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr short),
        mul_le_mul_of_nonneg_right rhi.le (by nlinarith : 0 ≤ (l:ℝ)*(l-1)),
        h,short]
    have : 0 < z := by exact_mod_cast zp
    have : z < 1 := by exact_mod_cast zn
    omega
  have h6 : (6 : ℝ) ≤ l := by exact_mod_cast (show 6 ≤ l by
    have : ¬ l ≤ 5 := by exact_mod_cast short
    omega)
  have b : |d| < 1/15 := by nlinarith [abs_nonneg d]
  have size : 0 < 19*d+Real.sqrt 5*l ∧ 19*d+Real.sqrt 5*l < 3*((l:ℝ)-1) := by
    have := abs_lt.mp b
    constructor <;> nlinarith
  let D : ℤ := 19*z^2-9*l*z+l^2
  have eq : (D:ℝ) = d*(19*d+Real.sqrt 5*l) := by
    dsimp only [D,d,r]
    push_cast
    linear_combination ((l:ℝ)^2/76)*sq
  have lt : |(D:ℝ)| < 1 := by
    rw [eq,abs_mul,abs_of_pos size.1]
    nlinarith only [small,mul_le_mul_of_nonneg_left size.2.le (abs_nonneg d)]
  have dz : D = 0 := by have := abs_lt.mp (by exact_mod_cast lt : |D| < 1); omega
  rw [dz,Int.cast_zero] at eq
  have de := (mul_eq_zero.mp eq.symm).resolve_right size.1.ne'
  apply (show Irrational (Real.sqrt 5) by norm_num).ne_rational (9*l-38*z) l
  push_cast
  apply (eq_div_iff (by linarith : (l:ℝ) ≠ 0)).mpr
  dsimp only [d,r] at de
  linarith

-- The difference and telescoping argument adapts the accepted answer and its original Lean proof.
-- Source: https://mathoverflow.net/a/516794
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/63b2f6bdf8487ca046dd2d9c7dd6fb72ce177ca4/proofs/mo-462095.lean#L11-L84 (via LTS Wiki)
theorem OMA.solution : type_of% @OMA.S_mo_462095.main := by
  intro h
  let r : ℝ := (9-Real.sqrt 5)/38
  let f (n : ℕ) : ℝ := 3*r*n
  let c (n : ℕ) : Fin 6 := ⟨(⌊f n⌋ % 6).toNat,by omega⟩
  obtain ⟨l,hl,a,step,col⟩ := h 6 c
  let Z (i : ℕ) := (⌊f (a (i+l))⌋ - ⌊f (a i)⌋) / 6
  let e (i : ℕ) := f (a (i+l)) - f (a i) - 6*(Z i:ℝ)
  have small (i : ℕ) (hi : i < l) : |e i| < 1 := by
    have he := congrArg Fin.val (col i hi)
    dsimp only [c] at he
    have diff : 6*(Z i:ℝ) = ⌊f (a (i+l))⌋ - (⌊f (a i)⌋:ℝ) := by
      exact_mod_cast (show 6*Z i = ⌊f (a (i+l))⌋ - ⌊f (a i)⌋ by unfold Z; omega)
    dsimp only [e]
    rw [diff]
    exact abs_lt.mpr ⟨by linarith [Int.floor_le (f (a (i+l))),Int.lt_floor_add_one (f (a i))],
      by linarith [Int.floor_le (f (a i)),Int.lt_floor_add_one (f (a (i+l)))]⟩
  let jump (i : ℕ) := (a (i+1):ℝ)-a i
  have law (i : ℕ) (hi : i+1 < 2*l) : jump i = jump 0 + 2*i := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hs : (a i:ℝ)+a (i+2) = 2*(a (i+1):ℝ)+2 := by exact_mod_cast step i hi
      have := ih (by omega)
      dsimp [jump] at this ⊢
      push_cast
      linarith
  let m (i : ℕ) := Z (i+1) - Z i
  have delta (i : ℕ) (hi : i+1 < l) :
      e (i+1)-e i = 6*(r*l-m i) := by
    have hd : (a (i+1+l):ℝ)-a (i+l) - jump i = 2*l := by
      rw [show i+1+l=i+l+1 by omega]
      change jump (i+l) - jump i = _
      rw [law (i+l) (by omega), law i (by omega), Nat.cast_add]
      ring
    dsimp only [e,f,m]
    rw [Int.cast_sub]
    dsimp only [jump] at hd
    linear_combination 3*r*hd
  have near (i : ℕ) (hi : i+1 < l) : |r*l-m i| < 1/3 := by
    have := abs_lt.mp (small i (by omega))
    have := abs_lt.mp (small (i+1) hi)
    exact abs_lt.mpr ⟨by linarith [delta i hi],by linarith [delta i hi]⟩
  have telescope (i : ℕ) (hi : i < l) : e i-e 0 = 6*(r*l-m 0)*i := by
    induction i with
    | zero => simp
    | succ i ih =>
      have := abs_lt.mp (near 0 (by omega))
      have := abs_lt.mp (near i hi)
      have key : m i = m 0 := by
        have : |m i-m 0| < 1 := by
          exact_mod_cast (show |(m i:ℝ)-m 0| < 1 from abs_lt.mpr ⟨by linarith,by linarith⟩)
        have := abs_lt.mp this
        omega
      have hm := delta i hi
      rw [key] at hm
      rw [Nat.cast_succ]
      linear_combination hm + ih (by omega)
  have ht := telescope (l-1) (by omega)
  rw [Nat.cast_sub (by omega : 1 ≤ l), Nat.cast_one] at ht
  have hend := abs_sub_le (e (l-1)) 0 (e 0)
  rw [sub_zero,zero_sub,abs_neg,ht,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<6),
    abs_of_pos (by apply sub_pos.mpr; exact_mod_cast (show 1 < l by omega) : (0:ℝ) < l-1)] at hend
  have hsep : 1/3 ≤ |r*l-m 0| * (l-1:ℝ) := separation l hl _
  linarith [small (l-1) (by omega), small 0 (by omega)]
