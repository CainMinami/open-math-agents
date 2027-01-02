import OMAStatements.S_mo_307567_c2

/-!
下界采用 Aaronson 等人在 Quantum Lower Bounds for Approximate Counting
via Laurent Polynomials（定理 18）中的双曲线方法。
这里直接对单项式作对称化，用幂和递推消去两个变量。
-/

open OMA.S_mo_307567_c2

namespace SquareL

noncomputable section

private abbrev Biv := MvPolynomial (Fin 2) ℝ

section Lower

open Polynomial

private lemma powerSum (c : ℝ) (n : ℕ) :
    ∃ q : ℝ[X], q.natDegree ≤ n ∧
      ∀ x y : ℝ, x * y = c → q.eval (x + y) = x ^ n + y ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => exact ⟨C 2, by simp, by simp; norm_num⟩
  | one => exact ⟨X, by simp, by simp⟩
  | more n ih ih' =>
    obtain ⟨q, hq, eq⟩ := ih
    obtain ⟨r, hr, er⟩ := ih'
    refine ⟨X * r - C c * q, (natDegree_sub_le ..).trans (max_le ?_ ?_), ?_⟩
    · apply natDegree_mul_le.trans
      rw [natDegree_X]
      omega
    · apply natDegree_mul_le.trans
      rw [natDegree_C]
      omega
    intro x y h
    rw [eval_sub, eval_mul, eval_X, er x y h, eval_mul, eval_C, eq x y h, ← h]
    ring

private lemma symMonomial (c : ℝ) (a b : ℕ) :
    ∃ q : ℝ[X], q.natDegree ≤ a + b ∧ ∀ x y : ℝ, x * y = c →
      q.eval (x + y) = x ^ a * y ^ b + y ^ a * x ^ b := by
  rcases le_total b a with h | h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    obtain ⟨q, hq, eq⟩ := powerSum c k
    refine ⟨C (c ^ b) * q, natDegree_mul_le.trans ?_, ?_⟩
    · rw [natDegree_C]; omega
    intro x y e
    rw [eval_mul, eval_C, eq x y e, ← e, mul_pow, pow_add, pow_add]
    ring
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    obtain ⟨q, hq, eq⟩ := powerSum c k
    refine ⟨C (c ^ a) * q, natDegree_mul_le.trans ?_, ?_⟩
    · rw [natDegree_C]; omega
    intro x y e
    rw [eval_mul, eval_C, eq x y e, ← e, mul_pow, pow_add, pow_add]
    ring

private lemma restrictCurve (c : ℝ) (p : Biv) :
    ∃ q : ℝ[X], q.natDegree ≤ p.totalDegree ∧ ∀ x y : ℝ, x * y = c →
      q.eval (x + y) = (MvPolynomial.eval ![x, y] p + MvPolynomial.eval ![y, x] p) / 2 := by
  choose f hf ef using symMonomial c
  refine ⟨∑ d ∈ p.support, C (p.coeff d / 2) * f (d 0) (d 1), ?_, ?_⟩
  · apply natDegree_sum_le_of_forall_le
    intro d hd
    apply natDegree_mul_le.trans
    rw [natDegree_C, zero_add]
    apply (hf _ _).trans
    have H := MvPolynomial.le_totalDegree hd
    rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at H
    exact H
  intro x y h
  rw [eval_finsetSum, MvPolynomial.eval_eq', MvPolynomial.eval_eq',
    ← Finset.sum_add_distrib, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  simp only [eval_mul, eval_C, ef _ _ x y h, Fin.prod_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  ring

private def tv (h : ℝ) (n : ℕ) := (Chebyshev.T ℝ n).eval (1 + h)

private lemma tvStep (h : ℝ) (n : ℕ) :
    tv h (n + 2) = 2 * (1 + h) * tv h (n + 1) - tv h n := by
  simp [tv, Nat.cast_add, Chebyshev.T_add_two]

private lemma tvBound (h : ℝ) (hh : 0 ≤ h) (n : ℕ) (hn : 2 * (n : ℝ)^2 * h < 1) :
    tv h n ≤ 1 + 2 * (n : ℝ)^2 * h ∧
    tv h (n + 1) - tv h n ≤ (4 * (n : ℝ) + 2) * h := by
  induction n with
  | zero =>
    simp [tv]
    linarith
  | succ n ih =>
    push_cast at hn
    have hn' : 2 * (n : ℝ)^2 * h < 1 := by
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hh]
    obtain ⟨ha, hb⟩ := ih hn'
    have hc : tv h (n+1) ≤ 1 + 2 * ((n : ℝ)+1)^2 * h := by linarith
    constructor
    · push_cast; exact hc
    · change tv h (n+2) - tv h (n+1) ≤ _
      rw [tvStep]
      push_cast
      have hd : tv h (n+1) ≤ 2 := by linarith
      nlinarith [mul_le_mul_of_nonneg_left hd hh]

private lemma curvePoint {ε s : ℝ} (he : 0 < ε) (hs : 6 * ε ≤ s) (hs' : s ≤ 1) :
    ∃ x y : ℝ, x ∈ Set.Icc (0 : ℝ) 1 ∧ y ∈ Set.Icc (0 : ℝ) 1 ∧ y ≤ ε ∧
      x * y = 4 * ε^2 ∧ x + y = s := by
  have H := intermediate_value_Icc (f := fun y : ℝ => (s - y) * y)
    he.le (by fun_prop)
  obtain ⟨y, ⟨hy, hy'⟩, h⟩ := H (show 4 * ε^2 ∈ Set.Icc ((s - 0) * 0) ((s - ε) * ε) from
    ⟨by nlinarith, by nlinarith [mul_le_mul_of_nonneg_right hs he.le]⟩)
  exact ⟨s-y, y, ⟨by linarith, by linarith⟩, ⟨hy, by linarith⟩, hy', h, by ring⟩

private lemma lower {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1 / 12)
    (p : Biv) (hp : Separates ε p) : 1 / 4 ≤ (p.totalDegree : ℝ) * Real.sqrt ε := by
  obtain ⟨q, hq, eq⟩ := restrictCurve (4 * ε^2) p
  let l : ℝ[X] := C (6 * ε + 1 / 4) - C (1 / 4) * X
  have hl : l.natDegree ≤ 1 := by
    apply (natDegree_sub_le ..).trans
    exact max_le (by rw [natDegree_C]; decide) (natDegree_mul_le.trans (by simp))
  have deg : (q.comp l).degree ≤ (p.totalDegree : WithBot ℕ) := by
    apply degree_le_of_natDegree_le
    rw [natDegree_comp]
    exact (Nat.mul_le_mul hq hl).trans (by simp)
  have bound : ∀ u ∈ Set.Icc (-1 : ℝ) 1, |(q.comp l).eval u| ≤ 1 := by
    rintro u ⟨hu, hu'⟩
    have el : l.eval u = 6 * ε + 1 / 4 - 1 / 4 * u := by simp [l]
    obtain ⟨x,y,hx,hy,hy',hxy,e⟩ := curvePoint (s := l.eval u) he (by linarith) (by linarith)
    rw [eval_comp, ← e, eq x y hxy]
    obtain ⟨a,b⟩ := hp.1 x y hx hy (.inr hy')
    obtain ⟨d,f⟩ := hp.1 y x hy hx (.inl hy')
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hlarge : 2 ≤ (q.comp l).eval (1 + 8 * ε) := by
    have el : l.eval (1 + 8 * ε) = 2 * ε + 2 * ε := by simp [l]; ring
    rw [eval_comp, el, eq _ _ (by ring)]
    have hmem : 2 * ε ∈ Set.Icc (2 * ε) 1 := ⟨le_rfl, by linarith⟩
    linarith [hp.2 _ _ hmem hmem]
  have hT : 2 ≤ tv (8 * ε) p.totalDegree :=
    hlarge.trans (Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one
      (k := 0) (x := 1 + 8 * ε) (by linarith) deg bound)
  by_contra! hsmall
  have hs : ((p.totalDegree : ℝ) * Real.sqrt ε)^2 < (1 / 4 : ℝ)^2 :=
    pow_lt_pow_left₀ hsmall (by positivity) (by decide)
  rw [mul_pow, Real.sq_sqrt he.le] at hs
  have hd : 2 * (p.totalDegree : ℝ)^2 * (8 * ε) < 1 := by linarith
  linarith [(tvBound (8 * ε) (by positivity) _ hd).1]

end Lower

section Upper

open MvPolynomial

/- 重复倍角变换，得到次数为 2^k 的 Chebyshev 多项式。 -/
private def dbl {R : Type} [CommRing R] : ℕ → R → R
  | 0, x => x
  | k+1, x => (dbl k x)^2 + (dbl k x)^2 - 1

private lemma dblStep (k : ℕ) (x : ℝ) :
    dbl (k+1) x = 2 * (dbl k x)^2 - 1 := by rw [dbl]; ring

private lemma dblEval (k : ℕ) (z : Fin 2 → ℝ) (p : Biv) :
    eval z (dbl k p) = dbl k (eval z p) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [dbl, map_sub, map_add, map_pow, map_one, ih]

private lemma dblDegree (k : ℕ) (p : Biv) (hp : p.totalDegree ≤ 1) :
    (dbl k p).totalDegree ≤ 2^k := by
  induction k with
  | zero => exact hp
  | succ k ih =>
    have h : ((dbl k p)^2).totalDegree ≤ 2^(k+1) := by
      apply (totalDegree_pow ..).trans
      rw [pow_succ']
      exact Nat.mul_le_mul_left _ ih
    rw [dbl]
    exact (totalDegree_sub ..).trans
      (max_le ((totalDegree_add ..).trans (max_le h h)) (by simp))

private lemma dblMono (k : ℕ) {x y : ℝ} (hx : 1 ≤ x) (h : x ≤ y) :
    1 ≤ dbl k x ∧ dbl k x ≤ dbl k y := by
  induction k with
  | zero => exact ⟨hx, h⟩
  | succ k ih =>
    rw [dblStep, dblStep]
    constructor <;> nlinarith [ih.1, ih.2]

private lemma dblUnit (k : ℕ) {x : ℝ} (hx : x^2 ≤ 1) : (dbl k x)^2 ≤ 1 := by
  induction k with
  | zero => exact hx
  | succ k ih =>
    rw [dblStep]
    nlinarith [mul_nonneg (sq_nonneg (dbl k x)) (sub_nonneg.mpr ih)]

private lemma dblGrowth (k : ℕ) (ε : ℝ) :
    1 + ((2 : ℝ)^k)^2 * ε ≤ dbl k (1 + ε) := by
  induction k with
  | zero => simp [dbl]
  | succ k ih =>
    rw [dblStep, pow_succ (2 : ℝ) k]
    nlinarith [sq_nonneg (dbl k (1 + ε) - 1)]

private lemma dblTwice (k : ℕ) (x : ℝ) :
    dbl k (2 * x^2 - 1) = dbl (k+1) x := by
  induction k with
  | zero => rw [dblStep]; rfl
  | succ k ih => rw [dblStep, ih, dblStep (k+1)]

/- 选取使 T_{2^k}(1+ε) 首次达到 2 的 k。前一步的值小于 2，
因而当前的值不超过 7，且 2^k √ε 不超过 2。 -/
private lemma chooseK {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1 / 12) :
    ∃ k : ℕ, 2 ≤ dbl k (1 + ε) ∧ dbl k (1 + ε) ≤ 7 ∧
      (2 : ℝ)^k * Real.sqrt ε ≤ 2 := by
  have hex : ∃ k : ℕ, 2 ≤ dbl k (1 + ε) := by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (1 / ε) (show (1 : ℝ) < 4 by norm_num)
    have hk' := (div_lt_iff₀ he).mp hk
    refine ⟨k, le_trans ?_ (dblGrowth k ε)⟩
    rw [← pow_mul, Nat.mul_comm, pow_mul, show (2 : ℝ)^2 = 4 by norm_num]
    linarith
  have hm := Nat.find_spec hex
  have hmin : ∀ j < Nat.find hex, dbl j (1 + ε) < 2 :=
    fun _ hj => lt_of_not_ge (Nat.find_min hex hj)
  cases h : Nat.find hex with
  | zero =>
    rw [h, dbl] at hm
    linarith
  | succ j =>
    rw [h] at hm hmin
    have hj := hmin j (by omega)
    have hg := dblGrowth j ε
    have hnn : 0 ≤ ((2 : ℝ)^j)^2 * ε := by positivity
    refine ⟨j+1, hm, ?_, ?_⟩
    · rw [dblStep]; nlinarith
    · have hsq : ((2 : ℝ)^j * Real.sqrt ε)^2 < 1 := by
        rw [mul_pow, Real.sq_sqrt he.le]
        linarith
      rw [pow_succ]
      nlinarith [sq_nonneg ((2 : ℝ)^j * Real.sqrt ε - 1)]

private def score (ε : ℝ) (k : ℕ) (x : ℝ) := (dbl k (1 + 2*ε - x))^2

private lemma scoreBound {ε : ℝ} (he : 0 < ε) {k : ℕ}
    (hk : 2 ≤ dbl k (1 + ε)) (hk' : dbl k (1 + ε) ≤ 7)
    (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (0 ≤ score ε k x ∧ score ε k x ≤ 10000) ∧
    (x ≤ ε → 4 ≤ score ε k x) ∧ (2*ε ≤ x → score ε k x ≤ 1) := by
  rcases hx with ⟨hx,hx'⟩
  have low : 2*ε ≤ x → score ε k x ≤ 1 := by
    intro h
    apply dblUnit
    have h1 : 0 ≤ 1 + 2*ε - x := by linarith
    have h2 : 1 + 2*ε - x ≤ 1 := by linarith
    nlinarith
  refine ⟨⟨sq_nonneg _, ?_⟩, ?_, low⟩
  · rcases le_total (2*ε) x with h | h
    · linarith [low h]
    obtain ⟨h1, h2⟩ := dblMono k (x := 1 + 2*ε - x) (y := 2 * (1 + ε)^2 - 1)
      (by linarith) (by nlinarith)
    rw [dblTwice, dblStep] at h2
    have hu : dbl k (1 + 2*ε - x) ≤ 97 := by nlinarith
    unfold score
    nlinarith
  · intro h
    have h1 := (dblMono k (x := 1 + ε) (y := 1 + 2*ε - x)
      (by linarith) (by linarith)).2
    unfold score
    nlinarith

private def coord (ε : ℝ) (k : ℕ) (i : Fin 2) : Biv :=
  (dbl k (C (1 + 2*ε) - X i))^2

private lemma coordDegree (ε : ℝ) (k : ℕ) (i : Fin 2) :
    (coord ε k i).totalDegree ≤ 2 * 2^k := by
  apply (totalDegree_pow ..).trans
  apply Nat.mul_le_mul_left
  apply dblDegree
  exact (totalDegree_sub ..).trans (by rw [totalDegree_C, totalDegree_X]; decide)

private def base (ε : ℝ) (k : ℕ) : Biv :=
  C (1 / 19996 : ℝ) * (C 20000 - (coord ε k 0 + coord ε k 1))

private lemma baseEval (ε : ℝ) (k : ℕ) (x y : ℝ) :
    eval ![x, y] (base ε k) =
      1 / 19996 * (20000 - (score ε k x + score ε k y)) := by
  simp only [base, coord, score, map_mul, eval_C, map_sub, map_add, map_pow, dblEval,
    eval_X, Matrix.cons_val_zero, Matrix.cons_val_one]

private lemma baseDegree (ε : ℝ) (k : ℕ) :
    (base ε k).totalDegree ≤ 2 * 2^k := by
  apply (totalDegree_mul ..).trans
  rw [totalDegree_C, zero_add]
  apply (totalDegree_sub ..).trans
  rw [totalDegree_C]
  exact max_le (Nat.zero_le _) ((totalDegree_add ..).trans
    (max_le (coordDegree ..) (coordDegree ..)))

/- 在 L 上底数介于 0 和 1，在正方形上至少为 1 + 1/10000。
固定次幂借助 Bernoulli 不等式将后一界提高到 2。 -/
private lemma amplify (a : ℝ) (ha : 1 + 1 / 10000 ≤ a) (m : ℕ) (hm : m = 10000) :
    2 ≤ a^m := by
  apply le_trans _ (one_add_mul_sub_le_pow (show -1 ≤ a by linarith) m)
  rw [hm]
  push_cast
  linarith

private lemma upper {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1 / 12) :
    ∃ p : Biv, Separates ε p ∧ (p.totalDegree : ℝ) * Real.sqrt ε ≤ 40000 := by
  obtain ⟨k,hk,hk',hd⟩ := chooseK he he'
  have H := scoreBound he hk hk'
  refine ⟨base ε k ^ 10000, ⟨?_, ?_⟩, ?_⟩
  · intro x y hx hy hor
    obtain ⟨⟨a,b⟩,c,_⟩ := H x hx
    obtain ⟨⟨d,e⟩,f,_⟩ := H y hy
    rw [map_pow, baseEval]
    constructor
    · exact pow_nonneg (by linarith) _
    · apply pow_le_one₀ (by linarith)
      rcases hor with h|h
      · linarith [c h]
      · linarith [f h]
  · rintro x y ⟨hx,hx'⟩ ⟨hy,hy'⟩
    have a := (H x ⟨by linarith,hx'⟩).2.2 hx
    have b := (H y ⟨by linarith,hy'⟩).2.2 hy
    rw [map_pow, baseEval]
    exact amplify _ (by linarith) _ rfl
  · have hdeg : (base ε k ^ 10000).totalDegree ≤ 10000 * (2 * 2^k) :=
      (totalDegree_pow ..).trans (Nat.mul_le_mul_left _ (baseDegree ε k))
    have hreal : ((base ε k ^ 10000).totalDegree : ℝ) ≤ 10000 * (2 * 2^k : ℝ) := by
      exact_mod_cast hdeg
    exact (mul_le_mul_of_nonneg_right hreal (Real.sqrt_nonneg ε)).trans (by linarith)

end Upper
end
end SquareL

theorem OMA.solution : type_of% @OMA.S_mo_307567_c2.main := by
  intro ε he he'
  exact ⟨SquareL.lower he he', SquareL.upper he he'⟩
