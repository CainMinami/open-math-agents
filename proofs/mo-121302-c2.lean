import OMAStatements.S_mo_121302_c2

open OMA.S_mo_121302_c2

namespace ChebError

noncomputable section

private def energy (x a b : ℝ) := a^2 + b^2 - 2*x*a*b

private lemma boundT (x : ℝ) (hx : |x| ≤ 1) (n : ℕ) : |T x n| ≤ 1 := by
  have inv (k : ℕ) : energy x (T x (k+1)) (T x k) = 1-x^2 := by
    induction k with
    | zero => simp [energy, T, seq]; ring
    | succ k ih =>
      change energy x (T x (k+2)) (T x (k+1)) = _
      rw [← ih]
      unfold energy T
      rw [seq]
      ring
  have edge (h : |x| = 1) : T x n = x^n := by
    have h2 : x^2 = 1 := by rw [← sq_abs, h]; norm_num
    unfold T
    induction n using Nat.twoStepInduction with
    | zero => simp [seq]
    | one => simp [seq]
    | more k h₀ h₁ =>
      rw [seq, h₀, h₁, pow_succ x k, pow_add x k 2, h2]
      linear_combination 2*x^k*h2
  rcases hx.eq_or_lt with h|h
  · rw [edge h, abs_pow, h, one_pow]
  have pos : 0 < 1-x^2 := by nlinarith [sq_abs x, abs_nonneg x]
  have hi := inv n
  unfold energy at hi
  have hs : (T x n)^2 ≤ 1 := by
    apply le_of_mul_le_mul_left _ pos
    nlinarith only [hi, sq_nonneg (T x (n+1) - x*T x n)]
  nlinarith [sq_abs (T x n)]

private lemma proj (x a b L : ℝ) (hx : |x| ≤ 1) (hl : 0 ≤ L)
    (he : energy x a b ≤ L^2) : |a-x*b| ≤ L := by
  have hh : 0 ≤ 1-x^2 := by nlinarith [sq_abs x, abs_nonneg x]
  unfold energy at he
  nlinarith only [hl, he, mul_nonneg hh (sq_nonneg b), sq_abs (a-x*b)]

private lemma step (x a b L r R : ℝ) (hx : |x| ≤ 1) (hl : 0 ≤ L)
    (he : energy x a b ≤ L^2) (hr : |r| ≤ R) :
    energy x (2*x*a-b+r) a ≤ (L+R)^2 := by
  have hp := proj x b a L hx hl (by unfold energy at *; linarith)
  have hc : r*(x*a-b) ≤ R*L := (le_abs_self (r*(x*a-b))).trans (by
    rw [abs_mul, abs_sub_comm (x*a)]
    exact mul_le_mul hr hp (abs_nonneg _) ((abs_nonneg _).trans hr))
  have hs := (sq_le_sq.mpr (hr.trans (le_abs_self R)))
  unfold energy at *
  nlinarith only [he, hc, hs]

private lemma cont (b c : ℕ → ℝ) (g h : ℝ) (n : ℕ) :
    Continuous (fun x => (err b c g h n x)^2) := by
  have aux (u v : ℕ → ℝ) (s t : ℝ) (m : ℕ) : Continuous (fun x => seq u v s t x m) := by
    induction m using Nat.twoStepInduction with
    | zero => simp only [seq]; exact continuous_const
    | one => simp only [seq]; fun_prop
    | more k h₀ h₁ =>
      simp only [seq]
      exact ((continuous_const.mul continuous_id).mul h₁).add (continuous_const.mul h₀)
  exact ((aux b c g h n).sub (aux (fun _ => 2) (fun _ => -1) 1 1 n)).pow 2

private lemma upper (e : ℝ) (b c : ℕ → ℝ) (g h : ℝ) (he : 0 ≤ e)
    (hr : relative e b c g h) (x : ℝ) (hx : |x| ≤ 1) (n : ℕ)
    (small : 4*e*((n:ℝ)+1)^2 ≤ 1) :
    |err b c g h n x| ≤ 4*e*((n:ℝ)+1)^2 := by
  let d := fun i => err b c g h i x
  let y := seq b c g h x
  let E := fun i : ℕ => 4*e*((i:ℝ)+1)^2
  have h0 : |d 0| ≤ e := by simpa [d, err, T, seq] using hr.1
  have h1 : |d 1| ≤ e := by
    have hh : d 1 = (h-1)*x := by simp [d, err, T, seq]; ring
    rw [hh, abs_mul]
    exact (mul_le_mul hr.2.1 hx (abs_nonneg _) he).trans (by simp)
  have tiny (i : ℕ) (hi : i ≤ n) : E i ≤ 1 := by
    apply le_trans _ small
    unfold E
    gcongr
  have by' (i : ℕ) (hi : i ≤ n) (hd : |d i| ≤ E i) : |y i| ≤ 2 := by
    rw [show y i = d i + T x i by unfold d err y; ring]
    exact (abs_add_le _ _).trans (by linarith [tiny i hi, boundT x hx i])
  have aux (k : ℕ) (hk : k ≤ n) : |d k| ≤ E k ∧ |d (k+1)| ≤ E (k+1) ∧
      energy x (d (k+1)) (d k) ≤ (6*e*((k:ℝ)+1))^2 := by
    induction k with
    | zero =>
      have hm : |x*d 1| ≤ e := by
        rw [abs_mul]
        simpa using mul_le_mul hx h1 (abs_nonneg _) zero_le_one
      have hc : -(x*d 1*d 0) ≤ e*e := by
        apply (neg_le_abs _).trans
        rw [abs_mul]
        exact mul_le_mul hm h0 (abs_nonneg _) he
      norm_num [E, energy]
      refine ⟨by linarith, by linarith, ?_⟩
      nlinarith [sq_le_sq.mpr (h0.trans (le_abs_self e)), sq_le_sq.mpr (h1.trans (le_abs_self e))]
    | succ k ih =>
      obtain ⟨ha,hb,hc⟩ := ih (by omega)
      let r := (b k-2)*x*y (k+1) + (c k+1)*y k
      have rr : |r| ≤ 6*e := by
        apply (abs_add_le _ _).trans
        rw [abs_mul, abs_mul, abs_mul]
        calc
          _ ≤ (2*e)*1*2 + e*2 := by
            gcongr
            · exact (hr.2.2 k).1
            · exact by' _ hk hb
            · exact (hr.2.2 k).2
            · exact by' _ (by omega) ha
          _ = _ := by ring
      have recd : d (k+2) = 2*x*d (k+1)-d k+r := by
        unfold d err T r y
        simp only [seq]
        ring
      have hn := step x _ _ _ _ _ hx (by positivity) hc rr
      rw [← recd] at hn
      refine ⟨hb, ?_, ?_⟩
      · have hp := proj _ _ _ _ hx (by positivity) hn
        have hm : |x*d (k+1)| ≤ E (k+1) := by
          rw [abs_mul]
          simpa using mul_le_mul hx hb (abs_nonneg _) zero_le_one
        have ht := abs_add_le (d (k+2)-x*d (k+1)) (x*d (k+1))
        rw [sub_add_cancel] at ht
        apply ht.trans
        unfold E at hm ⊢
        push_cast at hm ⊢
        nlinarith only [hp, hm, he, mul_nonneg he (Nat.cast_nonneg (α := ℝ) k)]
      · push_cast
        convert hn using 1
        ring
  exact (aux n le_rfl).1

private lemma lower (e : ℝ) (he : 0 < e) (he1 : e ≤ 1) (n : ℕ) :
    let b := fun _ : ℕ => 2+2*e
    let c := fun _ : ℕ => -1+e
    let f := err b c 1 (1+e) n
    e*(n:ℝ)^2/2 ≤ f 1 ∧
    e/4*((1+e/2)^n-1)^2 ≤ ∫ x in (-1:ℝ)..1, (f x)^2 := by
  intro b c f
  let y := seq b c 1 (1+e)
  have growth (x : ℝ) (hx : 1-e/4 ≤ x) (k : ℕ) :
      (1+e/2)^k ≤ y x k ∧ (1+e/2)*y x k ≤ y x (k+1) := by
    have hq : 1+e/2 ≤ (1+e)*x := by
      nlinarith [mul_le_mul_of_nonneg_left hx (show 0 ≤ 1+e by linarith)]
    induction k with
    | zero => simpa [y, seq] using hq
    | succ k ih =>
      have hy : 0 ≤ y x k := le_trans (by positivity) ih.1
      have hm : y x k ≤ y x (k+1) := by nlinarith [ih.2]
      constructor
      · rw [pow_succ']
        exact (mul_le_mul_of_nonneg_left ih.1 (by positivity)).trans ih.2
      · change _ ≤ y x (k+2)
        have hs : y x (k+2) = (2+2*e)*x*y x (k+1)+(-1+e)*y x k := by
          unfold y
          rw [seq]
        rw [hs]
        nlinarith only [hm, mul_le_mul_of_nonneg_right hq (hy.trans hm),
          mul_nonneg he.le hy, mul_nonneg he.le (hy.trans hm)]
  have hy (k : ℕ) : 1 ≤ y 1 k :=
    (one_le_pow₀ (by linarith : (1:ℝ) ≤ 1+e/2)).trans (growth 1 (by linarith) k).1
  constructor
  · have inc (k : ℕ) : 1+e*(k:ℝ)^2 ≤ y 1 k ∧
        e*(2*(k:ℝ)+1) ≤ y 1 (k+1)-y 1 k := by
      induction k with
      | zero => simp [y, seq]
      | succ k ih =>
        have hs : y 1 (k+2) = (2+2*e)*1*y 1 (k+1)+(-1+e)*y 1 k := by
          unfold y
          rw [seq]
        push_cast
        constructor
        · linarith only [ih.1, ih.2]
        · linarith only [ih.2, hs, mul_le_mul_of_nonneg_left (hy k) he.le,
            mul_le_mul_of_nonneg_left (hy (k+1)) he.le, he]
    change _ ≤ y 1 n - T 1 n
    linarith [(inc n).1, (abs_le.mp (boundT 1 (by norm_num) n)).2,
      mul_nonneg he.le (sq_nonneg (n:ℝ))]
  · have hf : Continuous (fun x => (f x)^2) := cont b c 1 (1+e) n
    calc
      _ = ∫ _x in (1-e/4)..1, ((1+e/2)^n-1)^2 := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      _ ≤ ∫ x in (1-e/4)..1, (f x)^2 := by
        apply intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
          (hf.intervalIntegrable _ _)
        intro x hx
        have ht := (abs_le.mp (boundT x (abs_le.mpr ⟨by linarith [hx.1], hx.2⟩) n)).2
        change _ ≤ (y x n - T x n)^2
        have hpow : 1 ≤ (1+e/2)^n := one_le_pow₀ (by linarith)
        exact pow_le_pow_left₀ (by linarith) (by linarith [(growth x hx.1 n).1]) _
      _ ≤ _ := intervalIntegral.integral_mono_interval (by linarith) (by linarith)
        le_rfl (Filter.Eventually.of_forall (fun x => sq_nonneg (f x))) (hf.intervalIntegrable _ _)

end
end ChebError

open ChebError

theorem OMA.solution : type_of% @OMA.S_mo_121302_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro A B C A' B' C' J J' x N hj hj' w r
    let D := fun k => J' k - J k
    have aux (m : ℕ) (hm : m ≤ N) :
        D (N+1) = (w m).1*D (N-m+1) + (w m).2*D (N-m) +
          ∑ i ∈ Finset.range m, (w i).1*r (N-1-i) := by
      induction m with
      | zero => simp [w, weights]
      | succ m ih =>
        let k := N-1-m
        have hw : w (m+1) = ((w m).1*(A k+B k*x)+(w m).2, (w m).1*C k) := by
          unfold w
          rw [weights]
        have hd : D (k+2) = (A k+B k*x)*D (k+1) + C k*D k + r k := by
          unfold D r
          rw [hj, hj']
          ring
        rw [ih (by omega), Finset.sum_range_succ, hw,
          show N-m+1 = k+2 by unfold k; omega,
          show N-m = k+1 by unfold k; omega,
          show N-(m+1) = k by unfold k; omega, hd]
        change _ = _ + (_ + (w m).1*r k)
        ring
    simpa only [Nat.sub_self, Nat.zero_add, D] using aux N le_rfl
  · intro e b c g h n he hr hs E
    have hp (x : ℝ) (hx : x ∈ Set.Icc (-1:ℝ) 1) : |err b c g h n x| ≤ E :=
      upper e b c g h he hr x (abs_le.mpr hx) n hs
    refine ⟨hp, ?_⟩
    calc
      _ ≤ ∫ _x in (-1:ℝ)..1, E^2 := by
        apply intervalIntegral.integral_mono_on (by norm_num)
          ((cont b c g h n).intervalIntegrable _ _) intervalIntegrable_const
        exact fun x hx => sq_le_sq.mpr ((hp x hx).trans (le_abs_self E))
      _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  · intro e he he1
    refine ⟨fun _ => 2+2*e, fun _ => -1+e, 1, 1+e, ?_, lower e he he1⟩
    unfold relative
    refine ⟨by simpa using he.le, ?_, fun k => ⟨?_, ?_⟩⟩ <;>
      rw [abs_le] <;> constructor <;> linarith

