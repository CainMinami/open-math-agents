import OMAReductions.R_oeis_a330024_c2_R1

/-!
# Two causal bets on zeros in powers of two

-- Credit: @djinyus
-- Source: https://oeis.org/A330024
-- Credit: @mikkolaaks0 (shift_sum and the window formulation in the parent)

Read digits from the units place. Orient each pair once, putting
j = i-h at its later digit. Every nonzero term in the predictor P j
uses a digit j+h-k strictly before j. Bet on zero for positive P,
against zero for negative P. The centered payoff is 9 on a zero
and -1 otherwise.

A large correlation forces at least one of the two capital products
above exp(L / 10^19). The eventual bounds on the particular decimal
words for powers of two are hypotheses.
-/

namespace OMA.R_oeis_a330024_c2_R1_H1_R1
open Finset

lemma shift_sum (f : ℕ → ℤ) (M L h : ℕ) (hh : h ≤ M) :
    (∑ i ∈ range (M+L), if h ≤ i ∧ i-h < L then f (i-h) else 0) =
      ∑ i ∈ range L, f i := by
  have he : M+L = h+(L+(M-h)) := by omega
  rw [he, sum_range_add]
  have hz : (∑ i ∈ range h, if h ≤ i ∧ i-h < L then f (i-h) else 0) = 0 := by
    refine sum_eq_zero fun i hi => ?_
    exact if_neg fun a => (Nat.not_le_of_lt (mem_range.mp hi)) a.1
  rw [hz, zero_add, sum_range_add]
  simp only [Nat.le_add_right, true_and, Nat.add_sub_cancel_left]
  rw [sum_eq_zero (s := range (M-h)) (f := fun i => if L+i < L then f (L+i) else 0)
    (fun i _ => if_neg (by omega)), add_zero]
  exact sum_congr rfl fun i hi => if_pos (mem_range.mp hi)

lemma orient (M : ℕ) (u : ℕ → ℤ) :
    (∑ h ∈ range M, ∑ k ∈ range M, if h ≠ k ∧ h%2 = k%2 then u h*u k else 0) =
      2 * ∑ h ∈ range M, u h * ∑ k ∈ range M,
        if h < k ∧ h%2 = k%2 then u k else 0 := by
  let T := fun h k : ℕ => u h * (if h < k ∧ h%2 = k%2 then u k else 0)
  have both (h k : ℕ) :
      (if h ≠ k ∧ h%2 = k%2 then u h*u k else 0) = T h k + T k h := by
    dsimp [T]
    split_ifs <;> first | omega | ring1
  simp_rw [both,sum_add_distrib]
  rw [sum_comm (f := fun h k => T k h),two_mul]
  simp only [T,mul_sum]

lemma causal (M L : ℕ) (f : ℕ → ℤ) :
    let v := fun i h : ℕ => if h ≤ i ∧ i-h < L then f (i-h) else 0
    let P := fun j : ℕ => ∑ h ∈ range M, ∑ k ∈ range M,
      if h < k ∧ h%2 = k%2 ∧ k ≤ j+h then f (j+h-k) else 0
    (∑ i ∈ range (M+L), ∑ h ∈ range M, ∑ k ∈ range M,
      if h ≠ k ∧ h%2 = k%2 then v i h*v i k else 0) =
      2 * ∑ j ∈ range L, f j * P j := by
  intro v P
  simp_rw [orient M (v _)]
  rw [← mul_sum]
  congr 1
  dsimp only [P]
  simp_rw [mul_sum]
  rw [sum_comm, sum_comm (s := range L)]
  refine sum_congr rfl fun h hh => ?_
  rw [sum_comm,sum_comm (s := range L)]
  refine sum_congr rfl fun k _ => ?_
  rw [← shift_sum (fun j => f j * (if h < k ∧ h%2 = k%2 ∧ k ≤ j+h then f (j+h-k) else 0))
    M L h (mem_range.mp hh).le]
  refine sum_congr rfl fun i _ => ?_
  dsimp only [v]
  by_cases active : h ≤ i ∧ i-h < L
  · rw [if_pos active, if_pos active,Nat.sub_add_cancel active.1]
    split_ifs <;> first | rfl | omega
  · simp [active]

lemma bound (M j : ℕ) (f : ℕ → ℤ) (hf : ∀ i, |f i| ≤ 9) :
    |∑ h ∈ range M, ∑ k ∈ range M,
      if h < k ∧ h%2 = k%2 ∧ k ≤ j+h then f (j+h-k) else 0| ≤ M*((M : ℤ)*9) := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have const (z : ℤ) : (M : ℤ)*z = ∑ _i ∈ range M, z := by simp
  rw [const]
  refine sum_le_sum fun h _ => (abs_sum_le_sum_abs _ _).trans ?_
  rw [const]
  exact sum_le_sum fun k _ => by split <;> simp [hf]

lemma growth {x : ℝ} (small : |x| ≤ 8100000000000000) :
    Real.exp ((x-10000000)/10^26) ≤ 1 + x/10^26 := by
  let t := (x-10000000)/10^26
  have limits := abs_le.mp small
  have pos : 0 ≤ 1+x/10^26 := by linarith
  have inv : 1 ≤ (1+x/10^26)*Real.exp (-t) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-t)) pos)
    dsimp [t]
    nlinarith [mul_nonneg (sub_nonneg.mpr limits.2) (sub_nonneg.mpr limits.1)]
  rw [Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _),one_mul] at inv
  exact inv

theorem score_bound {L : ℕ} (X : ℕ → ℤ)
    (small : ∀ j, |X j| ≤ 8100000000000000)
    (capital : (∏ j ∈ range L, (1 + (X j : ℝ)/10^26)) ≤ Real.exp (L/10^19)) :
    (∑ j ∈ range L, X j) ≤ 20000000*(L : ℤ) := by
  have h : Real.exp (∑ j ∈ range L, ((X j : ℝ)-10000000)/10^26) ≤ Real.exp (L/10^19) := by
    rw [Real.exp_sum]
    refine le_trans (prod_le_prod (fun i _ => (Real.exp_pos _).le) ?_) capital
    intro i _
    exact growth (by exact_mod_cast small i)
  rw [Real.exp_le_exp,← sum_div,sum_sub_distrib] at h
  simp only [sum_const,card_range,nsmul_eq_mul] at h
  have h' : (∑ j ∈ range L, (X j : ℝ)) ≤ 20000000*(L : ℝ) := by linarith
  exact_mod_cast h'

lemma earlier (M j : ℕ) (f g : ℕ → ℤ) (same : ∀ i < j, f i = g i) :
    (∑ h ∈ range M, ∑ k ∈ range M,
      if h < k ∧ h%2 = k%2 ∧ k ≤ j+h then f (j+h-k) else 0) =
    (∑ h ∈ range M, ∑ k ∈ range M,
      if h < k ∧ h%2 = k%2 ∧ k ≤ j+h then g (j+h-k) else 0) := by
  refine sum_congr rfl fun h _ => sum_congr rfl fun k _ => ?_
  split
  · exact same _ (by omega)
  · rfl

/-- Exact normalization on all decimal words, including leading zeros.
The stake can be any function of earlier centered digits. -/
theorem fair (L : ℕ) (stake : (ℕ → ℤ) → ℕ → ℤ)
    (past : ∀ f g j, (∀ i < j, f i = g i) → stake f j = stake g j) :
    let X := fun (w : Fin L → ZMod 10) (j : ℕ) =>
      if h : j < L then (if w ⟨j,h⟩ = 0 then (9 : ℤ) else -1) else 0
    (∑ w : Fin L → ZMod 10, ∏ j ∈ range L,
      (1 + ((X w j * stake (X w) j : ℤ) : ℝ)/10^26)) = (10 : ℝ)^L := by
  classical
  intro X
  let W := fun (t : ℕ) (w : Fin L → ZMod 10) => ∏ j ∈ range t,
    (1 + ((X w j * stake (X w) j : ℤ) : ℝ)/10^26)
  have neutral : (∑ i : ZMod 10, ((if i = 0 then (9 : ℤ) else -1) : ℝ)) = 0 := by
    have e (i : ZMod 10) : ((if i = 0 then (9 : ℤ) else -1) : ℝ) =
        (if i = 0 then (10 : ℝ) else 0) - 1 := by split <;> norm_num
    simp_rw [e]
    rw [sum_sub_distrib]
    simp [ZMod.card]
  have induction_step (t : ℕ) (lt : t < L) :
      ∑ w, W (t+1) w = ∑ w, W t w := by
    let R := fun d : ZMod 10 => Equiv.addRight (fun i : Fin L => if i.val = t then d else 0)
    have before (d : ZMod 10) (w : Fin L → ZMod 10) (i : ℕ) (hi : i < t) :
        X (R d w) i = X w i := by
      have il := hi.trans lt
      simp [X,il,R,hi.ne]
    have unchanged (d : ZMod 10) (w : Fin L → ZMod 10) : W t (R d w) = W t w := by
      refine prod_congr rfl fun j hj => ?_
      have jt := mem_range.mp hj
      rw [before d w j jt,past _ _ j (fun i hi => before d w i (hi.trans jt))]
    have zero (w : Fin L → ZMod 10) : (∑ d : ZMod 10, (X (R d w) t : ℝ)) = 0 := by
      have h := Equiv.sum_comp (Equiv.addLeft (w ⟨t,lt⟩))
        (fun i => ((if i = 0 then (9 : ℤ) else -1) : ℝ))
      simpa [R,X,lt] using h.trans neutral
    let C := fun w => W t w * (stake (X w) t : ℝ) / 10^26
    let G := fun w => (X w t : ℝ) * C w
    have avg (w : Fin L → ZMod 10) : (∑ d : ZMod 10, G (R d w)) = 0 := by
      have constant (d : ZMod 10) : C (R d w) = C w := by
        dsimp only [C]
        rw [unchanged,past _ _ t (before d w)]
      dsimp only [G]
      simp_rw [constant]
      rw [← sum_mul,zero,zero_mul]
    have vanish : (∑ w, G w) = 0 := by
      have h : (∑ d : ZMod 10, ∑ w, G (R d w)) = 0 := by
        rw [sum_comm]
        exact sum_eq_zero fun w _ => avg w
      simp_rw [fun d => Equiv.sum_comp (R d) G] at h
      simpa [ZMod.card] using h
    have eq (w : Fin L → ZMod 10) : W (t+1) w = W t w + G w := by
      dsimp only [G,C,W]
      rw [prod_range_succ,Int.cast_mul]
      ring
    simp_rw [eq]
    rw [sum_add_distrib,vanish,add_zero]
  have all_lengths (t : ℕ) (ht : t ≤ L) : (∑ w, W t w) = (10 : ℝ)^L := by
    induction t with
    | zero => simp [W,ZMod.card]
    | succ t ih => exact (induction_step t ht).trans (ih (by omega))
  exact all_lengths L le_rfl

lemma clipped {x y : ℤ} (hx : |x| ≤ 9) (hy : |y| ≤ 900000000000000) :
    |x * max y 0| ≤ 8100000000000000 ∧ |x * min y 0| ≤ 8100000000000000 := by
  have h := mul_le_mul hx hy (abs_nonneg _) (by decide : (0 : ℤ) ≤ 9)
  rcases le_total y 0 with l|l
  · rw [max_eq_right l,min_eq_left l,mul_zero,abs_zero,abs_mul]
    exact ⟨by decide,h⟩
  rw [max_eq_left l,min_eq_right l,mul_zero,abs_zero,abs_mul]
  exact ⟨h,by decide⟩

lemma pair_bound (L : ℕ) (f P : ℕ → ℤ)
    (hf : ∀ i, |f i| ≤ 9) (hp : ∀ i, |P i| ≤ 900000000000000)
    (up : (∏ j ∈ range L, (1 + ((f j * max (P j) 0 : ℤ) : ℝ)/10^26)) ≤
      Real.exp (L/10^19))
    (down : (∏ j ∈ range L, (1 + ((f j * min (P j) 0 : ℤ) : ℝ)/10^26)) ≤
      Real.exp (L/10^19)) :
    2 * (∑ j ∈ range L, f j * P j) ≤ 90000000*(L : ℤ) := by
  have a := score_bound (L := L) (fun j => f j * max (P j) 0)
    (fun j => (clipped (hf j) (hp j)).1) up
  have b := score_bound (L := L) (fun j => f j * min (P j) 0)
    (fun j => (clipped (hf j) (hp j)).2) down
  have eq (j : ℕ) : f j * P j = f j * max (P j) 0 + f j * min (P j) 0 := by
    rw [← mul_add,max_add_min,add_zero]
  rw [sum_congr rfl (fun j _ => eq j),sum_add_distrib]
  omega

/-- An unconditional exponential bound on the number of exceptional
decimal words. This alone does not identify any individual power of two. -/
theorem rare (L M : ℕ) (hm : M = 10000000) :
    let X := fun (w : Fin L → ZMod 10) (j : ℕ) =>
      if h : j < L then (if w ⟨j,h⟩ = 0 then (9 : ℤ) else -1) else 0
    let P := fun (f : ℕ → ℤ) (j : ℕ) => ∑ h ∈ range M, ∑ k ∈ range M,
      if h < k ∧ h%2 = k%2 ∧ k ≤ j+h then f (j+h-k) else 0
    let bad := univ.filter (fun w : Fin L → ZMod 10 =>
      90000000*(L : ℤ) < 2 * ∑ j ∈ range L, X w j * P (X w) j)
    (bad.card : ℝ) * Real.exp (L/10^19) ≤ 2*10^L := by
  classical
  intro X P bad
  let A := fun f j => max (P f j) 0
  let B := fun f j => min (P f j) 0
  let W := fun (s : (ℕ → ℤ) → ℕ → ℤ) (w : Fin L → ZMod 10) =>
    ∏ j ∈ range L, (1 + ((X w j * s (X w) j : ℤ) : ℝ)/10^26)
  have fa : (∑ w, W A w) = 10^L :=
    fair L A (fun f g j h => congrArg (fun z => max z 0) (earlier M j f g h))
  have fb : (∑ w, W B w) = 10^L :=
    fair L B (fun f g j h => congrArg (fun z => min z 0) (earlier M j f g h))
  have hx (w : Fin L → ZMod 10) (j : ℕ) : |X w j| ≤ 9 := by
    dsimp only [X]
    split_ifs <;> norm_num
  have hp (w : Fin L → ZMod 10) (j : ℕ) : |P (X w) j| ≤ 900000000000000 := by
    refine (bound M j (X w) (hx w)).trans ?_
    rw [hm]; norm_num
  have pos (s : (ℕ → ℤ) → ℕ → ℤ) (w : Fin L → ZMod 10)
      (hs : ∀ j, |X w j * s (X w) j| ≤ 8100000000000000) : 0 ≤ W s w := by
    refine prod_nonneg fun j _ => ?_
    exact (Real.exp_pos _).le.trans (growth (by exact_mod_cast hs j))
  have pa (w) : 0 ≤ W A w := pos A w (fun j => (clipped (hx w j) (hp w j)).1)
  have pb (w) : 0 ≤ W B w := pos B w (fun j => (clipped (hx w j) (hp w j)).2)
  calc
    _ = ∑ _w ∈ bad, Real.exp (L/10^19) := by simp
    _ ≤ ∑ w ∈ bad, (W A w + W B w) := by
      refine sum_le_sum fun w hw => ?_
      by_contra! h
      exact (not_lt_of_ge (pair_bound L (X w) (P (X w)) (hx w) (hp w)
        ((le_add_of_nonneg_right (pb w)).trans h.le)
        ((le_add_of_nonneg_left (pa w)).trans h.le))) (mem_filter.mp hw).2
    _ ≤ ∑ w, (W A w + W B w) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun w _ _ => add_nonneg (pa w) (pb w))
    _ = _ := by rw [sum_add_distrib,fa,fb,two_mul]

def H1 : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    let w := Nat.digits 10 (2^n)
    let L := w.length
    let M : ℕ := 10000000
    let f := fun j : ℕ => if w.getD j 0 = 0 then (9 : ℤ) else -1
    let P := fun j : ℕ => ∑ h ∈ range M, ∑ k ∈ range M,
      if h < k ∧ h%2 = k%2 ∧ k ≤ j+h then f (j+h-k) else 0
    (∏ j ∈ range L, (1 + ((f j * max (P j) 0 : ℤ) : ℝ)/10^26)) ≤ Real.exp (L/10^19)

def H2 : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    let w := Nat.digits 10 (2^n)
    let L := w.length
    let M : ℕ := 10000000
    let f := fun j : ℕ => if w.getD j 0 = 0 then (9 : ℤ) else -1
    let P := fun j : ℕ => ∑ h ∈ range M, ∑ k ∈ range M,
      if h < k ∧ h%2 = k%2 ∧ k ≤ j+h then f (j+h-k) else 0
    (∏ j ∈ range L, (1 + ((f j * min (P j) 0 : ℤ) : ℝ)/10^26)) ≤ Real.exp (L/10^19)

theorem main : H1 → H2 → OMA.R_oeis_a330024_c2_R1.H1 := by
  rintro ⟨N,up⟩ ⟨K,down⟩
  refine ⟨max N K,?_⟩
  intro n hn
  let w := Nat.digits 10 (2^n)
  let L := w.length
  let M : ℕ := 10000000
  let f := fun j : ℕ => if w.getD j 0 = 0 then (9 : ℤ) else -1
  let P := fun j : ℕ => ∑ h ∈ range M, ∑ k ∈ range M,
    if h < k ∧ h%2 = k%2 ∧ k ≤ j+h then f (j+h-k) else 0
  have hf (i : ℕ) : |f i| ≤ 9 := by dsimp [f]; split <;> norm_num
  have hp (j : ℕ) : |P j| ≤ 900000000000000 :=
    (bound M j f hf).trans (by norm_num [M])
  exact (causal M L f).trans_le
    (pair_bound L f P hf hp (up n (by omega)) (down n (by omega)))

end OMA.R_oeis_a330024_c2_R1_H1_R1
