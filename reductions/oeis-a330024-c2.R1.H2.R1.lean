import OMAReductions.R_oeis_a330024_c2_R1

/-!
# Opposite-parity correlations by conditioning on the even positions

-- Credit: @djinyus
-- Source: https://oeis.org/A330024
-- Credit: @mikkolaaks0 (shift_sum and the window formulation in the parent)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/432425
-- Credit: @djinyus (cycling a decimal coordinate)

Orient by the parity of the digit index, not by the direction of
the lag. The coefficient at an odd position then depends only on
even positions. We can freeze those positions arbitrarily and use
the exact second moment of a linear form for the other digits.
-/

namespace OMA.R_oeis_a330024_c2_R1_H2_R1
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

lemma orient (M L i : ℕ) (f : ℕ → ℤ) :
    let v := fun h : ℕ => if h ≤ i ∧ i-h < L then f (i-h) else 0
    (∑ h ∈ range M, ∑ k ∈ range M, if h%2 ≠ k%2 then v h*v k else 0) =
      2 * ∑ h ∈ range M, ∑ k ∈ range M,
        if h%2 ≠ k%2 ∧ (i-h)%2 = 1 then v h*v k else 0 := by
  intro v
  let T := fun h k : ℕ => if h%2 ≠ k%2 ∧ (i-h)%2 = 1 then v h*v k else 0
  have both (h k : ℕ) :
      (if h%2 ≠ k%2 then v h*v k else 0) = T h k + T k h := by
    by_cases hl : h ≤ i
    · by_cases kl : k ≤ i
      · dsimp [T]
        split_ifs <;> first | omega | ring1
      · have z : v k = 0 := by simp [v,kl]
        simp [T,z]
    · have z : v h = 0 := by simp [v,hl]
      simp [T,z]
  simp_rw [both,sum_add_distrib]
  rw [sum_comm (f := fun h k => T k h),two_mul]

theorem linear_form (M L : ℕ) (f : ℕ → ℤ) :
    let v := fun i h : ℕ => if h ≤ i ∧ i-h < L then f (i-h) else 0
    let P := fun j : ℕ => ∑ h ∈ range M, ∑ k ∈ range M,
      if j%2 = 1 ∧ h%2 ≠ k%2 ∧ k ≤ j+h ∧ j+h-k < L then f (j+h-k) else 0
    (∑ i ∈ range (M+L), ∑ h ∈ range M, ∑ k ∈ range M,
      if h%2 ≠ k%2 then v i h*v i k else 0) =
      2 * ∑ j ∈ range L, f j * P j := by
  intro v P
  have step (i : ℕ) :
      (∑ h ∈ range M, ∑ k ∈ range M, if h%2 ≠ k%2 then v i h*v i k else 0) =
        2 * ∑ h ∈ range M, ∑ k ∈ range M,
          if h%2 ≠ k%2 ∧ (i-h)%2 = 1 then v i h*v i k else 0 :=
    orient M L i f
  simp_rw [step]
  rw [← mul_sum]
  congr 1
  dsimp only [P]
  simp_rw [mul_sum]
  rw [sum_comm, sum_comm (s := range L)]
  refine sum_congr rfl fun h hh => ?_
  rw [sum_comm,sum_comm (s := range L)]
  refine sum_congr rfl fun k _ => ?_
  rw [← shift_sum (fun j => f j * (if j%2 = 1 ∧ h%2 ≠ k%2 ∧ k ≤ j+h ∧ j+h-k < L
    then f (j+h-k) else 0)) M L h (mem_range.mp hh).le]
  refine sum_congr rfl fun i _ => ?_
  dsimp only [v]
  by_cases active : h ≤ i ∧ i-h < L
  · rw [if_pos active, if_pos active,Nat.sub_add_cancel active.1]
    split_ifs <;> first | rfl | omega
  · simp [active]

lemma fixed_coefficients (M L j : ℕ) (f g : ℕ → ℤ)
    (same : ∀ i < L, i%2 = 0 → f i = g i) :
    (∑ h ∈ range M, ∑ k ∈ range M,
      if j%2 = 1 ∧ h%2 ≠ k%2 ∧ k ≤ j+h ∧ j+h-k < L then f (j+h-k) else 0) =
    (∑ h ∈ range M, ∑ k ∈ range M,
      if j%2 = 1 ∧ h%2 ≠ k%2 ∧ k ≤ j+h ∧ j+h-k < L then g (j+h-k) else 0) := by
  refine sum_congr rfl fun h _ => sum_congr rfl fun k _ => ?_
  split
  · exact same _ (by omega) (by omega)
  · rfl

lemma orthogonal (L : ℕ) {i j : ℕ} (hi : i < L) (hj : j < L) :
    let X := fun (w : Fin L → ZMod 10) (k : ℕ) =>
      if h : k < L then (if w ⟨k,h⟩ = 0 then (9 : ℤ) else -1) else 0
    (∑ w, X w i * X w j) = if i = j then 9 * (10 : ℤ)^L else 0 := by
  classical
  intro X
  let R := fun d : ZMod 10 => Equiv.addRight (fun t : Fin L => if t.val = i then d else 0)
  let F := fun w => X w i * X w j
  let v := fun d : ZMod 10 => if d = 0 then (9 : ℤ) else -1
  have avg (w : Fin L → ZMod 10) :
      (∑ d : ZMod 10, F (R d w)) = if i = j then 90 else 0 := by
    by_cases h : i = j
    · subst j
      have e : (∑ d : ZMod 10, v d * v d) = 90 := by decide +kernel
      have step := Equiv.sum_comp (Equiv.addLeft (w ⟨i,hi⟩)) (fun d => v d * v d)
      simpa [R,F,X,v,hi] using step.trans e
    · have e : (∑ d : ZMod 10, v d) = 0 := by decide +kernel
      have step := Equiv.sum_comp (Equiv.addLeft (w ⟨i,hi⟩)) v
      have zero : ∑ d : ZMod 10, X (R d w) i = 0 := by
        simpa [R,X,v,hi] using step.trans e
      have other (d : ZMod 10) : X (R d w) j = X w j := by simp [X,hj,R,Ne.symm h]
      dsimp only [F]
      simp_rw [other]
      rw [← sum_mul,zero,zero_mul,if_neg h]
  have e := sum_comm (s := (univ : Finset (ZMod 10)))
    (t := (univ : Finset (Fin L → ZMod 10))) (f := fun d w => F (R d w))
  simp_rw [fun d => Equiv.sum_comp (R d) F,avg] at e
  simp only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_fun,ZMod.card,Fintype.card_fin,
    Nat.cast_pow,Nat.cast_ofNat] at e
  change (∑ w, F w) = _
  split_ifs at e ⊢ <;> linarith

theorem second_moment (L : ℕ) (P : ℕ → ℤ) :
    let X := fun (w : Fin L → ZMod 10) (j : ℕ) =>
      if h : j < L then (if w ⟨j,h⟩ = 0 then (9 : ℤ) else -1) else 0
    (∑ w, (∑ i ∈ range L, X w i * P i)^2) =
      9 * (10 : ℤ)^L * (∑ i ∈ range L, (P i)^2) := by
  intro X
  simp_rw [sq,sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm]
  have e (j : ℕ) (hj : j ∈ range L) :
      (∑ w, X w i * P i * (X w j * P j)) =
        if i = j then 9 * (10 : ℤ)^L * (P i * P i) else 0 := by
    have swap (w) : X w i * P i * (X w j * P j) = X w i * X w j * (P i * P j) := by ring
    simp_rw [swap,← sum_mul]
    have diag : (∑ w, X w i * X w j) = if i = j then 9 * (10 : ℤ)^L else 0 :=
      orthogonal L (mem_range.mp hi) (mem_range.mp hj)
    rw [diag]
    split
    · subst j; rfl
    · rw [zero_mul]
  rw [sum_congr rfl e]
  simp [hi]

/-- For any fixed weights, including those from arbitrary frozen
even digits, at most a fraction 9M/(2L) violates the normalized test.
The free values at zero-weight coordinates just repeat each completion
the same number of times. -/
theorem exceptional_count (M L : ℕ) (P : ℕ → ℤ) :
    let X := fun (w : Fin L → ZMod 10) (j : ℕ) =>
      if h : j < L then (if w ⟨j,h⟩ = 0 then (9 : ℤ) else -1) else 0
    let V := ∑ i ∈ range L, (P i)^2
    let bad := univ.filter (fun w : Fin L → ZMod 10 =>
      2 * (L : ℤ) * V < M * (∑ i ∈ range L, X w i * P i)^2)
    2 * (L : ℤ) * bad.card ≤ 9*M*10^L := by
  classical
  intro X V bad
  let S := fun w => ∑ i ∈ range L, X w i * P i
  have sm : (∑ w, (S w)^2) = 9*10^L*V := second_moment L P
  by_cases ne : bad.Nonempty
  · have gain : (bad.card : ℤ)*(2*L*V) < (M : ℤ)*(9*10^L*V) := by
      calc
        _ = ∑ _w ∈ bad, 2 * (L : ℤ)*V := by simp
        _ < ∑ w ∈ bad, (M : ℤ)*(S w)^2 :=
          sum_lt_sum_of_nonempty ne fun w hw => (mem_filter.mp hw).2
        _ ≤ ∑ w, (M : ℤ)*(S w)^2 :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun w _ _ => by positivity)
        _ = _ := by rw [← mul_sum,sm]
    have hv : 0 ≤ V := sum_nonneg fun i _ => sq_nonneg _
    refine (lt_of_mul_lt_mul_right ?_ hv).le
    linarith only [gain]
  rw [not_nonempty_iff_eq_empty.mp ne,card_empty,Nat.cast_zero,mul_zero]
  positivity

/-- Energy bound involving only the digits at even positions. -/
def H1 : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    let w := Nat.digits 10 (2^n)
    let L := w.length
    let M : ℕ := 10000000
    let f := fun j : ℕ => if w.getD j 0 = 0 then (9 : ℤ) else -1
    let P := fun j : ℕ => ∑ h ∈ range M, ∑ k ∈ range M,
      if j%2 = 1 ∧ h%2 ≠ k%2 ∧ k ≤ j+h ∧ j+h-k < L then f (j+h-k) else 0
    (∑ j ∈ range L, (P j)^2) ≤ 9 * (M : ℤ)^3 * L

/-- Deviation of the odd-position digits against the fixed weights. -/
def H2 : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    let w := Nat.digits 10 (2^n)
    let L := w.length
    let M : ℕ := 10000000
    let f := fun j : ℕ => if w.getD j 0 = 0 then (9 : ℤ) else -1
    let P := fun j : ℕ => ∑ h ∈ range M, ∑ k ∈ range M,
      if j%2 = 1 ∧ h%2 ≠ k%2 ∧ k ≤ j+h ∧ j+h-k < L then f (j+h-k) else 0
    (M : ℤ) * (∑ j ∈ range L, f j * P j)^2 ≤
      2 * (L : ℤ) * (∑ j ∈ range L, (P j)^2)

lemma combine (L M : ℕ) (hm : 0 < M) (V S : ℤ)
    (energy : V ≤ 9 * (M : ℤ)^3 * L) (test : (M : ℤ)*S^2 ≤ 2*L*V) :
    2*S ≤ 9 * (M : ℤ) * L := by
  have sq : S^2 ≤ 18 * (M : ℤ)^2 * (L : ℤ)^2 := by
    refine le_of_mul_le_mul_left ?_ (show 0 < (M : ℤ) by exact_mod_cast hm)
    linarith only [test,mul_le_mul_of_nonneg_left energy (show 0 ≤ 2*(L : ℤ) by positivity)]
  have nonneg : 0 ≤ 9 * (M : ℤ) * L := by positivity
  by_contra! h
  have lt := sq_lt_sq' (show -(2*S) < 9 * (M : ℤ)*L by omega) h
  nlinarith only [sq,lt,sq_nonneg ((M : ℤ)*L)]

theorem main : H1 → H2 → OMA.R_oeis_a330024_c2_R1.H2 := by
  rintro ⟨N,energy⟩ ⟨K,test⟩
  refine ⟨max N K,?_⟩
  intro n hn
  let w := Nat.digits 10 (2^n)
  let L := w.length
  let M : ℕ := 10000000
  let f := fun j : ℕ => if w.getD j 0 = 0 then (9 : ℤ) else -1
  let P := fun j : ℕ => ∑ h ∈ range M, ∑ k ∈ range M,
    if j%2 = 1 ∧ h%2 ≠ k%2 ∧ k ≤ j+h ∧ j+h-k < L then f (j+h-k) else 0
  exact (linear_form M L f).trans_le (combine L M (by norm_num [M])
    (∑ j ∈ range L, (P j)^2) (∑ j ∈ range L, f j * P j)
    (energy n (by omega)) (test n (by omega)))

end OMA.R_oeis_a330024_c2_R1_H2_R1
