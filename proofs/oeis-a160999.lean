import OMAStatements.S_oeis_a160999

-- Adapted from @jleguina's generating-function proof. Here the
-- Motzkin equation acts directly on successive pairs of columns.
open OMA.S_oeis_a160999 Finset PowerSeries

noncomputable def θ (F : ℚ⟦X⟧) : ℚ⟦X⟧ := PowerSeries.mk fun n => (n : ℚ) * coeff n F

lemma coeff_θ (F : ℚ⟦X⟧) (n : ℕ) : coeff n (θ F) = n * coeff n F := coeff_mk _ _

lemma θ_add (F G : ℚ⟦X⟧) : θ (F + G) = θ F + θ G := by
  ext n
  simp [coeff_θ, mul_add]

lemma θ_sub (F G : ℚ⟦X⟧) : θ (F - G) = θ F - θ G := by
  ext n
  simp [coeff_θ, mul_sub]

lemma θ_mul (F G : ℚ⟦X⟧) : θ (F * G) = θ F * G + F * θ G := by
  ext n
  simp only [coeff_θ, map_add, coeff_mul, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl (fun p hp => ?_)
  rw [HasAntidiagonal.mem_antidiagonal] at hp
  rw [← hp]
  push_cast
  ring

lemma θ_C (c : ℚ) : θ (C c) = 0 := by
  ext n
  rw [coeff_θ, coeff_C]
  split_ifs with h <;> simp [h]

lemma θ_one : θ 1 = 0 := by
  rw [← map_one C, θ_C]

lemma θ_ofNat (c : ℕ) [c.AtLeastTwo] : θ (no_index (OfNat.ofNat c : ℚ⟦X⟧)) = 0 := by
  rw [← map_ofNat C c, θ_C]

lemma θ_X : θ X = X := by
  ext n
  rw [coeff_θ, coeff_X]
  split_ifs with h <;> simp [h]

lemma θ_X_pow (k : ℕ) : θ (X ^ k) = (k : ℚ⟦X⟧) * X ^ k := by
  ext n
  rw [coeff_θ, coeff_X_pow, ← map_natCast C, coeff_C_mul, coeff_X_pow]
  split_ifs with h <;> simp [h]

/-! ### The Motzkin series -/

/-- The Motzkin numbers: m(n+1) = m(n) + sum_(k<n) m(k) m(n-1-k). -/
def mz : ℕ → ℚ
  | 0 => 1
  | n + 1 => mz n + ∑ k : Fin n, mz k * mz (n - 1 - k)

/-- The Motzkin series M = 1 + X M + X^2 M^2. -/
noncomputable def M : ℚ⟦X⟧ := PowerSeries.mk mz

lemma M_quad : M = 1 + X * M + X ^ 2 * M ^ 2 := by
  ext n
  rcases n with _ | _ | m
  · simp [M, mz]
  · simp [M, mz, coeff_X_pow_mul', coeff_one]
  · have h1 : coeff (m + 1 + 1) (X * M) = mz (m + 1) := by
      rw [coeff_succ_X_mul]
      simp [M]
    have h2 : coeff (m + 1 + 1) (X ^ 2 * M ^ 2) = ∑ p ∈ antidiagonal m, mz p.1 * mz p.2 := by
      rw [coeff_X_pow_mul', if_pos (by omega), show m + 1 + 1 - 2 = m by omega, pow_two, coeff_mul]
      simp [M]
    rw [map_add, map_add, h1, h2, coeff_one, if_neg (by omega), zero_add]
    simp only [M, coeff_mk]
    rw [mz, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, ← Fin.sum_univ_eq_sum_range]
    simp

lemma M_const : constantCoeff M = 1 := by
  simp [M, ← coeff_zero_eq_constantCoeff_apply, mz]

/-- θ M from the quadratic: (1 - 2X - 3X^2) θ M = (3X^2 + 3X - 2) M + 2. -/
lemma θM : (1 - 2 * X - 3 * X ^ 2) * θ M = (3 * X ^ 2 + 3 * X - 2) * M + 2 := by
  have hq := M_quad
  have h := congrArg θ hq
  rw [θ_add, θ_add, θ_one, θ_mul, θ_mul, θ_X, θ_X_pow, pow_two M, θ_mul] at h
  push_cast at h
  linear_combination (1 - X - 2 * X ^ 2 * M) * h + (2 + 4 * X ^ 2 * M + 4 * X ^ 2 * θ M) * hq

lemma θ_neg (F : ℚ⟦X⟧) : θ (-F) = -θ F := by
  ext n
  simp [coeff_θ]

private def u (n d : ℕ) := if d ≤ 2*n then T n (2*n-d) else 0

private noncomputable def F (d : ℕ) : ℚ⟦X⟧ := mk (fun n => (u n d : ℚ))

private lemma low (n k : ℕ) (h : k ≤ 2*n) (hz : k < 3 ∨ k=2*n) :
    T n k = if k=1 then 0 else 1 := by
  cases n
  · have : k=0 := by omega
    simp [T,this]
  · rw [T,if_neg (by omega)]
    split <;> simp_all

private lemma Fzero : (1-X)*F 0 = 1 := by
  have h (m : ℕ) : u m 0 = 1 := by simp [u,low m _ le_rfl (.inr rfl)] <;> omega
  ext n; cases n <;> simp [sub_mul,F,coeff_succ_X_mul,h,coeff_one]

-- Reverse the columns. Away from the lower end of the row we have an
-- ordinary three-term walk. The two corrections are concentrated on
-- the last two nontrivial diagonals of the boundary.
private lemma walk (n d : ℕ) (hd : 0 < d) :
    (u (n+1) d : ℚ) = u n (d-1) + u n d + u n (d+1) +
      (if d=2*n+2 then 1 else 0) - (if d=2*n+1 then 1 else 0) := by
  by_cases h : d < 2*n
  · simp (disch := omega) only [u,if_pos,if_neg]
    rw [T,if_neg (by omega),if_neg (by omega),if_neg (by omega),
        show 2*(n+1)-d-3=2*n-(d+1) by omega,show 2*(n+1)-d-2=2*n-d by omega,
        show 2*(n+1)-d-1=2*n-(d-1) by omega]
    push_cast; ring
  rcases show d=2*n ∨ d=2*n+1 ∨ d=2*n+2 ∨ 2*n+2<d by omega with e|e|e|e <;>
    simp (disch := omega) only [u,if_pos,if_neg,low] <;> norm_num

private lemma vert (j : ℕ) :
    F (2*j+1) = X*(F (2*j) + F (2*j+1) + F (2*j+2) - X^j) ∧
    F (2*j+2) = X*(F (2*j+1) + F (2*j+2) + F (2*j+3) + X^j) := by
  constructor <;> ext n <;> cases n with
  | zero => simp [F,u]
  | succ n =>
    simp (disch := omega) only [coeff_succ_X_mul,map_add,map_sub,F,coeff_mk,coeff_X_pow,walk,Nat.add_sub_cancel,show 2*j+2-1=2*j+1 by omega]
    split_ifs <;> first | omega | ring

private noncomputable def G (j : ℕ) := F (2*j+1) - X*M*F (2*j)

-- Cancel the central column using the Motzkin equation. The error
-- after two steps is a multiple of X², so its low coefficients vanish.
private lemma pair (j : ℕ) :
    G j = X^(j+1)*M*(-1+X*M) + X^2*M^2*G (j+1) := by
  rw [G,G,show 2*(j+1)=2*j+2 by omega]
  simp only [pow_succ]
  linear_combination M * (vert j).1 + X*M^2 * (vert j).2 -
      (F (2*j+1) + X*M*F (2*j+2)) * M_quad

private lemma shift : G 1 = X*G 0 := by
  let H := fun j => G (j+1) - X*G j
  have step (j) : H j = X * (X*M^2*H (j+1)) := by
    unfold H
    linear_combination pair (j+1) - X * pair j
  have van (n : ℕ) : ∀ j, coeff n (H j) = 0 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro j
      rw [step]
      cases n with
      | zero => simp
      | succ n =>
        rw [coeff_succ_X_mul,coeff_mul]
        refine sum_eq_zero fun p hp => ?_
        rw [HasAntidiagonal.mem_antidiagonal] at hp
        rw [ih p.2 (by omega),mul_zero]
  apply sub_eq_zero.mp
  ext n
  exact (van n 0).trans (map_zero _).symm

private lemma first_column : (1-4*X+2*X^2+X^4)*(F 1) = (2*X^2-2*X^3) + (-2*X^3-2*X^4)*M := by
  have k : (1-X^3*M^2)*(F 1-X*M*F 0) = X*M*(-1+X*M) := by
    have v := pair 0
    rw [shift,G] at v
    linear_combination v
  apply mul_left_cancel₀ (show (1-X^3*M^2 : ℚ⟦X⟧) ≠ 0 by
    intro e; simpa using congrArg constantCoeff e)
  linear_combination (1-4*X+2*X^2+X^4)*k + (1-3*X-X^2-X^3)*(1-X^3*M^2)*X*M*Fzero + (2*X^2-2*X^3+(X^2-3*X^3+X^4+X^5)*M)*M_quad

private lemma row (n : ℕ) : (a n : ℚ) = ∑ j ∈ range (2*n+1), (u n j : ℚ) := by
  unfold a
  push_cast
  rw [← sum_range_reflect]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rw [u,if_pos (by omega),Nat.add_sub_cancel]

private lemma rowsum (n : ℕ) : (a (n+1) : ℚ) = 3*a n-1-u n 1 := by
  let f := fun j => (u n j : ℚ)
  have z (m : ℕ) : (u m 0 : ℚ) = 1 := by
    simp [u,low m _ le_rfl (.inr rfl)] <;> omega
  have g (j : ℕ) : ∑ i ∈ range (2*n+2), f (i+j+1) =
      (∑ i ∈ range (2*n+2), f (i+j)) - f j := by
    have e := sum_range_succ' (fun i => f (i+j)) (2*n+2)
    rw [sum_range_succ] at e
    have h : f (2*n+2+j) = 0 := by simp [f,u,show ¬2*n+2+j ≤ 2*n by omega]
    rw [h] at e
    simp only [add_zero,zero_add,show ∀ i, i+1+j=i+j+1 by intro i; omega] at e
    exact eq_sub_of_add_eq e.symm
  have b : ∑ i ∈ range (2*n+2), f i = (a n : ℚ) := by
    rw [sum_range_succ,row]
    simp [f,u,show ¬2*n+1 ≤ 2*n by omega]
  have l := g 0
  simp only [add_zero,b,f,z] at l
  have r := g 1
  simp only [f,l] at r
  have w (i : ℕ) : (u (n+1) (i+1) : ℚ) = f i + f (i+1) + f (i+1+1) +
      (if i=2*n+1 then 1 else 0) - (if i=2*n then 1 else 0) := by
    rw [walk _ _ (by omega),Nat.add_sub_cancel]; unfold f
    split_ifs <;> first | rfl | omega
  rw [row,show 2*(n+1)+1=2*n+2+1 by omega,sum_range_succ',z]
  simp only [w,sum_sub_distrib,sum_add_distrib,b,f,l,r]
  simp [show 2*n+1<2*n+2 by omega,show 2*n<2*n+2 by omega]
  ring

private noncomputable def total : ℚ⟦X⟧ := mk fun n => (a n : ℚ)

private lemma total_eq : (1-X)*((1-3*X)*total + X*F 1) = 1-2*X := by
  have h : (1-3*X)*total + X*F 1 = PowerSeries.mk (fun n => if n=0 then (1:ℚ) else -1) := by
    rw [show (1-3*X)*total + X*F 1 = total-X*(C 3*total-F 1) by rw [map_ofNat]; ring]
    ext n
    cases n
    · simp [total,show a 0 = 1 by decide]
    · simp only [map_sub,coeff_succ_X_mul,coeff_C_mul,total,F,coeff_mk,rowsum,if_neg (Nat.succ_ne_zero _)]
      ring
  rw [h,← map_ofNat C 2]
  ext n
  rcases n with _|_|n <;> simp [sub_mul,coeff_succ_X_mul,coeff_one,coeff_X] <;> norm_num

private lemma eqF : (1-7*X+14*X^2-6*X^3+X^4-3*X^5)*total =
    (1-5*X+5*X^2-X^3+4*X^4) + (2*X^4+2*X^5)*M := by
  linear_combination (1-3*X-X^2-X^3)*total_eq - X*first_column

-- Differentiate once and eliminate θM using the same quadratic.
set_option maxHeartbeats 1600000 in
private lemma ode : - θ (total) + C 6*(X^1*θ (total)) - C 7*(X^2*θ (total)) - C 8*(X^3*θ (total)) + C 5*(X^4*θ (total)) + C 2*(X^5*θ (total)) + C 3*(X^6*θ (total))
    + (C 2*(total) - C 5*(X^1*total) - C 13*(X^2*total) + C 30*(X^3*total) - C 8*(X^4*total) + C 7*(X^5*total) + C 3*(X^6*total)) =
    C 2*(1) - C 3*(X^1) - C 11*(X^2) + C 13*(X^3) - C 5*(X^4) := by
  have e := eqF
  have h := congrArg θ e
  simp only [θ_add,θ_mul,θ_neg,θ_sub,θ_one,θ_ofNat,θ_X,θ_X_pow] at h
  push_cast at h
  simp only [map_ofNat]
  apply mul_left_cancel₀ (show (1-3*X : ℚ⟦X⟧) ≠ 0 by intro e; simpa using congrArg constantCoeff e)
  linear_combination (2-4*X-12*X^2) * e + (-1+2*X+3*X^2) * h + (-2*X^4*(X+1)) * θM

set_option maxHeartbeats 900000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a160999.main := by
  intro n hn
  have h := congrArg (coeff n) ode
  simp (disch := omega) only [map_add,map_sub,neg_mul,map_neg,coeff_C_mul,coeff_X_pow_mul',coeff_X_pow,
    coeff_one,coeff_θ,total,coeff_mk,if_pos,if_neg,Nat.cast_sub] at h
  qify
  linear_combination h
