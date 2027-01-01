import OMAStatements.S_oeis_a093964

open PowerSeries Finset OMA.S_oeis_a093964
noncomputable section

private abbrev P := PowerSeries ℚ
private def W (k : ℕ) : P :=
  mk fun n => ∑ i ∈ range (n+1), (n.choose i : ℚ) * (i.factorial * (i.choose k : ℚ))
private def L (k : ℕ) : P := C ((k+1:ℕ):ℚ) * X
private def D (k : ℕ) : P := 1 - C (2 * ((k+1:ℕ):ℚ)) * X
private def R (k : ℕ) := D k * W k - L k * W (k+1)

private lemma R_zero : R 0 = 1 := by
  ext n
  cases n with
  | zero => simp [R,L,D,W,sub_mul,mul_assoc]
  | succ n =>
    simp only [R,D,L,W,sub_mul,mul_assoc,one_mul,map_sub,coeff_C_mul,coeff_succ_X_mul,
      coeff_mk,coeff_one,if_neg (Nat.succ_ne_zero n)]
    rw [sum_choose_succ_mul (fun i _ => (i.factorial : ℚ) * (i.choose 0 : ℚ))]
    simp only [← sum_add_distrib,mul_sum,← sum_sub_distrib,Nat.zero_add,Nat.choose_zero_right,Nat.choose_one_right,
      Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
    exact sum_eq_zero fun i _ => by ring

private lemma R_next (k : ℕ) : R (k+1) = L k * W k := by
  ext n
  cases n with
  | zero => simp [R,L,D,W,sub_mul,mul_assoc]
  | succ n =>
    simp only [R,D,L,W,sub_mul,mul_assoc,one_mul,map_sub,coeff_C_mul,coeff_succ_X_mul,coeff_mk]
    rw [sum_choose_succ_mul (fun i _ => (i.factorial : ℚ) * (i.choose (k+1) : ℚ))]
    simp only [← sum_add_distrib,mul_sum,← sum_sub_distrib,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
    refine sum_congr rfl fun i _ => ?_
    have e (t : ℕ) : ((i:ℚ)+1) * i.choose t =
        ((i.choose t:ℚ) + i.choose (t+1)) * ((t:ℚ)+1) := by
      exact_mod_cast (Nat.add_one_mul_choose_eq i t).trans (by rw [Nat.choose_succ_succ'])
    rw [Nat.choose_succ_succ',Nat.cast_add]
    have t := e (k+1)
    rw [Nat.cast_succ] at t
    linear_combination (n.choose i : ℚ)*i.factorial * (e k + t)

private lemma W_one : W 1 = mk (fun n => (a093964 n:ℚ)) := by
  ext n
  have e : range (n+1) = insert 0 (Icc 1 n) := by
    ext i
    simp only [mem_range,mem_insert,mem_Icc]
    omega
  simp only [W,coeff_mk,e,sum_insert (by simp : 0 ∉ Icc 1 n),Nat.choose_one_right,
    Nat.cast_zero,mul_zero,zero_add,a093964,Nat.cast_sum,Nat.cast_mul]
  exact sum_congr rfl fun i _ => by ring

theorem OMA.solution : type_of% @OMA.S_oeis_a093964.main := by
  intro T _ h
  let E (k : ℕ) := D k * W k - T k * R k
  have step (k : ℕ) : D (k+1) * E k = L k * T k * E (k+1) := by
    have e := h k
    rw [map_pow,← mul_pow] at e
    change (L k ^ 2 * T (k+1) - D k * D (k+1)) * (T k - 1) =
      -(L k ^ 2 * T (k+1)) at e
    unfold E
    rw [R_next,R]
    linear_combination W k * e
  have vanish (n k : ℕ) : (X:P)^n ∣ E k := by
    induction n generalizing k with
    | zero => simp
    | succ n ih =>
      obtain ⟨u,hu⟩ := ih k
      obtain ⟨v,hv⟩ := ih (k+1)
      let a := C (2 * ((k+1+1:ℕ):ℚ))
      let b := C ((k+1:ℕ):ℚ)
      refine ⟨a*u + b*T k*v, ?_⟩
      have e := step k
      change (1-a*X)*E k = b*X*T k*E (k+1) at e
      linear_combination e + a*X*hu + b*X*T k*hv
  have z : E 0 = 0 := by
    ext n
    exact (X_pow_dvd_iff.mp (vanish (n+1) 0) n (by omega)).trans (map_zero _).symm
  unfold E at z
  rw [R_zero,mul_one,sub_eq_zero] at z
  have t := R_zero
  unfold R at t
  rw [z,zero_add,W_one,show L 0 = X by simp [L]] at t
  exact sub_eq_iff_eq_add.mp t
end
