import OMAReductions.R_oeis_a384955_R1_H1_R1_H1_R1_H1_R1
import Mathlib

open OMA.R_oeis_a384955_R1_H1_R1_H1_R1

theorem digit_rep {d : ℕ} (h : d < 10) :
    ∃ a b c u : ℕ, d.factorial = 2^a*3^b*7^c*10^u ∧
      2*c ≤ b ∧ b+c ≤ a ∧ 2*a ≤ 2*b+d ∧ 3*b ≤ 3*c+d ∧
      7*b+5*c ≤ 4*a+d ∧ 2*a+6*b ≤ 9*c+3*d ∧
      7*a+3*b ≤ 6*d ∧ 2*a+3*b+30*c ≤ 6*d := by
  interval_cases d
  · exact ⟨0,0,0,0,by decide⟩
  · exact ⟨0,0,0,0,by decide⟩
  · exact ⟨1,0,0,0,by decide⟩
  · exact ⟨1,1,0,0,by decide⟩
  · exact ⟨3,1,0,0,by decide⟩
  · exact ⟨2,1,0,1,by decide⟩
  · exact ⟨3,2,0,1,by decide⟩
  · exact ⟨3,2,1,1,by decide⟩
  · exact ⟨6,2,1,1,by decide⟩
  · exact ⟨6,4,1,1,by decide⟩


theorem list_rep (ds : List ℕ) (h : ∀ d ∈ ds, d < 10) :
    ∃ a b c u : ℕ, (ds.map Nat.factorial).prod = 2^a*3^b*7^c*10^u ∧
      2*c ≤ b ∧ b+c ≤ a ∧ 2*a ≤ 2*b+ds.sum ∧ 3*b ≤ 3*c+ds.sum ∧
      7*b+5*c ≤ 4*a+ds.sum ∧ 2*a+6*b ≤ 9*c+3*ds.sum ∧
      7*a+3*b ≤ 6*ds.sum ∧ 2*a+3*b+30*c ≤ 6*ds.sum := by
  induction ds with
  | nil => exact ⟨0,0,0,0,by decide⟩
  | cons d ds ih =>
    obtain ⟨a,b,c,u,e,ha,hb,hc,hd,he,hf,hg,hh⟩ := digit_rep (h d (by simp))
    obtain ⟨i,j,k,l,q,ia,ib,ic,id',ie,if',ig,ih'⟩ := ih (fun x hx => h x (by simp [hx]))
    refine ⟨a+i,b+j,c+k,u+l,?_,?_⟩
    · rw [List.map_cons,List.prod_cons,e,q,pow_add,pow_add,pow_add,pow_add]
      ac_rfl
    · rw [List.sum_cons]
      exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩

theorem strip_equation {A N a b c u : ℕ} (npos : N ≠ 0)
    (eq : N * (2^a*3^b*7^c*10^u) = A)
    (dv : 10^(N.factorization 5) ∣ N) :
    (N / 10^(N.factorization 5)) * (2^a*3^b*7^c) = A / 10^(A.factorization 5) := by
  have ten : Nat.factorization 10 5 = 1 := by
    rw [show 10 = 2*5 by rfl,Nat.factorization_mul (by decide) (by decide),Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 5 ∣ 2),zero_add]
    simpa using Nat.factorization_pow_self (n := 1) (by decide : Nat.Prime 5)
  have v : A.factorization 5 = N.factorization 5 + u := by
    rw [← eq,Nat.factorization_mul npos (by positivity),Finsupp.add_apply,
      Nat.factorization_mul (by positivity) (by positivity),Finsupp.add_apply,
      Nat.factorization_mul (by positivity) (by positivity),Finsupp.add_apply,
      Nat.factorization_mul (by positivity) (by positivity),Finsupp.add_apply]
    simp only [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,ten,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 5 ∣ 2),
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 5 ∣ 3),
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 5 ∣ 7)]
    simp
  have mul : N / 10^(N.factorization 5) * (2^a*3^b*7^c) * 10^(A.factorization 5) = A := by
    rw [v,pow_add,← eq]
    conv_rhs => lhs; rw [← Nat.div_mul_cancel dv]
    ac_rfl
  exact (Nat.eq_div_of_mul_eq_left (by positivity) mul)


private def partSum : ℕ → ℕ → ℕ
  | 0,_ => 0
  | k+1,n => n%10 + partSum k (n/10)

private theorem part_le (k n : ℕ) : partSum k n ≤ (Nat.digits 10 n).sum := by
  induction k generalizing n with
  | zero => simp [partSum]
  | succ k ih =>
    rw [partSum]
    by_cases hn : n = 0
    · simpa [hn] using ih 0
    rw [Nat.digits_of_two_le_of_pos (by decide : 2 ≤ 10) (Nat.pos_of_ne_zero hn),List.sum_cons]
    exact Nat.add_le_add le_rfl (ih (n/10))

private def allBelow : ℕ → (ℕ → Bool) → Bool
  | 0,_ => true
  | n+1,g => g n && allBelow n g

private theorem checked {N : ℕ} {g : ℕ → Bool} (ok : allBelow N g = true) :
    ∀ i < N, g i = true := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [allBelow,Bool.and_eq_true] at ok
    intro i hi
    rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with h|h
    · exact h.symm ▸ ok.1
    · exact ih ok.2 _ h

private def runTest (s K : ℕ) : Bool :=
  let F := s.factorial / 10^(s/5+s/25)
  allBelow K fun c =>
    allBelow (s/3 + c + 1) fun b =>
      allBelow (3*s/4 + 1) fun a =>
        let D := 2^a*3^b*7^c
        if b < 2*c || a < b+c || 2*b+s < 2*a || 4*a+s < 7*b+5*c ||
          9*c+3*s < 2*a+6*b || 6*s < 7*a+3*b || 6*s < 2*a+3*b+30*c || F%D != 0
        then true else decide (s < partSum (s/2) (F/D))


private theorem cert_result {s a b c m : ℕ}
    (h : 2*c ≤ b ∧ b+c ≤ a ∧ 2*a ≤ 2*b+s ∧ 3*b ≤ 3*c+s ∧
      7*b+5*c ≤ 4*a+s ∧ 2*a+6*b ≤ 9*c+3*s ∧
      7*a+3*b ≤ 6*s ∧ 2*a+3*b+30*c ≤ 6*s)
    (hval : s.factorial.factorization 5 = s/5+s/25)
    (check : runTest s (s/7+1) = true)
    (e : m * (2^a*3^b*7^c) = s.factorial / 10^(s.factorial.factorization 5)) :
    s < (Nat.digits 10 m).sum := by
  obtain ⟨ha,hb,hc,hd,he,hf,hg,hh⟩ := h
  unfold runTest at check
  have C := checked check c (by omega)
  have B := checked C b (by omega)
  have A := checked B a (by omega)
  have dv : (s.factorial / 10^(s/5+s/25)) % (2^a*3^b*7^c) = 0 := by
    rw [← hval,← e,Nat.mul_mod_left]
  simp [not_lt.mpr ha,not_lt.mpr hb,not_lt.mpr hc,not_lt.mpr he,not_lt.mpr hf,
    not_lt.mpr hg,not_lt.mpr hh,dv] at A
  rw [← hval,← e,Nat.mul_div_cancel _ (by positivity)] at A
  exact A.trans_le (part_le _ _)

set_option maxHeartbeats 3000000 in
private theorem cert54 : runTest 54 (54/7+1) = true := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a384955_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro ds digits _ _ s N m dv
  obtain ⟨a,b,c,u,eq,h⟩ := list_rep ds digits
  have ne : N ≠ 0 := by
    intro z
    have v := Nat.div_mul_cancel (fact_prod_dvd ds)
    change N * _ = _ at v
    rw [z,zero_mul] at v
    exact Nat.factorial_ne_zero _ v.symm
  have e : m * (2^a*3^b*7^c) = s.factorial / 10^(s.factorial.factorization 5) :=
    strip_equation ne (by rw [← eq]; exact Nat.div_mul_cancel (fact_prod_dvd ds)) dv
  obtain ⟨ha,hb,hc,hd,he,hf,hg,hh⟩ := h
  refine ⟨a,b,c,e,ha,hb,hc,hd,he,hf,hg,hh,?_⟩
  intro hs
  refine cert_result ⟨ha,hb,hc,hd,he,hf,hg,hh⟩ ?_ ?_ e
  · rw [hs,Nat.factorization_factorial (by decide : Nat.Prime 5) (by decide : Nat.log 5 54 < 3)]
    decide
  · rw [hs]
    exact cert54
