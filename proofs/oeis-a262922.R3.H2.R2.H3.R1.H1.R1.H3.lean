import OMAReductions.R_oeis_a262922_R3_H2_R2_H3_R1_H1_R1


open OMA.S_oeis_a262922 in
private theorem recurrence_step262922 (R u n : ℕ) :
    sequence R u (n + 1) =
      if (sequence R u n).gcd (n + 2) = 1 then sequence R u n + (n + 2) + R
      else sequence R u n / (sequence R u n).gcd (n + 2) := by
  rfl

/-!
In @Deathtr0yer's split for arbitrary even T = 2t, put x(k) = a(2k).
When all odd steps add and even steps have gcd at most two, x lies
between 4k - C and 12k + C. A late even addition cannot have a
nonincreasing value after shifting by T. If it did, growth at the two
nearby odd additions would put x(k+t) close to the upper bound. This
forces another even addition at k+t-1. Its value must also be
nonincreasing by periodicity and parity, giving an incompatible bound.
-/

namespace A262922Bound

open OMA.S_oeis_a262922

def B (R u T n : ℕ) : Prop := (sequence R u n).gcd (n+2) ≠ 1 ∨
  sequence R u (n+1+T) ≤ sequence R u (n+1)

theorem grow (R u t N M : ℕ) (ht : 3 ≤ t) (hM : N ≤ M)
    (period : ∀ n ≥ N, B R u (t+t) (n+(t+t)) ↔ B R u (t+t) n)
    (odd : ∀ k ≥ M, (sequence R u (2*k+1)).gcd (2*k+3) = 1)
    (i : ℕ) (hi : M ≤ i) :
    sequence R u (2*(i+1)) < sequence R u (2*(i+t+1)) := by
  by_contra! h
  have low (j : ℕ) : B R u (t+t) (2*(i+j*t)+1) := by
    induction j with
    | zero =>
      simp only [Nat.zero_mul,Nat.add_zero]
      right
      rwa [show 2*i+1+1+(t+t) = 2*(i+t+1) by omega,
        show 2*i+1+1 = 2*(i+1) by omega]
    | succ j ih =>
      rw [Nat.succ_mul j t, show 2*(i+(j*t+t))+1 = 2*(i+j*t)+1+(t+t) by omega]
      exact (period _ (by omega)).mpr ih
  have cap (j : ℕ) : sequence R u (2*(i+j*t)+2) ≤ sequence R u (2*(i+1)) := by
    induction j with
    | zero =>
      rw [Nat.zero_mul t,Nat.add_zero i,show 2*i+2=2*(i+1) by omega]
    | succ j ih =>
      have hh := (low j).resolve_left (fun bad => bad (odd _ (by omega)))
      rw [Nat.succ_mul j t,show 2*(i+(j*t+t))+2=2*(i+j*t)+1+1+(t+t) by omega]
      exact hh.trans ih
  let j := sequence R u (2*(i+1))
  have hh := cap j
  have hj : j ≤ j*t := Nat.le_mul_of_pos_right _ (by omega)
  rw [recurrence_step262922 R u (2*(i+j*t)+1), if_pos (odd _ (by omega))] at hh
  change _ ≤ j at hh
  omega

theorem addsGrow (R u t N M : ℕ) (ht : 3 ≤ t) (hM : N ≤ M)
    (period : ∀ n ≥ N, B R u (t+t) (n+(t+t)) ↔ B R u (t+t) n)
    (odd : ∀ k ≥ M, (sequence R u (2*k+1)).gcd (2*k+3) = 1)
    (even : ∀ k ≥ M, (sequence R u (2*k)).gcd (2*k+2) ≤ 2) :
    ∃ L ≥ M, ∀ k ≥ L, (sequence R u (2*k)).gcd (2*k+2) = 1 → ¬ B R u (t+t) (2*k) := by
  let x (i : ℕ) := sequence R u (2*i)
  let y (i : ℕ) := sequence R u (2*i+1)
  let A (i : ℕ) := (x i).gcd (2*i+2) = 1
  have hodd (i : ℕ) (hi : M ≤ i) : x (i+1) = y i + (2*i+3) + R := by
    dsimp only [x,y]
    rw [show 2*(i+1)=2*i+1+1 by omega, recurrence_step262922 R u (2*i+1), if_pos (odd i hi)]
  have add (i : ℕ) (ha : A i) : y i = x i + (2*i+2) + R := by
    dsimp only [x,y]
    rw [recurrence_step262922 R u (2*i),if_pos ha]
  have div (i : ℕ) (hi : M ≤ i) (hd : ¬ A i) : 2*y i = x i := by
    have hg : (x i).gcd (2*i+2) = 2 := by
      have hp := Nat.gcd_pos_of_pos_right (x i) (show 0 < 2*i+2 by omega)
      have h : (x i).gcd (2*i+2) ≤ 2 := even i hi
      dsimp [A] at hd
      omega
    have dv := Nat.gcd_dvd_left (x i) (2*i+2)
    rw [hg] at dv
    dsimp only [A,x,y] at *
    rw [recurrence_step262922 R u (2*i),if_neg hd,hg,Nat.mul_div_cancel' dv]
  have separate (i : ℕ) (hi : M ≤ i) (ha : A i) : ¬ A (i+1) := by
    have ho := hodd i hi
    have he := add i ha
    dsimp [A] at *
    have hoddX : ¬ 2 ∣ x i := by
      intro h
      have hh := Nat.dvd_gcd h (by omega : 2 ∣ 2*i+2)
      omega
    have hh := Nat.dvd_gcd (by omega : 2 ∣ x (i+1)) (by omega : 2 ∣ 2*(i+1)+2)
    omega
  let C := x M + 4*M + 10*R + 10
  have hr : 10*R+10 ≤ C := by dsimp [C];omega
  have bounds (i : ℕ) (hi : M ≤ i) :
      4*i ≤ x i + C ∧ x i ≤ 12*i+C ∧ (A i → x i + 2*R ≤ 8*i+C) := by
    induction i,hi using Nat.le_induction with
    | base => dsimp [C];omega
    | succ i hi ih =>
      have ho := hodd i hi
      by_cases ha : A i
      · have he := add i ha
        have sep := separate i hi ha
        have hx := ih.2.2 ha
        exact ⟨by omega,by omega,fun hh => (sep hh).elim⟩
      · have he := div i hi ha
        exact ⟨by omega,by omega,fun _ => by omega⟩
  have gap (i : ℕ) (hi : M+1 ≤ i) (ha : A i) (hb : B R u (t+t) (2*i)) :
      2*x i + 4*i + 4 + 2*R < x (i+t) + 4*t := by
    have he := add i ha
    have bound : y (i+t) ≤ y i := by
      dsimp only [y]
      rw [show 2*(i+t)+1 = 2*i+1+(t+t) by omega]
      exact hb.resolve_left (fun bad => bad ha)
    have before := grow R u t N M ht hM period odd (i-1) (by omega)
    rw [show i-1+1=i by omega, show i-1+t+1=i+t by omega] at before
    change x i < x (i+t) at before
    have hd : ¬ A (i+t) := by
      intro h
      have := add _ h
      omega
    have hdiv := div (i+t) (by omega) hd
    have after := grow R u t N M ht hM period odd i (by omega)
    change x (i+1) < x (i+t+1) at after
    rw [hodd i (by omega),hodd (i+t) (by omega)] at after
    omega
  refine ⟨M+C*5+20*t+5,by omega,?_⟩
  intro k hk ha hb
  have hp := gap k (by omega) ha hb
  have low := (bounds k (by omega)).1
  obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero (show k+t ≠ 0 by omega)
  change k+t = i+1 at hi
  have ho := hodd i (by omega)
  rw [hi] at hp
  by_cases hai : A i
  · have hb' : B R u (t+t) (2*i) := by
      rw [show 2*i=2*(k-1)+(t+t) by omega,period _ (by omega)]
      left
      intro h
      have hh := separate (k-1) (by omega) h
      rw [show k-1+1=k by omega] at hh
      exact hh ha
    have gp := gap i (by omega) hai hb'
    have upper := (bounds (i+t) (by omega)).2.1
    have he := add i hai
    omega
  · have he := div i (by omega) hai
    have upper := (bounds i (by omega)).2.1
    omega

end A262922Bound

theorem OMA.solution : OMA.R_oeis_a262922_R3_H2_R2_H3_R1_H1_R1.H3 := by
  intro R u T N M _ _ hT he hM period bound odd even often
  obtain ⟨t,rfl⟩ := he
  obtain ⟨L,hL,after⟩ := A262922Bound.addsGrow R u t N M (by omega) hM period odd even
  obtain ⟨k,hk,hg⟩ := often L hL
  exact after k hk hg (bound k (by omega))
