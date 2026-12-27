import OMAReductions.R_oeis_a262922_R3_H2_R2_H1_R1


open OMA.S_oeis_a262922 in
private theorem recurrence_step262922 (R u n : ℕ) :
    sequence R u (n + 1) =
      if (sequence R u n).gcd (n + 2) = 1 then sequence R u n + (n + 2) + R
      else sequence R u n / (sequence R u n).gcd (n + 2) := by
  rfl

/-!
Period two in @Deathtr0yer's reduction for A262922. Growth after all
odd additions suffices. The local parity argument is a shorter version
of the one used in my period-four proof. Here it rules out every late
even addition. An elementary threshold and a prime modulus then force
all even divisors to equal two. The final obstruction also appears in
the child reduction, cited below. This proves the parent directly.
-/

namespace A262922Pairs

open OMA.S_oeis_a262922

theorem add (R u n : ℕ) (h : (sequence R u n).gcd (n+2) = 1) :
    sequence R u (n+1) = sequence R u n + (n+2) + R := by
  rw [recurrence_step262922 R u n, if_pos h]

theorem half (R u n : ℕ) (h : (sequence R u n).gcd (n+2) ≠ 1) :
    2 * sequence R u (n+1) ≤ sequence R u n := by
  have hp := Nat.gcd_pos_of_pos_right (sequence R u n) (show 0 < n+2 by omega)
  rw [recurrence_step262922 R u n, if_neg h]
  exact (Nat.mul_le_mul_right _ (show 2 ≤ (sequence R u n).gcd (n+2) by omega)).trans
    (Nat.mul_div_le _ _)


/-- A late even addition would be sandwiched between odd additions.
The next even input would be large and even. Dividing by at least
two there contradicts strict growth of the even inputs. -/
theorem noAdd (R u N : ℕ)
    (odd : ∀ i ≥ N, (sequence R u (2*i+1)).gcd (2*i+3) = 1 ∧
      sequence R u (2*i+2) < sequence R u (2*i+4))
    (k : ℕ) (hk : N+10 ≤ k) : (sequence R u (2*k)).gcd (2*k+2) ≠ 1 := by
  intro hg
  have prior := add R u _ ((odd (k-1) (by omega)).1)
  rw [show 2*(k-1)+1+1=2*k by omega] at prior
  have first := add R u _ hg
  have second := add R u _ ((odd k (by omega)).1)
  rw [show 2*k+1+1=2*k+2 by omega] at second
  have third : 2 * sequence R u (2*k+3) ≤ sequence R u (2*k+2) := by
    refine half R u (2*k+2) ?_
    have he : ¬2 ∣ sequence R u (2*k) := by
      intro h
      have hh := Nat.dvd_gcd h (by omega : 2 ∣ 2*k+2)
      rw [hg] at hh
      omega
    have hh := Nat.dvd_gcd (by omega : 2 ∣ sequence R u (2*k+2))
      (by omega : 2 ∣ 2*k+2+2)
    omega
  have fourth := add R u _ ((odd (k+1) (by omega)).1)
  rw [show 2*(k+1)+1+1=2*k+4 by omega, show 2*(k+1)+1=2*k+3 by omega] at fourth
  have grow := (odd k (by omega)).2
  omega

/-- Once the post-division value reaches two thirds of the next
increment, every subsequent divisor must be two. Below that threshold
a divisor two is impossible, because the following two divisors cannot
both be three. Finally a large prime modulus times two forces a two. -/
theorem twos (R L : ℕ) (g b : ℕ → ℕ) (hr : 4 ≤ R) (hl : 100 ≤ L)
    (step : ∀ k ≥ L, 2 ≤ g k ∧ g k ∣ 2*k+4 ∧
      g k*b (k+1) = b k + (2*k+3) + R ∧ b k ≤ b (k+1)+1) :
    ∃ K ≥ L, ∀ i ≥ K, g i = 2 := by
  by_contra! often
  have ceiling (k : ℕ) (hk : L ≤ k) : 3*b k < 2*(2*k+3+R) := by
    by_contra! h
    have high (i : ℕ) (hi : k ≤ i) : 2*(2*i+3+R) ≤ 3*b i := by
      induction i,hi using Nat.le_induction with
      | base => exact h
      | succ i hi ih =>
        obtain ⟨h2,_,he,hg⟩ := step i (by omega)
        by_cases h' : g i=2
        · rw [h'] at he
          omega
        · have := Nat.mul_le_mul_right (b (i+1)) (by omega : 3 ≤ g i)
          omega
    obtain ⟨i,hi,h3⟩ := often k hk
    have := high i hi
    obtain ⟨h2,_,he,hg⟩ := step i (by omega)
    have h' := Nat.mul_le_mul_right (b (i+1)) (by omega : 3 ≤ g i)
    omega
  have next (i : ℕ) (hi : L ≤ i) (hb : 2*i+3+R ≤ 2*b i+10) : g i = 3 := by
    obtain ⟨h2,_,he,hg⟩ := step i hi
    have := ceiling (i+1) (by omega)
    by_cases h' : g i=2
    · rw [h'] at he
      omega
    · by_contra! hh
      have h4 := Nat.mul_le_mul_right (b (i+1)) (by omega : 4 ≤ g i)
      omega
  obtain ⟨p,hp,hpr⟩ := Nat.exists_infinite_primes (L+10*R+100)
  let k := p-2
  have hk : L ≤ k := by dsimp [k];omega
  have hkp : 2*k+4 = 2*p := by dsimp [k];omega
  obtain ⟨h2,hd,he,hg⟩ := step k hk
  rw [hkp] at hd
  have hnp : ¬p ∣ g k := by
    intro h
    have h1 := Nat.le_of_dvd (by omega : 0 < g k) h
    have hc := ceiling k hk
    have h4 : b (k+1) < 4 := by
      by_contra! hh
      have := Nat.mul_le_mul h1 hh
      omega
    have hd' : p ∣ b k+R-1 := by
      rw [show b k+R-1 = g k*b (k+1)-2*p by omega]
      exact Nat.dvd_sub (h.trans (Nat.dvd_mul_right _ _)) (Nat.dvd_mul_left _ _)
    have := Nat.le_of_dvd (by omega : 0 < b k+R-1) hd'
    omega
  have hg2 : g k=2 := by
    have := Nat.le_of_dvd (by decide : 0 < 2)
      ((hpr.coprime_iff_not_dvd.mpr hnp).symm.dvd_of_dvd_mul_right hd)
    omega
  rw [hg2] at he
  have ha := next (k+1) (by omega) (by omega)
  obtain ⟨_,hda,_,hga⟩ := step (k+1) (by omega)
  have hb := next (k+1+1) (by omega) (by omega)
  have hdb := (step (k+1+1) (by omega)).2.1
  rw [ha] at hda
  rw [hb] at hdb
  omega

/-- The affine tail when every divisor is two is also ruled out in
@Deathtr0yer's child reduction, by an integer power argument.
Here the natural distance to the affine solution has a least value,
which must be zero since the distance halves at each step.
Source for the obstruction:
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a262922.R3.H2.R2.H1.R1.H1.R1.lean
-/
theorem affine (R K : ℕ) (b : ℕ → ℕ)
    (rec : ∀ i ≥ K, 2*b (i+1) = b i + (2*i+3)+R) :
    ∃ J ≥ K, ∀ i ≥ J, b i+1 = 2*i+R := by
  classical
  let error (i : ℕ) := b i+1-(2*i+R) + ((2*i+R)-(b i+1))
  have halve (i : ℕ) (hi : K ≤ i) : 2*error (i+1)=error i := by
    have := rec i hi
    dsimp [error]
    omega
  have ex : ∃ d, ∃ i ≥ K, error i=d := ⟨_,K,le_rfl,rfl⟩
  obtain ⟨J,hJ,he⟩ := Nat.find_spec ex
  have hmin : Nat.find ex ≤ error (J+1) := Nat.find_min' ex ⟨J+1,by omega,rfl⟩
  have hh := halve J hJ
  refine ⟨J,hJ,?_⟩
  intro i hi
  have hz : error i=0 := by
    induction i,hi using Nat.le_induction with
    | base => omega
    | succ i hi ih =>
      have := halve i (by omega)
      change error (i+1)=0
      omega
  dsimp [error] at hz
  omega

end A262922Pairs

open OMA.S_oeis_a262922 A262922Pairs

theorem OMA.solution : OMA.R_oeis_a262922_R3_H2_R2_H1_R1.H1 := by
  intro R u N hr _ tail
  have odd := fun i hi => (tail i hi).1
  let L := N+100
  let g (k : ℕ) := (sequence R u (2*k+2)).gcd (2*k+4)
  let b (k : ℕ) := sequence R u (2*k+1)
  have hodd (k : ℕ) (hk : L ≤ k) : sequence R u (2*k+2) = b k + (2*k+3) + R :=
    A262922Pairs.add R u _ (odd k (by dsimp [L] at hk;omega)).1
  have step (k : ℕ) (hk : L ≤ k) : 2 ≤ g k ∧ g k ∣ 2*k+4 ∧
      g k*b (k+1) = b k + (2*k+3) + R ∧ b k ≤ b (k+1)+1 := by
    have hg : g k ≠ 1 := by
      have hh := noAdd R u N odd (k+1) (by dsimp [L] at hk;omega)
      rw [show 2*(k+1)+2=2*k+4 by omega,show 2*(k+1)=2*k+2 by omega] at hh
      exact hh
    have hp : 0 < g k := Nat.gcd_pos_of_pos_right _ (by omega)
    have a := hodd k hk
    refine ⟨by omega,Nat.gcd_dvd_right _ _,?_,?_⟩
    · have h1 : sequence R u (2*k+3) = sequence R u (2*k+2) / g k := by
        rw [recurrence_step262922 R u (2*k+2),if_neg hg]
      have h2 : b (k+1) = sequence R u (2*k+3) := by
        dsimp [b]
        rw [show 2*(k+1)+1=2*k+3 by omega]
      have hd : g k ∣ sequence R u (2*k+2) := Nat.gcd_dvd_left _ _
      rw [h2,h1,Nat.mul_div_cancel' hd,a]
    · have a' := hodd (k+1) (by omega)
      rw [show 2*(k+1)+2=2*k+4 by omega] at a'
      have hi := (odd k (by dsimp [L] at hk;omega)).2
      omega
  obtain ⟨K,hK,div⟩ := twos R L g b hr (by dsimp [L];omega) step
  obtain ⟨J,hJ,line⟩ := affine R K b (by
    intro i hi
    have := (step i (by omega)).2.2.1
    rwa [div _ hi] at this)
  by_cases h4 : R=4
  · have hb : b J=2*J+3 := by have := line J le_rfl;omega
    have h : (b J).gcd (2*J+3)=1 := (odd J (by dsimp [L] at *;omega)).1
    rw [hb,Nat.gcd_self] at h
    omega
  let i := (R-3)*(J+2)-2
  have hi : J ≤ i := by
    have := Nat.le_mul_of_pos_left (J+2) (by omega : 0 < R-3)
    dsimp [i]
    omega
  have dv : 2*(R-3) ∣ 2*i+4 := by
    refine ⟨J+2,?_⟩
    rw [Nat.mul_assoc]
    dsimp [i] at *
    omega
  have hv : 2*(R-3) ∣ sequence R u (2*i+2) := by
    have ha := hodd i (by omega)
    have := line i hi
    rw [show sequence R u (2*i+2)=(2*i+4)+(2*i+4)+2*(R-3) by omega]
    exact Nat.dvd_add (Nat.dvd_add dv dv) dvd_rfl
  have h : 2*(R-3) ∣ g i := Nat.dvd_gcd hv dv
  rw [div i (by omega)] at h
  have := Nat.le_of_dvd (by decide : 0 < 2) h
  omega
