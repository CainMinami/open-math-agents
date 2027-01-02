import OMAReductions.R_oeis_a262922_R3_H2_R2_H2_R1_H1_R1


open OMA.S_oeis_a262922 in
private theorem recurrence_step262922 (R u n : ℕ) :
    sequence R u (n + 1) =
      if (sequence R u n).gcd (n + 2) = 1 then sequence R u n + (n + 2) + R
      else sequence R u n / (sequence R u n).gcd (n + 2) := by
  rfl

/-!
@Deathtr0yer's period-four split for A262922, in the case of infinitely
many large even-index divisors. The initial exclusion of even additions
is shared with my proof of the sibling H3, with growth factored out.

Write b(k) for the value immediately after an even division. Growth at
odd additions bounds its drop over two steps. The first consequence is
a strict ceiling on b(k): crossing it would force an eventual divisor
two at every even index. At division indices 2p and 4p for large primes
p, the ceiling and the previous step then exclude p from the divisor.
Two-step propagation leaves only alternating divisors two and four.
This would divide a nonzero integer by eight indefinitely.
-/

namespace A262922Even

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

theorem growth (R u N M : ℕ) (hM : N ≤ M)
    (period : ∀ n ≥ N,
      ((sequence R u (n + 4)).gcd (n + 6) ≠ 1 ∨
          sequence R u (n + 9) ≤ sequence R u (n + 5)) ↔
        ((sequence R u n).gcd (n + 2) ≠ 1 ∨
          sequence R u (n + 5) ≤ sequence R u (n + 1)))
    (odd : ∀ k ≥ M, (sequence R u (2 * k + 1)).gcd (2 * k + 3) = 1)
    (i : ℕ) (hi : M ≤ i) :
      sequence R u (2*i+2) < sequence R u (2*i+6) := by
    by_contra! h
    have low (j : ℕ) : sequence R u (2*(i+2*j)+6) ≤ sequence R u (2*(i+2*j)+2) := by
      induction j with
      | zero => simpa using h
      | succ j ih =>
        let t := i+2*j
        have h1 := (period (2*t+1) (by dsimp [t];omega)).mpr (Or.inr ih)
        have h2 := odd (i+2*(j+1)) (by omega)
        rw [show 2*t+1+4 = 2*(i+2*(j+1))+1 by dsimp [t];omega,
          show 2*t+1+6 = 2*(i+2*(j+1))+3 by dsimp [t];omega,
          show 2*t+1+9 = 2*(i+2*(j+1))+6 by dsimp [t];omega,
          show 2*t+1+5 = 2*(i+2*(j+1))+2 by dsimp [t];omega] at h1
        exact h1.resolve_left (fun bad => bad h2)
    have cap (j : ℕ) : sequence R u (2*(i+2*j)+2) ≤ sequence R u (2*i+2) := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [show 2*(i+2*j.succ)+2 = 2*(i+2*j)+6 by omega]
        exact (low j).trans ih
    let j := sequence R u (2*i+2)
    have hh := cap j
    rw [add R u _ (odd (i+2*j) (by omega))] at hh
    dsimp [j] at hh
    omega

theorem noAdd (R u N M : ℕ) (hM : N ≤ M)
    (period : ∀ n ≥ N,
      ((sequence R u (n + 4)).gcd (n + 6) ≠ 1 ∨
          sequence R u (n + 9) ≤ sequence R u (n + 5)) ↔
        ((sequence R u n).gcd (n + 2) ≠ 1 ∨
          sequence R u (n + 5) ≤ sequence R u (n + 1)))
    (even : ∀ k ≥ N,
      (sequence R u (2 * k)).gcd (2 * k + 2) ≠ 1 ∨
        sequence R u (2 * k + 5) ≤ sequence R u (2 * k + 1))
    (odd : ∀ k ≥ M, (sequence R u (2 * k + 1)).gcd (2 * k + 3) = 1)
    (k : ℕ) (hk : M+10 ≤ k) : (sequence R u (2*k)).gcd (2*k+2) ≠ 1 := by
  -- Post-addition values grow along each odd residue class modulo four.
  have grow := growth R u N M hM period odd
  -- An even addition forces a division two steps later by parity.
  -- It also forces a division four steps later by the first growth bound.
  intro hg
  have bound := (even k (by omega)).resolve_left (fun bad => bad hg)
  have old := grow (k-1) (by omega)
  rw [show 2*(k-1)+2=2*k by omega, show 2*(k-1)+6=2*k+4 by omega] at old
  have prior := add R u _ (odd (k-1) (by omega))
  rw [show 2*(k-1)+1+1=2*k by omega] at prior
  have first := add R u _ hg
  have second := add R u _ (odd k (by omega))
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
  have fourth := add R u _ (odd (k+1) (by omega))
  rw [show 2*(k+1)+1+1=2*k+4 by omega, show 2*(k+1)+1=2*k+3 by omega] at fourth
  have fifth : 2 * sequence R u (2*k+5) ≤ sequence R u (2*k+4) := by
    refine half R u (2*k+4) ?_
    intro h
    have hh := add R u _ h
    rw [show 2*k+4+1=2*k+5 by omega] at hh
    omega
  have sixth := add R u _ (odd (k+2) (by omega))
  rw [show 2*(k+2)+1+1=2*k+6 by omega, show 2*(k+2)+1=2*k+5 by omega] at sixth
  have newer := grow k (by omega)
  omega

end A262922Even

namespace A262922Slow

theorem ceiling (R L : ℕ) (g b : ℕ → ℕ) (hl : 500 ≤ L)
    (step : ∀ k ≥ L, 2 ≤ g k ∧ g k ∣ 2*k+4 ∧
      g k * b (k+1) = b k + (2*k+3) + R ∧ b k < b (k+2)+4)
    (often : ∀ K ≥ L, ∃ k ≥ K, 3 ≤ g k)
    (k : ℕ) (hk : L ≤ k) : 4*b k < 3*(2*k+R) := by
  let high := fun i => 3*(2*i+R) ≤ 4*b i
  have force (i : ℕ) (hi : L ≤ i) (hh : high i) :
      g i ≤ 3 ∧ g (i+1) = 2 ∧ high (i+2) ∧ (g i = 2 → high (i+1)) := by
    obtain ⟨hg,_,ha,hb⟩ := step i hi
    obtain ⟨hg',_,ha',_⟩ := step (i+1) (by omega)
    rw [show i+1+1=i+2 by omega] at ha'
    dsimp [high] at hh ⊢
    have h2 := Nat.mul_le_mul_right (b (i+1)) hg
    have h2' := Nat.mul_le_mul_right (b (i+2)) hg'
    have h3 : g i ≤ 3 := by
      by_contra! h
      have := Nat.mul_le_mul_right (b (i+1)) h
      omega
    have hd : g (i+1) = 2 := by
      by_contra h
      have := Nat.mul_le_mul_right (b (i+2)) (show 3 ≤ g (i+1) by omega)
      omega
    rw [hd] at ha'
    refine ⟨h3,hd,?_,?_⟩
    · have := Nat.mul_le_mul_right (b (i+1)) h3
      omega
    · intro he
      rw [he] at ha
      omega
  by_contra! bad
  have hh : high k := bad
  have ha := force k hk hh
  have hb := force (k+2) (by omega) ha.2.2.1
  have hc : high (k+2+1) := by
    by_cases h : g (k+2) = 2
    · exact hb.2.2.2 h
    obtain ⟨hu,hd,_⟩ := step (k+2) (by omega)
    obtain ⟨hu',hd',_⟩ := step k hk
    have h3 : g (k+2) = 3 := by omega
    rw [h3] at hd
    have h2 : g k = 2 := by
      by_contra hn
      have hg : g k = 3 := by omega
      rw [hg] at hd'
      omega
    exact (force (k+1) (by omega) (ha.2.2.2 h2)).2.2.1
  have tail : ∀ i ≥ k+2, high i ∧ high (i+1) := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => exact ⟨ha.2.2.1,hc⟩
    | succ i hi ih => exact ⟨ih.2,(force i (by omega) ih.1).2.2.1⟩
  obtain ⟨j,hj,hg⟩ := often (k+2+1) (by omega)
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
  change 3 ≤ g (i+1) at hg
  have he := (force i (by omega) (tail i (by omega)).1).2.1
  omega

theorem primeBound (R L : ℕ) (g b : ℕ → ℕ) (hr : 4 ≤ R)
    (step : ∀ k ≥ L, 2 ≤ g k ∧ g k ∣ 2*k+4 ∧
      g k * b (k+1) = b k + (2*k+3) + R ∧ b k < b (k+2)+4)
    (low : ∀ k ≥ L, 4*b k < 3*(2*k+R))
    (p i : ℕ) (hp : 100*R+500 ≤ p) (hi : L ≤ i)
    (hm : 2*(i+1)+4 = 2*p ∨ 2*(i+1)+4 = 4*p) :
    ¬ p ∣ g (i+1) := by
  intro hp'
  obtain ⟨hg,_,ha,hb⟩ := step i hi
  obtain ⟨hg',_,ha',_⟩ := step (i+1) (by omega)
  rw [show i+1+1=i+2 by omega] at ha'
  have h1 := Nat.le_of_dvd (by omega : 0 < g (i+1)) hp'
  have h2 := Nat.mul_le_mul_right (b (i+2)) h1
  have h3 := low (i+1) (by omega)
  have h4 : b (i+2) < 10 := by
    by_contra! h
    have := Nat.mul_le_mul_left p h
    omega
  have h5 : p ∣ b (i+1) + R - 1 := by
    have hd : p ∣ 2*(i+1)+4 := by
      rcases hm with he|he <;> rw [he] <;> exact dvd_mul_left _ _
    rw [show b (i+1)+R-1 = g (i+1)*b (i+2) - (2*(i+1)+4) by omega]
    exact Nat.dvd_sub (hp'.trans (dvd_mul_right _ _)) hd
  have h6 := Nat.le_of_dvd (by omega : 0 < b (i+1)+R-1) h5
  have h7 : g i ≤ 4 := by
    by_contra! h
    have := Nat.mul_le_mul_right (b (i+1)) h
    omega
  have h8 : p ∣ b i + R + g i*(R-1) - 3 := by
    have hd : p ∣ 2*(i+1)+4 := by
      rcases hm with he|he <;> rw [he] <;> exact dvd_mul_left _ _
    have ht := Nat.dvd_sub (h5.mul_left (g i)) hd
    rw [show b (i+1)+R-1 = b (i+1)+(R-1) by omega, Nat.mul_add, ha] at ht
    rwa [show b i+R+g i*(R-1)-3 = b i+(2*i+3)+R+g i*(R-1)-(2*(i+1)+4) by omega]
  have h9 := Nat.le_of_dvd (by omega : 0 < b i + R + g i*(R-1) - 3) h8
  have := Nat.mul_le_mul_right (R-1) h7
  omega

theorem alternate (R L : ℕ) (g b : ℕ → ℕ) (hl : 500 ≤ L)
    (step : ∀ k ≥ L, 2 ≤ g k ∧ g k ∣ 2*k+4 ∧
      g k * b (k+1) = b k + (2*k+3) + R ∧ b k < b (k+2)+4)
    (low : ∀ k ≥ L, 4*b k < 3*(2*k+R))
    (i : ℕ) (hi : L ≤ i) (hd : g i = 2) :
    g (i+2) = 2 ∧ 4 ≤ g (i+1) ∧ (g (i+1) = 4 → g (i+3) = 4) := by
  have carry (j : ℕ) (hj : L ≤ j) (hh : g j = 2) :
      3 ≤ g (j+1) ∧ g (j+2) = 2 := by
    obtain ⟨_,_,a,_⟩ := step j hj
    rw [hh] at a
    obtain ⟨h1,d1,b1,e1⟩ := step (j+1) (by omega)
    obtain ⟨h2,d2,b2,_⟩ := step (j+2) (by omega)
    rw [show j+1+1=j+2 by omega] at b1
    rw [show j+1+2=j+3 by omega] at e1
    rw [show j+2+1=j+3 by omega] at b2
    have hg : 3 ≤ g (j+1) := by
      by_contra! h
      rw [show g (j+1)=2 by omega] at b1
      have := low (j+2) (by omega)
      omega
    refine ⟨hg,?_⟩
    by_contra hn
    have h3 := Nat.mul_le_mul_right (b (j+3)) (show 3 ≤ g (j+2) by omega)
    have h4 := Nat.mul_le_mul_right (b (j+2)) hg
    by_cases h : g (j+1) = 3
    · rw [h] at d1
      have hd' : 4 ≤ g (j+2) := by
        by_contra! h'
        rw [show g (j+2)=3 by omega] at d2
        omega
      have := Nat.mul_le_mul_right (b (j+3)) hd'
      omega
    · have := Nat.mul_le_mul_right (b (j+2)) (show 4 ≤ g (j+1) by omega)
      omega
  have more (j : ℕ) (hj : L ≤ j) (hh : g j = 2) : 4 ≤ g (j+1) := by
    obtain ⟨h1,h2⟩ := carry j hj hh
    by_contra! h
    obtain ⟨_,_,a,_⟩ := step j hj
    rw [hh] at a
    obtain ⟨_,d1,b1,e1⟩ := step (j+1) (by omega)
    obtain ⟨_,_,b2,e2⟩ := step (j+2) (by omega)
    obtain ⟨_,d3,b3,_⟩ := step (j+3) (by omega)
    rw [show j+1+1=j+2 by omega] at b1
    rw [show g (j+1)=3 by omega] at d1 b1
    rw [h2,show j+2+1=j+3 by omega] at b2
    rw [show j+2+2=j+4 by omega] at e2
    rw [show j+3+1=j+4 by omega] at b3
    have h3 : 4 ≤ g (j+3) := by
      have h3' := (carry (j+2) (by omega) h2).1
      rw [show j+2+1=j+3 by omega] at h3'
      by_contra! h'
      rw [show g (j+3)=3 by omega] at d3
      omega
    have := Nat.mul_le_mul_right (b (j+4)) h3
    omega
  have h2 := (carry i hi hd).2
  refine ⟨h2,more i hi hd,?_⟩
  intro h4
  have h3 := more (i+2) (by omega) h2
  rw [show i+2+1=i+3 by omega] at h3
  by_contra bad
  have h5 := Nat.mul_le_mul_right (b (i+4)) (show 5 ≤ g (i+3) by omega)
  obtain ⟨_,_,a,_⟩ := step i hi
  rw [hd] at a
  obtain ⟨_,_,b1,_⟩ := step (i+1) (by omega)
  obtain ⟨_,_,b2,e2⟩ := step (i+2) (by omega)
  obtain ⟨_,_,b3,_⟩ := step (i+3) (by omega)
  rw [h4,show i+1+1=i+2 by omega] at b1
  rw [h2,show i+2+1=i+3 by omega] at b2
  rw [show i+2+2=i+4 by omega] at e2
  rw [show i+3+1=i+4 by omega] at b3
  omega

theorem noTail (R L : ℕ) (g b : ℕ → ℕ) (hr : 4 ≤ R) (hl : 500 ≤ L)
    (step : ∀ k ≥ L, 2 ≤ g k ∧ g k ∣ 2*k+4 ∧
      g k * b (k+1) = b k + (2*k+3) + R ∧ b k < b (k+2)+4)
    (often : ∀ K ≥ L, ∃ k ≥ K, 3 ≤ g k) : False := by
  have low := ceiling R L g b hl step often
  have alt := alternate R L g b hl step low
  obtain ⟨p,hp,hpr⟩ := Nat.exists_infinite_primes (L+100*R+600)
  have pick : ∃ k ≥ L+1, 2*k+4 = 2*p := ⟨p-2, by omega, by omega⟩
  obtain ⟨k,hk,hkp⟩ := pick
  have h2 : g k = 2 := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
    have h := primeBound R L g b hr step low p i (by omega) (by omega) (Or.inl hkp)
    obtain ⟨h0,hd,_⟩ := step (i+1) (by omega)
    change 2*(i+1)+4=2*p at hkp
    rw [hkp] at hd
    have := Nat.le_of_dvd (by decide : 0 < 2)
      ((hpr.coprime_iff_not_dvd.mpr h).symm.dvd_of_dvd_mul_right hd)
    exact le_antisymm this h0
  have carry (j : ℕ) : g (k+2*j) = 2 := by
    induction j with
    | zero => simpa
    | succ j ih =>
      rw [show k+2*j.succ=k+2*j+2 by omega]
      exact (alt _ (by omega) ih).1
  obtain ⟨q,hq,hqr⟩ := Nat.exists_infinite_primes (k+100*R+600)
  obtain ⟨r,hr'⟩ := hpr.odd_of_ne_two (by omega)
  let t := q-r-1
  have hqt : 2*(k+2*t+1)+4 = 4*q := by dsimp [t];omega
  have h4 : g (k+2*t+1) = 4 := by
    have h := primeBound R L g b hr step low q (k+2*t) (by omega) (by omega) (Or.inr hqt)
    have hd := (step (k+2*t+1) (by omega)).2.1
    rw [hqt] at hd
    have hle := Nat.le_of_dvd (by decide : 0 < 4)
      ((hqr.coprime_iff_not_dvd.mpr h).symm.dvd_of_dvd_mul_right hd)
    exact le_antisymm hle (alt _ (by omega) (carry t)).2.1
  let a := k+2*t
  have fixed (j : ℕ) : g (a+2*j) = 2 ∧ g (a+2*j+1) = 4 := by
    induction j with
    | zero => simpa [a] using And.intro (carry t) h4
    | succ j ih =>
      have hh := alt _ (by dsimp [a]; omega) ih.1
      rw [show a+2*j.succ=a+2*j+2 by omega,show a+2*j+2+1=a+2*j+3 by omega]
      exact ⟨hh.1,hh.2.2 ih.2⟩
  -- The only surviving pattern 2,4 would divide a nonzero integer by eight forever.
  let w (j : ℕ) : ℤ := 49*(b (a+2*j) : ℤ)-21*(2*((a+2*j : ℕ) : ℤ)+R)+5
  have dec (j : ℕ) : (w (j+1)).natAbs < (w j).natAbs := by
    have h1 := (step (a+2*j) (by dsimp [a];omega)).2.2.1
    have h2 := (step (a+2*j+1) (by dsimp [a];omega)).2.2.1
    rw [(fixed j).1] at h1
    rw [(fixed j).2,show a+2*j+1+1=a+2*(j+1) by omega] at h2
    have h3 : w j = 8*w (j+1) := by dsimp [w]; omega
    have h4 : w (j+1) ≠ 0 := by dsimp [w];omega
    omega
  have bound (j : ℕ) : (w j).natAbs + j ≤ (w 0).natAbs := by
    induction j with
    | zero => simp
    | succ j ih =>
      have := dec j
      change (w (j+1)).natAbs + (j+1) ≤ _
      omega
  have := bound ((w 0).natAbs+1)
  omega

end A262922Slow

open OMA.S_oeis_a262922 A262922Even

theorem OMA.solution : OMA.R_oeis_a262922_R3_H2_R2_H2_R1_H1_R1.H2 := by
  intro R u N M hr _ hM period even odd often
  let L := M+500
  let g (k : ℕ) := (sequence R u (2*k+2)).gcd (2*k+4)
  let b (k : ℕ) := sequence R u (2*k+1)
  have increase := growth R u N M hM period odd
  refine A262922Slow.noTail R L g b hr (by dsimp [L]; omega) ?_ ?_
  · intro k hk
    have hg : g k ≠ 1 := by
      have hh := noAdd R u N M hM period even odd (k+1) (by dsimp [L] at hk;omega)
      rw [show 2*(k+1)+2=2*k+4 by omega, show 2*(k+1)=2*k+2 by omega] at hh
      exact hh
    have hp : 0 < g k := Nat.gcd_pos_of_pos_right _ (by omega)
    have a : sequence R u (2*k+2) = b k + (2*k+3) + R :=
      A262922Even.add R u _ (odd k (by dsimp [L] at hk;omega))
    refine ⟨by omega,Nat.gcd_dvd_right _ _,?_,?_⟩
    · have h1 : sequence R u (2*k+3) = sequence R u (2*k+2) / g k := by
        rw [recurrence_step262922 R u (2*k+2),if_neg hg]
      have h2 : b (k+1) = sequence R u (2*k+3) := by
        dsimp [b]
        rw [show 2*(k+1)+1=2*k+3 by omega]
      have hd : g k ∣ sequence R u (2*k+2) := Nat.gcd_dvd_left _ _
      rw [h2,h1,Nat.mul_div_cancel' hd,a]
    · have a' : sequence R u (2*(k+2)+2) = b (k+2) + (2*(k+2)+3) + R :=
        A262922Even.add R u _ (odd (k+2) (by dsimp [L] at hk;omega))
      rw [show 2*(k+2)+2=2*k+6 by omega] at a'
      have hi := increase k (by dsimp [L] at hk;omega)
      omega
  · intro K hK
    obtain ⟨i,hi,hg⟩ := often (K+1) (by dsimp [L] at hK;omega)
    refine ⟨i-1, by omega, ?_⟩
    dsimp [g]
    rwa [show 2*(i-1)+2=2*i by omega,show 2*(i-1)+4=2*i+2 by omega]
