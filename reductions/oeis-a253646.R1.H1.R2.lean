import OMAReductions.R_oeis_a253646_R1

/-!
# Low decimal residues and remaining upper quotients for A253646
Credit: @warshanks. The fourth power excludes all multiples of five
above one digit. A one-digit lift uses the previous residue and five
linear tests. The outstanding obstruction concerns only the unexamined
upper digits of the surviving powers.
-/

namespace OMA.R_oeis_a253646_R1_H1_R2

open Finset OMA.S_oeis_a253646

/-- Truncation and digit extraction for powers with no zero. -/
def H1 : Prop :=
  ∀ m d : ℕ, 0 ∉ Nat.digits 10 m →
    0 ∉ Nat.digits 10 (m / 10 ^ d) ∧ (10 ^ d ≤ m → m / 10 ^ d % 10 ≠ 0)

/-- Appending a decimal digit changes the next digit of each power
by an affine function of the new digit. -/
def H2 : Prop :=
  ∀ n d k : ℕ, 0 < d → 0 < k →
    n ^ k / 10 ^ d % 10 =
    ((n % 10 ^ d) ^ k / 10 ^ d + k * (n % 10 ^ d) ^ (k-1) * (n / 10 ^ d % 10)) % 10

/-- Every fourth power of an integer ending in five ends in 0625. -/
def H3 : Prop := ∀ n : ℕ, n % 10 = 5 → n ^ 4 % 10000 = 625

/-- Start with eight units. At level i the surviving residues have i+1 digits.
Eventually each survivor must have a zero in at least one upper quotient. -/
def H4 : Prop :=
  ∀ F : ℕ → Finset ℕ, F 0 = {1,2,3,4,6,7,8,9} →
    (∀ i, F (i+1) = ((F i).biUnion fun r =>
        ((Icc 1 9).filter fun t => ∀ j : Fin 5,
          let k := j.val + 2
          (r ^ k / 10 ^ (i+1) + k * r ^ (k-1) * t) % 10 ≠ 0).image
            (fun t => r + 10 ^ (i+1) * t))) →
    ∃ D : ℕ, ∀ i ≥ D, ∀ r ∈ F i, ∃ k ∈ Icc 2 6, 0 ∈ Nat.digits 10 (r ^ k / 10 ^ (i+1))

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a253646_R1.H1 := by
  intro hcut hlift hfour hstop
  let step : ℕ → Finset ℕ → Finset ℕ := fun i s =>
    (s.biUnion fun r =>
        ((Icc 1 9).filter fun t => ∀ j : Fin 5,
          let k := j.val + 2
          (r ^ k / 10 ^ (i+1) + k * r ^ (k-1) * t) % 10 ≠ 0).image
            (fun t => r + 10 ^ (i+1) * t))
  let F : ℕ → Finset ℕ := Nat.rec {1,2,3,4,6,7,8,9} step
  obtain ⟨D, hD⟩ := hstop F rfl (fun _ => rfl)
  have hb : ∀ n : ℕ, (∀ k : ℕ, 1 ≤ k → k ≤ 6 → Zeroless (n ^ k)) → n ≤ 10 ^ (D+1) := by
    intro n hn
    by_cases hsmall : n < 10
    · exact hsmall.le.trans (Nat.le_self_pow (Nat.succ_ne_zero D) 10)
    have hnz : 0 ∉ Nat.digits 10 n := by simpa using (hn 1 (by decide) (by decide)).2
    have h5 : n % 10 ≠ 5 := by
      intro h
      have hf := hfour n h
      have hbig : 10 ^ 3 ≤ n ^ 4 := by
        have ht := Nat.pow_le_pow_left (show 10 ≤ n by omega) 4
        omega
      have hd := (hcut _ 3 (hn 4 (by decide) (by decide)).2).2 hbig
      norm_num at hd
      omega
    have hkeep : ∀ i : ℕ, 10 ^ i ≤ n → n % 10 ^ (i+1) ∈ F i := by
      intro i
      induction i with
      | zero =>
        intro h
        have hu := (hcut _ 0 hnz).2 h
        simp only [pow_zero, Nat.div_one] at hu
        change n % 10 ∈ ({1,2,3,4,6,7,8,9} : Finset ℕ)
        simp only [mem_insert, mem_singleton]
        omega
      | succ i ih =>
        intro hi
        have hp : 10 ^ i ≤ n :=
          le_trans (Nat.pow_le_pow_right (by decide : 0 < 10) (Nat.le_succ i)) hi
        change n % 10 ^ (i+1+1) ∈ step i (F i)
        refine mem_biUnion.mpr ⟨_, ih hp, mem_image.mpr ⟨n / 10 ^ (i+1) % 10,
          mem_filter.mpr ⟨?_, ?_⟩, (Nat.mod_pow_succ).symm⟩⟩
        · have hd := (hcut _ _ hnz).2 hi
          exact mem_Icc.mpr ⟨by omega, by omega⟩
        · intro j
          dsimp only
          rw [← hlift n (i+1) (j.val+2) (by omega) (by omega)]
          exact (hcut _ _ (hn (j.val+2) (by omega) (by omega)).2).2
            (hi.trans (Nat.le_self_pow (by omega) n))
    let i := Nat.log 10 n
    have hlt : n < 10 ^ (i+1) := Nat.lt_pow_succ_log_self (by decide) n
    have hmem := hkeep i (Nat.pow_log_le_self 10 (by omega))
    rw [Nat.mod_eq_of_lt hlt] at hmem
    by_cases hi : D ≤ i
    · obtain ⟨k, hk, hz⟩ := hD i hi n hmem
      obtain ⟨hk2, hk6⟩ := mem_Icc.mp hk
      exact ((hcut _ _ (hn k (by omega) hk6).2).1 hz).elim
    · exact hlt.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  refine ⟨10 ^ (D+1), ?_, ?_⟩
  · intro p hp
    exact hb p hp.2
  · intro n hn
    exact hb n (fun k _ hk => hn k hk)

end OMA.R_oeis_a253646_R1_H1_R2
