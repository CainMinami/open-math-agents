import OMAReductions.R_arxiv_2511_19744_R3

namespace OMA.R_arxiv_2511_19744_R3_H1_R1

open Finset

/-- Positive lower density after sieving by the primes up to a fixed cutoff. -/
def H1 : Prop :=
  ∀ y : ℕ, ∃ C X₀ : ℕ, ∀ X ≥ X₀,
    X ≤ C * ((Icc 1 X).filter fun t => Nat.Coprime t y.factorial).card

/-- For finitely many slopes, choose a common cutoff so that each individual
shifted-prime condition affects few of the surviving cofactors. -/
def H2 : Prop :=
  ∀ D : Finset ℕ, ∃ y X₀ : ℕ, ∀ X ≥ X₀, ∀ d ∈ D,
    let S := (Icc 1 X).filter fun t => Nat.Coprime t y.factorial
    2 * D.card * (S.filter fun t =>
      ∃ e ∈ t.divisors, 1 < e ∧ (d * e + 1).Prime).card ≤ S.card

theorem main : H1 → H2 → OMA.R_arxiv_2511_19744_R3.H1 := by
  intro density sieve n hn
  let D := (4*n).divisors
  obtain ⟨y, U, hs⟩ := sieve D
  obtain ⟨C, V, hc⟩ := density y
  refine ⟨n * 2 * C * 2, n * (U + V + 1), ?_⟩
  intro X hX
  let Z := X / n
  have hz : U + V + 1 ≤ Z := (Nat.le_div_iff_mul_le hn).mpr (by rwa [mul_comm])
  let S := (Icc 1 Z).filter fun t => Nat.Coprime t y.factorial
  let bad := fun d : ℕ => S.filter fun t =>
    ∃ e ∈ t.divisors, 1 < e ∧ (d * e + 1).Prime
  let B := D.biUnion bad
  have budget : 2 * B.card ≤ S.card := by
    have hsum : ∑ d ∈ D, 2 * D.card * (bad d).card ≤ ∑ _d ∈ D, S.card :=
      sum_le_sum fun d hd => hs Z (by omega) d hd
    rw [← mul_sum, sum_const, smul_eq_mul] at hsum
    have pos : 0 < D.card := card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, by omega⟩⟩
    apply le_of_mul_le_mul_left _ pos
    calc
      _ = 2 * D.card * B.card := by ring
      _ ≤ 2 * D.card * (∑ d ∈ D, (bad d).card) :=
        Nat.mul_le_mul_left _ card_biUnion_le
      _ ≤ _ := hsum
  have sub : B ⊆ S := by
    intro t ht
    obtain ⟨d, _, hd⟩ := mem_biUnion.mp ht
    exact (mem_filter.mp hd).1
  have enough : S.card ≤ 2 * (S \ B).card := by
    have := card_sdiff_add_card_eq_card sub
    omega
  let A := (Icc 1 X).filter fun m => 0 < m ∧ n ∣ m ∧ ∀ q ∈ range (4*m+2),
    q.Prime → q-1 ∣ 4*m → q-1 ∣ 4*n
  have cover : (S \ B).image (n * ·) ⊆ A := by
    intro m hm
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hm
    obtain ⟨good, avoid⟩ := mem_sdiff.mp ht
    obtain ⟨ht1, htZ⟩ := mem_Icc.mp (mem_filter.mp good).1
    have hpos := Nat.mul_pos hn ht1
    have hle := (Nat.mul_le_mul_left n htZ).trans (Nat.mul_div_le X n)
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hpos, hle⟩, hpos, dvd_mul_right _ _, ?_⟩
    intro q _ prime hit
    rw [← mul_assoc] at hit
    obtain ⟨d, e, hd, he, eq⟩ := Nat.dvd_mul.mp hit
    by_cases one : e = 1
    · rwa [← eq, one, mul_one]
    have ep := Nat.pos_of_dvd_of_pos he ht1
    apply False.elim
    apply avoid
    refine mem_biUnion.mpr ⟨d, Nat.mem_divisors.mpr ⟨hd, by omega⟩,
      mem_filter.mpr ⟨good, e, Nat.mem_divisors.mpr ⟨he, by omega⟩, by omega, ?_⟩⟩
    rwa [eq, Nat.sub_add_cancel prime.pos]
  have count : (S \ B).card ≤ A.card := by
    have h := card_le_card cover
    rwa [card_image_of_injective _ (fun _ _ eq => Nat.eq_of_mul_eq_mul_left hn eq)] at h
  calc
    X ≤ n * (Z+1) := (Nat.lt_mul_div_succ X hn).le
    _ ≤ n * (2 * Z) := Nat.mul_le_mul_left _ (by omega)
    _ ≤ n * (2 * (C * S.card)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (hc Z (by omega)))
    _ ≤ n * (2 * (C * (2 * A.card))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (enough.trans (Nat.mul_le_mul_left _ count))))
    _ = n * 2 * C * 2 * A.card := by ring

end OMA.R_arxiv_2511_19744_R3_H1_R1
