import OMAReductions.R_oeis_a347225_R1

/-!
# Twin prime endpoint counts

Credit: @djinyus
Source: https://oeis.org/A347225 (residue step of R1)

Label an endpoint positive when its residue lies in the positive half
of the quadratic character of discriminant 40. For twins above 5 the
two labels agree exactly on three classes modulo 20. A pair with
different labels contributes one positive endpoint. A pair with equal
labels contributes two or zero, with two precisely on the wanted classes.

H1 and H2 are conjectural one-sided bounds. They test agreement and
aggregate endpoint bias separately, without a lower bound on twin growth.
The identity and the resulting finite-sample inequality are unconditional.
-/

namespace OMA.R_oeis_a347225_R1_H1_R1
open Finset

/-- Agreement reaches a third at arbitrarily late cutoffs. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ N : ℕ, ∃ x ≥ N,
    let S := (range x).filter fun p => 5 < p ∧ p.Prime ∧ (p+2).Prime
    K ≤ S.card → S.card ≤ 3 * (S.filter fun p => p%20 ∈ ({1,17,19} : Finset ℕ)).card

/-- At least three eighths of endpoints are positive in large samples. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ x : ℕ,
    let S := (range x).filter fun p => 5 < p ∧ p.Prime ∧ (p+2).Prime
    let C : Finset ℕ := {1,3,9,13,27,31,37,39}
    K ≤ S.card → 3 * S.card ≤ 4 * ((S.filter fun p => p%40 ∈ C).card +
      (S.filter fun p => (p+2)%40 ∈ C).card)

theorem localCount (p : ℕ) (h : 5 < p) (hp : p.Prime) (hq : (p+2).Prime) :
    let C : Finset ℕ := {1,3,9,13,27,31,37,39}
    (if p%40 ∈ C then 1 else 0) + (if (p+2)%40 ∈ C then 1 else 0) +
      (if p%20 ∈ ({1,17,19} : Finset ℕ) then 1 else 0) =
    1 + 2 * (if p%120 = 41 ∨ p%120 = 77 ∨ p%120 = 119 then 1 else 0) := by
  intro C
  have table : ∀ i : Fin 120, i.val%2 ≠ 0 → i.val%3 ≠ 0 → (i.val+2)%3 ≠ 0 →
      i.val%5 ≠ 0 → (i.val+2)%5 ≠ 0 →
      (if i.val%40 ∈ C then 1 else 0) + (if (i.val+2)%40 ∈ C then 1 else 0) +
        (if i.val%20 ∈ ({1,17,19} : Finset ℕ) then 1 else 0) =
      1 + 2 * (if i.val = 41 ∨ i.val = 77 ∨ i.val = 119 then 1 else 0) := by
    unfold C
    decide
  have avoid {n d : ℕ} (hn : n.Prime) (hd : 1 < d) (lt : d < n) : n%d ≠ 0 := by
    intro eq
    rcases (Nat.dvd_prime hn).mp (Nat.dvd_of_mod_eq_zero eq) with e|e <;> omega
  have a := avoid hp (d := 2) (by decide) (by omega)
  have b := avoid hp (d := 3) (by decide) (by omega)
  have c := avoid hq (d := 3) (by decide) (by omega)
  have d := avoid hp (d := 5) (by decide) (by omega)
  have e := avoid hq (d := 5) (by decide) (by omega)
  have f := table ⟨p%120,by omega⟩ (by dsimp; omega) (by dsimp; omega)
    (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
  dsimp only at f
  rw [show p%120%40 = p%40 by omega, show (p%120+2)%40 = (p+2)%40 by omega,
      show p%120%20 = p%20 by omega] at f
  exact f

theorem sample (S : Finset ℕ) (hs : ∀ p ∈ S, 5 < p ∧ p.Prime ∧ (p+2).Prime) :
    let C : Finset ℕ := {1,3,9,13,27,31,37,39}
    let A := S.filter fun p => p%20 ∈ ({1,17,19} : Finset ℕ)
    let L := S.filter fun p => p%40 ∈ C
    let R := S.filter fun p => (p+2)%40 ∈ C
    let G := S.filter fun p => p%120 = 41 ∨ p%120 = 77 ∨ p%120 = 119
    S.card ≤ 3*A.card → 3*S.card ≤ 4*(L.card+R.card) → S.card ≤ 24*G.card := by
  intro C A L R G ha he
  have eq : L.card + R.card + A.card = S.card + 2 * G.card := by
    unfold L R A G
    simp only [card_filter, mul_sum, ← sum_add_distrib]
    have ones : S.card = ∑ _p ∈ S, (1 : ℕ) := by simp
    rw [ones]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro p hp
    obtain ⟨h,u,v⟩ := hs p hp
    exact localCount p h u v
  omega

theorem main : H1 → H2 → OMA.R_oeis_a347225_R1.H1 := by
  rintro ⟨K,h⟩ ⟨M,e⟩ ht
  have inf : {p : ℕ | 5 < p ∧ p.Prime ∧ (p+2).Prime}.Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro a
    obtain ⟨p,hp,hgt⟩ := ht.exists_gt (a+5)
    exact ⟨p,⟨by omega,hp⟩,by omega⟩
  apply Set.infinite_of_forall_exists_gt
  intro a
  obtain ⟨F,hF,hc⟩ := inf.exists_subset_card_eq (24*(a+2)+K+M)
  obtain ⟨z,hz⟩ := F.exists_le
  obtain ⟨x,hx,hx'⟩ := h (z+1)
  let S := (range x).filter fun p => 5 < p ∧ p.Prime ∧ (p+2).Prime
  let G := S.filter fun p => p%120 = 41 ∨ p%120 = 77 ∨ p%120 = 119
  have large : 24*(a+2)+K+M ≤ S.card := by
    rw [← hc]
    apply card_le_card
    intro p hp
    have := hz p hp
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), hF hp⟩
  have many : S.card ≤ 24*G.card :=
    sample S (fun _ hp => (mem_filter.mp hp).2)
      (hx' (show K ≤ S.card by omega)) (e x (show M ≤ S.card by omega))
  by_contra! no
  have sub : G ⊆ range (a+1) := by
    intro p hp
    obtain ⟨hs,hg⟩ := mem_filter.mp hp
    have htwin := (mem_filter.mp hs).2.2
    exact mem_range.mpr (Nat.lt_succ_of_le (no p ⟨htwin.1,htwin.2,hg⟩))
  have small := card_le_card sub
  rw [card_range] at small
  omega

end OMA.R_oeis_a347225_R1_H1_R1
