import OMAReductions.R_oeis_a383941_R1_H2_R1
import Mathlib

/-!
At least two of each three consecutive terms at positive indices are odd.
If almost all of the first 3m terms lie below 4m, then very few odd
values below that threshold can be missing. Omitting all late multiples
of a fixed odd integer would leave a positive proportion of holes.
-/

namespace OMA.R_oeis_a383941_R1_H2_R1_H1_R1

open OMA.S_oeis_a383941

def H1 : Prop :=
  (∀ n : ℕ, Nat.Coprime (a (n + 1)) (a n) ∧ Nat.Coprime (a (n + 1)) (terms n).sum) →
  ∀ t : ℕ, 2 * t ≤ ((Finset.range (3 * t + 1)).filter fun i => Odd (a i)).card

def H2 : Prop :=
  Function.Injective a ∧
  ∀ n : ℕ, Nat.Coprime (a (n + 1)) (a n) ∧ Nat.Coprime (a (n + 1)) (terms n).sum

def H3 : Prop :=
  ∀ d : ℕ, Odd d → 3 ∣ d → ∀ T : ℕ, ∃ t : ℕ, T ≤ t ∧
    (((Finset.range (3 * (d * t) + 1)).filter fun i => Odd (a i)).filter
      fun i => 4 * (d * t) < a i).card < t

theorem main : H1 → H2 → H3 → OMA.R_oeis_a383941_R1_H2_R1.H1 := by
  intro parity data bound P hthree _ htwo hp N
  obtain ⟨inj, step⟩ := data
  let d := ∏ p ∈ P, p
  have hdvd (p : ℕ) (h : p ∈ P) : p ∣ d := Finset.dvd_prod_of_mem (fun q => q) h
  have hd : Odd d := by
    apply Nat.coprime_two_left.mp
    apply Nat.coprime_prod_right_iff.mpr
    intro p h
    exact Nat.prime_two.coprime_iff_not_dvd.mpr (fun div => htwo
      (((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hp p h)).mp div).symm ▸ h))
  have hdpos : 0 < d := by have := Nat.odd_iff.mp hd; omega
  let B := (Finset.range (N + 1)).sup a
  obtain ⟨t, ht, hhi⟩ := bound d hd (hdvd 3 hthree) (B+1)
  let I := (Finset.range (3 * (d * t) + 1)).filter fun i => Odd (a i)
  let L := I.filter fun i => ¬ 4 * (d * t) < a i
  let M := (Finset.Ico t (2*t)).image fun j => d * (2*j+1)
  let U := (Finset.range (2 * (d * t))).image fun j => 2*j+1
  have hL : (L.image a).card + t > 2 * (d*t) := by
    rw [Finset.card_image_of_injective L inj]
    have hsplit : (I.filter fun i => 4 * (d*t) < a i).card + L.card = I.card :=
      Finset.card_filter_add_card_filter_not _
    have hlow : 2 * (d*t) ≤ I.card := parity step (d*t)
    change (I.filter fun i => 4 * (d*t) < a i).card < t at hhi
    omega
  have hM : M.card = t := by
    unfold M
    rw [Finset.card_image_of_injective _ (by
      intro i j hij
      have eq := Nat.mul_left_cancel hdpos hij
      omega), Nat.card_Ico]
    omega
  have hU : U.card ≤ 2 * (d*t) :=
    Finset.card_image_le.trans (le_of_eq (Finset.card_range _))
  have into {x : ℕ} (ho : Odd x) (hle : x ≤ 4 * (d*t)) : x ∈ U := by
    obtain ⟨j, hj⟩ := ho
    exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by omega), hj.symm⟩
  have sub : L.image a ∪ M ⊆ U := by
    intro x hx
    rcases Finset.mem_union.mp hx with hl | hm
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hl
      obtain ⟨hi, hl⟩ := Finset.mem_filter.mp hi
      exact into (Finset.mem_filter.mp hi).2 (le_of_not_gt hl)
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hm
      have hj' := (Finset.mem_Ico.mp hj).2
      apply into (hd.mul (show Odd (2*j+1) from ⟨j, rfl⟩))
      calc
        _ ≤ d * (4*t) := Nat.mul_le_mul_left d (by omega)
        _ = _ := by ring
  have hit : ¬ Disjoint (L.image a) M := by
    intro dis
    have h := (Finset.card_le_card sub).trans hU
    rw [Finset.card_union_of_disjoint dis, hM] at h
    omega
  obtain ⟨x, hx, hm⟩ := Finset.not_disjoint_iff.mp hit
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨j, hj, he⟩ := Finset.mem_image.mp hm
  have hgt : N < i := by
    by_contra! hle
    have hu : a i ≤ B := Finset.le_sup (f := a) (Finset.mem_range.mpr (by omega))
    have hl := (Finset.mem_Ico.mp hj).1
    have hmul := Nat.le_mul_of_pos_left (2*j+1) hdpos
    omega
  cases i with
  | zero => omega
  | succ n =>
    refine ⟨n, by omega, fun p h => ?_⟩
    have div : p ∣ a (n+1) := he ▸ dvd_mul_of_dvd_left (hdvd p h) _
    exact ⟨(hp p h).coprime_iff_not_dvd.mp ((step n).1.of_dvd_left div),
      (hp p h).coprime_iff_not_dvd.mp ((step n).2.of_dvd_left div)⟩

end OMA.R_oeis_a383941_R1_H2_R1_H1_R1
