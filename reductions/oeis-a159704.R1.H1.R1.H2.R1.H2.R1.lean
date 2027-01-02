import OMAReductions.R_oeis_a159704_R1_H1_R1_H2_R1
import Mathlib

/- The two possible common residues lead to different additive bases.
   A reflected intersection of size at least two avoids the diagonal. -/
namespace OMA.R_oeis_a159704_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop := ∀ x : ℕ, 1 < x →
  (x.Prime ↔ Nat.gcd x (Nat.factorial (Nat.sqrt x)) = 1)

def H2 : Prop :=
  ∀ t : ℕ, 415 ≤ t →
    let s := fun x : ℕ => Nat.gcd x (Nat.factorial (Nat.sqrt x)) = 1
    let A := (Finset.range (t+1)).filter fun i => s (30*i+7) ∧ s (30*i+11)
    1 < (A.filter fun i => t-i ∈ A).card

def H3 : Prop :=
  ∀ t : ℕ, 414 ≤ t →
    let s := fun x : ℕ => Nat.gcd x (Nat.factorial (Nat.sqrt x)) = 1
    let A := (Finset.range (t+1)).filter fun i => s (30*i+19) ∧ s (30*i+23)
    1 < (A.filter fun i => t-i ∈ A).card

theorem main : H1 → H2 → H3 → OMA.R_oeis_a159704_R1_H1_R1_H2_R1.H2 := by
  intro htest h7 h19 m hl h₃ h₅
  let s := fun x : ℕ => Nat.gcd x (Nat.factorial (Nat.sqrt x)) = 1
  have fromCard (t r : ℕ) (hr : r = 7 ∨ r = 19) (hm : m = 15*t+r)
      (h : let A := (Finset.range (t+1)).filter fun i => s (30*i+r) ∧ s (30*i+(r+4))
           1 < (A.filter fun i => t-i ∈ A).card) :
      ∃ p q : ℕ, p < q ∧ p + q = 2*m ∧ (p%30 = 7 ∨ p%30 = 19) ∧
        p%30 = q%30 ∧ p.Prime ∧ (p+4).Prime ∧ q.Prime ∧ (q+4).Prime := by
    let A := (Finset.range (t+1)).filter fun i => s (30*i+r) ∧ s (30*i+(r+4))
    change 1 < (A.filter fun i => t-i ∈ A).card at h
    obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp h
    have off : ∃ a ∈ A, ∃ b ∈ A, a < b ∧ a+b=t := by
      obtain ⟨hi, hci⟩ := Finset.mem_filter.mp hi
      obtain ⟨hj, hcj⟩ := Finset.mem_filter.mp hj
      have hi' := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
      have hj' := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
      by_cases u : i < t-i
      · exact ⟨i, hi, t-i, hci, u, by omega⟩
      by_cases v : t-i < i
      · exact ⟨t-i, hci, i, hi, v, by omega⟩
      by_cases w : j < t-j
      · exact ⟨j, hj, t-j, hcj, w, by omega⟩
      · exact ⟨t-j, hcj, j, hj, by omega, by omega⟩
    obtain ⟨a, ha, b, hb, hab, he⟩ := off
    have pair (i : ℕ) (hi : i ∈ A) : (30*i+r).Prime ∧ (30*i+r+4).Prime := by
      obtain ⟨hu, hv⟩ := (Finset.mem_filter.mp hi).2
      rw [Nat.add_assoc]
      exact ⟨(htest _ (by omega)).mpr hu, (htest _ (by omega)).mpr hv⟩
    refine ⟨30*a+r, 30*b+r, by omega, by omega, ?_, ?_,
      (pair a ha).1, (pair a ha).2, (pair b hb).1, (pair b hb).2⟩
    · rcases hr with rfl|rfl <;> omega
    · rcases hr with rfl|rfl <;> omega
  have h : m % 15 = 7 ∨ m % 15 = 4 := by
    have ha : m % 15 % 3 = 1 := by rw [Nat.mod_mod_of_dvd m (by decide : 3 ∣ 15), h₃]
    have hb : 3 ≤ (2 * (m % 15)) % 5 := by
      rw [Nat.mul_mod, Nat.mod_mod_of_dvd m (by decide : 5 ∣ 15), ← Nat.mul_mod]
      exact h₅
    have hc := Nat.mod_lt m (by decide : 0 < 15)
    generalize m % 15 = z at ha hb hc ⊢
    interval_cases z <;> omega
  rcases h with h|h
  · exact fromCard (m/15) 7 (Or.inl rfl) (by omega) (h7 _ (by omega))
  · exact fromCard (m/15-1) 19 (Or.inr rfl) (by omega) (h19 _ (by omega))

end OMA.R_oeis_a159704_R1_H1_R1_H2_R1_H2_R1
