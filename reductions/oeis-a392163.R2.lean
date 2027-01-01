import OMAStatements.S_oeis_a392163
import Mathlib

/-!
Classify starting points using only the residues of the start and the
prime divisors of individual entries. A prime p hits a block of length k
precisely when the start has residue zero or lies less than k below p.
Pairs and longer blocks have separate tables of possible starts.
-/

open OMA.S_oeis_a392163
namespace OMA.R_oeis_a392163_R2

def H1 : Prop :=
  ∀ N ∈ ({72, 90, 210, 240, 420, 600, 720, 1260, 3360, 6480, 9240, 15750, 50400, 117600, 147840, 166320, 194040, 291060, 510510, 970200, 2942940, 4324320, 5762400, 9147600, 17297280, 19136250, 43243200, 85765680, 96049800, 153153000, 15178363200, 37822664880, 401392571580} : Set ℕ),
    IsPrimeComplete N ∧ IsConsecutiveCompositeProduct N

def H2 : Prop :=
  ∀ m : ℕ, 1 < m → ¬ m.Prime → ¬ (m+1).Prime →
    (∀ p q : ℕ, p.Prime → q.Prime → p ≤ q → (q ∣ m ∨ q ∣ m+1) →
      m % p = 0 ∨ p < m % p + 2) →
    m ∈ ({8, 9, 14, 15, 20, 24, 35, 80, 125, 224, 384, 440, 539, 714, 1715, 2079, 2400, 3024, 4374, 9800, 12375, 123200, 194480, 633555} : Set ℕ)

def H3 : Prop :=
  ∀ m k : ℕ, 3 ≤ k → (∀ i < k, 1 < m+i ∧ ¬ (m+i).Prime) →
    (∀ p q : ℕ, p.Prime → q.Prime → p ≤ q → ∀ i < k, q ∣ m+i →
      m % p = 0 ∨ p < m % p + k) →
    (m,k) ∈ ({(8,3), (14,3), (20,3), (48,3), (54,3), (98,3), (63,4), (350,3), (440,3)} : Set (ℕ × ℕ))

lemma hit {p m k : ℕ} (hp : p.Prime)
    (hd : p ∣ ∏ i ∈ Finset.range k, (m+i)) : m % p = 0 ∨ p < m % p + k := by
  obtain ⟨i, hi, hdi⟩ := (hp.prime.dvd_finsetProd_iff (fun i => m+i)).mp hd
  have hik := Finset.mem_range.mp hi
  by_contra! h
  have modzero := Nat.mod_eq_zero_of_dvd hdi
  rw [Nat.add_mod, Nat.mod_eq_of_lt (show i < p by omega),
    Nat.mod_eq_of_lt (show m % p + i < p by omega)] at modzero
  omega

set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a392163.main := by
  intro hc h₂ h₃
  apply Set.Subset.antisymm
  · rintro _ ⟨complete, m, k, hk, comps, rfl⟩
    have covers : ∀ p q : ℕ, p.Prime → q.Prime → p ≤ q → ∀ i < k, q ∣ m+i →
        m % p = 0 ∨ p < m % p + k := by
      intro p q hp hq hle i hi hiq
      apply hit hp
      apply complete p q hp hq _ hle
      exact hiq.trans (Finset.dvd_prod_of_mem (fun j => m+j) (Finset.mem_range.mpr hi))
    rcases hk.eq_or_lt with rfl | hlt
    · have h0 := comps 0 (by decide)
      have t := h₂ m h0.1 h0.2 (comps 1 (by decide)).2 (by
        intro p q hp hq hl h
        rcases h with h | h
        · exact covers p q hp hq hl 0 (by decide) h
        · exact covers p q hp hq hl 1 (by decide) h)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at t
      rcases t with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · have t := h₃ m k hlt comps covers
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at t
      rcases t with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  · exact fun N h => hc N h

end OMA.R_oeis_a392163_R2
