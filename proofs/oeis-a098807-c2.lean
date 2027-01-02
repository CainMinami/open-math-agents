import OMAStatements.S_oeis_a098807_c2

namespace OMA.S_oeis_a098807_c2

/-- 对三个平移式 x, x + k, x + 2k 构造共同避开 0 的剩余类。 -/
private theorem admissible (k : ℕ) (hk : 6 ∣ k) (q : ℕ) (hq : q.Prime) :
    ∃ x : ℕ, ∀ i : Fin 3, ¬ q ∣ x + i.val * k := by
  by_cases h : q ∣ k
  · refine ⟨1, fun i hd => ?_⟩
    apply hq.not_dvd_one
    simpa using Nat.dvd_sub hd (dvd_mul_of_dvd_right h i.val)
  · have hq4 : 4 ≤ q := by
      have := hq.two_le
      by_contra hsmall
      have hor : q = 2 ∨ q = 3 := by omega
      rcases hor with rfl | rfl <;> omega
    refine ⟨k, fun i hd => ?_⟩
    rw [← one_add_mul] at hd
    have hdiv := (hq.dvd_mul.mp hd).resolve_right h
    have := Nat.le_of_dvd (by omega : 0 < 1 + i.val) hdiv
    omega

private theorem multiples (D : Dickson) (k : ℕ) (hk : 0 < k) (h6 : 6 ∣ k) :
    k ∈ S := by
  have localCond : ∀ q : ℕ, q.Prime → ∃ x : ℤ, ∀ i : Fin 3,
      ¬ (q : ℤ) ∣ 1 * x + (↑i.val : ℤ) * k := by
    intro q hq
    obtain ⟨x, hx⟩ := admissible k h6 q hq
    refine ⟨x, fun i => ?_⟩
    rw [one_mul]
    exact_mod_cast hx i
  obtain ⟨n, _, hn⟩ := D 3 (fun _ => 1) (fun i => (↑i.val : ℤ) * k)
    (fun _ => by decide) localCond 0
  have primes (i : Fin 3) : (n + i.val * k).Prime := by
    simpa only [one_mul, ← Nat.cast_mul, ← Nat.cast_add, Int.toNat_natCast] using hn i
  refine ⟨hk, n + k, ?_, ?_, ?_⟩
  · simpa using primes 1
  · simpa using primes 0
  · rw [show n + k + k = n + 2 * k by omega]
    exact primes 2

private theorem avoid (p q : ℕ) (hp : p.Prime) (h : 1 < q) (hlt : q < p) :
    ¬ q ∣ p := by
  intro hd
  have := (Nat.dvd_prime hp).mp hd
  omega

end OMA.S_oeis_a098807_c2

open OMA.S_oeis_a098807_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a098807_c2.main := by
  refine ⟨?_, multiples, ?_⟩
  · rintro k ⟨hk, p, hp, hl, hr⟩
    have := hl.two_le
    have oddP := avoid p 2 hp (by decide) (by omega)
    have oddR := avoid (p + k) 2 hr (by decide) (by omega)
    rw [Nat.even_iff]
    omega
  · intro k he h3
    rw [Nat.even_iff] at he
    constructor
    · rintro ⟨hk, p, hp, hl, hr⟩
      have := hl.two_le
      have hmid := avoid p 3 hp (by decide) (by omega)
      have hright := avoid (p + k) 3 hr (by decide) (by omega)
      have hleft : 3 ∣ p - k := by
        have eq : p - k + k = p := by omega
        rw [Nat.dvd_iff_mod_eq_zero, ← eq, Nat.add_mod] at hmid
        rw [Nat.dvd_iff_mod_eq_zero, ← eq, Nat.add_mod, Nat.add_mod (p - k)] at hright
        rw [Nat.dvd_iff_mod_eq_zero] at h3 ⊢
        have hkmod : k % 3 = 1 ∨ k % 3 = 2 := by omega
        rcases hkmod with h | h <;> rw [h] at hmid hright <;> omega
      have := (Nat.dvd_prime hl).mp hleft
      rw [show k + 3 = p by omega, show 2 * k + 3 = p + k by omega]
      exact ⟨hp, hr⟩
    · rintro ⟨hp, hr⟩
      refine ⟨by omega, k + 3, hp, ?_, ?_⟩
      · rw [show k + 3 - k = 3 by omega]
        decide
      · rwa [show k + 3 + k = 2 * k + 3 by omega]
