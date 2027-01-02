import OMAStatements.S_oeis_a229500

-- Credit: @djinyus
-- Source: https://oeis.org/A229500 (Vladimir Shevelev)
-- Source: https://lefttosolve.com/p/oeis-a229500

/-!
Two sufficient conditions for A229500. The first sieve only needs
primes below p in two residue classes. Each survivor gives a distinct
term with upper member p². For the second condition we replace
primality by a signed modular power test. Fermat's theorem applied to
the fourth root y of -2 fixes the sign. No converse to this test or
assertion that every term comes from the first sieve is assumed.
-/

namespace OMA.R_oeis_a229500_R2
open OMA.S_oeis_a229500

def H1 : Prop :=
  Set.Infinite {p : ℕ | p.Prime ∧ 3 ≤ p ∧
    ∀ q : ℕ, q.Prime → q < p → (q % 8 = 1 ∨ q % 8 = 7) → ¬ q ∣ p^2 - 2}

def H2 : Prop :=
  Set.Finite {k : ℕ | let y := (3 : ℕ) ^ 2 ^ k
                      let m := y^4 + 2
                      (2 : ZMod m)^((m+1)/4) = -(y : ZMod m)^2}

lemma sieve {p : ℕ} (hp : p.Prime) (h : 3 ≤ p)
    (avoid : ∀ q : ℕ, q.Prime → q < p → (q % 8 = 1 ∨ q % 8 = 7) → ¬ q ∣ p^2 - 2) :
    (p^2 - 2).Prime := by
  have hs : 9 ≤ p^2 := by nlinarith
  by_contra hn
  let q := (p^2 - 2).minFac
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have hd : q ∣ p^2 - 2 := Nat.minFac_dvd _
  have hsq : q^2 ≤ p^2 - 2 := Nat.minFac_sq_le_self (by omega) hn
  have hlt : q < p := by
    by_contra! hle
    have := Nat.pow_le_pow_left hle 2
    omega
  have hne : q ≠ 2 := by
    intro he
    rw [he, Nat.dvd_iff_mod_eq_zero] at hd
    have := Nat.odd_iff.mp (show Odd (p^2) from (hp.odd_of_ne_two (by omega)).pow)
    omega
  let : Fact q.Prime := ⟨hq⟩
  apply avoid q hq hlt _ hd
  apply (ZMod.exists_sq_eq_two_iff hne).mp
  have he := (ZMod.natCast_eq_natCast_iff 2 (p^2) q).mpr
    ((Nat.modEq_iff_dvd' (by omega)).mpr hd)
  push_cast at he
  exact ⟨p, by rw [he, pow_two]⟩

lemma signed_test {y : ℕ} (hy : Odd y) (hm : (y^4 + 2).Prime) :
    let m := y^4 + 2
    (2 : ZMod m)^((m+1)/4) = -(y : ZMod m)^2 := by
  intro m
  let : Fact m.Prime := ⟨hm⟩
  have h8 : y^4 % 8 = 1 := by
    have ho := Nat.odd_iff.mp hy
    rw [Nat.pow_mod]
    have hr : y % 8 = 1 ∨ y % 8 = 3 ∨ y % 8 = 5 ∨ y % 8 = 7 := by omega
    rcases hr with h | h | h | h <;> rw [h]
  have he : Odd ((m+1)/4) := Nat.odd_iff.mpr (by unfold m; omega)
  have hd : 4 * ((m+1)/4) = m+1 := by unfold m; omega
  have hz : ((y^4 + 2 : ℕ) : ZMod m) = 0 := ZMod.natCast_self m
  push_cast at hz
  have hx : -(2 : ZMod m) = (y : ZMod m)^4 := (eq_neg_of_add_eq_zero_left hz).symm
  calc
    (2 : ZMod m)^((m+1)/4) = -((-2 : ZMod m)^((m+1)/4)) := by rw [he.neg_pow, neg_neg]
    _ = -(y : ZMod m)^2 := by rw [hx, ← pow_mul, hd, pow_succ, ZMod.pow_card, pow_two]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a229500.main := by
  intro h₁ h₂
  unfold H1 at h₁
  unfold H2 at h₂
  constructor
  · have hinj : Set.InjOn (fun p : ℕ => p^2 - 2) {p : ℕ | 3 ≤ p} := by
      intro p hp q hq he
      change 3 ≤ p at hp
      change 3 ≤ q at hq
      change p^2 - 2 = q^2 - 2 at he
      have hp' : 9 ≤ p^2 := by nlinarith
      have hq' : 9 ≤ q^2 := by nlinarith
      have : p^2 = q^2 := by omega
      nlinarith
    refine (h₁.image (hinj.mono (fun _ h => h.2.1))).mono ?_
    rintro _ ⟨p, ⟨hp, h, ha⟩, rfl⟩
    change InSeq (p^2 - 2)
    have hs : 9 ≤ p^2 := by nlinarith
    have he : p^2 - 2 + 2 = p^2 := by omega
    refine ⟨by omega, ⟨_, 0, sieve hp h ha, by simp⟩, ⟨p, 1, hp, by simpa using he⟩, ?_⟩
    rintro ⟨_, hprime⟩
    rw [he] at hprime
    have hd : p ∣ p^2 := by rw [pow_two]; exact dvd_mul_right _ _
    rcases (Nat.dvd_prime hprime).mp hd with hh | hh <;> nlinarith
  · refine ((Set.finite_le_nat 1).union (h₂.image (fun k : ℕ => k + 2))).subset ?_
    intro k hk
    by_cases h : k ≤ 1
    · exact Or.inl h
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k-2, by omega⟩
    change (3 ^ 2 ^ (j+2) + 2).Prime at hk
    rw [pow_add, pow_mul] at hk
    exact Or.inr ⟨j, signed_test (y := 3 ^ 2 ^ j) (show Odd (3 : ℕ) by decide).pow hk, rfl⟩

end OMA.R_oeis_a229500_R2
