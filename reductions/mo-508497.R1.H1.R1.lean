import OMAReductions.R_mo_508497_R1
import Mathlib

/-!
# A test using the common power for MO 508497, Conjecture A

For modulus p^n - q^n, let D be the order of the common residue p^n = q^n.
Both bases raised to D are nth roots of unity. Their orders are the two
gcds of n with the original orders. To detect inequality it suffices to
check the (n/ℓ)-th powers of those roots for primes ℓ dividing n but
not D. The same D works on both sides, including at composite moduli.

The joint divisibility criterion and descent to a prime power also
appear in @WahajAB's parallel R2 reduction. Here the propagation
problem uses a single common period and no tests on the individual
prime factors of the modulus.
-/

namespace OMA.R_mo_508497_R1_H1_R1

open OMA.S_mo_508497

/-- Detect a missing divisor in any monoid from the period of the nth power. -/
def H1 : Prop :=
  ∀ (G : Type) [Monoid G] (x : G) (n : ℕ), 0 < n →
    (¬ n ∣ orderOf x ↔
      ∃ l : ℕ, l.Prime ∧ l ∣ n ∧ ¬ l ∣ orderOf (x ^ n) ∧
        x ^ (n / l * orderOf (x ^ n)) = 1)

/-- Propagate a failed root test at a prime power to unbounded indices. -/
def H2 : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → q < p →
    let bad := fun n : ℕ =>
      let M := p ^ n - q ^ n
      let D := orderOf ((p : ZMod M) ^ n)
      ∃ l : ℕ, l.Prime ∧ l ∣ n ∧ ¬ l ∣ D ∧
        ((p : ZMod M) ^ (n / l * D) = 1 ∨ (q : ZMod M) ^ (n / l * D) = 1)
    (∃ l e : ℕ, l.Prime ∧ bad (l ^ (e + 1))) → ∀ B : ℕ, ∃ n > B, bad n

theorem eq_of_dvd {p q n : ℕ} (hpq : q < p)
    (h : n ∣ ord p q n p) (h' : n ∣ ord p q n q) :
    ord p q n p = ord p q n q := by
  have hi : q ^ n ≤ p ^ n := Nat.pow_le_pow_left hpq.le n
  have e : (p : ZMod (p ^ n - q ^ n)) ^ n = (q : ZMod (p ^ n - q ^ n)) ^ n := by
    have r := ZMod.natCast_self (p ^ n - q ^ n)
    rw [Nat.cast_sub hi, Nat.cast_pow, Nat.cast_pow, sub_eq_zero] at r
    exact r
  have aux (k : ℕ) (hk : n ∣ k) :
      (p : ZMod (p ^ n - q ^ n)) ^ k = (q : ZMod (p ^ n - q ^ n)) ^ k := by
    obtain ⟨l,rfl⟩ := hk
    rw [pow_mul, pow_mul, e]
  apply Nat.dvd_antisymm
  · exact orderOf_dvd_of_pow_eq_one ((aux _ h').trans (pow_orderOf_eq_one _))
  · exact orderOf_dvd_of_pow_eq_one ((aux _ h).symm.trans (pow_orderOf_eq_one _))

theorem dvd_of_eq {p q n : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : q < p) (hn : 1 ≤ n) (h : ord p q n p = ord p q n q) :
    n ∣ ord p q n p := by
  let m := p ^ n - q ^ n
  let k := ord p q n p
  have hi : q ^ n ≤ p ^ n := Nat.pow_le_pow_left hpq.le n
  have hc : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq.ne'
  have hur : IsUnit ((q : ZMod m) ^ n) := by
    rw [← Nat.cast_pow, ZMod.isUnit_iff_coprime, Nat.coprime_comm]
    exact (Nat.coprime_sub_self_left hi).mpr ((hc.pow_left _).pow_right _)
  have e : (p : ZMod m) ^ n = (q : ZMod m) ^ n := by
    have r := ZMod.natCast_self (p ^ n - q ^ n)
    rw [Nat.cast_sub hi, Nat.cast_pow, Nat.cast_pow, sub_eq_zero] at r
    exact r
  have e' : (p : ZMod m) ^ k = (q : ZMod m) ^ k := by
    have v : (p : ZMod m) ^ k = 1 := pow_orderOf_eq_one _
    rw [v, show k = ord p q n q from h]
    exact (pow_orderOf_eq_one _).symm
  have he : (p : ZMod m) ^ (k % n) = (q : ZMod m) ^ (k % n) := by
    apply (hur.pow (k/n)).mul_left_cancel
    have hd := Nat.mod_add_div k n
    rw [add_comm] at hd
    conv_lhs => lhs; rw [← e]
    rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, hd, e']
  apply Nat.dvd_of_mod_eq_zero
  by_contra nz
  have lt := Nat.mod_lt k hn
  have v := Nat.pow_lt_pow_left hpq nz
  have g : p ^ (k % n) ≤ p ^ (n-1) := Nat.pow_le_pow_right hp.pos (by omega)
  have b : p ^ (n-1) ≤ m := by
    have l := Nat.mul_le_mul_left (p ^ (n-1)) (show q+1 ≤ p from hpq)
    have r := Nat.mul_le_mul_right q (Nat.pow_le_pow_left hpq.le (n-1))
    rw [Nat.mul_add,Nat.mul_one] at l
    have hp' : p ^ n = p ^ (n-1) * p := by rw [← pow_succ, Nat.sub_add_cancel hn]
    have hq' : q ^ n = q ^ (n-1) * q := by rw [← pow_succ, Nat.sub_add_cancel hn]
    dsimp [m]
    omega
  rw [← Nat.cast_pow, ← Nat.cast_pow, ZMod.natCast_eq_natCast_iff] at he
  have hpos := pow_pos hq.pos (k%n)
  have hlt : p ^ (k%n) < m := by
    by_contra hle
    have ht : p ^ (k%n) = m := by omega
    change p ^ (k%n) % m = q ^ (k%n) % m at he
    rw [ht, Nat.mod_self, Nat.mod_eq_of_lt (show q ^ (k%n) < m from v.trans_le (g.trans b))] at he
    omega
  exact v.ne (he.eq_of_lt_of_lt hlt (v.trans hlt)).symm
theorem equality_iff {p q n : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : q < p) (hn : 1 ≤ n) :
    ord p q n p = ord p q n q ↔ n ∣ ord p q n p ∧ n ∣ ord p q n q := by
  constructor
  · intro h
    have u := dvd_of_eq hp hq hpq hn h
    exact ⟨u, by rwa [← h]⟩
  · rintro ⟨u,v⟩
    exact eq_of_dvd hpq u v

lemma descend {p q x n : ℕ} (h : ¬ n ∣ ord p q n x) :
    ∃ l e : ℕ, l.Prime ∧ ¬ l ^ (e+1) ∣ ord p q (l ^ (e+1)) x := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd] at h
  push Not at h
  obtain ⟨l, k, hl, hkn, hk⟩ := h
  cases k with
  | zero => simp at hk
  | succ e =>
    refine ⟨l, e, hl, fun hd => hk (hd.trans ?_)⟩
    have hh : ∀ a b : ℕ, orderOf (x : ZMod a) ∣ b ↔ x ^ b ≡ 1 [MOD a] := by
      intro a b
      rw [orderOf_dvd_iff_pow_eq_one, ← ZMod.natCast_eq_natCast_iff, Nat.cast_pow,
        Nat.cast_one]
    exact (hh _ _).mpr (((hh _ _).mp (dvd_refl (orderOf (x : ZMod (p^n-q^n))))).of_dvd
      (Nat.pow_sub_pow_dvd_pow_sub_pow p q hkn))

theorem main : H1 → H2 → OMA.R_mo_508497_R1.H1 := by
  intro detect propagate p q hp hq hpq
  let bad := fun n : ℕ =>
    let M := p ^ n - q ^ n
    let D := orderOf ((p : ZMod M) ^ n)
    ∃ l : ℕ, l.Prime ∧ l ∣ n ∧ ¬ l ∣ D ∧
      ((p : ZMod M) ^ (n / l * D) = 1 ∨ (q : ZMod M) ^ (n / l * D) = 1)
  have test (n : ℕ) (hn : 0 < n) :
      bad n ↔ (¬ n ∣ ord p q n p) ∨ (¬ n ∣ ord p q n q) := by
    have ee : (q : ZMod (p^n-q^n)) ^ n = (p : ZMod (p^n-q^n)) ^ n := by
      have r := ZMod.natCast_self (p ^ n - q ^ n)
      rw [Nat.cast_sub (Nat.pow_le_pow_left hpq.le n), Nat.cast_pow, Nat.cast_pow,
        sub_eq_zero] at r
      exact r.symm
    unfold ord
    rw [detect _ _ n hn, detect _ (q : ZMod (p^n-q^n)) n hn, ee]
    constructor
    · rintro ⟨l,hl,hd,hu,ha|hb⟩
      · exact Or.inl ⟨l,hl,hd,hu,ha⟩
      · exact Or.inr ⟨l,hl,hd,hu,hb⟩
    · rintro (⟨l,hl,hd,hu,ha⟩|⟨l,hl,hd,hu,hb⟩)
      · exact ⟨l,hl,hd,hu,Or.inl ha⟩
      · exact ⟨l,hl,hd,hu,Or.inr hb⟩
  by_cases seed : ∃ l e : ℕ, l.Prime ∧ bad (l ^ (e+1))
  · left
    apply Set.infinite_of_forall_exists_gt
    intro B
    obtain ⟨n,hn,hn'⟩ := propagate p q hp hq hpq seed B
    have hn0 : 0 < n := by omega
    refine ⟨n, ⟨hn0, ?_⟩, hn⟩
    intro heq
    obtain ⟨hp',hq'⟩ := (equality_iff hp hq hpq hn0).mp heq
    exact ((test n hn0).mp hn').elim (fun h => h hp') (fun h => h hq')
  · right
    intro n hn
    apply (equality_iff hp hq hpq hn).mpr
    constructor
    · by_contra h
      obtain ⟨l,e,hl,hd⟩ := descend h
      exact seed ⟨l,e,hl,(test _ (pow_pos hl.pos _)).mpr (Or.inl hd)⟩
    · by_contra h
      obtain ⟨l,e,hl,hd⟩ := descend h
      exact seed ⟨l,e,hl,(test _ (pow_pos hl.pos _)).mpr (Or.inr hd)⟩

end OMA.R_mo_508497_R1_H1_R1
