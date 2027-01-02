import OMAReductions.R_mo_347798_R1

-- Credit: @djinyus
-- Source: https://mathoverflow.net/questions/347798, Problem 2 of Taras Banakh

namespace OMA.R_mo_347798_R1_H2_R1

open OMA.S_mo_347798 Finset

/-- A finite certificate at a single exponent. Only first appearances
among the prime divisors count, with multiplicity ignored. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → Odd p →
    (¬ IsPathological p ↔ ∃ k : ℕ, 0 < k ∧
      ((2^k - 1 : ℕ).primeFactors.filter (fun q =>
      ∀ j ∈ Ico 1 k, ¬ q ∣ 2^j - 1)) = {p})

/-- Cover the reduced residue classes of each primorial. Neither a
lower cutoff on the witness nor a test over all exponents is needed. -/
def H2 : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∀ a : ℕ, a < primorial m → a.Coprime (primorial m) →
    ∃ k p : ℕ, 0 < k ∧ p % primorial m = a ∧
      ((2^k - 1 : ℕ).primeFactors.filter (fun q =>
      ∀ j ∈ Ico 1 k, ¬ q ∣ 2^j - 1)) = {p}

theorem hit {p n : ℕ} : p ∣ 2^n - 1 ↔ 1 ≡ 2^n [MOD p] :=
  (Nat.modEq_iff_dvd' (show 1 ≤ 2^n by exact Nat.one_le_iff_ne_zero.mpr (by positivity))).symm

theorem repeats {p k : ℕ} (hk : 0 < k) (start : p ∣ 2^k - 1)
    (first : ∀ j ∈ Ico 1 k, ¬ p ∣ 2^j - 1) (n : ℕ) :
    p ∣ 2^n - 1 ↔ k ∣ n := by
  have multiple (b : ℕ) : 1 ≡ 2^(k*b) [MOD p] := by
    simpa only [one_pow,pow_mul] using (hit.mp start).pow b
  constructor
  · intro hn
    have rem := (multiple (n/k)).mul_left (2^(n%k))
    rw [mul_one, ← pow_add, Nat.mod_add_div] at rem
    by_contra h
    have pos : 1 ≤ n%k := Nat.pos_of_ne_zero (mt Nat.dvd_of_mod_eq_zero h)
    exact first (n%k) (mem_Ico.mpr ⟨pos,Nat.mod_lt _ hk⟩)
      (hit.mpr ((hit.mp hn).trans rem.symm))
  · rintro ⟨b,rfl⟩
    exact hit.mpr (multiple b)

theorem criterion : H1 := by
  intro p hp odd
  constructor
  · classical
    intro good
    have ex : ∃ k : ℕ, 0 < k ∧ p ∣ 2^k - 1 :=
      ⟨p-1, by have := hp.two_le; omega,
        hit.mpr (Nat.ModEq.pow_card_sub_one_eq_one hp (Nat.coprime_two_left.mpr odd)).symm⟩
    let k := Nat.find ex
    obtain ⟨hk,dp⟩ := (show 0 < k ∧ p ∣ 2^k - 1 from Nat.find_spec ex)
    have early : ∀ j ∈ Ico 1 k, ¬ p ∣ 2^j - 1 := by
      intro j hj dj
      obtain ⟨pos,lt⟩ := mem_Ico.mp hj
      exact Nat.find_min ex lt ⟨pos,dj⟩
    have nz : 2^k - 1 ≠ (0:ℕ) := by
      have : (1:ℕ) < 2^k := one_lt_pow₀ (by decide) hk.ne'
      omega
    refine ⟨k,hk,?_⟩
    ext q
    rw [mem_filter,Nat.mem_primeFactors_of_ne_zero nz,mem_singleton]
    constructor
    · rintro ⟨⟨hq,dq⟩,fq⟩
      by_contra ne
      exact good ⟨q,hq,ne,fun n =>
        (repeats hk dp early n).trans (repeats hk dq fq n).symm⟩
    · rintro rfl
      exact ⟨⟨hp,dp⟩,early⟩
  · rintro ⟨k,_,single⟩ ⟨q,hq,ne,same⟩
    have mem : p ∈ ((2^k - 1 : ℕ).primeFactors.filter (fun q =>
      ∀ j ∈ Ico 1 k, ¬ q ∣ 2^j - 1)) := single.symm ▸ mem_singleton_self p
    obtain ⟨fac,early⟩ := mem_filter.mp mem
    obtain ⟨_,dp,nz⟩ := Nat.mem_primeFactors.mp fac
    have other : q ∈ ((2^k - 1 : ℕ).primeFactors.filter (fun q =>
      ∀ j ∈ Ico 1 k, ¬ q ∣ 2^j - 1)) :=
      mem_filter.mpr ⟨hq.mem_primeFactors ((same k).mp dp) nz,
        fun j hj dj => early j hj ((same j).mpr dj)⟩
    rw [single,mem_singleton] at other
    exact ne other

/-- Necessity of coverage as well: primorials contain 2, so every
unit is odd and falls within the assigned part of the question. -/
theorem necessary (h : OMA.R_mo_347798_R1.H2) : H2 := by
  intro m hm a ha unit
  have odd : a % 2 ≠ 0 := by
    intro e
    exact (Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 2)
      (Nat.dvd_of_mod_eq_zero e) (Nat.prime_two.dvd_primorial_iff.mpr hm)) unit
  obtain ⟨i,hp,ho,good⟩ := h a _ odd (squarefree_primorial m) unit
  obtain ⟨k,hk,cert⟩ := (criterion _ hp ho).mp good
  exact ⟨k,_,hk,by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha],cert⟩

/-- Lift the desired progression to a unit class modulo a larger
primorial using an auxiliary prime. Every prime in that class is
automatically above the desired starting point. -/
theorem progression (test : H1) (cover : H2) (a b : ℕ) (sf : Squarefree b)
    (cop : a.Coprime b) :
    ∃ n : ℕ, (a + b*n).Prime ∧ Odd (a + b*n) ∧ ¬ IsPathological (a + b*n) := by
  let m := a+b+2
  have hm : 2 ≤ m := by unfold m; omega
  have sub : b ∣ primorial m :=
    sf.dvd_primorial.trans (primorial_dvd_primorial (by unfold m; omega))
  obtain ⟨r,lt,hr,ra⟩ := Nat.forall_exists_prime_gt_and_modEq m sf.ne_zero cop
  have unit : r.Coprime (primorial m) :=
    hr.coprime_iff_not_dvd.mpr (mt hr.dvd_primorial_iff.mp (not_le_of_gt lt))
  have red : (r % primorial m).Coprime (primorial m) := by
    unfold Nat.Coprime
    rw [← Nat.gcd_rec]
    exact unit.symm
  obtain ⟨k,p,hk,e,cert⟩ := cover m hm _ (Nat.mod_lt r (primorial_pos m)) red
  have hp : p.Prime := by
    have mem : p ∈ ((2^k - 1 : ℕ).primeFactors.filter (fun q =>
      ∀ j ∈ Ico 1 k, ¬ q ∣ 2^j - 1)) := cert.symm ▸ mem_singleton_self p
    exact Nat.prime_of_mem_primeFactors (mem_filter.mp mem).1
  have pr : p ≡ r [MOD primorial m] := e
  have big : m < p := by
    by_contra! h
    have div := hp.dvd_primorial_iff.mpr h
    exact hp.not_dvd_one (unit.gcd_eq_one ▸ Nat.dvd_gcd ((pr.dvd_iff div).mp dvd_rfl) div)
  have ho : Odd p := hp.odd_of_ne_two (by omega)
  have good := (test p hp ho).mpr ⟨k,hk,cert⟩
  have pa : p ≡ a [MOD b] := (pr.of_dvd sub).trans ra
  obtain ⟨n,hn⟩ := pa.symm.dvd'
  have eq : a+b*n = p := by unfold m at big; omega
  exact ⟨n,by rw [eq]; exact hp,by rw [eq]; exact ho,by rw [eq]; exact good⟩

theorem main : H1 → H2 → OMA.R_mo_347798_R1.H2 := by
  intro test cover a b _ sf cop
  exact progression test cover a b sf cop

end OMA.R_mo_347798_R1_H2_R1
