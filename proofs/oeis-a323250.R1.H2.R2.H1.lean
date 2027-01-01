import OMAReductions.R_oeis_a323250_R1_H2_R2
import Mathlib

/-!
For an odd prime power, separate the valuation from the unit. In the
cyclic group of units, the sixth powers are exactly the elements killed
by the group order divided by its gcd with six. Combine the local
witnesses by the Chinese remainder theorem.
-/
namespace Sixth323250

theorem cyclic {G : Type} [CommGroup G] [Finite G] [IsCyclic G] (u : G)
    (n : ℕ) (hn : Nat.card G = n) :
    (∃ z : G, z^6 = u) ↔ u^(n / Nat.gcd 6 n) = 1 := by
  let d := Nat.gcd 6 n
  let b := n/d
  have nd : d ∣ n := Nat.gcd_dvd_right _ _
  have eq : d*b = n := Nat.mul_div_cancel' nd
  have positive : 0 < n := hn ▸ Nat.card_pos
  have bpos : 0 < b := Nat.div_pos (Nat.le_of_dvd positive nd) (Nat.gcd_pos_of_pos_left _ (by decide))
  constructor
  · rintro ⟨z,rfl⟩
    rw [← pow_mul]
    apply orderOf_dvd_iff_pow_eq_one.mp
    have hd : orderOf z ∣ n := hn ▸ orderOf_dvd_natCard z
    apply hd.trans
    change n ∣ 6*b
    exact eq ▸ (mul_dvd_mul_right (Nat.gcd_dvd_left 6 n) b)
  · intro hu
    obtain ⟨g,hg⟩ := IsCyclic.exists_monoid_generator (α := G)
    have ho : orderOf g = n := (orderOf_eq_card_of_forall_mem_powers hg).trans hn
    obtain ⟨k,hk⟩ : ∃ k : ℕ, g^k = u := hg u
    have dk : d ∣ k := by
      apply (Nat.mul_dvd_mul_iff_right bpos).mp
      rw [eq, ← ho, orderOf_dvd_iff_pow_eq_one, pow_mul, hk]
      exact hu
    have gn : g^n = 1 := ho ▸ pow_orderOf_eq_one g
    have bez : g^d = (g^(Nat.gcdA 6 n))^6 := by
      calc
        g^d = g^((d : ℕ) : ℤ) := (zpow_natCast _ _).symm
        _ = _ := by
          unfold d
          rw [Nat.gcd_eq_gcd_ab, mul_comm _ (Nat.gcdA 6 n), zpow_add, zpow_mul, zpow_mul,
            zpow_natCast, zpow_natCast, gn, one_zpow, mul_one]
    obtain ⟨j,rfl⟩ := dk
    refine ⟨(g^(Nat.gcdA 6 n))^j, ?_⟩
    rw [← hk, pow_mul g, bez, ← pow_mul, ← pow_mul, Nat.mul_comm j]

theorem unit_case {p e a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hc : a.Coprime (p^e)) :
    (∃ x : ℕ, x^6 ≡ a [MOD p^e]) ↔
      a^(Nat.totient (p^e) / Nat.gcd 6 (Nat.totient (p^e))) ≡ 1 [MOD p^e] := by
  have : NeZero (p^e) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have : IsCyclic (ZMod (p^e))ˣ := ZMod.isCyclic_units_of_prime_pow _ hp hp2 e
  let u := ZMod.unitOfCoprime a hc
  have hu : (u : ZMod (p^e)) = a := ZMod.coe_unitOfCoprime a hc
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_one, Nat.cast_pow, ← hu, ← Units.val_pow_eq_pow_val,
    Units.val_eq_one, ← cyclic u _ (by
      rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient])]
  constructor
  · rintro ⟨x,hx⟩
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, ← hu] at hx
    have hx' : IsUnit (x : ZMod (p^e)) := (isUnit_pow_iff (n := 6) (by decide)).mp (by rw [hx]; exact u.isUnit)
    exact ⟨hx'.unit, Units.ext (by simpa using hx)⟩
  · rintro ⟨x,hx⟩
    refine ⟨(x : ZMod (p^e)).val, ?_⟩
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, ZMod.natCast_zmod_val, ← Units.val_pow_eq_pow_val, hx, hu]

theorem assemble (S t : ℕ) (hs : S ≠ 0)
    (h : ∀ p ∈ S.primeFactors, ∃ x : ℕ, x^6 ≡ t [MOD p ^ S.factorization p]) :
    ∃ x : ℕ, x^6 ≡ t [MOD S] := by
  classical
  choose! a ha using h
  let f := fun p : ℕ => p ^ S.factorization p
  have co : Set.Pairwise S.primeFactors (Function.onFun Nat.Coprime f) := by
    intro p hp q hq hne
    exact Nat.Coprime.pow _ _ ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr hne)
  obtain ⟨x,hx⟩ := Nat.chineseRemainderOfFinset a f S.primeFactors
    (fun p hp => pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero) co
  refine ⟨x, ?_⟩
  have co' : S.primeFactors.toList.Pairwise (Function.onFun Nat.Coprime f) :=
    S.primeFactors.nodup_toList.pairwise_of_forall_ne fun i hi j hj hne =>
      co (Finset.mem_toList.mp hi) (Finset.mem_toList.mp hj) hne
  have he : (S.primeFactors.toList.map f).prod = S := by
    rw [Finset.prod_map_toList]
    exact (Nat.prod_primeFactors_pow_factorization hs).symm
  apply Nat.ModEq.of_dvd (dvd_of_eq he.symm)
  rw [Nat.modEq_list_map_prod_iff co']
  simp only [Finset.mem_toList]
  exact fun p hp => ((hx p hp).pow 6).trans (ha p hp)

theorem extract {p t x e : ℕ} (hp : p.Prime) (ht : t ≠ 0) (lt : t.factorization p < e)
    (h : x^6 ≡ t [MOD p^e]) :
    6 ∣ t.factorization p ∧ ∃ y : ℕ, x^6 = p^(t.factorization p) * y^6 := by
  let v := t.factorization p
  have hdn : ¬ p^(v+1) ∣ t := fun hd => Nat.not_succ_le_self v
    ((hp.pow_dvd_iff_le_factorization ht).mp hd)
  have nd : ¬ p^(v+1) ∣ x^6 := fun hd =>
    hdn ((h.dvd_iff (pow_dvd_pow p lt)).mp hd)
  have xn : x^6 ≠ 0 := fun hz => nd (by rw [hz]; exact dvd_zero _)
  have eq : (x^6).factorization p = v := by
    apply le_antisymm
    · exact le_of_not_gt fun hx => nd ((hp.pow_dvd_iff_le_factorization xn).mpr hx)
    · apply (hp.pow_dvd_iff_le_factorization xn).mp
      exact (h.dvd_iff (pow_dvd_pow p lt.le)).mpr (Nat.ordProj_dvd t p)
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at eq
  refine ⟨⟨x.factorization p, eq.symm⟩, ?_⟩
  obtain ⟨y,hy⟩ := Nat.ordProj_dvd x p
  refine ⟨y, ?_⟩
  change x = p^(x.factorization p) * y at hy
  change x^6 = p^v * y^6
  rw [← eq, Nat.mul_comm 6, pow_mul, ← mul_pow]
  exact congrArg (· ^ 6) hy

theorem local_test {p t e : ℕ} (hp : p.Prime)
    (ht : t ≠ 0) (lt : t.factorization p < e) :
    (∃ x : ℕ, x^6 ≡ t [MOD p^e]) ↔
      (6 ∣ t.factorization p ∧ ∃ y : ℕ, y^6 ≡ t / p^(t.factorization p)
        [MOD p^(e - t.factorization p)]) := by
  let v := t.factorization p
  have split : p^e = p^v * p^(e-v) := by rw [← pow_add, Nat.add_sub_of_le lt.le]
  have split' : p^v * (t / p^v) = t := Nat.ordProj_mul_ordCompl_eq_self t p
  constructor
  · rintro ⟨x,h⟩
    obtain ⟨hv,y,hy⟩ := extract hp ht lt h
    refine ⟨hv,y,Nat.ModEq.mul_left_cancel' (pow_ne_zero v hp.ne_zero) ?_⟩
    change p^v * y^6 ≡ p^v * (t / p^v) [MOD p^v * p^(e-v)]
    rw [← split, split', ← hy]
    exact h
  · rintro ⟨⟨j,hj⟩,y,hy⟩
    refine ⟨p^j*y, ?_⟩
    have hz := hy.mul_left' (p^v)
    change p^v * y^6 ≡ p^v * (t / p^v) [MOD p^v * p^(e-v)] at hz
    rw [← split, split'] at hz
    rw [mul_pow, ← pow_mul, Nat.mul_comm j, ← hj]
    exact hz

end Sixth323250

open Sixth323250

theorem OMA.solution : OMA.R_oeis_a323250_R1_H2_R2.H1 := by
  intro S t odd ht
  have sn : S ≠ 0 := by obtain ⟨x,hx⟩ := odd; omega
  have aux (p : ℕ) (hp : p ∈ S.primeFactors) (lt : t.factorization p < S.factorization p) :
      (∃ x : ℕ, x^6 ≡ t [MOD p^S.factorization p]) ↔
      let v := t.factorization p
      let m := p^(S.factorization p - v)
      6 ∣ v ∧ (t / p^v)^(Nat.totient m / Nat.gcd 6 (Nat.totient m)) ≡ 1 [MOD m] := by
    have pr := Nat.prime_of_mem_primeFactors hp
    have op := Nat.odd_iff.mp (Odd.of_dvd_nat odd (Nat.dvd_of_mem_primeFactors hp))
    have pne : p ≠ 2 := by omega
    exact (local_test pr ht lt).trans
      (and_congr_right fun _ => unit_case pr pne ((Nat.coprime_ordCompl pr ht).symm.pow_right _))
  constructor
  · rintro ⟨x,hx⟩ p hp lt
    exact (aux p hp lt).mp ⟨x,hx.of_dvd (Nat.ordProj_dvd S p)⟩
  · intro h
    apply assemble S t sn
    intro p hp
    rcases lt_or_ge (t.factorization p) (S.factorization p) with hlt|hle
    · exact (aux p hp hlt).mpr (h p hp hlt)
    · refine ⟨0, ?_⟩
      rw [zero_pow (by decide : 6 ≠ 0)]
      exact (((Nat.prime_of_mem_primeFactors hp).pow_dvd_iff_le_factorization ht).mpr hle).zero_modEq_nat
