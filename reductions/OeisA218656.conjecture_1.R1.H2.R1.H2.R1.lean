import OMAReductions.R_OeisA218656_conjecture_1_R1_H2_R1
import Mathlib

/-!
# Distinct least factors of quartic partitions

For N = 2n+1 and y = N-x, put T = x² + xy + y². Then
2T² = N⁴ + x⁴ + y⁴. Two partitions with the same smaller prime
factor p above 2n² therefore have equal or opposite T modulo p.
The first alternative forces equality of the partitions. In the second,
the sum of the two odd T values would lie strictly between 2p and 4p.
The endpoint x = 1 needs a separate short remainder estimate.

Consequently one can count distinct least factors in two quadratic
intervals, with no multiplicity loss and no test on the cofactor.
-/

namespace OMA.R_OeisA218656_conjecture_1_R1_H2_R1_H2_R1

open Finset

private def quartic (n x : ℕ) := x ^ 4 + (2 * n + 1 - x) ^ 4
private def key (n x : ℕ) :=
  let y := 2 * n + 1 - x
  x ^ 2 + x * y + y ^ 2

private def factors (n : ℕ) := (Icc 1 n).image fun x => (quartic n x).minFac
private def survivors (n : ℕ) :=
  (Icc 1 n).filter fun x => 2 * n ^ 2 < (quartic n x).minFac

private lemma key_identity {n x : ℕ} (hx : x ≤ n) :
    2 * key n x ^ 2 = (2 * n + 1) ^ 4 + quartic n x := by
  have h : x + (2 * n + 1 - x) = 2 * n + 1 := by omega
  unfold key quartic
  conv_rhs => lhs; rw [← h]
  ring

private lemma key_form {n x : ℕ} (hx : x ≤ n) :
    key n x + x * (2 * n + 1 - x) = (2 * n + 1) ^ 2 := by
  have h : x + (2 * n + 1 - x) = 2 * n + 1 := by omega
  unfold key
  conv_rhs => rw [← h]
  ring

private lemma key_decreases {n x z : ℕ} (h : x < z) (hz : z ≤ n) :
    key n z < key n x := by
  have hpos : 0 < (z - x) * (2 * n + 1 - x - z) :=
    Nat.mul_pos (by omega) (by omega)
  have heq : z * (2 * n + 1 - z) =
      x * (2 * n + 1 - x) + (z - x) * (2 * n + 1 - x - z) := by
    zify [show x ≤ z by omega, show z ≤ 2 * n + 1 - x by omega,
      show z ≤ 2 * n + 1 by omega, show x ≤ 2 * n + 1 by omega]
    ring
  have := key_form (n := n) (x := x) (by omega)
  have := key_form hz
  omega

private lemma key_le {n x z : ℕ} (h : x ≤ z) (hz : z ≤ n) :
    key n z ≤ key n x := by
  rcases h.eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact (key_decreases hlt hz).le

private lemma key_odd {n x : ℕ} (hx : x ≤ n) : key n x % 2 = 1 := by
  have h : x + (2 * n + 1 - x) = 2 * n + 1 := by omega
  generalize 2 * n + 1 - x = y at h
  unfold key
  change (x ^ 2 + x * (2 * n + 1 - x) + (2 * n + 1 - x) ^ 2) % 2 = 1
  have hy : 2 * n + 1 - x = y := by omega
  rw [hy]
  rcases Nat.mod_two_eq_zero_or_one x with he | he <;>
    have hf : y % 2 = 1 - x % 2 := by omega
  all_goals simp [Nat.add_mod, Nat.mul_mod, pow_two, he, hf]

private lemma key_first (n : ℕ) : key n 1 = 4 * n ^ 2 + 2 * n + 1 := by
  simp only [key, Nat.add_sub_cancel]
  ring

private lemma key_second {n : ℕ} (hn : 60 < n) :
    key n 2 = 4 * n ^ 2 + 3 := by
  have := key_form (n := n) (x := 2) (by omega)
  nlinarith [show 2 * n + 1 - 2 + 1 = 2 * n by omega]

private lemma key_third {n : ℕ} (hn : 60 < n) :
    key n 3 + 2 * n = 4 * n ^ 2 + 7 := by
  have := key_form (n := n) (x := 3) (by omega)
  nlinarith [show 2 * n + 1 - 3 + 2 = 2 * n by omega]

private lemma first_remainder {n p : ℕ} (hn : 60 < n) (hp : 2 * n ^ 2 < p)
    (hd : p ∣ quartic n 1) : 4 * n ^ 2 + n + 2 < 2 * p := by
  by_contra! h
  let d := 2 * p - 4 * n ^ 2
  have de : d + 4 * n ^ 2 = 2 * p := by dsimp [d]; omega
  have db : d ≤ n + 2 := by omega
  have hf : quartic n 1 = (4 * n ^ 2) ^ 2 + 1 := by
    simp only [quartic, Nat.add_sub_cancel]
    ring
  rw [hf, ← ZMod.natCast_eq_zero_iff] at hd
  have dz : (d : ZMod p) + 4 * (n : ZMod p) ^ 2 = 0 := by
    have hh := congrArg (Nat.cast : ℕ → ZMod p) de
    simpa using hh
  have hdiv : p ∣ d ^ 2 + 1 := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast at hd ⊢
    rw [eq_neg_of_add_eq_zero_left dz, neg_sq]
    exact hd
  have := Nat.le_of_dvd (by omega : 0 < d ^ 2 + 1) hdiv
  nlinarith [Nat.pow_le_pow_left db 2]

private lemma sum_bound {n p x z : ℕ} (hn : 60 < n) (hp : 2 * n ^ 2 < p)
    (hx : 1 ≤ x) (hxz : x < z) (hz : z ≤ n) (hd : p ∣ quartic n x) :
    key n x + key n z < 4 * p := by
  have h2 := key_second hn
  by_cases h : x = 1
  · subst x
    have := first_remainder hn hp hd
    have := key_le (show 2 ≤ z by omega) hz
    rw [key_first]
    omega
  · have := key_le (show 2 ≤ x by omega) (show x ≤ n by omega)
    have := key_le (show 3 ≤ z by omega) hz
    have := key_third hn
    omega

private lemma key_above {n p x : ℕ} (hx : 1 ≤ x) (hxn : x ≤ n)
    (hsq : p ^ 2 ≤ quartic n x) : p < key n x := by
  let y := 2 * n + 1 - x
  have hy : 0 < y := by dsimp [y]; omega
  have hb : 0 < x ^ 2 * y ^ 2 := by positivity
  have hlt : quartic n x < key n x ^ 2 := by
    change x ^ 4 + y ^ 4 < (x ^ 2 + x * y + y ^ 2) ^ 2
    nlinarith [show 0 ≤ x ^ 3 * y by positivity, show 0 ≤ x * y ^ 3 by positivity]
  exact lt_of_not_ge fun h => hlt.not_ge (le_trans (Nat.pow_le_pow_left h 2) hsq)

private lemma no_collision {n p x z : ℕ} (hn : 60 < n) (hp : p.Prime)
    (hcut : 2 * n ^ 2 < p) (hx : 1 ≤ x) (hxz : x < z) (hz : z ≤ n)
    (dx : p ∣ quartic n x) (dz : p ∣ quartic n z)
    (sx : p ^ 2 ≤ quartic n x) (sz : p ^ 2 ≤ quartic n z) : False := by
  have hxn : x ≤ n := by omega
  have hpx := key_above hx hxn sx
  have hpz := key_above (by omega : 1 ≤ z) hz sz
  have hu := sum_bound hn hcut hx hxz hz dx
  have hlt := key_decreases hxz hz
  have hbig : 2 < p := by nlinarith
  have hdiff : key n x - key n z < p := by
    have hfirst := key_le hx hxn
    rw [key_first] at hfirst
    have hlast := key_le hz (le_refl n)
    have hk : key n n = 3 * n ^ 2 + 3 * n + 1 := by
      simp only [key, show 2 * n + 1 - n = n + 1 by omega]
      ring
    omega
  have he : quartic n x = quartic n z +
      2 * ((key n x - key n z) * (key n x + key n z)) := by
    have hmul := congrArg (fun t : ℕ => t * (key n x + key n z))
      (Nat.sub_add_cancel hlt.le)
    nlinarith [key_identity hxn, key_identity hz]
  rw [he] at dx
  have hprod := (Nat.dvd_add_iff_right dz).mpr dx
  have hs := (hp.dvd_mul.mp ((hp.dvd_mul.mp hprod).resolve_left
    (fun d => hbig.not_ge (Nat.le_of_dvd (by decide) d)))).resolve_left
      (fun d => hdiff.not_ge (Nat.le_of_dvd (by omega) d))
  obtain ⟨k, hk⟩ := hs
  have k3 : k = 3 := by
    have hlo : 2 < k := by
      by_contra! h
      have := Nat.mul_le_mul_left p h
      omega
    have hhi : k < 4 := by
      by_contra! h
      have := Nat.mul_le_mul_left p h
      omega
    omega
  rw [k3] at hk
  have := key_odd hxn
  have := key_odd hz
  have := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  omega

private lemma first_bound {n x : ℕ} (hx : 1 ≤ x) (hxn : x ≤ n) :
    quartic n x ≤ (4 * n ^ 2) ^ 2 + 1 := by
  have h := Nat.pow_le_pow_left (key_le hx hxn) 2
  have hf : quartic n 1 = (4 * n ^ 2) ^ 2 + 1 := by
    simp only [quartic, Nat.add_sub_cancel]
    ring
  have := key_identity (n := n) (x := 1) (by omega)
  have := key_identity hxn
  omega

private noncomputable def hits (n : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 n).filter fun x =>
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * n ^ 2 < p ∧ 2 * n ^ 2 < q ∧
      quartic n x = p * q

private lemma hit_info {n x : ℕ} (hx : x ∈ hits n) :
    1 ≤ x ∧ x ≤ n ∧ 2 * n ^ 2 < (quartic n x).minFac ∧
      (quartic n x).minFac ^ 2 ≤ quartic n x ∧ (quartic n x).minFac ≤ 4 * n ^ 2 := by
  classical
  obtain ⟨hi, p, q, hp, hq, hp', hq', he⟩ := mem_filter.mp hx
  obtain ⟨hl, hu⟩ := mem_Icc.mp hi
  have htwo := hp.two_le
  have htwo' := hq.two_le
  have hpos : 1 < quartic n x := by rw [he]; nlinarith
  have hnp : ¬ (quartic n x).Prime := by
    rw [he]
    exact Nat.not_prime_mul hp.one_lt.ne' hq.one_lt.ne'
  have hs := Nat.minFac_sq_le_self (by omega) hnp
  have hprime := Nat.minFac_prime hpos.ne'
  have hd := Nat.minFac_dvd (quartic n x)
  refine ⟨hl, hu, ?_, hs, ?_⟩
  · conv_rhs at hd => rw [he]
    rcases hprime.dvd_mul.mp hd with h | h
    · rwa [(Nat.prime_dvd_prime_iff_eq hprime hp).mp h]
    · rwa [(Nat.prime_dvd_prime_iff_eq hprime hq).mp h]
  · by_contra! ht
    have hlower := Nat.pow_le_pow_left (show 4 * n ^ 2 + 1 ≤ (quartic n x).minFac by omega) 2
    have hn : 0 < n := by omega
    nlinarith [first_bound hl hu, show 0 < n ^ 2 by positivity]

private lemma ordered_hits {n x z : ℕ} (hn : 60 < n) (hx : x ∈ hits n) (hz : z ∈ hits n)
    (he : (quartic n x).minFac = (quartic n z).minFac) : x ≤ z := by
  obtain ⟨xl, xu, xc, xs, _⟩ := hit_info hx
  obtain ⟨zl, zu, zc, zs, _⟩ := hit_info hz
  by_contra! h
  have hm : quartic n x ≠ 1 := by
    intro heq
    rw [heq] at xc
    norm_num at xc
    nlinarith
  exact no_collision hn (Nat.minFac_prime hm) xc zl h xu
    (he.symm ▸ Nat.minFac_dvd (quartic n z)) (Nat.minFac_dvd _) (he.symm ▸ zs) xs

/-- Distinct least factors in the lower interval. -/
def H1 : Prop := ∀ n : ℕ, 60 < n →
    3 * ((factors n) ∩ Ioc (2 * n ^ 2) (3 * n ^ 2)).card ≤ (survivors n).card

/-- Distinct least factors in the upper interval. -/
def H2 : Prop := ∀ n : ℕ, 60 < n →
    6 * ((factors n) ∩ Ioc (3 * n ^ 2) (4 * n ^ 2)).card ≤ (survivors n).card

theorem main : H1 → H2 → OMA.R_OeisA218656_conjecture_1_R1_H2_R1.H2 := by
  intro lower upper n hn
  classical
  change 2 * (hits n).card ≤ (survivors n).card
  let L := factors n ∩ Ioc (2 * n ^ 2) (3 * n ^ 2)
  let U := factors n ∩ Ioc (3 * n ^ 2) (4 * n ^ 2)
  have hcount : (hits n).card ≤ (L ∪ U).card := by
    apply card_le_card_of_injOn (fun x => (quartic n x).minFac)
    · intro x hx
      obtain ⟨hl, hu, hc, _, hb⟩ := hit_info hx
      have hf : (quartic n x).minFac ∈ factors n :=
        mem_image.mpr ⟨x, mem_Icc.mpr ⟨hl, hu⟩, rfl⟩
      apply mem_union.mpr
      rcases le_or_gt (quartic n x).minFac (3 * n ^ 2) with h | h
      · exact Or.inl (mem_inter.mpr ⟨hf, mem_Ioc.mpr ⟨hc, h⟩⟩)
      · exact Or.inr (mem_inter.mpr ⟨hf, mem_Ioc.mpr ⟨h, hb⟩⟩)
    · intro x hx z hz he
      exact le_antisymm (ordered_hits hn hx hz he) (ordered_hits hn hz hx he.symm)
  have hL : 3 * L.card ≤ (survivors n).card := lower n hn
  have hU : 6 * U.card ≤ (survivors n).card := upper n hn
  have := card_union_le L U
  omega

end OMA.R_OeisA218656_conjecture_1_R1_H2_R1_H2_R1
