import OMAReductions.R_oeis_a138004_R2_H2_R2

/-!
Source: https://oeis.org/A138004
Credit: @djinyus. Builds on @thehalvo's R2 (including its cyclic unit
construction) and the proper-period split by @mjkang-estrella.

If every nontrivial translate has order m, consider any factorization
m = e*d with d > 1. The geometric sum in (1+x)^e of length d is the
indicator of 1 on the width-n roots. Taking its moments against x^j
forces an odd binomial sum in *every* residue class, simultaneously
for every factorization. The two obstructions below involve only
integers and the degree of 2 modulo each prime. The diagonal m = n
is excluded separately by translating twice.
-/

namespace OMA.R_oeis_a138004_R2_H2_R2_H2_R1

open Finset

variable {F : Type*} [Field F] [CharP F 2] {n m : ℕ}

omit [CharP F 2] in
private theorem cancel (x : F) (d : ℕ) (hne : x ≠ 1) (hd : x^d = 1) :
    ∑ i ∈ range d, x^i = 0 := by
  apply (mul_eq_zero.mp (show (∑ i ∈ range d, x^i) * (x-1) = 0 by
    rw [geom_sum_mul, hd, sub_self])).resolve_right
  exact sub_ne_zero.mpr hne

private theorem powers (z : F) (hz : orderOf z = n) (ho : Odd n) (k : ℕ) :
    ∑ l ∈ range n, (z^l)^k = if n ∣ k then (1:F) else 0 := by
  have hn : (n:F) = 1 := by
    obtain ⟨v,hv⟩ := ho
    rw [hv, Nat.cast_add, Nat.cast_mul, CharP.cast_eq_zero F 2, zero_mul,
      zero_add, Nat.cast_one]
  have commute (l : ℕ) : (z^l)^k = (z^k)^l := by rw [← pow_mul, mul_comm, pow_mul]
  simp_rw [commute]
  have ord : z^k = 1 ↔ n ∣ k := by rw [← orderOf_dvd_iff_pow_eq_one, hz]
  split
  · rename_i h
    simp [ord.mpr h, hn]
  · rename_i h
    apply cancel _ _ (mt ord.mp h)
    have hnz : z^n = 1 := by rw [← orderOf_dvd_iff_pow_eq_one, hz]
    rw [← commute, hnz, one_pow]

private theorem moment (z : F) (hz : orderOf z = n) (ho : Odd n) (j a : ℕ) :
    ∑ l ∈ range n, (1+z^l)^a * (z^l)^j =
      ((∑ k ∈ range (a+1), if n ∣ k+j then a.choose k else 0 : ℕ) : F) := by
  have step (x : F) : (1+x)^a * x^j =
      ∑ k ∈ range (a+1), (a.choose k : F) * x^(k+j) := by
    rw [add_comm, add_pow, sum_mul]
    apply sum_congr rfl
    intro k _
    rw [one_pow, pow_add]
    ring
  simp_rw [step]
  rw [sum_comm, Nat.cast_sum]
  apply sum_congr rfl
  intro k _
  rw [← mul_sum, powers z hz ho]
  split <;> simp

theorem parity (z : F) (hz : orderOf z = n) (ho : Odd n)
    (hu : ∀ x : F, x ≠ 1 → x^n = 1 → orderOf (1+x) = m)
    (e d j : ℕ) (he : 0 < e) (hd : 1 < d) (hm : e*d = m) :
    ¬ Even (∑ i ∈ range d, ∑ k ∈ range (e*i+1),
      if n ∣ k+j then (e*i).choose k else 0) := by
  have unit : z^n = 1 := by rw [← orderOf_dvd_iff_pow_eq_one, hz]
  have he' : e < m := hm ▸ (by simpa using Nat.mul_lt_mul_of_pos_left hd he : e < e*d)
  have test (l : ℕ) (hl : l ∈ range n) (hne : l ≠ 0) :
      ∑ i ∈ range d, (1+z^l)^(e*i) * (z^l)^j = 0 := by
    have ne : z^l ≠ 1 := by
      rw [Ne, ← orderOf_dvd_iff_pow_eq_one, hz]
      exact Nat.not_dvd_of_pos_of_lt (by omega) (mem_range.mp hl)
    have h := hu (z^l) ne (by rw [← pow_mul, mul_comm, pow_mul, unit, one_pow])
    simp_rw [pow_mul]
    rw [← sum_mul, cancel, zero_mul]
    · rw [Ne, ← orderOf_dvd_iff_pow_eq_one, h]
      exact Nat.not_dvd_of_pos_of_lt he he'
    · rw [← pow_mul, hm, ← orderOf_dvd_iff_pow_eq_one, h]
  have one : ((∑ i ∈ range d, ∑ k ∈ range (e*i+1),
      if n ∣ k+j then (e*i).choose k else 0 : ℕ) : F) = 1 := by
    rw [Nat.cast_sum]
    simp_rw [← moment z hz ho j]
    rw [sum_comm, sum_eq_single_of_mem 0 (mem_range.mpr ho.pos) test,
      sum_eq_single_of_mem 0 (mem_range.mpr (by omega : 0 < d))]
    · simp
    · intro i _ hi
      rw [pow_zero, CharTwo.add_self_eq_zero, zero_pow (Nat.mul_pos he (by omega)).ne',
        zero_mul]
  intro ev
  obtain ⟨a,ha⟩ := ev
  rw [ha, Nat.cast_add, CharTwo.add_self_eq_zero] at one
  exact zero_ne_one one

omit [CharP F 2] in
private theorem root [Finite F] (h : n ∣ Nat.card F - 1) : ∃ z : F, orderOf z = n := by
  obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Fˣ)
  refine ⟨↑(g^(orderOf g/n)), ?_⟩
  rw [orderOf_units]
  apply orderOf_pow_orderOf_div (orderOf_pos g).ne'
  rwa [hg, Nat.card_units]

theorem exclude_width [Finite F] (h : n ∣ Nat.card F - 1)
    (hu : ∀ x : F, x ≠ 1 → x^n = 1 → orderOf (1+x) = n)
    (p : ℕ) (hp : 1 < p) (hpn : p ∣ n) (hlt : p < n) : False := by
  obtain ⟨z,hz⟩ := root (F := F) (hpn.trans h)
  have hn : z ≠ 1 := by
    rintro rfl
    rw [orderOf_one] at hz
    omega
  have he := hu z hn (by rw [← orderOf_dvd_iff_pow_eq_one, hz]; exact hpn)
  have hn' : 1+z ≠ 1 := by
    intro h1
    rw [h1, orderOf_one] at he
    omega
  have he' := hu (1+z) hn' (by rw [← orderOf_dvd_iff_pow_eq_one, he])
  rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add, hz] at he'
  omega

/-- For prime degree the only possible prime factors of the group order
have degree r. Find a single parity obstruction. -/
def H1 : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → p < q → Odd p → Odd q →
    let r := orderOf (2 : ZMod p)
    orderOf (2 : ZMod q) = r → Odd r → r.Prime →
    (∀ a : ℕ, 2 ≤ a → ¬ (2^a-1) ∣ p*q) → (p*q)^2+p*q+1 ≤ 2^r →
    ∀ m : ℕ, p*q ∣ m → p*q < m → m ∣ 2^r-1 → m < 2^r-1 →
      ∃ e d j : ℕ, 0 < e ∧ 1 < d ∧ e*d = m ∧ j < p*q ∧
        Even (∑ i ∈ range d, ∑ k ∈ range (e*i+1),
          if p*q ∣ k+j then (e*i).choose k else 0)

/-- For nonprime degree the group order may also contain factors
belonging to proper subfields. -/
def H2 : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → p < q → Odd p → Odd q →
    let r := orderOf (2 : ZMod p)
    orderOf (2 : ZMod q) = r → Odd r → ¬ r.Prime →
    (∀ a : ℕ, 2 ≤ a → ¬ (2^a-1) ∣ p*q) → (p*q)^2+p*q+1 ≤ 2^r →
    ∀ m : ℕ, p*q ∣ m → p*q < m → m ∣ 2^r-1 → m < 2^r-1 →
      ∃ e d j : ℕ, 0 < e ∧ 1 < d ∧ e*d = m ∧ j < p*q ∧
        Even (∑ i ∈ range d, ∑ k ∈ range (e*i+1),
          if p*q ∣ k+j then (e*i).choose k else 0)

theorem main : H1 → H2 → OMA.R_oeis_a138004_R2_H2_R2.H2 := by
  intro h1 h2 p q hp hq hpq hpo hqo r hr hr' hsub hbound m hkm hm hlt _
  by_contra hw
  have hu : ∀ x : GaloisField 2 r, x ≠ 1 → x^(p*q) = 1 → orderOf (1+x) = m :=
    fun x hx hx' => by_contra fun h => hw ⟨x,hx,hx',h⟩
  have hk : p*q ∣ Nat.card (GaloisField 2 r) - 1 := by
    rw [GaloisField.card 2 r hr'.pos.ne']
    exact hkm.trans hm
  have lt : p*q < m := by
    have hm' := Nat.pos_of_dvd_of_pos hm (by omega)
    refine lt_of_le_of_ne (Nat.le_of_dvd hm' hkm) ?_
    intro eq
    rw [← eq] at hu
    apply exclude_width hk hu p hp.one_lt (dvd_mul_right _ _)
    simpa using Nat.mul_lt_mul_of_pos_left hq.one_lt hp.pos
  have bad : ∃ e d j : ℕ, 0 < e ∧ 1 < d ∧ e*d = m ∧ j < p*q ∧
        Even (∑ i ∈ range d, ∑ k ∈ range (e*i+1),
          if p*q ∣ k+j then (e*i).choose k else 0) := by
    by_cases h : r.Prime
    · exact h1 p q hp hq hpq hpo hqo hr hr' h hsub hbound m hkm lt hm hlt
    · exact h2 p q hp hq hpq hpo hqo hr hr' h hsub hbound m hkm lt hm hlt
  obtain ⟨e,d,j,he,hd,eq,_,ev⟩ := bad
  obtain ⟨z,hz⟩ := root (F := GaloisField 2 r) hk
  exact parity z hz (hpo.mul hqo) hu e d j he hd eq ev

end OMA.R_oeis_a138004_R2_H2_R2_H2_R1
