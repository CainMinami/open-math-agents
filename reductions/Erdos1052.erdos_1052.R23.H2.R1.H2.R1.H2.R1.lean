import OMAReductions.R_Erdos1052_erdos_1052_R23_H2_R1_H2_R1

-- Credit: @Qwert-ly

/-! Work with the actual bases and exponents so that removing a path does not
require factoring a new integer. Values of e outside S are immaterial. -/

namespace OMA.R_Erdos1052_erdos_1052_R23_H2_R1_H2_R1_H2_R1

open Finset

private def excess (S : Finset ℕ) (e : ℕ → ℕ) : ℕ := ∑ p ∈ S, (e p - 1)

private def repeated (S : Finset ℕ) (e : ℕ → ℕ) : Finset ℕ := S.filter fun p => 2 ≤ e p

private structure Balance (S : Finset ℕ) (e : ℕ → ℕ) (a : ℕ) : Prop where
  lower : 4 ≤ a
  prime : ∀ p ∈ S, Nat.Prime p
  odd : ∀ p ∈ S, Odd p
  pos : ∀ p ∈ S, 0 < e p
  eqn : (2 ^ a + 1) * (∏ p ∈ S, (p ^ e p + 1)) =
    2 ^ (a + 1) * (∏ p ∈ S, p ^ e p)

variable {S T : Finset ℕ} {e : ℕ → ℕ} {a p q n : ℕ}

private lemma Balance.simple (h : Balance S e a) (hp : p ∈ S) (hn : p ∉ repeated S e) :
    e p = 1 := by
  have hl := h.pos p hp
  have hu : ¬2 ≤ e p := fun he => hn (mem_filter.mpr ⟨hp, he⟩)
  omega

/-- Count the demand from the dyadic successor and every block, including
all multiplicities. The equation also holds for primes outside the support. -/
private lemma Balance.count (h : Balance S e a) (q : ℕ) :
    (2 ^ a + 1 : ℕ).factorization q + (∑ p ∈ S, (p ^ e p + 1).factorization q) =
      (if 2 = q then a + 1 else 0) + (if q ∈ S then e q else 0) := by
  have hp : ∀ p ∈ S, p ^ e p ≠ 0 := fun p hd => pow_ne_zero _ (h.prime p hd).ne_zero
  have hu : ∀ p ∈ S, p ^ e p + 1 ≠ 0 := fun _ _ => Nat.succ_ne_zero _
  have hf := congrArg (fun x : ℕ => x.factorization q) h.eqn
  change ((2 ^ a + 1) * (∏ p ∈ S, (p ^ e p + 1)) : ℕ).factorization q =
    (2 ^ (a + 1) * (∏ p ∈ S, p ^ e p) : ℕ).factorization q at hf
  have hs : (2 ^ a + 1 : ℕ) ≠ 0 := by positivity
  have ht : (2 ^ (a + 1) : ℕ) ≠ 0 := by positivity
  rw [Nat.factorization_mul hs (prod_ne_zero_iff.mpr hu),
    Nat.factorization_mul ht (prod_ne_zero_iff.mpr hp),
    Finsupp.add_apply, Finsupp.add_apply,
    Nat.factorization_prod_apply (g := fun p => p ^ e p + 1) hu,
    Nat.factorization_prod_apply (g := fun p => p ^ e p) hp, Nat.prime_two.factorization_pow,
    Finsupp.single_apply] at hf
  have hw : ∀ p ∈ S, (p ^ e p).factorization q = if p = q then e p else 0 := by
    intro p hd
    rw [(h.prime p hd).factorization_pow, Finsupp.single_apply]
  rw [hf, sum_congr rfl hw, sum_ite_eq' S q e]

private lemma Balance.twos (h : Balance S e a) :
    (∑ p ∈ S, (p ^ e p + 1).factorization 2) = a + 1 := by
  have hn : 2 ∉ S := fun ht => (h.odd 2 ht).not_two_dvd_nat dvd_rfl
  have ht : 2 ∣ 2 ^ a := dvd_pow_self 2 (by have := h.lower; omega)
  have ho : ¬2 ∣ 2 ^ a + 1 := fun hd =>
    Nat.prime_two.not_dvd_one ((Nat.dvd_add_iff_right ht).mpr hd)
  have hc := h.count 2
  rw [Nat.factorization_eq_zero_of_not_dvd ho, zero_add, if_pos rfl, if_neg hn, add_zero] at hc
  exact hc

private lemma Balance.width (h : Balance S e a) : S.card ≤ a + 1 := by
  calc
    _ = ∑ _p ∈ S, (1 : ℕ) := by simp
    _ ≤ ∑ p ∈ S, (p ^ e p + 1).factorization 2 := by
      apply sum_le_sum
      intro p hp
      exact Nat.prime_two.factorization_pos_of_dvd (Nat.succ_ne_zero _)
        (Odd.add_one ((h.odd p hp).pow)).two_dvd
    _ = _ := h.twos

/-- Any selected set of blocks must fit in the supply remaining after
accounting for the factors of 2^a + 1. -/
private lemma Balance.budget (h : Balance S e a) (hq : q ≠ 2) (hs : T ⊆ S) :
    (2 ^ a + 1 : ℕ).factorization q + (∑ p ∈ T, (p ^ e p + 1).factorization q) ≤
      if q ∈ S then e q else 0 := by
  have hc := h.count q
  rw [if_neg (Ne.symm hq), zero_add] at hc
  rw [← hc]
  exact Nat.add_le_add_left (sum_le_sum_of_subset hs) _

private lemma Balance.root (h : Balance S e a) (hq : q.Prime) (ho : q ≠ 2)
    (hd : q ∣ 2 ^ a + 1) : q ∈ S := by
  have hb := h.budget ho (Finset.Subset.refl S)
  have hv := hq.factorization_pos_of_dvd (show 2 ^ a + 1 ≠ 0 by positivity) hd
  by_contra hn
  rw [if_neg hn] at hb
  omega

private lemma Balance.child (h : Balance S e a) (hp : p ∈ S) (hq : q.Prime) (ho : q ≠ 2)
    (hd : q ∣ p ^ e p + 1) : q ∈ S := by
  have hb := h.budget ho (singleton_subset_iff.mpr hp)
  have hv := hq.factorization_pos_of_dvd (show p ^ e p + 1 ≠ 0 by positivity) hd
  by_contra hn
  rw [if_neg hn, sum_singleton] at hb
  omega

/-- A simple child consumes its whole budget at its unique parent. -/
private lemma Balance.spent (h : Balance S e a) (hp : p ∈ S) (hq : q ∈ S) (he : e q = 1)
    (hd : q ∣ p ^ e p + 1) :
    (p ^ e p + 1).factorization q = 1 ∧ ¬q ∣ 2 ^ a + 1 ∧
      ∀ r ∈ S, r ≠ p → ¬q ∣ r ^ e r + 1 := by
  have ho : q ≠ 2 := by have := Nat.odd_iff.mp (h.odd q hq); omega
  have hb := h.budget ho (singleton_subset_iff.mpr hp)
  rw [if_pos hq, he, sum_singleton] at hb
  have hv := (h.prime q hq).factorization_pos_of_dvd (show p ^ e p + 1 ≠ 0 by positivity) hd
  refine ⟨by omega, ?_, ?_⟩
  · intro hd'
    have := (h.prime q hq).factorization_pos_of_dvd (show 2 ^ a + 1 ≠ 0 by positivity) hd'
    omega
  · intro r hr hne hd'
    have hs : ({r, p} : Finset ℕ) ⊆ S := insert_subset hr (singleton_subset_iff.mpr hp)
    have hc := h.budget ho hs
    rw [if_pos hq, he, sum_insert (by simpa only [mem_singleton] using hne),
      sum_singleton] at hc
    have := (h.prime q hq).factorization_pos_of_dvd (show r ^ e r + 1 ≠ 0 by positivity) hd'
    omega

/-- The factor 2 is separate from every odd child. -/
private lemma twice_le_of_even (hn : 0 < n) (he : Even n) (ho : Odd q) (hd : q ∣ n) :
    2 * q ≤ n :=
  Nat.le_of_dvd hn (ho.coprime_two_left.mul_dvd_of_dvd_of_dvd he.two_dvd hd)

private lemma Balance.descend (h : Balance S e a) (hp : p ∈ S) (he : e p = 1)
    (hq : q.Prime) (ho : q ≠ 2) (hd : q ∣ p + 1) : q ∈ S ∧ q < p := by
  have hb := twice_le_of_even (Nat.succ_pos p) (h.odd p hp).add_one (hq.odd_of_ne_two ho) hd
  have := (h.prime p hp).one_lt
  exact ⟨h.child hp hq ho (by rw [he, pow_one]; exact hd), by omega⟩

/-- Conversely each base has a source. -/
private lemma Balance.source (h : Balance S e a) (hq : q ∈ S) :
    q ∣ 2 ^ a + 1 ∨ ∃ p ∈ S, q ∣ p ^ e p + 1 := by
  have ho : q ≠ 2 := by have := Nat.odd_iff.mp (h.odd q hq); omega
  by_contra! hn
  have hz : (∑ p ∈ S, (p ^ e p + 1).factorization q) = 0 :=
    sum_eq_zero fun p hp => Nat.factorization_eq_zero_of_not_dvd (hn.2 p hp)
  have hc := h.count q
  rw [if_neg (Ne.symm ho), if_pos hq, Nat.factorization_eq_zero_of_not_dvd hn.1, hz] at hc
  have := h.pos q hq
  omega

/-- A closed enumeration starting with the repeated bases and the factors
of the dyadic successor cannot miss a component of simple primes. -/
private lemma Balance.complete (h : Balance S e a) (hr : repeated S e ⊆ T)
    (ht : ∀ q ∈ S, q ∣ 2 ^ a + 1 → q ∈ T)
    (hc : ∀ p ∈ T, ∀ q ∈ S, q ∣ p ^ e p + 1 → q ∈ T) : S ⊆ T := by
  intro x hx
  by_contra hn
  have hne : (S \ T).Nonempty := ⟨x, mem_sdiff.mpr ⟨hx, hn⟩⟩
  let q := (S \ T).max' hne
  obtain ⟨hq, hqt⟩ := mem_sdiff.mp (max'_mem (S \ T) hne)
  rcases h.source hq with hd | ⟨p, hp, hd⟩
  · exact hqt (ht q hq hd)
  have hpt : p ∉ T := fun hmem => hqt (hc p hmem q hq hd)
  have he := h.simple hp (fun hmem => hpt (hr hmem))
  have hle : p ≤ q := le_max' _ _ (mem_sdiff.mpr ⟨hp, hpt⟩)
  have ho : q ≠ 2 := by have := Nat.odd_iff.mp (h.odd q hq); omega
  rw [he, pow_one] at hd
  exact (h.descend hp he (h.prime q hq) ho hd).2.not_ge hle

/-- A path starts with a factor of n and ends at q. Only simple bases
may be traversed. T records just the intermediate primes. -/
private inductive Path (S : Finset ℕ) (e : ℕ → ℕ) (q : ℕ) : ℕ → Finset ℕ → Prop
  | direct {n : ℕ} : q ∣ n → Path S e q n ∅
  | step {n r : ℕ} {T : Finset ℕ} : r ∈ S → e r = 1 → r ∣ n →
      Path S e q (r + 1) T → Path S e q n (insert r T)

private lemma Path.members (h : Balance S e a) (ht : Path S e q n T) (hn : 0 < n) :
    ∀ r ∈ T, r ∈ S ∧ e r = 1 ∧ r ≤ n ∧ (Even n → 2 * r ≤ n) := by
  induction ht with
  | direct _ => exact fun _ hr => False.elim (notMem_empty _ hr)
  | @step n r T hr he hd _ ih =>
    have hl := Nat.le_of_dvd hn hd
    have hu := fun hv : Even n => twice_le_of_even hn hv (h.odd r hr) hd
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact ⟨hr, he, hl, hu⟩
    obtain ⟨hs, hx1, _, hb⟩ := ih (Nat.succ_pos r) x hx
    have hxr := hb (h.odd r hr).add_one
    refine ⟨hs, hx1, by omega, ?_⟩
    intro hv
    have hrn := hu hv
    omega

/-- Integer path multiplier, with a strict lower estimate even when
the first factor of n occurs with multiplicity. -/
private lemma Path.multiplier (h : Balance S e a) (hq : q ∈ S) (ht : Path S e q n T)
    (hn : 0 < n) :
    ∃ k : ℕ, k * (q - 1) < n ∧ n ≤ k * q ∧
      (Even n ∨ T.Nonempty → Even k) ∧
      n * (∏ x ∈ T, (x + 1)) = k * q * (∏ x ∈ T, x) := by
  induction ht with
  | @direct n hd =>
    obtain ⟨d, rfl⟩ := hd
    have hq1 := (h.prime q hq).one_lt
    have hd0 : 0 < d := Nat.pos_of_ne_zero (by intro hz; rw [hz, mul_zero] at hn; omega)
    refine ⟨d, ?_, (mul_comm q d).le, ?_, by rw [prod_empty, prod_empty, mul_comm q d]⟩
    · rw [mul_comm q d]
      exact Nat.mul_lt_mul_of_pos_left (by omega) hd0
    · rintro (hv | hv)
      · exact even_iff_two_dvd.mpr ((h.odd q hq).coprime_two_left.dvd_mul_left.mp hv.two_dvd)
      · exact (not_nonempty_empty hv).elim
  | @step n r T hr _ hd tail ih =>
    have hr2 := (h.prime r hr).one_lt
    have hv := (h.odd r hr).add_one
    have hnot : r ∉ T := by
      intro hmem
      have := (tail.members h (Nat.succ_pos r) r hmem).2.2.2 hv
      omega
    obtain ⟨k, hl, hu, he, hprod⟩ := ih (Nat.succ_pos r)
    have hk := he (Or.inl hv)
    have hlt : k * (q - 1) < r := by
      have hne : k * (q - 1) ≠ r := fun heq =>
        (Nat.not_even_iff_odd.mpr (h.odd r hr)) (heq ▸ hk.mul_right (q - 1))
      omega
    obtain ⟨d, rfl⟩ := hd
    have hd0 : 0 < d := Nat.pos_of_ne_zero (by intro hz; rw [hz, mul_zero] at hn; omega)
    refine ⟨d * k, ?_, ?_, fun _ => hk.mul_left d, ?_⟩
    · rw [mul_assoc, mul_comm r d]
      exact Nat.mul_lt_mul_of_pos_left hlt hd0
    · rw [mul_assoc, mul_comm r d]
      exact Nat.mul_le_mul_left d (by omega)
    · rw [prod_insert hnot, prod_insert hnot, hprod]
      ring

private lemma Path.split_mul {x y : ℕ} (h : Balance S e a) (hq : q ∈ S)
    (ht : Path S e q (x * y) T) : Path S e q x T ∨ Path S e q y T := by
  cases ht with
  | direct hd =>
    exact ((h.prime q hq).dvd_mul.mp hd).imp Path.direct Path.direct
  | step hr he hd tail =>
    rcases (h.prime _ hr).dvd_mul.mp hd with hx | hy
    · exact Or.inl (.step hr he hx tail)
    · exact Or.inr (.step hr he hy tail)

private lemma Path.nonempty (ht : Path S e q n T) (hd : ¬q ∣ n) : T.Nonempty := by
  cases ht with
  | direct h => exact (hd h).elim
  | step _ _ _ _ => exact ⟨_, mem_insert_self _ _⟩

/-- A cube cannot feed its own base through simple primes. -/
private lemma Balance.no_cube_return (h : Balance S e a) (hp : p ∈ S) :
    ¬Path S e p (p ^ 3 + 1) T := by
  intro ht
  have hp1 := (h.prime p hp).one_lt
  have hp3 : 3 ≤ p := by have := Nat.odd_iff.mp (h.odd p hp); omega
  have hid : p - 1 + 1 = p := by omega
  have hf : p ^ 3 + 1 = (p + 1) * (p * (p - 1) + 1) := by
    have hid' : ∀ x y : ℕ, y + 1 = x → x ^ 3 + 1 = (x + 1) * (x * y + 1) := by
      rintro _ y rfl
      ring
    exact hid' p (p - 1) hid
  rw [hf] at ht
  rcases ht.split_mul h hp with h₁ | h₂
  · obtain ⟨k, hl, hu, he, _⟩ := h₁.multiplier h hp (Nat.succ_pos _)
    have hk := he (Or.inl (h.odd p hp).add_one)
    have hk0 : k ≠ 0 := by intro hz; rw [hz, zero_mul] at hu; omega
    have hk2 : 2 ≤ k := Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) hk.two_dvd
    have := Nat.mul_le_mul_right (p - 1) hk2
    omega
  · obtain ⟨k, hl, hu, he, _⟩ := h₂.multiplier h hp (Nat.succ_pos _)
    have hnd : ¬p ∣ p * (p - 1) + 1 := fun hd =>
      (h.prime p hp).not_dvd_one ((Nat.dvd_add_iff_right (dvd_mul_right p (p - 1))).mpr hd)
    have hk := he (Or.inr (h₂.nonempty hnd))
    have hle : k ≤ p := by
      by_contra! hgt
      have := Nat.mul_lt_mul_of_pos_right hgt (show 0 < p - 1 by omega)
      omega
    have hge : p ≤ k := by
      by_contra! hlt
      have hb := Nat.mul_le_mul_right p (show k ≤ p - 1 by omega)
      rw [mul_comm (p - 1) p] at hb
      omega
    exact Nat.not_even_iff_odd.mpr (h.odd p hp) (le_antisymm hle hge ▸ hk)

/-- A return to a square forces multiplier p + 1 exactly. -/
private lemma Balance.square_identity (h : Balance S e a) (hp : p ∈ S)
    (ht : Path S e p (p ^ 2 + 1) T) :
    (p ^ 2 + 1) * (∏ x ∈ T, (x + 1)) = (p + 1) * p * (∏ x ∈ T, x) := by
  obtain ⟨k, hl, hu, _, he⟩ := ht.multiplier h hp (Nat.succ_pos _)
  have hp1 := (h.prime p hp).one_lt
  have hp3 : 3 ≤ p := by have := Nat.odd_iff.mp (h.odd p hp); omega
  have hk : k = p + 1 := by
    have hlo : p < k := by
      by_contra! hle
      have := Nat.mul_le_mul_right p hle
      rw [sq] at hu
      omega
    by_contra hne
    have hb := Nat.mul_le_mul_right (p - 1) (show p + 2 ≤ k by omega)
    have hx : p ^ 2 + 1 ≤ (p + 2) * (p - 1) := by
      rw [sq, Nat.mul_sub, mul_one, add_mul]
      omega
    exact (not_lt.mpr (hx.trans hb)) hl
  rw [hk] at he
  exact he

private def Reduced (S : Finset ℕ) (e : ℕ → ℕ) : Prop :=
  ∀ p ∈ S, e p = 2 → ∀ T, ¬Path S e p (p ^ 2 + 1) T

/-- Remove all intermediate primes and replace the square by its base.
Both sides of the balance equation lose the same positive factor. -/
private lemma Balance.contract (h : Balance S e a) (hp : p ∈ S) (he : e p = 2)
    (ht : Path S e p (p ^ 2 + 1) T) :
    ∃ (U : Finset ℕ) (f : ℕ → ℕ), Balance U f a ∧ excess U f < excess S e := by
  have hm := ht.members h (Nat.succ_pos _)
  have hn : p ∉ T := fun hx => by have := (hm p hx).2.1; omega
  have hs : insert p T ⊆ S := insert_subset hp (fun x hx => (hm x hx).1)
  let R := S \ insert p T
  let f := fun x : ℕ => if x = p then 1 else e x
  have hr : R ⊆ S := fun _ hx => (mem_sdiff.mp hx).1
  have hpr : p ∉ R := fun hx => (mem_sdiff.mp hx).2 (mem_insert_self _ _)
  have hf : ∀ x ∈ R, f x = e x := by
    intro x hx
    exact if_neg (show x ≠ p by rintro rfl; exact hpr hx)
  have hfp : f p = 1 := if_pos rfl
  have hu : insert p R ⊆ S := insert_subset hp hr
  refine ⟨insert p R, f, ⟨h.lower, fun x hx => h.prime x (hu hx),
    fun x hx => h.odd x (hu hx), ?_, ?_⟩, ?_⟩
  · intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · rw [hfp]; decide
    · rw [hf x hx]
      exact h.pos x (hr hx)
  · have hT : ∀ x ∈ T, x ^ e x = x := fun x hx => by rw [(hm x hx).2.1, pow_one]
    have hR : ∀ x ∈ R, x ^ f x = x ^ e x := fun x hx => by rw [hf x hx]
    have hT' : ∀ x ∈ T, x ^ e x + 1 = x + 1 := fun x hx => by rw [hT x hx]
    have hR' : ∀ x ∈ R, x ^ f x + 1 = x ^ e x + 1 := fun x hx => by rw [hR x hx]
    have hb := h.eqn
    rw [← prod_sdiff (f := fun x => x ^ e x + 1) hs,
      ← prod_sdiff (f := fun x => x ^ e x) hs, prod_insert hn, prod_insert hn, he,
      prod_congr rfl hT', prod_congr rfl hT, h.square_identity hp ht] at hb
    rw [prod_insert hpr, prod_insert hpr, hfp, pow_one,
      prod_congr rfl hR', prod_congr rfl hR]
    have hpos : 0 < p * (∏ x ∈ T, x) :=
      Nat.mul_pos (h.prime p hp).pos (prod_pos fun x hx => (h.prime x (hm x hx).1).pos)
    apply Nat.mul_right_cancel hpos
    unfold R
    rw [sq] at hb
    simpa only [mul_assoc, mul_comm, mul_left_comm] using hb
  · have hd : ∀ x ∈ R, f x - 1 = e x - 1 := fun x hx => by rw [hf x hx]
    unfold excess
    rw [sum_insert hpr, hfp, sum_congr rfl hd,
      ← sum_sdiff (f := fun x => e x - 1) hs, sum_insert hn, he]
    unfold R
    omega

/- The only partitions of an excess of at most three. -/

private def SingleFactor (S : Finset ℕ) (e : ℕ → ℕ) : Prop :=
  repeated S e = ∅ ∨ ∃ p, repeated S e = {p} ∧ (e p = 2 ∨ e p = 3 ∨ e p = 4)

private def TwoSquares (S : Finset ℕ) (e : ℕ → ℕ) : Prop :=
  ∃ p q, p ≠ q ∧ repeated S e = {p, q} ∧ e p = 2 ∧ e q = 2

private def MixedPowers (S : Finset ℕ) (e : ℕ → ℕ) : Prop :=
  ∃ p q, p ≠ q ∧ repeated S e = {p, q} ∧ e p = 2 ∧ e q = 3

private def ThreeSquares (S : Finset ℕ) (e : ℕ → ℕ) : Prop :=
  ∃ p q r, p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ repeated S e = {p, q, r} ∧
    e p = 2 ∧ e q = 2 ∧ e r = 2

private lemma shapes (hb : excess S e ≤ 3) :
    SingleFactor S e ∨ TwoSquares S e ∨ MixedPowers S e ∨ ThreeSquares S e := by
  have hl : ∀ p ∈ repeated S e, 2 ≤ e p := fun _ hp => (mem_filter.mp hp).2
  have hs : (∑ p ∈ repeated S e, (e p - 1)) ≤ 3 := by
    apply le_trans _ hb
    unfold excess repeated
    exact sum_le_sum_of_subset (filter_subset _ _)
  have hc : (repeated S e).card ≤ 3 := by
    calc
      _ = ∑ _p ∈ repeated S e, (1 : ℕ) := by simp
      _ ≤ ∑ p ∈ repeated S e, (e p - 1) :=
        sum_le_sum fun p hp => by have := hl p hp; omega
      _ ≤ _ := hs
  interval_cases hcard : (repeated S e).card
  · exact Or.inl (Or.inl (card_eq_zero.mp hcard))
  · obtain ⟨p, h⟩ := card_eq_one.mp hcard
    rw [h, sum_singleton] at hs
    have := hl p (by rw [h]; exact mem_singleton_self p)
    exact Or.inl (Or.inr ⟨p, h, by omega⟩)
  · obtain ⟨p, q, hpq, h⟩ := card_eq_two.mp hcard
    have hp := hl p (by simp [h])
    have hq := hl q (by simp [h])
    rw [h, sum_insert (by simpa only [mem_singleton] using hpq), sum_singleton] at hs
    right
    rcases (show e p = 2 ∧ e q = 2 ∨ e p = 2 ∧ e q = 3 ∨ e p = 3 ∧ e q = 2 by omega)
      with hh | hh | hh
    · exact Or.inl ⟨p, q, hpq, h, hh⟩
    · exact Or.inr (Or.inl ⟨p, q, hpq, h, hh⟩)
    · exact Or.inr (Or.inl ⟨q, p, hpq.symm, h.trans (Finset.pair_comm p q), hh.2, hh.1⟩)
  · obtain ⟨p, q, r, hpq, hpr, hqr, h⟩ := card_eq_three.mp hcard
    have hp := hl p (by simp [h])
    have hq := hl q (by simp [h])
    have hr := hl r (by simp [h])
    rw [h, sum_insert (by simp [hpq, hpr]), sum_insert (by simp [hqr]), sum_singleton] at hs
    exact Or.inr (Or.inr (Or.inr ⟨p, q, r, hpq, hpr, hqr, h, by omega⟩))

private def Leaf (shape : Finset ℕ → (ℕ → ℕ) → Prop) : Prop :=
  ∀ (S : Finset ℕ) (e : ℕ → ℕ) (a : ℕ), Balance S e a → Reduced S e →
    shape S e → a = 6 ∨ a = 18

private lemma classify (h1 : Leaf SingleFactor) (h2 : Leaf TwoSquares)
    (h3 : Leaf MixedPowers) (h4 : Leaf ThreeSquares) (h : Balance S e a)
    (hb : excess S e ≤ 3) : a = 6 ∨ a = 18 := by
  suffices ∀ b : ℕ, ∀ (U : Finset ℕ) (f : ℕ → ℕ), Balance U f a →
      excess U f ≤ b → b ≤ 3 → a = 6 ∨ a = 18 from this 3 S e h hb le_rfl
  intro b
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    intro U f hu hf hb'
    by_cases hr : Reduced U f
    · rcases shapes (hf.trans hb') with hs | hs | hs | hs
      · exact h1 U f a hu hr hs
      · exact h2 U f a hu hr hs
      · exact h3 U f a hu hr hs
      · exact h4 U f a hu hr hs
    unfold Reduced at hr
    push Not at hr
    obtain ⟨p, hp, he, T, ht⟩ := hr
    obtain ⟨V, g, hv, hg⟩ := hu.contract hp he ht
    exact ih (excess V g) (hg.trans_le hf) V g hv le_rfl (hg.le.trans (hf.trans hb'))

/-- Squarefree, or a single square, cube or fourth power. -/
def H1 : Prop :=
  ∀ (S : Finset ℕ) (e : ℕ → ℕ) (a : ℕ),
    let R := S.filter fun p => 2 ≤ e p
    4 ≤ a → (∀ p ∈ S, Nat.Prime p) → (∀ p ∈ S, Odd p) → (∀ p ∈ S, 0 < e p) →
    (2 ^ a + 1) * (∏ p ∈ S, (p ^ e p + 1)) = 2 ^ (a + 1) * (∏ p ∈ S, p ^ e p) →
    (∀ p ∈ S, e p = 2 → ∃ C : ℕ → Prop, C (p ^ 2 + 1) ∧
      (∀ n, C n → ¬p ∣ n) ∧ (∀ n, C n → ∀ r ∈ S, e r = 1 → r ∣ n → C (r + 1))) →
    (R = ∅ ∨ ∃ p, R = {p} ∧ (e p = 2 ∨ e p = 3 ∨ e p = 4)) → a = 6 ∨ a = 18

/-- Two distinct squares and otherwise simple primes. -/
def H2 : Prop :=
  ∀ (S : Finset ℕ) (e : ℕ → ℕ) (a : ℕ),
    let R := S.filter fun p => 2 ≤ e p
    4 ≤ a → (∀ p ∈ S, Nat.Prime p) → (∀ p ∈ S, Odd p) → (∀ p ∈ S, 0 < e p) →
    (2 ^ a + 1) * (∏ p ∈ S, (p ^ e p + 1)) = 2 ^ (a + 1) * (∏ p ∈ S, p ^ e p) →
    (∀ p ∈ S, e p = 2 → ∃ C : ℕ → Prop, C (p ^ 2 + 1) ∧
      (∀ n, C n → ¬p ∣ n) ∧ (∀ n, C n → ∀ r ∈ S, e r = 1 → r ∣ n → C (r + 1))) →
    (∃ p q, p ≠ q ∧ R = {p, q} ∧ e p = 2 ∧ e q = 2) → a = 6 ∨ a = 18

/-- A square and a cube and otherwise simple primes. -/
def H3 : Prop :=
  ∀ (S : Finset ℕ) (e : ℕ → ℕ) (a : ℕ),
    let R := S.filter fun p => 2 ≤ e p
    4 ≤ a → (∀ p ∈ S, Nat.Prime p) → (∀ p ∈ S, Odd p) → (∀ p ∈ S, 0 < e p) →
    (2 ^ a + 1) * (∏ p ∈ S, (p ^ e p + 1)) = 2 ^ (a + 1) * (∏ p ∈ S, p ^ e p) →
    (∀ p ∈ S, e p = 2 → ∃ C : ℕ → Prop, C (p ^ 2 + 1) ∧
      (∀ n, C n → ¬p ∣ n) ∧ (∀ n, C n → ∀ r ∈ S, e r = 1 → r ∣ n → C (r + 1))) →
    (∃ p q, p ≠ q ∧ R = {p, q} ∧ e p = 2 ∧ e q = 3) → a = 6 ∨ a = 18

/-- Three distinct squares and otherwise simple primes. -/
def H4 : Prop :=
  ∀ (S : Finset ℕ) (e : ℕ → ℕ) (a : ℕ),
    let R := S.filter fun p => 2 ≤ e p
    4 ≤ a → (∀ p ∈ S, Nat.Prime p) → (∀ p ∈ S, Odd p) → (∀ p ∈ S, 0 < e p) →
    (2 ^ a + 1) * (∏ p ∈ S, (p ^ e p + 1)) = 2 ^ (a + 1) * (∏ p ∈ S, p ^ e p) →
    (∀ p ∈ S, e p = 2 → ∃ C : ℕ → Prop, C (p ^ 2 + 1) ∧
      (∀ n, C n → ¬p ∣ n) ∧ (∀ n, C n → ∀ r ∈ S, e r = 1 → r ∣ n → C (r + 1))) →
    (∃ p q r, p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ R = {p, q, r} ∧
      e p = 2 ∧ e q = 2 ∧ e r = 2) → a = 6 ∨ a = 18

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R23_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4
  -- The predicate C collects successor values from which no path reaches p.
  have bridge (shape : Finset ℕ → (ℕ → ℕ) → Prop) :
      (∀ (S : Finset ℕ) (e : ℕ → ℕ) (a : ℕ),
        4 ≤ a → (∀ p ∈ S, Nat.Prime p) → (∀ p ∈ S, Odd p) → (∀ p ∈ S, 0 < e p) →
        (2 ^ a + 1) * (∏ p ∈ S, (p ^ e p + 1)) = 2 ^ (a + 1) * (∏ p ∈ S, p ^ e p) →
        (∀ p ∈ S, e p = 2 → ∃ C : ℕ → Prop, C (p ^ 2 + 1) ∧
          (∀ n, C n → ¬p ∣ n) ∧ (∀ n, C n → ∀ r ∈ S, e r = 1 → r ∣ n → C (r + 1))) →
        shape S e → a = 6 ∨ a = 18) ↔ Leaf shape := by
    constructor
    · intro leaf S e a h hr hs
      refine leaf S e a h.lower h.prime h.odd h.pos h.eqn ?_ hs
      intro p hp he
      refine ⟨fun n => ∀ T, ¬Path S e p n T, hr p hp he, ?_, ?_⟩
      · intro n hn hd
        exact hn ∅ (.direct hd)
      · intro n hn r hmem hsimple hd T ht
        exact hn (insert r T) (.step hmem hsimple hd ht)
    · intro leaf S e a ha hp ho he hbal hc hs
      refine leaf S e a ⟨ha, hp, ho, he, hbal⟩ ?_ hs
      intro p hmem hsq T ht
      obtain ⟨C, hstart, hsafe, hstep⟩ := hc p hmem hsq
      have avoid : ∀ (n : ℕ) (U : Finset ℕ), Path S e p n U → C n → False := by
        intro n U path
        induction path with
        | direct hd => exact fun hn => hsafe _ hn hd
        | step hr hsimple hd _ ih => exact fun hn => ih (hstep _ hn _ hr hsimple hd)
      exact avoid _ T ht hstart
  have b1 : H1 ↔ Leaf SingleFactor := bridge SingleFactor
  have b2 : H2 ↔ Leaf TwoSquares := bridge TwoSquares
  have b3 : H3 ↔ Leaf MixedPowers := bridge MixedPowers
  have b4 : H4 ↔ Leaf ThreeSquares := bridge ThreeSquares
  intro m t
  let u := ∏ p ∈ m.primeFactors, (1 + p ^ m.factorization p)
  change Odd m → u < 2 * m → 16 ∣ t → u = t * (2 * m - u) →
    (∃ a : ℕ, t = 2 ^ a) → excess m.primeFactors m.factorization ≤ 3 →
    t = 64 ∨ t = 262144
  rintro ho hl ht he ⟨a, rfl⟩ hb
  have hm : m ≠ 0 := by omega
  have hs : (2 ^ a + 1) * (2 * m - u) = 2 * m := by
    rw [add_mul, one_mul, ← he]
    omega
  have h : Balance m.primeFactors m.factorization a := by
    refine ⟨(Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp
      (show 2 ^ 4 ∣ 2 ^ a from ht), fun _ hp => Nat.prime_of_mem_primeFactors hp, ?_, ?_, ?_⟩
    · intro p hp
      exact Nat.not_even_iff_odd.mp fun hev =>
        ho.not_two_dvd_nat (hev.two_dvd.trans (Nat.dvd_of_mem_primeFactors hp))
    · intro p hp
      exact (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hm
        (Nat.dvd_of_mem_primeFactors hp)
    · have hu : (∏ p ∈ m.primeFactors, (p ^ m.factorization p + 1)) = u :=
        prod_congr rfl fun _ _ => add_comm _ _
      rw [hu, OMA.R_Erdos1052_erdos_1052_R23.prod_primeFactors_pow_self hm, pow_succ]
      calc
        _ = (2 ^ a + 1) * (2 ^ a * (2 * m - u)) := congrArg (fun x => (2 ^ a + 1) * x) he
        _ = 2 ^ a * ((2 ^ a + 1) * (2 * m - u)) := mul_left_comm _ _ _
        _ = _ := by rw [hs, mul_assoc]
  rcases classify (b1.mp h1) (b2.mp h2) (b3.mp h3) (b4.mp h4) h hb with rfl | rfl <;> decide

end OMA.R_Erdos1052_erdos_1052_R23_H2_R1_H2_R1_H2_R1
