import OMAReductions.R_oeis_a247821_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-!
Multiplying the repunit equality by 4p(p-1) and adding 4p gives
y² = 4p((p-1)(q⁴+q³+q²+q)+p), with y = 2p·p^k.
For A = (p-1)q+2p we have q² ∣ (y-A)(y+A).
Since q is prime and q > 4p, exactly one of these factors is divisible
by q². Size bounds leave only y+A = (2p-1)q². Substitution then forces
q strictly between the consecutive integers L+1 and L+2.
-/

namespace RepunitFive

lemma split_sq {q a b : ℤ} (hq : Prime q) (hs : q^2 ∣ a*b) (hn : ¬ q ∣ b-a) :
    q^2 ∣ a ∨ q^2 ∣ b := by
  have hd := dvd_trans (dvd_pow_self q (by decide : 2 ≠ 0)) hs
  have aux (u v : ℤ) (h : q^2 ∣ u*v) (hu : q ∣ u) (hv : ¬ q ∣ v) : q^2 ∣ u := by
    obtain ⟨w,rfl⟩ := hu
    rw [sq, mul_assoc] at h
    have h' := (mul_dvd_mul_iff_left hq.ne_zero).mp h
    have h'' := (hq.dvd_or_dvd h').resolve_right hv
    rw [sq]
    exact mul_dvd_mul_left _ h''
  rcases hq.dvd_or_dvd hd with ha|hb
  · exact Or.inl (aux a b hs ha (fun hb => hn (dvd_sub hb ha)))
  · rw [mul_comm] at hs
    exact Or.inr (aux b a hs hb (fun ha => hn (dvd_sub hb ha)))

lemma bounds (p q y : ℤ) (hp : 2 ≤ p) (hq : 4*p < q) (hy : 0 < y)
    (he : y^2 = 4*p*((p-1)*(q^4+q^3+q^2+q)+p)) :
    (2*p-2)*q^2+((p-1)*q+2*p) < y ∧
    y < (2*p-1)*q^2+((p-1)*q+2*p) ∧ y < 2*p*q^2-((p-1)*q+2*p) := by
  obtain ⟨b, hb⟩ : ∃ b : ℤ, 0 ≤ b ∧ q = 4*p+1+b := ⟨q-4*p-1, by omega⟩
  obtain ⟨a, ha⟩ : ∃ a : ℤ, 0 ≤ a ∧ p = 2+a := ⟨p-2, by omega⟩
  obtain ⟨hb,rfl⟩ := hb
  obtain ⟨ha,rfl⟩ := ha
  refine ⟨?_,?_,?_⟩
  · apply lt_of_pow_lt_pow_left₀ 2 hy.le
    rw [he, ← sub_pos]
    ring_nf
    positivity
  · apply lt_of_pow_lt_pow_left₀ 2 (by ring_nf; positivity)
    rw [he, ← sub_pos]
    ring_nf
    positivity
  · apply lt_of_pow_lt_pow_left₀ 2 (by ring_nf; positivity)
    rw [he, ← sub_pos]
    ring_nf
    positivity

lemma no_middle (p q : ℤ) (hp : 2 ≤ p) (hq : 4*p < q)
    (h : ((2*p-1)*q^2-((p-1)*q+2*p))^2 =
           4*p*((p-1)*(q^4+q^3+q^2+q)+p)) : False := by
  let L := (8*p-2)*(p-1)
  let C := 11*p^2-6*p-1
  have e : q^2 * (q*(q-L)-C) = 0 := by
    unfold L C
    linear_combination h
  have e' := sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (by
    have : 0 < q := by omega
    positivity))
  have hl : L+1 < C := by
    unfold L C
    nlinarith
  have hu : C < 2*(L+2) := by
    unfold L C
    nlinarith
  by_cases hq' : q ≤ L+1
  · nlinarith only [e', hl, hq', mul_le_mul_of_nonneg_left
      (show q-L ≤ 1 by omega) (show 0 ≤ q by omega)]
  · nlinarith only [e', hu, show L+2 ≤ q by omega, mul_le_mul_of_nonneg_left
      (show 2 ≤ q-L by omega) (show 0 ≤ q by omega)]

lemma impossible (p q y : ℤ) (hp : 2 ≤ p) (hq : 4*p < q) (hy : 0 < y)
    (pq : Prime q) (he : y^2 = 4*p*((p-1)*(q^4+q^3+q^2+q)+p)) : False := by
  let A := (p-1)*q+2*p
  have hq0 : 0 < q := by omega
  have hq2 : 0 < q^2 := by positivity
  have ha : 0 < A := by
    unfold A
    have : 0 < p-1 := by omega
    positivity
  have hd : q^2 ∣ (y-A)*(y+A) := by
    refine ⟨4*p*(p-1)*(q^2+q+1)-(p-1)^2, ?_⟩
    unfold A
    linear_combination he
  have hn : ¬ q ∣ (y+A)-(y-A) := by
    intro hv
    have hh : q ∣ 4*p := by
      rw [show 4*p = ((y+A)-(y-A))-2*(p-1)*q by unfold A; ring]
      exact dvd_sub hv (dvd_mul_left q (2*(p-1)))
    exact (not_le.mpr hq) (Int.le_of_dvd (by omega) hh)
  obtain ⟨hl,hm,hu⟩ := bounds p q y hp hq hy he
  change (2*p-2)*q^2+A < y at hl
  change y < (2*p-1)*q^2+A at hm
  change y < 2*p*q^2-A at hu
  rcases split_sq pq hd hn with ⟨t,ht⟩ | ⟨t,ht⟩
  · have h1 : 2*p-2 < t := by
      apply lt_of_mul_lt_mul_left _ hq2.le
      nlinarith only [ht, hl]
    have h2 : t < 2*p-1 := by
      apply lt_of_mul_lt_mul_left _ hq2.le
      nlinarith only [ht, hm]
    omega
  · have h1 : 2*p-2 < t := by
      apply lt_of_mul_lt_mul_left _ hq2.le
      nlinarith only [ht, hl, ha]
    have h2 : t < 2*p := by
      apply lt_of_mul_lt_mul_left _ hq2.le
      nlinarith only [ht, hu]
    have ht' : t = 2*p-1 := by omega
    rw [ht'] at ht
    apply no_middle p q hp hq
    rw [show (2*p-1)*q^2-((p-1)*q+2*p) = y by change (2*p-1)*q^2-A = y; nlinarith only [ht]]
    exact he

open Finset

lemma large (p q k : ℕ) (hp : 2 ≤ p) (hq : q.Prime) (hbig : 4*p < q)
    (h : (∑ i ∈ range (k + k + 1), p ^ i) = q ^ 4 + q ^ 3 + q ^ 2 + q + 1) : False := by
  have hgeom := geom_sum_mul_add (p-1) (k+k+1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ p), h, pow_succ p (k+k), pow_add p k k] at hgeom
  have he : ((q : ℤ)^4 + q^3 + q^2 + q + 1) * ((p : ℤ)-1) + 1 =
      (p : ℤ)^k * p^k * p := by
    have hcast := congrArg (fun n : ℕ => (n : ℤ)) hgeom
    push_cast [Nat.cast_sub (by omega : 1 ≤ p)] at hcast
    exact hcast
  have hpp : (2:ℤ) ≤ p := by omega
  apply impossible p q (2*(p:ℤ)*p^k) hpp (by omega) (by positivity)
    (Int.prime_iff_natAbs_prime.mpr (by simpa using hq))
  linear_combination -4*(p:ℤ)*he

lemma base_bound (p q k : ℕ) (hp : 25 ≤ p) (hk : 3 ≤ k)
    (h : (∑ i ∈ range (k + k + 1), p ^ i) = q ^ 4 + q ^ 3 + q ^ 2 + q + 1) : 4*p < q := by
  have hle : p^6 ≤ q ^ 4 + q ^ 3 + q ^ 2 + q + 1 := by
    rw [← h]
    exact single_le_sum (f := fun i => p^i) (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega))
  have hu : q ^ 4 + q ^ 3 + q ^ 2 + q + 1 ≤ (q+1)^4 := by nlinarith
  by_contra! hq
  have hlt : q+1 < 5*p := by omega
  have htop := Nat.pow_lt_pow_left hlt (by decide : 4 ≠ 0)
  have hs : 625 ≤ p^2 := by nlinarith
  nlinarith only [hle, hu, htop, Nat.mul_le_mul_right (p^4) hs]

/-- All small bases and lengths left by the size estimate. -/
lemma finite_check : ∀ p < 25, ∀ k < 7, ∀ q < 97,
    (2 ≤ p ∧ 3 ≤ k) →
      (q ^ 4 + q ^ 3 + q ^ 2 + q + 1) * (p-1) + 1 ≠ p^(k+k+1) := by
  set_option maxRecDepth 10000 in decide +kernel

lemma all_bases (p q k : ℕ) (hp : 2 ≤ p) (hq : q.Prime) (hk : 3 ≤ k)
    (h : (∑ i ∈ range (k + k + 1), p ^ i) = q ^ 4 + q ^ 3 + q ^ 2 + q + 1) : False := by
  by_cases hbig : 4*p < q
  · exact large p q k hp hq hbig h
  have hsp : p < 25 := by
    by_contra! h25
    exact hbig (base_bound p q k h25 hk h)
  have hsk : k < 7 := by
    by_contra! h7
    have hle : p^14 ≤ q ^ 4 + q ^ 3 + q ^ 2 + q + 1 := by
      rw [← h]
      exact single_le_sum (f := fun i => p^i) (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega))
    have hu : q ^ 4 + q ^ 3 + q ^ 2 + q + 1 ≤ (q+1)^4 := by nlinarith
    have htop := Nat.pow_lt_pow_left (by omega : q+1 < 5*p) (by decide : 4 ≠ 0)
    have hs : 625 ≤ p^10 := le_trans (by decide : 625 ≤ 2^10) (Nat.pow_le_pow_left hp 10)
    nlinarith only [hle, hu, htop, Nat.mul_le_mul_right (p^4) hs]
  have hgeom := geom_sum_mul_add (p-1) (k+k+1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ p), h] at hgeom
  exact finite_check p hsp k hsk q (by omega) ⟨hp,hk⟩ hgeom

end RepunitFive


open Finset

private lemma geomStep (p n : ℕ) :
    (∑ i ∈ range (n+1), p^i) = p * (∑ i ∈ range n, p^i) + 1 := by
  rw [sum_range_succ', mul_sum]
  simp only [pow_zero, pow_succ']

private lemma oddResidue (p n : ℕ) (hp : p % 3 ≠ 1) :
    (∑ i ∈ range (2*n+1), p^i) % 3 = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1)+1 = 2*n+1+1+1 by omega, geomStep, geomStep]
    have ht : p % 3 = 0 ∨ p % 3 = 2 := by omega
    have hs : (∑ i ∈ range (2*n+1), p^i) ≡ 1 [MOD 3] := ih
    rcases ht with t|t
    · have h : p ≡ 0 [MOD 3] := t
      exact (h.mul ((h.mul hs).add (Nat.ModEq.refl 1))).add (Nat.ModEq.refl 1)
    · have h : p ≡ 2 [MOD 3] := t
      exact ((h.mul ((h.mul hs).add (Nat.ModEq.refl 1))).add
        (Nat.ModEq.refl 1)).trans (by decide : 7 ≡ 1 [MOD 3])

private lemma oneResidue (p n : ℕ) (hp : p % 3 = 1) :
    (∑ i ∈ range n, p^i) % 3 = n % 3 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [geomStep]
    have h : p ≡ 1 [MOD 3] := hp
    have ht : (∑ i ∈ range n, p^i) ≡ n [MOD 3] := ih
    have he := (h.mul ht).add (Nat.ModEq.refl 1)
    rw [one_mul] at he
    exact he

private lemma necessary {p n r : ℕ} (ho : Odd n)
    (h : (∑ i ∈ range n, p^i) = r) (ht : ¬ 3 ∣ r-1) :
    p % 3 = 1 ∧ r % 3 = n % 3 := by
  have e : p % 3 = 1 := by
    by_contra bad
    obtain ⟨k, rfl⟩ := ho
    have eq := oddResidue p k bad
    rw [h] at eq
    omega
  exact ⟨e, h ▸ oneResidue p n e⟩

theorem OMA.solution : OMA.R_oeis_a247821_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro p q a b r hp hq _ ha hb oa ob hba ht e f
  obtain ⟨ep,ea⟩ := necessary oa e ht
  obtain ⟨eq,eb⟩ := necessary ob f ht
  have h1 := Nat.odd_iff.mp oa
  have h2 := Nat.odd_iff.mp ob
  have h3 := hb.two_le
  have hn : ¬ 3 ∣ a := by
    intro hd
    rcases (Nat.dvd_prime ha).mp hd with h|h <;> omega
  have hm : a % 3 = 2 := by
    rw [Nat.dvd_iff_mod_eq_zero] at hn
    clear eb h1 h2 ep eq h3
    omega
  have hb' := eb.symm.trans (ea.trans hm)
  have aux (n : ℕ) (h : n % 3 = 2) (h' : n % 2 = 1) : n % 6 = 5 := by
    have u : n % 6 < 6 := Nat.mod_lt _ (by decide)
    have v : n % 6 % 3 = 2 := (Nat.mod_mod_of_dvd n (show 3 ∣ 6 by decide)).trans h
    have w : n % 6 % 2 = 1 := (Nat.mod_mod_of_dvd n (show 2 ∣ 6 by decide)).trans h'
    exact (show ∀ i < 6, i % 3 = 2 → i % 2 = 1 → i = 5 by decide) _ u v w
  have ha6 := aux a hm h1
  have hb6 := aux b hb' h2
  refine ⟨ep,eq,ha6,hb6,?_⟩
  by_contra! hlt
  have hb5 : b = 5 := by omega
  obtain ⟨k,rfl⟩ := oa
  apply RepunitFive.all_bases p q k hp.two_le hq (by omega)
  rw [← two_mul, e, ← f, hb5]
  norm_num [sum_range_succ]
  ring
