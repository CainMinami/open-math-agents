import OMAReductions.R_oeis_a065376_R1

-- Credit: @djinyus
-- Source: https://oeis.org/A065376

namespace OMA.R_oeis_a065376_R1_H1_R1

open Finset ArithmeticFunction
open scoped Classical

/-
Detect primes by bounding the contribution of proper prime powers to
the von Mangoldt sum over q - 36j² in (q/2,q). A fixed base contributes
at most once. Odd powers have base congruent to q modulo 12. All even
powers together cost at most half log q by a two-squares argument.
-/

/-- No squares can occur for q congruent to 7 modulo 12. -/
def H1 : Prop :=
  ∀ q : ℕ, q.Prime → 100000 < q → q % 12 = 7 →
    (∀ k : ℕ, 0 < k → q ≠ 2 + k^2 ∧ q ≠ 3 + k^2) →
    let J := (Icc 1 (Nat.sqrt q)).filter (fun j => 2*(6*j)^2 < q)
    let B := (range q).filter (fun p => p.Prime ∧ p^3 < q ∧ p % 12 = q % 12)
    (∑ p ∈ B, Real.log p) < ∑ j ∈ J, vonMangoldt (q - (6*j)^2)

/-- The class 1 modulo 12 must also budget for squares. -/
def H2 : Prop :=
  ∀ q : ℕ, q.Prime → 100000 < q → q % 12 = 1 →
    (∀ k : ℕ, 0 < k → q ≠ 2 + k^2 ∧ q ≠ 3 + k^2) →
    let J := (Icc 1 (Nat.sqrt q)).filter (fun j => 2*(6*j)^2 < q)
    let B := (range q).filter (fun p => p.Prime ∧ p^3 < q ∧ p % 12 = q % 12)
    (∑ p ∈ B, Real.log p) + Real.log q/2 < ∑ j ∈ J, vonMangoldt (q - (6*j)^2)

/-- A single gcd with 316! detects compositeness in this range. -/
theorem sieve_prime {m : ℕ} (hm : 1 < m) (hu : m ≤ 100000)
    (hg : m.gcd (Nat.factorial 316) = 1) : m.Prime := by
  by_contra hn
  have hs := Nat.minFac_sq_le_self (by omega : 0 < m) hn
  have hb : m.minFac ≤ 316 := by
    by_contra! h
    have hh : 100489 ≤ m.minFac ^ 2 := Nat.pow_le_pow_left h 2
    omega
  exact Nat.not_coprime_of_dvd_of_dvd (Nat.minFac_prime hm.ne').one_lt
    (Nat.minFac_dvd m) (Nat.dvd_factorial (Nat.minFac_pos m) hb)
    (Nat.coprime_iff_gcd_eq_one.mpr hg)

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 30000 in
theorem table :
    (List.range' 0 15333).all (fun i =>
      let q := 8005 + 6*i
      q.gcd (Nat.factorial 316) != 1 ||
        (List.range' 1 30).any (fun j =>
          decide (1 < q - (6*j)^2) && (q - (6*j)^2).gcd (Nat.factorial 316) == 1)) = true := by
  decide +kernel

theorem finite_case (q : ℕ) (hq : q.Prime) (hl : 8000 < q)
    (hu : q ≤ 100000) (hr : q % 3 = 1) :
    ∃ j : ℕ, 0 < j ∧ (q - (6*j)^2).Prime := by
  have ho : q % 2 = 1 := Nat.odd_iff.mp (hq.odd_of_ne_two (by omega))
  let i := (q-8005)/6
  have he : 8005 + 6*i = q := by unfold i; omega
  have hi : i ∈ List.range' 0 15333 := by
    rw [List.mem_range']
    exact ⟨i,by unfold i; omega,by simp⟩
  have hg : q.gcd (Nat.factorial 316) = 1 := by
    rw [← Nat.coprime_iff_gcd_eq_one, hq.coprime_iff_not_dvd, hq.dvd_factorial]
    omega
  have h := List.all_eq_true.mp table i hi
  simp only [he,hg,bne_self_eq_false,Bool.false_or,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨j,hj,hw⟩ := h
  rw [List.mem_range'] at hj
  obtain ⟨r,hr',he'⟩ := hj
  exact ⟨j,by omega,sieve_prime hw.1 (by omega) hw.2⟩

/-- The smaller leg is unique. The cross-products have positive sum
and difference below q, but their product is a multiple of q. -/
theorem square_unique {x y u v q : ℕ} (hp : q.Prime)
    (hx : x^2 + u^2 = q) (hy : y^2 + v^2 = q)
    (hxs : 2*x^2 < q) (hys : 2*y^2 < q) : x = y := by
  wlog h : x ≤ y generalizing x y u v
  · exact (this hy hx hys hxs (le_of_not_ge h)).symm
  by_contra hne
  have hxy := lt_of_le_of_ne h hne
  have hsq : x^2 < y^2 := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mpr hxy
  have hv : v < u := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp (by omega)
  have hyu : y*u > x*v := by nlinarith
  have hsum : y*u + x*v < q := by
    have hu : y < u := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp (by omega)
    have hw : x < v := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp (by omega)
    zify at hx hy hu hw ⊢
    nlinarith [sq_pos_of_pos (sub_pos.mpr hu),sq_pos_of_pos (sub_pos.mpr hw)]
  have hd : q ∣ (y*u-x*v)*(y*u+x*v) := by
    refine ⟨y^2-x^2,?_⟩
    zify [hyu.le,hsq.le] at hx hy ⊢
    linear_combination (y:ℤ)^2 * hx - (x:ℤ)^2 * hy
  rcases hp.dvd_mul.mp hd with ha|ha
  · have := Nat.le_of_dvd (by omega) ha
    omega
  · have := Nat.le_of_dvd (by omega) ha
    omega

theorem odd_residue (p k : ℕ) (hk : Odd k) (hk3 : 3 ≤ k)
    (hr : p^k % 12 = 1 ∨ p^k % 12 = 7) : p % 12 = p^k % 12 := by
  have h35 : p^5 % 12 = p^3 % 12 := by
    rw [Nat.pow_mod p 5,Nat.pow_mod p 3]
    generalize he : p % 12 = t
    have ht : t < 12 := by omega
    interval_cases t <;> decide
  have hpow (d : ℕ) : p^(2*d+3) % 12 = p^3 % 12 := by
    induction d with
    | zero => rfl
    | succ d ih =>
      rw [show 2*(d+1)+3 = 2*d+3+2 by omega,pow_add,Nat.mul_mod,ih,
        ← Nat.mul_mod,← pow_add]
      exact h35
  obtain ⟨d,rfl⟩ := hk
  have hh : p^(2*d+1) % 12 = p^3 % 12 := by
    rw [show 2*d+1 = 2*(d-1)+3 by omega,hpow]
  rw [hh,Nat.pow_mod p 3] at hr ⊢
  generalize he : p % 12 = t at hr ⊢
  have ht : t < 12 := by omega
  interval_cases t <;> first | rfl | norm_num at hr

theorem same_power {p q a b : ℕ} (hp : 2 ≤ p) (ha : p^a < q)
    (ha' : q < 2*p^a) (hb : p^b < q) (hb' : q < 2*p^b) : p^a = p^b := by
  wlog h : a ≤ b generalizing a b
  · exact (this hb hb' ha ha' (le_of_not_ge h)).symm
  rcases h.eq_or_lt with he|hl
  · rw [he]
  have hw := Nat.pow_le_pow_right (by omega : 0 < p) (show a+1 ≤ b by omega)
  rw [pow_succ] at hw
  nlinarith

set_option maxHeartbeats 1300000 in
theorem upper_budget (q : ℕ) (hq : q.Prime) (hr : q % 12 = 1 ∨ q % 12 = 7)
    (hn : ∀ j : ℕ, 0 < j → ¬(q - (6*j)^2).Prime) :
    let J := (Icc 1 (Nat.sqrt q)).filter (fun j => 2*(6*j)^2 < q)
    let B := (range q).filter (fun p => p.Prime ∧ p^3 < q ∧ p % 12 = q % 12)
    (∑ j ∈ J, vonMangoldt (q - (6*j)^2)) ≤
      (∑ p ∈ B, Real.log p) + (if q % 12 = 7 then 0 else Real.log q/2) := by
  intro J B
  let r := fun j : ℕ => q - (6*j)^2
  let p := fun j => (r j).minFac
  let k := fun j => (r j).factorization (p j)
  let A := J.filter (fun j => IsPrimePow (r j))
  let C := A.filter (fun j => Odd (k j))
  let E := A.filter (fun j => ¬ Odd (k j))
  let L := fun j => Real.log (p j)
  have shape (j) (hj : j ∈ A) :
      (p j).Prime ∧ 2 ≤ k j ∧ (p j)^(k j) = r j ∧
      (6*j)^2 + r j = q ∧ 2*(6*j)^2 < q ∧ r j < q ∧ r j % 12 = q % 12 := by
    obtain ⟨hj',hpow⟩ := mem_filter.mp hj
    have hh := (mem_filter.mp hj').2
    have hpos : 0 < j := (mem_Icc.mp (mem_filter.mp hj').1).1
    have hp : (p j).Prime := Nat.minFac_prime hpow.one_lt.ne'
    have he : (p j)^(k j) = r j := hpow.minFac_pow_factorization_eq
    have hk : 2 ≤ k j := by
      by_contra! h
      rcases (by omega : k j = 0 ∨ k j = 1) with h0|h1
      · rw [h0,pow_zero] at he
        exact hpow.one_lt.ne he
      · rw [h1,pow_one] at he
        exact hn j hpos (show (r j).Prime by rw [← he]; exact hp)
    have hsq : 0 < (6*j)^2 := by positivity
    have heq : (6*j)^2 + r j = q := by unfold r; omega
    refine ⟨hp,hk,he,heq,hh,by omega,?_⟩
    rw [show (6*j)^2 = 36*(j^2) by ring] at heq
    omega
  have hc : C.image p ⊆ B := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨hj,ho⟩ := mem_filter.mp hi
    obtain ⟨hp,hk,he,_,_,hl,hm⟩ := shape i hj
    have hk3 : 3 ≤ k i := by rw [Nat.odd_iff] at ho; omega
    have hlt : p i ^ 3 < q :=
      (Nat.pow_le_pow_right hp.pos hk3).trans_lt (he.trans_lt hl)
    have hmod : p i ^ k i % 12 = q % 12 := by rw [he,hm]
    have hres := odd_residue (p i) (k i) ho hk3 (by rw [hmod]; exact hr)
    have hpos : 0 < r i := Nat.zero_lt_one.trans (mem_filter.mp hj).2.one_lt
    exact mem_filter.mpr ⟨mem_range.mpr ((Nat.minFac_le hpos).trans_lt hl),
      hp,hlt,hres.trans hmod⟩
  have inj : Set.InjOn p ↑C := by
    intro i hi j hj hij
    obtain ⟨hp,_,he,hx,hs,hl,_⟩ := shape i (mem_filter.mp hi).1
    obtain ⟨_,_,he',hy,ht,hl',_⟩ := shape j (mem_filter.mp hj).1
    rw [← hij] at he'
    have hh := same_power (q := q) (a := k i) (b := k j) hp.two_le
      (by omega) (by omega) (by omega) (by omega)
    have hu : (6*i)^2 = (6*j)^2 := by omega
    have hu' := (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp hu
    omega
  have hc' : (∑ i ∈ C, L i) ≤ ∑ t ∈ B, Real.log t := by
    rw [← show (∑ t ∈ C.image p, Real.log t) = ∑ i ∈ C, L i from sum_image inj]
    apply sum_le_sum_of_subset_of_nonneg hc
    intro t ht _
    exact Real.log_nonneg (by exact_mod_cast (mem_filter.mp ht).2.1.pos)
  have hsquare (i) (hi : i ∈ E) : ∃ t : ℕ, (6*i)^2 + t^2 = q ∧ 2*(6*i)^2 < q := by
    obtain ⟨hi',heven⟩ := mem_filter.mp hi
    obtain ⟨_,_,he,hx,hs,_,_⟩ := shape i hi'
    obtain ⟨t,ht⟩ := (Nat.even_or_odd (k i)).resolve_right heven
    refine ⟨(p i)^t,?_,hs⟩
    rw [← pow_mul,show t*2 = k i by omega,he,hx]
  have hcard : E.card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨u,hx,hs⟩ := hsquare i hi
    obtain ⟨v,hy,ht⟩ := hsquare j hj
    have := square_unique hq hx hy hs ht
    omega
  have he' : (∑ i ∈ E, L i) ≤ (if q % 12 = 7 then 0 else Real.log q/2) := by
    split
    · rename_i h7
      have hzero : E = ∅ := by
        apply eq_empty_of_forall_notMem
        intro i hi
        obtain ⟨t,he,_⟩ := hsquare i hi
        have hmod : t^2 % 4 = 3 := by
          rw [show (6*i)^2 = 36*(i^2) by ring] at he
          omega
        rw [Nat.pow_mod] at hmod
        generalize hh : t % 4 = a at hmod
        have ha : a < 4 := by omega
        interval_cases a <;> norm_num at hmod
      simp [hzero]
    · have hq0 : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq.pos)
      calc
        _ ≤ ∑ _i ∈ E, Real.log q/2 := by
          apply sum_le_sum
          intro i hi
          obtain ⟨hp,hk,he,_,_,hl,_⟩ := shape i (mem_filter.mp hi).1
          have hsq := (Nat.pow_le_pow_right hp.pos hk).trans (he.le.trans hl.le)
          have hi0 := hp.pos
          have hh := Real.log_le_log (by positivity : 0 < (p i : ℝ)^2)
            (show (p i : ℝ)^2 ≤ q by exact_mod_cast hsq)
          rw [Real.log_pow] at hh
          unfold L
          push_cast at hh
          linarith
        _ ≤ _ := by
          rw [sum_const,nsmul_eq_mul]
          exact mul_le_of_le_one_left (by positivity) (by exact_mod_cast hcard)
  have heq : (∑ j ∈ J, vonMangoldt (r j)) = ∑ j ∈ A, L j := by
    unfold A
    conv_rhs => rw [sum_filter]
    exact sum_congr rfl fun j _ => vonMangoldt_apply
  rw [heq,← sum_filter_add_sum_filter_not A (fun j => Odd (k j)) L]
  exact add_le_add hc' he'

theorem main : H1 → H2 → OMA.R_oeis_a065376_R1.H1 := by
  intro seven one q hq hlo hr hex
  by_cases hu : q ≤ 100000
  · exact finite_case q hq hlo hu hr
  have ho := Nat.odd_iff.mp (hq.odd_of_ne_two (by omega))
  have hres : q % 12 = 1 ∨ q % 12 = 7 := by omega
  by_contra! h
  have hb := upper_budget q hq hres h
  dsimp only at hb
  rcases hres with h1|h7
  · rw [if_neg (by omega : ¬q % 12 = 7)] at hb
    exact (one q hq (by omega) h1 hex).not_ge hb
  · rw [if_pos h7,add_zero] at hb
    exact (seven q hq (by omega) h7 hex).not_ge hb

end OMA.R_oeis_a065376_R1_H1_R1
