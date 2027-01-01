import OMAReductions.R_mse_5008052_R1_H2_R1

/-!
# Prime complements to even squares

-- Credit: @djinyus
-- Source: https://math.stackexchange.com/questions/5008052
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/431733
-- Credit: @djinyus (factorial sieve and the least-factor argument)

The initial interval uses witnesses at the second through ninetieth
even squares above p. For the tail retain r = n² - p with n even,
1 < r and minFac(r)³ > r. A composite survivor has two distinct
prime factors, since r ≡ 3 mod 4. We give an exact Möbius count.
The two tail estimates together would ensure that at least one
quarter of the survivors are primes.
-/

namespace OMA.R_mse_5008052_R1_H2_R1_H1_R1
open Finset ArithmeticFunction

theorem sieve_prime {m : ℕ} (hm : 1 < m) (hu : m ≤ 250000)
    (hg : m.gcd (Nat.factorial 500) = 1) : m.Prime := by
  by_contra hn
  have hs := Nat.minFac_sq_le_self (by omega : 0 < m) hn
  have hb : m.minFac ≤ 500 := by
    by_contra! h
    have hh : 251001 ≤ m.minFac ^ 2 := Nat.pow_le_pow_left h 2
    omega
  exact Nat.not_coprime_of_dvd_of_dvd (Nat.minFac_prime hm.ne').one_lt
    (Nat.minFac_dvd m) (Nat.dvd_factorial (Nat.minFac_pos m) hb)
    (Nat.coprime_iff_gcd_eq_one.mpr hg)

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 30000 in
theorem table :
    (List.range' 0 17500).all (fun i =>
      let p := 30001 + 4*i
      p.gcd (Nat.factorial 316) != 1 ||
        (List.range' 2 89).any (fun j =>
          ((2*(p.sqrt/2+j))^2-p).gcd (Nat.factorial 500) == 1)) = true := by
  decide +kernel

theorem finite_case (p : ℕ) (pr : p.Prime) (hl : 30000 < p)
    (hu : p ≤ 100000) (hr : p % 4 = 1) :
    ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n^2-q := by
  let i := (p-30001)/4
  have he : 30001 + 4*i = p := by unfold i; omega
  have hi : i ∈ List.range' 0 17500 := by
    rw [List.mem_range']
    exact ⟨i,by unfold i; omega,by simp⟩
  have hg : p.gcd (Nat.factorial 316) = 1 := by
    rw [← Nat.coprime_iff_gcd_eq_one, pr.coprime_iff_not_dvd, pr.dvd_factorial]
    omega
  have h := List.all_eq_true.mp table i hi
  simp only [he,hg,bne_self_eq_false,Bool.false_or,List.any_eq_true,beq_iff_eq] at h
  obtain ⟨j,hj,hw⟩ := h
  rw [List.mem_range'] at hj
  obtain ⟨r,hr',he'⟩ := hj
  let n := 2*(p.sqrt/2+j)
  have st : p.sqrt ≤ 316 := by
    by_contra! h
    have := Nat.le_sqrt.mp (show 317 ≤ p.sqrt from h)
    omega
  have up : n^2 ≤ 250000 := Nat.pow_le_pow_left (by dsimp [n]; omega : n ≤ 500) 2
  have gap : p+1 < n^2 := by
    have hn : p.sqrt+2 ≤ n := by dsimp [n]; omega
    nlinarith [Nat.lt_succ_sqrt' p,Nat.pow_le_pow_left hn 2]
  refine ⟨n,n^2-p,sieve_prime (by omega) (by omega) hw,?_⟩
  rw [Nat.cast_sub (by omega : p ≤ n^2),Nat.cast_pow]
  ring

theorem semiprime {r : ℕ} (hr : 1 < r) (hs : r < r.minFac^3)
    (hn : ¬r.Prime) : ∃ p t : ℕ, p.Prime ∧ t.Prime ∧ r = p*t := by
  have hp := Nat.minFac_prime hr.ne'
  obtain ⟨t,ht⟩ := Nat.minFac_dvd r
  have ht0 : t ≠ 0 := by
    intro he
    rw [he,mul_zero] at ht
    omega
  have ht1 : t ≠ 1 := by
    intro he
    rw [he,mul_one] at ht
    exact hn (Nat.prime_def_minFac.mpr ⟨hr,ht.symm⟩)
  refine ⟨_,t,hp,?_,ht⟩
  by_contra hc
  have hdiv : t.minFac ∣ r := (Nat.minFac_dvd t).trans
    (show t ∣ r by rw [ht]; exact dvd_mul_left _ _)
  have hle := Nat.minFac_le_of_dvd (Nat.minFac_prime ht1).two_le hdiv
  have hsq := (Nat.pow_le_pow_left hle 2).trans (Nat.minFac_sq_le_self
    (Nat.pos_of_ne_zero ht0) hc)
  exact hs.not_ge (calc
    r.minFac^3 = r.minFac * r.minFac^2 := by ring
    _ ≤ r.minFac*t := Nat.mul_le_mul_left _ hsq
    _ = r := ht.symm)

theorem signed_count (S : Finset ℕ) (g : ℕ → ℕ)
    (hs : ∀ j ∈ S, 1 < g j ∧ g j < (g j).minFac^3 ∧ g j % 4 = 3) :
    (∑ j ∈ S, moebius (g j)) =
      (S.card : ℤ) - 2*((S.filter fun j => (g j).Prime).card : ℤ) := by
  calc
    _ = ∑ j ∈ S, ((1 : ℤ) - 2*(if (g j).Prime then 1 else 0)) := by
      refine sum_congr rfl fun j hj => ?_
      obtain ⟨hr,small,mod⟩ := hs j hj
      by_cases prime : (g j).Prime
      · rw [if_pos prime,moebius_apply_prime prime]
        norm_num
      obtain ⟨u,v,pu,pv,eq⟩ := semiprime hr small prime
      have ne : u ≠ v := by
        rintro rfl
        rw [eq,Nat.mul_mod] at mod
        have h := Nat.mod_lt u (by decide : 0 < 4)
        generalize u%4 = a at h mod
        interval_cases a <;> norm_num at mod
      have cop := (Nat.coprime_primes pu pv).mpr ne
      rw [if_neg prime,eq,isMultiplicative_moebius.map_mul_of_coprime cop,
        moebius_apply_prime pu,moebius_apply_prime pv]
      norm_num
    _ = _ := by
      rw [sum_sub_distrib,← mul_sum,sum_boole]
      simp

def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 100000 < p → p%4 = 1 →
    let g := fun j : ℕ => (2*j)^2-p
    let S := (Icc 1 (3*p.sqrt/2)).filter fun j => 1 < g j ∧ g j < (g j).minFac^3
    Nat.log 2 p ≤ 2*S.card

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 100000 < p → p%4 = 1 →
    let g := fun j : ℕ => (2*j)^2-p
    let S := (Icc 1 (3*p.sqrt/2)).filter fun j => 1 < g j ∧ g j < (g j).minFac^3
    2*(∑ j ∈ S, moebius (g j)) ≤ (S.card : ℤ)

theorem tail (lower : H1) (upper : H2) {p : ℕ}
    (pr : p.Prime) (big : 100000 < p) (h : p%4 = 1) :
    let g := fun j : ℕ => (2*j)^2-p
    let S := (Icc 1 (3*p.sqrt/2)).filter fun j => 1 < g j ∧ g j < (g j).minFac^3
    Nat.log 2 p ≤ 8*(S.filter fun j => (g j).Prime).card := by
  intro g S
  have count : Nat.log 2 p ≤ 2*S.card := lower p pr big h
  have sign : 2*(∑ j ∈ S, moebius (g j)) ≤ (S.card : ℤ) := upper p pr big h
  have cond (j) (hj : j ∈ S) : 1 < g j ∧ g j < (g j).minFac^3 ∧ g j % 4 = 3 := by
    obtain ⟨_,gt,f⟩ := mem_filter.mp hj
    refine ⟨gt,f,?_⟩
    dsimp only [g] at gt ⊢
    rw [show (2*j)^2 = 4*j^2 by ring] at gt ⊢
    omega
  rw [signed_count S g cond] at sign
  omega

theorem main : H1 → H2 → OMA.R_mse_5008052_R1_H2_R1.H1 := by
  intro lower upper p pr size h
  by_cases small : p ≤ 100000
  · exact finite_case p pr size small h
  let g := fun j : ℕ => (2*j)^2-p
  let S := (Icc 1 (3*p.sqrt/2)).filter fun j => 1 < g j ∧ g j < (g j).minFac^3
  have count : Nat.log 2 p ≤ 8*(S.filter fun j => (g j).Prime).card :=
    tail lower upper pr (by omega) h
  have pos := Nat.log_pos (by decide : 1 < 2) (by omega : 2 ≤ p)
  have ex : (S.filter fun j => (g j).Prime).Nonempty := card_pos.mp (by omega)
  obtain ⟨j,hj⟩ := ex
  obtain ⟨inS,pj⟩ := mem_filter.mp hj
  have gt := (mem_filter.mp inS).2.1
  refine ⟨((2*j : ℕ) : ℤ),g j,pj,?_⟩
  dsimp only [g] at gt ⊢
  rw [Nat.cast_sub (by omega : p ≤ (2*j)^2),Nat.cast_pow]
  ring

end OMA.R_mse_5008052_R1_H2_R1_H1_R1
