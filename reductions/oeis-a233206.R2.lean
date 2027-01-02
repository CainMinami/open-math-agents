import OMAStatements.S_oeis_a233206

-- Reduction oeis-a233206.R2 of A233206: Number of ways to write n = k + m (0 < k <= m) with k! + prime(m) prime.
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a233206_R2

open OMA.S_oeis_a233206
open Finset
open scoped Classical

/- The rows of a block run from r² to (r+1)² - 1. Column j tests k = j+2.
A n j records factor pairs for all earlier columns of row n. Its weight
is j⁴. A row reaching the end would have weight at least T⁴.
We can afford T⁴/4 at the start, before estimating any divisors.

H1 bounds the excess of the outgoing weight at small prime divisors
over the incoming weight, summed over the whole block. -/
def H1 : Prop :=
  ∀ r : ℕ, 8 ≤ r →
    let T := r^2 / 2 - 1
    let h := T / (r.sqrt + 2)
    let W := Ico (r^2) ((r+1)^2)
    let X := fun n j : ℕ => (j+2).factorial + prime (n-(j+2))
    let A := fun n j : ℕ => ∀ i < j, ∃ a b : ℕ,
      i+2 < a ∧ a ≤ b ∧ X n i = a*b
    4 * (∑ n ∈ W, ∑ j ∈ Ico h (n/2-1),
      if A n j ∧ ∃ d : ℕ, d.Prime ∧ j+2 < d ∧ d^3 ≤ X n j ∧ d ∣ X n j
      then (j+1)^4 else 0) <
    T^4 + 4 * (∑ n ∈ W, ∑ j ∈ Ico h (n/2-1), if A n j then j^4 else 0)

/- H2 bounds the contribution from products of two primes a ≤ b < a².
Here the factor pairs for the last floor(j/8) preceding columns are
unnecessary. The remaining earlier columns suffice for the estimate. -/
def H2 : Prop :=
  ∀ r : ℕ, 8 ≤ r →
    let T := r^2 / 2 - 1
    let h := T / (r.sqrt + 2)
    let W := Ico (r^2) ((r+1)^2)
    let X := fun n j : ℕ => (j+2).factorial + prime (n-(j+2))
    let A := fun n j : ℕ => ∀ i < j, ∃ a b : ℕ,
      i+2 < a ∧ a ≤ b ∧ X n i = a*b
    2 * (∑ n ∈ W, ∑ j ∈ Ico h (n/2-1),
      if A n (j-j/8) ∧ ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ j+2 < a ∧
        a ≤ b ∧ b < a^2 ∧ X n j = a*b
      then (j+1)^4 else 0) ≤ T^4

lemma pm_gt {m : ℕ} (hm : 0 < m) : m < prime m := by
  unfold prime
  have h := Nat.add_two_le_nth_prime (m - 1)
  omega

lemma pm_prime (m : ℕ) : (prime m).Prime :=
  Nat.prime_nth_prime _

-- A prime at most k divides the factorial and cannot also divide the larger prime.
lemma rough {k m d : ℕ} (hk : 0 < k) (hm : k ≤ m) (hd : d.Prime)
    (hdvd : d ∣ k.factorial + prime m) : k < d := by
  by_contra! h
  have hfac := Nat.dvd_factorial hd.pos h
  have hp : d ∣ prime m := (Nat.dvd_add_right hfac).mp hdvd
  have heq := (Nat.prime_dvd_prime_iff_eq hd (pm_prime m)).mp hp
  have hh := pm_gt (hk.trans_le hm)
  omega

lemma large_pair {k m : ℕ} (hk : 0 < k) (hm : k ≤ m)
    (hc : ¬(k.factorial + prime m).Prime) :
    ∃ d e : ℕ, d.Prime ∧ k < d ∧ d ≤ e ∧ k.factorial + prime m = d * e := by
  let x := k.factorial + prime m
  have ht : 2 ≤ x := (pm_prime m).two_le.trans (Nat.le_add_left _ _)
  have hp := Nat.minFac_prime (n := x) (by omega)
  have hd := Nat.minFac_dvd x
  exact ⟨x.minFac, x / x.minFac, hp, rough hk hm hp hd,
    Nat.minFac_le_div (by omega) hc, (Nat.mul_div_cancel' hd).symm⟩

-- Above the cube root there is no room for a third prime factor.
lemma sieve_dichotomy {k m : ℕ} (hk : 0 < k) (hm : k ≤ m)
    (hs : ∀ d : ℕ, d.Prime → k < d → d ^ 3 ≤ k.factorial + prime m →
      ¬ d ∣ k.factorial + prime m) :
    (k.factorial + prime m).Prime ∨
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ k < a ∧ a ≤ b ∧ b < a ^ 2 ∧
      k.factorial + prime m = a * b := by
  by_cases h : (k.factorial + prime m).Prime
  · exact Or.inl h
  right
  let x := k.factorial + prime m
  have ht : 2 ≤ x := (pm_prime m).two_le.trans (Nat.le_add_left _ _)
  let a := x.minFac
  let b := x / a
  have ha : a.Prime := Nat.minFac_prime (by omega)
  have hd : a ∣ x := Nat.minFac_dvd x
  have hka : k < a := rough hk hm ha hd
  have hab : a ≤ b := Nat.minFac_le_div (n := x) (by omega) h
  have hx : x = a * b := (Nat.mul_div_cancel' hd).symm
  have hc : x < a^3 := lt_of_not_ge (fun hle => hs a ha hka hle hd)
  have hb : b < a ^ 2 := by
    rw [hx, show a ^ 3 = a * a ^ 2 by ring] at hc
    exact (Nat.mul_lt_mul_left ha.pos).mp hc
  refine ⟨a,b,ha,?_,hka,hab,hb,hx⟩
  by_contra hnp
  have hb2 := ha.two_le.trans hab
  have hq : b.minFac.Prime := Nat.minFac_prime (by omega)
  have hqd : b.minFac ∣ x := hx.symm ▸ dvd_mul_of_dvd_right (Nat.minFac_dvd b) a
  have haq : a ≤ b.minFac := Nat.minFac_le_of_dvd hq.two_le hqd
  exact (not_lt.mpr ((Nat.pow_le_pow_left haq 2).trans
    (Nat.minFac_sq_le_self (by omega) hnp))) hb

lemma via_index (k m p : ℕ) (h : 0 < k ∧ k ≤ m ∧ p.Prime ∧ Nat.count Nat.Prime p = m - 1)
    (hp : (k.factorial + p).Prime) :
    ∃ a b : ℕ, 0 < a ∧ a ≤ b ∧ k + m = a + b ∧ (a.factorial + prime b).Prime := by
  obtain ⟨hk,hm,hp',hc⟩ := h
  refine ⟨k,m,hk,hm,rfl,?_⟩
  unfold prime
  rwa [← hc, Nat.nth_count hp']

set_option maxHeartbeats 2000000 in
lemma first_cases (n : ℕ) (hn : 3 < n) (hu : n < 64) :
    ∃ k m : ℕ, 0 < k ∧ k ≤ m ∧ n = k + m ∧ (Nat.factorial k + prime m).Prime := by
  interval_cases n
  · exact via_index 2 2 3 (by decide +kernel) (by decide +kernel)
  · exact via_index 2 3 5 (by decide +kernel) (by decide +kernel)
  · exact via_index 3 3 5 (by decide +kernel) (by decide +kernel)
  · exact via_index 2 5 11 (by decide +kernel) (by decide +kernel)
  · exact via_index 3 5 11 (by decide +kernel) (by decide +kernel)
  · exact via_index 2 7 17 (by decide +kernel) (by decide +kernel)
  · exact via_index 3 7 17 (by decide +kernel) (by decide +kernel)
  · exact via_index 4 7 17 (by decide +kernel) (by decide +kernel)
  · exact via_index 2 10 29 (by decide +kernel) (by decide +kernel)
  · exact via_index 4 9 23 (by decide +kernel) (by decide +kernel)
  · exact via_index 3 11 31 (by decide +kernel) (by decide +kernel)
  · exact via_index 2 13 41 (by decide +kernel) (by decide +kernel)
  · exact via_index 3 13 41 (by decide +kernel) (by decide +kernel)
  · exact via_index 5 12 37 (by decide +kernel) (by decide +kernel)
  · exact via_index 3 15 47 (by decide +kernel) (by decide +kernel)
  · exact via_index 2 17 59 (by decide +kernel) (by decide +kernel)
  · exact via_index 5 15 47 (by decide +kernel) (by decide +kernel)
  · exact via_index 3 18 61 (by decide +kernel) (by decide +kernel)
  · exact via_index 2 20 71 (by decide +kernel) (by decide +kernel)
  · exact via_index 5 18 61 (by decide +kernel) (by decide +kernel)
  · exact via_index 3 21 73 (by decide +kernel) (by decide +kernel)
  · exact via_index 4 21 73 (by decide +kernel) (by decide +kernel)
  · exact via_index 3 23 83 (by decide +kernel) (by decide +kernel)
  · exact via_index 4 23 83 (by decide +kernel) (by decide +kernel)
  · exact via_index 2 26 101 (by decide +kernel) (by decide +kernel)
  · exact via_index 3 26 101 (by decide +kernel) (by decide +kernel)
  · exact via_index 2 28 107 (by decide +kernel) (by decide +kernel)
  · exact via_index 3 28 107 (by decide +kernel) (by decide +kernel)
  · exact via_index 4 28 107 (by decide +kernel) (by decide +kernel)
  · exact via_index 5 28 107 (by decide +kernel) (by decide +kernel)
  · exact via_index 4 30 113 (by decide +kernel) (by decide +kernel)
  · exact via_index 2 33 137 (by decide +kernel) (by decide +kernel)
  · exact via_index 8 28 107 (by decide +kernel) (by norm_num [Nat.factorial])
  · exact via_index 2 35 149 (by decide +kernel) (by decide +kernel)
  · exact via_index 4 34 139 (by decide +kernel) (by decide +kernel)
  · exact via_index 3 36 151 (by decide +kernel) (by decide +kernel)
  · exact via_index 3 37 157 (by decide +kernel) (by decide +kernel)
  · exact via_index 4 37 157 (by decide +kernel) (by decide +kernel)
  · exact via_index 3 39 167 (by decide +kernel) (by decide +kernel)
  · exact via_index 2 41 179 (by decide +kernel) (by decide +kernel)
  · exact via_index 4 40 173 (by decide +kernel) (by decide +kernel)
  · exact via_index 2 43 191 (by decide +kernel) (by decide +kernel)
  · exact via_index 3 43 191 (by decide +kernel) (by decide +kernel)
  · exact via_index 2 45 197 (by decide +kernel) (by decide +kernel)
  · exact via_index 5 43 191 (by decide +kernel) (by decide +kernel)
  · exact via_index 5 44 193 (by decide +kernel) (by decide +kernel)
  · exact via_index 4 46 199 (by decide +kernel) (by decide +kernel)
  · exact via_index 2 49 227 (by decide +kernel) (by decide +kernel)
  · exact via_index 3 49 227 (by decide +kernel) (by decide +kernel)
  · exact via_index 4 49 227 (by decide +kernel) (by decide +kernel)
  · exact via_index 2 52 239 (by decide +kernel) (by decide +kernel)
  · exact via_index 4 51 233 (by decide +kernel) (by decide +kernel)
  · exact via_index 4 52 239 (by decide +kernel) (by decide +kernel)
  · exact via_index 3 54 251 (by decide +kernel) (by decide +kernel)
  · exact via_index 3 55 257 (by decide +kernel) (by decide +kernel)
  · exact via_index 2 57 269 (by decide +kernel) (by decide +kernel)
  · exact via_index 6 54 251 (by decide +kernel) (by norm_num [Nat.factorial])
  · exact via_index 3 58 271 (by decide +kernel) (by decide +kernel)
  · exact via_index 2 60 281 (by decide +kernel) (by decide +kernel)
  · exact via_index 7 56 263 (by decide +kernel) (by norm_num [Nat.factorial])

lemma accumulate (f u v : ℕ → ℕ) {h K : ℕ} (hle : h ≤ K)
    (hs : ∀ j, h ≤ j → j < K → f (j+1) ≤ u j + v j) :
    f K + ∑ j ∈ Ico h K, f j ≤
      f h + (∑ j ∈ Ico h K, u j) + ∑ j ∈ Ico h K, v j := by
  induction K, hle using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hi := ih (fun j hj hjk => hs j hj (by omega))
    have he := hs k hk (by omega)
    rw [sum_Ico_succ_top hk, sum_Ico_succ_top hk, sum_Ico_succ_top hk]
    omega

lemma block_bound (s : Finset ℕ) (K : ℕ → ℕ) (h T : ℕ)
    (f u v : ℕ → ℕ → ℕ)
    (hstart : 4 * (∑ n ∈ s, f n h) ≤ T ^ 4)
    (hle : ∀ n ∈ s, h ≤ K n)
    (hstep : ∀ n ∈ s, ∀ j, h ≤ j → j < K n → f n (j+1) ≤ u n j + v n j)
    (hu : 4 * (∑ n ∈ s, ∑ j ∈ Ico h (K n), u n j) <
      T ^ 4 + 4 * (∑ n ∈ s, ∑ j ∈ Ico h (K n), f n j))
    (hv : 2 * (∑ n ∈ s, ∑ j ∈ Ico h (K n), v n j) ≤ T ^ 4) :
    ∀ n ∈ s, f n (K n) < T ^ 4 := by
  have ha := sum_le_sum (s := s) (fun n hn =>
    accumulate (f n) (u n) (v n) (hle n hn) (hstep n hn))
  simp only [sum_add_distrib] at ha
  intro n hn
  have ht : f n (K n) ≤ ∑ m ∈ s, f m (K m) :=
    single_le_sum (f := fun m => f m (K m)) (fun _ _ => Nat.zero_le _) hn
  omega

lemma starting_cost (r T : ℕ) (f : ℕ → ℕ → ℕ)
    (hf : ∀ n j, f n j ≤ j ^ 4) :
    4 * (∑ n ∈ Ico (r^2) ((r+1)^2), f n (T / (r.sqrt+2))) ≤ T ^ 4 := by
  let h := T / (r.sqrt+2)
  have ht : h * (r.sqrt+2) ≤ T := Nat.div_mul_le_self _ _
  have hb : 4 * (2*r + 1) ≤ (r.sqrt + 2)^4 := by
    have hs := Nat.lt_succ_sqrt' r
    simp only [Nat.succ_eq_add_one] at hs
    nlinarith [Nat.zero_le (r.sqrt ^ 3), Nat.zero_le (r.sqrt ^ 4)]
  have hcard : (Ico (r ^ 2) ((r+1)^2)).card = 2*r+1 := by
    rw [Nat.card_Ico, show (r+1)^2 = 2*r+1 + r^2 by ring]
    omega
  calc
    _ ≤ 4 * (∑ _n ∈ Ico (r^2) ((r+1)^2), h ^ 4) :=
      Nat.mul_le_mul_left _ (sum_le_sum (fun n _ => hf n h))
    _ = (4 * (2*r+1)) * h ^ 4 := by rw [sum_const, hcard, smul_eq_mul, mul_assoc]
    _ ≤ (r.sqrt+2)^4 * h ^ 4 := Nat.mul_le_mul_right _ hb
    _ = (h * (r.sqrt+2))^4 := by rw [mul_comm, mul_pow]
    _ ≤ T^4 := Nat.pow_le_pow_left ht _

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a233206.main := by
  intro hu hv z hz
  by_cases hb : z < 64
  · exact first_cases z hz hb
  let r := z.sqrt
  have hr : 8 ≤ r := Nat.le_sqrt.mpr (by omega)
  let T := r^2 / 2 - 1
  let h := T / (r.sqrt + 2)
  let W := Ico (r^2) ((r+1)^2)
  let K := fun n : ℕ => n/2-1
  let X := fun n j : ℕ => (j+2).factorial + prime (n-(j+2))
  let A := fun n j : ℕ => ∀ i < j, ∃ a b : ℕ, i+2 < a ∧ a ≤ b ∧ X n i = a*b
  let U := fun n j : ℕ => ∃ d : ℕ, d.Prime ∧ j+2 < d ∧ d^3 ≤ X n j ∧ d ∣ X n j
  let V := fun n j : ℕ => ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ j+2 < a ∧
      a ≤ b ∧ b < a^2 ∧ X n j = a*b
  let f := fun n j : ℕ => if A n j then j^4 else 0
  let u := fun n j : ℕ => if A n j ∧ U n j then (j+1)^4 else 0
  let v := fun n j : ℕ => if A n (j-j/8) ∧ V n j then (j+1)^4 else 0
  have hzW : z ∈ W :=
    mem_Ico.mpr ⟨by simpa only [sq] using Nat.sqrt_le z, Nat.lt_succ_sqrt' z⟩
  have hlo : ∀ n ∈ W, T ≤ K n := by
    intro n hn
    have hle := (mem_Ico.mp hn).1
    dsimp only [T, K]
    omega
  have hcost : 4 * (∑ n ∈ W, f n h) ≤ T^4 := by
    apply starting_cost r T f
    intro n j
    dsimp only [f]
    split <;> omega
  have hs : ∀ n ∈ W, ∀ j, h ≤ j → j < K n → f n (j+1) ≤ u n j + v n j := by
    intro n _ j _ hj
    dsimp only [K] at hj
    dsimp only [f, u, v]
    by_cases ha : A n (j+1)
    · rw [if_pos ha]
      have hp : A n j := fun i hi => ha i (by omega)
      by_cases hd : U n j
      · rw [if_pos ⟨hp, hd⟩]
        omega
      have hvj : V n j := by
        obtain ⟨a,b,ha',hab,he⟩ := ha j (by omega)
        have hnp : ¬(X n j).Prime := by
          rw [he]
          exact Nat.not_prime_mul (by omega) (by omega)
        apply (sieve_dichotomy (k := j+2) (m := n-(j+2)) (by omega) (by omega) ?_).resolve_left hnp
        exact fun d dp dk dc dd => hd ⟨d,dp,dk,dc,dd⟩
      have hshort : A n (j-j/8) := fun i hi => hp i (by omega)
      rw [if_pos (show A n (j-j/8) ∧ V n j from ⟨hshort, hvj⟩)]
      omega
    · rw [if_neg ha]
      exact Nat.zero_le _
  have hle : ∀ n ∈ W, h ≤ K n := fun n hn => (Nat.div_le_self _ _).trans (hlo n hn)
  have hf := block_bound W K h T f u v hcost hle hs (hu r hr) (hv r hr) z hzW
  by_contra hnone
  have hrun : A z (K z) := by
    intro i hi
    dsimp only [K] at hi
    have hn : ¬(X z i).Prime := fun hpr =>
      hnone ⟨i+2,z-(i+2),by omega,by omega,by omega,hpr⟩
    obtain ⟨a,b,_,ha,hab,hx⟩ :=
      large_pair (k := i+2) (m := z-(i+2)) (by omega) (by omega) hn
    exact ⟨a,b,ha,hab,hx⟩
  dsimp only [f] at hf
  rw [if_pos hrun] at hf
  exact (not_lt.mpr (Nat.pow_le_pow_left (hlo z hzW) 4)) hf

end OMA.R_oeis_a233206_R2
