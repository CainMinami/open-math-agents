import OMAReductions.R_Erdos409_erdos_409_variants_sigma_prime_termination_R1_H2_R1_H1_R2
import Mathlib

-- Credit: @kumagi
/-!
For a composite orbit, failure of cubic growth forces arbitrarily long
strings of distinct-prime semiprimes with p < q < p². Their dynamics is
a recurrence on prime pairs. The two conditions below do not ask for a
terminal prime. Both would be necessary because a prime is a fixed point.
-/

namespace OMA.R_Erdos409_erdos_409_variants_sigma_prime_termination_R1_H2_R1_H1_R2_H1_R1

open Finset
open scoped ArithmeticFunction.sigma

/-- Arbitrarily small cubic ratios along the orbit, without any uniformity in n. -/
def H1 : Prop := ∀ n : ℕ, 300 < n → Odd n → IsSquare n →
  ∀ B : ℕ, 0 < B → ∃ t : ℕ, 0 < t ∧
    (fun m => σ 1 m - 1)^[B*t] n < t^3

/-- A bound depending only on the starting square for balanced prime-pair
chains whose first product is reachable. Later pairs use no divisor sums. -/
def H2 : Prop := ∀ n : ℕ, 300 < n → Odd n → IsSquare n →
  ∃ L : ℕ, ∀ i : ℕ, ¬ ∃ p q : ℕ → ℕ,
    (fun m => σ 1 m - 1)^[i] n = p 0 * q 0 ∧
    (∀ j ≤ L, (p j).Prime ∧ (q j).Prime ∧ 7 ≤ p j ∧ p j < q j ∧ q j < p j ^ 2) ∧
    (∀ j < L, p (j+1) * q (j+1) + 1 = (p j + 1) * (q j + 1))

lemma advance {n q : ℕ} (h : 1 < q) (hlt : q < n) (hd : q ∣ n) :
    n + q ≤ σ 1 n - 1 := by
  have sub : ({1,q,n} : Finset ℕ) ⊆ n.divisors := by
    intro d hmem
    rw [Nat.mem_divisors]
    simp only [mem_insert, mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl <;> simp_all <;> omega
  have hs := sum_le_sum_of_subset_of_nonneg (f := fun d : ℕ => d) sub
    (fun _ _ _ => Nat.zero_le _)
  rw [ArithmeticFunction.sigma_one_apply]
  rw [sum_insert (by simp; omega), sum_insert (by simp; omega), sum_singleton] at hs
  omega

lemma factors {n : ℕ} (hn : 300 < n) (hc : ¬ n.Prime) :
    let p := n.minFac
    let q := n / p
    p.Prime ∧ p ≤ q ∧ n = p*q ∧ n + q ≤ σ 1 n - 1 := by
  have hp := Nat.minFac_prime (show n ≠ 1 by omega)
  have ht := hp.two_le
  have hq := Nat.minFac_le_div (by omega : 0 < n) hc
  have eq := Nat.mul_div_cancel' (Nat.minFac_dvd n)
  refine ⟨hp, hq, eq.symm, advance (by omega) ?_ ⟨n.minFac, by rw [mul_comm,eq]⟩⟩
  have hh := Nat.mul_le_mul_right (n / n.minFac) ht
  omega

/-- A least factor at most the cube root gives at least k² extra
when the current term is at least k³. -/
lemma jump {n k : ℕ} (hn : 300 < n) (hc : ¬ n.Prime)
    (hs : n.minFac ^ 3 ≤ n) (hk : k^3 ≤ n) :
    n + k^2 ≤ σ 1 n - 1 := by
  obtain ⟨hp, _, eq, inc⟩ := factors hn hc
  refine le_trans (Nat.add_le_add_left ?_ n) inc
  by_cases h : k ≤ n.minFac
  · apply le_trans (Nat.pow_le_pow_left h 2)
    apply le_of_mul_le_mul_left _ hp.pos
    rw [← eq, ← pow_succ']
    exact hs
  · by_contra! hq
    have hlt : n.minFac * (n / n.minFac) < k * k^2 := by gcongr; omega
    rw [← eq, ← pow_succ'] at hlt
    exact (not_lt_of_ge hk) hlt

lemma prime_step {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h : p < q) :
    σ 1 (p*q) - 1 + 1 = (p+1)*(q+1) := by
  have val (r : ℕ) (hr : r.Prime) : σ 1 r = r+1 := by
    simpa [sum_range_succ, add_comm] using
      (ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) hr)
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
    ((Nat.coprime_primes hp hq).mpr h.ne), val p hp, val q hq]
  exact Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (by positivity))

lemma balanced {n : ℕ} (hn : 300 < n) (hc : ¬ n.Prime)
    (hs : n < n.minFac ^ 3) (ht : σ 1 n - 1 < (σ 1 n - 1).minFac ^ 3) :
    let p := n.minFac
    let q := n / p
    p.Prime ∧ q.Prime ∧ 7 ≤ p ∧ p < q ∧ q < p^2 := by
  obtain ⟨hp,hq,eq,inc⟩ := factors hn hc
  have h7 : 7 ≤ n.minFac := by
    by_contra! h
    have := Nat.pow_le_pow_left (show n.minFac ≤ 6 by omega) 3
    omega
  have lt : n / n.minFac < n.minFac^2 := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le n.minFac)
    rw [← eq, ← pow_succ']
    exact hs
  have prime : (n / n.minFac).Prime := by
    by_contra h
    have hd := dvd_trans (Nat.minFac_dvd (n / n.minFac))
      (Nat.div_dvd_of_dvd (Nat.minFac_dvd n))
    have hf := Nat.minFac_le_of_dvd
      (Nat.minFac_prime (show n / n.minFac ≠ 1 by omega)).two_le hd
    exact (not_le.mpr lt) ((Nat.pow_le_pow_left hf 2).trans (Nat.minFac_sq_le_self (by omega) h))
  refine ⟨hp, prime, h7, hq.lt_of_ne ?_, lt⟩
  intro he
  have es : n = n.minFac^2 := by rw [← he] at eq; simpa [sq] using eq
  have sqstep : σ 1 n - 1 = n.minFac * (n.minFac+1) := by
    have hv := ArithmeticFunction.sigma_one_apply_prime_pow (i := 2) hp
    rw [← es] at hv
    simp only [sum_range_succ, sum_range_zero, pow_zero, pow_one] at hv
    rw [hv, mul_add, mul_one, ← sq]
    omega
  have hd : 2 ∣ σ 1 n - 1 := by
    rw [sqstep]
    rcases Nat.even_or_odd n.minFac with h | h
    · exact dvd_mul_of_dvd_left (even_iff_two_dvd.mp h) _
    · exact dvd_mul_of_dvd_right (even_iff_two_dvd.mp h.add_one) _
  have := Nat.pow_le_pow_left (Nat.minFac_le_of_dvd (by decide : 2 ≤ 2) hd) 3
  omega


lemma fixed_tail {n r : ℕ} (hr : ((fun m => σ 1 m - 1)^[r] n).Prime)
    {j : ℕ} (hj : r ≤ j) :
    (fun m => σ 1 m - 1)^[j] n = (fun m => σ 1 m - 1)^[r] n := by
  let F := fun m => σ 1 m - 1
  have h : F (F^[r] n) = F^[r] n := by
    have e : σ 1 (F^[r] n) = F^[r] n + 1 := by
      simpa [sum_range_succ, add_comm] using
        (ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) hr)
    change σ 1 (F^[r] n) - 1 = _
    rw [e, Nat.add_sub_cancel]
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [add_comm, Function.iterate_add_apply]
  exact Function.iterate_fixed h d

/-- Conversely termination entails both conditions. The chain obstruction
applies even though only the first product was required to be reachable. -/
theorem necessary (h :
    OMA.R_Erdos409_erdos_409_variants_sigma_prime_termination_R1_H2_R1_H1_R2.H1) :
    H1 ∧ H2 := by
  constructor
  · intro n hn ho hs B hB
    obtain ⟨r,hr⟩ := h n hn ho hs
    let a := (fun m => σ 1 m - 1)^[r] n
    let t := r+a+1
    have ht : r ≤ B*t := (show r ≤ t by dsimp [t]; omega).trans
      (Nat.le_mul_of_pos_left _ hB)
    refine ⟨t, by dsimp [t]; omega, ?_⟩
    rw [fixed_tail hr ht]
    exact lt_of_lt_of_le (show a < t by dsimp [t]; omega) (Nat.le_self_pow (by decide) t)
  · intro n hn ho hs
    obtain ⟨r,hr⟩ := h n hn ho hs
    refine ⟨r, ?_⟩
    rintro i ⟨p,q,hi,hp,he⟩
    have reach (j : ℕ) (hj : j ≤ r) :
        (fun m => σ 1 m - 1)^[i+j] n = p j * q j := by
      induction j with
      | zero => exact hi
      | succ j ih =>
        rw [← add_assoc, Function.iterate_succ_apply', ih (by omega)]
        obtain ⟨h₁,h₂,_,lt,_⟩ := hp j (by omega)
        exact Nat.add_right_cancel ((prime_step h₁ h₂ lt).trans (he j hj).symm)
    have e := reach r le_rfl
    rw [fixed_tail hr (Nat.le_add_left r i)] at e
    obtain ⟨h₁,h₂,_⟩ := hp r le_rfl
    exact Nat.not_prime_of_mul_eq e.symm h₁.ne_one h₂.ne_one hr


/-- If each block of width W has one cube-root jump then four blocks
suffice to increase an integer lower bound on the cube root by one. -/
lemma cubic (a : ℕ → ℕ) (W : ℕ) (start : 300 < a 0)
    (monoA : Monotone a)
    (step : ∀ i k : ℕ, k^3 ≤ a i → a i + k^2 ≤ a (i+W)) (t : ℕ) :
    (6+t)^3 ≤ a (4*W*t) := by
  induction t with
  | zero => simp only [mul_zero, add_zero]; omega
  | succ t ih =>
    let b := 4*W*t
    let k := 6+t
    have rep (r : ℕ) : a b + r*k^2 ≤ a (b+W*r) := by
      induction r with
      | zero => simp
      | succ r hr =>
        rw [Nat.succ_mul, ← add_assoc, Nat.mul_succ, ← add_assoc]
        exact (Nat.add_le_add_right hr _).trans
          (step _ _ (ih.trans (monoA (Nat.le_add_right b _))))
    have h : (k+1)^3 ≤ k^3 + 4*k^2 := by
      have hk : 6 ≤ k := Nat.le_add_right _ _
      nlinarith [Nat.mul_le_mul_right k hk]
    have hh := rep 4
    rw [mul_comm W 4] at hh
    rw [← add_assoc, Nat.mul_succ]
    exact h.trans ((Nat.add_le_add_right ih _).trans hh)

theorem main : H1 → H2 →
    OMA.R_Erdos409_erdos_409_variants_sigma_prime_termination_R1_H2_R1_H1_R2.H1 := by
  intro slow finite n hn ho hs
  obtain ⟨L, hL⟩ := finite n hn ho hs
  let a := fun i : ℕ => (fun m => σ 1 m - 1)^[i] n
  change ∃ i, (a i).Prime
  by_contra! never
  have step (i : ℕ) : a (i+1) = σ 1 (a i) - 1 := Function.iterate_succ_apply' _ _ _
  have inc (i : ℕ) (h : 300 < a i) : a i ≤ a (i+1) := by
    rw [step]
    exact (Nat.le_add_right _ _).trans (factors h (never i)).2.2.2
  have large (i : ℕ) : 300 < a i := by
    induction i with
    | zero => exact hn
    | succ i ih => exact ih.trans_le (inc i ih)
  have ma := monotone_nat_of_le_succ fun i => inc i (large i)
  have window (i : ℕ) : ∃ j < L+2, (a (i+j)).minFac ^ 3 ≤ a (i+j) := by
    by_contra! small
    let p := fun j => (a (i+j)).minFac
    let q := fun j => a (i+j) / p j
    have prod (j) : a (i+j) = p j * q j := (factors (large _) (never _)).2.2.1
    have good (j) (hj : j ≤ L) : (p j).Prime ∧ (q j).Prime ∧
        7 ≤ p j ∧ p j < q j ∧ q j < p j ^ 2 := by
      refine balanced (large _) (never _) (small j (by omega)) ?_
      rw [← step, add_assoc]
      exact small (j+1) (by omega)
    refine hL i ⟨p, q, prod 0, good, ?_⟩
    intro j hj
    obtain ⟨hp,hq,_,hlt,_⟩ := good j hj.le
    rw [← prod, ← add_assoc, step, prod j]
    exact prime_step hp hq hlt
  have grow (i k : ℕ) (hk : k^3 ≤ a i) : a i + k^2 ≤ a (i+(L+2)) := by
    obtain ⟨j,hj,hf⟩ := window i
    have ab := ma (Nat.le_add_right i j)
    have h := jump (large _) (never _) hf (hk.trans ab)
    rw [← step] at h
    exact (Nat.add_le_add_right ab _).trans (h.trans (ma (by omega)))
  obtain ⟨t,_,ht⟩ := slow n hn ho hs (4*(L+2)) (by positivity)
  exact (not_lt_of_ge ((Nat.pow_le_pow_left (Nat.le_add_left t 6) 3).trans
    (cubic a (L+2) hn ma grow t))) ht

end OMA.R_Erdos409_erdos_409_variants_sigma_prime_termination_R1_H2_R1_H1_R2_H1_R1

