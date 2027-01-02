import OMAStatements.S_oeis_a144127
import Mathlib

-- Credit: @kumagi
-- Source: https://oeis.org/A144127
-- Odd-input polynomial and conditional observation by Charles R Greathouse IV.
-- The large prime divisor criterion concerns cumulative products.

namespace OMA.R_oeis_a144127_R2

open Finset

/-- Sharp uniform lower bound on the prime factors after filtering at five. -/
def H1 : Prop := ∀ m p : ℕ, m%5 ≠ 2 → p.Prime →
    p ∣ (924*m^6 + 2772*m^5 + 3150*m^4 + 1680*m^3 + 420*m^2 + 42*m + 1) → 37 ≤ p

/-- A question about growth of the greatest prime factor of a product.
No individual factor is required to be prime in the hypothesis. -/
def H2 : Prop := ∀ B : ℕ, ∃ N p : ℕ, B < N ∧ p.Prime ∧ 25*N^6 < p ∧
    p ∣ ∏ m ∈ (range (N+1)).filter (fun j => j%5 ≠ 2),
      (924*m^6 + 2772*m^5 + 3150*m^4 + 1680*m^3 + 420*m^2 + 42*m + 1)

lemma reduceMod (p m : ℕ) :
    p ∣ (924*m^6 + 2772*m^5 + 3150*m^4 + 1680*m^3 + 420*m^2 + 42*m + 1) ↔ p ∣
      (924*(m%p)^6 + 2772*(m%p)^5 + 3150*(m%p)^4 + 1680*(m%p)^3 + 420*(m%p)^2 + 42*(m%p) + 1) := by
  have h : m ≡ m%p [MOD p] := (Nat.mod_modEq m p).symm
  have hm : (924*m^6 + 2772*m^5 + 3150*m^4 + 1680*m^3 + 420*m^2 + 42*m + 1) ≡
      (924*(m%p)^6 + 2772*(m%p)^5 + 3150*(m%p)^4 + 1680*(m%p)^3 + 420*(m%p)^2 + 42*(m%p) + 1) [MOD p] := by
    exact ((((((h.pow 6).mul_left 924).add ((h.pow 5).mul_left 2772)).add
      ((h.pow 4).mul_left 3150)).add ((h.pow 3).mul_left 1680) |>.add
      ((h.pow 2).mul_left 420) |>.add (h.mul_left 42) |>.add_right 1))
  exact hm.dvd_iff dvd_rfl

lemma atFive (m : ℕ) : 5 ∣ (924*m^6 + 2772*m^5 + 3150*m^4 + 1680*m^3 + 420*m^2 + 42*m + 1) ↔ m%5 = 2 := by
  rw [reduceMod]
  have r : m%5 < 5 := Nat.mod_lt _ (by decide)
  generalize m%5 = j at *
  interval_cases j <;> decide

set_option maxHeartbeats 800000 in
theorem localBound : H1 := by
  intro m p h hp dv
  by_contra! lt
  have table : ∀ q : Fin 37, (q:ℕ).Prime → (q:ℕ) ≠ 5 →
      ∀ i : Fin q.val, ¬ (q:ℕ) ∣
        (924*(i:ℕ)^6 + 2772*(i:ℕ)^5 + 3150*(i:ℕ)^4 + 1680*(i:ℕ)^3 + 420*(i:ℕ)^2 + 42*(i:ℕ) + 1) := by
    decide
  have ne : p ≠ 5 := by
    rintro rfl
    exact h ((atFive m).mp dv)
  exact table ⟨p,lt⟩ hp ne ⟨m%p,Nat.mod_lt _ hp.pos⟩ ((reduceMod _ _).mp dv)

lemma sharp : 37 ∣ (924*(4:ℕ)^6 + 2772*(4:ℕ)^5 + 3150*(4:ℕ)^4 + 1680*(4:ℕ)^3 + 420*(4:ℕ)^2 + 42*(4:ℕ) + 1) := by decide

lemma oddFormula (m : ℕ) :
    16 * (((924*m^6 + 2772*m^5 + 3150*m^4 + 1680*m^3 + 420*m^2 + 42*m + 1) : ℕ) : ℤ) =
      231*((2*m+1:ℕ):ℤ)^6 - 315*((2*m+1:ℕ):ℤ)^4 + 105*((2*m+1:ℕ):ℤ)^2 - 5 := by
  push_cast
  ring

lemma growth {m N : ℕ} (hm : m ≤ N) : (924*m^6 + 2772*m^5 + 3150*m^4 + 1680*m^3 + 420*m^2 + 42*m + 1) ≤
    (924*N^6 + 2772*N^5 + 3150*N^4 + 1680*N^3 + 420*N^2 + 42*N + 1) := by gcongr

lemma envelope {N : ℕ} (h : 8065 ≤ N) :
    (924*N^6 + 2772*N^5 + 3150*N^4 + 1680*N^3 + 420*N^2 + 42*N + 1) ≤ 925*N^6 := by
  have le (i : ℕ) (hi : i ≤ 5) : N^i ≤ N^5 :=
    Nat.pow_le_pow_right (by omega) hi
  have lo : 8065*N^5 ≤ N^6 := by
    rw [pow_succ N 5,mul_comm]
    exact Nat.mul_le_mul_left _ h
  have one : 1 ≤ N^5 := by simpa using le 0 (by decide)
  linarith only [le 4 (by decide),le 3 (by decide),le 2 (by decide),le 1 (by decide),one,lo]

/-- A prime divisor above the threshold forces a prime value, since
any nontrivial cofactor would be at least 37. -/
theorem largeDivisor (sieve : H1) {N p : ℕ} (h : 8065 ≤ N) (hp : p.Prime)
    (big : 25*N^6 < p) (dv : p ∣ ∏ m ∈ (range (N+1)).filter (fun j => j%5 ≠ 2),
      (924*m^6 + 2772*m^5 + 3150*m^4 + 1680*m^3 + 420*m^2 + 42*m + 1)) :
    ∃ m : ℕ, m ≤ N ∧ p = (924*m^6 + 2772*m^5 + 3150*m^4 + 1680*m^3 + 420*m^2 + 42*m + 1) := by
  obtain ⟨m,hm,d⟩ := (hp.prime.dvd_finsetProd_iff _).mp dv
  obtain ⟨r,good⟩ := mem_filter.mp hm
  have le := Nat.le_of_lt_succ (mem_range.mp r)
  refine ⟨m,le,?_⟩
  obtain ⟨u,eu⟩ := d
  by_cases one : u = 1
  · rw [eu,one,mul_one]
  obtain ⟨q,hq,dq⟩ := Nat.exists_prime_and_dvd one
  have lq := sieve m q good hq (eu.symm ▸ dvd_mul_of_dvd_right dq p)
  have pu : 0 < u := by
    by_contra! z
    rw [show u=0 by omega,mul_zero] at eu
    omega
  have lower := Nat.mul_le_mul_left p (lq.trans (Nat.le_of_dvd pu dq))
  have hi := (growth le).trans (envelope h)
  rw [eu] at hi
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a144127.main := by
  intro sieve hyp
  refine Set.infinite_iff_exists_gt.mpr ?_
  intro B
  obtain ⟨N,p,h,hp,big,dv⟩ := hyp (B+8065)
  obtain ⟨m,_,e⟩ := largeDivisor sieve (by omega) hp big dv
  have : N ≤ N^6 := Nat.le_pow (by decide)
  exact ⟨p,⟨hp,2*m+1,by rw [e]; exact oddFormula m⟩,by omega⟩

lemma recover {p n : ℕ} (e : 16*(p:ℤ) =
    231*(n:ℤ)^6 - 315*(n:ℤ)^4 + 105*(n:ℤ)^2 - 5) :
    ∃ m : ℕ, p = (924*m^6 + 2772*m^5 + 3150*m^4 + 1680*m^3 + 420*m^2 + 42*m + 1) := by
  rcases Nat.even_or_odd n with ⟨m,rfl⟩|⟨m,rfl⟩
  · push_cast at e
    have t : 16*(p:ℤ)+5 = 2*(7392*(m:ℤ)^6-2520*(m:ℤ)^4+210*(m:ℤ)^2) := by
      linear_combination e
    omega
  refine ⟨m,?_⟩
  have eq := e.trans (oddFormula m).symm
  omega

theorem necessary (h : type_of% @OMA.S_oeis_a144127.main) : H2 := by
  intro B
  obtain ⟨p,⟨hp,n,en⟩,hi⟩ := Set.infinite_iff_exists_gt.mp h
    ((924*B^6 + 2772*B^5 + 3150*B^4 + 1680*B^3 + 420*B^2 + 42*B + 1) + 5)
  obtain ⟨m,e⟩ := recover en
  have good : m%5 ≠ 2 := by
    intro bad
    have d := (atFive m).mpr bad
    rw [← e] at d
    have := (Nat.prime_dvd_prime_iff_eq (by decide) hp).mp d
    omega
  refine ⟨m,p,?_,hp,by omega,?_⟩
  · by_contra! le
    have := growth le
    omega
  apply dvd_trans (dvd_of_eq e)
  exact dvd_prod_of_mem _ (mem_filter.mpr ⟨mem_range.mpr (by omega),good⟩)

theorem equivalence : (type_of% @OMA.S_oeis_a144127.main) ↔ H2 :=
  ⟨necessary,main localBound⟩

/-- Integral Bezout certificate for the sextic and its derivative.
At every surviving prime the derivative is invertible. -/
lemma simple {m p : ℕ} (h : m%5 ≠ 2) (hp : p.Prime)
    (hd : p ∣ (924*m^6 + 2772*m^5 + 3150*m^4 + 1680*m^3 + 420*m^2 + 42*m + 1)) :
    p.Coprime (5544*m^5 + 13860*m^4 + 12600*m^3 + 5040*m^2 + 840*m + 42) := by
  have hi := localBound _ _ h hp hd
  apply hp.coprime_iff_not_dvd.mpr
  intro e
  have iden :
      (1540*m^5 + 3850*m^4 + 3402*m^3 + 1253*m^2 + 171*m + 5) *
      (5544*m^5 + 13860*m^4 + 12600*m^3 + 5040*m^2 + 840*m + 42) =
      (9240*m^4 + 18480*m^3 + 12222*m^2 + 2982*m + 200) *
      (924*m^6 + 2772*m^5 + 3150*m^4 + 1680*m^3 + 420*m^2 + 42*m + 1) + 10 := by ring
  have d := dvd_mul_of_dvd_right e (1540*m^5 + 3850*m^4 + 3402*m^3 + 1253*m^2 + 171*m + 5)
  rw [iden] at d
  have bad := (Nat.dvd_add_right (dvd_mul_of_dvd_right hd _)).mp d
  have := Nat.le_of_dvd (by decide : 0 < 10) bad
  omega

lemma digit {p a b : ℕ} (hp : p.Prime) (h : p.Coprime b) :
    ∃! i : Fin p, p ∣ a + b*i.val := by
  let g : Fin p → Fin p := fun i => ⟨(a+b*i.val)%p,Nat.mod_lt _ hp.pos⟩
  have inj : Function.Injective g := by
    intro i j e
    have he : a+b*i.val ≡ a+b*j.val [MOD p] := congrArg Fin.val e
    have u := Nat.ModEq.cancel_left_of_coprime h (Nat.ModEq.add_left_cancel' a he)
    exact Fin.ext (by simpa [Nat.ModEq,Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] using u)
  obtain ⟨i,e⟩ := (Finite.injective_iff_surjective.mp inj) ⟨0,hp.pos⟩
  refine ⟨i,Nat.dvd_iff_mod_eq_zero.mpr (congrArg Fin.val e),?_⟩
  intro j hj
  apply inj
  rw [e]
  exact Fin.ext (Nat.dvd_iff_mod_eq_zero.mp hj)

/-- A root modulo d lifts in exactly one way to a root modulo d*p
when p divides d. This includes every prime power lift after the 5-filter. -/
theorem uniqueLift {m p d : ℕ} (h : m%5 ≠ 2) (hp : p.Prime)
    (pos : 0 < d) (pd : p ∣ d) (hd : d ∣ (924*m^6 + 2772*m^5 + 3150*m^4 + 1680*m^3 + 420*m^2 + 42*m + 1)) :
    ∃! i : Fin p, d*p ∣
      (924*(m+d*i.val)^6 + 2772*(m+d*i.val)^5 + 3150*(m+d*i.val)^4 + 1680*(m+d*i.val)^3 + 420*(m+d*i.val)^2 + 42*(m+d*i.val) + 1) := by
  let b := (5544*m^5 + 13860*m^4 + 12600*m^3 + 5040*m^2 + 840*m + 42)
  have cop : p.Coprime b := simple h hp (pd.trans hd)
  obtain ⟨a,ha⟩ := hd
  have eq (i : Fin p) : d*p ∣
      (924*(m+d*i.val)^6 + 2772*(m+d*i.val)^5 + 3150*(m+d*i.val)^4 + 1680*(m+d*i.val)^3 + 420*(m+d*i.val)^2 + 42*(m+d*i.val) + 1) ↔ p ∣ a + b*i.val := by
    let y := d*i.val
    let t := 13860*m^4 + 18480*m^3*y + 27720*m^3 + 13860*m^2*y^2 + 27720*m^2*y +
      18900*m^2 + 5544*m*y^3 + 13860*m*y^2 + 12600*m*y + 5040*m +
      924*y^4 + 2772*y^3 + 3150*y^2 + 1680*y + 420
    have expansion :
        (924*(m+d*i.val)^6 + 2772*(m+d*i.val)^5 + 3150*(m+d*i.val)^4 + 1680*(m+d*i.val)^3 + 420*(m+d*i.val)^2 + 42*(m+d*i.val) + 1) =
        d*(a + b*i.val) + (d*d)*(i.val^2*t) := by
      rw [mul_add d a,← ha]
      unfold b t y
      ring
    rw [expansion,Nat.dvd_add_left (dvd_mul_of_dvd_left (Nat.mul_dvd_mul_left d pd) _)]
    exact Nat.mul_dvd_mul_iff_left pos
  simp_rw [eq]
  exact digit hp cop

/-- A general construction for congruence-preserving maps. At each
step replace m by m + K f(m)^2. The new value retains all old prime
divisors and the extra quotient is 1 modulo f(m). -/
theorem forceFactors (f : ℕ → ℕ) (large : ∀ i, i < f i)
    (compat : ∀ a b d, a ≡ b [MOD d] → f a ≡ f b [MOD d])
    (K : ℕ) (hk : 0 < K) (r : ℕ) :
    ∃ m : ℕ, 0 < m ∧ K ∣ m ∧ r ≤ (f m).primeFactors.card := by
  induction r with
  | zero => exact ⟨K,hk,dvd_rfl,Nat.zero_le _⟩
  | succ r ih =>
    obtain ⟨m,hm,dv,hc⟩ := ih
    let n := m + K*(f m)^2
    have pos : 0 < f m := lt_of_le_of_lt (Nat.zero_le m) (large m)
    have gt : f m < f n := by
      have one : f m ≤ (f m)^2 := Nat.le_pow (by decide)
      have two := Nat.le_mul_of_pos_left ((f m)^2) hk
      exact lt_of_le_of_lt (show f m ≤ n by unfold n; omega) (large n)
    have e : m ≡ n [MOD (f m)^2] := by
      rw [Nat.modEq_iff_dvd' (by unfold n; omega)]
      simp [n]
    obtain ⟨t,ht⟩ := (Nat.modEq_iff_dvd' gt.le).mp (compat _ _ _ e)
    have pt : t ≠ 0 := by
      intro h
      rw [h,mul_zero] at ht
      omega
    have fac : f n = f m * (f m * t + 1) := by
      rw [mul_add,mul_one,← mul_assoc,← sq,← ht]
      omega
    have ne : f m * t + 1 ≠ 1 := by
      have : 0 < f m * t := by positivity
      omega
    obtain ⟨p,hp,pd⟩ := Nat.exists_prime_and_dvd ne
    have old : p ∉ (f m).primeFactors := by
      intro mem
      have bad := (Nat.dvd_add_right (dvd_mul_of_dvd_left
        (Nat.dvd_of_mem_primeFactors mem) t)).mp pd
      exact hp.ne_one (Nat.dvd_one.mp bad)
    have sub : insert p (f m).primeFactors ⊆ (f n).primeFactors := by
      intro q hq
      rw [Nat.mem_primeFactors]
      refine ⟨?_,?_,by omega⟩
      · rcases mem_insert.mp hq with rfl|u
        · exact hp
        exact Nat.prime_of_mem_primeFactors u
      · rw [fac]
        rcases mem_insert.mp hq with rfl|u
        · exact dvd_mul_of_dvd_right pd _
        exact dvd_mul_of_dvd_left (Nat.dvd_of_mem_primeFactors u) _
    have bound := card_le_card sub
    rw [card_insert_of_notMem old] at bound
    exact ⟨n,by unfold n; omega,dvd_add dv (dvd_mul_right K _),by omega⟩

/-- Arbitrarily many distinct prime divisors can be forced in a
single surviving value, all above any preassigned threshold. -/
theorem roughComposite (B r : ℕ) :
    ∃ m : ℕ, m%5 ≠ 2 ∧
      r ≤ (Nat.primeFactors (924*m^6 + 2772*m^5 + 3150*m^4 + 1680*m^3 + 420*m^2 + 42*m + 1)).card ∧
      ∀ p : ℕ, p.Prime → p ∣ (924*m^6 + 2772*m^5 + 3150*m^4 + 1680*m^3 + 420*m^2 + 42*m + 1) → B < p := by
  let f : ℕ → ℕ := fun m => (924*m^6 + 2772*m^5 + 3150*m^4 + 1680*m^3 + 420*m^2 + 42*m + 1)
  have compat (a b d : ℕ) (h : a ≡ b [MOD d]) : f a ≡ f b [MOD d] := by
    exact ((((((h.pow 6).mul_left 924).add ((h.pow 5).mul_left 2772)).add
      ((h.pow 4).mul_left 3150)).add ((h.pow 3).mul_left 1680) |>.add
      ((h.pow 2).mul_left 420) |>.add (h.mul_left 42) |>.add_right 1))
  have kp : 0 < 5*B.factorial := by have := Nat.factorial_pos B; omega
  obtain ⟨m,_,dv,hc⟩ := forceFactors f (by intro i; unfold f; omega) compat _ kp r
  have five : 5 ∣ m := dvd_trans (dvd_mul_right _ _) dv
  refine ⟨m,by omega,hc,?_⟩
  intro p hp hd
  by_contra! le
  have pd : p ∣ m := (dvd_mul_of_dvd_right (Nat.dvd_factorial hp.pos le) 5).trans dv
  have e := (compat m 0 p (Nat.modEq_zero_iff_dvd.mpr pd)).dvd_iff dvd_rfl
  exact hp.ne_one (Nat.dvd_one.mp (by simpa [f] using e.mp hd))

open Polynomial

/-- Translate the odd parameter by two. This makes the polynomial
Eisenstein at 5, without changing its set of values except for a finite prefix. -/
theorem shifted :
    ∃ g : ℤ[X], g.natDegree = 6 ∧ 0 < g.leadingCoeff ∧ Irreducible g ∧
      (∀ n : ℕ, g.eval (n:ℤ) =
        (((924*(n+2)^6 + 2772*(n+2)^5 + 3150*(n+2)^4 + 1680*(n+2)^3 + 420*(n+2)^2 + 42*(n+2) + 1) : ℕ) : ℤ)) ∧
      (∀ d : ℤ, (∀ n : ℕ, 0 < n → d ∣ g.eval (n:ℤ)) → IsUnit d) := by
  let g : ℤ[X] := C 924*X^6 + C 13860*X^5 + C 86310*X^4 + C 285600*X^3 +
    C 529620*X^2 + C 521850*X + C 213445
  have deg : g.natDegree = 6 := by unfold g; compute_degree!
  have lc : g.leadingCoeff = 924 := by
    rw [leadingCoeff,deg]
    norm_num [g,coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_C,coeff_X]
  have vals (n : ℕ) : g.eval (n:ℤ) =
      (((924*(n+2)^6 + 2772*(n+2)^5 + 3150*(n+2)^4 + 1680*(n+2)^3 + 420*(n+2)^2 + 42*(n+2) + 1) : ℕ) : ℤ) := by
    simp [g]
    ring
  have common (d : ℤ) (hd : ∀ n : ℕ, 0 < n → d ∣ g.eval (n:ℤ)) : IsUnit d := by
    have a := hd 1 (by decide)
    have b := hd 2 (by decide)
    rw [vals] at a b
    apply isUnit_of_dvd_one
    have bez := dvd_sub (dvd_mul_of_dvd_left b (743398 : ℤ))
      (dvd_mul_of_dvd_left a (3395613 : ℤ))
    norm_num at bez
    exact bez
  refine ⟨g,deg,by omega,?_,vals,common⟩
  have hd : g.degree = 6 := by
    rw [degree_eq_natDegree (by intro e; simp [e] at deg),deg]
    rfl
  apply irreducible_of_eisenstein_criterion
    ((Ideal.span_singleton_prime (by decide : (5:ℤ) ≠ 0)).mpr (by norm_num))
  · rw [lc,Ideal.mem_span_singleton]
    decide
  · intro i hi
    rw [hd] at hi
    have lt : i < 6 := by exact_mod_cast hi
    rw [Ideal.mem_span_singleton]
    interval_cases i <;> norm_num [g,coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_C,coeff_X]
  · rw [hd]; decide
  · rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton]
    norm_num [g,coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_C,coeff_X]
  rw [isPrimitive_iff_isUnit_of_C_dvd]
  rintro d ⟨q,e⟩
  apply common
  intro n _
  rw [e,eval_mul,eval_C]
  exact dvd_mul_right _ _

/-- A formal version of the conditional implication on OEIS. The
only prime-value hypothesis needed here is the degree-six case. -/
theorem viaBunyakovsky (bun : ∀ g : ℤ[X], g.natDegree = 6 → 0 < g.leadingCoeff →
    Irreducible g → (∀ d : ℤ, (∀ n : ℕ, 0 < n → d ∣ g.eval (n:ℤ)) → IsUnit d) →
      Set.Infinite {p : ℕ | p.Prime ∧ ∃ n : ℕ, 0 < n ∧ g.eval (n:ℤ) = (p:ℤ)}) :
    type_of% @OMA.S_oeis_a144127.main := by
  obtain ⟨g,deg,lc,irr,vals,common⟩ := shifted
  apply (bun g deg lc irr common).mono
  rintro p ⟨hp,n,_,e⟩
  rw [vals] at e
  exact ⟨hp,2*(n+2)+1,by rw [← e]; exact oddFormula (n+2)⟩

end OMA.R_oeis_a144127_R2

