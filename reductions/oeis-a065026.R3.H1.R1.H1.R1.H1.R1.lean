import OMAReductions.R_oeis_a065026_R3_H1_R1_H1_R1

-- Credit: @PythonProgrammer77
-- OEIS A065026, https://oeis.org/A065026
-- The previous reduction by @flash631 supplies the three-coordinate map
-- and uses a running conjunction for the first 4096 gaps.
namespace OMA.R_oeis_a065026_R3_H1_R1_H1_R1_H1_R1

-- Test the floors of all three ratios at once in each parity.
set_option maxRecDepth 32000 in
set_option maxHeartbeats 20000000 in
lemma moreGaps :
    let P := fun u : ℕ × ℕ × ℕ => (u.1+u.2.1, u.1+u.2.1+u.2.2, 2*u.1+4*u.2.1)
    let good := fun a b : ℕ × ℕ × ℕ =>
      let q := b.1 / a.1
      decide (q*a.1 < b.1 ∧ q*a.2.1 < b.2.1 ∧ q*a.2.2 < b.2.2 ∧
        b.1 < (q+1)*a.1 ∧ b.2.1 < (q+1)*a.2.1 ∧ b.2.2 < (q+1)*a.2.2)
    let update := fun u : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) =>
      (P u.1, P u.2.1, P u.2.2.2, P (P u.2.2.1))
    let test := fun u : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) =>
      good u.1 u.2.2.1 && good u.2.1 u.2.2.2
    let start : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) :=
      ((628,1248,1976), (1340,3132,5008), P^[3] (628,1248,1976), P^[3] (1340,3132,5008))
    ((fun u : Bool × ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) =>
      (u.1 && test u.2, update u.2))^[4096] (true,update^[4091] start)).1 = true := by
  decide +kernel

open OMA.R_oeis_a065026_R3_H1_R1_H1_R1

-- Index by the gap itself. A unit gap advances both denominators by P
-- and interchanges the numerator streams, advancing by one and two.
lemma window (P : ℤ × ℤ × ℤ → ℤ × ℤ × ℤ)
    (hp : ∀ u, P u = (u.1+u.2.1, u.1+u.2.1+u.2.2, 2*u.1+4*u.2.1))
    (h p : ℕ) (hl : 4096 < h) (hh : h ≤ 8192) :
    let a := if p = 0 then ((628,1248,1976) : ℤ × ℤ × ℤ) else (1340,3132,5008)
    let b := if h%2 = 0 then a else if p = 0 then (1340,3132,5008) else (1876,3852,6248)
    ∀ k : ℕ, ∀ q : ℤ, (P^[h-6+k+h/2] b).1 ≠ q * (P^[h-6+k] a).1 := by
  let N := fun u : ℕ × ℕ × ℕ => (u.1+u.2.1, u.1+u.2.1+u.2.2, 2*u.1+4*u.2.1)
  let good := fun a b : ℕ × ℕ × ℕ =>
    let q := b.1 / a.1
    decide (q*a.1 < b.1 ∧ q*a.2.1 < b.2.1 ∧ q*a.2.2 < b.2.2 ∧
      b.1 < (q+1)*a.1 ∧ b.2.1 < (q+1)*a.2.1 ∧ b.2.2 < (q+1)*a.2.2)
  let update := fun u : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) =>
    (N u.1, N u.2.1, N u.2.2.2, N (N u.2.2.1))
  let test := fun u : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) =>
    good u.1 u.2.2.1 && good u.2.1 u.2.2.2
  let start : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) :=
    ((628,1248,1976), (1340,3132,5008), N^[3] (628,1248,1976), N^[3] (1340,3132,5008))
  let E := fun u : ℕ × ℕ × ℕ => ((u.1 : ℤ),(u.2.1 : ℤ),(u.2.2 : ℤ))
  let A : ℤ × ℤ × ℤ := (628,1248,1976)
  let B : ℤ × ℤ × ℤ := (1340,3132,5008)
  let C : ℤ × ℤ × ℤ := (1876,3852,6248)
  have ca : P A = C := by rw [hp]; decide
  have step (u : ℕ × ℕ × ℕ) : E (N u) = P (E u) := by
    rw [hp]
    simp [E,N]
  have row (i : ℕ) :
      let z := update^[i] start
      E z.1 = P^[i] A ∧ E z.2.1 = P^[i] B ∧
      E z.2.2.1 = P^[i+(i+6)/2] (if i%2 = 0 then A else B) ∧
      E z.2.2.2 = P^[i+(i+6)/2] (if i%2 = 0 then B else C) := by
    induction i with
    | zero =>
      change A = A ∧ B = B ∧ E (N (N (N (628,1248,1976)))) = P (P (P A)) ∧
        E (N (N (N (1340,3132,5008)))) = P (P (P B))
      rw [step, step, step, step, step, step]
      exact ⟨rfl,rfl,rfl,rfl⟩
    | succ i ih =>
      obtain ⟨ha,hb,hc,hd⟩ := ih
      rw [Function.iterate_succ_apply' update]
      dsimp only [update]
      rw [step,step,step,step,step,ha,hb,hc,hd]
      refine ⟨(Function.iterate_succ_apply' P i A).symm,
        (Function.iterate_succ_apply' P i B).symm, ?_⟩
      by_cases hi : i%2 = 0
      · simp only [if_pos hi, if_neg (show (i+1)%2 ≠ 0 by omega),
          show i+1+(i+1+6)/2 = i+(i+6)/2+1 by omega, ← ca]
        rw [Function.iterate_succ_apply' P, ← Function.iterate_succ_apply P,
          Function.iterate_succ_apply' P]
        simp only [Function.iterate_succ_apply', and_self]
      · simp only [if_neg hi, if_pos (show (i+1)%2 = 0 by omega),
          show i+1+(i+1+6)/2 = i+(i+6)/2+1+1 by omega, ← ca]
        rw [Function.iterate_succ_apply' P, Function.iterate_succ_apply' P,
          Function.iterate_succ_apply' P, Function.iterate_succ_apply' P,
          ← Function.iterate_succ_apply P, Function.iterate_succ_apply' P]
        exact ⟨rfl,rfl⟩
  have valid (x y : ℕ × ℕ × ℕ) (hg : good x y = true) (k : ℕ) (q : ℤ) :
      (P^[k] (E y)).1 ≠ q * (P^[k] (E x)).1 := by
    let check := fun a b : ℤ × ℤ × ℤ =>
      let l := b.1 / a.1
      decide (l*a.1 < b.1 ∧ l*a.2.1 < b.2.1 ∧ l*a.2.2 < b.2.2 ∧
        b.1 < (l+1)*a.1 ∧ b.2.1 < (l+1)*a.2.1 ∧ b.2.2 < (l+1)*a.2.2)
    apply from_box hp (good := check) (fun _ _ => rfl) _ _ _ k q
    simp only [check, E, good, decide_eq_true_eq] at hg ⊢
    exact_mod_cast hg
  have ht := tested update test (update^[4091] start) 4096 moreGaps (h-4097) (by omega)
  rw [← Function.iterate_add_apply, show h-4097+4091 = h-6 by omega] at ht
  obtain ⟨hx, hy⟩ := Bool.and_eq_true _ _ |>.mp ht
  obtain ⟨ha,hb,hc,hd⟩ := row (h-6)
  rw [show h-6+6 = h by omega, show (h-6)%2 = h%2 by omega] at hc hd
  intro a b k q
  rw [show h-6+k+h/2 = k+(h-6+h/2) by omega, show h-6+k = k+(h-6) by omega,
    Function.iterate_add_apply, Function.iterate_add_apply P k (h-6)]
  by_cases h₀ : p = 0
  · have hv := valid _ _ hx k q
    rw [ha,hc] at hv
    simpa only [a,b,h₀,if_true,A,B] using hv
  · have hv := valid _ _ hy k q
    rw [hb,hd] at hv
    simpa only [a,b,if_neg h₀,B,C] using hv

-- P cubed is twice an integral matrix. The deterministic power of
-- two in each term can be removed before comparing common divisors.
lemma twos (P : ℤ × ℤ × ℤ → ℤ × ℤ × ℤ)
    (hp : ∀ u, P u = (u.1+u.2.1, u.1+u.2.1+u.2.2, 2*u.1+4*u.2.1))
    (n : ℕ) (a : ℤ × ℤ × ℤ) : 2^(n/3) ∣ (P^[n] a).1.natAbs := by
  induction n using Nat.strong_induction_on generalizing a with
  | h n ih =>
    by_cases hn : n < 3
    · rw [Nat.div_eq_of_lt hn, pow_zero]
      exact one_dvd _
    let v : ℤ × ℤ × ℤ :=
      (3*a.1+4*a.2.1+a.2.2,6*a.1+7*a.2.1+3*a.2.2,10*a.1+14*a.2.1+3*a.2.2)
    have h₃ : P^[3] a = (2*v.1,2*v.2.1,2*v.2.2) := by
      change P (P (P a)) = _
      simp only [hp,v,Prod.mk.injEq]
      exact ⟨by ring, by ring, by ring⟩
    have hpow : P^[n] a = P^[n-3] (P^[3] a) := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega : 3 ≤ n)]
    rw [hpow, h₃, scaled hp v 2 (n-3), show n/3 = (n-3)/3+1 by omega, pow_succ']
    change 2 * 2^((n-3)/3) ∣ ((2:ℤ)*(P^[n-3] v).1).natAbs
    rw [Int.natAbs_mul]
    exact Nat.mul_dvd_mul_left 2 (ih _ (by omega : n-3 < n) v)

lemma obstruction (x y q : ℤ) (n t : ℕ)
    (hx : 2^(n/3) ∣ x.natAbs) (hy : 2^((n+t)/3) ∣ y.natAbs)
    (he : y = q*x) (hq : (2:ℤ)^(t/3-t/120) ∣ q) :
    let u := x.natAbs / 2^(n/3)
    let v := y.natAbs / 2^((n+t)/3)
    u ∣ 2^(t/120+1) * Nat.gcd u v := by
  intro u v
  let d := t/3-t/120
  let r := (n+t)/3-(n/3+d)
  have hq' : 2^d ∣ q.natAbs := by
    have h := Int.natAbs_dvd_natAbs.mpr hq
    rw [Int.natAbs_pow] at h
    exact h
  have ht : 2^(n/3+d)*u ∣ 2^((n+t)/3)*v := by
    rw [pow_add, mul_comm (2^(n/3)), mul_assoc, show 2^(n/3)*u = x.natAbs from
      Nat.mul_div_cancel' hx, show 2^((n+t)/3)*v = y.natAbs from Nat.mul_div_cancel' hy,
      he, Int.natAbs_mul]
    exact mul_dvd_mul hq' (dvd_refl _)
  have hr : (n+t)/3 = n/3+d+r := by dsimp [r,d]; omega
  have hu : u ∣ 2^r*v := by
    have hh : 2^((n+t)/3)*v = 2^(n/3+d)*(2^r*v) := by rw [hr,pow_add,mul_assoc]
    rw [hh] at ht
    exact Nat.dvd_of_mul_dvd_mul_left (by positivity : 0 < 2^(n/3+d)) ht
  have huv := Nat.dvd_gcd (dvd_mul_left u (2^r)) hu
  rw [Nat.gcd_mul_left] at huv
  exact huv.trans (mul_dvd_mul (pow_dvd_pow 2 (by dsimp [r,d]; omega : r ≤ t/120+1)) (dvd_refl _))

-- Both bounds concern just the gcd of normalized terms, without
-- rounding, signed errors, hits or any tests on their orbits.

/-- Within one parity stream. -/
def H1 : Prop :=
  ∀ n t : ℕ, 4096 ≤ t → 2*t ≤ n+6 →
    ∀ a : ℤ × ℤ × ℤ, (a = (628,1248,1976) ∨ a = (1340,3132,5008)) →
    let P := fun u : ℤ × ℤ × ℤ => (u.1+u.2.1, u.1+u.2.1+u.2.2, 2*u.1+4*u.2.1)
    let x := (P^[n] a).1.natAbs / 2^(n/3)
    let y := (P^[n+t] a).1.natAbs / 2^((n+t)/3)
    2^(t/120+1) * Nat.gcd x y < x

/-- Between opposite parity streams. -/
def H2 : Prop :=
  ∀ n t : ℕ, 4096 ≤ t → 2*t ≤ n+6 →
    ∀ a b : ℤ × ℤ × ℤ,
    ((a = (628,1248,1976) ∧ b = (1340,3132,5008)) ∨
      (a = (1340,3132,5008) ∧ b = (1876,3852,6248))) →
    let P := fun u : ℤ × ℤ × ℤ => (u.1+u.2.1, u.1+u.2.1+u.2.2, 2*u.1+4*u.2.1)
    let x := (P^[n] a).1.natAbs / 2^(n/3)
    let y := (P^[n+t] b).1.natAbs / 2^((n+t)/3)
    2^(t/120+1) * Nat.gcd x y < x

lemma impossible (u v r : ℕ) (hz : u ∣ 2^r * Nat.gcd u v)
    (hs : 2^r * Nat.gcd u v < u) : False := by
  have hu := Nat.zero_lt_of_lt hs
  have hp := Nat.gcd_pos_of_pos_left v hu
  exact hs.not_ge (Nat.le_of_dvd (by positivity) hz)

theorem main : H1 → H2 → OMA.R_oeis_a065026_R3_H1_R1_H1_R1.H1 := by
  intro h₁ h₂ h p hl _ P a b x y q e _ _ _ hq k _ hz
  have hp (u) : P u = (u.1+u.2.1, u.1+u.2.1+u.2.2, 2*u.1+4*u.2.1) := rfl
  have he : (P^[h-6+k+h/2] b).1 = q * (P^[h-6+k] a).1 := by
    have h₀ : (P^[k] (y.1-q*x.1,y.2.1-q*x.2.1,y.2.2-q*x.2.2)).1 = 0 := hz
    rw [difference hp x y q k] at h₀
    change (P^[k] y).1 - q * (P^[k] x).1 = 0 at h₀
    unfold x y at h₀
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply,
      ← Function.iterate_add_apply] at h₀
    rw [show h-6+k+h/2 = k+(h-6)+h/2 by omega, show h-6+k = k+(h-6) by omega]
    exact sub_eq_zero.mp h₀
  by_cases hs : h ≤ 8192
  · exact window P hp h p hl hs k q he
  have hq' : (2:ℤ)^((h/2)/3-(h/2)/120) ∣ q := by
    rw [Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul]
    exact hq
  have ho := obstruction _ _ q (h-6+k) (h/2) (twos P hp _ a) (twos P hp _ b) he hq'
  apply impossible _ _ _ ho
  by_cases hpar : h%2 = 0
  · have hb : b = a := if_pos hpar
    rw [hb]
    apply h₁ _ _ (by omega) (by omega) a
    unfold a
    split <;> simp
  · apply h₂ _ _ (by omega) (by omega) a b
    by_cases h₀ : p = 0 <;> simp [a,b,hpar,h₀]

end OMA.R_oeis_a065026_R3_H1_R1_H1_R1_H1_R1
