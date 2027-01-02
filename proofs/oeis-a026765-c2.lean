import OMAStatements.S_oeis_a026765_c2
import Mathlib

/-
Proof of the edition oeis-a026765-c2.

Part Parent (the generating function, the first conjunct) is the proof of the edition oeis-a026765 by
@VirtualMe64 (pull request 37832), as merged upstream, with its definitions renamed into this edition and
the even-part relation (1 - 4X)(1 - 5X) E^2 = 1 - X split out as the lemma evenSq. Credit to @VirtualMe64.
Its own comment: start with the original odd-row walk; summing its tails gives a conserved quadratic form
and eliminates the two auxiliary roots.

Part Rec (Mathar's recurrence): apply θ = X d/dX to Q Y^2 = R, with Q = (1-2X)(1-5X^2),
R = (1+2X)(1-X^2) and Y = 1 + 2X G, and eliminate Y^2 to get the linear equation
2QR θY = (θR Q - θQ R) Y. It reads (1-10X^2+29X^4-20X^6)(G + θG) - 2X V G = V with
V = 1 + 2X - 6X^2 - 8X^3 + 5X^4; the coefficient of X^n is the recurrence for n >= 6.

Part Asy (Kotesovec's asymptotics): with u = 1/sqrt(1-4X), v = 1/sqrt(1-X), w = 1/sqrt(1-5X) (central
binomial series, proved from (1-4X) θu = 2X u) and h = (1-X) u v, the even part E equals h w. So
a(2m) = sum_j h_j (5/4)^(m-j) C(2(m-j),m-j), and a(2m)/((5/4)^m C(2m,m)) tends to sum_j h_j 5^(-j) by
dominated convergence, as |h_j| <= 2(j+1)4^j and C(2(m-j),m-j) 4^j / C(2m,m) <= 2j+1. The limit H is at
least 0 and H^2 = 4 by the Cauchy product and h^2 (1-4X) = 1-X, so H = 2. Stirling's formula gives
C(2m,m) sqrt(pi m) / 4^m -> 1, and a(2m+1) = a(2m+2)/2 handles odd n.
-/

namespace Parent
open OMA.S_oeis_a026765_c2 Finset PowerSeries
noncomputable section


def P (m : ℕ) (j : ℤ) : ℕ := triangle (2*m+1) ((m:ℤ)+j)
def L (m k : ℕ) : ℕ := P m (-(k:ℤ))
def R (m k : ℕ) : ℕ := P m ((k:ℤ)+1)

lemma evenRow (m : ℕ) (k : ℤ) :
    triangle (2*m+2) k = triangle (2*m+1) (k-1) + triangle (2*m+1) k := by
  rw [triangle]
  simp

lemma PStep (m : ℕ) (j : ℤ) :
    P (m+1) j = P m (j-1) + (if j ≤ 0 then 3 else 2) * P m j +
      P m (j+1) := by
  have e : 2*(m+1)+1 = (2*m+1)+2 := by omega
  have cut : (2:ℤ) * ((m:ℤ)+1+j) ≤ ((2*m+1+1 : ℕ):ℤ) ↔ j ≤ 0 := by omega
  have odd : (2*m+1)%2=1 := by omega
  unfold P
  rw [e, triangle]
  rw [show ((m+1 : ℕ):ℤ) = (m:ℤ)+1 by omega]
  simp only [odd, true_and]
  simp only [cut]
  rw [evenRow, evenRow]
  have e₀ : (m:ℤ)+1+j-1 = m+j := by omega
  have e₁ : (m:ℤ)+1+j-1-1 = m+(j-1) := by omega
  have e₂ : (m:ℤ)+1+j = m+(j+1) := by omega
  rw [e₁, e₀, e₂]
  split <;> omega

lemma LZero (k : ℕ) : L 0 k = (if k = 0 then 1 else 0) := by
  simp [L, P, triangle, show -((k:ℕ):ℤ) ≠ 1 by omega]

lemma RZero (k : ℕ) : R 0 k = (if k = 0 then 1 else 0) := by
  simp [R, P, triangle, show (k:ℤ)+1 ≠ 0 by omega, show ((k:ℤ)+1 = 1) ↔ k=0 by omega]

lemma LInterface (m : ℕ) : L (m+1) 0 =
    L m 1 + 3*L m 0 + R m 0 := by
  simp [L, R, PStep]

lemma RInterface (m : ℕ) : R (m+1) 0 =
    L m 0 + 2*R m 0 + R m 1 := by
  simp [L, R, PStep]

lemma LInterior (m k : ℕ) : L (m+1) (k+1) =
    L m (k+2) + 3*L m (k+1) + L m k := by
  simp only [L, PStep]
  rw [show ((k+1:ℕ):ℤ) = (k:ℤ)+1 by omega, show ((k+2:ℕ):ℤ)=(k:ℤ)+2 by omega]
  have e₁ : -((k:ℤ)+1)-1 = -(k+2) := by omega
  have e₂ : -((k:ℤ)+1)+1 = -k := by omega
  rw [e₁, e₂, if_pos (by omega)]

lemma RInterior (m k : ℕ) : R (m+1) (k+1) =
    R m k + 2*R m (k+1) + R m (k+2) := by
  simp only [R, PStep]
  rw [show ((k+1:ℕ):ℤ) = (k:ℤ)+1 by omega, show ((k+2:ℕ):ℤ)=(k:ℤ)+2 by omega]
  have e₁ : (k:ℤ)+1+1-1 = k+1 := by omega
  have e₂ : (k:ℤ)+1+1+1 = k+2+1 := by omega
  rw [e₁, e₂, if_neg (by omega)]


lemma outside : ∀ (n : ℕ) (k : ℤ), (k < 0 ∨ (n:ℤ) < k) → triangle n k = 0
  | 0, k, h => by simp [triangle, show k ≠ 0 by omega]
  | 1, k, h => by simp [triangle, show ¬(k = 0 ∨ k = 1) by omega]
  | n+2, k, h => by
    rw [triangle, outside (n+1) (k-1) (by omega),
      outside (n+1) k (by omega), outside n (k-1) (by omega)]
    simp

abbrev S := PowerSeries ℚ
abbrev Row := ℕ → ℕ → ℕ
def A (f : Row) (k : ℕ) : S := mk fun n => (f n k : ℚ)
def T (f : Row) (k : ℕ) : S := mk fun n => ↑(∑ i ∈ range (n+1), f n (k+i))

-- The form is constant along the tail, and has order at least k
-- at the kth position. Hence it vanishes identically.
lemma invariant (v : ℕ → S) (c : S)
    (h : ∀ k, v (k+1) = X*(v k+c*v (k+1)+v (k+2)))
    (d : ∀ k, X^k ∣ v k) :
    v 0*v 1 = X*((v 0)^2+c*v 0*v 1+(v 1)^2) := by
  let W (a b : S) := a*b-X*(a^2+c*a*b+b^2)
  have w (k : ℕ) : W (v 0) (v 1) = W (v k) (v (k+1)) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [ih]
      unfold W
      linear_combination (v k-v (k+2))*h k
  apply sub_eq_zero.mp
  change W (v 0) (v 1) = 0
  ext n
  rw [w (n+1),map_zero]
  apply X_pow_dvd_iff.mp _ n (Nat.lt_succ_self n)
  have t := dvd_trans (pow_dvd_pow (X : S) (Nat.le_succ (n+1))) (d (n+2))
  obtain ⟨u,hu⟩ := d (n+1)
  obtain ⟨r,hr⟩ := t
  unfold W
  rw [hu,hr]
  exact ⟨X^(n+1)*(u*r-X*(u^2+c*u*r+r^2)),by simp only [Nat.succ_eq_add_one];ring⟩

lemma half (f g : Row) (c : ℕ)
    (z : ∀ k, f 0 k=if k=0 then 1 else 0)
    (out : ∀ m k, m<k → f m k=0)
    (b : ∀ m, f (m+1) 0=f m 1+c*f m 0+g m 0)
    (step : ∀ m k, f (m+1) (k+1)=f m k+c*f m (k+1)+f m (k+2)) :
    let u := A f 0
    let v := A g 0
    let t := T f 0
    u ≠ 0 ∧ X*u*t = (1+X*v)*(t-u) ∧
      (1-(c+2:S)*X)*(2*t-u)^2 = (1-((c:S)-2)*X)*u^2 := by
  have splitT (k) : T f k=A f k+T f (k+1) := by
    ext n
    simp only [T,A,map_add,coeff_mk,← Nat.cast_add]
    rw [sum_range_succ',sum_range_succ (fun i => f n (k+1+i)),out n (k+1+n) (by omega)]
    simp [add_assoc,add_comm,add_left_comm]
  have recurrence (k) : T f (k+1)=X*(T f k+C (c:ℚ)*T f (k+1)+T f (k+2)) := by
    ext (_|n)
    · simp [T,z]
    simp only [T,coeff_mk,coeff_succ_X_mul,map_add,coeff_C_mul]
    rw [sum_range_succ,out _ _ (by omega),add_zero]
    simp only [← Nat.cast_mul,← Nat.cast_add,Finset.mul_sum,← sum_add_distrib]
    apply congrArg Nat.cast
    refine sum_congr rfl fun i _ => ?_
    rw [show k+1+i=k+i+1 by omega,show k+2+i=k+i+2 by omega,step]
  have support (k) : X^k ∣ T f k := by
    apply X_pow_dvd_iff.mpr
    intro n hn
    simp only [T,coeff_mk]
    rw [sum_eq_zero (fun i _ => out n (k+i) (by omega)),Nat.cast_zero]
  have w := invariant (T f) _ recurrence support
  have h : A f 0=1+X*(A f 1+C (c:ℚ)*A f 0+A g 0) := by
    ext (_|n)
    · simp [A,z]
    simp only [A,coeff_succ_X_mul,map_add,coeff_C_mul,coeff_one,coeff_mk,b,Nat.cast_add,
      Nat.cast_mul,Nat.succ_ne_zero,if_false,zero_add]
  have r := recurrence 0
  rw [show C (c:ℚ) = (c:S) by simp] at w h r
  have q : T f 1 = T f 0 - A f 0 := by rw [splitT 0]; ring
  rw [q] at w
  have e : T f 0=1+X*(((c:S)+2)*T f 0 + A g 0 - A f 0) := by
    linear_combination h + r + (1-X*(1+c))*splitT 0 - X*splitT 1
  refine ⟨fun he => ?_,?_,?_⟩
  · simpa [A,z] using congrArg (coeff 0) he
  · linear_combination (T f 0-A f 0)*e - w
  · linear_combination 4*w

lemma prefixRange (f : ℕ → ℕ) (n : ℕ) : prefixSum f n=∑ k ∈ range n, f k := by
  induction n <;> simp_all [prefixSum,sum_range_succ]

lemma odd (m : ℕ) : (rowSum (2*m+1):ℚ)=coeff m (T L 0+T R 0) := by
  simp only [rowSum,prefixRange,T,map_add,coeff_mk,zero_add,← Nat.cast_add]
  rw [show 2*m+1+1=(m+1)+(m+1) by omega,sum_range_add,
    ← sum_range_reflect (fun i => triangle (2*m+1) i) (m+1)]
  apply congrArg Nat.cast
  congr 1 <;> apply sum_congr rfl <;> intro i hi <;> rw [mem_range] at hi <;>
    simp only [L,R,P] <;> congr 1 <;> omega

lemma twice (m : ℕ) : rowSum (2*m+2)=2*rowSum (2*m+1) := by
  simp only [rowSum,prefixRange,evenRow,sum_add_distrib]
  rw [sum_range_succ',sum_range_succ (fun i => triangle (2*m+1) i) (2*m+2),
    outside _ _ (Or.inl (by omega)),outside _ _ (Or.inr (by omega))]
  simp [two_mul]

lemma combine {K : Type*} [CommRing K] [IsDomain K] (x u v t s : K)
    (a : u ≠ 0 ∧ x*u*t=(1+x*v)*(t-u) ∧ (1-5*x)*(2*t-u)^2=(1-x)*u^2)
    (b : v ≠ 0 ∧ x*v*s=(1+x*u)*(s-v) ∧ (1-4*x)*(2*s-v)^2=v^2) :
    (1-4*x)*(1-5*x)*(1+2*x*(t+s))^2=1-x := by
  have e : u*v*(1+2*x*(t+s))=(2*t-u)*(2*s-v) := by
    linear_combination 2*s*a.2.1 + 2*t*b.2.1
  apply mul_left_cancel₀ (pow_ne_zero 2 (mul_ne_zero a.1 b.1))
  calc
    _ = (1-4*x)*(1-5*x)*(u*v*(1+2*x*(t+s)))^2 := by ring
    _ = ((1-5*x)*(2*t-u)^2)*((1-4*x)*(2*s-v)^2) := by rw [e]; ring
    _ = _ := by rw [a.2.2,b.2.2]; ring


/-- Even-indexed row sums; the parent's argument shows (1-4X)(1-5X)E^2 = 1-X. -/
def evenGF : S := mk fun m => ((rowSum (2*m) : ℕ) : ℚ)

lemma evenSq : (1-4*X)*(1-5*X)*evenGF^2=1-X := by
  have a := half L R 3 LZero (by
    intro m k h; unfold L P; exact outside _ _ (Or.inl (by omega))) LInterface
    (fun m k => by rw [LInterior]; omega)
  have b := half R L 2 RZero (by
    intro m k h; unfold R P; exact outside _ _ (Or.inr (by omega)))
    (fun m => by rw [RInterface]; omega) RInterior
  have d : evenGF=1+2*X*(T L 0+T R 0) := by
    rw [mul_assoc,two_mul]
    ext (_|m)
    · simp [evenGF,show rowSum 0=1 by decide]
    simp [evenGF,coeff_one,coeff_succ_X_mul,← odd,show 2*(m+1)=2*m+2 by omega,twice];ring
  rw [d]
  apply combine X (A L 0) (A R 0)
  · norm_num at a; exact a
  · norm_num at b; exact b

theorem parentGF : (1 - 2 * X) * (1 - 5 * X ^ 2) * (1 + 2 * X * rowGF) ^ 2 =
      (1 + 2 * X) * (1 - X ^ 2) := by
  let E : S := evenGF
  have p : (1-4*X)*(1-5*X)*E^2=1-X := evenSq
  let D := expand 2 (by decide) E
  have Dcoeff (i : ℕ) : coeff i D = if 2 ∣ i then (rowSum (2*(i/2)) : ℚ) else 0 := by
    simp only [D, coeff_expand, E, evenGF, coeff_mk]
  have Y : 1+2*X*rowGF = (1+2*X)*D := by
    rw [show 1+2*X*rowGF = 1+(X*rowGF+X*rowGF) by ring,
      show (1+2*X)*D = D+(X*D+X*D) by ring]
    apply PowerSeries.ext
    intro n
    cases n with
    | zero =>
      have zeroX (F : PowerSeries ℚ) : coeff 0 (X*F) = 0 := by
        rw [coeff_zero_eq_constantCoeff_apply, map_mul, constantCoeff_X, zero_mul]
      simp only [map_add, zeroX, Dcoeff]
      simp [coeff_one, show rowSum 0=1 by decide]
    | succ m =>
      simp only [map_add, coeff_succ_X_mul, rowGF, coeff_mk, Dcoeff]
      have z : coeff (m+1) (1 : PowerSeries ℚ) = 0 := by simp [coeff_one]
      rw [z, zero_add]
      by_cases even : 2 ∣ m
      · have odd : ¬ 2 ∣ m+1 := by omega
        have half : 2*(m/2) = m := by omega
        simp [even, odd, half]
      · have next : 2 ∣ m+1 := by omega
        have half : 2*((m+1)/2) = 2*(m/2)+2 := by omega
        have old : 2*(m/2)+1 = m := by omega
        simp only [if_pos next, if_neg even, add_zero, half, twice, old, Nat.cast_mul, Nat.cast_ofNat]
        ring
  have scaled : (1-4*X^2)*(1-5*X^2)*D^2 = 1-X^2 := by
    have h := congrArg (expand 2 (by decide) (R := ℚ)) p
    simpa only [map_mul,map_sub,map_one,map_pow,expand_X,map_ofNat,D] using h
  calc
    _ = (1+2*X)*((1-4*X^2)*(1-5*X^2)*D^2) := by rw [Y]; ring
    _ = _ := by rw [scaled]


end
end Parent

namespace Rec
open OMA.S_oeis_a026765_c2 Finset PowerSeries

-- The operator θ = X d/dX and its rules below are copied from proofs/oeis-a026767.lean
-- upstream (landed with the site receipt of Cameron-Lyons), which is adapted from the proof of
-- @jleguina, pull request 44527.
noncomputable def θ (F : ℚ⟦X⟧) : ℚ⟦X⟧ := PowerSeries.mk fun n => (n : ℚ) * coeff n F

lemma coeff_θ (F : ℚ⟦X⟧) (n : ℕ) : coeff n (θ F) = n * coeff n F := coeff_mk _ _

lemma θ_add (F G : ℚ⟦X⟧) : θ (F + G) = θ F + θ G := by
  ext n
  simp [coeff_θ, mul_add]

lemma θ_sub (F G : ℚ⟦X⟧) : θ (F - G) = θ F - θ G := by
  ext n
  simp [coeff_θ, mul_sub]

lemma θ_mul (F G : ℚ⟦X⟧) : θ (F * G) = θ F * G + F * θ G := by
  ext n
  simp only [coeff_θ, map_add, coeff_mul, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl (fun p hp => ?_)
  rw [HasAntidiagonal.mem_antidiagonal] at hp
  rw [← hp]
  push_cast
  ring

lemma θ_C (c : ℚ) : θ (C c) = 0 := by
  ext n
  rw [coeff_θ, coeff_C]
  split_ifs with h <;> simp [h]

lemma θ_one : θ 1 = 0 := by
  rw [← map_one C, θ_C]

lemma θ_ofNat (c : ℕ) [c.AtLeastTwo] : θ (no_index (OfNat.ofNat c : ℚ⟦X⟧)) = 0 := by
  rw [← map_ofNat C c, θ_C]

lemma θ_X : θ X = X := by
  ext n
  rw [coeff_θ, coeff_X]
  split_ifs with h <;> simp [h]

lemma θ_X_pow (k : ℕ) : θ (X ^ k) = (k : ℚ⟦X⟧) * X ^ k := by
  ext n
  rw [coeff_θ, coeff_X_pow, ← map_natCast C, coeff_C_mul, coeff_X_pow]
  split_ifs with h <;> simp [h]

lemma θ_neg (F : ℚ⟦X⟧) : θ (-F) = -θ F := by
  ext n
  simp [coeff_θ]

lemma θ_sq (F : ℚ⟦X⟧) : θ (F ^ 2) = 2 * F * θ F := by
  rw [pow_two, θ_mul]
  ring

lemma odeN : rowGF + θ rowGF - C 2 * (X^1 * rowGF) - C 14 * (X^2 * rowGF)
    - C 10 * (X^2 * θ rowGF) + C 12 * (X^3 * rowGF) + C 45 * (X^4 * rowGF)
    + C 29 * (X^4 * θ rowGF) - C 10 * (X^5 * rowGF) - C 20 * (X^6 * rowGF)
    - C 20 * (X^6 * θ rowGF) = 1 + C 2 * X^1 - C 6 * X^2 - C 8 * X^3 + C 5 * X^4 := by
  have e1 := Parent.parentGF
  have h := congrArg θ e1
  simp only [θ_add, θ_sub, θ_mul, θ_sq, θ_one, θ_ofNat, θ_X] at h
  simp only [map_ofNat]
  have key : (4 * (1 + 2 * X * rowGF)) * (X * ((rowGF + θ rowGF - 2 * (X^1 * rowGF) - 14 * (X^2 * rowGF)
    - 10 * (X^2 * θ rowGF) + 12 * (X^3 * rowGF) + 45 * (X^4 * rowGF)
    + 29 * (X^4 * θ rowGF) - 10 * (X^5 * rowGF) - 20 * (X^6 * rowGF)
    - 20 * (X^6 * θ rowGF)) - (1 + 2 * X^1 - 6 * X^2 - 8 * X^3 + 5 * X^4))) = 0 := by
    linear_combination ((1 + 2 * X) * (1 - X ^ 2)) * h - (2 * X - 2 * X ^ 2 - 6 * X ^ 3) * e1
  have hY : (4 * (1 + 2 * X * rowGF) : ℚ⟦X⟧) ≠ 0 := by
    intro w
    rw [← map_ofNat C 4] at w
    have := congrArg constantCoeff w
    norm_num at this
  rcases mul_eq_zero.mp key with k | k
  · exact absurd k hY
  rcases mul_eq_zero.mp k with k | k
  · exact absurd k X_ne_zero
  exact sub_eq_zero.mp k

theorem recurrence : ∀ n : ℕ, 6 ≤ n →
    ((n : ℤ) + 1) * (rowSum n : ℤ) - 2 * (rowSum (n - 1) : ℤ)
      - 2 * (5 * (n : ℤ) - 3) * (rowSum (n - 2) : ℤ) + 12 * (rowSum (n - 3) : ℤ)
      + (29 * (n : ℤ) - 71) * (rowSum (n - 4) : ℤ) - 10 * (rowSum (n - 5) : ℤ)
      - 20 * ((n : ℤ) - 5) * (rowSum (n - 6) : ℤ) = 0 := by
  intro n hn
  have h := congrArg (coeff n) odeN
  simp (disch := omega) only [map_add,map_sub,coeff_C_mul,coeff_X_pow_mul',coeff_X_pow,
    coeff_one,coeff_θ,rowGF,coeff_mk,if_pos,if_neg,Nat.cast_sub] at h
  qify
  linear_combination h

end Rec

namespace Asy
open OMA.S_oeis_a026765_c2 Finset PowerSeries Rec

/-- The series of central binomial coefficients, 1/√(1-4X). -/
noncomputable def cbS : ℚ⟦X⟧ := mk fun n => (Nat.centralBinom n : ℚ)

lemma four_eq_C : (4 : ℚ⟦X⟧) = C 4 := (map_ofNat C 4).symm

lemma coeff_succ_one_sub (c : ℚ) (F : ℚ⟦X⟧) (n : ℕ) :
    coeff (n+1) ((1 - C c * X) * F) = coeff (n+1) F - c * coeff n F := by
  rw [sub_mul, one_mul, map_sub, mul_assoc, coeff_C_mul, coeff_succ_X_mul]

lemma coeff_zero_one_sub (c : ℚ) (F : ℚ⟦X⟧) :
    coeff 0 ((1 - C c * X) * F) = coeff 0 F := by
  rw [sub_mul, one_mul, map_sub, mul_assoc, coeff_C_mul]
  simp

lemma cbS_θ : (1 - 4 * X) * θ cbS = 2 * (X * cbS) := by
  rw [four_eq_C, show (2 : ℚ⟦X⟧) = C 2 from (map_ofNat C 2).symm]
  ext n
  rcases n with _ | n
  · rw [coeff_zero_one_sub, coeff_C_mul, coeff_θ]
    simp
  · rw [coeff_succ_one_sub, coeff_C_mul, coeff_succ_X_mul, coeff_θ, coeff_θ]
    simp only [cbS, coeff_mk]
    have h : ((n:ℚ)+1) * (Nat.centralBinom (n+1) : ℚ) = 2*(2*n+1) * Nat.centralBinom n := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ n
    push_cast
    linear_combination h

lemma cbSq : (1 - 4 * X) * cbS^2 = 1 := by
  have hθ : θ ((1 - 4 * X) * cbS^2) = 0 := by
    simp only [θ_mul, θ_sub, θ_one, θ_sq, θ_ofNat, θ_X]
    linear_combination (2 * cbS) * cbS_θ
  ext n
  rcases n with _ | n
  · rw [four_eq_C, coeff_zero_one_sub]
    simp [pow_two, coeff_mul, cbS]
  · have := congrArg (coeff (n+1)) hθ
    rw [coeff_θ, map_zero] at this
    rw [coeff_one, if_neg (Nat.succ_ne_zero n)]
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h (by positivity)
    · exact h

lemma resSq (c : ℚ) : (1 - C (4 * c) * X) * (rescale c cbS)^2 = 1 := by
  have h := congrArg (rescale c) cbSq
  rw [map_mul, map_sub, map_one, map_pow, map_mul, rescale_X, map_ofNat] at h
  rw [map_mul, map_ofNat]
  linear_combination h

/-- 1/√(1-5X), with coefficients (5/4)^n C(2n,n). -/
noncomputable def wS : ℚ⟦X⟧ := rescale (5/4 : ℚ) cbS
/-- 1/√(1-X), with coefficients C(2n,n)/4^n. -/
noncomputable def vS : ℚ⟦X⟧ := rescale (1/4 : ℚ) cbS
/-- √((1-X)/(1-4X)) = (1-X) · 1/√(1-4X) · 1/√(1-X). -/
noncomputable def hS : ℚ⟦X⟧ := (1 - X) * cbS * vS

lemma wSq : (1 - 5 * X) * wS^2 = 1 := by
  have h := resSq (5/4)
  rw [show (4 : ℚ) * (5/4) = 5 by norm_num, map_ofNat] at h
  exact h

lemma vSq : (1 - X) * vS^2 = 1 := by
  have h := resSq (1/4)
  rw [show (4 : ℚ) * (1/4) = 1 by norm_num, map_one, one_mul] at h
  exact h

lemma hSq_rel : (1 - 4 * X) * hS^2 = 1 - X := by
  unfold hS
  linear_combination ((1-X)^2 * vS^2) * cbSq + (1-X) * vSq

lemma coeff_rescale_cbS (c : ℚ) (n : ℕ) : coeff n (rescale c cbS) = c^n * Nat.centralBinom n := by
  rw [coeff_rescale]; simp [cbS]

lemma cc_ne (F : ℚ⟦X⟧) (h : constantCoeff F ≠ 0) : F ≠ 0 := by
  intro w; rw [w, map_zero] at h; exact h rfl

lemma evenEq : Parent.evenGF = hS * wS := by
  have e := Parent.evenSq
  have f : (1-4*X)*(1-5*X)*(hS*wS)^2 = 1 - X := by
    linear_combination ((1-4*X)*hS^2) * wSq + hSq_rel
  have g : ((1-4*X)*(1-5*X)) * ((Parent.evenGF - hS*wS)*(Parent.evenGF + hS*wS)) = 0 := by
    linear_combination e - f
  have c1 : constantCoeff (Parent.evenGF) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    simp [Parent.evenGF, show rowSum 0 = 1 by decide]
  have c2 : constantCoeff (hS * wS) = 1 := by
    simp only [hS, wS, vS, map_mul, map_sub, map_one, ← coeff_zero_eq_constantCoeff_apply,
      coeff_rescale_cbS]
    simp [cbS]
  have n1 : ((1-4*X)*(1-5*X) : ℚ⟦X⟧) ≠ 0 := by
    apply cc_ne; simp
  have n2 : (Parent.evenGF + hS*wS) ≠ 0 := by
    apply cc_ne; rw [map_add, c1, c2]; norm_num
  rcases mul_eq_zero.mp g with k | k
  · exact absurd k n1
  rcases mul_eq_zero.mp k with k | k
  · exact sub_eq_zero.mp k
  · exact absurd k n2

end Asy

namespace Asy
open Finset Filter Topology Real

/-- b k = C(2k,k)/4^k. -/
noncomputable def b (k : ℕ) : ℝ := (Nat.centralBinom k : ℝ) / 4^k

lemma b_pos (k : ℕ) : 0 < b k := by
  unfold b
  have := Nat.centralBinom_pos k
  positivity

lemma b_succ (k : ℕ) : b (k+1) = b k * ((2*k+1)/(2*k+2)) := by
  unfold b
  have h : ((k:ℝ)+1) * (Nat.centralBinom (k+1) : ℝ) = 2*(2*k+1) * Nat.centralBinom k := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ k
  have e : (Nat.centralBinom (k+1) : ℝ) = 2*(2*k+1) * Nat.centralBinom k / (k+1) := by
    field_simp; linarith
  rw [e, pow_succ]
  field_simp
  ring

lemma one_le_b_mul (j : ℕ) : 1 ≤ (2*j+1) * b j := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [b]
  · have h : (4:ℝ)^j ≤ 2*j*Nat.centralBinom j := by
      exact_mod_cast Nat.four_pow_le_two_mul_self_mul_centralBinom j hj
    have c0 : (0:ℝ) ≤ Nat.centralBinom j := by positivity
    unfold b
    rw [mul_div_assoc', le_div_iff₀ (by positivity)]
    nlinarith

lemma cb_mul_le (a j : ℕ) : Nat.centralBinom a * Nat.centralBinom j ≤ Nat.centralBinom (a + j) := by
  rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose,
    Nat.centralBinom_eq_two_mul_choose, show 2 * (a + j) = 2 * a + 2 * j by ring, Nat.add_choose_eq]
  exact Finset.single_le_sum (f := fun ij : ℕ × ℕ => (2*a).choose ij.1 * (2*j).choose ij.2)
    (fun _ _ => Nat.zero_le _) (by simp : ((a, j) : ℕ × ℕ) ∈ antidiagonal (a + j))

lemma b_mul_le (a j : ℕ) : b a * b j ≤ b (a + j) := by
  unfold b
  rw [div_mul_div_comm, ← pow_add]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast cb_mul_le a j

lemma b_ratio_le (m j : ℕ) (h : j ≤ m) : b (m - j) / b m ≤ 2*j+1 := by
  rw [div_le_iff₀ (b_pos m)]
  have h1 := one_le_b_mul j
  have h2 := b_mul_le (m - j) j
  rw [Nat.sub_add_cancel h] at h2
  have h3 := b_pos (m - j)
  nlinarith

lemma tendsto_b_succ_ratio : Tendsto (fun k => b (k+1) / b k) atTop (𝓝 1) := by
  have e : ∀ k : ℕ, b (k+1) / b k = 1 - (1/2) * (1 / ((k:ℝ) + 1)) := by
    intro k
    rw [b_succ]
    have := (b_pos k).ne'
    field_simp
    ring
  simp_rw [e]
  have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1/2 : ℝ)
  have := (tendsto_const_nhds (x := (1:ℝ))).sub this
  simpa using this

lemma tendsto_b_shift (j : ℕ) : Tendsto (fun m => b (m + j) / b m) atTop (𝓝 1) := by
  induction j with
  | zero =>
    simp only [add_zero]
    have : (fun m => b m / b m) = fun _ => (1:ℝ) := by
      funext m; exact div_self (b_pos m).ne'
    rw [this]; exact tendsto_const_nhds
  | succ j ih =>
    have h1 := tendsto_b_succ_ratio.comp (tendsto_add_atTop_nat j)
    have h2 := h1.mul ih
    rw [one_mul] at h2
    refine h2.congr (fun m => ?_)
    simp only [Function.comp]
    rw [show m + (j + 1) = m + j + 1 by ring]
    field_simp [(b_pos (m+j)).ne', (b_pos m).ne']

lemma tendsto_b_back (j : ℕ) : Tendsto (fun m => b (m - j) / b m) atTop (𝓝 1) := by
  have h := ((tendsto_b_shift j).comp (tendsto_sub_atTop_nat j)).inv₀ one_ne_zero
  rw [inv_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop j] with m hm
  simp only [Function.comp, Nat.sub_add_cancel hm, inv_div]

lemma stirling_ratio (m : ℕ) (hm : 0 < m) :
    Stirling.stirlingSeq (2*m) / Stirling.stirlingSeq m ^ 2 = b m * √m := by
  have hf : ((2*m).factorial : ℝ) = Nat.centralBinom m * m.factorial * m.factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2*m by omega)
    rw [show 2*m - m = m by omega] at this
    rw [Nat.centralBinom_eq_two_mul_choose]
    exact_mod_cast this.symm
  have mpos : (0:ℝ) < m := by exact_mod_cast hm
  have s1 : √(2*((2*m:ℕ):ℝ)) = 2 * √m := by
    push_cast
    rw [show (2:ℝ)*(2*m) = 2^2 * m by ring, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have s2 : √(2*(m:ℝ)) ^ 2 = 2*m := Real.sq_sqrt (by positivity)
  have s3 : √(m:ℝ) ^ 2 = m := Real.sq_sqrt (by positivity)
  have p1 : (((2*m:ℕ):ℝ) / exp 1) ^ (2*m) = 4^m * (((m:ℝ) / exp 1)^m)^2 := by
    push_cast
    rw [← pow_mul, mul_comm m 2, pow_mul, pow_mul, ← mul_pow]
    congr 1
    field_simp
    ring
  unfold Stirling.stirlingSeq b
  rw [hf, s1, p1]
  have A : 0 < ((m:ℝ) / exp 1)^m := by positivity
  have F : (0:ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  have S : 0 < √(m:ℝ) := Real.sqrt_pos.mpr mpos
  have T : 0 < √(2*(m:ℝ)) := Real.sqrt_pos.mpr (by positivity)
  field_simp
  rw [s2]
  nlinarith [s3]

lemma tendsto_b_sqrt : Tendsto (fun m => b m * √(π * m)) atTop (𝓝 1) := by
  have h2m : Tendsto (fun m : ℕ => 2*m) atTop atTop :=
    tendsto_atTop_mono (fun m => by simp only [id]; omega) tendsto_id
  have h1 := Stirling.tendsto_stirlingSeq_sqrt_pi.comp h2m
  have h2 := h1.div (Stirling.tendsto_stirlingSeq_sqrt_pi.pow 2) (by positivity)
  have h3 := h2.const_mul (√π)
  have hpi : √π * (√π / √π ^ 2) = 1 := by
    have : 0 < √π := Real.sqrt_pos.mpr Real.pi_pos
    field_simp
  rw [hpi] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  rw [Pi.div_apply, Function.comp_apply, stirling_ratio m hm, Real.sqrt_mul Real.pi_pos.le]
  ring

lemma conv_limit (g : ℕ → ℝ) (hg : Summable (fun j : ℕ => |g j| * (2*j+1))) :
    Tendsto (fun m => ∑ j ∈ range (m+1), g j * (b (m-j) / b m)) atTop (𝓝 (∑' j, g j)) := by
  let F : ℕ → ℕ → ℝ := fun m j => if j ≤ m then g j * (b (m-j) / b m) else 0
  have hF : ∀ m, ∑' j, F m j = ∑ j ∈ range (m+1), g j * (b (m-j) / b m) := by
    intro m
    rw [tsum_eq_sum (s := range (m+1))]
    · apply sum_congr rfl
      intro j hj
      simp [F, Nat.lt_succ_iff.mp (mem_range.mp hj)]
    · intro j hj
      have : ¬ j ≤ m := by simp at hj; omega
      simp [F, this]
  have key := tendsto_tsum_of_dominated_convergence (𝓕 := atTop) (f := F) (g := g)
    (bound := fun j : ℕ => |g j| * (2*j+1)) hg ?_ ?_
  · simpa only [hF] using key
  · intro j
    have := (tendsto_b_back j).const_mul (g j)
    rw [mul_one] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop j] with m hm
    simp [F, hm]
  · refine Eventually.of_forall (fun m j => ?_)
    simp only [F]
    split_ifs with h
    · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg (b_pos _).le (b_pos _).le)]
      exact mul_le_mul_of_nonneg_left (b_ratio_le m j h) (abs_nonneg _)
    · simp only [norm_zero]
      positivity

end Asy

namespace Asy
open OMA.S_oeis_a026765_c2 Finset PowerSeries Filter Topology Real Rec

lemma coeff_cv (n : ℕ) : coeff n (cbS * vS) =
    ∑ p ∈ antidiagonal n, (Nat.centralBinom p.1 : ℚ) * ((1/4)^p.2 * Nat.centralBinom p.2) := by
  rw [coeff_mul]
  apply sum_congr rfl
  intro p _
  rw [vS, coeff_rescale_cbS]
  simp [cbS]

lemma cv_nonneg (n : ℕ) : 0 ≤ coeff n (cbS * vS) := by
  rw [coeff_cv]; positivity

lemma cv_le (n : ℕ) : coeff n (cbS * vS) ≤ (n+1) * 4^n := by
  rw [coeff_cv]
  have hb : ∀ p ∈ antidiagonal n,
      (Nat.centralBinom p.1 : ℚ) * ((1/4)^p.2 * Nat.centralBinom p.2) ≤ 4^n := by
    intro p hp
    rw [HasAntidiagonal.mem_antidiagonal] at hp
    have h1 : (Nat.centralBinom p.1 : ℚ) ≤ 4^p.1 := by exact_mod_cast Nat.centralBinom_le_four_pow _
    have h2 : (Nat.centralBinom p.2 : ℚ) ≤ 4^p.2 := by exact_mod_cast Nat.centralBinom_le_four_pow _
    have h3 : (1/4:ℚ)^p.2 * Nat.centralBinom p.2 ≤ 1 := by
      calc (1/4:ℚ)^p.2 * Nat.centralBinom p.2 ≤ (1/4)^p.2 * 4^p.2 :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = 1 := by rw [← mul_pow]; norm_num
    have h4 : (4:ℚ)^p.1 ≤ 4^n := pow_le_pow_right₀ (by norm_num) (by omega)
    calc (Nat.centralBinom p.1 : ℚ) * ((1/4)^p.2 * Nat.centralBinom p.2) ≤ 4^p.1 * 1 :=
          mul_le_mul h1 h3 (by positivity) (by positivity)
      _ ≤ 4^n := by rw [mul_one]; exact h4
  calc _ ≤ ∑ p ∈ antidiagonal n, (4:ℚ)^n := sum_le_sum hb
    _ = (n+1) * 4^n := by
      rw [sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul]; push_cast; ring

lemma hS_eq : hS = (1 - C 1 * X) * (cbS * vS) := by
  rw [map_one, one_mul, hS, mul_assoc]

lemma abs_coeff_hS (n : ℕ) : |coeff n hS| ≤ 2 * (n+1) * 4^n := by
  rcases n with _ | n
  · rw [hS_eq, coeff_zero_one_sub, abs_of_nonneg (cv_nonneg 0)]
    have := cv_le 0
    simp at this ⊢
    linarith
  · rw [hS_eq, coeff_succ_one_sub, one_mul]
    have a1 := cv_le (n+1)
    have a2 := cv_le n
    have b1 := cv_nonneg (n+1)
    have b2 := cv_nonneg n
    have p : (0:ℚ) < 4^n := by positivity
    rw [abs_le, pow_succ]
    rw [pow_succ] at a1
    push_cast at a1 ⊢
    constructor <;> nlinarith

/-- The coefficients of hS, as real numbers. -/
noncomputable def hc (j : ℕ) : ℝ := ((coeff j hS : ℚ) : ℝ)
noncomputable def g (j : ℕ) : ℝ := hc j / 5^j

lemma abs_g (j : ℕ) : |g j| ≤ 2 * (j+1) * (4/5:ℝ)^j := by
  unfold g hc
  rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < 5^j)]
  have h : |((coeff j hS : ℚ) : ℝ)| ≤ 2*(j+1)*4^j := by
    rw [← Rat.cast_abs]; exact_mod_cast abs_coeff_hS j
  calc |((coeff j hS : ℚ) : ℝ)| / 5^j ≤ 2*(j+1)*4^j / 5^j :=
        div_le_div_of_nonneg_right h (by positivity)
    _ = 2 * (j+1) * (4/5:ℝ)^j := by rw [div_pow]; ring

lemma summable_bound : Summable (fun j : ℕ => |g j| * (2*j+1)) := by
  have r : ‖(4/5:ℝ)‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos (by norm_num)]; norm_num
  have s2 := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 2 r
  have s1 := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 r
  have s0 := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 4/5) (by norm_num)
  have S := ((s2.mul_left 4).add (s1.mul_left 6)).add (s0.mul_left 2)
  refine S.of_nonneg_of_le (fun j => by positivity) (fun j => ?_)
  have := abs_g j
  calc |g j| * (2*j+1) ≤ 2*(j+1)*(4/5:ℝ)^j * (2*j+1) :=
        mul_le_mul_of_nonneg_right this (by positivity)
    _ = _ := by simp only [pow_one]; ring

lemma even_identity (m : ℕ) :
    (rowSum (2*m) : ℝ) = 5^m * ∑ j ∈ range (m+1), g j * b (m - j) := by
  have h := congrArg (coeff m) evenEq
  simp only [Parent.evenGF, coeff_mk] at h
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i hS * coeff j wS)] at h
  have h' : (rowSum (2*m) : ℝ) =
      ∑ k ∈ range (m+1), hc k * ((5/4:ℝ)^(m-k) * Nat.centralBinom (m-k)) := by
    have := congrArg (fun q : ℚ => (q : ℝ)) h
    simp only [Rat.cast_natCast, Rat.cast_sum, Rat.cast_mul] at this
    rw [this]
    apply sum_congr rfl
    intro k _
    simp [hc, wS, cbS]
  rw [h', mul_sum]
  apply sum_congr rfl
  intro k hk
  have hk' : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
  unfold g b
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk'
  rw [Nat.add_sub_cancel_left, pow_add, div_pow]
  field_simp

lemma ratio_eq (m : ℕ) : (rowSum (2*m) : ℝ) / (5^m * b m) =
    ∑ j ∈ range (m+1), g j * (b (m-j) / b m) := by
  rw [even_identity, mul_div_mul_left _ _ (by positivity), sum_div]
  apply sum_congr rfl
  intro j _
  ring

lemma tendsto_ratio : Tendsto (fun m => (rowSum (2*m) : ℝ) / (5^m * b m)) atTop (𝓝 (∑' j, g j)) := by
  simp_rw [ratio_eq]
  exact conv_limit g summable_bound

lemma coeff_hSq_zero : coeff 0 (hS^2) = 1 := by
  have e := congrArg (coeff 0) hSq_rel
  rw [four_eq_C, coeff_zero_one_sub] at e
  rw [e]; simp

lemma coeff_hSq_succ (n : ℕ) : coeff (n+1) (hS^2) = 3 * 4^n := by
  induction n with
  | zero =>
    have e := congrArg (coeff 1) hSq_rel
    rw [four_eq_C, coeff_succ_one_sub, coeff_hSq_zero] at e
    simp [coeff_one, coeff_X] at e
    simp only [pow_zero, mul_one]
    linarith
  | succ n ih =>
    have e := congrArg (coeff (n+2)) hSq_rel
    rw [four_eq_C, coeff_succ_one_sub, ih] at e
    simp [coeff_one, coeff_X] at e
    rw [show (3:ℚ) * 4^(n+1) = 3 * 4^n * 4 by ring]
    linarith

lemma H_sq : (∑' j, g j) * (∑' j, g j) = 4 := by
  have hs : Summable (fun j => ‖g j‖) := summable_bound.of_nonneg_of_le (fun j => norm_nonneg _)
    (fun j => by
      rw [Real.norm_eq_abs]
      have : (0:ℝ) ≤ j := Nat.cast_nonneg j
      nlinarith [abs_nonneg (g j)])
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hs hs]
  have inner : ∀ n, ∑ kl ∈ antidiagonal n, g kl.1 * g kl.2 = ((coeff n (hS^2) : ℚ) : ℝ) / 5^n := by
    intro n
    rw [pow_two, coeff_mul, Rat.cast_sum, sum_div]
    apply sum_congr rfl
    intro kl hkl
    rw [HasAntidiagonal.mem_antidiagonal] at hkl
    unfold g hc
    rw [Rat.cast_mul, ← hkl, pow_add]
    field_simp
  simp_rw [inner]
  have hq : ∀ n : ℕ, ((coeff (n+1) (hS^2) : ℚ) : ℝ) / 5^(n+1) = (3/5) * (4/5:ℝ)^n := by
    intro n
    rw [coeff_hSq_succ]
    push_cast
    rw [pow_succ, div_pow]
    field_simp
  have sg : Summable (fun n : ℕ => (3/5:ℝ) * (4/5)^n) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have S : Summable (fun n : ℕ => ((coeff n (hS^2) : ℚ) : ℝ) / 5^n) := by
    rw [← summable_nat_add_iff 1]
    simp_rw [hq]
    exact sg
  rw [S.tsum_eq_zero_add]
  simp_rw [hq]
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num), coeff_hSq_zero]
  norm_num

lemma H_eq : ∑' j, g j = 2 := by
  have h0 : 0 ≤ ∑' j, g j := ge_of_tendsto' tendsto_ratio (fun m => by
    have := b_pos m
    positivity)
  have := H_sq
  nlinarith

lemma tendsto_even : Tendsto (fun m => (rowSum (2*m) : ℝ) / (5^m * b m)) atTop (𝓝 2) :=
  H_eq ▸ tendsto_ratio

end Asy

namespace Asy
open OMA.S_oeis_a026765_c2 Finset Filter Topology Real

lemma tendsto_of_even_odd {f : ℕ → ℝ} {l : ℝ} (he : Tendsto (fun m => f (2*m)) atTop (𝓝 l))
    (ho : Tendsto (fun m => f (2*m+1)) atTop (𝓝 l)) : Tendsto f atTop (𝓝 l) := by
  intro s hs
  have h1 := he hs
  have h2 := ho hs
  simp only [Filter.mem_map, Filter.mem_atTop_sets, Set.mem_preimage] at h1 h2 ⊢
  obtain ⟨N1, hN1⟩ := h1
  obtain ⟨N2, hN2⟩ := h2
  refine ⟨2*(N1+N2), fun n hn => ?_⟩
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · exact hN1 k (by omega)
  · exact hN2 k (by omega)

/-- Kotesovec's approximation. -/
noncomputable def target (n : ℕ) : ℝ :=
  (2 + Real.sqrt 5 + (-1) ^ n * (2 - Real.sqrt 5)) * (5 : ℝ) ^ ((n : ℝ) / 2) /
    Real.sqrt (2 * Real.pi * n)

lemma target_even (m : ℕ) : target (2*m) = 4 * 5^m / (2 * √(π * m)) := by
  unfold target
  rw [pow_mul, neg_one_sq, one_pow]
  have e : ((2*m : ℕ) : ℝ) / 2 = ((m : ℕ) : ℝ) := by push_cast; ring
  rw [e, Real.rpow_natCast]
  rw [show (2:ℝ) * π * ((2*m : ℕ) : ℝ) = 2^2 * (π * m) by push_cast; ring,
    Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  ring

lemma ratio_even (m : ℕ) (hm : 1 ≤ m) : (rowSum (2*m) : ℝ) / target (2*m) =
    ((rowSum (2*m) : ℝ) / (5^m * b m)) * (b m * √(π * m)) / 2 := by
  rw [target_even]
  have := b_pos m
  have : 0 < √(π * m) := Real.sqrt_pos.mpr (by
    have : (1:ℝ) ≤ m := by exact_mod_cast hm
    positivity)
  field_simp
  ring

lemma target_odd (m : ℕ) : target (2*m+1) = 10 * 5^m / √(2 * π * (2*m+1)) := by
  unfold target
  rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
  have e : ((2*m+1 : ℕ) : ℝ) / 2 = ((m : ℕ) : ℝ) + 1/2 := by push_cast; ring
  rw [e, Real.rpow_add (by norm_num), Real.rpow_natCast, ← Real.sqrt_eq_rpow]
  have h5 : √5 * √5 = (5:ℝ) := Real.mul_self_sqrt (by norm_num)
  push_cast
  congr 1
  linear_combination (2 * (5:ℝ)^m) * h5

lemma ratio_odd (m : ℕ) : (rowSum (2*m+1) : ℝ) / target (2*m+1) =
    ((rowSum (2*(m+1)) : ℝ) / (5^(m+1) * b (m+1))) * (b (m+1) * √(π * ((m+1 : ℕ) : ℝ))) *
      (√(2 * π * (2*m+1)) / √(π * ((m+1 : ℕ) : ℝ))) / 4 := by
  have tw : (rowSum (2*(m+1)) : ℝ) = 2 * rowSum (2*m+1) := by
    rw [show 2*(m+1) = 2*m+2 by ring]; exact_mod_cast Parent.twice m
  rw [target_odd, tw]
  have := b_pos (m+1)
  have : 0 < √(π * ((m+1 : ℕ) : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  have : 0 < √(2 * π * (2*m+1)) := Real.sqrt_pos.mpr (by positivity)
  field_simp
  ring

lemma tendsto_sqrt_ratio :
    Tendsto (fun m : ℕ => √(2 * π * (2*m+1)) / √(π * ((m+1 : ℕ) : ℝ))) atTop (𝓝 2) := by
  have e : ∀ m : ℕ, √(2 * π * (2*m+1)) / √(π * ((m+1 : ℕ) : ℝ)) =
      √(4 - 2 * (1 / ((m:ℝ)+1))) := by
    intro m
    rw [← Real.sqrt_div (by positivity)]
    congr 1
    push_cast
    have : (0:ℝ) < m + 1 := by positivity
    field_simp
    ring
  simp_rw [e]
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
  have h2 := (tendsto_const_nhds (x := (4:ℝ))).sub h
  rw [mul_zero, sub_zero] at h2
  have h3 := (Real.continuous_sqrt.tendsto 4).comp h2
  rw [show √(4:ℝ) = 2 by rw [show (4:ℝ) = 2^2 by norm_num]; exact Real.sqrt_sq (by norm_num)] at h3
  exact h3

lemma tendsto_ratio_all : Tendsto (fun n => (rowSum n : ℝ) / target n) atTop (𝓝 1) := by
  apply tendsto_of_even_odd
  · have h := (tendsto_even.mul tendsto_b_sqrt).div_const 2
    rw [show (2:ℝ) * 1 / 2 = 1 by norm_num] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    rw [ratio_even m hm]
  · have h1 := tendsto_even.comp (tendsto_add_atTop_nat 1)
    have h2 := tendsto_b_sqrt.comp (tendsto_add_atTop_nat 1)
    have h := ((h1.mul h2).mul tendsto_sqrt_ratio).div_const 4
    rw [show (2:ℝ) * 1 * 2 / 4 = 1 by norm_num] at h
    refine h.congr (fun m => ?_)
    rw [ratio_odd m]
    rfl

theorem asymp : Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (rowSum n : ℝ))
    (fun n : ℕ => (2 + Real.sqrt 5 + (-1) ^ n * (2 - Real.sqrt 5)) * (5 : ℝ) ^ ((n : ℝ) / 2) /
      Real.sqrt (2 * Real.pi * n)) :=
  Asymptotics.isEquivalent_of_tendsto_one tendsto_ratio_all

end Asy

theorem OMA.solution : type_of% @OMA.S_oeis_a026765_c2.main :=
  ⟨Parent.parentGF, Rec.recurrence, Asy.asymp⟩
