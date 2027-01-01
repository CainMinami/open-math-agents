import OMAReductions.R_is_19_the_least_possible_height_of_the_lcm_ratio_for_two_dis_p_0105_R1_H1_R1

/-!
# Five-term products with smooth coefficients

-- Credit: @djinyus
-- Source: https://lefttosolve.com/p/is-19-the-least-possible-height-of-the-lcm-ratio-for-two-dis-p-0105
-- Source: https://github.com/T-Julsgaard/Erdos677 (related equal-LCM problem)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/431986
-- Credit: @djinyus (discriminant calculation adapted to the smooth case)

Both coefficients divide 17280. Each product therefore divides 17280
times the other. The center ratio is below three, so a pair of finite
remainder tests handles every n through 64 without looping over the
coefficient choices. The sole surviving pair there is (11,23).

For larger centers du,dv we cancel both common factors and obtain a
binary sextic square. The identity (5D-s)d² = 8E also rules out u = 1.
The remaining conjectural tests separate the two-prime coefficients
from those with a factor of five. They allow any integral quotient Q.
-/

namespace OMA.R_is_19_the_least_possible_height_of_the_lcm_ratio_for_two_dis_p_0105_R1_H1_R1_H2_R1

/-- Only powers of two and three occur in the reduced coefficients. -/
def H1 : Prop :=
  ∀ A B : ℕ, 0 < A → A ≤ 432 → 0 < B → B ≤ 432 →
    A ∣ 17280 → B ∣ 17280 → A.Coprime B → A ≠ 32*B →
    (¬5 ∣ A ∧ ¬5 ∣ B) →
    ∀ u v : ℕ, 2 ≤ u → u < v → v < 3*u → u.Coprime v →
      let C := (A:ℤ)*u^5 - (B:ℤ)*v^5
      let D := (A:ℤ)*u^3 - (B:ℤ)*v^3
      let E := (A:ℤ)*u - (B:ℤ)*v
      ∀ s : ℤ, s^2 = 25*D^2 - 16*C*E →
        0 < 5*D-s → (5*D-s) ∣ 8*E →
        let Q := 8*E / (5*D-s)
        4624 ≤ Q*u^2 → 25 ≤ Q*((v:ℤ)-u)^2 → False

/-- A single factor five occurs on one side. -/
def H2 : Prop :=
  ∀ A B : ℕ, 0 < A → A ≤ 432 → 0 < B → B ≤ 432 →
    A ∣ 17280 → B ∣ 17280 → A.Coprime B → A ≠ 32*B →
    (5 ∣ A ∨ 5 ∣ B) →
    ∀ u v : ℕ, 2 ≤ u → u < v → v < 3*u → u.Coprime v →
      let C := (A:ℤ)*u^5 - (B:ℤ)*v^5
      let D := (A:ℤ)*u^3 - (B:ℤ)*v^3
      let E := (A:ℤ)*u - (B:ℤ)*v
      ∀ s : ℤ, s^2 = 25*D^2 - 16*C*E →
        0 < 5*D-s → (5*D-s) ∣ 8*E →
        let Q := 8*E / (5*D-s)
        4624 ≤ Q*u^2 → 25 ≤ Q*((v:ℤ)-u)^2 → False

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 4096 in
theorem finite_test :
    let P (t : ℕ) := (t+1)*(t+2)*(t+3)*(t+4)*(t+5)
    ∀ i : Fin 65, ∀ j : Fin 210, 1 ≤ i.val → i.val + 5 ≤ j.val →
      (17280 * P j.val) % P i.val = 0 →
      (17280 * P i.val) % P j.val = 0 → i.val = 11 ∧ j.val = 23 := by
  decide

theorem params (a d : ℕ) (ha : a ∈ ({1,2,3,4,5,6,8,9,10,12,15,16,18} : Finset ℕ))
    (hd : d ∈ ({2,4,6,8,12,24} : Finset ℕ)) :
    2 ≤ a*d ∧ a*d ≤ 432 ∧ a*d ∣ 17280 := by
  have one : 1 ≤ a ∧ a ≤ 18 ∧ a ∣ 720 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have two : 2 ≤ d ∧ d ≤ 24 ∧ d ∣ 24 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  exact ⟨Nat.mul_le_mul one.1 two.1,Nat.mul_le_mul one.2.1 two.2.1,
    mul_dvd_mul one.2.2 two.2.2⟩

theorem slope (n m A B : ℕ) (ha : A ≤ 432) (hb : 2 ≤ B) :
    let P (t : ℕ) := (t+1)*(t+2)*(t+3)*(t+4)*(t+5)
    A*P n = B*P m → m+3 < 3*(n+3) := by
  intro P eq
  by_contra! h
  have h1 : P (3*n+6) ≤ P m := by
    unfold P
    gcongr <;> omega
  have h2 : 216 * P n < P (3*n+6) := by
    unfold P
    nlinarith [Nat.zero_le (n^2),Nat.zero_le (n^3),Nat.zero_le (n^4),Nat.zero_le (n^5)]
  have l := Nat.mul_le_mul_right (P n) ha
  have r := Nat.mul_le_mul_right (P m) hb
  omega

theorem cancelPair (X Y R S : ℕ) (hR : 2 ≤ R) (hS : 2 ≤ S)
    (a : R ≤ 432) (b : S ≤ 432) (r : R ∣ 17280) (s : S ∣ 17280)
    (ne : R ≠ 32*S) (e : R*X = S*Y) :
    ∃ A B : ℕ, 0 < A ∧ A ≤ 432 ∧ 0 < B ∧ B ≤ 432 ∧ A ∣ 17280 ∧ B ∣ 17280 ∧
      A.Coprime B ∧ A ≠ 32*B ∧ A*X = B*Y := by
  let g := R.gcd S
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
  obtain ⟨A,u⟩ : g ∣ R := Nat.gcd_dvd_left _ _
  obtain ⟨B,v⟩ : g ∣ S := Nat.gcd_dvd_right _ _
  have ra : A ∣ R := ⟨g,u.trans (mul_comm _ _)⟩
  have sb : B ∣ S := ⟨g,v.trans (mul_comm _ _)⟩
  have pa : 0 < A := Nat.pos_of_ne_zero fun hz => by rw [hz,mul_zero] at u; omega
  have pb : 0 < B := Nat.pos_of_ne_zero fun hz => by rw [hz,mul_zero] at v; omega
  refine ⟨A,B,pa,(Nat.le_of_dvd (by omega) ra).trans a,pb,(Nat.le_of_dvd (by omega) sb).trans b,
    ra.trans r,sb.trans s,?_,?_,?_⟩
  · apply Nat.coprime_iff_gcd_eq_one.mpr
    apply Nat.eq_of_mul_eq_mul_left hg
    rw [← Nat.gcd_mul_left,← u,← v,mul_one]
  · intro eq
    apply ne
    rw [u,v,eq]
    ring
  · apply Nat.eq_of_mul_eq_mul_left hg
    rwa [← mul_assoc,← mul_assoc,← u,← v]

theorem sextic (A B : ℤ) (hA : A ≤ 432) (hB : 0 < B) (d u v : ℤ) (hd : 0 < d)
    (hu : 0 < u) (hv : u < v) (hx : 68 ≤ d*u) (gap : d*u+5 ≤ d*v)
    (eq : A*((d*u)^5 - 5*(d*u)^3 + 4*(d*u)) =
      B*((d*v)^5 - 5*(d*v)^3 + 4*(d*v))) :
    let C := A*u^5 - B*v^5
    let D := A*u^3 - B*v^3
    let E := A*u - B*v
    2 ≤ u ∧ ∃ s : ℤ, s^2 = 25*D^2 - 16*C*E ∧
      0 < 5*D-s ∧ (5*D-s) ∣ 8*E ∧
      4624 ≤ (8*E / (5*D-s))*u^2 ∧ 25 ≤ (8*E / (5*D-s))*(v-u)^2 := by
  intro C D E
  have quad : C*(d^2)^2 - 5*D*d^2 + 4*E = 0 := by
    apply mul_left_cancel₀ hd.ne'
    unfold C D E
    linear_combination eq
  have pos : 0 < E := by
    let f := fun z : ℤ => (z^2-1)*(z^2-4)
    have hxy : (d*u)^2 < (d*v)^2 := by
      exact pow_lt_pow_left₀ (by omega) (by omega) (by decide)
    have h0 : 4 < (d*u)^2 := by nlinarith
    have hf : f (d*u) < f (d*v) := by
      unfold f
      apply lt_trans (b := ((d*v)^2-1)*((d*u)^2-4))
      · exact mul_lt_mul_of_pos_right (by omega) (by omega)
      · exact mul_lt_mul_of_pos_left (by omega) (by omega)
    have rel : A*u*f (d*u) = B*v*f (d*v) := by
      apply mul_left_cancel₀ hd.ne'
      unfold f
      linear_combination eq
    have hpos : 0 < f (d*u) := mul_pos (by omega) (by omega)
    have diff := mul_lt_mul_of_pos_left hf (show 0 < B*v from mul_pos hB (by omega))
    rw [← rel] at diff
    exact sub_pos.mpr (lt_of_mul_lt_mul_right diff hpos.le)
  let s := 2*C*d^2 - 5*D
  have ident : 8*E = (5*D-s)*d^2 := by
    unfold s
    linear_combination 2*quad
  have den : 0 < 5*D-s := by
    by_contra! h
    have le := mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg d)
    omega
  have hu' : 2 ≤ u := by
    by_contra! h
    have hu1 : u = 1 := by omega
    rw [hu1,mul_one] at hx
    have b : 0 < B*v := mul_pos hB (by omega)
    have ub : E ≤ 432 := by unfold E; rw [hu1,mul_one]; omega
    have hden : 1 ≤ 5*D-s := by omega
    have := mul_le_mul_of_nonneg_right hden (sq_nonneg d)
    nlinarith
  refine ⟨hu',s,?_,den,⟨d^2,ident⟩,?_⟩
  · unfold s
    linear_combination 4*C*quad
  rw [Int.ediv_eq_of_eq_mul_left den.ne' (ident.trans (mul_comm _ _))]
  rw [← mul_pow,← mul_pow,mul_sub]
  constructor <;> nlinarith

theorem main : H1 → H2 → OMA.R_is_19_the_least_possible_height_of_the_lcm_ratio_for_two_dis_p_0105_R1_H1_R1.H2 := by
  intro small large n m a b dn dm hn hm ha hb _ hd he ne eq
  let P (t : ℕ) := (t+1)*(t+2)*(t+3)*(t+4)*(t+5)
  change b*dn*P m = a*dm*P n at eq
  obtain ⟨leA,hiA,dA⟩ := params a dm ha he
  obtain ⟨leB,hiB,dB⟩ := params b dn hb hd
  have rng := slope n m (a*dm) (b*dn) hiA leB eq.symm
  by_cases low : n ≤ 64
  · have l : P n ∣ 17280*P m := by
      have u : P n ∣ a*dm*P n := dvd_mul_left _ _
      rw [← eq] at u
      exact u.trans (mul_dvd_mul_right dB _)
    have r : P m ∣ 17280*P n := by
      have u : P m ∣ b*dn*P m := dvd_mul_left _ _
      rw [eq] at u
      exact u.trans (mul_dvd_mul_right dA _)
    exact finite_test ⟨n,by omega⟩ ⟨m,by omega⟩ hn hm
      (Nat.mod_eq_zero_of_dvd l) (Nat.mod_eq_zero_of_dvd r)
  obtain ⟨A,B,hA,ua,hB,ub,r,s,co,ne',heq⟩ :=
    cancelPair (P n) (P m) (a*dm) (b*dn) leA leB hiA hiB dA dB ne eq.symm
  let d := Nat.gcd (n+3) (m+3)
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ (by omega)
  obtain ⟨u,dx⟩ : d ∣ n+3 := Nat.gcd_dvd_left _ _
  obtain ⟨v,dy⟩ : d ∣ m+3 := Nat.gcd_dvd_right _ _
  have cop : u.Coprime v := by
    apply Nat.coprime_iff_gcd_eq_one.mpr
    apply Nat.eq_of_mul_eq_mul_left hd
    rw [← Nat.gcd_mul_left,← dx,← dy,mul_one]
  have hu : 0 < u := Nat.pos_of_ne_zero fun z => by rw [z,mul_zero] at dx; omega
  have hv : u < v := lt_of_mul_lt_mul_left (by omega : d*u < d*v) (Nat.zero_le _)
  have bound : v < 3*u := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le d)
    rw [mul_left_comm d 3,← dx,← dy]
    exact rng
  have eq' : (A:ℤ)*(((d:ℤ)*u)^5 - 5*((d:ℤ)*u)^3 + 4*((d:ℤ)*u)) =
      (B:ℤ)*(((d:ℤ)*v)^5 - 5*((d:ℤ)*v)^3 + 4*((d:ℤ)*v)) := by
    unfold P at heq
    have cast := congrArg (fun z : ℕ => (z:ℤ)) heq
    push_cast at cast
    rw [show (d:ℤ)*u = n+3 by exact_mod_cast dx.symm,
        show (d:ℤ)*v = m+3 by exact_mod_cast dy.symm]
    linear_combination cast
  obtain ⟨hu2,w,sq,pos,dvd,big,far⟩ := sextic A B (by exact_mod_cast ua)
    (by exact_mod_cast hB) d u v (by exact_mod_cast hd) (by exact_mod_cast hu)
    (by exact_mod_cast hv) (by exact_mod_cast (show 68 ≤ d*u by omega))
    (by exact_mod_cast (show d*u+5 ≤ d*v by omega)) eq'
  have hu' : 2 ≤ u := by exact_mod_cast hu2
  exfalso
  by_cases five : 5 ∣ A ∨ 5 ∣ B
  · exact large A B hA ua hB ub r s co ne' five u v hu' hv bound cop w sq pos dvd big far
  · exact small A B hA ua hB ub r s co ne' (not_or.mp five) u v hu' hv bound cop
      w sq pos dvd big far

end OMA.R_is_19_the_least_possible_height_of_the_lcm_ratio_for_two_dis_p_0105_R1_H1_R1_H2_R1
