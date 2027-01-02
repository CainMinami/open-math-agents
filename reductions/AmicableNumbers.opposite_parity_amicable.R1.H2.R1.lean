import OMAReductions.R_AmicableNumbers_opposite_parity_amicable_R1
import Mathlib

/-! A common-prime sieve for mixed amicable pairs. Each odd prime
divisor of e+1, and also 4 if present, requires its own prime in the
common divisor. Higher prime powers have an additional restriction. -/
-- Credit: @kumagi
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/428700
-- The coprime obstruction there is replaced by prime-power descent.
namespace OMA.R_AmicableNumbers_opposite_parity_amicable_R1_H2_R1
open ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma

lemma inert {p x y : ℕ} (hp : p.Prime) (hj : jacobiSym (-2) p = -1)
    (h : p ∣ x^2+2*y^2) : p ∣ x ∧ p ∣ y := by
  have : Fact p.Prime := ⟨hp⟩
  have h' : (p : ℤ) ∣ (x : ℤ)^2 - (-2)*(y : ℤ)^2 := by
    rw [show (x : ℤ)^2 - (-2)*(y : ℤ)^2 = ((x^2 + 2*y^2 : ℕ) : ℤ) by push_cast; ring]
    exact Int.ofNat_dvd.mpr h
  obtain ⟨hx,hy⟩ := jacobiSym.prime_dvd_of_eq_neg_one hj h'
  exact ⟨Int.ofNat_dvd.mp hx,Int.ofNat_dvd.mp hy⟩

/-- Divisibility by an odd power of an inert prime forces an extra
factor on both coordinates, even without coprimality. -/
lemma descent {p : ℕ} (hp : p.Prime) (hj : jacobiSym (-2) p = -1)
    (t x y : ℕ) (hd : p^(2*t+1) ∣ x^2 + 2*y^2) :
    p^(t+1) ∣ x ∧ p^(t+1) ∣ y := by
  induction t generalizing x y with
  | zero => simpa using inert hp hj (x := x) (y := y) (by simpa using hd)
  | succ t ih =>
    obtain ⟨⟨u,rfl⟩,⟨v,rfl⟩⟩ := inert hp hj (dvd_trans (dvd_pow_self p (by omega)) hd)
    rw [show 2*(t+1)+1 = 2+(2*t+1) by omega, pow_add,
      show (p*u)^2+2*(p*v)^2 = p^2*(u^2+2*v^2) by ring] at hd
    obtain ⟨hu,hv⟩ := ih u v (Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos _) hd)
    rw [pow_succ' p (t+1)]
    exact ⟨Nat.mul_dvd_mul_left _ hu,Nat.mul_dvd_mul_left _ hv⟩
lemma minus_two {q : ℕ} (hq : 3 ≤ q) : jacobiSym (-2) (2^q-1) = -1 := by
  have h8 : 8 ∣ 2^q := pow_dvd_pow 2 hq
  have hp : 0 < 2^q := by positivity
  have ho : Odd (2^q-1) := Nat.odd_iff.mpr (by omega)
  rw [jacobiSym.mod_right (-2) ho]
  change jacobiSym (-2) ((2^q-1) % 8) = -1
  rw [show (2^q-1) % 8 = 7 by omega]
  norm_num

lemma required_prime (q : ℕ) (hq : q = 4 ∨ q.Prime ∧ q ≠ 2) :
    ∃ p : ℕ, p.Prime ∧ p ∣ 2^q-1 ∧ jacobiSym (-2) p = -1 ∧
      orderOf (2 : ZMod p) = q := by
  rcases hq with rfl | ⟨hq,hne⟩
  · refine ⟨5,by decide,by decide,by norm_num,?_⟩
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact orderOf_eq_prime_pow (p := 2) (n := 1) (by decide) (by decide)
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨p,hp,hd,hj⟩ := jacobiSym.eq_neg_one_at_prime_divisor_of_eq_neg_one
    (minus_two (q := q) (by have := hq.two_le; omega))
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨p,hp,hd,hj,orderOf_eq_prime ?_ ?_⟩
  · have h := (Nat.modEq_iff_dvd' (Nat.succ_le_of_lt (by positivity : 0 < 2^q) : 1 ≤ 2^q)).mpr hd
    have e := (ZMod.natCast_eq_natCast_iff 1 (2^q) p).mpr h
    simpa using e.symm
  · intro h
    have h' : (1 : ZMod p) = 0 := by linear_combination h
    exact one_ne_zero h'
/-- The mandatory orders are detected among primes dividing both roots.
In particular, distinct required orders need distinct prime factors. -/
theorem orders :
  ∀ e x y : ℕ, 0 < x → 2^(e+1)-1 ∣ x^2 + 2*y^2 →
    let S := (insert 4 (e+1).primeFactors).filter fun q => q ≠ 2 ∧ q ∣ e+1
    let T := (x.gcd y).primeFactors.filter fun p => jacobiSym (-2) p = -1
    S ⊆ T.image (fun p => orderOf (2 : ZMod p)) ∧ S.card ≤ T.card := by
  intro e x y hx hd S T
  suffices inc : S ⊆ T.image (fun p => orderOf (2 : ZMod p)) from
    ⟨inc,(card_le_card inc).trans card_image_le⟩
  intro q hq
  obtain ⟨hm,hn,hq⟩ := mem_filter.mp hq
  have ht : q = 4 ∨ q.Prime ∧ q ≠ 2 := by
    rcases mem_insert.mp hm with h|h
    · exact Or.inl h
    exact Or.inr ⟨Nat.prime_of_mem_primeFactors h,hn⟩
  obtain ⟨p,hp,hu,hj,ho⟩ := required_prime q ht
  have hd' := hu.trans ((Nat.pow_sub_one_dvd_pow_sub_one 2 hq).trans hd)
  obtain ⟨ha,hb⟩ := inert hp hj hd'
  exact mem_image.mpr ⟨p,mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
    ⟨hp,Nat.dvd_gcd ha hb,Nat.gcd_ne_zero_left hx.ne'⟩,hj⟩,ho⟩
/-- Exact test after specifying the exponent and the odd square root.
The odd member is determined, including all local tests. -/
def H1 : Prop :=
  ∀ e x : ℕ, 0 < e → Odd x →
    ((∃ b, IsAmicable (2^e*x^2) b ∧ Odd b) ↔
    let M := 2^(e+1) - 1
    let N := M * σ 1 (x^2)
    let b := N - 2^e*x^2
    let y := Nat.sqrt b
    let S := (insert 4 (e+1).primeFactors).filter fun q => q ≠ 2 ∧ q ∣ e+1
    let T := (x.gcd y).primeFactors.filter fun p => jacobiSym (-2) p = -1
    Odd b ∧ b = y^2 ∧
    S ⊆ T.image (fun p => orderOf (2 : ZMod p)) ∧ S.card ≤ T.card ∧
    (∀ p ∈ M.primeFactors, jacobiSym (-2) p = -1 →
      p^((M.factorization p + 1)/2) ∣ x.gcd y) ∧ σ 1 b = N)

/-- Search on the even side alone, with order and multiplicity constraints. -/
def H2 : Prop :=
  ∃ e x : ℕ, 0 < e ∧ Odd x ∧
    let M := 2^(e+1) - 1
    let N := M * σ 1 (x^2)
    let b := N - 2^e*x^2
    let y := Nat.sqrt b
    let S := (insert 4 (e+1).primeFactors).filter fun q => q ≠ 2 ∧ q ∣ e+1
    let T := (x.gcd y).primeFactors.filter fun p => jacobiSym (-2) p = -1
    Odd b ∧ b = y^2 ∧
    S ⊆ T.image (fun p => orderOf (2 : ZMod p)) ∧ S.card ≤ T.card ∧
    (∀ p ∈ M.primeFactors, jacobiSym (-2) p = -1 →
      p^((M.factorization p + 1)/2) ∣ x.gcd y) ∧ σ 1 b = N
lemma multiplicity {x y M p : ℕ} (hd : M ∣ x^2+2*y^2)
    (hp : p ∈ M.primeFactors) (hj : jacobiSym (-2) p = -1) :
    p^((M.factorization p + 1)/2) ∣ x.gcd y := by
  have h := Nat.prime_of_mem_primeFactors hp
  have hk : 0 < M.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
  let t := (M.factorization p - 1)/2
  have ht : 2*t+1 ≤ M.factorization p := by unfold t; omega
  have hd' : p^(2*t+1) ∣ x^2+2*y^2 :=
    (pow_dvd_pow p ht).trans ((Nat.ordProj_dvd M p).trans hd)
  rw [show (M.factorization p+1)/2 = t+1 by unfold t; omega]
  exact Nat.dvd_gcd_iff.mpr (descent h hj t x y hd')

lemma power_sum (e : ℕ) : σ 1 (2^e) = 2^(e+1)-1 := by
  have h := OMA.R_AmicableNumbers_opposite_parity_amicable_R1.geometric Nat.prime_two e
  rw [pow_succ']
  norm_num at h
  omega

lemma norm_dvd (e x y : ℕ) (h : (2^(e+1)-1)*σ 1 (x^2) = 2^e*x^2+y^2) :
    2^(e+1)-1 ∣ x^2+2*y^2 := by
  let M := 2^(e+1)-1
  have hp : M+1 = 2*2^e := by
    unfold M
    rw [pow_succ']
    have : 0 < 2^e := by positivity
    omega
  have he : M*x^2 + (x^2+2*y^2) = 2*(M*σ 1 (x^2)) := by
    change M * σ 1 (x^2) = _ at h
    rw [h,show M*x^2 + (x^2+2*y^2) = (M+1)*x^2+2*y^2 by ring,hp]
    ring
  exact (Nat.dvd_add_right (dvd_mul_right M (x^2))).mp
    (by rw [he]; exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
theorem pointwise : H1 := by
  intro e x he hx
  let a := 2^e*x^2
  let N := (2^(e+1)-1) * σ 1 (x^2)
  have ox : Odd (x^2) := hx.pow
  have hx' := hx.pos
  have ha : 0 < a := by unfold a; positivity
  have ev : Even a := (even_iff_two_dvd.mpr (dvd_pow_self 2 he.ne')).mul_right _
  have hs : σ 1 a = N := by
    unfold a N
    rw [isMultiplicative_sigma.map_mul_of_coprime
      ((Nat.coprime_two_left.mpr ox).pow_left e), power_sum]
  have le : a ≤ N := by
    rw [← hs, sigma_one_apply]
    exact Finset.single_le_sum (f := fun n : ℕ => n) (fun _ _ => Nat.zero_le _)
      (Nat.mem_divisors_self a ha.ne')
  constructor
  · rintro ⟨b,h,ob⟩
    have hsum : N = a+b := hs.symm.trans h.left
    have heq : N-a = b := by omega
    have hodd : Odd (σ 1 b) := by rw [h.right,add_comm]; exact ob.add_even ev
    obtain ⟨y,hy⟩ := OMA.R_AmicableNumbers_opposite_parity_amicable_R1.square_seed ob hodd
    rw [← sq] at hy
    have hd := norm_dvd e x y (hsum.trans (by rw [hy]))
    dsimp only
    rw [show (2^(e+1)-1)*σ 1 (x^2) - 2^e*x^2 = b from heq]
    have hsq : Nat.sqrt b = y := by rw [hy, Nat.sqrt_eq']
    rw [hsq]
    have f := orders e x y hx' hd
    exact ⟨ob,hy,f.1,f.2,fun _ hp hj => multiplicity hd hp hj,h.right.trans hsum.symm⟩
  · rintro ⟨ob,_,_,_,_,eb⟩
    change Odd (N-a) at ob
    have hne : a ≠ N-a := fun h => (Nat.not_even_iff_odd.mpr ob) (h ▸ ev)
    exact ⟨N-a,⟨hs.trans (Nat.add_sub_of_le le).symm,
      eb.trans (Nat.add_sub_of_le le).symm,hne⟩,ob⟩
theorem main : H1 → H2 → OMA.R_AmicableNumbers_opposite_parity_amicable_R1.H2 := by
  rintro h1 ⟨e,x,he,hx,t⟩
  obtain ⟨b,h,ob⟩ := (h1 e x he hx).mpr t
  apply OMA.R_AmicableNumbers_opposite_parity_amicable_R1.exact_split.mp
  have ev : Even (2^e*x^2) := (even_iff_two_dvd.mpr (dvd_pow_self 2 he.ne')).mul_right _
  exact ⟨_,_,h,⟨fun _ => ob,fun _ => ev⟩⟩

lemma even_first {a b : ℕ} (h : IsAmicable a b) (ev : Even a) (ob : Odd b) : H2 := by
  have ha : a ≠ 0 := by
    intro e
    have l := h.left
    rw [e, ArithmeticFunction.map_zero] at l
    have := ob.pos
    omega
  obtain ⟨A,e,_,he,h2,ha',hs⟩ :=
    OMA.R_AmicableNumbers_opposite_parity_amicable_R1.strip Nat.prime_two ha (even_iff_two_dvd.mp ev)
  have hodd : Odd A := Nat.not_even_iff_odd.mp (mt even_iff_two_dvd.mp h2)
  have hsum : Odd (σ 1 A * σ 1 (2^e)) := by
    rw [hs,h.left,add_comm]
    exact ob.add_even ev
  obtain ⟨x,rfl⟩ := OMA.R_AmicableNumbers_opposite_parity_amicable_R1.square_seed hodd (Nat.odd_mul.mp hsum).1
  have hx := (Nat.odd_mul.mp hodd).1
  rw [← sq, mul_comm] at ha'
  refine ⟨e,x,he,hx,(pointwise e x he hx).mp ⟨b,?_,ob⟩⟩
  rwa [ha']

theorem necessary (t : OMA.R_AmicableNumbers_opposite_parity_amicable_R1.H2) : H2 := by
  obtain ⟨a,b,h,hp⟩ := OMA.R_AmicableNumbers_opposite_parity_amicable_R1.exact_split.mpr t
  by_cases he : Even a
  · exact even_first h he (hp.mp he)
  exact even_first (AmicableNumbers.IsAmicable.symm h)
    (Nat.not_odd_iff_even.mp (mt hp.mpr he)) (Nat.not_even_iff_odd.mp he)

theorem criterion : OMA.R_AmicableNumbers_opposite_parity_amicable_R1.H2 ↔ H2 :=
  ⟨necessary,main pointwise⟩
end OMA.R_AmicableNumbers_opposite_parity_amicable_R1_H2_R1

