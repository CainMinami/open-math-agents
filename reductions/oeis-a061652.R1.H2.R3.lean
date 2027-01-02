import OMAReductions.R_oeis_a061652_R1

-- Credit: @retiredrats
-- Source: https://oeis.org/A061652, odd superperfect numbers.
-- The square and Euler-form observations are classical (Kanold, and
-- Dandapat, Hunsucker & Pomerance, Pacific J. Math. 57 (1975), Lemma 3,
-- https://math.dartmouth.edu/~carlp/PDF/paper10.pdf).
-- The prime-power induction below adapts my A351538 Euler-form lemmas
-- (receipt 222371). The reduction uses a common-square decomposition
-- and strict inequalities on all proper unitary divisors.

namespace OMA.R_oeis_a061652_R1_H2_R3
open Finset
open scoped ArithmeticFunction.sigma

lemma geom_mod {p m : ℕ} (hp : p % m = 1) (n : ℕ) :
    (∑ i ∈ range n, p ^ i) % m = n % m := by
  have hpm : p ≡ 1 [MOD m] := by
    change p % m = 1 % m
    calc p % m = p % m % m := (Nat.mod_mod p m).symm
      _ = 1 % m := congrArg (· % m) hp
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    have h : p ^ n ≡ 1 ^ n [MOD m] := hpm.pow n
    rw [one_pow] at h
    exact Nat.ModEq.add (show (∑ i ∈ range n, p ^ i) ≡ n [MOD m] from ih) h

lemma geom_pair (p a : ℕ) : p + 1 ∣ ∑ j ∈ range (a+a), p ^ j := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [show a+1+(a+1) = a+a+1+1 by omega, sum_range_succ, sum_range_succ, add_assoc]
    exact dvd_add ih ⟨p^(a+a), by ring⟩

lemma distinguished {p e : ℕ} (hp : p.Prime) (ho : Odd p) (he : Odd e)
    (h4 : ¬4 ∣ σ 1 (p^e)) (h3 : ¬3 ∣ σ 1 (p^e)) :
    p % 12 = 1 ∧ e % 4 = 1 ∧ e % 3 ≠ 2 := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp] at h4 h3
  have hd : p+1 ∣ ∑ i ∈ range (e+1), p^i := by
    obtain ⟨a, ha⟩ := he
    rw [show e+1=(a+1)+(a+1) by omega]
    exact geom_pair _ _
  have h4' : ¬4 ∣ p+1 := fun h => h4 (h.trans hd)
  have h3' : ¬3 ∣ p+1 := fun h => h3 (h.trans hd)
  have hpo := Nat.odd_iff.mp ho
  have hp4 : p%4=1 := by omega
  have hn : ¬3 ∣ p := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h
    omega
  have hp3 : p%3=1 := by omega
  rw [Nat.dvd_iff_mod_eq_zero,geom_mod hp4] at h4
  rw [Nat.dvd_iff_mod_eq_zero,geom_mod hp3] at h3
  have := Nat.odd_iff.mp he
  omega

lemma shape (n : ℕ) (ho : Odd n) (h4 : ¬4 ∣ σ 1 n) (h3 : ¬3 ∣ σ 1 n) :
    (Odd (σ 1 n) ∧ ∃ x : ℕ, n = x^2) ∨
    (Even (σ 1 n) ∧ ∃ p e x : ℕ, p.Prime ∧ p % 12 = 1 ∧
      e % 4 = 1 ∧ e % 3 ≠ 2 ∧ ¬p ∣ x ∧ n = p^e * x^2) := by
  induction n using Nat.recOnPrimePow with
  | zero => simp at ho
  | one =>
    exact Or.inl ⟨by norm_num [ArithmeticFunction.sigma_one_apply], 1, by simp⟩
  | prime_pow_mul r p e hp hnr he ih =>
    have hc : (p^e).Coprime r := (hp.coprime_iff_not_dvd.mpr hnr).pow_left e
    have hs : σ 1 (p^e * r) = σ 1 (p^e) * σ 1 r :=
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hc
    rw [hs] at h4 h3 ⊢
    obtain ⟨hpe, hr⟩ := Nat.odd_mul.mp ho
    have hpo := (Nat.odd_pow_iff he.ne').mp hpe
    have hind := ih hr (fun h => h4 (dvd_mul_of_dvd_right h _))
      (fun h => h3 (dvd_mul_of_dvd_right h _))
    have hg : σ 1 (p^e) % 2 = (e+1)%2 := by
      rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
      exact geom_mod (Nat.odd_iff.mp hpo) _
    rcases Nat.even_or_odd e with even | odd
    · have hso : Odd (σ 1 (p^e)) := Nat.odd_iff.mpr (by
        have := Nat.even_iff.mp even
        omega)
      obtain ⟨a, ea⟩ := even
      rcases hind with ⟨hro,x,hx⟩ | ⟨hre,q,b,x,hq,hq12,hb,hb',hnq,hx⟩
      · exact Or.inl ⟨hso.mul hro,p^a*x,by rw [ea,hx,pow_add]; ring⟩
      · have hpq : ¬q ∣ p := by
          intro h
          have e' : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp h
          have hbpos : b ≠ 0 := by omega
          exact hnr (by rw [hx,← e']; exact dvd_mul_of_dvd_left (dvd_pow_self q hbpos) _)
        have hq' : ¬q ∣ p^a * x := fun h => (hq.dvd_mul.mp h).elim
          (fun u => hpq (hq.dvd_of_dvd_pow u)) hnq
        exact Or.inr ⟨hre.mul_left _,q,b,p^a*x,hq,hq12,hb,hb',hq',by rw [ea,hx,pow_add]; ring⟩
    · have hse : Even (σ 1 (p^e)) := Nat.even_iff.mpr (by
        have := Nat.odd_iff.mp odd
        omega)
      obtain ⟨p12,e4,e3⟩ := distinguished hp hpo odd
        (fun h => h4 (dvd_mul_of_dvd_left h _)) (fun h => h3 (dvd_mul_of_dvd_left h _))
      rcases hind with ⟨_,x,hx⟩ | ⟨hre,_⟩
      · have hn : ¬p ∣ x := by
          intro h
          exact hnr (by rw [hx, pow_two]; exact dvd_mul_of_dvd_left h _)
        exact Or.inr ⟨hse.mul_right _,p,e,x,hp,p12,e4,e3,hn,by rw [hx]⟩
      · exact (h4 (show 2*2 ∣ _ from Nat.mul_dvd_mul
          (even_iff_two_dvd.mp hse) (even_iff_two_dvd.mp hre))).elim


lemma odd_square {k : ℕ} (ho : Odd k) (hs : Odd (σ 1 k)) :
    ∃ x : ℕ, k = x^2 := by
  induction k using Nat.recOnPrimePow with
  | zero => simp at ho
  | one => exact ⟨1,by simp⟩
  | prime_pow_mul n p e hp hd he ih =>
    have hc := (hp.coprime_iff_not_dvd.mpr hd).pow_left e
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hc] at hs
    obtain ⟨hs1,hs2⟩ := Nat.odd_mul.mp hs
    obtain ⟨ho1,ho2⟩ := Nat.odd_mul.mp ho
    obtain ⟨x,hx⟩ := ih ho2 hs2
    have ep : Even e := by
      have ht := Nat.odd_iff.mp hs1
      rw [ArithmeticFunction.sigma_one_apply_prime_pow hp,
        geom_mod (Nat.odd_iff.mp ((Nat.odd_pow_iff he.ne').mp ho1))] at ht
      exact Nat.even_iff.mpr (by omega)
    obtain ⟨i,hi⟩ := ep
    exact ⟨p^i*x,by rw [hx,hi,pow_add];ring⟩

/-- If AB is a square, the parts remaining after removing their gcd
are coprime squares, even though A and B need not be coprime. -/
lemma common_square {A B x : ℕ} (hA : 0 < A) (hb : A*B = x^2) :
    ∃ g u v : ℕ, 0 < g ∧ u.Coprime v ∧ A = g*u^2 ∧ B = g*v^2 ∧ g = Nat.gcd A B := by
  let g := Nat.gcd A B
  let a := A / g
  let b := B / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hA
  have hc : a.Coprime b := Nat.coprime_div_gcd_div_gcd hg
  have h1 : g*a=A := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have h2 : g*b=B := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have he : g^2 * (a*b) = x^2 := by
    calc g^2*(a*b) = (g*a)*(g*b) := by ring
      _ = x^2 := by rw [h1,h2,hb]
  obtain ⟨z,hz⟩ := (Nat.pow_dvd_pow_iff (show (2:ℕ) ≠ 0 by decide)).mp
    (show g^2 ∣ x^2 from ⟨a*b,he.symm⟩)
  rw [hz,mul_pow] at he
  have hm := Nat.eq_of_mul_eq_mul_left (show 0 < g^2 by positivity) he
  obtain ⟨u,hu⟩ := exists_eq_pow_of_mul_eq_pow
    (Nat.isUnit_iff.mpr hc.gcd_eq_one) hm
  obtain ⟨v,hv⟩ := exists_eq_pow_of_mul_eq_pow
    (Nat.isUnit_iff.mpr hc.symm.gcd_eq_one) ((Nat.mul_comm _ _).trans hm)
  have hu' : u ∣ a := by rw [hu,pow_two];exact dvd_mul_right _ _
  have hv' : v ∣ b := by rw [hv,pow_two];exact dvd_mul_right _ _
  refine ⟨g,u,v,hg,(hc.of_dvd_left hu').of_dvd_right hv',?_,?_,rfl⟩
  · rw [← hu,h1]
  · rw [← hv,h2]

/-- Multiplying every divisor of b by a injects into the divisors of a*b. -/
lemma scale_sigma {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    a * σ 1 b ≤ σ 1 (a*b) ∧ (1 < a → a * σ 1 b < σ 1 (a*b)) := by
  let F := b.divisors.image (fun d => a*d)
  have hsub : F ⊆ (a*b).divisors := by
    intro n hn
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hn
    exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_left _ (Nat.mem_divisors.mp hd).1,
      (Nat.mul_pos ha hb).ne'⟩
  have eq : a * σ 1 b = ∑ d ∈ F,d := by
    rw [ArithmeticFunction.sigma_one_apply,Finset.mul_sum]
    unfold F
    rw [sum_image]
    exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left ha h
  rw [eq,ArithmeticFunction.sigma_one_apply]
  refine ⟨sum_le_sum_of_subset hsub,?_⟩
  intro ha1
  have hnot : 1 ∉ F := by
    intro h
    obtain ⟨d,_,hd⟩ := mem_image.mp h
    have ha' : a ∣ 1 := ⟨d,hd.symm⟩
    have := Nat.le_of_dvd (by decide : 0 < 1) ha'
    omega
  have hi : insert 1 F ⊆ (a*b).divisors :=
    insert_subset (Nat.mem_divisors.mpr ⟨one_dvd _, (Nat.mul_pos ha hb).ne'⟩) hsub
  have h := sum_le_sum_of_subset (f:=fun d : ℕ => d) hi
  rw [sum_insert hnot] at h
  exact lt_of_lt_of_le (Nat.lt_add_of_pos_left (by decide)) h

lemma sigma_positive {n : ℕ} (hn : 0 < n) : 0 < σ 1 n := by
  have h := (scale_sigma hn (by decide : 0<1)).1
  exact lt_of_lt_of_le hn (by simpa [ArithmeticFunction.sigma_one_apply] using h)

lemma sigma_strict {n : ℕ} (hn : 1 < n) : n < σ 1 n := by
  have h := (scale_sigma (show 0 < n by omega) (by decide : 0<1)).2 hn
  simpa [ArithmeticFunction.sigma_one_apply] using h


/-- Proper unitary factors on either side of the equation give
strictly deficient second iterates when the first iterate is odd. -/
lemma unitary_bound {k d e : ℕ} (hk : 0 < k) (hss : σ 1 (σ 1 k) = 2*k)
    (he : 1 < e) (hc : d.Coprime e)
    (factor : d*e=k ∨ (d*e=σ 1 k ∧ Odd (σ 1 d))) :
    σ 1 (σ 1 d) < 2*d := by
  have pe : 0 < e := by omega
  have pk := sigma_positive hk
  have pd : 0 < d := by
    by_contra! hd
    have h : d = 0 := by omega
    rw [h,zero_mul] at factor
    omega
  have pD := sigma_positive pd
  have pDD := sigma_positive pD
  have pE := sigma_positive pe
  have eq : σ 1 (d*e) = σ 1 d * σ 1 e :=
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hc
  have hle : σ 1 e * σ 1 (σ 1 d) ≤ 2*(d*e) := by
    rcases factor with hk'|⟨hm,odd⟩
    · have h := (scale_sigma pE pD).1
      rw [Nat.mul_comm (σ 1 e) (σ 1 d),← eq,hk',hss] at h
      rwa [hk']
    · rw [hm,hss] at eq
      have even : Even (σ 1 e) := by
        by_contra h
        have hh := Nat.odd_iff.mp (odd.mul (Nat.not_even_iff_odd.mp h))
        omega
      obtain ⟨w,hw⟩ := even
      have pw : 0 < w := by omega
      have heq : k = w * σ 1 d := by
        apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 by decide)
        rw [eq,hw];ring
      have h := (scale_sigma pw pD).1
      rw [← heq] at h
      rw [hm,hw]
      calc (w+w)*σ 1 (σ 1 d) = 2*(w*σ 1 (σ 1 d)) := by ring
        _ ≤ 2*σ 1 k := Nat.mul_le_mul_left 2 h
  have lt := (Nat.mul_lt_mul_of_pos_right (sigma_strict he) pDD).trans_le hle
  rw [show 2*(d*e)=e*(2*d) by ring] at lt
  exact Nat.lt_of_mul_lt_mul_left lt

/-- The square cofactor has a quantitative deficit. In particular
the deficit grows at least linearly in y^2 for a fixed prime q. -/
lemma gap {k q a y A B : ℕ} (hq : q.Prime) (ha : 0 < a)
    (hA : 1 < A) (hB : 0 < B)
    (hqsum : σ 1 (q^a) = 2*A) (hk : k=A*B) (hS : σ 1 k = q^a*y^2) :
    (q+1) * σ 1 B < 2*q*y^2 := by
  have hq0 := hq.pos
  have lower : (q+1) * q^a ≤ 2*q*A := by
    obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
    rw [hi] at hqsum ⊢
    rw [ArithmeticFunction.sigma_one_apply_prime_pow hq,sum_range_succ] at hqsum
    have hi' : q^i ≤ ∑ j ∈ range (i+1), q^j :=
      single_le_sum (f:=fun j : ℕ => q^j) (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega))
    calc (q+1)*q^(i+1) = q*(q^i+q^(i+1)) := by ring
      _ ≤ q*(2*A) := Nat.mul_le_mul_left _ (by omega)
      _ = 2*q*A := by ring
  have hs := (scale_sigma (show 0 < A by omega) hB).2 hA
  rw [← hk,hS] at hs
  apply Nat.lt_of_mul_lt_mul_left (a:=q^a)
  calc q^a*((q+1)*σ 1 B) = (q+1)*q^a*σ 1 B := by ring
    _ ≤ 2*q*A*σ 1 B := Nat.mul_le_mul_right _ lower
    _ = 2*q*(A*σ 1 B) := by ring
    _ < 2*q*(q^a*y^2) := Nat.mul_lt_mul_of_pos_left hs (by positivity)
    _ = q^a*(2*q*y^2) := by ring


lemma other_gap {k q a y A B : ℕ}
    (hA : 1 < A) (hB : σ 1 (y^2) = B) (hk : k=A*B) (hS : σ 1 k = q^a*y^2)
    (hy : 1 < y) : σ 1 A < q^a := by
  have hy2 : 1 < y^2 := by nlinarith
  have hlt := sigma_strict hy2
  rw [hB] at hlt
  have h := (scale_sigma (show 0 < B by omega) (show 0 < A by omega)).1
  rw [Nat.mul_comm B A,← hk,hS] at h
  have h' := (Nat.mul_lt_mul_of_pos_right hlt
    (sigma_positive (show 0 < A by omega))).trans_le h
  rw [Nat.mul_comm (q^a)] at h'
  exact Nat.lt_of_mul_lt_mul_left h'

/-- If the two divisor sums, after removing the single factor of 2,
are coprime, each is a square. Multiplicativity separates the last
remaining equation into two independent evaluations. -/
def H1 : Prop :=
  ∀ q a y u v : ℕ, q.Prime → q%12=1 → a%4=1 → a%3≠2 →
    Odd y → ¬q ∣ y → u.Coprime v → Odd (u*v) → ¬3 ∣ u*v →
    σ 1 (q^a) = 2*u^2 → σ 1 (y^2) = v^2 →
    (q+1)*σ 1 (v^2) < 2*q*y^2 → (1 < y → σ 1 (u^2) < q^a) →
    (∀ d e : ℕ, 1 < e → d.Coprime e →
      (d*e = (u*v)^2 ∨ (d*e = q^a*y^2 ∧ Odd (σ 1 d))) → σ 1 (σ 1 d) < 2*d) →
    σ 1 (u^2) * σ 1 (v^2) ≠ q^a*y^2

/-- A nontrivial gcd g is at least five, and the two sums are g
times coprime squares. The same deficit tests still apply to both
sides without assuming that the factors of g are disjoint from u,v. -/
def H2 : Prop :=
  ∀ q a y g u v : ℕ, q.Prime → q%12=1 → a%4=1 → a%3≠2 →
    Odd y → ¬q ∣ y → 5 ≤ g → u.Coprime v → Odd (g*u*v) → ¬3 ∣ g*u*v →
    σ 1 (q^a) = 2*(g*u^2) → σ 1 (y^2) = g*v^2 →
    (q+1)*σ 1 (g*v^2) < 2*q*y^2 → (1 < y → σ 1 (g*u^2) < q^a) →
    (∀ d e : ℕ, 1 < e → d.Coprime e →
      (d*e = (g*u*v)^2 ∨ (d*e = q^a*y^2 ∧ Odd (σ 1 d))) → σ 1 (σ 1 d) < 2*d) →
    σ 1 ((g*u*v)^2) ≠ q^a*y^2

theorem main : H1 → H2 → OMA.R_oeis_a061652_R1.H2 := by
  intro separate overlap k hk hs hk3 hss
  have hk2 := Nat.odd_iff.mp hk
  have hk0 : 0 < k := by omega
  obtain ⟨x,hx⟩ := odd_square hk hs
  have h4 : ¬4 ∣ σ 1 (σ 1 k) := by omega
  have h3 : ¬3 ∣ σ 1 (σ 1 k) := by omega
  rcases shape _ hs h4 h3 with ⟨h,_⟩ | ⟨_,q,a,y,hq,hq12,ha,ha3,hqy,hS⟩
  · have := Nat.odd_iff.mp h
    omega
  have hyo := (Nat.odd_pow_iff (by decide : (2:ℕ) ≠ 0)).mp
    (Nat.odd_mul.mp (hS ▸ hs : Odd (q^a*y^2))).2
  have hy0 : 0 < y := by have := Nat.odd_iff.mp hyo;omega
  have ha0 : 0 < a := by omega
  have hq13 : 13 ≤ q := by have := hq.two_le;omega
  have hqpow : 13 ≤ q^a := hq13.trans (Nat.le_self_pow ha0.ne' q)
  have hlarge := sigma_strict (show 1 < q^a by omega)
  have hd : 2 ∣ σ 1 (q^a) := by
    rw [ArithmeticFunction.sigma_one_apply_prime_pow hq,Nat.dvd_iff_mod_eq_zero,
      geom_mod (show q%2=1 by omega)]
    omega
  obtain ⟨A,hA⟩ := hd
  have hA1 : 1 < A := by omega
  let B := σ 1 (y^2)
  have hB0 : 0 < B := sigma_positive (pow_pos hy0 _)
  have hprod : k = A*B := by
    have h := hss
    rw [hS, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
      (((hq.coprime_iff_not_dvd.mpr hqy).pow_left a).pow_right 2),
      hA,mul_assoc] at h
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h.symm
  have hg := gap hq ha0 hA1 hB0 hA hprod hS
  have hother := other_gap (y:=y) hA1 rfl hprod hS
  obtain ⟨g,u,v,pg,cop,hu,hv,_⟩ := common_square (show 0 < A by omega) (hprod.symm.trans hx)
  have eq : k = (g*u*v)^2 := by rw [hprod,hu,hv];ring
  have odd := (Nat.odd_pow_iff (by decide : (2:ℕ) ≠ 0)).mp (eq ▸ hk : Odd ((g*u*v)^2))
  have ne3 : ¬3 ∣ g*u*v := by
    intro h
    exact hk3 (by rw [eq,pow_two];exact dvd_mul_of_dvd_left h _)
  have bounds (d e : ℕ) (he : 1 < e) (hc : d.Coprime e)
      (factor : d*e = (g*u*v)^2 ∨ (d*e = q^a*y^2 ∧ Odd (σ 1 d))) :
      σ 1 (σ 1 d) < 2*d := by
    rw [← eq, ← hS] at factor
    exact unitary_bound hk0 hss he hc factor
  have hv' : σ 1 (y^2) = g*v^2 := hv
  rw [hu] at hA hother
  rw [hv] at hg
  by_cases one : g=1
  · simp only [one,one_mul] at odd ne3 hA hv' hg hother bounds eq
    apply separate q a y u v hq hq12 ha ha3 hyo hqy cop odd ne3 hA hv' hg hother bounds
    rw [eq,mul_pow,ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
      ((cop.pow_left 2).pow_right 2)] at hS
    exact hS
  · have g5 : 5 ≤ g := by
      have hgo := Nat.odd_iff.mp (Nat.odd_mul.mp (Nat.odd_mul.mp odd).1).1
      have g3 : ¬3 ∣ g := fun h => ne3 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _)
      omega
    apply overlap q a y g u v hq hq12 ha ha3 hyo hqy g5 cop odd ne3 hA hv' hg hother bounds
    rw [← eq]
    exact hS

end OMA.R_oeis_a061652_R1_H2_R3
