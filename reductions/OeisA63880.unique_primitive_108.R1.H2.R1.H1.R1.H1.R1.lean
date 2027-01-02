import OMAReductions.R_OeisA63880_unique_primitive_108_R1_H2_R1_H1_R1

/-!
The ratio estimates and decomposition by unitary divisors below are
adapted from FourPrimeRatios in the parent reduction, for five primes. The first prime must be
3 and the second one of 5, 7 or 11. This also bounds the third prime.
The remaining cases concern explicit products of rational numbers.
-/
open OeisA63880
open scoped ArithmeticFunction.sigma

namespace FivePrimeRatios

private def ratio (p : ℕ) (x : ℚ) : ℚ :=
  ((p:ℚ)*x-1)/(((p:ℚ)-1)*(x+1))

private def value (p a : ℕ) := ratio p ((p:ℚ)^a)
private def limit (p : ℕ) : ℚ := p / ((p:ℚ)-1)

private theorem ratio_mono {p : ℕ} (hp : 2 ≤ p) {x y : ℚ}
    (hx : 0 ≤ x) (hxy : x ≤ y) : ratio p x ≤ ratio p y := by
  have h : (2:ℚ) ≤ p := by exact_mod_cast hp
  have hy : 0 ≤ y := hx.trans hxy
  unfold ratio
  apply (div_le_div_iff₀ (mul_pos (by linarith) (by linarith))
    (mul_pos (by linarith) (by linarith))).2
  nlinarith only [mul_nonneg (sub_nonneg.mpr hxy) (show 0 ≤ (p:ℚ)^2-1 by nlinarith)]

private theorem ratio_upper {p : ℕ} (hp : 2 ≤ p) {x : ℚ} (hx : 0 ≤ x) :
    ratio p x ≤ (p:ℚ)/(p-1) := by
  have h : (2:ℚ) ≤ p := by exact_mod_cast hp
  unfold ratio
  apply (div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by linarith)).2
  nlinarith

private theorem ratio_sigma {p : ℕ} (hp : p.Prime) (a : ℕ) :
    ratio p ((p:ℚ)^a) = (σ 1 (p^a) : ℚ)/((p:ℚ)^a+1) := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
  change p = k+1 at hk
  have hg := geom_sum_mul_add k (a+1)
  rw [← hk, ← ArithmeticFunction.sigma_one_apply_prime_pow hp, pow_succ] at hg
  have he : (σ 1 (p^a):ℚ) * k + 1 = (p:ℚ)^a*p := by exact_mod_cast hg
  have hl : (2:ℚ) ≤ p := by exact_mod_cast hp.two_le
  have hk' : (p:ℚ) = k+1 := by exact_mod_cast hk
  have hx : 0 < (p:ℚ)^a+1 := by positivity
  unfold ratio
  rw [div_mul_eq_div_div, div_left_inj' hx.ne']
  apply (div_eq_iff (by linarith : (p:ℚ)-1 ≠ 0)).2
  have hk2 : (p:ℚ)-1 = k := by linarith
  rw [hk2]
  linarith


private theorem value_mono {p a b : ℕ} (hp : 2 ≤ p) (hab : a ≤ b) :
    value p a ≤ value p b := by
  apply ratio_mono hp (by positivity)
  apply pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ p by omega)) hab

private theorem value_limit {p : ℕ} (hp : 2 ≤ p) (a : ℕ) : value p a ≤ limit p :=
  ratio_upper hp (by positivity)

private theorem value_nonneg {p : ℕ} (hp : 2 ≤ p) (a : ℕ) : 0 ≤ value p a := by
  have h : 2 ≤ (p:ℚ) := by exact_mod_cast hp
  have hx : 1 ≤ (p:ℚ)^a := one_le_pow₀ (by linarith)
  unfold value ratio
  apply div_nonneg _ (mul_nonneg (by linarith) (by positivity))
  nlinarith only [h,hx,mul_nonneg (show 0≤(p:ℚ)-1 by linarith) (show 0≤(p:ℚ)^a-1 by linarith)]

private theorem one_le_value {p a : ℕ} (hp : 2 ≤ p) (ha : 1 ≤ a) : 1 ≤ value p a := by
  have h : 2 ≤ (p:ℚ) := by exact_mod_cast hp
  have he : value p 1 = 1 := by
    unfold value ratio
    rw [pow_one,div_eq_iff (mul_ne_zero (by linarith) (by linarith))]
    ring
  exact he ▸ value_mono hp ha

private theorem limit_anti {j p : ℕ} (hj : 2 ≤ j) (hjp : j ≤ p) : limit p ≤ limit j := by
  have hj' : 2 ≤ (j:ℚ) := by exact_mod_cast hj
  have hp' : (j:ℚ) ≤ p := by exact_mod_cast hjp
  unfold limit
  apply (div_le_div_iff₀ (by linarith) (by linarith)).2
  linarith

private theorem exponent_two_lower {s a u : ℕ} (hs : 2 ≤ s) (hu : s ≤ u) (ha : 2 ≤ a) :
    ((u:ℚ)+2)/(u+1) ≤ value s a := by
  apply le_trans _ (value_mono hs ha)
  have hs' : 2 ≤ (s:ℚ) := by exact_mod_cast hs
  have hu' : (s:ℚ) ≤ u := by exact_mod_cast hu
  have mono : ((u:ℚ)+2)/(u+1) ≤ ((s:ℚ)+2)/(s+1) := by
    apply (div_le_div_iff₀ (by linarith) (by linarith)).2
    linarith
  apply mono.trans
  unfold value ratio
  apply (div_le_div_iff₀ (by linarith) (mul_pos (by linarith) (by positivity))).2
  nlinarith only [sq_nonneg ((s:ℚ)-1)]

/-- An upper endpoint of zero denotes an unbounded interval. -/
private theorem splitUnitary {m q : ℕ} (hm : 0 < m) (hq : IsPrimePow q)
    (hc : q.Coprime m) :
    unitaryDivisors (m*q) = unitaryDivisors m ∪ (unitaryDivisors m).image (· * q) := by
  have hq0 := hq.pos
  ext d
  simp only [unitaryDivisors, Finset.mem_filter, Nat.mem_divisors, Finset.mem_union,
    Finset.mem_image]
  constructor
  · rintro ⟨⟨hd, -⟩, hcd⟩
    obtain ⟨t, ht⟩ := hd
    have hd0 : 0 < d := Nat.pos_of_mul_pos_right (ht ▸ Nat.mul_pos hm hq0)
    rw [ht, Nat.mul_div_cancel_left _ hd0] at hcd
    have hqt : q ∣ d*t := ht ▸ dvd_mul_left q m
    rcases (hcd.isPrimePow_dvd_mul hq).1 hqt with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · have he : m = b*t := Nat.eq_of_mul_eq_mul_right hq0 (by linear_combination ht)
      subst m
      have hb : 0 < b := Nat.pos_of_mul_pos_left hd0
      exact Or.inr ⟨b, ⟨⟨dvd_mul_right _ _, hm.ne'⟩, by
        simpa [Nat.mul_div_cancel_left _ hb] using (Nat.coprime_mul_iff_left.1 hcd).2⟩, mul_comm ..⟩
    · have he : m = d*b := Nat.eq_of_mul_eq_mul_right hq0 (by linear_combination ht)
      subst m
      exact Or.inl ⟨⟨dvd_mul_right _ _, hm.ne'⟩, by
        simpa [Nat.mul_div_cancel_left _ hd0] using (Nat.coprime_mul_iff_right.1 hcd).2⟩
  · rintro (⟨⟨⟨t, rfl⟩, -⟩, hcd⟩ | ⟨b, ⟨⟨⟨t, rfl⟩, -⟩, hcd⟩, rfl⟩)
    · have hd := Nat.pos_of_mul_pos_right hm
      rw [Nat.mul_div_cancel_left _ hd] at hcd
      refine ⟨⟨dvd_mul_of_dvd_left (dvd_mul_right d t) q, (Nat.mul_pos hm hq0).ne'⟩, ?_⟩
      rw [mul_assoc, Nat.mul_div_cancel_left _ hd]
      exact hcd.mul_right (Nat.coprime_mul_iff_right.1 hc).1.symm
    · have hb := Nat.pos_of_mul_pos_right hm
      rw [Nat.mul_div_cancel_left _ hb] at hcd
      refine ⟨⟨mul_dvd_mul (dvd_mul_right b t) dvd_rfl, (Nat.mul_pos hm hq0).ne'⟩, ?_⟩
      rw [mul_right_comm b t q, Nat.mul_div_cancel_left _ (Nat.mul_pos hb hq0)]
      exact hcd.mul_left (Nat.coprime_mul_iff_right.1 hc).2

private theorem unitarySum {m q : ℕ} (hm : 0 < m) (hq : IsPrimePow q)
    (hc : q.Coprime m) : usigma (m*q) = usigma m * (q+1) := by
  have dis : Disjoint (unitaryDivisors m) ((unitaryDivisors m).image (· * q)) := by
    rw [Finset.disjoint_left]
    intro d hd hd'
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.1 hd'
    have dvd : b*q ∣ m := (Nat.mem_divisors.1 (Finset.mem_filter.1 hd).1).1
    exact hq.ne_one (hc.eq_one_of_dvd ((dvd_mul_left q b).trans dvd))
  unfold usigma
  rw [splitUnitary hm hq hc, Finset.sum_union dis,
    Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_right hq.pos h),
    ← Finset.sum_mul, mul_add, mul_one, add_comm]


private theorem equality5 {p q r s t a b c d f : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (ht : t.Prime)
    (hpq : p < q) (hqr : q < r) (hrs : r < s) (hst : s < t)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (hf : 0 < f)
    (h : A (p^a*q^b*r^c*s^d*t^f)) :
    value p a * value q b * value r c * value s d * value t f = 2 := by
  have cop {i j : ℕ} (hi : i.Prime) (hj : j.Prime) (hij : i < j) (u v : ℕ) :
      (i^u).Coprime (j^v) := ((Nat.coprime_primes hi hj).2 hij.ne).pow u v
  have pq := cop hp hq hpq a b
  have pqr := (cop hp hr (hpq.trans hqr) a c).mul_left (cop hq hr hqr b c)
  have pqrs := ((cop hp hs ((hpq.trans hqr).trans hrs) a d).mul_left
    (cop hq hs (hqr.trans hrs) b d)).mul_left (cop hr hs hrs c d)
  have pqrst := (((cop hp ht (by omega) a f).mul_left (cop hq ht (by omega) b f)).mul_left
    (cop hr ht (by omega) c f)).mul_left (cop hs ht hst d f)
  have primePower {i t : ℕ} (hi : i.Prime) (ht : 0 < t) : IsPrimePow (i^t) :=
    (isPrimePow_nat_iff _).2 ⟨i,t,hi,ht,rfl⟩
  have U := unitarySum (m:=1) (q:=p^a) (by decide) (primePower hp ha) (Nat.coprime_one_right _)
  have unit : usigma 1 = 1 := by decide
  simp only [one_mul,unit] at U
  have ppos := hp.pos
  have qpos := hq.pos
  have rpos := hr.pos
  have spos := hs.pos
  have hn := h.2
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime pqrst,
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime pqrs,
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime pqr,
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime pq,
      unitarySum (by positivity) (primePower ht hf) pqrst.symm,
      unitarySum (by positivity) (primePower hs hd) pqrs.symm,
      unitarySum (by positivity) (primePower hr hc) pqr.symm,
      unitarySum (pow_pos hp.pos a) (primePower hq hb) pq.symm,U] at hn
  unfold value
  rw [ratio_sigma hp,ratio_sigma hq,ratio_sigma hr,ratio_sigma hs,ratio_sigma ht]
  field_simp
  rw [Nat.mul_comm 2 _] at hn
  exact_mod_cast hn

private theorem cap5 {p q r s t a b c d f P Q R S T : ℕ}
    (hP : 2 ≤ P) (hQ : 2 ≤ Q) (hR : 2 ≤ R) (hS : 2 ≤ S) (hT : 2 ≤ T)
    (pi : P ≤ p) (qi : Q ≤ q) (ri : R ≤ r) (si : S ≤ s) (ti : T ≤ t)
    (h : value p a * value q b * value r c * value s d * value t f = 2) :
    2 ≤ limit P * limit Q * limit R * limit S * limit T := by
  have bd {v k i : ℕ} (hk : 2 ≤ k) (le : k ≤ v) : value v i ≤ limit k :=
    (value_limit (hk.trans le) i).trans (limit_anti hk le)
  have vp := value_nonneg (hP.trans pi) a
  have vq := value_nonneg (hQ.trans qi) b
  have vr := value_nonneg (hR.trans ri) c
  have vs := value_nonneg (hS.trans si) d
  have vt := value_nonneg (hT.trans ti) f
  have ap := bd (i:=a) hP pi
  have aq := bd (i:=b) hQ qi
  have ar := bd (i:=c) hR ri
  have as' := bd (i:=d) hS si
  have at' := bd (i:=f) hT ti
  rw [← h]
  exact mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul ap aq vq (vp.trans ap)) ar vr
    (mul_nonneg (vp.trans ap) (vq.trans aq))) as' vs
    (mul_nonneg (mul_nonneg (vp.trans ap) (vq.trans aq)) (vr.trans ar))) at' vt
    (mul_nonneg (mul_nonneg (mul_nonneg (vp.trans ap) (vq.trans aq)) (vr.trans ar)) (vs.trans as'))

private theorem support5 {p q r s t a b c d f : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (ht : t.Prime)
    (p3 : 3 ≤ p) (pq : p < q) (qr : q < r) (rs : r < s) (st : s < t)
    (eqn : value p a * value q b * value r c * value s d * value t f = 2) :
    p=3 ∧ (q=5 ∨ q=7 ∨ q=11) ∧ r<47 ∧ (q=7 → r<23) ∧ (q=11 → r<17) := by
  have gap {u v : ℕ} (hu : u.Prime) (hv : v.Prime) (hh : 3 ≤ u) (lt : u < v) : u+2 ≤ v := by
    obtain ⟨i,hi⟩ := hu.odd_of_ne_two (by omega)
    obtain ⟨j,hj⟩ := hv.odd_of_ne_two (by omega)
    omega
  have gq := gap hp hq p3 pq
  have gr := gap hq hr (by omega) qr
  have gs := gap hr hs (by omega) rs
  have gt := gap hs ht (by omega) st
  have p5 : p < 5 := by
    by_contra! big
    have bad := cap5 (P:=5) (Q:=7) (R:=9) (S:=11) (T:=13) (by decide) (by decide) (by decide)
      (by decide) (by decide) big (by omega) (by omega) (by omega) (by omega) eqn
    norm_num [limit] at bad
  have ep : p=3 := by interval_cases p <;> norm_num at hp; decide
  have q13 : q < 13 := by
    by_contra! big
    have bad := cap5 (P:=3) (Q:=13) (R:=15) (S:=17) (T:=19) (by decide) (by decide) (by decide)
      (by decide) (by decide) p3 big (by omega) (by omega) (by omega) eqn
    norm_num [limit] at bad
  have q5 : 5 ≤ q := by omega
  have eq : q=5 ∨ q=7 ∨ q=11 := by interval_cases q <;> norm_num at hq <;> decide
  refine ⟨ep,eq,?_,?_,?_⟩
  · by_contra! big
    have bad := cap5 (P:=3) (Q:=5) (R:=47) (S:=47) (T:=47) (by decide) (by decide) (by decide)
      (by decide) (by decide) p3 (by omega) big (by omega) (by omega) eqn
    norm_num [limit] at bad
  · intro h
    by_contra! big
    have bad := cap5 (P:=3) (Q:=7) (R:=23) (S:=23) (T:=23) (by decide) (by decide) (by decide)
      (by decide) (by decide) p3 (by omega) big (by omega) (by omega) eqn
    norm_num [limit] at bad
  · intro h
    by_contra! big
    have bad := cap5 (P:=3) (Q:=11) (R:=17) (S:=17) (T:=17) (by decide) (by decide) (by decide)
      (by decide) (by decide) p3 (by omega) big (by omega) (by omega) eqn
    norm_num [limit] at bad

end FivePrimeRatios

namespace OMA.R_OeisA63880_unique_primitive_108_R1_H2_R1_H1_R1_H1_R1

open OeisA63880 FivePrimeRatios

def H1 : Prop :=
  ∀ q r s t a b c d f : ℕ, ((q=11 ∧ r<17) ∨ (q=7 ∧ 17≤r ∧ r<23) ∨ (q=5 ∧ 32≤r ∧ r<47)) →
    r.Prime → s.Prime → t.Prime → q < r → r < s → s < t →
    2 ≤ a → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ f →
    let v := fun (m j : ℕ) => ((m:ℚ)*(m:ℚ)^j-1)/(((m:ℚ)-1)*((m:ℚ)^j+1))
    v 3 a * v q b * v r c * v s d * v t f ≠ 2

def H2 : Prop :=
  ∀ q r s t a b c d f : ℕ, (q=7 ∧ r<17) →
    r.Prime → s.Prime → t.Prime → q < r → r < s → s < t →
    2 ≤ a → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ f →
    let v := fun (m j : ℕ) => ((m:ℚ)*(m:ℚ)^j-1)/(((m:ℚ)-1)*((m:ℚ)^j+1))
    v 3 a * v q b * v r c * v s d * v t f ≠ 2

def H3 : Prop :=
  ∀ q r s t a b c d f : ℕ, (q=5 ∧ r<32) →
    r.Prime → s.Prime → t.Prime → q < r → r < s → s < t →
    2 ≤ a → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ f →
    let v := fun (m j : ℕ) => ((m:ℚ)*(m:ℚ)^j-1)/(((m:ℚ)-1)*((m:ℚ)^j+1))
    v 3 a * v q b * v r c * v s d * v t f ≠ 2

theorem main : H1 → H2 → H3 → OMA.R_OeisA63880_unique_primitive_108_R1_H2_R1_H1_R1.H1 := by
  classical
  intro h1 h2 h3 n _ ho hA hpow hcard _ _ _
  let P := n.primeFactors
  let e : Fin 5 ≃o P := P.orderIsoOfFin hcard
  let p (i : Fin 5) : ℕ := e i
  let a (i : Fin 5) := n.factorization (p i)
  have info (i : Fin 5) : (p i).Prime ∧ 3 ≤ p i ∧ 0 < a i ∧ 2 ≤ a i := by
    have mem : p i ∈ n.primeFactors := (e i).property
    obtain ⟨hp, hdvd, _⟩ := Nat.mem_primeFactors.mp mem
    have h2 := hpow (p i) (e i).property
    have hfac2 : 2 ≤ n.factorization (p i) :=
      (hp.pow_dvd_iff_le_factorization hA.1.ne').1 h2
    have h3 : 3 ≤ p i := by
      have hpo : Odd (p i) := ho.of_dvd_nat hdvd
      have hp2 := hp.two_le
      obtain ⟨k, hk⟩ := hpo
      omega
    have ha0 : 0 < a i := by change 0 < n.factorization (p i); omega
    exact ⟨hp, h3, ha0, hfac2⟩
  have inc : StrictMono p := e.strictMono
  have fac : p 0 ^ a 0 * p 1 ^ a 1 * p 2 ^ a 2 * p 3 ^ a 3 * p 4 ^ a 4 = n := by
    calc _ = ∏ i : Fin 5, p i ^ a i := by simp [Fin.prod_univ_succ]; ring
      _ = ∏ i : P, (i : ℕ) ^ n.factorization i :=
            Fintype.prod_equiv e.toEquiv _ _ (fun _ => rfl)
      _ = ∏ i ∈ P, i ^ n.factorization i := Finset.prod_coe_sort P (fun i => i ^ n.factorization i)
      _ = n := (Nat.prod_primeFactors_pow_factorization hA.1.ne').symm
  have h01 := inc (show (0 : Fin 5) < 1 by decide)
  have h12 := inc (show (1 : Fin 5) < 2 by decide)
  have h23 := inc (show (2 : Fin 5) < 3 by decide)
  have h34 := inc (show (3 : Fin 5) < 4 by decide)
  have eq := equality5 (info 0).1 (info 1).1 (info 2).1 (info 3).1 (info 4).1
    h01 h12 h23 h34 (info 0).2.2.1 (info 1).2.2.1 (info 2).2.2.1 (info 3).2.2.1
    (info 4).2.2.1 (fac ▸ hA)
  obtain ⟨hp,hq,hr,h7,h11⟩ := support5 (info 0).1 (info 1).1 (info 2).1 (info 3).1 (info 4).1
    (info 0).2.1 h01 h12 h23 h34 eq
  rw [hp] at eq
  let q := p 1
  let r := p 2
  have cases : ((q=11 ∧ r<17) ∨ (q=7 ∧ 17≤r ∧ r<23) ∨ (q=5 ∧ 32≤r ∧ r<47)) ∨ (q=7 ∧ r<17) ∨ (q=5 ∧ r<32) := by
    unfold q r
    omega
  rcases cases with h|h|h
  · exact h1 q r (p 3) (p 4) (a 0) (a 1) (a 2) (a 3) (a 4) h
      (info 2).1 (info 3).1 (info 4).1 h12 h23 h34
      (info 0).2.2.2 (info 1).2.2.2 (info 2).2.2.2 (info 3).2.2.2 (info 4).2.2.2 eq
  · exact h2 q r (p 3) (p 4) (a 0) (a 1) (a 2) (a 3) (a 4) h
      (info 2).1 (info 3).1 (info 4).1 h12 h23 h34
      (info 0).2.2.2 (info 1).2.2.2 (info 2).2.2.2 (info 3).2.2.2 (info 4).2.2.2 eq
  · exact h3 q r (p 3) (p 4) (a 0) (a 1) (a 2) (a 3) (a 4) h
      (info 2).1 (info 3).1 (info 4).1 h12 h23 h34
      (info 0).2.2.2 (info 1).2.2.2 (info 2).2.2.2 (info 3).2.2.2 (info 4).2.2.2 eq

end OMA.R_OeisA63880_unique_primitive_108_R1_H2_R1_H1_R1_H1_R1
