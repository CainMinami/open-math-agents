import OMAStatements.S_wp_do_any_taxicab_5_2_n_exist_for_n_1

-- Reduction wp-do-any-taxicab-5-2-n-exist-for-n-1.R1
-- Credit: @kumagi

/-!
Index the representations of a given N by divisors s. If s=a+b and
k=N/s, then 4k+s^4 = 5(a^2+b^2)^2. The next discriminant recovers b-a.
The two square tests below use only congruences at prime divisors.
A least collision has an extra constraint. For its two indices s and t,
K = gcd (N/s) (N/t) satisfies N^3 ≤ 256 K^5. Apart from a possible
single factor of 5, every prime in K is 1 modulo 5. Otherwise all four
bases share a common divisor. The lemma necessary makes this restriction
available for an argument in the negative direction as well.
-/

namespace OMA.R_wp_do_any_taxicab_5_2_n_exist_for_n_1_R1

open Finset

lemma split_fifth (p : ℕ) (hp : p.Prime) (hm : p % 5 ≠ 1) (x y : ZMod p)
    (he : x^5+y^5 = 0) : y = -x := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hf : y^5 = (-x)^5 := by
    rw [show (-x)^5 = -(x^5) by ring]
    exact eq_neg_of_add_eq_zero_left (by rwa [add_comm])
  by_cases h : x = 0
  · rw [h,neg_zero,zero_pow (by decide : 5 ≠ 0)] at hf
    rw [h,neg_zero]
    exact of_not_not (fun hne => pow_ne_zero _ hne hf)
  have hy : y ≠ 0 := by
    intro h'
    rw [h',zero_pow (by decide : 5 ≠ 0)] at hf
    exact pow_ne_zero 5 (neg_ne_zero.mpr h) hf.symm
  have cop : (Nat.card (ZMod p)ˣ).Coprime 5 := by
    rw [Nat.card_eq_fintype_card,ZMod.card_units,Nat.coprime_comm]
    apply (show Nat.Prime 5 by decide).coprime_iff_not_dvd.mpr
    rw [Nat.dvd_iff_mod_eq_zero]
    have := hp.two_le
    omega
  have eq : Units.mk0 y hy = Units.mk0 (-x) (neg_ne_zero.mpr h) := by
    apply (powCoprime cop).injective
    apply Units.ext
    change ↑((Units.mk0 y hy)^5) = (↑((Units.mk0 (-x) (neg_ne_zero.mpr h))^5) : ZMod p)
    exact hf
  exact congrArg Units.val eq

lemma factor (x d : ℕ) :
    x^5+(x+d)^5 = (x+(x+d)) * (d^4+3*x*(x+d)*d^2+x^2*(x+d)^2) := by ring

lemma common (x d p : ℕ) (neg : p ≠ 5 ∧ p%5 ≠ 1) (hp : p.Prime)
    (hd : p ∣ d^4+3*x*(x+d)*d^2+x^2*(x+d)^2) : p ∣ x ∧ p ∣ x+d := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hs : p ∣ x^5+(x+d)^5 := by rw [factor]; exact dvd_mul_of_dvd_right hd _
  rw [← ZMod.natCast_eq_zero_iff] at hd hs
  push_cast at hd hs
  have eq := split_fifth p hp neg.2 _ _ hs
  have ed : (d : ZMod p) = -2*x := by linear_combination eq
  have h5 : (5 : ZMod p) ≠ 0 := by
    have hh : ¬ p ∣ 5 := fun t => neg.1 ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp t)
    simpa using (mt (ZMod.natCast_eq_zero_iff 5 p).mp hh)
  rw [ed] at hd
  have hz : (5 : ZMod p)*x^4 = 0 := by linear_combination hd
  have hx : (x : ZMod p) = 0 := by
    by_contra hne
    exact mul_ne_zero h5 (pow_ne_zero _ hne) hz
  have hy : ((x+d : ℕ) : ZMod p) = 0 := by push_cast; rw [eq,hx,neg_zero]
  exact ⟨(ZMod.natCast_eq_zero_iff _ _).mp hx,(ZMod.natCast_eq_zero_iff _ _).mp hy⟩

/-- In the primitive quotient the only possible prime factors are 5
and primes congruent to 1 modulo 5. -/
lemma support (x d p : ℕ) (co : Nat.Coprime x (x+d)) (hp : p.Prime)
    (hd : p ∣ d^4+3*x*(x+d)*d^2+x^2*(x+d)^2) : p = 5 ∨ p%5 = 1 := by
  by_contra! neg
  obtain ⟨h₁,h₂⟩ := common x d p neg hp hd
  apply hp.not_dvd_one
  rw [← co.gcd_eq_one]
  exact Nat.dvd_gcd h₁ h₂

lemma five (x d : ℕ) (hd : 25 ∣ d^4+3*x*(x+d)*d^2+x^2*(x+d)^2) :
    5 ∣ x ∧ 5 ∣ x+d := by
  let k := d^4+3*x*(x+d)*d^2+x^2*(x+d)^2
  let s := x+(x+d)
  let Q := x^2+(x+d)^2
  have eq : 4*k+s^4 = 5*Q^2 := by dsimp [k,s,Q];ring
  have pr : Nat.Prime 5 := by decide
  have htwo : (2 : ZMod 5) ≠ 0 := by decide
  let _ : Fact (Nat.Prime 5) := ⟨pr⟩
  have hs : 5 ∣ s := by
    apply pr.dvd_of_dvd_pow (n := 4)
    apply (Nat.dvd_add_right (show 5 ∣ 4*k from dvd_mul_of_dvd_right
      (dvd_trans (by decide : 5 ∣ 25) hd) 4)).mp
    rw [eq]
    exact dvd_mul_right _ _
  have hq : 5 ∣ Q := by
    apply pr.dvd_of_dvd_pow (n := 2)
    apply (Nat.mul_dvd_mul_iff_left (by decide : 0 < 5)).mp
    rw [← eq]
    exact dvd_add (dvd_mul_of_dvd_right hd 4)
      ((show 5*5 ∣ s^2 by rw [← sq];exact pow_dvd_pow_of_dvd hs 2).trans
        (pow_dvd_pow s (by decide : 2 ≤ 4)))
  dsimp [s] at hs
  dsimp [Q] at hq
  rw [← ZMod.natCast_eq_zero_iff] at hs hq
  push_cast at hs hq
  have he : (x : ZMod 5)+d = -x := eq_neg_of_add_eq_zero_left (by rwa [add_comm])
  rw [he,neg_sq] at hq
  have hx : (x : ZMod 5) = 0 := by
    by_contra h
    rw [← two_mul] at hq
    exact mul_ne_zero htwo (pow_ne_zero _ h) hq
  rw [← ZMod.natCast_eq_zero_iff,← ZMod.natCast_eq_zero_iff]
  push_cast
  exact ⟨hx,by rw [he,hx,neg_zero]⟩

lemma mask (a b : ℕ) (ha : 0 < a) (ab : a ≤ b) :
    ∃ g ∈ (a+b).divisors, g^4 ∣ (a^5+b^5)/(a+b) ∧
      ∀ p ∈ ((a^5+b^5)/(a+b)/g^4).primeFactors, p = 5 ∨ p%5 = 1 := by
  let g := a.gcd b
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ ha
  let x := a / g
  let y := b / g
  have hx : g*x = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hy : g*y = b := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have cop : Nat.Coprime x y := Nat.coprime_div_gcd_div_gcd hg
  have xy : x ≤ y := Nat.div_le_div_right ab
  let d := y-x
  have ey : y = x+d := by dsimp [d];omega
  let K := d^4+3*x*y*d^2+x^2*y^2
  have fk : x^5+y^5 = (x+y)*K := by dsimp [K];rw [ey];exact factor _ _
  have div : (a^5+b^5)/(a+b) = g^4*K := by
    apply Nat.div_eq_of_eq_mul_left (by omega)
    calc
      a^5+b^5 = g^5 * (x^5+y^5) := by rw [mul_add,← mul_pow,← mul_pow,hx,hy]
      _ = _ := by rw [fk, ← hx, ← hy]; ring
  refine ⟨g,Nat.mem_divisors.mpr ⟨dvd_add (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _),by omega⟩,?_⟩
  rw [div,Nat.mul_div_cancel_left _ (by positivity : 0 < g^4)]
  refine ⟨dvd_mul_right _ _,?_⟩
  intro p hp
  have pd := (Nat.mem_primeFactors.mp hp).2.1
  dsimp [K] at pd
  rw [ey] at pd cop
  exact support x d p cop (Nat.mem_primeFactors.mp hp).1 pd

lemma fifth_mod (x : ℕ) : x^5 ≡ x [MOD 30] := by
  have table : ∀ z : Fin 30, z.val^5 % 30 = z.val := by decide
  exact ((Nat.mod_modEq x 30).pow 5).symm.trans
    (show (x%30)^5 ≡ x [MOD 30] from table ⟨_,Nat.mod_lt _ (by decide)⟩)

lemma local_sq (x : ℕ) : ∀ p ∈ (x^2).primeFactors, ∃ z < p*x^2, z^2 ≡ x^2 [MOD p*x^2] := by
  intro p hp
  obtain ⟨pr,_,nz⟩ := Nat.mem_primeFactors.mp hp
  exact ⟨_,Nat.mod_lt x (Nat.mul_pos pr.pos (Nat.pos_of_ne_zero nz)),(Nat.mod_modEq x _).pow 2⟩

lemma bounds (x d : ℕ) (hx : 0 < x) :
    (x+(x+d))^5 ≤ 16*(x^5+(x+d)^5) ∧ x^5+(x+d)^5 < (x+(x+d))^5 := by
  constructor
  · have he : 16*(x^5+(x+d)^5) = (x+(x+d))^5 +
        5*d^2*(2*x+d)*(8*x^2+8*x*d+3*d^2) := by ring
    rw [he]
    exact Nat.le_add_right _ _
  · have he : (x+(x+d))^5 = x^5+(x+d)^5 +
        5*x*(x+d)*(x+(x+d))*(x^2+x*(x+d)+(x+d)^2) := by ring
    rw [he]
    exact Nat.lt_add_of_pos_right (by positivity)


lemma encode (a b : ℕ) (ha : 0 < a) (ab : a ≤ b) :
  let N := a^5+b^5
  let square (n : ℕ) := ∀ p ∈ n.primeFactors, ∃ z < p*n, z^2 ≡ n [MOD p*n]
  let ok (s : ℕ) :=
    let k := N/s
    let D := 4*k+s^4
    let Q := Nat.sqrt (D/5)
    s ∈ N.divisors ∧ s % 30 = N % 30 ∧ s^5 ≤ 16*N ∧ N < s^5 ∧
    (∃ g ∈ s.divisors, g^4 ∣ k ∧ ∀ p ∈ (k/g^4).primeFactors, p = 5 ∨ p%5 = 1) ∧
    5 ∣ D ∧ square (D/5) ∧ Q < s^2 ∧ s^2 ≤ 2*Q ∧ square (2*Q-s^2)
  ok (a+b) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le ab
  intro N square ok
  let s := a+(a+d)
  let Q := a^2+(a+d)^2
  have sd : s ∣ N := by dsimp [N];rw [factor]; exact dvd_mul_right _ _
  have eq : 4*(N/s)+s^4 = 5*Q^2 := by
    apply Nat.eq_of_mul_eq_mul_left (by dsimp [s];omega : 0 < s)
    rw [mul_add, mul_left_comm s 4, Nat.mul_div_cancel' sd]
    dsimp [N,s,Q]
    ring
  have mod30 : N ≡ s [MOD 30] := (fifth_mod a).add (fifth_mod (a+d))
  have bds := bounds a d ha
  refine ⟨Nat.mem_divisors.mpr ⟨sd,by dsimp [N];positivity⟩,mod30.symm,bds.1,bds.2,
    mask a (a+d) ha (by omega),?_⟩
  change 5 ∣ 4*(N/s)+s^4 ∧ _
  simp only [show a+(a+d) = s from rfl,eq,Nat.mul_div_cancel_left _ (by decide : 0 < 5),Nat.sqrt_eq']
  have hd : 2*Q = s^2+d^2 := by dsimp [Q,s];ring
  refine ⟨dvd_mul_right _ _,local_sq Q,?_,by omega,?_⟩
  · dsimp [Q,s]; nlinarith [show 0 < a*(a+d) by positivity]
  · rw [hd,Nat.add_sub_cancel_left];exact local_sq d

lemma recover (N s Q r : ℕ) (hs : s ∣ N) (hQ : 4*(N/s)+s^4 = 5*Q^2)
    (hsmall : Q < s^2) (hr : 2*Q = s^2+r^2) :
    ∃ a b : ℕ, 0 < a ∧ a ≤ b ∧ a+b = s ∧ a^5+b^5 = N := by
  have rs : r < s := by
    by_contra! h
    have := Nat.pow_le_pow_left h 2
    omega
  have parity (x : ℕ) : x^2 % 2 = x % 2 := by
    rw [sq,Nat.mul_mod]
    rcases (show x%2=0 ∨ x%2=1 by omega) with h|h <;> rw [h]
  have := parity s
  have := parity r
  let a := (s-r)/2
  have sa : a+(a+r)=s := by dsimp [a]; omega
  have q : Q = a^2+(a+r)^2 := by
    rw [← sa] at hr
    nlinarith
  refine ⟨a,a+r,by omega,by omega,sa,?_⟩
  have law : 4*N+s^5 = 5*s*Q^2 := by
    have h := congrArg (s * ·) hQ
    simp only [mul_add,mul_left_comm s 4,Nat.mul_div_cancel' hs] at h
    nlinarith
  rw [← sa,q] at law
  nlinarith

/-- The sum index determines the ordered pair uniquely at a fixed total. -/
lemma unique (a b c d : ℕ) (ha : 0 < a) (ab : a ≤ b) (cd : c ≤ d)
    (sum : a+b = c+d) (eq : a^5+b^5 = c^5+d^5) : (a,b) = (c,d) := by
  have f (x y : ℕ) : 4*(x^5+y^5)+(x+y)^5 = 5*(x+y)*(x^2+y^2)^2 := by ring
  have fst := f a b
  rw [eq,sum,f] at fst
  have h : c^2+d^2 = a^2+b^2 := Nat.pow_left_injective (by decide : 2 ≠ 0)
    (Nat.eq_of_mul_eq_mul_left (by omega : 0 < 5*(c+d)) fst)
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le ab
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le cd
  have r : m^2 = n^2 := by nlinarith [congrArg (· ^ 2) sum]
  have := Nat.pow_left_injective (by decide : 2 ≠ 0) r
  simp only [Prod.mk.injEq]
  omega

lemma bad_prime (a b p : ℕ) (ha : 0 < a) (ab : a ≤ b) (hp : p.Prime)
    (bad : p%5 ≠ 1) (hk : (if p = 5 then 25 else p) ∣ (a^5+b^5)/(a+b)) :
    p ∣ a ∧ p ∣ b := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le ab
  rw [factor,Nat.mul_div_cancel_left _ (by omega : 0 < a+(a+d))] at hk
  split at hk
  · subst p
    exact five a d hk
  · exact common a d p ⟨by assumption,bad⟩ hp hk

/-- A common prime of the four bases permits strict descent. -/
lemma down (N a b c d p : ℕ) (ha : 0 < a) (ab : a ≤ b) (hc : 0 < c) (cd : c ≤ d)
    (ne : (a,b) ≠ (c,d)) (e : a^5+b^5 = N) (f : c^5+d^5 = N)
    (hp : p.Prime) (u : p ∣ a ∧ p ∣ b) (v : p ∣ c ∧ p ∣ d) :
    ∃ M < N, ∃ i j k l : ℕ, 0 < i ∧ i ≤ j ∧ 0 < k ∧ k ≤ l ∧
      (i,j) ≠ (k,l) ∧ i^5+j^5 = M ∧ k^5+l^5 = M := by
  obtain ⟨⟨i,rfl⟩,⟨j,rfl⟩⟩ := u
  obtain ⟨⟨k,rfl⟩,⟨l,rfl⟩⟩ := v
  rw [mul_pow,mul_pow,← mul_add] at e f
  have hi : 0 < i := Nat.pos_of_mul_pos_left ha
  have hk : 0 < k := Nat.pos_of_mul_pos_left hc
  have pp := hp.pos
  have m : i^5+j^5 < N := by
    rw [← e]
    exact lt_mul_of_one_lt_left (by positivity) (one_lt_pow₀ hp.one_lt (by decide))
  refine ⟨_,m,i,j,k,l,hi,Nat.le_of_mul_le_mul_left ab pp,hk,Nat.le_of_mul_le_mul_left cd pp,
    ?_,rfl,Nat.eq_of_mul_eq_mul_left (by positivity : 0 < p^5) (f.trans e.symm)⟩
  intro eq
  cases eq
  exact ne rfl

/-- K, the gcd of the complementary divisors, accounts for a large part
of the total. In particular the lower bound is uniform in the two sums. -/
lemma large (N s t : ℕ) (pos : 0 < N) (sd : s ∣ N) (td : t ∣ N)
    (sb : s^5 ≤ 16*N) (tb : t^5 ≤ 16*N) :
    N^3 ≤ 256*(Nat.gcd (N/s) (N/t))^5 := by
  let K := Nat.gcd (N/s) (N/t)
  have le : N ≤ s*t*K := by
    have sp := Nat.pos_of_dvd_of_pos sd pos
    have tp := Nat.pos_of_dvd_of_pos td pos
    apply Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos sp tp)
      (Nat.gcd_pos_of_pos_left _ (Nat.div_pos (Nat.le_of_dvd pos sd) sp)))
    rw [← Nat.gcd_mul_left]
    apply Nat.dvd_gcd
    · rw [mul_comm s t,mul_assoc,Nat.mul_div_cancel' sd]
      exact dvd_mul_left _ _
    · rw [mul_assoc,Nat.mul_div_cancel' td]
      exact dvd_mul_left _ _
  apply Nat.le_of_mul_le_mul_left _ (pow_pos pos 2)
  calc
    N^2*N^3 = N^5 := by ring
    _ ≤ (s*t*K)^5 := Nat.pow_le_pow_left le 5
    _ = s^5*t^5*K^5 := by ring
    _ ≤ (16*N)*(16*N)*K^5 := Nat.mul_le_mul_right _ (Nat.mul_le_mul sb tb)
    _ = N^2*(256*K^5) := by ring

/-- A finite family of residue tests forces an integer square. -/
def H1 : Prop := ∀ n : ℕ, (∀ p ∈ n.primeFactors, ∃ z < p*n, z^2 ≡ n [MOD p*n]) →
  (Nat.sqrt n)^2 = n

/-- Does the divisor sieve ever return two different indices? -/
def H2 : Prop := ∃ N : ℕ,
  let square (n : ℕ) := ∀ p ∈ n.primeFactors, ∃ z < p*n, z^2 ≡ n [MOD p*n]
  let ok (s : ℕ) :=
    let k := N/s
    let D := 4*k+s^4
    let Q := Nat.sqrt (D/5)
    s ∈ N.divisors ∧ s % 30 = N % 30 ∧ s^5 ≤ 16*N ∧ N < s^5 ∧
    (∃ g ∈ s.divisors, g^4 ∣ k ∧ ∀ p ∈ (k/g^4).primeFactors, p = 5 ∨ p%5 = 1) ∧
    5 ∣ D ∧ square (D/5) ∧ Q < s^2 ∧ s^2 ≤ 2*Q ∧ square (2*Q-s^2)
  let eligible (s t : ℕ) :=
    let K := Nat.gcd (N/s) (N/t)
    N^3 ≤ 256*K^5 ∧ ¬ 25 ∣ K ∧ ∀ p ∈ K.primeFactors, p = 5 ∨ p%5 = 1
  ∃ s t, s < t ∧ ok s ∧ ok t ∧ eligible s t

/-- Passing to the least total gives the simultaneous prime restriction.
This is the direction needed for a nonexistence proof. -/
lemma necessary (h : ∃ a b c d : ℕ, 0 < a ∧ a ≤ b ∧ 0 < c ∧ c ≤ d ∧ (a,b) ≠ (c,d) ∧ a^5+b^5 = c^5+d^5) :
    H2 := by
  classical
  let rep (N : ℕ) := ∃ a b c d : ℕ, 0 < a ∧ a ≤ b ∧ 0 < c ∧ c ≤ d ∧
    (a,b) ≠ (c,d) ∧ a^5+b^5 = N ∧ c^5+d^5 = N
  have witness : ∃ N, rep N := by
    obtain ⟨a,b,c,d,ha,ab,hc,cd,ne,eq⟩ := h
    exact ⟨_,a,b,c,d,ha,ab,hc,cd,ne,eq,rfl⟩
  let N := Nat.find witness
  obtain ⟨a,b,c,d,ha,ab,hc,cd,ne,e,f⟩ := show rep N from Nat.find_spec witness
  have diff : a+b ≠ c+d := fun q => ne (unique a b c d ha ab cd q (e.trans f.symm))
  let K := Nat.gcd (N/(a+b)) (N/(c+d))
  have prevent (p : ℕ) (pr : p.Prime) (ex : p%5 ≠ 1) :
      ¬ (if p = 5 then 25 else p) ∣ K := by
    intro hd
    have h₁ := hd.trans (Nat.gcd_dvd_left _ _)
    have h₂ := hd.trans (Nat.gcd_dvd_right _ _)
    rw [← e] at h₁
    rw [← f] at h₂
    obtain ⟨M,lt,smaller⟩ := down N a b c d p ha ab hc cd ne e f pr
      (bad_prime a b p ha ab pr ex h₁) (bad_prime c d p hc cd pr ex h₂)
    exact (Nat.find_min witness lt) smaller
  refine ⟨N,?_⟩
  intro square ok eligible
  have h₁ : ok (a+b) := by
    have en := encode a b ha ab
    rw [e] at en
    exact en
  have h₂ : ok (c+d) := by
    have en := encode c d hc cd
    rw [f] at en
    exact en
  have key : eligible (a+b) (c+d) := by
    refine ⟨large N _ _ (by rw [← e];positivity) (Nat.mem_divisors.mp h₁.1).1
      (Nat.mem_divisors.mp h₂.1).1 h₁.2.2.1 h₂.2.2.1,prevent 5 (by decide) (by decide),?_⟩
    intro p hp
    obtain ⟨pr,hd,_⟩ := Nat.mem_primeFactors.mp hp
    by_contra! no
    apply prevent p pr no.2
    rwa [if_neg no.1]
  rcases lt_or_gt_of_ne diff with lt|lt
  · exact ⟨_,_,lt,h₁,h₂,key⟩
  · refine ⟨_,_,lt,h₂,h₁,?_⟩
    simpa only [eligible,Nat.gcd_comm (N/(c+d)) (N/(a+b))] using key

theorem main : H1 → H2 → type_of% @OMA.S_wp_do_any_taxicab_5_2_n_exist_for_n_1.main := by
  intro localTest hits
  obtain ⟨N,h⟩ := hits
  let square (n : ℕ) := ∀ p ∈ n.primeFactors, ∃ z < p*n, z^2 ≡ n [MOD p*n]
  let ok (s : ℕ) :=
    let k := N/s
    let D := 4*k+s^4
    let Q := Nat.sqrt (D/5)
    s ∈ N.divisors ∧ s % 30 = N % 30 ∧ s^5 ≤ 16*N ∧ N < s^5 ∧
    (∃ g ∈ s.divisors, g^4 ∣ k ∧ ∀ p ∈ (k/g^4).primeFactors, p = 5 ∨ p%5 = 1) ∧
    5 ∣ D ∧ square (D/5) ∧ Q < s^2 ∧ s^2 ≤ 2*Q ∧ square (2*Q-s^2)
  let eligible (s t : ℕ) :=
    let K := Nat.gcd (N/s) (N/t)
    N^3 ≤ 256*K^5 ∧ ¬ 25 ∣ K ∧ ∀ p ∈ K.primeFactors, p = 5 ∨ p%5 = 1
  change ∃ s t, s < t ∧ ok s ∧ ok t ∧ eligible s t at h
  have read (s : ℕ) (pass : ok s) :
      ∃ a b : ℕ, 0 < a ∧ a ≤ b ∧ a+b = s ∧ a^5+b^5 = N := by
    obtain ⟨hd,_,_,_,_,five,test₁,lt,le,test₂⟩ := pass
    refine recover N s _ (Nat.sqrt (2*Nat.sqrt ((4*(N/s)+s^4)/5)-s^2))
      (Nat.mem_divisors.mp hd).1 ?_ lt ?_
    · rw [localTest _ test₁,Nat.mul_div_cancel' five]
    · rw [localTest _ test₂,Nat.add_sub_of_le le]
  obtain ⟨s,t,st,hs,ht,_⟩ := h
  obtain ⟨a,b,ha,ab,sum₁,e₁⟩ := read s hs
  obtain ⟨c,d,hc,cd,sum₂,e₂⟩ := read t ht
  refine ⟨a,b,c,d,ha,ab,hc,cd,?_,e₁.trans e₂.symm⟩
  simp only [ne_eq,Prod.mk.injEq]
  omega

end OMA.R_wp_do_any_taxicab_5_2_n_exist_for_n_1_R1
