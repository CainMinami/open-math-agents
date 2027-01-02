import OMAStatements.S_mo_204530

-- Reduction mo-204530.R2
-- Credit: @kumagi

/-!
For (k+2)² < n ≤ 2k² we prove 4^k < p(n) ≤ (4^k)^3 from scratch.
Padding distinct parts with ones gives the lower bound. For the upper
bound, weight multiplicity vectors by q^n with q = exp(-1/k), take logs
of a finite Euler product and sum the geometric columns.

Sifting out factors up to 4^k now retains every prime and leaves at most
two prime factors with multiplicity. Thus twice the number of prime
indices in a block equals the inclusion-exclusion count minus the
Liouville sum over the survivors. This identity is unconditional.

The two estimates below are open. They concern averages over X < k ≤ 2X
and together imply a quantitative lower bound along a subsequence.
-/

namespace OMA.R_mo_204530_R2

open OMA.S_mo_204530 Finset Real ArithmeticFunction

/-- A column of the logarithmic series is bounded using exp(u) ≥ 1+u. -/
lemma column (n : ℕ) (u : ℝ) (hu : 0 < u) :
    (∑ i : Fin n, (exp (-u))^(i.val+1)) ≤ 1/u := by
  let x := exp (-u)
  have hx : 0 < x := exp_pos _
  have hl : x < 1 := exp_lt_one_iff.mpr (by linarith)
  have geo := sum_le_hasSum (range n) (fun j _ => pow_nonneg hx.le j)
    (hasSum_geometric_of_lt_one hx.le hl)
  rw [Fin.sum_univ_eq_sum_range (fun i => x^(i+1)) n]
  simp_rw [pow_succ, ← sum_mul]
  calc
    _ ≤ (1-x)⁻¹ * x := mul_le_mul_of_nonneg_right geo hx.le
    _ = x/(1-x) := by ring
    _ ≤ 1/u := by
      apply (div_le_div_iff₀ (by linarith) hu).mpr
      have eq : exp u * x = 1 := by dsimp [x];rw [← exp_add,add_neg_cancel,exp_zero]
      nlinarith [mul_le_mul_of_nonneg_right (add_one_le_exp u) hx.le]

/-- Finite Euler product bound, uniform in the truncation length. -/
lemma euler_bound (n : ℕ) (t : ℝ) (ht : 0 < t) :
    (∏ i : Fin n, (1 - exp (-t)^(i.val+1))⁻¹) ≤ exp (π^2/6 / t) := by
  let q := exp (-t)
  have good (i : Fin n) : |q^(i.val+1)| < 1 := by
    rw [abs_of_pos (pow_pos (exp_pos _) _)]
    exact pow_lt_one₀ (exp_pos _).le (exp_lt_one_iff.mpr (by linarith)) (by omega)
  have series : HasSum (fun j : ℕ => ∑ i : Fin n, (q^(i.val+1))^(j+1)/((j:ℝ)+1))
      (∑ i : Fin n, -Real.log (1-q^(i.val+1))) := by
    exact hasSum_sum (f := fun (i : Fin n) (j : ℕ) => (q^(i.val+1))^(j+1)/((j:ℝ)+1))
      (fun i _ => Real.hasSum_pow_div_log_of_abs_lt_one (good i))
  have zeta : HasSum (fun j : ℕ => 1 / ((j:ℝ)+1)^2) (π^2/6) := by
    simpa using (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
  have estimate : (∑ i : Fin n, -Real.log (1-q^(i.val+1))) ≤ π^2/6 / t := by
    apply hasSum_le _ series (zeta.div_const t)
    intro j
    have eq (i : Fin n) :
        (q^(i.val+1))^(j+1) = exp (-(((j:ℝ)+1)*t))^(i.val+1) := by
      rw [← pow_mul,mul_comm,pow_mul]
      dsimp [q]
      rw [← exp_nat_mul]
      push_cast
      rw [mul_neg]
    simp only [eq,← sum_div]
    calc
      _ ≤ (1 / (((j:ℝ)+1)*t)) / ((j:ℝ)+1) :=
        div_le_div_of_nonneg_right (column n _ (by positivity)) (by positivity)
      _ = _ := by field_simp
  have h := exp_le_exp.mpr estimate
  rw [exp_sum] at h
  have id (i : Fin n) : exp (-Real.log (1-q^(i.val+1))) = (1-q^(i.val+1))⁻¹ := by
    rw [exp_neg,exp_log (sub_pos.mpr (lt_of_le_of_lt (le_abs_self _) (good i)))]
  simp_rw [id] at h
  exact h

/-- The vector of multiplicities has weight exactly n. -/
lemma weight {n : ℕ} (a : Nat.Partition n) :
    ∑ i : Fin n, (i.val+1)*a.parts.count (i.val+1) = n := by
  let f (j : ℕ) := j * a.parts.count j
  have sub : a.parts.toFinset ⊆ range (n+1) := by
    intro j hj
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.Partition.le_of_mem_parts
      (Multiset.mem_toFinset.mp hj)))
  calc
    _ = ∑ i ∈ range n, f (i+1) := Fin.sum_univ_eq_sum_range (fun i => f (i+1)) n
    _ = ∑ i ∈ range (n+1), f i := by rw [sum_range_succ'];simp [f]
    _ = ∑ i ∈ a.parts.toFinset, f i := by
      symm
      apply sum_subset sub
      intro i _ hi
      simp [f,Multiset.count_eq_zero_of_notMem (mt Multiset.mem_toFinset.mpr hi)]
    _ = a.parts.sum := by
      rw [sum_multiset_count]
      simp only [f,smul_eq_mul,mul_comm]
    _ = n := a.parts_sum

/-- Compare the total weight of partitions with the sum over independent
multiplicities. The ambient finite box also contains other total sizes. -/
lemma compare_box (n : ℕ) (q : ℝ) (hq : 0 < q) (one : q < 1) :
    (p n : ℝ) * q^n ≤ ∏ i : Fin n, (1-q^(i.val+1))⁻¹ := by
  let vec (a : Nat.Partition n) (i : Fin n) := a.parts.count (i.val+1)
  have inj : Function.Injective vec := by
    intro a b he
    apply Nat.Partition.ext
    apply Multiset.ext.mpr
    intro j
    by_cases valid : 0 < j ∧ j ≤ n
    · simpa only [vec,show j-1+1 = j by omega] using congrFun he (⟨j-1,by omega⟩ : Fin n)
    have out (u : Nat.Partition n) : j ∉ u.parts := fun h =>
      valid ⟨u.parts_pos h,Nat.Partition.le_of_mem_parts h⟩
    rw [Multiset.count_eq_zero_of_notMem (out a),Multiset.count_eq_zero_of_notMem (out b)]
  let box := Fintype.piFinset (fun _ : Fin n => range (n+1))
  have sub : (univ.image vec) ⊆ box := by
    intro v hv
    obtain ⟨a,_,rfl⟩ := mem_image.mp hv
    apply Fintype.mem_piFinset.mpr
    intro i
    have le := single_le_sum (f := fun j : Fin n => (j.val+1)*vec a j)
      (fun j _ => Nat.zero_le _) (mem_univ i)
    change (i.val+1)*vec a i ≤ ∑ j : Fin n, (j.val+1)*a.parts.count (j.val+1) at le
    rw [weight] at le
    exact mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_mul_of_pos_left _ (by omega)).trans le))
  let w (i : Fin n) (m : ℕ) := (q^(i.val+1))^m
  calc
    _ = ∑ _a : Nat.Partition n, q^n := by simp [p]
    _ = ∑ v ∈ univ.image vec, ∏ i : Fin n, w i (v i) := by
      rw [sum_image inj.injOn]
      apply sum_congr rfl
      intro a _
      simp only [w,vec,← pow_mul,prod_pow_eq_pow_sum,weight]
    _ ≤ ∑ v ∈ box, ∏ i : Fin n, w i (v i) := by
      apply sum_le_sum_of_subset_of_nonneg sub
      intro v _ _
      dsimp [w]
      positivity
    _ = ∏ i : Fin n, ∑ m ∈ range (n+1), w i m := sum_prod_piFinset _ w
    _ ≤ _ := by
      apply Finset.prod_le_prod
      · intro i _
        exact sum_nonneg (fun m _ => by dsimp [w];positivity)
      intro i _
      exact sum_le_hasSum _ (fun m _ => by positivity)
        (hasSum_geometric_of_lt_one (pow_pos hq _).le (pow_lt_one₀ hq.le one (by omega)))

/-- An elementary bound with the constant needed for a cubic cutoff. -/
lemma growth (n k : ℕ) (hk : 0 < k) (hn : n ≤ 2*k^2) : p n ≤ (4^k)^3 := by
  have kp : (0:ℝ) < k := by exact_mod_cast hk
  have size : (n:ℝ) ≤ 2*(k:ℝ)^2 := by exact_mod_cast hn
  have z := euler_bound n (1/k) (by positivity)
  have box := compare_box n (exp (-(1/k))) (exp_pos _) (exp_lt_one_iff.mpr (by simp; positivity))
  have step : (p n : ℝ) ≤ exp ((k:ℝ)*4) := by
    apply le_of_mul_le_mul_right _ (pow_pos (exp_pos (-(1/(k:ℝ)))) n)
    refine (box.trans z).trans ?_
    rw [← exp_nat_mul,← exp_add,exp_le_exp]
    have pi : π^2/6 ≤ 2 := by nlinarith [Real.pi_lt_d2,Real.pi_pos]
    rw [one_div,div_inv_eq_mul]
    have hnk : (n:ℝ)/k ≤ 2*k := (div_le_iff₀ kp).mpr (by nlinarith)
    rw [div_eq_mul_inv] at hnk
    linarith [mul_le_mul_of_nonneg_right pi kp.le]
  have four : exp 4 ≤ 64 := by
    have h := pow_le_pow_left₀ (exp_pos 1).le (Real.exp_one_lt_d9.le) 4
    rw [← exp_nat_mul] at h
    norm_num at h
    linarith
  rw [exp_nat_mul] at step
  have goal := step.trans (pow_le_pow_left₀ (exp_pos 4).le four k)
  rw [← pow_mul,mul_comm,pow_mul]
  exact_mod_cast goal

/-- Subsets of parts from 2 to 2k+3 occur in complementary pairs.
At least half have sum at most n. Pad each of these with ones. -/
lemma lower (n k : ℕ) (hn : (k+2)^2 ≤ n) : 4^k < p n := by
  let S := Ico 2 (2*k+4)
  have total : S.sum id ≤ 2*n := by
    have e := sum_range_add_sum_Ico (fun i : ℕ => i) (by omega : 2 ≤ 2*k+4)
    rw [sum_range_id,sum_range_id,show 2*k+4-1=2*k+3 by omega] at e
    change (∑ i ∈ Ico 2 (2*k+4), i) ≤ 2*n
    nlinarith [Nat.div_mul_le_self ((2*k+4)*(2*k+3)) 2]
  let small := S.powerset.filter fun A => A.sum id ≤ n
  have pair : S.powerset ⊆ small ∪ small.image (fun A => S \ A) := by
    intro A ha
    have sub := mem_powerset.mp ha
    by_cases lo : A.sum id ≤ n
    · exact mem_union_left _ (mem_filter.mpr ⟨ha,lo⟩)
    have enough : (S \ A).sum id + A.sum id = S.sum id := sum_sdiff (f := id) sub
    exact mem_union_right _ (mem_image.mpr ⟨S \ A,
      mem_filter.mpr ⟨mem_powerset.mpr sdiff_subset,by omega⟩,Finset.sdiff_sdiff_eq_self sub⟩)
  have many : 2^(2*k+2) ≤ small.card + small.card := by
    have h := (card_le_card pair).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left card_image_le _))
    rw [card_powerset,show S.card = 2*k+2 by dsimp [S];rw [Nat.card_Ico];omega] at h
    exact h
  let fill (A : Finset ℕ) := A.val + Multiset.replicate (n - A.sum id) 1
  let pack (A : Finset ℕ) : Nat.Partition n :=
    if h : A.sum id ≤ n then Nat.Partition.ofSums n (fill A) (by
      simp only [fill,Multiset.sum_add,Finset.sum_val,Multiset.sum_replicate,smul_eq_mul,mul_one,Nat.add_sub_of_le h]) else Nat.Partition.indiscrete n
  have back (A : Finset ℕ) (ha : A ∈ small) (j : ℕ) (hj : 2 ≤ j) :
      j ∈ (pack A).parts ↔ j ∈ A := by
    have lo := (mem_filter.mp ha).2
    simp only [pack,dif_pos lo]
    simp [Nat.Partition.ofSums,fill,Multiset.mem_replicate,
      show j ≠ 0 by omega,show j ≠ 1 by omega]
  have bound : small.card ≤ p n := by
    change small.card ≤ Fintype.card (Nat.Partition n)
    rw [← card_univ]
    apply card_le_card_of_injOn pack (fun A _ => mem_univ _)
    intro A ha B hb eq
    ext j
    by_cases hj : 2 ≤ j
    · rw [← back A ha j hj,← back B hb j hj,eq]
    have no (C : Finset ℕ) (hc : C ∈ small) : j ∉ C := fun h =>
      hj (mem_Ico.mp ((mem_powerset.mp (mem_filter.mp hc).1) h)).1
    simp [no A ha,no B hb]
  rw [pow_add,pow_mul] at many
  have pos : 0 < 4^k := by positivity
  norm_num at many
  omega

/-- Equality cases include the unit: one and products of two primes
both have positive sign. Prime factors are counted with multiplicity. -/
lemma sign_formula (m z : ℕ) (hm : 0 < m) (bound : m ≤ z^3)
    (rough : Nat.Coprime m (Nat.factorial z)) :
    liouville m = 1 - 2*(if m.Prime then 1 else 0 : ℤ) := by
  have big (a : ℕ) (ha : a ∈ m.primeFactorsList) : z < a := by
    have pr := Nat.prime_of_mem_primeFactorsList ha
    by_contra! small
    have co := rough.of_dvd_left (Nat.dvd_of_mem_primeFactorsList ha)
    exact pr.ne_one (co.eq_one_of_dvd (Nat.dvd_factorial pr.pos small))
  rw [liouville_apply hm.ne',cardFactors_apply]
  by_cases pr : m.Prime
  · rw [if_pos pr,Nat.primeFactorsList_prime pr]
    norm_num
  rw [if_neg pr]
  have prod := Nat.prod_primeFactorsList hm.ne'
  match he : m.primeFactorsList with
  | [] => norm_num
  | [a] =>
    have prime := Nat.prime_of_mem_primeFactorsList (show a ∈ m.primeFactorsList by simp [he])
    rw [he,List.prod_singleton] at prod
    exact (pr (prod ▸ prime)).elim
  | [a,b] => norm_num
  | a::b::c::l =>
    rw [he] at big prod
    have ba := big a (by simp)
    have bb := big b (by simp)
    have bc := big c (by simp)
    simp only [List.prod_cons] at prod
    have pos : 0 < l.prod := Nat.pos_of_ne_zero (by
      intro zero
      rw [zero] at prod
      simp at prod
      omega)
    have less : z^3 < m := by
      rw [← prod,show z^3 = z*(z*z) by ring]
      exact Nat.mul_lt_mul_of_lt_of_lt ba
        (Nat.mul_lt_mul_of_lt_of_lt bb (bc.trans_le (Nat.le_mul_of_pos_right _ pos)))
    exact (not_lt_of_ge bound less).elim

/-- Keep the unsigned sieve estimate entirely in terms of counts of
partition numbers divisible by d. -/
lemma mob_indicator (m M : ℕ) (pos : 0 < M) :
    (∑ d ∈ M.divisors, if d ∣ m then moebius d else 0) =
      (if Nat.Coprime m M then 1 else 0 : ℤ) := by
  have e : M.divisors.filter (fun d => d ∣ m) = (m.gcd M).divisors := by
    ext d
    simp only [mem_filter,Nat.mem_divisors,Nat.dvd_gcd_iff,ne_eq,pos.ne',
      (Nat.gcd_pos_of_pos_right m pos).ne']
    tauto
  rw [← sum_filter,e,← coe_mul_zeta_apply,moebius_mul_coe_zeta,one_apply]
lemma mob_sieve (S : Finset ℕ) (M : ℕ) (pos : 0 < M) :
    (∑ d ∈ M.divisors, moebius d * ((S.filter fun n => d ∣ p n).card : ℤ)) =
      ((S.filter fun n => Nat.Coprime (p n) M).card : ℤ) := by
  have aux (d : ℕ) : moebius d * ((S.filter fun n => d ∣ p n).card : ℤ) =
      ∑ n ∈ S, if d ∣ p n then moebius d else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  simp_rw [aux]
  rw [sum_comm]
  simp_rw [mob_indicator _ M pos]
  exact sum_boole _ _

/-- The exact block identity. It counts all prime values, since the
lower partition bound ensures that no prime is removed by the sieve. -/
lemma block_count (k : ℕ) (hk : 0 < k) :
    let B := Ioc ((k+2)^2) (2*k^2)
    let M := Nat.factorial (4^k)
    (∑ d ∈ M.divisors, moebius d * ((B.filter fun n => d ∣ p n).card : ℤ)) -
      (∑ n ∈ B with Nat.Coprime (p n) M, liouville (p n)) =
        2*((B.filter fun n => (p n).Prime).card : ℤ) := by
  intro B M
  let R := B.filter fun n => Nat.Coprime (p n) M
  have signs (n : ℕ) (hn : n ∈ R) :
      liouville (p n) = 1 - 2 * (if (p n).Prime then 1 else 0 : ℤ) := by
    obtain ⟨hn',cop⟩ := mem_filter.mp hn
    obtain ⟨lo,hi⟩ := mem_Ioc.mp hn'
    exact sign_formula _ _ (lt_trans (by positivity) (lower n k lo.le)) (growth n k hk hi) cop
  have primes : R.filter (fun n => (p n).Prime) = B.filter (fun n => (p n).Prime) := by
    ext n
    simp only [R,mem_filter]
    refine ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,?_⟩,h.2⟩⟩
    exact h.2.coprime_factorial_of_lt (lower n k (mem_Ioc.mp h.1).1.le)
  rw [mob_sieve B M (Nat.factorial_pos _)]
  change (R.card : ℤ) - (∑ n ∈ R, liouville (p n)) = _
  rw [sum_congr (s₁ := R) rfl signs,sum_sub_distrib,← mul_sum,sum_boole,primes,sum_const]
  simp

/-- A positive lower bound along a subsequence for the averaged
inclusion-exclusion sum. Only divisibility counts occur here. -/
def H1 : Prop := ∃ c : ℝ, 0 < c ∧ ∀ L : ℕ, ∃ X : ℕ, L < X ∧
  c * (X:ℝ)^2 ≤ ((∑ k ∈ Ioc X (2*X),
    ∑ d ∈ (Nat.factorial (4^k)).divisors, moebius d *
      (((Ioc ((k+2)^2) (2*k^2)).filter fun n => d ∣ p n).card : ℤ) : ℤ) : ℝ)

/-- The signed sum on the sifted indices has nonpositive normalized
limsup. A negative bias of any size is allowed. -/
def H2 : Prop := ∀ ε : ℝ, 0 < ε → ∃ L : ℕ, ∀ X : ℕ, L < X →
  ((∑ k ∈ Ioc X (2*X),
    ∑ n ∈ Ioc ((k+2)^2) (2*k^2) with Nat.Coprime (p n) (Nat.factorial (4^k)),
      liouville (p n) : ℤ) : ℝ) ≤ ε * (X:ℝ)^2

/-- The hypotheses give at least a constant times X prime indices in
(X²,8X²] for arbitrarily large X. Overlaps cost at most a factor of X. -/
lemma many (lowerMass : H1) (bias : H2) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ A : ℕ, ∃ X : ℕ, A < X ∧
      δ * X ≤ (((Ioc (X^2) (8*X^2)).filter fun n => (p n).Prime).card : ℝ) := by
  obtain ⟨c,pos,mass⟩ := lowerMass
  obtain ⟨L,err⟩ := bias (c/2) (by positivity)
  refine ⟨c/4,by positivity,?_⟩
  intro A
  obtain ⟨X,hx,lo⟩ := mass (max A L)
  have ax := (le_max_left A L).trans_lt hx
  have hi := err X ((le_max_right A L).trans_lt hx)
  refine ⟨X,ax,?_⟩
  let P := (Ioc (X^2) (8*X^2)).filter fun n => (p n).Prime
  have le :
      (∑ k ∈ Ioc X (2*X),
        ∑ d ∈ (Nat.factorial (4^k)).divisors, moebius d *
        (((Ioc ((k+2)^2) (2*k^2)).filter fun n => d ∣ p n).card : ℤ)) -
      (∑ k ∈ Ioc X (2*X),
        ∑ n ∈ Ioc ((k+2)^2) (2*k^2) with Nat.Coprime (p n) (Nat.factorial (4^k)),
          liouville (p n)) ≤ (X:ℤ) * (2 * P.card) := by
    rw [← sum_sub_distrib]
    calc
      _ ≤ ∑ _k ∈ Ioc X (2*X), (2 * P.card : ℤ) := by
        apply sum_le_sum
        intro k hk
        obtain ⟨kx,kx'⟩ := mem_Ioc.mp hk
        have sub : (Ioc ((k+2)^2) (2*k^2)).filter (fun n => (p n).Prime) ⊆ P := by
          intro n hn
          obtain ⟨h,pr⟩ := mem_filter.mp hn
          obtain ⟨a,b⟩ := mem_Ioc.mp h
          exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.pow_le_pow_left (by omega : X ≤ k+2) 2).trans_lt a,
            by nlinarith [Nat.pow_le_pow_left kx' 2]⟩,pr⟩
        exact (block_count k (by omega)).trans_le
          (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr (card_le_card sub)) (by norm_num))
      _ = _ := by rw [sum_const,nsmul_eq_mul,Nat.card_Ioc,show 2*X-X = X by omega]
  have real_le := Int.cast_le (R := ℝ) |>.mpr le
  rw [Int.cast_sub,Int.cast_mul,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,Int.cast_natCast] at real_le
  have xpos : (0:ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  change c/4 * X ≤ (P.card:ℝ)
  apply le_of_mul_le_mul_left _ xpos
  linarith

theorem main : H1 → H2 → type_of% @OMA.S_mo_204530.main := by
  intro h₁ h₂
  obtain ⟨δ,pos,h⟩ := many h₁ h₂
  have inf : {n : ℕ | (p n).Prime}.Infinite := by
    apply Set.infinite_iff_exists_gt.mpr
    intro A
    obtain ⟨X,hx,lo⟩ := h A
    have xp : (0:ℝ) < X := by exact_mod_cast (show 0 < X by omega)
    have card := (mul_pos pos xp).trans_le lo
    obtain ⟨n,hn⟩ := Finset.card_pos.mp (Nat.cast_pos (α := ℝ) |>.mp card)
    obtain ⟨hblock,pr⟩ := mem_filter.mp hn
    exact ⟨n,pr,lt_trans (by nlinarith : A < X^2) (mem_Ioc.mp hblock).1⟩
  exact ⟨inf,inf.mono fun _ hn => (Nat.prime_iff.mp hn).squarefree⟩

end OMA.R_mo_204530_R2
