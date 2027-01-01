import OMAStatements.S_mo_392481_c2

/-!
固定 F(x,y,z,w,v,u) = x²y + z⁴ + w³ + v² + u。给定精度 k，取 2^c ≥ 16k。
令 d = ⌊log₂(N)/174⌋，对每个 2^(28d) < q ≤ 2^(29d) 的素数，考察模 q²
的剩余类 z⁴ + w³ + v² + u，其中 zwvu < q/k。让 z,w,v 各自独立地在 d 个
二进区间中取值，再按区间调节 u 的范围。相邻幂的间距保证编码单射，因此
每个 q 给出 d³·2^(⌊log₂(q)⌋−c) 个剩余类。命中时取 x=q，y=⌊p/q²⌋，即有 F=p。

在整数区间上对命中次数求二阶矩。不同 q 的完整周期协方差由中国剩余定理消去，
总边界误差不超过 (2^(29d))⁶ ≤ N。固定 c 时平均命中次数至少为 d² 的常数倍，
故遗漏整数个数为 O(N/d²)，相对于素数个数趋于零。最后对 k 作对角选取。
-/

open Finset OMA.S_mo_392481_c2
namespace SmallValues
noncomputable section

private def small {n : ℕ} (f : MvPolynomial (Fin n) ℤ) (k p : ℕ) : Prop :=
  ∃ a : Fin n → ℤ, MvPolynomial.eval a f ≠ 0 ∧
    (p : ℤ) ∣ MvPolynomial.eval a f ∧
    k * (∏ i, max 1 (a i).natAbs) < p

/- 在一个完整周期上计算均值，末尾不足一个周期的误差至多为周期长度。 -/
private lemma block (m : ℕ) (hm : 0 < m) (g : ℕ → ℝ) (a : ℝ)
    (ha : 0 ≤ a) (hg : ∀ n, g n ≤ 1) (hp : ∀ n, g (m+n) = g n)
    (hs : ∑ n ∈ range m, g n ≤ (m : ℝ) * a) (N : ℕ) :
    ∑ n ∈ range N, g n ≤ (N : ℝ) * a + m := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases h : N < m
    · calc
        _ ≤ ∑ _n ∈ range N, (1 : ℝ) := sum_le_sum fun n _ => hg n
        _ = (N : ℝ) := by simp
        _ ≤ _ := le_add_of_nonneg_of_le (by positivity) (by exact_mod_cast h.le)
    have hi := ih (N-m) (by omega)
    rw [show N = m + (N-m) by omega, sum_range_add, Nat.cast_add, add_mul, add_assoc]
    simp_rw [hp]
    exact add_le_add hs hi

private lemma crt {m r : ℕ} (hm : 0 < m) (hr : 0 < r) (hc : m.Coprime r)
    (g h : ℕ → ℝ) :
    ∑ n ∈ range (m*r), g (n%m) * h (n%r) =
      (∑ x ∈ range m, g x) * ∑ y ∈ range r, h y := by
  let e := fun n : ℕ => (n%m,n%r)
  have inj : Set.InjOn e ↑(range (m*r)) := by
    intro i hi j hj hij
    exact ((Nat.modEq_and_modEq_iff_modEq_mul hc).mp
      ⟨congrArg Prod.fst hij, congrArg Prod.snd hij⟩).eq_of_lt_of_lt
        (mem_range.mp hi) (mem_range.mp hj)
  have he : (range (m*r)).image e = range m ×ˢ range r := by
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨n, _, rfl⟩ := mem_image.mp hz
      exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt n hm),mem_range.mpr (Nat.mod_lt n hr)⟩
    · rw [card_image_iff.mpr inj, card_product, card_range, card_range, card_range]
  have eq := sum_image (f := fun z : ℕ × ℕ => g z.1 * h z.2) inj
  rw [he, sum_product] at eq
  simp only [← mul_sum, ← sum_mul] at eq
  exact eq.symm

private def mu (m : ℕ) (R : Finset ℕ) := (R.card : ℝ) / m
private def err (m : ℕ) (R : Finset ℕ) (n : ℕ) : ℝ :=
  mu m R - if n ∈ R then 1 else 0

private lemma moments {m : ℕ} {R : Finset ℕ} (hm : 0 < m) (hr : R ⊆ range m) :
    (∀ n, |err m R n| ≤ 1) ∧ (∑ n ∈ range m, err m R n) = 0 ∧
    (∑ n ∈ range m, err m R n * err m R n) ≤ (m : ℝ) * mu m R := by
  have mp : (0 : ℝ) < m := by exact_mod_cast hm
  have hn : 0 ≤ mu m R := by unfold mu; positivity
  have hu : mu m R ≤ 1 := by
    rw [mu, div_le_iff₀ mp, one_mul]
    exact_mod_cast (card_le_card hr).trans_eq (card_range m)
  have he : (m : ℝ) * mu m R = R.card := by
    unfold mu
    field_simp
  have hh : ∑ n ∈ range m, (if n ∈ R then (1 : ℝ) else 0) = R.card := by
    rw [← sum_filter, show (range m).filter (· ∈ R) = R by ext; simp; grind]
    simp
  have hz : (∑ n ∈ range m, err m R n) = 0 := by
    simp only [err, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, he, hh, sub_self]
  refine ⟨fun n => ?_, hz, ?_⟩
  · unfold err
    split <;> rw [abs_le] <;> constructor <;> linarith
  calc
    _ ≤ ∑ n ∈ range m, (mu m R * err m R n + if n ∈ R then 1 else 0) := by
      apply sum_le_sum
      intro n _
      unfold err
      split <;> nlinarith
    _ = _ := by rw [sum_add_distrib, ← mul_sum, hz, hh, he]; ring

private def E (R : ℕ → Finset ℕ) (q n : ℕ) := err (q^2) (R q) (n%(q^2))

private lemma covariance {Q : Finset ℕ} {T : ℕ} {R : ℕ → Finset ℕ}
    (hQ : ∀ q ∈ Q, q.Prime ∧ q ≤ T ∧ R q ⊆ range (q^2))
    (N q r : ℕ) (hq : q ∈ Q) (hr : r ∈ Q) :
    (∑ n ∈ range N, E R q n * E R r n) ≤
      (if r = q then (N : ℝ) * mu (q^2) (R q) else 0) + (T : ℝ)^4 := by
  obtain ⟨pq, tq, sq⟩ := hQ q hq
  obtain ⟨pr, tr, sr⟩ := hQ r hr
  have mq := pow_pos pq.pos 2
  have mr := pow_pos pr.pos 2
  obtain ⟨aq, zq, bq⟩ := moments mq sq
  obtain ⟨ar, zr, _⟩ := moments mr sr
  have hb : ∀ n, E R q n * E R r n ≤ 1 := by
    intro n
    apply le_trans (le_abs_self _)
    rw [abs_mul]
    exact mul_le_one₀ (aq _) (abs_nonneg _) (ar _)
  split
  next h =>
    subst r
    refine (block (q^2) mq _ (mu (q^2) (R q)) (by unfold mu; positivity) hb ?_ ?_ N).trans ?_
    · intro n; simp [E]
    · refine le_trans (le_of_eq (sum_congr rfl ?_)) bq
      intro n hn
      simp only [E, Nat.mod_eq_of_lt (mem_range.mp hn)]
    · apply add_le_add_right
      exact_mod_cast (Nat.pow_le_pow_left tq 2).trans
        (Nat.pow_le_pow_right (pq.pos.trans_le tq) (by decide : 2 ≤ 4))
  next h =>
    have hc := ((Nat.coprime_primes pq pr).mpr (Ne.symm h)).pow 2 2
    refine (block _ (mul_pos mq mr) _ 0 le_rfl hb ?_ ?_ N).trans ?_
    · intro n
      simp [E, Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_mul_right (q^2) (r^2)),
        Nat.mod_eq_zero_of_dvd (dvd_mul_left (r^2) (q^2))]
    · unfold E
      rw [crt mq mr hc, zq, zero_mul, mul_zero]
    · rw [mul_zero]
      apply add_le_add_right
      exact_mod_cast (Nat.mul_le_mul (Nat.pow_le_pow_left tq 2)
        (Nat.pow_le_pow_left tr 2)).trans_eq (by ring : T^2*T^2=T^4)

private def mass (Q : Finset ℕ) (R : ℕ → Finset ℕ) :=
  ∑ q ∈ Q, mu (q^2) (R q)

private lemma variance {Q : Finset ℕ} {T : ℕ} {R : ℕ → Finset ℕ}
    (hQ : ∀ q ∈ Q, q.Prime ∧ q ≤ T ∧ R q ⊆ range (q^2))
    (ht : Q.card ≤ T) (N : ℕ) :
    ∑ n ∈ range N, (∑ q ∈ Q, E R q n)^2 ≤
      (N : ℝ) * mass Q R + (T : ℝ)^6 := by
  calc
    _ = ∑ q ∈ Q, ∑ r ∈ Q, ∑ n ∈ range N, E R q n * E R r n := by
      simp only [sq, sum_mul]
      simp only [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ ≤ ∑ q ∈ Q, ∑ r ∈ Q,
        ((if r = q then (N : ℝ) * mu (q^2) (R q) else 0) + (T : ℝ)^4) :=
      sum_le_sum fun q hq => sum_le_sum fun r hr => covariance hQ N q r hq hr
    _ = (N : ℝ) * mass Q R + Q.card * ((Q.card : ℝ) * (T : ℝ)^4) := by
      simp only [sum_add_distrib, sum_const, nsmul_eq_mul, mass, mul_sum]
      congr 1
      apply sum_congr rfl
      intro q hq
      simp [hq]
    _ ≤ _ := by
      have h : (Q.card : ℝ) ≤ T := by exact_mod_cast ht
      apply add_le_add_right
      calc
        _ ≤ (T : ℝ) * (T * (T : ℝ)^4) := by gcongr
        _ = _ := by ring

private lemma missed {Q B : Finset ℕ} {T N : ℕ} {R : ℕ → Finset ℕ}
    (hQ : ∀ q ∈ Q, q.Prime ∧ q ≤ T ∧ R q ⊆ range (q^2))
    (ht : Q.card ≤ T) (htp : 0 < T) (hN : T^6 ≤ N) (hm : 1 ≤ mass Q R)
    (hb : B ⊆ range (N+1))
    (hmiss : ∀ n ∈ B, T^2 ≤ n → ∀ q ∈ Q, n % (q^2) ∉ R q) :
    (B.card : ℝ) * mass Q R ≤ 4 * N := by
  have hu : mass Q R ≤ (T : ℝ) := by
    calc
      _ ≤ ∑ _q ∈ Q, (1 : ℝ) := by
        apply sum_le_sum
        intro q hq
        obtain ⟨pq, _, sq⟩ := hQ q hq
        rw [mu, div_le_iff₀ (by exact_mod_cast pow_pos pq.pos 2), one_mul]
        exact_mod_cast (card_le_card sq).trans_eq (card_range _)
      _ = (Q.card : ℝ) := by simp
      _ ≤ _ := by exact_mod_cast ht
  have hp : 0 < mass Q R := by linarith
  let D := B \ range (T^2)
  have hd : (D.card : ℝ) * mass Q R ^ 2 ≤ (↑(N+1 : ℕ) : ℝ) * mass Q R + (T : ℝ)^6 := by
    calc
      _ = ∑ _n ∈ D, mass Q R ^ 2 := by simp
      _ = ∑ n ∈ D, (∑ q ∈ Q, E R q n)^2 := by
        apply sum_congr rfl
        intro n hn
        obtain ⟨hn', hn''⟩ := mem_sdiff.mp hn
        congr 1
        apply sum_congr rfl
        intro q hq
        simp [E, err, hmiss n hn' (le_of_not_gt (mt mem_range.mpr hn'')) q hq]
      _ ≤ ∑ n ∈ range (N+1), (∑ q ∈ Q, E R q n)^2 :=
        sum_le_sum_of_subset_of_nonneg (sdiff_subset.trans hb) (fun _ _ _ => sq_nonneg _)
      _ ≤ _ := variance hQ ht _
  have hc : (B.card : ℝ) ≤ D.card + (T : ℝ)^2 := by
    have h := card_le_card (show B ⊆ D ∪ range (T^2) by
      intro n hn
      simp [D, hn])
    have h' := h.trans (card_union_le _ _)
    rw [card_range] at h'
    exact_mod_cast h'
  have h6 : (T : ℝ)^6 ≤ N := by exact_mod_cast hN
  have h4 : (T : ℝ)^4 ≤ N := by
    exact_mod_cast (Nat.pow_le_pow_right htp (by decide : 4 ≤ 6)).trans hN
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast (pow_pos htp 6).trans_le hN
  apply le_of_mul_le_mul_right _ hp
  calc
    _ = (B.card : ℝ) * mass Q R ^ 2 := by ring
    _ ≤ (D.card + (T : ℝ)^2) * mass Q R ^ 2 := by gcongr
    _ = (D.card : ℝ) * mass Q R ^ 2 + (T : ℝ)^2 * mass Q R ^ 2 := by ring
    _ ≤ (↑(N+1 : ℕ) : ℝ) * mass Q R + (T : ℝ)^6 + (T : ℝ)^2 * (T : ℝ)^2 := by
      apply add_le_add hd
      gcongr
    _ ≤ _ := by
      push_cast
      nlinarith [mul_le_mul_of_nonneg_right hn hp.le,
        mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α := ℝ) N)]

/- 只需 Chebyshev 的初等下界，无需素数在等差数列中的分布。 -/
private lemma many (N j : ℕ) (h1 : 1 < N) (hj : 2*j ≤ N) (hl : N < 2^j) :
    N ≤ 2*j*(Nat.primesLE N).card := by
  rw [Nat.primesLE_card_eq_primeCounting]
  have h := (div_le_iff₀ (Real.log_pos (by exact_mod_cast h1 : (1 : ℝ) < N))).mp
    (Chebyshev.pi_ge N)
  have hlog : Real.log ((N : ℝ)+1) ≤ (j : ℝ)*Real.log 2 := by
    rw [← Real.log_pow]
    apply Real.log_le_log (by positivity)
    exact_mod_cast Nat.succ_le_of_lt hl
  have hlog' := (Real.log_le_log (by positivity : (0 : ℝ) < N)
    (show (N : ℝ) ≤ N+1 by linarith)).trans hlog
  have h2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have h3 : (2 : ℝ)*j ≤ N := by exact_mod_cast hj
  have hn : (N : ℝ) ≤ 2*j*(N.primeCounting : ℝ) := by
    apply le_of_mul_le_mul_right _ h2
    linarith [mul_le_mul_of_nonneg_left hlog' (Nat.cast_nonneg (α := ℝ) N.primeCounting),
      mul_le_mul_of_nonneg_right h3 h2.le]
  exact_mod_cast hn

private lemma few (T : ℕ) : (Nat.primesLE T).card ≤ T := by
  rw [Nat.primesLE_eq_filter_Icc_one]
  apply (card_filter_le _ _).trans
  simp

private lemma growth (d : ℕ) (hd : 16 ≤ d) : 1024*d ≤ 2^d := by
  induction d, hd using Nat.le_induction with
  | base => norm_num
  | succ d h ih => rw [pow_succ]; omega

private def qs (d : ℕ) := Nat.primesLE (2^(29*d)) \ Nat.primesLE (2^(28*d))

private lemma manyQ (d : ℕ) (hd : 16 ≤ d) :
    2^(29*d) ≤ 128*d*(qs d).card := by
  have h := growth d hd
  have ht := h.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : d ≤ 29*d))
  have hl := many (2^(29*d)) (29*d+1) (by omega) (by omega)
    (Nat.pow_lt_pow_right (by decide) (by omega))
  have hh := card_sdiff_add_card_eq_card (Nat.primesLE_mono
    (Nat.pow_le_pow_right (by decide : 0 < 2) (show 28*d ≤ 29*d by omega)))
  have he : 128*d*2^(28*d) ≤ 2^(29*d) := by
    rw [show 29*d = d+28*d by omega, pow_add]
    exact Nat.mul_le_mul_right _ (by omega)
  change (qs d).card + _ = _ at hh
  rw [← hh] at hl
  have hl' := hl.trans (Nat.mul_le_mul (by omega : 2*(29*d+1) ≤ 64*d)
    (Nat.add_le_add_left (few _) _))
  nlinarith


/- 将四个正整数打包为一个小于 q² 的数。每一级的尾项小于相邻幂的间距。 -/
private abbrev Quad := ℕ × ℕ × ℕ × ℕ
private abbrev Idx := ℕ × ℕ × ℕ

private def code (a : Quad) := a.1^4 + (a.2.1^3 + (a.2.2.1^2 + a.2.2.2))

private def band (i : ℕ) := Ico (2^i) (2^(i+1))
private def indices (d : ℕ) := range d ×ˢ range d ×ˢ range d
private def box (d c q : ℕ) (i : Idx) :=
  band (10*d+i.1) ×ˢ band (8*d+i.2.1) ×ˢ band (6*d+i.2.2) ×ˢ
    band (Nat.log 2 q - (c+24*d+i.1+i.2.1+i.2.2))

private def tuples (d c q : ℕ) := (indices d).biUnion (box d c q)
private def residues (d c q : ℕ) := (tuples d c q).image code

private lemma band_log {i n : ℕ} (hn : n ∈ band i) : Nat.log 2 n = i := by
  obtain ⟨hl, hu⟩ := mem_Ico.mp hn
  exact le_antisymm (Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow
    (by have := (pow_pos (by decide : 0 < 2) i).trans_le hl; omega) hu))
    (Nat.le_log_of_pow_le (by decide) hl)

private lemma band_card (i : ℕ) : (band i).card = 2^i := by
  rw [band, Nat.card_Ico, pow_succ]; omega

private lemma box_card {d c q : ℕ} (hc : c ≤ d) (hq : 2^(28*d) ≤ q) :
    (tuples d c q).card = d^3 * 2^(Nat.log 2 q - c) := by
  have hdis : (↑(indices d) : Set Idx).PairwiseDisjoint (box d c q) := by
    intro i _ j _ hij
    apply disjoint_left.mpr
    intro a hi hj
    simp only [box, mem_product] at hi hj
    have h1 := (band_log hi.1).symm.trans (band_log hj.1)
    have h2 := (band_log hi.2.1).symm.trans (band_log hj.2.1)
    have h3 := (band_log hi.2.2.1).symm.trans (band_log hj.2.2.1)
    exact hij (Prod.ext (by omega) (Prod.ext (by omega) (by omega)))
  rw [tuples, card_biUnion hdis]
  calc
    _ = ∑ _i ∈ indices d, 2^(Nat.log 2 q - c) := by
      apply sum_congr rfl
      intro i hi
      simp only [indices, mem_product, mem_range] at hi
      have hl := Nat.le_log_of_pow_le (by decide : 1 < 2) hq
      simp only [box, card_product, band_card, ← pow_add]
      congr 1
      omega
    _ = _ := by simp [indices, pow_succ, mul_assoc]

private lemma bounds {d c q : ℕ} {a : Quad} (hd : 16 ≤ d) (hq : q ≤ 2^(29*d))
    (ha : a ∈ tuples d c q) :
    2^(10*d) ≤ a.1 ∧ a.1 < 2^(11*d) ∧
    2^(8*d) ≤ a.2.1 ∧ a.2.1 < 2^(9*d) ∧
    2^(6*d) ≤ a.2.2.1 ∧ a.2.2.1 < 2^(7*d) ∧
    1 ≤ a.2.2.2 ∧ a.2.2.2 < 2^(6*d) := by
  obtain ⟨i, hi, hai⟩ := mem_biUnion.mp ha
  simp only [indices, mem_product, mem_range] at hi
  simp only [box, mem_product, band, mem_Ico] at hai
  have hl := Nat.log_mono_right (b := 2) hq
  rw [Nat.log_pow (by decide)] at hl
  refine ⟨le_trans ?_ hai.1.1, lt_of_lt_of_le hai.1.2 ?_,
    le_trans ?_ hai.2.1.1, lt_of_lt_of_le hai.2.1.2 ?_,
    le_trans ?_ hai.2.2.1.1, lt_of_lt_of_le hai.2.2.1.2 ?_,
    le_trans (Nat.one_le_pow _ _ (by decide)) hai.2.2.2.1, lt_of_lt_of_le hai.2.2.2.2 ?_⟩
  all_goals apply Nat.pow_le_pow_right (by decide); omega


private lemma gap {a b i j k : ℕ} (ha : a < 2^i) (hb : b < 2^j)
    (hi : i < k) (hj : j < k) : a + b < 2^k := by
  have h1 := Nat.pow_le_pow_right (by decide : 0 < 2) (show i+1 ≤ k by omega)
  have h2 := Nat.pow_le_pow_right (by decide : 0 < 2) (show j+1 ≤ k by omega)
  rw [pow_succ] at h1 h2
  omega

private lemma tails {d c q : ℕ} {a : Quad} (hd : 16 ≤ d)
    (hl : 2^(28*d) ≤ q) (hu : q ≤ 2^(29*d)) (ha : a ∈ tuples d c q) :
    code a < q^2 ∧
    a.2.1^3 + (a.2.2.1^2 + a.2.2.2) < a.1^3 ∧
    a.2.2.1^2 + a.2.2.2 < a.2.1^2 ∧ a.2.2.2 < a.2.2.1 := by
  obtain ⟨z, z', w, w', v, v', _, u'⟩ := bounds hd hu ha
  have hz := Nat.pow_lt_pow_left z' (by decide : 4 ≠ 0)
  have hw := Nat.pow_lt_pow_left w' (by decide : 3 ≠ 0)
  have hv := Nat.pow_lt_pow_left v' (by decide : 2 ≠ 0)
  have hq := Nat.pow_le_pow_left hl 2
  have lz := Nat.pow_le_pow_left z 3
  have lw := Nat.pow_le_pow_left w 2
  rw [← pow_mul] at hz hw hv hq lz lw
  have t1 := gap hv u' (by omega : 7*d*2 < 8*d*2) (by omega)
  have t2 := gap hw t1 (by omega : 9*d*3 < 10*d*3) (by omega)
  exact ⟨(gap hz t2 (by omega : 11*d*4 < 28*d*2) (by omega)).trans_le hq,
    t2.trans_le lz, t1.trans_le lw, u'.trans_le v⟩

private lemma decode {a b x y k : ℕ} (hx : x < a^k) (hy : y < b^k)
    (he : a^(k+1) + x = b^(k+1) + y) : a = b ∧ x = y := by
  have sep : ∀ s t u : ℕ, u < s^k → s < t → s^(k+1) + u < t^(k+1) := by
    intro s t u hu ht
    apply lt_of_lt_of_le _ (Nat.pow_le_pow_left (show s+1 ≤ t from ht) (k+1))
    rw [pow_succ, pow_succ]
    calc
      _ < s^k * (s+1) := by rw [mul_add, mul_one]; omega
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
  have hab : a = b := by
    rcases lt_trichotomy a b with h | h | h
    · have := sep a b x hx h; omega
    · exact h
    · have := sep b a y hy h; omega
  subst b
  exact ⟨rfl, Nat.add_left_cancel he⟩

private lemma residue_info {d c q : ℕ} (hd : 16 ≤ d) (hc : c ≤ d)
    (hl : 2^(28*d) ≤ q) (hu : q ≤ 2^(29*d)) :
    residues d c q ⊆ range (q^2) ∧
    (residues d c q).card = d^3 * 2^(Nat.log 2 q - c) := by
  constructor
  · intro n hn
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hn
    exact mem_range.mpr (tails hd hl hu ha).1
  · rw [residues, card_image_iff.mpr, box_card hc hl]
    intro a ha b hb he
    obtain ⟨_, ax, ay, az⟩ := tails hd hl hu (show a ∈ tuples d c q from ha)
    obtain ⟨_, bx, by', bz⟩ := tails hd hl hu (show b ∈ tuples d c q from hb)
    obtain ⟨e1, h1⟩ := decode ax bx he
    obtain ⟨e2, h2⟩ := decode ay by' h1
    obtain ⟨e3, e4⟩ := decode (k := 1) (by simpa only [pow_one] using az :
      a.2.2.2 < a.2.2.1^1) (by simpa only [pow_one] using bz : b.2.2.2 < b.2.2.1^1) h2
    exact Prod.ext e1 (Prod.ext e2 (Prod.ext e3 e4))


private lemma cost {d c q k : ℕ} {a : Quad} (hc : c ≤ d) (hk : 16*k ≤ 2^c)
    (hl : 2^(28*d) ≤ q) (ha : a ∈ tuples d c q) :
    k * (a.1 * (a.2.1 * (a.2.2.1 * a.2.2.2))) < q := by
  obtain ⟨i, hi, hai⟩ := mem_biUnion.mp ha
  simp only [indices, mem_product, mem_range] at hi
  simp only [box, mem_product, band, mem_Ico] at hai
  have h1 := Nat.mul_lt_mul_of_lt_of_lt hai.1.2
    (Nat.mul_lt_mul_of_lt_of_lt hai.2.1.2 (Nat.mul_lt_mul_of_lt_of_lt hai.2.2.1.2 hai.2.2.2.2))
  have hlog := Nat.le_log_of_pow_le (by decide : 1 < 2) hl
  simp only [← pow_add] at h1
  have h2 : a.1 * (a.2.1 * (a.2.2.1 * a.2.2.2)) < 2^(Nat.log 2 q - c + 4) := by
    apply h1.trans_le
    apply Nat.pow_le_pow_right (by decide)
    omega
  have he : 2^c * 2^(Nat.log 2 q - c + 4) = 16 * 2^(Nat.log 2 q) := by
    rw [← pow_add, show c + (Nat.log 2 q - c + 4) = Nat.log 2 q + 4 by omega, pow_add]
    ring
  apply Nat.lt_of_mul_lt_mul_left (a := 16)
  rw [← mul_assoc]
  calc
    _ ≤ 2^c * (a.1 * (a.2.1 * (a.2.2.1 * a.2.2.2))) := Nat.mul_le_mul_right _ hk
    _ < 2^c * 2^(Nat.log 2 q - c + 4) := Nat.mul_lt_mul_of_pos_left h2 (by positivity)
    _ = _ := he
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (ne_of_gt
      ((pow_pos (by decide : 0 < 2) _).trans_le hl)))

open MvPolynomial in
private def F : MvPolynomial (Fin 6) ℤ :=
  X 0 ^ 2 * X 1 + (X 2 ^ 4 + (X 3 ^ 3 + (X 4 ^ 2 + X 5)))

private lemma hit {d c q k p : ℕ} (hd : 16 ≤ d) (hc : c ≤ d) (hk : 16*k ≤ 2^c)
    (hl : 2^(28*d) ≤ q) (hu : q ≤ 2^(29*d)) (hp : q^2 ≤ p)
    (hr : p % (q^2) ∈ residues d c q) : small F k p := by
  obtain ⟨a, ha, he⟩ := mem_image.mp hr
  let y := p / (q^2)
  have qp : 0 < q := (pow_pos (by decide : 0 < 2) _).trans_le hl
  have pp := (pow_pos qp 2).trans_le hp
  have yp : 1 ≤ y := (Nat.le_div_iff_mul_le (pow_pos qp 2)).mpr (by simpa)
  have eq : q^2 * y + code a = p := by rw [he]; exact Nat.div_add_mod _ _
  let t : Fin 6 → ℤ := ![(q : ℤ), (y : ℤ), (a.1 : ℤ), (a.2.1 : ℤ),
    (a.2.2.1 : ℤ), (a.2.2.2 : ℤ)]
  have ev : MvPolynomial.eval t F = (p : ℤ) := by
    simp [F, t]
    exact_mod_cast eq
  refine ⟨t, by rw [ev]; positivity, by rw [ev], ?_⟩
  obtain ⟨hz, _, hw, _, hv, _, hx, _⟩ := bounds hd hu ha
  have z : 1 ≤ a.1 := (pow_pos (by decide : 0 < 2) _).trans_le hz
  have w : 1 ≤ a.2.1 := (pow_pos (by decide : 0 < 2) _).trans_le hw
  have v : 1 ≤ a.2.2.1 := (pow_pos (by decide : 0 < 2) _).trans_le hv
  simp [Fin.prod_univ_succ, t, max_eq_right (show 1 ≤ q from qp), max_eq_right yp,
    max_eq_right z, max_eq_right w, max_eq_right v, max_eq_right hx]
  calc
    _ = q*y * (k * (a.1 * (a.2.1 * (a.2.2.1 * a.2.2.2)))) := by ring
    _ < q*y * q := Nat.mul_lt_mul_of_pos_left (cost hc hk hl ha) (mul_pos qp yp)
    _ = q^2 * y := by ring
    _ ≤ p := by omega


private lemma qinfo {d q : ℕ} (hq : q ∈ qs d) :
    q.Prime ∧ 2^(28*d) ≤ q ∧ q ≤ 2^(29*d) := by
  simp only [qs, mem_sdiff, Nat.mem_primesLE] at hq
  exact ⟨hq.1.2, le_of_not_ge fun h => hq.2 ⟨h,hq.1.2⟩, hq.1.1⟩

private lemma lower {d c l : ℕ} (hd : 16 ≤ d) (hc : c ≤ d)
    (hl : 4096*l*2^(c+1)*128 ≤ d) :
    4096*(l : ℝ)*d ≤ mass (qs d) (residues d c) := by
  let T : ℕ := 2^(29*d)
  let A : ℕ := 2^(c+1)
  have ht : T ≤ 128*d*(qs d).card := manyQ d hd
  have hg : 4096*l*d * (A*T) ≤ (qs d).card * d^3 := by
    calc
      _ ≤ 4096*l*d * (A*(128*d*(qs d).card)) := by gcongr
      _ = (qs d).card * d^2 * (4096*l*2^(c+1)*128) := by unfold A; ring
      _ ≤ (qs d).card * d^2 * d := Nat.mul_le_mul_left _ hl
      _ = _ := by ring
  have hp : (0 : ℝ) < ↑(A*T) := by unfold A T; positivity
  apply le_of_mul_le_mul_right _ hp
  calc
    _ ≤ ((qs d).card : ℝ) * (d : ℝ)^3 := by exact_mod_cast hg
    _ = ∑ _q ∈ qs d, (d : ℝ)^3 := by simp
    _ ≤ mass (qs d) (residues d c) * ↑(A*T) := by
      rw [mass, sum_mul]
      apply sum_le_sum
      intro q hq
      obtain ⟨pq, lq, uq⟩ := qinfo hq
      have hlq := Nat.le_log_of_pow_le (by decide : 1 < 2) lq
      have hb : q ≤ A * 2^(Nat.log 2 q - c) := by
        unfold A
        rw [← pow_add, show c+1+(Nat.log 2 q - c) = (Nat.log 2 q).succ by omega]
        exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) q).le
      have hi : d^3 * q^2 ≤ (residues d c q).card * (A*T) := by
        rw [(residue_info hd hc lq uq).2, sq]
        calc
          _ ≤ d^3 * (A * 2^(Nat.log 2 q - c) * T) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul hb uq)
          _ = _ := by ring
      rw [mu, div_mul_eq_mul_div, le_div_iff₀ (by exact_mod_cast pow_pos pq.pos 2)]
      exact_mod_cast hi


open Classical in
private lemma estimate {d c k l N : ℕ} (hd : 16 ≤ d) (hc : c ≤ d)
    (hk : 16*k ≤ 2^c) (hl : 4096*l*2^(c+1)*128 ≤ d) (hlp : 0 < l)
    (hn : 2^(174*d) ≤ N) (hu : N < 2^(348*d)) :
    l * ((Nat.primesLE N).filter (fun p => ¬ small F k p)).card ≤ (Nat.primesLE N).card := by
  let T : ℕ := 2^(29*d)
  let B := (Nat.primesLE N).filter (fun p => ¬ small F k p)
  have hT : T^6 ≤ N := by
    unfold T
    rw [← pow_mul, show 29*d*6 = 174*d by omega]
    exact hn
  have ht : (qs d).card ≤ T := (card_le_card sdiff_subset).trans (few T)
  have hp : 1024*d ≤ N := (growth d hd).trans
    ((Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : d ≤ 174*d)).trans hn)
  have hpi := many N (348*d) (by omega) (by omega) hu
  have hQ : ∀ q ∈ qs d, q.Prime ∧ q ≤ T ∧ residues d c q ⊆ range (q^2) := by
    intro q hq
    obtain ⟨pq, lq, uq⟩ := qinfo hq
    exact ⟨pq, uq, (residue_info hd hc lq uq).1⟩
  have hb : B ⊆ range (N+1) := by
    intro p h
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_mem_primesLE (mem_filter.mp h).1))
  have hm := lower hd hc hl
  have hm' : 1 ≤ mass (qs d) (residues d c) := by
    apply le_trans _ hm
    exact_mod_cast (show 1 ≤ 4096*l*d from Nat.one_le_iff_ne_zero.mpr (by positivity))
  have he : (B.card : ℝ) * mass (qs d) (residues d c) ≤ 4 * N := by
    apply missed hQ ht (by unfold T; positivity) hT hm' hb
    intro p hpb htp q hq hr
    obtain ⟨_, lq, uq⟩ := qinfo hq
    exact (mem_filter.mp hpb).2 (hit hd hc hk lq uq
      ((Nat.pow_le_pow_left uq 2).trans htp) hr)
  have hi : B.card * (4096*l*d) ≤ 4 * N := by
    exact_mod_cast (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α := ℝ) B.card)).trans he
  change l * B.card ≤ _
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 4096*d)
  calc
    _ = B.card * (4096*l*d) := by ring
    _ ≤ 4*N := hi
    _ ≤ 4*(2*(348*d)*(Nat.primesLE N).card) := Nat.mul_le_mul_left _ hpi
    _ ≤ _ := by nlinarith

open Classical in
private lemma density (k l : ℕ) (hl : 0 < l) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
      l * ((Nat.primesLE N).filter (fun p => ¬ small F k p)).card ≤ (Nat.primesLE N).card := by
  let c := 16*k
  let D := 16 + c + 4096*l*2^(c+1)*128
  refine ⟨2^(174*D), ?_⟩
  intro N hn
  let d := Nat.log 2 N / 174
  have hD : D ≤ d := by
    rw [show d = Nat.log 2 N / 174 from rfl, Nat.le_div_iff_mul_le (by decide)]
    rw [mul_comm]
    exact Nat.le_log_of_pow_le (by decide) hn
  have hd : 16 ≤ d := by unfold D at hD; omega
  have hc : c ≤ d := by unfold D at hD; omega
  have hg : 4096*l*2^(c+1)*128 ≤ d := by unfold D at hD; omega
  apply estimate hd hc (Nat.lt_two_pow_self.le : 16*k ≤ 2^c) hg hl
  · apply le_trans _ (Nat.pow_log_le_self 2 (ne_of_gt ((show 0 < 2^(174*D) by positivity).trans_le hn)))
    apply Nat.pow_le_pow_right (by decide)
    unfold d
    omega
  · apply lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N)
    apply Nat.pow_le_pow_right (by decide)
    unfold d at hd ⊢
    omega

end
end SmallValues

open SmallValues Filter Asymptotics

/- 对角选取。K(N) 单调趋于无穷，且在 N 处已有精度 K(N) 的计数估计。
因此 p ≤ N 时，达不到精度 K(p) 的素数也达不到精度 K(N)。 -/
theorem OMA.solution : type_of% @OMA.S_mo_392481_c2.main := by
  classical
  choose b hb using fun k => density k (k+1) (Nat.succ_pos k)
  let K (n : ℕ) := Nat.findGreatest (fun k => b k ≤ n) n
  have hmono : Monotone K := by
    intro m n h
    exact Nat.findGreatest_mono (fun _ he => le_trans he h) h
  have hlarge : ∀ k n : ℕ, max k (b k) ≤ n → k ≤ K n ∧ b (K n) ≤ n := by
    intro k n h
    obtain ⟨h1, h2⟩ := max_le_iff.mp h
    exact ⟨Nat.le_findGreatest (P := fun j => b j ≤ n) h1 h2,
      Nat.findGreatest_spec (P := fun j => b j ≤ n) h1 h2⟩
  obtain ⟨S, hS⟩ : ∃ S : Set ℕ, ∀ p, p ∈ S ↔ p.Prime ∧ small F (K p) p :=
    ⟨{p : ℕ | p.Prime ∧ small F (K p) p}, fun _ => Iff.rfl⟩
  have hs : ∀ p ∈ S, ∃ a : Fin 6 → ℤ, MvPolynomial.eval a F ≠ 0 ∧
      (p : ℤ) ∣ MvPolynomial.eval a F ∧ K p * (∏ i, max 1 (a i).natAbs) < p :=
    fun p h => ((hS p).mp h).2
  choose! a ha using hs
  refine ⟨6, by decide, F, S, a, ?_, ?_, ?_⟩
  · intro l _
    refine ⟨max l (b l), ?_⟩
    intro N hn
    obtain ⟨hl, hN⟩ := hlarge l N hn
    apply le_trans _ (hb (K N) N hN)
    apply Nat.mul_le_mul (Nat.le_succ_of_le hl)
    apply card_le_card
    intro p hp'
    obtain ⟨hp, hbad⟩ := mem_filter.mp hp'
    refine mem_filter.mpr ⟨hp, ?_⟩
    intro hgood
    obtain ⟨x, hx, dx, ht⟩ := hgood
    exact hbad ((hS p).mpr ⟨Nat.prime_of_mem_primesLE hp, x, hx, dx,
      lt_of_le_of_lt (Nat.mul_le_mul_right _ (hmono (Nat.le_of_mem_primesLE hp))) ht⟩)
  · intro p hp
    exact ⟨((hS p).mp hp).1, (ha p hp).1, (ha p hp).2.1⟩
  · rw [isLittleO_iff]
    intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
    rw [eventually_inf_principal, eventually_atTop]
    refine ⟨max k (b k), ?_⟩
    intro p h hp
    have ht := (ha p hp).2.2
    let H := ∏ i, max 1 (a p i).natAbs
    have ht' : (k : ℝ) * H ≤ p := by
      exact_mod_cast (Nat.mul_le_mul_right H (hlarge k p h).1).trans ht.le
    have he : (1 : ℝ) ≤ (k : ℝ) * ε := ((div_lt_iff₀ hε).mp hk).le
    simp only [Real.norm_eq_abs, Nat.abs_cast]
    change (H : ℝ) ≤ ε * p
    calc
      _ ≤ (k * ε) * (H : ℝ) := le_mul_of_one_le_left (by positivity) he
      _ = ε * (k * (H : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ht' hε.le
