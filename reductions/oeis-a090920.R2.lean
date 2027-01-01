import OMAStatements.S_oeis_a090920

-- Reduction oeis-a090920.R2 of A090920: Primes of the form n followed by the least k == 1 (mod n).
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a090920_R2

open OMA.S_oeis_a090920 Finset ArithmeticFunction

/- Write z = 3n and v = n followed by 1 + nj, for 0 ≤ j < n.
   Sieve out all v with a prime divisor at most z. Since v < z³, every
   surviving composite has exactly two prime factors p ≤ q, counted with
   multiplicity. Its weight log z · log(v/z) is at most log p · log q.
   Distinct indices give distinct products, including at changes of length.

   The two open bounds compare the surviving weight and a bilinear sum
   against the same threshold 3n² log n / (4 φ(n)). We check n < 400
   separately and settle every prefix with 10n+1 prime directly. -/

/-- Lower bound for the weighted sieve. Surviving composites count in full. -/
def H1 : Prop := ∀ n : ℕ, 400 ≤ n → ¬ (10*n+1).Prime →
  3 * (n : ℝ)^2 * Real.log n ≤
    4 * (n.totient : ℝ) *
      ∑ j ∈ (range n).filter (fun j => (concat n (n*j+1)).Coprime (3*n).factorial),
        Real.log ((3*n : ℕ) : ℝ) *
          (Real.log (concat n (n*j+1) : ℝ) - Real.log ((3*n : ℕ) : ℝ))

/-- Upper bound for a sum over ordered-by-size factors in the decimal intervals.
    Higher prime powers contribute nonnegative terms as well. -/
def H2 : Prop := ∀ n : ℕ, 400 ≤ n → ¬ (10*n+1).Prime →
  4 * (n.totient : ℝ) *
    (∑ x ∈ ((Ioc (3*n) (Nat.sqrt (11*n^3))) ×ˢ (Ioo (3*n) (4*n^2))).filter
      (fun x : ℕ × ℕ => x.1 ≤ x.2 ∧ x.1*x.2 % n = 1 ∧
        ∃ a ∈ range (Nat.log 10 (n^2) + 1),
          n * 10^(a+1) + 10^a ≤ x.1*x.2 ∧
          x.1*x.2 < n * 10^(a+1) + min (10^(a+1)) (n^2)),
      vonMangoldt x.1 * vonMangoldt x.2) <
    3 * (n : ℝ)^2 * Real.log n

lemma suffix_spec {n j : ℕ} (hn : 1 < n) (hj : j < n) :
    1 ≤ n*j+1 ∧ (n*j+1)%n = 1 ∧ n*j+1 < n^2 := by
  have h := Nat.mul_le_mul_left n hj
  rw [Nat.mul_succ] at h
  refine ⟨by omega, ?_, ?_⟩
  · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hn]
  · rw [sq]
    omega

lemma line_eq (n j : ℕ) : concat n (n*j+1) =
    n * (10 ^ (Nat.digits 10 (n*j+1)).length + j) + 1 := by
  unfold concat
  ring

lemma cap {n j : ℕ} (hn : 1 < n) (hj : j < n) :
    concat n (n*j+1) < 11*n^3 := by
  have hb := (suffix_spec hn hj).2.2
  have he := Nat.base_pow_length_digits_le 10 (n*j+1) (by decide) (by omega)
  have h : n * 10 ^ (Nat.digits 10 (n*j+1)).length ≤ n * (10*n^2) :=
    Nat.mul_le_mul_left n (he.trans (Nat.mul_le_mul_left 10 hb.le))
  unfold concat
  nlinarith [Nat.mul_le_mul_right (n^2) hn.le]

/-- A composite surviving the sieve cannot have a composite cofactor. -/
lemma large_product {x t : ℕ} (ht : 1 < t) (hx : 1 < x)
    (hc : x.Coprime t.factorial) (hx3 : x < t ^ 3) (h : ¬ x.Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ t < p ∧ p ≤ q ∧ p*q = x := by
  let p := x.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hd : p ∣ x := Nat.minFac_dvd x
  have hpt : t < p := by
    by_contra! hle
    have hdiv := Nat.dvd_gcd hd (Nat.dvd_factorial hp.pos hle)
    rw [show Nat.gcd x t.factorial = 1 from hc] at hdiv
    exact hp.not_dvd_one hdiv
  obtain ⟨q,hq⟩ := hd
  have hpq : p ≤ q := by
    have hs : p * p ≤ x := by simpa [sq, p] using Nat.minFac_sq_le_self (by omega : 0 < x) h
    rw [hq] at hs
    exact Nat.le_of_mul_le_mul_left hs hp.pos
  refine ⟨p, q, hp, ?_, hpt, hpq, hq.symm⟩
  by_contra hnq
  have hq2 : 1 < q := by omega
  have hdiv : q.minFac ∣ x := dvd_trans (Nat.minFac_dvd q) ⟨p, by rw [hq, Nat.mul_comm]⟩
  have hqmin : p ≤ q.minFac := Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : q ≠ 1)).two_le hdiv
  have hqsq : t^2 ≤ q := le_trans (Nat.pow_le_pow_left (hpt.le.trans hqmin) 2)
    (Nat.minFac_sq_le_self (by omega) hnq)
  have hbad : t^3 ≤ x := by
    calc
      t^3 = t*t^2 := by ring
      _ ≤ p*q := Nat.mul_le_mul hpt.le hqsq
      _ = x := hq.symm
  exact (not_le_of_gt hx3) hbad

lemma window {k : ℕ} (hk : 0 < k) :
    10 ^ Nat.log 10 k ≤ k ∧ k < 10 ^ (Nat.log 10 k + 1) ∧
    (Nat.digits 10 k).length = Nat.log 10 k + 1 := by
  refine ⟨Nat.pow_log_le_self 10 hk.ne', ?_, Nat.length_digits _ _ (by decide) hk.ne'⟩
  rw [← Nat.length_digits _ _ (by decide) hk.ne']
  exact Nat.lt_base_pow_length_digits (by decide)

lemma concat_strict {n i j : ℕ} (hn : 1 < n) (hij : i < j) :
    concat n (n*i+1) < concat n (n*j+1) := by
  have h : n*i+1 < n*j+1 := Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left hij (by omega)) 1
  have hlen : (Nat.digits 10 (n*i+1)).length ≤ (Nat.digits 10 (n*j+1)).length :=
    (Nat.digits_length_le_iff (by decide : 1 < 10) _).mpr (h.trans (Nat.lt_base_pow_length_digits (by decide)))
  exact Nat.add_lt_add_of_le_of_lt
    (Nat.mul_le_mul_left n (Nat.pow_le_pow_right (by decide) hlen)) h

/-- The difference of the two weights is log(p/t) times log(q/t). -/
lemma product_cost {p q t x : ℕ} (ht : 1 < t) (hp : p.Prime) (hq : q.Prime)
    (hlt : t < p) (hpq : p ≤ q) (he : p*q = x) :
    Real.log (t : ℝ) * (Real.log (x : ℝ) - Real.log (t : ℝ)) ≤
      vonMangoldt p * vonMangoldt q := by
  have htp : 0 < (t : ℝ) := by positivity
  have hpp : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hqp : 0 < (q : ℝ) := by exact_mod_cast hq.pos
  have ha : Real.log (t : ℝ) ≤ Real.log (p : ℝ) :=
    Real.log_le_log htp (by exact_mod_cast hlt.le)
  have hb : Real.log (t : ℝ) ≤ Real.log (q : ℝ) :=
    Real.log_le_log htp (by exact_mod_cast hlt.le.trans hpq)
  rw [← he, Nat.cast_mul, Real.log_mul hpp.ne' hqp.ne',
    vonMangoldt_apply_prime hp, vonMangoldt_apply_prime hq]
  nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]

lemma in_box {n j p q : ℕ} (hn : 1 < n) (hj : j < n)
    (ht : 3*n < p) (hpq : p ≤ q) (he : p*q = concat n (n*j+1)) :
    (p,q) ∈ ((Ioc (3*n) (Nat.sqrt (11*n^3))) ×ˢ (Ioo (3*n) (4*n^2))).filter
      (fun x : ℕ × ℕ => x.1 ≤ x.2 ∧ x.1*x.2 % n = 1 ∧
        ∃ a ∈ range (Nat.log 10 (n^2) + 1),
          n * 10^(a+1) + 10^a ≤ x.1*x.2 ∧
          x.1*x.2 < n * 10^(a+1) + min (10^(a+1)) (n^2)) := by
  have he' : p*q < 11*n^3 := he ▸ cap hn hj
  have hp : p ≤ Nat.sqrt (11*n^3) :=
    Nat.le_sqrt.mpr ((Nat.mul_le_mul_left p hpq).trans he'.le)
  have hq : q < 4*n^2 := by
    by_contra! h
    have hs := Nat.mul_le_mul ht.le h
    nlinarith
  apply mem_filter.mpr
  refine ⟨mem_product.mpr ⟨mem_Ioc.mpr ⟨ht, hp⟩, mem_Ioo.mpr ⟨ht.trans_le hpq, hq⟩⟩,
    hpq, ?_, ?_⟩
  · change p*q % n = 1
    rw [he, line_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hn]
  · have hb := (suffix_spec hn hj).2.2
    obtain ⟨hl,hu,hd⟩ := window (by omega : 0 < n*j+1)
    refine ⟨Nat.log 10 (n*j+1), mem_range.mpr (Nat.lt_succ_of_le
      (Nat.log_mono_right hb.le)), ?_⟩
    change _ ≤ p*q ∧ p*q < _
    rw [he, concat, hd]
    exact ⟨Nat.add_le_add_left hl _, Nat.add_lt_add_left (lt_min hu hb) _⟩

lemma composite_witness {n j : ℕ} (hn : 1 < n)
    (hj : j ∈ (range n).filter (fun j => (concat n (n*j+1)).Coprime (3*n).factorial))
    (hne : ¬ (concat n (n*j+1)).Prime) :
    ∃ x ∈ ((Ioc (3*n) (Nat.sqrt (11*n^3))) ×ˢ (Ioo (3*n) (4*n^2))).filter
      (fun x : ℕ × ℕ => x.1 ≤ x.2 ∧ x.1*x.2 % n = 1 ∧
        ∃ a ∈ range (Nat.log 10 (n^2) + 1),
          n * 10^(a+1) + 10^a ≤ x.1*x.2 ∧
          x.1*x.2 < n * 10^(a+1) + min (10^(a+1)) (n^2)),
      x.1*x.2 = concat n (n*j+1) ∧
      Real.log ((3*n : ℕ) : ℝ) *
          (Real.log (concat n (n*j+1) : ℝ) - Real.log ((3*n : ℕ) : ℝ)) ≤
        vonMangoldt x.1 * vonMangoldt x.2 := by
  obtain ⟨hh,hc⟩ := mem_filter.mp hj
  have hj' := mem_range.mp hh
  have hx : 1 < concat n (n*j+1) := by
    rw [line_eq]
    have : 0 < n * (10 ^ (Nat.digits 10 (n*j+1)).length + j) := by positivity
    omega
  have h3 : concat n (n*j+1) < (3*n)^3 := by
    apply (cap hn hj').trans_le
    rw [mul_pow]
    exact Nat.mul_le_mul_right _ (by decide : 11 ≤ 3^3)
  have ht : 1 < 3*n := by omega
  obtain ⟨p,q,hp,hq,hlt,hle,he⟩ := large_product ht hx hc h3 hne
  exact ⟨(p,q), in_box hn hj' hlt hle he, he, product_cost ht hp hq hlt hle he⟩

/-- An injective label on the source prevents two terms charging the same pair. -/
lemma weighted_image {ι κ : Type} [DecidableEq κ] {s : Finset ι} {t : Finset κ}
    {a : ι → ℝ} {b : κ → ℝ} {u : ι → ℕ} {v : κ → ℕ}
    (hb : ∀ x, 0 ≤ b x) (hu : Function.Injective u)
    (h : ∀ j ∈ s, ∃ x ∈ t, v x = u j ∧ a j ≤ b x) :
    ∑ j ∈ s, a j ≤ ∑ x ∈ t, b x := by
  classical
  by_cases ht : t.Nonempty
  · obtain ⟨y,hy⟩ := ht
    have hp : ∀ j, ∃ x, j ∈ s → x ∈ t ∧ v x = u j ∧ a j ≤ b x := by
      intro j
      by_cases hj : j ∈ s
      · obtain ⟨x,hx,he,hle⟩ := h j hj
        exact ⟨x, fun _ => ⟨hx,he,hle⟩⟩
      · exact ⟨y, fun hh => (hj hh).elim⟩
    choose f hf using hp
    have hi : Set.InjOn f s := by
      intro i hi j hj he
      apply hu
      exact (hf i hi).2.1.symm.trans ((congrArg v he).trans (hf j hj).2.1)
    have hs : s.image f ⊆ t := by
      intro x hx
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
      exact (hf j hj).1
    calc
      ∑ j ∈ s, a j ≤ ∑ j ∈ s, b (f j) := sum_le_sum fun j hj => (hf j hj).2.2
      _ = ∑ x ∈ s.image f, b x := (sum_image hi).symm
      _ ≤ ∑ x ∈ t, b x := sum_le_sum_of_subset_of_nonneg hs (fun x _ _ => hb x)
  · have hs : s = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro j hj
      obtain ⟨x,hx,_⟩ := h j hj
      exact ht ⟨x,hx⟩
    rw [hs, sum_empty]
    exact sum_nonneg fun x _ => hb x

lemma one_suffix {n : ℕ} (hn : 1 < n) (hp : (10*n+1).Prime) :
    ∃ k : ℕ, 1 ≤ k ∧ k % n = 1 ∧ k < n^2 ∧ (concat n k).Prime := by
  refine ⟨1, le_rfl, Nat.mod_eq_of_lt hn, ?_, ?_⟩
  · nlinarith
  · have hd : (Nat.digits 10 1).length = 1 := by decide
    rw [concat, hd, pow_one, Nat.mul_comm]
    exact hp

/-- The first candidate alone covers arbitrarily large multiples of any positive integer. -/
lemma cofinal_multiples (m b : ℕ) (hm : 0 < m) :
    ∃ n > b, m ∣ n ∧ 1 < n ∧ ∃ k : ℕ, 1 ≤ k ∧ k % n = 1 ∧ k < n^2 ∧ (concat n k).Prime := by
  obtain ⟨p,hp,hl,he⟩ := Nat.exists_prime_gt_modEq_one (10*(b+2)+1)
    (by positivity : 10*m ≠ 0)
  obtain ⟨t,ht⟩ := (Nat.modEq_iff_dvd' hp.one_lt.le).mp he.symm
  rw [Nat.mul_assoc] at ht
  have hn : 1 < m*t := by omega
  refine ⟨m*t, by omega, dvd_mul_right _ _, hn, one_suffix hn ?_⟩
  rwa [show 10*(m*t)+1 = p by omega]

lemma large_case (hl : H1) (hu : H2) (n : ℕ) (hn' : 400 ≤ n) :
    ∃ k : ℕ, 1 ≤ k ∧ k % n = 1 ∧ k < n ^ 2 ∧ (concat n k).Prime := by
  have hn : 1 < n := by omega
  by_cases h₀ : (10*n+1).Prime
  · exact one_suffix hn h₀
  by_contra h
  have hcomp : ∀ j < n, ¬ (concat n (n*j+1)).Prime := by
    intro j hj hp
    obtain ⟨h1,h2,h3⟩ := suffix_spec hn hj
    exact h ⟨_,h1,h2,h3,hp⟩
  have hu' : Function.Injective (fun j => concat n (n*j+1)) :=
    (show StrictMono (fun j => concat n (n*j+1)) from fun _ _ hlt =>
      concat_strict hn hlt).injective
  apply (not_le_of_gt (hu n hn' h₀))
  apply le_trans (hl n hn' h₀)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply weighted_image (u := fun j => concat n (n*j+1)) (v := fun x => x.1*x.2)
    (fun _ => mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg) hu'
  intro j hj
  exact composite_witness hn hj (hcomp j (mem_range.mp (mem_filter.mp hj).1))

lemma cert_prime {x t : ℕ} (h : 1 < x) (hb : x < (t+1)^2) (hc : x.gcd t.factorial = 1) : x.Prime := by
  by_contra hn
  have hsq := Nat.minFac_sq_le_self (by omega : 0 < x) hn
  have hle : x.minFac ≤ t := by
    by_contra! ht
    exact not_le_of_gt hb ((Nat.pow_le_pow_left ht 2).trans hsq)
  have hd := Nat.dvd_gcd (Nat.minFac_dvd x) (Nat.dvd_factorial (Nat.minFac_pos x) hle)
  rw [hc] at hd
  exact (Nat.minFac_prime (by omega : x ≠ 1)).not_dvd_one hd

lemma suffix_length {k a : ℕ} (hl : 10^a ≤ k) (hu : k < 10^(a+1)) :
    (Nat.digits 10 k).length = a+1 := by
  have h₁ := (Nat.digits_length_le_iff (by decide : 1 < 10) k).mpr hu
  have h₂ : ¬ (Nat.digits 10 k).length ≤ a := fun h =>
    (not_lt_of_ge hl) ((Nat.digits_length_le_iff (by decide : 1 < 10) k).mp h)
  omega

-- The finite witness table method also occurs in tc_sound.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/94dbcbacaaec04dbd7e7168f56f3f4f404b4b233/proofs/oeis-a090920.R1.H1.lean#L272-L279 (via LTS Wiki)
-- Here the independently computed entries are multipliers j starting at n = 2.
-- A factorial gcd certifies primality, with the cutoff checked in each row.
lemma initial (n : ℕ) (hn : 2 ≤ n) (hb : n < 400) :
    ∃ k : ℕ, 1 ≤ k ∧ k % n = 1 ∧ k < n ^ 2 ∧ (concat n k).Prime := by
  let js : List ℕ := [1, 0, 0, 4, 0, 0, 1, 2, 0, 2, 1, 0, 2, 0, 6, 8, 0, 0, 4, 0,
    3, 2, 0, 0, 7, 0, 0, 20, 2, 0, 8, 0, 2, 2, 1, 6, 2, 4, 0, 10,
    0, 0, 5, 2, 0, 4, 4, 0, 1, 6, 0, 16, 0, 6, 1, 0, 24, 2, 0, 26,
    1, 0, 0, 8, 0, 8, 1, 0, 0, 2, 8, 12, 2, 0, 0, 8, 1, 2, 1, 0,
    0, 14, 5, 26, 8, 6, 0, 10, 1, 0, 1, 2, 0, 2, 1, 0, 5, 0, 5, 2,
    0, 0, 4, 0, 0, 8, 1, 0, 2, 6, 3, 2, 2, 0, 8, 0, 0, 8, 0, 6,
    4, 0, 2, 22, 1, 6, 2, 0, 0, 10, 0, 12, 2, 2, 0, 26, 0, 8, 2, 2,
    3, 2, 2, 0, 8, 0, 0, 10, 1, 0, 8, 0, 20, 4, 1, 0, 4, 2, 0, 2,
    0, 2, 5, 2, 11, 8, 4, 2, 2, 22, 0, 2, 0, 18, 2, 28, 14, 4, 0, 0,
    10, 0, 2, 2, 0, 0, 1, 4, 0, 8, 1, 0, 10, 0, 15, 8, 2, 2, 1, 0,
    15, 20, 3, 8, 2, 20, 0, 4, 2, 0, 11, 0, 0, 22, 0, 8, 2, 12, 8, 16,
    0, 12, 2, 0, 2, 8, 0, 2, 5, 0, 6, 40, 0, 0, 13, 0, 0, 4, 9, 0,
    1, 2, 0, 4, 1, 26, 10, 2, 2, 10, 0, 0, 23, 0, 18, 8, 9, 0, 4, 2,
    0, 4, 2, 24, 5, 0, 2, 2, 1, 0, 40, 0, 0, 4, 1, 24, 1, 0, 0, 2,
    3, 20, 7, 0, 0, 26, 2, 18, 4, 26, 6, 10, 17, 2, 7, 0, 17, 8, 0, 0,
    19, 24, 0, 2, 0, 8, 1, 12, 3, 8, 0, 6, 10, 2, 2, 14, 0, 0, 22, 12,
    0, 2, 18, 0, 5, 0, 15, 4, 0, 2, 16, 0, 8, 10, 0, 0, 1, 0, 12, 8,
    1, 2, 4, 10, 0, 4, 5, 0, 1, 0, 8, 4, 0, 8, 8, 0, 0, 2, 11, 2,
    1, 0, 18, 10, 2, 0, 1, 0, 0, 56, 3, 26, 4, 10, 0, 20, 1, 24, 25, 10,
    0, 2, 3, 0, 10, 10, 0, 10, 1, 0, 14, 0, 3, 8, 5, 30, 10, 8]
  let test := fun i : ℕ =>
    let j := js.getD (i-2) 0
    let k := i*j+1
    let a : ℕ := if k < 10 then 0 else if k < 100 then 1 else if k < 1000 then 2
      else if k < 10000 then 3 else 4
    let x := i * 10^(a+1) + k
    let t : ℕ := if x < 100 then 10 else if x < 10000 then 100 else if x < 1000000 then 1000 else 6400
    decide (j < i ∧ 10^a ≤ k ∧ k < 10^(a+1) ∧ 1 < x ∧ x < (t+1)^2 ∧ x.gcd t.factorial = 1)
  have h : (List.range' 2 398).all test = true := by
    unfold test js
    decide +kernel
  have hmem : n ∈ List.range' 2 398 :=
    List.mem_range'.mpr ⟨n - 2, by omega, by omega⟩
  have h' := List.all_eq_true.mp h n hmem
  obtain ⟨hj,hl,hu,hx,hb',hg⟩ := of_decide_eq_true h'
  obtain ⟨h1,h2,h3⟩ := suffix_spec (by omega : 1 < n) hj
  refine ⟨_, h1,h2,h3,?_⟩
  rw [concat, suffix_length hl hu]
  exact cert_prime hx hb' hg

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a090920.main := by
  intro hl hu n hn
  by_cases hb : n < 400
  · exact initial n hn hb
  · exact large_case hl hu n (by omega)

end OMA.R_oeis_a090920_R2
