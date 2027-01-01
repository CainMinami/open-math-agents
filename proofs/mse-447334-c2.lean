import OMAStatements.S_mse_447334_c2
open Finset OMA.S_mse_447334_c2

private lemma plenty (m : ℕ) (hm : 1000 ≤ m) :
    m ^ 2 ≤ (m ^ 4).primesLE.card := by
  rw [Nat.primesLE_card_eq_primeCounting]
  have h : (1000 : ℝ) ≤ m := by exact_mod_cast hm
  have a : (1 : ℝ) < m := by linarith
  have b : (1 : ℝ) < (m : ℝ)^4 := one_lt_pow₀ a (by decide)
  have c : (m : ℝ)^4 + 1 ≤ (m : ℝ)^5 := by
    rw [pow_succ]
    nlinarith
  have t := Real.log_le_log (by positivity) c
  rw [Real.log_pow] at t
  have u := Real.log_le_sub_one_of_pos (show (0:ℝ) < m by linarith)
  have v := Chebyshev.pi_ge (m^4)
  push_cast at v t
  suffices (m : ℝ)^2 ≤ ↑((m^4).primeCounting) by exact_mod_cast this
  refine le_trans ?_ v
  apply (le_div_iff₀ (Real.log_pos b)).2
  rw [Real.log_pow]
  push_cast
  have l : (0.5:ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have w : (1:ℝ) ≤ (m:ℝ)^2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left l (show (0:ℝ) ≤ (m:ℝ)^4 by positivity),
    mul_le_mul_of_nonneg_left u (sq_nonneg (m:ℝ)),
    mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ (m:ℝ)^3 by positivity),
    mul_le_mul_of_nonneg_right w (show (0:ℝ) ≤ m by positivity)]

private lemma trivialGood (n : ℕ) (hn : 1 ≤ n) : Good n n := by
  intro b hb
  exact ⟨1,b,by decide,by omega,by omega,hn,by omega,le_rfl,Nat.coprime_one_left _⟩

private lemma lower (m : ℕ) (hm : 1000 ≤ m) :
    ∃ n : ℕ, m ≤ n ∧ n ≤ (m ^ 4) ^ (m ^ 2 + 1) ∧ m ≤ d n := by
  let I := Fin m × Fin m
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (α := I) (β := ↥((m^4).primesLE)) (by simpa [I, sq] using plenty m hm)
  let q : I → ℕ := fun i => (f i).val
  have hp (i : I) := (Nat.mem_primesLE.mp (f i).property).2
  have hn : ∀ i ∈ (univ : Finset I), q i ≠ 0 := fun i _ => (hp i).ne_zero
  have hw : Set.Pairwise (↑(univ : Finset I)) (Function.onFun Nat.Coprime q) := by
    intro i _ j _ hij
    exact (Nat.coprime_primes (hp i) (hp j)).2 fun e => hij (f.injective (Subtype.ext e))
  let P := ∏ i : I, q i
  have hP : 0 < P := prod_pos fun i _ => (hp i).pos
  have bound : P ≤ (m^4)^(m^2) := by
    calc
      P ≤ ∏ _i : I, m^4 := prod_le_prod' fun i _ => (Nat.mem_primesLE.mp (f i).property).1
      _ = _ := by simp [I, sq]
  let r (a : I → ℕ) := Nat.chineseRemainderOfFinset a q univ hn hw
  have cong (a : I → ℕ) (k : ℕ) (i : I) :
      a i ≡ (r a).val + P * k [MOD q i] := by
    have z : P * k ≡ 0 [MOD q i] :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (dvd_prod_of_mem q (mem_univ i)) k)
    simpa using ((r a).property i (mem_univ i)).symm.add z.symm
  let x : I → ℕ := fun i => i.1.val
  let y : I → ℕ := fun i => i.2.val
  let n := (r x).val + P*m
  let b := (r y).val + P*n
  have mn : m ≤ n := le_trans (Nat.le_mul_of_pos_left m hP) (Nat.le_add_left _ _)
  have nb : n ≤ b := le_trans (Nat.le_mul_of_pos_left n hP) (Nat.le_add_left _ _)
  refine ⟨n,mn,?_,?_⟩
  · have lt : (r x).val < P := Nat.chineseRemainderOfFinset_lt_prod x q hn hw
    have big : m+1 ≤ m^4 := by
      have : m^2 ≤ m^4 := Nat.pow_le_pow_right (by omega) (by decide)
      nlinarith
    rw [pow_succ]
    exact le_trans (show n ≤ P*(m+1) by unfold n; rw [mul_add,mul_one]; omega)
      (Nat.mul_le_mul bound big)
  · by_contra! hd
    have hg : Good n (d n) :=
      Nat.sInf_mem (s := {e | Good n e}) ⟨n,trivialGood n (by omega)⟩
    obtain ⟨u,v,_,_,hu,hu',hv,hv',hc⟩ := hg b nb
    let i : I := (⟨n-u,by omega⟩,⟨b-v,by omega⟩)
    have du : q i ∣ u := by
      have e : n-u ≡ n [MOD q i] := cong x m i
      simpa [Nat.sub_sub_self hu'] using (Nat.modEq_iff_dvd' (Nat.sub_le n u)).mp e
    have dv : q i ∣ v := by
      have e : b-v ≡ b [MOD q i] := cong y n i
      simpa [Nat.sub_sub_self hv'] using (Nat.modEq_iff_dvd' (Nat.sub_le b v)).mp e
    exact (hp i).not_dvd_one (hc ▸ Nat.dvd_gcd du dv : q i ∣ 1)

private def hits (m n p : ℕ) := (range m).filter fun i => p ∣ n-i

private lemma hitCount {m n p : ℕ} (h : m ≤ n) :
    (hits m n p).card ≤ m / p + 1 := by
  rw [← card_range (m/p+1)]
  apply card_le_card_of_injOn (fun i => i/p)
  · intro i hi
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
      (mem_range.mp (mem_filter.mp hi).1).le))
  · have same (i : ℕ) (hi : i ∈ hits m n p) : i % p = n % p :=
      (Nat.modEq_iff_dvd' (le_trans (mem_range.mp (mem_filter.mp hi).1).le h)).mpr
        (mem_filter.mp hi).2
    intro i hi j hj e
    change i/p = j/p at e
    have a := Nat.mod_add_div i p
    rw [same i hi, e] at a
    have b := Nat.mod_add_div j p
    rw [same j hj] at b
    exact a.symm.trans b

private lemma seriesBound (k : ℕ) :
    (∑ i ∈ range k, 1 / ((i:ℝ)+2)^2) ≤ 3/4 := by
  cases k with
  | zero => norm_num
  | succ k =>
    suffices (∑ i ∈ range (k+1), 1 / ((i:ℝ)+2)^2) ≤ 3/4 - 1/((k:ℝ)+2) by
      exact this.trans (sub_le_self _ (by positivity))
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [sum_range_succ]
      push_cast
      have step : 1 / ((k:ℝ)+1+2)^2 ≤ 1/((k:ℝ)+2) - 1/((k:ℝ)+1+2) := by
        field_simp
        linarith
      linarith

private def small (m n b : ℕ) := (range m).biUnion fun i =>
  hits m n (i+2) ×ˢ hits m b (i+2)

private lemma smallBound {m n b : ℕ} (hm : 1000 ≤ m) (hn : m ≤ n) (hb : m ≤ b) :
    ((small m n b).card : ℝ) ≤ 9/10 * (m:ℝ)^2 := by
  let f (i : ℕ) := 1 / ((i:ℝ)+2)^2
  have cnt : (small m n b).card ≤ ∑ i ∈ range m, (m/(i+2)+1)^2 := by
    refine card_biUnion_le.trans (sum_le_sum fun i _ => ?_)
    rw [card_product, sq]
    exact Nat.mul_le_mul (hitCount hn) (hitCount hb)
  calc
    _ ≤ ((∑ i ∈ range m, (m/(i+2)+1)^2 : ℕ) : ℝ) := by exact_mod_cast cnt
    _ ≤ ∑ i ∈ range m, (11/10 * (m:ℝ)^2 * f i + 11) := by
      rw [Nat.cast_sum]
      apply sum_le_sum
      intro i _
      have div : ((m/(i+2) : ℕ):ℝ) ≤ (m:ℝ)/(i+2) := by
        apply (le_div_iff₀ (by positivity)).2
        exact_mod_cast Nat.div_mul_le_self m (i+2)
      rw [Nat.cast_pow, Nat.cast_add, Nat.cast_one]
      refine le_trans (pow_le_pow_left₀ (by positivity) (add_le_add_left div 1) 2) ?_
      unfold f
      field_simp
      nlinarith [sq_nonneg ((m:ℝ)-10*((i:ℝ)+2))]
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
      have h : (1000:ℝ) ≤ m := by exact_mod_cast hm
      have e : ∑ i ∈ range m, f i ≤ 3/4 := seriesBound m
      nlinarith [mul_le_mul_of_nonneg_left e (sq_nonneg (m:ℝ))]

private def bigPrimes (m a : ℕ) := a.primeFactors.filter fun p => m < p

private def large (m n b : ℕ) := (range m).biUnion fun i =>
  ({i} : Finset ℕ) ×ˢ ((bigPrimes m (n-i)).biUnion fun p => hits m b p)

private lemma largeBound {m n b : ℕ} (hm : 1000 ≤ m) (hn : m ≤ n) (hb : m ≤ b)
    (h : n^10 < m^m) : 10 * (large m n b).card < m*m := by
  have row (i : ℕ) (hi : i ∈ range m) : 10 * (bigPrimes m (n-i)).card < m := by
    have hi' := mem_range.mp hi
    have bound : m ^ (bigPrimes m (n-i)).card ≤ n := by
      calc
        _ = ∏ _p ∈ bigPrimes m (n-i), m := by rw [prod_const]
        _ ≤ ∏ p ∈ bigPrimes m (n-i), p :=
          prod_le_prod' fun p hp => (mem_filter.mp hp).2.le
        _ ≤ ∏ p ∈ (n-i).primeFactors, p := by
          apply prod_le_prod_of_subset_of_one_le' (filter_subset _ _)
          intro p hp _
          exact (Nat.mem_primeFactors.mp hp).1.pos
        _ ≤ n-i := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd _)
        _ ≤ _ := Nat.sub_le _ _
    by_contra! he
    apply h.not_ge
    rw [mul_comm] at he
    exact le_trans (Nat.pow_le_pow_right (by omega) he) (by
      rw [pow_mul]; exact Nat.pow_le_pow_left bound 10)
  have count : (large m n b).card ≤ ∑ i ∈ range m, (bigPrimes m (n-i)).card := by
    refine card_biUnion_le.trans (sum_le_sum fun i _ => ?_)
    rw [card_product, card_singleton, one_mul]
    refine card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _p ∈ bigPrimes m (n-i), 1 := by
        apply sum_le_sum
        intro p hp
        exact (hitCount (p := p) hb).trans (by rw [Nat.div_eq_of_lt (mem_filter.mp hp).2])
      _ = _ := by simp
  refine lt_of_le_of_lt (Nat.mul_le_mul_left 10 count) ?_
  rw [mul_sum]
  calc
    _ < ∑ _i ∈ range m, m := sum_lt_sum_of_nonempty (nonempty_range_iff.mpr (by omega)) row
    _ = _ := by simp

private lemma upper (m : ℕ) (hm : 1000 ≤ m) (n : ℕ) (hn : 1 ≤ n)
    (h : n^10 < m^m) : d n ≤ m := by
  by_cases mn : m ≤ n
  · apply Nat.sInf_le (s := {e | Good n e})
    intro b nb
    have mb := mn.trans nb
    by_contra bad
    have cover : range m ×ˢ range m ⊆ small m n b ∪ large m n b := by
      rintro ⟨i,j⟩ hij
      obtain ⟨hi,hj⟩ := mem_product.mp hij
      have il : i < m := mem_range.mp hi
      have jl : j < m := mem_range.mp hj
      have ng : Nat.gcd (n-i) (b-j) ≠ 1 := fun e =>
        bad ⟨n-i,b-j,by omega,by omega,by omega,by omega,by omega,by omega,e⟩
      obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd ng
      have di := dvd_trans hd (Nat.gcd_dvd_left _ _)
      have dj := dvd_trans hd (Nat.gcd_dvd_right _ _)
      apply mem_union.mpr
      by_cases pm : m < p
      · right
        refine mem_biUnion.mpr ⟨i,hi,mem_product.mpr ⟨mem_singleton_self _,?_⟩⟩
        exact mem_biUnion.mpr ⟨p,mem_filter.mpr
          ⟨Nat.mem_primeFactors.mpr ⟨hp,di,by omega⟩,pm⟩,mem_filter.mpr ⟨hj,dj⟩⟩
      · left
        refine mem_biUnion.mpr ⟨p-2,mem_range.mpr (by omega),?_⟩
        rw [Nat.sub_add_cancel hp.two_le]
        exact mem_product.mpr ⟨mem_filter.mpr ⟨hi,di⟩,mem_filter.mpr ⟨hj,dj⟩⟩
    have c := (card_le_card cover).trans (card_union_le _ _)
    rw [card_product,card_range] at c
    have s : 10 * (small m n b).card ≤ 9 * (m*m) := by
      have t := smallBound hm mn mb
      have r : 10 * ((small m n b).card:ℝ) ≤ 9 * ((m:ℝ)*m) := by linarith
      exact_mod_cast r
    have l := largeBound hm mn mb h
    omega
  · exact le_trans (Nat.sInf_le (s := {e | Good n e}) (trivialGood n hn)) (by omega)

theorem OMA.solution : type_of% @OMA.S_mse_447334_c2.main := by
  intro m hm
  exact ⟨upper m hm, lower m hm⟩
