import OMAStatements.S_oeis_a228574

-- Reduction oeis-a228574.R2 of A228574: Determinant of the 2*n X 2*n matrix with (i,j)-entry equal to 1 or 0 according as i + j is a prime congruent to 1 mod 4 or not.
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a228574_R2

/-!
A rectangular prefix test for A228574.

Write c(k) = [4k+5 prime] and D(n) for the leading n by n Hankel determinant.
The lemmas through arbitrarily_large_even are unconditional. A run of n
composites followed by a prime breaks any proposed infinite recurrence of
order n. At its first nonzero residual, the shifted recurrence eliminates
the tail of a kernel vector. This gives arbitrarily large regular orders
over every integral domain but permits gaps between them.

To control the gaps, consider the n by n+1 prefix B. Only c(0),...,c(2n-1)
occur in the two questions below. When D(n) is nonzero, the integer
relations among the columns of B have a least positive last coordinate d.
A singular symmetric completion forces d to divide every maximal minor.
Thus it suffices to bound the common divisors from above and d from below.
Both questions are conditional only on the smaller block being regular.
They do not involve the next primality bit c(2n).

The common divisor bound can be witnessed by any selection of minors with
small gcd. For the second bound one can exhibit a linear combination of the
rows congruent to the last coordinate vector modulo a number above n^2.
-/

open Finset Matrix
open scoped Kronecker

/-- Bound the common divisors of the maximal minors of the n by n+1 prefix. -/
def H1 : Prop := ∀ n : ℕ, 15 ≤ n →
    (Matrix.of fun i j : Fin n =>
      if Nat.Prime (4 * (i.val + j.val) + 5) then (1 : ℤ) else 0).det ≠ 0 →
    ∀ d : ℕ, (∀ j : Fin (n+1), (d : ℤ) ∣
      (Matrix.of fun i k : Fin n =>
        if Nat.Prime (4*((j.succAbove i).val+k.val)+5) then (1:ℤ) else 0).det) →
    d ≤ n^2

/-- Rule out a positive terminal coefficient up to n squared in the first n shifts. -/
def H2 : Prop := ∀ n : ℕ, 16 ≤ n →
    (Matrix.of fun i j : Fin n =>
      if Nat.Prime (4 * (i.val + j.val) + 5) then (1 : ℤ) else 0).det ≠ 0 →
    ∀ v : Fin (n+1) → ℤ, 0 < v (Fin.last n) →
      (∀ i : Fin n, ∑ j : Fin (n+1),
        (if Nat.Prime (4*(i.val+j.val)+5) then (1:ℤ) else 0) * v j = 0) →
      (n:ℤ)^2 < v (Fin.last n)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/edcc7e11d2410e3aaa8741cdb875fb79d1823ea4/proofs/oeis-a228574.R1.H1.lean#L11-L23 (via LTS Wiki)
lemma det_zero_of_rows {N : ℕ} (M : Matrix (Fin N) (Fin N) ℤ) (I J : Finset (Fin N))
    (hsupp : ∀ i ∈ I, ∀ k, k ∉ J → M i k = 0) (hcard : J.card < I.card) : M.det = 0 := by
  classical
  rw [Matrix.det_apply]
  apply sum_eq_zero
  intro σ _
  obtain ⟨i, hi, hj⟩ : ∃ i ∈ I, σ.symm i ∉ J := by
    by_contra! h
    exact hcard.not_ge (card_le_card_of_injOn σ.symm h σ.symm.injective.injOn)
  have hzero : (∏ j : Fin N, M (σ j) j) = 0 :=
    prod_eq_zero (mem_univ (σ.symm i))
      (by simpa only [Equiv.apply_symm_apply] using hsupp i hi (σ.symm i) hj)
  rw [hzero, smul_zero]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/edcc7e11d2410e3aaa8741cdb875fb79d1823ea4/proofs/oeis-a228574.R1.H1.lean#L25-L63 (via LTS Wiki)
lemma main_det (n : ℕ) (hn : 0 < n) :
    (Matrix.of (fun i j : Fin (2 * (2 * n - 1)) =>
      if (i.val + 1 + (j.val + 1)).Prime ∧ (i.val + 1 + (j.val + 1)) % 4 = 1
        then (1 : ℤ) else 0)).det = 0 := by
  classical
  set M := (Matrix.of (fun i j : Fin (2 * (2 * n - 1)) =>
      if (i.val + 1 + (j.val + 1)).Prime ∧ (i.val + 1 + (j.val + 1)) % 4 = 1
        then (1 : ℤ) else 0)) with hM
  set I : Finset (Fin (2 * (2 * n - 1))) := univ.filter (fun i => i.val % 4 = 0) with hI
  set J : Finset (Fin (2 * (2 * n - 1))) := univ.filter (fun j => j.val % 4 = 3) with hJ
  have hsupp : ∀ i ∈ I, ∀ k, k ∉ J → M i k = 0 := by
    intro i hi k hk
    simp only [hI, hJ, mem_filter, mem_univ, true_and] at hi hk
    simp only [hM, Matrix.of_apply]
    split_ifs with h
    · exfalso
      exact hk (by omega)
    · simp
  have hcard : J.card < I.card := by
    let i0 : Fin (2 * (2 * n - 1)) := ⟨4 * (n - 1), by omega⟩
    have hi0 : i0 ∈ I := by
      simp only [hI, mem_filter, mem_univ, true_and, i0]
      omega
    have hle : J.card ≤ (I.erase i0).card := by
      apply card_le_card_of_injOn (fun k : Fin (2 * (2 * n - 1)) =>
        (⟨k.val - 3, by omega⟩ : Fin (2 * (2 * n - 1))))
      · intro k hk
        simp only [hJ, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hk
        simp only [hI, coe_erase, coe_filter, mem_univ, true_and,
          Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff, i0, Fin.ext_iff]
        omega
      · intro k hk k' hk' h
        simp only [hJ, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hk hk'
        simp only [Fin.ext_iff] at h ⊢
        omega
    have := card_erase_of_mem hi0
    have : 0 < I.card := card_pos.mpr ⟨i0, hi0⟩
    omega
  exact det_zero_of_rows M I J hsupp hcard

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/edcc7e11d2410e3aaa8741cdb875fb79d1823ea4/reductions/oeis-a228574.R1.H2.R1.lean#L24-L52 (via LTS Wiki)
lemma four_blocks (n : ℕ) :
    OMA.S_oeis_a228574.a (2*n) =
      (Matrix.of fun i j : Fin n =>
        if Nat.Prime (4 * (i.val + j.val) + 5) then (1:ℤ) else 0).det ^ 4 := by
  let e : Fin n × Fin 4 ≃ Fin (2*(2*n)) :=
    finProdFinEquiv.trans (finCongr (by omega))
  let H := Matrix.of fun i j : Fin n =>
    if Nat.Prime (4 * (i.val + j.val) + 5) then (1:ℤ) else 0
  let J := Matrix.of fun r s : Fin 4 => if r.val+s.val = 3 then (1:ℤ) else 0
  let M := Matrix.of fun i j : Fin (2*(2*n)) =>
    if (i.val+1+(j.val+1)).Prime ∧ (i.val+1+(j.val+1)) % 4 = 1 then (1:ℤ) else 0
  have blocks : M.submatrix e e = H ⊗ₖ J := by
    ext ⟨i,r⟩ ⟨j,s⟩
    change (if (r.val + 4*i.val + 1 + (s.val+4*j.val+1)).Prime ∧
      (r.val + 4*i.val + 1 + (s.val+4*j.val+1)) % 4 = 1 then (1:ℤ) else 0) =
      (if Nat.Prime (4*(i.val+j.val)+5) then 1 else 0) *
      (if r.val+s.val=3 then 1 else 0)
    by_cases h : r.val+s.val=3
    · have he : r.val+4*i.val+1+(s.val+4*j.val+1) = 4*(i.val+j.val)+5 := by omega
      simp [h,he,show (4*(i.val+j.val)+5) % 4 = 1 by omega]
    · have hr := r.isLt
      have hs := s.isLt
      simp [h,show (r.val+4*i.val+1+(s.val+4*j.val+1)) % 4 ≠ 1 by omega]
  have detJ : J.det = 1 := by
    norm_num [J, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix]
    decide
  change M.det = H.det ^ 4
  rw [← Matrix.det_submatrix_equiv_self e M,blocks,det_kronecker,detJ]
  simp

lemma adj_last {R : Type*} [CommRing R] {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) R) :
    A.adjugate (Fin.last n) (Fin.last n) =
      (A.submatrix Fin.castSucc Fin.castSucc).det := by
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix, Fin.succAbove_last, Fin.val_last,
    ← two_mul, pow_mul]
  norm_num

/-- Every factor 4i+5 under consideration divides the factorial shift. -/
lemma composite_run (n i : ℕ) (hi : i < n) :
    ¬ Nat.Prime (4 * ((4 * n + 5).factorial + i) + 5) := by
  intro hp
  have ht : 4*i+5 ∣ (4*n+5).factorial := Nat.dvd_factorial (by omega) (by omega)
  have hd : 4*i+5 ∣ 4 * ((4*n+5).factorial + i) + 5 := by
    rw [Nat.mul_add, Nat.add_assoc]
    exact dvd_add (dvd_mul_of_dvd_right ht _) dvd_rfl
  have hf := Nat.factorial_pos (4*n+5)
  rcases hp.eq_one_or_self_of_dvd _ hd with he | he <;> omega

/-- At the first subsequent prime, only the last summand is nonzero. -/
lemma gap_exists {R : Type*} [CommRing R] [Nontrivial R] (n : ℕ) (u : Fin (n+1) → R) (hu : u (Fin.last n) ≠ 0) :
    ∃ t : ℕ, (∑ i : Fin (n+1), (if Nat.Prime (4*(t+i.val)+5) then (1:R) else 0) * u i) ≠ 0 := by
  let L := (4*n+5).factorial
  have hex : ∃ k, Nat.Prime (4*(L+k)+5) := by
    obtain ⟨p,hp,hpL,hp4⟩ := Nat.exists_prime_gt_modEq_one (4*L+5) (by decide : 4 ≠ 0)
    change p % 4 = 1 % 4 at hp4
    refine ⟨(p-5)/4-L, ?_⟩
    rwa [show 4*(L+((p-5)/4-L))+5 = p by omega]
  let k := Nat.find hex
  have hk : Nat.Prime (4*(L+k)+5) := Nat.find_spec hex
  have hn : n ≤ k := by
    by_contra! h
    exact composite_run n k h hk
  refine ⟨L + (k-n), ?_⟩
  rw [Fin.sum_univ_castSucc, Fin.val_last, show L + (k-n) + n = L+k by omega,
    if_pos hk, one_mul, Finset.sum_eq_zero, zero_add]
  · exact hu
  · intro i _
    have h : ¬Nat.Prime (4*(L+(k-n)+i.castSucc.val)+5) := by
      rw [Nat.add_assoc]
      exact Nat.find_min hex (m := k-n+i.val) (by change k-n+i.val < k; omega)
    rw [if_neg h, zero_mul]

/-- At the first nonvanishing residual, shifted copies of the relation kill
the tail of any kernel vector. The initial block then kills its prefix. -/
lemma larger_regular {R : Type*} [CommRing R] [IsDomain R] (c : ℕ → R) (n m : ℕ) (hn : n ≤ m)
    (hd : (Matrix.of fun i j : Fin n => c (i.val + j.val)).det ≠ 0)
    (u : Fin (n+1) → R) (f : ℕ → R)
    (hf : ∀ t, f t = ∑ i : Fin (n+1), c (t + i.val) * u i)
    (hz : ∀ t < m, f t = 0) (hm : f m ≠ 0) :
    (Matrix.of fun i j : Fin (m+1) => c (i.val + j.val)).det ≠ 0 := by
  intro he
  obtain ⟨v,hv,hk⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr he
  have hrow (t : ℕ) (ht : t ≤ m) : ∑ j : Fin (m+1), c (t + j.val) * v j = 0 := by
    exact congrFun hk ⟨t,by omega⟩
  have hrel (t : ℕ) (ht : t+n ≤ m) : ∑ j : Fin (m+1), f (t + j.val) * v j = 0 := by
    simp only [hf, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro i _
    have hy := congrArg (fun z => z * u i) (hrow (t + i.val) (by omega))
    simp only [Finset.sum_mul, zero_mul] at hy
    refine Eq.trans (Finset.sum_congr rfl ?_) hy
    intro j _
    rw [show t + j.val + i.val = t + i.val + j.val by omega]
    ring
  have tail (t : ℕ) (i : Fin (m+1)) (hi : t + i.val = m) (hin : n ≤ i.val) :
      v i = 0 := by
    induction t using Nat.strong_induction_on generalizing i with
    | h t ih =>
      have h := hrel t (by omega)
      rw [Finset.sum_eq_single i, hi] at h
      · exact (mul_eq_zero.mp h).resolve_left hm
      · intro j _ hji
        by_cases hlt : j.val < i.val
        · rw [hz _ (by omega), zero_mul]
        · rw [ih (m - j.val) (by omega) j (by omega) (by omega), mul_zero]
      · simp
  let e : Fin n → Fin (m+1) := fun i => ⟨i.val, by omega⟩
  have hie : Function.Injective e := fun _ _ h => Fin.ext (congrArg (@Fin.val (m+1)) h)
  have ht : (Matrix.of fun i j : Fin n => c (i.val+j.val)) *ᵥ (fun i => v (e i)) = 0 := by
    funext i
    have hh : ∑ j ∈ univ.image e, c (i.val + j.val) * v j = 0 := by
      refine Eq.trans (Finset.sum_subset (Finset.subset_univ _) ?_) (hrow i.val (by omega))
      intro j _ hj
      have hn' : n ≤ j.val := by
        by_contra! hlt
        exact hj (mem_image.mpr ⟨⟨j.val,hlt⟩,mem_univ _,rfl⟩)
      rw [tail (m - j.val) j (by omega) hn', mul_zero]
    rw [Finset.sum_image hie.injOn] at hh
    exact hh
  have hv' := Matrix.eq_zero_of_mulVec_eq_zero hd ht
  apply hv
  funext i
  by_cases hi : i.val < n
  · exact congrFun hv' ⟨i.val,hi⟩
  · exact tail (m - i.val) i (by omega) (by omega)

/-- The last adjugate column annihilates the first n rows. -/
lemma next_regular {R : Type*} [CommRing R] [IsDomain R] (n : ℕ)
    (hd : (Matrix.of fun i j : Fin n =>
      if Nat.Prime (4 * (i.val + j.val) + 5) then (1 : R) else 0).det ≠ 0) :
    ∃ m > n, (Matrix.of fun i j : Fin m =>
      if Nat.Prime (4 * (i.val + j.val) + 5) then (1 : R) else 0).det ≠ 0 := by
  classical
  let c : ℕ → R := fun k => if Nat.Prime (4*k+5) then 1 else 0
  let A := Matrix.of fun i j : Fin (n+1) => c (i.val+j.val)
  let u : Fin (n+1) → R := fun i => A.adjugate i (Fin.last n)
  have hu : u (Fin.last n) ≠ 0 := by
    dsimp only [u]
    rw [adj_last]
    exact hd
  let f : ℕ → R := fun t => ∑ i : Fin (n+1), c (t+i.val) * u i
  have hex : ∃ m, f m ≠ 0 := gap_exists n u hu
  let m := Nat.find hex
  have hm : f m ≠ 0 := Nat.find_spec hex
  have hn : n ≤ m := by
    by_contra! he
    let i : Fin (n+1) := ⟨m, by omega⟩
    have hi : i ≠ Fin.last n := fun h => (ne_of_lt he) (congrArg Fin.val h)
    apply hm
    change (A * A.adjugate) i (Fin.last n) = 0
    rw [Matrix.mul_adjugate, Matrix.smul_apply, Matrix.one_apply_ne hi, smul_zero]
  refine ⟨m+1,by omega,larger_regular c n m hn hd u f (fun _ => rfl) ?_ hm⟩
  intro t ht
  exact not_ne_iff.mp (Nat.find_min hex ht)

/-- Unconditional nonvanishing at unbounded orders, in any integral domain. -/
lemma regular_above (R : Type*) [CommRing R] [IsDomain R] (N : ℕ) :
    ∃ m ≥ N, (Matrix.of fun i j : Fin m =>
      if Nat.Prime (4 * (i.val + j.val) + 5) then (1 : R) else 0).det ≠ 0 := by
  induction N with
  | zero => exact ⟨0, le_rfl, by simp⟩
  | succ N ih =>
    obtain ⟨n,hn,hd⟩ := ih
    obtain ⟨m,hm,h⟩ := next_regular n hd
    exact ⟨m,by omega,h⟩

lemma arbitrarily_large_even (N : ℕ) :
    ∃ n ≥ N, OMA.S_oeis_a228574.a (2*n) ≠ 0 := by
  obtain ⟨n, hn, h⟩ := regular_above ℤ N
  refine ⟨n, hn, ?_⟩
  rw [four_blocks]
  exact pow_ne_zero _ h

lemma adj_column {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) ℤ)
    (h : A.det = 0) (j : Fin (n+1)) :
    A *ᵥ (fun i => A.adjugate i j) = 0 := by
  funext i
  change (A * A.adjugate) i j = 0
  rw [Matrix.mul_adjugate, h, zero_smul]
  rfl

/-- In a singular completion take the least positive last coordinate of a kernel
vector. Euclidean division shows that it divides all last coordinates, in
particular those of the adjugate columns. -/
lemma kernel_scale {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) ℤ)
    (hz : A.det = 0) (hd : (A.submatrix Fin.castSucc Fin.castSucc).det ≠ 0) :
    ∃ d : ℕ, 0 < d ∧ (∀ j : Fin (n+1),
        (d : ℤ) ∣ (A.submatrix j.succAbove Fin.castSucc).det) ∧
        ∃ w : Fin (n+1) → ℤ, A *ᵥ w = 0 ∧ w (Fin.last n) = d := by
  classical
  let l := Fin.last n
  let P (d : ℕ) := 0 < d ∧ ∃ v : Fin (n+1) → ℤ, A *ᵥ v = 0 ∧ v l = d
  have hp : ∃ d, P d := by
    let v := fun i => A.adjugate i l
    have hv : A *ᵥ v = 0 := adj_column A hz l
    have hn : v l ≠ 0 := by
      dsimp only [l,v]
      rwa [adj_last]
    rcases lt_or_gt_of_ne hn with h | h
    · refine ⟨(-v l).toNat, by omega, -v, ?_, ?_⟩
      · rw [Matrix.mulVec_neg, hv, neg_zero]
      · rw [Pi.neg_apply]; omega
    · exact ⟨(v l).toNat, by omega, v, hv, by omega⟩
  let d := Nat.find hp
  obtain ⟨hdp, w, hw, hw'⟩ : P d := Nat.find_spec hp
  have hm (v : Fin (n+1) → ℤ) (hv : A *ᵥ v = 0) : (d : ℤ) ∣ v l := by
    have h₀ := Int.emod_nonneg (v l) (by omega : (d:ℤ) ≠ 0)
    have h₁ := Int.emod_lt_of_pos (v l) (by omega : 0 < (d:ℤ))
    apply Int.dvd_of_emod_eq_zero
    by_contra hne
    apply Nat.find_min hp (m := (v l % (d:ℤ)).toNat) (by change _ < d; omega)
    refine ⟨by omega, v - (v l / (d:ℤ)) • w, ?_, ?_⟩
    · rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hw, hv, smul_zero, sub_zero]
    · rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hw', Int.toNat_of_nonneg h₀,
        Int.emod_def, mul_comm]
  refine ⟨d,hdp,?_,w,hw,hw'⟩
  intro j
  have h := hm _ (adj_column A hz j)
  dsimp only [l] at h
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix, Fin.succAbove_last] at h
  have hh := dvd_mul_of_dvd_left h ((-1:ℤ)^(j.val+(Fin.last n).val))
  rw [mul_right_comm, ← pow_two, ← pow_mul, mul_comm _ 2, pow_mul] at hh
  simpa using hh

/-- A modular combination of rows detects every small positive last coordinate. -/
lemma witness_test (n : ℕ) (d : ℤ) (w : Fin n → ℤ) (hd : (n:ℤ)^2 < d)
    (hw : ∀ j : Fin (n+1), d ∣ (∑ i : Fin n, w i *
        (if Nat.Prime (4*(i.val+j.val)+5) then (1:ℤ) else 0)) -
          (if j = Fin.last n then 1 else 0))
    (v : Fin (n+1) → ℤ) (hv : 0 < v (Fin.last n))
    (hz : ∀ i : Fin n, ∑ j : Fin (n+1),
        (if Nat.Prime (4*(i.val+j.val)+5) then (1:ℤ) else 0) * v j = 0) :
    (n:ℤ)^2 < v (Fin.last n) := by
  have h : d ∣ ∑ j : Fin (n+1), ((∑ i : Fin n, w i *
        (if Nat.Prime (4*(i.val+j.val)+5) then (1:ℤ) else 0)) -
          (if j = Fin.last n then 1 else 0)) * v j :=
    Finset.dvd_sum (fun j _ => dvd_mul_of_dvd_left (hw j) _)
  simp only [sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
  rw [Finset.sum_comm] at h
  simp only [mul_assoc, ← Finset.mul_sum, hz, mul_zero, Finset.sum_const_zero,
    zero_sub, dvd_neg] at h
  exact hd.trans_le (Int.le_of_dvd hv h)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 800000 in
lemma witness_15 (v : Fin (15+1) → ℤ) (hv : 0 < v (Fin.last 15))
    (hz : ∀ i : Fin 15, ∑ j : Fin (15+1),
        (if Nat.Prime (4*(i.val+j.val)+5) then (1:ℤ) else 0) * v j = 0) :
    (15:ℤ)^2 < v (Fin.last 15) := by
  refine witness_test 15 535 (fun i => ([206, 434, 12, 70, 321, 231, 247, 503, 492, 507, 124, 43, 305, 425, 301] : List ℤ).getD i.val 0)
      (by decide) ?_ v hv hz
  decide +kernel

lemma regular_succ (h₁ : H1) (h₂ : H2) (n : ℕ) (hn : 15 ≤ n)
    (hd : (Matrix.of fun i j : Fin n =>
      if Nat.Prime (4 * (i.val + j.val) + 5) then (1 : ℤ) else 0).det ≠ 0) :
    (Matrix.of fun i j : Fin (n+1) =>
      if Nat.Prime (4 * (i.val + j.val) + 5) then (1 : ℤ) else 0).det ≠ 0 := by
  intro hz
  obtain ⟨d,hdp,hm,w,hw,hw'⟩ := kernel_scale _ hz hd
  have hle := h₁ n hn hd d hm
  have hp : 0 < w (Fin.last n) := by rw [hw']; exact_mod_cast hdp
  have hr : ∀ i : Fin n, ∑ j : Fin (n+1),
      (if Nat.Prime (4*(i.val+j.val)+5) then (1:ℤ) else 0) * w j = 0 :=
    fun i => congrFun hw i.castSucc
  have hgt : (n:ℤ)^2 < w (Fin.last n) := by
    rcases hn.eq_or_lt with he | he
    · subst n
      exact witness_15 w hp hr
    · exact h₂ n he hd w hp hr
  rw [hw'] at hgt
  exact (not_lt_of_ge hle) (by exact_mod_cast hgt)

/-- Integer certificates for the small blocks give a scaled left inverse. -/
lemma certify (n : ℕ) (d : ℤ) (a : List ℤ) (hd : d ≠ 0)
    (h : ∀ i j : Fin n, (∑ k : Fin n, a.getD (i.val*n + k.val) 0 *
      (if Nat.Prime (4*(k.val+j.val)+5) then (1 : ℤ) else 0)) =
      if i = j then d else 0) :
    (Matrix.of fun i j : Fin n =>
      if Nat.Prime (4 * (i.val + j.val) + 5) then (1 : ℤ) else 0).det ≠ 0 := by
  let M := (Matrix.of fun i j : Fin n =>
      if Nat.Prime (4 * (i.val + j.val) + 5) then (1 : ℤ) else 0)
  let B := Matrix.of fun i k : Fin n => a.getD (i.val*n + k.val) 0
  have hp : B * M = d • (1 : Matrix (Fin n) (Fin n) ℤ) := by
    ext i j
    simpa only [Matrix.mul_apply, B, M, Matrix.of_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.one_apply, mul_ite, mul_one, mul_zero] using h i j
  change M.det ≠ 0
  intro he
  have hx := congrArg Matrix.det hp
  rw [Matrix.det_mul, he, mul_zero, Matrix.det_smul, Matrix.det_one, mul_one] at hx
  exact pow_ne_zero _ hd hx.symm

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
lemma initial10 : (Matrix.of fun i j : Fin 10 =>
      if Nat.Prime (4 * (i.val + j.val) + 5) then (1 : ℤ) else 0).det ≠ 0 := by
  apply certify 10 (9)
    [11, -10, 5, -7, -1, -4, -9, 9, 0, 9,
     -10, 5, -7, -1, -4, 2, 9, 0, 9, 0,
     5, -7, -1, -4, 2, -1, 0, 9, 0, 0,
     -7, -1, -4, 2, -1, 5, 9, 0, 0, 0,
     -1, -4, 2, -1, 5, 2, 0, 0, 0, 0,
     -4, 2, -1, 5, 2, -1, 0, 0, 0, 0,
     -9, 9, 0, 9, 0, 0, 9, -9, 0, -9,
     9, 0, 9, 0, 0, 0, -9, 0, -9, 0,
     0, 9, 0, 0, 0, 0, 0, -9, 0, 0,
     9, 0, 0, 0, 0, 0, -9, 0, 0, 0] (by decide)
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
lemma initial11 : (Matrix.of fun i j : Fin 11 =>
      if Nat.Prime (4 * (i.val + j.val) + 5) then (1 : ℤ) else 0).det ≠ 0 := by
  apply certify 11 (-26)
    [-13, 13, 0, 13, 13, 13, 13, -13, -13, -26, -13,
     13, -1, 8, 9, 3, -7, -15, -11, -15, 0, 11,
     0, 8, 14, 6, 2, 4, -10, -16, -10, 0, -10,
     13, 9, 6, -3, -1, -15, -21, -5, 5, 0, 5,
     13, 3, 2, -1, -9, -5, -7, 7, -7, 0, -7,
     13, -7, 4, -15, -5, 3, -1, 1, -1, 0, -1,
     13, -15, -10, -21, -7, -1, -17, 17, 9, 26, 9,
     -13, -11, -16, -5, 7, 1, 17, 9, 17, 0, -9,
     -13, -15, -10, 5, -7, -1, 9, 17, 9, 0, 9,
     -26, 0, 0, 0, 0, 0, 26, 0, 0, 0, 0,
     -13, 11, -10, 5, -7, -1, 9, -9, 9, 0, 9] (by decide)
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
lemma initial12 : (Matrix.of fun i j : Fin 12 =>
      if Nat.Prime (4 * (i.val + j.val) + 5) then (1 : ℤ) else 0).det ≠ 0 := by
  apply certify 12 (8)
    [-9, -6, 3, 1, 2, 8, 18, 8, 0, -5, -13, -13,
     -6, 0, -2, -2, 0, 4, 8, 4, 4, -2, -6, -2,
     3, -2, -5, -3, -2, -4, -2, 4, 4, 3, 7, 3,
     1, -2, -3, -1, -2, 0, -2, 0, 0, 5, 5, 5,
     2, 0, -2, -2, 0, -4, -8, -4, 4, 6, 10, 6,
     8, 4, -4, 0, -4, -12, -20, -4, 4, 12, 16, 12,
     18, 8, -2, -2, -8, -20, -32, -12, 4, 14, 26, 22,
     8, 4, 4, 0, -4, -4, -12, -4, -4, 4, 8, 4,
     0, 4, 4, 0, 4, 4, 4, -4, -4, -4, -8, -4,
     -5, -2, 3, 5, 6, 12, 14, 4, -4, -13, -17, -13,
     -13, -6, 7, 5, 10, 16, 26, 8, -8, -17, -25, -17,
     -13, -2, 3, 5, 6, 12, 22, 4, -4, -13, -17, -13] (by decide)
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
lemma initial13 : (Matrix.of fun i j : Fin 13 =>
      if Nat.Prime (4 * (i.val + j.val) + 5) then (1 : ℤ) else 0).det ≠ 0 := by
  apply certify 13 (24)
    [-11, -10, 9, -5, -2, 8, 22, 8, 0, 1, -15, -15, 8,
     -10, 4, -6, -10, -4, 4, 8, 4, 12, 2, -6, 6, 4,
     9, -6, -15, -9, -6, -12, -6, 12, 12, 9, 21, 9, 0,
     -5, -10, -9, 1, -2, 8, 10, 8, 0, 7, 3, 3, -4,
     -2, -4, -6, -2, 4, -4, -8, -4, 12, 10, 18, 6, -4,
     8, 4, -12, 8, -4, -20, -28, 4, 12, 20, 24, 12, -8,
     22, 8, -6, 10, -8, -28, -32, -4, 12, 10, 30, 18, -16,
     8, 4, 12, 8, -4, 4, -4, 4, -12, -4, 0, -12, -8,
     0, 12, 12, 0, 12, 12, 12, -12, -12, -12, -24, -12, 0,
     1, 2, 9, 7, 10, 20, 10, -4, -12, -23, -27, -15, 8,
     -15, -6, 21, 3, 18, 24, 30, 0, -24, -27, -39, -15, 12,
     -15, 6, 9, 3, 6, 12, 18, -12, -12, -15, -15, -3, 12,
     8, 4, 0, -4, -4, -8, -16, -8, 0, 8, 12, 12, 4] (by decide)
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
lemma initial14 : (Matrix.of fun i j : Fin 14 =>
      if Nat.Prime (4 * (i.val + j.val) + 5) then (1 : ℤ) else 0).det ≠ 0 := by
  apply certify 14 (84)
    [35, -56, -21, -7, -70, -56, -28, 70, 42, 77, 63, -21, -14, 42,
     -56, 20, -6, -38, 4, 38, 58, 2, 30, -14, -54, 12, 26, -12,
     -21, -6, -15, -39, 24, 18, 54, 12, 12, -21, -9, 9, 30, -30,
     -7, -38, -39, 5, -16, 16, 20, 34, 6, 35, 27, 15, -20, 6,
     -70, 4, 24, -16, 68, 58, 62, -50, 6, -28, -36, -6, 22, -36,
     -56, 38, 18, 16, 58, 26, 22, -34, -6, -14, -48, 6, 20, -48,
     -28, 58, 54, 20, 62, 22, 38, -74, -18, -70, -60, 18, 4, -60,
     70, 2, 12, 34, -50, -34, -74, 38, -18, 28, 66, -24, -52, 24,
     42, 30, 12, 6, 6, -6, -18, -18, -18, 0, -18, -24, -24, 24,
     77, -14, -21, 35, -28, -14, -70, 28, 0, -7, 21, -21, -14, 42,
     63, -54, -9, 27, -36, -48, -60, 66, -18, 21, 45, -3, -24, 66,
     -21, 12, 9, 15, -6, 6, 18, -24, -24, -21, -3, 3, 24, 18,
     -14, 26, 30, -20, 22, 20, 4, -52, -24, -14, -24, 24, 38, -24,
     42, -12, -30, 6, -36, -48, -60, 24, 24, 42, 66, 18, -24, 24] (by decide)
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
lemma initial15 : (Matrix.of fun i j : Fin 15 =>
      if Nat.Prime (4 * (i.val + j.val) + 5) then (1 : ℤ) else 0).det ≠ 0 := by
  apply certify 15 (-2140)
    [793, 502, 41, 685, 428, 388, -984, -466, -994, -809, 67, 459, -340, 70, -532,
     502, -2, 424, 690, 642, -398, -546, -774, -806, -276, 458, -264, -280, -320, 292,
     41, 424, 527, 845, -214, -154, -878, -692, -328, 197, -261, -207, -560, 430, 156,
     685, 690, 845, 25, 0, -720, -1020, -470, -130, -545, -185, -405, 300, 190, -160,
     428, 642, -214, 0, -642, -642, -214, 214, -214, -214, -428, 214, 0, 0, 428,
     388, -398, -154, -720, -642, -22, 486, 54, 106, -354, 192, -106, -80, 520, 328,
     -984, -546, -878, -1020, -214, 486, 742, 558, 382, 622, -156, -382, 600, 380, 536,
     -466, -774, -692, -470, 214, 54, 558, 62, 518, 188, -374, 552, 780, 280, -416,
     -994, -806, -328, -130, -214, 106, 382, 518, 462, 52, 534, 608, 580, -560, -24,
     -809, -276, 197, -545, -214, -354, 622, 188, 52, 967, 609, 483, -120, -290, -364,
     67, 458, -261, -185, -428, 192, -156, -374, 534, 609, 513, 1, -80, -550, -528,
     459, -264, -207, -405, 214, -106, -382, 552, 608, 483, 1, -73, -580, -510, 24,
     -340, -280, -560, 300, 0, -80, 600, 780, 580, -120, -80, -580, -680, 140, 220,
     70, -320, 430, 190, 0, 520, 380, 280, -560, -290, -550, -510, 140, 160, -360,
     -532, 292, 156, -160, 428, 328, 536, -416, -24, -364, -528, 24, 220, -360, 168] (by decide)
  decide +kernel

lemma regular_all (h₁ : H1) (h₂ : H2) (n : ℕ) (hn : 9 < n) :
    (Matrix.of fun i j : Fin n =>
      if Nat.Prime (4 * (i.val + j.val) + 5) then (1 : ℤ) else 0).det ≠ 0 := by
  by_cases h : n < 15
  · interval_cases n
    · exact initial10
    · exact initial11
    · exact initial12
    · exact initial13
    · exact initial14
  · have he : 15 ≤ n := by omega
    clear h hn
    induction n, he using Nat.le_induction with
    | base => exact initial15
    | succ n hn ih => exact regular_succ h₁ h₂ n hn ih

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a228574.main := by
  intro h₁ h₂
  refine ⟨fun n hn => main_det n hn, ?_⟩
  intro n hn
  rw [four_blocks]
  exact pow_ne_zero _ (regular_all h₁ h₂ n hn)

end OMA.R_oeis_a228574_R2
