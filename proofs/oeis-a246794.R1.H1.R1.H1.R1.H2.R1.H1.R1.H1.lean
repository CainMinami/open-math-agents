import OMAReductions.R_oeis_a246794_R1_H1_R1_H1_R1_H2_R1_H1_R1

open OMA.S_oeis_a246794

/- Infinitude argument from the ancestor reduction A246794.R1. -/
private theorem isRecordGap_infinite :
    Set.Infinite {k : ℕ | OMA.S_oeis_a246794.IsRecordGap k} := by
  classical
  apply Set.infinite_of_forall_exists_gt
  intro N
  let M : ℕ := (Finset.range (N + 1)).sup OMA.S_oeis_a246794.gap
  let B : ℕ := (M + 2).factorial
  have hB_ge : 2 ≤ B := by
    have hfact := Nat.factorial_le (by omega : 2 ≤ M + 2)
    simpa using hfact
  have hcomp : ∀ r : ℕ, B + 2 ≤ r → r ≤ B + M + 2 → ¬ r.Prime := by
    intro r hr1 hr2 hprime
    let d : ℕ := r - B
    have hd_pos : 0 < d := by dsimp [d]; omega
    have hd_le : d ≤ M + 2 := by dsimp [d]; omega
    have hd_dvd_B : d ∣ B := Nat.dvd_factorial hd_pos hd_le
    have hd_dvd_r : d ∣ r := by
      have : r = B + d := by dsimp [d]; omega
      rw [this]
      exact dvd_add hd_dvd_B (dvd_refl d)
    rcases hprime.eq_one_or_self_of_dvd d hd_dvd_r with h | h <;> (dsimp [d] at h; omega)
  let c : ℕ := Nat.count Nat.Prime (B + 2)
  have hc_pos : 1 ≤ c := by
    change 1 ≤ Nat.count Nat.Prime (B + 2)
    rw [Nat.count_eq_card_filter_range]
    exact Finset.card_pos.mpr ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.prime_two⟩⟩
  let k : ℕ := c - 1
  have hpk_lt : OMA.S_oeis_a246794.p k < B + 2 := by
    unfold OMA.S_oeis_a246794.p
    by_contra hge
    have hle : B + 2 ≤ Nat.nth Nat.Prime k := Nat.le_of_not_lt hge
    have hcnt_le : Nat.count Nat.Prime (B + 2) ≤ Nat.count Nat.Prime (Nat.nth Nat.Prime k) :=
      Nat.count_monotone Nat.Prime hle
    rw [Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime k] at hcnt_le
    omega
  have hpc_ge : B + 2 ≤ OMA.S_oeis_a246794.p (k + 1) := by
    unfold OMA.S_oeis_a246794.p
    have hk1 : k + 1 = c := by omega
    rw [hk1]
    by_contra hlt
    have hlt' : Nat.nth Nat.Prime c < B + 2 := Nat.lt_of_not_ge hlt
    have hsucc_le : Nat.nth Nat.Prime c + 1 ≤ B + 2 := by omega
    have hcnt_le := Nat.count_monotone Nat.Prime hsucc_le
    rw [Nat.count_succ, if_pos (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime c),
        Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime c] at hcnt_le
    change c + 1 ≤ c at hcnt_le
    omega
  have hpc_gt : B + M + 2 < OMA.S_oeis_a246794.p (k + 1) := by
    by_contra hle
    have hle' : OMA.S_oeis_a246794.p (k + 1) ≤ B + M + 2 := Nat.le_of_not_lt hle
    exact hcomp _ hpc_ge hle' (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (k + 1))
  have hex : ∃ j : ℕ, M < OMA.S_oeis_a246794.gap j := by
    refine ⟨k, ?_⟩
    unfold OMA.S_oeis_a246794.gap
    omega
  let k0 : ℕ := Nat.find hex
  have hk0_gt : M < OMA.S_oeis_a246794.gap k0 := Nat.find_spec hex
  have hk0_rec : OMA.S_oeis_a246794.IsRecordGap k0 := by
    intro i hi
    have hnot : ¬ (M < OMA.S_oeis_a246794.gap i) := Nat.find_min hex hi
    omega
  have hN_lt_k0 : N < k0 := by
    by_contra hle
    have hmem : k0 ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
    have hsup : OMA.S_oeis_a246794.gap k0 ≤ M := Finset.le_sup (f := OMA.S_oeis_a246794.gap) hmem
    omega
  exact ⟨k0, hk0_rec, hN_lt_k0⟩

private lemma p_strict : StrictMono p := Nat.nth_strictMono Nat.infinite_setOfPred_prime

private lemma pp (i : ℕ) : (p i).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i

private lemma gap_even (k : ℕ) (hk : 1 ≤ k) : gap k % 2 = 0 := by
  have hb : k+2 ≤ p k := Nat.add_two_le_nth_prime _
  have ht := p_strict (Nat.lt_succ_self k)
  have h₁ := (pp k).eq_two_or_odd
  have h₂ := (pp (k+1)).eq_two_or_odd
  unfold gap
  omega

private lemma record_size (r : ℕ) : 2*r ≤ gap (Nat.nth IsRecordGap r) := by
  have hs : StrictMono (Nat.nth IsRecordGap) := Nat.nth_strictMono isRecordGap_infinite
  induction r with
  | zero => simp
  | succ r ih =>
    have h := hs (show r < r+1 by omega)
    have hr : IsRecordGap (Nat.nth IsRecordGap (r+1)) :=
      Nat.nth_mem_of_infinite isRecordGap_infinite _
    have hlt := hr _ h
    have he := gap_even _ (show 1 ≤ Nat.nth IsRecordGap (r+1) from Nat.succ_le_of_lt (Nat.zero_le _ |>.trans_lt h))
    by_cases h0 : Nat.nth IsRecordGap r = 0
    · have hzero := hs.id_le r
      omega
    · have he' := gap_even _ (show 1 ≤ Nat.nth IsRecordGap r by omega)
      omega

private lemma p_step (k : ℕ) : p (k+1) ≤ 2 * p k := by
  obtain ⟨q,hq,hl,hh⟩ := Nat.exists_prime_lt_and_le_two_mul (p k) (pp k).ne_zero
  have hid : p (Nat.count Nat.Prime q) = q := Nat.nth_count hq
  have hki := p_strict.lt_iff_lt.mp (show p k < p (Nat.count Nat.Prime q) by rwa [hid])
  exact (p_strict.monotone (show k+1 ≤ Nat.count Nat.Prime q from hki)).trans (hid.le.trans hh)

private lemma p_bound (k : ℕ) : p k ≤ 2^(k+1) := by
  induction k with
  | zero => change p 0 ≤ 2; exact Nat.nth_prime_zero_eq_two.le
  | succ k ih =>
    refine (p_step k).trans ?_
    rw [pow_succ _ (k+1), mul_comm]
    exact Nat.mul_le_mul_right _ ih

private lemma exact_count (i K : ℕ) (hi : 1 ≤ i)
    (hl : p K ^ i < prime i ^ (i+1)) (hu : prime i ^ (i+1) ≤ p (K+1) ^ i) :
    a182134 i = K+1-i := by
  classical
  have hs : ((Finset.range (prime i ^ (i+1) + 1)).filter
      (fun q => prime i < q ∧ q ^ i < prime i ^ (i+1) ∧ q.Prime)) =
        (Finset.Ico i (K+1)).image p := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, Finset.mem_Ico]
    constructor
    · rintro ⟨_,h₁,h₂,hq⟩
      have he : p (Nat.count Nat.Prime q) = q := Nat.nth_count hq
      refine ⟨_, ⟨?_,?_⟩, he⟩
      · rw [← he] at h₁
        have := p_strict.lt_iff_lt.mp (show p (i-1) < _ from h₁)
        omega
      · by_contra! h
        have hm := p_strict.monotone h
        rw [he] at hm
        exact h₂.not_ge (hu.trans (Nat.pow_le_pow_left hm i))
    · rintro ⟨j,⟨hij,hjk⟩,rfl⟩
      have h₂ := (Nat.pow_le_pow_left (p_strict.monotone (show j ≤ K by omega)) i).trans_lt hl
      exact ⟨Nat.lt_succ_of_lt ((Nat.le_self_pow (by omega : i ≠ 0) _).trans_lt h₂),
        p_strict (show i-1 < j by omega), h₂, pp j⟩
  unfold a182134
  rw [hs,Finset.card_image_of_injective _ p_strict.injective, Nat.card_Ico]

private lemma overshoot (x y P T j : ℕ) (hx : 0 < x) (hxy : x < y)
    (hy : y ≤ P) (hg : y-x < T-P)
    (hprev : x^(j+1) ≤ P^j) (hbad : T^(j+1) < y^(j+1+1)) :
    y ≤ (T-y)^2+(T-y) := by
  have hsmall : T*x < P*y := by
    by_contra! h
    apply hbad.not_ge
    apply le_of_mul_le_mul_right _ (pow_pos hx (j+1))
    calc
      _ = (y * x^(j+1)) * y^(j+1) := by rw [pow_succ y (j+1)]; ring
      _ ≤ (P * P^j) * y^(j+1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul hy hprev)
      _ = (P*y)^(j+1) := by rw [mul_pow, pow_succ P]; ring
      _ ≤ (T*x)^(j+1) := Nat.pow_le_pow_left h _
      _ = _ := mul_pow _ _ _
  have h₁ : x*(y-x+1) ≤ x*(T-P) := Nat.mul_le_mul_left x hg
  have h₂ : (P-x)*(y-x) ≤ (T-y)*(T-y) := Nat.mul_le_mul (by omega) (by omega)
  have he₁ : T-P+P = T := by omega
  have he₂ : y-x+x = y := by omega
  have he₃ : P-x+x = P := by omega
  have h₃ : x < (P-x)*(y-x) := by
    nlinarith only [h₁,hsmall,congrArg (fun u => x*u) he₁,
      congrArg (fun u => P*u) he₂,congrArg (fun u => u*(y-x)) he₃]
  rw [sq]
  omega

private lemma crossing_size (P j : ℕ) (hP : 300 ≤ P)
    (hl : P^(j+1) < p j ^ (j+1+1)) : 100 ≤ p j := by
  by_contra! h
  apply hl.not_ge
  calc
    _ = p j ^(j+1) * p j := pow_succ _ _
    _ ≤ p j ^(j+1) * 2^(j+1) := Nat.mul_le_mul_left _ (p_bound j)
    _ = (p j * 2)^(j+1) := (mul_pow _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_left (by omega) _

private lemma crossing (K : ℕ) (hK : IsRecordGap K) (hG : 300 ≤ gap K)
    (hex : ∃ i : ℕ, 1 ≤ i ∧ i < K+1 ∧ p K ^ i < prime i ^ (i+1)) :
    (∃ m : ℕ, 1 ≤ m ∧ m ≤ K+1 - 1 ∧ a182134 (K+1 - m) = m) ∨
    ∃ y d : ℕ, 100 ≤ y ∧ 300 ≤ d ∧ y ≤ d^2+d ∧
      (y+d)^(Nat.primeCounting y) < y^(Nat.primeCounting y+1) := by
  classical
  generalize he : Nat.find hex = i
  have ht := Nat.find_spec hex
  rw [he] at ht
  obtain ⟨hi,hiK,hl⟩ := ht
  by_cases hu : prime i ^ (i+1) ≤ p (K+1) ^ i
  · left
    refine ⟨K+1-i,by omega,by omega,?_⟩
    rw [show K+1-(K+1-i) = i by omega]
    exact exact_count i K hi hl hu
  right
  unfold gap at hG
  have hp : 300 ≤ p K := by have := p_step K; omega
  obtain _ | j := i
  · omega
  change p K^(j+1) < p j^(j+1+1) at hl
  have hsize := crossing_size _ _ hp hl
  have hj : 1 ≤ j := by
    by_contra! h
    have h0 : j = 0 := by omega
    rw [h0, show p 0 = 2 from Nat.nth_prime_zero_eq_two] at hsize
    omega
  have hprev : p (j-1)^(j+1) ≤ p K^j := by
    by_contra! h
    exact Nat.find_min hex (show j < Nat.find hex by omega) ⟨hj,by omega,h⟩
  have hgap := hK (j-1) (by omega)
  unfold gap at hgap
  rw [Nat.sub_add_cancel hj] at hgap
  have hy := p_strict.monotone (show j ≤ K by omega)
  have hbad : p (K+1)^(j+1) < p j^(j+1+1) := lt_of_not_ge hu
  refine ⟨p j,p (K+1)-p j,hsize,by omega,?_,?_⟩
  · exact overshoot _ _ _ _ j (pp (j-1)).pos (p_strict (by omega)) hy hgap hprev hbad
  · have heq : Nat.primeCounting (p j) = j+1 :=
      Nat.count_nth_succ_of_infinite Nat.infinite_setOfPred_prime j
    rw [heq, Nat.add_sub_of_le (by omega : p j ≤ p (K+1))]
    exact hbad

theorem OMA.solution : OMA.R_oeis_a246794_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro n hn hex
  have hr : IsRecordGap (Nat.nth IsRecordGap (n-1)) :=
    Nat.nth_mem_of_infinite isRecordGap_infinite _
  have hs := record_size (n-1)
  exact crossing _ hr (by omega) hex
