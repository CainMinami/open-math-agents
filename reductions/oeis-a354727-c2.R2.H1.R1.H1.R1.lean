import OMAReductions.R_oeis_a354727_c2_R2_H1_R1

-- Credit: @al5ar8
/-!
# A354727. Two spatial conditions imply the upper bound on the number of rises

Work with x(i) = a(i+2). H1 concerns the locations of unvisited labels.
H2 concerns gaps in the sets of signed jump magnitudes. Neither stipulates a
rate of growth for x or an ordering for either set of jumps. Both are open.

The unconditional theorem intervals compares labels on every interval
skipped by the greedy rule with the signed jumps that could block them.
It applies simultaneously to every interval outside a single exceptional
set of o(n) rows. The proof uses a prime divisor of the current label with
controlled multiples in two moving intervals of the history.

On a rise from x to y, a thin positive jump interval below y-x produces
an almost filled label interval above x. On a second rise, a thin negative
jump interval below y-x has the same effect by reflection in y. H1 makes
both events rare by a grid count of fresh labels. With the intervals
provided by H2, almost every rise is bounded by its rank up to o(n), and
the first rise of a pair is bounded also by the preceding number of drops.
The sum of distinct rise magnitudes now controls the number of pairs during
an interval of excess rises. Finally a sign count gives the required bound.

The prime counting tools adapt @al5ar8's arguments in #424112, #424215,
#424258 and #424789. The prefix facts in R2 are due to @al5ar8 with credit
there to @YutaViriato and @csjune.
-/

namespace OMA.R_oeis_a354727_c2_R2_H1_R1_H1_R1

open Finset OMA.S_oeis_a354727_c2 OMA.R_oeis_a354727_c2_R2

/-- A macroscopic interval nearly filled by visited labels has few earlier
vacancies. The length and the desired error are measured on the scale n. -/
def H1 : Prop :=
  let v := fun i => a (i+2)
  let V := fun i => (range (i+1)).image v
  ∀ C : ℕ, 0 < C → ∃ L : ℕ, 0 < L ∧ ∃ B : ℕ,
    ∀ n ≥ B, ∀ i ≤ n, ∀ r t : ℕ, n ≤ C*(t-r) →
      L*((t-r) - ((V i).filter (fun z => r < z ∧ z ≤ t)).card) ≤ n →
      C*(Icc 1 r \ V i).card ≤ n

/-- In either set of jump magnitudes, there is a macroscopic interval
with arbitrarily small occupation below the cardinality plus n/C.
The relative length bound is fixed before the occupation tolerance. -/
def H2 : Prop :=
  let v := fun i => a (i+2)
  let P := fun i => ((range i).filter (fun j => v j < v (j+1))).image
    (fun j => v (j+1) - v j)
  let M := fun i => ((range i).filter (fun j => ¬v j < v (j+1))).image
    (fun j => v j - v (j+1))
  ∀ C : ℕ, 0 < C → ∃ R : ℕ, 0 < R ∧
    ∀ L : ℕ, 0 < L → ∃ B : ℕ, ∀ n ≥ B, ∀ i ≤ n, ∀ F : Finset ℕ,
      F = P i ∨ F = M i → ∃ r t : ℕ, t ≤ F.card + n/C ∧
        n ≤ R*(t-r) ∧ L*((F.filter (fun z => r < z ∧ z ≤ t)).card) ≤ n

theorem sum_card_lower (s : Finset ℕ) :
    s.card * s.card ≤ 2 * (∑ v ∈ s, v) + s.card := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases h : s.Nonempty
    · let a := s.max' h
      have ha : a ∈ s := max'_mem s h
      have hs := ih (s.erase a) (erase_ssubset ha)
      have sub : s ⊆ range (a+1) := fun _ ht => mem_range.mpr (Nat.lt_succ_of_le (le_max' s _ ht))
      have bound := card_le_card sub
      rw [card_range] at bound
      rw [← insert_erase ha,card_insert_of_notMem (notMem_erase _ _),
        sum_insert (notMem_erase _ _)]
      have := card_erase_add_one ha
      nlinarith
    · simp [not_nonempty_iff_eq_empty.mp h]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem intervals :
    let v := fun i => (terms i).headD 0
    let V := fun i => (range (i+1)).image v
    let P := fun i => ((range i).filter (fun j => v j < v (j+1))).image
      (fun j => v (j+1) - v j)
    let M := fun i => ((range i).filter (fun j => ¬v j < v (j+1))).image
      (fun j => v j - v (j+1))
    let count := fun (F : Finset ℕ) (r t : ℕ) =>
      (F.filter (fun z => r < z ∧ z ≤ t)).card
    ∀ C : ℕ, 0 < C → ∃ B : ℕ, ∀ n ≥ B, ∃ J : Finset ℕ, C*J.card ≤ n ∧
      ∀ i < n, i ∉ J →
        (∀ r t, t ≤ v i → t ≤ v (i+1) →
          t ≤ r + count (V i) r t + count (M i) (v i-t) (v i-r) + n/C) ∧
        (∀ r t, t ≤ v (i+1) - v i →
          t ≤ r + count (V i) (v i+r) (v i+t) + count (P i) r t + n/C) := by
  classical

  let x (i : ℕ) := (terms i).headD 0
  let asc (i : ℕ) := x i < x (i+1)
  let drop (i : ℕ) := x i - x (i+1)
  let rise (i : ℕ) := x (i+1) - x i

  /- Prime incidences and moments on an interval. -/
  let PrimeSet (F : Finset ℕ) := ∀ p ∈ F, Nat.Prime p
  let mu (F : Finset ℕ) := ∑ p ∈ F, (1 : ℝ)/p
  let freq (A : Finset ℕ) (p : ℕ) := (A.filter fun v => p ∣ v).card
  let wt (F : Finset ℕ) (z : ℕ) : ℝ := ∑ p ∈ F, if p ∣ z then 1 else 0
  let countW (F A : Finset ℕ) := ∑ z ∈ A, wt F z

  have mu_nn (F : Finset ℕ) : 0 ≤ mu F := by
    unfold mu
    positivity

  have wt_nn (F : Finset ℕ) (z : ℕ) : 0 ≤ wt F z :=
    sum_nonneg (fun _ _ => by split <;> norm_num)

  have wt_pos {F : Finset ℕ} {z p : ℕ} (hf : p ∈ F) (hd : p ∣ z) : 1 ≤ wt F z := by
    unfold wt
    rw [sum_boole]
    exact_mod_cast card_pos.mpr ⟨p,mem_filter.mpr ⟨hf,hd⟩⟩

  have countW_nn (F A : Finset ℕ) : 0 ≤ countW F A :=
    sum_nonneg (fun _ _ => wt_nn ..)

  have countW_eq (F A : Finset ℕ) : countW F A = ∑ p ∈ F, (freq A p : ℝ) := by
    unfold countW wt freq
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_boole _ _

  have large_primes (B : ℝ) : ∃ F, PrimeSet F ∧ B < mu F := by
    by_contra! h
    apply Nat.Primes.not_summable_one_div
    apply summable_of_sum_le (c := B)
    · intro p
      change (0 : ℝ) ≤ 1 / (p.val : ℝ)
      positivity
    intro s
    have hh := h (s.image (fun p => p.val)) (by
      intro p hp
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
      exact q.property)
    unfold mu at hh
    have hin : Set.InjOn (fun p : Nat.Primes => p.val) (s : Set Nat.Primes) := by
      intro _ _ _ _ h
      exact Subtype.ext h
    rw [sum_image hin] at hh
    exact hh

  have mult_image (M : ℕ) {p : ℕ} (hp : 0 < p) :
      (Icc 1 M).filter (fun z => p ∣ z) = (Icc 1 (M/p)).image (fun k => p*k) := by
    ext z
    constructor
    · intro hz
      obtain ⟨hz,⟨k,rfl⟩⟩ := mem_filter.mp hz
      obtain ⟨h1,h2⟩ := mem_Icc.mp hz
      refine mem_image.mpr ⟨k,mem_Icc.mpr ⟨?_,(Nat.le_div_iff_mul_le hp).mpr ?_⟩,rfl⟩
      · by_contra! h
        have : k = 0 := by omega
        rw [this,mul_zero] at h1
        omega
      rw [mul_comm]
      exact h2
    · intro hz
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hz
      obtain ⟨h1,h2⟩ := mem_Icc.mp hk
      rw [Nat.le_div_iff_mul_le hp,mul_comm] at h2
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hp h1,h2⟩,dvd_mul_right _ _⟩

  have freq_Icc (M : ℕ) {p : ℕ} (hp : 0 < p) : freq (Icc 1 M) p = M/p := by
    unfold freq
    rw [mult_image M hp,card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_left hp h),
      Nat.card_Icc]
    exact Nat.add_sub_cancel _ _

  have wt_mult {F : Finset ℕ} (hf : PrimeSet F) {p : ℕ} (hp : Nat.Prime p) (z : ℕ) :
      wt F (p*z) ≤ wt F z + 1 := by
    unfold wt
    calc
      _ ≤ ∑ q ∈ F, ((if q ∣ z then (1:ℝ) else 0) + if q = p then 1 else 0) := by
        refine sum_le_sum fun q hq => ?_
        simp only [(hf q hq).dvd_mul,Nat.prime_dvd_prime_iff_eq (hf q hq) hp]
        by_cases he : q = p
        · subst q
          by_cases hd : p ∣ z <;> simp [hd]
        simp [he]
      _ ≤ _ := by
        rw [sum_add_distrib,sum_ite_eq']
        split <;> linarith

  have freq_R (M : ℕ) {p : ℕ} (hp : 0 < p) :
      (freq (Icc 1 M) p : ℝ) ≤ (M:ℝ)*(1/(p:ℝ)) ∧
      (M:ℝ)*(1/(p:ℝ)) ≤ (freq (Icc 1 M) p : ℝ)+1 := by
    rw [freq_Icc M hp,mul_one_div]
    have hp' : (0:ℝ) < p := by exact_mod_cast hp
    constructor
    · apply (le_div_iff₀ hp').mpr
      exact_mod_cast Nat.div_mul_le_self M p
    · apply (div_le_iff₀ hp').mpr
      rw [mul_comm]
      exact_mod_cast (Nat.lt_mul_div_succ M hp).le

  have mean_upper {F : Finset ℕ} (hf : PrimeSet F) (M : ℕ) :
      countW F (Icc 1 M) ≤ M*mu F := by
    unfold mu
    rw [countW_eq,mul_sum]
    exact sum_le_sum (fun _ hp => (freq_R M (hf _ hp).pos).1)

  have mean_lower {F : Finset ℕ} (hf : PrimeSet F) (M : ℕ) :
      M*mu F ≤ countW F (Icc 1 M) + F.card := by
    unfold mu
    rw [countW_eq,mul_sum]
    have hh := sum_le_sum (s := F) fun p hp => (freq_R M (hf p hp).pos).2
    simpa only [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one] using hh

  have weight_split {F : Finset ℕ} (hf : PrimeSet F) (M : ℕ) (g : ℕ → ℝ) :
      (∑ z ∈ Icc 1 M, wt F z * g z) =
      ∑ p ∈ F, ∑ k ∈ Icc 1 (M/p), g (p*k) := by
    simp only [wt,sum_mul,ite_mul,one_mul,zero_mul]
    rw [sum_comm]
    refine sum_congr rfl fun p hp => ?_
    have hp' := (hf p hp).pos
    rw [← sum_filter,mult_image M hp',sum_image]
    exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hp' h

  have second_upper {F : Finset ℕ} (hf : PrimeSet F) (M : ℕ) :
      (∑ z ∈ Icc 1 M, (wt F z)^2) ≤ M*mu F*(mu F+1) := by
    simp only [pow_two]
    rw [weight_split hf]
    calc
      _ ≤ ∑ p ∈ F, (freq (Icc 1 M) p : ℝ) * (mu F+1) := by
        refine sum_le_sum fun p hp => ?_
        rw [freq_Icc M (hf p hp).pos]
        have hx := sum_le_sum (s := Icc 1 (M/p)) fun k _ => wt_mult hf (hf p hp) k
        rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,Nat.card_Icc,Nat.add_sub_cancel] at hx
        have hm := mean_upper hf (M/p)
        unfold countW at hm
        linarith
      _ ≤ _ := by
        rw [← sum_mul,← countW_eq]
        exact mul_le_mul_of_nonneg_right (mean_upper hf M) (by have := mu_nn F; linarith)

  have variance_bound {F : Finset ℕ} (hf : PrimeSet F) (M : ℕ) :
      (∑ z ∈ Icc 1 M, (wt F z - mu F)^2) ≤ M*mu F + 2*mu F*F.card := by
    have hl := mul_le_mul_of_nonneg_left (mean_lower hf M)
      (show 0 ≤ 2*mu F by have := mu_nn F; linarith)
    unfold countW at hl
    simp only [sub_sq, mul_right_comm (2:ℝ) _ (mu F),mul_assoc,
      sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,
      Nat.card_Icc,Nat.add_sub_cancel]
    linarith only [hl,second_upper hf M]

  have shifted_second {F : Finset ℕ} (hf : PrimeSet F) (M : ℕ) :
      (∑ z ∈ Icc 1 M, (wt F z + 1)^2) ≤ M*(mu F*(mu F+1)+2*mu F+1) := by
    simp only [add_sq,mul_one,one_pow,sum_add_distrib,←mul_sum,
      sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
    have h := mean_upper hf M
    unfold countW at h
    linarith only [h,second_upper hf M]

  have third_upper {F : Finset ℕ} (hf : PrimeSet F) (M : ℕ) :
      (∑ z ∈ Icc 1 M, (wt F z)^3) ≤ M*(mu F+1)^3 := by
    simp only [show ∀ z, wt F z ^ 3 = wt F z * (wt F z)^2 from fun z => by ring]
    rw [weight_split hf M (fun k => (wt F k)^2)]
    let B := mu F * (mu F + 1) + 2*mu F + 1
    have hm := mu_nn F
    have hb : 0 ≤ B := by unfold B; positivity
    calc
      _ ≤ ∑ p ∈ F, (freq (Icc 1 M) p : ℝ) * B := by
        refine sum_le_sum fun p hp => ?_
        rw [freq_Icc M (hf p hp).pos]
        apply le_trans _ (shifted_second hf (M/p))
        exact sum_le_sum fun z _ => pow_le_pow_left₀ (wt_nn _ _) (wt_mult hf (hf p hp) z) _
      _ ≤ (M:ℝ)*mu F*B := by
        rw [← sum_mul,← countW_eq]
        exact mul_le_mul_of_nonneg_right (mean_upper hf M) hb
      _ ≤ _ := by
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        unfold B
        linarith

  have rough_count {F : Finset ℕ} (hf : PrimeSet F) (M : ℕ) :
      (((Icc 1 M).filter (fun z => ∃ p ∈ F, p ∣ z)).card : ℝ) ≤ M*mu F := by
    refine le_trans ?_ (mean_upper hf M)
    unfold countW
    rw [card_filter,Nat.cast_sum]
    apply sum_le_sum
    intro i _
    split
    · next h =>
        obtain ⟨p,hp,hd⟩ := h
        simpa only [Nat.cast_one] using wt_pos hp hd
    · rw [Nat.cast_zero]
      exact wt_nn ..

  /- Bound incidences for large elements by geometric slicing. -/
  let beyond (A : Finset ℕ) (t : ℕ) := A.filter (fun z => t < z)
  let scale (n k q : ℕ) := 8*k^6*q^3*n
  let TailControl (A : Finset ℕ) (n k : ℕ) :=
    ∀ q : ℕ, 0 < q → q^3*(beyond A (scale n k q)).card ≤ 144*n

  have slice_arith {k q n m r S : ℝ} (hk : 0 < k) (hq : 0 < q) (hr : 0 < r)
      (hc : q^3*m ≤ 144*n)
      (hs : (k^2*q^2*r)^2*S ≤ m*(k^2*q^2*r)^3 + 8*k^6*(2*q)^3*n*r^3) :
      q*S ≤ 208*k^2*n*r := by
    apply le_of_mul_le_mul_left _ (show 0 < (k^2*q^2*r)^2 by positivity)
    have hb := mul_le_mul_of_nonneg_right hc
      (show 0 ≤ k^6*q^4*r^3 by positivity)
    linarith only [mul_le_mul_of_nonneg_left hs hq.le,hb]

  have slice_weight {F S : Finset ℕ} {n k q : ℕ}
      (hf : PrimeSet F) (hk : 0 < k) (hq : 0 < q)
      (hc : q^3*S.card ≤ 144*n) (hs : S ⊆ Icc 1 (scale n k (2*q))) :
      (q:ℝ)*countW F S ≤ 208*(k:ℝ)^2*n*(mu F+1) := by
    let L := (k:ℝ)^2*(q:ℝ)^2*(mu F+1)
    have hm := mu_nn F
    have hw : L^2 * countW F S ≤ (S.card:ℝ)*L^3 + (scale n k (2*q):ℝ)*(mu F+1)^3 := by
      unfold countW
      rw [mul_sum]
      calc
        _ ≤ ∑ z ∈ S, (L^3+(wt F z)^3) := by
          refine sum_le_sum fun z _ => ?_
          have h := wt_nn F z
          have hL : 0 ≤ L := by unfold L; positivity
          rcases le_total (wt F z) L with h1 | h1
          · have := mul_le_mul_of_nonneg_left h1 (sq_nonneg L)
            linarith only [this,show 0 ≤ (wt F z)^3 by positivity]
          · have := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hL h1 2) h
            linarith only [this,show 0 ≤ L^3 by positivity]
        _ ≤ _ := by
          rw [sum_add_distrib,sum_const,nsmul_eq_mul]
          gcongr
          exact (sum_le_sum_of_subset_of_nonneg hs
            (by intro z _ _; have := wt_nn F z; positivity)).trans (third_upper hf _)
    unfold scale at hw
    push_cast at hw
    exact slice_arith (by exact_mod_cast hk : (0:ℝ)<k)
      (by exact_mod_cast hq : (0:ℝ)<q) (by positivity : 0 < mu F + 1)
      (by exact_mod_cast hc : (q:ℝ)^3 * S.card ≤ 144*n) hw

  have scale_mono (n k : ℕ) : Monotone (scale n k) := by
    intro i j h
    unfold scale
    gcongr

  have capped_sum (A F : Finset ℕ) (c : ℕ) :
      countW F A = countW F (A.filter fun z => z ≤ c) + countW F (beyond A c) := by
    unfold countW beyond
    symm
    simpa only [not_le] using sum_filter_add_sum_filter_not A (fun z => z ≤ c) (wt F)

  have far_weight {F A : Finset ℕ} {k n : ℕ} (hf : PrimeSet F)
      (hk : 0 < k) (hn : 0 < n) (ht : TailControl A n k)
      (q : ℕ) (hq : 0 < q) :
      (q:ℝ) * countW F (beyond A (scale n k q)) ≤ 416*(k:ℝ)^2*n*(mu F+1) := by
    have hq1 : ∃ j : ℕ, ∀ z ∈ A, z ≤ 2^j*q := by
      refine ⟨A.sup id,fun z hz => ?_⟩
      have hu : z ≤ A.sup id := le_sup (f := id) hz
      have hv := Nat.lt_two_pow_self (n := A.sup id)
      exact (hu.trans hv.le).trans (Nat.le_mul_of_pos_right _ hq)
    obtain ⟨j,hj⟩ := hq1
    induction j generalizing q with
    | zero =>
      have hs : q ≤ scale n k q := by
        have h1 : 1 ≤ k^6 := Nat.pow_pos hk
        have h2 : q ≤ q^3 := Nat.le_self_pow (by decide) q
        exact h2.trans ((Nat.le_mul_of_pos_left _ (show 0 < 8*k^6 by omega)).trans
          (Nat.le_mul_of_pos_right _ hn))
      have he : beyond A (scale n k q) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro z hz
        obtain ⟨hz,h⟩ := mem_filter.mp hz
        have := hj z hz
        simp only [pow_zero,one_mul] at this
        omega
      have := mu_nn F
      unfold countW
      rw [he,sum_empty,mul_zero]
      positivity
    | succ j ih =>
      have hq2 : 0 < 2*q := by omega
      have hb := ih (2*q) hq2 (by intro z hz; rw [← mul_assoc, ←pow_succ]; exact hj z hz)
      let T := beyond A (scale n k q)
      let S := T.filter fun z => z ≤ scale n k (2*q)
      have hc : q^3*S.card ≤ 144*n :=
        (Nat.mul_le_mul_left _ (card_filter_le T _)).trans (ht q hq)
      have hs : S ⊆ Icc 1 (scale n k (2*q)) := by
        intro z hz
        obtain ⟨hz,hu⟩ := mem_filter.mp hz
        exact mem_Icc.mpr ⟨Nat.zero_lt_of_lt (mem_filter.mp hz).2,hu⟩
      have hw := slice_weight hf hk hq hc hs
      have he : beyond T (scale n k (2*q)) = beyond A (scale n k (2*q)) := by
        ext z
        have := scale_mono n k (show q ≤ 2*q by omega)
        simp only [T,beyond,mem_filter]
        exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,this.trans_lt h.2⟩,h.2⟩⟩
      have hsplit : countW F T = countW F S + countW F (beyond A (scale n k (2*q))) := by
        rw [← he]
        exact capped_sum T F _
      change (q:ℝ)*countW F T ≤ _
      rw [hsplit]
      push_cast at hb
      linarith only [hb,hw]

  let Budget (A : Finset ℕ) (n k : ℕ) := ∀ F : Finset ℕ, PrimeSet F →
    countW F A ≤ (k:ℝ)^3*n*(mu F+1)

  have full_weight {F A : Finset ℕ} {k n : ℕ} (hf : PrimeSet F)
      (hk : 0 < k) (hn : 0 < n) (ht : TailControl A n k)
      (ha : A.card ≤ 4*n) (hp : ∀ z ∈ A, 0 < z) :
      countW F A ≤ 624*(k:ℝ)^2*n*(mu F+1) := by
    let S := A.filter fun z => z ≤ scale n k 1
    have hs : S ⊆ Icc 1 (scale n k (2*1)) := by
      intro z hz
      obtain ⟨hz,h⟩ := mem_filter.mp hz
      exact mem_Icc.mpr ⟨hp z hz,h.trans (scale_mono n k (by decide : 1 ≤ 2*1))⟩
    have hc : 1^3*S.card ≤ 144*n := by
      have h1 : S.card ≤ A.card := card_filter_le _ _
      norm_num
      omega
    have h1 := slice_weight hf hk (by decide : 0 < 1) hc hs
    have h2 := far_weight hf hk hn ht 1 (by decide)
    rw [capped_sum A F (scale n k 1)]
    change countW F S + _ ≤ _
    norm_num at h1 h2
    linarith only [h1,h2]

  have trivial_budget {A : Finset ℕ} {n : ℕ} (hn : 0 < n)
      (hp : ∀ z ∈ A, 0 < z) :
      ∃ k : ℕ, 1 ≤ k ∧ Budget A n k := by
    let k := A.card*A.sup id + 1
    have hk : 1 ≤ k := Nat.succ_pos _
    refine ⟨k,hk,fun F hf => ?_⟩
    have hl : countW F A ≤ (k : ℝ) := by
      unfold countW
      calc
        _ ≤ ∑ _z ∈ A, ((A.sup id : ℕ) : ℝ) := by
          refine sum_le_sum fun z hz => ?_
          have hsub : (F.filter (fun p => p ∣ z)) ⊆ Icc 1 (A.sup id) := by
            intro p h
            obtain ⟨h,hp'⟩ := mem_filter.mp h
            exact mem_Icc.mpr ⟨(hf p h).pos,(Nat.le_of_dvd (hp z hz) hp').trans
              (le_sup (f := id) hz)⟩
          have hh := card_le_card hsub
          rw [Nat.card_Icc,Nat.add_sub_cancel] at hh
          unfold wt
          rw [sum_boole]
          exact_mod_cast hh
        _ ≤ _ := by
          rw [sum_const,nsmul_eq_mul]
          exact_mod_cast (Nat.le_succ (A.card*A.sup id))
    have hpow : (k:ℝ) ≤ (k:ℝ)^3 * n := by
      exact_mod_cast (Nat.le_self_pow (by decide : 3 ≠ 0) k).trans
        (Nat.le_mul_of_pos_right _ hn)
    exact (hl.trans hpow).trans (le_mul_of_one_le_right (by positivity) (by
      have := mu_nn F
      linarith))

  have uniform_budget {A : Finset ℕ} {n : ℕ} (hn : 0 < n)
      (ha : A.card ≤ 4*n) (hp : ∀ z ∈ A, 0 < z)
      (ht : ∀ k : ℕ, 0 < k → Budget A n k → TailControl A n k) :
      Budget A n 5000 := by
    classical
    have ex := trivial_budget hn hp
    let k := Nat.find ex
    obtain ⟨hk,hb⟩ : 1 ≤ k ∧ Budget A n k := Nat.find_spec ex
    have hle : k ≤ 5000 := by
      by_contra! h
      apply Nat.find_min ex (show k-1 < k by omega)
      refine ⟨by omega,fun F hf => ?_⟩
      have hh := full_weight hf hk hn (ht k hk hb) ha hp
      refine hh.trans ?_
      have := mu_nn F
      have h1 : 624*(k:ℝ)^2 ≤ ((k-1:ℕ):ℝ)^3 := by
        have h2 : (4992:ℝ) ≤ k := by exact_mod_cast (show 4992 ≤ k by omega)
        have h3 : (k:ℝ) ≤ 2*((k-1:ℕ):ℝ) := by exact_mod_cast (show k ≤ 2*(k-1) by omega)
        have h4 := pow_le_pow_left₀ (by positivity) h3 3
        linarith only [h4,mul_le_mul_of_nonneg_right h2 (sq_nonneg (k:ℝ))]
      gcongr
    intro F hf
    have := mu_nn F
    refine (hb F hf).trans ?_
    gcongr

  let heavy (A : Finset ℕ) (n t : ℕ) :=
    (Icc 1 (A.sup id)).filter (fun p => Nat.Prime p ∧ t*n < p * freq A p)

  have heavy_prime (A : Finset ℕ) (n t : ℕ) : PrimeSet (heavy A n t) :=
    fun _ hp => (mem_filter.mp hp).2.1

  have heavy_mu (A : Finset ℕ) (n t : ℕ) :
      (t:ℝ)*n*mu (heavy A n t) ≤ countW (heavy A n t) A := by
    unfold mu
    rw [mul_sum,countW_eq]
    refine sum_le_sum fun p hp => ?_
    obtain ⟨hp,hf⟩ := (mem_filter.mp hp).2
    rw [mul_one_div]
    exact (div_le_iff₀ (show (0:ℝ) < p by exact_mod_cast hp.pos)).mpr
      (by rw [mul_comm _ (p:ℝ)]; exact_mod_cast hf.le)

  let TailWitness (A : Finset ℕ) (n : ℕ) : Prop :=
    ∀ t : ℕ, 0 < t → ((beyond A (4*t*n)).card : ℝ) ≤
      3 * mu (heavy A n t) * (16*n + 4*countW (heavy A n t) A)

  have tail_numeric {z S u n k q : ℝ} (hu : 0 ≤ u) (hn : 0 < n) (hk : 1 ≤ k)
      (hq : 1 ≤ q) (hm : 2*k^6*q^3*n*u ≤ S)
      (hb : S ≤ k^3*n*(u+1)) (hz : z ≤ 3*u*(16*n+4*S)) :
      q^3*z ≤ 144*n := by
    have hk3 : 1 ≤ k^3 := one_le_pow₀ hk
    have hq3 : 1 ≤ q^3 := one_le_pow₀ hq
    have hu1 : u ≤ 1 := by
      have h : k^3 ≤ k^6*q^3 := by
        apply le_trans (show k^3 ≤ k^6 from pow_le_pow_right₀ hk (by decide))
        exact le_mul_of_one_le_right (by positivity) hq3
      apply le_of_mul_le_mul_left _ (show 0 < k^3*n by positivity)
      linarith only [hm,hb,mul_le_mul_of_nonneg_right h (show 0 ≤ n*u by positivity)]
    have hs : S ≤ 2*k^3*n := by
      linarith only [hb,mul_le_mul_of_nonneg_left hu1 (show 0 ≤ k^3*n by positivity)]
    have hy : z ≤ 72*u*k^3*n := by
      linarith only [hz,mul_le_mul_of_nonneg_left hs hu,
        mul_le_mul_of_nonneg_right hk3 (show 0 ≤ u*n by positivity)]
    apply le_of_mul_le_mul_left _ (show 0 < 2*k^3 by positivity)
    linarith only [hm,hs,mul_le_mul_of_nonneg_left hy (show 0 ≤ 2*k^3*q^3 by positivity),
      show 0 ≤ k^3*n by positivity]

  have budget_controls {A : Finset ℕ} {n k : ℕ} (hn : 0 < n) (hw : TailWitness A n)
      (hk : 0 < k) (hb : Budget A n k) : TailControl A n k := by
    intro q hq
    let t := 2*k^6*q^3
    have he : scale n k q = 4*t*n := by unfold scale t; ring
    rw [he]
    have hm := heavy_mu A n t
    have hz := hw t (by unfold t; positivity)
    have hb' := hb _ (heavy_prime A n t)
    have ht : (t:ℝ) = 2*(k:ℝ)^6*(q:ℝ)^3 := by unfold t; push_cast; rfl
    rw [ht] at hm
    have := tail_numeric (mu_nn _) (by exact_mod_cast hn : (0:ℝ) < n)
      (by exact_mod_cast hk : (1:ℝ) ≤ k) (by exact_mod_cast hq : (1:ℝ) ≤ q) hm hb' hz
    exact_mod_cast this

  /- Control overrepresented primes across a moving finite family. -/
  let dev (F A : Finset ℕ) := ∑ z ∈ A, |wt F z - mu F|

  have dev_mono {F A S : Finset ℕ} (h : S ⊆ A) : dev F S ≤ dev F A :=
    sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => abs_nonneg _)

  have dev_main {F : Finset ℕ} (hf : PrimeSet F) (M : ℕ) (R : ℝ) :
      R * dev F (Icc 1 M) ≤ (M:ℝ)*R^2 + M*mu F + 2*mu F*F.card := by
    unfold dev
    rw [mul_sum]
    calc
      _ ≤ ∑ z ∈ Icc 1 M, (R^2 + (wt F z - mu F)^2) := by
        refine sum_le_sum fun z _ => ?_
        have hh := sq_nonneg (R - |wt F z - mu F|)
        rw [sub_sq,sq_abs] at hh
        linarith only [hh,sq_nonneg R,sq_nonneg (wt F z - mu F)]
      _ ≤ _ := by
        rw [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
        linarith only [variance_bound hf M]

  have dev_far {F A : Finset ℕ} {n k q : ℕ} (hf : PrimeSet F) (hk : 0 < k)
      (hn : 0 < n) (ht : TailControl A n k) (hq : 0 < q) :
      (q:ℝ) * dev F (beyond A (scale n k q)) ≤
        (416*(k:ℝ)^2+144)*n*(mu F+1) := by
    let T := beyond A (scale n k q)
    have hm := mu_nn F
    have hw := far_weight hf hk hn ht q hq
    have hc : q*T.card ≤ 144*n :=
      (Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide : 3 ≠ 0) q)).trans (ht q hq)
    have hc' : (q:ℝ)*T.card ≤ 144*n := by exact_mod_cast hc
    have hd : dev F T ≤ countW F T + T.card*mu F := by
      calc
        _ ≤ ∑ z ∈ T, (wt F z + mu F) := by
          refine sum_le_sum fun z _ => ?_
          rw [abs_le]
          constructor <;> linarith only [hm,wt_nn F z]
        _ = _ := by rw [sum_add_distrib,sum_const,nsmul_eq_mul]
    change (q:ℝ)*dev F T ≤ _
    change (q:ℝ)*countW F T ≤ _ at hw
    linarith only [hw,mul_le_mul_of_nonneg_right hc' hm,
      mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg q : (0:ℝ) ≤ q),(Nat.cast_nonneg n : (0:ℝ) ≤ n)]

  have dev_split {A F : Finset ℕ} (hp : ∀ z ∈ A, 0 < z) (M : ℕ) :
      dev F A ≤ dev F (Icc 1 M) + dev F (beyond A M) := by
    have he : dev F A = dev F (A.filter fun z => z ≤ M) + dev F (beyond A M) := by
      unfold dev beyond
      symm
      simpa only [not_le] using
        sum_filter_add_sum_filter_not A (fun z => z ≤ M) (fun z => |wt F z - mu F|)
    rw [he]
    apply add_le_add_left
    exact dev_mono fun z hz => mem_Icc.mpr ⟨hp z (mem_filter.mp hz).1,(mem_filter.mp hz).2⟩

  let rad (k C : ℕ) := 8*C*(416*k^2+144)
  let mulRadius (k C : ℕ) := 8*k^6*(rad k C)^3
  let baseR (k C : ℕ) := 8*C*(mulRadius k C+2)
  let level (k C : ℕ) := 8*C*mulRadius k C*baseR k C+1

  have dev_bound {A F : Finset ℕ} {n k C : ℕ}
      (hk : 0 < k) (hn : 0 < n) (hc : 0 < C) (ht : TailControl A n k)
      (hp : ∀ z ∈ A, 0 < z) (hf : PrimeSet F) (hs : F.card ≤ n)
      (hmu : (level k C:ℝ) < mu F) :
      (C:ℝ) * dev F A < (n:ℝ) * mu F := by
    let q := rad k C
    let M := mulRadius k C
    let R := baseR k C
    have he : scale n k q = M*n := rfl
    have hq : 0 < q := by unfold q rad; positivity
    have hr : 0 < R := by unfold R baseR; positivity
    have h1 := dev_far hf hk hn ht hq
    rw [he] at h1
    have eq1 : (q:ℝ) = 8*C*(416*(k:ℝ)^2+144) := by unfold q rad; push_cast; rfl
    rw [eq1] at h1
    have h1' : (8:ℝ)*C*dev F (beyond A (M*n)) ≤ n*(mu F+1) := by
      apply le_of_mul_le_mul_left _ (show (0:ℝ) < 416*(k:ℝ)^2+144 by positivity)
      linarith only [h1]
    have h2 := dev_main hf (M*n) R
    have eq2 : (R:ℝ) = 8*C*((M:ℝ)+2) := by unfold R baseR M; push_cast; rfl
    have hs' : (F.card:ℝ) ≤ n := by exact_mod_cast hs
    push_cast at h2
    have hm := mu_nn F
    have h2' : (8:ℝ)*C*dev F (Icc 1 (M*n)) ≤
        (8:ℝ)*C*M*n*R + (n:ℝ)*mu F := by
      apply le_of_mul_le_mul_left _ (show (0:ℝ) < R by exact_mod_cast hr)
      rw [eq2] at h2 ⊢
      linarith only [mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ 8*C by positivity),
        mul_le_mul_of_nonneg_left hs' (show (0:ℝ) ≤ 16*C*mu F by positivity)]
    have h3 := dev_split (F := F) hp (M*n)
    have hL : (8:ℝ)*C*M*R+1 < mu F := by
      unfold level at hmu
      push_cast at hmu
      exact hmu
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    linarith only [h1',h2',mul_le_mul_of_nonneg_left h3 (show (0:ℝ) ≤ 8*C by positivity),
      mul_lt_mul_of_pos_left hL hn',mul_nonneg hn'.le hm]

  have close_count {A F S : Finset ℕ} {n k C : ℕ}
      (hk : 0 < k) (hn : 0 < n) (hc : 0 < C) (ht : TailControl A n k)
      (hp : ∀ z ∈ A, 0 < z) (hf : PrimeSet F) (hs : F.card ≤ n)
      (hmu : (level k C:ℝ) < mu F) (hS : S ⊆ A) :
      (C:ℝ) * |countW F S - (S.card:ℝ)*mu F| < (n:ℝ)*mu F := by
    have h1 : |countW F S - (S.card:ℝ)*mu F| ≤ dev F S := by
      have h0 := abs_sum_le_sum_abs (fun z => wt F z - mu F) S
      rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at h0
      exact h0
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (h1.trans (dev_mono hS))
      (by positivity)) (dev_bound hk hn hc ht hp hf hs hmu)

  let badP (F S : Finset ℕ) (e : ℕ) := F.filter (fun p => S.card + e < p*freq S p)
  let avoids (A F : Finset ℕ) := A.filter fun z => ∀ p ∈ F, ¬p ∣ z

  have primeSetSubset {F G : Finset ℕ} (hf : PrimeSet F) (hg : G ⊆ F) : PrimeSet G :=
    fun _ hp => hf _ (hg hp)

  have over_mu {A F S : Finset ℕ} {n k C e : ℕ}
      (hk : 0 < k) (hn : 0 < n) (hc : 0 < C) (ht : TailControl A n k)
      (hp : ∀ z ∈ A, 0 < z) (hf : PrimeSet F) (hs : F.card ≤ n)
      (he : n ≤ C*e) (hS : S ⊆ A) :
      mu (badP F S e) ≤ level k C := by
    by_contra! hmu
    let G := badP F S e
    have hG : G ⊆ F := filter_subset ..
    have hg := primeSetSubset hf hG
    have h1 := close_count hk hn hc ht hp hg ((card_le_card hG).trans hs) hmu hS
    have h2 : ((S.card:ℝ)+e)*mu G ≤ countW G S := by
      rw [countW_eq]
      unfold mu
      rw [mul_sum]
      refine sum_le_sum fun p hp => ?_
      have ht' := (mem_filter.mp hp).2
      rw [mul_one_div]
      apply (div_le_iff₀ (show (0:ℝ) < p by exact_mod_cast (hg p hp).pos)).mpr
      rw [mul_comm]
      exact_mod_cast ht'.le
    have h3 : (n:ℝ) ≤ (C:ℝ)*e := by exact_mod_cast he
    have h4 := le_abs_self (countW G S - (S.card:ℝ)*mu G)
    linarith only [h1,mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg C : (0:ℝ) ≤ C),
      mul_le_mul_of_nonneg_right h3 (mu_nn G),
      mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg C : (0:ℝ) ≤ C)]

  have few_avoids {A F : Finset ℕ} {n k C e : ℕ}
      (hk : 0 < k) (hn : 0 < n) (hc : 0 < C) (ht : TailControl A n k)
      (hp : ∀ z ∈ A, 0 < z) (hf : PrimeSet F) (hs : F.card ≤ n)
      (he : n ≤ C*e) (hmu : (level k C:ℝ) < mu F) :
      (avoids A F).card ≤ e := by
    let S := avoids A F
    have h1 := close_count hk hn hc ht hp hf hs hmu (show S ⊆ A from filter_subset ..)
    have h0 : countW F S = 0 := by
      unfold countW wt
      refine sum_eq_zero fun z hz => sum_eq_zero fun p hp => ?_
      exact if_neg ((mem_filter.mp hz).2 p hp)
    rw [h0,zero_sub,abs_neg,abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (mu_nn _))] at h1
    by_contra! hx
    have h2 : n ≤ C*S.card := he.trans (Nat.mul_le_mul_left _ hx.le)
    have h3 : (n:ℝ) ≤ (C:ℝ)*S.card := by exact_mod_cast h2
    linarith only [h1,mul_le_mul_of_nonneg_right h3 (mu_nn F)]

  have mu_union (F G : Finset ℕ) : mu (F ∪ G) ≤ mu F + mu G := by
    have h : mu (F ∪ G) + mu (F ∩ G) = mu F + mu G := sum_union_inter
    linarith only [h,mu_nn (F ∩ G)]

  have mu_family (T : Finset (Finset ℕ)) (f : Finset ℕ → Finset ℕ)
      (L : ℝ) (h : ∀ i ∈ T, mu (f i) ≤ L) :
      mu (T.biUnion f) ≤ (T.card:ℝ)*L := by
    classical
    induction T using Finset.induction_on with
    | empty => simp [mu]
    | @insert a T ha ih =>
      rw [biUnion_insert,card_insert_of_notMem ha,Nat.cast_add,Nat.cast_one]
      have h1 := h a (mem_insert_self ..)
      have h2 := ih (fun i hi => h i (mem_insert_of_mem hi))
      linarith only [h1,h2,mu_union (f a) (T.biUnion f)]

  have select_primes {A F : Finset ℕ} {n k C e : ℕ}
      (hk : 0 < k) (hn : 0 < n) (hc : 0 < C) (ht : TailControl A n k)
      (hp : ∀ z ∈ A, 0 < z) (hf : PrimeSet F) (hs : F.card ≤ n)
      (he : n ≤ C*e) (T : Finset (Finset ℕ)) (hT : ∀ S ∈ T, S ⊆ A)
      (hmu : ((T.card:ℝ)+1)*level k C < mu F) :
      ∃ G ⊆ F, (avoids A G).card ≤ e ∧ ∀ p ∈ G, ∀ S ∈ T, p * freq S p ≤ S.card + e := by
    let B := T.biUnion fun S => badP F S e
    have hB : B ⊆ F := by
      intro p hp
      obtain ⟨S,_,h⟩ := mem_biUnion.mp hp
      exact (mem_filter.mp h).1
    have hu : mu B ≤ (T.card:ℝ) * level k C := mu_family T (fun S => badP F S e) _
      (fun S h => over_mu hk hn hc ht hp hf hs he (hT S h))
    have hsplit : mu (F \ B) + mu B = mu F := sum_sdiff hB
    have h1 : F \ B ⊆ F := sdiff_subset
    refine ⟨F \ B,h1,few_avoids hk hn hc ht hp (primeSetSubset hf h1)
      ((card_le_card h1).trans hs) he (by linarith only [hmu,hu,hsplit]),?_⟩
    intro p h S hS
    obtain ⟨hp,hb⟩ := mem_sdiff.mp h
    by_contra! hov
    exact hb (mem_biUnion.mpr ⟨S,hS,mem_filter.mpr ⟨hp,hov⟩⟩)

  /- Build simultaneous finite approximations for changing sets. -/
  let Envelope (A : Finset ℕ) (n e K : ℕ) (f : ℕ → Finset ℕ) :=
    ∃ T : Finset (Finset ℕ), T.card ≤ K ∧ (∀ S ∈ T, S ⊆ A) ∧
      ∀ i < n, ∃ S ∈ T, f i ⊆ S ∧ S.card ≤ (f i).card + e

  have chain_envelope {A : Finset ℕ} {n e C : ℕ}
      (ha : A.card ≤ 4*n) (hn : n ≤ C*e) (he : 0 < e)
      (f : ℕ → Finset ℕ) (hf : ∀ i < n, f i ⊆ A)
      (hc : ∀ i < n, ∀ j < n, f i ⊆ f j ∨ f j ⊆ f i) :
      Envelope A n e (4*C+1) f := by
    let J := fun t => (range n).filter (fun i => (f i).card ≤ (t+1)*e)
    let g := fun t => (J t).biUnion f
    have hb (t : ℕ) : (g t).card ≤ (t+1)*e := by
      by_cases h : (J t).Nonempty
      · obtain ⟨j,hj,hmax⟩ := exists_max_image (J t) (fun i => (f i).card) h
        have hsub : g t ⊆ f j := by
          intro v hv
          obtain ⟨i,hi,hv⟩ := mem_biUnion.mp hv
          rcases hc i (mem_range.mp (mem_filter.mp hi).1)
              j (mem_range.mp (mem_filter.mp hj).1) with h1 | h1
          · exact h1 hv
          rw [eq_of_subset_of_card_le h1 (hmax i hi)]
          exact hv
        exact (card_le_card hsub).trans (mem_filter.mp hj).2
      · simp [g,not_nonempty_iff_eq_empty.mp h]
    refine ⟨(range (4*C+1)).image g,card_image_le.trans (le_of_eq (card_range _)),?_,?_⟩
    · intro S hS v hv
      obtain ⟨t,_,rfl⟩ := mem_image.mp hS
      obtain ⟨i,hi,hv⟩ := mem_biUnion.mp hv
      exact hf i (mem_range.mp (mem_filter.mp hi).1) hv
    intro i hi
    let t := (f i).card / e
    have ht : t ≤ 4*C := by
      apply (Nat.div_le_div_right (card_le_card (hf i hi))).trans
      have hbc : A.card ≤ 4*C*e := by nlinarith
      exact (Nat.div_le_div_right hbc).trans (le_of_eq (Nat.mul_div_cancel _ he))
    refine ⟨g t,mem_image_of_mem _ (mem_range.mpr (Nat.lt_succ_of_le ht)),?_,?_⟩
    · apply subset_biUnion_of_mem
      refine mem_filter.mpr ⟨mem_range.mpr hi,?_⟩
      rw [mul_comm]
      exact (Nat.lt_mul_div_succ _ he).le
    · apply (hb t).trans
      rw [Nat.add_mul,one_mul]
      exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _

  have inter_card_upper {A B S T : Finset ℕ} {e d : ℕ}
      (ha : A ⊆ S) (hb : B ⊆ T) (hs : S.card ≤ A.card+e) (ht : T.card ≤ B.card+d) :
      (S ∩ T).card ≤ (A ∩ B).card + (e+d) := by
    have hsub : S ∩ T ⊆ (A ∩ B) ∪ ((S \ A) ∪ (T \ B)) := by
      intro v hv
      obtain ⟨h1,h2⟩ := mem_inter.mp hv
      by_cases hA : v ∈ A
      · by_cases hB : v ∈ B
        · exact mem_union_left _ (mem_inter.mpr ⟨hA,hB⟩)
        exact mem_union_right _ (mem_union_right _ (mem_sdiff.mpr ⟨h2,hB⟩))
      exact mem_union_right _ (mem_union_left _ (mem_sdiff.mpr ⟨h1,hA⟩))
    have h := (card_le_card hsub).trans (card_union_le _ _)
    have h1 := card_union_le (S \ A) (T \ B)
    rw [card_sdiff_of_subset ha,card_sdiff_of_subset hb] at h1
    omega

  have envInter {A : Finset ℕ} {n e d r s : ℕ} {f g : ℕ → Finset ℕ}
      (hf : Envelope A n e r f) (hg : Envelope A n d s g) :
      Envelope A n (e+d) (r*s) (fun i => f i ∩ g i) := by
    obtain ⟨T,ht,ha,hf⟩ := hf
    obtain ⟨U,hu,hb,hg⟩ := hg
    let J := (T ×ˢ U).image fun w => w.1 ∩ w.2
    refine ⟨J,card_image_le.trans (by rw [card_product]; exact Nat.mul_le_mul ht hu),?_,?_⟩
    · intro V hV x hx
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hV
      exact ha _ (mem_product.mp hw).1 (mem_inter.mp hx).1
    intro i hi
    obtain ⟨S,hS,hf',hs⟩ := hf i hi
    obtain ⟨W,hW,hg',hw⟩ := hg i hi
    exact ⟨S ∩ W,mem_image.mpr ⟨(S,W),mem_product.mpr ⟨hS,hW⟩,rfl⟩,
      inter_subset_inter hf' hg',inter_card_upper hf' hg' hs hw⟩

  have envRelax {A : Finset ℕ} {n e d r s : ℕ} {f : ℕ → Finset ℕ}
      (hf : Envelope A n e r f) (he : e ≤ d) (hk : r ≤ s) :
      Envelope A n d s f := by
    obtain ⟨T,ht,ha,hf⟩ := hf
    refine ⟨T,ht.trans hk,ha,?_⟩
    intro i hi
    obtain ⟨S,hs,hsub,h⟩ := hf i hi
    exact ⟨S,hs,hsub,h.trans (Nat.add_le_add_left he _)⟩

  have freq_bound {A S : Finset ℕ} {e p : ℕ} (h : A ⊆ S) (hs : S.card ≤ A.card+3*e)
      (hb : p*freq S p ≤ S.card+e) : p*freq A p ≤ A.card+4*e := by
    have hf : freq A p ≤ freq S p := card_le_card (filter_subset_filter _ h)
    exact (Nat.mul_le_mul_left p hf).trans (by omega)

  have pick_both {k C : ℕ} (hk : 0 < k) (hc : 0 < C) (K : ℕ) :
      ∃ B : ℕ, ∀ n ≥ B, ∀ e : ℕ, n ≤ C*e → ∀ A : Finset ℕ,
        TailControl A n k → (∀ z ∈ A, 0 < z) → ∀ f g : ℕ → Finset ℕ,
        Envelope A n (3*e) K f → Envelope A n (3*e) K g →
        ∃ G, PrimeSet G ∧ (∀ p ∈ G, p ≤ e) ∧ (avoids A G).card ≤ e ∧
          ∀ p ∈ G, ∀ i < n, p*freq (f i) p ≤ (f i).card + 4*e ∧
            p*freq (g i) p ≤ (g i).card + 4*e := by
    obtain ⟨F,hF,hL⟩ := large_primes ((((K+K:ℕ):ℝ)+1)*level k C)
    refine ⟨F.card + C*(F.sup id) + 1,?_⟩
    intro n hn e he A ht ha f g hf hg
    obtain ⟨S,hs,hsA,hsf⟩ := hf
    obtain ⟨T,ht',htA,htg⟩ := hg
    have hua : ∀ V ∈ S ∪ T, V ⊆ A := by
      intro V hv
      exact (mem_union.mp hv).elim (hsA V) (htA V)
    have hu : (S ∪ T).card ≤ K+K := (card_union_le ..).trans (Nat.add_le_add hs ht')
    have hm : (((S ∪ T).card:ℝ)+1)*level k C < mu F :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right
        (add_le_add_left (Nat.cast_le.mpr hu) _) (Nat.cast_nonneg _)) hL
    obtain ⟨G,hG,hav,hgood⟩ := select_primes hk (by omega : 0 < n) hc ht ha hF
      (by omega) he _ hua hm
    refine ⟨G,primeSetSubset hF hG,?_,hav,?_⟩
    · intro p hp
      have : p ≤ F.sup id := le_sup (f := id) (hG hp)
      exact this.trans (Nat.le_of_mul_le_mul_left (by omega : C * F.sup id ≤ C * e) hc)
    intro p hp i hi
    obtain ⟨V,hv,hsub,hv'⟩ := hsf i hi
    obtain ⟨W,hw,hsub',hw'⟩ := htg i hi
    exact ⟨freq_bound hsub hv' (hgood p hp V (mem_union_left _ hv)),
      freq_bound hsub' hw' (hgood p hp W (mem_union_right _ hw))⟩

  /- Apply the signed greedy rule to visited labels and prior jumps. -/
  let vals (n : ℕ) := (range (n+1)).image x
  let downs (n : ℕ) := ((range n).filter fun i => ¬asc i).image drop
  let ups (n : ℕ) := ((range n).filter asc).image rise
  let pool (n : ℕ) := vals n ∪ downs n ∪ ups n

  have vals_mono : Monotone vals := fun _ _ h =>
    image_mono x (range_mono (Nat.succ_le_succ h))

  have downs_mono : Monotone downs := fun _ _ h =>
    image_mono drop (filter_subset_filter _ (range_mono h))

  have ups_mono : Monotone ups := fun _ _ h =>
    image_mono rise (filter_subset_filter _ (range_mono h))

  have val_mem {i n : ℕ} (h : i ≤ n) : x i ∈ vals n :=
    mem_image_of_mem _ (mem_range.mpr (Nat.lt_succ_of_le h))

  have vals_sub (n : ℕ) : vals n ⊆ pool n :=
    fun _ h => mem_union_left _ (mem_union_left _ h)

  have downs_sub (n : ℕ) : downs n ⊆ pool n :=
    fun _ h => mem_union_left _ (mem_union_right _ h)

  have ups_sub (n : ℕ) : ups n ⊆ pool n := fun _ h => mem_union_right _ h

  have pool_size {n : ℕ} (hn : 0 < n) : (pool n).card ≤ 4*n := by
    have hv : (vals n).card ≤ n+1 := card_image_le.trans (le_of_eq (card_range _))
    have hd : (downs n).card ≤ n := card_image_le.trans
      ((card_filter_le ..).trans (le_of_eq (card_range _)))
    have hu : (ups n).card ≤ n := card_image_le.trans
      ((card_filter_le ..).trans (le_of_eq (card_range _)))
    exact (card_union_le ..).trans (by have := card_union_le (vals n) (downs n); omega)

  have pool_pos (n : ℕ) : ∀ v ∈ pool n, 0 < v := by
    intro v hv
    rcases mem_union.mp hv with hv | hv
    · rcases mem_union.mp hv with hv | hv
      · obtain ⟨i,_,rfl⟩ := mem_image.mp hv
        exact Nat.zero_lt_of_lt (large i)
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
      exact Nat.sub_pos_iff_lt.mpr (lt_of_le_of_ne (not_lt.mp (mem_filter.mp hi).2)
        (Ne.symm (distinct (Nat.lt_succ_self i))))
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    exact Nat.sub_pos_iff_lt.mpr (mem_filter.mp hi).2

  have common_factor (i : ℕ) : ∃ p, Nat.Prime p ∧ p ∣ x i ∧ p ∣ x (i+1) := by
    let S := {v : ℕ | 0 < v ∧ v ∉ terms i ∧ 1 < Nat.gcd v (x i) ∧
      (v : ℤ) - x i ∉ diffs (terms i)}
    have he : x (i+1) = sInf S := rfl
    have hm : x (i+1) ∈ S := by
      rw [he]
      apply Nat.sInf_mem
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty.mp h,Nat.sInf_empty] at he
      exact (zero_lt_one.trans (large (i+1))).ne he.symm
    obtain ⟨p,hp,hg⟩ := Nat.exists_prime_and_dvd hm.2.2.1.ne'
    exact ⟨p,hp,hg.trans (Nat.gcd_dvd_right ..),hg.trans (Nat.gcd_dvd_left ..)⟩

  have blocked {i t p : ℕ} (hp : Nat.Prime p) (hx : p ∣ x i) (ht : p ∣ t)
      (hpos : 0 < t) (hsm : t < x (i+1)) : t ∈ vals i ∨
      (t < x i ∧ x i - t ∈ downs i) ∨ (x i < t ∧ t - x i ∈ ups i) := by
    by_cases h : t ∈ vals i
    · exact Or.inl h
    have hf : ∀ k ≤ i, x k ≠ t := by
      rintro k hk rfl
      exact h (val_mem hk)
    rcases prior (i := i) (hp.one_lt.trans_le (Nat.le_of_dvd hpos ht)) hsm
        (shared hp.one_lt ht hx hpos) hf with hh | ⟨j,hj,hh⟩
    · have hd : p ∣ t - x i := Nat.dvd_sub ht hx
      have he : t - x i = 1 := by unfold x; omega
      exact False.elim (hp.not_dvd_one (he ▸ hd))
    change (t:ℤ) - x i = (x (j+1):ℤ) - x j at hh
    have := hf i le_rfl
    by_cases h1 : t < x i
    · have h2 : ¬asc j := by unfold asc; omega
      exact Or.inr (Or.inl ⟨h1,mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_range.mpr hj,h2⟩,
        by unfold drop; omega⟩⟩)
    have h2 : asc j := by unfold asc; omega
    exact Or.inr (Or.inr ⟨by omega,mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_range.mpr hj,h2⟩,
      by unfold rise; omega⟩⟩)

  have ceiling_mul {y p b : ℕ} (hp : 0 < p) (h : freq (Icc 1 (y-1)) p ≤ b) :
      y ≤ p*(b+1) := by
    rw [freq_Icc _ hp] at h
    have h1 := Nat.lt_mul_div_succ (y-1) hp
    have h2 := Nat.mul_le_mul_left p (Nat.succ_le_succ h)
    have h3 : y-1 < p*(b+1) := h1.trans_le h2
    omega

  have next_bound {i n p : ℕ} (hi : i < n) (hp : Nat.Prime p) (hx : p ∣ x i) :
      x (i+1) ≤ p*(4 * freq (pool n) p) := by
    let F := (pool n).filter fun v => p ∣ v
    let L := F.image fun d => x i - d
    let R := F.image fun d => x i + d
    have hc : ((Icc 1 (x (i+1)-1)).filter fun v => p ∣ v) ⊆ F ∪ L ∪ R := by
      intro t ht
      obtain ⟨ht,hd⟩ := mem_filter.mp ht
      obtain ⟨hpos,hsm⟩ := mem_Icc.mp ht
      rcases blocked hp hx hd hpos (by omega) with ht | ⟨hlt,ht⟩ | ⟨hlt,ht⟩
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr
          ⟨vals_sub _ (vals_mono hi.le ht),hd⟩))
      · exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨x i - t,
          mem_filter.mpr ⟨downs_sub _ (downs_mono hi.le ht),Nat.dvd_sub hx hd⟩,by omega⟩))
      · exact mem_union_right _ (mem_image.mpr ⟨t - x i,
          mem_filter.mpr ⟨ups_sub _ (ups_mono hi.le ht),Nat.dvd_sub hd hx⟩,by omega⟩)
    have hF : 0 < F.card := card_pos.mpr ⟨x i,mem_filter.mpr ⟨vals_sub _ (val_mem hi.le),hx⟩⟩
    have hl : L.card ≤ F.card := card_image_le
    have hr : R.card ≤ F.card := card_image_le
    have hu := card_union_le F L
    have hb : freq (Icc 1 (x (i+1)-1)) p ≤ 3 * F.card :=
      (card_le_card hc).trans ((card_union_le ..).trans (by omega))
    exact (ceiling_mul hp.pos hb).trans (Nat.mul_le_mul_left _ (show 3*F.card+1 ≤ 4*F.card by omega))

  have factorize {i n : ℕ} (hi : i < n) : ∃ p v, Nat.Prime p ∧ p ∣ x i ∧
      x (i+1) = p*v ∧ v ≤ 4*freq (pool n) p := by
    obtain ⟨p,hp,hx,hy⟩ := common_factor i
    obtain ⟨v,hv⟩ := hy
    have h := next_bound hi hp hx
    rw [hv] at h
    exact ⟨p,v,hp,hx,hv,Nat.le_of_mul_le_mul_left h hp.pos⟩

  have prime_cap {n r : ℕ} (hn : 0 < n) (hr : Nat.Prime r) :
      ∀ i ≤ n, r ∣ x i → r ≤ 16*n := by
    intro i
    induction i with
    | zero =>
      intro _ h
      have : r ≤ 2 := Nat.le_of_dvd (by decide : 0 < 2) (show r ∣ 2 from h)
      omega
    | succ i ih =>
      intro hi h
      obtain ⟨p,v,hp,hx,he,hv⟩ := factorize (show i < n from hi)
      rw [he] at h
      rcases hr.dvd_mul.mp h with h | h
      · exact ih (by omega) (h.trans hx)
      have hpos : 0 < v := by
        by_contra! hv
        have h1 : 1 < x (i+1) := large _
        rw [he,show v = 0 by omega,mul_zero] at h1
        omega
      have hle : freq (pool n) p ≤ (pool n).card := card_filter_le ..
      have := pool_size hn
      exact (Nat.le_of_dvd hpos h).trans (by omega)

  /- Verify the prime incidence bound on this particular history. -/
  let covered (F : Finset ℕ) (m : ℕ) := (Icc 1 m).filter (fun v => ∃ p ∈ F, p ∣ v)

  let cover (F A : Finset ℕ) (n : ℕ) :=
    covered F (16*n) ∪ F.biUnion (fun p => (covered F (4*freq A p)).image (p * ·))

  have cover_bound {F : Finset ℕ} (hf : PrimeSet F) (A : Finset ℕ) (n : ℕ) :
      ((cover F A n).card:ℝ) ≤ mu F*(16*n+4*countW F A) := by
    let g := fun p => (covered F (4*freq A p)).image (p * ·)
    have h : (cover F A n).card ≤ (covered F (16*n)).card + ∑ p ∈ F, (g p).card :=
      (card_union_le ..).trans (Nat.add_le_add_left card_biUnion_le _)
    have h1 : ((covered F (16*n)).card:ℝ) ≤ 16*n*mu F := by
      simpa only [covered,Nat.cast_mul,Nat.cast_ofNat] using rough_count hf (16*n)
    have h2 : (∑ p ∈ F, ((g p).card:ℝ)) ≤ 4*countW F A*mu F := by
      rw [countW_eq,mul_sum _ _ (4:ℝ),sum_mul]
      refine sum_le_sum fun p _ => ?_
      have h3 : (g p).card ≤ (covered F (4*freq A p)).card := card_image_le
      apply (Nat.cast_le (α := ℝ) |>.mpr h3).trans
      simpa only [covered,Nat.cast_mul,Nat.cast_ofNat] using rough_count hf (4*freq A p)
    have h3 : ((cover F A n).card:ℝ) ≤
        ((covered F (16*n)).card:ℝ) + ∑ p ∈ F, ((g p).card:ℝ) := by exact_mod_cast h
    linarith only [h1,h2,h3]

  have all_heavy {i n p t : ℕ} (hi : i < n) (hp : Nat.Prime p) (hd : p ∣ x i)
      (hbig : 4*t*n < x (i+1)) : p ∈ heavy (pool n) n t := by
    have h1 := next_bound hi hp hd
    have h2 : p ≤ x i := Nat.le_of_dvd (Nat.zero_lt_of_lt (large i)) hd
    have h3 : x i ≤ (pool n).sup id := le_sup (f := id) (vals_sub _ (val_mem hi.le))
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.pos,h2.trans h3⟩,hp,?_⟩
    linarith only [h1,hbig]

  have source_covered {i n t : ℕ} (hi : i < n) (hbig : 4*t*n < x (i+1)) :
      x i ∈ cover (heavy (pool n) n t) (pool n) n := by
    have hpos : 1 < x i := large _
    by_cases h : x i ≤ 16*n
    · obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hpos.ne'
      exact mem_union_left _ (mem_filter.mpr
        ⟨mem_Icc.mpr ⟨hpos.le,h⟩,p,all_heavy hi hp hd hbig,hd⟩)
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by
      intro he
      have hx : x i = 2 := by rw [he]; rfl
      omega)
    obtain ⟨p,v,hp,hx,he,hv⟩ := factorize (show j < n by omega)
    have hd : p ∣ x (j+1) := ⟨v,he⟩
    have h1 : 1 < v := by
      by_contra! hle
      have hcap := prime_cap (by omega : 0 < n) hp _ hi.le hd
      have hl := Nat.mul_le_mul_left p hle
      exact h (he.le.trans (hl.trans ((Nat.mul_one p).le.trans hcap)))
    obtain ⟨r,hr,hrv⟩ := Nat.exists_prime_and_dvd h1.ne'
    have hrx : r ∣ x (j+1) := by rw [he]; exact dvd_mul_of_dvd_right hrv _
    exact mem_union_right _ (mem_biUnion.mpr ⟨p,all_heavy hi hp hd hbig,
      mem_image.mpr ⟨v,mem_filter.mpr ⟨mem_Icc.mpr ⟨h1.le,hv⟩,
        r,all_heavy hi hr hrx hbig,hrv⟩,he.symm⟩⟩)

  have pool_tail {n : ℕ} (hn : 0 < n) : TailWitness (pool n) n := by
    intro t ht
    let F := heavy (pool n) n t
    let I := (range n).filter (fun i => 4*t*n < x (i+1))
    have hI : I.image x ⊆ cover F (pool n) n := by
      intro v hv
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
      exact source_covered (mem_range.mp (mem_filter.mp hi).1) (mem_filter.mp hi).2
    have hcard : I.card ≤ (cover F (pool n) n).card := by
      have h := card_le_card hI
      rw [card_image_of_injective _ inj] at h
      exact h
    let V := I.image (fun i => x (i+1))
    let D' := I.image (fun i => drop (i+1))
    let R := I.image rise
    have arr {j : ℕ} (hj : j ≤ n) (h : 4*t*n < x j) : ∃ i ∈ I, i+1 = j := by
      cases j with
      | zero =>
        have : 4*1*1 ≤ 4*t*n :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 4 ht) hn
        change 4*t*n < 2 at h
        omega
      | succ i => exact ⟨i,mem_filter.mpr ⟨mem_range.mpr hj,h⟩,rfl⟩
    have hs : beyond (pool n) (4*t*n) ⊆ V ∪ D' ∪ R := by
      intro z hz
      obtain ⟨hz,hbig⟩ := mem_filter.mp hz
      rcases mem_union.mp hz with hz | hz
      · rcases mem_union.mp hz with hz | hz
        · obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
          obtain ⟨i,hi,rfl⟩ := arr (Nat.le_of_lt_succ (mem_range.mp hj)) hbig
          exact mem_union_left _ (mem_union_left _ (mem_image_of_mem _ hi))
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
        obtain ⟨i,hi,rfl⟩ := arr (mem_range.mp (mem_filter.mp hj).1).le
          (hbig.trans_le (Nat.sub_le ..))
        exact mem_union_left _ (mem_union_right _ (mem_image_of_mem _ hi))
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
      have h : i ∈ I := mem_filter.mpr ⟨(mem_filter.mp hi).1,hbig.trans_le (Nat.sub_le ..)⟩
      exact mem_union_right _ (mem_image_of_mem _ h)
    have hbound : (beyond (pool n) (4*t*n)).card ≤ 3*(cover F (pool n) n).card := by
      have hv : V.card ≤ I.card := card_image_le
      have hd : D'.card ≤ I.card := card_image_le
      have hr : R.card ≤ I.card := card_image_le
      have h1 := card_union_le V D'
      exact (card_le_card hs).trans ((card_union_le ..).trans (by omega))
    apply (Nat.cast_le (α := ℝ) |>.mpr hbound).trans
    rw [Nat.cast_mul,Nat.cast_ofNat,mul_assoc (3:ℝ) (mu _)]
    exact mul_le_mul_of_nonneg_left (cover_bound (heavy_prime (pool n) n t) _ _) (by norm_num)

  have pool_control {n : ℕ} (hn : 0 < n) : TailControl (pool n) n 5000 :=
    budget_controls hn (pool_tail hn) (by decide)
      (uniform_budget hn (pool_size hn) (pool_pos n)
        (fun _ => budget_controls hn (pool_tail hn)))

  let width (C : ℕ) := (4*C+1)^3

  have env_chain {n e C : ℕ} (hn : 0 < n) (he : 0 < e) (hc : n ≤ C*e)
      (f : ℕ → Finset ℕ) (hf : Monotone f) (hs : f n ⊆ pool n)
      (r : ℕ → ℕ) (hr : ∀ i < n, r i ≤ n) :
      Envelope (pool n) n e (4*C+1) (fun i => f (r i)) :=
    chain_envelope (pool_size hn) hc he _
      (fun i hi => (hf (hr i hi)).trans hs)
      (fun i _ j _ => (le_total (r i) (r j)).imp (fun h => hf h) (fun h => hf h))

  have filter_subset_filter_of_imp {f g : ℕ → Prop} [DecidablePred f] [DecidablePred g]
      (s : Finset ℕ) (h : ∀ z ∈ s, f z → g z) : s.filter f ⊆ s.filter g := by
    intro z hz
    obtain ⟨hs,hf⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨hs,h _ hs hf⟩

  have env_upper {n e C : ℕ} (hn : 0 < n) (he : 0 < e) (hc : n ≤ C*e)
      (r : ℕ → ℕ) :
      Envelope (pool n) n e (4*C+1) (fun i => (pool n).filter (fun z => z ≤ r i)) := by
    refine chain_envelope (pool_size hn) hc he _ (fun _ _ => filter_subset ..) ?_
    intro i _ j _
    rcases le_total (r i) (r j) with h | h
    · exact Or.inl (filter_subset_filter_of_imp _ (fun _ _ h1 => h1.trans h))
    exact Or.inr (filter_subset_filter_of_imp _ (fun _ _ h1 => h1.trans h))

  have env_lower {n e C : ℕ} (hn : 0 < n) (he : 0 < e) (hc : n ≤ C*e)
      (r : ℕ → ℕ) :
      Envelope (pool n) n e (4*C+1) (fun i => (pool n).filter (fun z => r i < z)) := by
    refine chain_envelope (pool_size hn) hc he _ (fun _ _ => filter_subset ..) ?_
    intro i _ j _
    rcases le_total (r i) (r j) with h | h
    · exact Or.inr (filter_subset_filter_of_imp _ (fun _ _ h1 => h.trans_lt h1))
    exact Or.inl (filter_subset_filter_of_imp _ (fun _ _ h1 => h.trans_lt h1))

  have env_two {n e C : ℕ} {f g : ℕ → Finset ℕ}
      (hf : Envelope (pool n) n e (4*C+1) f) (hg : Envelope (pool n) n e (4*C+1) g) :
      Envelope (pool n) n (3*e) (width C) (fun i => f i ∩ g i) := by
    apply envRelax (envInter hf hg) (by omega)
    unfold width
    rw [pow_succ, pow_two]
    exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)

  /- Use a suitable divisor of the current label on almost every row. -/
  have sparse_excess (f g : ℕ → ℕ → Finset ℕ) (a b : ℕ → ℕ)
      (henv : ∀ {n e C : ℕ}, 0 < n → 0 < e → n ≤ C*e →
        Envelope (pool n) n (3*e) (width C) (f n) ∧
        Envelope (pool n) n (3*e) (width C) (g n))
      (hcomp : ∀ {n e i p : ℕ}, i < n → Nat.Prime p → p ∣ x i → p ≤ e →
        p*freq (f n i) p ≤ (f n i).card + 4*e →
        p*freq (g n i) p ≤ (g n i).card + 4*e → b i ≤ a i + 9*e) :
      ∀ C : ℕ, ∃ B : ℕ, ∀ n ≥ B,
        C*((range n).filter (fun i => C*a i + n < C*b i)).card ≤ n := by
    intro C
    let d := 9*C+1
    have hd : 0 < d := by unfold d; omega
    obtain ⟨B,hB⟩ := pick_both (by decide : 0 < 5000) (by omega : 0 < 2*d) (width (2*d))
    refine ⟨B+d,?_⟩
    intro n hn
    let e := n/d
    have hn' : 0 < n := by omega
    have he : 0 < e := Nat.div_pos (by omega) hd
    have hc : n ≤ 2*d*e := by
      have h1 : n < d*(e+1) := Nat.lt_mul_div_succ _ hd
      have h2 := Nat.mul_le_mul_left d (show e+1 ≤ 2*e by omega)
      linarith only [h1,h2]
    obtain ⟨hf,hg⟩ := henv hn' he hc
    obtain ⟨G,hG,hs,ha,hgood⟩ :=
      hB n (by omega) e hc _ (pool_control hn') (pool_pos n) (f n) (g n) hf hg
    have hde : d*e ≤ n := Nat.mul_div_le n d
    have hl : C*(9*e) ≤ n := by unfold d at hde; linarith only [hde,Nat.zero_le e]
    let E := (range n).filter (fun i => C*a i + n < C*b i)
    have hsub : E.image x ⊆ avoids (pool n) G := by
      intro z hz
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
      obtain ⟨hi,hex⟩ := mem_filter.mp hi
      have hi' := mem_range.mp hi
      refine mem_filter.mpr ⟨vals_sub _ (val_mem hi'.le),?_⟩
      intro p hp hdv
      obtain ⟨h1,h2⟩ := hgood p hp i hi'
      have h := Nat.mul_le_mul_left C (hcomp hi' (hG p hp) hdv (hs p hp) h1 h2)
      rw [Nat.mul_add] at h
      omega
    have h := (card_le_card hsub).trans ha
    rw [card_image_of_injective _ inj] at h
    exact (Nat.mul_le_mul (by unfold d; omega : C ≤ d) h).trans hde

  /- Compare a skipped interval below the source with reflected drops. -/
  let cut (n : ℕ) (F : Finset ℕ) (a b : ℕ) :=
    F ∩ (pool n).filter (fun z => a < z) ∩ (pool n).filter (fun z => z ≤ b)

  have mem_cut {v n a b : ℕ} {F : Finset ℕ} (h : F ⊆ pool n) :
      v ∈ cut n F a b ↔ v ∈ F ∧ a < v ∧ v ≤ b := by
    constructor
    · intro hv
      obtain ⟨h1,h2⟩ := mem_inter.mp hv
      obtain ⟨h3,h4⟩ := mem_inter.mp h1
      exact ⟨h3,(mem_filter.mp h4).2,(mem_filter.mp h2).2⟩
    rintro ⟨h1,h2,h3⟩
    exact mem_inter.mpr ⟨mem_inter.mpr ⟨h1,mem_filter.mpr ⟨h h1,h2⟩⟩,mem_filter.mpr ⟨h h1,h3⟩⟩

  have env_cut {n e C : ℕ} (hn : 0 < n) (he : 0 < e) (hc : n ≤ C*e)
      (f : ℕ → Finset ℕ) (hf : Monotone f) (hs : f n ⊆ pool n)
      (a b : ℕ → ℕ) :
      Envelope (pool n) n (3*e) (width C) (fun i => cut n (f i) (a i) (b i)) := by
    have h := env_chain hn he hc f hf hs id (fun _ hi => hi.le)
    have hw := envInter (envInter h (env_lower hn he hc a)) (env_upper hn he hc b)
    apply envRelax hw (by omega)
    unfold width
    rw [pow_succ, pow_two]

  have cut_card {F : Finset ℕ} {n : ℕ} (h : F ⊆ pool n) (a b : ℕ) :
      (cut n F a b).card = (F.filter (fun z => a < z ∧ z ≤ b)).card := by
    congr 1
    ext v
    rw [mem_cut h,mem_filter]

  have skip_band {i n p a b : ℕ} (hi : i < n) (hp : Nat.Prime p) (hx : p ∣ x i)
      (h1 : b ≤ x i) (h2 : b ≤ x (i+1)) :
      b ≤ a + p*(freq (cut n (vals i) a b) p + freq (cut n (downs i) (x i-b) (x i-a)) p + 1) := by
    let V := (cut n (vals i) a b).filter fun v => p ∣ v
    let D' := (cut n (downs i) (x i-b) (x i-a)).filter fun d => p ∣ d
    let W := D'.image (fun d => x i - d)
    let U' := (Icc 1 a).filter (fun t => p ∣ t)
    have hs : ((Icc 1 (b-1)).filter (fun t => p ∣ t)) ⊆ U' ∪ (V ∪ W) := by
      intro t ht
      obtain ⟨ht,hd⟩ := mem_filter.mp ht
      obtain ⟨hpos,hsm⟩ := mem_Icc.mp ht
      by_cases hta : t ≤ a
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨hpos,hta⟩,hd⟩)
      apply mem_union_right
      rcases blocked hp hx hd hpos (by omega) with ht | ⟨hlt,ht⟩ | ⟨hlt,_⟩
      · have hw : vals i ⊆ pool n := (vals_mono hi.le).trans (vals_sub n)
        exact mem_union_left _ (mem_filter.mpr ⟨(mem_cut hw).mpr ⟨ht,by omega,by omega⟩,hd⟩)
      · have hw : downs i ⊆ pool n := (downs_mono hi.le).trans (downs_sub n)
        exact mem_union_right _ (mem_image.mpr ⟨x i-t,mem_filter.mpr
          ⟨(mem_cut hw).mpr ⟨ht,by omega,by omega⟩,Nat.dvd_sub hx hd⟩,by omega⟩)
      · omega
    have hh : freq (Icc 1 (b-1)) p ≤ freq (Icc 1 a) p + (V.card + D'.card) :=
      (card_le_card hs).trans ((card_union_le ..).trans
        (Nat.add_le_add_left ((card_union_le ..).trans (Nat.add_le_add_left card_image_le _)) _))
    rw [freq_Icc a hp.pos] at hh
    have ht := ceiling_mul hp.pos hh
    rw [Nat.add_assoc,Nat.mul_add] at ht
    exact ht.trans (Nat.add_le_add_right (Nat.mul_div_le a p) _)

  let interval_count (F : Finset ℕ) (a b : ℕ) := (F.filter (fun z => a < z ∧ z ≤ b)).card

  let band_cost (i a b : ℕ) :=
    a + interval_count (vals i) a b + interval_count (downs i) (x i-b) (x i-a)

  have cost_sparse (a b : ℕ → ℕ) (h1 : ∀ i, b i ≤ x i) (h2 : ∀ i, b i ≤ x (i+1)) :
      ∀ C : ℕ, ∃ B : ℕ, ∀ n ≥ B,
        C*((range n).filter (fun i => C*band_cost i (a i) (b i) + n < C*b i)).card ≤ n := by
    let f := fun n i => cut n (vals i) (a i) (b i)
    let g := fun n i => cut n (downs i) (x i-b i) (x i-a i)
    apply sparse_excess f g
    · intro n e C hn he hc
      exact ⟨env_cut hn he hc vals vals_mono (vals_sub n) a b,
        env_cut hn he hc downs downs_mono (downs_sub n) (fun i => x i-b i) (fun i => x i-a i)⟩
    intro n e i p hi hp hx he hv hd
    have hh := skip_band (a := a i) hi hp hx (h1 i) (h2 i)
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_add] at hh
    have hv' : vals i ⊆ pool n := (vals_mono hi.le).trans (vals_sub n)
    have hd' : downs i ⊆ pool n := (downs_mono hi.le).trans (downs_sub n)
    unfold f at hv
    unfold g at hd
    rw [cut_card hv'] at hv
    rw [cut_card hd'] at hd
    unfold band_cost interval_count
    omega

  let loss (i : ℕ) (w : ℕ × ℕ) := w.2 - band_cost i w.1 w.2

  have choice_band (i : ℕ) : ∃ w : ℕ × ℕ, w.2 ≤ x i ∧ w.2 ≤ x (i+1) ∧
      ∀ a b, b ≤ x i → b ≤ x (i+1) → loss i (a,b) ≤ loss i w := by
    let m := min (x i) (x (i+1))
    let S := range (m+1) ×ˢ range (m+1)
    have h0 : (0,0) ∈ S := mem_product.mpr
      ⟨mem_range.mpr (Nat.succ_pos _),mem_range.mpr (Nat.succ_pos _)⟩
    obtain ⟨w,hw,hmax⟩ := exists_max_image S (loss i) ⟨_,h0⟩
    have hm : w.2 ≤ m := Nat.le_of_lt_succ (mem_range.mp (mem_product.mp hw).2)
    refine ⟨w,hm.trans (min_le_left ..),hm.trans (min_le_right ..),?_⟩
    intro a b hb hb'
    have hbm : b ≤ m := le_min hb hb'
    by_cases h : a ≤ m
    · exact hmax _ (mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le h),
        mem_range.mpr (Nat.lt_succ_of_le hbm)⟩)
    change b-band_cost i a b ≤ _
    unfold band_cost
    omega

  have all_bands_sparse : ∀ C : ℕ, ∃ B : ℕ, ∀ n ≥ B,
      C*((range n).filter (fun i => ∃ a b, b ≤ x i ∧ b ≤ x (i+1) ∧
        C*band_cost i a b + n < C*b)).card ≤ n := by
    choose w hw hw' hmax using choice_band
    intro C
    obtain ⟨B,hB⟩ := cost_sparse (fun i => (w i).1) (fun i => (w i).2) hw hw' C
    refine ⟨B,?_⟩
    intro n hn
    refine le_trans (Nat.mul_le_mul_left C (card_le_card ?_)) (hB n hn)
    intro i hi
    obtain ⟨hi,a,b,h1,h2,h3⟩ := mem_filter.mp hi
    refine mem_filter.mpr ⟨hi,?_⟩
    have hh := Nat.mul_le_mul_left C (hmax i a b h1 h2)
    unfold loss at hh
    rw [Nat.mul_sub,Nat.mul_sub] at hh
    change C*b - C*band_cost i a b ≤ C*(w i).2 - C*band_cost i (w i).1 (w i).2 at hh
    omega

  /- Translate an interval above the source to positive magnitudes. -/
  have skip_up_band {i n p a b : ℕ} (hi : i < n) (hp : Nat.Prime p) (hx : p ∣ x i)
      (h : b ≤ rise i) :
      b ≤ a + p*(freq (cut n (vals i) (x i+a) (x i+b)) p + freq (cut n (ups i) a b) p + 1) := by
    let V := (cut n (vals i) (x i+a) (x i+b)).filter fun v => p ∣ v
    let R := (cut n (ups i) a b).filter fun d => p ∣ d
    let W := V.image (fun v => v - x i)
    let L := (Icc 1 a).filter (fun d => p ∣ d)
    have hs : ((Icc 1 (b-1)).filter (fun d => p ∣ d)) ⊆ L ∪ (W ∪ R) := by
      intro d hd
      obtain ⟨hd,hp'⟩ := mem_filter.mp hd
      obtain ⟨hpos,hsm⟩ := mem_Icc.mp hd
      by_cases hda : d ≤ a
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨hpos,hda⟩,hp'⟩)
      apply mem_union_right
      have hdx : p ∣ x i + d := dvd_add hx hp'
      have ht : x i+d < x (i+1) := by unfold rise at h; omega
      rcases blocked hp hx hdx (by omega) ht with hv | ⟨hlt,_⟩ | ⟨_,hu⟩
      · have hw : vals i ⊆ pool n := (vals_mono hi.le).trans (vals_sub n)
        exact mem_union_left _ (mem_image.mpr ⟨x i+d,
          mem_filter.mpr ⟨(mem_cut hw).mpr ⟨hv,by omega,by omega⟩,hdx⟩,by omega⟩)
      · omega
      rw [Nat.add_sub_cancel_left] at hu
      have hw : ups i ⊆ pool n := (ups_mono hi.le).trans (ups_sub n)
      exact mem_union_right _ (mem_filter.mpr
        ⟨(mem_cut hw).mpr ⟨hu,by omega,by omega⟩,hp'⟩)
    have hh : freq (Icc 1 (b-1)) p ≤ freq (Icc 1 a) p + (V.card + R.card) :=
      (card_le_card hs).trans ((card_union_le ..).trans
        (Nat.add_le_add_left ((card_union_le ..).trans (Nat.add_le_add_right card_image_le _)) _))
    rw [freq_Icc a hp.pos] at hh
    have ht := ceiling_mul hp.pos hh
    rw [Nat.add_assoc,Nat.mul_add] at ht
    exact ht.trans (Nat.add_le_add_right (Nat.mul_div_le a p) _)

  let up_cost (i a b : ℕ) :=
    a + interval_count (vals i) (x i+a) (x i+b) + interval_count (ups i) a b

  have up_cost_sparse (a b : ℕ → ℕ) (h : ∀ i, b i ≤ rise i) :
      ∀ C : ℕ, ∃ B : ℕ, ∀ n ≥ B,
        C*((range n).filter (fun i => C*up_cost i (a i) (b i) + n < C*b i)).card ≤ n := by
    let f := fun n i => cut n (vals i) (x i+a i) (x i+b i)
    let g := fun n i => cut n (ups i) (a i) (b i)
    apply sparse_excess f g
    · intro n e C hn he hc
      exact ⟨env_cut hn he hc vals vals_mono (vals_sub n) (fun i => x i+a i) (fun i => x i+b i),
        env_cut hn he hc ups ups_mono (ups_sub n) a b⟩
    intro n e i p hi hp hx he hv hd
    have hh := skip_up_band (a := a i) hi hp hx (h i)
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_add] at hh
    have hv' : vals i ⊆ pool n := (vals_mono hi.le).trans (vals_sub n)
    have hd' : ups i ⊆ pool n := (ups_mono hi.le).trans (ups_sub n)
    unfold f at hv
    unfold g at hd
    rw [cut_card hv'] at hv
    rw [cut_card hd'] at hd
    unfold up_cost interval_count
    omega

  let up_loss (i : ℕ) (w : ℕ × ℕ) := w.2 - up_cost i w.1 w.2

  have choice_up_band (i : ℕ) : ∃ w : ℕ × ℕ, w.2 ≤ rise i ∧
      ∀ a b, b ≤ rise i → up_loss i (a,b) ≤ up_loss i w := by
    let S := range (rise i+1) ×ˢ range (rise i+1)
    have h0 : (0,0) ∈ S := mem_product.mpr
      ⟨mem_range.mpr (Nat.succ_pos _),mem_range.mpr (Nat.succ_pos _)⟩
    obtain ⟨w,hw,hmax⟩ := exists_max_image S (up_loss i) ⟨_,h0⟩
    have hm : w.2 ≤ rise i := Nat.le_of_lt_succ (mem_range.mp (mem_product.mp hw).2)
    refine ⟨w,hm,?_⟩
    intro a b hb
    by_cases h : a ≤ rise i
    · exact hmax _ (mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le h),
        mem_range.mpr (Nat.lt_succ_of_le hb)⟩)
    change b-up_cost i a b ≤ _
    unfold up_cost
    omega

  have all_up_bands_sparse : ∀ C : ℕ, ∃ B : ℕ, ∀ n ≥ B,
      C*((range n).filter (fun i => ∃ a b, b ≤ rise i ∧
        C*up_cost i a b + n < C*b)).card ≤ n := by
    choose w hw hmax using choice_up_band
    intro C
    obtain ⟨B,hB⟩ := up_cost_sparse (fun i => (w i).1) (fun i => (w i).2) hw C
    refine ⟨B,?_⟩
    intro n hn
    refine le_trans (Nat.mul_le_mul_left C (card_le_card ?_)) (hB n hn)
    intro i hi
    obtain ⟨hi,a,b,h1,h2⟩ := mem_filter.mp hi
    refine mem_filter.mpr ⟨hi,?_⟩
    have hh := Nat.mul_le_mul_left C (hmax i a b h1)
    unfold up_loss at hh
    rw [Nat.mul_sub,Nat.mul_sub] at hh
    change C*b - C*up_cost i a b ≤ C*(w i).2 - C*up_cost i (w i).1 (w i).2 at hh
    omega

  /- Discard the two exceptional sets. -/
  let all_costs (i e : ℕ) : Prop :=
    (∀ a b, b ≤ x i → b ≤ x (i+1) → b ≤ band_cost i a b + e) ∧
    (∀ a b, b ≤ rise i → b ≤ up_cost i a b + e)

  have uniform_bands {C : ℕ} (hc : 0 < C) :
      ∃ B : ℕ, ∀ n ≥ B, ∃ J : Finset ℕ, C*J.card ≤ n ∧
        ∀ i < n, i ∉ J → all_costs i (n/C) := by
    classical
    let k := 2*C
    have hk : 0 < k := by unfold k; omega
    obtain ⟨P,hP⟩ := all_bands_sparse k
    obtain ⟨Q,hQ⟩ := all_up_bands_sparse k
    refine ⟨P+Q,?_⟩
    intro n hn
    let A := (range n).filter (fun i => ∃ a b, b ≤ x i ∧ b ≤ x (i+1) ∧
        k*band_cost i a b + n < k*b)
    let F := (range n).filter (fun i => ∃ a b, b ≤ rise i ∧ k*up_cost i a b + n < k*b)
    have hA : k*A.card ≤ n := hP n (by omega)
    have hF : k*F.card ≤ n := hQ n (by omega)
    refine ⟨A ∪ F,(Nat.mul_le_mul_left C (card_union_le ..)).trans ?_,?_⟩
    · unfold k at hA hF
      rw [Nat.mul_add]
      rw [Nat.mul_assoc] at hA hF
      omega
    have haux {d b : ℕ} (h : k*b ≤ k*d + n) : b ≤ d+n/C := by
      have h1 : C*(b-d) ≤ n := by
        rw [Nat.mul_sub]
        unfold k at h
        rw [Nat.mul_assoc,Nat.mul_assoc] at h
        omega
      have h2 := (Nat.le_div_iff_mul_le hc).mpr (show (b-d)*C ≤ n by rwa [Nat.mul_comm])
      omega
    intro i hi hJ
    constructor
    · intro a b h1 h2
      exact haux (le_of_not_gt fun h => hJ (mem_union_left _ (mem_filter.mpr
        ⟨mem_range.mpr hi,a,b,h1,h2,h⟩)))
    intro a b h1
    exact haux (le_of_not_gt fun h => hJ (mem_union_right _ (mem_filter.mpr
      ⟨mem_range.mpr hi,a,b,h1,h⟩)))

  exact fun _ hc => uniform_bands hc

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem main : H1 → H2 → OMA.R_oeis_a354727_c2_R2_H1_R1.H1 := by
  intro hh ho
  let x (i : ℕ) := (terms i).headD 0
  let asc (i : ℕ) := x i < x (i+1)
  let U (n : ℕ) := ((range n).filter asc).card
  let D (n : ℕ) := ((range n).filter fun i => ¬asc i).card
  let drop (i : ℕ) := x i - x (i+1)
  let rise (i : ℕ) := x (i+1) - x i
  have ud (n : ℕ) : U n + D n = n := by
    simpa only [U,D,card_range] using card_filter_add_card_filter_not (s := range n) asc

  have ustep {n : ℕ} (h : asc n) : U (n+1) = U n + 1 := by
    unfold U
    rw [range_add_one, filter_insert, if_pos h, card_insert_of_notMem]
    simp

  have dstep {n : ℕ} (h : ¬asc n) : D (n+1) = D n + 1 := by
    unfold D
    rw [range_add_one, filter_insert, if_pos h, card_insert_of_notMem]
    simp

  have uMono : Monotone U := fun _ _ h =>
    card_le_card (filter_subset_filter _ (range_mono h))

  have dMono : Monotone D := fun _ _ h =>
    card_le_card (filter_subset_filter _ (range_mono h))

  have fresh (i : ℕ) : ((x (i+1) : ℤ) - x i) ∉ diffs (terms i) := by
    let S := {v : ℕ | 0 < v ∧ v ∉ terms i ∧ 1 < Nat.gcd v (x i) ∧
      (v : ℤ) - x i ∉ diffs (terms i)}
    have he : x (i+1) = sInf S := rfl
    have hm : x (i+1) ∈ S := by
      rw [he]
      apply Nat.sInf_mem
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty.mp h,Nat.sInf_empty] at he
      exact (zero_lt_one.trans (large (i+1))).ne he.symm
    exact hm.2.2.2

  have diff_mem {i j : ℕ} (h : i < j) :
      ((x (i+1) : ℤ) - x i) ∈ diffs (terms j) := by
    have step (k : ℕ) : diffs (terms (k+1)) =
        ((x (k+1) : ℤ) - x k) :: diffs (terms k) := by
      have hn : terms k ≠ [] := by cases k <;> simp [terms]
      have aux (m : ℕ) (l : List ℕ) (h : l ≠ []) :
          diffs (m :: l) = ((m : ℤ) - l.headD 0) :: diffs l := by
        cases l with
        | nil => contradiction
        | cons => rfl
      rw [terms,aux _ _ hn]
      rfl
    induction j, h using Nat.le_induction with
    | base => rw [step]; exact List.mem_cons_self ..
    | succ j _ ih => rw [step]; exact List.mem_cons_of_mem _ ih

  have rise_inj {i j : ℕ} (hi : asc i) (hj : asc j)
      (he : rise i = rise j) : i = j := by
    have heq : (x (i+1) : ℤ) - x i = (x (j+1) : ℤ) - x j := by
      unfold rise at he
      unfold asc at hi hj
      omega
    rcases lt_trichotomy i j with h | h | h
    · exact False.elim (fresh j (heq ▸ diff_mem h))
    · exact h
    · exact False.elim (fresh i (heq.symm ▸ diff_mem h))

  let vals (n : ℕ) := (range (n+1)).image x
  let downs (n : ℕ) := ((range n).filter fun i => ¬asc i).image drop
  let ups (n : ℕ) := ((range n).filter asc).image rise
  have vals_mono : Monotone vals := fun _ _ h =>
    image_mono x (range_mono (Nat.succ_le_succ h))

  let interval_count (F : Finset ℕ) (a b : ℕ) := (F.filter (fun z => a < z ∧ z ≤ b)).card

  let band_cost (i a b : ℕ) :=
    a + interval_count (vals i) a b + interval_count (downs i) (x i-b) (x i-a)

  let up_cost (i a b : ℕ) :=
    a + interval_count (vals i) (x i+a) (x i+b) + interval_count (ups i) a b

  let all_costs (i e : ℕ) : Prop :=
    (∀ a b, b ≤ x i → b ≤ x (i+1) → b ≤ band_cost i a b + e) ∧
    (∀ a b, b ≤ rise i → b ≤ up_cost i a b + e)

  have uniform_bands {C : ℕ} (hc : 0 < C) :
      ∃ B : ℕ, ∀ n ≥ B, ∃ J : Finset ℕ, C*J.card ≤ n ∧
        ∀ i < n, i ∉ J → all_costs i (n/C) := intervals C hc

  let gaps (n t : ℕ) := Icc 1 t \ vals n

  let prefixVacancies : Prop := ∀ C : ℕ, 0 < C → ∃ L : ℕ, 0 < L ∧ ∃ B : ℕ,
    ∀ n ≥ B, ∀ i ≤ n, ∀ a b : ℕ, n ≤ C*(b-a) →
      L*((b-a) - interval_count (vals i) a b) ≤ n → C*(gaps i a).card ≤ n

  let jumpVacancies : Prop := ∀ C : ℕ, 0 < C → ∃ R : ℕ, 0 < R ∧
    ∀ L : ℕ, 0 < L → ∃ B : ℕ, ∀ n ≥ B, ∀ i ≤ n, ∀ F : Finset ℕ,
      F = ups i ∨ F = downs i → ∃ a b : ℕ, b ≤ F.card + n/C ∧
        n ≤ R*(b-a) ∧ L*interval_count F a b ≤ n

  let halfSigns : Prop := ∀ C : ℕ, ∃ B : ℕ, ∀ n ≥ B, C*(2*U n - n) ≤ n

  have urank_bound (n : ℕ) :
      2 * (∑ i ∈ (range n).filter asc, U i) ≤ U n * U n := by
    let s := (range n).filter asc
    have hl {i j : ℕ} (hi : i ∈ s) (hij : i < j) : U i < U j := by
      have := ustep (mem_filter.mp hi).2
      have := uMono (show i+1 ≤ j from hij)
      omega
    have hin : Set.InjOn U (s : Set ℕ) := by
      intro i hi j hj h
      rcases lt_trichotomy i j with hh | hh | hh
      · exact False.elim ((hl hi hh).ne h)
      · exact hh
      · exact False.elim ((hl hj hh).ne h.symm)
    have hsub : s.image U ⊆ range (U n) := by
      intro v hv
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
      exact mem_range.mpr (hl hi (mem_range.mp (mem_filter.mp hi).1))
    have hh := sum_le_sum_of_subset_of_nonneg (f := fun i : ℕ => i) hsub
      (by intros; exact Nat.zero_le _)
    rw [sum_image hin] at hh
    rw [Nat.mul_comm 2]
    exact (Nat.mul_le_mul_right 2 hh).trans
      ((le_of_eq (sum_range_id_mul_two _)).trans (Nat.mul_le_mul_left _ (Nat.sub_le ..)))

  have rankD (i : ℕ) : D (i+1) = D i + if asc i then 0 else 1 := by
    by_cases h : asc i
    · have := ustep h
      have h1 := ud i
      have h2 := ud (i+1)
      rw [if_pos h]
      omega
    rw [if_neg h,dstep h]

  let consecutiveU (n : ℕ) := (range n).filter (fun i => asc i ∧ asc (i+1))
  let consecutiveD (n : ℕ) := (range n).filter (fun i => ¬asc i ∧ ¬asc (i+1))

  have sign_pairs (n : ℕ) :
      2*U n + (consecutiveD n).card + (if asc n then 1 else 0) =
      n + (consecutiveU n).card + (if asc 0 then 1 else 0) := by
    induction n with
    | zero => simp [U,consecutiveU,consecutiveD]
    | succ n ih =>
      have h1 := rankD n
      have h2 := ud n
      have h3 := ud (n+1)
      have hu : (consecutiveU (n+1)).card =
          (consecutiveU n).card + if asc n ∧ asc (n+1) then 1 else 0 := by
        unfold consecutiveU
        rw [range_add_one,filter_insert]
        split
        · rw [card_insert_of_notMem (by simp)]
        · simp
      have hd : (consecutiveD (n+1)).card =
          (consecutiveD n).card + if ¬asc n ∧ ¬asc (n+1) then 1 else 0 := by
        unfold consecutiveD
        rw [range_add_one,filter_insert]
        split
        · rw [card_insert_of_notMem (by simp)]
        · simp
      by_cases ha : asc n <;> by_cases hb : asc (n+1) <;>
        simp only [ha,hb,not_true_eq_false,not_false_eq_true,if_true,if_false,
          true_and,false_and] at hu hd h1 ih ⊢ <;> omega

  have sign_mass {n b : ℕ} (hb : b ≤ n) :
      2*U n + b ≤ n + 2*U b +
        ((consecutiveU n) \ (consecutiveU b)).card + 1 := by
    have h := sign_pairs n
    have h' := sign_pairs b
    have hle : consecutiveU b ⊆ consecutiveU n :=
      filter_subset_filter _ (range_mono hb)
    have hd : (consecutiveD b).card ≤ (consecutiveD n).card :=
      card_le_card (filter_subset_filter _ (range_mono hb))
    rw [card_sdiff_of_subset hle]
    split at h <;> split at h' <;> omega

  have excess_interval {n e : ℕ} (he : 0 < e) (h : n+60*e < 2*U n) :
      ∃ b ≤ n, (∀ i, b < i → i ≤ n → i+30*e < 2*U i) ∧
        27*e < ((consecutiveU n) \ (consecutiveU (b+1))).card := by
    let A := (range (n+1)).filter fun i => 2*U i ≤ i+30*e
    have h0 : 0 ∈ A := mem_filter.mpr ⟨mem_range.mpr (by omega),by simp [U]⟩
    let b := A.max' ⟨0,h0⟩
    obtain ⟨hb,hb'⟩ := mem_filter.mp (show b ∈ A from max'_mem ..)
    have hbn := mem_range.mp hb
    have hlt : b < n := by
      by_contra! hn
      have : b = n := by omega
      rw [this] at hb'
      omega
    refine ⟨b,hlt.le,?_,?_⟩
    · intro i hi hin
      by_contra! hx
      exact not_le.mpr hi (show i ≤ b from
        le_max' A i (mem_filter.mpr ⟨mem_range.mpr (by omega),hx⟩))
    have h1 := sign_mass (show b+1 ≤ n by omega)
    have h2 : D b ≤ D (b+1) := dMono (Nat.le_succ b)
    have h3 := ud b
    have h4 := ud (b+1)
    omega

  /- In a short cell, the first such row accounts for all later fresh origins. -/
  have gap_bucket {e b : ℕ} (A : Finset ℕ) (r : ℕ)
      (ha : ∀ i ∈ A, r ≤ x i ∧ x i ≤ r+b ∧ (gaps (i+1) (x i+b)).card ≤ e) :
      A.card ≤ e + 2 := by
    by_cases h : A.Nonempty
    · let i := A.min' h
      have hi : i ∈ A := min'_mem _ _
      obtain ⟨hri,_,hg⟩ := ha i hi
      have hs : ((A.erase i).erase (i+1)).image x ⊆ gaps (i+1) (x i+b) := by
        intro z hz
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
        obtain ⟨hne',hj⟩ := mem_erase.mp hj
        obtain ⟨hne,hj⟩ := mem_erase.mp hj
        have hij : i ≤ j := min'_le _ _ hj
        have hx := (ha j hj).2.1
        refine mem_sdiff.mpr ⟨mem_Icc.mpr ⟨(large _).le,by omega⟩,?_⟩
        intro hv
        obtain ⟨k,hk,hkj⟩ := mem_image.mp hv
        have hk' := mem_range.mp hk
        have hkj' := inj hkj
        omega
      have hz := (card_le_card hs).trans hg
      rw [card_image_of_injective _ inj] at hz
      have ht := card_erase_add_one hi
      by_cases h' : i+1 ∈ A.erase i
      · have := card_erase_add_one h'
        omega
      rw [erase_eq_of_notMem h'] at hz
      omega
    simp [not_nonempty_iff_eq_empty.mp h]

  have gap_grid {n k b e : ℕ} (hb : 0 < b) :
      ∃ W : Finset ℕ, W.card ≤ (k+1)*(e+2) ∧
        ∀ i < n, i ∉ W → x i ≤ k*b → e < (gaps (i+1) (x i+b)).card := by
    let F := fun a => (range n).filter (fun i => a*b ≤ x i ∧ x i ≤ a*b+b ∧
      (gaps (i+1) (x i+b)).card ≤ e)
    have hf (a : ℕ) : (F a).card ≤ e+2 :=
      gap_bucket (F a) (a*b) (fun _ hi => (mem_filter.mp hi).2)
    have hcard := card_biUnion_le_card_mul (range (k+1)) F (e+2) (fun i _ => hf i)
    rw [card_range] at hcard
    refine ⟨(range (k+1)).biUnion F,hcard,?_⟩
    intro i hi hw hx
    by_contra! hg
    have hk : x i / b ≤ k := (Nat.div_le_div_right hx).trans (Nat.mul_div_cancel k hb).le
    have h1 := Nat.div_mul_le_self (x i) b
    have h2 : x i < x i / b * b + b := by
      have h3 := Nat.lt_mul_div_succ (x i) hb
      rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm b] at h3
      exact h3
    exact hw (mem_biUnion.mpr ⟨x i/b,mem_range.mpr (by omega),
      mem_filter.mpr ⟨mem_range.mpr hi,h1,h2.le,hg⟩⟩)

  /- A nearly filled interval implies few earlier vacancies under H1. -/
  have ic_subset {a b c d : ℕ} (F : Finset ℕ) (h1 : a ≤ c) (h2 : d ≤ b) :
      interval_count F c d ≤ interval_count F a b := by
    apply card_le_card
    intro z hz
    obtain ⟨hz,hcz,hzd⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨hz,lt_of_le_of_lt h1 hcz,hzd.trans h2⟩

  have short_gap {n i j a b L K s q z : ℕ}
      (hp : ∀ t ≤ n, ∀ c d : ℕ, n ≤ K*(d-c) →
        L*((d-c) - interval_count (vals t) c d) ≤ n → K*(gaps t c).card ≤ n)
      (hK : 0 < K) (hL : 2*L ≤ q) (hj : j ≤ n) (hji : j ≤ i+1)
      (hc : x i+s ≤ a) (hw : n ≤ K*(b-a))
      (hz : q*z ≤ n) (h : b ≤ a + interval_count (vals j) a b + z + n/q) :
      (gaps (i+1) (x i+s)).card ≤ n/K := by
    have h0 : L*((b-a) - interval_count (vals j) a b) ≤ n := by
      have hq := Nat.zero_le (n/q)
      have h1 := Nat.mul_le_mul_left L (show
          (b-a) - interval_count (vals j) a b ≤ z+n/q by omega)
      have h2 := (Nat.mul_le_mul_right z hL).trans hz
      have h3 := (Nat.mul_le_mul_right (n/q) hL).trans (Nat.mul_div_le n q)
      rw [Nat.mul_assoc] at h2 h3
      rw [Nat.mul_add] at h1
      omega
    have hg := hp j hj a b hw h0
    have hsub : gaps (i+1) (x i+s) ⊆ gaps j a := by
      intro u hu
      obtain ⟨hu,hne⟩ := mem_sdiff.mp hu
      obtain ⟨h1,h2⟩ := mem_Icc.mp hu
      exact mem_sdiff.mpr ⟨mem_Icc.mpr ⟨h1,h2.trans hc⟩,fun h' => hne (vals_mono hji h')⟩
    apply le_trans (card_le_card hsub)
    apply (Nat.le_div_iff_mul_le hK).mpr
    rwa [Nat.mul_comm]

  have asc_small {i n e : ℕ} (hi : i < n) (he : e ≤ n)
      (ha : asc i) (h : all_costs i e) : x i ≤ 3*n := by
    have h1 := h.1 0 (x i) le_rfl ha.le
    have h2 : interval_count (vals i) 0 (x i) ≤ i+1 := (card_filter_le ..).trans
      (card_image_le.trans (le_of_eq (card_range _)))
    have h3 : interval_count (downs i) (x i-x i) (x i-0) ≤ i :=
      (card_filter_le ..).trans (card_image_le.trans
        ((card_filter_le ..).trans (le_of_eq (card_range _))))
    unfold band_cost at h1
    omega

  /- Use a direct translate for the first rise, and a reflection for a second rise. -/
  let clear_before (n K L : ℕ) : Prop :=
    ∀ t ≤ n, ∀ a b : ℕ, n ≤ K*(b-a) →
      L*((b-a) - interval_count (vals t) a b) ≤ n → K*(gaps t a).card ≤ n

  let thin_jump (n C R q : ℕ) (F : Finset ℕ) : Prop :=
    ∃ a b : ℕ, b ≤ F.card + n/C ∧ n ≤ R*(b-a) ∧ q*interval_count F a b ≤ n

  have shrink_width {n K R s a b : ℕ} (hR : 0 < R) (hk : 2*R ≤ K)
      (hs : 4*R*s ≤ n) (hw : n ≤ R*(b-a)) :
      s ≤ b-a ∧ n ≤ K*(b-(a+s)) := by
    have h1 : 4*s ≤ b-a := Nat.le_of_mul_le_mul_left
      (show R*(4*s) ≤ R*(b-a) by rw [Nat.mul_left_comm,← Nat.mul_assoc]; exact hs.trans hw) hR
    have h2 : b-a ≤ 2*(b-(a+s)) := by omega
    refine ⟨by omega, hw.trans ?_⟩
    have h3 := Nat.mul_le_mul_left R h2
    rw [Nat.mul_left_comm,← Nat.mul_assoc] at h3
    exact h3.trans (Nat.mul_le_mul_right _ hk)

  have rise_limit {n i K L C R q s : ℕ} (hp : clear_before n K L)
      (hK : 0 < K) (hr : 0 < R) (hk : 2*R ≤ K)
      (hs : 4*R*s ≤ n) (hl : 2*L ≤ q) (hi : i < n)
      (h : all_costs i (n/q)) (hg : n/K < (gaps (i+1) (x i+s)).card)
      (hu : thin_jump n C R q (ups i)) : rise i ≤ U i+n/C := by
    by_contra! hbig
    obtain ⟨a,b,hb,hw,hz⟩ := hu
    have hc : (ups i).card ≤ U i := card_image_le
    have hab : b ≤ rise i := by omega
    have h1 := h.2 (a+s) b hab
    have h2 := shrink_width hr hk hs hw
    apply not_le.mpr hg
    refine short_gap (j := i) (a := x i+(a+s)) (b := x i+b) hp hK hl hi.le
      (by omega) (by omega) ?_ hz ?_
    · rw [Nat.add_sub_add_left]
      exact h2.2
    have h3 := ic_subset (ups i) (show a ≤ a+s by omega) (le_refl b)
    unfold up_cost at h1
    omega

  have second_rise_limit {n i K L C R q s : ℕ} (hp : clear_before n K L)
      (hK : 0 < K) (hr : 0 < R) (hk : 2*R ≤ K)
      (hs : 4*R*s ≤ n) (hl : 2*L ≤ q) (hi : i < n)
      (h : all_costs (i+1) (n/q)) (hg : n/K < (gaps (i+1) (x i+s)).card)
      (ha : asc i) (ha' : asc (i+1)) (hd : thin_jump n C R q (downs (i+1))) :
      rise i ≤ D i+n/C := by
    by_contra! hbig
    obtain ⟨a,b,hb,hw,hz⟩ := hd
    have hc : (downs (i+1)).card ≤ D (i+1) := card_image_le
    have hrank := rankD i
    rw [if_pos ha] at hrank
    have hab : b ≤ rise i := by omega
    unfold rise at hab
    have h2 := shrink_width hr hk hs hw
    have h3 : x i < x (i+1) := ha
    have h4 : x (i+1) < x (i+1+1) := ha'
    let v := x (i+1)
    have h5 : b ≤ v := by unfold v; omega
    have hs' : a+s ≤ b := by
      by_cases hh : a ≤ b
      · omega
      have hn : b-a = 0 := by omega
      rw [hn,Nat.mul_zero] at hw
      omega
    have h1 := h.1 (v-(b-s)) (v-a) (Nat.sub_le ..) ((Nat.sub_le ..).trans h4.le)
    apply not_le.mpr hg
    refine short_gap (j := i+1) (a := v-(b-s)) (b := v-a) hp hK hl hi
      le_rfl (by unfold v; omega) ?_ hz ?_
    · rw [show v-a-(v-(b-s)) = b-(a+s) by omega]
      exact h2.2
    unfold band_cost at h1
    change v-a ≤ v-(b-s) + interval_count (vals (i+1)) (v-(b-s)) (v-a) +
      interval_count (downs (i+1)) (v-(v-a)) (v-(v-(b-s))) + n/q at h1
    have h6 := ic_subset (downs (i+1)) (show a ≤ v-(v-a) by omega)
      (show v-(v-(b-s)) ≤ b by omega)
    omega

  /- Choose the widths first, then the two vacancy tolerances. -/
  have grid_loss {q K k C n : ℕ} {J W : Finset ℕ} (hc : 0 < C)
      (hq : 6*C ≤ q) (hk : 6*C*(k+1) ≤ K) (hn : K ≤ n)
      (hj : q*J.card ≤ n) (hw : W.card ≤ (k+1)*(n/K+2)) :
      C*(J ∪ J.image (·-1) ∪ {n-1} ∪ W).card ≤ n := by
    have hk' : 6*C ≤ K :=
      (show 6*C ≤ 6*C*(k+1) by rw [Nat.mul_add,Nat.mul_one]; omega).trans hk
    have hK : 0 < K := by omega
    have h1 := (Nat.mul_le_mul_right J.card hq).trans hj
    have h2 : 6*C*(k+1)*(n/K) ≤ n :=
      (Nat.mul_le_mul_right _ hk).trans (Nat.mul_div_le n K)
    have h3 : 6*C*W.card ≤ 3*n := by
      refine le_trans (Nat.mul_le_mul_left _ hw) ?_
      rw [← Nat.mul_assoc,Nat.mul_add,Nat.mul_two]
      omega
    have h4 : (J ∪ J.image (·-1) ∪ {n-1} ∪ W).card ≤ J.card+J.card+1+W.card :=
      (card_union_le ..).trans (Nat.add_le_add_right
        ((card_union_le ..).trans (Nat.add_le_add
          ((card_union_le ..).trans (Nat.add_le_add_left card_image_le _)) (by simp))) _)
    refine le_trans (Nat.mul_le_mul_left _ h4) ?_
    simp only [Nat.mul_add,Nat.mul_one]
    rw [Nat.mul_assoc] at h1 h3
    omega

  let rankCaps (i e : ℕ) : Prop :=
    asc i → rise i ≤ U i+e ∧ (asc (i+1) → rise i ≤ D i+e)

  have regular_rises (hh : prefixVacancies) (ho : jumpVacancies) {C : ℕ} (hc : 0 < C) :
      ∃ B : ℕ, ∀ n ≥ B, ∃ A : Finset ℕ, A.card ≤ n/C ∧
        ∀ i < n, i ∉ A → rankCaps i (n/C) := by
    obtain ⟨R,hr,hR⟩ := ho C hc
    let k := 24*R
    let K := 6*C*(k+1)+2*R
    have hK : 0 < K := by unfold K; omega
    have hk : 2*R ≤ K := by unfold K; omega
    obtain ⟨L,hl,P,hP⟩ := hh K hK
    let q := 6*C+2*L
    have hq : 0 < q := by unfold q; omega
    have hq' : 2*L ≤ q := by unfold q; omega
    obtain ⟨Q,hQ⟩ := hR q hq
    obtain ⟨T,hT⟩ := uniform_bands hq
    refine ⟨P+Q+T+K+4*R,?_⟩
    intro n hn
    have hp : clear_before n K L := hP n (by omega)
    have hu : ∀ i ≤ n, thin_jump n C R q (ups i) := fun i hi =>
      hQ n (by omega) i hi _ (Or.inl rfl)
    have hd : ∀ i ≤ n, thin_jump n C R q (downs i) := fun i hi =>
      hQ n (by omega) i hi _ (Or.inr rfl)
    obtain ⟨J,hj,hJ⟩ := hT n (by omega)
    let s := n/(4*R)
    have hs : 0 < s := Nat.div_pos (by omega) (by omega)
    have hs' : 4*R*s ≤ n := Nat.mul_div_le _ _
    have hs'' : 3*n ≤ k*s := by
      have h1 : n < 4*R*(s+1) := Nat.lt_mul_div_succ _ (by omega)
      have h2 := Nat.mul_le_mul_left (4*R) (show s+1 ≤ 2*s by omega)
      rw [Nat.mul_left_comm,Nat.mul_assoc 4 R s] at h2
      unfold k
      rw [Nat.mul_assoc]
      omega
    obtain ⟨W,hw,hW⟩ := gap_grid (n := n) (k := k) (e := n/K) hs
    have ha := grid_loss hc (show 6*C ≤ q by unfold q; omega)
      (show 6*C*(k+1) ≤ K by unfold K; omega) (by omega) hj hw
    refine ⟨J ∪ J.image (·-1) ∪ {n-1} ∪ W,
      (Nat.le_div_iff_mul_le hc).mpr (by rwa [Nat.mul_comm]),?_⟩
    intro i hi hA ha
    simp only [mem_union,mem_singleton,not_or] at hA
    obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := hA
    have h := hJ i hi h1
    have h' := hJ (i+1) (by omega) (fun h' => h2 (mem_image.mpr ⟨i+1,h',rfl⟩))
    have hg := hW i hi h4 ((asc_small hi (Nat.div_le_self ..) ha h).trans hs'')
    exact ⟨rise_limit hp hK hr hk hs' hq' hi h hg (hu i hi.le),
      fun ha' => second_rise_limit hp hK hr hk hs' hq' hi h' hg ha ha' (hd (i+1) hi)⟩

  /- Charge every excess pair to a deficit in the triangular sum. -/
  have rank_discrepancy {n s e : ℕ} {J L : Finset ℕ} (hj : J.card ≤ s)
      (h : ∀ i < n, i ∉ J → rankCaps i s)
      (hl : ∀ i ∈ L, i < n ∧ asc i ∧ asc (i+1) ∧ i+30*e < 2*U i) :
      30*e*(L \ J).card ≤ 2*s*n + n := by
    let G := (range n).filter asc \ J
    have hG : G ⊆ (range n).filter asc := sdiff_subset
    have hsub : L \ J ⊆ G := by
      intro i hi
      obtain ⟨h1,h2⟩ := mem_sdiff.mp hi
      obtain ⟨h3,h4,_⟩ := hl i h1
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_range.mpr h3,h4⟩,h2⟩
    have h1 : (∑ i ∈ G, (rise i + if i ∈ L \ J then 30*e else 0)) ≤
        (∑ i ∈ G, (U i+s)) := by
      apply sum_le_sum
      intro i hi
      obtain ⟨hi,hni⟩ := mem_sdiff.mp hi
      obtain ⟨hi,ha⟩ := mem_filter.mp hi
      obtain ⟨hu,hd⟩ := h i (mem_range.mp hi) hni ha
      by_cases ht : i ∈ L \ J
      · rw [if_pos ht]
        obtain ⟨_,_,ha',hh⟩ := hl i (mem_sdiff.mp ht).1
        have := hd ha'
        have := ud i
        omega
      rw [if_neg ht,add_zero]
      exact hu
    rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hsub,
      sum_const,smul_eq_mul,sum_add_distrib,sum_const,smul_eq_mul] at h1
    have h2 : 2*(∑ i ∈ G, U i) ≤ U n*U n :=
      (Nat.mul_le_mul_left _ (sum_le_sum_of_subset_of_nonneg hG (by intros; exact Nat.zero_le _))).trans
        (urank_bound n)
    have h2' : Set.InjOn rise (G : Set ℕ) := by
      intro i hi j hj he
      exact rise_inj (mem_filter.mp (hG hi)).2 (mem_filter.mp (hG hj)).2 he
    have h3 := sum_card_lower (G.image rise)
    rw [sum_image h2',card_image_of_injOn h2'] at h3
    have h4 : G.card ≤ U n := card_le_card hG
    have h5 : U n ≤ G.card+s := by
      have he : G.card + (((range n).filter asc) ∩ J).card = U n :=
        card_sdiff_add_card_inter _ _
      have := (card_le_card (inter_subset_right (s₁ := (range n).filter asc))).trans hj
      omega
    have h6 : U n ≤ n := by have := ud n; omega
    have h7 : U n*U n ≤ G.card*G.card+2*s*n := by
      nlinarith only [Nat.mul_le_mul_right (U n) h5,Nat.mul_le_mul_left G.card h5,
        Nat.mul_le_mul_right s h6,Nat.mul_le_mul_left s (h4.trans h6)]
    nlinarith only [h1,h2,h3,h4,h6,h7,Nat.mul_le_mul_right s (h4.trans h6),
      Nat.zero_le n]

  /- Apply the charge after the last row with small sign excess. -/
  have finite_signs {n s e : ℕ} {J : Finset ℕ} (hs : 1 ≤ s) (he : s ≤ e)
      (ht : s*n ≤ 4*e*e) (hj : J.card ≤ s) (h : ∀ i < n, i ∉ J → rankCaps i s) :
      2*U n ≤ n + 60*e := by
    by_contra! hbad
    obtain ⟨b,_,hb,hm⟩ := excess_interval (by omega : 0 < e) hbad
    let L := consecutiveU n \ consecutiveU (b+1)
    have hl : ∀ i ∈ L, i < n ∧ asc i ∧ asc (i+1) ∧ i+30*e < 2*U i := by
      intro i hi
      obtain ⟨hi,h1⟩ := mem_sdiff.mp hi
      obtain ⟨hi,ha,ha'⟩ := mem_filter.mp hi
      have hin := mem_range.mp hi
      have hbi : b < i := by
        by_contra! h'
        exact h1 (mem_filter.mpr ⟨mem_range.mpr (by omega),ha,ha'⟩)
      exact ⟨hin,ha,ha',hb i hbi hin.le⟩
    have h1 := rank_discrepancy hj h hl
    have h2 : e ≤ (L \ J).card := by
      change 27*e < L.card at hm
      have := card_sdiff_add_card_inter L J
      have := (card_le_card (inter_subset_right (s₁ := L))).trans hj
      omega
    have h3 : 30*e*e ≤ 2*s*n+n := (Nat.mul_le_mul_left _ h2).trans h1
    have h4 := Nat.mul_le_mul_right n hs
    nlinarith only [h3,h4,ht,hs,he]

  have sign_criterion (hh : prefixVacancies) (ho : jumpVacancies) : halfSigns := by
    intro C
    let K := 60*C+1
    have hK : 1 ≤ K := by unfold K; omega
    have hk : 0 < K*K := Nat.mul_pos hK hK
    obtain ⟨B,hB⟩ := regular_rises hh ho hk
    refine ⟨B+K*K,?_⟩
    intro n hn
    obtain ⟨J,hj,h⟩ := hB n (by omega)
    let e := n/K
    let s := n/(K*K)
    have hs : 1 ≤ s := (Nat.le_div_iff_mul_le hk).mpr (by omega)
    have he : s ≤ e := Nat.div_le_div_left (by nlinarith only [hK]) hK
    have h1 : n < K*(e+1) := Nat.lt_mul_div_succ _ hK
    have h2 : n ≤ K*(2*e) := h1.le.trans (Nat.mul_le_mul_left _ (by omega))
    have h3 : K*K*s ≤ n := Nat.mul_div_le ..
    have ht : s*n ≤ 4*e*e := by
      apply Nat.le_of_mul_le_mul_left _ hk
      nlinarith only [Nat.mul_le_mul_right n h3,Nat.mul_le_mul h2 h2]
    have h4 := finite_signs hs he ht hj h
    have h5 : K*e ≤ n := Nat.mul_div_le ..
    refine le_trans (Nat.mul_le_mul_left C (show 2*U n-n ≤ 60*e by omega)) ?_
    unfold K at h5
    nlinarith only [h5,Nat.zero_le e]

  unfold H1 at hh
  unfold H2 at ho
  simp only [x_eq] at hh ho
  unfold OMA.R_oeis_a354727_c2_R2_H1_R1.H1
  simp only [x_eq]
  exact sign_criterion hh ho

end OMA.R_oeis_a354727_c2_R2_H1_R1_H1_R1
