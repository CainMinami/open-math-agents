import OMAReductions.R_oeis_a354727_c2_R2

-- Credit: @al5ar8
/-!
# A354727. A sign count and the order of downward jump sizes

Use x(i) = a(i+2). The first condition concerns the order of the signs only
through their total count. The second asks for a subquadratic number of
inversions among the magnitudes of negative jumps. Neither condition involves
any threshold on label size. Both conditions remain open.

First prove two unconditional counting tools. Most drop landings have at most
as many holes below them as there are earlier larger drops, up to sublinear
error. Also, many unused shifts t applied to many sources s force almost as
many outputs s+t, even when only pairs with gcd(s,t)>1 are used.

Under the hypotheses, almost every drop lands above a nearly complete
interval. After discarding a small exceptional set, landings are nearly
ordered and peaks exceed 1.1 times their index up to a small error.
Consecutive drops are rare, forcing near-alternation. One oversized drop
would force many small positive jumps to stay unused for a long interval.
Translating late low labels by these steps gives earlier labels, necessarily
among earlier peaks or exceptions. There are too few such peaks by the
lower bound on their heights. Thus almost every drop through N satisfies
2000*d(i) ≤ 1000*i + N. Counting early peaks and all low labels now
shows that the interval through 751*N/1000 is occupied up to sublinear
error. Grouping the late sources geometrically proves R2.H1.

The arithmetic arguments adapt earlier proofs by @al5ar8 in #424112,
#424215 and #424258. The prefix results are from R2 by @al5ar8, which
credits @YutaViriato and @csjune.
-/

namespace OMA.R_oeis_a354727_c2_R2_H1_R1

open Finset OMA.S_oeis_a354727_c2 OMA.R_oeis_a354727_c2_R2

/-- The number of rises exceeds half the number of steps by at most o(n). -/
def H1 : Prop :=
  let v := fun i => a (i+2)
  ∀ C : ℕ, ∃ B : ℕ, ∀ n ≥ B,
    C*(2*((range n).filter (fun i => v i < v (i+1))).card - n) ≤ n

/-- There are o(n²) inversions in the list of downward magnitudes.
A rise has zero downward magnitude and contributes no final index. -/
def H2 : Prop :=
  let v := fun i => a (i+2)
  let d := fun i => v i - v (i+1)
  ∀ C : ℕ, ∃ B : ℕ, ∀ n ≥ B,
    C*(∑ i ∈ range n, if v i < v (i+1) then 0 else
      ((range i).filter (fun j => d i < d j)).card) ≤ n*n

theorem mark_count (n s : ℕ) (hs : 0 < s) (f : ℕ → ℕ)
    (h : ∑ i ∈ range n, f i ≤ s*s) :
    ((range n).filter fun i => s < f i).card ≤ s := by
  let L := (range n).filter fun i => s < f i
  have h1 : L.card*s ≤ ∑ i ∈ range n, f i := by
    calc
      _ = ∑ _i ∈ L, s := by rw [sum_const,smul_eq_mul]
      _ ≤ ∑ i ∈ L, f i := sum_le_sum fun _ hi => (mem_filter.mp hi).2.le
      _ ≤ _ := sum_le_sum_of_subset (filter_subset ..)
  exact Nat.le_of_mul_le_mul_right (h1.trans h) hs

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem arithmetic :
    let v := fun i => (terms i).headD 0
    let h := fun i => v i - ((range (i+1)).filter fun j => v j ≤ v i).card
    let d := fun i => v i - v (i+1)
    (∀ C : ℕ, ∃ N : ℕ, ∀ n ≥ N, ∃ e : ℕ, ∃ J : Finset ℕ,
      C*(e+1) ≤ n ∧ J.card ≤ e ∧ ∀ i < n, i ∉ J →
        v (i+1) ≤ 2*i+2*e+2 ∧
        (¬v i < v (i+1) → h (i+1) ≤ ((range i).filter (fun j => d i < d j)).card + e)) ∧
    (∀ C : ℕ, 0 < C → ∃ B : ℕ, ∀ n ≥ B, ∀ e : ℕ, n ≤ C*e → ∀ S T V : Finset ℕ,
      S ⊆ (range (n+1)).image v → T ⊆ Icc 1 n → V ⊆ (range (n+1)).image v →
      e < S.card → e < T.card →
      (∀ s ∈ S, ∀ t ∈ T, 1 < Nat.gcd t s → s+t ∈ V) →
      S.card ≤ V.card + 4*e) := by
  let x (i : ℕ) := (terms i).headD 0
  let asc (i : ℕ) := x i < x (i+1)
  let U (n : ℕ) := ((range n).filter asc).card
  let D (n : ℕ) := ((range n).filter fun i => ¬asc i).card
  let drop (i : ℕ) := x i - x (i+1)
  let rise (i : ℕ) := x (i+1) - x i
  let largeD (n s : ℕ) := ((range n).filter fun i => s < drop i).card
  let below (n t : ℕ) := ((range n).filter fun j => x j ≤ t).card
  let invs (i : ℕ) := ((range i).filter fun j => x i < x j).card
  let holes (i : ℕ) := x i - below (i+1) (x i)

  have ud (n : ℕ) : U n + D n = n := by
    simpa only [U,D,card_range] using card_filter_add_card_filter_not (s := range n) asc

  have largeD_le (n s : ℕ) : largeD n s ≤ D n := by
    apply card_le_card
    intro i hi
    obtain ⟨hr,hs⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hr,not_lt_of_ge (Nat.sub_pos_iff_lt.mp (Nat.zero_lt_of_lt hs)).le⟩

  have below_le (n t : ℕ) : below n t ≤ t := by
    let A := (range n).filter fun j => x j ≤ t
    have h : A.image x ⊆ Icc 1 t := by
      intro v hv
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
      exact mem_Icc.mpr ⟨(large j).le,(mem_filter.mp hj).2⟩
    have hh := card_le_card h
    rw [card_image_of_injective _ inj,Nat.card_Icc] at hh
    change A.card ≤ t
    omega

  have below_invs (i : ℕ) : below (i+1) (x i) + invs i = i+1 := by
    have h := card_filter_add_card_filter_not (s := range i) (fun j => x j ≤ x i)
    simp only [not_le,card_range] at h
    unfold below invs
    rw [range_add_one, filter_insert, if_pos le_rfl, card_insert_of_notMem]
    · omega
    simp

  have balance (i : ℕ) : holes i + (i+1) = x i + invs i := by
    have := below_le (i+1) (x i)
    have h := below_invs i
    unfold holes
    omega

  have holes_eq (i : ℕ) : holes i + below (i+1) (x i) = x i :=
    Nat.sub_add_cancel (below_le _ _)

  let Regular (e i : ℕ) : Prop :=
    (asc i → holes i ≤ D i + e ∧ holes (i+1) ≤ holes i + U i + e) ∧
    (¬asc i → holes (i+1) ≤ largeD i (drop i) + e)

  have reg_cap {e i : ℕ} (h : Regular e i) : holes (i+1) ≤ i + 2*e := by
    have := ud i
    by_cases ha : asc i
    · obtain ⟨h₁,h₂⟩ := h.1 ha
      omega
    have hh := h.2 ha
    have := largeD_le i (drop i)
    omega

  have reg_bound {e i : ℕ} (h : Regular e i) : x (i+1) ≤ 2*i+2*e+2 := by
    have := reg_cap h
    have := balance (i+1)
    omega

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

  let low (i : ℕ) := if asc i then i else i+1
  let seenLow (n i : ℕ) := vals (low i) ∩ (pool n).filter (fun v => v ≤ x (low i))
  let pastDeep (n i : ℕ) := downs i ∩ (pool n).filter (fun v => drop i < v)

  have low_bounds (i : ℕ) :
      i ≤ low i ∧ low i ≤ i+1 ∧ x (low i) ≤ x i ∧ x (low i) ≤ x (i+1) := by
    unfold low asc
    split <;> omega

  have low_envelopes {n e C : ℕ} (hn : 0 < n) (he : 0 < e) (hc : n ≤ C*e) :
      Envelope (pool n) n (3*e) (width C) (seenLow n) ∧
      Envelope (pool n) n (3*e) (width C) (pastDeep n) := by
    have h1 := env_chain hn he hc vals vals_mono (vals_sub n) low
      (fun i hi => (low_bounds i).2.1.trans hi)
    have h2 := env_chain hn he hc downs downs_mono (downs_sub n) id (fun _ hi => hi.le)
    exact ⟨env_two h1 (env_upper hn he hc (fun i => x (low i))),
      env_two h2 (env_lower hn he hc drop)⟩

  have seen_count (n i : ℕ) : (seenLow n i).card ≤ below (low i+1) (x (low i)) := by
    let A := (range (low i+1)).filter (fun j => x j ≤ x (low i))
    have hs : seenLow n i ⊆ A.image x := by
      intro v hv
      obtain ⟨hv,hh⟩ := mem_inter.mp hv
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
      exact mem_image_of_mem _ (mem_filter.mpr ⟨hj,(mem_filter.mp hh).2⟩)
    exact (card_le_card hs).trans card_image_le

  have deep_count (n i : ℕ) : (pastDeep n i).card ≤ largeD i (drop i) := by
    let A := (range i).filter (fun j => drop i < drop j)
    have hs : pastDeep n i ⊆ A.image drop := by
      intro v hv
      obtain ⟨hv,hh⟩ := mem_inter.mp hv
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
      exact mem_image_of_mem _ (mem_filter.mpr ⟨(mem_filter.mp hj).1,(mem_filter.mp hh).2⟩)
    exact (card_le_card hs).trans card_image_le

  have low_cover {i n p : ℕ} (hi : i < n) (hp : Nat.Prime p) (hx : p ∣ x i) :
      x (low i) ≤ p*(freq (seenLow n i) p + freq (pastDeep n i) p + 1) := by
    let V := (seenLow n i).filter fun v => p ∣ v
    let D' := (pastDeep n i).filter fun d => p ∣ d
    let W := D'.image (fun d => x i - d)
    obtain ⟨h1,h2,h3,h4⟩ := low_bounds i
    have hs : ((Icc 1 (x (low i)-1)).filter (fun t => p ∣ t)) ⊆ V ∪ W := by
      intro t ht
      obtain ⟨ht,hd⟩ := mem_filter.mp ht
      obtain ⟨hpos,hsm⟩ := mem_Icc.mp ht
      have hs : t < x (low i) := by omega
      rcases blocked hp hx hd hpos (hs.trans_le h4) with ht | ⟨hlt,ht⟩ | ⟨hlt,_⟩
      · have hw : t ∈ pool n := vals_sub _ (vals_mono hi.le ht)
        exact mem_union_left _ (mem_filter.mpr
          ⟨mem_inter.mpr ⟨vals_mono h1 ht,mem_filter.mpr ⟨hw,hs.le⟩⟩,hd⟩)
      · have hw : x i - t ∈ pool n := downs_sub _ (downs_mono hi.le ht)
        have hb : drop i < x i - t := by unfold drop; omega
        exact mem_union_right _ (mem_image.mpr ⟨x i-t,mem_filter.mpr
          ⟨mem_inter.mpr ⟨ht,mem_filter.mpr ⟨hw,hb⟩⟩,Nat.dvd_sub hx hd⟩,by omega⟩)
      · omega
    exact ceiling_mul hp.pos ((card_le_card hs).trans
      ((card_union_le ..).trans (Nat.add_le_add_left card_image_le _)))

  have low_compare {n e i p : ℕ} (hi : i < n) (hp : Nat.Prime p) (hx : p ∣ x i)
      (he : p ≤ e) (hs : p*freq (seenLow n i) p ≤ (seenLow n i).card + 4*e)
      (hd : p*freq (pastDeep n i) p ≤ (pastDeep n i).card + 4*e) :
      holes (low i) ≤ largeD i (drop i) + 9*e := by
    have h := low_cover hi hp hx
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_add] at h
    have h1 := seen_count n i
    have h2 := deep_count n i
    unfold holes
    omega

  have low_rare : ∀ C : ℕ, ∃ B : ℕ, ∀ n ≥ B,
      C * ((range n).filter (fun i =>
        C * ((range i).filter (fun j => a (i+2) - a (i+1+2) < a (j+2) - a (j+1+2))).card + n <
          C * (if a (i+2) < a (i+1+2) then
            a (i+2) - ((range (i+1)).filter (fun j => a (j+2) ≤ a (i+2))).card
            else a (i+1+2) - ((range (i+1+1)).filter (fun j => a (j+2) ≤ a (i+1+2))).card))).card
              ≤ n := by
    have h := sparse_excess seenLow pastDeep (fun i => largeD i (drop i))
      (fun i => holes (low i)) low_envelopes low_compare
    have he (i : ℕ) : holes (low i) = if asc i then holes i else holes (i+1) := by
      unfold low
      split <;> rfl
    simp only [he] at h
    simp only [x_eq]
    exact h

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

  let seenBetween (n i : ℕ) := cut n (vals i) (x i) (x (i+1))
  let smallUps (n i : ℕ) := ups i ∩ (pool n).filter (fun v => v ≤ rise i)
  let shortRises (i : ℕ) :=
    ((range i).filter (fun j => asc j ∧ rise j ≤ rise i)).card

  have up_envelopes {n e C : ℕ} (hn : 0 < n) (he : 0 < e) (hc : n ≤ C*e) :
      Envelope (pool n) n (3*e) (width C) (seenBetween n) ∧
      Envelope (pool n) n (3*e) (width C) (smallUps n) := by
    have hu := env_chain hn he hc ups ups_mono (ups_sub n) id (fun _ hi => hi.le)
    exact ⟨env_cut hn he hc vals vals_mono (vals_sub n) x (fun i => x (i+1)),
      env_two hu (env_upper hn he hc rise)⟩

  have between_count {n i : ℕ} (hi : i < n) (hr : asc i) :
      below (i+1) (x i) + (seenBetween n i).card ≤ below (i+1+1) (x (i+1)) := by
    let A := (range (i+1)).filter (fun j => x j ≤ x i)
    let B := (range (i+1)).filter (fun j => x i < x j ∧ x j ≤ x (i+1))
    let S := (range (i+1+1)).filter (fun j => x j ≤ x (i+1))
    have hs : seenBetween n i ⊆ B.image x := by
      intro v hv
      have h : vals i ⊆ pool n := (vals_mono hi.le).trans (vals_sub n)
      obtain ⟨hv,h1,h2⟩ := (mem_cut h).mp hv
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
      exact mem_image_of_mem _ (mem_filter.mpr ⟨hj,h1,h2⟩)
    have hdis : Disjoint A B := by
      apply disjoint_left.mpr
      intro j hj hj'
      exact (not_lt_of_ge (mem_filter.mp hj).2) (mem_filter.mp hj').2.1
    have hsub : A ∪ B ⊆ S := by
      intro j hj
      rcases mem_union.mp hj with hj | hj
      · obtain ⟨hj,h⟩ := mem_filter.mp hj
        exact mem_filter.mpr ⟨range_mono (Nat.le_succ _) hj,h.trans hr.le⟩
      obtain ⟨hj,_,h⟩ := mem_filter.mp hj
      exact mem_filter.mpr ⟨range_mono (Nat.le_succ _) hj,h⟩
    have h := card_le_card hsub
    rw [card_union_of_disjoint hdis] at h
    exact (Nat.add_le_add_left ((card_le_card hs).trans card_image_le) _).trans h

  have up_count (n i : ℕ) : (smallUps n i).card ≤ shortRises i := by
    let A := (range i).filter fun j => asc j ∧ rise j ≤ rise i
    have hs : smallUps n i ⊆ A.image rise := by
      intro v hv
      obtain ⟨hv,hh⟩ := mem_inter.mp hv
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
      obtain ⟨hj,ha⟩ := mem_filter.mp hj
      exact mem_image_of_mem _ (mem_filter.mpr ⟨hj,ha,(mem_filter.mp hh).2⟩)
    exact (card_le_card hs).trans card_image_le

  have short_le (i : ℕ) : shortRises i ≤ U i := by
    apply card_le_card
    intro j hj
    obtain ⟨hj,ha,_⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨hj,ha⟩

  have up_cover {i n p : ℕ} (hi : i < n) (hp : Nat.Prime p) (hx : p ∣ x i) :
      rise i ≤ p*(freq (seenBetween n i) p + freq (smallUps n i) p + 1) := by
    let V := (seenBetween n i).filter fun v => p ∣ v
    let R := (smallUps n i).filter fun d => p ∣ d
    let W := V.image (fun v => v - x i)
    have hs : ((Icc 1 (rise i-1)).filter (fun d => p ∣ d)) ⊆ W ∪ R := by
      intro d hd
      obtain ⟨hd,hp'⟩ := mem_filter.mp hd
      obtain ⟨hpos,hsm⟩ := mem_Icc.mp hd
      have hdx : p ∣ x i + d := dvd_add hx hp'
      have ht : x i+d < x (i+1) := by unfold rise at hsm; omega
      rcases blocked hp hx hdx (by omega) ht with hv | ⟨hlt,_⟩ | ⟨_,hu⟩
      · have hw : vals i ⊆ pool n := (vals_mono hi.le).trans (vals_sub n)
        exact mem_union_left _ (mem_image.mpr ⟨x i+d,
          mem_filter.mpr ⟨(mem_cut hw).mpr ⟨hv,by omega,ht.le⟩,hdx⟩,by omega⟩)
      · omega
      rw [Nat.add_sub_cancel_left] at hu
      have hw : ups i ⊆ pool n := (ups_mono hi.le).trans (ups_sub n)
      exact mem_union_right _ (mem_filter.mpr
        ⟨mem_inter.mpr ⟨hu,mem_filter.mpr ⟨hw hu,by omega⟩⟩,hp'⟩)
    exact ceiling_mul hp.pos ((card_le_card hs).trans
      ((card_union_le ..).trans (Nat.add_le_add_right card_image_le _)))

  have up_compare {n e i p : ℕ} (hi : i < n) (hp : Nat.Prime p) (hx : p ∣ x i)
      (he : p ≤ e) (hs : p*freq (seenBetween n i) p ≤ (seenBetween n i).card + 4*e)
      (hu : p*freq (smallUps n i) p ≤ (smallUps n i).card + 4*e) :
      (if asc i then holes (i+1) else 0) ≤ holes i + shortRises i + 9*e := by
    split
    · next hr =>
        have h := up_cover hi hp hx
        rw [Nat.mul_add,Nat.mul_one,Nat.mul_add] at h
        have h1 := between_count hi hr
        have h2 := up_count n i
        unfold holes
        unfold rise at h
        omega
    exact Nat.zero_le _

  have up_sparse : ∀ C : ℕ, ∃ B : ℕ, ∀ n ≥ B,
      C*((range n).filter (fun i => asc i ∧
          C*(holes i + U i) + n < C*holes (i+1))).card ≤ n := by
    have h := sparse_excess seenBetween smallUps (fun i => holes i + shortRises i)
      (fun i => if asc i then holes (i+1) else 0) up_envelopes up_compare
    intro C
    obtain ⟨B,hB⟩ := h C
    refine ⟨B,?_⟩
    intro n hn
    refine le_trans (Nat.mul_le_mul_left C (card_le_card ?_)) (hB n hn)
    intro i hi
    obtain ⟨hi,ha,hlt⟩ := mem_filter.mp hi
    refine mem_filter.mpr ⟨hi,?_⟩
    rw [if_pos ha]
    exact lt_of_le_of_lt (Nat.add_le_add_right
      (Nat.mul_le_mul_left C (Nat.add_le_add_left (short_le i) _)) n) hlt

  let emptyPrimes (F Z : Finset ℕ) := F.filter (fun p => ∀ z ∈ Z, ¬p ∣ z)

  have empty_mu {A F Z : Finset ℕ} {n k C e : ℕ}
      (hk : 0 < k) (hn : 0 < n) (hc : 0 < C) (ht : TailControl A n k)
      (hp : ∀ z ∈ A, 0 < z) (hf : PrimeSet F) (hs : F.card ≤ n)
      (he : n ≤ C*e) (hZ : Z ⊆ A) (hz : e < Z.card) :
      mu (emptyPrimes F Z) ≤ level k C := by
    by_contra! h
    have hG : emptyPrimes F Z ⊆ F := filter_subset ..
    have h1 := few_avoids hk hn hc ht hp (primeSetSubset hf hG) ((card_le_card hG).trans hs) he h
    have hz' : Z ⊆ avoids A (emptyPrimes F Z) := by
      intro z h
      exact mem_filter.mpr ⟨hZ h,fun _ hq => (mem_filter.mp hq).2 z h⟩
    exact hz.not_ge ((card_le_card hz').trans h1)

  have freq_pos {p : ℕ} {F Z : Finset ℕ} (hp : p ∈ F) (h : p ∉ emptyPrimes F Z) :
      0 < freq Z p := by
    have h1 : ¬ ∀ z ∈ Z, ¬p ∣ z := fun he => h (mem_filter.mpr ⟨hp,he⟩)
    push Not at h1
    obtain ⟨z,hz,hd⟩ := h1
    exact card_pos.mpr ⟨z,mem_filter.mpr ⟨hz,hd⟩⟩

  have abs_close {A F S : Finset ℕ} {n k C e : ℕ}
      (hk : 0 < k) (hn : 0 < n) (hc : 0 < C) (ht : TailControl A n k)
      (hp : ∀ z ∈ A, 0 < z) (hf : PrimeSet F) (hs : F.card ≤ n)
      (he : n ≤ C*e) (hmu : (level k C:ℝ) < mu F) (hS : S ⊆ A) :
      |countW F S - (S.card:ℝ)*mu F| ≤ (e:ℝ)*mu F := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < C by exact_mod_cast hc)
    rw [← mul_assoc (C:ℝ) (e:ℝ)]
    exact (close_count hk hn hc ht hp hf hs hmu hS).le.trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast he) (mu_nn _))

  have triple_bound {k C : ℕ} (hk : 0 < k) (hc : 0 < C) :
      ∃ B : ℕ, ∀ n ≥ B, ∀ e : ℕ, n ≤ C*e → ∀ A : Finset ℕ,
        TailControl A n k → (∀ z ∈ A, 0 < z) → ∀ S T V : Finset ℕ,
        S ⊆ A → T ⊆ A → V ⊆ A → e < S.card → e < T.card →
        (∀ p, Nat.Prime p → 0 < freq S p → 0 < freq T p →
          freq S p + freq T p ≤ freq V p + 1) →
            S.card + T.card ≤ V.card + 4*e := by
    obtain ⟨F,hf,hL⟩ := large_primes (3*(level k C:ℝ))
    refine ⟨F.card+C*F.sup id+1,?_⟩
    intro n hn e he A ht hp S T V hS hT hV hs hu hh
    have hn' : 0 < n := by omega
    have hsize : F.card ≤ n := by omega
    let J := emptyPrimes F S ∪ emptyPrimes F T
    let G := F \ J
    have hj : J ⊆ F := union_subset (filter_subset ..) (filter_subset ..)
    have hg : G ⊆ F := sdiff_subset
    have hm : (level k C:ℝ) < mu G := by
      have h1 := empty_mu hk hn' hc ht hp hf hsize he hS hs
      have h2 := empty_mu hk hn' hc ht hp hf hsize he hT hu
      have h3 : mu G + mu J = mu F := sum_sdiff hj
      have h4 : mu J ≤ mu (emptyPrimes F S) + mu (emptyPrimes F T) := mu_union ..
      linarith only [hL,h1,h2,h3,h4]
    have hcmp : countW G S + countW G T ≤ countW G V + e*mu G := by
      rw [countW_eq,countW_eq,countW_eq]
      unfold mu
      rw [mul_sum,← sum_add_distrib,← sum_add_distrib]
      apply sum_le_sum
      intro p h
      obtain ⟨hpf,hnot⟩ := mem_sdiff.mp h
      have h1 := freq_pos hpf (fun hs => hnot (mem_union_left (emptyPrimes F T) hs))
      have h2 := freq_pos hpf (fun ht => hnot (mem_union_right (emptyPrimes F S) ht))
      have hpe : p ≤ e := (show p ≤ F.sup id from le_sup (f := id) hpf).trans
        (Nat.le_of_mul_le_mul_left (by omega : C*F.sup id ≤ C*e) hc)
      have hp' := hf p hpf
      have hl : (1:ℝ) ≤ (e:ℝ)*(1/(p:ℝ)) := by
        rw [mul_one_div]
        exact (one_le_div (by exact_mod_cast hp'.pos : (0:ℝ) < p)).mpr (by exact_mod_cast hpe)
      exact le_trans (by exact_mod_cast hh p hp' h1 h2 :
        (freq S p:ℝ) + freq T p ≤ (freq V p:ℝ)+1) (add_le_add_right hl _)
    have ha {W : Finset ℕ} (hw : W ⊆ A) :=
      abs_close hk hn' hc ht hp (primeSetSubset hf hg) ((card_le_card hg).trans hsize) he hm hw
    have hm' : 0 < mu G := lt_of_le_of_lt (Nat.cast_nonneg _) hm
    have hres : (S.card:ℝ)+T.card ≤ (V.card:ℝ)+4*e := by
      apply le_of_mul_le_mul_right _ hm'
      linarith only [hcmp,(abs_le.mp (ha hS)).1,(abs_le.mp (ha hT)).1,(abs_le.mp (ha hV)).2]
    exact_mod_cast hres

  let space (n : ℕ) := pool n ∪ Icc 1 (4*n)

  have space_pos (n : ℕ) : ∀ z ∈ space n, 0 < z := by
    intro z hz
    rcases mem_union.mp hz with h | h
    · exact pool_pos _ _ h
    exact (mem_Icc.mp h).1

  have space_control {n : ℕ} (hn : 0 < n) : TailControl (space n) n 5000 := by
    intro q hq
    have hs : beyond (space n) (scale n 5000 q) ⊆ beyond (pool n) (scale n 5000 q) := by
      intro z hz
      obtain ⟨hz,ht⟩ := mem_filter.mp hz
      rcases mem_union.mp hz with h | h
      · exact mem_filter.mpr ⟨h,ht⟩
      have h1 := (mem_Icc.mp h).2
      have h2 : 4*n ≤ scale n 5000 q := by
        apply Nat.mul_le_mul_right
        exact (show 4 ≤ 8*5000^6 by decide).trans (Nat.le_mul_of_pos_right _ (by positivity))
      exact False.elim (ht.not_ge (h1.trans h2))
    exact (Nat.mul_le_mul_left _ (card_le_card hs)).trans (pool_control hn q hq)

  have local_control (C : ℕ) : ∃ N : ℕ, ∀ n ≥ N, ∃ e : ℕ, ∃ J : Finset ℕ,
      C*(e+1) ≤ n ∧ J.card ≤ e ∧ ∀ i < n, i ∉ J →
        x (i+1) ≤ 2*i+2*e+2 ∧ (¬asc i → holes (i+1) ≤ largeD i (drop i) + e) := by
    let k := 4*C+4
    have hk : 0 < k := by unfold k; omega
    obtain ⟨P,hP⟩ := low_rare k
    obtain ⟨Q,hQ⟩ := up_sparse k
    simp only [x_eq] at hP
    refine ⟨P+Q+k, ?_⟩
    intro n hn
    let A := (range n).filter (fun i =>
      k * largeD i (drop i) + n < k * (if asc i then holes i else holes (i+1)))
    let B := (range n).filter (fun i =>
      asc i ∧ k * (holes i + U i) + n < k * holes (i+1))
    have hA : k*A.card ≤ n := hP n (by omega)
    have hB : k*B.card ≤ n := hQ n (by omega)
    have h1 := (Nat.le_div_iff_mul_le hk).mpr ((Nat.mul_comm ..).le.trans hA)
    have h2 := (Nat.le_div_iff_mul_le hk).mpr ((Nat.mul_comm ..).le.trans hB)
    have hu := card_union_le A B
    let e := 2*(n/k)
    have he : C*(e+1) ≤ n := by
      have h0 := Nat.mul_div_le n k
      have h1 : C ≤ n/4 := by unfold k at hn; omega
      have h2 : 4*C*(n/k) ≤ n :=
        (Nat.mul_le_mul_right _ (show 4*C ≤ k by unfold k; omega)).trans h0
      unfold e
      linarith only [h1,h2,show C*4 ≤ n by omega]
    refine ⟨e,A ∪ B,he,by unfold e; omega,?_⟩
    intro i hi hj
    have cmp {u v : ℕ} (h : k*u ≤ k*v + n) : u ≤ v+e := by
      have h0 : (u-v)*k ≤ n := by rw [Nat.mul_comm,Nat.mul_sub]; omega
      have h3 := (Nat.le_div_iff_mul_le hk).mpr h0
      unfold e
      omega
    have ha : (if asc i then holes i else holes (i+1)) ≤ largeD i (drop i)+e := by
      apply cmp
      by_contra! h
      exact hj (mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr hi,h⟩))
    have hreg : Regular e i := by
      constructor
      · intro hr
        rw [if_pos hr] at ha
        have hb : holes (i+1) ≤ holes i + U i + e := by
          apply cmp
          by_contra! h
          exact hj (mem_union_right _ (mem_filter.mpr ⟨mem_range.mpr hi,hr,h⟩))
        have := largeD_le i (drop i)
        exact ⟨by omega,hb⟩
      intro hd
      rw [if_neg hd] at ha
      exact ha
    exact ⟨reg_bound hreg,hreg.2⟩

  have shift_control {C : ℕ} (hc : 0 < C) :
      ∃ B : ℕ, ∀ n ≥ B, ∀ e : ℕ, n ≤ C*e → ∀ S T V : Finset ℕ,
        S ⊆ vals n → T ⊆ Icc 1 n → V ⊆ vals n → e < S.card → e < T.card →
        (∀ s ∈ S, ∀ t ∈ T, 1 < Nat.gcd t s → s+t ∈ V) →
        S.card ≤ V.card + 4*e := by
    obtain ⟨B,hB⟩ := triple_bound (by decide : 0 < 5000) hc
    refine ⟨B+1,?_⟩
    intro n hn e he S T V hS hT hV hs ht hh
    have hv : vals n ⊆ space n := fun _ h => mem_union_left _ (vals_sub n h)
    have hT' : T ⊆ space n := by
      intro v h
      obtain ⟨h1,h2⟩ := mem_Icc.mp (hT h)
      exact mem_union_right _ (mem_Icc.mpr ⟨h1,by omega⟩)
    have h := hB n (by omega) e he _ (space_control (by omega)) (space_pos n)
      S T V (hS.trans hv) hT' (hV.trans hv) hs ht
    suffices S.card + T.card ≤ V.card + 4*e by omega
    apply h
    intro p hp hs ht
    let F := S.filter (fun z => p ∣ z)
    let G := T.filter (fun z => p ∣ z)
    let a := F.min' (card_pos.mp hs)
    let b := G.max' (card_pos.mp ht)
    have ha : a ∈ F := min'_mem _ _
    have hb : b ∈ G := max'_mem _ _
    let P := (F.erase a).image (fun s => s+b)
    let Q := G.image (fun t => a+t)
    let W := V.filter (fun z => p ∣ z)
    have hmem {s t : ℕ} (hs : s ∈ F) (ht : t ∈ G) : s+t ∈ W := by
      obtain ⟨hs,hps⟩ := mem_filter.mp hs
      obtain ⟨ht,hpt⟩ := mem_filter.mp ht
      exact mem_filter.mpr ⟨hh s hs t ht (shared hp.one_lt hpt hps (mem_Icc.mp (hT ht)).1),
        dvd_add hps hpt⟩
    have hsub : P ∪ Q ⊆ W := by
      intro z hz
      rcases mem_union.mp hz with h | h
      · obtain ⟨s,hs,rfl⟩ := mem_image.mp h
        exact hmem (mem_of_mem_erase hs) hb
      obtain ⟨t,ht,rfl⟩ := mem_image.mp h
      exact hmem ha ht
    have hdis : Disjoint P Q := by
      apply disjoint_left.mpr
      intro z hz hz'
      obtain ⟨s,hs,rfl⟩ := mem_image.mp hz
      obtain ⟨t,ht,he⟩ := mem_image.mp hz'
      obtain ⟨hne,hs⟩ := mem_erase.mp hs
      have h1 : a ≤ s := min'_le _ _ hs
      have h2 : t ≤ b := le_max' _ _ ht
      omega
    have hh := card_le_card hsub
    rw [card_union_of_disjoint hdis] at hh
    have h1 : P.card = (F.erase a).card := card_image_of_injective _ (fun _ _ h => Nat.add_right_cancel h)
    have h2 : Q.card = G.card := card_image_of_injective _ (fun _ _ h => Nat.add_left_cancel h)
    have h3 := card_erase_add_one ha
    change F.card + G.card ≤ W.card + 1
    omega

  exact ⟨local_control, fun _ => shift_control⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem main : H1 → H2 → OMA.R_oeis_a354727_c2_R2.H1 := by
  intro hs ho
  let x (i : ℕ) := (terms i).headD 0
  let asc (i : ℕ) := x i < x (i+1)
  let U (n : ℕ) := ((range n).filter asc).card
  let D (n : ℕ) := ((range n).filter fun i => ¬asc i).card
  let drop (i : ℕ) := x i - x (i+1)
  let rise (i : ℕ) := x (i+1) - x i
  let largeD (n s : ℕ) := ((range n).filter fun i => s < drop i).card
  let below (n t : ℕ) := ((range n).filter fun j => x j ≤ t).card
  let invs (i : ℕ) := ((range i).filter fun j => x i < x j).card
  let holes (i : ℕ) := x i - below (i+1) (x i)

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

  have below_le (n t : ℕ) : below n t ≤ t := by
    let A := (range n).filter fun j => x j ≤ t
    have h : A.image x ⊆ Icc 1 t := by
      intro v hv
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
      exact mem_Icc.mpr ⟨(large j).le,(mem_filter.mp hj).2⟩
    have hh := card_le_card h
    rw [card_image_of_injective _ inj,Nat.card_Icc] at hh
    change A.card ≤ t
    omega

  have below_invs (i : ℕ) : below (i+1) (x i) + invs i = i+1 := by
    have h := card_filter_add_card_filter_not (s := range i) (fun j => x j ≤ x i)
    simp only [not_le,card_range] at h
    unfold below invs
    rw [range_add_one, filter_insert, if_pos le_rfl, card_insert_of_notMem]
    · omega
    simp

  have balance (i : ℕ) : holes i + (i+1) = x i + invs i := by
    have := below_le (i+1) (x i)
    have h := below_invs i
    unfold holes
    omega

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

  have drop_inj {i j : ℕ} (hi : ¬asc i) (hj : ¬asc j)
      (he : drop i = drop j) : i = j := by
    have heq : (x (i+1) : ℤ) - x i = (x (j+1) : ℤ) - x j := by
      unfold drop at he
      unfold asc at hi hj
      omega
    rcases lt_trichotomy i j with h | h | h
    · exact False.elim (fresh j (heq ▸ diff_mem h))
    · exact h
    · exact False.elim (fresh i (heq.symm ▸ diff_mem h))

  let vals (n : ℕ) := (range (n+1)).image x

  have val_mem {i n : ℕ} (h : i ≤ n) : x i ∈ vals n :=
    mem_image_of_mem _ (mem_range.mpr (Nat.lt_succ_of_le h))

  have ar := arithmetic
  have local_control (C : ℕ) : ∃ N : ℕ, ∀ n ≥ N, ∃ e : ℕ, ∃ J : Finset ℕ,
      C*(e+1) ≤ n ∧ J.card ≤ e ∧ ∀ i < n, i ∉ J →
        x (i+1) ≤ 2*i+2*e+2 ∧ (¬asc i → holes (i+1) ≤ largeD i (drop i) + e) := ar.1 C
  have shift_control {C : ℕ} (hc : 0 < C) :
      ∃ B : ℕ, ∀ n ≥ B, ∀ e : ℕ, n ≤ C*e → ∀ S T V : Finset ℕ,
        S ⊆ vals n → T ⊆ Icc 1 n → V ⊆ vals n → e < S.card → e < T.card →
        (∀ s ∈ S, ∀ t ∈ T, 1 < Nat.gcd t s → s+t ∈ V) →
        S.card ≤ V.card + 4*e := ar.2 C hc

  let gaps (n t : ℕ) := Icc 1 t \ vals n

  have neargap {n t : ℕ} (z : ℕ) (hz : z ∈ gaps n t) : 0 < z ∧ z ≤ t ∧ z ∉ vals n := by
    obtain ⟨hz,hv⟩ := mem_sdiff.mp hz
    exact ⟨(mem_Icc.mp hz).1,(mem_Icc.mp hz).2,hv⟩

  have prefix_to_rows (P : ℕ → Prop) [DecidablePred P] (w : ℕ → ℕ)
      (h : ∀ C : ℕ, ∃ B : ℕ, ∀ n ≥ B, C*(gaps n (w n)).card ≤ n)
      (m : ℕ) (hm : 2 ≤ m)
      (coverRows : ∀ i j : ℕ, (m-1)*i ≤ m*j → P i → x i ≤ w j) :
      ∀ C : ℕ, ∃ B : ℕ, ∀ n ≥ B, C*((range n).filter P).card ≤ n := by
    intro C
    obtain ⟨B,hB⟩ := h (4*C*m)
    let E := fun n => (range n).filter P
    have hh (n : ℕ) : 2*C*(E n).card ≤ n + 2*C*(2*B+2*m) := by
      induction n using Nat.strong_induction_on with
      | h n ih =>
        by_cases hn : n ≤ 2*B+2*m
        · have h0 : (E n).card ≤ n := (card_filter_le ..).trans (le_of_eq (card_range _))
          exact (Nat.mul_le_mul_left _ (h0.trans hn)).trans (Nat.le_add_left ..)
        let d := n/m
        let j := n-d
        have hd : 2 ≤ d := (Nat.le_div_iff_mul_le (by omega : 0 < m)).mpr (by omega)
        have hd' : d*m ≤ n := Nat.div_mul_le_self _ _
        have hd'' := (Nat.mul_le_mul_left d hm).trans hd'
        have hj : j+1 < n := by unfold j; omega
        have hj' : B ≤ j := by unfold j; omega
        have hc : (m-1)*(n-1) ≤ m*j := by
          have hn' : n < m*(d+1) := Nat.lt_mul_div_succ _ (by omega : 0 < m)
          have he : j+d=n := Nat.sub_add_cancel (by omega)
          rw [Nat.sub_mul,Nat.mul_sub,Nat.mul_one,one_mul]
          have h1 := congrArg (m*·) he
          rw [Nat.mul_add] at h1
          rw [Nat.mul_comm d m] at hd'
          omega
        have hs : (E n \ E (j+1)).image x ⊆ gaps j (w j) := by
          intro z hz
          obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
          obtain ⟨hin,hij⟩ := mem_sdiff.mp hi
          obtain ⟨hi,hP⟩ := mem_filter.mp hin
          have hi' := mem_range.mp hi
          have hle := (Nat.mul_le_mul_left (m-1) (show i ≤ n-1 by omega)).trans hc
          refine mem_sdiff.mpr ⟨mem_Icc.mpr ⟨(large i).le,coverRows i j hle hP⟩,?_⟩
          intro hv
          obtain ⟨k,hk,hki⟩ := mem_image.mp hv
          have he := inj hki
          subst k
          exact hij (mem_filter.mpr ⟨hk,hP⟩)
        have hcard := card_le_card hs
        rw [card_image_of_injective _ inj,card_sdiff_of_subset
          (filter_subset_filter _ (range_mono hj.le))] at hcard
        have hw := hB j hj'
        have hdelta : 2*(2*C*(gaps j (w j)).card) ≤ d := by
          change 2*(2*C*(gaps j (w j)).card) ≤ n/m
          apply (Nat.le_div_iff_mul_le (by omega : 0 < m)).mpr
          rw [show 2*(2*C*(gaps j (w j)).card)*m = 4*C*m*(gaps j (w j)).card by ring]
          exact hw.trans (by omega)
        have hrec := ih (j+1) hj
        have hbound := Nat.mul_le_mul_left (2*C) hcard
        rw [Nat.mul_sub] at hbound
        have he : j+d = n := Nat.sub_add_cancel (by omega)
        unfold E at *
        omega
    refine ⟨2*C*(2*B+2*m),?_⟩
    intro n hn
    have h1 := hh n
    rw [Nat.mul_assoc 2 C] at h1
    change C*(E n).card ≤ n
    omega

  /- Count inversions in both directions and bound later low labels by holes. -/
  let invDown (i : ℕ) := if asc i then 0 else largeD i (drop i)
  let invAfter (n i : ℕ) := ((range n).filter
    (fun j => i < j ∧ ¬asc j ∧ drop j < drop i)).card

  let halfSigns : Prop := ∀ C : ℕ, ∃ B : ℕ, ∀ n ≥ B, C*(2*U n - n) ≤ n
  let dropOrder : Prop := ∀ C : ℕ, ∃ B : ℕ, ∀ n ≥ B,
      C*(∑ i ∈ range n, invDown i) ≤ n*n

  let frame (n e : ℕ) (J : Finset ℕ) : Prop :=
    0 < e ∧ J.card ≤ e ∧ (∀ i ≤ n, i ≤ 2*D i + e) ∧
    ∀ i < n, i ∉ J → x (i+1) ≤ 2*i+e ∧
      (¬asc i → holes (i+1) ≤ e ∧ largeD i (drop i) ≤ e ∧ invAfter n i ≤ e ∧
        ∀ j < i, j ∉ J → ¬asc j → x (j+1) ≤ x (i+1) + e)

  have invAfter_sum (n : ℕ) :
      ∑ i ∈ range n, invAfter n i = ∑ j ∈ range n, invDown j := by
    unfold invAfter
    simp only [card_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro j hj
    unfold invDown
    by_cases ha : asc j
    · rw [if_pos ha]
      exact sum_eq_zero fun i _ => if_neg (fun h => h.2.1 ha)
    rw [if_neg ha]
    have hx : (range n).filter (fun i => i < j) = range j := by
      ext i
      have := mem_range.mp hj
      simp only [mem_filter,mem_range]
      omega
    unfold largeD
    rw [← hx,card_filter,sum_filter]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : i < j <;> simp only [hi,ha,not_false_eq_true,true_and,false_and,if_true,if_false]

  have later_below (n j : ℕ) :
      ((range n).filter (fun i => j < i ∧ x (i+1) < x (j+1))).card ≤ holes (j+1) := by
    let Z := (range n).filter (fun i => j < i ∧ x (i+1) < x (j+1))
    let A := (range (j+1+1)).filter (fun i => x i ≤ x (j+1))
    let B := Z.image (fun i => i+1)
    have hdis : Disjoint A B := by
      apply disjoint_left.mpr
      intro k hk hb
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
      have h1 := mem_range.mp (mem_filter.mp hk).1
      have h2 := (mem_filter.mp hi).2.1
      omega
    have hsub : A ∪ B ⊆ (range (n+j+2)).filter (fun i => x i ≤ x (j+1)) := by
      intro k hk
      rcases mem_union.mp hk with ha|hb
      · obtain ⟨ha,h⟩ := mem_filter.mp ha
        exact mem_filter.mpr ⟨range_mono (by omega) ha,h⟩
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
      obtain ⟨hi,_,h⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨mem_range.mpr (by have := mem_range.mp hi; omega),h.le⟩
    have h := (card_le_card hsub).trans (below_le _ _)
    rw [card_union_of_disjoint hdis] at h
    have hb : B.card = Z.card := card_image_of_injective _ (fun _ _ h => Nat.succ.inj h)
    change A.card + B.card ≤ x (j+1) at h
    change Z.card ≤ x (j+1)-A.card
    omega

  /- Discard exceptional rows on a finite grid to order the landings up to error e. -/
  have clean_lows {n s e K : ℕ} {W : Finset ℕ}
      (he : 0 < e) (hn : n ≤ K*e) (hs : W.card + (2*K+1)*s ≤ e)
      (hl : ∀ i < n, i ∉ W → ¬asc i → x (i+1) ≤ 2*n ∧ holes (i+1) ≤ s) :
      ∃ J : Finset ℕ, J.card ≤ e ∧ W ⊆ J ∧
        ∀ i < n, i ∉ J → ∀ j < i, j ∉ J → ¬asc j → x (j+1) ≤ x (i+1) + e := by
    classical
    let V := fun a => (range n).filter (fun j => j ∉ W ∧ ¬asc j ∧ a*e < x (j+1))
    let R := fun a => if h : (V a).Nonempty then
        (range n).filter (fun i => (V a).min' h < i ∧ x (i+1) ≤ a*e) else ∅
    have hc (a : ℕ) : (R a).card ≤ s := by
      unfold R
      split
      · next h =>
        let j := (V a).min' h
        obtain ⟨h1,h2,h3,h4⟩ := mem_filter.mp (show j ∈ V a from min'_mem ..)
        apply le_trans _ ((later_below n j).trans (hl j (mem_range.mp h1) h2 h3).2)
        apply card_le_card
        intro i hi
        obtain ⟨hi,hij,hx⟩ := mem_filter.mp hi
        exact mem_filter.mpr ⟨hi,hij,hx.trans_lt h4⟩
      simp
    let J := W ∪ (range (2*K+1)).biUnion R
    have hj : J.card ≤ e := by
      have h := card_biUnion_le_card_mul (range (2*K+1)) R s (fun a _ => hc a)
      rw [card_range] at h
      exact (card_union_le ..).trans ((Nat.add_le_add_left h _).trans hs)
    have hw : W ⊆ J := fun _ h => mem_union_left _ h
    refine ⟨J,hj,hw,?_⟩
    intro i hi hni j hj hnj hd
    by_contra! h
    let a := x (j+1)/e
    have hjw : j ∉ W := fun hh => hnj (hw hh)
    have hlt := (hl j (hj.trans hi) hjw hd).1
    have ha : a ≤ 2*K := by
      apply (Nat.div_le_div_right hlt).trans
      have h2 : 2*n ≤ (2*K)*e := by linarith only [hn]
      exact (Nat.div_le_div_right h2).trans (Nat.mul_div_cancel _ he).le
    have hpos : 0 < a := Nat.div_pos (by omega) he
    let b := (x (i+1))/e+1
    have h1 : x (i+1) ≤ b*e := by
      unfold b
      rw [mul_comm]
      exact (Nat.lt_mul_div_succ _ he).le
    have h2 : b*e < x (j+1) := by
      unfold b
      rw [Nat.add_mul,one_mul]
      have := Nat.div_mul_le_self (x (i+1)) e
      omega
    have hb : b ≤ a := (Nat.le_div_iff_mul_le he).mpr h2.le
    have hv : j ∈ V b := mem_filter.mpr ⟨mem_range.mpr (hj.trans hi),hjw,hd,h2⟩
    apply hni
    refine mem_union_right _ (mem_biUnion.mpr ⟨b,mem_range.mpr (by omega),?_⟩)
    unfold R
    rw [dif_pos (show (V b).Nonempty from ⟨j,hv⟩)]
    exact mem_filter.mpr ⟨mem_range.mpr hi,(min'_le _ _ hv).trans_lt hj,h1⟩

  /- Choose the exceptional set, including both tails of the inversion count. -/
  have frames (hh : halfSigns) (ho : dropOrder) {K : ℕ} (hk : 0 < K) :
      ∃ N : ℕ, ∀ n ≥ N, ∀ e : ℕ, n ≤ K*e → e ≤ n → ∃ J, frame n e J := by
    let q := 4*K+10
    let C := K*(2*q)
    have hq : 10 ≤ q := by unfold q; omega
    have hC : 0 < C := Nat.mul_pos hk (by omega)
    obtain ⟨B,hB⟩ := hh K
    obtain ⟨P,hP⟩ := ho (C*C)
    obtain ⟨Q,hQ⟩ := local_control C
    refine ⟨P+Q+K*(B+q)+2,?_⟩
    intro n hn e hne hen
    have he : B+q ≤ e := Nat.le_of_mul_le_mul_left (by omega : K*(B+q) ≤ K*e) hk
    let s := e/q
    have hs : 0 < s := Nat.div_pos (by omega) (by omega)
    have h1 : (4*K+10)*s ≤ e := Nat.mul_div_le e q
    have h2 : n ≤ C*s := by
      have h3 : e < q*(s+1) := Nat.lt_mul_div_succ e (by omega : 0 < q)
      have h4 := Nat.mul_le_mul_left q (show s+1 ≤ 2*s by omega)
      apply hne.trans
      unfold C
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ (by linarith only [h3,h4])
    have h3 : ∑ i ∈ range n, invDown i ≤ s*s := by
      apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hC hC)
      apply (hP n (by omega)).trans
      rw [mul_mul_mul_comm C C s s]
      exact Nat.mul_le_mul h2 h2
    let A := (range n).filter (fun i => s < invDown i)
    let B' := (range n).filter (fun i => s < invAfter n i)
    have ha : A.card ≤ s := mark_count n s hs invDown h3
    have hb : B'.card ≤ s := mark_count n s hs _ (by rw [invAfter_sum]; exact h3)
    obtain ⟨t,L,ht,hL,hgood⟩ := hQ n (by omega)
    have hts : t+1 ≤ s := Nat.le_of_mul_le_mul_left (ht.trans h2) hC
    let W := L ∪ (A ∪ B')
    have hw : W.card ≤ 3*s := by
      have hu := card_union_le A B'
      exact (card_union_le ..).trans (by omega)
    have hgood' (i : ℕ) (hi : i < n) (hw' : i ∉ W) :
        x (i+1) ≤ 2*i+2*s ∧ (¬asc i → holes (i+1) ≤ 2*s ∧
          largeD i (drop i) ≤ s ∧ invAfter n i ≤ s) := by
      have hl : i ∉ L := fun h => hw' (mem_union_left _ h)
      have h1 : invDown i ≤ s := le_of_not_gt fun h => hw'
        (mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr hi,h⟩)))
      have h2 : invAfter n i ≤ s := le_of_not_gt fun h => hw'
        (mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨mem_range.mpr hi,h⟩)))
      obtain ⟨h3,h4⟩ := hgood i hi hl
      refine ⟨by omega,?_⟩
      intro hd
      specialize h4 hd
      unfold invDown at h1
      rw [if_neg hd] at h1
      exact ⟨by omega,h1,h2⟩
    have h4 : 2*s ≤ e := (Nat.mul_le_mul_right s (show 2 ≤ 4*K+10 by omega)).trans h1
    have h4' : 10*s ≤ e := (Nat.mul_le_mul_right s (show 10 ≤ 4*K+10 by omega)).trans h1
    have hc : W.card + (2*K+1)*(2*s) ≤ e := by
      linarith only [hw,h1,Nat.zero_le s]
    obtain ⟨J,hJ,hwJ,hl⟩ := clean_lows (by omega : 0 < e) hne hc (by
      intro i hi hW hd
      have h := ((hgood' i hi hW).2 hd).1
      have := balance (i+1)
      exact ⟨by omega,h⟩)
    refine ⟨J,by omega,hJ,?_,?_⟩
    · intro i hi
      by_cases hx : i < B
      · omega
      have ht := Nat.le_of_mul_le_mul_left ((hB i (by omega)).trans (hi.trans hne)) hk
      have := ud i
      omega
    intro i hi hj
    obtain ⟨h1,h2⟩ := hgood' i hi (fun h => hj (hwJ h))
    refine ⟨by omega,?_⟩
    intro hd
    obtain ⟨h3,h4,h5⟩ := h2 hd
    exact ⟨by omega,by omega,by omega,hl i hi hj⟩

  /- First bounds on the height and magnitude of a retained drop. -/
  let goodD (J : Finset ℕ) (i : ℕ) := ¬asc i ∧ i ∉ J

  have landing_min {n e i : ℕ} {J : Finset ℕ}
      (hf : frame n e J) (hi : i < n) (hd : goodD J i) :
      D i ≤ x (i+1) + 2*e := by
    let A := (range i).filter (fun j => ¬asc j)
    let B := A \ J
    have hsub : B.image (fun j => x (j+1)) ⊆ Icc 1 (x (i+1)+e) := by
      intro v hv
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
      obtain ⟨hj,hnj⟩ := mem_sdiff.mp hj
      obtain ⟨hj,hj'⟩ := mem_filter.mp hj
      have h := ((hf.2.2.2 i hi hd.2).2 hd.1).2.2.2 j (mem_range.mp hj) hnj hj'
      exact mem_Icc.mpr ⟨(large _).le,h⟩
    have hc := card_le_card hsub
    rw [card_image_of_injective _ (fun _ _ h => Nat.succ.inj (inj h)),Nat.card_Icc,
      Nat.add_sub_cancel] at hc
    have hu : A.card ≤ B.card + J.card :=
      (card_le_card (show A ⊆ B ∪ J from by
        intro j hj
        by_cases h : j ∈ J
        · exact mem_union_right _ h
        exact mem_union_left _ (mem_sdiff.mpr ⟨hj,h⟩))).trans (card_union_le ..)
    have := hf.2.1
    change A.card ≤ _
    omega

  have drop_min {n e i : ℕ} {J : Finset ℕ} (hf : frame n e J)
      (hi : i < n) (hd : goodD J i) : D i ≤ drop i + e := by
    let A := (range i).filter (fun j => ¬asc j)
    let B := A.filter (fun j => drop j ≤ drop i)
    let E := (range i).filter (fun j => drop i < drop j)
    have hs : A ⊆ B ∪ E := by
      intro j hj
      rcases le_or_gt (drop j) (drop i) with h|h
      · exact mem_union_left _ (mem_filter.mpr ⟨hj,h⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨(mem_filter.mp hj).1,h⟩)
    have hb : B.image drop ⊆ Icc 1 (drop i) := by
      intro z hz
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
      obtain ⟨hj,h⟩ := mem_filter.mp hj
      exact mem_Icc.mpr ⟨Nat.sub_pos_iff_lt.mpr (lt_of_le_of_ne
          (not_lt.mp (mem_filter.mp hj).2) (Ne.symm (distinct (Nat.lt_succ_self j)))),h⟩
    have hbi : Set.InjOn drop (B : Set ℕ) := fun _ hj _ hk h =>
      drop_inj (mem_filter.mp (mem_filter.mp hj).1).2 (mem_filter.mp (mem_filter.mp hk).1).2 h
    have h := card_le_card hb
    rw [card_image_iff.mpr hbi,Nat.card_Icc,Nat.add_sub_cancel] at h
    have he : E.card ≤ e := ((hf.2.2.2 i hi hd.2).2 hd.1).2.1
    exact (card_le_card hs).trans ((card_union_le ..).trans (Nat.add_le_add h he))

  have peak_min {n e i : ℕ} {J : Finset ℕ} (hf : frame n e J)
      (hi : i < n) (hd : goodD J i) : 2*D i ≤ x i + 3*e := by
    have hl := landing_min hf hi hd
    have hm := drop_min hf hi hd
    have ha : x (i+1) ≤ x i := not_lt.mp hd.1
    unfold drop at hm
    omega

  have landing_max {n e i : ℕ} {J : Finset ℕ} (hf : frame n e J)
      (hi : i < n) (hd : goodD J i) : x (i+1) ≤ i+e+2 := by
    have h := ((hf.2.2.2 i hi hd.2).2 hd.1).1
    have := balance (i+1)
    omega

  /- A pair of consecutive drops forces an upper bound on the number of drops. -/
  have rankD (i : ℕ) : D (i+1) = D i + if asc i then 0 else 1 := by
    by_cases h : asc i
    · have := ustep h
      have h1 := ud i
      have h2 := ud (i+1)
      rw [if_pos h]
      omega
    rw [if_neg h,dstep h]

  have pair_cost {n e i : ℕ} {J : Finset ℕ} (hf : frame n e J)
      (hi : i+1 < n) (hd : goodD J i) (hd' : goodD J (i+1)) :
      2*D (i+1) ≤ i+4*e+2 := by
    have hl := landing_max hf (by omega) hd
    have hh := peak_min hf hi hd'
    omega

  have sign_upper {n e : ℕ} {J : Finset ℕ} (hf : frame n e J)
      (i : ℕ) (hi : i ≤ n) : 2*D i ≤ i + 8*e := by
    have h (j : ℕ) (hj : j ≤ n) : 2*D j ≤ j + 6*e + 2*(J ∩ range j).card := by
      have he := hf.1
      induction j using Nat.strong_induction_on with
      | h j ih =>
        by_cases h0 : j ≤ 1
        · have := ud j
          omega
        obtain ⟨k,rfl⟩ : ∃ k, j = k+2 := ⟨j-2,by omega⟩
        have hrec := ih k (by omega) (by omega)
        have h1 := rankD k
        have h2 : D (k+2) = D (k+1) + if asc (k+1) then 0 else 1 := rankD (k+1)
        have hs : J ∩ range k ⊆ J ∩ range (k+2) :=
          inter_subset_inter (Subset.refl _) (range_mono (by omega))
        have hle := card_le_card hs
        by_cases ha : asc k
        · rw [if_pos ha] at h1
          split at h2 <;> omega
        by_cases hb : asc (k+1)
        · rw [if_pos hb] at h2
          rw [if_neg ha] at h1
          omega
        rw [if_neg ha] at h1
        rw [if_neg hb] at h2
        by_cases hJ : k ∈ J ∨ k+1 ∈ J
        · have hss : J ∩ range k ⊂ J ∩ range (k+2) := by
            refine ⟨hs,?_⟩
            intro hw
            rcases hJ with hh|hh
            · have := mem_range.mp (mem_inter.mp (hw (mem_inter.mpr
                ⟨hh,mem_range.mpr (show k < k+2 by omega)⟩))).2
              omega
            have := mem_range.mp (mem_inter.mp (hw (mem_inter.mpr
              ⟨hh,mem_range.mpr (show k+1 < k+2 by omega)⟩))).2
            omega
          have := card_lt_card hss
          omega
        push Not at hJ
        have := pair_cost hf (by omega : k+1 < n) ⟨ha,hJ.1⟩ ⟨hb,hJ.2⟩
        omega
    have h1 := h i hi
    have h2 := (card_le_card (inter_subset_left (s₁ := J) (s₂ := range i))).trans hf.2.1
    omega

  /- Add the earliest rises to the lower bound on a peak. -/
  have dest_count (i t m : ℕ) (J W : Finset ℕ)
      (hd : ∀ j < i, ¬asc j → j ∉ J → x (j+1) ≤ m)
      (ha : ∀ j < t, asc j → j+1 ∉ W → x (j+1) ≤ m) :
      D i + U t ≤ m + J.card + W.card := by
    let A := ((range i).filter fun j => ¬asc j)
    let B := ((range t).filter asc)
    let Z := (A ∪ B).image (fun j => j+1)
    let Y := (J.image (fun j => j+1)) ∪ W
    have hsub : (Z \ Y).image x ⊆ Icc 1 m := by
      intro v hv
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hv
      obtain ⟨hk,hnk⟩ := mem_sdiff.mp hk
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hk
      refine mem_Icc.mpr ⟨(large _).le,?_⟩
      rcases mem_union.mp hj with h|h
      · exact hd j (mem_range.mp (mem_filter.mp h).1) (mem_filter.mp h).2
          (fun h' => hnk (mem_union_left _ (mem_image_of_mem _ h')))
      exact ha j (mem_range.mp (mem_filter.mp h).1) (mem_filter.mp h).2
        (fun h' => hnk (mem_union_right _ h'))
    have hdis : Disjoint A B := disjoint_left.mpr fun _ ha hb =>
      (mem_filter.mp ha).2 (mem_filter.mp hb).2
    have hz : Z.card = D i + U t := by
      unfold Z
      rw [card_image_of_injective _ (fun _ _ h => Nat.succ.inj h),card_union_of_disjoint hdis]
    have hc := card_le_card hsub
    rw [card_image_of_injective _ inj,Nat.card_Icc,Nat.add_sub_cancel] at hc
    have hu : Z.card ≤ (Z \ Y).card + Y.card :=
      (card_le_card (show Z ⊆ (Z \ Y) ∪ Y from by
        intro k hk
        by_cases h : k ∈ Y
        · exact mem_union_right _ h
        exact mem_union_left _ (mem_sdiff.mpr ⟨hk,h⟩))).trans (card_union_le ..)
    have hy : Y.card ≤ J.card + W.card :=
      (card_union_le ..).trans (Nat.add_le_add_right card_image_le _)
    omega

  have peak_high {n e i : ℕ} {J : Finset ℕ} (hf : frame n e J)
      (hi : i < n) (hd : goodD J i) : 11*i ≤ 10*x i + 130*e := by
    have hlow := hf.2.2.1 i hi.le
    have he := hf.1
    have hl := landing_min hf hi hd
    have h := dest_count i (i/5) (x (i+1)+4*e) J (J.image (·+1)) (by
      intro j hj ha hj'
      have := ((hf.2.2.2 i hi hd.2).2 hd.1).2.2.2 j hj hj' ha
      omega) (by
      intro j hj _ hj'
      have hj'' : j ∉ J := fun h => hj' (mem_image_of_mem _ h)
      have := (hf.2.2.2 j (by omega) hj'').1
      omega)
    have h1 := sign_upper hf (i/5) (by omega)
    have h2 := ud (i/5)
    have h3 := hf.2.1
    have h4 : (J.image (·+1)).card ≤ e := card_image_le.trans h3
    have h5 := drop_min hf hi hd
    have ha : x (i+1) ≤ x i := not_lt.mp hd.1
    unfold drop at h5
    omega

  /- Almost every vertex is a retained peak or a retained landing. -/
  let peaks (n : ℕ) (J : Finset ℕ) := ((range n).filter fun i => ¬asc i) \ J
  let junk (n : ℕ) (J : Finset ℕ) :=
    range (n+1) \ (peaks n J ∪ (peaks n J).image (·+1))

  have peak_mem {n i : ℕ} {J : Finset ℕ} : i ∈ peaks n J ↔ i < n ∧ goodD J i := by
    simp only [peaks,mem_sdiff,mem_filter,mem_range,goodD,and_assoc]

  have outside_junk {n i : ℕ} {J : Finset ℕ}
      (hi : i ≤ n) (h : i ∉ junk n J) :
      i ∈ peaks n J ∨ ∃ j ∈ peaks n J, j+1 = i := by
    by_contra! h'
    exact h (mem_sdiff.mpr ⟨mem_range.mpr (by omega),by
      intro hh
      rcases mem_union.mp hh with hp|hp
      · exact h'.1 hp
      obtain ⟨j,hj,hji⟩ := mem_image.mp hp
      exact h'.2 j hj hji⟩)

  have few_junk {n e : ℕ} {J : Finset ℕ} (hf : frame n e J) :
      (junk n J).card ≤ 160*e := by
    let A := peaks n J
    let B := A.image (·+1)
    have he := hf.1
    have h1 : A ∩ B ⊆ range (156*e) := by
      intro i hi
      obtain ⟨hi,hb⟩ := mem_inter.mp hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
      obtain ⟨hi,hd⟩ := peak_mem.mp hi
      obtain ⟨hj,hj'⟩ := peak_mem.mp hj
      have hh := peak_high hf hi hd
      have hl := landing_max hf hj hj'
      exact mem_range.mpr (by omega)
    have h2 := (card_le_card h1).trans (card_range _).le
    have h3 : B.card = A.card := card_image_of_injective _ (fun _ _ h => Nat.succ.inj h)
    have h4 : D n ≤ A.card + J.card := by
      apply le_trans _ (card_union_le A J)
      apply card_le_card
      intro k hk
      by_cases h : k ∈ J
      · exact mem_union_right _ h
      exact mem_union_left _ (mem_sdiff.mpr ⟨hk,h⟩)
    have h5 : A ∪ B ⊆ range (n+1) := by
      intro k hk
      rcases mem_union.mp hk with h|h
      · exact mem_range.mpr (by have := (peak_mem.mp h).1; omega)
      obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      exact mem_range.mpr (by have := (peak_mem.mp hj).1; omega)
    have h6 := card_union_add_card_inter A B
    have h7 := hf.2.2.1 n le_rfl
    have h8 := hf.2.1
    change (range (n+1) \ (A ∪ B)).card ≤ _
    rw [card_sdiff_of_subset h5,card_range]
    omega

  /- Late peaks above a landing improve its upper bound. -/
  have tight_landing {n e i : ℕ} {J : Finset ℕ} (hf : frame n e J)
      (hi : i < n) (hd : goodD J i) : 100*x (i+1) ≤ 97*i + 10000*e := by
    have h0 := landing_max hf hi hd
    have he := hf.1
    by_cases he' : i ≤ 1000*e
    · omega
    let t := 93*i/100
    let A := (range t).filter (fun j => ¬asc j)
    let B := (range (i+1)).filter (fun j => x (i+1) < x j)
    have hsub : ((range i).filter (fun j => ¬asc j)) ⊆ (A ∪ J) ∪ B := by
      intro j hj
      obtain ⟨hj,ha⟩ := mem_filter.mp hj
      have hji := mem_range.mp hj
      by_cases hJ : j ∈ J
      · exact mem_union_left _ (mem_union_right _ hJ)
      by_cases ht : j < t
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr ht,ha⟩))
      have := peak_high hf (by omega : j < n) ⟨ha,hJ⟩
      unfold t at ht
      exact mem_union_right _ (mem_filter.mpr ⟨mem_range.mpr (by omega),by omega⟩)
    have hc : D i ≤ D t + J.card + invs (i+1) :=
      (card_le_card hsub).trans ((card_union_le ..).trans
        (Nat.add_le_add_right (card_union_le ..) _))
    have h1 := hf.2.1
    have h2 := hf.2.2.1 i hi.le
    have h3 := sign_upper hf t (by unfold t; omega)
    have h4 := ((hf.2.2.2 i hi hd.2).2 hd.1).1
    have h5 := balance (i+1)
    unfold t at *
    omega

  /- Transport the magnitude of a drop through the intermediate ranks. -/
  have drop_transport {n e i j : ℕ} {J : Finset ℕ} (hf : frame n e J)
      (hi : i < n) (hd : goodD J i) (hj : j < n) (hd' : goodD J j)
      (hg : i + 20*e ≤ j) :
      2*drop i + j ≤ 2*drop j + i + 20*e := by
    let L := (range i).filter (fun k => ¬asc k)
    let A := (range n).filter (fun k => i < k ∧ ¬asc k ∧ drop k < drop i)
    let B := (range j).filter (fun k => drop j < drop k)
    let W := (range j).filter (fun k => ¬asc k ∧ drop i ≤ drop k ∧ drop k ≤ drop j)
    have hs : ((range j).filter fun k => ¬asc k) ⊆ ((L ∪ A) ∪ B) ∪ W := by
      intro k hk
      obtain ⟨hk,ha⟩ := mem_filter.mp hk
      have hkj := mem_range.mp hk
      by_cases hki : k < i
      · exact mem_union_left _ (mem_union_left _ (mem_union_left _
          (mem_filter.mpr ⟨mem_range.mpr hki,ha⟩)))
      by_cases hB : drop j < drop k
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hk,hB⟩))
      by_cases hA : drop k < drop i
      · have hne : i ≠ k := fun h => (ne_of_lt hA) (congrArg drop h.symm)
        exact mem_union_left _ (mem_union_left _ (mem_union_right _
          (mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,ha,hA⟩)))
      exact mem_union_right _ (mem_filter.mpr ⟨hk,ha,by omega,by omega⟩)
    have hc : D j ≤ D i + A.card + B.card + W.card :=
      (card_le_card hs).trans ((card_union_le ..).trans
        (Nat.add_le_add_right ((card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _)) _))
    have hw : W.image drop ⊆ Icc (drop i) (drop j) := by
      intro v hv
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hv
      exact mem_Icc.mpr (mem_filter.mp hk).2.2
    have hinj : Set.InjOn drop (W : Set ℕ) := fun _ h _ h' h'' =>
      drop_inj (mem_filter.mp h).2.1 (mem_filter.mp h').2.1 h''
    have hwc := card_le_card hw
    rw [card_image_iff.mpr hinj,Nat.card_Icc] at hwc
    have ha : A.card ≤ e := ((hf.2.2.2 i hi hd.2).2 hd.1).2.2.1
    have hb : B.card ≤ e := ((hf.2.2.2 j hj hd'.2).2 hd'.1).2.1
    have h1 := hf.2.2.1 j hj.le
    have h2 := sign_upper hf i hi.le
    have he := hf.1
    omega

  /- Account for exceptional rises by their two endpoints. -/
  let fringe (n : ℕ) (J : Finset ℕ) := junk n J ∪ (junk n J).image (·-1)

  have fringe_size {n e : ℕ} {J : Finset ℕ} (hf : frame n e J) :
      (fringe n J).card ≤ 320*e := by
    have h := few_junk hf
    have h1 : (fringe n J).card ≤ (junk n J).card + (junk n J).card :=
      (card_union_le ..).trans (Nat.add_le_add_left card_image_le _)
    omega

  have rise_end {n i : ℕ} {J : Finset ℕ}
      (hi : i < n) (ha : asc i) (hc : i+1 ∉ junk n J) :
      i+1 ∈ peaks n J := by
    rcases outside_junk (show i+1 ≤ n by omega) hc with h|⟨k,hk,he⟩
    · exact h
    have := Nat.succ.inj he
    subst k
    exact False.elim ((peak_mem.mp hk).2.1 ha)

  have rise_bounds {n e i : ℕ} {J : Finset ℕ}
      (hf : frame n e J) (hi : i < n) (ha : asc i) (hc : i ∉ fringe n J) :
      i+1 ∈ peaks n J ∧ (∃ k ∈ peaks n J, k+1 = i) ∧
      drop (i+1) ≤ rise i + e ∧ x i ≤ n+e+2 := by
    have h1 : i ∉ junk n J := fun h => hc (mem_union_left _ h)
    have h2 : i+1 ∉ junk n J := fun h =>
      hc (mem_union_right _ (mem_image.mpr ⟨i+1,h,rfl⟩))
    have hp := rise_end hi ha h2
    obtain ⟨hp',hp''⟩ := peak_mem.mp hp
    rcases outside_junk hi.le h1 with h|⟨k,hk,rfl⟩
    · exact False.elim ((peak_mem.mp h).2.1 ha)
    refine ⟨hp,⟨k,hk,rfl⟩,?_⟩
    obtain ⟨hk,hk'⟩ := peak_mem.mp hk
    have h := ((hf.2.2.2 _ hp' hp''.2).2 hp''.1).2.2.2 k (by omega) hk'.2 hk'.1
    have := landing_max hf hk hk'
    unfold drop rise
    omega

  /- An oversized drop keeps many small positive jumps unused. -/
  have small_shifts {N e i : ℕ} {J : Finset ℕ}
      (hf : frame (1000*N) e J) (he : 10000000*e ≤ N)
      (hi : i < N) (hd : goodD J i) (hbig : 1000*i+N < 2000*drop i) :
      ∃ T : Finset ℕ, e < T.card ∧ ∀ t ∈ T, e+2 ≤ t ∧ t ≤ N ∧
        ∀ j < 1000*N, rise j ≠ t := by
    let b := i+20*e
    let t := i/2+N/5000
    let L := (range b).filter asc
    let W := (L ∪ fringe (1000*N) J).image rise
    let T := Icc (e+2) t \ W
    have h0 := hf.1
    have hb := hf.2.2.1 b (by unfold b; omega)
    have hu := ud b
    have hW : W.card ≤ U b + 320*e :=
      card_image_le.trans ((card_union_le ..).trans (Nat.add_le_add_left (fringe_size hf) _))
    have hc : (Icc (e+2) t).card ≤ T.card + W.card := by
      have h := card_sdiff_add_card_inter (Icc (e+2) t) W
      have h1 := card_le_card (inter_subset_right (s₁ := Icc (e+2) t) (s₂ := W))
      unfold T
      omega
    rw [Nat.card_Icc] at hc
    refine ⟨T,by unfold t at hc; unfold b at hb hu hW; omega,?_⟩
    intro s hs
    obtain ⟨hs,hwn⟩ := mem_sdiff.mp hs
    obtain ⟨hs,hst⟩ := mem_Icc.mp hs
    refine ⟨hs,by unfold t at hst; omega,?_⟩
    intro j hj hjs
    have ha : asc j := Nat.sub_pos_iff_lt.mp (show 0 < rise j by omega)
    have hx : j ∉ L ∪ fringe (1000*N) J := fun h => hwn (mem_image.mpr ⟨j,h,hjs⟩)
    have hbj : b ≤ j := le_of_not_gt (fun h =>
      hx (mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr h,ha⟩)))
    have hfr : j ∉ fringe (1000*N) J := fun h => hx (mem_union_right _ h)
    obtain ⟨hp,_,h1,_⟩ := rise_bounds hf hj ha hfr
    obtain ⟨hj',hd'⟩ := peak_mem.mp hp
    have h2 := drop_transport hf (by omega) hd hj' hd' (by unfold b at hbj; omega)
    unfold t at hst
    unfold b at hbj
    omega

  /- A compatible unused shift forces an earlier label, and that label cannot be low. -/
  have shift_prior {n i t : ℕ} (hi : i < n) (ht : 1 < t)
      (hg : 1 < Nat.gcd t (x i)) (hl : t < rise i)
      (hu : ∀ j < n, rise j ≠ t) : ∃ k ≤ i, x k = x i+t := by
    by_contra! h
    have hg' : 1 < Nat.gcd (x i+t) (x i) := by
      rw [Nat.add_comm,Nat.gcd_add_self_left]
      exact hg
    unfold rise at hl
    have hc := prior (i := i) (t := x i+t) (by omega)
      (show x i+t < x (i+1) by omega) hg' h
    rcases hc with he|⟨j,hj,he⟩
    · change ((x i+t : ℕ) : ℤ) - x i = 1 at he
      omega
    apply hu j (by omega)
    change ((x i+t : ℕ) : ℤ) - x i = (x (j+1) : ℤ) - x j at he
    unfold rise
    omega

  have shift_output {N e i t : ℕ} {J : Finset ℕ} (hf : frame (1000*N) e J)
      (he : 10000000*e ≤ N) (hi : i < 1000*N) (hi' : 30*N ≤ i)
      (ha : asc i) (hc : i ∉ fringe (1000*N) J)
      (ht : e+2 ≤ t) (ht' : t ≤ N) (hu : ∀ j < 1000*N, rise j ≠ t)
      (hg : 1 < Nat.gcd t (x i)) :
      x i+t ∈ (((range (940*N)).filter fun j => ¬asc j) ∪ junk (1000*N) J).image x := by
    obtain ⟨hp,⟨r,hr,hri⟩,h1,h2⟩ := rise_bounds hf hi ha hc
    obtain ⟨hp,hp'⟩ := peak_mem.mp hp
    have hmin := drop_min hf hp hp'
    have h3 := hf.2.2.1 (i+1) hp.le
    have h0 := hf.1
    obtain ⟨k,hk,hki⟩ := shift_prior hi (by omega) hg (by omega) hu
    refine mem_image.mpr ⟨k,?_,hki⟩
    by_cases hJ : k ∈ junk (1000*N) J
    · exact mem_union_right _ hJ
    rcases outside_junk (by omega : k ≤ 1000*N) hJ with hk'|⟨s,hs,hsk⟩
    · obtain ⟨hk',hd⟩ := peak_mem.mp hk'
      have := peak_high hf hk' hd
      exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr (by omega),hd.1⟩)
    obtain ⟨hr,hr'⟩ := peak_mem.mp hr
    obtain ⟨hs,hs'⟩ := peak_mem.mp hs
    have hlt : k < i := lt_of_le_of_ne hk (by intro h; rw [h] at hki; omega)
    have h := ((hf.2.2.2 r hr hr'.2).2 hr'.1).2.2.2 s (by omega) hs'.2 hs'.1
    rw [hsk,hri] at h
    omega

  /- There are too few available earlier peaks. This caps all retained drops. -/
  have drop_cap {N e : ℕ} {J : Finset ℕ}
      (hf : frame (1000*N) e J) (he : 10000000*e ≤ N)
      (hshift : ∀ S T V : Finset ℕ,
        S ⊆ vals (1000*N) → T ⊆ Icc 1 (1000*N) → V ⊆ vals (1000*N) →
        e < S.card → e < T.card →
        (∀ s ∈ S, ∀ t ∈ T, 1 < Nat.gcd t s → s+t ∈ V) → S.card ≤ V.card + 4*e)
      (i : ℕ) (hi : i < N) (hd : goodD J i) : 2000*drop i ≤ 1000*i+N := by
    by_contra! hbig
    obtain ⟨T,ht,hT⟩ := small_shifts hf he hi hd hbig
    let A := (range (1000*N)).filter asc
    let P := (range (30*N)).filter asc
    let Z := A \ (P ∪ fringe (1000*N) J)
    let S := Z.image x
    let W := (range (940*N)).filter (fun j => ¬asc j)
    let V := (W ∪ junk (1000*N) J).image x
    have h0 := hf.1
    have h1 : U (1000*N) ≤ S.card + (U (30*N) + 320*e) := by
      have h := card_sdiff_add_card_inter A (P ∪ fringe (1000*N) J)
      have hle : (A ∩ (P ∪ fringe (1000*N) J)).card ≤ P.card + 320*e :=
        (card_le_card (inter_subset_right ..)).trans
          ((card_union_le ..).trans (Nat.add_le_add_left (fringe_size hf) _))
      change A.card ≤ S.card + (P.card + 320*e)
      unfold S Z
      rw [card_image_of_injective _ inj]
      omega
    have h2 := sign_upper hf (1000*N) le_rfl
    have h3 := hf.2.2.1 (30*N) (by omega)
    have h4 := ud (1000*N)
    have h5 := ud (30*N)
    have h6 : V.card ≤ D (940*N) + 160*e :=
      card_image_le.trans ((card_union_le ..).trans (Nat.add_le_add_left (few_junk hf) _))
    have h7 := sign_upper hf (940*N) (by omega)
    have hS : S ⊆ vals (1000*N) := by
      intro s hs
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hs
      exact val_mem (mem_range.mp (mem_filter.mp (mem_sdiff.mp hj).1).1).le
    have hV : V ⊆ vals (1000*N) := by
      intro v hv
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
      apply val_mem
      rcases mem_union.mp hj with h|h
      · have := mem_range.mp (mem_filter.mp h).1
        omega
      have := mem_range.mp (mem_sdiff.mp h).1
      omega
    have hT' : T ⊆ Icc 1 (1000*N) := by
      intro t h
      obtain ⟨ht1,ht2,_⟩ := hT t h
      exact mem_Icc.mpr ⟨by omega,by omega⟩
    have hsum : ∀ s ∈ S, ∀ t ∈ T, 1 < Nat.gcd t s → s+t ∈ V := by
      intro s hs t h hg
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hs
      obtain ⟨hj,hj'⟩ := mem_sdiff.mp hj
      obtain ⟨hj,ha⟩ := mem_filter.mp hj
      have hl : 30*N ≤ j := le_of_not_gt fun hj =>
        hj' (mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr hj,ha⟩))
      obtain ⟨ht1,ht2,hu⟩ := hT t h
      exact shift_output hf he (mem_range.mp hj) hl ha
        (fun h => hj' (mem_union_right _ h)) ht1 ht2 hu hg
    have := hshift S T V hS hT' hV (by omega) ht hsum
    omega

  /- Use the cap to put sufficiently many early peaks below the cut. -/
  have gap_le_holes {i N t : ℕ} (hi : i ≤ N) (ht : t ≤ x i) :
      (gaps N t).card ≤ holes i := by
    let A := (range (i+1)).filter (fun j => x j ≤ x i)
    have hdis : Disjoint (gaps N t) (A.image x) := by
      apply disjoint_left.mpr
      intro z hz hv
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
      have h0 := mem_range.mp (mem_filter.mp hj).1
      exact (neargap _ hz).2.2 (val_mem (by omega))
    have hsub : gaps N t ∪ A.image x ⊆ Icc 1 (x i) := by
      intro z hz
      rcases mem_union.mp hz with h|h
      · obtain ⟨h1,h2,_⟩ := neargap _ h
        exact mem_Icc.mpr ⟨h1,h2.trans ht⟩
      obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      exact mem_Icc.mpr ⟨(large _).le,(mem_filter.mp hj).2⟩
    have h := card_le_card hsub
    rw [card_union_of_disjoint hdis,card_image_of_injective _ inj,Nat.card_Icc,
      Nat.add_sub_cancel] at h
    change (gaps N t).card ≤ x i - A.card
    omega

  have strong_window {N e : ℕ} {J : Finset ℕ}
      (hf : frame (1000*N) e J) (he : 10000000*e ≤ N)
      (hd : ∀ i < N, goodD J i → 2000*drop i ≤ 1000*i+N) :
      (gaps N (751*N/1000)).card ≤ e := by
    let t := 751*N/1000
    let b := 509*N/1000
    have h0 := hf.1
    by_contra! hbig
    have h1 : ∀ i < N, ¬asc i → i ∉ J → x (i+1) ≤ t := by
      intro i hi ha hj
      by_contra! hh
      have h := ((hf.2.2.2 i (by omega) hj).2 ha).1
      exact (not_le.mpr hbig) ((gap_le_holes (by omega : i+1 ≤ N) hh.le).trans h)
    have h2 : ∀ i < b, asc i → i+1 ∉ junk (1000*N) J → x (i+1) ≤ t := by
      intro i hi ha hc
      unfold b at hi
      obtain ⟨hj,hj'⟩ := peak_mem.mp (rise_end (by omega : i < 1000*N) ha hc)
      have h := hd (i+1) (by omega) hj'
      have hl := tight_landing hf hj hj'
      unfold drop at h
      unfold t
      omega
    have h := dest_count N b t J (junk (1000*N) J) h1 h2
    have h3 := few_junk hf
    have h4 := hf.2.1
    have h5 := hf.2.2.1 N (by omega)
    have h6 := sign_upper hf b (by unfold b; omega)
    have h7 := ud b
    unfold b t at *
    omega

  /- Choose the horizon and transfer the prefix estimate to individual rows. -/
  have dense_strong (hh : halfSigns) (ho : dropOrder) (C : ℕ) :
      ∃ B : ℕ, ∀ N ≥ B, C*(gaps N (751*N/1000)).card ≤ N := by
    let q := 10000000+C
    let K := 2000*q
    have hq : 0 < q := by unfold q; omega
    have hk : 0 < K := by unfold K; omega
    obtain ⟨P,hP⟩ := frames hh ho hk
    obtain ⟨Q,hQ⟩ := shift_control hk
    refine ⟨P+Q+q,?_⟩
    intro N hN
    let e := N/q
    have he : 1 ≤ e := (Nat.le_div_iff_mul_le hq).mpr (by omega)
    have he' : q*e ≤ N := Nat.mul_div_le N q
    have he'' : N < q*(e+1) := Nat.lt_mul_div_succ N hq
    have he0 : 10000000*e ≤ N :=
      (Nat.mul_le_mul_right e (show 10000000 ≤ q by unfold q; omega)).trans he'
    have he1 : 1000*N ≤ K*e := by
      unfold K
      have h0 := Nat.mul_le_mul_left q (show e+1 ≤ 2*e by omega)
      rw [Nat.mul_left_comm] at h0
      rw [Nat.mul_assoc]
      omega
    obtain ⟨J,hf⟩ := hP (1000*N) (by omega) e he1 (by omega)
    have hsh := hQ (1000*N) (by omega) e he1
    have hd := drop_cap hf he0 hsh
    exact (Nat.mul_le_mul (show C ≤ q by unfold q; omega) (strong_window hf he0 hd)).trans he'

  have bridge (hh : halfSigns) (ho : dropOrder) : OMA.R_oeis_a354727_c2_R2.H1 := by
    unfold OMA.R_oeis_a354727_c2_R2.H1
    simp only [x_eq]
    exact prefix_to_rows (fun i => 4*x i ≤ 3*i) (fun n => 751*n/1000)
      (dense_strong hh ho) 1000 (by decide) (by
        intro i j h hi
        change 999*i ≤ 1000*j at h
        omega)

  unfold H1 at hs
  unfold H2 at ho
  simp only [x_eq] at hs ho
  exact bridge hs ho

end OMA.R_oeis_a354727_c2_R2_H1_R1
