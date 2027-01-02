import OMAReductions.R_mo_235733_R2
import Mathlib

/-!
# An effective bound for odd near-perfect numbers with at most k distinct primes

Source: https://mathoverflow.net/questions/235733
Credit: @retiredrats

No primes or exponents are fixed. With G(y)=y*(1+2*y^2*4^k) we prove
n <= G iterated 2*k times at 1. This implies an elementary upper
bound with exponent (9^k-1)/2 on the base 1+2*4^k. The proof even
permits the full divisor d=n in sigma(n)=2*n+d.

Maintain a separate cutoff R(p) for each prime, initially 1. For
W=product R(p), let L=1+2*W^2*4^k. Raise one of the cutoffs whenever
p or p^e lies above it but at most L. Each update costs at most G(W)
in the new product; at most 2*k updates are possible.

At termination replace a missing prime power with known prime by
its limit abundancy p/(p-1), and use 1 for a missing prime. The error
is at most 4^k/L. The approximation P/Q has odd numerator and Q<=W.
A distinct value 2+1/t, t=n/d, would have distance at least 1/(2*Q^2).
Equality implies the denominator is odd, hence there are no limit
factors. Omitting any prime then strictly decreases the product.

Thus bounding the number of distinct prime factors suffices. The two
remaining questions concern such bounds with and without the prime 3.
-/

namespace OMA.R_mo_235733_R2_H1_R1
open OMA.S_mo_235733 (IsNearPerfect)
open ArithmeticFunction
open scoped ArithmeticFunction.sigma

def H1 : Prop := ∃ k : ℕ, ∀ n : ℕ, IsNearPerfect n → 4 < n.primeFactors.card →
    ¬ 2 ∣ n → 3 ∣ n → n.primeFactors.card ≤ k

def H2 : Prop := ∃ k : ℕ, ∀ n : ℕ, IsNearPerfect n → 4 < n.primeFactors.card →
    ¬ 2 ∣ n → ¬ 3 ∣ n → n.primeFactors.card ≤ k

namespace OddDefect
open Finset

/-- Raise one local cutoff at a time. There are at most two events per index:
its prime and its prime power. The product of the local cutoffs, not the largest
cutoff to the power k, bounds the denominator of the approximation. -/
theorem raise_cutoffs (S : Finset ℕ) (T F : ℕ → ℕ)
    (pos : ∀ m, 1 ≤ F m) (mono : Monotone F) (n : ℕ)
    (done : ∀ R : ℕ → ℕ, (∀ i ∈ S, 1 ≤ R i) →
      (∀ i ∈ S, (i ≤ R i ∨ F (∏ j ∈ S, R j) < i) ∧
        (T i ≤ R i ∨ F (∏ j ∈ S, R j) < T i)) → n ≤ ∏ i ∈ S, R i)
    (k : ℕ) (card : S.card ≤ k) :
    n ≤ (fun m => m*F m)^[2*k] 1 := by
  let G (m : ℕ) := m*F m
  have mg : Monotone G := fun _ _ h => Nat.mul_le_mul h (mono h)
  have grow (a t : ℕ) : a ≤ G^[t] a := by
    induction t with
    | zero => exact le_rfl
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      exact le_trans ih (Nat.le_mul_of_pos_right _ (pos _))
  let A (R : ℕ → ℕ) := S.filter (fun i => R i < i)
  let B (R : ℕ → ℕ) := S.filter (fun i => R i < T i)
  have induct (j : ℕ) (R : ℕ → ℕ) (good : ∀ i ∈ S, 1 ≤ R i)
      (lim : (A R).card + (B R).card ≤ j) :
      n ≤ G^[j] (∏ i ∈ S, R i) := by
    induction j generalizing R with
    | zero =>
      apply done R good
      intro i h
      have a : A R = ∅ := card_eq_zero.mp (by omega)
      have b : B R = ∅ := card_eq_zero.mp (by omega)
      have u : i ∉ A R := by simp [a]
      have v : i ∉ B R := by simp [b]
      simp only [A,B,mem_filter,h,true_and,not_lt] at u v
      exact ⟨Or.inl u,Or.inl v⟩
    | succ j ih =>
      let W := ∏ j ∈ S, R j
      by_cases all : ∀ i ∈ S, (i ≤ R i ∨ F W < i) ∧ (T i ≤ R i ∨ F W < T i)
      · exact le_trans (done R good all) (grow _ _)
      have event : ∃ i ∈ S, ∃ w : ℕ, R i < w ∧ w ≤ F W ∧ (w=i ∨ w=T i) := by
        by_contra! bad
        apply all
        intro i hi
        have u := bad i hi i
        have v := bad i hi (T i)
        omega
      obtain ⟨i,hi,w,up,small,eq⟩ := event
      let V (a : ℕ) := if a=i then w else R a
      have vi : V i = w := if_pos rfl
      have inc (a : ℕ) : R a ≤ V a := by
        by_cases e : a=i
        · rw [e,vi];exact up.le
        · simp only [V,if_neg e,le_refl]
      have subA : A V ⊆ A R := by
        intro a ha
        obtain ⟨h,lt⟩ := mem_filter.mp ha
        exact mem_filter.mpr ⟨h,lt_of_le_of_lt (inc _) lt⟩
      have subB : B V ⊆ B R := by
        intro a ha
        obtain ⟨h,lt⟩ := mem_filter.mp ha
        exact mem_filter.mpr ⟨h,lt_of_le_of_lt (inc _) lt⟩
      have cut : (A V).card + (B V).card ≤ j := by
        rcases eq with e|e
        · have c : A V ⊂ A R := (ssubset_iff_of_subset subA).mpr
            ⟨i,mem_filter.mpr ⟨hi,by omega⟩,fun h => by have := (mem_filter.mp h).2;omega⟩
          have := card_lt_card c
          have := card_le_card subB
          omega
        · have c : B V ⊂ B R := (ssubset_iff_of_subset subB).mpr
            ⟨i,mem_filter.mpr ⟨hi,by omega⟩,fun h => by have := (mem_filter.mp h).2;omega⟩
          have := card_lt_card c
          have := card_le_card subA
          omega
      have pv : (∏ a ∈ S, V a) ≤ G W := by
        calc
          _ ≤ ∏ a ∈ S, R a * (if a=i then w else 1) := by
            apply prod_le_prod (fun _ _ => Nat.zero_le _)
            intro a ha
            dsimp only [V]
            split
            · exact Nat.le_mul_of_pos_left _ (good a ha)
            · rw [mul_one]
          _ = W*w := by rw [prod_mul_distrib,prod_ite_eq' S i (fun _ => w),if_pos hi]
          _ ≤ _ := Nat.mul_le_mul_left _ small
      rw [Function.iterate_succ_apply]
      exact le_trans (ih V (fun a h => (good a h).trans (inc a)) cut) (mg.iterate j pv)
  have ac : (A (fun _ => 1)).card ≤ S.card := card_filter_le _ _
  have bc : (B (fun _ => 1)).card ≤ S.card := card_filter_le _ _
  simpa using induct (2*k) (fun _ => 1) (by simp) (by omega)

theorem prod_bound (s : Finset ℕ) (A : ℕ → ℚ) (h : ∀ i ∈ s, |A i| ≤ 2) :
    |∏ i ∈ s, A i| ≤ (2:ℚ)^s.card := by
  rw [Finset.abs_prod]
  simpa using Finset.prod_le_prod (f := fun i => |A i|) (g := fun _ => (2:ℚ))
    (fun _ _ => abs_nonneg _) h

theorem error_bound (s : Finset ℕ) (A B : ℕ → ℚ) (L : ℚ) (hL : 0 ≤ L)
    (ha : ∀ i ∈ s, |A i| ≤ 2) (hb : ∀ i ∈ s, |B i| ≤ 2)
    (err : ∀ i ∈ s, |A i-B i| *L ≤ 1) :
    |(∏ i ∈ s, A i)-(∏ i ∈ s, B i)| * L ≤ (4:ℚ)^s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s ni ih =>
    have ia := ha _ (mem_insert_self i s)
    have ib := err _ (mem_insert_self i s)
    have bnd : ∀ j ∈ s, |B j| ≤ 2 := fun j hj => hb j (mem_insert_of_mem hj)
    have sub := ih (fun j h => ha j (mem_insert_of_mem h)) bnd
      (fun j h => err j (mem_insert_of_mem h))
    let X := ∏ j ∈ s, A j
    let Y := ∏ j ∈ s, B j
    have cap : |Y| ≤ (4:ℚ)^s.card := le_trans (prod_bound s B bnd)
      (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
    rw [prod_insert ni,prod_insert ni,card_insert_of_notMem ni,pow_succ]
    change |A i*X-B i*Y| *L ≤ _
    rw [show A i*X-B i*Y=A i*(X-Y)+(A i-B i)*Y by ring]
    apply le_trans (mul_le_mul_of_nonneg_right (abs_add_le _ _) hL)
    rw [abs_mul,abs_mul,add_mul,mul_assoc,mul_right_comm |A i-B i|]
    have x1 := mul_le_mul ia sub (mul_nonneg (abs_nonneg _) hL) (by norm_num)
    have x2 := mul_le_mul ib cap (abs_nonneg _) (by norm_num)
    change |A i| * (|X-Y| *L) ≤ _ at x1
    linarith [pow_nonneg (by norm_num : (0:ℚ) ≤ 4) s.card]


private theorem odd_product (s : Finset ℕ) (A : ℕ → ℕ) (odd : ∀ i ∈ s, Odd (A i)) :
    Odd (∏ i ∈ s, A i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s ni ih =>
    rw [prod_insert ni]
    exact (odd i (mem_insert_self i s)).mul (ih (fun j hj => odd j (mem_insert_of_mem hj)))

private theorem separation {P Q t : ℕ} (odd : Odd P) (hq : 0 < Q) (ht : 0 < t)
    (ne : P*t ≠ (2*t+1)*Q) :
    1 ≤ 2*(Q:ℚ)^2 * |(2*(t:ℚ)+1)/t - (P:ℚ)/Q| := by
  have hp := Nat.odd_iff.mp odd
  have lo : (0:ℚ) < Q := by exact_mod_cast hq
  have pos : (0:ℚ) < t := by exact_mod_cast ht
  have lo1 : (1:ℚ) ≤ Q := by exact_mod_cast hq
  have key : (t:ℚ) ≤ 2*(Q:ℚ)* |(2*(t:ℚ)+1)*Q-P*t| := by
    by_cases small : t ≤ 2*Q
    · have one : (1:ℚ) ≤ |(2*(t:ℚ)+1)*Q-P*t| := by
        rcases lt_or_gt_of_ne ne with l|l
        · have k : P*t+1 ≤ (2*t+1)*Q := by omega
          have h : (P:ℚ)*t+1 ≤ (2*(t:ℚ)+1)*Q := by exact_mod_cast k
          exact le_trans (by linarith : (1:ℚ) ≤ (2*(t:ℚ)+1)*Q-P*t) (le_abs_self _)
        · have k : (2*t+1)*Q+1 ≤ P*t := by omega
          have h : (2*(t:ℚ)+1)*Q+1 ≤ (P:ℚ)*t := by exact_mod_cast k
          exact le_trans (by linarith : (1:ℚ) ≤ -((2*(t:ℚ)+1)*Q-P*t)) (neg_le_abs _)
      exact le_trans (by exact_mod_cast small : (t:ℚ) ≤ 2*(Q:ℚ)) (by
        simpa using mul_le_mul_of_nonneg_left one (by positivity : (0:ℚ) ≤ 2*(Q:ℚ)))
    have big : 2*(Q:ℚ) < t := by exact_mod_cast (show 2*Q<t by omega)
    have half : (t:ℚ) ≤ 2* |(2*(t:ℚ)+1)*Q-P*t| := by
      rcases lt_or_gt_of_ne (by omega : P ≠ 2*Q) with a|a
      · have gap : (P:ℚ)+1 ≤ 2*(Q:ℚ) := by exact_mod_cast (show P+1≤2*Q by omega)
        nlinarith [mul_le_mul_of_nonneg_right gap pos.le, le_abs_self ((2*(t:ℚ)+1)*Q-P*t)]
      · have gap : 2*(Q:ℚ)+1 ≤ P := by exact_mod_cast (show 2*Q+1≤P by omega)
        nlinarith [mul_le_mul_of_nonneg_right gap pos.le, neg_le_abs ((2*(t:ℚ)+1)*Q-P*t)]
    exact le_trans half (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
  rw [div_sub_div _ _ pos.ne' lo.ne',abs_div,abs_of_pos (mul_pos pos lo)]
  field_simp
  rw [mul_comm (Q:ℚ) (2*(t:ℚ)+1),mul_comm (t:ℚ) (P:ℚ)]
  exact key

private theorem nearby {p t s b L : ℕ} (p2 : 2 ≤ p) (podd : p%2=1) (t1 : 1 < t)
    (form : s*(p-1)+1=p*t) (bp : 0 < b) 
    (pgap : p ≤ b ∨ L < p) (tgap : t ≤ b ∨ L < t) :
    let P := if p ≤ b then (if t ≤ b then s else p) else 1
    let Q := if p ≤ b then (if t ≤ b then t else p-1) else 1
    0 < Q ∧ Q ≤ b ∧ 0 < (s:ℚ)/t ∧ 0 < (P:ℚ)/Q ∧
    |(s:ℚ)/t| ≤ 2 ∧ |(P:ℚ)/Q| ≤ 2 ∧ |(s:ℚ)/t-P/Q| * L ≤ 1 ∧
    (¬ 2 ∣ Q → (P:ℚ)/Q ≤ (s:ℚ)/t ∧ (b < t → (P:ℚ)/Q < (s:ℚ)/t)) := by
  intro P Q
  have u : 0 < p-1 := by omega
  have f : (p-1)*t+t=p*t := by rw [← Nat.succ_mul,show (p-1).succ=p by omega]
  have bigger : t < s := by
    by_contra! bad
    nlinarith [Nat.mul_le_mul_right (p-1) bad]
  have su : s ≤ 2*t := by
    by_contra! bad
    have a := Nat.mul_lt_mul_of_pos_right bad u
    nlinarith [Nat.mul_le_mul_right t (by omega : p≤2*(p-1))]
  have pos : (0:ℚ) < t := by exact_mod_cast (by omega : 0 < t)
  have one : (1:ℚ) < (s:ℚ)/t := (one_lt_div pos).mpr (by exact_mod_cast bigger)
  have high : (s:ℚ)/t ≤ 2 := (div_le_iff₀ pos).mpr (by exact_mod_cast su)
  have sp : (0:ℚ) < (s:ℚ)/t := by linarith
  have ab : |(s:ℚ)/t| ≤ 2 := by rwa [abs_of_pos sp]
  have ff : (s:ℚ)*((p-1:ℕ):ℚ)+1=p*t := by exact_mod_cast form
  have vp : (0:ℚ) < (p-1:ℕ) := by exact_mod_cast u
  by_cases small : p ≤ b
  · by_cases min : t ≤ b
    · dsimp only [P,Q]
      simp only [if_pos small,if_pos min]
      exact ⟨by omega,min,sp,sp,ab,ab,by simp,fun _ => ⟨le_rfl,fun h => by omega⟩⟩
    · dsimp only [P,Q]
      simp only [if_pos small,if_neg min]
      have tp : (L:ℚ) < t := by exact_mod_cast (by omega : L<t)
      have pp : (0:ℚ) < p := by exact_mod_cast (by omega : 0<p)
      refine ⟨u,by omega,sp,by positivity,ab,?_,?_,?_⟩
      · rw [abs_of_pos (by positivity)]
        exact (div_le_iff₀ vp).mpr (by exact_mod_cast (by omega : p ≤ 2*(p-1)))
      · have val : (s:ℚ)/t-p/((p-1:ℕ):ℚ) = -1/((t:ℚ)*(p-1:ℕ)) := by
          field_simp
          linarith
        rw [val,abs_div,abs_neg,abs_one,abs_of_pos (mul_pos pos vp)]
        field_simp
        have pp1 : (1:ℚ) ≤ (p-1:ℕ) := by exact_mod_cast u
        nlinarith
      · intro od
        have po : p%2=1 := by omega
        omega
  · dsimp only [P,Q]
    simp only [if_neg small, Nat.cast_one, div_one]
    refine ⟨by decide,bp,sp,by norm_num,ab,by norm_num,?_,fun _ => ⟨one.le,fun _ => one⟩⟩
    rw [abs_of_pos (sub_pos.mpr one)]
    have low : (L:ℚ) ≤ (p-1:ℕ) := by exact_mod_cast (by omega : L≤p-1)
    apply le_trans (mul_le_mul_of_nonneg_left low (sub_pos.mpr one).le)
    have pred : ((p-1:ℕ):ℚ)+1=p := by exact_mod_cast (show p-1+1=p by omega)
    field_simp
    nlinarith


/- A finite collection of prime-power abundancies cannot straddle an empty scale. -/
set_option maxHeartbeats 900000 in
theorem no_jump (S : Finset ℕ) (T U : ℕ → ℕ) (t k L : ℕ) (R : ℕ → ℕ)
    (size : S.card ≤ k) (bp : ∀ i ∈ S, 0 < R i)
    (limit : 2*(∏ i ∈ S, R i)^2*4^k < L) (tp : 0 < t) (todd : Odd t)
    (factors : ∀ i ∈ S, 2 ≤ i ∧ i%2=1 ∧ 1 < T i ∧ Odd (U i) ∧ U i*(i-1)+1=i*T i)
    (target : (∏ i ∈ S, (U i : ℚ)/T i) = (2*(t:ℚ)+1)/t)
    (gap : ∀ i ∈ S, (i ≤ R i ∨ L < i) ∧ (T i ≤ R i ∨ L < T i)) :
    ∀ i ∈ S, T i ≤ R i := by
  let P (i : ℕ) := if i ≤ R i then (if T i ≤ R i then U i else i) else 1
  let Q (i : ℕ) := if i ≤ R i then (if T i ≤ R i then T i else i-1) else 1
  let A (i : ℕ) := (U i : ℚ)/T i
  let B (i : ℕ) := (P i : ℚ)/Q i
  have est (i : ℕ) (h : i ∈ S) : 0 < Q i ∧ Q i ≤ R i ∧ 0 < A i ∧ 0 < B i ∧
      |A i| ≤ 2 ∧ |B i| ≤ 2 ∧ |A i-B i| * L ≤ 1 ∧
      (¬ 2 ∣ Q i → B i ≤ A i ∧ (R i < T i → B i < A i)) := by
    obtain ⟨p,odd,ti,_,eq⟩ := factors i h
    exact nearby p odd ti eq (bp i h) (gap i h).1 (gap i h).2
  let x := ∏ i ∈ S, P i
  let y := ∏ i ∈ S, Q i
  have odd : Odd x := by
    apply odd_product
    intro i h
    obtain ⟨_,io,_,uo,_⟩ := factors i h
    dsimp only [P]
    split
    · split
      · exact uo
      · exact Nat.odd_iff.mpr io
    · decide
  have yp : 0 < y := Finset.prod_pos (fun i h => (est i h).1)
  have cap : y ≤ (∏ i ∈ S, R i) :=
    Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun i h => (est i h).2.1)
  have product : (∏ i ∈ S, B i) = (x:ℚ)/y := by
    dsimp only [x,y,B]
    rw [prod_div_distrib,Nat.cast_prod,Nat.cast_prod]
  have err := error_bound S A B (L:ℚ) (by positivity)
    (fun i h => (est i h).2.2.2.2.1) (fun i h => (est i h).2.2.2.2.2.1)
    (fun i h => (est i h).2.2.2.2.2.2.1)
  have orig : (∏ i ∈ S, A i) = (2*(t:ℚ)+1)/t := target
  rw [orig,product] at err
  have equal : x*t = (2*t+1)*y := by
    by_contra bad
    have sep := separation odd yp tp bad
    have v : 2*y^2*4^S.card < L :=
      lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left cap 2))
        (Nat.pow_le_pow_right (by decide) size)) limit
    have w : 2*(y:ℚ)^2*4^S.card < L := by exact_mod_cast v
    have a := mul_le_mul_of_nonneg_right sep (by positivity : (0:ℚ) ≤ L)
    have z := mul_le_mul_of_nonneg_left err (by positivity : (0:ℚ) ≤ 2*(y:ℚ)^2)
    linarith
  have no2 : ¬ 2 ∣ y := by
    intro h
    have dt := dvd_mul_of_dvd_right h (2*t+1)
    rw [← equal] at dt
    exact (Nat.not_even_iff_odd.mpr (odd.mul todd)) (even_iff_two_dvd.mpr dt)
  have each (i : ℕ) (hi : i ∈ S) : B i ≤ A i ∧ (R i < T i → B i < A i) := by
    apply (est i hi).2.2.2.2.2.2.2
    exact fun e => no2 (e.trans (Finset.dvd_prod_of_mem Q hi))
  intro i hi
  by_contra! exceed
  have less := Finset.prod_lt_prod (s := S) (f := B) (g := A)
    (fun j h => (est j h).2.2.2.1) (fun j h => (each j h).1)
    ⟨i,hi,(each i hi).2 exceed⟩
  rw [product,orig] at less
  have mul : (x:ℚ)*t = (2*(t:ℚ)+1)*y := by exact_mod_cast equal
  exact less.ne ((div_eq_div_iff (by positivity) (by positivity)).mpr mul)


open ArithmeticFunction
open scoped ArithmeticFunction.sigma

/-- An explicit bound for odd n with sigma(n) - 2n a divisor of n.
Neither the omitted divisor nor a bound for the primes is fixed. -/
theorem effective_bound (n k : ℕ) (hn : 0 < n) (ho : ¬ 2 ∣ n)
    (defect : ∃ d : ℕ, d ∣ n ∧ σ 1 n = 2*n+d) (size : n.primeFactors.card ≤ k) :
    let G : ℕ → ℕ := fun y => y*(1+2*y^2*4^k)
    n ≤ G^[2*k] 1 := by
  intro G
  let S := n.primeFactors
  let T (p : ℕ) := p^n.factorization p
  let U (p : ℕ) := σ 1 (T p)
  obtain ⟨d,dv,eq⟩ := defect
  obtain ⟨t,nt⟩ := dv
  have tp := Nat.pos_of_mul_pos_left (show 0 < d*t by omega)
  have to' : Odd t := by
    apply Nat.not_even_iff_odd.mp
    intro h
    exact ho (nt.symm ▸ dvd_mul_of_dvd_right (even_iff_two_dvd.mp h) d)
  have noD : ¬ 2 ∣ d := fun h => ho (h.trans ⟨t,nt⟩)
  have total : ∏ i ∈ S, T i = n := (Nat.prod_primeFactors_pow_factorization hn.ne').symm
  have sums : ∏ i ∈ S, U i = σ 1 n := by
    exact (isMultiplicative_sigma.multiplicative_factorization _ hn.ne').symm
  have ratio : (∏ i ∈ S, (U i : ℚ)/T i) = (2*(t:ℚ)+1)/t := by
    rw [prod_div_distrib,← Nat.cast_prod,← Nat.cast_prod,sums,total,eq]
    apply (div_eq_div_iff (by positivity : (n:ℚ) ≠ 0) (by positivity)).mpr
    push_cast
    have t1 : (n:ℚ)=d*t := by exact_mod_cast nt
    rw [t1];ring
  have fac (i : ℕ) (hi : i ∈ S) : 2 ≤ i ∧ i%2=1 ∧ 1 < T i ∧ Odd (U i) ∧
      U i*(i-1)+1=i*T i := by
    obtain ⟨pr,dd,nz⟩ := Nat.mem_primeFactors.mp hi
    have ne : i ≠ 2 := fun h => ho (h ▸ dd)
    have ht : 1 < T i := lt_of_lt_of_le pr.one_lt
      (Nat.le_self_pow (pr.factorization_pos_of_dvd nz dd).ne' i)
    have uodd : Odd (U i) := by
      have ud := Finset.dvd_prod_of_mem U hi
      rw [sums,eq] at ud
      have bad : ¬ 2 ∣ U i := fun h => noD
        ((Nat.dvd_add_iff_right (dvd_mul_right 2 n)).mpr (h.trans ud))
      exact Nat.odd_iff.mpr (by omega)
    refine ⟨pr.two_le,pr.eq_two_or_odd.resolve_left ne,ht,uodd,?_⟩
    have series := geom_sum_mul_add (i-1) (n.factorization i+1)
    rw [Nat.sub_add_cancel pr.one_lt.le,pow_succ',← sigma_one_apply_prime_pow pr] at series
    exact series
  let F (m : ℕ) := 1+2*m^2*4^k
  have mf : Monotone F := by
    intro a b ab
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ab 2))) _
  change n ≤ (fun m => m*F m)^[2*k] 1
  refine raise_cutoffs S T F (fun m => by dsimp only [F];omega) mf n ?_ k size
  intro R good gap
  have limit : 2*(∏ i ∈ S, R i)^2*4^k < F (∏ i ∈ S, R i) := by dsimp only [F];omega
  have cut := no_jump S T U t k _ R size good limit tp to' fac ratio gap
  exact le_trans total.symm.le (Finset.prod_le_prod (fun i _ => Nat.zero_le _) cut)
end OddDefect


private theorem iterate_bound (a i : ℕ) :
    (fun y : ℕ => y*(1+2*y^2*a))^[i] 1 ≤ (1+2*a)^((3^i-1)/2) := by
  induction i with
  | zero => simp
  | succ i ih =>
    let G (y : ℕ) := y*(1+2*y^2*a)
    let v := G^[i] 1
    have odd : 3^i%2=1 := Nat.odd_iff.mp (Odd.pow (by decide : Odd (3:ℕ)))
    have goal : (3^(i+1)-1)/2 = 1+3*((3^i-1)/2) := by rw [pow_succ];omega
    rw [Function.iterate_succ_apply',goal,pow_add,pow_one,mul_comm 3 ((3^i-1)/2),pow_mul]
    change v*(1+2*v^2*a) ≤ _
    apply le_trans (b := (1+2*a)*v^3)
    · nlinarith only [Nat.le_self_pow (by decide : 3 ≠ 0) v]
    · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ih 3)

/-- In particular there is an elementary closed bound with no iterated function. -/
theorem closed_bound (n k : ℕ) (hn : IsNearPerfect n)
    (odd : ¬ 2 ∣ n) (size : n.primeFactors.card ≤ k) :
    n ≤ (1+2*4^k)^((9^k-1)/2) := by
  obtain ⟨pos,d,mem,eq⟩ := hn
  have v := OddDefect.effective_bound n k pos odd
    ⟨d,(Nat.mem_properDivisors.mp mem).1,by rw [sigma_one_apply]; exact eq⟩ size
  have b := iterate_bound (4^k) (2*k)
  rw [pow_mul (3:ℕ) 2 k] at b
  exact le_trans v b



theorem finite_at_most (k : ℕ) :
    {n : ℕ | IsNearPerfect n ∧ ¬ 2 ∣ n ∧ n.primeFactors.card ≤ k}.Finite := by
  let G : ℕ → ℕ := fun y => y*(1+2*y^2*4^k)
  apply (Set.finite_Iic (G^[2*k] 1)).subset
  rintro n ⟨⟨hn,d,mem,e⟩,odd,size⟩
  exact OddDefect.effective_bound n k hn odd
    ⟨d,(Nat.mem_properDivisors.mp mem).1,by rw [sigma_one_apply]; exact e⟩ size

theorem main : H1 → H2 → OMA.R_mo_235733_R2.H1 := by
  rintro ⟨k,hk⟩ ⟨l,hl⟩
  apply (finite_at_most (k+l)).subset
  rintro n ⟨near,more,odd⟩
  refine ⟨near,odd,?_⟩
  by_cases three : 3 ∣ n
  · exact (hk n near more odd three).trans (Nat.le_add_right _ _)
  · exact (hl n near more odd three).trans (Nat.le_add_left _ _)

end OMA.R_mo_235733_R2_H1_R1
