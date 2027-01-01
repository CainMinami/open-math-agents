import OMAStatements.S_oeis_a328375
import Mathlib

/-!
# A328375 via a five-digit sieve

Passing from d decimal places to d+5, there are 3125 possible extensions
divisible by the new power of two. At least three have a 777 prefix.
Compress the remaining extensions to get a uniform bound for every interval.
-/
-- Credit: @kumagi
namespace OMA.R_oeis_a328375_R2
open Finset OMA.S_oeis_a328375

-- Credit: @manolosake
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a328375.R1.H3.R1.lean
lemma low_three (n : ℕ) (h : n % 1000 = 777) :
    Nat.digits 10 n = [7, 7, 7] ++ Nat.digits 10 (n / 10 / 10 / 10) := by
  have h₀ : n % 10 = 7 := by omega
  have h₁ : n / 10 % 10 = 7 := by omega
  have h₂ : n / 10 / 10 % 10 = 7 := by omega
  rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) (show n ≠ 0 by omega),
      Nat.digits_eq_cons_digits_div (by decide : 1 < 10) (show n / 10 ≠ 0 by omega),
      Nat.digits_eq_cons_digits_div (by decide : 1 < 10) (show n / 10 / 10 ≠ 0 by omega),
      h₀, h₁, h₂]
  rfl

lemma window_in_digits (j n : ℕ) (h : n / 10 ^ j % 1000 = 777) :
    [7, 7, 7] <:+: Nat.digits 10 n := by
  induction j generalizing n with
  | zero =>
    rw [low_three n (by simpa using h)]
    exact List.infix_append_left
  | succ j ih =>
    have hn : n ≠ 0 := by
      rintro rfl
      simp at h
    have h' : n / 10 / 10 ^ j % 1000 = 777 := by
      simpa only [Nat.div_div_eq_div_mul, pow_succ'] using h
    obtain ⟨pre, post, hp⟩ := ih (n / 10) h'
    rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) hn]
    exact ⟨n % 10 :: pre, post, congrArg (List.cons (n % 10)) hp⟩

lemma has777_of_window (k j : ℕ)
    (h : 2 ^ k % 10 ^ (j + 3) / 10 ^ j = 777) : OMA.S_oeis_a328375.Has777 k := by
  rw [pow_add, Nat.mod_mul_right_div_self] at h
  simpa [OMA.S_oeis_a328375.Has777] using (window_in_digits j (2 ^ k) h).reverse

-- Credit: @manolosake
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a328375.R1.H3.R1.H1.lean
lemma order_five_pow (d : ℕ) : orderOf (2 : ZMod (5 ^ (d + 1))) = 4 * 5 ^ d := by
  have ofive : orderOf (2 : ZMod 5) = 4 := by
    apply (orderOf_eq_iff (by decide : 0 < 4)).2
    refine ⟨by decide, ?_⟩
    intro m hm hm'
    interval_cases m <;> decide
  let f := ZMod.castHom (dvd_pow_self 5 (by omega : d + 1 ≠ 0)) (ZMod 5)
  have div4 : 4 ∣ orderOf (2 : ZMod (5 ^ (d + 1))) := by
    have hd := orderOf_map_dvd f.toMonoidHom (2 : ZMod (5 ^ (d + 1)))
    simpa only [RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe, map_ofNat, ofive] using hd
  have h16 : orderOf ((2 : ZMod (5 ^ (d + 1))) ^ 4) = 5 ^ d := by
    have h := ZMod.orderOf_one_add_mul_prime (p := 5) (by decide) (by decide) 3 (by norm_num) d
    convert h using 2
    norm_num
  have hx := orderOf_pow_of_dvd (x := (2 : ZMod (5 ^ (d + 1)))) (by decide : (4 : ℕ) ≠ 0) div4
  rw [h16] at hx
  rw [hx]
  exact (Nat.mul_div_cancel' div4).symm

lemma period : ∀ d i j : ℕ, d + 1 ≤ i → d + 1 ≤ j →
    (2 ^ i ≡ 2 ^ j [MOD 10 ^ (d + 1)] ↔ i ≡ j [MOD 4 * 5 ^ d]) := by
  intro d i j hi hj
  have hfin : IsOfFinOrder (2 : ZMod (5 ^ (d + 1))) :=
    orderOf_pos_iff.mp (by rw [order_five_pow]; positivity)
  have h5 : 2 ^ i ≡ 2 ^ j [MOD 5 ^ (d + 1)] ↔ i ≡ j [MOD 4 * 5 ^ d] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    simpa only [Nat.cast_pow, Nat.cast_ofNat, order_five_pow] using
      (hfin.pow_eq_pow_iff_modEq (n := i) (m := j))
  have h2 : 2 ^ i ≡ 2 ^ j [MOD 2 ^ (d + 1)] :=
    (Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow 2 hi)).trans
      (Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow 2 hj)).symm
  have hc := (show Nat.Coprime 2 5 by decide).pow (d + 1) (d + 1)
  rw [show (10 : ℕ) ^ (d + 1) = 2 ^ (d + 1) * 5 ^ (d + 1) by rw [← mul_pow]; rfl,
      ← Nat.modEq_and_modEq_iff_modEq_mul hc]
  exact ⟨fun v => h5.mp v.2, fun v => ⟨h2, h5.mpr v⟩⟩


/-- If the low d digits agree, the next five-digit blocks agree modulo 32. -/
lemma lift_mod {x y d : ℕ} (hx : 2^(d+5) ∣ x) (hy : 2^(d+5) ∣ y)
    (e : x % 10^d = y % 10^d) : x / 10^d ≡ y / 10^d [MOD 32] := by
  have h : x ≡ y [MOD 2^(d+5)] :=
    (Nat.modEq_zero_iff_dvd.mpr hx).trans (Nat.modEq_zero_iff_dvd.mpr hy).symm
  have h' : 10^d * (x / 10^d) ≡ 10^d * (y / 10^d) [MOD 2^(d+5)] := by
    apply Nat.ModEq.add_left_cancel (show x % 10^d ≡ y % 10^d [MOD 2^(d+5)] from e ▸ Nat.ModEq.refl _)
    rwa [Nat.mod_add_div, Nat.mod_add_div]
  rw [show 10^d = 2^d * 5^d by rw [← mul_pow]; rfl, mul_assoc, mul_assoc, pow_add] at h'
  have h'' := Nat.ModEq.mul_left_cancel' (by positivity) h'
  rw [← mul_pow 2 5 d] at h''
  exact Nat.ModEq.cancel_left_of_coprime ((show Nat.Coprime 32 5 by decide).pow_right d) h''

lemma encode_inj (a b : ℕ) (ha : a < 100000) (hb : b < 100000)
    (na : a / 100 ≠ 777) (nb : b / 100 ≠ 777) (hm : a ≡ b [MOD 32])
    (eq : (if a < 77700 then a/32 else a/32 - 3) =
          (if b < 77700 then b/32 else b/32 - 3)) : a = b := by
  change a % 32 = b % 32 at hm
  split_ifs at eq <;> omega

lemma lift_count (d : ℕ) (S : Finset ℕ)
    (safe : ∀ k ∈ S, d+5 ≤ k ∧ 2^k / 10^(d+2) % 1000 ≠ 777) :
    (S.image fun k => 2^k % 10^(d+5)).card ≤
      (S.image fun k => 2^k % 10^d).card * 3122 := by
  let T := S.image fun k => 2^k % 10^(d+5)
  let P := S.image fun k => 2^k % 10^d
  let block := fun x : ℕ => x / 10^d
  let code := fun a : ℕ => if a < 77700 then a/32 else a/32 - 3
  let key := fun x : ℕ => (x % 10^d, code (block x))
  have info (x : ℕ) (h : x ∈ T) :
      x % 10^d ∈ P ∧ 2^(d+5) ∣ x ∧ block x < 100000 ∧ block x / 100 ≠ 777 := by
    obtain ⟨k,hk,rfl⟩ := mem_image.mp h
    obtain ⟨lo,hn⟩ := safe k hk
    refine ⟨mem_image.mpr ⟨k,hk,?_⟩, ?_, ?_, ?_⟩
    · exact (Nat.mod_mod_of_dvd _ (pow_dvd_pow 10 (by omega : d ≤ d+5))).symm
    · exact (Nat.dvd_mod_iff (pow_dvd_pow_of_dvd (by decide : 2 ∣ 10) (d+5))).mpr
        (pow_dvd_pow 2 lo)
    · unfold block
      rw [pow_add, Nat.mod_mul_right_div_self]
      exact Nat.mod_lt _ (by decide)
    · unfold block
      rw [Nat.div_div_eq_div_mul, show 10^d * 100 = 10^(d+2) by rw [pow_add]; rfl,
        show d+5 = (d+2)+3 by omega, pow_add 10 (d+2), Nat.mod_mul_right_div_self]
      exact hn
  have bound : T.card ≤ (P ×ˢ range 3122).card := by
    apply card_le_card_of_injOn key
    · intro x hx
      obtain ⟨hp,_,hb,ne⟩ := info x hx
      refine mem_product.mpr ⟨hp,mem_range.mpr ?_⟩
      change code (block x) < 3122
      unfold code
      split <;> omega
    · intro x hx y hy eq
      obtain ⟨_,dx,bx,nx⟩ := info x hx
      obtain ⟨_,dy,by',ny⟩ := info y hy
      obtain ⟨u,v⟩ := Prod.mk.inj eq
      have be := encode_inj (block x) (block y) bx by' nx ny (lift_mod dx dy u) v
      unfold block at be
      calc
        x = x % 10^d + 10^d * (x / 10^d) := (Nat.mod_add_div _ _).symm
        _ = y := by rw [u, be, Nat.mod_add_div]
  simpa only [card_product,card_range] using bound

lemma image_bound (m : ℕ) (S : Finset ℕ)
    (late : ∀ k ∈ S, 5*m+1 ≤ k)
    (miss : ∀ k ∈ S, ∀ i < m, 2^k / 10^(5*i+3) % 1000 ≠ 777) :
    (S.image fun k => 2^k % 10^(5*m+1)).card ≤ 4*3122^m := by
  induction m with
  | zero =>
    let P := (range 4).image fun r => 2^(1+r) % 10
    have sub : (S.image fun k => 2^k % 10^(5*0+1)) ⊆ P := by
      intro x hx
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hx
      have lo := late k hk
      refine mem_image.mpr ⟨(k-1)%4,mem_range.mpr (Nat.mod_lt _ (by decide)),?_⟩
      have hh := (Nat.mod_modEq (k-1) 4).add_left 1
      rw [show 1+(k-1) = k by omega] at hh
      exact (period 0 _ _ (by omega) (by omega)).mpr hh
    exact (card_le_card sub).trans (card_image_le.trans (by simp))
  | succ m ih =>
    have prev := ih (fun k hk => by have := late k hk; omega)
      (fun k hk i hi => miss k hk i (by omega))
    rw [show 5*(m+1)+1 = 5*m+1+5 by omega, pow_succ 3122, ← mul_assoc]
    refine (lift_count (5*m+1) S ?_).trans (Nat.mul_le_mul_right _ prev)
    intro k hk
    exact ⟨by have := late k hk; omega, miss k hk m (by omega)⟩

/-- Uniform bound on the number of survivors in a full period or any shorter interval. -/
lemma survivors (m A B : ℕ) (lo : 5*m+1 ≤ A) (len : B ≤ A+4*3125^m)
    (S : Finset ℕ) (sub : S ⊆ Ico A B)
    (miss : ∀ k ∈ S, ∀ i < m, 2^k / 10^(5*i+3) % 1000 ≠ 777) :
    S.card ≤ 4*3122^m := by
  have late (k : ℕ) (hk : k ∈ S) : 5*m+1 ≤ k := lo.trans (mem_Ico.mp (sub hk)).1
  have inj : Set.InjOn (fun k => 2^k % 10^(5*m+1)) (S : Set ℕ) := by
    intro i hi j hj eq
    have h := (period (5*m) i j (late i hi) (late j hj)).mp eq
    rw [pow_mul, show 5^5 = (3125 : ℕ) by rfl] at h
    obtain ⟨a,b⟩ := mem_Ico.mp (sub hi)
    obtain ⟨c,d⟩ := mem_Ico.mp (sub hj)
    have := (Nat.ModEq.sub_right a c h).eq_of_lt_of_lt (by omega) (by omega)
    omega
  have h := image_bound m S late miss
  rwa [card_image_of_injOn inj] at h

open Classical in
lemma exception_count (m A : ℕ) (lo : 5*m+1 ≤ A) :
    ((Ico A (A+4*3125^m)).filter fun k => ¬Has777 k).card ≤ 4*3122^m := by
  classical
  refine survivors m A (A+4*3125^m) lo le_rfl _ (filter_subset _ _) ?_
  intro k hk i _ hit
  exact (mem_filter.mp hk).2 (by
    simpa [Has777] using (window_in_digits (5*i+3) (2^k) hit).reverse)

lemma depth_cost (m : ℕ) : 5*m+1 ≤ 3122^m := by
  induction m with
  | zero => decide
  | succ m ih => rw [pow_succ]; omega

open Classical in
lemma arbitrary_interval (m A n : ℕ) (len : n ≤ 4*3125^m) :
    ((Ico A (A+n)).filter fun k => ¬Has777 k).card ≤ 5*3122^m := by
  classical
  let B := A + (5*m+1)
  let E := (Ico B (B+4*3125^m)).filter fun k => ¬Has777 k
  have sub : ((Ico A (A+n)).filter fun k => ¬Has777 k) ⊆ Ico A B ∪ E := by
    intro k hk
    obtain ⟨h,hk'⟩ := mem_filter.mp hk
    obtain ⟨l,r⟩ := mem_Ico.mp h
    rcases lt_or_ge k B with u|u
    · exact mem_union_left _ (mem_Ico.mpr ⟨l,u⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_Ico.mpr ⟨u,by unfold B; omega⟩,hk'⟩)
  have hb : E.card ≤ 4*3122^m := exception_count m B (by unfold B; omega)
  have := (card_le_card sub).trans (card_union_le _ _)
  rw [Nat.card_Ico] at this
  have hc := depth_cost m
  have eq : B-A = 5*m+1 := by unfold B; omega
  omega

open Classical in
/-- The complement has upper Banach density zero. -/
lemma uniform_density (ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℕ, ∀ n ≥ M, ∀ A : ℕ,
      (((Ico A (A+n)).filter fun k => ¬Has777 k).card : ℝ) ≤ ε*n := by
  classical
  obtain ⟨r,hr⟩ := exists_pow_lt_of_lt_one (show 0 < ε/15610 by positivity)
    (show (3122:ℝ)/3125 < 1 by norm_num)
  refine ⟨3125^r, ?_⟩
  intro n hn A
  let q := Nat.log 3125 n
  have rq : r ≤ q := by
    have h := Nat.log_mono_right (b := 3125) hn
    rwa [Nat.log_pow (by decide : 1 < 3125)] at h
  have ln : 3125^q ≤ n := Nat.pow_log_le_self _ (ne_of_gt (lt_of_lt_of_le (by positivity : 0 < (3125:ℕ)^r) hn))
  have un : n < 3125^(q+1) := Nat.lt_pow_succ_log_self (by decide) n
  have bound := arbitrary_interval (q+1) A n (by omega)
  have hq := (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 3122/3125)
    (by norm_num : (3122:ℝ)/3125 ≤ 1) rq).trans hr.le
  rw [div_pow, div_le_div_iff₀ (by positivity) (by norm_num)] at hq
  calc
    _ ≤ 5*(3122:ℝ)^(q+1) := by exact_mod_cast bound
    _ ≤ ε*3125^q := by rw [pow_succ]; linarith
    _ ≤ ε*n := mul_le_mul_of_nonneg_left (by exact_mod_cast ln) hε.le

/-- Schoenfield's progression from the OEIS entry gives infinitude. -/
lemma frequent : (Set.ofPred Has777).Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro B
  let k := 40 + 500*B
  have same : k ≡ 40 [MOD 4*5^3] := by
    change (40+500*B)%500 = 40%500
    omega
  have he : 2^k % 10^4 = 2^40 % 10^4 :=
    (period 3 k 40 (by unfold k; omega) (by decide)).mpr same
  refine ⟨k, ?_, by unfold k; omega⟩
  apply has777_of_window k 1
  rw [he]
  decide

/-- Unconditional first-order asymptotic for the one-indexed sequence. -/
lemma asymptotic :
    Filter.Tendsto (fun n : ℕ => (Nat.nth Has777 (n-1) : ℝ) / n)
      Filter.atTop (nhds 1) := by
  classical
  rw [Metric.tendsto_atTop]
  intro ε he
  obtain ⟨M,hM⟩ := uniform_density (ε/(1+ε)) (by positivity)
  refine ⟨M+1, ?_⟩
  intro n hn
  let x := Nat.nth Has777 (n-1)
  have zero : ¬ Has777 0 := by
    unfold Has777
    rw [pow_zero, Nat.digits_of_lt 10 1 (by decide) (by decide)]
    decide
  have pos : 0 < x := by
    have hit : Has777 x := Nat.nth_mem_of_infinite frequent _
    by_contra! h
    have eq : x = 0 := by omega
    exact zero (eq ▸ hit)
  have hc : Nat.count Has777 x = n-1 := Nat.count_nth_of_infinite frequent _
  let D := (range x).filter fun k => ¬Has777 k
  have eq : n-1 + D.card = x := by
    rw [← hc, Nat.count_eq_card_filter_range]
    exact (card_filter_add_card_filter_not Has777).trans (card_range _)
  have nz : 0 < D.card := by
    apply card_pos.mpr
    exact ⟨0, mem_filter.mpr ⟨mem_range.mpr pos, zero⟩⟩
  have lo : n ≤ x := by omega
  have de : (D.card : ℝ) ≤ ε/(1+ε)*x := by
    simpa only [zero_add,Nat.Ico_zero_eq_range,D] using hM x (by omega) 0
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at de
  have ec : (n : ℝ) + D.card = x + 1 := by
    exact_mod_cast (show n + D.card = x + 1 by omega)
  have pn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  change dist ((x : ℝ)/n) 1 < ε
  have lower : (1:ℝ) ≤ (x : ℝ)/n := by
    rw [le_div_iff₀ pn, one_mul]
    exact_mod_cast lo
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr lower), sub_lt_iff_lt_add,
    div_lt_iff₀ pn]
  have ee := congrArg (fun t : ℝ => t * ε) ec
  linarith only [ee,ec,de,he]

-- Finite prefix count as in R1 by @goldjoshua81-dev.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a328375.R1.lean
open Classical in
def H1 : Prop := Nat.count Has777 34160 = 30536

/-- Finite verification before the moment estimate takes over. -/
def H2 : Prop := ∀ k : ℕ, 34160 ≤ k → k < 160000 → Has777 k

/-- Negative exponential moment of the number of higher hits, restricted
to the sparse set left by the five-place sieve. -/
def H3 : Prop :=
  ∀ A : ℕ, 160000 ≤ A →
    let m := Nat.log 3125 A + 1
    let S := (Ico A (A+A)).filter fun k =>
      ∀ i ∈ range m, 2^k / 10^(5*i+3) % 1000 ≠ 777
    let hits := fun k : ℕ => ((Ico (5*m+1) k).filter fun j =>
      2^k / 10^j % 1000 = 777).card
    (8 * (3122:ℝ)^m) * (∑ k ∈ S, (1/2:ℝ)^(hits k)) ≤ S.card

lemma late_depth (A : ℕ) (ha : 160000 ≤ A) :
    5*(Nat.log 3125 A + 1)+1 ≤ A := by
  have bound (q : ℕ) : 11*q+1 ≤ 3125^q := by
    induction q with
    | zero => decide
    | succ q ih => rw [pow_succ]; omega
  have := (bound (Nat.log 3125 A)).trans (Nat.pow_log_le_self _ (by omega : A ≠ 0))
  omega

lemma tail (high : H3) (A : ℕ) (ha : 160000 ≤ A) : Has777 A := by
  let m := Nat.log 3125 A + 1
  let S := (Ico A (A+A)).filter fun k =>
    ∀ i ∈ range m, 2^k / 10^(5*i+3) % 1000 ≠ 777
  let hits := fun k : ℕ => ((Ico (5*m+1) k).filter fun j =>
    2^k / 10^j % 1000 = 777).card
  have len : A < 3125^m := Nat.lt_pow_succ_log_self (by decide) A
  have bound : S.card ≤ 4*3122^m :=
    survivors m A (A+A) (late_depth A ha) (by omega) S (filter_subset _ _)
      (fun _ h i hi => (mem_filter.mp h).2 i (mem_range.mpr hi))
  have moment : (8 * (3122:ℝ)^m) * (∑ k ∈ S, (1/2:ℝ)^(hits k)) ≤ S.card :=
    high A ha
  by_contra miss
  have none (j : ℕ) : 2^A / 10^j % 1000 ≠ 777 := fun h =>
    miss (by simpa [Has777] using (window_in_digits j (2^A) h).reverse)
  have mem : A ∈ S := mem_filter.mpr ⟨mem_Ico.mpr ⟨le_rfl,by omega⟩, fun i _ => none _⟩
  have zero : hits A = 0 := by
    unfold hits
    rw [card_eq_zero, filter_eq_empty_iff]
    exact fun j _ => none j
  have big : 1 ≤ ∑ k ∈ S, (1/2:ℝ)^(hits k) := by
    have h := single_le_sum (f := fun k => (1/2:ℝ)^(hits k))
      (fun _ _ => by positivity) mem
    simpa only [zero,pow_zero] using h
  have ub : (S.card : ℝ) ≤ 4*(3122:ℝ)^m := by exact_mod_cast bound
  have lb := mul_le_mul_of_nonneg_left big (show 0 ≤ 8*(3122:ℝ)^m by positivity)
  linarith [show (0:ℝ) < 3122^m by positivity]

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a328375.main := by
  classical
  intro cnt mid high
  have all (k : ℕ) (hk : 34160 ≤ k) : Has777 k := by
    rcases lt_or_ge k 160000 with h|h
    · exact mid k hk h
    · exact tail high k h
  have counts (k : ℕ) (hk : 34160 ≤ k) : Nat.count Has777 k + 3624 = k := by
    induction k, hk using Nat.le_induction with
    | base => exact congrArg (fun a : ℕ => a+3624) (show Nat.count Has777 34160 = 30536 from cnt)
    | succ k hk ih =>
      rw [Nat.count_succ, if_pos (all k hk)]
      omega
  intro n hn
  have le : 34160 ≤ n+3623 := by omega
  have eq : n-1 = Nat.count Has777 (n+3623) := by have := counts _ le; omega
  rw [eq]
  exact Nat.nth_count (all _ le)

end OMA.R_oeis_a328375_R2

