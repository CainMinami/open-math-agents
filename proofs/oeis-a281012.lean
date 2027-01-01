import OMAStatements.S_oeis_a281012
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A281012: terrace widths and middle divisors

Portions copyright 2026 Guillaume Baud and the Left to Solve contributors.
The divisor-count argument is adapted from SulkBash's merged A240542 proof
(https://github.com/lefttosolve2/open-math-agents/pull/54220), under Apache-2.0.
Here it works directly with the integer bounds and the A281012 definitions.
License: https://www.apache.org/licenses/LICENSE-2.0
-/

namespace OMA.P_oeis_a281012

open OMA.S_oeis_a281012 Finset

abbrev S (n : ℕ) := (Icc 1 n).filter (fun k => k*(k+1)/2 ≤ n)
def sign (k : ℕ) : ℤ := if k%2=1 then 1 else -1

lemma row (n : ℕ) : diagonal n =
    ∑ k∈S n,sign k*(((n-k*(k+1)/2)/k+1:ℕ):ℤ) := by
  rw [diagonal,sum_filter]
  exact sum_congr rfl fun k _ => by unfold columnValue sign; split_ifs <;> simp

lemma tri_ge (k : ℕ) : k ≤ k * (k + 1) / 2 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · rw [Nat.le_div_iff_mul_le (by norm_num)]; nlinarith

lemma a_diff (m : ℕ) : diagonal (m+1) - diagonal m =
    ∑ k∈S (m+1),sign k*(if k ∣ m+1-k*(k+1)/2 then 1 else 0) := by
  have hS : S m=(S (m+1)).filter (fun k => k*(k+1)/2≤m) := by
    ext k
    simp only [S,mem_filter,mem_Icc]
    have := tri_ge k
    omega
  rw [row,row,hS,sum_filter (p:=fun k => k*(k+1)/2≤m),←sum_sub_distrib]
  refine sum_congr rfl (fun k hk => ?_)
  simp only [mem_filter, mem_Icc] at hk
  obtain ⟨⟨hk1, _⟩, hkt⟩ := hk
  by_cases hle : k * (k + 1) / 2 ≤ m
  · rw [if_pos hle]
    have e1 : m + 1 - k * (k + 1) / 2 = (m - k * (k + 1) / 2) + 1 := by omega
    rw [e1, Nat.succ_div]
    split_ifs <;> push_cast <;> ring
  · rw [if_neg hle]
    have e1 : m + 1 - k * (k + 1) / 2 = 0 := by omega
    rw [e1]
    simp

lemma tri_odd (r : ℕ) : (2 * r + 1) * (2 * r + 1 + 1) / 2 = (2 * r + 1) * (r + 1) := by
  rw [show (2 * r + 1) * (2 * r + 1 + 1) = 2 * ((2 * r + 1) * (r + 1)) by ring,
    Nat.mul_div_cancel_left _ (by norm_num)]

lemma tri_even (j : ℕ) : (2 * j) * (2 * j + 1) / 2 = j * (2 * j + 1) := by
  rw [show (2 * j) * (2 * j + 1) = 2 * (j * (2 * j + 1)) by ring,
    Nat.mul_div_cancel_left _ (by norm_num)]

/-- the odd columns that increase by one are the odd divisors `d` with `d² < 2N` -/
lemma odd_part (N : ℕ) (hN : 0 < N) :
    ((S N).filter (fun k => Odd k)).filter (fun k => k ∣ N - k * (k + 1) / 2) =
      N.divisors.filter (fun d => Odd d ∧ d * d < 2 * N) := by
  ext k
  simp only [mem_filter, mem_Icc, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨⟨⟨hk1, hkN⟩, ht⟩, hodd⟩, hdvd⟩
    obtain ⟨r, rfl⟩ := hodd
    rw [tri_odd] at ht hdvd
    have hdt : (2 * r + 1) ∣ (2 * r + 1) * (r + 1) := Dvd.intro _ rfl
    have hkd : (2 * r + 1) ∣ N := by
      have := Nat.dvd_add hdvd hdt
      rwa [Nat.sub_add_cancel ht] at this
    refine ⟨⟨hkd, hN.ne'⟩, ⟨r, rfl⟩, ?_⟩
    nlinarith
  · rintro ⟨⟨hkd, _⟩, hodd, hsq⟩
    obtain ⟨r, rfl⟩ := hodd
    obtain ⟨q, hq⟩ := hkd
    have hle : (2 * r + 1) * (r + 1) ≤ N := by
      have h1 : 2 * r + 1 < 2 * q := by nlinarith
      rw [hq]; exact Nat.mul_le_mul_left _ (by omega)
    have hkN : 2 * r + 1 ≤ N := by rw [hq]; exact Nat.le_mul_of_pos_right _ (by nlinarith)
    refine ⟨⟨⟨⟨by omega, hkN⟩, ?_⟩, ⟨r, rfl⟩⟩, ?_⟩
    · rw [tri_odd]; exact hle
    · rw [tri_odd]
      exact Nat.dvd_sub (⟨q, hq⟩ : (2 * r + 1) ∣ N) (Dvd.intro _ rfl)

-- Double the divisors below the middle band. Those that remain
-- divisors give exactly the even divisors below the upper edge.
-- The others give exactly the even columns that increase.
abbrev low (n : ℕ) := n.divisors.filter (fun d => 2*d*d<n)
abbrev high (n : ℕ) := n.divisors.filter (fun d => d*d<2*n)

lemma doubles (n) : (high n).filter (fun d => ¬Odd d) =
    ((low n).filter fun d => 2*d ∣ n).image (2*·) := by
  ext x
  simp only [mem_filter,mem_image,Nat.mem_divisors,Nat.not_odd_iff_even]
  constructor
  · rintro ⟨⟨⟨h,hn⟩,lt⟩,d,rfl⟩
    rw [←two_mul] at h lt ⊢
    exact ⟨d,⟨⟨⟨(dvd_mul_left d 2).trans h,hn⟩,by nlinarith⟩,h⟩,rfl⟩
  rintro ⟨d,⟨⟨⟨_,hn⟩,lt⟩,h⟩,rfl⟩
  exact ⟨⟨⟨h,hn⟩,by nlinarith⟩,d,two_mul d⟩

lemma even_part (N : ℕ) :
    ((S N).filter (fun k => ¬Odd k)).filter (fun k => k ∣ N-k*(k+1)/2) =
      ((low N).filter fun d => ¬2*d ∣ N).image (2*·) := by
  ext k
  simp only [mem_filter,mem_image,mem_Icc,Nat.mem_divisors,Nat.not_odd_iff_even]
  constructor
  · rintro ⟨⟨⟨⟨hk,_⟩,ht⟩,d,rfl⟩,hv⟩
    rw [←two_mul,tri_even] at ht hv
    obtain ⟨c,hc⟩ := hv
    have eq : N=d*(2*d+2*c+1) := by have := Nat.sub_add_cancel ht; nlinarith
    refine ⟨d,⟨⟨⟨⟨_,eq⟩,by nlinarith⟩,by nlinarith⟩,?_⟩,two_mul d⟩
    rintro ⟨q,hq⟩
    have : 2*d+2*c+1=2*q := Nat.eq_of_mul_eq_mul_left (by omega : 0<d) (by nlinarith)
    omega
  rintro ⟨d,⟨⟨⟨⟨q,hq⟩,hn⟩,lt⟩,no⟩,rfl⟩
  have hd : 0<d := Nat.pos_of_dvd_of_pos ⟨q,hq⟩ (by omega)
  have odd : Odd q := Nat.not_even_iff_odd.mp fun ⟨r,h⟩ => no ⟨r,by rw [hq,h];ring⟩
  obtain ⟨r,rfl⟩ := odd
  have h : d≤r := by by_contra! hr; nlinarith [Nat.mul_le_mul_left d (show 2*r+1≤2*d by omega)]
  have ht : d*(2*d+1)≤N := hq.symm ▸ Nat.mul_le_mul_left d (by omega : 2*d+1≤2*r+1)
  rw [tri_even]
  have hh := tri_ge (2*d)
  rw [tri_even] at hh
  refine ⟨⟨⟨⟨by omega,by omega⟩,ht⟩,d,two_mul d⟩,r-d,?_⟩
  rw [Nat.sub_eq_iff_eq_add ht]
  have := Nat.sub_add_cancel h
  nlinarith [congrArg (d*·) this]

lemma cards (n : ℕ) :
    (high n).card=(low n).card+middleDivisorCount n := by
  have e : (high n).filter (fun d => 2*d*d<n)=low n := by
    ext d
    simp only [mem_filter, mul_assoc]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,by have := h.2; omega⟩,h.2⟩⟩
  have f : (high n).filter (fun d => ¬2*d*d<n)=
      n.divisors.filter (fun d => n ≤ 2*d^2 ∧ d^2<2*n) := by
    ext d; simp only [mem_filter,pow_two,mul_assoc,not_lt]; tauto
  rw [←card_filter_add_card_filter_not (s:=high n) (fun d => 2*d*d<n),e,f,middleDivisorCount]

lemma diff (m : ℕ) : diagonal (m+1)-diagonal m=(middleDivisorCount (m+1):ℤ) := by
  rw [a_diff]
  let n := m+1
  rw [← sum_filter_add_sum_filter_not (S n) Odd]
  have b : ∀ k∈(S n).filter Odd, sign k=1 := fun k h =>
    if_pos (Nat.odd_iff.mp (mem_filter.mp h).2)
  have c : ∀ k∈(S n).filter (fun k => ¬Odd k), sign k= -1 := fun k h =>
    if_neg (fun u => (mem_filter.mp h).2 (Nat.odd_iff.mpr u))
  rw [sum_congr rfl (fun k hk => congrArg (· * (if k ∣ n-k*(k+1)/2 then (1:ℤ) else 0)) (b k hk)),
      sum_congr rfl (fun k hk => congrArg (· * (if k ∣ n-k*(k+1)/2 then (1:ℤ) else 0)) (c k hk)),
      ←mul_sum,←mul_sum,sum_boole,sum_boole,odd_part n (by omega),even_part]
  have e : n.divisors.filter (fun d => Odd d ∧ d*d<2*n)=(high n).filter Odd := by
    ext; simp only [mem_filter]; tauto
  have i : Function.Injective (fun d : ℕ => 2*d) := fun _ _ h => Nat.eq_of_mul_eq_mul_left (by decide : 0<2) h
  have d := card_filter_add_card_filter_not (s:=high n) Odd
  rw [doubles,card_image_of_injective _ i] at d
  have h := card_filter_add_card_filter_not (s:=low n) (fun d => 2*d∣n)
  have := cards n
  rw [e,card_image_of_injective _ i]
  change _ = (middleDivisorCount n:ℤ)
  omega

theorem terrace_eq_middle : terraceWidth = middleDivisorCount := by
  funext n
  cases n with
  | zero => simp [terraceWidth,middleDivisorCount]
  | succ n => simp [terraceWidth,diff]

end OMA.P_oeis_a281012

open OMA.S_oeis_a281012 OMA.P_oeis_a281012 in
theorem OMA.solution : type_of% @OMA.S_oeis_a281012.main := by
  intro j
  rw [terrace_eq_middle]
