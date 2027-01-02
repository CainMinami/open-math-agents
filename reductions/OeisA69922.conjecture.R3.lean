import FormalConjectures.OEIS.«69922»

/-!
Source: https://oeis.org/A069922
Credit: @djinyus. The spacing observation also appears in @vubui's R2.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c1e3422c5be73a8e08d84b0b79a4af3cbf302036/reductions/OeisA69922.conjecture.R2.lean

Use a Chebyshev sum counting all prime powers with weight floor(log₂ p).
There is no correction term in the requested lower bound. If h² ≤ x,
each exponent k ≥ 2 contributes at most floor(log₂(x+h))/k.
Every dyadic block of exponents therefore costs at most floor(log₂(x+h)).
On the self-power intervals the sum of all these costs is below h/2
once n > 320. This leaves a finite check and a uniform lower estimate.
-/

namespace OMA.R_OeisA69922_conjecture_R3
open Finset

def H1 : Prop := ∀ n : ℕ, 0 < n → n ≤ 320 → 1 ≤ OeisA69922.a n

def H2 : Prop :=
  ∀ n : ℕ, 320 < n →
    let x := n^n
    let B := x+n^2
    n^2 ≤ 2 * ∑ k ∈ Icc 1 (Nat.log 2 B),
      ∑ p ∈ (Icc 2 B).filter (fun p => p.Prime ∧ x < p^k ∧ p^k ≤ B), Nat.log 2 p

theorem spaced {a b k x h : ℕ} (size : h^2 ≤ x) (hk : 2 ≤ k)
    (lo : x < a^k) (lt : a < b) : x+h < b^k := by
  have pos : 0 < a := by
    by_contra! h
    rw [show a = 0 by omega, zero_pow (by omega : k ≠ 0)] at lo
    omega
  have sq : a^k ≤ (a^(k-1))^2 := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right pos (by omega)
  have room : h < a^(k-1) := by
    by_contra! hle
    exact (not_lt_of_ge (sq.trans ((Nat.pow_le_pow_left hle 2).trans size))) lo
  have inc : a^k+h ≤ (a+1)^k := by
    calc
      _ ≤ a^(k-1)*(a+1) := by
        rw [mul_add,mul_one,← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ k)]
        omega
      _ ≤ (a+1)^(k-1)*(a+1) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
      _ = (a+1)^k := by rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ k)]
  exact lt_of_lt_of_le (Nat.add_lt_add_right lo h)
    (inc.trans (Nat.pow_le_pow_left lt _))

theorem weight {x h k : ℕ} (size : h^2 ≤ x) (hk : 2 ≤ k) :
    k * (∑ p ∈ (Icc 2 (x+h)).filter (fun p => p.Prime ∧ x < p^k ∧ p^k ≤ x+h),
      Nat.log 2 p) ≤ Nat.log 2 (x+h) := by
  let S := (Icc 2 (x+h)).filter fun p => p.Prime ∧ x < p^k ∧ p^k ≤ x+h
  change k * (∑ p ∈ S, Nat.log 2 p) ≤ _
  rcases S.eq_empty_or_nonempty with emp | ⟨p,hp⟩
  · simp [emp]
  obtain ⟨pr,lo,hi⟩ := (mem_filter.mp hp).2
  have one : S = {p} := by
    ext q
    refine ⟨fun hq => ?_,fun hq => (mem_singleton.mp hq).symm ▸ hp⟩
    obtain ⟨_,l,u⟩ := (mem_filter.mp hq).2
    rcases lt_trichotomy q p with h|rfl|h
    · exact False.elim ((not_lt_of_ge hi) (spaced size hk l h))
    · simp
    · exact False.elim ((not_lt_of_ge u) (spaced size hk lo h))
  rw [one,sum_singleton,mul_comm]
  apply Nat.le_log_of_pow_le (by decide)
  rw [pow_mul]
  exact (Nat.pow_le_pow_left (Nat.pow_log_le_self 2 pr.ne_zero) k).trans hi

theorem bands (w : ℕ → ℕ) (K : ℕ) (bound : ∀ k ≥ 2, k*w k ≤ K) (r : ℕ) :
    (∑ k ∈ Ico 2 (2^(r+1)), w k) ≤ r*K := by
  induction r with
  | zero => simp
  | succ r ih =>
    let t := 2^(r+1)
    have ht : 2 ≤ t := by
      unfold t
      rw [pow_succ]
      have := Nat.two_pow_pos r
      omega
    have piece : (∑ k ∈ Ico t (t*2), w k) ≤ K := by
      calc
        _ ≤ ∑ _k ∈ Ico t (t*2), K/t := by
          apply sum_le_sum
          intro k hk
          have low := (mem_Ico.mp hk).1
          apply (Nat.le_div_iff_mul_le (by omega : 0 < t)).mpr
          rw [mul_comm]
          exact (Nat.mul_le_mul_right _ low).trans (bound k (by omega))
        _ ≤ K := by
          rw [sum_const,smul_eq_mul,Nat.card_Ico,show t*2-t=t by omega]
          exact Nat.mul_div_le _ _
    rw [pow_succ _ (r+1)]
    change (∑ k ∈ Ico 2 (t*2), w k) ≤ _
    rw [← sum_Ico_consecutive w ht (by omega : t ≤ t*2),Nat.succ_mul]
    exact Nat.add_le_add ih piece

theorem scale (n : ℕ) (hn : 320 < n) :
    let a := Nat.log 2 n
    let K := Nat.log 2 (n^n+n^2)
    K < 2^(2*a+1+1) ∧ 2*((2*a+1)*K) < n^2 := by
  intro a K
  have pos : 0 < n := by omega
  have top : n+1 ≤ 2^(a+1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  have cap : n^n+n^2 ≤ (2^(a+1))^n := by
    calc
      _ ≤ n^(n-1)*(n+1) := by
        have := Nat.pow_le_pow_right pos (show 2 ≤ n-1 by omega)
        rw [mul_add,mul_one,← pow_succ,Nat.sub_add_cancel pos]
        omega
      _ ≤ (2^(a+1))^(n-1)*2^(a+1) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) top
      _ = _ := by rw [← pow_succ,Nat.sub_add_cancel pos]
  have logcap : K ≤ (a+1)*n := by
    rw [← pow_mul] at cap
    exact (Nat.log_mono_right (b := 2) cap).trans_eq (Nat.log_pow (by decide) _)
  have low : 8 ≤ a := Nat.le_log_of_pow_le (by decide) (by norm_num; omega)
  have cost : 2*(2*a+1)*(a+1) < n := by
    by_cases small : a = 8
    · rw [small]
      omega
    have grow (b : ℕ) (hb : 9 ≤ b) : 2*(2*b+1)*(b+1) < 2^b := by
      induction b, hb using Nat.le_induction with
      | base => decide
      | succ b hb ih =>
        rw [pow_succ]
        nlinarith
    exact (grow a (by omega)).trans_le (Nat.pow_log_le_self _ pos.ne')
  constructor
  · rw [show 2*a+1+1=a+1+(a+1) by omega,pow_add]
    exact lt_of_le_of_lt logcap (Nat.mul_lt_mul_of_le_of_lt
      (show a+1 < 2^(a+1) from Nat.lt_two_pow_self).le top (by positivity))
  · calc
      _ ≤ 2*((2*a+1)*((a+1)*n)) := by gcongr
      _ = (2*(2*a+1)*(a+1))*n := by ring
      _ < n^2 := by rw [sq]; exact Nat.mul_lt_mul_of_pos_right cost pos

theorem main : H1 → H2 → type_of% @OeisA69922.conjecture := by
  intro initial mass n pos
  by_cases small : n ≤ 320
  · exact initial n pos small
  have hn : 320 < n := by omega
  let x := n^n
  let h := n^2
  let B := x+h
  let K := Nat.log 2 B
  let r := 2*Nat.log 2 n+1
  let w := fun k : ℕ =>
    ∑ p ∈ (Icc 2 B).filter (fun p => p.Prime ∧ x < p^k ∧ p^k ≤ B), Nat.log 2 p
  have size : h^2 ≤ x := by
    unfold h x
    rw [← pow_mul]
    exact Nat.pow_le_pow_right pos (by omega)
  have cap : K < 2^(r+1) ∧ 2*(r*K) < h := scale n hn
  have lower : h ≤ 2 * ∑ k ∈ Icc 1 K, w k := mass n hn
  by_contra fail
  have none : (Icc 2 B).filter (fun p => p.Prime ∧ x < p^1 ∧ p^1 ≤ B) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro p hp
    obtain ⟨pr,l,u⟩ := (mem_filter.mp hp).2
    rw [pow_one] at l u
    exact fail (card_pos.mpr ⟨p,mem_filter.mpr ⟨mem_Icc.mpr ⟨l.le,u⟩,pr⟩⟩)
  have zero : w 1 = 0 := by unfold w; rw [none,sum_empty]
  have bound : (∑ k ∈ Icc 1 K, w k) ≤ r*K := by
    have mem : 1 ∈ Icc 1 K := by
      refine mem_Icc.mpr ⟨le_rfl, Nat.le_log_of_pow_le (by decide) ?_⟩
      unfold B h
      rw [pow_one]
      nlinarith
    rw [← sum_erase_add _ w mem,zero,add_zero]
    refine le_trans (sum_le_sum_of_subset ?_) (bands w K (fun k hk => weight size hk) r)
    intro k hk
    obtain ⟨ne,m⟩ := mem_erase.mp hk
    obtain ⟨lo,hi⟩ := mem_Icc.mp m
    exact mem_Ico.mpr ⟨by omega,hi.trans_lt cap.1⟩
  omega

end OMA.R_OeisA69922_conjecture_R3
