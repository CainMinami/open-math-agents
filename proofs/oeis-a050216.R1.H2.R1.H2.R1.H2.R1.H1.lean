import OMAReductions.R_oeis_a050216_R1_H2_R1_H2_R1_H2_R1

/-!
A finite bound for the fourth prime above a prime square.
We use two factorials as sieves. All numeric certificates are checked by the kernel.
The range covers indices 2 through 800 with the first prime at index 1.
See OEIS A050216 for the unbounded Brocard conjecture.
-/

namespace Brocard800

theorem sieve {n b : ℕ} (hb : 1 < b) (lo : b < n) (hi : n < (b+1)^2) :
    Nat.gcd n (Nat.factorial b) = 1 ↔ n.Prime := by
  constructor
  · intro h
    by_contra hn
    have hp := Nat.minFac_prime (n := n) (by omega)
    have hs := Nat.minFac_sq_le_self (n := n) (by omega) hn
    have hd : n.minFac ≤ b := by
      by_contra! hlt
      exact (not_lt.mpr (le_trans (Nat.pow_le_pow_left hlt 2) hs)) hi
    have hg := Nat.dvd_gcd (Nat.minFac_dvd n) (hp.dvd_factorial.mpr hd)
    rw [h] at hg
    exact hp.ne_one (Nat.dvd_one.mp hg)
  · intro hp
    exact hp.coprime_iff_not_dvd.mpr (fun hd => (not_le.mpr lo) (hp.dvd_factorial.mp hd))

def small (n : ℕ) : Bool :=
  if n ≤ 79 then decide n.Prime else Nat.gcd n (Nat.factorial 79) == 1

theorem small_spec {n : ℕ} (hi : n ≤ 6133) : small n = true ↔ n.Prime := by
  unfold small
  split
  · simp
  · rw [beq_iff_eq, sieve (by decide) (by omega) (by norm_num; omega)]

def count : ℕ → ℕ
  | 0 => 0
  | n + 1 => count n + if small n then 1 else 0

theorem count_spec {n : ℕ} (hi : n ≤ 6134) : Nat.count Nat.Prime n = count n := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    rw [Nat.count_succ, count, ih (by omega)]
    simp only [small_spec (n := n) (by omega)]

def hit (n : ℕ) : Bool :=
  if n ≤ 6133 then small n else Nat.gcd n (Nat.factorial 6133) == 1

theorem hit_spec {n : ℕ} (hi : n < 6134^2) : hit n = true ↔ n.Prime := by
  unfold hit
  split
  · exact small_spec (by omega)
  · rw [beq_iff_eq, sieve (by decide) (by omega) hi]

/-- Scanning from x+1, return the first success, or a value beyond the allowed window. -/
def seek (x : ℕ) : ℕ → ℕ
  | 0 => x + 211
  | t + 1 => if hit (x + 1) then x + 1 else seek (x + 1) t

theorem seek_gt (x t : ℕ) : x < seek x t := by
  induction t generalizing x with
  | zero => rw [seek]; omega
  | succ t ih =>
    rw [seek]
    split
    · omega
    · exact lt_trans (Nat.lt_succ_self x) (ih _)

theorem seek_spec {x t : ℕ} (hs : seek x t ≤ x + 210) :
    hit (seek x t) = true ∧ ∀ u : ℕ, x < u → hit u = true → seek x t ≤ u := by
  induction t generalizing x with
  | zero => rw [seek] at hs; omega
  | succ t ih =>
    rw [seek] at hs ⊢
    split at hs <;> rename_i h
    · rw [if_pos h]
      exact ⟨h, fun u hu _ => hu⟩
    · rw [if_neg h]
      obtain ⟨e, m⟩ := ih (x := x + 1) (by omega)
      refine ⟨e, fun u hu hv => m u ?_ hv⟩
      have : u ≠ x + 1 := fun he => h (he ▸ hv)
      omega

def nextHit (x : ℕ) := seek x 210
def fourth (x : ℕ) := nextHit (nextHit (nextHit (nextHit x)))

def good (p : ℕ) : Bool :=
  if small p then
    let d := fourth (p^2)
    decide (d ≤ p^2 + 210 ∧ d < (p+2)^2)
  else true

def batch (s : ℕ) : ℕ → Bool
  | 0 => true
  | t + 1 => good (s + t) && batch s t

theorem batch_spec {s t p : ℕ} (h : batch s t = true) (hs : s ≤ p) (ht : p < s+t) :
    good p = true := by
  induction t with
  | zero => omega
  | succ t ih =>
    rw [batch, Bool.and_eq_true] at h
    by_cases he : p = s+t
    · exact he.symm ▸ h.1
    · exact ih h.2 (by omega)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem counted : count 6134 = 800 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem checked : batch 3 6131 = true := by decide +kernel

theorem four {p : ℕ} (hp : p.Prime) (hl : 3 ≤ p) (hu : p ≤ 6133) :
    ∃ a b c d : ℕ, a < b ∧ b < c ∧ c < d ∧
    a.Prime ∧ b.Prime ∧ c.Prime ∧ d.Prime ∧
    p^2 < a ∧ d ≤ p^2 + 210 ∧ d < (p+2)^2 := by
  have hr := batch_spec checked hl (by omega)
  simp only [good, if_pos ((small_spec hu).mpr hp), decide_eq_true_eq] at hr
  let a := nextHit (p^2)
  let b := nextHit a
  let c := nextHit b
  let d := nextHit c
  change d ≤ p^2 + 210 ∧ d < (p+2)^2 at hr
  have h₁ : p^2 < a := seek_gt _ _
  have h₂ : a < b := seek_gt _ _
  have h₃ : b < c := seek_gt _ _
  have h₄ : c < d := seek_gt _ _
  have hb : p^2 + 210 < 6134^2 := by
    have := Nat.pow_le_pow_left hu 2
    omega
  have prime (x : ℕ) (lo : p^2 ≤ x) (hi : nextHit x ≤ d) : (nextHit x).Prime :=
    (hit_spec (by omega)).mp (seek_spec (x := x) (t := 210) (by change nextHit x ≤ _; omega)).1
  exact ⟨a,b,c,d,h₂,h₃,h₄,prime _ le_rfl (show a ≤ d by omega),
    prime a (by omega) (show b ≤ d by omega), prime b (by omega) h₄.le,
    prime c (by omega) le_rfl, h₁, hr⟩

noncomputable def pr (n : ℕ) := Nat.nth Nat.Prime (n-1)

theorem bound (n : ℕ) (lo : 2 ≤ n) (hi : n ≤ 800) :
    ∃ a b c d : ℕ, a < b ∧ b < c ∧ c < d ∧
    a.Prime ∧ b.Prime ∧ c.Prime ∧ d.Prime ∧
    pr n ^ 2 < a ∧ d ≤ pr n ^ 2 + 210 ∧ d < pr (n+1) ^ 2 := by
  have hp : (pr n).Prime := Nat.prime_nth_prime _
  have hq : (pr (n+1)).Prime := Nat.prime_nth_prime _
  have hl : 3 ≤ pr n := (show 3 ≤ n-1+2 by omega).trans (Nat.add_two_le_nth_prime _)
  have hu : pr n < 6134 := Nat.nth_lt_of_lt_count (p := Nat.Prime) (by
    rw [count_spec (by decide), counted]
    omega)
  have hlt : pr n < pr (n+1) := Nat.nth_strictMono Nat.infinite_setOfPred_prime
    (show n-1 < n+1-1 by omega)
  have hgap : pr n + 2 ≤ pr (n+1) := by
    have hp' := hp.eq_two_or_odd
    have hq' := hq.eq_two_or_odd
    omega
  obtain ⟨a,b,c,d,h₁,h₂,h₃,pa,pb,pc,pd,ha,hd,h⟩ := four hp hl (by omega)
  exact ⟨a,b,c,d,h₁,h₂,h₃,pa,pb,pc,pd,ha,hd,h.trans_le (Nat.pow_le_pow_left hgap 2)⟩

end Brocard800

theorem OMA.solution : OMA.R_oeis_a050216_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi
  obtain ⟨a,b,c,d,h₁,h₂,h₃,pa,pb,pc,pd,ha,_,hd⟩ := Brocard800.bound n (by omega) hi
  exact ⟨a,b,c,d,h₁,h₂,h₃,pa,pb,pc,pd,ha,hd⟩
