import OMAReductions.R_oeis_a154290_R1_H2_R1

open OMA.S_oeis_a154290

set_option synthInstance.maxHeartbeats 1000000 in
set_option synthInstance.maxSize 4096 in
private lemma offsets : ∀ d < 26, d < 2 ∨ d = 18 ∨ ∃ s < 9, ∃ t < 7, 2 ≤ s ∧
    Nat.fib s + L t = d ∧ (Nat.fib s % 2 = 1 ∨ L t % 2 = 1) := by
  decide +kernel

/- The same pair transition handles both recurrences. -/
private def advance : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, a, b => (a,b)
  | k+1, a, b => advance k b ((a+b)%2310)

private lemma iterate (u : ℕ → ℕ) (h : ∀ m, u (m+2) = u m + u (m+1)) (k m : ℕ) :
    advance k (u m % 2310) (u (m+1) % 2310) =
      (u (m+k) % 2310,u (m+k+1) % 2310) := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih =>
    rw [advance, ← Nat.add_mod, ← h,ih (m+1),show m+1+k = m+(k+1) by omega]

private lemma cycle (u : ℕ → ℕ) (h : ∀ m, u (m+2) = u m + u (m+1))
    (e : advance 240 (u 0 % 2310) (u 1 % 2310) = (u 0 % 2310,u 1 % 2310))
    (s i : ℕ) : u (s+240*i) % 2310 = u s % 2310 := by
  rw [iterate u h] at e
  have period (m : ℕ) : u (m+240) % 2310 = u m % 2310 := by
    have a := iterate u h m 240
    have b := iterate u h m 0
    simp only [Nat.zero_add,Prod.mk.injEq] at e
    rw [e.1,e.2,b,Nat.zero_add,add_comm 240 m] at a
    exact (congrArg Prod.fst a).symm
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.mul_succ,← add_assoc,period,ih]

private lemma transport {a b : ℕ} (h : a % 2310 = b % 2310) (hc : a.Coprime 2310) :
    b.Coprime 2310 := by
  change a.gcd 2310 = 1 at hc
  change b.gcd 2310 = 1
  rwa [Nat.gcd_comm, Nat.gcd_rec 2310 b, ← h, ← Nat.gcd_rec 2310 a, Nat.gcd_comm]

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 16384 in
private lemma sieve : (List.range 2310).all (fun n => (List.range 16).any
    (fun i => decide ((n+2310-(i+2)).Coprime 2310))) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a154290_R1_H2_R1.H2 := by
  have hf := cycle Nat.fib (fun _ => Nat.fib_add_two) (by decide +kernel)
  have hl := cycle L (fun m => by rw [L]) (by decide +kernel)
  constructor
  · rintro n s t i j ⟨ho,hc⟩ hle
    have a := hf s i
    have b := hl t j
    constructor
    · have odd {x y : ℕ} (he : x % 2310 = y % 2310) (hy : Odd y) : Odd x := by
        rw [Nat.odd_iff,← Nat.mod_mod_of_dvd x (by decide : 2 ∣ 2310),he,
          Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2310)]
        exact Nat.odd_iff.mp hy
      exact Or.imp (odd a) (odd b) ho
    · refine transport ?_ hc
      have e : (Nat.fib (s + 240*i) + L (t+240*j)) % 2310 =
          (Nat.fib s + L t) % 2310 := by
        rw [Nat.add_mod, a, b,← Nat.add_mod]
      rw [← e]
      omega
  · intro n
    have h := List.all_eq_true.mp sieve (n%2310)
      (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
    obtain ⟨i,hi,he⟩ := List.any_eq_true.mp h
    have hi' := List.mem_range.mp hi
    have hc : (n%2310+2310-(i+2)).Coprime 2310 := of_decide_eq_true he
    rcases offsets (i+2) (by omega) with h|h|⟨s,hs,t,ht,hs',eq,ho⟩
    · omega
    · omega
    refine ⟨s,t,by omega,by omega,hs',by omega,?_,transport ?_ hc⟩
    · simpa only [Nat.odd_iff] using ho
    · rw [eq,Nat.mod_eq_of_lt (show i+2 < 2310 by omega)]
      omega
