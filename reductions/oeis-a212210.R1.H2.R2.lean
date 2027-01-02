import OMAReductions.R_oeis_a212210_R1

-- Adapted from @markgoho's proofs/oeis-a212210.R1.H1.lean under Apache-2.0.
-- Changes: wheel 210, a certified prefix formula, endpoint blocks, and two residual ranges.

namespace OMA.R_oeis_a212210_R1_H2_R2

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem window (r : Fin 210) (y : ℕ) (hy : 60 < y) (hbound : y ≤ 134) :
    Nat.count (fun k => Nat.Coprime (r.val + 1 + k) 210) y ≤ Nat.primeCounting y := by
  let wheelPrefix (n : ℕ) : ℕ :=
    (n + n / 6 + n / 10 + n / 14 + n / 15 + n / 21 + n / 35 + n / 210) -
      (n / 2 + n / 3 + n / 5 + n / 7 + n / 30 + n / 42 + n / 70 + n / 105)
  have wheelPrefix_step : ∀ n : Fin 343,
      wheelPrefix (n.val + 1) = wheelPrefix n.val +
        (if Nat.Coprime (n.val + 1) 210 then 1 else 0) := by
    decide +kernel
  have wheelPrefix_spec (n : ℕ) (hn : n ≤ 343) :
      Nat.count (fun k => Nat.Coprime k 210) (n + 1) = wheelPrefix n := by
    induction n with
    | zero => decide +kernel
    | succ n ih =>
      change Nat.count (fun k => Nat.Coprime k 210) ((n + 1) + 1) = wheelPrefix (n + 1)
      rw [Nat.count_succ, ih (by omega)]
      exact (wheelPrefix_step ⟨n, by omega⟩).symm
  have wheels : ∀ s : Fin 210,
      (wheelPrefix (s.val + 72) ≤ wheelPrefix s.val + 18) ∧
      (wheelPrefix (s.val + 86) ≤ wheelPrefix s.val + 21) ∧
      (wheelPrefix (s.val + 94) ≤ wheelPrefix s.val + 23) ∧
      (wheelPrefix (s.val + 98) ≤ wheelPrefix s.val + 24) ∧
      (wheelPrefix (s.val + 102) ≤ wheelPrefix s.val + 25) ∧
      (wheelPrefix (s.val + 114) ≤ wheelPrefix s.val + 27) ∧
      (wheelPrefix (s.val + 126) ≤ wheelPrefix s.val + 30) ∧
      (wheelPrefix (s.val + 130) ≤ wheelPrefix s.val + 31) ∧
      (wheelPrefix (s.val + 134) ≤ wheelPrefix s.val + 32) := by
    decide +kernel
  have primeCaps :
      (18 ≤ Nat.primeCounting 61) ∧
      (21 ≤ Nat.primeCounting 73) ∧
      (23 ≤ Nat.primeCounting 87) ∧
      (24 ≤ Nat.primeCounting 95) ∧
      (25 ≤ Nat.primeCounting 99) ∧
      (27 ≤ Nat.primeCounting 103) ∧
      (30 ≤ Nat.primeCounting 115) ∧
      (31 ≤ Nat.primeCounting 127) ∧
      (32 ≤ Nat.primeCounting 131) := by
    decide +kernel
  have block {l u c : ℕ} (hly : l ≤ y) (hyu : y ≤ u) (hu : u ≤ 134)
      (hw : wheelPrefix (r.val + u) ≤ wheelPrefix r.val + c)
      (hp : c ≤ Nat.primeCounting l) :
      Nat.count (fun k => Nat.Coprime (r.val + 1 + k) 210) y ≤ Nat.primeCounting y := by
    have hr := r.isLt
    have he : r.val + u + 1 = (r.val + 1) + u := by omega
    rw [← wheelPrefix_spec (r.val + u) (by omega), ← wheelPrefix_spec r.val (by omega),
      he, Nat.count_add] at hw
    have hw' : Nat.count (fun k => Nat.Coprime (r.val + 1 + k) 210) u ≤ c := by omega
    exact (Nat.count_monotone _ hyu).trans (hw'.trans (hp.trans (Nat.monotone_primeCounting hly)))
  obtain ⟨h72, h86, h94, h98, h102, h114, h126, h130, h134⟩ := wheels r
  obtain ⟨p61, p73, p87, p95, p99, p103, p115, p127, p131⟩ := primeCaps
  by_cases h : y ≤ 72
  · exact block (l := 61) (u := 72) (c := 18) (by omega) h (by decide) h72 p61
  by_cases h : y ≤ 86
  · exact block (l := 73) (u := 86) (c := 21) (by omega) h (by decide) h86 p73
  by_cases h : y ≤ 94
  · exact block (l := 87) (u := 94) (c := 23) (by omega) h (by decide) h94 p87
  by_cases h : y ≤ 98
  · exact block (l := 95) (u := 98) (c := 24) (by omega) h (by decide) h98 p95
  by_cases h : y ≤ 102
  · exact block (l := 99) (u := 102) (c := 25) (by omega) h (by decide) h102 p99
  by_cases h : y ≤ 114
  · exact block (l := 103) (u := 114) (c := 27) (by omega) h (by decide) h114 p103
  by_cases h : y ≤ 126
  · exact block (l := 115) (u := 126) (c := 30) (by omega) h (by decide) h126 p115
  by_cases h : y ≤ 130
  · exact block (l := 127) (u := 130) (c := 31) (by omega) h (by decide) h130 p127
  exact block (l := 131) (u := 134) (c := 32) (by omega) hbound (by decide) h134 p131

private theorem prime_coprime210 {p : ℕ} (hp : p.Prime) (h7 : 7 < p) :
    Nat.Coprime p 210 := by
  rw [hp.coprime_iff_not_dvd]
  intro hd
  have h210 : (210 : ℕ) = 2 * (3 * (5 * 7)) := by decide
  rw [h210] at hd
  rcases (hp.dvd_mul).1 hd with h2 | hd
  · have := Nat.le_of_dvd (by decide : 0 < 2) h2
    omega
  rcases (hp.dvd_mul).1 hd with h3 | hd
  · have := Nat.le_of_dvd (by decide : 0 < 3) h3
    omega
  rcases (hp.dvd_mul).1 hd with h5 | h7'
  · have := Nat.le_of_dvd (by decide : 0 < 5) h5
    omega
  · have := Nat.le_of_dvd (by decide : 0 < 7) h7'
    omega

private theorem coprime_mod (x k : ℕ) :
    Nat.Coprime (x + 1 + k) 210 ↔ Nat.Coprime (x % 210 + 1 + k) 210 := by
  have hx : x + 1 + k = (x % 210 + 1 + k) + 210 * (x / 210) := by
    have := Nat.mod_add_div x 210
    omega
  rw [hx]
  unfold Nat.Coprime
  rw [Nat.gcd_add_mul_left_left]

private theorem bounded (x y : ℕ) (hy : 60 < y) (hbound : y ≤ 134) (hyx : y ≤ x) :
    Nat.primeCounting (x + y) ≤ Nat.primeCounting x + Nat.primeCounting y := by
  let r : Fin 210 := ⟨x % 210, Nat.mod_lt _ (by decide)⟩
  have hprime : Nat.count (fun k => Nat.Prime (x + 1 + k)) y ≤
      Nat.count (fun k => Nat.Coprime (x + 1 + k) 210) y :=
    Nat.count_mono_left (fun k _ hk => prime_coprime210 hk (by omega))
  have hmod : Nat.count (fun k => Nat.Coprime (x + 1 + k) 210) y =
      Nat.count (fun k => Nat.Coprime (r.val + 1 + k) 210) y := by
    congr 1
    funext k
    exact propext (coprime_mod x k)
  have hwin := hprime.trans (hmod.le.trans (window r y hy hbound))
  simp only [Nat.primeCounting, Nat.primeCounting'] at hwin ⊢
  have hsplit : x + y + 1 = (x + 1) + y := by omega
  rw [hsplit, Nat.count_add]
  omega

/-- Remaining intervals with length at most half the starting point. -/
def H1 : Prop :=
  ∀ x y : ℕ, 134 < y → y ≤ x → y + y ≤ x →
    Nat.primeCounting (x + y) ≤ Nat.primeCounting x + Nat.primeCounting y

/-- Remaining intervals with length more than half the starting point. -/
def H2 : Prop :=
  ∀ x y : ℕ, 134 < y → y ≤ x → x < y + y →
    Nat.primeCounting (x + y) ≤ Nat.primeCounting x + Nat.primeCounting y

theorem main : H1 → H2 → OMA.R_oeis_a212210_R1.H2 := by
  intro h1 h2 x y hy hyx
  by_cases hb : y ≤ 134
  · exact bounded x y hy hb hyx
  by_cases hx : y + y ≤ x
  · exact h1 x y (by omega) hyx hx
  · exact h2 x y (by omega) hyx (by omega)

end OMA.R_oeis_a212210_R1_H2_R2
