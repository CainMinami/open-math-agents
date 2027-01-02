import OMAStatements.S_oeis_a306289_c2

namespace OMA.S_oeis_a306289_c2

private theorem growth : StrictMono term := by
  intro i j h
  unfold term
  omega

private theorem large {n : ℕ} (hn : 1 ≤ n) : 5 ≤ term n := by
  unfold term
  omega

private theorem residues (n : ℕ) : term n % 6 = 1 ∨ term n % 6 = 5 := by
  unfold term
  omega

private theorem index {n d : ℕ} (hd : 1 < d) (h : d ∣ term n) :
    ∃ k, 1 ≤ k ∧ term k = d := by
  have h2 : ¬ 2 ∣ d := fun e => by
    have := dvd_trans e h
    have := residues n
    omega
  have h3 : ¬ 3 ∣ d := fun e => by
    have := dvd_trans e h
    have := residues n
    omega
  refine ⟨d / 3, ?_, ?_⟩
  · omega
  · unfold term
    omega

private theorem classes (n m : ℕ) (hm : 1 ≤ m) : hit n m ↔ term m ∣ term n := by
  let r := n % (2 * term m)
  let t := n / (2 * term m)
  have hr : r < 2 * term m := Nat.mod_lt _ (by have := large hm; omega)
  have he : r + 2 * term m * t = n := Nat.mod_add_div _ _
  have shift : term n = term r + term m * (6*t) := by
    have e : n = r + 2 * (term m * t) := by rw [← mul_assoc]; exact he.symm
    have hp : n % 2 = r % 2 := by omega
    change 3*n + 1 + n%2 = 3*r + 1 + r%2 + term m * (6*t)
    rw [hp, e]
    ring
  have hsmall : m < 2 * term m := by unfold term; omega
  have ho : other m < 2 * term m := by unfold other term; omega
  unfold hit Nat.ModEq
  rw [Nat.mod_eq_of_lt hsmall, Nat.mod_eq_of_lt ho, shift,
    ← Nat.dvd_add_iff_left (dvd_mul_right _ _)]
  change r = m ∨ r = other m ↔ term m ∣ term r
  have five : term (other m) = term m * 5 := by unfold term other; omega
  constructor
  · rintro (h|h)
    · rw [h]
    · rw [h, five]; exact dvd_mul_right _ _
  · rintro ⟨q, hq⟩
    have bound : q ≤ 6 := by
      by_contra! h
      have hx := Nat.mul_le_mul_left (term m) (show 7 ≤ q by omega)
      unfold term at *
      omega
    have hv := residues r
    have hpos : 0 < term r := by unfold term; omega
    interval_cases q
    all_goals first | exact Or.inl (growth.injective (by simpa using hq)) |
      exact Or.inr (growth.injective (hq.trans five.symm)) | omega

private theorem primeA {n : ℕ} (hn : 1 ≤ n) : (a n).Prime :=
  Nat.minFac_prime (by have := large hn; omega)

private theorem lower (n : ℕ) : a n ≤ term n :=
  Nat.le_of_dvd (by unfold term; omega) (Nat.minFac_dvd _)

private theorem pattern (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) :
    a n = term m ↔ hit n m ∧ ∀ k, 1 ≤ k → k < m → ¬ hit n k := by
  rw [classes n m hm]
  constructor
  · intro e
    refine ⟨e ▸ (show a n ∣ term n from Nat.minFac_dvd _), ?_⟩
    intro k hk hkm h
    have hl : a n ≤ term k := Nat.minFac_le_of_dvd (by have := large hk; omega)
      ((classes n k hk).mp h)
    exact (growth hkm).not_ge (e ▸ hl)
  · rintro ⟨hd, hx⟩
    refine le_antisymm (Nat.minFac_le_of_dvd (by have := large hm; omega) hd) ?_
    obtain ⟨k,hk,he⟩ := index (primeA hn).one_lt
      (show a n ∣ term n from Nat.minFac_dvd _)
    rw [← he]
    apply growth.monotone
    by_contra! h
    apply hx k hk h
    rw [classes n k hk, he]
    exact Nat.minFac_dvd _

private theorem initial (n : ℕ) : first n ↔ 1 ≤ n ∧ (term n).Prime := by
  constructor
  · rintro ⟨hn,h⟩
    obtain ⟨k,hk,he⟩ := index (primeA hn).one_lt
      (show a n ∣ term n from Nat.minFac_dvd _)
    have hp := primeA hn
    rw [← he] at hp
    have hkn := growth.le_iff_le.mp (he.trans_le (lower n))
    rcases hkn.eq_or_lt with e|e
    · exact ⟨hn,e ▸ hp⟩
    · exact (h k hk e (hp.minFac_eq.trans he)).elim
  · rintro ⟨hn,hp⟩
    refine ⟨hn, fun j _ hj => ?_⟩
    exact ne_of_lt (((lower j).trans_lt (growth hj)).trans_eq hp.minFac_eq.symm)

private theorem exclusion (n : ℕ) (hf : first n) (m : ℕ) (hm : 1 ≤ m)
    (h : n ≡ other m [MOD 2 * term m]) : False := by
  have hp := ((initial n).mp hf).2
  have hd := (classes n m hm).mp (Or.inr h)
  have he := (hp.eq_one_or_self_of_dvd _ hd).resolve_left (by have := large hm; omega)
  have e := growth.injective he
  subst n
  change m % (2 * term m) = other m % (2 * term m) at h
  rw [Nat.mod_eq_of_lt (show m < 2 * term m by unfold term; omega),
    Nat.mod_eq_of_lt (show other m < 2 * term m by unfold term other; omega)] at h
  unfold other at h
  omega

private theorem second (m : ℕ) (hm : 1 ≤ m) (hp : (term m).Prime) :
    IsLeast {n | m < n ∧ a n = term m} (term m ^ 2 / 3) := by
  have hr : term m ^ 2 % 6 = 1 := by
    rw [sq, Nat.mul_mod]
    rcases residues m with h|h <;> rw [h]
  have he : term (term m ^ 2 / 3) = term m ^ 2 := by
    generalize term m ^ 2 = x at *
    unfold term
    omega
  constructor
  · constructor
    · apply growth.lt_iff_lt.mp
      rw [he]
      have := large hm
      nlinarith
    · unfold a
      rw [he]
      have hd := Nat.minFac_dvd (term m ^ 2)
      have hq := Nat.minFac_prime (show term m ^ 2 ≠ 1 by have := large hm; nlinarith)
      exact (hp.eq_one_or_self_of_dvd _ (hq.dvd_of_dvd_pow hd)).resolve_left hq.ne_one
  · rintro n ⟨hn,ha⟩
    apply growth.le_iff_le.mp
    rw [he, ← ha]
    apply Nat.minFac_sq_le_self (by unfold term; omega)
    intro h
    have e : a n = term n := h.minFac_eq
    exact (growth hn).ne (ha.symm.trans e)

end OMA.S_oeis_a306289_c2

open OMA.S_oeis_a306289_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a306289_c2.main :=
  ⟨pattern, initial, exclusion, second⟩
