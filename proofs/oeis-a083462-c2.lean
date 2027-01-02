import OMAStatements.S_oeis_a083462_c2

open OMA.S_oeis_a083462_c2

private local instance (k : ℕ) : Decidable (isPalindrome k) :=
  inferInstanceAs (Decidable ((Nat.digits 10 k).reverse = Nat.digits 10 k))

private def candidates (n : ℕ) : Set ℕ :=
  {e | isPalindrome ((n + 1) + 2 ^ e) ∧
    ∀ p ∈ seqRev n, p.map Prod.snd ≠ some e}

private theorem least_mem (S : Set ℕ) (e : ℕ) (he : e ∈ S)
    (hl : ∀ j ∈ S, e ≤ j) : sInf S = e :=
  le_antisymm (Nat.sInf_le he) (hl _ (Nat.sInf_mem ⟨e, he⟩))

private theorem step_eq (n e : ℕ) (he : e ∈ candidates n)
    (hl : ∀ j ∈ candidates n, e ≤ j) :
    seqRev (n + 1) = some ((n + 1) + 2 ^ e, e) :: seqRev n := by
  classical
  have hn : (candidates n).Nonempty := ⟨e, he⟩
  change (if (candidates n).Nonempty then
    some ((n + 1) + 2 ^ sInf (candidates n), sInf (candidates n)) else none) ::
      seqRev n = _
  rw [if_pos hn, least_mem _ _ he hl]

private theorem zero_eq : seqRev 0 = [some (1, 0)] := by
  classical
  let S : Set ℕ := {e | isPalindrome (2 ^ e)}
  have he : 0 ∈ S := by
    change isPalindrome 1
    decide
  have hn : S.Nonempty := ⟨0, he⟩
  change [if S.Nonempty then some (2 ^ sInf S, sInf S) else none] = _
  rw [if_pos hn, least_mem S 0 he (fun j _ => Nat.zero_le j), pow_zero]

private theorem one_eq : seqRev 1 = [some (3, 1), some (1, 0)] := by
  have hp : isPalindrome 3 := by decide
  have he : 1 ∈ candidates 0 := by
    change isPalindrome 3 ∧ _
    simp [zero_eq, hp]
  have hl (j : ℕ) (hj : j ∈ candidates 0) : 1 ≤ j := by
    have hu := hj.2 (some (1, 0)) (by simp [zero_eq])
    have hj0 : j ≠ 0 := fun h => hu (by simp [h])
    omega
  simpa [zero_eq] using step_eq 0 1 he hl

private theorem two_eq : seqRev 2 = [some (6, 2), some (3, 1), some (1, 0)] := by
  have hp : isPalindrome 6 := by decide
  have he : 2 ∈ candidates 1 := by
    change isPalindrome 6 ∧ _
    simp [one_eq, hp]
  have hl (j : ℕ) (hj : j ∈ candidates 1) : 2 ≤ j := by
    have h0 := hj.2 (some (1, 0)) (by simp [one_eq])
    have h1 := hj.2 (some (3, 1)) (by simp [one_eq])
    have hj0 : j ≠ 0 := fun h => h0 (by simp [h])
    have hj1 : j ≠ 1 := fun h => h1 (by simp [h])
    omega
  simpa [one_eq] using step_eq 1 2 he hl

private theorem three_eq :
    seqRev 3 = [some (11, 3), some (6, 2), some (3, 1), some (1, 0)] := by
  have hp : isPalindrome 11 := by decide
  have he : 3 ∈ candidates 2 := by
    change isPalindrome 11 ∧ _
    simp [two_eq, hp]
  have hl (j : ℕ) (hj : j ∈ candidates 2) : 3 ≤ j := by
    have h0 := hj.2 (some (1, 0)) (by simp [two_eq])
    have h1 := hj.2 (some (3, 1)) (by simp [two_eq])
    have h2 := hj.2 (some (6, 2)) (by simp [two_eq])
    have hj0 : j ≠ 0 := fun h => h0 (by simp [h])
    have hj1 : j ≠ 1 := fun h => h1 (by simp [h])
    have hj2 : j ≠ 2 := fun h => h2 (by simp [h])
    omega
  simpa [two_eq] using step_eq 2 3 he hl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem finite_check : ∀ e : Fin 121, 3 ≤ e.val →
    ¬ isPalindrome (4 + 2 ^ e.val) ∧ ¬ isPalindrome (5 + 2 ^ e.val) ∧
      ¬ isPalindrome (7 + 2 ^ e.val) ∧ ¬ isPalindrome (8 + 2 ^ e.val) := by
  decide +kernel

private theorem shape (n k e : ℕ) (h : (seqRev (n + 1)).headD none = some (k, e)) :
    k = (n + 1) + 2 ^ e ∧ isPalindrome k ∧
      ∀ p ∈ seqRev n, p.map Prod.snd ≠ some e := by
  classical
  change (if (candidates n).Nonempty then
    some ((n + 1) + 2 ^ sInf (candidates n), sInf (candidates n)) else none) =
      some (k, e) at h
  split at h
  · rename_i hn
    have hp := Nat.sInf_mem hn
    injection h with hpair
    cases hpair
    exact ⟨rfl, hp.1, hp.2⟩
  · contradiction

private theorem persists {p : Option (ℕ × ℕ)} {i : ℕ} (hp : p ∈ seqRev i) :
    ∀ m : ℕ, i ≤ m → p ∈ seqRev m := by
  intro m
  induction m with
  | zero =>
    intro hm
    have hi : i = 0 := by omega
    simpa [hi] using hp
  | succ m ih =>
    intro hm
    by_cases hi : i = m + 1
    · simpa [hi] using hp
    · classical
      change p ∈ (if (candidates m).Nonempty then
        some ((m + 1) + 2 ^ sInf (candidates m), sInf (candidates m)) else none) ::
          seqRev m
      exact List.mem_cons_of_mem _ (ih (by omega))

private theorem bound (n : ℕ) (hn : 2 ≤ n)
    (hno : ∀ e : ℕ, 3 ≤ e → e ≤ 120 → ¬ isPalindrome ((n + 1) + 2 ^ e)) :
    a (n + 1) ≠ 0 → 2 ^ 120 < a (n + 1) := by
  unfold a
  cases hh : (seqRev (n + 1)).headD none with
  | none => simp
  | some p =>
    obtain ⟨k, e⟩ := p
    intro _
    obtain ⟨hk, hp, hu⟩ := shape n k e hh
    have h0 := hu (some (1, 0)) (persists (i := 2) (by simp [two_eq]) n hn)
    have h1 := hu (some (3, 1)) (persists (i := 2) (by simp [two_eq]) n hn)
    have h2 := hu (some (6, 2)) (persists (i := 2) (by simp [two_eq]) n hn)
    have he0 : e ≠ 0 := fun h => h0 (by simp [h])
    have he1 : e ≠ 1 := fun h => h1 (by simp [h])
    have he2 : e ≠ 2 := fun h => h2 (by simp [h])
    have he : 120 < e := by
      by_contra! h
      exact hno e (by omega) h (hk ▸ hp)
    change 2 ^ 120 < k
    rw [hk]
    have hpow : (2 : ℕ) ^ 120 < 2 ^ e := Nat.pow_lt_pow_right (by decide) he
    omega

theorem OMA.solution : type_of% @OMA.S_oeis_a083462_c2.main := by
  have check (e : ℕ) (hl : 3 ≤ e) (hu : e ≤ 120) :=
    finite_check ⟨e, by omega⟩ hl
  refine ⟨?_, check, shape, ?_⟩
  · simp [a, zero_eq, one_eq, two_eq, three_eq]
  · exact ⟨bound 3 (by decide) (fun e hl hu => (check e hl hu).1),
      bound 4 (by decide) (fun e hl hu => (check e hl hu).2.1),
      bound 6 (by decide) (fun e hl hu => (check e hl hu).2.2.1),
      bound 7 (by decide) (fun e hl hu => (check e hl hu).2.2.2)⟩
