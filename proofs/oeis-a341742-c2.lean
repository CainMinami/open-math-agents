import OMAStatements.S_oeis_a341742_c2

open OMA.S_oeis_a341742_c2

private theorem edge {n x : ℕ} (hn : 0 < n) :
    x ∈ children n ↔ 1 < x ∧ parent x = n := by
  unfold children
  rw [List.mem_append, List.mem_singleton]
  constructor
  · rintro (h | rfl)
    · split at h
      · split at h
        · simp at h
        · simp only [List.mem_singleton] at h
          subst x
          simp [parent, show (n+1)%2 ≠ 0 by omega, *] <;> omega
      · dsimp only at h
        split at h
        · rename_i hp
          rw [List.mem_singleton] at h
          subst x
          obtain ⟨hp, he⟩ := hp
          have ho : (n+2).sqrt % 2 ≠ 0 := by
            intro heven
            have hh := congrArg (fun a : ℕ => a % 2) he
            simp only [sq, Nat.mul_mod, heven, zero_mul, Nat.zero_mod] at hh
            omega
          simp [parent, ho, hp, he, hp.one_lt]
        · simp at h
    · simp [parent] <;> omega
  · rintro ⟨hx, rfl⟩
    unfold parent
    split
    · right
      omega
    · left
      split
      · rename_i hp
        have he : x^2 - 2 + 2 = x^2 := by
          have : 2 ≤ x^2 := by nlinarith
          omega
        have ho : (x^2 - 2) % 2 ≠ 0 := by
          have hh : x^2 % 2 = 1 := by
            rw [sq, Nat.mul_mod, show x%2 = 1 by omega]
          omega
        have hs : (x^2).sqrt = x := by rw [sq, Nat.sqrt_eq]
        simp [ho, he, hs, hp]
      · simp [show (x-1)%2 = 0 by omega, Nat.sub_add_cancel (by omega : 1 ≤ x), *]

private theorem pos {d x : ℕ} (h : x ∈ level d) : 0 < x := by
  induction d generalizing x with
  | zero => simp [level] at h; omega
  | succ d ih =>
    rw [level, List.mem_flatMap] at h
    obtain ⟨n, hn, hx⟩ := h
    exact lt_trans Nat.zero_lt_one ((edge (ih hn)).mp hx).1

private theorem step {d x : ℕ} :
    x ∈ level (d+1) ↔ 1 < x ∧ parent x ∈ level d := by
  rw [level, List.mem_flatMap]
  constructor
  · rintro ⟨n, hn, hx⟩
    obtain ⟨h, e⟩ := (edge (pos hn)).mp hx
    exact ⟨h, e.symm ▸ hn⟩
  · rintro ⟨h, hn⟩
    exact ⟨_, hn, (edge (pos hn)).mpr ⟨h, rfl⟩⟩

private theorem siblings (n : ℕ) : (children n).Nodup := by
  unfold children
  split
  · split
    · simp
    · simp; omega
  · dsimp only
    split
    · rename_i hp
      have h := hp.2
      have : (n+2).sqrt ≠ 2*n := by
        intro e
        rw [e] at h
        have : 1 ≤ n := by omega
        nlinarith
      simp [this]
    · simp

private theorem distinct (d : ℕ) : (level d).Nodup := by
  induction d with
  | zero => simp [level]
  | succ d ih =>
    rw [level, List.nodup_flatMap]
    refine ⟨fun x _ => siblings x, List.pairwise_iff_get.mpr ?_⟩
    intro i j hij x hi hj
    have ei := ((edge (pos ((level d).get_mem i))).mp hi).2
    have ej := ((edge (pos ((level d).get_mem j))).mp hj).2
    exact List.pairwise_iff_get.mp ih i j hij (ei.symm.trans ej)

private theorem uniqueDepth {x d e : ℕ} (h : x ∈ level d) (g : x ∈ level e) : d = e := by
  induction d generalizing x e with
  | zero =>
    cases e with
    | zero => rfl
    | succ e =>
      simp [level] at h
      have := (step.mp g).1
      omega
  | succ d ih =>
    cases e with
    | zero =>
      simp [level] at g
      have := (step.mp h).1
      omega
    | succ e => exact congrArg Nat.succ (ih (step.mp h).2 (step.mp g).2)

private theorem occurs {x d : ℕ} (hx : 0 < x) (h : parent^[d] x = 1) :
    ∃ k, x ∈ level k := by
  induction d generalizing x with
  | zero =>
    change x = 1 at h
    exact ⟨0, by simp [level, h]⟩
  | succ d ih =>
    by_cases he : x = 1
    · exact ⟨0, by simp [level, he]⟩
    have hp : 0 < parent x := by
      unfold parent
      split
      · omega
      · split
        · have : 2 ≤ x := by omega
          have : 4 ≤ x^2 := by nlinarith
          omega
        · omega
    rw [Function.iterate_succ_apply] at h
    obtain ⟨k, hk⟩ := ih hp h
    exact ⟨k+1, step.mpr ⟨by omega, hk⟩⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a341742_c2.main := by
  intro _noRepeat reaches
  refine ⟨distinct, ?_⟩
  intro n hn
  obtain ⟨d, hd⟩ := reaches n hn
  obtain ⟨k, hk⟩ := occurs hn hd
  exact ⟨k, hk, fun _ h => uniqueDepth h hk⟩
