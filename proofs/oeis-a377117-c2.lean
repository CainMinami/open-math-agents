import OMAStatements.S_oeis_a377117_c2

open OMA.S_oeis_a377117_c2

private theorem gaps (P : ℕ → Prop) (d : ℕ) (hd : 0 < d)
    (hit : ∃ n, P n) (per : ∀ m, P m → ∀ n ≥ m, P (n + d) ↔ P n) :
    (Set.ofPred P).Infinite ∧
    ∃ L : ℕ, 0 < L ∧ ∀ i, Nat.nth P (i + L) = Nat.nth P i + d := by
  classical
  have inf : (Set.ofPred P).Infinite := by
    intro fin
    obtain ⟨b, hb⟩ := Set.Finite.bddAbove fin
    obtain ⟨m, hm⟩ := hit
    have aux : ∀ k : ℕ, ∃ n, k ≤ n ∧ P n := by
      intro k
      induction k with
      | zero => exact ⟨m, Nat.zero_le _, hm⟩
      | succ k ih =>
        obtain ⟨n, hn, h⟩ := ih
        exact ⟨n+d, by omega, (per n h n le_rfl).2 h⟩
    obtain ⟨n, hn, h⟩ := aux (b+1)
    exact (Nat.not_succ_le_self b) (hn.trans (hb h))
  refine ⟨inf, ?_⟩
  have mem := Nat.nth_mem_of_infinite inf
  have mono := Nat.nth_strictMono inf
  obtain ⟨L, hL⟩ := Nat.subset_range_nth (p := P)
    (show Nat.nth P 0 + d ∈ Set.ofPred P from
      (per _ (mem 0) _ le_rfl).2 (mem 0))
  refine ⟨L, by by_contra! h; have : L = 0 := by omega
                subst L; omega, ?_⟩
  intro i
  induction i with
  | zero => simpa using hL
  | succ i ih =>
    rw [Nat.succ_add]
    have h₁ := mono (Nat.lt_succ_self i)
    have h₂ := mono (Nat.lt_succ_self (i + L))
    change Nat.nth P i < Nat.nth P (i+1) at h₁
    change Nat.nth P (i+L) < Nat.nth P (i+L+1) at h₂
    change Nat.nth P (i+L+1) = Nat.nth P (i+1) + d
    have up : P (Nat.nth P (i+1) + d) := (per _ (mem i) _ h₁.le).2 (mem (i+1))
    have down := (per _ (mem i) (Nat.nth P (i+L+1) - d) (by omega)).1
      (by rw [Nat.sub_add_cancel (by omega)]; exact mem _)
    by_contra ne
    rcases lt_or_gt_of_ne ne with h | h
    · have := Nat.le_nth_of_lt_nth_succ (p := P) (k := i) (by omega) down
      omega
    · have := Nat.le_nth_of_lt_nth_succ h up
      omega

private def v (p n : ℕ) : ZMod p × ZMod p × ZMod p :=
  ((state n).1, (state n).2.1, (state n).2.2)

private theorem update (p n : ℕ) :
    v p (n+1) = ((v p n).2.1, (v p n).2.2, 6 * ((v p n).1 + (v p n).2.1)) := by
  simp [v, state, step]

private theorem cycle (p : ℕ) [Fact p.Prime] (h : (6 : ZMod p) ≠ 0) :
    ∃ d, 0 < d ∧ ∀ n, v p (n+d) = v p n := by
  obtain ⟨i, j, hij, he⟩ := Finite.exists_ne_map_eq_of_infinite (v p)
  obtain ⟨m,d,hd,e⟩ : ∃ m d, 0 < d ∧ v p (m+d) = v p m := by
    rcases lt_or_gt_of_ne hij with l | l
    · exact ⟨i,j-i,by omega,by rw [Nat.add_sub_of_le l.le, he]⟩
    · exact ⟨j,i-j,by omega,by rw [Nat.add_sub_of_le l.le, he]⟩
  have base : v p d = v p 0 := by
    induction m with
    | zero => simpa using e
    | succ m ih =>
      rw [Nat.succ_add, update, update p m] at e
      simp only [Prod.mk.injEq, mul_right_inj' h] at e
      apply ih
      exact Prod.ext (add_right_cancel (e.2.2.trans (by rw [e.1]))) (Prod.ext e.1 e.2.1)
  refine ⟨d,hd,?_⟩
  intro n
  induction n with
  | zero => simpa using base
  | succ n ih => rw [Nat.succ_add, update, update p n, ih]

theorem OMA.solution : type_of% @OMA.S_oeis_a377117_c2.main := by
  intro p hp
  let : Fact p.Prime := ⟨hp⟩
  have small : ∀ m, p ∣ a m → 2 ≤ m := by
    intro m hm
    by_contra! h
    interval_cases m <;> exact hp.not_dvd_one hm
  obtain ⟨d,hd,hit,per⟩ : ∃ d : ℕ, 0 < d ∧ (∃ n, p ∣ a n) ∧
      ∀ m, p ∣ a m → ∀ n ≥ m, p ∣ a (n+d) ↔ p ∣ a n := by
    by_cases h : (6 : ZMod p) = 0
    · have six : p ∣ 6 := (ZMod.natCast_eq_zero_iff 6 p).mp (by simpa using h)
      have all : ∀ n ≥ 3, p ∣ a n := by
        intro n hn
        obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
        rw [Nat.add_comm]
        cases k with
        | zero => exact six
        | succ k => exact dvd_mul_of_dvd_left six ((state k).1 + (state k).2.1)
      refine ⟨1,by decide,⟨3,six⟩,?_⟩
      intro m hm n hn
      have := small m hm
      exact iff_of_true (all _ (by omega)) (if e : n = m then e.symm ▸ hm else all _ (by omega))
    · obtain ⟨d,hd,rep⟩ := cycle p h
      have cast (k : ℕ) : p ∣ a (k+2) ↔ (v p (k+1)).1 = 0 :=
        (ZMod.natCast_eq_zero_iff _ p).symm
      refine ⟨d,hd,?_,?_⟩
      · refine ⟨d-1+2,(cast _).2 ?_⟩
        rw [Nat.sub_add_cancel hd, ← Nat.zero_add d, rep]
        simp [v, state]
      · intro m hm n hn
        have := small m hm
        obtain ⟨k,rfl⟩ : ∃ k, n = k+2 := ⟨n-2,by omega⟩
        rw [show k+2+d = k+d+2 by omega, cast, cast,
          show k+d+1 = k+1+d by omega, rep]
  obtain ⟨inf,L,hL,shift⟩ := gaps (fun n => p ∣ a n) d hd hit per
  refine ⟨inf,L,hL,?_⟩
  intro i
  unfold gap
  rw [show i+L+1 = i+1+L by omega, shift, shift, Nat.add_sub_add_right]
