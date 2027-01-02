import OMAStatements.S_oeis_a147672_c2

-- Upstream: lefttosolve statements/oeis-a147672-c2.lean (declaration OMA.S_oeis_a147672_c2.main)
-- Credit: @TataSatyaPratheek
-- Proof. Upper bound: the persons 0, ..., m-1 cross in time a(m) (m = 0..3 directly; for m+4 the
-- groups {0,1}, {0}, {m+2,m+3}, {1} take 2^(m+3) + 5 and leave the persons 0..m+1 with the torch).
-- Lower bound: a potential argument (the weights follow the sketch in review issue #381318 by
-- chalu72; the Lean is our own). Weights w = 4, 3, 5, 8, w(k+4) = w(k+2) + 2^(k+3) satisfy
-- w(i) <= 5 + 2^i, 5 <= w(i) + 2^i and w(i) + w(j) <= 5 + 2^j for i < j (from w(k+2) + w(k+3) =
-- 5 + 2^(k+3) and 3 w(k+2) in [2^(k+3) + 7, 2^(k+3) + 8]). With pot = sum of w over the starting
-- side + (5 if the torch is across), each crossing costs at least the drop of pot; the start has pot
-- a(n) + 5 (n >= 2) and the end at most 5. The case n = 1 needs one crossing of cost >= 1.

namespace OMA.P_oeis_a147672_c2
open OMA.S_oeis_a147672_c2

/-- Weights of the potential: 4, 3, 5, 8, then `w (k + 4) = w (k + 2) + 2 ^ (k + 3)`. -/
def w : ℕ → ℕ
  | 0 => 4
  | 1 => 3
  | 2 => 5
  | 3 => 8
  | k + 4 => w (k + 2) + 2 ^ (k + 3)

theorem w_pair : ∀ k, w (k + 2) + w (k + 3) = 5 + 2 ^ (k + 3)
  | 0 => rfl
  | k + 1 => by
    have ih := w_pair k
    have e : w (k + 1 + 3) = w (k + 2) + 2 ^ (k + 3) := rfl
    have e2 : w (k + 1 + 2) = w (k + 3) := rfl
    have e3 : (2 : ℕ) ^ (k + 1 + 3) = 2 * 2 ^ (k + 3) := by ring
    rw [e, e2, e3]
    omega

theorem w_bd : ∀ k, 2 * 2 ^ (k + 2) + 7 ≤ 3 * w (k + 2) ∧ 3 * w (k + 2) ≤ 2 * 2 ^ (k + 2) + 8
  | 0 => by decide
  | k + 1 => by
    have ih := w_bd k
    have hp := w_pair k
    rw [show k + 1 + 2 = k + 3 from rfl]
    rw [show k + 3 = k + 2 + 1 from rfl, pow_succ] at hp ⊢
    omega

theorem w_le_pow : ∀ i, w i ≤ 5 + 2 ^ i
  | 0 => by decide
  | 1 => by decide
  | i + 2 => by
    have := w_bd i
    omega

theorem w_ge : ∀ i, 5 ≤ w i + 2 ^ i
  | 0 => by decide
  | 1 => by decide
  | i + 2 => by
    have := w_bd i
    have : 2 ^ 2 ≤ 2 ^ (i + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega

theorem w_two_big (k : ℕ) : ∀ i, i < k + 3 → w i + w (k + 3) ≤ 5 + 2 ^ (k + 3)
  | 0, _ => by
    have hb := w_bd (k + 1)
    have e : 2 ^ (k + 3) = 4 * 2 ^ (k + 1) := by ring
    have hk : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
    have e2 : w 0 = 4 := rfl
    rw [show k + 1 + 2 = k + 3 from rfl] at hb
    omega
  | 1, _ => by
    have hb := w_bd (k + 1)
    have e : 2 ^ (k + 3) = 4 * 2 ^ (k + 1) := by ring
    have hk : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
    have e2 : w 1 = 3 := rfl
    rw [show k + 1 + 2 = k + 3 from rfl] at hb
    omega
  | i + 2, hi => by
    by_cases hik : i = k
    · subst hik
      exact (w_pair i).le
    · have hb := w_bd (k + 1)
      have e : 2 ^ (k + 3) = 4 * 2 ^ (k + 1) := by ring
      have hk : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
      rw [show k + 1 + 2 = k + 3 from rfl] at hb
      have hi' := w_bd i
      have hp : 2 ^ (i + 2) ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega

theorem w_two : ∀ i j, i < j → w i + w j ≤ 5 + 2 ^ j
  | _, 0, h => absurd h (Nat.not_lt_zero _)
  | 0, 1, _ => by decide
  | i + 1, 1, h => absurd h (by omega)
  | 0, 2, _ => by decide
  | 1, 2, _ => by decide
  | i + 2, 2, h => absurd h (by omega)
  | i, k + 3, h => w_two_big k i h

theorem w_sum : ∀ m, ∑ i ∈ Finset.range (m + 2), w i = a (m + 2) + 5
  | 0 => rfl
  | 1 => rfl
  | m + 2 => by
    rw [show m + 2 + 2 = m + 2 + 1 + 1 from rfl, Finset.sum_range_succ, Finset.sum_range_succ,
      w_sum m]
    have e : a (m + 2 + 1 + 1) = a (m + 2) + 2 ^ (m + 3) + 5 := rfl
    have hp := w_pair m
    rw [e, show m + 2 + 1 = m + 3 from rfl]
    omega

/-- The potential of a position. -/
def pot {n : ℕ} (s : Pos n) : ℕ := (∑ i ∈ s.1, w i.val) + (if s.2 then 0 else 5)

theorem group_bd {n : ℕ} (G : Finset (Fin n)) (hne : G.Nonempty) (hc : G.card ≤ 2) :
    (∑ i ∈ G, w i.val) ≤ time G + 5 ∧ 5 ≤ time G + ∑ i ∈ G, w i.val := by
  have h1 : 1 ≤ G.card := Finset.card_pos.mpr hne
  rcases (show G.card = 1 ∨ G.card = 2 by omega) with h | h
  · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h
    simp only [time, Finset.sup_singleton, Finset.sum_singleton]
    exact ⟨by have := w_le_pow x.val; omega, by have := w_ge x.val; omega⟩
  · obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp h
    simp only [time, Finset.sup_insert, Finset.sup_singleton, Finset.sum_pair hxy]
    have hv : x.val ≠ y.val := fun e => hxy (Fin.ext e)
    rcases Nat.lt_or_gt_of_ne hv with hl | hl
    · have hp : 2 ^ x.val ≤ 2 ^ y.val := Nat.pow_le_pow_right (by norm_num) hl.le
      rw [max_eq_right hp]
      exact ⟨by have := w_two _ _ hl; omega, by have := w_ge y.val; omega⟩
    · have hp : 2 ^ y.val ≤ 2 ^ x.val := Nat.pow_le_pow_right (by norm_num) hl.le
      rw [max_eq_left hp]
      exact ⟨by have := w_two _ _ hl; omega, by have := w_ge x.val; omega⟩

theorem step_bd {n : ℕ} (s : Pos n) (G : Finset (Fin n)) (hG : G ⊆ torchSide s)
    (hne : G.Nonempty) (hc : G.card ≤ 2) : pot s ≤ time G + pot (cross s G) := by
  obtain ⟨h1, h2⟩ := group_bd G hne hc
  obtain ⟨L, t⟩ := s
  cases t with
  | true =>
    have hG' : G ⊆ L := by simpa [torchSide] using hG
    simp only [pot, cross, if_true, Bool.not_true, Bool.false_eq_true, if_false]
    have := Finset.sum_sdiff hG' (f := fun i : Fin n => w i.val)
    omega
  | false =>
    have hG' : G ⊆ Finset.univ \ L := by simpa [torchSide] using hG
    have hd : Disjoint L G :=
      (Finset.disjoint_of_subset_left hG' Finset.sdiff_disjoint).symm
    simp only [pot, cross, Bool.not_false, if_true, Bool.false_eq_true, if_false]
    rw [Finset.sum_union hd]
    omega

theorem sched_bd {n : ℕ} : ∀ (gs : List (Finset (Fin n))) (s : Pos n), Legal s gs →
    pot s ≤ (gs.map time).sum + pot (final s gs)
  | [], s, _ => by simp [final]
  | G :: gs, s, h => by
    obtain ⟨hG, hne, hc, hl⟩ := h
    have := step_bd s G hG hne hc
    have := sched_bd gs (cross s G) hl
    simp only [List.map_cons, List.sum_cons, final]
    omega

/-- The persons `0, ..., m - 1`. -/
def low (n m : ℕ) : Finset (Fin n) := Finset.univ.filter fun i => i.val < m

theorem up (n : ℕ) : ∀ m, m ≤ n → ∃ gs : List (Finset (Fin n)),
    Legal (low n m, true) gs ∧ (final (low n m, true) gs).1 = ∅ ∧ (gs.map time).sum = a m
  | 0, _ => ⟨[], trivial, by ext i; simp [final, low], rfl⟩
  | 1, h => by
    let z : Fin n := ⟨0, by omega⟩
    refine ⟨[{z}], ⟨?_, Finset.singleton_nonempty _, by simp, trivial⟩, ?_, ?_⟩
    · intro i hi
      simp only [Finset.mem_singleton] at hi
      subst hi
      simp [torchSide, low, z]
    · ext i
      simp [final, cross, low, z, Fin.ext_iff]
    · simp [time, z, a]
  | 2, h => by
    let z : Fin n := ⟨0, by omega⟩
    let o : Fin n := ⟨1, by omega⟩
    have hzo : z ≠ o := by simp [z, o, Fin.ext_iff]
    refine ⟨[{z, o}], ⟨?_, Finset.insert_nonempty _ _, by simp [Finset.card_pair hzo],
      trivial⟩, ?_, ?_⟩
    · intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl <;> simp [torchSide, low, z, o]
    · ext i
      simp [final, cross, low, z, o, Fin.ext_iff]
      omega
    · simp [time, z, o, a]
  | 3, h => by
    let z : Fin n := ⟨0, by omega⟩
    let o : Fin n := ⟨1, by omega⟩
    let t : Fin n := ⟨2, by omega⟩
    have hzo : z ≠ o := by simp [z, o, Fin.ext_iff]
    have hzt : z ≠ t := by simp [z, t, Fin.ext_iff]
    refine ⟨[{z, t}, {z}, {z, o}], ⟨?_, Finset.insert_nonempty _ _,
      by simp [Finset.card_pair hzt], ?_, Finset.singleton_nonempty _, by simp, ?_,
      Finset.insert_nonempty _ _, by simp [Finset.card_pair hzo], trivial⟩, ?_, ?_⟩
    · intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl <;> simp [torchSide, low, z, t]
    · intro i hi
      simp only [Finset.mem_singleton] at hi
      subst hi
      simp [torchSide, cross, low, z, t, Fin.ext_iff]
    · intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl <;> simp [torchSide, cross, low, z, o, t, Fin.ext_iff]
    · ext i
      simp [final, cross, low, z, o, t, Fin.ext_iff]
      omega
    · simp [time, z, o, t, a]
  | m + 4, h => by
    obtain ⟨gs, hl, hf, hs⟩ := up n (m + 2) (by omega)
    let z : Fin n := ⟨0, by omega⟩
    let o : Fin n := ⟨1, by omega⟩
    let p : Fin n := ⟨m + 2, by omega⟩
    let q : Fin n := ⟨m + 3, by omega⟩
    have hzo : z ≠ o := by simp [z, o, Fin.ext_iff]
    have hpq : p ≠ q := by simp [p, q, Fin.ext_iff]
    have hpos : cross (cross (cross (cross (low n (m + 4), true) {z, o}) {z}) {p, q}) {o} =
        (low n (m + 2), true) := by
      simp only [cross, if_true, Bool.not_true, Bool.false_eq_true, if_false, Bool.not_false]
      refine Prod.ext ?_ rfl
      ext i
      simp [low, z, o, p, q, Fin.ext_iff]
      omega
    refine ⟨{z, o} :: {z} :: {p, q} :: {o} :: gs, ⟨?_, Finset.insert_nonempty _ _,
      by simp [Finset.card_pair hzo], ?_, Finset.singleton_nonempty _, by simp, ?_,
      Finset.insert_nonempty _ _, by simp [Finset.card_pair hpq], ?_,
      Finset.singleton_nonempty _, by simp, hpos ▸ hl⟩, ?_, ?_⟩
    · intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl <;> simp [torchSide, low, z, o]
    · intro i hi
      simp only [Finset.mem_singleton] at hi
      subst hi
      simp [torchSide, cross, low, z, o, Fin.ext_iff]
    · intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl <;> simp [torchSide, cross, low, z, o, p, q, Fin.ext_iff]
    · intro i hi
      simp only [Finset.mem_singleton] at hi
      subst hi
      simp [torchSide, cross, low, z, o, p, q, Fin.ext_iff]
    · show (final (cross (cross (cross (cross (low n (m + 4), true) {z, o}) {z}) {p, q}) {o})
        gs).1 = ∅
      rw [hpos]
      exact hf
    · have ht1 : time ({z, o} : Finset (Fin n)) = 2 := by simp [time, z, o]
      have ht2 : time ({z} : Finset (Fin n)) = 1 := by simp [time, z]
      have ht3 : time ({p, q} : Finset (Fin n)) = 2 ^ (m + 3) := by
        simp only [time, Finset.sup_insert, Finset.sup_singleton, p, q]
        exact max_eq_right (Nat.pow_le_pow_right (by norm_num) (by omega))
      have ht4 : time ({o} : Finset (Fin n)) = 2 := by simp [time, o]
      simp only [List.map_cons, List.sum_cons, ht1, ht2, ht3, ht4, hs]
      show _ = a (m + 2) + 2 ^ (m + 3) + 5
      omega

end OMA.P_oeis_a147672_c2

open OMA.P_oeis_a147672_c2 OMA.S_oeis_a147672_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a147672_c2.main := by
  intro n
  refine ⟨?_, ?_⟩
  · obtain ⟨gs, h1, h2, h3⟩ := up n n le_rfl
    have hl : low n n = Finset.univ := by ext i; simp [low]
    rw [hl] at h1 h2
    exact ⟨gs, h1, h2, h3.symm⟩
  · rintro T ⟨gs, hl, hf, rfl⟩
    rcases n with _ | _ | m
    · exact Nat.zero_le _
    · cases gs with
      | nil =>
        exfalso
        have : (0 : Fin 1) ∈ (final ((Finset.univ : Finset (Fin 1)), true) []).1 := by
          simp [final]
        rw [hf] at this
        simp at this
      | cons G gs =>
        obtain ⟨_, hne, _, _⟩ := hl
        obtain ⟨i, hi⟩ := hne
        have h1 : 2 ^ i.val ≤ time G := Finset.le_sup (f := fun i : Fin 1 => 2 ^ i.val) hi
        have h2 : 1 ≤ 2 ^ i.val := Nat.one_le_two_pow
        simp only [List.map_cons, List.sum_cons]
        show 1 ≤ _
        omega
    · show a (m + 2) ≤ _
      have hb := sched_bd gs _ hl
      have h0 : pot ((Finset.univ : Finset (Fin (m + 2))), true) = a (m + 2) + 5 := by
        simp only [pot, if_true, add_zero]
        rw [Fin.sum_univ_eq_sum_range (fun i => w i), w_sum]
      have h5 : pot (final ((Finset.univ : Finset (Fin (m + 2))), true) gs) ≤ 5 := by
        simp only [pot, hf, Finset.sum_empty, zero_add]
        split_ifs <;> omega
      omega
