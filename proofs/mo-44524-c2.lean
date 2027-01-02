import OMAStatements.S_mo_44524_c2
import Mathlib

namespace W6b
open OMA.S_mo_44524_c2

/-- there is a tiling with `k` squares -/
def T (m n k : ℕ) : Prop := ∃ L, IsTiling m n L ∧ L.length = k

lemma T_zero_left (n : ℕ) : T 0 n 0 := ⟨[], ⟨by simp, by simp⟩, rfl⟩
lemma T_zero_right (n : ℕ) : T n 0 0 := ⟨[], ⟨by simp, by simp⟩, rfl⟩

lemma T_self (m : ℕ) (hm : 0 < m) : T m m 1 := by
  refine ⟨[(0, 0, m)], ⟨by simpa using hm, fun i hi j hj => ?_⟩, rfl⟩
  simp [Covers, hi, hj]

lemma T_swap {m n k : ℕ} (h : T m n k) : T n m k := by
  obtain ⟨L, ⟨h1, h2⟩, h3⟩ := h
  refine ⟨L.map (fun q => (q.2.1, q.1, q.2.2)), ⟨?_, fun i hi j hj => ?_⟩, by simpa using h3⟩
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
    obtain ⟨a, b, c⟩ := h1 p hp
    exact ⟨a, c, b⟩
  · rw [List.countP_map, ← h2 j hj i hi]
    refine List.countP_congr fun q _ => ?_
    simp only [Function.comp, decide_eq_true_eq]; simp only [Covers]
    tauto

lemma T_add {m a b k l : ℕ} (h : T m a k) (h' : T m b l) : T m (a + b) (k + l) := by
  obtain ⟨L, ⟨h1, h2⟩, h3⟩ := h
  obtain ⟨L', ⟨h1', h2'⟩, h3'⟩ := h'
  refine ⟨L ++ L'.map (fun q => (q.1, a + q.2.1, q.2.2)), ⟨?_, fun i hi j hj => ?_⟩, by simp [h3, h3']⟩
  · intro q hq
    rcases List.mem_append.1 hq with hq | hq
    · obtain ⟨x, y, z⟩ := h1 q hq
      exact ⟨x, y, by omega⟩
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
      obtain ⟨x, y, z⟩ := h1' p hp
      exact ⟨x, y, by simp only; omega⟩
  · rw [List.countP_append, List.countP_map]
    by_cases hja : j < a
    · rw [h2 i hi j hja, List.countP_eq_zero.2]
      intro q _
      simp only [Function.comp, decide_eq_true_eq]; simp only [Covers]
      omega
    · have e1 : L.countP (fun q => decide (Covers q (i, j))) = 0 := by
        rw [List.countP_eq_zero]
        intro q hq
        have := h1 q hq
        simp only [decide_eq_true_eq]; simp only [Covers]
        omega
      rw [e1, zero_add, ← h2' i hi (j - a) (by omega)]
      refine List.countP_congr fun q _ => ?_
      simp only [Function.comp, decide_eq_true_eq]; simp only [Covers]
      omega

lemma T_mul (m : ℕ) (hm : 0 < m) (r k : ℕ) (h : T m r k) : ∀ q, T m (m * q + r) (q + k)
  | 0 => by simpa using h
  | q + 1 => by
    have := T_add (T_self m hm) (T_mul m hm r k h q)
    rwa [show m + (m * q + r) = m * (q + 1) + r by ring, show 1 + (q + k) = q + 1 + k by ring] at this

lemma T_euclid (m : ℕ) : ∀ n, T m n (euclidCount m n) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro n
    cases m with
    | zero => rw [euclidCount]; exact T_zero_left n
    | succ m =>
      rw [euclidCount]
      have h := T_swap (ih (n % (m + 1)) (Nat.mod_lt _ m.succ_pos) (m + 1))
      have := T_mul (m + 1) m.succ_pos _ _ h (n / (m + 1))
      rwa [Nat.div_add_mod] at this

lemma count_le (m n : ℕ) (L : List (ℕ × ℕ × ℕ)) (h : ∀ q ∈ L, q.2.2 ≤ m) :
    ∑ c ∈ Finset.range m ×ˢ Finset.range n, L.countP (fun q => decide (Covers q c)) ≤ L.length * (m * m) := by
  induction L with
  | nil => simp
  | cons q L ih =>
    have ih := ih fun p hp => h p (List.mem_cons_of_mem _ hp)
    have hq := h q List.mem_cons_self
    simp only [List.countP_cons, Finset.sum_add_distrib, List.length_cons, decide_eq_true_eq]
    have : ∑ c ∈ Finset.range m ×ˢ Finset.range n, (if Covers q c then 1 else 0) ≤ m * m := by
      rw [← Finset.card_filter]
      calc _ ≤ (Finset.Ico q.1 (q.1 + q.2.2) ×ˢ Finset.Ico q.2.1 (q.2.1 + q.2.2)).card := by
            refine Finset.card_le_card fun c hc => ?_
            have := (Finset.mem_filter.1 hc).2
            simp only [Covers] at this
            simp only [Finset.mem_product, Finset.mem_Ico]
            tauto
        _ = q.2.2 * q.2.2 := by simp
        _ ≤ m * m := Nat.mul_le_mul hq hq
    rw [add_mul, one_mul]
    exact add_le_add ih this

lemma lower {m n k : ℕ} (hm : 0 < m) (h : T m n k) : n ≤ m * k := by
  obtain ⟨L, ⟨h1, h2⟩, rfl⟩ := h
  have h3 := count_le m n L fun q hq => by have := h1 q hq; omega
  rw [Finset.sum_congr rfl (g := fun _ => 1) fun c hc => by
    simp only [Finset.mem_product, Finset.mem_range] at hc
    exact h2 c.1 hc.1 c.2 hc.2] at h3
  simp only [Finset.sum_const, Finset.card_product, Finset.card_range, smul_eq_mul, mul_one] at h3
  refine Nat.le_of_mul_le_mul_left (c := m) ?_ hm
  calc m * n ≤ _ := h3
    _ = _ := by ring

lemma min_mem (m n : ℕ) : T m n (minSquares m n) :=
  Nat.sInf_mem (s := {k | ∃ L, IsTiling m n L ∧ L.length = k}) ⟨_, T_euclid m n⟩

lemma min_le {m n k : ℕ} (h : T m n k) : minSquares m n ≤ k := Nat.sInf_le h

lemma euclid_dvd {m n : ℕ} (hm : 0 < m) (h : m ∣ n) : euclidCount m n = n / m := by
  cases m with
  | zero => omega
  | succ m => rw [euclidCount, Nat.mod_eq_zero_of_dvd h, euclidCount, add_zero]

lemma five_six : T 5 6 5 :=
  ⟨[(0, 0, 3), (0, 3, 3), (3, 0, 2), (3, 2, 2), (3, 4, 2)], ⟨by decide, by decide⟩, rfl⟩

end W6b

theorem OMA.solution : type_of% @OMA.S_mo_44524_c2.main := by
  refine ⟨fun m n hm _ => ⟨W6b.min_mem m n, W6b.lower hm (W6b.min_mem m n), W6b.min_le (W6b.T_euclid m n)⟩,
    fun m n hm _ hd => ⟨le_antisymm ?_ ?_, W6b.euclid_dvd hm hd⟩, W6b.min_le W6b.five_six, ?_⟩
  · rw [← W6b.euclid_dvd hm hd]; exact W6b.min_le (W6b.T_euclid m n)
  · exact Nat.div_le_of_le_mul (W6b.lower hm (W6b.min_mem m n))
  · simp [OMA.S_mo_44524_c2.euclidCount]
