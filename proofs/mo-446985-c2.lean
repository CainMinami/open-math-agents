import OMAStatements.S_mo_446985_c2
import Mathlib

namespace PA446985
open OMA.S_mo_446985_c2

variable {M : ℕ}

/-- The cats that receive a candy when `i` shares. -/
def recv (ord : Equiv.Perm (Fin M)) (i : Fin M) : Finset (Fin M) :=
  Finset.univ.filter fun j => j ≠ i ∧ steps i j ≤ (ord i : ℕ) + 1

lemma card_recv (ord : Equiv.Perm (Fin M)) (i : Fin M) :
    (recv ord i).card = min ((ord i : ℕ) + 1) (M - 1) := by
  have h := Finset.card_nbij' (s := recv ord i) (t := Finset.Icc 1 (min ((ord i : ℕ) + 1) (M - 1)))
    (fun j => steps i j)
    (fun d => if h : (i : ℕ) + d < M then ⟨i + d, h⟩ else ⟨(i + d - M) % M, Nat.mod_lt _ i.pos⟩)
    ?_ ?_ ?_ ?_
  · rw [h]; simp
  · intro j hj
    simp only [recv, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and, ne_eq, Fin.ext_iff] at hj
    simp only [Finset.coe_Icc, Set.mem_Icc]
    have := i.2; have := j.2
    unfold steps at *
    split_ifs at * <;> omega
  · intro d hd
    simp only [Finset.coe_Icc, Set.mem_Icc] at hd
    simp only [recv, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and, ne_eq, Fin.ext_iff]
    have := i.2
    unfold steps
    split_ifs with h1 h2 h2
    all_goals simp only at *
    all_goals try rw [Nat.mod_eq_of_lt (by omega)] at *
    all_goals omega
  · intro j hj
    simp only [recv, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and, ne_eq, Fin.ext_iff] at hj
    have := i.2; have := j.2
    apply Fin.ext
    unfold steps at *
    dsimp only
    split_ifs at * with h1 h2 h2
    all_goals simp only at *
    all_goals try rw [Nat.mod_eq_of_lt (by omega)]
    all_goals omega
  · intro d hd
    simp only [Finset.coe_Icc, Set.mem_Icc] at hd
    have := i.2
    unfold steps
    dsimp only
    split_ifs with h1 h2 h2
    all_goals simp only at *
    all_goals try rw [Nat.mod_eq_of_lt (by omega)] at *
    all_goals omega

/-- Effect of a sharing on a weighted sum. -/
lemma sum_share (ord : Equiv.Perm (Fin M)) (c : Fin M → ℕ) (i : Fin M) (hi : c i = (ord i : ℕ) + 1)
    (w : Fin M → ℕ) :
    ∑ j, w j * share ord c i j + (recv ord i).card * w i = ∑ j, w j * c j + ∑ j ∈ recv ord i, w j := by
  have e1 : (recv ord i).card * w i = ∑ j, if j = i then w j * (recv ord i).card else 0 := by
    simp [mul_comm]
  have e2 : ∑ j ∈ recv ord i, w j = ∑ j, if j ≠ i ∧ steps i j ≤ (ord i : ℕ) + 1 then w j else 0 := by
    rw [recv, Finset.sum_filter]
  rw [e1, e2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold share
  by_cases h : j = i
  · subst h
    simp only [if_true, ne_eq, not_true_eq_false, false_and, if_false, add_zero]
    rw [← mul_add, card_recv, hi, Nat.sub_add_cancel (min_le_left _ _)]
  · simp only [h, if_false, ne_eq, not_false_eq_true, true_and, add_zero]
    split_ifs <;> ring

lemma total_share (ord : Equiv.Perm (Fin M)) (c : Fin M → ℕ) (i : Fin M) (hi : c i = (ord i : ℕ) + 1) :
    ∑ j, share ord c i j = ∑ j, c j := by
  have h := sum_share ord c i hi fun _ => 1
  simp at h
  omega

/-- The weight: clockwise distance from `k`, and `M²` at `k` itself. -/
def wt (k j : Fin M) : ℕ := if j = k then M ^ 2 else steps k j

lemma wt_le (k j : Fin M) : wt k j ≤ M ^ 2 := by
  unfold wt steps
  have := j.2; have := k.2
  have : M ≤ M ^ 2 := Nat.le_self_pow (by norm_num) M
  split_ifs <;> omega

lemma grow (hM : 2 ≤ M) (ord : Equiv.Perm (Fin M)) (c : Fin M → ℕ) (i k : Fin M) (hi : c i = (ord i : ℕ) + 1)
    (hk : i ≠ k) : ∑ j, wt k j * c j + 1 ≤ ∑ j, wt k j * share ord c i j := by
  have h := sum_share ord c i hi (wt k)
  have hc := card_recv ord i
  have hpos : 1 ≤ (recv ord i).card := by rw [hc]; omega
  have hcM : (recv ord i).card ≤ M - 1 := by rw [hc]; omega
  suffices H : (recv ord i).card * wt k i + 1 ≤ ∑ j ∈ recv ord i, wt k j by omega
  have hwi : wt k i ≤ M - 1 := by
    have := i.2; have := k.2
    have : (i : ℕ) ≠ k := fun h => hk (Fin.ext h)
    unfold wt steps
    rw [if_neg hk]
    split_ifs <;> omega
  by_cases hkR : k ∈ recv ord i
  · have h1 : wt k k ≤ ∑ j ∈ recv ord i, wt k j :=
      Finset.single_le_sum (f := wt k) (fun _ _ => Nat.zero_le _) hkR
    have h2 : wt k k = M ^ 2 := by simp [wt]
    have h3 := Nat.mul_le_mul hcM hwi
    obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at h3
    nlinarith
  · have h1 : ∀ j ∈ recv ord i, wt k i + 1 ≤ wt k j := by
      intro j hj
      have hjk : j ≠ k := fun e => hkR (e ▸ hj)
      simp only [recv, Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hj hkR
      have h2 := hkR hk.symm
      have h3 := hj.1
      have h4 := hj.2
      unfold wt
      rw [if_neg hk, if_neg hjk]
      rw [ne_eq, Fin.ext_iff] at hjk hk h3
      have := i.2; have := k.2; have := j.2
      unfold steps at *
      split_ifs at * <;> omega
    have h2 : _ ≤ ∑ j ∈ recv ord i, wt k j := Finset.card_nsmul_le_sum (recv ord i) (wt k) _ h1
    rw [smul_eq_mul, mul_add] at h2
    omega

lemma run_total {ord : Equiv.Perm (Fin M)} {s : ℕ → Fin M → ℕ} {i : ℕ → Fin M} {T : ℕ} (h : IsRun ord s i T) :
    ∀ t ≤ T, ∑ j, s t j = ∑ j, s 0 j := by
  intro t
  induction t with
  | zero => simp
  | succ t ih =>
    intro ht
    obtain ⟨h1, h2⟩ := h t ht
    rw [h2, total_share ord _ _ h1.1, ih (by omega)]

lemma run_len (hM : 2 ≤ M) {ord : Equiv.Perm (Fin M)} {s : ℕ → Fin M → ℕ} {i : ℕ → Fin M} {T : ℕ} {k : Fin M}
    (h : IsRun ord s i T) (hk : ∀ t < T, i t ≠ k) : T ≤ M ^ 2 * ∑ j, s 0 j := by
  have key : ∀ t ≤ T, t ≤ ∑ j, wt k j * s t j := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      intro ht
      obtain ⟨h1, h2⟩ := h t ht
      have h3 := grow hM ord (s t) (i t) k h1.1 (hk t ht)
      rw [h2]
      have := ih (by omega)
      omega
  refine (key T le_rfl).trans ?_
  rw [← run_total h T le_rfl, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => Nat.mul_le_mul_right _ (wt_le k j)

/-- A cat with too many candies never shares. -/
lemma stuck {ord : Equiv.Perm (Fin M)} {s : ℕ → Fin M → ℕ} {i : ℕ → Fin M} {T : ℕ} {k : Fin M}
    (h : IsRun ord s i T) (h0 : (ord k : ℕ) + 1 < s 0 k) : ∀ t < T, i t ≠ k := by
  have key : ∀ t ≤ T, (ord k : ℕ) + 1 < s t k := by
    intro t
    induction t with
    | zero => intro _; exact h0
    | succ t ih =>
      intro ht
      obtain ⟨h1, h2⟩ := h t ht
      have h3 := ih (by omega)
      have h4 : k ≠ i t := fun e => by
        have := h1.1
        rw [← e] at this; omega
      rw [h2]
      unfold share
      rw [if_neg h4]
      split_ifs <;> omega
  intro t ht e
  have h1 := (h t ht).1.1
  have h2 := key t ht.le
  rw [e] at h1
  omega

lemma shift {ord : Equiv.Perm (Fin M)} {s : ℕ → Fin M → ℕ} {i : ℕ → Fin M} (h : IsPMM ord s i) (a : ℕ) :
    IsPMM ord (fun t => s (a + t)) (fun t => i (a + t)) :=
  fun T t _ => h (a + t + 1) (a + t) (by omega)

lemma sum_labels (ord : Equiv.Perm (Fin M)) : ∑ k, ((ord k : ℕ) + 1) = M * (M + 1) / 2 := by
  rw [Equiv.sum_comp ord (fun k : Fin M => (k : ℕ) + 1), Fin.sum_univ_eq_sum_range (fun k => k + 1) M]
  have := Finset.sum_range_id_mul_two (M + 1)
  rw [Finset.sum_range_succ'] at this
  simp at this
  rw [mul_comm M (M + 1), ← this]; simp

/-- The six states of the question's 4-PMM. -/
def tab : Fin 6 → Fin 4 → ℕ :=
  ![![1, 0, 0, 4], ![2, 1, 1, 1], ![2, 0, 2, 1], ![3, 0, 0, 2], ![0, 1, 1, 3], ![0, 0, 2, 3]]

def who : Fin 6 → Fin 4 := ![3, 1, 2, 0, 1, 2]

def perm : Equiv.Perm (Fin 4) := ⟨![2, 0, 1, 3], ![1, 2, 0, 3], by decide, by decide⟩

lemma tab_ok : ∀ a : Fin 6, (tab a (who a) = (perm (who a) : ℕ) + 1 ∧
    ∀ j, tab a j = (perm j : ℕ) + 1 → perm (who a) ≤ perm j) ∧ tab (a + 1) = share perm (tab a) (who a) := by
  decide

end PA446985

open OMA.S_mo_446985_c2 PA446985 in
theorem OMA.solution : type_of% @OMA.S_mo_446985_c2.main := by
  refine ⟨fun M hM ord s i => ⟨fun T k h hk => run_len hM h hk, fun h => ?_, fun T h hN => ?_⟩, ?_⟩
  · have tot : ∀ t, ∑ j, s t j = ∑ j, s 0 j := fun t => run_total (h t) t le_rfl
    have again : ∀ t k, ∃ u, t ≤ u ∧ u ≤ t + M ^ 2 * ∑ j, s 0 j ∧ i u = k := by
      intro t k
      by_contra hc
      push Not at hc
      have := run_len hM (shift h t (M ^ 2 * ∑ j, s 0 j + 1)) (k := k)
        fun u hu => hc (t + u) (by omega) (by omega)
      simp only [add_zero, tot] at this
      omega
    have le : ∀ t k, s t k ≤ (ord k : ℕ) + 1 := by
      intro t k
      by_contra hc
      obtain ⟨u, h1, h2, h3⟩ := again t k
      refine stuck (shift h t (u - t + 1)) (k := k) (by simpa using hc) (u - t) (by omega) ?_
      simpa [Nat.add_sub_cancel' h1] using h3
    exact ⟨le, again, (Finset.sum_le_sum fun k _ => le 0 k).trans (sum_labels ord).le⟩
  · obtain ⟨k, hk⟩ : ∃ k, (ord k : ℕ) + 1 < s 0 k := by
      by_contra hc
      push Not at hc
      have := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hc k
      rw [sum_labels] at this
      omega
    exact run_len hM h (stuck h hk)
  · refine ⟨perm, fun t => tab (Fin.ofNat 6 t), fun t => who (Fin.ofNat 6 t), by decide, by decide, ?_⟩
    intro T t _
    have h := tab_ok (Fin.ofNat 6 t)
    refine ⟨h.1, ?_⟩
    rw [← h.2]
    have e : Fin.ofNat 6 (t + 1) = Fin.ofNat 6 t + 1 := by
      apply Fin.ext
      simp [Fin.val_add]
    exact congrArg tab e
