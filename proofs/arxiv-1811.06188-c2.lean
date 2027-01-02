import OMAStatements.S_arxiv_1811_06188_c2
import Mathlib

namespace FlattenJM

open OMA.S_arxiv_1811_06188_c2

section grp
variable {n : ℕ}

lemma f_eq {i : ℕ} (h1 : 1 ≤ i) (h2 : i < n) : f n i = PresentedGroup.of ⟨i - 1, by omega⟩ := by
  unfold f; rw [dif_pos ⟨h1, h2⟩]

lemma f_out {i : ℕ} (h : ¬ (1 ≤ i ∧ i < n)) : f n i = 1 := by unfold f; rw [dif_neg h]

lemma f_braid {i : ℕ} (h1 : 1 ≤ i) (h2 : i + 1 < n) :
    f n i * f n (i + 1) * f n i = f n (i + 1) * f n i * f n (i + 1) := by
  rw [f_eq h1 (by omega), f_eq (by omega) h2, ← mul_inv_eq_one]
  exact PresentedGroup.one_of_mem (rels := finRels n)
    (x := FreeGroup.of ⟨i - 1, by omega⟩ * FreeGroup.of ⟨i + 1 - 1, by omega⟩ * FreeGroup.of ⟨i - 1, by omega⟩ *
      (FreeGroup.of ⟨i + 1 - 1, by omega⟩ * FreeGroup.of ⟨i - 1, by omega⟩ * FreeGroup.of ⟨i + 1 - 1, by omega⟩)⁻¹)
    ⟨_, _, Or.inl ⟨by simp; omega, rfl⟩⟩

lemma f_comm {i j : ℕ} (h : i + 1 < j) : Commute (f n i) (f n j) := by
  by_cases hi : 1 ≤ i ∧ i < n
  · by_cases hj : 1 ≤ j ∧ j < n
    · rw [commute_iff_eq, f_eq hi.1 hi.2, f_eq hj.1 hj.2, ← mul_inv_eq_one]
      exact PresentedGroup.one_of_mem (rels := finRels n)
        (x := FreeGroup.of ⟨i - 1, by omega⟩ * FreeGroup.of ⟨j - 1, by omega⟩ *
          (FreeGroup.of ⟨j - 1, by omega⟩ * FreeGroup.of ⟨i - 1, by omega⟩)⁻¹)
        ⟨_, _, Or.inr ⟨by simp; omega, rfl⟩⟩
    · rw [f_out hj]; exact Commute.one_right _
  · rw [f_out hi]; exact Commute.one_left _

lemma jm_top : jm n n = 1 := by simp [jm]

lemma jm_rec {i : ℕ} (h : i < n) : jm n i = f n i * jm n (i + 1) * f n i := by
  unfold jm
  obtain ⟨d, hd⟩ : ∃ d, n - i = d + 1 := ⟨n - i - 1, by omega⟩
  have e : n - (i + 1) = d := by omega
  rw [hd, e, List.range'_succ]
  simp [mul_assoc]

/-- crossings below do not touch `jm` -/
lemma comm_low : ∀ d l i : ℕ, n - l = d → l ≤ n → i + 1 < l → Commute (f n i) (jm n l)
  | 0, l, i, hd, hl, _ => by
      have : l = n := by omega
      subst this; rw [jm_top]; exact Commute.one_right _
  | d + 1, l, i, hd, hl, hi => by
      rw [jm_rec (by omega)]
      have h1 := comm_low d (l + 1) i (by omega) (by omega) (by omega)
      have h2 : Commute (f n i) (f n l) := f_comm hi
      exact (h2.mul_right h1).mul_right h2

/-- crossings above commute with `jm` -/
lemma comm_high : ∀ d l i : ℕ, n - l = d → 1 ≤ l → l < i → i < n → Commute (f n i) (jm n l)
  | 0, l, i, hd, _, h1, h2 => by omega
  | d + 1, l, i, hd, hl, h1, h2 => by
      rcases Nat.lt_or_ge (l + 1) i with h | h
      · rw [jm_rec (by omega)]
        have h3 := comm_high d (l + 1) i (by omega) (by omega) h h2
        have h4 : Commute (f n i) (f n l) := (f_comm h).symm
        exact (h4.mul_right h3).mul_right h4
      · obtain rfl : i = l + 1 := by omega
        rw [jm_rec (by omega), jm_rec h2]
        have b := f_braid (n := n) hl h2
        have h3 : f n l * jm n (l + 1 + 1) = jm n (l + 1 + 1) * f n l :=
          comm_low _ (l + 1 + 1) l rfl (by omega) (by omega)
        set a := f n l
        set b' := f n (l + 1)
        set J := jm n (l + 1 + 1)
        change b' * (a * (b' * J * b') * a) = a * (b' * J * b') * a * b'
        calc b' * (a * (b' * J * b') * a) = (b' * a * b') * J * b' * a := by group
          _ = a * b' * (a * J) * b' * a := by rw [← b]; group
          _ = a * b' * J * (a * b' * a) := by rw [h3]; group
          _ = a * (b' * J * b') * a * b' := by rw [b]; group

lemma f_comm_jm {i l : ℕ} (hl : 1 ≤ l) (hl2 : l ≤ n) (hi : i < n) (h1 : l ≠ i) (h2 : l ≠ i + 1) :
    Commute (f n i) (jm n l) := by
  rcases Nat.lt_or_ge i l with h | h
  · exact comm_low _ l i rfl hl2 (by omega)
  · exact comm_high _ l i rfl hl (by omega) hi

lemma jm_comm_lt {l : ℕ} (hl : 1 ≤ l) (hln : l ≤ n) : ∀ d k : ℕ, n - k = d → l < k → k ≤ n → Commute (jm n l) (jm n k)
  | 0, k, hd, h, hk => by
      obtain rfl : k = n := by omega
      rw [jm_top]; exact Commute.one_right _
  | d + 1, k, hd, h, hk => by
      rw [jm_rec (i := k) (by omega)]
      have h1 := jm_comm_lt hl hln d (k + 1) (by omega) (by omega) (by omega)
      have h2 : Commute (jm n l) (f n k) := (f_comm_jm hl hln (by omega) (by omega) (by omega)).symm
      exact (h2.mul_right h1).mul_right h2

lemma jm_comm {i k : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ n) (h3 : 1 ≤ k) (h4 : k ≤ n) : Commute (jm n i) (jm n k) := by
  rcases lt_trichotomy i k with h | rfl | h
  · exact jm_comm_lt h1 h2 _ k rfl h h4
  · exact Commute.refl _
  · exact (jm_comm_lt h3 h4 _ i rfl h h2).symm

lemma f_comm_pair {i : ℕ} (h1 : 1 ≤ i) (h2 : i < n) : Commute (f n i) (jm n i * jm n (i + 1)) := by
  have hc : jm n i * jm n (i + 1) = jm n (i + 1) * jm n i := jm_comm h1 h2.le (by omega) (by omega)
  have r := jm_rec h2
  set a := jm n i
  set b := jm n (i + 1)
  set t := f n i
  change t * (a * b) = a * b * t
  have e1 : t * (a * b) = t * (t * b * t * b) := by rw [r]
  have hc' : t * b * t * b = b * (t * b * t) := by rw [← r]; exact hc
  calc t * (a * b) = t * (t * b * t * b) := e1
    _ = (t * b * t * b) * t := by rw [hc']; nth_rewrite 2 [← mul_assoc]; rw [← mul_assoc, ← mul_assoc, ← hc']; group
    _ = a * b * t := by rw [r]

lemma closure_f : Subgroup.closure (Set.range fun i : ℕ => f n i) = ⊤ := by
  rw [eq_top_iff, ← PresentedGroup.closure_range_of (finRels n)]
  apply Subgroup.closure_mono
  rintro _ ⟨i, rfl⟩
  have := i.isLt
  exact ⟨i.val + 1, by simp only; rw [f_eq (by omega) (by omega)]; rfl⟩

lemma central_of {z : BrFin n} (h : ∀ i, 1 ≤ i → i < n → Commute (f n i) z) (g : BrFin n) : Commute g z := by
  have hg : g ∈ Subgroup.closure (Set.range fun i : ℕ => f n i) := by rw [closure_f]; trivial
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    by_cases hi : 1 ≤ i ∧ i < n
    · exact h i hi.1 hi.2
    · simp only [f_out hi]; exact Commute.one_left _
  | one => exact Commute.one_left _
  | mul a b _ _ ha hb => exact ha.mul_left hb
  | inv a _ ha => exact ha.inv_left

lemma range_split {i : ℕ} (h1 : 1 ≤ i) (h2 : i < n) :
    List.range' 1 n = List.range' 1 (i - 1) ++ ([i, i + 1] ++ List.range' (i + 2) (n - i - 1)) := by
  have e1 : [i, i + 1] ++ List.range' (i + 2) (n - i - 1) = List.range' i (n - i - 1 + 2) := by
    simp [List.range'_succ]
  rw [e1]
  have := List.range'_append_1 (s := 1) (m := i - 1) (n := n - i - 1 + 2)
  rw [show 1 + (i - 1) = i by omega, show i - 1 + (n - i - 1 + 2) = n by omega] at this
  exact this.symm

lemma prod_center : ((List.range' 1 n).map (jm n)).prod ∈ Subgroup.center (BrFin n) := by
  rw [Subgroup.mem_center_iff]
  refine fun g => central_of (fun i h1 h2 => ?_) g
  rw [range_split h1 h2, List.map_append, List.map_append, List.prod_append, List.prod_append]
  refine Commute.mul_right (Commute.list_prod_right _ _ ?_) (Commute.mul_right ?_ (Commute.list_prod_right _ _ ?_))
  · intro x hx
    simp only [List.mem_map, List.mem_range'_1] at hx
    obtain ⟨l, hl, rfl⟩ := hx
    exact f_comm_jm (by omega) (by omega) h2 (by omega) (by omega)
  · simpa using f_comm_pair h1 h2
  · intro x hx
    simp only [List.mem_map, List.mem_range'_1] at hx
    obtain ⟨l, hl, rfl⟩ := hx
    exact f_comm_jm (by omega) (by omega) h2 (by omega) (by omega)

/-- the Coxeter braid -/
def P (n m : ℕ) : BrFin n := ((List.range' 1 m).map (f n)).prod

lemma P_succ (m : ℕ) : P n (m + 1) = P n m * f n (m + 1) := by
  unfold P; rw [List.range'_1_concat]; simp [add_comm]

lemma P_high {m i : ℕ} (h : m + 1 < i) : Commute (P n m) (f n i) := by
  refine Commute.list_prod_left _ _ ?_
  intro x hx
  simp only [List.mem_map, List.mem_range'_1] at hx
  obtain ⟨l, hl, rfl⟩ := hx
  exact f_comm (by omega)

lemma P_shift : ∀ m i : ℕ, 1 ≤ i → i < m → m < n → P n m * f n i = f n (i + 1) * P n m
  | 0, i, _, h, _ => by omega
  | m + 1, i, h1, h2, h3 => by
      rcases Nat.lt_or_ge i m with h | h
      · have ih := P_shift m i h1 h (by omega)
        have c1 : Commute (f n i) (f n (m + 1)) := f_comm (by omega)
        rw [P_succ, mul_assoc, ← c1.eq, ← mul_assoc, ih, mul_assoc]
      · obtain rfl : i = m := by omega
        obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
        rw [P_succ, P_succ]
        have b := f_braid (n := n) h1 h3
        have c1 : P n k * f n (k + 1 + 1) = f n (k + 1 + 1) * P n k := P_high (by omega)
        calc P n k * f n (k + 1) * f n (k + 1 + 1) * f n (k + 1)
            = P n k * (f n (k + 1) * f n (k + 1 + 1) * f n (k + 1)) := by group
          _ = (P n k * f n (k + 1 + 1)) * f n (k + 1) * f n (k + 1 + 1) := by rw [b]; group
          _ = _ := by rw [c1]; group

/-- `h f_m h⁻¹ = h⁻¹ f_1 h` -/
lemma P_wrap : ∀ m : ℕ, 1 ≤ m → m < n → P n m * f n m * (P n m)⁻¹ = (P n m)⁻¹ * f n 1 * P n m
  | 0, h, _ => by omega
  | 1, _, _ => by simp [P]
  | m + 2, _, h => by
      have ih := P_wrap (m + 1) (by omega) (by omega)
      have b := f_braid (n := n) (i := m + 1) (by omega) h
      have b' : f n (m + 1) * f n (m + 1 + 1) * (f n (m + 1))⁻¹ =
          (f n (m + 1 + 1))⁻¹ * f n (m + 1) * f n (m + 1 + 1) := by
        rw [mul_inv_eq_iff_eq_mul, mul_assoc, mul_assoc, eq_inv_mul_iff_mul_eq, ← mul_assoc, ← mul_assoc]
        exact b.symm
      have c1 : P n m * (f n (m + 1 + 1))⁻¹ = (f n (m + 1 + 1))⁻¹ * P n m := (P_high (by omega)).inv_right
      have c2 : f n (m + 1 + 1) * (P n m)⁻¹ = (P n m)⁻¹ * f n (m + 1 + 1) :=
        (P_high (n := n) (m := m) (i := m + 1 + 1) (by omega)).symm.inv_right
      have e : P n (m + 1) * f n (m + 1 + 1) * (P n (m + 1))⁻¹ =
          (f n (m + 1 + 1))⁻¹ * (P n (m + 1) * f n (m + 1) * (P n (m + 1))⁻¹) * f n (m + 1 + 1) := by
        rw [P_succ]
        calc P n m * f n (m + 1) * f n (m + 1 + 1) * (P n m * f n (m + 1))⁻¹
            = P n m * (f n (m + 1) * f n (m + 1 + 1) * (f n (m + 1))⁻¹) * (P n m)⁻¹ := by group
          _ = (P n m * (f n (m + 1 + 1))⁻¹) * f n (m + 1) * (f n (m + 1 + 1) * (P n m)⁻¹) := by rw [b']; group
          _ = _ := by rw [c1, c2]; group
      rw [P_succ (m + 1)]
      calc P n (m + 1) * f n (m + 1 + 1) * f n (m + 2) * (P n (m + 1) * f n (m + 1 + 1))⁻¹
          = P n (m + 1) * f n (m + 1 + 1) * (P n (m + 1))⁻¹ := by
            rw [show m + 2 = m + 1 + 1 from rfl]; group
        _ = _ := by rw [e, ih]; group

/-- images of the cylinder crossings -/
def g (n : ℕ) (i : ZMod n) : BrFin n := if i = 0 then (P n (n - 1))⁻¹ * f n 1 * P n (n - 1) else f n i.val

lemma val_succ [NeZero n] (hn : 3 ≤ n) (i : ZMod n) :
    (i.val + 1 < n ∧ (i + 1).val = i.val + 1) ∨ (i.val = n - 1 ∧ i + 1 = 0) := by
  have : Fact (1 < n) := ⟨by omega⟩
  have hl := ZMod.val_lt i
  have h1 : (1 : ZMod n).val = 1 := ZMod.val_one n
  rcases Nat.lt_or_ge (i.val + 1) n with h | h
  · left; refine ⟨h, ?_⟩; rw [ZMod.val_add_of_lt (by rw [h1]; exact h), h1]
  · right; refine ⟨by omega, ?_⟩
    have : ((i.val + 1 : ℕ) : ZMod n) = 0 := by rw [show i.val + 1 = n by omega]; exact ZMod.natCast_self n
    simpa using this

lemma g_rot [NeZero n] (hn : 3 ≤ n) (i : ZMod n) : P n (n - 1) * g n i * (P n (n - 1))⁻¹ = g n (i + 1) := by
  have : Fact (1 < n) := ⟨by omega⟩
  unfold g
  rcases val_succ hn i with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have h3 : i + 1 ≠ 0 := by intro h; rw [h] at h2; simp at h2
    rw [if_neg h3, h2]
    by_cases h0 : i = 0
    · subst h0; rw [if_pos rfl]; simp only [ZMod.val_zero, zero_add]; group
    · rw [if_neg h0]
      have : 1 ≤ i.val := Nat.one_le_iff_ne_zero.2 ((ZMod.val_ne_zero i).2 h0)
      rw [P_shift (n - 1) i.val this (by omega) (by omega)]; group
  · have h0 : i ≠ 0 := by rintro rfl; simp at h1; omega
    rw [if_neg h0, if_pos h2, h1, P_wrap (n - 1) (by omega) (by omega)]

lemma conj_rel {G : Type*} [Group G] {h a b a' b' : G} (ha : h * a * h⁻¹ = a') (hb : h * b * h⁻¹ = b') :
    (a' * b' * a' = b' * a' * b' → a * b * a = b * a * b) ∧ (a' * b' = b' * a' → a * b = b * a) := by
  subst ha hb
  constructor <;> intro H
  · have : h * (a * b * a) * h⁻¹ = h * (b * a * b) * h⁻¹ := by
      calc _ = h * a * h⁻¹ * (h * b * h⁻¹) * (h * a * h⁻¹) := by group
        _ = _ := by rw [H]; group
    simpa using this
  · have : h * (a * b) * h⁻¹ = h * (b * a) * h⁻¹ := by
      calc _ = h * a * h⁻¹ * (h * b * h⁻¹) := by group
        _ = _ := by rw [H]; group
    simpa using this

lemma g_braid [NeZero n] (hn : 3 ≤ n) (i : ZMod n) : g n i * g n (i + 1) * g n i = g n (i + 1) * g n i * g n (i + 1) := by
  have : Fact (1 < n) := ⟨by omega⟩
  have base : ∀ i : ZMod n, i ≠ 0 → i.val + 1 < n → g n i * g n (i + 1) * g n i = g n (i + 1) * g n i * g n (i + 1) := by
    intro i h0 h1
    have h2 := (val_succ hn i).resolve_right (by omega)
    have h3 : i + 1 ≠ 0 := by intro h; have := h2.2; rw [h] at this; simp at this
    unfold g
    rw [if_neg h0, if_neg h3, h2.2]
    exact f_braid (Nat.one_le_iff_ne_zero.2 ((ZMod.val_ne_zero i).2 h0)) h1
  have h1v : (1 : ZMod n).val = 1 := ZMod.val_one n
  have b0 : g n (0 : ZMod n) * g n (0 + 1) * g n 0 = g n (0 + 1) * g n 0 * g n (0 + 1) :=
    (conj_rel (g_rot hn 0) (g_rot hn (0 + 1))).1 (by
      rw [zero_add]; exact base 1 (by intro h; rw [h] at h1v; simp at h1v) (by rw [h1v]; omega))
  by_cases h0 : i = 0
  · subst h0; exact b0
  · rcases val_succ hn i with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact base i h0 h1
    · exact (conj_rel (g_rot hn i) (g_rot hn (i + 1))).1 (by rw [h2]; exact b0)

lemma g_comm [NeZero n] (hn : 3 ≤ n) (i j : ZMod n) (h1 : i ≠ j) (h2 : i + 1 ≠ j) (h3 : j + 1 ≠ i) :
    g n i * g n j = g n j * g n i := by
  have : Fact (1 < n) := ⟨by omega⟩
  have base : ∀ i j : ZMod n, i ≠ j → i + 1 ≠ j → j + 1 ≠ i → i ≠ 0 → j ≠ 0 → g n i * g n j = g n j * g n i := by
    intro i j h1 h2 h3 hi hj
    unfold g; rw [if_neg hi, if_neg hj]
    have hv : i.val ≠ j.val := fun h => h1 (ZMod.val_injective n h)
    have hlt := ZMod.val_lt i
    have hlt' := ZMod.val_lt j
    have h2' : i.val + 1 ≠ j.val := by
      intro h
      rcases val_succ hn i with ⟨_, e⟩ | ⟨e, _⟩
      · exact h2 (ZMod.val_injective n (e.trans h))
      · omega
    have h3' : j.val + 1 ≠ i.val := by
      intro h
      rcases val_succ hn j with ⟨_, e⟩ | ⟨e, _⟩
      · exact h3 (ZMod.val_injective n (e.trans h))
      · omega
    rcases Nat.lt_or_ge i.val j.val with h | h
    · exact f_comm (by omega)
    · exact (f_comm (by omega)).symm
  have s : ∀ i : ZMod n, i = 0 → i + 1 ≠ 0 := by rintro i rfl; rw [zero_add]; exact one_ne_zero
  by_cases hi : i = 0
  · refine (conj_rel (g_rot hn i) (g_rot hn j)).2 (base _ _ (by simpa using h1) (by simpa using h2) (by simpa using h3) (s i hi) ?_)
    rw [← hi]; exact h3
  · by_cases hj : j = 0
    · refine (conj_rel (g_rot hn i) (g_rot hn j)).2 (base _ _ (by simpa using h1) (by simpa using h2) (by simpa using h3) ?_ (s j hj))
      rw [← hj]; exact h2
    · exact base i j h1 h2 h3 hi hj

def gens (n : ℕ) : Option (ZMod n) → BrFin n
  | none => P n (n - 1)
  | some i => g n i

lemma rels_ok (hn : 3 ≤ n) : ∀ r ∈ cylRels n, FreeGroup.lift (gens n) r = 1 := by
  have : NeZero n := ⟨by omega⟩
  rintro r (⟨i, rfl⟩ | ⟨i, j, h1, h2, h3, rfl⟩ | ⟨i, rfl⟩)
  · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, gens]
    rw [mul_inv_eq_one]; exact g_braid hn i
  · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, gens]
    rw [mul_inv_eq_one]; exact g_comm hn i j h1 h2 h3
  · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, gens]
    rw [mul_inv_eq_one]; exact g_rot hn i

lemma g_nat (hn : 3 ≤ n) {i : ℕ} (h1 : 1 ≤ i) (h2 : i < n) : g n (i : ZMod n) = f n i := by
  have : NeZero n := ⟨by omega⟩
  have hv : (i : ZMod n).val = i := ZMod.val_cast_of_lt h2
  unfold g
  rw [if_neg (by intro h; rw [h] at hv; simp at hv; omega), hv]

lemma flat_exists (hn : 3 ≤ n) : ∃ flat : BrCyl n →* BrFin n,
      (∀ i : ℕ, 1 ≤ i → i < n → flat (c n (i : ZMod n)) = f n i) ∧
      flat (ω n) = ((List.range' 1 (n - 1)).map (f n)).prod ∧
      flat (c n 0) = (flat (ω n))⁻¹ * f n 1 * flat (ω n) ∧
      ∀ i : ℕ, 1 ≤ i → i ≤ n → flat (y n i) = jm n i := by
  have hc : ∀ i, PresentedGroup.toGroup (rels_ok hn) (c n i) = g n i := fun i => PresentedGroup.toGroup.of _
  have hω : PresentedGroup.toGroup (rels_ok hn) (ω n) = P n (n - 1) := PresentedGroup.toGroup.of _
  refine ⟨PresentedGroup.toGroup (rels_ok hn), fun i h1 h2 => (hc _).trans (g_nat hn h1 h2), hω, ?_, ?_⟩
  · rw [hc, hω]; simp [g]
  · intro i h1 h2
    unfold y jm
    rw [map_mul, map_mul, map_inv, map_list_prod, map_list_prod, hω, List.map_map, List.map_map]
    have e1 : (List.range' 1 (i - 1)).map (⇑(PresentedGroup.toGroup (rels_ok hn)) ∘ fun k : ℕ => c n (k : ZMod n)) =
        (List.range' 1 (i - 1)).map (f n) := by
      apply List.map_congr_left
      intro k hk
      rw [List.mem_range'_1] at hk
      exact (hc _).trans (g_nat hn (by omega) (by omega))
    have e2 : (List.range' i (n - i)).reverse.map (⇑(PresentedGroup.toGroup (rels_ok hn)) ∘ fun k : ℕ => c n (k : ZMod n)) =
        (List.range' i (n - i)).reverse.map (f n) := by
      apply List.map_congr_left
      intro k hk
      rw [List.mem_reverse, List.mem_range'_1] at hk
      exact (hc _).trans (g_nat hn (by omega) (by omega))
    rw [e1, e2]
    congr 1
    have := List.range'_append_1 (s := 1) (m := i - 1) (n := n - i)
    rw [show 1 + (i - 1) = i by omega, show i - 1 + (n - i) = n - 1 by omega] at this
    unfold P
    rw [← this, List.map_append, List.prod_append, inv_mul_cancel_left]

end grp

/-- power sums of a pair -/
lemma pair_pow {A : Type*} [Ring A] {t a b : A} (hab : Commute a b) (h1 : Commute t (a + b)) (h2 : Commute t (a * b)) :
    ∀ k : ℕ, Commute t (a ^ k + b ^ k) ∧ Commute t (a ^ (k + 1) + b ^ (k + 1))
  | 0 => ⟨by simpa using (Commute.one_right t).add_right (Commute.one_right t), by simpa using h1⟩
  | k + 1 => by
      obtain ⟨i1, i2⟩ := pair_pow hab h1 h2 k
      refine ⟨i2, ?_⟩
      have hk : a * b ^ k = b ^ k * a := (hab.pow_right k).eq
      have hk1 : a * b ^ (k + 1) = a * b * b ^ k := by rw [pow_succ', mul_assoc]
      have hk2 : b * a ^ (k + 1) = a * b * a ^ k := by rw [pow_succ', ← mul_assoc, hab.eq]
      have e : a ^ (k + 1 + 1) + b ^ (k + 1 + 1) = (a + b) * (a ^ (k + 1) + b ^ (k + 1)) - a * b * (a ^ k + b ^ k) := by
        rw [add_mul, mul_add, mul_add, hk1, hk2, mul_add, pow_succ' a (k + 1), pow_succ' b (k + 1)]; abel
      rw [e]
      exact (h1.mul_right i2).sub_right (h2.mul_right i1)

section hecke
variable {n : ℕ} {R : Type} [CommRing R] {v : Rˣ}

lemma cls_mul (a b : BrFin n) : cls n R v (a * b) = cls n R v a * cls n R v b := by
  unfold cls; rw [map_mul, map_mul]

lemma cls_comm {a b : BrFin n} (h : Commute a b) : Commute (cls n R v a) (cls n R v b) := by
  rw [commute_iff_eq, ← cls_mul, ← cls_mul, h.eq]

lemma cls_quad {i : ℕ} (h1 : 1 ≤ i) (h2 : i < n) :
    (cls n R v (f n i) + algebraMap R _ (v : R)) * (cls n R v (f n i) - algebraMap R _ ((v⁻¹ : Rˣ) : R)) = 0 := by
  have := RingQuot.mkAlgHom_rel R (HeckeRel.quad (R := R) (v := v) i h1 h2)
  rw [map_mul, map_add, map_sub, map_zero, AlgHom.commutes, AlgHom.commutes] at this
  exact this

lemma cls_sq {i : ℕ} (h1 : 1 ≤ i) (h2 : i < n) :
    cls n R v (f n i) * cls n R v (f n i) = 1 + algebraMap R _ (((v⁻¹ : Rˣ) : R) - v) * cls n R v (f n i) := by
  have h := cls_quad (R := R) (v := v) h1 h2
  have e : algebraMap R (Hecke n R v) (v : R) * algebraMap R _ ((v⁻¹ : Rˣ) : R) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  have c1 := Algebra.commutes ((v⁻¹ : Rˣ) : R) (cls n R v (f n i))
  rw [add_mul, mul_sub, mul_sub, e, ← c1] at h
  rw [map_sub, sub_mul]
  rw [← sub_eq_zero, ← h]
  abel

lemma pair_sum {i : ℕ} (h1 : 1 ≤ i) (h2 : i < n) :
    Commute (cls n R v (f n i)) (cls n R v (jm n i) + cls n R v (jm n (i + 1))) := by
  have hs := cls_sq (R := R) (v := v) h1 h2
  have r : cls n R v (jm n i) = cls n R v (f n i) * cls n R v (jm n (i + 1)) * cls n R v (f n i) := by
    rw [← cls_mul, ← cls_mul, ← jm_rec h2]
  set t := cls n R v (f n i)
  set b := cls n R v (jm n (i + 1))
  set z := algebraMap R (Hecke n R v) (((v⁻¹ : Rˣ) : R) - v)
  have hz : ∀ x, z * x = x * z := fun x => Algebra.commutes _ x
  rw [commute_iff_eq, r]
  calc t * (t * b * t + b) = (t * t) * b * t + t * b := by noncomm_ring
    _ = b * t + z * (t * b * t) + t * b := by rw [hs]; noncomm_ring
    _ = t * b * (1 + z * t) + b * t := by
      rw [mul_add, mul_one, ← mul_assoc (t * b) z t, ← hz (t * b), ← mul_assoc z (t * b) t]; abel
    _ = (t * b * t + b) * t := by rw [← hs]; noncomm_ring

lemma sum_comm_f (k : ℕ) {i : ℕ} (h1 : 1 ≤ i) (h2 : i < n) :
    Commute (cls n R v (f n i)) (∑ l ∈ Finset.Icc 1 n, cls n R v (jm n l) ^ k) := by
  have hi : i ∈ Finset.Icc 1 n := by simp; omega
  have hi1 : i + 1 ∈ (Finset.Icc 1 n).erase i := by simp; omega
  rw [← Finset.add_sum_erase _ _ hi, ← Finset.add_sum_erase _ _ hi1, ← add_assoc]
  refine Commute.add_right ?_ (Commute.sum_right _ _ _ fun l hl => ?_)
  · refine (pair_pow (cls_comm (jm_comm h1 h2.le (by omega) (by omega))) (pair_sum h1 h2) ?_ k).1
    rw [← cls_mul]; exact cls_comm (f_comm_pair h1 h2)
  · simp only [Finset.mem_erase, Finset.mem_Icc] at hl
    exact (cls_comm (f_comm_jm (by omega) (by omega) h2 (by omega) (by omega))).pow_right k

lemma central {z : Hecke n R v} (h : ∀ i, 1 ≤ i → i < n → Commute (cls n R v (f n i)) z) :
    z ∈ Subring.center (Hecke n R v) := by
  have hone : cls n R v 1 = 1 := by unfold cls; rw [map_one, map_one]
  have hb : ∀ b : BrFin n, Commute (cls n R v b) z := by
    intro b
    have hg : b ∈ Subgroup.closure (Set.range fun i : ℕ => f n i) := by rw [closure_f]; trivial
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      by_cases hi : 1 ≤ i ∧ i < n
      · exact h i hi.1 hi.2
      · simp only [f_out hi, hone]; exact Commute.one_left _
    | one => rw [hone]; exact Commute.one_left _
    | mul a b _ _ ha hb => rw [cls_mul]; exact ha.mul_left hb
    | inv a _ ha =>
      let u : (Hecke n R v)ˣ := ⟨cls n R v a, cls n R v a⁻¹, by rw [← cls_mul, mul_inv_cancel, hone],
        by rw [← cls_mul, inv_mul_cancel, hone]⟩
      exact Commute.units_inv_left (u := u) ha
  rw [Subring.mem_center_iff]
  intro x
  obtain ⟨x, rfl⟩ := RingQuot.mkAlgHom_surjective R (HeckeRel n R v) x
  change Commute _ _
  induction x using MonoidAlgebra.induction_on with
  | of b => exact hb b
  | add a b ha hb => rw [map_add]; exact ha.add_left hb
  | smul r a ha => rw [map_smul]; exact ha.smul_left r

end hecke

end FlattenJM

theorem OMA.solution : type_of% @OMA.S_arxiv_1811_06188_c2.main := by
  intro n hn
  refine ⟨FlattenJM.flat_exists hn, ⟨fun i k h1 h2 h3 h4 => FlattenJM.jm_comm h1 h2 h3 h4, FlattenJM.prod_center⟩, ?_⟩
  intro R _ v k
  exact FlattenJM.central fun i h1 h2 => FlattenJM.sum_comm_f k h1 h2
