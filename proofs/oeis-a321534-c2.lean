import OMAStatements.S_oeis_a321534_c2
import Mathlib

/-!
Proof of oeis-a321534-c2. Source of the argument: Bennett Sessa (2026), Every optimal rook placement has eight
distinct images for n >= 4, https://github.com/sessab2/oeis-chess/blob/main/PROOF.md (cited in OEIS A321534).
The plan is his: an optimal placement that is fixed by a half-turn or by a reflection in a diagonal loses at most
three, respectively one, direction when the rows of two suitable rooks are exchanged, while counting the gains column
gap by column gap (with gaps q for which the totient of q is large) gives more than that; small and middle orders
follow from explicit placements that beat the upper bounds for symmetric ones. This file is an independent
formalization with its own tables and placements; every finite check is evaluated by the kernel.
-/

open OMA.S_oeis_a321534_c2

namespace Rk

abbrev P (n : ℕ) := Equiv.Perm (Fin n)

def dr {n : ℕ} (s : P n) (x y : Fin n) : ℕ × ℕ :=
  direction (Nat.dist (x : ℕ) (y : ℕ)) (Nat.dist (s x : ℕ) (s y : ℕ))

def Old {n : ℕ} (s : P n) (q : ℕ) : Finset ℕ :=
  (Finset.range (q + 1)).filter (fun a => (a, q) ∈ directions s)

theorem mem_dirs {n : ℕ} (s : P n) (d : ℕ × ℕ) :
    d ∈ directions s ↔ ∃ x y, x ≠ y ∧ dr s x y = d := by
  simp [directions, dr]

theorem direction_comm (x y : ℕ) : direction x y = direction y x := by
  simp [direction, min_comm, max_comm, Nat.gcd_comm]

theorem dr_comm {n : ℕ} (s : P n) (x y : Fin n) : dr s x y = dr s y x := by
  simp [dr, Nat.dist_comm]

theorem direction_coprime {a q : ℕ} (h : a ≤ q) (hc : Nat.gcd a q = 1) : direction a q = (a, q) := by
  simp [direction, hc, h]

theorem direction_spec {x y a q : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (h : direction x y = (a, q)) :
    1 ≤ a ∧ a ≤ q ∧ Nat.gcd a q = 1 ∧ ∃ g, 1 ≤ g ∧ min x y = g * a ∧ max x y = g * q := by
  have hg : 0 < Nat.gcd x y := Nat.gcd_pos_of_pos_left _ hx
  have h1 : min x y / Nat.gcd x y = a := congrArg Prod.fst h
  have h2 : max x y / Nat.gcd x y = q := congrArg Prod.snd h
  have d1 : Nat.gcd x y ∣ min x y := by
    rcases min_choice x y with h | h <;> rw [h]
    · exact Nat.gcd_dvd_left _ _
    · exact Nat.gcd_dvd_right _ _
  have d2 : Nat.gcd x y ∣ max x y := by
    rcases max_choice x y with h | h <;> rw [h]
    · exact Nat.gcd_dvd_left _ _
    · exact Nat.gcd_dvd_right _ _
  have e1 : min x y = Nat.gcd x y * a := by rw [← h1]; exact (Nat.mul_div_cancel' d1).symm
  have e2 : max x y = Nat.gcd x y * q := by rw [← h2]; exact (Nat.mul_div_cancel' d2).symm
  have hgg : Nat.gcd (min x y) (max x y) = Nat.gcd x y := by
    rcases le_total x y with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h, Nat.gcd_comm]
  refine ⟨?_, ?_, ?_, Nat.gcd x y, hg, e1, e2⟩
  · rcases Nat.eq_zero_or_pos a with h0 | h0
    · rw [h0] at e1
      have : 1 ≤ min x y := le_min hx hy
      omega
    · exact h0
  · have : min x y ≤ max x y := min_le_max
    rw [e1, e2] at this
    exact Nat.le_of_mul_le_mul_left this hg
  · rw [← h1, ← h2, Nat.gcd_div d1 d2, hgg, Nat.div_self hg]

theorem dist_pos' {n : ℕ} {x y : Fin n} (h : x ≠ y) : 1 ≤ Nat.dist (x : ℕ) (y : ℕ) := by
  have : (x : ℕ) ≠ y := fun e => h (Fin.ext e)
  simp only [Nat.dist]; omega

theorem dist_lt' {n : ℕ} (x y : Fin n) : Nat.dist (x : ℕ) (y : ℕ) < n := by
  have := x.2; have := y.2
  simp only [Nat.dist]; omega

theorem dr_spec {n : ℕ} (s : P n) {x y : Fin n} (h : x ≠ y) {a q : ℕ} (e : dr s x y = (a, q)) :
    1 ≤ a ∧ a ≤ q ∧ Nat.gcd a q = 1 ∧ ∃ g, 1 ≤ g ∧
      ((Nat.dist (x : ℕ) y = g * a ∧ Nat.dist (s x : ℕ) (s y) = g * q) ∨
       (Nat.dist (x : ℕ) y = g * q ∧ Nat.dist (s x : ℕ) (s y) = g * a)) := by
  obtain ⟨h1, h2, h3, g, hg, e1, e2⟩ :=
    direction_spec (dist_pos' h) (dist_pos' (fun e => h (s.injective e))) e
  refine ⟨h1, h2, h3, g, hg, ?_⟩
  rcases le_total (Nat.dist (x : ℕ) y) (Nat.dist (s x : ℕ) (s y)) with h | h
  · rw [min_eq_left h] at e1; rw [max_eq_right h] at e2; exact Or.inl ⟨e1, e2⟩
  · rw [min_eq_right h] at e1; rw [max_eq_left h] at e2; exact Or.inr ⟨e2, e1⟩

theorem mem_dirs_bounds {n : ℕ} (s : P n) {a q : ℕ} (h : (a, q) ∈ directions s) :
    1 ≤ a ∧ a ≤ q ∧ Nat.gcd a q = 1 ∧ q < n := by
  obtain ⟨x, y, hxy, e⟩ := (mem_dirs s _).1 h
  obtain ⟨h1, h2, h3, g, hg, e1⟩ := dr_spec s hxy e
  refine ⟨h1, h2, h3, ?_⟩
  have l1 := dist_lt' x y
  have l2 := dist_lt' (s x) (s y)
  have : q ≤ g * q := Nat.le_mul_of_pos_left q hg
  rcases e1 with ⟨_, e⟩ | ⟨e, _⟩ <;> omega

theorem mem_Old {n : ℕ} (s : P n) (a q : ℕ) : a ∈ Old s q ↔ (a, q) ∈ directions s := by
  simp only [Old, Finset.mem_filter, Finset.mem_range]
  exact ⟨fun h => h.2, fun h => ⟨by have := mem_dirs_bounds s h; omega, h⟩⟩

theorem card_eq {n : ℕ} (s : P n) :
    (directions s).card = ∑ q ∈ Finset.range n, (Old s q).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := Finset.range n)]
  · refine Finset.sum_congr rfl fun q _ => ?_
    refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
    · rintro ⟨a, b⟩ h
      simp only [Finset.mem_filter] at h
      obtain ⟨h1, h2⟩ := h
      subst h2
      exact (mem_Old s _ _).2 h1
    · rintro ⟨a, b⟩ h ⟨a', b'⟩ h' e
      simp only [Finset.mem_filter] at h h'
      ext
      · exact e
      · simp [h.2, h'.2]
    · intro a h
      exact ⟨(a, q), by simpa using (mem_Old s _ _).1 h, rfl⟩
  · rintro ⟨a, b⟩ h
    simpa using (mem_dirs_bounds s h).2.2.2

theorem old_zero {n : ℕ} (s : P n) : (Old s 0).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro a h
  have := mem_dirs_bounds s ((mem_Old s _ _).1 h)
  omega

theorem old_le_phi {n : ℕ} (s : P n) (q : ℕ) (hq : 1 ≤ q) : (Old s q).card ≤ Nat.totient q := by
  rcases Nat.lt_or_ge q 2 with h2 | h2
  · have : q = 1 := by omega
    subst this
    have : Old s 1 ⊆ {1} := by
      intro a h
      have := mem_dirs_bounds s ((mem_Old s _ _).1 h)
      simp; omega
    simpa using Finset.card_le_card this
  · rw [Nat.totient_eq_card_coprime]
    refine Finset.card_le_card fun a h => ?_
    have := mem_dirs_bounds s ((mem_Old s _ _).1 h)
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, by rw [Nat.coprime_comm]; exact this.2.2.1⟩
    rcases Nat.lt_or_ge a q with h | h
    · exact h
    · have e : a = q := by omega
      have := this.2.2.1
      rw [e, Nat.gcd_self] at this; omega

/-- with both gaps of the pair below `2 q` the larger one is exactly `q` -/
theorem pair_of_big {n : ℕ} (s : P n) {x y : Fin n} (h : x ≠ y) {a q : ℕ} (e : dr s x y = (a, q))
    (h1 : Nat.dist (x : ℕ) y < 2 * q) (h2 : Nat.dist (s x : ℕ) (s y) < 2 * q) :
    (Nat.dist (x : ℕ) y = q ∧ Nat.dist (s x : ℕ) (s y) = a) ∨
    (Nat.dist (x : ℕ) y = a ∧ Nat.dist (s x : ℕ) (s y) = q) := by
  obtain ⟨k1, k2, k3, g, hg, e1⟩ := dr_spec s h e
  have : g = 1 := by
    by_contra hne
    have h2g : 2 ≤ g := by omega
    have : 2 * q ≤ g * q := Nat.mul_le_mul_right _ h2g
    rcases e1 with ⟨_, e⟩ | ⟨e, _⟩ <;> omega
  subst this
  rcases e1 with ⟨e, e'⟩ | ⟨e, e'⟩
  · right; constructor <;> omega
  · left; constructor <;> omega

def Invo {n : ℕ} (s : P n) : Prop := ∀ x, s (s x) = x
def Half {n : ℕ} (s : P n) : Prop := ∀ x, s (Fin.rev x) = Fin.rev (s x)

/-- gap of row values in columns `x`, `x+q` -/
def cg {n : ℕ} (s : P n) (q x : ℕ) : ℕ :=
  if h : x + q < n then Nat.dist (s ⟨x, by omega⟩ : ℕ) (s ⟨x + q, h⟩ : ℕ) else 0

theorem cg_of {n : ℕ} (s : P n) {x y : Fin n} {q : ℕ} (h : Nat.dist (x : ℕ) y = q) :
    cg s q (min (x : ℕ) y) = Nat.dist (s x : ℕ) (s y) ∧ min (x : ℕ) y + q < n := by
  have hx := x.2
  have hy := y.2
  rcases le_total (x : ℕ) y with hxy | hxy
  · have e : (x : ℕ) + q = y := by simp only [Nat.dist] at h; omega
    rw [min_eq_left hxy]
    refine ⟨?_, by omega⟩
    have : (⟨(x : ℕ) + q, by omega⟩ : Fin n) = y := Fin.ext e
    simp only [cg, show (x : ℕ) + q < n by omega, dif_pos, this]
  · have e : (y : ℕ) + q = x := by simp only [Nat.dist] at h; omega
    rw [min_eq_right hxy]
    refine ⟨?_, by omega⟩
    have : (⟨(y : ℕ) + q, by omega⟩ : Fin n) = x := Fin.ext e
    simp only [cg, show (y : ℕ) + q < n by omega, dif_pos, this]
    exact Nat.dist_comm _ _

theorem old_inv {n : ℕ} (s : P n) (hs : Invo s) (q : ℕ) (hq : n ≤ 2 * q) : (Old s q).card ≤ n - q := by
  have : Old s q ⊆ (Finset.range (n - q)).image (cg s q) := by
    intro a ha
    obtain ⟨x, y, hxy, e⟩ := (mem_dirs s _).1 ((mem_Old s _ _).1 ha)
    have l1 := dist_lt' x y
    have l2 := dist_lt' (s x) (s y)
    rw [Finset.mem_image]
    rcases pair_of_big s hxy e (by omega) (by omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨c1, c2⟩ := cg_of s h1
      have hm : min (x : ℕ) y < n - q := by omega
      exact ⟨_, Finset.mem_range.2 hm, by rw [c1, h2]⟩
    · obtain ⟨c1, c2⟩ := cg_of s h2
      have hm : min (s x : ℕ) (s y) < n - q := by omega
      exact ⟨_, Finset.mem_range.2 hm, by rw [c1, hs, hs, h1]⟩
  exact (Finset.card_le_card this).trans (Finset.card_image_le.trans (by simp))

theorem half_symm {n : ℕ} {s : P n} (hs : Half s) : Half (s⁻¹ : P n) := by
  intro x
  apply s.injective
  rw [hs]; simp

theorem cg_half {n : ℕ} (s : P n) (hs : Half s) (q x : ℕ) (h : x + q < n) :
    cg s q (n - 1 - q - x) = cg s q x := by
  have e1 : (⟨n - 1 - q - x, by omega⟩ : Fin n) = Fin.rev ⟨x + q, h⟩ := by
    ext; simp [Fin.rev]; omega
  have e2 : (⟨n - 1 - q - x + q, by omega⟩ : Fin n) = Fin.rev ⟨x, by omega⟩ := by
    ext; simp [Fin.rev]; omega
  have h' : n - 1 - q - x + q < n := by omega
  rw [cg, dif_pos h', cg, dif_pos h, e1, e2, hs, hs]
  have a := (s ⟨x, by omega⟩).2
  have b := (s ⟨x + q, h⟩).2
  simp only [Nat.dist, Fin.val_rev]
  omega

theorem cg_half_image {n : ℕ} (s : P n) (hs : Half s) (q x : ℕ) (h : x + q < n) :
    cg s q x ∈ (Finset.range ((n - q + 1) / 2)).image (cg s q) := by
  rw [Finset.mem_image]
  rcases Nat.lt_or_ge x ((n - q + 1) / 2) with h1 | h1
  · exact ⟨x, Finset.mem_range.2 h1, rfl⟩
  · exact ⟨n - 1 - q - x, Finset.mem_range.2 (by omega), cg_half s hs q x h⟩

theorem old_half {n : ℕ} (s : P n) (hs : Half s) (q : ℕ) (hq : n ≤ 2 * q) :
    (Old s q).card ≤ 2 * ((n - q + 1) / 2) := by
  have : Old s q ⊆ (Finset.range ((n - q + 1) / 2)).image (cg s q) ∪
      (Finset.range ((n - q + 1) / 2)).image (cg (s⁻¹ : P n) q) := by
    intro a ha
    obtain ⟨x, y, hxy, e⟩ := (mem_dirs s _).1 ((mem_Old s _ _).1 ha)
    have l1 := dist_lt' x y
    have l2 := dist_lt' (s x) (s y)
    rw [Finset.mem_union]
    rcases pair_of_big s hxy e (by omega) (by omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨c1, c2⟩ := cg_of s h1
      left
      rw [← h2, ← c1]
      exact cg_half_image s hs q _ c2
    · obtain ⟨c1, c2⟩ := cg_of (s⁻¹ : P n) h2
      right
      have : a = cg (s⁻¹ : P n) q (min (s x : ℕ) (s y)) := by rw [c1]; simp [h1]
      rw [this]
      exact cg_half_image _ (half_symm hs) q _ c2
  refine (Finset.card_le_card this).trans ((Finset.card_union_le _ _).trans ?_)
  have h1 := Finset.card_image_le (s := Finset.range ((n - q + 1) / 2)) (f := cg s q)
  have h2 := Finset.card_image_le (s := Finset.range ((n - q + 1) / 2)) (f := cg (s⁻¹ : P n) q)
  simp only [Finset.card_range] at h1 h2
  omega

theorem invo_card {n : ℕ} (s : P n) (hs : Invo s) :
    (directions s).card ≤ ∑ q ∈ Finset.range n, min (Nat.totient q) (n - q) := by
  rw [card_eq]
  refine Finset.sum_le_sum fun q hq => ?_
  rw [Finset.mem_range] at hq
  rcases Nat.eq_zero_or_pos q with h0 | h0
  · subst h0; rw [old_zero]; exact Nat.zero_le _
  · refine le_min (old_le_phi s q h0) ?_
    rcases Nat.lt_or_ge (2 * q) n with h | h
    · have := old_le_phi s q h0
      have := Nat.totient_le q
      omega
    · exact old_inv s hs q h

theorem half_card {n : ℕ} (s : P n) (hs : Half s) :
    (directions s).card ≤ ∑ q ∈ Finset.range n, min (Nat.totient q) (2 * ((n - q + 1) / 2)) := by
  rw [card_eq]
  refine Finset.sum_le_sum fun q hq => ?_
  rw [Finset.mem_range] at hq
  rcases Nat.eq_zero_or_pos q with h0 | h0
  · subst h0; rw [old_zero]; exact Nat.zero_le _
  · refine le_min (old_le_phi s q h0) ?_
    rcases Nat.lt_or_ge (2 * q) n with h | h
    · have := old_le_phi s q h0
      have := Nat.totient_le q
      omega
    · exact old_half s hs q h

/-- placement after exchanging the rows of the rooks in columns `u`, `v` -/
def sw {n : ℕ} (s : P n) (u v : Fin n) : P n := s * Equiv.swap u v

theorem sw_u {n : ℕ} (s : P n) (u v : Fin n) : sw s u v u = s v := by simp [sw]
theorem sw_v {n : ℕ} (s : P n) (u v : Fin n) : sw s u v v = s u := by simp [sw]
theorem sw_ne {n : ℕ} (s : P n) {u v w : Fin n} (h1 : w ≠ u) (h2 : w ≠ v) : sw s u v w = s w := by
  simp [sw, Equiv.swap_apply_of_ne_of_ne h1 h2]

theorem mem_of_dr {n : ℕ} (s : P n) {x y : Fin n} (h : x ≠ y) : dr s x y ∈ directions s :=
  (mem_dirs s _).2 ⟨x, y, h, rfl⟩

theorem keep {n : ℕ} (s : P n) {u v x y : Fin n} (hxy : x ≠ y) (h1 : x ≠ u) (h2 : x ≠ v)
    (h3 : y ≠ u) (h4 : y ≠ v) : dr s x y ∈ directions (sw s u v) := by
  have : dr s x y = dr (sw s u v) x y := by simp [dr, sw_ne s h1 h2, sw_ne s h3 h4]
  rw [this]; exact mem_of_dr _ hxy

theorem loss {n : ℕ} (s : P n) (g : Fin n → Fin n) (hg : ∀ x, g (g x) = x)
    (hd : ∀ x y, dr s (g x) (g y) = dr s x y) {u v : Fin n} (huv : u ≠ v) (h1 : g u ≠ u)
    (h2 : g u ≠ v) (h3 : g v ≠ v) :
    directions s \ directions (sw s u v) ⊆ {dr s u (g u), dr s v (g v), dr s u (g v)} := by
  have h4 : g v ≠ u := fun e => h2 (by rw [← e, hg])
  have ginj : ∀ x y, g x = g y → x = y := fun x y e => by rw [← hg x, e, hg]
  have key : ∀ x y, x ≠ y → (x = u ∨ x = v) → dr s x y ∈ directions (sw s u v) ∨
      dr s x y ∈ ({dr s u (g u), dr s v (g v), dr s u (g v)} : Finset (ℕ × ℕ)) := by
    intro x y hxy hx
    by_cases hy : y = u ∨ y = v
    · left
      have : dr s x y = dr (sw s u v) x y := by
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact absurd rfl hxy
        · simp [dr, sw_u, sw_v, Nat.dist_comm]
        · simp [dr, sw_u, sw_v, Nat.dist_comm]
        · exact absurd rfl hxy
      rw [this]; exact mem_of_dr _ hxy
    · push Not at hy
      have gx : g x ≠ u ∧ g x ≠ v := by rcases hx with rfl | rfl <;> exact ⟨by assumption, by assumption⟩
      by_cases gy : g y = u ∨ g y = v
      · right
        have : y = g u ∨ y = g v := by
          rcases gy with e | e
          · left; rw [← e, hg]
          · right; rw [← e, hg]
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hx with rfl | rfl <;> rcases this with rfl | rfl
        · simp
        · simp
        · right; right; rw [← hd, hg, dr_comm]
        · simp
      · push Not at gy
        left
        rw [← hd]
        exact keep s (fun e => hxy (ginj _ _ e)) gx.1 gx.2 gy.1 gy.2
  intro d hdm
  rw [Finset.mem_sdiff] at hdm
  obtain ⟨hd1, hd2⟩ := hdm
  obtain ⟨x, y, hxy, rfl⟩ := (mem_dirs s d).1 hd1
  by_cases hx : x = u ∨ x = v
  · exact (key x y hxy hx).resolve_left hd2
  · by_cases hy : y = u ∨ y = v
    · rw [dr_comm s x y] at hd2 ⊢
      exact (key y x (Ne.symm hxy) hy).resolve_left hd2
    · push Not at hx hy
      exact absurd (keep s hxy hx.1 hx.2 hy.1 hy.2) hd2

def Opt {n : ℕ} (s : P n) : Prop := ∀ t : P n, (directions t).card ≤ (directions s).card

theorem gain_le {n : ℕ} (s t : P n) (hs : Opt s) (c : ℕ) (h : (directions s \ directions t).card ≤ c) :
    (directions t \ directions s).card ≤ c := by
  have h1 := hs t
  have h2 := Finset.card_sdiff_add_card_inter (directions s) (directions t)
  have h3 := Finset.card_sdiff_add_card_inter (directions t) (directions s)
  rw [Finset.inter_comm] at h3
  omega

/-- rows `y` that give a new direction with gap `q` from column `u` -/
def Good {n : ℕ} (s : P n) (u : Fin n) (q y : ℕ) : Prop :=
  ∃ h : (u : ℕ) + q < n, Nat.dist (s ⟨(u : ℕ) + q, h⟩ : ℕ) y < q ∧
    Nat.gcd (Nat.dist (s ⟨(u : ℕ) + q, h⟩ : ℕ) y) q = 1 ∧
    (Nat.dist (s ⟨(u : ℕ) + q, h⟩ : ℕ) y, q) ∉ directions s

noncomputable instance goodDec {n : ℕ} (s : P n) (u : Fin n) (q y : ℕ) : Decidable (Good s u q y) :=
  Classical.propDecidable _

theorem good_gain {n : ℕ} (s : P n) {u v : Fin n} {q : ℕ} (hq : 2 ≤ q)
    (h : Good s u q (s v : ℕ)) :
    ∃ a, (a, q) ∈ directions (sw s u v) \ directions s := by
  obtain ⟨hlt, h1, h2, h3⟩ := h
  refine ⟨_, Finset.mem_sdiff.2 ⟨?_, h3⟩⟩
  set w : Fin n := ⟨(u : ℕ) + q, hlt⟩ with hw
  have hwu : w ≠ u := fun e => by have := congrArg Fin.val e; simp [hw] at this; omega
  have hwv : w ≠ v := fun e => by
    rw [e] at h2; rw [Nat.dist_self, Nat.gcd_zero_left] at h2; omega
  refine (mem_dirs _ _).2 ⟨w, u, hwu, ?_⟩
  rw [dr, sw_u, sw_ne s hwu hwv, direction_comm]
  have : Nat.dist (w : ℕ) u = q := by simp [hw, Nat.dist]
  rw [this]
  exact direction_coprime h1.le h2

theorem gain_sum {n : ℕ} (s : P n) (hs : Opt s) (c : ℕ) (u : Fin n) (E : Finset (Fin n))
    (hE : ∀ v ∈ E, (directions s \ directions (sw s u v)).card ≤ c) (Q : Finset ℕ)
    (hQ : ∀ q ∈ Q, 2 ≤ q) :
    ∑ q ∈ Q, (E.filter (fun v => Good s u q (s v : ℕ))).card ≤ c * E.card := by
  have h1 : ∀ v ∈ E, (Q.filter (fun q => Good s u q (s v : ℕ))).card ≤ c := by
    intro v hv
    refine le_trans ?_ (gain_le s _ hs c (hE v hv))
    have : Q.filter (fun q => Good s u q (s v : ℕ)) ⊆
        (directions (sw s u v) \ directions s).image Prod.snd := by
      intro q hq
      rw [Finset.mem_filter] at hq
      obtain ⟨a, ha⟩ := good_gain s (hQ q hq.1) hq.2
      exact Finset.mem_image.2 ⟨_, ha, rfl⟩
    exact (Finset.card_le_card this).trans Finset.card_image_le
  have h2 : ∑ q ∈ Q, (E.filter (fun v => Good s u q (s v : ℕ))).card =
      ∑ v ∈ E, (Q.filter (fun q => Good s u q (s v : ℕ))).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  rw [h2, mul_comm]
  exact (Finset.sum_le_card_nsmul _ _ _ h1).trans (by simp)

/-- at least `φ q` rows in `[l, n)` at distance less than `q` and prime to `q` -/
theorem rows_phi (n l q t : ℕ) (h1 : l ≤ t) (h2 : t < n) (h3 : l + q ≤ n) (hq : 1 ≤ q) :
    Nat.totient q ≤ ((Finset.Ico l n).filter
      (fun y => Nat.dist t y < q ∧ Nat.gcd (Nat.dist t y) q = 1)).card := by
  obtain ⟨c, hc1, hc2, hc3, hc4⟩ : ∃ c, l ≤ c ∧ c + q ≤ n ∧ c ≤ t ∧ t < c + q := by
    rcases Nat.lt_or_ge (t + q) n with h | h
    · exact ⟨t, h1, h.le, le_rfl, by omega⟩
    · exact ⟨n - q, by omega, by omega, by omega, by omega⟩
  rw [← Nat.filter_coprime_Ico_eq_totient q (c + (q - 1) * t)]
  refine Finset.card_le_card_of_injOn (fun z => z - (q - 1) * t) ?_ ?_
  · intro z hz
    simp only [Finset.coe_filter, Finset.mem_Ico, Set.mem_ofPred_eq] at hz ⊢
    obtain ⟨⟨z1, z2⟩, z3⟩ := hz
    obtain ⟨y, rfl⟩ : ∃ y, z = y + (q - 1) * t := ⟨z - (q - 1) * t, by omega⟩
    rw [Nat.add_sub_cancel]
    refine ⟨by omega, by simp only [Nat.dist]; omega, ?_⟩
    obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at z3
    rcases le_total t y with h | h
    · obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le h
      have e1 : Nat.dist t (t + e) = e := by simp [Nat.dist]
      rw [e1]
      have e2 : t + e + p * t = e + (p + 1) * t := by ring
      rw [e2, Nat.coprime_add_mul_left_right] at z3
      exact Nat.Coprime.symm z3
    · obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le h
      have e1 : Nat.dist (y + e) y = e := by simp [Nat.dist]
      rw [e1]
      have d1 := Nat.gcd_dvd_left e (p + 1)
      have d2 := Nat.gcd_dvd_right e (p + 1)
      have d3 : Nat.gcd e (p + 1) ∣ (y + p * (y + e)) + e := by
        have : y + p * (y + e) + e = (p + 1) * (y + e) := by ring
        rw [this]; exact Dvd.dvd.mul_right d2 _
      have d4 := (Nat.dvd_add_left d1).1 d3
      have d5 := Nat.dvd_gcd d2 d4
      rw [Nat.Coprime] at z3
      rw [z3] at d5
      exact Nat.dvd_one.1 d5
  · intro a ha b hb e
    simp only [Finset.coe_filter, Finset.mem_Ico, Set.mem_ofPred_eq] at ha hb
    have := ha.1.1
    have := hb.1.1
    dsimp only at e
    omega

theorem good_count {n : ℕ} (s : P n) (u : Fin n) (l q : ℕ) (E : Finset (Fin n)) (X : Finset ℕ)
    (hu : (u : ℕ) + q < n) (hl : l + q ≤ n) (hq : 2 ≤ q) (hls : l ≤ (s ⟨(u : ℕ) + q, hu⟩ : ℕ))
    (hX : ∀ v : Fin n, l ≤ (s v : ℕ) → v ∈ E ∨ v = u ∨ (s v : ℕ) ∈ X) :
    Nat.totient q - (X.card + 2 * (Old s q).card) ≤
      (E.filter (fun v => Good s u q (s v : ℕ))).card := by
  set t : ℕ := (s ⟨(u : ℕ) + q, hu⟩ : ℕ) with ht
  have h1 := rows_phi n l q t hls (s _).2 hl (by omega)
  have h2 : (Finset.Ico l n).filter (fun y => Nat.dist t y < q ∧ Nat.gcd (Nat.dist t y) q = 1) ⊆
      ((E.filter (fun v => Good s u q (s v : ℕ))).image (fun v => (s v : ℕ))) ∪
        (X ∪ ((Old s q).image (fun a => t + a) ∪ (Old s q).image (fun a => t - a))) := by
    intro y hy
    simp only [Finset.mem_filter, Finset.mem_Ico] at hy
    obtain ⟨⟨y1, y2⟩, y3, y4⟩ := hy
    have hold : (Nat.dist t y, q) ∈ directions s →
        y ∈ ((Old s q).image (fun a => t + a) ∪ (Old s q).image (fun a => t - a)) := by
      intro h
      rw [← mem_Old] at h
      rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
      rcases le_total t y with h' | h'
      · left; exact ⟨_, h, by simp only [Nat.dist]; omega⟩
      · right; exact ⟨_, h, by simp only [Nat.dist]; omega⟩
    by_cases hD : (Nat.dist t y, q) ∈ directions s
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (hold hD))
    · have ev : (s (s.symm ⟨y, y2⟩) : ℕ) = y := by simp
      rcases hX (s.symm ⟨y, y2⟩) (by rw [ev]; exact y1) with h | h | h
      · refine Finset.mem_union_left _ (Finset.mem_image.2 ⟨s.symm ⟨y, y2⟩, ?_, ev⟩)
        rw [Finset.mem_filter, ev]
        exact ⟨h, hu, y3, y4, hD⟩
      · exfalso
        apply hD
        rw [h] at ev
        have hne : (⟨(u : ℕ) + q, hu⟩ : Fin n) ≠ u := fun e => by
          have := congrArg Fin.val e; simp at this; omega
        refine (mem_dirs s _).2 ⟨_, u, hne, ?_⟩
        rw [dr, direction_comm, ev]
        have : Nat.dist (((⟨(u : ℕ) + q, hu⟩ : Fin n) : ℕ)) (u : ℕ) = q := by simp [Nat.dist]
        rw [this]
        exact direction_coprime y3.le y4
      · rw [ev] at h
        exact Finset.mem_union_right _ (Finset.mem_union_left _ h)
  have h3 := Finset.card_le_card h2
  have h4 := Finset.card_union_le ((E.filter (fun v => Good s u q (s v : ℕ))).image (fun v => (s v : ℕ)))
        (X ∪ ((Old s q).image (fun a => t + a) ∪ (Old s q).image (fun a => t - a)))
  have h5 := Finset.card_union_le X ((Old s q).image (fun a => t + a) ∪ (Old s q).image (fun a => t - a))
  have h6 := Finset.card_union_le ((Old s q).image (fun a => t + a)) ((Old s q).image (fun a => t - a))
  have h7 := Finset.card_image_le (s := Old s q) (f := fun a => t + a)
  have h8 := Finset.card_image_le (s := Old s q) (f := fun a => t - a)
  have h9 := Finset.card_image_le (s := E.filter (fun v => Good s u q (s v : ℕ))) (f := fun v => (s v : ℕ))
  omega

def J {n : ℕ} (s : P n) : Finset (Fin n) := Finset.univ.filter (fun x => s x ≠ x)

theorem mem_J {n : ℕ} (s : P n) (x : Fin n) : x ∈ J s ↔ s x ≠ x := by simp [J]

theorem J_s {n : ℕ} {s : P n} {x : Fin n} (h : x ∈ J s) : s x ∈ J s := by
  rw [mem_J] at *; exact fun e => h (s.injective e)

theorem dr_inv {n : ℕ} {s : P n} (hs : Invo s) (x y : Fin n) : dr s (s x) (s y) = dr s x y := by
  simp only [dr, hs x, hs y]; exact direction_comm _ _

theorem direction_self {x : ℕ} (h : 1 ≤ x) : direction x x = (1, 1) := by
  simp [direction, Nat.div_self h]

theorem dr_fix {n : ℕ} {s : P n} {x y : Fin n} (h : x ≠ y) (hx : s x = x) (hy : s y = y) :
    dr s x y = (1, 1) := by
  simp only [dr, hx, hy]; exact direction_self (dist_pos' h)

theorem dr_img {n : ℕ} {s : P n} (hs : Invo s) {x : Fin n} (h : s x ≠ x) : dr s x (s x) = (1, 1) := by
  simp only [dr, hs x, Nat.dist_comm (s x : ℕ) x]; exact direction_self (dist_pos' h.symm)

theorem score_bound {n : ℕ} (hn : 2 ≤ n) (s : P n) (hs : Invo s) :
    4 * (directions s).card ≤ 4 + (J s).card * (2 * n - (J s).card - 2) := by
  set T : Finset (Fin n × Fin n) :=
    Finset.univ.filter (fun p => p.1 ≠ p.2 ∧ (p.1 ∈ J s ∨ p.2 ∈ J s) ∧ p.2 ≠ s p.1) with hT
  have h1 : ∀ d ∈ (directions s).erase (1, 1), 4 ≤ (T.filter (fun p => dr s p.1 p.2 = d)).card := by
    intro d hd
    rw [Finset.mem_erase] at hd
    obtain ⟨hd1, hd2⟩ := hd
    obtain ⟨x, y, hxy, rfl⟩ := (mem_dirs s d).1 hd2
    have a1 : y ≠ s x := by
      rintro rfl
      exact hd1 (dr_img hs (Ne.symm hxy))
    have a2 : ¬ (s x = x ∧ s y = y) := fun h => hd1 (dr_fix hxy h.1 h.2)
    have a3 : x ≠ s y := fun e => a1 (by rw [e, hs])
    have a4 : s x ≠ s y := fun e => hxy (s.injective e)
    have hJ : s x ≠ x ∨ s y ≠ y := by tauto
    have sub : ({(x, y), (y, x), (s x, s y), (s y, s x)} : Finset (Fin n × Fin n)) ⊆
        T.filter (fun p => dr s p.1 p.2 = dr s x y) := by
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and, mem_J]
      rcases hp with rfl | rfl | rfl | rfl
      · exact ⟨⟨hxy, hJ, a1⟩, rfl⟩
      · exact ⟨⟨hxy.symm, hJ.symm, a3⟩, dr_comm _ _ _⟩
      · refine ⟨⟨a4, ?_, ?_⟩, dr_inv hs _ _⟩
        · simp only [hs x, hs y]; exact hJ.imp Ne.symm Ne.symm
        · simp only [hs x]; exact Ne.symm a3
      · refine ⟨⟨a4.symm, ?_, ?_⟩, by rw [dr_comm]; exact dr_inv hs _ _⟩
        · simp only [hs x, hs y]; exact (hJ.imp Ne.symm Ne.symm).symm
        · simp only [hs y]; exact Ne.symm a1
    have c4 : ({(x, y), (y, x), (s x, s y), (s y, s x)} : Finset (Fin n × Fin n)).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_singleton]
      · simp only [Finset.mem_singleton, Prod.mk.injEq]; exact fun h => a4 h.1
      · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        rintro (h | h)
        · exact a1 h.1
        · exact a2 ⟨h.2.symm, h.1.symm⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        rintro (h | h | h)
        · exact hxy h.1
        · exact a2 ⟨h.1.symm, h.2.symm⟩
        · exact a3 h.1
    rw [← c4]
    exact Finset.card_le_card sub
  have h2 : ((directions s).erase (1, 1)).card * 4 ≤ T.card := by
    calc _ = ∑ _d ∈ (directions s).erase (1, 1), 4 := by simp
      _ ≤ ∑ d ∈ (directions s).erase (1, 1), (T.filter (fun p => dr s p.1 p.2 = d)).card :=
        Finset.sum_le_sum h1
      _ = (T.filter (fun p => dr s p.1 p.2 ∈ (directions s).erase (1, 1))).card :=
        Finset.sum_card_fiberwise_eq_card_filter _ _ _
      _ ≤ T.card := Finset.card_filter_le _ _
  have h3 : T ⊆ ((J s).biUnion (fun x => ((Finset.univ : Finset (Fin n)) \ {x, s x}).image (fun y => (x, y)))) ∪
      ((J s)ᶜ ×ˢ J s) := by
    rintro ⟨x, y⟩ hp
    simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    obtain ⟨p1, p2, p3⟩ := hp
    rw [Finset.mem_union]
    by_cases hx : x ∈ J s
    · left
      rw [Finset.mem_biUnion]
      refine ⟨x, hx, Finset.mem_image.2 ⟨y, ?_, rfl⟩⟩
      simp [Ne.symm p1, p3]
    · right
      rw [Finset.mem_product]
      exact ⟨by simpa using hx, p2.resolve_left hx⟩
  have h4 : ((J s).biUnion (fun x => ((Finset.univ : Finset (Fin n)) \ {x, s x}).image (fun y => (x, y)))).card
      ≤ (J s).card * (n - 2) := by
    refine Finset.card_biUnion_le_card_mul _ _ _ fun x hx => ?_
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_pair (Ne.symm ((mem_J s x).1 hx))]
    simp
  have h5 := (Finset.card_le_card h3).trans (Finset.card_union_le _ _)
  rw [Finset.card_product, Finset.card_compl, Fintype.card_fin] at h5
  have h6 : (J s).card ≤ n := by simpa using Finset.card_le_univ (J s)
  have h7 := Finset.pred_card_le_card_erase (s := directions s) (a := (1, 1))
  set r := (J s).card
  have h8 : r * (n - 2) + (n - r) * r = r * (2 * n - r - 2) := by
    rw [mul_comm (n - r) r, ← mul_add]; congr 1; omega
  omega

theorem half_ineq {n : ℕ} (hn : 3 ≤ n) (s : P n) (ho : Opt s) (hs : Half s) (Q : Finset ℕ)
    (hQ : ∀ q ∈ Q, n ≤ 2 * q ∧ q < n) :
    ∑ q ∈ Q, (Nat.totient q - (2 + 2 * (2 * ((n - q + 1) / 2)))) ≤ 3 * (n - 2) := by
  set u : Fin n := ⟨0, by omega⟩ with hu
  have hru : (Fin.rev u : ℕ) = n - 1 := by simp [hu, Fin.rev]
  have huv : Fin.rev u ≠ u := fun e => by
    have := congrArg Fin.val e; rw [hru] at this; simp [hu] at this; omega
  set E : Finset (Fin n) := Finset.univ.filter (fun v => v ≠ u ∧ v ≠ Fin.rev u ∧ Fin.rev v ≠ v) with hE
  set C : Finset (Fin n) := Finset.univ.filter (fun v => Fin.rev v = v) with hC
  have hC1 : C.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    simp only [hC, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    have h1 := congrArg Fin.val ha
    have h2 := congrArg Fin.val hb
    rw [Fin.val_rev] at h1 h2
    ext; omega
  set X : Finset ℕ := {(s (Fin.rev u) : ℕ)} ∪ C.image (fun v => (s v : ℕ)) with hX
  have hX2 : X.card ≤ 2 := by
    have h1 := Finset.card_union_le {(s (Fin.rev u) : ℕ)} (C.image (fun v => (s v : ℕ)))
    have h2 := Finset.card_image_le (s := C) (f := fun v => (s v : ℕ))
    rw [Finset.card_singleton] at h1
    rw [hX]; omega
  have hEc : E.card ≤ n - 2 := by
    have : E ⊆ Finset.univ \ {u, Fin.rev u} := by
      intro v hv
      simp only [hE, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      simp [hv.1, hv.2.1]
    refine (Finset.card_le_card this).trans ?_
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_pair huv.symm]
    simp
  have hdr : ∀ x y, dr s (Fin.rev x) (Fin.rev y) = dr s x y := by
    intro x y
    have a1 := x.2; have a2 := y.2; have a3 := (s x).2; have a4 := (s y).2
    simp only [dr, hs x, hs y, Fin.val_rev]
    congr 1 <;> simp only [Nat.dist] <;> omega
  have key := gain_sum s ho 3 u E (fun v hv => by
    simp only [hE, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    have := loss s Fin.rev Fin.rev_rev hdr (Ne.symm hv.1) huv (Ne.symm hv.2.1) hv.2.2
    exact (Finset.card_le_card this).trans Finset.card_le_three) Q
    (fun q hq => by have := hQ q hq; omega)
  refine le_trans (Finset.sum_le_sum fun q hq => ?_) (key.trans (Nat.mul_le_mul_left 3 hEc))
  have hq' := hQ q hq
  have hlt : (u : ℕ) + q < n := by simp [hu]; omega
  have g := good_count s u 0 q E X hlt (by omega) (by omega) (Nat.zero_le _) (fun v _ => by
    by_cases h1 : v = u
    · exact Or.inr (Or.inl h1)
    · by_cases h2 : v = Fin.rev u
      · right; right; rw [h2, hX]; simp
      · by_cases h3 : Fin.rev v = v
        · right; right; rw [hX]
          refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨v, ?_, rfl⟩)
          simp [hC, h3]
        · left; simp [hE, h1, h2, h3])
  have o := old_half s hs q hq'.1
  omega

theorem old_J {n : ℕ} (s : P n) (hs : Invo s) (l B q : ℕ) (hB : l + B + 1 = n)
    (hJ : ∀ x ∈ J s, l ≤ (x : ℕ) ∧ (x : ℕ) ≤ B) (hq : B < 2 * q) (hq2 : 2 ≤ q) (hqB : q ≤ B) :
    (Old s q).card ≤ 2 * (B - q + 1) := by
  have h0 : Old s q ⊆ (Finset.Ico l (l + (B - q + 1))).image (cg s q) ∪
      (Finset.range (B - q + 1)).image (cg s q) := by
    have aux : ∀ x y : Fin n, (x ∈ J s ∨ y ∈ J s) → Nat.dist (x : ℕ) y = q →
        Nat.dist (s x : ℕ) (s y) ∈ (Finset.Ico l (l + (B - q + 1))).image (cg s q) ∪
          (Finset.range (B - q + 1)).image (cg s q) := by
      intro x y hxy hd
      obtain ⟨c1, c2⟩ := cg_of s hd
      rw [← c1, Finset.mem_union]
      have hx := x.2; have hy := y.2
      have : (l ≤ min (x : ℕ) y ∧ min (x : ℕ) y < l + (B - q + 1)) ∨ min (x : ℕ) y < B - q + 1 := by
        simp only [Nat.dist] at hd
        rcases hxy with h | h <;> have := hJ _ h <;> omega
      rcases this with h | h
      · left; exact Finset.mem_image_of_mem _ (Finset.mem_Ico.2 h)
      · right; exact Finset.mem_image_of_mem _ (Finset.mem_range.2 h)
    intro a ha
    obtain ⟨x, y, hxy, e⟩ := (mem_dirs s _).1 ((mem_Old s _ _).1 ha)
    have hmv : x ∈ J s ∨ y ∈ J s := by
      by_contra h
      push Not at h
      simp only [mem_J, not_not] at h
      rw [dr_fix hxy h.1 h.2] at e
      have := congrArg Prod.snd e
      simp at this; omega
    have hmv' : s x ∈ J s ∨ s y ∈ J s := hmv.imp J_s J_s
    have hx := x.2; have hy := y.2; have hx' := (s x).2; have hy' := (s y).2
    have b1 : Nat.dist (x : ℕ) y ≤ B := by
      simp only [Nat.dist]; rcases hmv with h | h <;> have := hJ _ h <;> omega
    have b2 : Nat.dist (s x : ℕ) (s y) ≤ B := by
      simp only [Nat.dist]; rcases hmv' with h | h <;> have := hJ _ h <;> omega
    rcases pair_of_big s hxy e (by omega) (by omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← h2]; exact aux x y hmv h1
    · rw [← h1]
      have := aux (s x) (s y) hmv' h2
      rwa [hs, hs] at this
  have h1 := Finset.card_image_le (s := Finset.Ico l (l + (B - q + 1))) (f := cg s q)
  have h2 := Finset.card_image_le (s := Finset.range (B - q + 1)) (f := cg s q)
  have h3 := (Finset.card_le_card h0).trans (Finset.card_union_le _ _)
  rw [Nat.card_Ico] at h1
  rw [Finset.card_range] at h2
  omega

theorem keep_one {n : ℕ} (hn : 6 ≤ n) (s : P n) (hs : Invo s) (u v : Fin n) :
    (1, 1) ∈ directions (sw s u v) := by
  set W : Finset (Fin n) := Finset.univ \ {u, v, s u, s v} with hW
  have hWc : 2 ≤ W.card := by
    rw [hW, Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    have : ({u, v, s u, s v} : Finset (Fin n)).card ≤ 4 := Finset.card_le_four
    rw [Finset.card_univ, Fintype.card_fin]; omega
  have hm : ∀ w ∈ W, w ≠ u ∧ w ≠ v ∧ w ≠ s u ∧ w ≠ s v := by
    intro w hw; simpa [hW] using hw
  have hmv : ∀ w ∈ W, s w ≠ w → (1, 1) ∈ directions (sw s u v) := by
    intro w hw h
    obtain ⟨a1, a2, a3, a4⟩ := hm w hw
    rw [← dr_img hs h]
    exact keep s h.symm a1 a2 (fun e => a3 (by rw [← e, hs])) (fun e => a4 (by rw [← e, hs]))
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 hWc
  by_cases h1 : s a = a
  · by_cases h2 : s b = b
    · rw [← dr_fix hab h1 h2]
      exact keep s hab (hm a ha).1 (hm a ha).2.1 (hm b hb).1 (hm b hb).2.1
    · exact hmv b hb h2
  · exact hmv a ha h1

theorem invo_ineq {n : ℕ} (hn : 6 ≤ n) (s : P n) (ho : Opt s) (hs : Invo s) (l : Fin n) (B : ℕ)
    (hB : (l : ℕ) + B + 1 = n) (hl : l ∈ J s) (hJ : ∀ x ∈ J s, (l : ℕ) ≤ (x : ℕ) ∧ (x : ℕ) ≤ B)
    (Q : Finset ℕ) (hQ : ∀ q ∈ Q, B < 2 * q ∧ 2 ≤ q ∧ q ≤ B) :
    ∑ q ∈ Q, (Nat.totient q - (B + 2 - (J s).card + 4 * (B - q + 1))) ≤ (J s).card - 2 := by
  have hl' : s l ≠ l := (mem_J s l).1 hl
  set E : Finset (Fin n) := J s \ {l, s l} with hE
  have hEc : E.card = (J s).card - 2 := by
    rw [hE, Finset.card_sdiff_of_subset, Finset.card_pair hl'.symm]
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hl
    · exact J_s hl
  set X : Finset ℕ := (Finset.Ico (l : ℕ) n \ (J s).image Fin.val) ∪ {(l : ℕ)} with hX
  have hXc : X.card ≤ B + 2 - (J s).card := by
    have h1 := Finset.card_union_le (Finset.Ico (l : ℕ) n \ (J s).image Fin.val) {(l : ℕ)}
    have hsub : (J s).image Fin.val ⊆ Finset.Ico (l : ℕ) n := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
      exact Finset.mem_Ico.2 ⟨(hJ x hx).1, x.2⟩
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_image_of_injective _ Fin.val_injective,
      Nat.card_Ico, Finset.card_singleton] at h1
    have h2 := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ Fin.val_injective, Nat.card_Ico] at h2
    rw [hX]; omega
  have key := gain_sum s ho 1 l E (fun v hv => by
    simp only [hE, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or, mem_J] at hv
    have h1 := loss s s hs (dr_inv hs) (Ne.symm hv.2.1) hl' (Ne.symm hv.2.2) hv.1
    have h2 : directions s \ directions (sw s l v) ⊆ {dr s l (s v)} := by
      intro d hd
      have h3 := h1 hd
      rw [dr_img hs hl', dr_img hs hv.1] at h3
      simp only [Finset.mem_insert, Finset.mem_singleton] at h3
      rw [Finset.mem_singleton]
      rcases h3 with h | h | h
      · rw [h] at hd; exact absurd (keep_one hn s hs l v) (Finset.mem_sdiff.1 hd).2
      · rw [h] at hd; exact absurd (keep_one hn s hs l v) (Finset.mem_sdiff.1 hd).2
      · exact h
    simpa using Finset.card_le_card h2) Q (fun q hq => (hQ q hq).2.1)
  rw [one_mul, hEc] at key
  refine le_trans (Finset.sum_le_sum fun q hq => ?_) key
  obtain ⟨q1, q2, q3⟩ := hQ q hq
  have hlt : (l : ℕ) + q < n := by omega
  have hls : (l : ℕ) ≤ (s ⟨(l : ℕ) + q, hlt⟩ : ℕ) := by
    by_cases h : (⟨(l : ℕ) + q, hlt⟩ : Fin n) ∈ J s
    · exact (hJ _ (J_s h)).1
    · rw [mem_J, not_not] at h
      rw [h]; simp
  have g := good_count s l l q E X hlt (by omega) q2 hls (fun v hv => by
    by_cases h1 : v = l
    · exact Or.inr (Or.inl h1)
    · by_cases h2 : v = s l
      · right; right; rw [h2, hs, hX]; simp
      · by_cases h3 : v ∈ J s
        · left; simp [hE, h1, h2, h3]
        · right; right
          have h4 := h3
          rw [mem_J, not_not] at h4
          rw [h4] at hv ⊢
          rw [hX]
          refine Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨Finset.mem_Ico.2 ⟨hv, v.2⟩, ?_⟩)
          rw [Finset.mem_image]
          rintro ⟨x, hx, e⟩
          exact h3 (by rwa [← Fin.ext e]))
  have o := old_J s hs l B q hB hJ q1 q2 q3
  omega

/-- the primes below 457 -/
def sp : List ℕ := [
  2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97,
  101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197,
  199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313,
  317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439,
  443, 449]

/-- primes from 3872 on, each at most 129/128 times the one before -/
def tb : List ℕ := [
  3889, 3919, 3947, 3967, 3989, 4019, 4049, 4079, 4099, 4129, 4159, 4177, 4201, 4231, 4261, 4289,
  4297, 4327, 4357, 4391, 4423, 4457, 4483, 4517, 4549, 4583, 4603, 4637, 4673, 4703, 4733, 4759,
  4793, 4817, 4831, 4861, 4889, 4919, 4957, 4993, 5023, 5059, 5087, 5119, 5153, 5189, 5227, 5261,
  5297, 5333, 5351, 5387, 5419, 5449, 5483, 5521, 5563, 5591, 5623, 5659, 5701, 5743, 5783, 5827,
  5869, 5903, 5939, 5981, 6011, 6053, 6091, 6133, 6173, 6221, 6269, 6317, 6361, 6397, 6427, 6473,
  6521, 6571, 6619, 6661, 6709, 6761, 6803, 6841, 6883, 6917, 6971, 7019, 7069, 7121, 7159, 7213,
  7253, 7309, 7351, 7393, 7433, 7489, 7547, 7603, 7649, 7703, 7759, 7817, 7877, 7937, 7993, 8053,
  8111, 8171, 8233, 8297, 8353, 8389, 8447, 8501, 8563, 8629, 8693, 8753, 8821, 8887, 8951, 9013,
  9067, 9137, 9203, 9257, 9323, 9391, 9463, 9533, 9601, 9661, 9733, 9803, 9871, 9941, 10009, 10079,
  10151, 10223, 10301, 10369, 10433, 10513, 10589, 10667, 10739, 10799, 10883, 10957, 11027, 11113,
  11197, 11279, 11353, 11437, 11519, 11597, 11681, 11743, 11833, 11923, 12011, 12101, 12163, 12253,
  12347, 12437, 12527, 12619, 12713, 12809, 12907, 13007, 13103, 13187, 13267, 13367, 13469, 13567,
  13669, 13763, 13859, 13967, 14071, 14177, 14281, 14389, 14489, 14593, 14699, 14813, 14923, 15031,
  15139, 15241, 15359, 15473, 15583, 15683, 15803, 15923, 16033, 16141, 16267, 16381, 16493, 16619,
  16747, 16871, 16993, 17123, 17239, 17359, 17491, 17627, 17761, 17891, 18013, 18149, 18289, 18427,
  18553, 18691, 18803, 18947, 19087, 19231, 19381, 19531, 19681, 19819, 19973, 20129, 20269, 20411,
  20563, 20719, 20879, 21031, 21193, 21347, 21503, 21661, 21821, 21991, 22159, 22307, 22481, 22651,
  22817, 22993, 23167, 23339, 23509, 23689, 23873, 24049, 24229, 24413, 24593, 24781, 24971, 25163,
  25357, 25541, 25733, 25933, 26119, 26321, 26513, 26717, 26921, 27127, 27337, 27541, 27751, 27967,
  28183, 28403, 28621, 28843, 29063, 29287, 29501, 29723, 29947, 30169, 30403, 30637, 30871, 31091,
  31333, 31573, 31817, 32063, 32309, 32561, 32803, 33053, 33311, 33569, 33829, 34061, 34327, 34591,
  34849, 35117, 35381, 35617, 35879, 36151, 36433, 36713, 36997, 37277, 37567, 37853, 38119, 38393,
  38677, 38977, 39251, 39551, 39857, 40163, 40471, 40787, 41081, 41399, 41719, 42043, 42359, 42689,
  43019, 43331, 43669, 43997, 44293, 44633, 44971, 45319, 45673, 46027, 46381, 46727, 47087, 47441,
  47809, 48179, 48541, 48907, 49279, 49663, 50047, 50423, 50789, 51169, 51563, 51949, 52321, 52727,
  53129, 53527, 53939, 54347, 54767, 55171, 55589, 56009, 56443, 56873, 57301, 57737, 58171, 58613,
  59069, 59513, 59971, 60427, 60899, 61363, 61837, 62311, 62791, 63281, 63773, 64271, 64763, 65267,
  65761, 66271, 66763, 67273, 67789, 68311, 68821, 69341, 69877, 70393, 70937, 71483, 72031, 72577,
  73141, 73709, 74279, 74857, 75437, 76003, 76579, 77171, 77773, 78367, 78979, 79589, 80209, 80833,
  81463, 82073, 82699, 83341, 83987, 84631, 85259, 85909, 86579, 87253, 87931, 88609, 89293, 89989,
  90679, 91387, 92083, 92801, 93523, 94253, 94961, 95701, 96443, 97187, 97943, 98689, 99439, 100213,
  100987, 101771, 102563, 103357, 104161, 104971, 105769, 106591, 107377, 108211, 109049, 109897,
  110753, 111611, 112481, 113359, 114229, 115117, 116009, 116911, 117811, 118717, 119633, 120563,
  121501, 122449, 123401, 124363, 125329, 126307, 127291, 128273, 129263, 130267, 131267, 132287,
  133319, 134359, 135403, 136453, 137519, 138587, 139663, 140741, 141833, 142939, 144037, 145139,
  146249, 147391, 148537, 149689, 150847, 152017, 153191, 154387, 155593, 156799, 158017, 159233,
  160453, 161683, 162937, 164209, 165479, 166741, 168043, 169343, 170647, 171947, 173273, 174617,
  175979, 177347, 178697, 180077, 181459, 182867, 184291, 185723, 187171, 188633, 190097, 191579,
  193073, 194581, 196087, 197609, 199151, 200699, 202243, 203821, 205399]

/-- the product of the primes below 457 -/
def spp : ℕ := 47952908052796135760256600170199578387740533448517890811411728517171138658867337095151452769077564443190074989606933241597341551376625294861617115261811011811910212652094403655944384810

theorem spp_dvd : ∀ d ∈ sp, spp % d = 0 := by decide +kernel

def isP (p : ℕ) : Bool := Nat.beq (Nat.gcd p spp) 1

def chk : ℕ → List ℕ → Bool
  | b, [] => Nat.ble 205216 b
  | b, p :: l => Nat.ble (b + 1) p && Nat.ble (128 * p) (129 * b) && Nat.ble p 207000 && isP p && chk p l

set_option maxRecDepth 100000 in
theorem chk_tb : chk 3872 tb = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem sp_all : (List.range 457).all (fun m => Nat.ble m 1 || sp.any (fun d => Nat.beq m d ||
    (Nat.ble (d + 1) m && Nat.beq (m % d) 0 && Nat.ble 2 d))) = true := by
  decide +kernel

theorem isP_prime {p : ℕ} (h2 : 2 ≤ p) (h : p ≤ 207000) (hp : isP p = true) : p.Prime := by
  by_contra hn
  have h1 : p.minFac.Prime := Nat.minFac_prime (by omega)
  have h3 : p.minFac ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hn
  have h4 : p.minFac < 457 := by nlinarith
  have h5 : p.minFac ∈ sp := by
    have h5 := List.all_eq_true.1 sp_all _ (List.mem_range.2 h4)
    simp only [Bool.or_eq_true, Nat.ble_eq, List.any_eq_true, Bool.and_eq_true, Nat.beq_eq] at h5
    have h6 := h1.two_le
    rcases h5 with h5 | ⟨d, hd, h5 | ⟨⟨h7, h8⟩, h9⟩⟩
    · omega
    · rw [h5]; exact hd
    · rcases (Nat.dvd_prime h1).1 (Nat.dvd_of_mod_eq_zero h8) with h | h <;> omega
  rw [isP, Nat.beq_eq] at hp
  have h6 := Nat.dvd_gcd (Nat.minFac_dvd p) (Nat.dvd_of_mod_eq_zero (spp_dvd _ h5))
  rw [hp, Nat.dvd_one] at h6
  exact h1.one_lt.ne' h6

theorem chk_spec : ∀ (l : List ℕ) (b : ℕ), 3872 ≤ b → chk b l = true → ∀ N, b ≤ N → N < 205216 →
    ∃ p, p.Prime ∧ 3872 ≤ p ∧ N < p ∧ 128 * p ≤ 129 * N := by
  intro l
  induction l with
  | nil =>
    intro b _ h N h1 h2
    simp only [chk, Nat.ble_eq] at h
    omega
  | cons p l ih =>
    intro b hb h N h1 h2
    simp only [chk, Bool.and_eq_true, Nat.ble_eq] at h
    obtain ⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩ := h
    rcases Nat.lt_or_ge N p with h | h
    · exact ⟨p, isP_prime (by omega) a3 a4, by omega, h, by omega⟩
    · exact ih p (by omega) a5 N h h2

theorem near : ∀ N : ℕ, 3872 ≤ N → ∃ p a, p.Prime ∧ 3872 ≤ p ∧ N < p * 53 ^ a ∧
    128 * (p * 53 ^ a) ≤ 129 * N := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro hN
    rcases Nat.lt_or_ge N 205216 with h | h
    · obtain ⟨p, h1, h2, h3, h4⟩ := chk_spec tb 3872 le_rfl chk_tb N hN h
      exact ⟨p, 0, h1, h2, by simpa using h3, by simpa using h4⟩
    · obtain ⟨p, a, h1, h2, h3, h4⟩ := ih (N / 53) (by omega) (by omega)
      have e : p * 53 ^ (a + 1) = p * 53 ^ a * 53 := by rw [pow_succ, ← mul_assoc]
      refine ⟨p, a + 1, h1, h2, ?_, ?_⟩
      · rw [e]; omega
      · rw [e]; omega

theorem near_phi (N : ℕ) (hN : 3872 ≤ N) :
    ∃ q, N < q ∧ 128 * q ≤ 129 * N ∧ 49 * q ≤ 50 * Nat.totient q := by
  obtain ⟨p, a, h1, h2, h3, h4⟩ := near N hN
  refine ⟨p * 53 ^ a, h3, h4, ?_⟩
  have h53 : Nat.Prime 53 := by norm_num
  rcases a with _ | a
  · rw [pow_zero, mul_one, Nat.totient_prime h1]; omega
  · have hc : Nat.Coprime p (53 ^ (a + 1)) :=
      Nat.Coprime.pow_right _ ((Nat.coprime_primes h1 h53).2 (by omega))
    rw [Nat.totient_mul hc, Nat.totient_prime h1, Nat.totient_prime_pow_succ h53]
    obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
    have : 0 < 53 ^ a := by positivity
    rw [pow_succ, Nat.add_sub_cancel]
    generalize 53 ^ a = z at *
    have e1 : 49 * ((m + 1) * (z * 53)) = (2597 * (m + 1)) * z := by ring
    have e2 : 50 * (m * (z * (53 - 1))) = (2600 * m) * z := by norm_num; ring
    rw [e1, e2]
    exact Nat.mul_le_mul_right _ (by omega)

theorem half_term {n q f : ℕ} (hn : 4001 ≤ n) (h1 : 121 * (n - 1) / 125 < q) (h2 : q < n)
    (h3 : 49 * q ≤ 50 * f) : 3 * (n - 1) / 4 + 1 ≤ f - (2 + 2 * (2 * ((n - q + 1) / 2))) := by
  have h4 : 2 * ((n - q + 1) / 2) ≤ n - q + 1 := Nat.mul_div_le _ _
  generalize 2 * ((n - q + 1) / 2) = z at *
  omega

theorem half_big {n : ℕ} (hn : 4001 ≤ n)
    (h : ∀ Q : Finset ℕ, (∀ q ∈ Q, n ≤ 2 * q ∧ q < n) →
      ∑ q ∈ Q, (Nat.totient q - (2 + 2 * (2 * ((n - q + 1) / 2)))) ≤ 3 * (n - 2)) : False := by
  obtain ⟨q1, a1, a2, a3⟩ := near_phi (121 * (n - 1) / 125) (by omega)
  obtain ⟨q2, b1, b2, b3⟩ := near_phi (122 * (n - 1) / 125) (by omega)
  obtain ⟨q3, c1, c2, c3⟩ := near_phi (123 * (n - 1) / 125) (by omega)
  obtain ⟨q4, d1, d2, d3⟩ := near_phi (124 * (n - 1) / 125) (by omega)
  have o12 : q1 < q2 := by clear a3 b3 c1 c2 c3 d1 d2 d3 h; omega
  have o23 : q2 < q3 := by clear a1 a2 a3 b3 c3 d1 d2 d3 h; omega
  have o34 : q3 < q4 := by clear a1 a2 a3 b1 b2 b3 c3 d3 h; omega
  have o4 : q4 < n := by clear a1 a2 a3 b1 b2 b3 c1 c2 c3 d3 h; omega
  have t1 := half_term hn a1 (by omega) a3
  have t2 := half_term hn (a1.trans o12) (by omega) b3
  have t3 := half_term hn (a1.trans (o12.trans o23)) (by omega) c3
  have t4 := half_term hn (a1.trans (o12.trans (o23.trans o34))) o4 d3
  have big : n ≤ 2 * q1 := by clear a2 a3 b1 b2 b3 c1 c2 c3 d1 d2 d3 h t1 t2 t3 t4; omega
  have := h {q1, q2, q3, q4} (by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    clear a1 a2 a3 b1 b2 b3 c1 c2 c3 d1 d2 d3 h t1 t2 t3 t4
    omega)
  have n3 : q3 ∉ ({q4} : Finset ℕ) := by simp only [Finset.mem_singleton]; exact o34.ne
  have n2 : q2 ∉ ({q3, q4} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; exact not_or.2 ⟨o23.ne, (o23.trans o34).ne⟩
  have n1 : q1 ∉ ({q2, q3, q4} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact not_or.2 ⟨o12.ne, not_or.2 ⟨(o12.trans o23).ne, (o12.trans (o23.trans o34)).ne⟩⟩
  rw [Finset.sum_insert n1, Finset.sum_insert n2, Finset.sum_insert n3, Finset.sum_singleton] at this
  have l := Nat.add_le_add t1 (Nat.add_le_add t2 (Nat.add_le_add t3 t4))
  have l2 := l.trans this
  clear a1 a2 a3 b1 b2 b3 c1 c2 c3 d1 d2 d3 h t1 t2 t3 t4 l this
  omega

theorem invo_big {B r : ℕ} (hB : 4000 ≤ B) (hr : r ≤ B + 1)
    (h : ∀ Q : Finset ℕ, (∀ q ∈ Q, B < 2 * q ∧ 2 ≤ q ∧ q ≤ B) →
      ∑ q ∈ Q, (Nat.totient q - (B + 2 - r + 4 * (B - q + 1))) ≤ r - 2) : 6 * r ≤ B + 1 := by
  obtain ⟨q3, c1, c2, c3⟩ := near_phi (123 * B / 125) (by omega)
  obtain ⟨q4, d1, d2, d3⟩ := near_phi (124 * B / 125) (by omega)
  have := h {q3, q4} (by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    omega)
  rw [Finset.sum_insert, Finset.sum_singleton] at this
  · omega
  · simp only [Finset.mem_singleton]; omega

/-- small primes -/
def ps : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61]

def tl0 : List ℕ := [
  0, 1998, 3420, 0, 0, 1996, 0, 0, 3672, 0, 3988, 0, 0, 1992, 3184, 0, 3408, 0, 2652, 0, 3784, 0,
  3840, 0, 0, 1986, 3808, 0, 0, 0, 0, 0, 3966, 0, 0, 0, 2640, 0, 3712, 0, 3816, 1978, 2636, 0, 0, 0,
  3828, 0, 0, 0, 3580, 0, 3946, 1972, 0, 0, 3942, 0, 3372, 0, 0, 0, 3780, 0, 3144, 0, 0, 0, 3930, 0,
  3928, 0, 0, 0, 0, 0, 3922, 0, 2612, 0, 3918, 0, 3916, 0, 0, 0, 0, 0, 3910, 0, 2604, 0, 3906, 0, 0,
  0, 2600, 1950, 3772, 0, 3336, 1948, 0, 0, 0, 0, 3648, 0, 2592, 0, 3888, 0, 0, 0, 0, 0, 3520, 0,
  3880, 0, 0, 0, 3876, 0, 0, 0, 2580, 0, 0, 0, 3744, 0, 2576, 1932, 3088, 0, 3862, 1930, 0, 0, 3616,
  0, 0, 0, 0, 0, 3852, 0, 3850, 0, 2564, 0, 3846, 0, 3072, 0, 0, 0, 3652, 0, 3480, 0, 2556, 0, 0, 0,
  3832, 0, 2552, 0, 3276, 0, 3696, 1912, 0, 0, 3822, 0, 3820, 0, 0, 0, 3460, 0, 0, 1906, 0, 0, 3672,
  0, 3504, 0, 0, 0, 3040, 0, 3802, 1900, 0, 0, 3640, 0, 3796, 0, 0, 0, 3792, 0, 3552, 0, 0, 0, 3240,
  0, 3024, 0, 0, 0, 3564, 0, 3778, 1888, 2516, 0, 0, 0, 0, 0, 0, 0, 3768, 0, 3766, 0, 0, 0, 3640, 0,
  3760, 0, 0, 1878, 0, 0, 3000, 1876, 0, 0, 0, 0, 3564, 0, 2496, 1872, 0, 0, 3528, 1870, 0, 0, 3738,
  0, 3600, 0, 0, 1866, 3732, 0, 0, 0, 0, 0, 3726, 0, 0, 0, 0, 1860, 0, 0, 3718, 0, 0, 0, 2968, 0,
  3588, 0, 2472, 0, 3708, 0, 3360, 0, 0, 0, 0, 0, 3700, 0, 0, 0, 3696, 0, 2952, 1846, 2460, 0, 3690,
  0, 0, 0, 2456, 0, 0, 0, 3528, 0, 0, 0, 3384, 0, 3676, 0, 0, 0, 3672, 0, 3670, 0, 2444, 0, 3456, 0,
  2928, 0, 0, 1830, 3132, 0, 3658, 0, 0, 0, 0, 0, 3360, 0, 2432, 0, 3520, 0, 3120, 1822, 0, 0, 3642,
  0, 3300, 0, 2424, 0, 3636, 0, 2904, 0, 0, 0, 3630, 0, 3420, 0, 0, 0, 0, 0, 3622, 1810, 0, 0, 0, 0,
  3616, 0, 0, 0, 3612, 0, 3432, 0, 0, 0, 3606, 0, 0, 0, 2400, 1800, 3312, 0]

def tl1 : List ℕ := [
  3480, 0, 0, 0, 2872, 0, 3592, 0, 0, 0, 3456, 0, 3360, 0, 0, 0, 3582, 0, 3580, 0, 2384, 1788, 0, 0,
  0, 1786, 0, 0, 3570, 0, 3444, 0, 0, 1782, 0, 0, 3048, 0, 2372, 0, 3558, 0, 3556, 0, 0, 1776, 0, 0,
  3432, 0, 0, 0, 3546, 0, 2832, 0, 2360, 0, 3540, 0, 3538, 0, 0, 0, 0, 0, 3532, 0, 0, 0, 3528, 0,
  3526, 0, 0, 0, 3240, 0, 3012, 0, 0, 1758, 3516, 0, 0, 0, 2340, 0, 3510, 0, 0, 0, 0, 1752, 2800, 0,
  3360, 0, 0, 0, 3498, 0, 3216, 0, 0, 1746, 2988, 0, 3490, 0, 2324, 0, 3160, 0, 0, 0, 0, 1740, 0, 0,
  0, 0, 0, 0, 0, 0, 3300, 0, 0, 0, 3468, 0, 3466, 1732, 0, 0, 3462, 0, 3460, 0, 2304, 0, 3456, 0,
  2760, 0, 2300, 0, 0, 0, 3448, 0, 0, 1722, 0, 0, 3120, 1720, 0, 0, 3240, 0, 2940, 0, 0, 0, 3432, 0,
  3312, 0, 0, 0, 3256, 0, 0, 0, 0, 0, 3100, 0, 3144, 1708, 0, 0, 2728, 0, 3412, 0, 0, 0, 2916, 0,
  3406, 0, 0, 0, 3280, 0, 3204, 0, 0, 1698, 3276, 0, 0, 1696, 0, 0, 3390, 0, 3388, 0, 2256, 1692,
  2704, 0, 3168, 0, 0, 0, 3240, 0, 3060, 0, 0, 0, 3372, 0, 3370, 0, 2244, 0, 0, 0, 2688, 0, 0, 0,
  3360, 0, 3358, 0, 0, 0, 0, 0, 2868, 0, 2232, 0, 3136, 0, 3346, 0, 0, 0, 3342, 0, 3072, 0, 0, 1668,
  3220, 0, 0, 1666, 0, 0, 3330, 0, 3328, 0, 2216, 1662, 0, 0, 3322, 0, 0, 0, 3318, 0, 3180, 0, 0,
  1656, 3312, 0, 0, 0, 2204, 0, 3306, 0, 2640, 0, 0, 0, 3300, 0, 3298, 0, 0, 0, 2632, 0, 3168, 0,
  2192, 0, 0, 0, 3096, 0, 0, 0, 0, 0, 3072, 0, 2184, 0, 3136, 0, 0, 1636, 2180, 0, 3270, 0, 2796, 0,
  0, 0, 2608, 0, 3000, 0, 2172, 0, 3258, 0, 3256, 0, 0, 1626, 3252, 0, 3250, 0, 0, 0, 3040, 0, 0, 0,
  0, 1620, 2772, 0, 3120, 1618, 0, 0, 2584, 0, 3120, 0, 0, 0, 3228, 0, 2760, 1612, 0, 0, 2920, 0,
  3220, 0, 0, 1608, 3216, 0, 2568, 1606, 0, 0, 0, 0, 3208, 0, 2136, 0, 2560, 0, 3202, 1600, 0, 0]

def tl2 : List ℕ := [
  2736, 0, 3036, 0, 0, 1596, 3060, 0, 3190, 0, 2124, 0, 3186, 0, 0, 0, 2120, 0, 3180, 0, 0, 0, 0, 0,
  0, 0, 2988, 0, 0, 0, 3168, 0, 3166, 1582, 0, 0, 3162, 0, 3024, 0, 0, 1578, 0, 0, 2520, 0, 2100, 0,
  2992, 0, 3036, 0, 2096, 0, 0, 0, 2688, 1570, 0, 0, 3024, 0, 3136, 0, 0, 1566, 2880, 0, 3000, 0, 0,
  0, 3016, 0, 0, 0, 0, 0, 3120, 0, 3118, 1558, 2076, 0, 0, 0, 2820, 0, 0, 0, 3108, 0, 2856, 1552, 0,
  0, 2968, 0, 2652, 0, 2064, 1548, 2916, 0, 2472, 0, 2060, 0, 2800, 0, 3088, 0, 0, 1542, 2464, 0,
  3082, 0, 0, 0, 3078, 0, 2880, 0, 0, 0, 2628, 0, 2952, 0, 0, 0, 3066, 0, 2448, 0, 2040, 1530, 3060,
  0, 0, 0, 2036, 0, 0, 0, 2940, 0, 0, 0, 3048, 0, 2760, 1522, 0, 0, 2848, 0, 3040, 0, 2024, 0, 3036,
  0, 2424, 0, 0, 0, 2592, 0, 2784, 0, 2016, 0, 0, 0, 3022, 1510, 0, 0, 3018, 0, 2580, 0, 0, 0, 2860,
  0, 3010, 0, 0, 0, 2880, 0, 2400, 0, 0, 0, 3000, 0, 2998, 1498, 0, 0, 2392, 0, 2880, 0, 1992, 0, 0,
  0, 2856, 1492, 0, 0, 2808, 0, 2700, 0, 0, 1488, 2736, 0, 0, 1486, 1980, 0, 2970, 0, 2968, 0, 0,
  1482, 2368, 0, 2962, 1480, 0, 0, 2680, 0, 2956, 0, 0, 0, 2952, 0, 2712, 0, 1964, 0, 2520, 0, 0, 0,
  0, 1470, 2752, 0, 2938, 0, 0, 0, 2344, 0, 2508, 0, 1952, 0, 2800, 0, 2926, 0, 0, 0, 2808, 0, 2772,
  0, 0, 1458, 2916, 0, 0, 0, 1940, 0, 2800, 0, 2908, 0, 0, 1452, 0, 0, 2902, 1450, 1932, 0, 2664, 0,
  2896, 0, 0, 1446, 2620, 0, 0, 0, 0, 0, 2886, 0, 2304, 0, 0, 0, 2772, 0, 2878, 1438, 0, 0, 0, 0, 0,
  0, 0, 0, 2700, 0, 2760, 1432, 0, 0, 2448, 0, 2860, 0, 1904, 1428, 2856, 0, 2280, 1426, 0, 0, 2850,
  0, 0, 0, 0, 1422, 2272, 0, 2842, 0, 1892, 0, 2656, 0, 2836, 0, 0, 0, 2832, 0, 2664, 0, 0, 0, 2560,
  0, 0, 0, 1880, 0, 0, 0, 2818, 1408, 0, 0, 2248, 0, 2688, 0, 1872, 0, 0, 0, 2400, 0, 0, 0, 2802, 0,
  2800, 0]

def tl3 : List ℕ := [
  0, 1398, 2796, 0, 0, 0, 0, 0, 2790, 0, 2788, 0, 1856, 0, 2224, 0, 0, 0, 0, 0, 2376, 0, 2776, 0, 0,
  0, 2668, 0, 2592, 0, 0, 0, 2766, 0, 0, 0, 0, 1380, 2500, 0, 2640, 0, 1836, 0, 0, 0, 2752, 0, 0, 0,
  2748, 0, 2640, 1372, 0, 0, 2520, 0, 2740, 0, 0, 0, 0, 0, 2184, 1366, 1820, 0, 2730, 0, 2728, 0, 0,
  0, 0, 0, 2328, 1360, 1812, 0, 2718, 0, 0, 0, 0, 0, 2712, 0, 2710, 0, 0, 0, 2706, 0, 2160, 0, 0, 0,
  2592, 0, 2698, 0, 0, 0, 0, 0, 2692, 0, 0, 0, 2688, 0, 2686, 0, 0, 0, 2682, 0, 2292, 0, 0, 0, 2676,
  0, 0, 0, 0, 0, 2670, 0, 2496, 0, 0, 0, 0, 0, 2662, 0, 1772, 0, 2658, 0, 2656, 0, 0, 1326, 2268, 0,
  2400, 0, 1764, 0, 2646, 0, 0, 0, 1760, 1320, 2484, 0, 0, 1318, 0, 0, 0, 0, 2632, 0, 1752, 0, 2380,
  0, 2520, 0, 0, 0, 2520, 0, 2620, 0, 0, 0, 2616, 0, 2088, 1306, 0, 0, 2232, 0, 2608, 0, 0, 1302,
  2080, 0, 2448, 1300, 0, 0, 2464, 0, 0, 0, 0, 1296, 2592, 0, 2590, 0, 1724, 0, 2376, 0, 0, 0, 0,
  1290, 2464, 0, 2578, 1288, 1716, 0, 0, 0, 2460, 0, 1712, 0, 2196, 0, 2400, 1282, 0, 0, 2320, 0,
  2352, 0, 1704, 1278, 2556, 0, 0, 1276, 0, 0, 2550, 0, 2548, 0, 0, 0, 2032, 0, 2542, 0, 0, 0, 2538,
  0, 2436, 0, 0, 0, 2368, 0, 2530, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2520, 0, 2280, 1258, 1676, 0, 2008, 0,
  2148, 0, 0, 0, 2304, 0, 2376, 0, 0, 0, 2502, 0, 2400, 0, 0, 1248, 2260, 0, 1992, 0, 0, 0, 2392, 0,
  2340, 0, 1656, 0, 0, 0, 2280, 0, 1652, 0, 2376, 0, 2476, 0, 0, 1236, 2472, 0, 2112, 0, 1644, 0,
  2466, 0, 0, 0, 1640, 1230, 2332, 0, 2458, 1228, 0, 0, 1960, 0, 2220, 0, 0, 0, 2340, 0, 2446, 1222,
  0, 0, 2088, 0, 2440, 0, 0, 0, 2436, 0, 1944, 1216, 1620, 0, 0, 0, 2076, 0, 1616, 1212, 0, 0, 2422,
  0, 0, 0, 2320, 0, 2416, 0, 0, 0, 2268, 0, 2410, 0, 0, 0, 2296, 0, 0, 0, 0, 1200, 0, 0]

def tl4 : List ℕ := [
  2398, 0, 0, 0, 1912, 0, 2392, 0, 1592, 0, 2388, 0, 0, 1192, 0, 0, 2382, 0, 2380, 0, 0, 0, 2376, 0,
  0, 1186, 0, 0, 2370, 0, 2244, 0, 0, 0, 0, 0, 2208, 1180, 1572, 0, 2016, 0, 2356, 0, 0, 0, 2160, 0,
  2350, 0, 0, 0, 2346, 0, 0, 0, 0, 1170, 2340, 0, 2338, 0, 0, 0, 1864, 0, 2332, 0, 0, 0, 2176, 0,
  2136, 1162, 0, 0, 2200, 0, 2100, 0, 1544, 0, 1980, 0, 1848, 0, 0, 0, 2310, 0, 2308, 0, 1536, 1152,
  1840, 0, 0, 1150, 0, 0, 0, 0, 2296, 0, 0, 0, 2292, 0, 2184, 0, 0, 0, 2286, 0, 1824, 0, 1520, 0,
  2280, 0, 2184, 0, 0, 0, 0, 0, 2272, 0, 1512, 0, 2268, 0, 2266, 0, 0, 0, 2160, 0, 0, 0, 0, 1128,
  2160, 0, 0, 0, 1500, 0, 2250, 0, 2064, 0, 0, 1122, 1792, 0, 2242, 0, 0, 0, 2238, 0, 2236, 0, 0,
  1116, 0, 0, 2112, 0, 1484, 0, 2080, 0, 0, 0, 0, 0, 2220, 0, 1896, 1108, 1476, 0, 1768, 0, 2212, 0,
  0, 0, 0, 0, 2206, 1102, 0, 0, 2202, 0, 2100, 0, 1464, 0, 0, 0, 1752, 1096, 0, 0, 1872, 0, 1980, 0,
  0, 1092, 0, 0, 2088, 1090, 1452, 0, 2178, 0, 1860, 0, 0, 1086, 2080, 0, 1992, 0, 0, 0, 1960, 0,
  1728, 0, 0, 0, 2160, 0, 2016, 0, 1436, 0, 1720, 0, 2152, 0, 0, 0, 1836, 0, 2016, 0, 0, 0, 2142, 0,
  2140, 0, 0, 1068, 2136, 0, 0, 0, 0, 0, 2130, 0, 2128, 0, 1416, 1062, 0, 0, 1920, 1060, 0, 0, 1944,
  0, 2016, 0, 0, 0, 2112, 0, 2110, 0, 0, 0, 0, 0, 1680, 0, 1400, 1050, 1900, 0, 2098, 1048, 0, 0,
  1672, 0, 0, 0, 0, 0, 2088, 0, 2086, 0, 0, 0, 2082, 0, 2080, 0, 0, 1038, 1980, 0, 0, 0, 1380, 0,
  1944, 0, 2068, 0, 0, 1032, 0, 0, 2062, 1030, 0, 0, 1960, 0, 0, 0, 0, 0, 2052, 0, 1752, 0, 1364, 0,
  1936, 0, 1632, 0, 0, 1020, 1872, 0, 2038, 1018, 0, 0, 0, 0, 1908, 0, 1352, 0, 2028, 0, 2026, 1012,
  0, 0, 0, 0, 1932, 0, 1344, 1008, 2016, 0, 0, 0, 0, 0, 2010, 0, 0, 0, 0, 0, 1600, 0, 2002, 0, 0, 0]

def tl5 : List ℕ := [
  1998, 0, 1996, 0, 0, 996, 1992, 0, 1800, 0, 0, 0, 1986, 0, 1584, 0, 1320, 990, 1692, 0, 1978, 0,
  1316, 0, 0, 0, 1972, 0, 0, 0, 1780, 0, 1680, 982, 0, 0, 1800, 0, 1872, 0, 1304, 0, 1836, 0, 0, 976,
  0, 0, 1950, 0, 1948, 0, 0, 0, 1552, 0, 1848, 970, 1292, 0, 1656, 0, 1776, 0, 0, 966, 1932, 0, 1930,
  0, 1284, 0, 1840, 0, 0, 0, 1280, 0, 1792, 0, 1800, 0, 0, 0, 1528, 0, 1912, 0, 0, 0, 1804, 0, 1906,
  952, 0, 0, 1720, 0, 1900, 0, 0, 0, 1620, 0, 1512, 946, 1260, 0, 1800, 0, 1888, 0, 0, 0, 0, 0, 1608,
  940, 0, 0, 1878, 0, 1876, 0, 0, 936, 1872, 0, 1870, 0, 0, 0, 1866, 0, 1488, 0, 0, 0, 1860, 0, 0,
  928, 1236, 0, 0, 0, 1728, 0, 1232, 0, 0, 0, 1846, 0, 0, 0, 1728, 0, 1572, 0, 1224, 918, 1660, 0,
  1464, 0, 0, 0, 1830, 0, 1740, 0, 0, 0, 0, 0, 1822, 910, 1212, 0, 1696, 0, 1716, 0, 0, 906, 0, 0,
  1810, 0, 0, 0, 1656, 0, 0, 0, 1200, 0, 1800, 0, 1536, 0, 1196, 0, 1432, 0, 1620, 0, 0, 0, 1788, 0,
  1786, 0, 0, 0, 1782, 0, 1632, 0, 1184, 0, 1776, 0, 0, 886, 0, 0, 0, 0, 1680, 0, 0, 882, 1408, 0,
  1680, 880, 1172, 0, 1758, 0, 1500, 0, 0, 876, 1752, 0, 1632, 0, 0, 0, 1746, 0, 1392, 0, 0, 0, 1740,
  0, 1656, 0, 0, 0, 1384, 0, 1732, 0, 1152, 0, 0, 0, 1560, 862, 0, 0, 1722, 0, 1720, 0, 0, 858, 1600,
  0, 0, 856, 1140, 0, 1624, 0, 1708, 0, 1136, 852, 0, 0, 1560, 0, 0, 0, 1698, 0, 1696, 0, 0, 0, 1692,
  0, 1584, 0, 1124, 0, 1440, 0, 1344, 0, 0, 0, 0, 0, 1584, 838, 0, 0, 0, 0, 1428, 0, 1112, 0, 1668,
  0, 1666, 0, 0, 0, 1662, 0, 1500, 0, 0, 828, 1656, 0, 1320, 826, 0, 0, 1512, 0, 1536, 0, 0, 822, 0,
  0, 1560, 820, 1092, 0, 1480, 0, 1636, 0, 0, 0, 1540, 0, 1392, 0, 0, 0, 1626, 0, 0, 0, 1080, 810,
  1620, 0, 1618, 808, 0, 0, 0, 0, 1612, 0, 0, 0, 1608, 0, 1606, 0, 0, 0, 1368, 0, 1600, 0]

def tl6 : List ℕ := [
  0, 0, 1596, 0, 0, 796, 0, 0, 1512, 0, 1356, 0, 0, 0, 1264, 0, 1582, 0, 0, 0, 1578, 0, 1476, 0, 0,
  786, 0, 0, 1570, 0, 1044, 0, 1566, 0, 1248, 0, 1040, 0, 1332, 0, 1558, 0, 0, 0, 1240, 0, 1552, 0,
  0, 0, 1548, 0, 0, 772, 0, 0, 1542, 0, 1452, 0, 0, 768, 1456, 0, 1224, 0, 0, 0, 1530, 0, 1380, 0,
  1016, 0, 0, 0, 1522, 760, 0, 0, 0, 0, 1440, 0, 0, 756, 1408, 0, 1510, 0, 1004, 0, 1360, 0, 0, 0, 0,
  750, 1404, 0, 1498, 0, 996, 0, 0, 0, 1492, 0, 0, 0, 1488, 0, 1486, 742, 0, 0, 1482, 0, 1480, 0, 0,
  738, 1260, 0, 0, 0, 980, 0, 1470, 0, 1344, 0, 0, 732, 1168, 0, 0, 0, 972, 0, 1458, 0, 1380, 0, 0,
  726, 1452, 0, 1450, 0, 0, 0, 1446, 0, 0, 0, 0, 0, 1300, 0, 1438, 718, 956, 0, 0, 0, 1432, 0, 0, 0,
  1428, 0, 1426, 0, 0, 0, 1422, 0, 0, 0, 0, 708, 1296, 0, 1128, 0, 0, 0, 1312, 0, 1408, 0, 0, 0,
  1120, 0, 1320, 700, 932, 0, 1398, 0, 1260, 0, 0, 0, 1188, 0, 1272, 0, 924, 0, 1296, 0, 1104, 0,
  920, 690, 1380, 0, 1176, 0, 0, 0, 0, 0, 1372, 0, 912, 0, 0, 0, 1366, 682, 0, 0, 1288, 0, 1360, 0,
  0, 0, 1276, 0, 1080, 676, 0, 0, 1152, 0, 1260, 0, 896, 672, 1072, 0, 1248, 0, 0, 0, 1224, 0, 1140,
  0, 0, 0, 1260, 0, 0, 0, 884, 0, 1326, 0, 0, 0, 0, 660, 1320, 0, 1318, 658, 876, 0, 1048, 0, 1200,
  0, 0, 0, 0, 0, 1306, 652, 0, 0, 1302, 0, 1300, 0, 864, 0, 1296, 0, 0, 646, 860, 0, 1290, 0, 1288,
  0, 0, 642, 1024, 0, 1282, 640, 0, 0, 1278, 0, 1276, 0, 0, 0, 1188, 0, 1200, 0, 0, 0, 1080, 0, 0, 0,
  840, 630, 1152, 0, 1258, 0, 836, 0, 1000, 0, 1068, 0, 0, 0, 1248, 0, 1176, 0, 0, 0, 1120, 0, 1152,
  0, 0, 618, 1236, 0, 0, 616, 0, 0, 1230, 0, 1228, 0, 816, 612, 0, 0, 1222, 0, 0, 0, 1144, 0, 1216,
  0, 0, 606, 1212, 0, 1032, 0, 0, 0, 1120, 0, 960, 0, 800, 600, 1200, 0]

def tl7 : List ℕ := [
  1080, 598, 0, 0, 952, 0, 1192, 0, 792, 0, 1120, 0, 1186, 592, 0, 0, 0, 0, 1180, 0, 0, 0, 1060, 0,
  0, 586, 0, 0, 1170, 0, 996, 0, 776, 0, 928, 0, 1162, 0, 0, 0, 1080, 0, 1056, 0, 0, 576, 1152, 0,
  1150, 0, 764, 0, 1080, 0, 912, 0, 0, 570, 972, 0, 1056, 568, 756, 0, 904, 0, 1020, 0, 0, 0, 1128,
  0, 0, 562, 0, 0, 1122, 0, 1044, 0, 744, 0, 1116, 0, 888, 556, 0, 0, 1000, 0, 1108, 0, 0, 0, 0, 0,
  1102, 0, 732, 0, 936, 0, 1096, 0, 0, 546, 1092, 0, 1090, 0, 0, 0, 1086, 0, 0, 0, 0, 540, 1012, 0,
  984, 0, 716, 0, 0, 0, 1008, 0, 0, 0, 1068, 0, 960, 0, 0, 0, 1062, 0, 1060, 0, 704, 0, 900, 0, 840,
  0, 0, 0, 1050, 0, 1048, 0, 696, 522, 0, 0, 888, 520, 692, 0, 1038, 0, 960, 0, 0, 0, 1032, 0, 1030,
  0, 0, 0, 936, 0, 0, 0, 0, 0, 1020, 0, 1018, 508, 0, 0, 0, 0, 1012, 0, 672, 0, 1008, 0, 936, 502, 0,
  0, 928, 0, 0, 0, 0, 498, 996, 0, 792, 0, 660, 0, 990, 0, 924, 0, 0, 0, 784, 0, 982, 490, 0, 0, 880,
  0, 976, 0, 0, 486, 828, 0, 970, 0, 0, 0, 966, 0, 768, 0, 0, 0, 0, 0, 816, 478, 0, 0, 760, 0, 952,
  0, 632, 0, 864, 0, 946, 0, 0, 0, 880, 0, 940, 0, 624, 0, 936, 0, 0, 466, 620, 0, 0, 0, 928, 0, 0,
  462, 0, 0, 840, 460, 612, 0, 918, 0, 780, 0, 0, 456, 820, 0, 910, 0, 0, 0, 906, 0, 720, 0, 0, 0,
  832, 0, 840, 448, 0, 0, 712, 0, 828, 0, 0, 0, 756, 0, 886, 442, 0, 0, 882, 0, 880, 0, 584, 438,
  876, 0, 0, 0, 0, 0, 792, 0, 780, 0, 0, 432, 688, 0, 862, 430, 0, 0, 858, 0, 856, 0, 0, 0, 852, 0,
  792, 320, 564, 416, 660, 276, 624, 420, 560, 420, 812, 192, 838, 418, 540, 360, 664, 276, 672, 384,
  552, 328, 828, 264, 826, 348, 400, 408, 822, 272, 820, 320, 0, 408, 756, 0, 648, 0, 540, 0, 810, 0,
  808, 0, 536, 0, 0, 0, 720, 400, 0, 0]

def tl8 : List ℕ := [
  736, 0, 796, 0, 0, 396, 720, 0, 672, 0, 524, 0, 786, 0, 624, 0, 0, 0, 700, 0, 720, 388, 0, 0, 0, 0,
  772, 0, 512, 0, 768, 0, 696, 382, 0, 0, 648, 0, 760, 0, 0, 378, 756, 0, 600, 0, 500, 0, 750, 0,
  636, 0, 0, 372, 592, 0, 742, 0, 0, 0, 738, 0, 660, 0, 0, 366, 732, 0, 672, 0, 0, 0, 726, 0, 0, 0,
  480, 0, 612, 0, 718, 358, 476, 0, 0, 0, 660, 0, 0, 0, 708, 0, 600, 352, 0, 0, 648, 0, 700, 0, 464,
  348, 640, 0, 552, 346, 0, 0, 690, 0, 624, 0, 456, 0, 544, 0, 682, 0, 452, 0, 576, 0, 676, 0, 0,
  336, 672, 0, 600, 0, 444, 0, 616, 0, 0, 0, 0, 330, 660, 0, 658, 0, 0, 0, 520, 0, 652, 0, 0, 0, 580,
  0, 646, 0, 0, 0, 642, 0, 640, 0, 0, 0, 0, 0, 504, 316, 420, 0, 630, 0, 576, 0, 0, 312, 0, 0, 528,
  310, 0, 0, 618, 0, 616, 0, 0, 306, 612, 0, 552, 0, 0, 0, 606, 0, 0, 0, 0, 0, 600, 0, 598, 0, 396,
  0, 0, 0, 592, 0, 392, 0, 540, 0, 586, 292, 0, 0, 520, 0, 492, 0, 384, 0, 576, 0, 0, 0, 380, 0, 570,
  0, 568, 0, 0, 282, 448, 0, 562, 280, 0, 0, 504, 0, 556, 0, 0, 276, 468, 0, 504, 0, 0, 0, 546, 0,
  432, 0, 360, 270, 540, 0, 0, 268, 356, 0, 424, 0, 480, 0, 0, 0, 0, 0, 480, 262, 0, 0, 522, 0, 520,
  0, 344, 0, 460, 0, 408, 256, 0, 0, 432, 0, 508, 0, 0, 0, 400, 0, 502, 250, 332, 0, 498, 0, 420, 0,
  0, 0, 448, 0, 490, 0, 324, 0, 486, 0, 384, 0, 0, 240, 432, 0, 478, 238, 0, 0, 0, 0, 420, 0, 312, 0,
  396, 0, 466, 232, 0, 0, 462, 0, 460, 0, 0, 228, 456, 0, 0, 226, 300, 0, 400, 0, 448, 0, 296, 222,
  352, 0, 442, 0, 0, 0, 438, 0, 396, 0, 0, 0, 432, 0, 430, 0, 0, 0, 360, 0, 0, 0, 0, 210, 420, 0,
  418, 0, 276, 0, 328, 0, 348, 0, 272, 0, 408, 0, 360, 0, 0, 0, 360, 0, 400, 0]

def tl9 : List ℕ := [
  0, 198, 396, 0, 312, 196, 260, 0, 352, 0, 388, 0, 0, 192, 0, 0, 382, 190, 252, 0, 378, 0, 336, 0,
  0, 0, 372, 0, 312, 0, 0, 0, 366, 0, 288, 0, 0, 180, 0, 0, 358, 178, 0, 0, 280, 0, 352, 0, 0, 0,
  348, 0, 346, 172, 0, 0, 0, 0, 300, 0, 224, 0, 336, 0, 264, 166, 0, 0, 330, 0, 276, 0, 216, 162, 0,
  0, 288, 0, 212, 0, 280, 0, 316, 0, 0, 156, 312, 0, 310, 0, 204, 0, 306, 0, 240, 0, 200, 150, 252,
  0, 264, 148, 180, 144, 232, 84, 292, 144, 192, 112, 272, 96, 240, 120, 144, 140, 282, 92, 280, 96,
  180, 138, 276, 88, 200, 136, 144, 128, 270, 72, 268, 132, 176, 108, 208, 80, 262, 130, 168, 96,
  216, 84, 256, 128, 128, 126, 220, 72, 250, 100, 164, 120, 216, 80, 168, 120, 162, 110, 240, 64,
  238, 96, 156, 116, 184, 72, 232, 112, 120, 88, 228, 72, 226, 112, 120, 96, 222, 72, 192, 80, 144,
  108, 180, 72, 168, 106, 140, 104, 210, 48, 180, 96, 132, 102, 160, 64, 168, 100, 132, 80, 198, 60,
  196, 84, 96, 96, 192, 64, 190, 72, 108, 92, 160, 60, 144, 88, 120, 72, 180, 48, 178, 88, 116, 80,
  120, 56, 172, 84, 108, 64, 156, 48, 166, 82, 80, 80, 162, 54, 132, 64, 104, 78, 156, 48, 120, 60,
  96, 72, 150, 40, 148, 72, 84, 72, 112, 48, 120, 70, 92, 48, 138, 44, 136, 64, 72, 66, 108, 40, 130,
  48, 84, 64, 126, 36, 100, 60, 80, 60, 110, 32, 96, 58, 72, 56, 88, 36, 112, 48, 72, 40, 108, 36,
  106, 52, 48, 48, 102, 32, 100, 40, 60, 42, 96, 32, 72, 46, 60, 44, 72, 24, 88, 40, 56, 42, 64, 24,
  82, 40, 54, 32, 78, 24, 60, 36, 40, 36, 72, 24, 70, 24, 44, 32, 66, 20, 48, 32, 36, 30, 60, 16, 58,
  28, 36, 24, 40, 18, 52, 24, 32, 20, 42, 16, 46, 22, 24, 20, 42, 12, 40, 16, 24, 18, 36, 12, 24, 16,
  20, 16, 30, 8, 28, 12, 18, 12, 20, 8, 22, 10, 12, 8, 18, 6, 16, 8, 8, 6, 12, 4, 10, 4, 6, 4, 6, 2,
  4, 2, 2, 1, 1, 0]

/-- lower bounds for `φ 3999, φ 3998, …, φ 0` -/
def tl : List ℕ := tl0 ++ tl1 ++ tl2 ++ tl3 ++ tl4 ++ tl5 ++ tl6 ++ tl7 ++ tl8 ++ tl9

def isQ (q : ℕ) : Bool :=
  (Nat.ble 64 q && Nat.ble q 4000 && Nat.beq (Nat.gcd q 117288381359406970983270) 1) || ps.any (fun d => Nat.beq q d)

def cntc (q : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => bif Nat.beq (Nat.gcd q k) 1 then cntc q k + 1 else cntc q k

def lbOK (q v : ℕ) : Bool :=
  Nat.beq v 0 || (isQ q && Nat.ble (v + 1) q) ||
  ps.any (fun p => Nat.beq (q % p) 0 && !(Nat.beq (q / p) p) && isQ (q / p) &&
    Nat.ble v ((p - 1) * (q / p - 1))) || Nat.ble v (cntc q q)

set_option maxRecDepth 100000 in
theorem ps_all : ∀ m ∈ List.range 64, 2 ≤ m → (∃ d ∈ List.range m, 2 ≤ d ∧ m % d = 0) ∨ m ∈ ps := by
  decide +kernel

theorem ps_prime : ∀ p ∈ ps, p.Prime := by
  intro p hp
  simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    rw [h] <;> norm_num

theorem isQ_prime {p : ℕ} (hp : isQ p = true) : p.Prime := by
  simp only [isQ, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, List.any_eq_true, Nat.beq_eq] at hp
  rcases hp with ⟨⟨h2, h⟩, hp⟩ | ⟨d, hd, hp⟩
  · by_contra hn
    have h1 : p.minFac.Prime := Nat.minFac_prime (by omega)
    have h3 : p.minFac ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hn
    have h4 : p.minFac < 64 := by
      by_contra hc
      have := Nat.pow_le_pow_left (show 64 ≤ p.minFac by omega) 2
      omega
    have h5 : p.minFac ∈ ps := by
      refine (ps_all _ (List.mem_range.2 h4) h1.two_le).resolve_left ?_
      rintro ⟨d, hd, hd2, hd3⟩
      rw [List.mem_range] at hd
      rcases (Nat.dvd_prime h1).1 (Nat.dvd_of_mod_eq_zero hd3) with h | h <;> omega
    have h7 : ∀ d ∈ ps, 117288381359406970983270 % d = 0 := by decide +kernel
    have h6 := Nat.dvd_gcd (Nat.minFac_dvd p) (Nat.dvd_of_mod_eq_zero (h7 _ h5))
    rw [hp, Nat.dvd_one] at h6
    exact h1.one_lt.ne' h6
  · rw [hp]; exact ps_prime d hd

theorem cntc_eq (q k : ℕ) : cntc q k = ((Finset.range k).filter (fun a => q.Coprime a)).card := by
  induction k with
  | zero => simp [cntc]
  | succ k ih =>
    rw [cntc, Finset.range_add_one, Finset.filter_insert]
    by_cases h : Nat.gcd q k = 1
    · have h' : Nat.Coprime q k := h
      rw [if_pos h', Finset.card_insert_of_notMem (by simp), ← ih, h]; rfl
    · have h' : ¬ Nat.Coprime q k := h
      rw [if_neg h', ← ih]
      have : Nat.beq (Nat.gcd q k) 1 = false := by
        rw [← Bool.not_eq_true, Nat.beq_eq]; exact h
      rw [this]; rfl

theorem lbOK_spec {q v : ℕ} (h : lbOK q v = true) : v ≤ Nat.totient q := by
  simp only [lbOK, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, List.any_eq_true,
    Bool.not_eq_true'] at h
  rcases h with ((h | ⟨h1, h2⟩) | ⟨p, hp, ⟨⟨h1, h2⟩, h3⟩, h4⟩) | h
  · omega
  · rw [Nat.totient_prime (isQ_prime h1)]; omega
  · have pp := ps_prime p hp
    have pm := isQ_prime h3
    have e : q = p * (q / p) := (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h1)).symm
    have hne : p ≠ q / p := by
      intro e'
      rw [← Bool.not_eq_true, Nat.beq_eq] at h2
      exact h2 e'.symm
    rw [e, Nat.totient_mul ((Nat.coprime_primes pp pm).2 hne), Nat.totient_prime pp, Nat.totient_prime pm]
    exact h4
  · rw [cntc_eq] at h
    rw [Nat.totient_eq_card_coprime]; exact h

def top (c : ℕ → ℕ) : ℕ → ℕ → List ℕ → ℕ
  | 0, _, _ => 0
  | _ + 1, _, [] => 0
  | k + 1, j, v :: l => (v - c j) + top c k (j + 1) l

def TOK : ℕ → List ℕ → Prop
  | _, [] => True
  | B, v :: l => v ≤ Nat.totient B ∧ TOK (B - 1) l

theorem top_le (c : ℕ → ℕ) : ∀ (k j B : ℕ) (l : List ℕ), TOK B l →
    top c k j l ≤ ∑ i ∈ Finset.range k, (Nat.totient (B - i) - c (j + i)) := by
  intro k
  induction k with
  | zero => intro j B l _; simp [top]
  | succ k ih =>
    intro j B l h
    cases l with
    | nil => simp [top]
    | cons v l =>
      obtain ⟨h1, h2⟩ := h
      have := ih (j + 1) (B - 1) l h2
      rw [Finset.sum_range_succ', top]
      have e : ∀ i, B - 1 - i = B - (i + 1) := fun i => by omega
      have e' : ∀ i, j + 1 + i = j + (i + 1) := fun i => by omega
      simp only [e, e'] at this
      simp only [Nat.sub_zero, Nat.add_zero]
      omega

/-- step function bounding the number of moved rooks below order 820 -/
def tn (n : ℕ) : ℕ :=
  bif Nat.ble 541 n then 135 else
  bif Nat.ble 540 n then 129 else
  bif Nat.ble 539 n then 122 else
  bif Nat.ble 521 n then 115 else
  bif Nat.ble 419 n then 114 else
  bif Nat.ble 418 n then 108 else
  bif Nat.ble 337 n then 103 else
  bif Nat.ble 311 n then 102 else
  bif Nat.ble 307 n then 101 else
  bif Nat.ble 305 n then 99 else
  bif Nat.ble 221 n then 91 else
  bif Nat.ble 220 n then 85 else
  bif Nat.ble 209 n then 82 else
  bif Nat.ble 191 n then 78 else
  bif Nat.ble 179 n then 77 else
  bif Nat.ble 149 n then 74 else 69

def t2 (B : ℕ) : ℕ := max 136 ((B + 1) / 6 + 1)

def tst (B : ℕ) (l : List ℕ) : Bool :=
  (Nat.ble B 52 || Nat.ble (3 * (B - 1) + 1) (top (fun i => 2 + 2 * (2 * ((i + 2) / 2))) 24 0 l)) &&
  (Nat.ble B 67 || Nat.ble 819 B ||
    Nat.ble (tn (B + 1) - 2 + 1) (top (fun i => B + 2 - tn (B + 1) + 4 * (i + 1)) 30 0 l)) &&
  (Nat.ble B 134 || Nat.ble (t2 B - 2 + 1) (top (fun i => B + 2 - t2 B + 4 * (i + 1)) 30 0 l))

def pass : ℕ → List ℕ → Bool
  | 0, [] => true
  | 0, _ :: _ => false
  | _ + 1, [] => false
  | B + 1, v :: l => lbOK B v && tst B (v :: l) && pass B l

theorem pass_spec : ∀ (f : ℕ) (l : List ℕ), pass f l = true →
    TOK (f - 1) l ∧ ∀ B < f, ∃ l', TOK B l' ∧ tst B l' = true := by
  intro f
  induction f with
  | zero =>
    intro l h
    cases l with
    | nil => exact ⟨trivial, fun B hB => absurd hB (Nat.not_lt_zero _)⟩
    | cons v l => simp [pass] at h
  | succ B ih =>
    intro l h
    cases l with
    | nil => simp [pass] at h
    | cons v l =>
      simp only [pass, Bool.and_eq_true] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      obtain ⟨i1, i2⟩ := ih l h3
      have h4 : TOK B (v :: l) := ⟨lbOK_spec h1, i1⟩
      refine ⟨h4, fun B' hB' => ?_⟩
      rcases Nat.lt_or_ge B' B with h | h
      · exact i2 B' h
      · obtain rfl : B' = B := by omega
        exact ⟨_, h4, h2⟩

noncomputable def topF (c : ℕ → ℕ) (k : ℕ) : ℕ → List ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → List ℕ → ℕ) (fun _ _ => 0)
    (fun _ ih j l => List.rec (motive := fun _ => ℕ) 0
      (fun v t _ => Nat.add (Nat.sub v (c j)) (ih (Nat.succ j) t)) l) k

theorem topF_eq (c : ℕ → ℕ) (k : ℕ) : ∀ j l, topF c k j l = top c k j l := by
  induction k with
  | zero => intro j l; rfl
  | succ k ih =>
    intro j l
    cases l with
    | nil => rfl
    | cons v t => exact congrArg (fun x => Nat.add (Nat.sub v (c j)) x) (ih (j + 1) t)

noncomputable def tstF (B : ℕ) (l : List ℕ) : Bool :=
  (Nat.ble B 52 || Nat.ble (3 * (B - 1) + 1)
    (topF (fun i => Nat.add 2 (Nat.mul 2 (Nat.mul 2 (Nat.div (Nat.add i 2) 2)))) 24 0 l)) &&
  (Nat.ble B 67 || Nat.ble 819 B ||
    Nat.ble (tn (B + 1) - 2 + 1)
      (topF (fun i => Nat.add (B + 2 - tn (B + 1)) (Nat.mul 4 (Nat.succ i))) 30 0 l)) &&
  (Nat.ble B 134 || Nat.ble (t2 B - 2 + 1)
    (topF (fun i => Nat.add (B + 2 - t2 B) (Nat.mul 4 (Nat.succ i))) 30 0 l))

theorem tstF_eq (B : ℕ) (l : List ℕ) : tstF B l = tst B l := by
  simp only [tstF, topF_eq]; rfl

noncomputable def passF (f : ℕ) : List ℕ → Bool :=
  Nat.rec (motive := fun _ => List ℕ → Bool)
    (fun l => List.rec (motive := fun _ => Bool) true (fun _ _ _ => false) l)
    (fun B ih l => List.rec (motive := fun _ => Bool) false
      (fun v t _ => Bool.rec (motive := fun _ => Bool) false
        (Bool.rec (motive := fun _ => Bool) false (ih t) (tstF B l)) (lbOK B v)) l) f

theorem passF_eq (f : ℕ) : ∀ l, passF f l = pass f l := by
  induction f with
  | zero => intro l; cases l <;> rfl
  | succ B ih =>
    intro l
    cases l with
    | nil => rfl
    | cons v t =>
      have e : passF (B + 1) (v :: t) = Bool.rec (motive := fun _ => Bool) false
        (Bool.rec (motive := fun _ => Bool) false (passF B t) (tstF B (v :: t))) (lbOK B v) := rfl
      rw [e, pass, ih, tstF_eq]
      cases lbOK B v <;> cases tst B (v :: t) <;> rfl

set_option maxRecDepth 1000000 in
theorem passF_tl : passF 4000 tl = true := by decide +kernel

theorem pass_tl : pass 4000 tl = true := by rw [← passF_eq]; exact passF_tl

theorem sum_Q (B K : ℕ) (hK : K ≤ B) (f : ℕ → ℕ) :
    ∑ q ∈ (Finset.range K).image (fun i => B - i), f q = ∑ i ∈ Finset.range K, f (B - i) := by
  rw [Finset.sum_image]
  intro a ha b hb e
  simp only [Finset.coe_range, Set.mem_Iio] at ha hb
  dsimp only at e
  omega

theorem half_mid {n : ℕ} (h1 : 54 ≤ n) (h2 : n ≤ 4000)
    (h : ∀ Q : Finset ℕ, (∀ q ∈ Q, n ≤ 2 * q ∧ q < n) →
      ∑ q ∈ Q, (Nat.totient q - (2 + 2 * (2 * ((n - q + 1) / 2)))) ≤ 3 * (n - 2)) : False := by
  obtain ⟨B, rfl⟩ : ∃ B, n = B + 1 := ⟨n - 1, by omega⟩
  obtain ⟨l, a1, a2⟩ := (pass_spec 4000 tl pass_tl).2 B (by omega)
  simp only [tst, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq] at a2
  have a3 := a2.1.1.resolve_left (by omega)
  have a4 := top_le (fun i => 2 + 2 * (2 * ((i + 2) / 2))) 24 0 B l a1
  have := h ((Finset.range 24).image (fun i => B - i)) (by
    intro q hq
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hq
    rw [Finset.mem_range] at hi
    omega)
  rw [sum_Q B 24 (by omega)] at this
  have e : ∑ i ∈ Finset.range 24, (Nat.totient (B - i) - (2 + 2 * (2 * ((B + 1 - (B - i) + 1) / 2)))) =
      ∑ i ∈ Finset.range 24, (Nat.totient (B - i) - (2 + 2 * (2 * ((0 + i + 2) / 2)))) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [show B + 1 - (B - i) + 1 = 0 + i + 2 by omega]
  rw [e] at this
  omega

theorem grow (B K t : ℕ) (a : ℕ → ℕ)
    (h : t - 2 < ∑ i ∈ Finset.range K, (a i - (B + 2 - t + 4 * (i + 1)))) (r : ℕ) (hr : t ≤ r) :
    r ≤ B + 2 → r - 2 < ∑ i ∈ Finset.range K, (a i - (B + 2 - r + 4 * (i + 1))) := by
  induction r, hr using Nat.le_induction with
  | base => intro _; exact h
  | succ r hr ih =>
    intro h2
    have h3 := ih (by omega)
    obtain ⟨i, hi, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (show
      ∑ i ∈ Finset.range K, (a i - (B + 2 - r + 4 * (i + 1))) ≠ 0 by omega)
    have : ∑ i ∈ Finset.range K, (a i - (B + 2 - r + 4 * (i + 1))) <
        ∑ i ∈ Finset.range K, (a i - (B + 2 - (r + 1) + 4 * (i + 1))) :=
      Finset.sum_lt_sum (fun j _ => by omega) ⟨i, hi, by omega⟩
    omega

theorem invo_aux {B r t : ℕ} {l : List ℕ} (hB : 59 ≤ B) (hr : r ≤ B + 1) (a1 : TOK B l)
    (ht : t - 2 + 1 ≤ top (fun i => B + 2 - t + 4 * (i + 1)) 30 0 l)
    (h : ∀ Q : Finset ℕ, (∀ q ∈ Q, B < 2 * q ∧ 2 ≤ q ∧ q ≤ B) →
      ∑ q ∈ Q, (Nat.totient q - (B + 2 - r + 4 * (B - q + 1))) ≤ r - 2) : r < t := by
  by_contra hlt
  have a4 := top_le (fun i => B + 2 - t + 4 * (i + 1)) 30 0 B l a1
  simp only [Nat.zero_add] at a4
  have g := grow B 30 t (fun i => Nat.totient (B - i)) (by omega) r (by omega) (by omega)
  have := h ((Finset.range 30).image (fun i => B - i)) (by
    intro q hq
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hq
    rw [Finset.mem_range] at hi
    omega)
  rw [sum_Q B 30 (by omega)] at this
  have e : ∑ i ∈ Finset.range 30, (Nat.totient (B - i) - (B + 2 - r + 4 * (B - (B - i) + 1))) =
      ∑ i ∈ Finset.range 30, (Nat.totient (B - i) - (B + 2 - r + 4 * (i + 1))) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [show B - (B - i) + 1 = i + 1 by omega]
  rw [e] at this
  omega

theorem invo_small {B r : ℕ} (hB : B < 819) (hr : r ≤ B + 1)
    (h : ∀ Q : Finset ℕ, (∀ q ∈ Q, B < 2 * q ∧ 2 ≤ q ∧ q ≤ B) →
      ∑ q ∈ Q, (Nat.totient q - (B + 2 - r + 4 * (B - q + 1))) ≤ r - 2) : r < tn (B + 1) ∨ r ≤ 68 := by
  rcases Nat.lt_or_ge 67 B with h0 | h0
  · left
    obtain ⟨l, a1, a2⟩ := (pass_spec 4000 tl pass_tl).2 B (by omega)
    simp only [tst, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq] at a2
    exact invo_aux (by omega) hr a1 (a2.1.2.resolve_left (by omega)) h
  · right; omega

theorem invo_mid {B r : ℕ} (hB : B < 4000) (hr : r ≤ B + 1)
    (h : ∀ Q : Finset ℕ, (∀ q ∈ Q, B < 2 * q ∧ 2 ≤ q ∧ q ≤ B) →
      ∑ q ∈ Q, (Nat.totient q - (B + 2 - r + 4 * (B - q + 1))) ≤ r - 2) : r ≤ 135 ∨ 6 * r ≤ B + 1 := by
  rcases Nat.lt_or_ge 134 B with h0 | h0
  · obtain ⟨l, a1, a2⟩ := (pass_spec 4000 tl pass_tl).2 B (by omega)
    simp only [tst, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq] at a2
    have := invo_aux (by omega) hr a1 (a2.2.resolve_left (by omega)) h
    rw [t2] at this
    omega
  · left; omega

/-- reverse the first `2 k` entries of the identity -/
def famf (n k : ℕ) (hk : 2 * k ≤ n) (x : Fin n) : Fin n :=
  if h : (x : ℕ) < 2 * k then ⟨2 * k - 1 - x, by have := x.2; omega⟩ else x

theorem famf_inv (n k : ℕ) (hk : 2 * k ≤ n) : Function.Involutive (famf n k hk) := by
  intro x
  by_cases h : (x : ℕ) < 2 * k
  · have h2 : 2 * k - 1 - (x : ℕ) < 2 * k := by omega
    have e : famf n k hk x = ⟨2 * k - 1 - x, by have := x.2; omega⟩ := by simp only [famf, h, dif_pos]
    rw [e]
    simp only [famf, h2, dif_pos]
    ext; simp; omega
  · simp only [famf, h, dif_neg, not_false_eq_true]

def fam (n k : ℕ) (hk : 2 * k ≤ n) : P n := (famf_inv n k hk).toPerm

def cop (k : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range k ×ˢ Finset.Ico k (3 * k)).filter (fun p => Nat.gcd (2 * p.1 + 1) (2 * p.2 + 1) = 1)

theorem fam_card (n k : ℕ) (h : 4 * k ≤ n) : (cop k).card ≤ (directions (fam n k (by omega))).card := by
  refine Finset.card_le_card_of_injOn (fun p => (p.2 - p.1, p.1 + p.2 + 1)) ?_ ?_
  · rintro ⟨i, j⟩ hp
    simp only [cop, Finset.coe_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Ico,
      Set.mem_ofPred_eq] at hp
    obtain ⟨⟨hi, hj1, hj2⟩, hc⟩ := hp
    refine (mem_dirs _ _).2 ⟨⟨k - 1 - i, by omega⟩, ⟨k + j, by omega⟩, ?_, ?_⟩
    · intro e; have := congrArg Fin.val e; simp at this; omega
    · have e1 : (fam n k (by omega) ⟨k - 1 - i, by omega⟩ : ℕ) = k + i := by
        have : k - 1 - i < 2 * k := by omega
        simp only [fam, Function.Involutive.coe_toPerm, famf, this, dif_pos]; omega
      have e2 : (fam n k (by omega) ⟨k + j, by omega⟩ : ℕ) = k + j := by
        have : ¬ (k + j < 2 * k) := by omega
        simp only [fam, Function.Involutive.coe_toPerm, famf, this, dif_neg, not_false_eq_true]
      rw [dr, e1, e2, direction_comm]
      have e3 : Nat.dist (k + i) (k + j) = j - i := by simp only [Nat.dist]; omega
      have e4 : Nat.dist (k - 1 - i) (k + j) = i + j + 1 := by simp only [Nat.dist]; omega
      simp only [e3, e4]
      refine direction_coprime (by omega) ?_
      refine Nat.dvd_one.1 ?_
      have d1 := Nat.gcd_dvd_left (j - i) (i + j + 1)
      have d2 := Nat.gcd_dvd_right (j - i) (i + j + 1)
      have d3 := Nat.dvd_add d1 d2
      have d4 := Nat.dvd_sub d2 d1
      rw [show j - i + (i + j + 1) = 2 * j + 1 by omega] at d3
      rw [show i + j + 1 - (j - i) = 2 * i + 1 by omega] at d4
      have := Nat.dvd_gcd d4 d3
      rwa [hc] at this
  · rintro ⟨i, j⟩ hp ⟨i', j'⟩ hp' e
    simp only [cop, Finset.coe_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Ico,
      Set.mem_ofPred_eq] at hp hp'
    simp only [Prod.mk.injEq] at e ⊢
    omega

theorem prog_count (a N l : ℕ) :
    (((Finset.Ico a (a + N)).filter (fun j => (2 * l + 1) ∣ 2 * j + 1)).card : ℚ)
      ≤ N / (2 * l + 1 : ℚ) + 1 := by
  have h0 : (Finset.Ico a (a + N)).filter (fun j => (2 * l + 1) ∣ 2 * j + 1) ⊆
      (Finset.Ico a (a + N)).filter (fun j => j ≡ l [MOD (2 * l + 1)]) := by
    intro j hj
    rw [Finset.mem_filter] at hj ⊢
    refine ⟨hj.1, ?_⟩
    have hc : Nat.Coprime (2 * l + 1) 2 := by simp
    have : 2 * j + 1 ≡ 2 * l + 1 [MOD (2 * l + 1)] := by
      rw [Nat.ModEq, Nat.mod_self, Nat.mod_eq_zero_of_dvd hj.2]
    exact Nat.ModEq.cancel_left_of_coprime hc (Nat.ModEq.add_right_cancel' 1 this)
  have h1 := Nat.Ico_filter_modEq_card a (a + N) (r := 2 * l + 1) (by omega) l
  have h2 : (((Finset.Ico a (a + N)).filter (fun j => (2 * l + 1) ∣ 2 * j + 1)).card : ℤ) ≤ _ :=
    (Int.ofNat_le.2 (Finset.card_le_card h0)).trans h1.le
  have hpos : (0 : ℚ) < 2 * l + 1 := by positivity
  rcases le_max_iff.1 h2 with h | h
  · have h3 : (((Finset.Ico a (a + N)).filter (fun j => (2 * l + 1) ∣ 2 * j + 1)).card : ℚ) ≤ _ :=
      Int.cast_le.2 h
    push_cast at h3
    have c1 := Int.ceil_lt_add_one (((a : ℚ) + N - l) / (2 * l + 1))
    have c2 := Int.le_ceil (((a : ℚ) - l) / (2 * l + 1))
    have e : ((a : ℚ) + N - l) / (2 * l + 1) = ((a : ℚ) - l) / (2 * l + 1) + N / (2 * l + 1) := by
      rw [← add_div]; congr 1; ring
    linarith
  · have h3 : (((Finset.Ico a (a + N)).filter (fun j => (2 * l + 1) ∣ 2 * j + 1)).card : ℚ) ≤ 0 := by
      exact_mod_cast h
    have : (0 : ℚ) ≤ N / (2 * l + 1 : ℚ) := by positivity
    linarith

theorem tele (k : ℕ) (hk : 1 ≤ k) :
    ∑ l ∈ Finset.Ico 1 k, (1 / (l : ℚ) - 1 / ((l + 1 : ℕ) : ℚ)) = 1 / ((1 : ℕ) : ℚ) - 1 / (k : ℚ) := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ m hm ih => rw [Finset.sum_Ico_succ_top hm, ih]; ring

theorem cop_card (k : ℕ) (hk : 1 ≤ k) :
    (2 * (k : ℚ) ^ 2) ≤ (cop k).card + ((2 * (k : ℚ) ^ 2 + 30 * k) / 4 + k * (3 * k / 40 + 1)) := by
  classical
  set A : Finset (ℕ × ℕ) := Finset.range k ×ˢ Finset.Ico k (3 * k) with hA
  have hAc : A.card = 2 * k ^ 2 := by
    rw [hA, Finset.card_product, Finset.card_range, Nat.card_Ico, show 3 * k - k = 2 * k by omega]; ring
  have h1 := Finset.card_filter_add_card_filter_not (s := A)
    (fun p => Nat.gcd (2 * p.1 + 1) (2 * p.2 + 1) = 1)
  have h2 : A.filter (fun p => ¬ Nat.gcd (2 * p.1 + 1) (2 * p.2 + 1) = 1) ⊆
      (Finset.Ico 1 k).biUnion (fun l =>
        ((Finset.Ico 0 (0 + k)).filter (fun j => (2 * l + 1) ∣ 2 * j + 1)) ×ˢ
        ((Finset.Ico k (k + 2 * k)).filter (fun j => (2 * l + 1) ∣ 2 * j + 1))) := by
    rintro ⟨i, j⟩ hp
    simp only [hA, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Ico] at hp
    obtain ⟨⟨hi, hj1, hj2⟩, hc⟩ := hp
    have d1 := Nat.gcd_dvd_left (2 * i + 1) (2 * j + 1)
    have d2 := Nat.gcd_dvd_right (2 * i + 1) (2 * j + 1)
    have hodd : Odd (Nat.gcd (2 * i + 1) (2 * j + 1)) := Odd.of_dvd_nat ⟨i, rfl⟩ d1
    obtain ⟨l, hl⟩ := hodd
    have hle := Nat.le_of_dvd (by omega) d1
    rw [hl] at d1 d2 hc hle
    simp only [Finset.mem_biUnion, Finset.mem_Ico, Finset.mem_product, Finset.mem_filter]
    exact ⟨l, ⟨by omega, by omega⟩, ⟨⟨by omega, by omega⟩, d1⟩, ⟨⟨by omega, by omega⟩, d2⟩⟩
  have h3 := (Finset.card_le_card h2).trans Finset.card_biUnion_le
  have hkq : (1 : ℚ) ≤ k := by exact_mod_cast hk
  have h4 : ∀ l ∈ Finset.Ico 1 k,
      (((((Finset.Ico 0 (0 + k)).filter (fun j => (2 * l + 1) ∣ 2 * j + 1)) ×ˢ
        ((Finset.Ico k (k + 2 * k)).filter (fun j => (2 * l + 1) ∣ 2 * j + 1))).card : ℕ) : ℚ) ≤
      (2 * (k : ℚ) ^ 2 + 30 * k) / 4 * (1 / (l : ℚ) - 1 / ((l + 1 : ℕ) : ℚ)) + (3 * k / 40 + 1) := by
    intro l hl
    rw [Finset.mem_Ico] at hl
    rw [Finset.card_product]
    have hl1 : (1 : ℚ) ≤ l := by exact_mod_cast hl.1
    have p1 := prog_count 0 k l
    have p2 := prog_count k (2 * k) l
    push_cast at p1 p2 ⊢
    have n1 : (0 : ℚ) ≤ ((Finset.Ico 0 (0 + k)).filter (fun j => (2 * l + 1) ∣ 2 * j + 1)).card := by positivity
    have n2 : (0 : ℚ) ≤ ((Finset.Ico k (k + 2 * k)).filter (fun j => (2 * l + 1) ∣ 2 * j + 1)).card := by positivity
    set x : ℚ := 1 / (2 * l + 1 : ℚ) with hx
    have e1 : (k : ℚ) / (2 * l + 1) = k * x := by rw [hx]; ring
    have e2 : (2 * k : ℚ) / (2 * l + 1) = 2 * k * x := by rw [hx]; ring
    rw [e1] at p1
    rw [e2] at p2
    have hx0 : 0 ≤ x := by positivity
    have h5 := mul_le_mul p1 p2 n2 (by positivity)
    refine h5.trans ?_
    have h6 : x ^ 2 ≤ 1 / 4 * (1 / (l : ℚ) - 1 / (l + 1)) := by
      rw [hx, div_sub_div _ _ (by positivity) (by positivity), one_div_pow, div_mul_div_comm,
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have h7 : x ≤ 1 / 40 + 10 * x ^ 2 := by nlinarith [sq_nonneg (x - 1 / 20)]
    have h8 : (k * x + 1) * (2 * k * x + 1) = 2 * (k : ℚ) ^ 2 * x ^ 2 + 3 * k * x + 1 := by ring
    rw [h8]
    have h9 : 3 * (k : ℚ) * x ≤ 3 * k * (1 / 40 + 10 * x ^ 2) := by gcongr
    have h10 : (2 * (k : ℚ) ^ 2 + 30 * k) * x ^ 2 ≤
        (2 * (k : ℚ) ^ 2 + 30 * k) * (1 / 4 * (1 / (l : ℚ) - 1 / (l + 1))) := by gcongr
    linarith
  have h5 : ((∑ l ∈ Finset.Ico 1 k, (((Finset.Ico 0 (0 + k)).filter (fun j => (2 * l + 1) ∣ 2 * j + 1)) ×ˢ
        ((Finset.Ico k (k + 2 * k)).filter (fun j => (2 * l + 1) ∣ 2 * j + 1))).card : ℕ) : ℚ) ≤
      (2 * (k : ℚ) ^ 2 + 30 * k) / 4 + k * (3 * k / 40 + 1) := by
    rw [Nat.cast_sum]
    refine (Finset.sum_le_sum h4).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    have tel : ∑ l ∈ Finset.Ico 1 k, (1 / (l : ℚ) - 1 / ((l + 1 : ℕ) : ℚ)) = 1 / ((1 : ℕ) : ℚ) - 1 / (k : ℚ) :=
      tele k hk
    rw [tel]
    have t1 : (1 / ((1 : ℕ) : ℚ) - 1 / (k : ℚ)) ≤ 1 := by
      have : (0 : ℚ) ≤ 1 / (k : ℚ) := by positivity
      push_cast; linarith
    have t2 : ((k - 1 : ℕ) : ℚ) ≤ k := by exact_mod_cast Nat.sub_le k 1
    gcongr
    · exact mul_le_of_le_one_right (by positivity) t1
  have h6 : ((A.filter (fun p => ¬ Nat.gcd (2 * p.1 + 1) (2 * p.2 + 1) = 1)).card : ℚ) ≤ _ :=
    (Nat.cast_le.2 h3).trans h5
  have h7 : ((cop k).card : ℚ) + (A.filter (fun p => ¬ Nat.gcd (2 * p.1 + 1) (2 * p.2 + 1) = 1)).card
      = 2 * (k : ℚ) ^ 2 := by
    rw [cop, ← hA]; rw [hAc] at h1; exact_mod_cast h1
  linarith

theorem fam_big (n r : ℕ) (hn : 820 ≤ n) (hr : 6 * r ≤ n) :
    ∃ t : P n, 4 + r * (2 * n - r - 2) < 4 * (directions t).card := by
  refine ⟨fam n (n / 4) (by omega), ?_⟩
  have h1 := fam_card n (n / 4) (by omega)
  have h2 := cop_card (n / 4) (by omega)
  have h1q : ((cop (n / 4)).card : ℚ) ≤ (directions (fam n (n / 4) (by omega))).card := by exact_mod_cast h1
  set k := n / 4 with hk
  have k1 : 205 ≤ k := by omega
  have k2 : n ≤ 4 * k + 3 := by omega
  have k1q : (205 : ℚ) ≤ k := by exact_mod_cast k1
  have k2q : (n : ℚ) ≤ 4 * k + 3 := by exact_mod_cast k2
  have hrq : 6 * (r : ℚ) ≤ n := by exact_mod_cast hr
  have hr0 : (0 : ℚ) ≤ r := by positivity
  have e : ((2 * n - r - 2 : ℕ) : ℚ) = 2 * n - r - 2 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  have : ((4 + r * (2 * n - r - 2) : ℕ) : ℚ) < ((4 * (directions (fam n k (by omega))).card : ℕ) : ℚ) := by
    push_cast
    rw [e]
    have hn0 : (820 : ℚ) ≤ n := by exact_mod_cast hn
    have b1 : (r : ℚ) * (2 * n - r - 2) ≤ n / 6 * (2 * n - n / 6) := by nlinarith
    have b2 : (n : ℚ) / 6 * (2 * n - n / 6) ≤ 11 / 36 * (4 * k + 3) ^ 2 := by nlinarith
    nlinarith
  exact_mod_cast this

def nth : List ℕ → ℕ → ℕ
  | [], _ => 0
  | v :: _, 0 => v
  | _ :: l, k + 1 => nth l k

/-- number of different entries of the list that are not yet marked in the bit mask -/
def cntNew : List ℕ → ℕ → ℕ
  | [], _ => 0
  | a :: l, m => bif Nat.testBit m a then cntNew l m else cntNew l (m ||| 2 ^ a) + 1

theorem cntNew_eq : ∀ (l : List ℕ) (m : ℕ),
    cntNew l m = (l.toFinset.filter (fun a => Nat.testBit m a = false)).card := by
  intro l
  induction l with
  | nil => intro m; simp [cntNew]
  | cons a l ih =>
    intro m
    rw [cntNew]
    cases h : Nat.testBit m a with
    | true =>
      rw [cond_true, ih]
      congr 1
      ext x
      simp only [List.toFinset_cons, Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨Or.inr h1, h2⟩
      · rintro ⟨h1 | h1, h2⟩
        · rw [h1, h] at h2; exact absurd h2 (by simp)
        · exact ⟨h1, h2⟩
    | false =>
      rw [cond_false, ih]
      have : (a :: l).toFinset.filter (fun x => Nat.testBit m x = false) =
          insert a (l.toFinset.filter (fun x => Nat.testBit (m ||| 2 ^ a) x = false)) := by
        ext x
        simp only [List.toFinset_cons, Finset.mem_filter, Finset.mem_insert, Nat.testBit_or,
          Nat.testBit_two_pow, Bool.or_eq_false_iff, decide_eq_false_iff_not]
        constructor
        · rintro ⟨h1 | h1, h2⟩
          · exact Or.inl h1
          · by_cases e : x = a
            · exact Or.inl e
            · exact Or.inr ⟨h1, h2, fun e' => e e'.symm⟩
        · rintro (h1 | ⟨h1, h2, h3⟩)
          · rw [h1]; exact ⟨Or.inl rfl, h⟩
          · exact ⟨Or.inr h1, h2⟩
      rw [this, Finset.card_insert_of_notMem]
      simp [Nat.testBit_or, Nat.testBit_two_pow]

theorem cntNew_zero (l : List ℕ) : cntNew l 0 = l.toFinset.card := by
  rw [cntNew_eq]; simp

/-- primitive gaps `a ≤ q` between corresponding entries of two lists -/
def gapsL (q : ℕ) : List ℕ → List ℕ → List ℕ
  | x :: xs, y :: ys =>
    bif Nat.ble (Nat.dist x y) q && Nat.beq (Nat.gcd (Nat.dist x y) q) 1 then
      Nat.dist x y :: gapsL q xs ys else gapsL q xs ys
  | _, _ => []

theorem gapsL_spec (q : ℕ) : ∀ (A B : List ℕ) (a : ℕ), a ∈ gapsL q A B →
    ∃ x, x < A.length ∧ x < B.length ∧ a = Nat.dist (nth A x) (nth B x) ∧ a ≤ q ∧ Nat.gcd a q = 1 := by
  intro A
  induction A with
  | nil => intro B a h; simp [gapsL] at h
  | cons x xs ih =>
    intro B a h
    cases B with
    | nil => simp [gapsL] at h
    | cons y ys =>
      rw [gapsL] at h
      have rec' : a ∈ gapsL q xs ys → ∃ z, z < (x :: xs).length ∧ z < (y :: ys).length ∧
          a = Nat.dist (nth (x :: xs) z) (nth (y :: ys) z) ∧ a ≤ q ∧ Nat.gcd a q = 1 := by
        intro h
        obtain ⟨z, z1, z2, z3, z4⟩ := ih ys a h
        exact ⟨z + 1, by simpa using z1, by simpa using z2, z3, z4⟩
      cases hc : (Nat.ble (Nat.dist x y) q && Nat.beq (Nat.gcd (Nat.dist x y) q) 1) with
      | false => rw [hc, cond_false] at h; exact rec' h
      | true =>
        rw [hc, cond_true, List.mem_cons] at h
        rcases h with h | h
        · simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hc
          rw [← h] at hc
          exact ⟨0, by simp, by simp, h, hc.1, hc.2⟩
        · exact rec' h

theorem nth_drop : ∀ (A : List ℕ) (q x : ℕ), nth (A.drop q) x = nth A (q + x) := by
  intro A
  induction A with
  | nil => intro q x; simp [nth]
  | cons v l ih =>
    intro q x
    cases q with
    | zero => simp
    | succ q => rw [List.drop_succ_cons, ih, show q + 1 + x = (q + x) + 1 by omega, nth]

def tot (L M : List ℕ) : ℕ → ℕ
  | 0 => 0
  | q + 1 => tot L M q + cntNew (gapsL (q + 1) L (L.drop (q + 1)) ++ gapsL (q + 1) M (M.drop (q + 1))) 0

def chkI (L : List ℕ) (m : ℕ) : List ℕ → ℕ → Bool
  | [], _ => true
  | x :: l, i => Nat.beq (nth L x) i && Nat.ble (x + 1) m && chkI L m l (i + 1)

theorem chkI_spec (L : List ℕ) (m : ℕ) : ∀ (M : List ℕ) (i : ℕ), chkI L m M i = true →
    ∀ j < M.length, nth L (nth M j) = i + j ∧ nth M j < m := by
  intro M
  induction M with
  | nil => intro i _ j hj; simp at hj
  | cons x l ih =>
    intro i h j hj
    simp only [chkI, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    cases j with
    | zero => exact ⟨h1, h2⟩
    | succ j =>
      have := ih (i + 1) h3 j (by simpa using hj)
      rw [nth]
      exact ⟨by rw [this.1]; omega, this.2⟩

/-- there is a placement of order `m` with at least `c` directions -/
def W (m c : ℕ) : Prop := ∃ t : P m, c ≤ (directions t).card

def okW (m c : ℕ) (L M : List ℕ) : Bool :=
  Nat.beq L.length (m + 1) && Nat.beq M.length (m + 1) && chkI L (m + 1) M 0 && Nat.ble c (tot L M m)

theorem wit (m c : ℕ) (L M : List ℕ) (h : okW m c L M = true) : W (m + 1) c := by
  simp only [okW, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have h5 := chkI_spec L (m + 1) M 0 h3
  rw [h2] at h5
  let f : Fin (m + 1) → Fin (m + 1) := fun j => ⟨nth M j, (h5 j j.2).2⟩
  have finj : Function.Injective f := by
    intro a b e
    have e' : nth M a = nth M b := congrArg Fin.val e
    have a1 := (h5 a a.2).1
    have b1 := (h5 b b.2).1
    rw [e', b1] at a1
    ext; omega
  let e : P (m + 1) := Equiv.ofBijective f (Finite.injective_iff_bijective.1 finj)
  have he : ∀ j, e j = f j := fun j => rfl
  have hL : ∀ x : Fin (m + 1), ((e.symm x : Fin (m + 1)) : ℕ) = nth L x := by
    intro x
    obtain ⟨j, rfl⟩ := e.surjective x
    rw [Equiv.symm_apply_apply, he]
    have := (h5 j j.2).1
    simp only [f]; omega
  refine ⟨e.symm, h4.trans ?_⟩
  rw [card_eq]
  have key : ∀ q, q ≤ m → tot L M q ≤ ∑ i ∈ Finset.range (q + 1), (Old e.symm i).card := by
    intro q
    induction q with
    | zero => intro _; simp [tot]
    | succ q ih =>
      intro hq
      rw [Finset.sum_range_succ, tot]
      refine Nat.add_le_add (ih (by omega)) ?_
      rw [cntNew_zero]
      refine Finset.card_le_card fun a ha => ?_
      rw [List.mem_toFinset, List.mem_append] at ha
      rw [mem_Old]
      rcases ha with ha | ha
      · obtain ⟨x, x1, x2, x3, x4, x5⟩ := gapsL_spec _ _ _ _ ha
        rw [List.length_drop] at x2
        rw [nth_drop] at x3
        refine (mem_dirs _ _).2 ⟨⟨x, by omega⟩, ⟨q + 1 + x, by omega⟩, ?_, ?_⟩
        · intro e; have := congrArg Fin.val e; dsimp only at this; omega
        · rw [dr, hL, hL, direction_comm, ← x3]
          have : Nat.dist x (q + 1 + x) = q + 1 := by simp only [Nat.dist]; omega
          simp only [this]
          exact direction_coprime x4 x5
      · obtain ⟨x, x1, x2, x3, x4, x5⟩ := gapsL_spec _ _ _ _ ha
        rw [List.length_drop] at x2
        rw [nth_drop] at x3
        refine (mem_dirs _ _).2 ⟨e ⟨x, by omega⟩, e ⟨q + 1 + x, by omega⟩, ?_, ?_⟩
        · intro e'; have := congrArg Fin.val (e.injective e'); dsimp only at this; omega
        · rw [dr, Equiv.symm_apply_apply, Equiv.symm_apply_apply, he, he]
          have : Nat.dist x (q + 1 + x) = q + 1 := by simp only [Nat.dist]; omega
          simp only [this, f]
          rw [← x3]
          exact direction_coprime x4 x5
  exact key m le_rfl

theorem W_mono {m n c : ℕ} (h : m ≤ n) (hw : W m c) : W n c := by
  obtain ⟨t, ht⟩ := hw
  refine ⟨t.viaFintypeEmbedding (Fin.castLEEmb h), ht.trans (Finset.card_le_card ?_)⟩
  intro d hd
  obtain ⟨x, y, hxy, rfl⟩ := (mem_dirs _ _).1 hd
  refine (mem_dirs _ _).2 ⟨Fin.castLEEmb h x, Fin.castLEEmb h y, fun e => hxy ((Fin.castLEEmb h).injective e), ?_⟩
  have e1 := fun z => Equiv.Perm.viaFintypeEmbedding_apply_image t (Fin.castLEEmb h) z
  rw [dr, e1, e1]
  rfl

/-- upper bounds for `φ j, φ (j+1), …` -/
def UOK : ℕ → List ℕ → Prop
  | _, [] => True
  | j, v :: l => Nat.totient j ≤ v ∧ UOK (j + 1) l

def uchk : ℕ → List ℕ → Bool
  | _, [] => true
  | j, v :: l => Nat.ble (cntc j j) v && uchk (j + 1) l

theorem uchk_spec : ∀ (l : List ℕ) (j : ℕ), uchk j l = true → UOK j l := by
  intro l
  induction l with
  | nil => intro j _; trivial
  | cons v l ih =>
    intro j h
    simp only [uchk, Bool.and_eq_true, Nat.ble_eq] at h
    refine ⟨?_, ih _ h.2⟩
    rw [Nat.totient_eq_card_coprime, ← cntc_eq]; exact h.1

def udl (g : ℕ → ℕ) : List ℕ → ℕ → ℕ
  | v :: l, m + 1 => min v (g (m + 1)) + udl g l m
  | _, _ => 0

theorem udl_spec (g : ℕ → ℕ) : ∀ (m j : ℕ) (l : List ℕ), UOK j l → m ≤ l.length →
    ∑ i ∈ Finset.range m, min (Nat.totient (j + i)) (g (m - i)) ≤ udl g l m := by
  intro m
  induction m with
  | zero => intro j l _ _; simp
  | succ m ih =>
    intro j l h hl
    cases l with
    | nil => simp at hl
    | cons v l =>
      obtain ⟨h1, h2⟩ := h
      have := ih (j + 1) l h2 (by simpa using hl)
      rw [Finset.sum_range_succ', udl]
      have e : ∀ i, j + 1 + i = j + (i + 1) := fun i => by omega
      have e' : ∀ i, m + 1 - (i + 1) = m - i := fun i => by omega
      simp only [e] at this
      simp only [e', Nat.add_zero, Nat.sub_zero]
      have h3 : min (Nat.totient j) (g (m + 1)) ≤ min v (g (m + 1)) := min_le_min_right _ h1
      omega

/-! Faster forms of the same functions for evaluation in the kernel -/

noncomputable def nthF (L : List ℕ) : ℕ → ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun v _ ih k => Nat.rec (motive := fun _ => ℕ) v (fun k' _ => ih k') k) L

theorem nthF_eq (L : List ℕ) : ∀ k, nthF L k = nth L k := by
  induction L with
  | nil => intro k; rfl
  | cons v l ih =>
    intro k
    cases k with
    | zero => rfl
    | succ k => exact ih k

noncomputable def cntF (l : List ℕ) : ℕ → ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun a _ ih m => Bool.rec (motive := fun _ => ℕ) (ih m) (Nat.succ (ih (Nat.lor m (Nat.pow 2 a))))
      (Nat.beq (Nat.land 1 (Nat.shiftRight m a)) 0)) l

theorem cntF_eq (l : List ℕ) : ∀ m, cntF l m = cntNew l m := by
  induction l with
  | nil => intro m; rfl
  | cons a l ih =>
    intro m
    have e : Nat.testBit m a = !(Nat.beq (Nat.land 1 (Nat.shiftRight m a)) 0) := by
      have h : ∀ z : ℕ, (z != 0) = !(Nat.beq z 0) := by intro z; cases z <;> rfl
      exact h _
    have e2 : cntF (a :: l) m = Bool.rec (motive := fun _ => ℕ) (cntF l m)
      (Nat.succ (cntF l (Nat.lor m (Nat.pow 2 a)))) (Nat.beq (Nat.land 1 (Nat.shiftRight m a)) 0) := rfl
    rw [e2, cntNew, e]
    cases Nat.beq (Nat.land 1 (Nat.shiftRight m a)) 0 with
    | true => exact congrArg Nat.succ (ih _)
    | false => exact ih m

/-- one step of `gapsL` -/
noncomputable def stp (q : ℕ) (r : List ℕ) (d : ℕ) : List ℕ :=
  Bool.rec (motive := fun _ => List ℕ) r
    (Bool.rec (motive := fun _ => List ℕ) r (d :: r) (Nat.beq (Nat.gcd d q) 1)) (Nat.ble d q)

noncomputable def gapsF (q : ℕ) (e : List ℕ) (A : List ℕ) : List ℕ → List ℕ :=
  List.rec (motive := fun _ => List ℕ → List ℕ) (fun _ => e)
    (fun x _ ih B => List.rec (motive := fun _ => List ℕ) e
      (fun y ys _ => stp q (ih ys) (Nat.add (Nat.sub x y) (Nat.sub y x))) B) A

theorem gapsF_eq (q : ℕ) (e A : List ℕ) : ∀ B, gapsF q e A B = gapsL q A B ++ e := by
  induction A with
  | nil => intro B; cases B <;> rfl
  | cons x xs ih =>
    intro B
    cases B with
    | nil => rfl
    | cons y ys =>
      have e2 : gapsF q e (x :: xs) (y :: ys) = stp q (gapsF q e xs ys) (Nat.dist x y) := rfl
      rw [e2, gapsL, stp, ih]
      cases Nat.ble (Nat.dist x y) q with
      | false => rfl
      | true => cases Nat.beq (Nat.gcd (Nat.dist x y) q) 1 <;> rfl

noncomputable def dropF (n : ℕ) : List ℕ → List ℕ :=
  Nat.rec (motive := fun _ => List ℕ → List ℕ) (fun l => l)
    (fun _ ih l => List.rec (motive := fun _ => List ℕ) [] (fun _ t _ => ih t) l) n

theorem dropF_eq (n : ℕ) : ∀ l, dropF n l = l.drop n := by
  induction n with
  | zero => intro l; rfl
  | succ n ih =>
    intro l
    cases l with
    | nil => rfl
    | cons v l => exact ih l

noncomputable def totF (L M : List ℕ) (n : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0
    (fun q ih => Nat.add ih (cntF (gapsF (Nat.succ q) (gapsF (Nat.succ q) [] M (dropF (Nat.succ q) M)) L
      (dropF (Nat.succ q) L)) 0)) n

theorem totF_eq (L M : List ℕ) (n : ℕ) : totF L M n = tot L M n := by
  induction n with
  | zero => rfl
  | succ q ih =>
    have e : totF L M (q + 1) = totF L M q + cntF (gapsF (q + 1) (gapsF (q + 1) [] M (dropF (q + 1) M)) L
      (dropF (q + 1) L)) 0 := rfl
    rw [e, tot, ih, cntF_eq, gapsF_eq, gapsF_eq, dropF_eq, dropF_eq, List.append_nil]

noncomputable def chkF (L : List ℕ) (m : ℕ) (M : List ℕ) : ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
    (fun x _ ih i => Bool.rec (motive := fun _ => Bool) false
      (Bool.rec (motive := fun _ => Bool) false (ih (Nat.succ i)) (Nat.ble (Nat.succ x) m))
      (Nat.beq (nthF L x) i)) M

theorem chkF_eq (L : List ℕ) (m : ℕ) (M : List ℕ) : ∀ i, chkF L m M i = chkI L m M i := by
  induction M with
  | nil => intro i; rfl
  | cons x l ih =>
    intro i
    have e : chkF L m (x :: l) i = Bool.rec (motive := fun _ => Bool) false
      (Bool.rec (motive := fun _ => Bool) false (chkF L m l (i + 1)) (Nat.ble (x + 1) m))
      (Nat.beq (nthF L x) i) := rfl
    rw [e, chkI, nthF_eq, ih]
    cases Nat.beq (nth L x) i <;> cases Nat.ble (x + 1) m <;> rfl

noncomputable def okF (m c : ℕ) (L M : List ℕ) : Bool :=
  Nat.beq L.length (m + 1) && Nat.beq M.length (m + 1) && chkF L (m + 1) M 0 && Nat.ble c (totF L M m)

theorem witF' (m c : ℕ) (L M : List ℕ) (h : okF m c L M = true) : W (m + 1) c := by
  refine wit m c L M ?_
  rw [okF, chkF_eq, totF_eq] at h
  exact h

set_option maxRecDepth 100000 in
theorem w538 : W 538 50330 := witF' 537 50330
    [438, 237, 436, 147, 358, 31, 532, 309, 422, 265, 486, 29, 226, 103, 338, 109, 366, 113, 172, 477,
    332, 93, 504, 313, 430, 139, 284, 283, 292, 239, 518, 357, 256, 285, 126, 59, 428, 261, 460, 133,
    318, 43, 404, 345, 478, 27, 408, 169, 302, 187, 454, 219, 480, 221, 442, 181, 418, 367, 360, 47,
    464, 193, 310, 97, 432, 67, 506, 349, 463, 369, 459, 203, 364, 17, 394, 213, 498, 11, 488, 453,
    136, 341, 120, 499, 526, 451, 220, 225, 214, 259, 392, 49, 470, 223, 368, 48, 448, 61, 334, 101,
    388, 401, 316, 13, 170, 325, 208, 403, 290, 433, 434, 117, 340, 89, 344, 201, 286, 335, 474, 217,
    412, 124, 376, 279, 212, 76, 512, 1, 112, 391, 240, 54, 435, 79, 520, 37, 420, 413, 400, 243, 424,
    235, 530, 157, 350, 70, 278, 383, 439, 130, 166, 148, 473, 291, 444, 257, 317, 196, 179, 258, 342,
    199, 505, 8, 410, 69, 396, 125, 319, 57, 524, 41, 514, 287, 500, 146, 188, 343, 528, 9, 483, 178,
    128, 45, 468, 107, 247, 65, 517, 307, 447, 145, 452, 154, 281, 397, 339, 6, 415, 25, 398, 91, 525,
    12, 484, 10, 466, 163, 321, 143, 445, 441, 469, 229, 450, 271, 536, 73, 152, 419, 359, 323, 493,
    328, 111, 288, 534, 295, 421, 121, 533, 194, 372, 39, 511, 92, 515, 81, 492, 162, 527, 245, 370,
    224, 301, 409, 510, 200, 529, 135, 270, 204, 296, 205, 389, 277, 495, 74, 425, 56, 238, 298, 272,
    149, 348, 216, 248, 3, 467, 280, 373, 23, 502, 337, 501, 289, 521, 158, 159, 15, 274, 312, 496, 19,
    490, 0, 426, 206, 456, 86, 183, 375, 407, 137, 535, 44, 362, 244, 326, 306, 440, 104, 508, 21, 465,
    119, 461, 374, 255, 87, 417, 228, 390, 71, 393, 173, 352, 40, 405, 4, 297, 331, 53, 114, 458, 82,
    507, 380, 371, 156, 160, 322, 184, 411, 269, 305, 387, 22, 303, 282, 414, 50, 443, 118, 304, 386,
    215, 123, 260, 241, 175, 180, 330, 153, 481, 34, 406, 142, 395, 99, 503, 94, 472, 300, 531, 102,
    482, 2, 262, 209, 519, 191, 494, 35, 346, 26, 537, 246, 382, 127, 63, 171, 263, 5, 356, 64, 250,
    234, 85, 108, 429, 116, 253, 151, 423, 168, 523, 80, 249, 232, 55, 66, 231, 320, 197, 144, 211, 24,
    462, 266, 129, 30, 83, 140, 399, 38, 161, 90, 491, 198, 77, 100, 293, 254, 479, 210, 311, 32, 251,
    378, 513, 324, 416, 242, 381, 115, 131, 138, 509, 7, 207, 186, 516, 60, 333, 190, 75, 230, 446, 96,
    427, 14, 177, 51, 227, 46, 347, 106, 33, 222, 95, 72, 379, 28, 455, 252, 105, 202, 476, 20, 273,
    164, 522, 36, 365, 16, 189, 402, 497, 354, 353, 62, 327, 276, 377, 78, 155, 88, 471, 294, 167, 336,
    457, 58, 487, 182, 267, 264, 431, 308, 141, 134, 233, 268, 385, 176, 165, 42, 351, 384, 485, 68,
    299, 218, 275, 150, 437, 122, 361, 18, 185, 174, 449, 98, 315, 132, 355, 84, 195, 52, 363, 192,
    489, 236, 475, 110, 329, 314]
    [285, 127, 367, 267, 319, 383, 197, 439, 163, 179, 205, 77, 203, 103, 451, 279, 475, 73, 519, 283,
    469, 303, 337, 271, 407, 199, 375, 45, 463, 11, 411, 5, 427, 458, 355, 373, 473, 135, 415, 233,
    317, 171, 507, 41, 295, 183, 455, 59, 95, 91, 341, 453, 529, 322, 131, 400, 259, 169, 493, 35, 443,
    97, 481, 380, 385, 187, 401, 65, 511, 165, 145, 313, 461, 217, 257, 446, 125, 420, 485, 133, 397,
    237, 325, 412, 527, 388, 289, 309, 487, 113, 417, 201, 235, 21, 361, 460, 449, 63, 523, 359, 421,
    99, 365, 13, 301, 466, 457, 185, 389, 15, 535, 224, 128, 17, 323, 435, 391, 111, 343, 305, 82, 229,
    517, 347, 121, 167, 34, 379, 182, 410, 149, 436, 525, 39, 501, 249, 80, 293, 437, 25, 413, 500,
    357, 209, 405, 191, 175, 3, 151, 263, 515, 393, 218, 353, 193, 486, 329, 143, 277, 278, 330, 416,
    239, 207, 471, 506, 150, 490, 395, 47, 104, 381, 18, 315, 521, 350, 505, 452, 181, 158, 351, 55,
    495, 290, 332, 520, 441, 49, 176, 476, 445, 371, 531, 61, 231, 528, 157, 404, 419, 161, 247, 115,
    467, 71, 251, 253, 287, 440, 106, 369, 425, 406, 124, 75, 88, 346, 265, 119, 513, 51, 86, 53, 459,
    93, 243, 87, 12, 454, 311, 213, 447, 402, 399, 502, 387, 141, 533, 1, 260, 29, 130, 349, 433, 139,
    297, 241, 377, 186, 266, 398, 386, 428, 465, 392, 423, 308, 32, 155, 159, 89, 348, 37, 368, 382,
    497, 9, 409, 496, 503, 334, 250, 215, 262, 470, 280, 514, 483, 255, 146, 123, 269, 194, 339, 27,
    26, 33, 116, 173, 225, 275, 108, 153, 28, 422, 489, 227, 252, 320, 261, 512, 363, 244, 48, 338,
    344, 335, 299, 189, 499, 7, 62, 426, 281, 23, 537, 524, 102, 156, 40, 168, 403, 208, 331, 221, 431,
    105, 298, 482, 223, 536, 352, 321, 20, 444, 98, 117, 491, 273, 14, 196, 112, 81, 160, 177, 114, 43,
    374, 456, 264, 67, 144, 508, 316, 480, 479, 526, 384, 31, 4, 220, 58, 518, 296, 530, 72, 474, 16,
    57, 94, 69, 242, 328, 232, 270, 307, 291, 122, 484, 429, 462, 327, 434, 378, 147, 509, 504, 345,
    336, 100, 254, 312, 129, 90, 314, 74, 358, 166, 195, 200, 414, 138, 101, 477, 107, 42, 318, 356,
    292, 46, 245, 164, 333, 120, 137, 340, 198, 432, 310, 56, 219, 136, 228, 8, 394, 140, 258, 286,
    450, 36, 390, 24, 498, 64, 109, 110, 132, 2, 516, 0, 148, 300, 211, 54, 342, 154, 210, 448, 190,
    96, 522, 214, 85, 192, 79, 50, 464, 288, 492, 324, 70, 38, 306, 408, 68, 60, 304, 206, 268, 184,
    212, 92, 488, 362, 152, 118, 534, 468, 19, 44, 424, 52, 354, 366, 180, 204, 510, 10, 494, 78, 532,
    284, 418, 238, 222, 372, 256, 282, 478, 76, 83, 174, 274, 272, 360, 22, 162, 66, 326, 302, 438,
    246, 234, 126, 430, 172, 236, 442, 188, 30, 370, 134, 276, 472, 396, 170, 202, 84, 240, 178, 248,
    142, 364, 6, 230, 226, 294, 216, 376] (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w400 : W 400 27964 := witF' 399 27964
    [135, 217, 51, 87, 169, 297, 211, 199, 285, 175, 233, 77, 313, 137, 243, 289, 325, 117, 127, 187,
    165, 103, 257, 183, 241, 227, 69, 259, 201, 141, 303, 215, 99, 193, 391, 131, 361, 89, 219, 121,
    293, 35, 271, 398, 353, 237, 311, 71, 125, 85, 155, 97, 377, 167, 4, 1, 159, 19, 349, 39, 106, 277,
    63, 33, 319, 59, 115, 13, 337, 55, 395, 65, 269, 223, 291, 171, 329, 150, 22, 192, 369, 45, 124,
    107, 79, 37, 261, 7, 299, 157, 247, 265, 381, 116, 387, 11, 235, 300, 145, 202, 133, 251, 181, 61,
    347, 225, 100, 41, 46, 321, 357, 224, 191, 43, 72, 323, 339, 101, 365, 234, 162, 203, 140, 47, 281,
    255, 373, 386, 385, 284, 315, 17, 88, 205, 249, 132, 70, 229, 90, 221, 147, 123, 317, 178, 24, 184,
    309, 129, 305, 358, 138, 163, 355, 374, 270, 104, 301, 109, 111, 195, 399, 263, 180, 161, 105, 302,
    341, 143, 262, 250, 345, 75, 383, 29, 258, 310, 139, 334, 375, 3, 14, 31, 6, 207, 232, 231, 12,
    372, 213, 27, 209, 188, 42, 182, 136, 189, 351, 53, 142, 360, 62, 38, 359, 314, 210, 348, 273, 194,
    275, 282, 397, 292, 108, 283, 324, 91, 371, 23, 242, 113, 389, 25, 253, 287, 343, 322, 54, 267,
    144, 268, 216, 370, 327, 177, 333, 173, 295, 151, 179, 154, 118, 49, 153, 308, 148, 32, 44, 366,
    212, 95, 94, 226, 18, 306, 8, 93, 152, 81, 170, 298, 367, 296, 239, 83, 56, 362, 244, 392, 120, 57,
    236, 336, 197, 380, 307, 5, 266, 294, 76, 338, 393, 352, 146, 222, 379, 304, 279, 160, 110, 73, 10,
    48, 16, 254, 0, 350, 331, 230, 166, 274, 102, 396, 122, 286, 220, 112, 58, 390, 20, 80, 186, 394,
    190, 320, 64, 245, 218, 67, 126, 330, 363, 185, 312, 344, 50, 364, 149, 15, 354, 256, 84, 384, 2,
    368, 130, 206, 78, 276, 40, 92, 60, 9, 335, 204, 238, 21, 52, 252, 26, 346, 168, 68, 134, 119, 30,
    288, 172, 290, 114, 356, 246, 342, 28, 214, 174, 340, 176, 240, 164, 272, 96, 382, 86, 264, 316,
    156, 198, 280, 36, 388, 260, 278, 34, 328, 228, 378, 128, 200, 196, 376, 66, 248, 208, 158, 318,
    82, 98, 332, 74, 326]
    [294, 55, 332, 179, 54, 275, 182, 87, 254, 341, 290, 95, 186, 67, 180, 327, 292, 131, 252, 57, 308,
    345, 78, 217, 144, 221, 348, 189, 362, 173, 354, 181, 245, 63, 382, 41, 378, 85, 201, 59, 338, 107,
    192, 113, 246, 81, 108, 123, 291, 241, 324, 2, 346, 197, 226, 69, 264, 269, 306, 65, 340, 103, 200,
    62, 314, 71, 390, 317, 351, 26, 136, 47, 114, 289, 398, 171, 278, 11, 336, 84, 309, 257, 395, 263,
    330, 49, 372, 3, 132, 37, 138, 215, 339, 255, 250, 249, 370, 51, 396, 32, 106, 117, 300, 21, 155,
    164, 60, 83, 212, 157, 288, 158, 305, 219, 358, 66, 93, 17, 240, 353, 268, 39, 302, 141, 82, 48,
    318, 18, 386, 147, 334, 35, 135, 100, 352, 0, 194, 13, 150, 176, 122, 29, 198, 167, 228, 98, 282,
    140, 244, 326, 77, 237, 256, 242, 239, 50, 375, 89, 393, 56, 287, 163, 120, 151, 368, 20, 298, 53,
    350, 4, 258, 75, 356, 235, 364, 9, 366, 233, 143, 238, 162, 102, 193, 23, 145, 321, 310, 19, 191,
    195, 312, 112, 79, 33, 207, 159, 388, 272, 376, 7, 387, 28, 99, 121, 343, 133, 335, 183, 392, 190,
    204, 6, 248, 188, 363, 31, 230, 1, 316, 38, 304, 139, 283, 73, 111, 105, 251, 25, 384, 137, 297,
    185, 184, 10, 119, 96, 270, 45, 344, 262, 367, 24, 218, 14, 266, 315, 360, 90, 391, 134, 169, 101,
    347, 222, 293, 125, 329, 22, 174, 27, 380, 86, 168, 161, 373, 91, 276, 227, 229, 72, 154, 42, 369,
    206, 299, 208, 337, 61, 381, 286, 377, 124, 209, 213, 129, 8, 303, 223, 355, 15, 357, 74, 211, 40,
    277, 236, 261, 5, 259, 88, 97, 156, 165, 30, 285, 148, 253, 274, 243, 146, 175, 46, 322, 12, 203,
    130, 374, 142, 394, 64, 313, 109, 225, 115, 214, 16, 399, 232, 383, 76, 319, 296, 397, 234, 177,
    342, 271, 68, 279, 116, 365, 166, 361, 224, 323, 170, 349, 104, 205, 58, 295, 196, 281, 44, 328,
    152, 359, 110, 149, 202, 199, 36, 265, 320, 325, 118, 247, 260, 333, 80, 231, 216, 187, 126, 153,
    178, 389, 52, 385, 284, 273, 92, 371, 172, 331, 128, 127, 94, 379, 220, 307, 34, 267, 280, 311, 70,
    301, 210, 43, 160] (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w326 : W 326 18581 := witF' 325 18581
    [237, 67, 257, 151, 309, 147, 213, 302, 231, 36, 223, 63, 229, 143, 279, 186, 251, 81, 189, 227,
    275, 87, 249, 21, 283, 157, 185, 324, 163, 117, 267, 37, 233, 83, 323, 65, 245, 89, 247, 29, 255,
    71, 265, 111, 135, 61, 207, 183, 277, 190, 221, 75, 243, 219, 293, 77, 134, 88, 259, 137, 261, 79,
    123, 282, 22, 57, 205, 212, 263, 121, 149, 316, 181, 31, 206, 99, 241, 3, 64, 236, 271, 101, 161,
    165, 47, 73, 209, 177, 239, 159, 193, 127, 6, 85, 287, 69, 307, 304, 146, 222, 297, 93, 130, 35,
    167, 43, 125, 52, 301, 148, 187, 216, 315, 113, 253, 55, 325, 174, 291, 155, 12, 308, 171, 23, 139,
    169, 178, 246, 153, 270, 34, 124, 46, 182, 132, 276, 281, 15, 62, 1, 226, 49, 203, 103, 80, 194,
    54, 19, 10, 191, 313, 272, 198, 173, 269, 199, 2, 98, 192, 78, 201, 218, 109, 7, 119, 145, 290, 51,
    319, 122, 140, 97, 44, 105, 217, 314, 40, 53, 305, 9, 8, 318, 120, 59, 82, 27, 215, 131, 115, 196,
    100, 39, 92, 266, 66, 138, 118, 141, 86, 264, 295, 258, 195, 95, 42, 84, 317, 188, 285, 278, 56, 5,
    76, 144, 299, 11, 50, 25, 168, 107, 204, 175, 18, 133, 38, 228, 172, 150, 211, 17, 114, 235, 303,
    160, 197, 320, 14, 90, 273, 296, 224, 58, 242, 220, 202, 292, 32, 129, 284, 72, 225, 256, 16, 91,
    112, 248, 4, 96, 184, 238, 142, 48, 136, 45, 28, 294, 108, 312, 179, 280, 68, 128, 20, 126, 289,
    262, 298, 300, 176, 0, 321, 232, 116, 13, 164, 41, 311, 102, 230, 200, 106, 104, 60, 158, 70, 240,
    274, 252, 30, 208, 26, 156, 110, 180, 166, 33, 214, 234, 170, 162, 288, 94, 260, 74, 250, 244, 24,
    322, 254, 306, 154, 152, 210, 268, 286, 310]
    [279, 139, 156, 77, 256, 211, 92, 163, 180, 179, 148, 215, 120, 283, 236, 137, 252, 229, 222, 147,
    272, 23, 64, 123, 316, 217, 300, 185, 264, 39, 298, 73, 246, 305, 130, 103, 9, 31, 224, 191, 176,
    285, 204, 105, 172, 263, 132, 84, 261, 141, 216, 167, 107, 177, 146, 115, 210, 65, 241, 183, 292,
    45, 138, 11, 78, 35, 194, 1, 270, 95, 294, 41, 249, 85, 313, 51, 212, 55, 159, 61, 144, 17, 184,
    33, 205, 93, 198, 21, 57, 37, 237, 253, 192, 101, 311, 203, 257, 171, 157, 75, 190, 81, 287, 143,
    291, 173, 290, 219, 266, 162, 302, 43, 254, 113, 230, 188, 282, 29, 196, 164, 182, 69, 169, 62,
    131, 106, 273, 91, 271, 247, 102, 187, 134, 223, 56, 44, 262, 59, 195, 124, 170, 197, 260, 13, 213,
    165, 98, 5, 109, 70, 227, 3, 321, 128, 320, 119, 301, 25, 293, 89, 233, 82, 309, 28, 284, 83, 304,
    104, 218, 125, 308, 122, 226, 153, 117, 221, 278, 87, 126, 268, 303, 72, 133, 47, 258, 26, 15, 110,
    207, 18, 49, 149, 158, 90, 145, 202, 189, 234, 152, 155, 289, 160, 244, 142, 220, 66, 74, 46, 299,
    86, 322, 228, 67, 6, 306, 186, 111, 174, 161, 53, 243, 50, 99, 10, 240, 250, 140, 19, 225, 12, 288,
    8, 281, 32, 307, 231, 79, 0, 259, 88, 295, 76, 242, 52, 315, 36, 127, 38, 255, 22, 314, 16, 297,
    114, 318, 40, 251, 2, 201, 58, 312, 60, 275, 68, 199, 42, 193, 30, 323, 154, 129, 80, 151, 238,
    296, 20, 135, 48, 209, 14, 269, 136, 63, 24, 248, 208, 324, 94, 310, 274, 166, 118, 245, 54, 265,
    200, 239, 100, 276, 214, 277, 108, 7, 232, 97, 178, 319, 96, 121, 4, 325, 286, 267, 150, 175, 112,
    71, 206, 181, 168, 235, 280, 317, 34, 27, 116] (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w290 : W 290 14918 := witF' 289 14918
    [186, 154, 108, 220, 136, 14, 158, 96, 216, 46, 142, 162, 112, 82, 140, 124, 270, 170, 284, 166,
    252, 144, 78, 90, 234, 10, 288, 118, 94, 152, 246, 0, 103, 28, 264, 104, 200, 6, 41, 116, 138, 12,
    192, 42, 204, 4, 9, 68, 70, 256, 30, 52, 69, 2, 244, 16, 84, 58, 31, 50, 250, 126, 132, 40, 102,
    110, 268, 72, 5, 226, 230, 18, 128, 59, 23, 184, 75, 100, 146, 229, 35, 214, 61, 20, 254, 64, 74,
    76, 218, 62, 33, 66, 53, 114, 274, 86, 278, 119, 286, 279, 19, 135, 180, 209, 25, 21, 224, 32, 182,
    133, 13, 88, 258, 195, 63, 22, 228, 98, 190, 56, 196, 160, 39, 83, 262, 148, 159, 36, 93, 221, 210,
    34, 189, 80, 201, 285, 60, 265, 3, 24, 276, 208, 238, 171, 202, 183, 85, 176, 178, 134, 111, 167,
    29, 273, 67, 38, 7, 156, 174, 197, 37, 71, 266, 125, 101, 267, 15, 26, 91, 150, 27, 277, 212, 130,
    232, 113, 49, 121, 280, 8, 92, 54, 143, 120, 243, 122, 99, 106, 1, 249, 163, 255, 248, 263, 165,
    207, 198, 97, 242, 245, 193, 172, 240, 199, 272, 48, 109, 173, 175, 213, 188, 271, 222, 287, 164,
    261, 206, 155, 205, 247, 194, 44, 129, 179, 117, 275, 95, 181, 47, 269, 168, 225, 45, 169, 127,
    251, 151, 51, 17, 283, 260, 241, 282, 281, 73, 223, 65, 237, 145, 157, 137, 211, 105, 131, 235,
    257, 236, 289, 57, 147, 43, 115, 153, 259, 123, 107, 11, 219, 185, 187, 161, 227, 55, 191, 77, 253,
    81, 215, 79, 231, 203, 141, 89, 239, 217, 87, 149, 139, 177, 233]
    [31, 188, 53, 138, 45, 68, 37, 156, 179, 46, 25, 266, 41, 110, 5, 166, 55, 238, 71, 100, 83, 105,
    115, 74, 139, 104, 167, 170, 33, 152, 50, 58, 107, 90, 131, 80, 127, 160, 155, 122, 63, 38, 43,
    260, 221, 232, 9, 228, 205, 176, 59, 237, 51, 92, 181, 272, 119, 258, 57, 73, 136, 82, 89, 114, 85,
    246, 91, 154, 47, 52, 48, 161, 67, 244, 86, 76, 87, 274, 22, 278, 133, 276, 13, 123, 56, 146, 95,
    285, 111, 282, 23, 168, 180, 128, 28, 226, 7, 197, 117, 186, 77, 164, 64, 32, 35, 252, 187, 265, 2,
    206, 65, 150, 12, 175, 93, 261, 39, 224, 27, 97, 183, 177, 185, 264, 15, 163, 61, 234, 72, 222,
    173, 253, 62, 109, 149, 101, 4, 250, 40, 287, 14, 281, 10, 182, 21, 248, 78, 259, 125, 286, 169,
    236, 29, 262, 1, 217, 157, 249, 6, 126, 121, 270, 11, 190, 214, 194, 19, 151, 230, 233, 17, 143,
    201, 207, 158, 208, 147, 288, 148, 223, 102, 227, 108, 145, 75, 268, 0, 269, 210, 132, 118, 273,
    42, 200, 220, 113, 120, 159, 196, 203, 36, 134, 144, 280, 44, 218, 216, 195, 141, 103, 130, 251,
    172, 209, 81, 277, 8, 284, 88, 267, 3, 129, 212, 245, 106, 231, 69, 271, 116, 79, 70, 279, 174,
    289, 24, 254, 256, 247, 142, 283, 202, 241, 198, 184, 54, 199, 30, 219, 192, 189, 60, 235, 20, 275,
    84, 191, 49, 255, 112, 263, 240, 215, 124, 193, 34, 137, 162, 165, 66, 229, 16, 211, 204, 153, 94,
    225, 140, 171, 96, 99, 178, 243, 242, 239, 18, 135, 98, 213, 26, 257] (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w268 : W 268 12678 := witF' 267 12678
    [113, 251, 37, 151, 35, 189, 67, 187, 163, 141, 63, 171, 51, 135, 115, 133, 85, 95, 157, 207, 43,
    217, 117, 191, 33, 173, 25, 235, 97, 188, 167, 225, 39, 139, 15, 245, 65, 22, 60, 103, 77, 145,
    175, 259, 125, 223, 81, 90, 169, 94, 19, 221, 17, 185, 27, 87, 23, 229, 69, 122, 197, 93, 55, 8, 5,
    161, 244, 211, 119, 36, 49, 159, 147, 38, 99, 247, 120, 143, 160, 102, 21, 142, 178, 168, 73, 44,
    183, 243, 177, 78, 47, 267, 31, 2, 149, 230, 136, 237, 266, 181, 57, 249, 131, 239, 91, 86, 232,
    263, 3, 158, 79, 213, 129, 59, 89, 14, 71, 265, 256, 16, 107, 20, 75, 253, 260, 100, 53, 195, 7,
    201, 45, 74, 130, 255, 104, 32, 172, 227, 250, 68, 1, 198, 242, 179, 11, 209, 258, 176, 46, 156,
    105, 219, 155, 121, 146, 10, 214, 134, 13, 152, 42, 82, 118, 137, 234, 111, 98, 203, 218, 80, 148,
    220, 9, 254, 228, 153, 124, 54, 224, 24, 101, 261, 61, 199, 192, 0, 48, 126, 240, 193, 41, 96, 162,
    76, 180, 26, 108, 64, 83, 34, 110, 109, 166, 204, 123, 106, 114, 18, 150, 6, 29, 127, 210, 252,
    184, 28, 154, 205, 246, 170, 140, 84, 202, 132, 138, 241, 196, 200, 116, 194, 52, 216, 262, 186,
    92, 233, 264, 212, 206, 12, 164, 190, 208, 72, 4, 58, 238, 128, 248, 174, 40, 257, 222, 165, 236,
    62, 226, 88, 182, 215, 30, 56, 112, 50, 66, 70, 144, 231]
    [185, 140, 93, 108, 244, 64, 209, 128, 63, 172, 155, 144, 239, 158, 115, 34, 119, 52, 207, 50, 121,
    80, 37, 56, 179, 26, 195, 54, 215, 210, 260, 92, 135, 24, 199, 4, 69, 2, 73, 32, 250, 190, 160, 20,
    85, 130, 148, 90, 186, 70, 263, 12, 230, 126, 177, 62, 261, 100, 245, 113, 38, 182, 255, 10, 197,
    36, 264, 6, 139, 58, 265, 116, 243, 84, 131, 122, 193, 40, 89, 110, 169, 46, 161, 198, 221, 16,
    105, 55, 257, 114, 47, 104, 234, 61, 49, 17, 191, 28, 166, 74, 125, 180, 79, 39, 134, 150, 205,
    120, 196, 201, 200, 165, 262, 0, 206, 14, 228, 22, 162, 68, 76, 153, 59, 204, 176, 44, 187, 211,
    247, 112, 132, 102, 223, 15, 157, 13, 96, 163, 224, 33, 220, 9, 81, 77, 266, 41, 154, 72, 170, 94,
    208, 3, 159, 175, 216, 152, 149, 18, 109, 71, 78, 65, 192, 8, 240, 253, 202, 30, 83, 48, 219, 11,
    136, 25, 249, 42, 147, 88, 82, 143, 194, 99, 258, 86, 214, 53, 233, 7, 29, 5, 241, 23, 184, 189,
    229, 127, 226, 60, 141, 183, 227, 129, 222, 167, 203, 217, 238, 19, 242, 145, 212, 67, 237, 111,
    156, 259, 231, 21, 168, 151, 171, 51, 252, 45, 178, 31, 256, 137, 174, 57, 95, 267, 106, 235, 164,
    27, 254, 97, 246, 103, 188, 225, 142, 87, 66, 35, 218, 75, 248, 101, 138, 1, 213, 123, 173, 133,
    118, 251, 146, 43, 124, 181, 232, 107, 236, 117, 98, 91] (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w245 : W 245 10672 := witF' 244 10672
    [57, 222, 1, 84, 17, 70, 119, 104, 89, 54, 47, 190, 191, 164, 7, 18, 179, 142, 117, 236, 11, 224,
    59, 112, 169, 230, 40, 210, 31, 208, 103, 216, 109, 150, 5, 172, 39, 26, 175, 180, 68, 124, 15,
    226, 37, 218, 29, 52, 123, 244, 132, 198, 14, 211, 43, 178, 79, 25, 143, 88, 60, 136, 41, 220, 30,
    134, 193, 56, 55, 129, 33, 152, 9, 101, 46, 204, 151, 51, 13, 184, 24, 174, 73, 149, 67, 240, 100,
    162, 63, 85, 181, 154, 82, 126, 167, 188, 141, 214, 61, 234, 139, 170, 22, 182, 10, 242, 90, 102,
    45, 231, 6, 28, 21, 111, 76, 235, 0, 197, 105, 187, 71, 159, 36, 215, 20, 146, 95, 232, 16, 223,
    19, 243, 130, 98, 205, 147, 23, 69, 74, 94, 2, 166, 78, 125, 127, 80, 92, 192, 81, 99, 212, 217,
    35, 203, 96, 155, 34, 133, 228, 206, 64, 196, 115, 202, 114, 138, 27, 107, 145, 238, 42, 171, 168,
    185, 106, 207, 3, 227, 144, 183, 4, 209, 122, 131, 113, 53, 200, 157, 8, 199, 32, 165, 58, 213,
    186, 194, 91, 177, 148, 195, 44, 137, 65, 237, 140, 189, 75, 233, 48, 173, 176, 219, 158, 229, 120,
    161, 163, 121, 156, 221, 66, 93, 128, 77, 12, 239, 160, 135, 118, 225, 86, 201, 108, 83, 110, 241,
    62, 153, 72, 87, 116, 97, 38, 49, 50]
    [116, 2, 140, 176, 180, 34, 110, 14, 188, 72, 104, 20, 224, 78, 52, 42, 128, 4, 15, 130, 124, 112,
    102, 136, 80, 57, 37, 166, 111, 46, 64, 28, 190, 70, 156, 152, 122, 44, 242, 36, 26, 62, 170, 54,
    200, 108, 74, 10, 208, 243, 244, 77, 47, 185, 9, 68, 67, 0, 192, 22, 60, 98, 236, 88, 160, 202,
    220, 84, 40, 137, 5, 120, 238, 82, 138, 206, 114, 223, 142, 56, 145, 148, 92, 233, 3, 89, 230, 239,
    59, 8, 106, 196, 146, 221, 139, 126, 154, 241, 133, 149, 86, 73, 107, 30, 7, 118, 174, 167, 232,
    32, 234, 113, 23, 184, 164, 162, 240, 18, 228, 6, 214, 217, 182, 48, 41, 143, 93, 144, 222, 69,
    132, 183, 50, 157, 65, 227, 61, 201, 165, 100, 204, 96, 17, 58, 178, 168, 125, 135, 198, 83, 33,
    76, 71, 237, 91, 155, 218, 187, 212, 121, 226, 215, 87, 216, 13, 191, 141, 94, 172, 24, 101, 171,
    35, 209, 81, 38, 210, 197, 55, 16, 39, 90, 103, 179, 79, 173, 194, 119, 95, 205, 11, 12, 147, 66,
    195, 199, 161, 117, 51, 189, 186, 231, 163, 153, 75, 134, 159, 175, 29, 181, 27, 53, 150, 193, 97,
    123, 31, 151, 45, 211, 63, 219, 1, 129, 21, 229, 43, 177, 158, 213, 25, 109, 127, 207, 99, 115, 19,
    203, 169, 225, 85, 235, 105, 131, 49] (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w226 : W 226 9024 := witF' 225 9024
    [80, 162, 98, 148, 18, 166, 122, 176, 170, 58, 209, 76, 191, 194, 4, 94, 126, 62, 142, 186, 32, 214,
    132, 124, 102, 168, 116, 11, 178, 188, 22, 212, 167, 74, 90, 172, 64, 200, 82, 106, 201, 196, 104,
    198, 38, 27, 78, 50, 153, 120, 118, 86, 179, 160, 139, 56, 185, 34, 72, 134, 111, 222, 202, 128,
    26, 37, 107, 206, 140, 52, 164, 174, 181, 210, 187, 130, 215, 184, 114, 59, 127, 88, 12, 144, 68,
    192, 63, 216, 158, 112, 154, 100, 141, 190, 48, 71, 152, 180, 193, 113, 24, 117, 54, 156, 213, 23,
    197, 101, 16, 43, 125, 79, 218, 5, 36, 224, 8, 70, 42, 69, 66, 53, 171, 220, 137, 93, 109, 49, 14,
    75, 0, 1, 145, 204, 10, 83, 95, 17, 151, 30, 195, 35, 203, 138, 131, 6, 97, 108, 96, 157, 65, 73,
    2, 182, 119, 87, 92, 110, 177, 77, 28, 19, 60, 143, 207, 33, 115, 9, 175, 47, 44, 55, 217, 223,
    155, 61, 219, 3, 85, 183, 41, 7, 211, 31, 221, 51, 135, 45, 173, 165, 208, 39, 99, 121, 150, 15,
    46, 67, 189, 91, 136, 13, 169, 147, 84, 205, 123, 163, 57, 29, 149, 25, 20, 21, 40, 81, 225, 103,
    146, 89, 199, 105, 129, 133, 159, 161]
    [130, 131, 152, 177, 14, 113, 145, 181, 116, 167, 134, 27, 82, 201, 128, 195, 108, 137, 4, 161, 212,
    213, 30, 105, 100, 211, 64, 45, 160, 209, 139, 183, 20, 165, 57, 141, 114, 65, 44, 191, 214, 180,
    118, 109, 170, 187, 196, 169, 94, 127, 47, 185, 69, 121, 102, 171, 55, 208, 9, 79, 162, 175, 17,
    86, 36, 150, 120, 197, 84, 119, 117, 95, 58, 151, 33, 129, 11, 159, 46, 111, 0, 215, 38, 135, 204,
    178, 51, 155, 81, 219, 34, 199, 156, 125, 15, 136, 148, 146, 2, 192, 91, 107, 24, 217, 42, 221, 39,
    66, 147, 126, 157, 60, 89, 99, 78, 166, 26, 101, 50, 154, 49, 193, 6, 206, 23, 110, 16, 80, 63,
    222, 75, 144, 22, 223, 59, 186, 200, 124, 143, 54, 68, 92, 18, 163, 83, 132, 218, 203, 3, 210, 194,
    138, 96, 48, 90, 174, 103, 149, 88, 224, 53, 225, 1, 207, 70, 189, 5, 32, 25, 202, 8, 122, 35, 188,
    71, 168, 7, 158, 28, 52, 97, 72, 153, 179, 77, 56, 19, 74, 29, 198, 93, 12, 85, 98, 13, 140, 41,
    106, 43, 220, 37, 40, 62, 142, 133, 205, 67, 164, 190, 10, 73, 182, 31, 104, 21, 76, 87, 172, 112,
    176, 123, 184, 61, 173, 115, 216] (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w216 : W 216 8260 := witF' 215 8260
    [165, 152, 65, 133, 37, 26, 31, 149, 83, 42, 57, 187, 151, 179, 131, 195, 93, 38, 205, 173, 73, 51,
    3, 67, 43, 147, 21, 119, 105, 159, 25, 116, 163, 77, 61, 91, 210, 128, 107, 213, 45, 148, 123, 52,
    71, 135, 212, 172, 5, 95, 29, 207, 64, 181, 89, 176, 13, 109, 121, 56, 39, 215, 75, 125, 214, 103,
    49, 209, 117, 189, 7, 168, 33, 132, 55, 193, 94, 175, 59, 197, 47, 157, 35, 68, 150, 0, 160, 192,
    63, 2, 27, 34, 11, 118, 6, 158, 120, 108, 196, 50, 15, 20, 70, 30, 180, 145, 76, 127, 194, 12, 81,
    155, 79, 87, 115, 10, 85, 66, 156, 137, 44, 78, 144, 8, 134, 211, 41, 98, 143, 113, 22, 18, 80,
    203, 17, 129, 90, 60, 110, 162, 114, 141, 182, 185, 1, 72, 99, 146, 142, 199, 19, 101, 174, 140,
    206, 54, 53, 4, 36, 198, 69, 177, 104, 161, 164, 106, 88, 97, 208, 170, 23, 171, 178, 188, 62, 40,
    9, 201, 24, 32, 190, 124, 136, 14, 82, 102, 200, 111, 184, 204, 16, 138, 86, 74, 186, 169, 48, 126,
    112, 58, 166, 183, 154, 139, 130, 28, 202, 122, 46, 100, 92, 191, 96, 167, 84, 153]
    [85, 144, 89, 22, 157, 48, 94, 70, 123, 176, 115, 92, 109, 56, 183, 100, 190, 134, 131, 150, 101,
    26, 130, 170, 178, 30, 5, 90, 205, 50, 103, 6, 179, 72, 91, 82, 158, 4, 17, 60, 175, 126, 9, 24,
    120, 40, 208, 80, 196, 66, 99, 21, 43, 156, 155, 74, 59, 10, 199, 78, 137, 34, 174, 88, 52, 2, 117,
    23, 83, 160, 102, 44, 145, 20, 193, 62, 106, 33, 121, 112, 132, 110, 184, 8, 214, 116, 192, 113,
    166, 54, 136, 35, 210, 16, 76, 49, 212, 167, 127, 146, 209, 151, 185, 65, 162, 28, 165, 38, 97, 57,
    138, 187, 198, 129, 140, 114, 31, 68, 93, 27, 96, 58, 207, 42, 181, 63, 197, 107, 37, 135, 204, 14,
    73, 3, 124, 45, 182, 119, 191, 203, 153, 141, 148, 128, 122, 105, 147, 25, 41, 7, 84, 12, 1, 215,
    202, 111, 118, 81, 95, 29, 86, 163, 139, 32, 164, 0, 200, 213, 71, 195, 169, 171, 47, 19, 152, 77,
    55, 161, 172, 13, 104, 53, 142, 201, 188, 143, 194, 11, 173, 69, 180, 211, 87, 75, 108, 15, 98, 79,
    159, 149, 186, 177, 206, 133, 189, 18, 154, 51, 168, 67, 36, 125, 46, 39, 64, 61] (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w202 : W 202 7312 := witF' 201 7312
    [68, 82, 150, 116, 40, 46, 172, 136, 168, 104, 64, 94, 178, 4, 188, 54, 60, 6, 76, 152, 162, 98,
    114, 18, 176, 52, 154, 174, 166, 8, 88, 118, 100, 170, 37, 78, 156, 30, 158, 143, 192, 187, 182,
    58, 17, 74, 61, 125, 146, 14, 132, 62, 16, 142, 160, 10, 186, 24, 38, 12, 124, 50, 72, 191, 36, 56,
    200, 183, 66, 96, 71, 155, 196, 22, 41, 173, 59, 134, 164, 122, 1, 144, 128, 129, 79, 120, 44, 197,
    19, 89, 51, 48, 180, 28, 111, 90, 93, 2, 112, 91, 9, 26, 3, 165, 21, 177, 105, 171, 137, 201, 148,
    151, 11, 131, 39, 70, 102, 141, 7, 175, 67, 113, 84, 110, 86, 179, 57, 103, 53, 193, 31, 55, 194,
    92, 123, 20, 47, 108, 140, 34, 5, 157, 23, 199, 190, 135, 145, 195, 83, 138, 130, 80, 115, 85, 75,
    149, 106, 159, 119, 42, 95, 73, 97, 161, 15, 147, 198, 99, 126, 32, 33, 181, 81, 167, 87, 107, 65,
    69, 45, 169, 27, 153, 101, 0, 63, 43, 49, 77, 127, 185, 25, 121, 184, 189, 35, 133, 29, 139, 109,
    117, 13, 163]
    [183, 80, 97, 102, 13, 140, 17, 118, 29, 100, 55, 112, 59, 200, 49, 164, 52, 44, 23, 88, 135, 104,
    73, 142, 57, 190, 101, 180, 93, 196, 37, 130, 169, 170, 139, 194, 64, 34, 58, 114, 4, 74, 159, 185,
    86, 178, 5, 136, 91, 186, 61, 90, 25, 128, 15, 131, 65, 126, 43, 76, 16, 46, 51, 184, 10, 176, 68,
    120, 0, 177, 115, 70, 62, 161, 45, 154, 18, 187, 35, 84, 151, 172, 1, 148, 122, 153, 124, 174, 30,
    89, 95, 99, 133, 96, 11, 160, 69, 162, 21, 167, 32, 182, 116, 127, 9, 106, 156, 175, 137, 198, 123,
    94, 98, 121, 22, 152, 3, 199, 31, 158, 85, 191, 79, 134, 60, 47, 168, 188, 82, 83, 150, 113, 50,
    195, 77, 145, 7, 108, 149, 197, 138, 117, 53, 39, 81, 146, 48, 165, 110, 155, 2, 111, 19, 181, 26,
    71, 36, 141, 38, 157, 54, 163, 20, 201, 78, 103, 28, 173, 8, 179, 33, 107, 6, 75, 27, 119, 24, 105,
    12, 125, 92, 171, 42, 67, 192, 189, 56, 41, 14, 193, 144, 63, 40, 129, 132, 147, 72, 87, 166, 143,
    66, 109] (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w190 : W 190 6494 := witF' 189 6494
    [53, 34, 151, 56, 103, 20, 143, 24, 187, 52, 125, 114, 155, 58, 49, 50, 69, 18, 179, 108, 115, 4,
    93, 64, 189, 73, 181, 32, 81, 12, 171, 6, 97, 28, 55, 88, 145, 60, 163, 124, 129, 23, 84, 72, 65,
    16, 123, 94, 116, 13, 63, 80, 175, 0, 159, 48, 127, 22, 133, 7, 107, 137, 79, 19, 59, 9, 68, 126,
    31, 37, 140, 40, 132, 70, 78, 89, 166, 10, 142, 87, 98, 8, 173, 130, 85, 153, 26, 90, 178, 30, 186,
    42, 86, 106, 99, 27, 147, 100, 131, 101, 120, 54, 165, 109, 74, 46, 150, 113, 136, 21, 169, 117,
    176, 111, 112, 149, 152, 14, 146, 5, 177, 51, 91, 44, 95, 36, 168, 161, 148, 1, 185, 45, 174, 119,
    184, 139, 167, 160, 183, 110, 162, 11, 128, 15, 134, 47, 157, 83, 82, 2, 172, 71, 96, 121, 158, 29,
    138, 33, 188, 41, 154, 35, 66, 25, 38, 76, 170, 39, 102, 17, 182, 67, 104, 135, 144, 57, 122, 61,
    118, 3, 156, 43, 62, 105, 164, 141, 180, 77, 92, 75]
    [53, 129, 149, 179, 21, 119, 31, 59, 81, 65, 77, 141, 29, 49, 117, 143, 45, 169, 17, 63, 5, 109, 57,
    41, 7, 163, 86, 95, 33, 155, 89, 68, 27, 157, 1, 161, 125, 69, 164, 167, 71, 159, 91, 181, 123,
    131, 105, 145, 55, 14, 15, 121, 9, 0, 101, 34, 3, 175, 13, 64, 37, 177, 182, 50, 23, 44, 162, 171,
    66, 16, 73, 151, 43, 25, 104, 189, 165, 187, 74, 62, 51, 28, 148, 147, 42, 84, 92, 79, 35, 75, 87,
    122, 188, 22, 47, 124, 152, 32, 80, 94, 97, 99, 168, 4, 172, 183, 93, 60, 19, 103, 139, 113, 114,
    107, 11, 20, 48, 111, 178, 133, 100, 153, 176, 46, 39, 10, 67, 56, 142, 40, 83, 98, 72, 58, 144,
    173, 108, 61, 156, 135, 70, 185, 78, 6, 174, 36, 118, 96, 128, 115, 106, 2, 116, 85, 160, 12, 180,
    146, 154, 54, 137, 127, 140, 38, 184, 102, 76, 136, 126, 110, 166, 30, 150, 82, 132, 52, 112, 120,
    88, 18, 186, 26, 170, 138, 134, 130, 90, 8, 158, 24] (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w178 : W 178 5706 := witF' 177 5706
    [25, 91, 77, 93, 37, 54, 33, 57, 41, 61, 67, 12, 113, 175, 15, 105, 121, 51, 23, 109, 1, 14, 49,
    107, 31, 24, 151, 45, 39, 55, 143, 127, 85, 78, 103, 126, 9, 161, 19, 114, 133, 147, 117, 129, 79,
    98, 63, 119, 75, 10, 101, 18, 27, 53, 5, 6, 125, 137, 7, 36, 21, 29, 168, 82, 73, 153, 3, 169, 176,
    87, 124, 16, 17, 65, 152, 2, 81, 60, 11, 157, 83, 0, 138, 171, 111, 173, 162, 90, 96, 141, 43, 69,
    166, 50, 47, 177, 13, 118, 164, 88, 160, 110, 58, 52, 156, 44, 35, 131, 144, 123, 59, 71, 150, 115,
    84, 163, 64, 40, 135, 167, 46, 142, 56, 97, 128, 99, 34, 165, 92, 28, 42, 22, 158, 38, 134, 62, 80,
    102, 66, 68, 89, 4, 122, 145, 112, 155, 172, 70, 140, 120, 130, 95, 86, 32, 132, 159, 148, 26, 74,
    139, 170, 72, 106, 104, 136, 94, 174, 30, 154, 149, 108, 20, 48, 100, 76, 116, 146, 8]
    [81, 20, 75, 66, 141, 54, 55, 58, 177, 36, 49, 78, 11, 96, 21, 14, 71, 72, 51, 38, 171, 60, 131, 18,
    25, 0, 157, 52, 129, 61, 167, 24, 153, 6, 126, 106, 59, 4, 133, 28, 117, 8, 130, 90, 105, 27, 120,
    94, 172, 22, 93, 17, 103, 53, 5, 29, 122, 7, 102, 110, 77, 9, 135, 46, 116, 73, 138, 10, 139, 91,
    147, 111, 161, 64, 158, 48, 174, 2, 33, 44, 136, 76, 63, 80, 114, 32, 152, 69, 99, 140, 87, 1, 128,
    3, 165, 151, 88, 123, 45, 125, 173, 50, 137, 34, 163, 15, 162, 23, 170, 19, 101, 84, 144, 12, 39,
    113, 175, 42, 97, 47, 149, 16, 142, 109, 70, 56, 35, 31, 124, 43, 150, 107, 154, 40, 134, 118, 164,
    57, 82, 159, 148, 89, 121, 30, 108, 143, 176, 41, 156, 169, 112, 26, 74, 65, 168, 145, 104, 79,
    132, 155, 100, 37, 86, 115, 98, 127, 92, 119, 62, 67, 160, 83, 146, 85, 166, 13, 68, 95] (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w170 : W 170 5225 := witF' 169 5225
    [45, 137, 75, 29, 59, 39, 25, 149, 123, 73, 125, 95, 61, 107, 93, 151, 47, 165, 15, 167, 21, 91, 13,
    101, 116, 83, 57, 72, 85, 141, 55, 86, 9, 77, 132, 27, 17, 159, 7, 103, 131, 32, 154, 30, 117, 163,
    11, 81, 130, 41, 152, 127, 114, 133, 23, 155, 1, 79, 80, 35, 51, 0, 121, 129, 102, 105, 63, 65, 67,
    157, 126, 58, 88, 20, 64, 169, 158, 99, 62, 119, 110, 115, 135, 139, 68, 94, 100, 87, 31, 97, 3,
    112, 146, 143, 136, 50, 71, 46, 156, 145, 160, 153, 89, 147, 122, 38, 56, 113, 70, 34, 69, 109,
    144, 82, 162, 90, 66, 106, 142, 128, 33, 53, 134, 2, 19, 26, 5, 16, 118, 36, 28, 76, 111, 40, 140,
    6, 49, 12, 138, 10, 164, 24, 148, 14, 120, 18, 124, 78, 168, 98, 166, 4, 37, 74, 96, 8, 44, 161,
    43, 52, 150, 104, 92, 42, 60, 48, 54, 22, 108, 84]
    [61, 56, 123, 90, 151, 126, 135, 38, 155, 32, 139, 46, 137, 22, 143, 18, 127, 36, 145, 124, 73, 20,
    167, 54, 141, 6, 125, 35, 130, 3, 43, 88, 41, 120, 109, 59, 129, 152, 105, 5, 133, 49, 163, 158,
    156, 0, 97, 16, 165, 136, 95, 60, 159, 121, 166, 30, 106, 26, 71, 4, 164, 12, 78, 66, 74, 67, 116,
    68, 84, 110, 108, 96, 27, 9, 153, 2, 131, 33, 147, 57, 58, 47, 113, 25, 169, 28, 31, 87, 72, 102,
    115, 21, 162, 14, 85, 11, 154, 89, 149, 77, 86, 23, 64, 39, 161, 65, 117, 13, 168, 111, 80, 132,
    91, 107, 52, 81, 24, 44, 128, 79, 144, 62, 104, 8, 146, 10, 70, 51, 119, 63, 48, 40, 34, 53, 122,
    82, 94, 1, 138, 83, 134, 29, 118, 93, 112, 99, 92, 103, 142, 7, 160, 15, 50, 101, 42, 55, 98, 69,
    76, 37, 100, 157, 114, 45, 140, 17, 150, 19, 148, 75] (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w165 : W 165 4940 := witF' 164 4940
    [125, 5, 123, 51, 83, 3, 25, 87, 75, 115, 29, 21, 89, 127, 66, 73, 151, 91, 119, 69, 18, 85, 6, 67,
    61, 57, 147, 31, 55, 96, 161, 45, 129, 79, 49, 47, 10, 105, 94, 1, 111, 9, 153, 65, 135, 137, 36,
    17, 71, 19, 109, 13, 33, 27, 22, 84, 117, 37, 26, 43, 40, 146, 130, 101, 46, 141, 103, 114, 76, 7,
    133, 140, 12, 97, 35, 120, 163, 23, 48, 99, 8, 158, 92, 11, 155, 63, 24, 81, 15, 39, 108, 59, 106,
    34, 38, 44, 70, 41, 14, 150, 159, 142, 143, 132, 139, 42, 98, 124, 95, 80, 100, 152, 60, 148, 107,
    160, 4, 134, 145, 126, 144, 118, 52, 78, 121, 116, 113, 136, 90, 56, 2, 112, 88, 53, 77, 164, 157,
    110, 32, 82, 30, 162, 72, 50, 149, 54, 28, 156, 64, 128, 131, 122, 20, 138, 16, 154, 93, 86, 104,
    102, 62, 74, 0, 58, 68]
    [162, 39, 130, 5, 116, 1, 22, 69, 80, 41, 36, 83, 72, 51, 98, 88, 154, 47, 20, 49, 152, 11, 54, 77,
    86, 6, 58, 53, 146, 10, 140, 27, 138, 52, 93, 74, 46, 57, 94, 89, 60, 97, 105, 59, 95, 31, 64, 35,
    78, 34, 143, 3, 122, 133, 145, 28, 129, 25, 163, 91, 112, 24, 160, 85, 148, 43, 14, 23, 164, 19,
    96, 48, 142, 15, 161, 8, 68, 134, 123, 33, 109, 87, 139, 4, 55, 21, 157, 7, 132, 12, 128, 17, 82,
    156, 38, 108, 29, 73, 106, 79, 110, 63, 159, 66, 158, 37, 92, 114, 90, 50, 137, 40, 131, 126, 67,
    9, 125, 56, 121, 18, 75, 124, 151, 2, 107, 0, 119, 13, 149, 32, 62, 150, 103, 70, 117, 44, 127, 45,
    153, 104, 71, 65, 101, 102, 120, 118, 61, 26, 113, 144, 99, 16, 111, 42, 155, 84, 147, 136, 81,
    100, 115, 30, 141, 76, 135] (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w160 : W 160 4642 := witF' 159 4642
    [146, 2, 96, 81, 118, 99, 116, 11, 134, 57, 154, 41, 54, 19, 114, 3, 106, 141, 126, 71, 84, 83, 44,
    113, 104, 33, 90, 66, 28, 61, 58, 9, 144, 16, 142, 143, 68, 6, 122, 125, 136, 13, 138, 92, 51, 52,
    148, 15, 131, 32, 70, 95, 80, 56, 132, 59, 159, 5, 74, 17, 156, 85, 69, 75, 151, 62, 149, 26, 53,
    20, 120, 87, 21, 47, 128, 60, 137, 153, 152, 102, 107, 93, 158, 7, 140, 101, 150, 30, 91, 63, 67,
    50, 155, 14, 108, 100, 1, 12, 124, 25, 45, 121, 157, 35, 119, 10, 98, 94, 110, 24, 139, 42, 145,
    29, 115, 72, 135, 37, 39, 27, 76, 48, 147, 4, 123, 38, 49, 23, 73, 109, 105, 130, 77, 0, 89, 64,
    111, 82, 133, 8, 31, 36, 117, 22, 55, 86, 65, 88, 97, 34, 127, 78, 129, 40, 103, 112, 79, 18, 43,
    46]
    [133, 96, 1, 15, 123, 57, 37, 83, 139, 31, 105, 7, 97, 41, 93, 47, 33, 59, 157, 13, 69, 72, 143,
    127, 109, 99, 67, 119, 28, 113, 87, 140, 49, 25, 149, 103, 141, 117, 125, 118, 153, 11, 111, 158,
    22, 100, 159, 73, 121, 126, 91, 44, 45, 68, 12, 144, 53, 9, 30, 55, 75, 29, 65, 89, 135, 146, 27,
    90, 36, 62, 50, 19, 115, 128, 58, 63, 120, 132, 151, 156, 52, 3, 137, 21, 20, 61, 145, 71, 147,
    134, 26, 88, 43, 81, 107, 51, 2, 148, 106, 5, 95, 85, 79, 154, 24, 130, 16, 80, 94, 129, 108, 136,
    155, 23, 14, 114, 6, 142, 4, 104, 70, 101, 38, 124, 98, 39, 18, 150, 74, 152, 131, 48, 54, 138, 8,
    116, 40, 76, 42, 110, 84, 17, 34, 35, 32, 112, 0, 122, 46, 66, 86, 64, 78, 77, 10, 92, 60, 102, 82,
    56] (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w157 : W 157 4468 := witF' 156 4468
    [59, 46, 6, 54, 131, 110, 27, 30, 38, 96, 71, 74, 129, 76, 39, 102, 87, 136, 21, 94, 33, 122, 8,
    106, 29, 130, 3, 120, 47, 140, 69, 125, 18, 108, 23, 138, 77, 100, 55, 152, 5, 124, 99, 67, 56,
    126, 98, 134, 111, 101, 109, 72, 141, 128, 65, 144, 90, 114, 84, 119, 1, 64, 155, 92, 112, 88, 32,
    62, 68, 82, 52, 89, 13, 150, 0, 137, 17, 83, 105, 81, 86, 156, 79, 154, 24, 135, 14, 123, 20, 139,
    11, 148, 12, 7, 60, 142, 34, 113, 117, 107, 95, 115, 53, 118, 22, 153, 40, 146, 57, 147, 104, 91,
    2, 149, 44, 132, 80, 103, 45, 133, 70, 151, 9, 143, 116, 127, 41, 75, 36, 31, 66, 25, 43, 121, 48,
    97, 4, 15, 50, 49, 78, 35, 63, 61, 58, 93, 26, 85, 10, 145, 16, 73, 51, 37, 42, 19, 28]
    [74, 60, 112, 26, 136, 40, 2, 93, 22, 122, 148, 90, 92, 72, 86, 137, 150, 76, 32, 155, 88, 18, 104,
    34, 84, 131, 146, 6, 156, 24, 7, 129, 66, 20, 96, 141, 128, 153, 8, 14, 106, 126, 154, 132, 114,
    118, 1, 28, 134, 139, 138, 152, 70, 102, 3, 38, 44, 108, 144, 0, 94, 143, 67, 142, 61, 54, 130, 43,
    68, 30, 120, 10, 51, 151, 11, 127, 13, 36, 140, 82, 116, 79, 69, 77, 58, 147, 80, 16, 65, 71, 56,
    111, 63, 145, 19, 100, 9, 135, 46, 42, 37, 49, 15, 117, 110, 78, 23, 99, 33, 50, 5, 48, 64, 97, 57,
    101, 124, 98, 103, 59, 27, 133, 21, 87, 41, 31, 45, 125, 53, 12, 25, 4, 115, 119, 47, 85, 17, 75,
    35, 89, 29, 52, 95, 123, 55, 149, 107, 109, 91, 113, 73, 121, 39, 105, 83, 62, 81] (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w155 : W 155 4386 := witF' 154 4386
    [0, 142, 46, 82, 2, 88, 42, 126, 20, 113, 32, 70, 30, 148, 26, 48, 60, 91, 114, 152, 98, 80, 74, 84,
    112, 78, 56, 29, 130, 25, 40, 27, 38, 23, 6, 144, 24, 3, 4, 90, 34, 140, 28, 120, 92, 79, 122, 102,
    117, 63, 109, 154, 36, 76, 72, 96, 8, 41, 133, 1, 44, 116, 14, 136, 68, 138, 49, 33, 7, 9, 61, 37,
    10, 50, 123, 15, 151, 104, 16, 58, 22, 43, 54, 67, 143, 128, 105, 62, 85, 150, 51, 94, 141, 39, 64,
    52, 66, 134, 86, 100, 101, 108, 145, 106, 45, 21, 131, 77, 69, 110, 57, 11, 125, 19, 55, 119, 153,
    13, 103, 93, 121, 83, 95, 17, 97, 132, 12, 146, 149, 89, 137, 53, 115, 87, 129, 71, 18, 35, 65,
    124, 81, 5, 135, 73, 31, 118, 111, 59, 127, 99, 107, 75, 147, 47, 139]
    [0, 59, 4, 37, 38, 141, 34, 68, 56, 69, 72, 111, 126, 117, 62, 75, 78, 123, 136, 113, 8, 105, 80,
    33, 36, 29, 14, 31, 42, 27, 12, 144, 10, 67, 40, 137, 52, 71, 32, 93, 30, 57, 6, 81, 60, 104, 2,
    153, 15, 66, 73, 90, 95, 131, 82, 114, 26, 110, 79, 147, 16, 70, 87, 49, 94, 138, 96, 83, 64, 108,
    11, 135, 54, 143, 22, 151, 53, 107, 25, 45, 21, 140, 3, 121, 23, 88, 98, 133, 5, 129, 39, 17, 44,
    119, 91, 122, 55, 124, 20, 149, 99, 100, 47, 118, 77, 86, 103, 150, 101, 50, 109, 146, 24, 9, 18,
    132, 61, 48, 145, 115, 43, 120, 46, 74, 139, 112, 7, 148, 85, 134, 28, 106, 125, 58, 97, 142, 63,
    130, 65, 154, 41, 92, 1, 84, 35, 102, 127, 152, 13, 128, 89, 76, 19, 116, 51] (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w153 : W 153 4257 := witF' 152 4257
    [131, 46, 21, 62, 99, 38, 51, 52, 13, 66, 89, 44, 9, 10, 93, 14, 137, 32, 63, 18, 19, 58, 65, 26,
    107, 88, 147, 8, 57, 2, 151, 40, 73, 25, 149, 36, 83, 3, 133, 50, 61, 20, 78, 82, 115, 15, 125, 90,
    123, 60, 139, 69, 122, 41, 140, 4, 136, 22, 30, 127, 106, 16, 135, 37, 117, 80, 101, 102, 144, 75,
    126, 72, 110, 59, 111, 116, 128, 23, 114, 6, 87, 0, 152, 5, 148, 12, 119, 79, 42, 85, 28, 31, 94,
    95, 146, 11, 76, 113, 64, 97, 145, 29, 54, 55, 86, 77, 130, 1, 112, 24, 141, 49, 124, 129, 118, 74,
    138, 91, 92, 48, 56, 17, 150, 121, 68, 67, 120, 34, 105, 33, 104, 39, 134, 27, 103, 47, 143, 81,
    98, 45, 132, 7, 84, 109, 96, 43, 100, 35, 108, 71, 142, 53, 70]
    [81, 107, 29, 37, 55, 83, 79, 141, 27, 12, 13, 95, 85, 8, 15, 45, 61, 121, 19, 20, 41, 2, 57, 77,
    109, 33, 23, 133, 90, 101, 58, 91, 17, 129, 127, 147, 35, 63, 5, 131, 31, 53, 88, 145, 11, 139, 1,
    135, 119, 111, 39, 6, 7, 151, 102, 103, 120, 28, 21, 73, 49, 40, 3, 18, 98, 22, 9, 125, 124, 51,
    152, 149, 71, 32, 115, 69, 96, 105, 42, 87, 65, 137, 43, 36, 142, 89, 104, 80, 25, 10, 47, 117,
    118, 14, 92, 93, 144, 99, 138, 4, 146, 66, 67, 134, 130, 128, 60, 24, 148, 143, 72, 74, 108, 97,
    78, 44, 75, 64, 114, 86, 126, 123, 52, 48, 112, 46, 70, 59, 76, 113, 106, 0, 140, 38, 132, 62, 56,
    16, 116, 50, 54, 110, 150, 136, 68, 100, 94, 26, 84, 34, 122, 30, 82] (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w152 : W 152 4216 := witF' 151 4216
    [90, 6, 92, 52, 66, 40, 11, 24, 110, 126, 146, 32, 25, 124, 80, 22, 12, 30, 1, 96, 122, 16, 140, 14,
    49, 120, 134, 44, 78, 104, 79, 84, 20, 58, 42, 94, 138, 144, 27, 54, 70, 89, 13, 119, 9, 4, 100,
    72, 7, 68, 142, 56, 62, 88, 64, 76, 128, 0, 63, 127, 86, 60, 50, 18, 36, 26, 33, 151, 82, 10, 47,
    59, 150, 8, 98, 51, 21, 57, 3, 139, 148, 69, 112, 135, 17, 73, 118, 107, 74, 121, 31, 129, 106, 71,
    19, 125, 37, 46, 35, 34, 38, 28, 53, 115, 15, 147, 130, 91, 101, 67, 75, 95, 102, 137, 123, 55,
    117, 99, 113, 133, 114, 149, 132, 87, 45, 141, 5, 109, 136, 2, 108, 145, 29, 48, 85, 143, 65, 131,
    23, 43, 39, 105, 116, 111, 77, 83, 93, 81, 61, 97, 41, 103]
    [57, 18, 129, 78, 45, 126, 1, 48, 73, 44, 69, 6, 16, 42, 23, 104, 21, 84, 63, 94, 32, 76, 15, 138,
    7, 12, 65, 38, 101, 132, 17, 90, 11, 66, 99, 98, 64, 96, 100, 140, 5, 150, 34, 139, 27, 124, 97,
    70, 133, 24, 62, 75, 3, 102, 39, 115, 51, 77, 33, 71, 61, 148, 52, 58, 54, 136, 4, 109, 49, 81, 40,
    93, 47, 85, 88, 110, 55, 144, 28, 30, 14, 147, 68, 145, 31, 134, 60, 123, 53, 41, 0, 107, 2, 146,
    35, 111, 19, 149, 74, 117, 46, 108, 112, 151, 29, 141, 92, 87, 130, 127, 8, 143, 82, 118, 120, 103,
    142, 116, 86, 43, 25, 89, 20, 114, 13, 95, 9, 59, 56, 91, 106, 137, 122, 119, 26, 83, 128, 113, 36,
    79, 22, 125, 50, 135, 37, 131, 10, 105, 80, 121, 72, 67] (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w151 : W 151 4163 := witF' 150 4163
    [39, 84, 91, 16, 93, 44, 45, 6, 127, 28, 131, 76, 111, 18, 37, 55, 123, 106, 147, 72, 137, 22, 119,
    32, 24, 20, 133, 58, 77, 14, 89, 2, 69, 67, 47, 8, 129, 46, 81, 88, 145, 52, 61, 40, 87, 36, 49,
    12, 116, 21, 136, 25, 19, 51, 138, 68, 121, 10, 75, 104, 132, 62, 59, 13, 82, 42, 120, 35, 41, 56,
    50, 130, 139, 64, 142, 100, 109, 5, 140, 53, 98, 34, 135, 26, 74, 30, 66, 0, 107, 15, 105, 27, 118,
    73, 113, 3, 149, 85, 114, 71, 78, 33, 38, 4, 108, 23, 86, 7, 144, 11, 150, 1, 115, 9, 141, 57, 148,
    103, 102, 101, 134, 48, 94, 143, 112, 97, 80, 83, 110, 95, 70, 99, 146, 31, 54, 65, 124, 117, 92,
    29, 122, 79, 128, 63, 96, 43, 90, 17, 60, 125, 126]
    [87, 111, 31, 95, 103, 77, 7, 107, 35, 113, 57, 109, 47, 63, 29, 89, 3, 147, 13, 52, 25, 49, 21,
    105, 24, 51, 83, 91, 9, 139, 85, 133, 23, 101, 81, 67, 45, 14, 102, 0, 43, 68, 65, 145, 5, 6, 37,
    34, 121, 46, 70, 53, 41, 79, 134, 15, 69, 115, 27, 62, 148, 42, 61, 143, 73, 135, 86, 33, 55, 32,
    130, 99, 19, 93, 84, 58, 11, 28, 100, 141, 126, 38, 64, 127, 1, 97, 106, 44, 39, 30, 146, 2, 138,
    4, 122, 129, 144, 125, 80, 131, 75, 119, 118, 117, 59, 90, 17, 88, 104, 76, 128, 12, 124, 94, 98,
    112, 48, 137, 92, 22, 66, 56, 140, 16, 136, 149, 150, 8, 142, 36, 71, 10, 60, 26, 120, 82, 50, 20,
    54, 72, 78, 114, 74, 123, 108, 40, 132, 18, 116, 96, 110] (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w150 : W 150 4114 := witF' 149 4114
    [98, 73, 82, 77, 39, 89, 116, 97, 124, 71, 1, 53, 140, 31, 95, 131, 93, 47, 134, 25, 83, 125, 55,
    81, 146, 69, 122, 4, 136, 19, 74, 43, 130, 61, 142, 10, 139, 127, 137, 123, 141, 21, 132, 133, 94,
    143, 145, 35, 107, 2, 103, 99, 128, 113, 104, 29, 118, 49, 138, 41, 80, 23, 147, 5, 126, 76, 92,
    70, 114, 135, 9, 87, 13, 115, 96, 7, 37, 26, 144, 32, 101, 22, 72, 66, 100, 40, 75, 60, 109, 90,
    67, 8, 121, 105, 68, 28, 91, 85, 102, 36, 57, 88, 78, 44, 59, 12, 11, 149, 84, 20, 45, 33, 3, 56,
    79, 86, 117, 34, 112, 18, 51, 30, 119, 0, 17, 120, 110, 38, 63, 48, 129, 46, 54, 14, 106, 24, 15,
    6, 148, 62, 58, 64, 111, 108, 52, 50, 27, 16, 65, 42]
    [123, 10, 49, 112, 27, 63, 137, 75, 91, 70, 35, 106, 105, 72, 133, 136, 147, 124, 119, 29, 109, 41,
    81, 61, 135, 19, 77, 146, 95, 55, 121, 13, 79, 111, 117, 47, 99, 76, 127, 4, 85, 59, 149, 31, 103,
    110, 131, 17, 129, 57, 145, 120, 144, 11, 132, 22, 113, 100, 140, 104, 87, 33, 139, 128, 141, 148,
    83, 90, 94, 25, 67, 9, 82, 1, 30, 86, 65, 3, 102, 114, 60, 23, 2, 20, 108, 97, 115, 71, 101, 5, 89,
    96, 66, 16, 44, 14, 74, 7, 0, 51, 84, 80, 98, 50, 54, 93, 134, 48, 143, 88, 126, 142, 118, 53, 68,
    73, 6, 116, 56, 122, 125, 92, 26, 39, 8, 21, 64, 37, 52, 130, 32, 15, 42, 43, 18, 69, 28, 38, 58,
    36, 12, 40, 34, 45, 78, 46, 24, 62, 138, 107] (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w149 : W 149 4071 := witF' 148 4071
    [73, 127, 29, 131, 119, 2, 77, 97, 41, 81, 55, 67, 39, 137, 5, 129, 51, 72, 1, 61, 11, 143, 105,
    139, 123, 79, 35, 10, 37, 86, 135, 43, 71, 93, 110, 74, 13, 0, 21, 16, 3, 87, 17, 63, 53, 19, 44,
    57, 69, 85, 45, 38, 89, 32, 111, 121, 33, 141, 78, 62, 96, 31, 148, 56, 140, 42, 7, 133, 107, 18,
    9, 15, 126, 75, 142, 98, 92, 20, 144, 54, 130, 22, 68, 147, 27, 103, 91, 28, 66, 8, 83, 50, 65,
    125, 80, 26, 104, 101, 58, 102, 136, 47, 49, 95, 23, 59, 88, 52, 114, 6, 76, 64, 134, 109, 138,
    115, 118, 4, 90, 145, 122, 99, 48, 46, 132, 117, 112, 30, 70, 34, 84, 24, 146, 25, 94, 14, 36, 12,
    120, 116, 106, 40, 108, 100, 82, 113, 124, 60, 128]
    [37, 18, 5, 40, 117, 14, 109, 66, 89, 70, 27, 20, 137, 36, 135, 71, 39, 42, 69, 45, 77, 38, 81, 104,
    131, 133, 95, 84, 87, 2, 127, 61, 53, 56, 129, 26, 136, 28, 51, 12, 141, 8, 65, 31, 46, 50, 123,
    101, 122, 102, 91, 16, 107, 44, 79, 10, 63, 47, 98, 105, 147, 19, 59, 43, 111, 92, 88, 11, 82, 48,
    128, 32, 17, 0, 35, 73, 110, 6, 58, 25, 94, 9, 144, 90, 130, 49, 29, 41, 106, 52, 118, 86, 76, 33,
    134, 103, 60, 7, 75, 121, 143, 97, 99, 85, 96, 22, 140, 68, 142, 113, 34, 54, 126, 145, 108, 115,
    139, 125, 116, 4, 138, 55, 120, 24, 146, 93, 72, 1, 148, 15, 80, 3, 124, 67, 112, 30, 100, 13, 114,
    23, 64, 57, 74, 21, 78, 119, 132, 83, 62] (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w146 : W 146 3909 := witF' 145 3909
    [39, 29, 121, 33, 63, 103, 111, 17, 69, 93, 75, 3, 107, 13, 101, 140, 145, 113, 115, 84, 73, 81, 57,
    43, 119, 105, 95, 87, 50, 97, 99, 120, 41, 124, 127, 1, 51, 71, 36, 112, 109, 55, 37, 23, 143, 78,
    15, 7, 139, 9, 131, 122, 24, 134, 88, 5, 12, 130, 30, 67, 117, 106, 76, 96, 91, 61, 125, 85, 137,
    90, 102, 116, 129, 132, 114, 138, 83, 21, 133, 11, 54, 144, 45, 72, 28, 47, 48, 128, 141, 31, 80,
    19, 25, 94, 34, 68, 79, 59, 0, 89, 38, 70, 74, 53, 18, 123, 32, 92, 20, 65, 40, 136, 6, 60, 135,
    49, 108, 27, 26, 82, 52, 86, 77, 100, 10, 56, 8, 46, 4, 142, 2, 104, 58, 35, 66, 118, 22, 110, 16,
    64, 42, 98, 14, 126, 44, 62]
    [98, 35, 130, 11, 128, 55, 112, 47, 126, 49, 124, 79, 56, 13, 142, 46, 138, 7, 104, 91, 108, 77,
    136, 43, 52, 92, 118, 117, 84, 1, 58, 89, 106, 3, 94, 133, 38, 42, 100, 0, 110, 32, 140, 23, 144,
    82, 127, 85, 86, 115, 28, 36, 120, 103, 80, 41, 125, 22, 132, 97, 113, 65, 145, 4, 139, 109, 134,
    59, 95, 8, 101, 37, 83, 20, 102, 10, 62, 122, 45, 96, 90, 21, 119, 76, 19, 67, 121, 27, 54, 99, 69,
    64, 107, 9, 93, 26, 63, 29, 141, 30, 123, 14, 70, 5, 131, 25, 61, 12, 116, 40, 137, 6, 39, 17, 74,
    18, 71, 60, 135, 24, 31, 2, 51, 105, 33, 66, 143, 34, 87, 72, 57, 50, 73, 78, 53, 114, 111, 68, 75,
    48, 15, 88, 129, 44, 81, 16] (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w144 : W 144 3802 := witF' 143 3802
    [113, 64, 105, 62, 69, 0, 107, 102, 122, 14, 117, 36, 79, 22, 39, 108, 123, 18, 92, 74, 141, 80, 57,
    24, 119, 66, 131, 42, 137, 126, 143, 54, 125, 15, 133, 12, 89, 6, 77, 44, 34, 4, 47, 35, 81, 132,
    116, 78, 95, 8, 98, 68, 139, 84, 40, 31, 93, 26, 87, 114, 28, 7, 48, 32, 109, 82, 99, 49, 128, 51,
    63, 90, 115, 33, 70, 52, 71, 11, 111, 38, 120, 10, 140, 101, 142, 17, 61, 16, 20, 5, 96, 41, 58,
    106, 127, 27, 103, 2, 86, 100, 138, 25, 129, 37, 124, 9, 135, 46, 91, 3, 83, 21, 104, 85, 97, 29,
    56, 43, 50, 13, 60, 67, 134, 1, 136, 121, 30, 23, 76, 45, 110, 19, 118, 65, 130, 75, 112, 59, 88,
    53, 94, 55, 72, 73]
    [5, 123, 97, 109, 41, 89, 37, 61, 49, 105, 81, 77, 35, 119, 9, 33, 87, 85, 17, 131, 88, 111, 13,
    127, 23, 101, 57, 95, 60, 115, 126, 55, 63, 73, 40, 43, 11, 103, 79, 14, 54, 91, 27, 117, 39, 129,
    107, 42, 62, 67, 118, 69, 75, 139, 31, 141, 116, 22, 92, 137, 120, 86, 3, 70, 1, 133, 25, 121, 51,
    4, 74, 76, 142, 143, 19, 135, 128, 38, 47, 12, 21, 44, 65, 110, 53, 113, 98, 58, 138, 36, 71, 108,
    18, 56, 140, 48, 90, 114, 50, 66, 99, 83, 7, 96, 112, 2, 93, 6, 15, 64, 130, 78, 136, 0, 59, 72,
    46, 10, 132, 24, 80, 125, 8, 16, 104, 32, 29, 94, 68, 102, 134, 26, 45, 34, 122, 106, 124, 28, 100,
    52, 82, 20, 84, 30] (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w142 : W 142 3675 := witF' 141 3675
    [14, 73, 98, 109, 50, 81, 122, 95, 26, 41, 40, 91, 56, 141, 16, 103, 8, 104, 116, 67, 82, 97, 10,
    85, 106, 89, 0, 107, 36, 137, 100, 123, 20, 131, 66, 47, 32, 129, 3, 83, 80, 74, 21, 125, 35, 139,
    140, 99, 53, 135, 58, 94, 71, 105, 88, 111, 12, 130, 57, 92, 4, 134, 23, 133, 30, 42, 59, 119, 13,
    93, 55, 78, 70, 75, 117, 138, 34, 62, 2, 60, 37, 124, 51, 118, 27, 113, 15, 112, 38, 121, 86, 52,
    110, 136, 22, 79, 65, 49, 39, 76, 7, 64, 68, 115, 19, 128, 1, 90, 33, 28, 9, 24, 77, 114, 6, 102,
    45, 96, 25, 120, 17, 48, 87, 127, 29, 46, 11, 44, 43, 84, 101, 126, 69, 132, 5, 108, 61, 72, 63,
    54, 31, 18]
    [26, 106, 78, 38, 60, 134, 114, 100, 16, 110, 22, 126, 56, 68, 0, 86, 14, 120, 141, 104, 32, 42, 94,
    62, 111, 118, 8, 84, 109, 124, 64, 140, 36, 108, 76, 44, 28, 80, 88, 98, 10, 9, 65, 128, 127, 116,
    125, 35, 121, 97, 4, 82, 91, 48, 139, 70, 12, 58, 50, 66, 79, 136, 77, 138, 101, 96, 34, 19, 102,
    132, 72, 52, 137, 1, 41, 73, 99, 112, 71, 95, 40, 5, 20, 39, 129, 23, 90, 122, 54, 25, 107, 11, 59,
    69, 51, 7, 117, 21, 2, 47, 30, 130, 115, 15, 17, 53, 24, 27, 135, 3, 92, 55, 87, 85, 113, 103, 18,
    74, 83, 67, 119, 89, 6, 31, 81, 43, 131, 123, 105, 37, 57, 33, 133, 63, 61, 49, 93, 29, 75, 45, 46,
    13] (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w141 : W 141 3637 := witF' 140 3637
    [33, 106, 9, 62, 111, 12, 81, 34, 77, 18, 123, 72, 63, 28, 113, 68, 49, 1, 47, 22, 19, 24, 135, 0,
    109, 16, 122, 36, 120, 30, 51, 61, 87, 10, 5, 80, 129, 84, 132, 38, 37, 3, 112, 4, 104, 15, 75, 44,
    39, 26, 139, 99, 76, 17, 23, 56, 89, 66, 73, 27, 69, 13, 48, 20, 126, 125, 101, 14, 133, 11, 102,
    7, 119, 8, 71, 2, 114, 21, 57, 32, 94, 54, 134, 127, 93, 25, 131, 83, 140, 6, 52, 50, 90, 82, 110,
    60, 136, 40, 128, 95, 138, 29, 98, 31, 137, 45, 117, 79, 124, 41, 121, 43, 96, 65, 58, 105, 116,
    107, 86, 67, 100, 103, 88, 55, 74, 42, 92, 53, 118, 85, 108, 59, 97, 46, 70, 91, 78, 115, 130, 35,
    64]
    [23, 17, 75, 41, 43, 34, 89, 71, 73, 2, 33, 69, 5, 61, 67, 45, 25, 53, 9, 20, 63, 77, 19, 54, 21,
    85, 49, 59, 13, 101, 29, 103, 79, 0, 7, 139, 27, 40, 39, 48, 97, 109, 125, 111, 47, 105, 133, 18,
    62, 16, 91, 30, 90, 127, 81, 123, 55, 78, 114, 131, 95, 31, 3, 12, 140, 113, 57, 119, 15, 60, 134,
    74, 11, 58, 124, 46, 52, 8, 136, 107, 35, 6, 93, 87, 37, 129, 118, 32, 122, 56, 92, 135, 126, 84,
    80, 99, 112, 132, 102, 51, 120, 66, 70, 121, 44, 115, 1, 117, 130, 24, 94, 4, 42, 14, 76, 137, 116,
    106, 128, 72, 28, 110, 26, 10, 108, 65, 64, 83, 98, 36, 138, 86, 38, 68, 82, 22, 96, 104, 100, 50,
    88] (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w140 : W 140 3588 := witF' 139 3588
    [74, 124, 54, 108, 64, 86, 38, 88, 84, 132, 20, 110, 52, 76, 12, 62, 78, 68, 92, 100, 72, 102, 48,
    56, 26, 107, 90, 98, 131, 69, 4, 22, 44, 30, 34, 57, 16, 130, 115, 138, 139, 89, 10, 66, 0, 122,
    103, 29, 119, 112, 60, 136, 46, 41, 116, 118, 125, 50, 117, 128, 8, 95, 6, 97, 70, 7, 14, 9, 18,
    96, 42, 67, 81, 61, 58, 126, 79, 104, 109, 49, 24, 94, 40, 134, 133, 33, 36, 43, 71, 80, 93, 5, 37,
    120, 51, 55, 53, 25, 113, 82, 65, 39, 28, 11, 32, 106, 2, 19, 135, 3, 47, 17, 137, 1, 129, 35, 105,
    45, 75, 13, 111, 83, 15, 114, 59, 91, 101, 63, 127, 87, 77, 31, 99, 23, 121, 21, 123, 73, 85, 27]
    [44, 113, 106, 109, 30, 91, 62, 65, 60, 67, 42, 103, 14, 119, 66, 122, 36, 111, 68, 107, 10, 135,
    31, 133, 80, 97, 24, 139, 102, 47, 33, 131, 104, 85, 34, 115, 86, 92, 6, 101, 82, 53, 70, 87, 32,
    117, 52, 110, 22, 79, 57, 94, 12, 96, 2, 95, 23, 35, 74, 124, 50, 73, 15, 127, 4, 100, 43, 71, 17,
    29, 64, 88, 20, 137, 0, 118, 13, 130, 16, 76, 89, 72, 99, 121, 8, 138, 5, 129, 7, 41, 26, 125, 18,
    90, 81, 61, 69, 63, 27, 132, 19, 126, 21, 46, 77, 116, 105, 25, 3, 78, 11, 120, 49, 98, 123, 38,
    54, 58, 55, 48, 93, 134, 45, 136, 1, 56, 75, 128, 59, 114, 37, 28, 9, 84, 83, 108, 51, 112, 39, 40] (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w139 : W 139 3554 := witF' 138 3554
    [1, 121, 15, 89, 63, 71, 65, 75, 125, 4, 33, 137, 77, 111, 44, 97, 73, 129, 23, 67, 9, 11, 45, 87,
    13, 43, 102, 12, 94, 135, 85, 57, 49, 2, 3, 119, 25, 131, 83, 61, 110, 51, 47, 32, 39, 117, 99, 41,
    138, 59, 54, 62, 36, 101, 19, 127, 79, 14, 70, 18, 37, 133, 27, 82, 53, 80, 7, 95, 35, 26, 68, 56,
    48, 109, 76, 16, 21, 78, 126, 55, 29, 81, 103, 123, 132, 93, 120, 20, 88, 30, 5, 69, 31, 107, 130,
    113, 52, 6, 100, 8, 118, 10, 17, 84, 92, 24, 124, 105, 98, 115, 112, 50, 128, 34, 28, 122, 90, 72,
    116, 46, 42, 74, 136, 66, 86, 22, 114, 38, 58, 0, 104, 40, 108, 91, 106, 60, 134, 64, 96]
    [129, 0, 33, 34, 9, 90, 97, 66, 99, 20, 101, 21, 27, 24, 57, 2, 75, 102, 59, 54, 87, 76, 125, 18,
    105, 36, 69, 62, 114, 80, 89, 92, 43, 10, 113, 68, 52, 60, 127, 44, 131, 47, 120, 25, 14, 22, 119,
    42, 72, 32, 111, 41, 96, 64, 50, 79, 71, 31, 128, 49, 135, 39, 51, 4, 137, 6, 123, 19, 70, 91, 58,
    5, 117, 16, 121, 7, 74, 12, 77, 56, 65, 81, 63, 38, 103, 30, 124, 23, 88, 3, 116, 133, 104, 85, 28,
    67, 138, 15, 108, 46, 98, 53, 26, 82, 130, 107, 134, 93, 132, 73, 40, 13, 110, 95, 126, 109, 118,
    45, 100, 35, 86, 1, 115, 83, 106, 8, 78, 55, 112, 17, 94, 37, 84, 61, 136, 29, 122, 11, 48] (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w138 : W 138 3490 := witF' 137 3490
    [113, 112, 73, 50, 95, 64, 83, 82, 49, 60, 29, 98, 119, 70, 20, 72, 101, 128, 48, 136, 55, 96, 77,
    30, 42, 114, 7, 116, 40, 58, 17, 80, 67, 111, 35, 52, 53, 118, 12, 107, 61, 110, 88, 132, 32, 108,
    97, 27, 36, 122, 5, 123, 90, 63, 59, 68, 99, 84, 124, 33, 18, 130, 86, 65, 45, 133, 28, 102, 14,
    92, 71, 47, 76, 78, 3, 106, 121, 129, 54, 69, 57, 31, 23, 13, 74, 87, 22, 100, 41, 9, 34, 131, 8,
    120, 104, 25, 62, 134, 21, 103, 2, 109, 6, 127, 43, 37, 11, 125, 16, 126, 105, 115, 0, 19, 89, 75,
    38, 137, 44, 51, 46, 117, 39, 1, 26, 85, 4, 135, 56, 79, 66, 15, 10, 93, 24, 91, 94, 81]
    [112, 123, 100, 74, 126, 50, 102, 26, 92, 89, 132, 106, 38, 83, 68, 131, 108, 30, 60, 113, 14, 98,
    86, 82, 134, 95, 124, 47, 66, 10, 23, 81, 44, 59, 90, 34, 48, 105, 116, 122, 28, 88, 24, 104, 118,
    64, 120, 71, 18, 8, 3, 119, 35, 36, 78, 20, 128, 80, 29, 54, 9, 40, 96, 53, 5, 63, 130, 32, 55, 79,
    13, 70, 15, 2, 84, 115, 72, 22, 73, 129, 31, 137, 7, 6, 57, 125, 62, 85, 42, 114, 52, 135, 69, 133,
    136, 4, 21, 46, 11, 56, 87, 16, 67, 99, 94, 110, 75, 39, 45, 101, 41, 33, 1, 0, 25, 111, 27, 121,
    37, 12, 93, 76, 49, 51, 58, 107, 109, 103, 17, 77, 61, 91, 43, 65, 97, 127, 19, 117] (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w137 : W 137 3449 := witF' 136 3449
    [93, 112, 87, 5, 125, 69, 95, 17, 25, 71, 107, 45, 111, 13, 89, 1, 55, 81, 135, 21, 51, 72, 119, 9,
    62, 77, 75, 7, 48, 19, 131, 65, 97, 126, 41, 37, 117, 57, 73, 29, 50, 11, 33, 15, 113, 132, 36, 3,
    16, 67, 14, 120, 44, 83, 56, 101, 6, 100, 133, 63, 129, 43, 0, 47, 127, 66, 123, 91, 38, 35, 103,
    122, 76, 136, 4, 99, 109, 31, 105, 49, 59, 124, 24, 106, 98, 27, 8, 78, 79, 82, 121, 54, 52, 134,
    12, 39, 61, 42, 46, 86, 102, 23, 10, 116, 28, 80, 34, 30, 115, 84, 88, 53, 60, 26, 32, 130, 85, 58,
    92, 94, 22, 108, 74, 96, 18, 110, 64, 128, 104, 118, 90, 68, 40, 70, 20, 114, 2]
    [62, 15, 136, 47, 74, 3, 56, 27, 86, 23, 102, 41, 94, 13, 50, 43, 48, 7, 124, 29, 134, 19, 120, 101,
    82, 8, 113, 85, 104, 39, 107, 77, 114, 42, 106, 69, 46, 35, 68, 95, 132, 34, 97, 61, 52, 11, 98,
    63, 28, 79, 40, 20, 92, 111, 91, 16, 54, 37, 117, 80, 112, 96, 24, 59, 126, 31, 65, 49, 131, 5,
    133, 9, 21, 38, 122, 26, 72, 25, 87, 88, 105, 17, 89, 53, 109, 116, 99, 2, 110, 14, 130, 67, 118,
    0, 119, 6, 123, 32, 84, 75, 57, 55, 100, 70, 128, 78, 83, 10, 121, 76, 125, 12, 1, 44, 135, 108,
    103, 36, 129, 22, 51, 90, 71, 66, 81, 4, 33, 64, 127, 60, 115, 30, 45, 58, 93, 18, 73] (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w136 : W 136 3382 := witF' 135 3382
    [86, 105, 53, 45, 9, 131, 83, 79, 11, 117, 69, 99, 23, 133, 15, 87, 21, 91, 98, 113, 75, 93, 81,
    107, 126, 97, 7, 71, 73, 49, 108, 121, 47, 109, 111, 77, 110, 50, 128, 101, 17, 57, 89, 119, 36,
    123, 84, 10, 1, 85, 41, 92, 70, 59, 43, 61, 29, 40, 104, 135, 62, 39, 78, 28, 16, 125, 100, 115,
    37, 0, 35, 65, 27, 54, 5, 38, 31, 34, 122, 63, 19, 6, 55, 26, 67, 95, 24, 127, 60, 30, 44, 90, 82,
    103, 112, 102, 80, 8, 132, 129, 3, 22, 116, 56, 13, 96, 32, 106, 134, 18, 120, 46, 68, 114, 48, 88,
    33, 52, 51, 94, 118, 14, 72, 42, 124, 4, 25, 20, 66, 12, 130, 2, 64, 74, 76, 58]
    [69, 48, 131, 100, 125, 74, 81, 26, 97, 4, 47, 8, 129, 104, 121, 14, 64, 40, 109, 80, 127, 16, 101,
    12, 86, 126, 83, 72, 63, 56, 89, 76, 106, 116, 77, 70, 44, 68, 75, 61, 57, 50, 123, 54, 90, 3, 111,
    32, 114, 29, 37, 118, 117, 2, 73, 82, 103, 41, 135, 53, 88, 55, 60, 79, 132, 71, 128, 84, 112, 10,
    52, 27, 122, 28, 133, 20, 134, 35, 62, 7, 96, 22, 92, 6, 46, 49, 0, 15, 115, 42, 91, 17, 51, 21,
    119, 85, 105, 25, 18, 11, 66, 39, 95, 93, 58, 1, 107, 23, 30, 33, 36, 34, 94, 19, 113, 67, 102, 9,
    120, 43, 110, 31, 78, 45, 124, 65, 24, 87, 38, 99, 130, 5, 98, 13, 108, 59] (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w135 : W 135 3364 := witF' 134 3364
    [48, 35, 132, 63, 106, 19, 90, 49, 10, 7, 124, 79, 44, 8, 34, 55, 40, 37, 30, 17, 116, 97, 22, 25,
    126, 47, 115, 23, 118, 91, 42, 15, 64, 45, 130, 1, 128, 14, 113, 51, 70, 18, 74, 31, 109, 43, 133,
    54, 122, 2, 102, 4, 67, 76, 123, 3, 88, 21, 78, 0, 95, 11, 50, 28, 58, 108, 98, 13, 100, 9, 33, 96,
    134, 5, 62, 46, 112, 29, 131, 80, 119, 61, 41, 65, 24, 20, 92, 52, 85, 68, 66, 84, 107, 73, 93, 32,
    127, 26, 117, 27, 129, 89, 75, 39, 53, 16, 121, 120, 57, 81, 87, 104, 103, 72, 110, 12, 59, 86, 69,
    114, 83, 6, 111, 94, 99, 56, 77, 60, 101, 82, 105, 36, 125, 38, 71]
    [59, 35, 49, 55, 51, 73, 121, 9, 13, 69, 8, 61, 115, 67, 37, 31, 105, 19, 41, 5, 85, 57, 22, 27, 84,
    23, 97, 99, 63, 77, 18, 43, 95, 70, 14, 1, 131, 17, 133, 103, 16, 82, 30, 45, 12, 33, 75, 25, 0, 7,
    62, 39, 87, 104, 47, 15, 125, 108, 64, 116, 127, 81, 74, 3, 32, 83, 90, 52, 89, 118, 40, 134, 113,
    93, 42, 102, 53, 126, 58, 11, 79, 109, 129, 120, 91, 88, 117, 110, 56, 101, 6, 29, 86, 94, 123, 60,
    71, 21, 66, 124, 68, 128, 50, 112, 111, 130, 4, 92, 65, 44, 114, 122, 76, 38, 119, 26, 20, 98, 28,
    80, 107, 106, 48, 54, 10, 132, 24, 96, 36, 100, 34, 78, 2, 46, 72] (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w134 : W 134 3306 := witF' 133 3306
    [34, 51, 26, 49, 100, 121, 14, 96, 74, 85, 114, 29, 112, 123, 44, 113, 82, 119, 58, 127, 13, 31, 40,
    95, 122, 75, 11, 94, 62, 56, 41, 87, 1, 109, 118, 103, 23, 69, 80, 131, 68, 124, 63, 99, 19, 125,
    81, 77, 45, 111, 4, 115, 8, 73, 64, 93, 52, 86, 2, 105, 28, 132, 91, 107, 66, 89, 16, 129, 22, 104,
    46, 78, 53, 79, 0, 133, 67, 54, 9, 128, 61, 59, 32, 20, 71, 38, 5, 101, 37, 36, 42, 117, 7, 48, 47,
    120, 10, 84, 24, 106, 97, 60, 12, 88, 43, 110, 83, 72, 33, 116, 15, 98, 50, 108, 57, 76, 39, 102,
    65, 126, 27, 70, 55, 6, 17, 30, 35, 130, 21, 18, 25, 90, 3, 92]
    [74, 32, 58, 132, 50, 86, 123, 92, 52, 78, 96, 26, 102, 20, 6, 110, 66, 124, 129, 44, 83, 128, 68,
    36, 98, 130, 2, 120, 60, 11, 125, 21, 82, 108, 0, 126, 89, 88, 85, 116, 22, 30, 90, 104, 14, 48,
    70, 94, 93, 3, 112, 1, 56, 72, 77, 122, 29, 114, 18, 81, 101, 80, 28, 42, 54, 118, 64, 76, 40, 37,
    121, 84, 107, 53, 8, 25, 115, 47, 71, 73, 38, 46, 16, 106, 97, 9, 57, 31, 103, 65, 131, 62, 133,
    55, 27, 23, 7, 100, 111, 43, 4, 87, 117, 35, 69, 59, 99, 63, 113, 33, 105, 49, 12, 15, 10, 51, 109,
    91, 34, 17, 95, 5, 24, 13, 41, 45, 119, 19, 79, 67, 127, 39, 61, 75] (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w133 : W 133 3243 := witF' 132 3243
    [84, 37, 69, 27, 28, 59, 30, 49, 65, 39, 111, 29, 24, 19, 119, 9, 100, 55, 36, 7, 113, 3, 105, 11,
    57, 1, 114, 62, 34, 40, 108, 13, 93, 17, 48, 112, 97, 25, 75, 5, 83, 43, 12, 15, 126, 98, 110, 22,
    6, 45, 125, 67, 91, 128, 121, 32, 107, 85, 129, 35, 72, 73, 52, 104, 80, 21, 56, 31, 63, 33, 96,
    124, 71, 2, 74, 58, 101, 78, 103, 16, 77, 23, 18, 102, 44, 46, 131, 92, 61, 106, 109, 116, 95, 41,
    117, 70, 0, 86, 123, 51, 10, 4, 94, 20, 99, 64, 60, 82, 115, 122, 132, 8, 53, 118, 127, 120, 90,
    50, 26, 76, 130, 68, 66, 14, 81, 54, 79, 42, 89, 38, 87, 88, 47]
    [96, 25, 73, 21, 101, 39, 48, 19, 111, 15, 100, 23, 42, 31, 123, 43, 79, 33, 82, 13, 103, 65, 47,
    81, 12, 37, 118, 3, 4, 11, 6, 67, 55, 69, 28, 59, 18, 1, 129, 9, 29, 93, 127, 41, 84, 49, 85, 132,
    34, 7, 117, 99, 62, 112, 125, 17, 66, 24, 75, 5, 106, 88, 27, 68, 105, 8, 122, 51, 121, 2, 95, 72,
    60, 61, 74, 38, 119, 80, 77, 126, 64, 124, 107, 40, 0, 57, 97, 130, 131, 128, 116, 52, 87, 32, 102,
    92, 70, 36, 45, 104, 16, 76, 83, 78, 63, 22, 89, 56, 30, 90, 46, 10, 35, 20, 26, 108, 91, 94, 113,
    14, 115, 54, 109, 98, 71, 50, 44, 114, 53, 58, 120, 86, 110] (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w132 : W 132 3223 := witF' 131 3223
    [110, 2, 48, 78, 64, 42, 37, 32, 15, 10, 68, 6, 86, 14, 74, 36, 122, 94, 30, 4, 112, 12, 104, 40,
    106, 28, 130, 59, 43, 38, 84, 80, 87, 66, 22, 120, 18, 34, 118, 115, 31, 96, 24, 16, 3, 90, 5, 131,
    70, 52, 124, 109, 35, 0, 29, 56, 116, 129, 11, 72, 67, 8, 88, 102, 13, 54, 23, 27, 92, 95, 7, 119,
    126, 20, 128, 97, 1, 127, 108, 46, 9, 99, 25, 55, 76, 44, 69, 107, 58, 113, 91, 117, 98, 65, 57,
    60, 114, 50, 17, 51, 73, 26, 82, 81, 93, 62, 45, 71, 47, 111, 21, 125, 75, 103, 100, 123, 53, 61,
    19, 121, 41, 39, 83, 49, 63, 79, 89, 105, 77, 101, 33, 85]
    [53, 76, 1, 44, 19, 46, 11, 70, 61, 80, 9, 58, 21, 64, 13, 8, 43, 98, 36, 118, 73, 110, 34, 66, 42,
    82, 101, 67, 25, 54, 18, 40, 7, 130, 37, 52, 15, 6, 29, 121, 23, 120, 5, 28, 85, 106, 79, 108, 2,
    123, 97, 99, 49, 116, 65, 83, 55, 94, 88, 27, 95, 117, 105, 124, 4, 93, 33, 60, 10, 86, 48, 107,
    59, 100, 14, 112, 84, 128, 3, 125, 31, 103, 102, 122, 30, 131, 12, 32, 62, 126, 45, 90, 68, 104,
    17, 69, 41, 75, 92, 81, 114, 129, 63, 113, 22, 127, 24, 87, 78, 51, 0, 109, 20, 89, 96, 39, 56, 91,
    38, 71, 35, 119, 16, 115, 50, 111, 72, 77, 74, 57, 26, 47] (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w131 : W 131 3143 := witF' 130 3143
    [54, 122, 24, 30, 88, 106, 72, 100, 48, 9, 10, 108, 104, 68, 12, 90, 32, 102, 66, 116, 60, 42, 74,
    112, 20, 76, 113, 16, 65, 38, 8, 44, 50, 94, 82, 18, 80, 67, 84, 29, 22, 114, 62, 98, 119, 45, 105,
    110, 0, 64, 125, 25, 95, 61, 121, 86, 111, 5, 70, 120, 58, 128, 35, 43, 26, 41, 109, 124, 107, 15,
    71, 118, 6, 126, 46, 19, 75, 28, 81, 92, 4, 40, 123, 11, 34, 91, 101, 3, 56, 31, 39, 37, 52, 49,
    78, 17, 97, 63, 36, 47, 87, 130, 59, 96, 127, 23, 85, 1, 55, 13, 103, 77, 69, 79, 14, 33, 93, 7,
    129, 115, 2, 51, 99, 89, 117, 53, 21, 57, 83, 73, 27]
    [48, 107, 120, 87, 80, 57, 72, 117, 30, 9, 10, 83, 14, 109, 114, 69, 27, 95, 35, 75, 24, 126, 40,
    105, 2, 51, 64, 130, 77, 39, 3, 89, 16, 115, 84, 62, 98, 91, 29, 90, 81, 65, 21, 63, 31, 45, 74,
    99, 8, 93, 32, 121, 92, 125, 0, 108, 88, 127, 60, 102, 20, 53, 42, 97, 49, 28, 18, 37, 13, 112, 58,
    70, 6, 129, 22, 76, 25, 111, 94, 113, 36, 78, 34, 128, 38, 106, 55, 100, 4, 123, 15, 85, 79, 116,
    33, 52, 103, 96, 43, 122, 7, 86, 17, 110, 12, 46, 5, 68, 11, 66, 47, 56, 23, 26, 41, 119, 19, 124,
    71, 44, 59, 54, 1, 82, 67, 50, 73, 104, 61, 118, 101] (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w130 : W 130 3096 := witF' 129 3096
    [75, 78, 113, 124, 62, 86, 91, 42, 92, 60, 109, 80, 64, 72, 22, 102, 126, 68, 129, 114, 20, 46, 50,
    3, 94, 0, 125, 28, 103, 98, 63, 84, 4, 58, 18, 122, 93, 106, 112, 70, 123, 90, 52, 95, 36, 118, 79,
    30, 96, 87, 6, 34, 82, 24, 61, 116, 101, 37, 100, 54, 21, 49, 119, 74, 127, 108, 57, 32, 48, 41, 2,
    33, 105, 44, 14, 39, 83, 25, 117, 59, 10, 47, 38, 45, 8, 88, 65, 7, 67, 77, 99, 120, 12, 31, 110,
    51, 56, 1, 121, 9, 26, 69, 13, 55, 40, 5, 76, 19, 111, 85, 16, 23, 128, 73, 104, 11, 43, 71, 115,
    15, 89, 17, 81, 29, 97, 27, 107, 35, 66, 53]
    [25, 97, 70, 23, 32, 105, 50, 87, 84, 99, 80, 115, 92, 102, 74, 119, 110, 121, 34, 107, 20, 60, 14,
    111, 53, 77, 100, 125, 27, 123, 47, 93, 67, 71, 51, 127, 44, 57, 82, 75, 104, 69, 7, 116, 73, 83,
    21, 81, 68, 61, 22, 95, 42, 129, 59, 103, 96, 66, 33, 79, 9, 54, 4, 30, 12, 86, 128, 88, 17, 101,
    39, 117, 13, 113, 63, 0, 106, 89, 1, 46, 11, 122, 52, 76, 31, 109, 5, 49, 85, 120, 41, 6, 8, 36,
    24, 43, 48, 124, 29, 90, 58, 56, 15, 28, 114, 72, 37, 126, 65, 10, 94, 108, 38, 2, 19, 118, 55, 78,
    45, 62, 91, 98, 35, 40, 3, 26, 16, 64, 112, 18] (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w129 : W 129 3044 := witF' 128 3044
    [91, 70, 59, 68, 11, 95, 97, 58, 29, 26, 77, 56, 49, 106, 5, 104, 127, 101, 1, 118, 92, 112, 79, 80,
    13, 72, 47, 111, 115, 124, 57, 75, 19, 21, 63, 128, 117, 100, 119, 114, 66, 116, 85, 107, 67, 123,
    52, 83, 31, 17, 89, 43, 39, 121, 125, 108, 6, 122, 44, 3, 61, 94, 4, 87, 103, 82, 71, 78, 0, 69,
    46, 34, 73, 7, 42, 110, 32, 81, 53, 113, 37, 33, 28, 93, 96, 76, 84, 109, 50, 15, 38, 51, 18, 27,
    24, 45, 20, 126, 62, 25, 16, 102, 36, 23, 60, 86, 30, 65, 10, 9, 22, 74, 12, 88, 40, 99, 48, 98, 2,
    55, 14, 41, 90, 120, 8, 105, 54, 35, 64]
    [68, 18, 118, 59, 62, 14, 56, 73, 124, 109, 108, 4, 112, 24, 120, 89, 100, 49, 92, 32, 96, 33, 110,
    103, 94, 99, 9, 93, 82, 8, 106, 48, 76, 81, 71, 127, 102, 80, 90, 52, 114, 121, 74, 51, 58, 95, 70,
    26, 116, 12, 88, 91, 46, 78, 126, 119, 11, 30, 7, 2, 104, 60, 98, 34, 128, 107, 40, 44, 3, 69, 1,
    66, 25, 72, 111, 31, 85, 10, 67, 22, 23, 77, 65, 47, 86, 42, 105, 63, 113, 50, 122, 0, 20, 83, 61,
    5, 84, 6, 117, 115, 37, 17, 101, 64, 15, 125, 13, 43, 55, 87, 75, 27, 21, 79, 39, 28, 41, 36, 19,
    38, 123, 53, 57, 45, 29, 54, 97, 16, 35] (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w128 : W 128 3022 := witF' 127 3022
    [39, 125, 41, 81, 83, 67, 61, 71, 45, 111, 73, 115, 15, 59, 126, 53, 31, 66, 37, 121, 109, 101, 110,
    19, 89, 107, 91, 87, 3, 43, 13, 95, 5, 49, 80, 117, 21, 77, 75, 56, 104, 99, 51, 29, 23, 78, 118,
    38, 17, 119, 86, 40, 68, 85, 69, 14, 44, 10, 114, 97, 120, 103, 65, 105, 70, 28, 88, 18, 47, 35,
    33, 113, 63, 36, 112, 50, 27, 96, 58, 24, 122, 123, 11, 55, 25, 127, 108, 4, 57, 93, 34, 6, 46, 16,
    124, 76, 7, 0, 54, 32, 106, 74, 9, 12, 102, 30, 94, 72, 1, 90, 116, 8, 64, 79, 92, 60, 84, 22, 82,
    20, 52, 42, 62, 2, 100, 26, 98, 48]
    [97, 108, 123, 28, 87, 32, 91, 96, 111, 102, 57, 82, 103, 30, 55, 12, 93, 48, 67, 23, 119, 36, 117,
    44, 79, 84, 125, 76, 65, 43, 105, 16, 99, 70, 90, 69, 73, 18, 47, 0, 51, 2, 121, 29, 56, 8, 92, 68,
    127, 33, 75, 42, 120, 15, 98, 83, 39, 88, 78, 13, 115, 6, 122, 72, 112, 62, 17, 5, 52, 54, 64, 7,
    107, 10, 101, 38, 95, 37, 45, 113, 34, 3, 118, 4, 116, 53, 50, 27, 66, 24, 109, 26, 114, 89, 106,
    31, 77, 59, 126, 41, 124, 21, 104, 61, 40, 63, 100, 25, 86, 20, 22, 9, 74, 71, 58, 11, 110, 35, 46,
    49, 60, 19, 80, 81, 94, 1, 14, 85] (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w127 : W 127 2961 := witF' 126 2961
    [25, 73, 9, 77, 79, 103, 1, 115, 23, 123, 67, 16, 49, 107, 65, 119, 112, 52, 59, 93, 111, 33, 76,
    24, 96, 81, 46, 117, 47, 87, 126, 109, 63, 113, 85, 8, 83, 89, 51, 71, 116, 74, 29, 91, 45, 105,
    68, 2, 114, 101, 21, 75, 35, 121, 39, 55, 78, 95, 17, 31, 57, 108, 3, 4, 94, 97, 120, 61, 98, 10,
    106, 86, 72, 18, 118, 99, 82, 48, 60, 32, 69, 104, 13, 41, 19, 12, 30, 125, 122, 92, 42, 64, 11,
    53, 102, 124, 7, 6, 15, 34, 54, 22, 110, 0, 14, 28, 5, 26, 37, 36, 27, 88, 43, 20, 84, 44, 70, 62,
    66, 38, 40, 90, 100, 80, 56, 58, 50]
    [103, 6, 47, 62, 63, 106, 97, 96, 35, 2, 69, 92, 85, 82, 104, 98, 11, 58, 73, 84, 113, 50, 101, 8,
    23, 0, 107, 110, 105, 42, 86, 59, 79, 21, 99, 52, 109, 108, 119, 54, 120, 83, 90, 112, 115, 44, 26,
    28, 77, 12, 126, 38, 17, 93, 100, 55, 124, 60, 125, 18, 78, 67, 117, 32, 91, 14, 118, 10, 46, 80,
    116, 39, 72, 1, 41, 51, 22, 3, 56, 4, 123, 25, 76, 36, 114, 34, 71, 29, 111, 37, 121, 43, 89, 19,
    64, 57, 24, 65, 68, 75, 122, 49, 94, 5, 81, 45, 70, 13, 61, 31, 102, 20, 16, 33, 48, 7, 40, 27, 74,
    15, 66, 53, 88, 9, 95, 87, 30] (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w126 : W 126 2919 := witF' 125 2919
    [87, 86, 97, 78, 59, 8, 99, 88, 65, 38, 109, 2, 113, 48, 115, 108, 36, 98, 101, 23, 103, 42, 119,
    29, 53, 72, 102, 62, 84, 30, 123, 0, 121, 40, 75, 9, 33, 41, 57, 68, 77, 32, 89, 120, 94, 60, 71,
    3, 93, 54, 95, 31, 100, 20, 107, 7, 92, 63, 91, 61, 105, 96, 104, 1, 117, 69, 122, 34, 90, 27, 56,
    14, 47, 110, 79, 22, 82, 5, 111, 67, 50, 13, 116, 80, 70, 18, 44, 35, 114, 6, 125, 43, 28, 10, 76,
    21, 4, 39, 58, 37, 26, 73, 74, 17, 112, 55, 83, 15, 106, 11, 66, 85, 118, 45, 124, 16, 24, 49, 12,
    81, 64, 25, 52, 19, 46, 51]
    [31, 63, 11, 47, 96, 77, 89, 55, 5, 35, 93, 109, 118, 81, 71, 107, 115, 103, 85, 123, 53, 95, 75,
    19, 116, 121, 100, 69, 92, 23, 29, 51, 41, 36, 67, 87, 16, 99, 9, 97, 33, 37, 21, 91, 86, 113, 124,
    72, 13, 117, 80, 125, 122, 24, 49, 105, 70, 38, 98, 4, 45, 59, 27, 57, 120, 8, 110, 79, 39, 65, 84,
    46, 25, 101, 102, 34, 94, 40, 3, 74, 83, 119, 76, 106, 28, 111, 1, 0, 7, 42, 68, 58, 56, 48, 44,
    50, 61, 2, 17, 6, 52, 18, 26, 20, 62, 60, 108, 54, 15, 10, 73, 78, 104, 12, 88, 14, 82, 64, 112,
    22, 43, 32, 66, 30, 114, 90] (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w125 : W 125 2878 := witF' 124 2878
    [30, 87, 10, 85, 66, 103, 70, 59, 88, 89, 114, 79, 7, 105, 4, 115, 108, 119, 58, 96, 78, 37, 63,
    117, 60, 123, 13, 93, 28, 111, 6, 99, 8, 97, 39, 32, 3, 113, 47, 95, 26, 107, 80, 121, 20, 24, 91,
    75, 0, 90, 33, 67, 29, 65, 102, 76, 64, 68, 11, 19, 15, 112, 98, 100, 36, 57, 55, 109, 38, 74, 49,
    110, 62, 35, 16, 53, 18, 84, 25, 120, 14, 56, 21, 101, 42, 83, 31, 46, 81, 94, 77, 106, 34, 104, 5,
    22, 2, 124, 43, 118, 17, 48, 71, 40, 45, 12, 61, 72, 73, 82, 52, 122, 41, 54, 9, 44, 69, 86, 1, 92,
    51, 50, 27, 116, 23]
    [48, 118, 96, 36, 14, 94, 30, 12, 32, 114, 2, 58, 105, 26, 80, 60, 74, 100, 76, 59, 44, 82, 95, 124,
    45, 78, 40, 122, 28, 52, 0, 86, 35, 50, 92, 73, 64, 21, 68, 34, 103, 112, 84, 98, 115, 104, 87, 38,
    101, 70, 121, 120, 110, 75, 113, 66, 81, 65, 18, 7, 24, 106, 72, 22, 56, 53, 4, 51, 57, 116, 6,
    102, 107, 108, 69, 47, 55, 90, 20, 11, 42, 88, 109, 85, 77, 3, 117, 1, 8, 9, 49, 46, 119, 27, 89,
    39, 19, 33, 62, 31, 63, 83, 54, 5, 93, 13, 91, 41, 16, 67, 71, 29, 61, 37, 10, 15, 123, 23, 99, 17,
    79, 43, 111, 25, 97] (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w124 : W 124 2816 := witF' 123 2816
    [1, 74, 29, 112, 55, 102, 75, 40, 31, 22, 15, 120, 37, 122, 5, 66, 81, 106, 14, 32, 61, 36, 33, 48,
    19, 99, 71, 72, 39, 60, 21, 87, 41, 114, 70, 111, 8, 12, 23, 90, 93, 103, 27, 78, 17, 43, 42, 96,
    2, 69, 7, 100, 63, 97, 73, 110, 79, 83, 25, 76, 3, 113, 20, 94, 9, 54, 35, 64, 59, 56, 62, 105, 0,
    116, 57, 85, 86, 119, 104, 98, 84, 121, 10, 91, 24, 82, 58, 49, 11, 117, 18, 51, 88, 13, 26, 52,
    92, 109, 30, 118, 80, 108, 44, 107, 16, 53, 4, 101, 50, 89, 38, 115, 34, 45, 6, 67, 46, 77, 28,
    123, 68, 95, 47, 65]
    [72, 0, 48, 60, 106, 14, 114, 50, 36, 64, 82, 88, 37, 93, 18, 10, 104, 44, 90, 24, 62, 30, 9, 38,
    84, 58, 94, 42, 118, 2, 98, 8, 19, 22, 112, 66, 21, 12, 110, 28, 7, 32, 46, 45, 102, 113, 116, 122,
    23, 87, 108, 91, 95, 105, 65, 4, 69, 74, 86, 68, 29, 20, 70, 52, 67, 123, 15, 115, 120, 49, 34, 26,
    27, 54, 1, 6, 59, 117, 43, 56, 100, 16, 85, 57, 80, 75, 76, 31, 92, 109, 39, 83, 96, 40, 63, 121,
    47, 53, 79, 25, 51, 107, 5, 41, 78, 71, 17, 103, 101, 97, 55, 35, 3, 61, 33, 111, 73, 89, 99, 77,
    11, 81, 13, 119] (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w122 : W 122 2749 := witF' 121 2749
    [39, 64, 51, 12, 107, 24, 33, 34, 43, 22, 113, 44, 111, 90, 41, 48, 104, 42, 75, 46, 31, 20, 29, 0,
    103, 47, 27, 36, 119, 74, 63, 83, 61, 60, 71, 5, 106, 53, 49, 67, 84, 7, 81, 68, 55, 40, 96, 54,
    45, 28, 15, 3, 102, 32, 93, 18, 25, 26, 89, 9, 62, 37, 97, 14, 118, 10, 100, 52, 121, 2, 105, 21,
    85, 91, 115, 38, 30, 23, 117, 69, 80, 77, 108, 35, 70, 4, 110, 8, 76, 17, 116, 99, 94, 109, 66, 6,
    50, 95, 58, 59, 120, 65, 112, 19, 79, 16, 114, 57, 86, 1, 56, 11, 98, 72, 88, 13, 92, 73, 78, 101,
    82, 87]
    [23, 109, 69, 51, 85, 35, 95, 41, 87, 59, 65, 111, 3, 115, 63, 50, 105, 89, 55, 103, 21, 71, 9, 77,
    5, 56, 57, 26, 49, 22, 76, 20, 53, 6, 7, 83, 27, 61, 75, 0, 45, 14, 17, 8, 11, 48, 19, 25, 15, 38,
    96, 2, 67, 37, 47, 44, 110, 107, 98, 99, 33, 32, 60, 30, 1, 101, 94, 39, 43, 79, 84, 34, 113, 117,
    29, 18, 88, 81, 118, 104, 80, 42, 120, 31, 40, 72, 108, 121, 114, 58, 13, 73, 116, 54, 92, 97, 46,
    62, 112, 91, 66, 119, 52, 24, 16, 70, 36, 4, 82, 93, 86, 12, 102, 10, 106, 74, 90, 78, 64, 28, 100,
    68] (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w121 : W 121 2684 := witF' 120 2684
    [73, 43, 75, 109, 32, 59, 53, 107, 87, 103, 15, 117, 1, 79, 33, 83, 39, 31, 71, 113, 21, 97, 88, 61,
    37, 89, 99, 20, 102, 63, 65, 6, 45, 119, 86, 51, 41, 101, 27, 111, 13, 55, 84, 17, 9, 23, 94, 4,
    82, 70, 47, 115, 96, 16, 93, 10, 5, 105, 110, 14, 92, 91, 19, 95, 98, 76, 67, 77, 49, 66, 36, 34,
    26, 28, 56, 72, 106, 64, 120, 52, 35, 81, 11, 22, 118, 12, 57, 24, 100, 40, 69, 30, 3, 85, 7, 44,
    104, 0, 58, 74, 42, 8, 54, 18, 29, 38, 116, 62, 108, 60, 25, 90, 78, 68, 114, 46, 112, 2, 80, 50,
    48]
    [97, 12, 117, 92, 47, 56, 31, 94, 101, 44, 55, 82, 85, 40, 59, 10, 53, 43, 103, 62, 27, 20, 83, 45,
    87, 110, 72, 38, 73, 104, 91, 17, 4, 14, 71, 80, 70, 24, 105, 16, 89, 36, 100, 1, 95, 32, 115, 50,
    120, 68, 119, 35, 79, 6, 102, 41, 74, 86, 98, 5, 109, 23, 107, 29, 77, 30, 69, 66, 113, 90, 49, 18,
    75, 0, 99, 2, 65, 67, 112, 13, 118, 81, 48, 15, 42, 93, 34, 8, 22, 25, 111, 61, 60, 54, 46, 63, 52,
    21, 64, 26, 88, 37, 28, 9, 96, 57, 76, 7, 108, 3, 58, 39, 116, 19, 114, 51, 106, 11, 84, 33, 78] (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w120 : W 120 2640 := witF' 119 2640
    [78, 92, 38, 102, 12, 80, 2, 68, 65, 16, 46, 98, 28, 54, 8, 18, 66, 118, 82, 56, 74, 41, 89, 20,
    117, 60, 110, 108, 6, 100, 88, 104, 113, 72, 101, 5, 59, 94, 83, 50, 0, 86, 63, 79, 40, 84, 36,
    114, 35, 116, 44, 17, 32, 25, 62, 9, 115, 27, 119, 57, 10, 48, 85, 3, 13, 64, 24, 112, 69, 23, 97,
    90, 109, 93, 58, 70, 95, 91, 61, 96, 14, 11, 34, 42, 45, 77, 105, 15, 29, 106, 26, 47, 39, 1, 4,
    49, 22, 107, 73, 53, 21, 75, 71, 37, 99, 7, 103, 51, 52, 55, 81, 19, 30, 33, 43, 67, 111, 31, 76,
    87]
    [40, 93, 6, 63, 94, 35, 28, 105, 14, 55, 60, 81, 4, 64, 80, 87, 9, 51, 15, 111, 23, 100, 96, 69, 66,
    53, 90, 57, 12, 88, 112, 117, 52, 113, 82, 48, 46, 103, 2, 92, 44, 21, 83, 114, 50, 84, 10, 91, 61,
    95, 39, 107, 108, 99, 13, 109, 19, 59, 74, 36, 25, 78, 54, 42, 65, 8, 16, 115, 7, 68, 75, 102, 33,
    98, 20, 101, 118, 85, 0, 43, 5, 110, 18, 38, 45, 62, 41, 119, 30, 22, 71, 77, 1, 73, 37, 76, 79,
    70, 11, 104, 29, 34, 3, 106, 31, 86, 89, 97, 27, 72, 26, 116, 67, 32, 47, 56, 49, 24, 17, 58] (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w119 : W 119 2597 := witF' 118 2597
    [58, 8, 64, 18, 48, 56, 62, 80, 70, 65, 60, 32, 34, 104, 3, 90, 84, 50, 100, 10, 78, 98, 23, 26, 88,
    74, 30, 28, 68, 35, 110, 87, 108, 71, 82, 20, 45, 2, 112, 107, 46, 89, 29, 92, 44, 6, 17, 105, 52,
    75, 118, 40, 86, 47, 94, 117, 77, 22, 116, 103, 1, 42, 85, 113, 96, 73, 27, 67, 9, 41, 43, 14, 95,
    54, 5, 4, 83, 115, 76, 79, 61, 0, 66, 109, 63, 16, 106, 55, 36, 101, 59, 93, 33, 24, 114, 69, 15,
    37, 72, 81, 102, 38, 51, 19, 11, 21, 31, 111, 7, 91, 39, 53, 49, 97, 57, 99, 25, 12, 13]
    [81, 60, 37, 14, 75, 74, 45, 108, 1, 68, 19, 104, 117, 118, 71, 96, 85, 46, 3, 103, 35, 105, 57, 22,
    93, 116, 23, 66, 27, 42, 26, 106, 11, 92, 12, 29, 88, 97, 101, 110, 51, 69, 61, 70, 44, 36, 40, 53,
    4, 112, 17, 102, 48, 111, 73, 87, 5, 114, 0, 90, 10, 80, 6, 84, 2, 9, 82, 67, 28, 95, 8, 33, 98,
    65, 25, 49, 78, 56, 20, 79, 7, 99, 34, 76, 16, 62, 52, 31, 24, 41, 15, 109, 43, 91, 54, 72, 64,
    113, 21, 115, 18, 89, 100, 59, 13, 47, 86, 39, 32, 83, 30, 107, 38, 63, 94, 77, 58, 55, 50] (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w118 : W 118 2560 := witF' 117 2560
    [71, 6, 37, 20, 83, 10, 85, 80, 115, 4, 99, 58, 95, 54, 53, 92, 21, 62, 97, 112, 105, 0, 33, 35,
    103, 34, 61, 29, 81, 40, 109, 90, 117, 36, 87, 31, 107, 49, 93, 15, 70, 44, 65, 16, 66, 27, 111,
    26, 113, 7, 78, 13, 116, 12, 30, 2, 52, 9, 57, 23, 76, 50, 96, 5, 104, 11, 64, 73, 72, 42, 69, 22,
    89, 47, 55, 3, 91, 51, 98, 77, 28, 63, 100, 68, 82, 79, 108, 19, 14, 1, 60, 17, 46, 101, 24, 8, 94,
    41, 48, 75, 88, 32, 18, 38, 102, 43, 74, 59, 56, 86, 114, 45, 110, 25, 106, 67, 84, 39]
    [21, 89, 55, 75, 9, 63, 1, 49, 95, 57, 5, 65, 53, 51, 88, 39, 43, 91, 102, 87, 3, 16, 71, 59, 94,
    113, 47, 45, 80, 27, 54, 35, 101, 22, 25, 23, 33, 2, 103, 117, 29, 97, 69, 105, 41, 111, 92, 73,
    98, 37, 61, 77, 56, 14, 13, 74, 108, 58, 11, 107, 90, 26, 17, 81, 66, 42, 44, 115, 83, 70, 40, 0,
    68, 67, 106, 99, 60, 79, 50, 85, 7, 28, 84, 4, 116, 6, 109, 34, 100, 72, 31, 76, 15, 38, 96, 12,
    62, 18, 78, 10, 82, 93, 104, 24, 64, 20, 114, 36, 86, 30, 112, 46, 19, 48, 110, 8, 52, 32] (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w117 : W 117 2512 := witF' 116 2512
    [62, 78, 52, 34, 12, 90, 36, 84, 10, 68, 24, 96, 49, 66, 105, 94, 18, 64, 101, 37, 70, 58, 6, 104,
    8, 74, 60, 9, 83, 108, 98, 86, 69, 82, 113, 102, 91, 100, 31, 73, 38, 88, 97, 92, 32, 93, 72, 110,
    2, 114, 111, 106, 3, 63, 22, 48, 28, 29, 65, 40, 26, 51, 80, 103, 71, 116, 20, 53, 109, 45, 77,
    112, 30, 35, 16, 21, 89, 76, 42, 67, 75, 15, 0, 13, 50, 61, 107, 33, 4, 95, 115, 44, 56, 46, 55,
    19, 81, 1, 57, 11, 47, 7, 41, 17, 25, 39, 54, 23, 14, 5, 99, 87, 43, 85, 59, 79, 27]
    [82, 97, 48, 52, 88, 109, 22, 101, 24, 27, 8, 99, 4, 83, 108, 81, 74, 103, 16, 95, 66, 75, 54, 107,
    10, 104, 60, 116, 56, 57, 72, 38, 44, 87, 3, 73, 6, 19, 40, 105, 59, 102, 78, 112, 91, 69, 93, 100,
    55, 12, 84, 61, 2, 67, 106, 94, 92, 98, 21, 114, 26, 85, 0, 53, 17, 58, 13, 79, 9, 32, 20, 64, 46,
    39, 25, 80, 77, 70, 1, 115, 62, 96, 33, 28, 7, 113, 31, 111, 41, 76, 5, 36, 43, 45, 15, 89, 11, 42,
    30, 110, 37, 18, 35, 63, 23, 14, 51, 86, 29, 68, 47, 50, 71, 34, 49, 90, 65] (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w116 : W 116 2474 := witF' 115 2474
    [83, 73, 29, 47, 61, 36, 23, 25, 45, 53, 75, 13, 19, 111, 59, 70, 37, 49, 55, 31, 17, 16, 57, 67, 7,
    85, 3, 77, 33, 93, 88, 80, 41, 50, 87, 51, 97, 10, 15, 101, 1, 0, 74, 46, 21, 115, 106, 35, 72, 39,
    91, 18, 40, 107, 76, 94, 27, 65, 9, 12, 11, 38, 71, 6, 69, 44, 5, 105, 82, 56, 54, 109, 102, 79,
    90, 95, 114, 2, 108, 63, 48, 100, 104, 42, 58, 4, 34, 113, 26, 52, 43, 99, 62, 103, 20, 64, 60, 8,
    112, 78, 98, 22, 68, 14, 92, 24, 110, 30, 66, 89, 86, 81, 96, 28, 84, 32]
    [41, 40, 77, 26, 85, 66, 63, 24, 97, 58, 37, 60, 59, 11, 103, 38, 21, 20, 51, 12, 94, 44, 101, 6,
    105, 7, 88, 56, 113, 2, 107, 19, 115, 28, 86, 47, 5, 16, 61, 49, 52, 32, 83, 90, 65, 8, 43, 3, 80,
    17, 33, 35, 89, 9, 70, 18, 69, 22, 84, 14, 96, 4, 92, 79, 95, 57, 108, 23, 102, 64, 15, 62, 48, 1,
    42, 10, 54, 27, 99, 73, 31, 111, 68, 0, 114, 25, 110, 34, 30, 109, 74, 50, 104, 29, 55, 75, 112,
    36, 100, 91, 81, 39, 72, 93, 82, 67, 46, 53, 78, 71, 106, 13, 98, 87, 76, 45] (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w115 : W 115 2415 := witF' 114 2415
    [83, 64, 28, 24, 105, 4, 75, 40, 101, 90, 57, 70, 71, 78, 113, 31, 39, 86, 68, 36, 107, 45, 109, 94,
    65, 2, 81, 42, 72, 84, 37, 22, 98, 7, 76, 110, 80, 43, 100, 54, 69, 74, 99, 48, 97, 13, 49, 104,
    106, 32, 88, 8, 77, 6, 91, 18, 27, 44, 111, 61, 59, 17, 89, 20, 114, 73, 103, 23, 92, 15, 29, 3,
    50, 14, 66, 1, 79, 85, 34, 63, 96, 26, 12, 0, 112, 5, 108, 67, 38, 25, 62, 11, 95, 9, 87, 30, 10,
    55, 93, 19, 56, 47, 58, 53, 82, 21, 16, 51, 46, 41, 60, 33, 52, 35, 102]
    [83, 75, 25, 71, 5, 85, 53, 33, 51, 93, 96, 91, 82, 45, 73, 69, 106, 61, 55, 99, 63, 105, 31, 67, 3,
    89, 81, 56, 2, 70, 95, 15, 49, 111, 78, 113, 19, 30, 88, 16, 7, 109, 27, 37, 57, 21, 108, 101, 43,
    46, 72, 107, 112, 103, 39, 97, 100, 10, 102, 60, 110, 59, 90, 79, 1, 24, 74, 87, 18, 40, 11, 12,
    28, 65, 41, 6, 34, 52, 13, 76, 36, 26, 104, 0, 29, 77, 17, 94, 50, 62, 9, 54, 68, 98, 23, 92, 80,
    44, 32, 42, 38, 8, 114, 66, 47, 4, 48, 20, 86, 22, 35, 58, 84, 14, 64] (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w114 : W 114 2405 := witF' 113 2405
    [57, 16, 61, 18, 41, 62, 111, 58, 83, 96, 101, 68, 75, 52, 76, 8, 93, 46, 73, 6, 95, 84, 25, 0, 55,
    88, 103, 98, 97, 66, 109, 10, 35, 17, 106, 43, 69, 34, 64, 28, 104, 45, 53, 32, 90, 2, 89, 87, 50,
    36, 92, 74, 113, 9, 65, 1, 54, 44, 86, 13, 99, 4, 107, 79, 42, 49, 91, 7, 110, 14, 71, 67, 38, 40,
    30, 85, 12, 21, 78, 24, 70, 20, 56, 47, 105, 22, 31, 37, 51, 15, 81, 59, 94, 11, 102, 27, 82, 77,
    26, 23, 48, 63, 112, 3, 72, 19, 108, 29, 100, 39, 60, 5, 80, 33]
    [23, 55, 45, 103, 61, 111, 19, 67, 15, 53, 31, 93, 76, 59, 69, 89, 1, 33, 3, 105, 81, 77, 85, 99,
    79, 22, 98, 95, 39, 107, 74, 86, 43, 113, 37, 32, 49, 87, 72, 109, 73, 4, 64, 35, 57, 41, 17, 83,
    100, 65, 48, 88, 13, 42, 56, 24, 82, 0, 7, 91, 110, 2, 5, 101, 38, 54, 29, 71, 11, 36, 80, 70, 104,
    18, 51, 12, 14, 97, 78, 63, 112, 90, 96, 8, 21, 75, 58, 47, 25, 46, 44, 66, 50, 16, 92, 20, 9, 28,
    27, 60, 108, 10, 94, 26, 40, 84, 34, 62, 106, 30, 68, 6, 102, 52] (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w112 : W 112 2333 := witF' 111 2333
    [108, 25, 50, 27, 20, 35, 60, 97, 88, 29, 80, 75, 84, 77, 54, 67, 34, 41, 100, 1, 65, 47, 56, 0,
    105, 43, 95, 17, 82, 3, 42, 19, 86, 16, 104, 11, 92, 28, 26, 81, 101, 59, 62, 14, 55, 85, 96, 91,
    111, 9, 94, 76, 53, 8, 90, 66, 106, 68, 110, 22, 64, 45, 44, 72, 71, 37, 46, 13, 74, 2, 21, 15,
    109, 30, 93, 102, 98, 57, 79, 7, 39, 58, 33, 52, 99, 48, 51, 4, 87, 12, 103, 36, 61, 10, 63, 31,
    107, 40, 83, 38, 89, 18, 69, 24, 73, 70, 49, 6, 5, 78, 23, 32]
    [23, 19, 69, 29, 87, 108, 107, 79, 53, 49, 93, 35, 89, 67, 43, 71, 33, 27, 101, 31, 4, 70, 59, 110,
    103, 1, 38, 3, 37, 9, 73, 95, 111, 82, 16, 5, 91, 65, 99, 80, 97, 17, 30, 25, 62, 61, 66, 21, 85,
    106, 2, 86, 83, 52, 14, 44, 22, 77, 81, 41, 6, 92, 42, 94, 60, 20, 55, 15, 57, 102, 105, 64, 63,
    104, 68, 11, 51, 13, 109, 78, 10, 39, 28, 98, 12, 45, 32, 88, 8, 100, 54, 47, 36, 74, 50, 26, 46,
    7, 76, 84, 18, 40, 75, 90, 34, 24, 56, 96, 0, 72, 58, 48] (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w110 : W 110 2246 := witF' 109 2246
    [58, 65, 76, 21, 62, 43, 40, 41, 74, 28, 106, 1, 52, 23, 86, 37, 56, 49, 98, 3, 82, 25, 8, 79, 63,
    59, 92, 67, 68, 101, 85, 20, 83, 19, 94, 61, 97, 7, 96, 91, 51, 44, 66, 11, 104, 90, 93, 33, 77, 4,
    78, 14, 102, 35, 100, 17, 84, 32, 108, 42, 89, 18, 109, 48, 34, 9, 87, 46, 50, 12, 55, 36, 88, 10,
    72, 13, 73, 31, 57, 70, 75, 38, 81, 15, 103, 5, 71, 80, 99, 0, 95, 16, 39, 60, 27, 29, 107, 64, 2,
    54, 45, 26, 47, 6, 105, 24, 69, 30, 53, 22]
    [89, 11, 98, 19, 49, 85, 103, 37, 22, 65, 73, 43, 69, 75, 51, 83, 91, 55, 61, 33, 31, 3, 109, 13,
    105, 21, 101, 94, 9, 95, 107, 77, 57, 47, 64, 53, 71, 15, 81, 92, 6, 7, 59, 5, 41, 100, 67, 102,
    63, 17, 68, 40, 12, 108, 99, 70, 16, 78, 0, 25, 93, 35, 4, 24, 97, 1, 42, 27, 28, 106, 79, 86, 74,
    76, 8, 80, 2, 48, 50, 23, 87, 82, 20, 32, 56, 30, 14, 66, 72, 60, 45, 39, 26, 46, 34, 90, 38, 36,
    18, 88, 54, 29, 52, 84, 44, 104, 10, 96, 58, 62] (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w108 : W 108 2174 := witF' 107 2174
    [24, 73, 40, 87, 62, 49, 48, 85, 52, 23, 6, 37, 22, 31, 2, 81, 20, 67, 18, 65, 35, 27, 8, 19, 10,
    76, 28, 77, 25, 38, 30, 89, 16, 101, 14, 94, 56, 104, 1, 107, 44, 103, 55, 97, 32, 39, 0, 102, 58,
    82, 7, 71, 12, 26, 46, 64, 4, 105, 47, 57, 93, 106, 60, 78, 34, 98, 61, 74, 41, 80, 42, 54, 43, 17,
    53, 83, 33, 90, 13, 69, 21, 70, 3, 99, 68, 88, 63, 95, 15, 66, 51, 72, 11, 59, 75, 50, 91, 96, 5,
    86, 45, 36, 79, 100, 29, 92, 9, 84]
    [46, 38, 14, 82, 56, 98, 10, 50, 22, 106, 24, 92, 52, 78, 34, 88, 32, 73, 18, 23, 16, 80, 12, 9, 0,
    28, 53, 21, 26, 104, 30, 13, 44, 76, 64, 20, 101, 11, 29, 45, 2, 68, 70, 72, 40, 100, 54, 58, 6, 5,
    95, 90, 8, 74, 71, 42, 36, 59, 48, 93, 62, 66, 4, 86, 55, 19, 89, 17, 84, 79, 81, 51, 91, 1, 67,
    94, 25, 27, 63, 102, 69, 15, 49, 75, 107, 7, 99, 3, 85, 31, 77, 96, 105, 60, 35, 87, 97, 43, 65,
    83, 103, 33, 47, 41, 37, 57, 61, 39] (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w107 : W 107 2118 := witF' 106 2118
    [77, 82, 7, 26, 23, 40, 67, 32, 87, 106, 37, 86, 25, 96, 3, 90, 27, 98, 62, 97, 43, 73, 29, 52, 11,
    80, 1, 91, 61, 59, 13, 81, 0, 46, 79, 84, 17, 102, 76, 94, 2, 34, 5, 103, 15, 10, 56, 104, 54, 60,
    28, 100, 74, 101, 39, 69, 9, 83, 41, 92, 30, 99, 50, 65, 55, 64, 19, 78, 42, 31, 12, 53, 6, 105,
    22, 48, 38, 4, 44, 75, 18, 51, 66, 47, 14, 45, 20, 21, 8, 89, 24, 93, 16, 95, 70, 35, 72, 57, 33,
    85, 58, 71, 68, 63, 36, 49, 88]
    [32, 26, 40, 14, 77, 42, 72, 2, 88, 56, 45, 24, 70, 30, 84, 44, 92, 36, 80, 66, 86, 87, 74, 4, 90,
    12, 3, 16, 50, 22, 60, 69, 7, 98, 41, 95, 104, 10, 76, 54, 5, 58, 68, 20, 78, 85, 33, 83, 75, 105,
    62, 81, 23, 71, 48, 64, 46, 97, 100, 29, 49, 28, 18, 103, 65, 63, 82, 6, 102, 55, 94, 101, 96, 21,
    52, 79, 38, 0, 67, 34, 25, 31, 1, 57, 35, 99, 11, 8, 106, 89, 15, 27, 59, 91, 39, 93, 13, 19, 17,
    61, 51, 53, 37, 43, 47, 73, 9] (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w105 : W 105 2064 := witF' 104 2064
    [84, 78, 104, 72, 44, 4, 92, 103, 69, 6, 96, 10, 66, 30, 74, 56, 94, 68, 42, 46, 40, 38, 102, 19, 3,
    20, 13, 52, 80, 22, 88, 79, 98, 0, 34, 83, 76, 2, 49, 12, 90, 16, 82, 91, 64, 97, 58, 89, 75, 101,
    86, 61, 100, 99, 36, 60, 48, 50, 70, 18, 71, 29, 9, 24, 62, 8, 1, 63, 41, 43, 59, 65, 95, 87, 25,
    14, 5, 54, 37, 47, 27, 23, 31, 32, 67, 51, 21, 26, 53, 28, 7, 93, 45, 73, 17, 55, 15, 85, 39, 35,
    77, 57, 11, 81, 33]
    [33, 66, 37, 24, 5, 76, 9, 90, 65, 62, 11, 102, 39, 26, 75, 96, 41, 94, 59, 23, 25, 86, 29, 81, 63,
    74, 87, 80, 89, 61, 13, 82, 83, 104, 34, 99, 54, 78, 21, 98, 20, 68, 18, 69, 4, 92, 19, 79, 56, 38,
    57, 85, 27, 88, 77, 95, 15, 101, 46, 70, 55, 51, 64, 67, 44, 71, 12, 84, 17, 8, 58, 60, 3, 93, 14,
    48, 36, 100, 1, 31, 28, 103, 42, 35, 0, 97, 50, 73, 30, 47, 40, 43, 6, 91, 16, 72, 10, 45, 32, 53,
    52, 49, 22, 7, 2] (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w103 : W 103 1975 := witF' 102 1975
    [68, 57, 72, 43, 30, 9, 98, 73, 86, 37, 90, 14, 56, 71, 84, 5, 46, 75, 80, 11, 96, 85, 78, 21, 95,
    83, 79, 3, 100, 32, 22, 69, 76, 25, 67, 4, 41, 34, 42, 7, 88, 61, 101, 39, 99, 1, 102, 2, 92, 17,
    36, 31, 59, 63, 35, 23, 65, 0, 87, 40, 48, 70, 89, 91, 52, 16, 49, 51, 94, 6, 29, 19, 77, 28, 47,
    50, 54, 8, 55, 58, 82, 60, 81, 62, 93, 26, 53, 24, 64, 38, 66, 20, 97, 12, 13, 74, 33, 44, 27, 18,
    45, 10, 15]
    [57, 45, 47, 27, 35, 15, 69, 39, 77, 5, 101, 19, 93, 94, 11, 102, 65, 49, 99, 71, 91, 23, 30, 55,
    87, 33, 85, 98, 73, 70, 4, 51, 29, 96, 37, 54, 50, 9, 89, 43, 59, 36, 38, 3, 97, 100, 16, 74, 60,
    66, 75, 67, 64, 86, 76, 78, 12, 1, 79, 52, 81, 41, 83, 53, 88, 56, 90, 34, 0, 31, 61, 13, 2, 7, 95,
    17, 32, 72, 22, 26, 18, 82, 80, 25, 14, 21, 8, 58, 40, 62, 10, 63, 48, 84, 68, 24, 20, 92, 6, 44,
    28, 42, 46] (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w102 : W 102 1935 := witF' 101 1935
    [30, 29, 98, 31, 54, 15, 100, 35, 42, 43, 90, 19, 64, 21, 65, 1, 62, 76, 50, 81, 36, 13, 48, 22, 45,
    41, 6, 9, 71, 32, 87, 0, 46, 55, 72, 38, 84, 73, 78, 83, 82, 24, 17, 39, 92, 11, 70, 69, 75, 5, 94,
    57, 79, 16, 20, 53, 86, 12, 60, 7, 63, 33, 67, 25, 56, 52, 66, 34, 93, 14, 97, 80, 59, 51, 91, 44,
    96, 10, 61, 8, 27, 49, 88, 3, 95, 74, 89, 4, 85, 26, 99, 68, 101, 2, 47, 58, 77, 40, 23, 18, 37,
    28]
    [31, 15, 93, 83, 87, 49, 26, 59, 79, 27, 77, 45, 57, 21, 69, 5, 53, 42, 99, 11, 54, 13, 23, 98, 41,
    63, 89, 80, 101, 1, 0, 3, 29, 61, 67, 7, 20, 100, 35, 43, 97, 25, 8, 9, 75, 24, 32, 94, 22, 81, 18,
    73, 65, 55, 4, 33, 64, 51, 95, 72, 58, 78, 16, 60, 12, 14, 66, 62, 91, 47, 46, 28, 34, 37, 85, 48,
    17, 96, 38, 52, 71, 19, 40, 39, 36, 88, 56, 30, 82, 86, 10, 74, 44, 68, 50, 84, 76, 70, 2, 90, 6,
    92] (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w100 : W 100 1865 := witF' 99 1865
    [64, 48, 78, 40, 25, 24, 34, 36, 32, 28, 21, 14, 88, 10, 84, 20, 70, 12, 96, 61, 68, 60, 76, 45, 98,
    0, 72, 46, 80, 50, 54, 6, 66, 93, 74, 9, 92, 79, 43, 22, 59, 19, 53, 91, 58, 99, 39, 52, 42, 2, 5,
    87, 3, 56, 86, 8, 47, 81, 35, 30, 82, 18, 44, 27, 7, 89, 62, 67, 1, 83, 15, 75, 38, 26, 65, 16, 11,
    55, 17, 31, 13, 97, 71, 4, 33, 77, 90, 57, 29, 23, 63, 49, 94, 69, 85, 37, 41, 95, 73, 51]
    [25, 68, 49, 52, 83, 50, 31, 64, 55, 35, 13, 76, 17, 80, 11, 70, 75, 78, 61, 41, 15, 10, 39, 89, 5,
    4, 73, 63, 9, 88, 59, 79, 8, 84, 6, 58, 7, 95, 72, 46, 3, 96, 48, 38, 62, 23, 27, 56, 1, 91, 29,
    99, 47, 42, 30, 77, 53, 87, 44, 40, 21, 19, 66, 90, 0, 74, 32, 67, 20, 93, 16, 82, 26, 98, 34, 71,
    22, 85, 2, 37, 28, 57, 60, 69, 14, 94, 54, 51, 12, 65, 86, 43, 36, 33, 92, 97, 18, 81, 24, 45] (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w99 : W 99 1819 := witF' 98 1819
    [80, 6, 48, 32, 66, 14, 92, 60, 50, 20, 82, 16, 68, 19, 56, 55, 44, 22, 98, 0, 38, 35, 90, 10, 86,
    64, 43, 28, 88, 4, 36, 87, 37, 34, 11, 18, 3, 2, 84, 26, 17, 42, 7, 61, 47, 58, 96, 15, 21, 8, 1,
    95, 67, 24, 39, 54, 76, 91, 52, 46, 81, 65, 13, 30, 89, 62, 70, 29, 27, 40, 49, 23, 45, 97, 5, 72,
    94, 75, 25, 79, 33, 85, 74, 73, 57, 53, 77, 63, 41, 12, 51, 59, 9, 31, 83, 93, 69, 71, 78]
    [19, 50, 37, 36, 29, 74, 1, 42, 49, 92, 23, 34, 89, 62, 5, 47, 11, 40, 35, 13, 9, 48, 17, 71, 53,
    78, 39, 68, 27, 67, 63, 93, 3, 80, 33, 21, 30, 32, 20, 54, 69, 88, 41, 26, 16, 72, 59, 44, 2, 70,
    8, 90, 58, 85, 55, 15, 14, 84, 45, 91, 7, 43, 65, 87, 25, 61, 4, 52, 12, 96, 66, 97, 75, 83, 82,
    77, 56, 86, 98, 79, 0, 60, 10, 94, 38, 81, 24, 31, 28, 64, 22, 57, 6, 95, 76, 51, 46, 73, 18] (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w98 : W 98 1781 := witF' 97 1781
    [86, 55, 74, 53, 96, 77, 60, 37, 36, 9, 94, 15, 84, 33, 48, 39, 75, 19, 38, 13, 26, 49, 88, 63, 76,
    25, 92, 29, 69, 5, 7, 67, 12, 24, 71, 1, 90, 16, 50, 30, 66, 10, 34, 2, 83, 57, 81, 0, 80, 62, 78,
    18, 35, 3, 52, 27, 47, 21, 42, 43, 61, 14, 65, 8, 23, 70, 93, 31, 41, 79, 95, 58, 54, 11, 56, 6,
    59, 46, 89, 44, 64, 72, 51, 4, 91, 40, 73, 32, 17, 82, 85, 68, 45, 20, 87, 28, 97, 22]
    [47, 35, 43, 53, 83, 29, 75, 30, 63, 9, 41, 73, 32, 19, 61, 11, 37, 88, 51, 17, 93, 57, 97, 64, 33,
    25, 20, 55, 95, 27, 39, 67, 87, 13, 42, 52, 8, 7, 18, 15, 85, 68, 58, 59, 79, 92, 77, 56, 14, 21,
    38, 82, 54, 3, 72, 1, 74, 45, 71, 76, 6, 60, 49, 23, 80, 62, 40, 31, 91, 28, 65, 34, 81, 86, 2, 16,
    24, 5, 50, 69, 48, 46, 89, 44, 12, 90, 0, 94, 22, 78, 36, 84, 26, 66, 10, 70, 4, 96] (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w96 : W 96 1727 := witF' 95 1727
    [22, 11, 32, 79, 44, 35, 54, 17, 2, 37, 20, 87, 24, 71, 42, 92, 4, 83, 70, 43, 10, 91, 14, 74, 46,
    77, 29, 23, 27, 33, 6, 53, 8, 65, 3, 56, 73, 88, 5, 95, 47, 81, 12, 26, 16, 52, 85, 93, 0, 60, 57,
    68, 38, 94, 19, 18, 28, 55, 67, 75, 7, 90, 36, 86, 9, 82, 25, 69, 49, 89, 78, 64, 45, 40, 61, 84,
    13, 39, 59, 30, 31, 66, 50, 34, 51, 58, 41, 80, 1, 48, 63, 72, 21, 62, 15, 76]
    [48, 88, 8, 34, 16, 38, 30, 60, 32, 64, 20, 1, 42, 76, 22, 94, 44, 7, 55, 54, 10, 92, 0, 27, 12, 66,
    43, 28, 56, 26, 79, 80, 2, 29, 83, 5, 62, 9, 52, 77, 73, 86, 14, 19, 4, 72, 24, 40, 89, 68, 82, 84,
    45, 31, 6, 57, 35, 50, 85, 78, 49, 74, 93, 90, 71, 33, 81, 58, 51, 67, 18, 13, 91, 36, 23, 59, 95,
    25, 70, 3, 87, 41, 65, 17, 75, 46, 63, 11, 37, 69, 61, 21, 15, 47, 53, 39] (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w94 : W 94 1654 := witF' 93 1654
    [45, 70, 55, 21, 59, 41, 77, 27, 61, 84, 43, 7, 75, 13, 91, 65, 37, 89, 81, 86, 31, 62, 18, 53, 93,
    25, 35, 68, 33, 73, 67, 50, 14, 5, 83, 58, 57, 11, 0, 52, 4, 80, 17, 51, 71, 47, 28, 23, 20, 88,
    54, 1, 66, 92, 63, 29, 79, 69, 46, 76, 24, 74, 85, 60, 2, 9, 87, 19, 36, 49, 16, 3, 78, 64, 12, 82,
    38, 48, 8, 10, 30, 40, 42, 39, 32, 90, 34, 56, 72, 15, 26, 44, 6, 22]
    [38, 51, 64, 71, 40, 33, 92, 11, 78, 65, 79, 37, 74, 13, 32, 89, 70, 42, 22, 67, 48, 3, 93, 47, 60,
    25, 90, 7, 46, 55, 80, 20, 84, 28, 86, 26, 68, 16, 76, 83, 81, 5, 82, 10, 91, 0, 58, 45, 77, 69,
    31, 43, 39, 23, 50, 2, 87, 36, 35, 4, 63, 8, 21, 54, 73, 15, 52, 30, 27, 57, 1, 44, 88, 29, 61, 12,
    59, 6, 72, 56, 41, 18, 75, 34, 9, 62, 19, 66, 49, 17, 85, 14, 53, 24] (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w92 : W 92 1598 := witF' 91 1598
    [66, 55, 70, 75, 46, 49, 60, 11, 76, 15, 58, 12, 54, 35, 88, 51, 40, 33, 72, 19, 56, 5, 20, 8, 29,
    3, 79, 10, 78, 4, 90, 37, 68, 73, 82, 9, 52, 48, 67, 22, 53, 45, 34, 28, 13, 59, 44, 6, 84, 16, 80,
    21, 91, 31, 69, 39, 32, 7, 86, 41, 43, 42, 77, 50, 57, 2, 83, 62, 25, 1, 17, 18, 81, 36, 27, 47,
    63, 14, 89, 0, 85, 38, 65, 24, 71, 26, 61, 64, 87, 30, 23, 74]
    [79, 69, 65, 25, 29, 21, 47, 57, 23, 35, 27, 7, 11, 44, 77, 9, 49, 70, 71, 19, 22, 51, 39, 90, 83,
    68, 85, 74, 43, 24, 89, 53, 56, 17, 42, 13, 73, 31, 81, 55, 16, 59, 61, 60, 46, 41, 4, 75, 37, 5,
    63, 15, 36, 40, 12, 1, 20, 64, 10, 45, 6, 86, 67, 76, 87, 82, 0, 38, 32, 54, 2, 84, 18, 33, 91, 3,
    8, 62, 28, 26, 50, 72, 34, 66, 48, 80, 58, 88, 14, 78, 30, 52] (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w90 : W 90 1518 := witF' 89 1518
    [76, 4, 80, 70, 48, 81, 44, 32, 64, 10, 84, 40, 42, 22, 74, 0, 46, 36, 24, 38, 52, 83, 47, 71, 56,
    60, 82, 12, 27, 45, 88, 62, 68, 18, 33, 50, 3, 87, 78, 20, 66, 77, 72, 49, 1, 58, 55, 15, 54, 57,
    31, 67, 13, 85, 11, 25, 21, 6, 19, 14, 43, 8, 86, 2, 59, 39, 5, 26, 34, 28, 7, 75, 9, 16, 51, 79,
    41, 73, 17, 37, 23, 30, 29, 63, 35, 65, 61, 53, 69, 89]
    [15, 44, 63, 36, 1, 66, 57, 70, 61, 72, 9, 54, 27, 52, 59, 47, 73, 78, 33, 58, 39, 56, 13, 80, 18,
    55, 67, 28, 69, 82, 81, 50, 7, 34, 68, 84, 17, 79, 19, 65, 11, 76, 12, 60, 6, 29, 16, 22, 4, 43,
    35, 74, 20, 87, 48, 46, 24, 49, 45, 64, 25, 86, 31, 83, 8, 85, 40, 51, 32, 88, 3, 23, 42, 77, 14,
    71, 0, 41, 38, 75, 2, 5, 26, 21, 10, 53, 62, 37, 30, 89] (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w88 : W 88 1448 := witF' 87 1448
    [45, 79, 21, 0, 31, 53, 19, 65, 7, 20, 61, 51, 17, 77, 49, 76, 15, 56, 9, 25, 23, 42, 39, 87, 34,
    32, 1, 6, 3, 71, 5, 67, 68, 30, 11, 4, 82, 73, 86, 50, 66, 69, 27, 85, 13, 37, 10, 43, 47, 44, 33,
    22, 62, 83, 46, 55, 41, 48, 72, 74, 35, 36, 80, 78, 64, 63, 52, 81, 84, 8, 14, 57, 70, 29, 28, 54,
    60, 75, 26, 2, 38, 12, 24, 16, 58, 59, 40, 18]
    [3, 26, 79, 28, 35, 30, 27, 8, 69, 18, 46, 34, 81, 44, 70, 16, 83, 12, 87, 6, 9, 2, 51, 20, 82, 19,
    78, 42, 74, 73, 33, 4, 25, 50, 24, 60, 61, 45, 80, 22, 86, 56, 21, 47, 49, 0, 54, 48, 57, 14, 39,
    11, 66, 5, 75, 55, 17, 71, 84, 85, 76, 10, 52, 65, 64, 7, 40, 31, 32, 41, 72, 29, 58, 37, 59, 77,
    15, 13, 63, 1, 62, 67, 36, 53, 68, 43, 38, 23] (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w86 : W 86 1394 := witF' 85 1394
    [44, 39, 40, 23, 64, 13, 72, 41, 62, 9, 73, 11, 48, 47, 76, 51, 82, 37, 32, 3, 15, 69, 25, 59, 84,
    6, 63, 7, 60, 21, 53, 33, 75, 5, 68, 30, 50, 14, 24, 8, 54, 43, 66, 45, 12, 4, 79, 17, 65, 35, 70,
    1, 85, 58, 81, 26, 77, 19, 38, 0, 31, 18, 74, 2, 52, 80, 57, 42, 29, 22, 67, 20, 34, 46, 27, 10,
    55, 28, 61, 78, 83, 16, 71, 36, 49, 56]
    [59, 51, 63, 19, 45, 33, 25, 27, 39, 9, 75, 11, 44, 5, 37, 20, 81, 47, 61, 57, 71, 29, 69, 3, 38,
    22, 55, 74, 77, 68, 35, 60, 18, 31, 72, 49, 83, 17, 58, 1, 2, 7, 67, 41, 0, 43, 73, 13, 12, 84, 36,
    15, 64, 30, 40, 76, 85, 66, 53, 23, 28, 78, 8, 26, 4, 48, 42, 70, 34, 21, 50, 82, 6, 10, 62, 32,
    14, 56, 79, 46, 65, 54, 16, 80, 24, 52] (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w84 : W 84 1327 := witF' 83 1327
    [27, 79, 57, 71, 51, 35, 21, 39, 23, 77, 69, 60, 80, 55, 9, 83, 15, 20, 3, 4, 61, 45, 37, 2, 19, 53,
    11, 81, 74, 0, 29, 75, 7, 63, 5, 42, 1, 62, 33, 65, 76, 73, 68, 8, 22, 14, 41, 66, 13, 24, 44, 34,
    46, 47, 31, 25, 43, 59, 17, 30, 40, 26, 49, 16, 78, 12, 10, 50, 70, 6, 54, 32, 18, 67, 82, 52, 72,
    36, 28, 38, 58, 48, 56, 64]
    [29, 36, 23, 18, 19, 34, 69, 32, 43, 14, 66, 26, 65, 48, 45, 16, 63, 58, 72, 24, 17, 6, 44, 8, 49,
    55, 61, 0, 78, 30, 59, 54, 71, 38, 51, 5, 77, 22, 79, 7, 60, 46, 35, 56, 50, 21, 52, 53, 81, 62,
    67, 4, 75, 25, 70, 13, 82, 2, 80, 57, 11, 20, 37, 33, 83, 39, 47, 73, 42, 10, 68, 3, 76, 41, 28,
    31, 40, 9, 64, 1, 12, 27, 74, 15] (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w82 : W 82 1275 := witF' 81 1275
    [28, 2, 8, 18, 42, 58, 70, 16, 76, 48, 72, 62, 40, 46, 68, 44, 53, 79, 66, 32, 52, 0, 78, 50, 54,
    45, 56, 77, 30, 73, 9, 10, 60, 71, 5, 38, 25, 24, 14, 67, 1, 81, 26, 75, 43, 41, 33, 6, 55, 34, 74,
    59, 31, 51, 13, 49, 15, 36, 7, 61, 23, 22, 80, 12, 64, 69, 3, 20, 57, 37, 11, 63, 19, 4, 39, 65,
    29, 27, 17, 35, 21, 47]
    [21, 40, 1, 66, 73, 34, 47, 58, 2, 30, 31, 70, 63, 54, 38, 56, 7, 78, 3, 72, 67, 80, 61, 60, 37, 36,
    42, 77, 0, 76, 28, 52, 19, 46, 49, 79, 57, 69, 35, 74, 12, 45, 4, 44, 15, 25, 13, 81, 9, 55, 23,
    53, 20, 16, 24, 48, 26, 68, 5, 51, 32, 59, 11, 71, 64, 75, 18, 39, 14, 65, 6, 33, 10, 29, 50, 43,
    8, 27, 22, 17, 62, 41] (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w80 : W 80 1214 := witF' 79 1214
    [2, 32, 12, 50, 36, 27, 14, 76, 6, 66, 48, 9, 46, 78, 21, 38, 69, 74, 16, 72, 18, 28, 60, 1, 55, 20,
    22, 23, 75, 44, 40, 68, 0, 41, 63, 13, 26, 34, 30, 58, 64, 52, 42, 56, 10, 5, 8, 45, 79, 35, 71,
    62, 33, 29, 24, 70, 4, 54, 77, 43, 61, 19, 59, 15, 65, 67, 73, 7, 47, 31, 51, 11, 39, 17, 53, 57,
    49, 3, 37, 25]
    [32, 23, 0, 77, 56, 45, 8, 67, 46, 11, 44, 71, 2, 35, 6, 63, 18, 73, 20, 61, 25, 14, 26, 27, 54, 79,
    36, 5, 21, 53, 38, 69, 1, 52, 37, 49, 4, 78, 15, 72, 30, 33, 42, 59, 29, 47, 12, 68, 10, 76, 3, 70,
    41, 74, 57, 24, 43, 75, 39, 62, 22, 60, 51, 34, 40, 64, 9, 65, 31, 16, 55, 50, 19, 66, 17, 28, 7,
    58, 13, 48] (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w78 : W 78 1148 := witF' 77 1148
    [6, 68, 32, 42, 56, 72, 34, 64, 26, 12, 67, 16, 10, 46, 54, 66, 24, 8, 18, 62, 4, 9, 23, 27, 19, 74,
    73, 60, 30, 48, 38, 39, 69, 13, 2, 50, 22, 76, 14, 17, 53, 7, 0, 70, 25, 1, 58, 29, 44, 3, 55, 28,
    41, 47, 49, 52, 20, 57, 77, 5, 45, 36, 61, 35, 43, 40, 37, 59, 51, 65, 63, 15, 71, 21, 75, 11, 33,
    31]
    [42, 45, 34, 49, 20, 59, 0, 41, 17, 21, 12, 75, 9, 33, 38, 71, 11, 39, 18, 24, 56, 73, 36, 22, 16,
    44, 8, 23, 51, 47, 28, 77, 2, 76, 6, 63, 61, 66, 30, 31, 65, 52, 3, 64, 48, 60, 13, 53, 29, 54, 35,
    68, 55, 40, 14, 50, 4, 57, 46, 67, 27, 62, 19, 70, 7, 69, 15, 10, 1, 32, 43, 72, 5, 26, 25, 74, 37,
    58] (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w76 : W 76 1085 := witF' 75 1085
    [54, 57, 22, 51, 10, 18, 16, 63, 1, 65, 56, 59, 24, 43, 50, 55, 68, 37, 19, 35, 26, 46, 45, 49, 34,
    30, 20, 71, 72, 67, 41, 75, 47, 31, 70, 62, 9, 61, 38, 6, 2, 42, 13, 58, 29, 28, 14, 52, 4, 69, 3,
    74, 5, 53, 36, 66, 21, 33, 64, 73, 11, 60, 27, 0, 17, 48, 7, 44, 15, 8, 25, 12, 23, 40, 39, 32]
    [63, 8, 40, 50, 48, 52, 39, 66, 69, 36, 4, 60, 71, 42, 46, 68, 6, 64, 5, 18, 26, 56, 2, 72, 12, 70,
    20, 62, 45, 44, 25, 33, 75, 57, 24, 19, 54, 17, 38, 74, 73, 30, 41, 13, 67, 22, 21, 32, 65, 23, 14,
    3, 47, 53, 0, 15, 10, 1, 43, 11, 61, 37, 35, 7, 58, 9, 55, 29, 16, 49, 34, 27, 28, 59, 51, 31] (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w74 : W 74 1039 := witF' 73 1039
    [7, 34, 21, 37, 35, 51, 43, 19, 23, 49, 1, 53, 36, 71, 17, 12, 59, 27, 15, 32, 47, 25, 3, 69, 8, 65,
    11, 73, 29, 39, 46, 6, 13, 31, 63, 33, 72, 4, 54, 44, 45, 20, 60, 56, 5, 18, 24, 55, 38, 40, 70, 0,
    9, 67, 48, 16, 50, 14, 66, 61, 52, 57, 58, 41, 64, 26, 68, 10, 30, 2, 42, 22, 62, 28]
    [51, 10, 69, 22, 37, 44, 31, 0, 24, 52, 67, 26, 15, 32, 57, 18, 55, 14, 45, 7, 41, 2, 71, 8, 46, 21,
    65, 17, 73, 28, 68, 33, 19, 35, 1, 4, 12, 3, 48, 29, 49, 63, 70, 6, 39, 40, 30, 20, 54, 9, 56, 5,
    60, 11, 38, 47, 43, 61, 62, 16, 42, 59, 72, 34, 64, 25, 58, 53, 66, 23, 50, 13, 36, 27] (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w72 : W 72 984 := witF' 71 984
    [69, 26, 59, 10, 39, 32, 51, 28, 67, 12, 57, 56, 48, 40, 37, 8, 45, 6, 27, 2, 58, 50, 19, 11, 55, 7,
    71, 42, 14, 23, 65, 41, 52, 16, 49, 15, 20, 30, 53, 46, 61, 18, 62, 1, 68, 31, 33, 43, 63, 29, 34,
    5, 36, 0, 70, 21, 22, 35, 66, 9, 38, 4, 64, 25, 24, 13, 60, 17, 44, 47, 54, 3]
    [53, 43, 19, 71, 61, 51, 17, 25, 15, 59, 3, 23, 9, 65, 28, 35, 33, 67, 41, 22, 36, 55, 56, 29, 64,
    63, 1, 18, 7, 49, 37, 45, 5, 46, 50, 57, 52, 14, 60, 4, 13, 31, 27, 47, 68, 16, 39, 69, 12, 34, 21,
    6, 32, 38, 70, 24, 11, 10, 20, 2, 66, 40, 42, 48, 62, 30, 58, 8, 44, 0, 54, 26] (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w70 : W 70 944 := witF' 69 944
    [29, 63, 39, 23, 17, 57, 41, 31, 9, 65, 35, 69, 61, 15, 36, 59, 54, 51, 20, 47, 1, 33, 60, 27, 43,
    55, 3, 11, 56, 4, 26, 49, 37, 67, 42, 53, 7, 24, 45, 25, 5, 10, 68, 8, 21, 6, 48, 2, 52, 34, 13,
    30, 19, 16, 38, 40, 46, 12, 66, 32, 58, 28, 50, 0, 62, 14, 64, 22, 44, 18]
    [63, 20, 47, 26, 29, 40, 45, 36, 43, 8, 41, 27, 57, 50, 65, 13, 53, 4, 69, 52, 18, 44, 67, 3, 37,
    39, 30, 23, 61, 0, 51, 7, 59, 21, 49, 10, 14, 32, 54, 2, 55, 6, 34, 24, 68, 38, 56, 19, 46, 31, 62,
    17, 48, 35, 16, 25, 28, 5, 60, 15, 22, 12, 64, 1, 66, 9, 58, 33, 42, 11] (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w68 : W 68 885 := witF' 67 885
    [24, 17, 26, 45, 10, 61, 6, 55, 42, 25, 11, 43, 0, 31, 22, 53, 27, 67, 2, 7, 12, 37, 13, 29, 32, 33,
    5, 40, 4, 57, 1, 14, 23, 65, 8, 60, 47, 20, 41, 46, 21, 64, 3, 50, 59, 30, 28, 38, 18, 44, 15, 62,
    39, 34, 16, 49, 36, 52, 63, 58, 35, 66, 19, 56, 51, 48, 9, 54]
    [12, 30, 18, 42, 28, 26, 6, 19, 34, 66, 4, 10, 20, 22, 31, 50, 54, 1, 48, 62, 37, 40, 14, 32, 0, 9,
    2, 16, 46, 23, 45, 13, 24, 25, 53, 60, 56, 21, 47, 52, 27, 38, 8, 11, 49, 3, 39, 36, 65, 55, 43,
    64, 57, 15, 67, 7, 63, 29, 59, 44, 35, 5, 51, 58, 41, 33, 61, 17] (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w66 : W 66 830 := witF' 65 830
    [9, 26, 61, 0, 35, 34, 47, 20, 59, 38, 13, 46, 51, 10, 52, 16, 58, 19, 55, 4, 37, 2, 23, 41, 7, 6,
    65, 25, 54, 43, 32, 22, 64, 5, 12, 33, 63, 36, 44, 18, 8, 11, 56, 14, 40, 30, 27, 45, 57, 1, 50,
    49, 42, 3, 31, 21, 60, 53, 48, 17, 28, 15, 62, 29, 24, 39]
    [3, 49, 21, 53, 19, 33, 25, 24, 40, 0, 13, 41, 34, 10, 43, 61, 15, 59, 39, 17, 7, 55, 31, 22, 64,
    27, 1, 46, 60, 63, 45, 54, 30, 35, 5, 4, 37, 20, 9, 65, 44, 23, 52, 29, 38, 47, 11, 6, 58, 51, 50,
    12, 14, 57, 28, 18, 42, 48, 16, 8, 56, 2, 62, 36, 32, 26] (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w64 : W 64 788 := witF' 63 788
    [35, 9, 21, 1, 6, 15, 63, 27, 57, 7, 43, 49, 45, 23, 31, 48, 59, 3, 53, 13, 61, 42, 41, 60, 47, 5,
    51, 34, 30, 20, 36, 62, 18, 37, 55, 58, 39, 19, 54, 10, 22, 32, 33, 25, 8, 17, 24, 52, 29, 50, 2,
    46, 0, 28, 11, 44, 4, 38, 40, 26, 12, 56, 14, 16]
    [52, 3, 50, 17, 56, 25, 4, 9, 44, 1, 39, 54, 60, 19, 62, 5, 63, 45, 32, 37, 29, 2, 40, 13, 46, 43,
    59, 7, 53, 48, 28, 14, 41, 42, 27, 0, 30, 33, 57, 36, 58, 22, 21, 10, 55, 12, 51, 24, 15, 11, 49,
    26, 47, 18, 38, 34, 61, 8, 35, 16, 23, 20, 31, 6] (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w62 : W 62 738 := witF' 61 738
    [49, 37, 35, 26, 47, 7, 27, 3, 51, 42, 55, 1, 25, 15, 4, 31, 61, 13, 41, 29, 8, 17, 59, 9, 10, 14,
    2, 19, 28, 5, 20, 16, 22, 38, 39, 45, 0, 52, 11, 40, 34, 46, 21, 43, 57, 50, 30, 36, 24, 58, 48,
    23, 12, 60, 6, 33, 54, 56, 53, 32, 18, 44]
    [36, 11, 26, 7, 14, 29, 54, 5, 20, 23, 24, 38, 52, 17, 25, 13, 31, 21, 60, 27, 30, 42, 32, 51, 48,
    12, 3, 6, 28, 19, 46, 15, 59, 55, 40, 2, 47, 1, 33, 34, 39, 18, 9, 43, 61, 35, 41, 4, 50, 0, 45, 8,
    37, 58, 56, 10, 57, 44, 49, 22, 53, 16] (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w60 : W 60 695 := witF' 59 695
    [48, 19, 35, 11, 17, 33, 42, 15, 41, 7, 10, 3, 32, 1, 22, 29, 34, 13, 6, 9, 25, 12, 30, 27, 4, 43,
    55, 52, 59, 20, 26, 18, 45, 23, 21, 39, 56, 24, 57, 5, 40, 44, 58, 50, 31, 36, 51, 14, 49, 38, 2,
    16, 47, 46, 0, 54, 37, 28, 53, 8]
    [54, 13, 50, 11, 24, 39, 18, 9, 59, 19, 10, 3, 21, 17, 47, 7, 51, 4, 31, 1, 29, 34, 14, 33, 37, 20,
    30, 23, 57, 15, 22, 44, 12, 5, 16, 2, 45, 56, 49, 35, 40, 8, 6, 25, 41, 32, 53, 52, 0, 48, 43, 46,
    27, 58, 55, 26, 36, 38, 42, 28] (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w58 : W 58 648 := witF' 57 648
    [38, 34, 24, 26, 46, 44, 56, 6, 18, 32, 52, 8, 50, 49, 42, 45, 23, 20, 21, 53, 54, 39, 27, 12, 33,
    0, 22, 14, 11, 31, 13, 51, 10, 47, 5, 28, 30, 16, 7, 15, 48, 2, 19, 35, 9, 57, 17, 4, 40, 41, 1,
    25, 3, 29, 36, 55, 37, 43]
    [25, 50, 41, 52, 47, 34, 7, 38, 11, 44, 32, 28, 23, 30, 27, 39, 37, 46, 8, 42, 17, 18, 26, 16, 2,
    51, 3, 22, 35, 53, 36, 29, 9, 24, 1, 43, 54, 56, 0, 21, 48, 49, 14, 57, 5, 15, 4, 33, 40, 13, 12,
    31, 10, 19, 20, 55, 6, 45] (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w56 : W 56 602 := witF' 55 602
    [7, 26, 35, 36, 5, 12, 51, 38, 17, 44, 43, 50, 1, 16, 31, 52, 9, 46, 11, 48, 20, 30, 4, 29, 0, 39,
    33, 53, 28, 54, 3, 55, 21, 41, 10, 40, 27, 42, 18, 32, 15, 23, 34, 25, 24, 19, 8, 45, 22, 13, 6,
    47, 2, 37, 14, 49]
    [24, 12, 52, 30, 22, 4, 50, 0, 46, 16, 34, 18, 5, 49, 54, 40, 13, 8, 38, 45, 20, 32, 48, 41, 44, 43,
    1, 36, 28, 23, 21, 14, 39, 26, 42, 2, 3, 53, 7, 25, 35, 33, 37, 10, 9, 47, 17, 51, 19, 55, 11, 6,
    15, 27, 29, 31] (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w54 : W 54 567 := witF' 53 567
    [26, 31, 3, 33, 39, 45, 25, 17, 15, 43, 11, 53, 50, 51, 36, 4, 52, 16, 19, 9, 44, 46, 40, 29, 48,
    41, 37, 49, 34, 47, 23, 6, 1, 12, 10, 35, 42, 27, 7, 18, 32, 38, 14, 2, 13, 8, 5, 30, 20, 24, 28,
    0, 21, 22]
    [51, 32, 43, 2, 15, 46, 31, 38, 45, 19, 34, 10, 33, 44, 42, 8, 17, 7, 39, 18, 48, 52, 53, 30, 49, 6,
    0, 37, 50, 23, 47, 1, 40, 3, 28, 35, 14, 26, 41, 4, 22, 25, 36, 9, 20, 5, 21, 29, 24, 27, 12, 13,
    16, 11] (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w52 : W 52 524 := witF' 51 524
    [32, 45, 24, 47, 30, 41, 8, 42, 2, 9, 18, 35, 44, 33, 1, 36, 13, 5, 6, 50, 10, 12, 25, 28, 21, 51,
    0, 43, 4, 49, 3, 23, 27, 34, 17, 20, 39, 16, 19, 46, 37, 31, 14, 48, 11, 40, 7, 38, 29, 26, 15, 22]
    [26, 14, 8, 30, 28, 17, 18, 46, 6, 9, 20, 44, 21, 16, 42, 50, 37, 34, 10, 38, 35, 24, 51, 31, 2, 22,
    49, 32, 23, 48, 4, 41, 0, 13, 33, 11, 15, 40, 47, 36, 45, 5, 7, 27, 12, 1, 39, 3, 43, 29, 19, 25] (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w50 : W 50 493 := witF' 49 493
    [27, 25, 23, 21, 7, 43, 5, 33, 29, 11, 37, 32, 9, 19, 44, 12, 31, 49, 42, 22, 17, 2, 34, 0, 15, 45,
    14, 13, 3, 16, 1, 24, 30, 35, 36, 40, 20, 47, 48, 41, 38, 8, 10, 39, 46, 4, 26, 6, 28, 18]
    [23, 30, 21, 28, 45, 6, 47, 4, 41, 12, 42, 9, 15, 27, 26, 24, 29, 20, 49, 13, 36, 3, 19, 2, 31, 1,
    46, 0, 48, 8, 32, 16, 11, 7, 22, 33, 34, 10, 40, 43, 35, 39, 18, 5, 14, 25, 44, 37, 38, 17] (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w48 : W 48 456 := witF' 47 456
    [15, 34, 45, 6, 13, 3, 17, 12, 47, 0, 25, 22, 41, 23, 19, 18, 27, 14, 24, 4, 35, 1, 33, 5, 28, 2,
    21, 26, 42, 43, 44, 10, 46, 16, 20, 37, 31, 39, 40, 11, 36, 7, 38, 8, 32, 9, 30, 29]
    [9, 21, 25, 5, 19, 23, 3, 41, 43, 45, 31, 39, 7, 4, 17, 0, 33, 6, 15, 14, 34, 26, 11, 13, 18, 10,
    27, 16, 24, 47, 46, 36, 44, 22, 1, 20, 40, 35, 42, 37, 38, 12, 28, 29, 30, 2, 32, 8] (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w46 : W 46 413 := witF' 45 413
    [23, 17, 41, 21, 39, 24, 33, 37, 0, 31, 45, 7, 26, 38, 35, 18, 3, 5, 15, 40, 16, 29, 43, 25, 22, 9,
    6, 1, 13, 30, 2, 11, 10, 36, 27, 32, 14, 20, 8, 42, 28, 34, 4, 44, 12, 19]
    [8, 27, 30, 16, 42, 17, 26, 11, 38, 25, 32, 31, 44, 28, 36, 18, 20, 1, 15, 45, 37, 3, 24, 0, 5, 23,
    12, 34, 40, 21, 29, 9, 35, 6, 41, 14, 33, 7, 13, 4, 19, 2, 39, 22, 43, 10] (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w44 : W 44 383 := witF' 43 383
    [32, 2, 30, 31, 36, 39, 40, 43, 37, 0, 23, 17, 14, 8, 42, 10, 28, 41, 26, 6, 1, 34, 18, 20, 3, 25,
    35, 4, 22, 13, 5, 16, 19, 15, 27, 29, 21, 12, 7, 24, 33, 11, 9, 38]
    [9, 20, 1, 24, 27, 30, 19, 38, 13, 42, 15, 41, 37, 29, 12, 33, 31, 11, 22, 32, 23, 36, 28, 10, 39,
    25, 18, 34, 16, 35, 2, 3, 0, 40, 21, 26, 4, 8, 43, 5, 6, 17, 14, 7] (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w42 : W 42 350 := witF' 41 350
    [25, 34, 21, 9, 37, 5, 19, 40, 31, 7, 41, 29, 2, 13, 39, 26, 6, 36, 3, 14, 4, 20, 35, 23, 8, 16, 28,
    22, 32, 11, 27, 38, 33, 18, 0, 1, 24, 30, 10, 15, 12, 17]
    [34, 35, 12, 18, 20, 5, 16, 9, 24, 3, 38, 29, 40, 13, 19, 39, 25, 41, 33, 6, 21, 2, 27, 23, 36, 0,
    15, 30, 26, 11, 37, 8, 28, 32, 1, 22, 17, 4, 31, 14, 7, 10] (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w40 : W 40 320 := witF' 39 320
    [22, 34, 16, 24, 4, 28, 20, 5, 23, 8, 12, 36, 2, 32, 27, 13, 26, 14, 18, 9, 39, 10, 17, 11, 0, 19,
    7, 1, 33, 38, 6, 3, 29, 15, 31, 30, 37, 35, 25, 21]
    [24, 27, 12, 31, 4, 7, 30, 26, 9, 19, 21, 23, 10, 15, 17, 33, 2, 22, 18, 25, 6, 39, 0, 8, 3, 38, 16,
    14, 5, 32, 35, 34, 13, 28, 1, 37, 11, 36, 29, 20] (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w38 : W 38 288 := witF' 37 288
    [28, 19, 32, 1, 36, 31, 16, 18, 20, 4, 24, 13, 15, 9, 37, 2, 25, 0, 22, 7, 34, 6, 30, 8, 17, 10, 33,
    11, 35, 3, 27, 14, 21, 29, 5, 12, 23, 26]
    [17, 3, 15, 29, 9, 34, 21, 19, 23, 13, 25, 27, 35, 11, 31, 12, 6, 24, 7, 1, 8, 32, 18, 36, 10, 16,
    37, 30, 0, 33, 22, 5, 2, 26, 20, 28, 4, 14] (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w36 : W 36 263 := witF' 35 263
    [12, 9, 22, 3, 19, 13, 26, 11, 35, 14, 24, 21, 18, 17, 23, 1, 10, 4, 8, 28, 29, 15, 34, 5, 7, 16,
    27, 20, 31, 6, 32, 0, 33, 2, 25, 30]
    [31, 15, 33, 3, 17, 23, 29, 24, 18, 1, 16, 7, 0, 5, 9, 21, 25, 13, 12, 4, 27, 11, 2, 14, 10, 34, 6,
    26, 19, 20, 35, 28, 30, 32, 22, 8] (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w34 : W 34 232 := witF' 33 232
    [18, 26, 32, 0, 30, 17, 14, 8, 28, 25, 5, 10, 11, 20, 23, 16, 24, 27, 12, 2, 1, 15, 13, 6, 22, 4, 3,
    31, 7, 9, 29, 33, 21, 19]
    [3, 20, 19, 26, 25, 10, 23, 28, 7, 29, 11, 12, 18, 22, 6, 21, 15, 5, 0, 33, 13, 32, 24, 14, 16, 9,
    1, 17, 8, 30, 4, 27, 2, 31] (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w32 : W 32 208 := witF' 31 208
    [8, 12, 2, 6, 31, 22, 17, 28, 4, 1, 29, 26, 10, 30, 20, 25, 27, 13, 16, 24, 18, 5, 14, 21, 9, 7, 0,
    15, 23, 3, 19, 11]
    [26, 9, 2, 29, 8, 21, 3, 25, 0, 24, 12, 31, 1, 17, 22, 27, 18, 6, 20, 30, 14, 23, 5, 28, 19, 15, 11,
    16, 7, 10, 13, 4] (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w30 : W 30 186 := witF' 29 186
    [21, 6, 7, 2, 17, 8, 15, 0, 14, 10, 26, 9, 27, 12, 29, 5, 23, 18, 11, 19, 24, 20, 28, 1, 22, 25, 4,
    13, 16, 3]
    [7, 23, 3, 29, 26, 15, 1, 2, 5, 11, 9, 18, 13, 27, 8, 6, 28, 4, 17, 19, 21, 0, 24, 16, 20, 25, 10,
    12, 22, 14] (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w28 : W 28 160 := witF' 27 160
    [7, 13, 11, 10, 9, 21, 3, 15, 1, 2, 20, 23, 17, 4, 5, 0, 22, 25, 12, 18, 16, 19, 26, 27, 6, 8, 24,
    14]
    [15, 8, 9, 6, 13, 14, 24, 0, 25, 4, 3, 2, 18, 1, 27, 7, 20, 12, 19, 21, 10, 5, 16, 11, 26, 17, 22,
    23] (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w26 : W 26 140 := witF' 25 140
    [19, 5, 17, 22, 21, 11, 2, 15, 23, 9, 16, 1, 25, 24, 14, 7, 12, 3, 20, 13, 0, 18, 6, 4, 8, 10]
    [20, 11, 6, 17, 23, 1, 22, 15, 24, 9, 25, 5, 16, 19, 14, 7, 10, 2, 21, 0, 18, 4, 3, 8, 13, 12] (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w24 : W 24 121 := witF' 23 121
    [22, 14, 1, 8, 13, 4, 16, 2, 12, 18, 9, 23, 10, 6, 7, 0, 20, 19, 5, 21, 3, 11, 15, 17]
    [15, 2, 7, 20, 5, 18, 13, 14, 3, 10, 12, 21, 8, 4, 1, 22, 6, 23, 9, 17, 16, 19, 0, 11] (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w23 : W 23 111 := witF' 22 111
    [17, 15, 9, 7, 13, 21, 14, 19, 16, 0, 4, 10, 1, 8, 22, 12, 5, 2, 3, 11, 18, 6, 20]
    [9, 12, 17, 18, 10, 16, 21, 3, 13, 2, 11, 19, 15, 4, 6, 1, 8, 0, 20, 7, 22, 5, 14] (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w22 : W 22 102 := witF' 21 102
    [19, 2, 17, 0, 4, 18, 7, 1, 5, 9, 8, 10, 6, 3, 21, 12, 20, 13, 14, 15, 16, 11]
    [3, 7, 1, 13, 4, 8, 12, 6, 10, 9, 11, 21, 15, 17, 18, 19, 20, 2, 5, 0, 16, 14] (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w20 : W 20 86 := witF' 19 86
    [12, 11, 15, 19, 2, 9, 0, 14, 1, 7, 5, 17, 8, 6, 4, 10, 3, 16, 13, 18]
    [6, 8, 4, 16, 14, 10, 13, 9, 12, 5, 15, 1, 0, 18, 7, 2, 17, 11, 19, 3] (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w18 : W 18 70 := witF' 17 70
    [10, 1, 2, 3, 4, 6, 17, 14, 0, 13, 8, 16, 11, 7, 5, 12, 15, 9]
    [8, 1, 2, 3, 4, 14, 5, 13, 10, 17, 0, 12, 15, 9, 7, 16, 11, 6] (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w16 : W 16 56 := witF' 15 56
    [5, 4, 1, 2, 10, 14, 3, 15, 0, 12, 8, 7, 9, 11, 6, 13]
    [8, 2, 3, 6, 1, 0, 14, 11, 10, 12, 4, 13, 9, 15, 5, 7] (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w15 : W 15 49 := witF' 14 49
    [5, 0, 1, 13, 3, 2, 11, 8, 4, 7, 14, 9, 12, 10, 6]
    [1, 2, 5, 4, 8, 0, 14, 9, 7, 11, 13, 6, 12, 3, 10] (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w14 : W 14 43 := witF' 13 43
    [1, 8, 3, 0, 2, 12, 4, 13, 9, 5, 10, 11, 6, 7]
    [3, 0, 4, 2, 6, 9, 12, 13, 1, 8, 10, 11, 5, 7] (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w13 : W 13 38 := witF' 12 38
    [2, 8, 0, 10, 9, 11, 6, 5, 7, 12, 4, 1, 3]
    [2, 11, 0, 12, 10, 7, 6, 8, 1, 4, 3, 5, 9] (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w12 : W 12 33 := witF' 11 33
    [0, 10, 2, 6, 11, 7, 4, 8, 9, 5, 3, 1]
    [0, 11, 2, 10, 6, 9, 3, 5, 7, 8, 1, 4] (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w11 : W 11 28 := witF' 10 28
    [1, 4, 3, 8, 6, 5, 7, 10, 2, 9, 0]
    [10, 0, 8, 2, 1, 5, 4, 6, 3, 9, 7] (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w10 : W 10 23 := witF' 9 23
    [2, 6, 3, 8, 5, 4, 0, 7, 9, 1]
    [6, 9, 0, 2, 5, 4, 1, 7, 3, 8] (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w9 : W 9 18 := witF' 8 18
    [3, 5, 1, 6, 2, 0, 4, 7, 8]
    [5, 2, 4, 0, 6, 1, 3, 7, 8] (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w8 : W 8 14 := witF' 7 14
    [1, 7, 3, 0, 6, 4, 5, 2]
    [3, 0, 7, 2, 5, 6, 4, 1] (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w7 : W 7 11 := witF' 6 11
    [0, 3, 2, 4, 5, 6, 1]
    [0, 6, 2, 1, 3, 4, 5] (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w6 : W 6 8 := witF' 5 8
    [0, 2, 5, 4, 3, 1]
    [0, 5, 1, 4, 3, 2] (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w5 : W 5 6 := witF' 4 6
    [0, 2, 3, 4, 1]
    [0, 4, 1, 2, 3] (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w4 : W 4 4 := witF' 3 4
    [3, 0, 2, 1]
    [1, 3, 2, 0] (by decide +kernel)

/-- orders and scores of the explicit placements -/
def ws : List (ℕ × ℕ) := [(4, 4), (5, 6), (6, 8), (7, 11), (8, 14), (9, 18), (10, 23), (11, 28), (12, 33), (13, 38), (14, 43), (15, 49), (16, 56), (18, 70), (20, 86), (22, 102), (23, 111), (24, 121), (26, 140), (28, 160), (30, 186), (32, 208), (34, 232), (36, 263), (38, 288), (40, 320), (42, 350), (44, 383), (46, 413), (48, 456), (50, 493), (52, 524), (54, 567), (56, 602), (58, 648), (60, 695), (62, 738), (64, 788), (66, 830), (68, 885), (70, 944), (72, 984), (74, 1039), (76, 1085), (78, 1148), (80, 1214), (82, 1275), (84, 1327), (86, 1394), (88, 1448), (90, 1518), (92, 1598), (94, 1654), (96, 1727), (98, 1781), (99, 1819), (100, 1865), (102, 1935), (103, 1975), (105, 2064), (107, 2118), (108, 2174), (110, 2246), (112, 2333), (114, 2405), (115, 2415), (116, 2474), (117, 2512), (118, 2560), (119, 2597), (120, 2640), (121, 2684), (122, 2749), (124, 2816), (125, 2878), (126, 2919), (127, 2961), (128, 3022), (129, 3044), (130, 3096), (131, 3143), (132, 3223), (133, 3243), (134, 3306), (135, 3364), (136, 3382), (137, 3449), (138, 3490), (139, 3554), (140, 3588), (141, 3637), (142, 3675), (144, 3802), (146, 3909), (149, 4071), (150, 4114), (151, 4163), (152, 4216), (153, 4257), (155, 4386), (157, 4468), (160, 4642), (165, 4940), (170, 5225), (178, 5706), (190, 6494), (202, 7312), (216, 8260), (226, 9024), (245, 10672), (268, 12678), (290, 14918), (326, 18581), (400, 27964), (538, 50330)]

theorem ws_all : ∀ w ∈ ws, W w.1 w.2 := by
  intro w hw
  simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact w4
  · exact w5
  · exact w6
  · exact w7
  · exact w8
  · exact w9
  · exact w10
  · exact w11
  · exact w12
  · exact w13
  · exact w14
  · exact w15
  · exact w16
  · exact w18
  · exact w20
  · exact w22
  · exact w23
  · exact w24
  · exact w26
  · exact w28
  · exact w30
  · exact w32
  · exact w34
  · exact w36
  · exact w38
  · exact w40
  · exact w42
  · exact w44
  · exact w46
  · exact w48
  · exact w50
  · exact w52
  · exact w54
  · exact w56
  · exact w58
  · exact w60
  · exact w62
  · exact w64
  · exact w66
  · exact w68
  · exact w70
  · exact w72
  · exact w74
  · exact w76
  · exact w78
  · exact w80
  · exact w82
  · exact w84
  · exact w86
  · exact w88
  · exact w90
  · exact w92
  · exact w94
  · exact w96
  · exact w98
  · exact w99
  · exact w100
  · exact w102
  · exact w103
  · exact w105
  · exact w107
  · exact w108
  · exact w110
  · exact w112
  · exact w114
  · exact w115
  · exact w116
  · exact w117
  · exact w118
  · exact w119
  · exact w120
  · exact w121
  · exact w122
  · exact w124
  · exact w125
  · exact w126
  · exact w127
  · exact w128
  · exact w129
  · exact w130
  · exact w131
  · exact w132
  · exact w133
  · exact w134
  · exact w135
  · exact w136
  · exact w137
  · exact w138
  · exact w139
  · exact w140
  · exact w141
  · exact w142
  · exact w144
  · exact w146
  · exact w149
  · exact w150
  · exact w151
  · exact w152
  · exact w153
  · exact w155
  · exact w157
  · exact w160
  · exact w165
  · exact w170
  · exact w178
  · exact w190
  · exact w202
  · exact w216
  · exact w226
  · exact w245
  · exact w268
  · exact w290
  · exact w326
  · exact w400
  · exact w538

/-- the values `φ 0, …, φ 140` -/
def ph : List ℕ := [0, 1, 1, 2, 2, 4, 2, 6, 4, 6, 4, 10, 4, 12, 6, 8, 8, 16, 6, 18, 8, 12, 10, 22, 8, 20, 12, 18, 12,
    28, 8, 30, 16, 20, 16, 24, 12, 36, 18, 24, 16, 40, 12, 42, 20, 24, 22, 46, 16, 42, 20, 32, 24, 52,
    18, 40, 24, 36, 28, 58, 16, 60, 30, 36, 32, 48, 20, 66, 32, 44, 24, 70, 24, 72, 36, 40, 36, 60, 24,
    78, 32, 54, 40, 82, 24, 64, 42, 56, 40, 88, 24, 72, 44, 60, 46, 72, 32, 96, 42, 60, 40, 100, 32,
    102, 48, 48, 52, 106, 36, 108, 40, 72, 48, 112, 36, 88, 56, 72, 58, 96, 32, 110, 60, 80, 60, 100,
    36, 126, 64, 84, 48, 130, 40, 108, 66, 72, 64, 136, 44, 138, 48]

theorem ph_ok : UOK 0 ph := uchk_spec ph 0 (by decide +kernel)

def has (n c : ℕ) : Bool := ws.any (fun w => Nat.ble w.1 n && Nat.ble (c + 1) w.2)

theorem has_spec {n c : ℕ} (h : has n c = true) : ∃ t : P n, c < (directions t).card := by
  simp only [has, List.any_eq_true, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨w, hw, h1, h2⟩ := h
  obtain ⟨t, ht⟩ := W_mono h1 (ws_all w hw)
  exact ⟨t, by omega⟩

set_option maxRecDepth 100000 in
theorem hasD : ∀ n ∈ List.range 141, 4 ≤ n → has n (udl (fun x => x) ph n) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem hasH : ∀ n ∈ List.range 54, n = 7 ∨ 9 ≤ n →
    has n (udl (fun x => 2 * ((x + 1) / 2)) ph n) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem hasF : ∀ n ∈ List.range 820, 141 ≤ n →
    has n ((4 + (tn n - 1) * (2 * n - (tn n - 1) - 2)) / 4) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem tn_dec : ∀ n ∈ List.range 820, 69 ≤ tn n ∧ tn n ≤ 135 ∧ tn n ≤ tn (n + 1) := by decide +kernel

theorem tn_mono {a b : ℕ} (h : a ≤ b) (hb : b < 820) : tn a ≤ tn b := by
  induction b, h using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih => exact (ih (by omega)).trans (tn_dec b (List.mem_range.2 (by omega))).2.2

theorem has4 : W 4 4 := W_mono (by norm_num) (ws_all (4, 4) (by simp [ws]))
theorem has5 : W 5 6 := W_mono (by norm_num) (ws_all (5, 6) (by simp [ws]))
theorem has6 : W 6 8 := W_mono (by norm_num) (ws_all (6, 8) (by simp [ws]))
theorem has8 : W 8 14 := W_mono (by norm_num) (ws_all (8, 14) (by simp [ws]))

theorem witD {n : ℕ} (h1 : 4 ≤ n) (h2 : n ≤ 140) :
    ∃ t : P n, ∑ q ∈ Finset.range n, min (Nat.totient q) (n - q) < (directions t).card := by
  obtain ⟨t, ht⟩ := has_spec (hasD n (List.mem_range.2 (by omega)) h1)
  have := udl_spec (fun x => x) n 0 ph ph_ok (by simp [ph]; omega)
  simp only [Nat.zero_add] at this
  exact ⟨t, lt_of_le_of_lt this ht⟩

theorem witH {n : ℕ} (h1 : n = 7 ∨ 9 ≤ n) (h2 : n ≤ 53) :
    ∃ t : P n, ∑ q ∈ Finset.range n, min (Nat.totient q) (2 * ((n - q + 1) / 2)) < (directions t).card := by
  obtain ⟨t, ht⟩ := has_spec (hasH n (List.mem_range.2 (by omega)) h1)
  have := udl_spec (fun x => 2 * ((x + 1) / 2)) n 0 ph ph_ok (by simp [ph]; omega)
  simp only [Nat.zero_add] at this
  exact ⟨t, lt_of_le_of_lt this ht⟩

/-- the score bound is monotone in the number of moved rooks -/
theorem F_mono {n r r' : ℕ} (h : r ≤ r') (h' : r' + 1 ≤ n) :
    r * (2 * n - r - 2) ≤ r' * (2 * n - r' - 2) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le h'
  have e1 : 2 * (r + d + 1 + e) - r - 2 = r + 2 * d + 2 * e := by omega
  have e2 : 2 * (r + d + 1 + e) - (r + d) - 2 = r + d + 2 * e := by omega
  rw [e1, e2]; nlinarith

theorem witF {n r : ℕ} (h1 : 141 ≤ n) (h2 : n < 820) (hr : r ≤ tn n - 1) :
    ∃ t : P n, 4 + r * (2 * n - r - 2) < 4 * (directions t).card := by
  obtain ⟨t, ht⟩ := has_spec (hasF n (List.mem_range.2 h2) h1)
  have h3 := tn_dec n (List.mem_range.2 h2)
  have := F_mono (n := n) hr (by omega)
  exact ⟨t, by omega⟩

/-! ### The four small orders in which the half-turn bound is not enough -/

def code (d : ℕ × ℕ) : ℕ := d.1 * 16 + d.2

def codh (v : ℕ) : ℕ → List ℕ → List ℕ
  | _, [] => []
  | q, w :: l => code (direction q (Nat.dist v w)) :: codh v (q + 1) l

def cod : List ℕ → List ℕ
  | [] => []
  | v :: l => codh v 1 l ++ cod l

theorem codh_mem (v : ℕ) : ∀ (l : List ℕ) (q i : ℕ), i < l.length →
    code (direction (q + i) (Nat.dist v (nth l i))) ∈ codh v q l := by
  intro l
  induction l with
  | nil => intro q i h; simp at h
  | cons w l ih =>
    intro q i h
    cases i with
    | zero => simp [codh, nth]
    | succ i =>
      rw [codh, List.mem_cons]; right
      have := ih (q + 1) i (by simpa using h)
      rw [show q + (i + 1) = q + 1 + i by omega]; exact this

theorem cod_mem : ∀ (l : List ℕ) (i j : ℕ), i < j → j < l.length →
    code (direction (j - i) (Nat.dist (nth l i) (nth l j))) ∈ cod l := by
  intro l
  induction l with
  | nil => intro i j _ h; simp at h
  | cons w l ih =>
    intro i j hij h
    rw [cod, List.mem_append]
    obtain ⟨j, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    cases i with
    | zero =>
      left
      have := codh_mem w l 1 j (by simpa using h)
      rw [show j + 1 - 0 = 1 + j by omega]; exact this
    | succ i =>
      right
      have := ih i j (by omega) (by simpa using h)
      rw [show j + 1 - (i + 1) = j - i by omega]; exact this

theorem card_cod {n : ℕ} (hn : n ≤ 16) (s : P n) (l : List ℕ) (hl : l.length = n)
    (h : ∀ x : Fin n, (s x : ℕ) = nth l x) : (directions s).card ≤ cntNew (cod l) 0 := by
  rw [cntNew_zero]
  have hinj : Set.InjOn code (directions s : Set (ℕ × ℕ)) := by
    rintro ⟨a, b⟩ h1 ⟨a', b'⟩ h2 e
    have b1 := mem_dirs_bounds s h1
    have b2 := mem_dirs_bounds s h2
    simp only [code] at e
    simp only [Prod.mk.injEq]; omega
  rw [← Finset.card_image_of_injOn hinj]
  refine Finset.card_le_card fun c hc => ?_
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hc
  obtain ⟨x, y, hxy, rfl⟩ := (mem_dirs s d).1 hd
  have aux : ∀ x y : Fin n, (x : ℕ) < y → code (dr s x y) ∈ (cod l).toFinset := by
    intro x y hlt
    have := cod_mem l x y hlt (by rw [hl]; exact y.2)
    rw [List.mem_toFinset, dr, h, h]
    have e : Nat.dist (x : ℕ) y = y - x := by simp only [Nat.dist]; omega
    rw [e]; exact this
  rcases Nat.lt_trichotomy (x : ℕ) y with h1 | h1 | h1
  · exact aux x y h1
  · exact absurd (Fin.ext h1) hxy
  · rw [dr_comm]; exact aux y x h1

theorem nth_ofFn : ∀ {n : ℕ} (f : Fin n → ℕ) (x : Fin n), nth (List.ofFn f) x = f x := by
  intro n
  induction n with
  | zero => intro f x; exact x.elim0
  | succ n ih =>
    intro f x
    rw [List.ofFn_succ]
    refine Fin.cases ?_ (fun y => ?_) x
    · rfl
    · simp only [Fin.val_succ, nth]; exact ih (fun i => f i.succ) y

theorem distinct_ofFn {n : ℕ} (s : P n) : cntNew (List.ofFn (fun x => (s x : ℕ))) 0 = n := by
  rw [cntNew_zero, List.toFinset_card_of_nodup, List.length_ofFn]
  rw [List.nodup_ofFn]
  exact fun a b e => s.injective (Fin.ext e)

def okL (n c : ℕ) (l : List ℕ) : Bool := !(Nat.beq (cntNew l 0) n) || Nat.ble (cntNew (cod l) 0) c

theorem small_of {n c : ℕ} (hn : n ≤ 16) (s : P n) (h : okL n c (List.ofFn (fun x => (s x : ℕ))) = true) :
    (directions s).card ≤ c := by
  rw [okL, distinct_ofFn] at h
  have e : Nat.beq n n = true := by rw [Nat.beq_eq]
  rw [e] at h
  simp only [Bool.not_true, Bool.false_or, Nat.ble_eq] at h
  exact (card_cod hn s _ (by simp) (fun x => (nth_ofFn (fun y => (s y : ℕ)) x).symm)).trans h

theorem enum4 : ∀ a ∈ List.range 4, ∀ b ∈ List.range 4, okL 4 3 [a, b, 3 - b, 3 - a] = true := by
  decide +kernel
theorem enum5 : ∀ a ∈ List.range 5, ∀ b ∈ List.range 5, okL 5 5 [a, b, 2, 4 - b, 4 - a] = true := by
  decide +kernel
theorem enum6 : ∀ a ∈ List.range 6, ∀ b ∈ List.range 6, ∀ c ∈ List.range 6,
    okL 6 7 [a, b, c, 5 - c, 5 - b, 5 - a] = true := by decide +kernel
theorem enum8 : ∀ a ∈ List.range 8, ∀ b ∈ List.range 8, ∀ c ∈ List.range 8, ∀ d ∈ List.range 8,
    okL 8 13 [a, b, c, d, 7 - d, 7 - c, 7 - b, 7 - a] = true := by decide +kernel

theorem half_val {n : ℕ} {s : P n} (hs : Half s) (x y : Fin n) (h : (x : ℕ) + y + 1 = n) :
    (s y : ℕ) = n - 1 - s x := by
  have : y = Fin.rev x := by ext; rw [Fin.val_rev]; omega
  rw [this, hs, Fin.val_rev]; omega

theorem half4 (s : P 4) (hs : Half s) : (directions s).card ≤ 3 := by
  refine small_of (by norm_num) s ?_
  have e : List.ofFn (fun x => (s x : ℕ)) = [(s 0 : ℕ), s 1, 3 - s 1, 3 - s 0] := by
    simp only [List.ofFn_succ, List.ofFn_zero]
    rw [show (Fin.succ (Fin.succ 0) : Fin 4) = 2 from rfl]
    have h1 := half_val hs 1 2 rfl
    have h2 := half_val hs 0 3 rfl
    have e3 : (Fin.succ (Fin.succ (Fin.succ 0)) : Fin 4) = 3 := rfl
    simp only [e3]
    rw [h1, h2]; rfl
  rw [e]
  exact enum4 _ (List.mem_range.2 (s 0).2) _ (List.mem_range.2 (s 1).2)

theorem half5 (s : P 5) (hs : Half s) : (directions s).card ≤ 5 := by
  refine small_of (by norm_num) s ?_
  have h1 := half_val hs 1 3 rfl
  have h2 := half_val hs 0 4 rfl
  have h3 := half_val hs 2 2 rfl
  have h4 : (s 2 : ℕ) = 2 := by have := (s 2).2; omega
  have e : List.ofFn (fun x => (s x : ℕ)) = [(s 0 : ℕ), s 1, 2, 4 - s 1, 4 - s 0] := by
    have : List.ofFn (fun x => (s x : ℕ)) = [(s 0 : ℕ), s 1, s 2, s 3, s 4] := rfl
    rw [this, h1, h2, h4]
  rw [e]
  exact enum5 _ (List.mem_range.2 (s 0).2) _ (List.mem_range.2 (s 1).2)

theorem half6 (s : P 6) (hs : Half s) : (directions s).card ≤ 7 := by
  refine small_of (by norm_num) s ?_
  have h1 := half_val hs 2 3 rfl
  have h2 := half_val hs 1 4 rfl
  have h3 := half_val hs 0 5 rfl
  have e : List.ofFn (fun x => (s x : ℕ)) = [(s 0 : ℕ), s 1, s 2, 5 - s 2, 5 - s 1, 5 - s 0] := by
    have : List.ofFn (fun x => (s x : ℕ)) = [(s 0 : ℕ), s 1, s 2, s 3, s 4, s 5] := rfl
    rw [this, h1, h2, h3]
  rw [e]
  exact enum6 _ (List.mem_range.2 (s 0).2) _ (List.mem_range.2 (s 1).2) _ (List.mem_range.2 (s 2).2)

theorem half8 (s : P 8) (hs : Half s) : (directions s).card ≤ 13 := by
  refine small_of (by norm_num) s ?_
  have h1 := half_val hs 3 4 rfl
  have h2 := half_val hs 2 5 rfl
  have h3 := half_val hs 1 6 rfl
  have h4 := half_val hs 0 7 rfl
  have e : List.ofFn (fun x => (s x : ℕ)) =
      [(s 0 : ℕ), s 1, s 2, s 3, 7 - s 3, 7 - s 2, 7 - s 1, 7 - s 0] := by
    have : List.ofFn (fun x => (s x : ℕ)) = [(s 0 : ℕ), s 1, s 2, s 3, s 4, s 5, s 6, s 7] := rfl
    rw [this, h1, h2, h3, h4]
  rw [e]
  exact enum8 _ (List.mem_range.2 (s 0).2) _ (List.mem_range.2 (s 1).2) _ (List.mem_range.2 (s 2).2)
    _ (List.mem_range.2 (s 3).2)

/-! ### Symmetries -/

theorem dist_rev {n : ℕ} (x y : Fin n) : Nat.dist (Fin.rev x : ℕ) (Fin.rev y) = Nat.dist (x : ℕ) y := by
  have a1 := x.2; have a2 := y.2
  simp only [Nat.dist, Fin.val_rev]; omega

theorem dirs_eq_of {n : ℕ} {s t : P n} (f : Fin n ≃ Fin n) (h : ∀ x y, dr t (f x) (f y) = dr s x y) :
    directions t = directions s := by
  ext d
  rw [mem_dirs, mem_dirs]
  constructor
  · rintro ⟨x, y, hxy, e⟩
    refine ⟨f.symm x, f.symm y, fun e => hxy (f.symm.injective e), ?_⟩
    rw [← h, f.apply_symm_apply, f.apply_symm_apply]; exact e
  · rintro ⟨x, y, hxy, e⟩
    exact ⟨f x, f y, fun e => hxy (f.injective e), by rw [h]; exact e⟩

theorem dirs_rev_mul {n : ℕ} (s : P n) : directions ((Fin.revPerm : P n) * s) = directions s :=
  dirs_eq_of (Equiv.refl _) (fun x y => by
    simp only [dr, Equiv.refl_apply, Equiv.Perm.mul_apply, Fin.revPerm_apply, dist_rev])

theorem dirs_mul_rev {n : ℕ} (s : P n) : directions (s * (Fin.revPerm : P n)) = directions s :=
  dirs_eq_of (Fin.revPerm : P n) (fun x y => by
    simp only [dr, Equiv.Perm.mul_apply, Fin.revPerm_apply, dist_rev, Fin.rev_rev])

theorem dirs_inv {n : ℕ} (s : P n) : directions (s⁻¹ : P n) = directions s :=
  dirs_eq_of s (fun x y => by
    have e : ∀ x, (s⁻¹ : P n) (s x) = x := fun x => s.symm_apply_apply x
    simp only [dr, e]; exact direction_comm _ _)

theorem opt_of {n : ℕ} {s t : P n} (h : directions t = directions s) (hs : Opt s) : Opt t := by
  intro u; rw [h]; exact hs u

/-! ### No optimal placement is symmetric -/

theorem no_core {n : ℕ} (hn : 141 ≤ n) (s : P n) (ho : Opt s) (hs : Invo s) (l : Fin n) (hl : l ∈ J s)
    (hJ : ∀ x ∈ J s, (l : ℕ) ≤ (x : ℕ) ∧ (x : ℕ) + l + 1 ≤ n) : False := by
  have hl2 := l.2
  obtain ⟨B, hB⟩ : ∃ B, (l : ℕ) + B + 1 = n := ⟨n - 1 - l, by omega⟩
  have h1 := invo_ineq (by omega) s ho hs l B hB hl (fun x hx => by have := hJ x hx; omega)
  have hr : (J s).card ≤ B + 1 := by
    have hsub : (J s).image Fin.val ⊆ Finset.Ico (l : ℕ) n := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
      exact Finset.mem_Ico.2 ⟨(hJ x hx).1, x.2⟩
    have h2 := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ Fin.val_injective, Nat.card_Ico] at h2
    omega
  have h3 := score_bound (by omega) s hs
  have fin : (∃ t : P n, 4 + (J s).card * (2 * n - (J s).card - 2) < 4 * (directions t).card) → False := by
    rintro ⟨t, ht⟩
    have := ho t
    omega
  apply fin
  rcases Nat.lt_or_ge n 820 with h | h
  · refine witF hn h ?_
    have t1 := tn_dec n (List.mem_range.2 h)
    rcases invo_small (by omega) hr h1 with h4 | h4
    · have := tn_mono (show B + 1 ≤ n by omega) h
      omega
    · omega
  · refine fam_big n _ h ?_
    rcases Nat.lt_or_ge B 4000 with h4 | h4
    · rcases invo_mid h4 hr h1 with h5 | h5 <;> omega
    · have := invo_big h4 hr h1
      omega

theorem no_invo {n : ℕ} (hn : 4 ≤ n) (s : P n) (ho : Opt s) (hs : Invo s) : False := by
  rcases Nat.lt_or_ge 140 n with h | h
  · rcases Finset.eq_empty_or_nonempty (J s) with he | he
    · have h3 := score_bound (by omega) s hs
      obtain ⟨t, ht⟩ : ∃ t : P n, 1 < (directions t).card := by
        obtain ⟨t, ht⟩ := W_mono (show 4 ≤ n by omega) has4
        exact ⟨t, by omega⟩
      have := ho t
      rw [he, Finset.card_empty, Nat.zero_mul] at h3
      omega
    · have hm1 := (J s).min'_mem he
      have hm2 := (J s).max'_mem he
      set a := (J s).min' he with ha
      set b := (J s).max' he with hb
      have ha' : ∀ x ∈ J s, (a : ℕ) ≤ x := fun x hx => Fin.le_def.1 ((J s).min'_le x hx)
      have hb' : ∀ x ∈ J s, (x : ℕ) ≤ b := fun x hx => Fin.le_def.1 ((J s).le_max' x hx)
      have hb2 := b.2
      rcases Nat.lt_or_ge ((a : ℕ) + b) n with h1 | h1
      · exact no_core h s ho hs a hm1 (fun x hx => ⟨ha' x hx, by have := hb' x hx; omega⟩)
      · set t : P n := (Fin.revPerm : P n) * s * (Fin.revPerm : P n) with ht
        have tv : ∀ x, t x = Fin.rev (s (Fin.rev x)) := fun x => by simp [ht]
        have htd : directions t = directions s := by rw [ht, dirs_mul_rev, dirs_rev_mul]
        have htJ : ∀ x, x ∈ J t ↔ Fin.rev x ∈ J s := by
          intro x
          rw [mem_J, mem_J, tv, not_iff_not]
          constructor
          · intro e
            have e2 := congrArg Fin.rev e
            rwa [Fin.rev_rev] at e2
          · intro e; rw [e, Fin.rev_rev]
        refine no_core h t (opt_of htd ho) (fun x => by rw [tv, tv, Fin.rev_rev, hs, Fin.rev_rev])
          (Fin.rev b) ((htJ _).2 (by rw [Fin.rev_rev]; exact hm2)) (fun x hx => ?_)
        have h2 := (htJ x).1 hx
        have h3 := ha' _ h2
        have h4 := hb' _ h2
        have h5 := x.2
        rw [Fin.val_rev] at h3 h4 ⊢
        omega
  · obtain ⟨t, ht⟩ := witD hn h
    have h1 := ho t
    have h2 := invo_card s hs
    omega

theorem no_half {n : ℕ} (hn : 4 ≤ n) (s : P n) (ho : Opt s) (hs : Half s) : False := by
  rcases Nat.lt_or_ge n 54 with h | h
  · by_cases h7 : n = 7 ∨ 9 ≤ n
    · obtain ⟨t, ht⟩ := witH h7 (by omega)
      have h1 := ho t
      have h2 := half_card s hs
      omega
    · have : n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 8 := by omega
      rcases this with rfl | rfl | rfl | rfl
      · obtain ⟨t, ht⟩ := has4; have := ho t; have := half4 s hs; omega
      · obtain ⟨t, ht⟩ := has5; have := ho t; have := half5 s hs; omega
      · obtain ⟨t, ht⟩ := has6; have := ho t; have := half6 s hs; omega
      · obtain ⟨t, ht⟩ := has8; have := ho t; have := half8 s hs; omega
  · have h1 := half_ineq (by omega) s ho hs
    rcases Nat.lt_or_ge 4000 n with h2 | h2
    · exact half_big h2 h1
    · exact half_mid h h2 h1

/-! ### Counting the classes -/

abbrev R (n : ℕ) : P n := Fin.revPerm

theorem RR (n : ℕ) : R n * R n = 1 := by ext x; simp [R]

theorem R_ne {n : ℕ} (hn : 2 ≤ n) : R n ≠ 1 := by
  intro e
  have := congrArg (fun f : P n => ((f ⟨0, by omega⟩ : Fin n) : ℕ)) e
  simp [R, Fin.val_rev] at this
  omega

def im {n : ℕ} (s : P n) (t : Bool × Bool × Bool) : P n :=
  (if t.2.1 then R n else 1) * (if t.1 then s⁻¹ else s) * (if t.2.2 then R n else 1)

theorem images_eq {n : ℕ} (s : P n) : images s = Finset.univ.image (im s) := rfl

theorem mem_im {n : ℕ} (s x : P n) : x ∈ images s ↔ ∃ t, im s t = x := by
  rw [images_eq]; simp only [Finset.mem_image, Finset.mem_univ, true_and]

theorem half_iff {n : ℕ} (s : P n) (h : R n * s = s * R n) : Half s := by
  intro x
  have := congrArg (fun f : P n => f x) h
  simpa [R] using this.symm

theorem opt_im {n : ℕ} {s : P n} (t : Bool × Bool × Bool) : directions (im s t) = directions s := by
  obtain ⟨a, b, c⟩ := t
  cases a <;> cases b <;> cases c <;>
    simp [im, R, dirs_mul_rev, dirs_rev_mul, dirs_inv]

theorem im_inj {n : ℕ} (hn : 4 ≤ n) (s : P n) (ho : Opt s) : Function.Injective (im s) := by
  have hR := R_ne (show 2 ≤ n by omega)
  have hRR := RR n
  have hRi : (R n)⁻¹ = R n := inv_eq_of_mul_eq_one_right hRR
  have hRR' : ∀ x : P n, R n * (R n * x) = x := fun x => by rw [← mul_assoc, hRR, one_mul]
  have A1 : R n * s ≠ s := fun e => hR (mul_eq_right.1 e)
  have A2 : s * R n ≠ s := fun e => hR (mul_eq_left.1 e)
  have A3 : R n * s * R n ≠ s := fun e => no_half hn s ho (half_iff s (by
    have := congrArg (fun x => x * R n) e
    simpa [mul_assoc, hRR] using this))
  have B0 : s⁻¹ ≠ s := fun e => no_invo hn s ho (fun x => by
    have := congrArg (fun f : P n => f (s x)) e
    simpa using this.symm)
  have B3 : s⁻¹ ≠ R n * s * R n := fun e => no_invo hn (s * R n) (opt_of (dirs_mul_rev s) ho) (fun x => by
    have h1 : (s * R n) * (s * R n) = 1 := by
      have : s * (R n * s * R n) = 1 := by rw [← e, mul_inv_cancel]
      simpa [mul_assoc] using this
    have := congrArg (fun f : P n => f x) h1
    simpa using this)
  have comm : s * s = R n → False := fun e => no_half hn s ho (half_iff s (by rw [← e, mul_assoc]))
  have B1 : s⁻¹ ≠ R n * s := fun e => comm (by
    have h1 : R n * (s * s) = 1 := by rw [← mul_assoc, ← e, inv_mul_cancel]
    have := congrArg (fun x => R n * x) h1
    simpa [hRR'] using this)
  have B2 : s⁻¹ ≠ s * R n := fun e => comm (by
    have h1 : s * s * R n = 1 := by rw [mul_assoc, ← e, mul_inv_cancel]
    have := congrArg (fun x => x * R n) h1
    simpa [mul_assoc, hRR] using this)
  have key : ∀ b c : Bool, (if b then R n else 1) * s * (if c then R n else 1) = s → b = false ∧ c = false := by
    intro b c h
    cases b <;> cases c <;> simp at h ⊢
    · exact hR h
    · exact hR h
    · exact A3 h
  have key2 : ∀ b c : Bool, (if b then R n else 1) * s * (if c then R n else 1) ≠ s⁻¹ := by
    intro b c h
    cases b <;> cases c <;> simp at h
    · exact B0 h.symm
    · exact B2 h.symm
    · exact B1 h.symm
    · exact B3 h.symm
  have qx : ∀ b b' : Bool, (if b then R n else 1) * (if b' then R n else 1) =
      (if xor b b' then R n else 1) := by
    intro b b'; cases b <;> cases b' <;> simp [hRR]
  have q2 : ∀ b : Bool, (if b then R n else 1) * (if b then R n else 1) = 1 := by
    intro b; cases b <;> simp [hRR]
  have conj : ∀ (x y : P n) (b c b' c' : Bool),
      (if b then R n else 1) * x * (if c then R n else 1) =
        (if b' then R n else 1) * y * (if c' then R n else 1) →
      (if xor b' b then R n else 1) * x * (if xor c c' then R n else 1) = y := by
    intro x y b c b' c' e
    rw [← qx, ← qx]
    calc _ = (if b' then R n else 1) * ((if b then R n else 1) * x * (if c then R n else 1)) *
          (if c' then R n else 1) := by simp only [mul_assoc]
      _ = ((if b' then R n else 1) * (if b' then R n else 1)) * y *
          ((if c' then R n else 1) * (if c' then R n else 1)) := by rw [e]; simp only [mul_assoc]
      _ = y := by rw [q2, q2, one_mul, mul_one]
  have qi : ∀ b : Bool, (if b then R n else 1)⁻¹ = (if b then R n else 1) := by
    intro b; cases b <;> simp [hRi]
  have xf : ∀ b b' : Bool, xor b b' = false → b = b' := by decide
  rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ e
  cases a <;> cases a'
  · obtain ⟨h1, h2⟩ := key _ _ (conj s s b c b' c' (by simpa only [im, Bool.false_eq_true, if_false] using e))
    rw [xf _ _ h1, xf _ _ h2]
  · exact absurd (conj s s⁻¹ b c b' c' (by simpa only [im, Bool.false_eq_true, if_false, if_true] using e)) (key2 _ _)
  · exact absurd (conj s s⁻¹ b' c' b c
      (by simpa only [im, Bool.false_eq_true, if_false, if_true] using e.symm)) (key2 _ _)
  · have e' := congrArg (fun x => x⁻¹) e
    simp only [im, if_true, mul_inv_rev, inv_inv, qi, ← mul_assoc] at e'
    obtain ⟨h1, h2⟩ := key _ _ (conj s s c b c' b' e')
    rw [xf _ _ h1, xf _ _ h2]

theorem step_l {n : ℕ} {s x : P n} (h : x ∈ images s) : R n * x ∈ images s := by
  obtain ⟨⟨a, b, c⟩, rfl⟩ := (mem_im s x).1 h
  refine (mem_im s _).2 ⟨(a, !b, c), ?_⟩
  cases b <;> simp [im, ← mul_assoc, RR]

theorem step_r {n : ℕ} {s x : P n} (h : x ∈ images s) : x * R n ∈ images s := by
  obtain ⟨⟨a, b, c⟩, rfl⟩ := (mem_im s x).1 h
  refine (mem_im s _).2 ⟨(a, b, !c), ?_⟩
  cases c <;> simp [im, mul_assoc, RR]

theorem step_i {n : ℕ} {s x : P n} (h : x ∈ images s) : x⁻¹ ∈ images s := by
  have hRi : (R n)⁻¹ = R n := inv_eq_of_mul_eq_one_right (RR n)
  obtain ⟨⟨a, b, c⟩, rfl⟩ := (mem_im s x).1 h
  refine (mem_im s _).2 ⟨(!a, c, b), ?_⟩
  cases a <;> cases b <;> cases c <;> simp [im, mul_assoc, hRi]

theorem self_mem {n : ℕ} (s : P n) : s ∈ images s := (mem_im s s).2 ⟨(false, false, false), by simp [im]⟩

theorem im_mem {n : ℕ} {s x : P n} (h : x ∈ images s) (t : Bool × Bool × Bool) : im x t ∈ images s := by
  obtain ⟨a, b, c⟩ := t
  have h1 : (if a then x⁻¹ else x) ∈ images s := by
    cases a
    · simpa using h
    · simpa using step_i h
  have h2 : (if b then R n else 1) * (if a then x⁻¹ else x) ∈ images s := by
    cases b
    · simpa using h1
    · simpa using step_l h1
  cases c
  · simpa [im] using h2
  · simpa [im] using step_r h2

theorem sub_of_mem {n : ℕ} {s x : P n} (h : x ∈ images s) : images x ⊆ images s := by
  intro y hy
  obtain ⟨t, rfl⟩ := (mem_im x y).1 hy
  exact im_mem h t

theorem mem_symm {n : ℕ} {s x : P n} (h : x ∈ images s) : s ∈ images x := by
  have hRR' : ∀ x : P n, R n * (R n * x) = x := fun x => by rw [← mul_assoc, RR, one_mul]
  have hRi : (R n)⁻¹ = R n := inv_eq_of_mul_eq_one_right (RR n)
  obtain ⟨⟨a, b, c⟩, rfl⟩ := (mem_im s x).1 h
  cases a
  · refine (mem_im _ _).2 ⟨(false, b, c), ?_⟩
    cases b <;> cases c <;> simp [im, mul_assoc, hRR', RR]
  · refine (mem_im _ _).2 ⟨(true, c, b), ?_⟩
    cases b <;> cases c <;> simp [im, mul_assoc, hRR', RR, hRi]

theorem images_eq_of_mem {n : ℕ} {s x : P n} (h : x ∈ images s) : images x = images s :=
  Finset.Subset.antisymm (sub_of_mem h) (sub_of_mem (mem_symm h))

theorem mem_opt {n : ℕ} (s : P n) : s ∈ optimal n ↔ Opt s := by
  rw [optimal, Finset.mem_filter]
  constructor
  · rintro ⟨_, h⟩ t
    rw [h]
    exact Finset.le_sup (f := fun s : P n => (directions s).card) (Finset.mem_univ t)
  · intro h
    refine ⟨Finset.mem_univ _, le_antisymm ?_ ?_⟩
    · exact Finset.le_sup (f := fun s : P n => (directions s).card) (Finset.mem_univ s)
    · exact Finset.sup_le fun t _ => h t

theorem count {n : ℕ} (hn : 4 ≤ n) : A321532 n = A321534 n * 8 := by
  rw [A321532, A321534, Finset.card_eq_sum_card_image images (optimal n)]
  rw [Finset.sum_const_nat]
  intro c hc
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hc
  have ho := (mem_opt s).1 hs
  have e : (optimal n).filter (fun a => images a = images s) = images s := by
    ext a
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨_, h⟩; rw [← h]; exact self_mem a
    · intro h
      refine ⟨(mem_opt a).2 ?_, images_eq_of_mem h⟩
      obtain ⟨t, rfl⟩ := (mem_im s a).1 h
      exact opt_of (opt_im t) ho
  rw [e, images_eq, Finset.card_image_of_injective _ (im_inj hn s ho)]
  rfl

end Rk

theorem OMA.solution : type_of% @OMA.S_oeis_a321534_c2.main := by
  intro n hn
  rw [Rk.count hn]
  push_cast
  ring
