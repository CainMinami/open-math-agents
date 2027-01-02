import OMAStatements.S_mo_306694_c2
import Mathlib

open OMA.S_mo_306694_c2

namespace OMA.P_mo_306694_c2

instance decHasLength (a b n : ℕ) : Decidable (HasLength a b n) := by
  unfold HasLength; infer_instance

theorem trajZero (a b : ℕ) : traj a b 0 = b := rfl

theorem trajSucc (a b i : ℕ) : traj a b (i + 1) = a % traj a b i :=
  Function.iterate_succ_apply' _ _ _

theorem trajShift (a b i : ℕ) : traj a b (i + 1) = traj a (a % b) i :=
  Function.iterate_succ_apply _ _ _

/-- The feature named in the answer on the source page: a divisor of a + 1 steps down by one. -/
theorem modFeature (a b : ℕ) (hb : 1 < b) (h : b ∣ a + 1) : a % b = b - 1 := by
  obtain ⟨k, hk⟩ := h
  have hk1 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · simp [h0] at hk
    · exact h0
  have hsplit : b * k = b * (k - 1) + b := by
    have hk2 : k = (k - 1) + 1 := by omega
    calc b * k = b * ((k - 1) + 1) := by rw [← hk2]
      _ = b * (k - 1) + b := by ring
  have hform : a = b * (k - 1) + (b - 1) := by omega
  rw [hform, Nat.mul_add_mod]
  exact Nat.mod_eq_of_lt (by omega)

/-- While no term has divided a, the terms strictly decrease. -/
theorem trajDecr (a b n : ℕ) (hb : 0 < b) (h : HasLength a b n) :
    ∀ i < n, 0 < traj a b i ∧ traj a b i + i ≤ b := by
  intro i
  induction i with
  | zero => intro _; exact ⟨by simpa [trajZero] using hb, by simp [trajZero]⟩
  | succ i ih =>
    intro hi
    obtain ⟨hpos, hle⟩ := ih (by omega)
    have hnd : ¬ traj a b i ∣ a := h.2.2 i (by omega)
    have hlt : a % traj a b i < traj a b i := Nat.mod_lt _ hpos
    have hne : a % traj a b i ≠ 0 := fun hc => hnd (Nat.dvd_of_mod_eq_zero hc)
    rw [trajSucc]
    exact ⟨by omega, by omega⟩

theorem lowBound (a b n : ℕ) (hb : 0 < b) (hba : b < a) (h : HasLength a b n) : n + 1 ≤ a := by
  have hn : 1 ≤ n := h.1
  obtain ⟨hpos, hle⟩ := trajDecr a b n hb h (n - 1) (by omega)
  omega

/-- Dropping the first term of a chain of length n + 1 leaves a chain of length n. -/
theorem prefixStep (a b n : ℕ) (hb : 0 < b) (hba : b < a) (hn : 1 ≤ n)
    (h : HasLength a b (n + 1)) :
    0 < a % b ∧ a % b < a ∧ HasLength a (a % b) n := by
  have hnd : ¬ b ∣ a := by
    have h0 := h.2.2 0 (by omega)
    simpa [trajZero] using h0
  have hne : a % b ≠ 0 := fun hc => hnd (Nat.dvd_of_mod_eq_zero hc)
  have hlt : a % b < b := Nat.mod_lt _ hb
  refine ⟨by omega, by omega, hn, ?_, ?_⟩
  · have h2 := h.2.1
    simp only [Nat.add_sub_cancel] at h2
    have hshift : traj a (a % b) (n - 1) = traj a b n := by
      rw [← trajShift]
      congr 1
      omega
    rw [hshift]
    exact h2
  · intro i hi
    rw [(trajShift a b i).symm]
    exact h.2.2 (i + 1) (by omega)

/-- If every k up to m divides a + 1, the chain from m is m, m-1, ..., 1, of length exactly m. -/
theorem descent (a m : ℕ) (hm : 1 ≤ m) (hdvd : ∀ k, 1 ≤ k → k ≤ m → k ∣ a + 1) :
    HasLength a m m := by
  have hchain : ∀ i ≤ m - 1, traj a m i = m - i := by
    intro i
    induction i with
    | zero => intro _; simp [trajZero]
    | succ i ih =>
      intro hi
      have hprev : traj a m i = m - i := ih (by omega)
      rw [trajSucc, hprev]
      have h1 : 1 < m - i := by omega
      have h2 : (m - i) ∣ a + 1 := hdvd (m - i) (by omega) (by omega)
      rw [modFeature a (m - i) h1 h2]
      omega
  refine ⟨hm, ?_, ?_⟩
  · rw [hchain (m - 1) (le_refl _)]
    have hone : m - (m - 1) = 1 := by omega
    rw [hone]
    exact one_dvd a
  · intro i hi
    rw [hchain i (by omega)]
    intro hc
    have h2 : (m - i) ∣ a + 1 := hdvd (m - i) (by omega) (by omega)
    have h3 : (m - i) ∣ 1 := (Nat.dvd_add_right hc).mp h2
    have h4 := Nat.le_of_dvd one_pos h3
    omega

theorem existsChain (m : ℕ) (hm : 1 ≤ m) :
    ∃ a b : ℕ, 0 < b ∧ b < a ∧ HasLength a b m := by
  rcases Nat.lt_or_ge m 2 with hlt | hge
  · refine ⟨2, 1, one_pos, by omega, ?_⟩
    have hm1 : m = 1 := by omega
    subst hm1
    exact ⟨le_refl 1, by simp [trajZero], by omega⟩
  · refine ⟨2 * Nat.factorial m - 1, m, by omega, ?_, ?_⟩
    · have h1 : m ≤ Nat.factorial m := Nat.self_le_factorial m
      omega
    · refine descent _ m hm ?_
      intro k hk1 hkm
      have hpos : 0 < Nat.factorial m := Nat.factorial_pos m
      have hsum : 2 * Nat.factorial m - 1 + 1 = 2 * Nat.factorial m := by omega
      rw [hsum]
      exact Dvd.dvd.mul_left (Nat.dvd_factorial hk1 hkm) 2

-- The earlier edition's own conjunct, restored and proved here, not assumed. Its upstream proof is
-- one kernel decide over all j; the same method is used below, split into three lemmas to
-- match the shape of the later records. The records 3, 5, 11, 11, 19 and 2, 3, 4, 7, 12 are the
-- post's own data and the earlier edition's result; nothing about them is claimed as new.
set_option maxRecDepth 4000000 in
theorem parWit : ∀ j : Fin 5,
    0 < recB j ∧ recB j < recA j ∧ HasLength (recA j) (recB j) ((j : ℕ) + 2) := by
  decide +kernel

set_option maxRecDepth 4000000 in
theorem parMinB : ∀ j : Fin 5, ∀ b < recB j, 0 < b → ¬ HasLength (recA j) b ((j : ℕ) + 2) := by
  decide +kernel

set_option maxRecDepth 4000000 in
theorem parMinA : ∀ j : Fin 5, ∀ a < recA j, ∀ b < a, 0 < b → ¬ HasLength a b ((j : ℕ) + 2) := by
  decide +kernel

set_option maxRecDepth 4000000 in
theorem keyWit : ∀ j : Fin 6,
    0 < recB2 j ∧ recB2 j < recA2 j ∧ HasLength (recA2 j) (recB2 j) ((j : ℕ) + 7) := by
  decide +kernel

set_option maxRecDepth 4000000 in
theorem keyMinB : ∀ j : Fin 6, ∀ b < recB2 j, 0 < b → ¬ HasLength (recA2 j) b ((j : ℕ) + 7) := by
  decide +kernel

set_option maxRecDepth 4000000 in
theorem keyMinA : ∀ j : Fin 6, ∀ a < recA2 j, ∀ b < a, 0 < b → ¬ HasLength a b ((j : ℕ) + 7) := by
  decide +kernel

theorem unit1 : HasLength 2 1 1 := by decide

theorem unit2 : HasLength 1 1 1 := by decide

end OMA.P_mo_306694_c2

theorem OMA.solution : type_of% @OMA.S_mo_306694_c2.main := by
  refine ⟨fun j => ⟨⟨⟨_, (OMA.P_mo_306694_c2.parWit j).1,
      (OMA.P_mo_306694_c2.parWit j).2.1, (OMA.P_mo_306694_c2.parWit j).2.2⟩, ?_⟩,
    ⟨⟨(OMA.P_mo_306694_c2.parWit j).1, (OMA.P_mo_306694_c2.parWit j).2.1,
      (OMA.P_mo_306694_c2.parWit j).2.2⟩, ?_⟩⟩, fun j => ⟨⟨⟨_, (OMA.P_mo_306694_c2.keyWit j).1,
      (OMA.P_mo_306694_c2.keyWit j).2.1, (OMA.P_mo_306694_c2.keyWit j).2.2⟩, ?_⟩,
    ⟨⟨(OMA.P_mo_306694_c2.keyWit j).1, (OMA.P_mo_306694_c2.keyWit j).2.1,
      (OMA.P_mo_306694_c2.keyWit j).2.2⟩, ?_⟩⟩, ⟨⟨⟨1, one_pos, by omega,
      OMA.P_mo_306694_c2.unit1⟩, ?_⟩, ⟨⟨one_pos, by omega, OMA.P_mo_306694_c2.unit1⟩, ?_⟩⟩,
    ⟨⟨⟨1, one_pos, le_refl 1, OMA.P_mo_306694_c2.unit2⟩, ?_⟩,
      ⟨⟨one_pos, le_refl 1, OMA.P_mo_306694_c2.unit2⟩, ?_⟩⟩, ?_,
    fun a b n hb hba hL => OMA.P_mo_306694_c2.lowBound a b n hb hba hL,
    fun a b hb hd => OMA.P_mo_306694_c2.modFeature a b hb hd,
    fun a m hm hd => OMA.P_mo_306694_c2.descent a m hm hd,
    fun m hm => OMA.P_mo_306694_c2.existsChain m hm⟩
  · rintro a ⟨b, hb0, hba, hL⟩
    by_contra hc
    exact OMA.P_mo_306694_c2.parMinA j a (by omega) b hba hb0 hL
  · rintro b ⟨hb0, hba, hL⟩
    by_contra hc
    exact OMA.P_mo_306694_c2.parMinB j b (by omega) hb0 hL
  · rintro a ⟨b, hb0, hba, hL⟩
    by_contra hc
    exact OMA.P_mo_306694_c2.keyMinA j a (by omega) b hba hb0 hL
  · rintro b ⟨hb0, hba, hL⟩
    by_contra hc
    exact OMA.P_mo_306694_c2.keyMinB j b (by omega) hb0 hL
  · rintro a ⟨b, hb0, hba, _⟩
    omega
  · rintro b ⟨hb0, hba, _⟩
    omega
  · rintro a ⟨b, hb0, hba, _⟩
    omega
  · rintro b ⟨hb0, hba, _⟩
    omega
  · rintro n hn a ⟨b, hb0, hba, hL⟩
    obtain ⟨h1, h2, h3⟩ := OMA.P_mo_306694_c2.prefixStep a b n hb0 hba hn hL
    exact ⟨a % b, h1, h2, h3⟩
