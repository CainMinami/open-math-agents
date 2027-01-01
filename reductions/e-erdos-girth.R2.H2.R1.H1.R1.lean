import OMAReductions.R_e_erdos_girth_R2_H2_R1
import Mathlib

-- Reduction e-erdos-girth.R2.H2.R1.H1.R1 of step e-erdos-girth.R2.H2.R1.H1
-- Credit: @qixingyiguan

namespace OMA.R_e_erdos_girth_R2_H2_R1_H1_R1

open SimpleGraph
open scoped Classical

theorem scale {k n D B q e : ℕ} (hk : 0 < k) (hD : 0 < D) (hB : 0 < B)
    (hn : n ≤ D * q ^ k) (he : q ^ (k + 1) ≤ B * e) :
    (1 / ((D : ℝ) ^ (1 + 1 / (k : ℝ)) * B)) * (n : ℝ) ^ (1 + 1 / (k : ℝ)) ≤ (e : ℝ) := by
  let r := 1 + 1 / (k : ℝ)
  have hk' : (k : ℝ) ≠ 0 := by positivity
  have hkr : (k : ℝ) * r = ((k + 1 : ℕ) : ℝ) := by
    unfold r
    push_cast
    field_simp
  have hq : ((q : ℝ) ^ k) ^ r = (q : ℝ) ^ (k + 1) := by
    rw [← Real.rpow_natCast_mul (by positivity : (0 : ℝ) ≤ q), hkr, Real.rpow_natCast]
  have dn : (n : ℝ) ≤ (D : ℝ) * q ^ k := by exact_mod_cast hn
  have de : (q : ℝ) ^ (k + 1) ≤ (B : ℝ) * e := by exact_mod_cast he
  change 1 / ((D : ℝ) ^ r * B) * (n : ℝ) ^ r ≤ _
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
  calc
    _ ≤ ((D : ℝ) * q ^ k) ^ r := Real.rpow_le_rpow (by positivity) dn (by unfold r; positivity)
    _ = (D : ℝ) ^ r * (q : ℝ) ^ (k + 1) := by
      rw [Real.mul_rpow (by positivity) (by positivity), hq]
    _ ≤ (D : ℝ) ^ r * (B * (e : ℝ)) := mul_le_mul_of_nonneg_left de (by positivity)
    _ = _ := by ring

theorem bracket {k B M n : ℕ} (hk : 0 < k) (hB : 0 < B) (hn : (2 ^ k) ^ M * B ≤ n) :
    ∃ m ≥ M, B * (2 ^ m) ^ k ≤ n ∧ n ≤ (B * 2 ^ k) * (2 ^ m) ^ k := by
  have hb : 1 < (2 : ℕ) ^ k := one_lt_pow₀ (by decide) hk.ne'
  have hp := (Nat.le_div_iff_mul_le hB).mpr hn
  have hz : n / B ≠ 0 := (lt_of_lt_of_le (by positivity) hp).ne'
  let m := Nat.log (2 ^ k) (n / B)
  have eq : (2 ^ k : ℕ) ^ m = (2 ^ m) ^ k := by rw [← pow_mul, Nat.mul_comm k m, pow_mul]
  refine ⟨m, (Nat.le_log_iff_pow_le hb hz).mpr hp, ?_, ?_⟩
  · rw [← eq, Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le hB).mp (Nat.pow_log_le_self _ hz)
  · have ht : n < (2 ^ k) ^ m.succ * B :=
      (Nat.div_lt_iff_lt_mul hB).mp (Nat.lt_pow_succ_log_self hb _)
    rw [pow_succ, eq] at ht
    exact ht.le.trans_eq (by ring)

def H1 : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∃ B C M : ℕ, 0 < B ∧ ∀ m ≥ M, ∃ v : ℕ, v ≤ B * (2 ^ m) ^ k ∧
    ∃ G : SimpleGraph (Fin v),
    {F : Finset (Sym2 (Fin v)) | ∃ (a : Fin v) (w : G.Walk a a),
      w.IsCycle ∧ Even w.length ∧ w.length ≤ 2 * k ∧ w.edges.toFinset = F}.ncard ≤ C * G.edgeSet.ncard ∧
    (2 ^ m) ^ (k + 1) ≤ B * G.edgeSet.ncard

def H2 : Prop :=
  ∀ k v n : ℕ, v ≤ n → ∀ G : SimpleGraph (Fin v), ∃ H : SimpleGraph (Fin n),
    G.edgeSet.ncard = H.edgeSet.ncard ∧
    {F : Finset (Sym2 (Fin n)) | ∃ (a : Fin n) (w : H.Walk a a),
      w.IsCycle ∧ Even w.length ∧ w.length ≤ 2 * k ∧ w.edges.toFinset = F}.ncard ≤
    {F : Finset (Sym2 (Fin v)) | ∃ (a : Fin v) (w : G.Walk a a),
      w.IsCycle ∧ Even w.length ∧ w.length ≤ 2 * k ∧ w.edges.toFinset = F}.ncard

theorem main : H1 → H2 → OMA.R_e_erdos_girth_R2_H2_R1.H1 := by
  intro construct pad k hk
  by_cases h : k = 1
  · subst k
    refine ⟨1 / ((1 : ℝ) ^ (1 + 1 / (1 : ℝ)) * 4), by positivity, 0, 3, ?_⟩
    intro n hn
    let G : SimpleGraph (Fin n) := ⊤
    refine ⟨G, ?_, ?_⟩
    · have hnone : {F : Finset (Sym2 (Fin n)) | ∃ (a : Fin n) (w : G.Walk a a),
      w.IsCycle ∧ Even w.length ∧ w.length ≤ 2 * 1 ∧ w.edges.toFinset = F} = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        rintro F ⟨a, w, hw, _, hl, _⟩
        have := hw.three_le_length
        omega
      rw [hnone, Set.ncard_empty]
      exact Nat.zero_le _
    · have hcard : G.edgeSet.ncard = n.choose 2 := by
        change (⊤ : SimpleGraph (Fin n)).edgeSet.ncard = _
        rw [Set.ncard_eq_toFinset_card']
        exact (card_edgeFinset_top_eq_card_choose_two (V := Fin n)).trans (by simp)
      have he : n ^ (1 + 1) ≤ 4 * G.edgeSet.ncard := by
        rw [hcard, Nat.choose_two_right]
        have hd : n * (n - 1) ≤ 2 * (n * (n - 1) / 2) + 1 := by omega
        have hm : n * (n - 1) + n = n * n := by
          simpa [Nat.mul_add] using congrArg (n * ·) (Nat.sub_add_cancel (show 1 ≤ n by omega))
        change n ^ 2 ≤ _
        nlinarith [Nat.mul_le_mul_left n (show 3 ≤ n from hn)]
      simpa using scale (k := 1) (n := n) (D := 1) (by decide) (by decide)
        (by decide) (by simp) he
  obtain ⟨B, C, M, hB, build⟩ := construct k (by omega)
  let D := B * 2 ^ k
  have hD : 0 < D := by unfold D; positivity
  refine ⟨1 / ((D : ℝ) ^ (1 + 1 / (k : ℝ)) * B), by positivity, C, (2 ^ k) ^ M * B, ?_⟩
  intro n hn
  obtain ⟨m, hm, lo, hi⟩ := bracket hk hB hn
  obtain ⟨v, hv, G, hc, he⟩ := build m hm
  obtain ⟨H, hE, ht⟩ := pad k v n (hv.trans lo) G
  rw [hE] at hc he
  exact ⟨H, ht.trans hc, scale hk hD hB hi he⟩

end OMA.R_e_erdos_girth_R2_H2_R1_H1_R1
