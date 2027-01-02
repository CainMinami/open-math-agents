import OMAReductions.R_mo_441440_R1_H2_R1_H2_R1_H1_R1
import Mathlib

/-!
Step mo-441440.R1.H2.R1.H2.R1.H1.R1.H1
Credit: @Nocitule

`X = 450` works for the whole window.
-/

namespace P_mo_441440_R1_H2_R1_H2_R1_H1_R1_H1

/-- `30!` -/
def F0 : ℕ := 0xd13f6370f96865df5dd54000000

set_option maxRecDepth 50000 in
lemma F0_eq : F0 = (30).factorial := by decide +kernel

/-- Primality below `961`. -/
def isp (n : ℕ) : Bool := cond (Nat.ble n 30) (Nat.ble 2 n && Nat.beq n.minFac n) (Nat.beq (Nat.gcd F0 n) 1)

lemma isp_iff {n : ℕ} (hn : n < 961) : isp n = true ↔ n.Prime := by
  rw [isp]
  rcases hb : Nat.ble n 30 with _ | _
  · rw [Bool.eq_false_iff, Ne, Nat.ble_eq] at hb
    rw [cond_false, Nat.beq_eq, F0_eq]
    constructor
    · intro h
      by_contra hnp
      have h4 : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
      have h5 : n.minFac ≤ 30 := by
        by_contra h6
        have : 31 ^ 2 ≤ n.minFac ^ 2 := Nat.pow_le_pow_left (by omega) 2
        norm_num at this; omega
      have h7 := Nat.dvd_gcd (Nat.dvd_factorial (Nat.minFac_pos n) h5) (Nat.minFac_dvd n)
      rw [h] at h7
      have h9 := Nat.minFac_eq_one_iff.1 (Nat.dvd_one.1 h7)
      omega
    · intro h
      exact ((Nat.Prime.coprime_iff_not_dvd h).2 (fun hd => hb (h.dvd_factorial.1 hd))).symm
  · rw [cond_true, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, Nat.prime_def_minFac]


/-- Numbers below `n` passing the test `f`. -/
def cnt (f : ℕ → Bool) (n : ℕ) : ℕ := Nat.rec 0 (fun i r => cond (f i) (r + 1) r) n

lemma cnt_eq (f : ℕ → Bool) (s : ℕ → Prop) (X : ℕ) (h : ∀ i ≤ X, f i = true ↔ s i) :
    {p : ℕ | p ≤ X ∧ s p}.ncard = cnt f (X + 1) := by
  classical
  have key : ∀ n ≤ X + 1, ((Finset.range n).filter s).card = cnt f n := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro hn
      have e : cnt f (n + 1) = cond (f n) (cnt f n + 1) (cnt f n) := rfl
      rw [e, ← ih (by omega), Finset.range_add_one, Finset.filter_insert]
      rcases hf : f n with _ | _
      · rw [if_neg (fun hs => by rw [(h n (by omega)).2 hs] at hf; exact Bool.noConfusion hf)]; rfl
      · rw [if_pos ((h n (by omega)).1 hf), Finset.card_insert_of_notMem (by simp)]; rfl
  rw [← key (X + 1) le_rfl, ← Set.ncard_coe_finset]
  congr 1
  ext p
  simp only [Set.mem_setOf_eq, Finset.coe_filter, Finset.mem_range, Nat.lt_succ_iff]

def f1 (p : ℕ) : Bool := Nat.beq (p % 4) 1 && (isp p && isp (p + 2))
def f2 (p : ℕ) : Bool := isp p && isp (p + 2)

lemma h1 (i : ℕ) (hi : i ≤ 450) : f1 i = true ↔ (i.Prime ∧ (i + 2).Prime ∧ i % 4 = 1) := by
  rw [f1, Bool.and_eq_true, Bool.and_eq_true, isp_iff (by omega), isp_iff (by omega), Nat.beq_eq]; tauto

lemma h2 (i : ℕ) (hi : i ≤ 450) : f2 i = true ↔ (i.Prime ∧ (i + 2).Prime) := by
  rw [f2, Bool.and_eq_true, isp_iff (by omega), isp_iff (by omega)]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma ok : Nat.ble (3 * cnt f1 (450 + 1)) (2 * cnt f2 (450 + 1)) = true := by decide +kernel

end P_mo_441440_R1_H2_R1_H2_R1_H1_R1_H1

theorem OMA.solution : OMA.R_mo_441440_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro M _ hM
  refine ⟨450, hM, ?_⟩
  rw [P_mo_441440_R1_H2_R1_H2_R1_H1_R1_H1.cnt_eq P_mo_441440_R1_H2_R1_H2_R1_H1_R1_H1.f1 _ 450 P_mo_441440_R1_H2_R1_H2_R1_H1_R1_H1.h1, P_mo_441440_R1_H2_R1_H2_R1_H1_R1_H1.cnt_eq P_mo_441440_R1_H2_R1_H2_R1_H1_R1_H1.f2 _ 450 P_mo_441440_R1_H2_R1_H2_R1_H1_R1_H1.h2]
  exact Nat.le_of_ble_eq_true P_mo_441440_R1_H2_R1_H2_R1_H1_R1_H1.ok
