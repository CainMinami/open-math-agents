import OMAStatements.S_oeis_a077071
import Mathlib

namespace OMA.A077071Proof

open OMA.S_oeis_a077071

def vf (t : ℕ) : ℕ := padicValNat 2 t.factorial

def V (n : ℕ) : ℕ := ∑ k ∈ Finset.range n, vf k

theorem T_eq (m k : ℕ) : T m k = m + vf (m - k) + vf k := by
  have h : padicValRat 2 (legendreCoeff m k) = -((m + vf (m - k) + vf k : ℕ) : ℤ) := by
    have h2 : padicValRat 2 2 = 1 := by exact_mod_cast padicValRat.self one_lt_two
    rw [legendreCoeff, ← mul_add]
    simp (disch := positivity) only [padicValRat.div, padicValRat.mul, padicValRat.pow,
      padicValRat.neg, padicValRat.one, h2, padicValRat.of_nat, padicValNat_factorial_mul, vf]
    push_cast
    ring
  unfold T
  generalize legendreCoeff m k = q at h ⊢
  rw [padicValRat_def, padicValInt] at h
  by_cases h2 : 2 ∣ q.den
  · rw [padicValNat.eq_zero_of_not_dvd (n := q.num.natAbs)
      fun h3 => Nat.not_coprime_of_dvd_of_dvd one_lt_two h3 h2 q.reduced] at h
    omega
  · rw [padicValNat.eq_zero_of_not_dvd h2] at h ⊢
    omega

theorem V_rec (n : ℕ) : V n + n / 2 = V (n / 2) + V (n - n / 2) + n / 2 * (n - n / 2) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : vf n = vf (n / 2) + n / 2 := by
      have h := padicValNat_factorial_mul_add (p := 2) (n / 2) (Nat.mod_lt n two_pos)
      rwa [Nat.div_add_mod, padicValNat_factorial_mul] at h
    rw [show (n + 1) / 2 = n - n / 2 by omega, show n + 1 - (n - n / 2) = n / 2 + 1 by omega]
    simp only [V, Finset.sum_range_succ] at ih ⊢
    linarith

def C : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, b => if h : 2 ≤ b then C (k + 1) (b - b / 2) + C k (b / 2) + 1 else b

def Q (b K : ℕ) : ℕ := ∑ k ∈ Finset.range K, C k b

theorem C_small (k b : ℕ) (h : b ≤ k) : C k b = 2 * b - 1 := by
  fun_induction C k b with
  | case1 => omega
  | case2 k b h2 ih1 ih2 =>
    rw [ih1 (by omega), ih2 (by omega)]
    omega
  | case3 => omega

theorem tail (b d : ℕ) : Q (b + 1) (b + 1 + d) = Q (b + 1) (b + 1) + d * (2 * b + 1) := by
  simp [Q, Finset.sum_range_add _ (b + 1), C_small, Nat.mul_add]

theorem Q_rec (b m : ℕ) (hb : 2 ≤ b) :
    Q b (m + 1) = Q (b - b / 2) (m + 1) + Q (b / 2) m + m := by
  induction m with
  | zero => simp [Q, C]
  | succ m ih =>
    have e : C (m + 1) b = C (m + 1) (b - b / 2) + C m (b / 2) + 1 := by rw [C, dif_pos hb]
    simp only [Q, Finset.sum_range_succ] at ih ⊢
    linarith

theorem E_closed (b : ℕ) : Q b b = b * (b - 1) + 2 * V b := by
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    rcases Nat.lt_or_ge b 2 with hb | hb
    · interval_cases b <;> simp [Q, V, vf, C]
    · obtain ⟨h, hh⟩ : ∃ h, b / 2 = h + 1 := ⟨b / 2 - 1, by omega⟩
      obtain ⟨c, hc⟩ : ∃ c, b - b / 2 = c + 1 := ⟨b - b / 2 - 1, by omega⟩
      have e : b = h + 1 + c + 1 := by omega
      have r := Q_rec b (h + 1 + c) hb
      have t := tail c (h + 1)
      rw [hc, hh, tail h c, ← e, ih (h + 1) (by omega)] at r
      rw [show c + 1 + (h + 1) = b by omega, ih (c + 1) (by omega)] at t
      have hV := V_rec b
      rw [hc, hh] at hV
      rw [r, t]
      subst e
      simp only [Nat.add_sub_cancel]
      linarith

def shift (k : ℕ) (c : ℕ → ℕ) (i : ℕ) : ℕ :=
  if i ≤ k then 0 else if i = k + 1 then c i + c k else c i

theorem L1 (n b : ℕ) (hb : b ≠ 0) (k : ℕ) (c : ℕ → ℕ) (hlow : ∀ i < k, c i = 0) (hk : c k = b)
    (hkn : k + 1 < n) :
    ∃ d, C (k + 1) b = d + 1 ∧ (step n)^[d] c k ≠ 0 ∧ (step n)^[d + 1] c = shift k c := by
  induction b using Nat.strong_induction_on generalizing k c with
  | _ b ih =>
    have h : ∃ j, j < n ∧ c j ≠ 0 := ⟨k, by omega, by omega⟩
    have hf : Nat.find h = k := (Nat.find_eq_iff h).2
      ⟨⟨by omega, by omega⟩, fun j hj h => h.2 (hlow j hj)⟩
    by_cases hb1 : b = 1
    · refine ⟨0, by simp [C, hb1], by simp [hk, hb], ?_⟩
      funext i
      have := hlow i
      simp only [zero_add, Function.iterate_one, step, dif_pos h, hf, hkn, hk, hb1, ↓reduceIte, shift]
      split_ifs <;> omega
    · have hb2 : 2 ≤ b := by omega
      have hs : ∀ i, step n c i = if i = k then b - b / 2 - (if k = 0 then 0 else b / 2)
          else if i = k + 1 ∨ i + 1 = k then c i + b / 2 else c i := by
        intro i
        simp only [step, dif_pos h, hf, hkn, hk, hb1, ↓reduceIte, ite_apply]
        split_ifs with h0 <;> (try rw [h0] at hk) <;> omega
      have hm : (step n)^[C k (b / 2) + 1] c =
          fun i => if i = k then b - b / 2 else if i = k + 1 then c i + b / 2 else c i := by
        rw [Function.iterate_succ_apply]
        rcases k with _ | k
        · funext i
          simp [C, hs]
        · have := hlow k (by omega)
          obtain ⟨d, hd, -, h1⟩ := ih (b / 2) (by omega) (by omega) k (step n c)
            (fun i hi => by rw [hs, if_neg, if_neg] <;> first | exact hlow i (by omega) | omega)
            (by rw [hs, if_neg, if_pos] <;> omega) (by omega)
          rw [hd, h1]
          funext i
          have := hlow i
          simp [shift, hs]
          split_ifs <;> omega
      obtain ⟨d, hd, h0, h1⟩ := ih (b - b / 2) (by omega) (by omega) k ((step n)^[C k (b / 2) + 1] c)
        (fun i hi => by rw [hm]; dsimp only; rw [if_neg, if_neg] <;> first | exact hlow i hi | omega)
        (by rw [hm]; exact if_pos rfl) hkn
      refine ⟨d + (C k (b / 2) + 1), ?_, ?_, ?_⟩
      · rw [C, dif_pos hb2, hd]
        omega
      · rwa [Function.iterate_add_apply]
      · rw [add_right_comm, Function.iterate_add_apply, h1, hm]
        funext i
        simp only [shift]
        split_ifs <;> omega

theorem phases (n m : ℕ) (hm : m < n) : (step n)^[Q n (m + 1)] (start n) = Pi.single m n := by
  induction m with
  | zero =>
    funext i
    simp [Q, C, start, Pi.single_apply]
  | succ m ih =>
    obtain ⟨d, hd, -, h⟩ := L1 n n (by omega) m (Pi.single m n)
      (fun i hi => Pi.single_eq_of_ne hi.ne _) (Pi.single_eq_same _ _) hm
    rw [Q, Finset.sum_range_succ, ← Q, hd, add_comm, Function.iterate_add_apply, ih (by omega), h]
    funext i
    simp only [shift, Pi.single_apply]
    split_ifs <;> omega

end OMA.A077071Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a077071.main := by
  intro n hn
  open OMA.A077071Proof OMA.S_oeis_a077071 in
  have key : a (n - 1) = Q n n := by
    have h := Finset.sum_range_reflect vf n
    rw [E_closed, a, V]
    simp only [T_eq, Finset.sum_add_distrib, Nat.sub_add_cancel hn, h, Finset.sum_const,
      Finset.card_range, smul_eq_mul]
    ring
  have hfix : step n (target n) = target n := by
    simp only [step]
    split_ifs with h h1 <;> try rfl
    all_goals exact absurd (if_neg (by omega)) (Nat.find_spec h).2
  have hp := phases n
  rw [show target n = Pi.single (n - 1) n from by funext i; simp [target, Pi.single_apply]] at hfix ⊢
  refine ⟨?_, fun t ht he => ?_⟩
  · rw [key, ← hp (n - 1) (by omega), Nat.sub_add_cancel hn]
  rcases n with _ | _ | m
  · omega
  · rw [key] at ht
    simp [Q, C] at ht
  obtain ⟨d, hd, h0, -⟩ := L1 (m + 1 + 1) (m + 1 + 1) (by omega) m (Pi.single m (m + 1 + 1))
    (fun i hi => Pi.single_eq_of_ne hi.ne _) (Pi.single_eq_same _ _) (by omega)
  rw [← hp m (by omega), ← Function.iterate_add_apply] at h0
  rw [key, Q, Finset.sum_range_succ, ← Q, hd] at ht
  apply h0
  rw [show d + Q (m + 1 + 1) (m + 1) = (d + Q (m + 1 + 1) (m + 1) - t) + t by omega,
    Function.iterate_add_apply, he, Function.iterate_fixed hfix]
  exact Pi.single_eq_of_ne (by omega) _
