import OMAStatements.S_mo_426794
import Mathlib

namespace MO426794H

open OMA.S_mo_426794
open scoped Topology
open Filter

lemma bm_sub {a a' b b' : ℕ} (h : a ≤ a') (h' : b' ≤ b) : blockMass a' b' ≤ blockMass a b :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico h h') fun _ _ _ => by positivity

lemma allowed_single (p : Position) (h : p.before < p.cut) : Allowed p (p.cut + 1) := by
  refine ⟨by omega, ?_⟩
  obtain ⟨c, hc⟩ : ∃ c, p.cut = c + 1 := ⟨p.cut - 1, by omega⟩
  refine lt_of_lt_of_le ?_ (bm_sub (show p.before ≤ c by omega) le_rfl)
  simp [blockMass, hc]
  gcongr
  linarith

lemma finite_allowed (p : Position) : ∃ K, ∀ k, Allowed p k → k < K := by
  obtain ⟨K, hK⟩ := eventually_atTop.1 (Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually_ge_atTop
    (∑ i ∈ Finset.range p.cut, 1 / ((i : ℝ) + 1) + blockMass p.before p.cut))
  refine ⟨max K p.cut, fun k hk => ?_⟩
  by_contra! hc
  have h := hK k (by omega)
  have := hk.2
  rw [← Finset.sum_range_add_sum_Ico _ (show p.cut ≤ k by omega)] at h
  simp only [one_div, blockMass] at h this
  linarith

lemma W_mono {A : Set ℝ} {m n : ℕ} {p : Position} (hmn : m ≤ n) (h : WinsWithin A m p) :
    WinsWithin A n p :=
  Nat.le_induction h (fun _ _ => Or.inl) n hmn

noncomputable def altS (c n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, (-1 : ℝ) ^ i * ((c : ℝ) + i + 1)⁻¹

lemma stop_eq (p : Position) : ∃ l, stopValue p = p.value + (-1) ^ p.blocks * l ∧
    Tendsto (altS p.cut) atTop (𝓝 l) ∧ 0 ≤ l ∧ l ≤ ((p.cut : ℝ) + 1)⁻¹ := by
  have hanti : Antitone fun i : ℕ => ((p.cut : ℝ) + i + 1)⁻¹ := fun a b hab => by
    dsimp only; gcongr
  obtain ⟨l, hl⟩ := hanti.tendsto_alternating_series_of_tendsto_zero (tendsto_inv_atTop_zero.comp
    (tendsto_atTop_add_const_right _ 1 (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop)))
  exact ⟨l, (tendsto_const_nhds.add (tendsto_const_nhds.mul hl)).limUnder_eq, hl,
    by simpa using hanti.alternating_series_le_tendsto hl 0,
    by simpa using hanti.tendsto_le_alternating_series hl 0⟩

open Classical in
noncomputable def goodPol (A : Set ℝ) : List Position → ℕ
  | [] => 0
  | p :: _ => if h : ¬ WinsWithin A 0 p ∧ ∃ n k, Allowed p k ∧ WinsWithin A n (advance p k) then
      Classical.choose (Nat.find_spec h.2) else p.cut + 1

lemma before_lt (k : ℕ) (hk : 0 < k) (play : ℕ → Position) (hP : IsPlay (opening k) play) :
    ∀ n, (play n).blocks = n + 1 ∧ n + 1 ≤ (play n).cut ∧ (play n).before < (play n).cut := by
  intro n
  induction n with
  | zero => rw [hP.1]; exact ⟨rfl, hk, hk⟩
  | succ n ih =>
    have h1 := (hP.2 n).1.1
    rw [(hP.2 n).2]
    exact ⟨congrArg (· + 1) ih.1, by dsimp [advance]; omega, h1⟩

lemma forced (b k : ℕ) (h1 : 0 < b) (h : blockMass (b + 1) k < blockMass b (b + 1)) : k ≤ b + 2 := by
  by_contra! hk
  have e := bm_sub (a := b + 1) le_rfl (show b + 1 + 1 + 1 ≤ k by omega)
  have hb : (1 : ℝ) ≤ b := by exact_mod_cast h1
  simp [blockMass, Finset.sum_Ico_succ_top] at e h
  have : ((b : ℝ) + 1)⁻¹ ≤ ((b : ℝ) + 1 + 1)⁻¹ + ((b : ℝ) + 2 + 1)⁻¹ := by
    rw [inv_add_inv (by positivity) (by positivity), inv_eq_one_div,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  linarith

open Classical in
lemma rtl (A : Set ℝ) (k : ℕ) (hk : 0 < k) (n : ℕ) (hW : WinsWithin A n (opening k)) :
    PlayerOneWins A := by
  refine ⟨k, hk, goodPol A, fun p _ hbc _ => ?_, fun play hP hF => ?_⟩
  · simp only [goodPol]
    split_ifs with h
    · exact (Classical.choose_spec (Nat.find_spec h.2)).1
    · exact allowed_single p hbc
  have reach : ∀ n m, WinsWithin A n (play m) → ∃ j, WinsWithin A 0 (play j) := by
    intro n
    induction n with
    | zero => exact fun m h => ⟨m, h⟩
    | succ n ih =>
      rintro m (h | h)
      · exact ih m h
      split_ifs at h with he
      · by_cases h0 : WinsWithin A 0 (play m)
        · exact ⟨m, h0⟩
        have hex : ∃ n k, Allowed (play m) k ∧ WinsWithin A n (advance (play m) k) := ⟨n, h⟩
        apply ih (m + 1)
        rw [(hP.2 m).2, (hF m he).trans (dif_pos ⟨h0, hex⟩)]
        exact W_mono (Nat.find_min' hex h) (Classical.choose_spec (Nat.find_spec hex)).2
      · apply ih (m + 1)
        rw [(hP.2 m).2]
        exact h _ (hP.2 m).1
  obtain ⟨j, hj⟩ := reach n 0 (by rwa [hP.1])
  have hbc := (before_lt k hk play hP j).2.2
  have ht : ∀ i, (play (j + i)).cut = (play j).cut + i ∧ (play (j + i)).blocks = (play j).blocks + i ∧
      (play (j + i)).value = (play j).value + (-1) ^ (play j).blocks * altS (play j).cut i ∧
      (play (j + i + 1)).cut = (play (j + i)).cut + 1 := by
    intro i
    induction i with
    | zero => exact ⟨rfl, rfl, by simp [altS], (hF j hj.1).trans (dif_neg fun h => h.1 hj)⟩
    | succ i ih =>
      obtain ⟨h1, h2, h3, h4⟩ := ih
      have e := (hP.2 (j + i)).2
      rw [h4] at e
      have ha := (hP.2 (j + i + 1)).1
      rw [e] at ha
      simp only [← add_assoc, e]
      refine ⟨congrArg (· + 1) h1, congrArg (· + 1) h2, ?_,
        le_antisymm (forced _ _ (by omega) ha.2) ha.1⟩
      simp [advance, h1, h2, h3, altS, blockMass, Finset.sum_range_succ, pow_add]
      ring
  obtain ⟨l, hl, hlt, _⟩ := stop_eq (play j)
  refine ⟨_, hj.2, (tendsto_add_atTop_iff_nat j).1 ?_⟩
  rw [hl]
  refine (tendsto_const_nhds.add (tendsto_const_nhds.mul hlt)).congr fun i => ?_
  rw [add_comm i, (ht i).2.2.1]

open Classical in
lemma ltr (A : Set ℝ) (hA : IsOpen A) (h : PlayerOneWins A) :
    ∃ k, 0 < k ∧ ∃ n, WinsWithin A n (opening k) := by
  obtain ⟨k, hk, policy, hleg, hwin⟩ := h
  refine ⟨k, hk, ?_⟩
  by_contra! hno
  have move : ∀ (p : Position) (l : List Position), p.before < p.cut → ∃ c, Allowed p c ∧
      (Even p.blocks → c = policy (p :: l)) ∧
      ((∀ m, ¬ WinsWithin A m p) → ∀ m, ¬ WinsWithin A m (advance p c)) := by
    intro p l hbc
    by_cases he : Even p.blocks
    · have hal := hleg p l hbc he
      refine ⟨_, hal, fun _ => rfl, fun hb m hm => hb (m + 1) (Or.inr ?_)⟩
      rw [if_pos he]
      exact ⟨_, hal, hm⟩
    by_cases hb : ∀ m, ¬ WinsWithin A m p
    swap
    · exact ⟨_, allowed_single p hbc, fun h => absurd h he, fun h => absurd h hb⟩
    have : ∃ c, Allowed p c ∧ ∀ m, ¬ WinsWithin A m (advance p c) := by
      by_contra! H
      choose! f hf using H
      obtain ⟨K, hK⟩ := finite_allowed p
      refine hb ((Finset.range K).sup f + 1) (Or.inr ?_)
      rw [if_neg he]
      exact fun k hk => W_mono (Finset.le_sup (Finset.mem_range.2 (hK k hk))) (hf k hk)
    obtain ⟨c, h1, h2⟩ := this
    exact ⟨c, h1, fun h => absurd h he, fun _ => h2⟩
  choose! c hc using move
  let q : ℕ → Position × List Position :=
    Nat.rec (opening k, []) fun _ q => (advance q.1 (c q.1 q.2), q.1 :: q.2)
  let play n := (q n).1
  have hpast : ∀ n, past play n = (q n).2 := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => exact congrArg (play n :: ·) ih
  have hinv : ∀ n, (play n).before < (play n).cut ∧ ∀ m, ¬ WinsWithin A m (play n) := by
    intro n
    induction n with
    | zero => exact ⟨hk, hno⟩
    | succ n ih => exact ⟨(hc (play n) (q n).2 ih.1).1.1, (hc (play n) (q n).2 ih.1).2.2 ih.2⟩
  have hIP : IsPlay (opening k) play := ⟨rfl, fun n => ⟨(hc (play n) (q n).2 (hinv n).1).1, rfl⟩⟩
  obtain ⟨x, hx, hconv⟩ := hwin play hIP fun n he => by
    rw [hpast]; exact (hc (play n) (q n).2 (hinv n).1).2.1 he
  have hbl := before_lt k hk play hIP
  have herr : Tendsto (fun n => stopValue (play n) - (play n).value) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    obtain ⟨l, hl, _, h0, h1⟩ := stop_eq (play n)
    simp [hl, abs_of_nonneg h0]
    refine h1.trans (inv_anti₀ (by positivity) ?_)
    exact_mod_cast Nat.le_succ_of_le (hbl n).2.1
  have hsv := hconv.add herr
  simp only [add_zero, add_sub_cancel] at hsv
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hsv.eventually (hA.mem_nhds hx))
  refine (hinv (2 * N + 1)).2 0 ⟨?_, hN (2 * N + 1) (by omega)⟩
  rw [(hbl (2 * N + 1)).1]
  exact even_two_mul (N + 1)

end MO426794H

theorem OMA.solution : type_of% @OMA.S_mo_426794.main := by
  intro A _ hA
  exact ⟨MO426794H.ltr A hA, fun ⟨k, hk, n, hW⟩ => MO426794H.rtl A k hk n hW⟩
