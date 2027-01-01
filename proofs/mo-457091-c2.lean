import OMAStatements.S_mo_457091_c2
import Mathlib

namespace OMA_Helpers

open OMA.S_mo_457091_c2 (greedy u word Block)

abbrev res : ℕ → ℚ := OMA.S_mo_457091_c2.residual

def c (m : ℚ) : ℚ := 1/(m+200) - 2*(1/(m+201)) + 1/(m+202) - 1/(m+203) + 2*(1/(m+204)) - 2*(1/(m+205)) + 2*(1/(m+206)) - 1/(m+207) + 1/(m+208) - 2*(1/(m+209)) + 1/(m+210)

lemma ineq1 (m : ℚ) (hm : 0 ≤ m) : 0 < 1/(m+200) - 1/(m+201) - 3*(1/(m+200)^4) := by
  field_simp
  rw [← sub_pos]
  ring_nf
  positivity

lemma ineq2 (m : ℚ) (hm : 0 ≤ m) : 0 < 1/(m+200) - 2*(1/(m+201)) + 1/(m+202) - 3*(1/(m+200)^4) := by
  field_simp
  rw [← sub_pos]
  ring_nf
  positivity

lemma ineq3 (m : ℚ) (hm : 0 ≤ m) : 0 < -(1/(m+200)) + 2*(1/(m+201)) - 1/(m+202) + 1/(m+203) := by
  field_simp
  rw [← sub_pos]
  ring_nf
  positivity

lemma ineq4 (m : ℚ) (hm : 0 ≤ m) : 0 < -(1/(m+200)) + 2*(1/(m+201)) - 1/(m+202) + 1/(m+203) - 1/(m+204) := by
  field_simp
  rw [← sub_pos]
  ring_nf
  positivity

lemma ineq5 (m : ℚ) (hm : 0 ≤ m) : 0 < 1/(m+200) - 2*(1/(m+201)) + 1/(m+202) - 1/(m+203) + 2*(1/(m+204)) - 1/(m+205) - 3*(1/(m+200)^4) := by
  field_simp
  rw [← sub_pos]
  ring_nf
  positivity

lemma ineq6 (m : ℚ) (hm : 0 ≤ m) : 0 < -(1/(m+200)) + 2*(1/(m+201)) - 1/(m+202) + 1/(m+203) - 2*(1/(m+204)) + 2*(1/(m+205)) - 1/(m+206) := by
  field_simp
  rw [← sub_pos]
  ring_nf
  positivity

lemma ineq7 (m : ℚ) (hm : 0 ≤ m) : 0 < -(1/(m+200)) + 2*(1/(m+201)) - 1/(m+202) + 1/(m+203) - 2*(1/(m+204)) + 2*(1/(m+205)) - 2*(1/(m+206)) + 1/(m+207) := by
  field_simp
  rw [← sub_pos]
  ring_nf
  positivity

lemma ineq8 (m : ℚ) (hm : 0 ≤ m) : 0 < 1/(m+200) - 2*(1/(m+201)) + 1/(m+202) - 1/(m+203) + 2*(1/(m+204)) - 2*(1/(m+205)) + 2*(1/(m+206)) - 1/(m+207) + 1/(m+208) - 3*(1/(m+200)^4) := by
  field_simp
  rw [← sub_pos]
  ring_nf
  positivity

lemma ineq9 (m : ℚ) (hm : 0 ≤ m) : 0 < 1/(m+200) - 2*(1/(m+201)) + 1/(m+202) - 1/(m+203) + 2*(1/(m+204)) - 2*(1/(m+205)) + 2*(1/(m+206)) - 1/(m+207) + 1/(m+208) - 1/(m+209) - 3*(1/(m+200)^4) := by
  field_simp
  rw [← sub_pos]
  ring_nf
  positivity

lemma c_lo (m : ℚ) (hm : 0 ≤ m) : 318*(1/(m+200)^5) < c m := by
  rw [← sub_pos]
  unfold c
  field_simp
  rw [← sub_pos]
  ring_nf
  positivity

lemma c_hi (m : ℚ) (hm : 0 ≤ m) : c m < 360*(1/(m+200)^5) := by
  rw [← sub_pos]
  unfold c
  field_simp
  rw [← sub_pos]
  ring_nf
  positivity

lemma i0 (m : ℚ) (hm : 0 ≤ m) : 3*(1/(m+200)^4) < 1/(m+200) := by
  rw [← sub_pos]
  field_simp
  rw [← sub_pos]
  ring_nf
  positivity

lemma i1 (m : ℚ) (hm : 0 ≤ m) : 500*(1/(m+200)^5) < 3*(1/(m+200)^4) := by
  rw [← sub_pos]
  field_simp
  rw [← sub_pos]
  ring_nf
  positivity

lemma i2 (m : ℚ) (hm : 0 ≤ m) : 360*(1/(m+200)^5) < 500*(1/(m+211)^5) := by
  rw [← sub_pos]
  field_simp
  rw [← sub_pos]
  ring_nf
  positivity

lemma i3 (m : ℚ) (hm : 0 ≤ m) : 182*(1/(m+200)^5) < 318*(1/(m+210)^5) := by
  rw [← sub_pos]
  field_simp
  rw [← sub_pos]
  ring_nf
  positivity

lemma res_succ (n : ℕ) (hn : 1 ≤ n) :
    res (n+1) = (u n : ℚ) * (1 / (n:ℚ)) - res n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [res, OMA.S_mo_457091_c2.residual, u]
  ring

lemma u_cases (n : ℕ) (hn : 1 ≤ n) (r : ℚ) (h1 : r ≤ 2 / (n:ℚ)) :
    (r ≤ 1/(n:ℚ) → greedy n r = 1) ∧ (1/(n:ℚ) < r → greedy n r = 2) := by
  have hn' : (0:ℚ) < n := by exact_mod_cast hn
  rw [le_div_iff₀ hn'] at h1
  constructor
  · intro h
    rw [le_div_iff₀ hn'] at h
    unfold greedy
    apply max_eq_left
    rw [Nat.ceil_le]
    push_cast; linarith
  · intro h
    rw [div_lt_iff₀ hn'] at h
    unfold greedy
    have : ⌈(n:ℚ) * r⌉₊ = 2 := by
      rw [Nat.ceil_eq_iff (by norm_num)]
      constructor
      · push_cast; linarith
      · push_cast; linarith
    rw [this]; rfl

lemma bd (n : ℕ) (hn : 1 ≤ n) (r : ℚ) (h : r ≤ 1/(n:ℚ)) : r ≤ 2 / ((n+1:ℕ):ℚ) := by
  have hn' : (1:ℚ) ≤ n := by exact_mod_cast hn
  refine h.trans ?_
  push_cast
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  linarith

lemma inv (n : ℕ) (hn : 1 ≤ n) : 0 ≤ res (n+1) ∧ res (n+1) ≤ 1/(n:ℚ) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [res, OMA.S_mo_457091_c2.residual, greedy]
  | succ n hn ih =>
    have hp : (0:ℚ) < 1 / ((n+1 : ℕ):ℚ) := by positivity
    have h2 := bd n hn _ ih.2
    have hc := u_cases (n+1) (by omega) _ h2
    have e2 : 2 / ((n+1:ℕ):ℚ) = 2 * (1 / ((n+1:ℕ):ℚ)) := by ring
    rw [e2] at h2
    have hr := res_succ (n+1) (by omega)
    rcases le_or_gt (res (n+1)) (1 / ((n+1:ℕ):ℚ)) with h | h
    · rw [u, hc.1 h] at hr
      rw [hr]; constructor <;> push_cast at * <;> linarith [ih.1]
    · rw [u, hc.2 h] at hr
      rw [hr]; constructor <;> push_cast at * <;> linarith [ih.1]

lemma step1 (n n' : ℕ) (x : ℚ) (hn : 2 ≤ n) (hn' : n' = n+1) (hx : (n:ℚ) = x)
    (h : res n ≤ 1/x) : u n = 1 ∧ res n' = 1/x - res n := by
  subst hn'; subst hx
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
  have hc := (u_cases (k+1) (by omega) _ (bd k (by omega) _ (inv k (by omega)).2)).1 h
  refine ⟨hc, ?_⟩
  rw [res_succ (k+1) (by omega), u, hc]; push_cast; ring

lemma step2 (n n' : ℕ) (x : ℚ) (hn : 2 ≤ n) (hn' : n' = n+1) (hx : (n:ℚ) = x)
    (h : 1/x < res n) : u n = 2 ∧ res n' = 2*(1/x) - res n := by
  subst hn'; subst hx
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
  have hc := (u_cases (k+1) (by omega) _ (bd k (by omega) _ (inv k (by omega)).2)).2 h
  refine ⟨hc, ?_⟩
  rw [res_succ (k+1) (by omega), u, hc]; push_cast; ring

lemma core (n : ℕ) (m ρ : ℚ) (hm : 0 ≤ m) (hn : (n:ℚ) = m + 200)
    (h0 : 0 ≤ ρ) (h1 : ρ ≤ 3*(1/(m+200)^4)) (hr : res (n+1) = 1/(m+200) - ρ) :
    (u (n+1) = 2 ∧ u (n+2) = 1 ∧ u (n+3) = 1 ∧ u (n+4) = 2 ∧ u (n+5) = 2 ∧ u (n+6) = 2 ∧
      u (n+7) = 1 ∧ u (n+8) = 1 ∧ u (n+9) = 2) ∧ res (n+10) = 1/(m+210) - c m + ρ := by
  have hn2 : 2 ≤ n := by
    have : (2:ℚ) ≤ n := by linarith
    exact_mod_cast this
  obtain ⟨a1, b1⟩ := step2 (n+1) (n+2) (m+201) (by omega) rfl (by push_cast; linarith)
    (by linarith [ineq1 m hm])
  obtain ⟨a2, b2⟩ := step1 (n+2) (n+3) (m+202) (by omega) rfl (by push_cast; linarith)
    (by linarith [ineq2 m hm])
  obtain ⟨a3, b3⟩ := step1 (n+3) (n+4) (m+203) (by omega) rfl (by push_cast; linarith)
    (by linarith [ineq3 m hm])
  obtain ⟨a4, b4⟩ := step2 (n+4) (n+5) (m+204) (by omega) rfl (by push_cast; linarith)
    (by linarith [ineq4 m hm])
  obtain ⟨a5, b5⟩ := step2 (n+5) (n+6) (m+205) (by omega) rfl (by push_cast; linarith)
    (by linarith [ineq5 m hm])
  obtain ⟨a6, b6⟩ := step2 (n+6) (n+7) (m+206) (by omega) rfl (by push_cast; linarith)
    (by linarith [ineq6 m hm])
  obtain ⟨a7, b7⟩ := step1 (n+7) (n+8) (m+207) (by omega) rfl (by push_cast; linarith)
    (by linarith [ineq7 m hm])
  obtain ⟨a8, b8⟩ := step1 (n+8) (n+9) (m+208) (by omega) rfl (by push_cast; linarith)
    (by linarith [ineq8 m hm])
  obtain ⟨a9, b9⟩ := step2 (n+9) (n+10) (m+209) (by omega) rfl (by push_cast; linarith)
    (by linarith [ineq9 m hm])
  refine ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩, ?_⟩
  unfold c
  linarith

def M (n : ℕ) (b : Block) : Prop := (List.range' n (word b).length).map u = word b

def P (n : ℕ) : Prop := ∃ m : ℚ, 0 ≤ m ∧ (n:ℚ) = m + 200 ∧ 0 ≤ res n ∧ res n ≤ 500*(1/(m+200)^5)

lemma P_next (n : ℕ) (h : P n) :
    (M n .B1 ∧ P (n+11)) ∨ (M n .B2 ∧ M (n+11) .A ∧ P (n+21)) := by
  obtain ⟨m, hm, hn, h0, h1⟩ := h
  have hn2 : 2 ≤ n := by
    have : (2:ℚ) ≤ n := by linarith
    exact_mod_cast this
  have j0 := i0 m hm
  have j1 := i1 m hm
  obtain ⟨a0, b0⟩ := step1 n (n+1) (m+200) hn2 rfl hn (by linarith)
  obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩, b9⟩ := core n m (res n) hm hn h0 (by linarith) b0
  rcases le_or_gt (res n) (c m) with h | h
  · left
    obtain ⟨a10, b10⟩ := step1 (n+10) (n+11) (m+210) (by omega) rfl (by push_cast; linarith)
      (by linarith)
    constructor
    · change [u n, u (n+1), u (n+2), u (n+3), u (n+4), u (n+5), u (n+6), u (n+7), u (n+8),
        u (n+9), u (n+10)] = [1,2,1,1,2,2,2,1,1,2,1]
      rw [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10]
    · refine ⟨m+11, by linarith, by push_cast; linarith, by linarith, ?_⟩
      have e : m + 11 + 200 = m + 211 := by ring
      rw [e]
      linarith [i2 m hm, c_hi m hm]
  · right
    obtain ⟨a10, b10⟩ := step2 (n+10) (n+11) (m+210) (by omega) rfl (by push_cast; linarith)
      (by linarith)
    have hm' : 0 ≤ m + 10 := by linarith
    have e : m + 10 + 200 = m + 210 := by ring
    have j2 := i1 (m+10) hm'
    have j3 := c_lo (m+10) hm'
    have j4 := c_hi (m+10) hm'
    have j5 := i3 m hm
    have j6 := c_lo m hm
    have j7 := i2 (m+10) hm'
    have j8 : 0 < 1/(m+210)^5 := by positivity
    rw [e] at j2 j3 j4 j7
    obtain ⟨⟨d1, d2, d3, d4, d5, d6, d7, d8, d9⟩, f9⟩ := core (n+10) (m+10) (res n - c m) hm'
      (by push_cast; linarith) (by linarith) (by rw [e]; linarith)
      (by rw [e]; change res (n+11) = _; linarith)
    obtain ⟨d10, f10⟩ := step1 (n+10+10) (n+21) (m+10+210) (by omega) rfl
      (by push_cast; linarith) (by linarith)
    refine ⟨?_, ?_, ?_⟩
    · change [u n, u (n+1), u (n+2), u (n+3), u (n+4), u (n+5), u (n+6), u (n+7), u (n+8),
        u (n+9), u (n+10)] = [1,2,1,1,2,2,2,1,1,2,2]
      rw [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10]
    · change [u (n+10+1), u (n+10+2), u (n+10+3), u (n+10+4), u (n+10+5), u (n+10+6),
        u (n+10+7), u (n+10+8), u (n+10+9), u (n+10+10)] = [2,1,1,2,2,2,1,1,2,1]
      rw [d1, d2, d3, d4, d5, d6, d7, d8, d9, d10]
    · refine ⟨m+21, by linarith, by push_cast; linarith, by linarith, ?_⟩
      have e' : m + 21 + 200 = m + 10 + 211 := by ring
      rw [e']
      linarith

-- finite computation
def run : ℕ → ℕ × ℕ
  | 0 => (0, 1)
  | k+1 => match run k with
    | (p, q) => (max 1 (((k+1)*p + q - 1)/q) * q - (k+1)*p, (k+1)*q)

def g (k : ℕ) : ℕ := match run k with
    | (p, q) => max 1 (((k+1)*p + q - 1)/q)

lemma ceil_nat (a b : ℕ) (hb : 0 < b) : ⌈(a:ℚ)/b⌉₊ = (a + b - 1)/b := by
  apply eq_of_forall_ge_iff
  intro t
  have hb' : (0:ℚ) < b := by exact_mod_cast hb
  rw [Nat.ceil_le, div_le_iff₀ hb', ← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hb, Nat.succ_mul]
  have : (a:ℚ) ≤ t * b ↔ a ≤ t * b := by exact_mod_cast Iff.rfl
  rw [this]
  omega

lemma run_spec (k : ℕ) : 0 < (run k).2 ∧ res (k+1) = ((run k).1 : ℚ) / ((run k).2 : ℚ) ∧
    u (k+1) = g k := by
  have key : ∀ k, 0 < (run k).2 → res (k+1) = ((run k).1 : ℚ) / ((run k).2 : ℚ) →
      u (k+1) = g k := by
    intro k h1 h2
    change greedy (k+1) (res (k+1)) = max 1 (((k+1)*(run k).1 + (run k).2 - 1)/(run k).2)
    rw [h2, greedy, ← ceil_nat _ _ h1]
    congr 2
    push_cast; ring
  induction k with
  | zero => 
    have a : 0 < (run 0).2 := by decide
    have b : res (0+1) = ((run 0).1 : ℚ) / ((run 0).2 : ℚ) := by
      norm_num [run, res, OMA.S_mo_457091_c2.residual]
    exact ⟨a, b, key 0 a b⟩
  | succ k ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have a : 0 < (run (k+1)).2 := by
      change 0 < (k+1) * (run k).2
      positivity
    have b : res (k+1+1) = ((run (k+1)).1 : ℚ) / ((run (k+1)).2 : ℚ) := by
      rw [res_succ (k+1) (by omega), h3, h2]
      change _ = ((g k * (run k).2 - (k+1) * (run k).1 : ℕ) : ℚ) / (((k+1) * (run k).2 : ℕ) : ℚ)
      have hle : (k+1) * (run k).1 ≤ g k * (run k).2 := by
        have hq : (0:ℚ) < (run k).2 := by exact_mod_cast h1
        have h4 : ((((k+1) * (run k).1 : ℕ) : ℚ) / ((run k).2 : ℚ)) ≤ (g k : ℚ) := by
          rw [← Nat.ceil_le, ceil_nat _ _ h1]
          exact le_max_right _ _
        rw [div_le_iff₀ hq] at h4
        exact_mod_cast h4
      rw [Nat.cast_sub hle]
      have hq : ((run k).2 : ℚ) ≠ 0 := by exact_mod_cast h1.ne'
      push_cast
      field_simp
    exact ⟨a, b, key _ a b⟩

lemma map_eq (l k : ℕ) : (List.range' (k+1) l).map u = (List.range' k l).map g := by
  induction l generalizing k with
  | zero => rfl
  | succ l ih =>
    rw [List.range'_succ, List.range'_succ, List.map_cons, List.map_cons, ih, (run_spec k).2.2]

lemma M_of (k : ℕ) (b : Block) (h : (List.range' k (word b).length).map g = word b) :
    M (k+1) b := by
  unfold M; rw [map_eq]; exact h

lemma frac_bound (r : ℚ) (p q : ℕ) (hq : 0 < q) (h : r = (p:ℚ)/(q:ℚ))
    (h2 : p * 202^5 ≤ 500 * q) : r ≤ 500*(1/((2:ℚ)+200)^5) := by
  have hq' : (0:ℚ) < q := by exact_mod_cast hq
  have h3 : (p : ℚ) * 202^5 ≤ 500 * (q : ℚ) := by exact_mod_cast h2
  rw [h, div_le_iff₀ hq']
  norm_num at h3 ⊢
  linarith

lemma P202 : P 202 :=
  ⟨2, by norm_num, by norm_num, (inv 201 (by norm_num)).1,
    frac_bound _ _ _ (run_spec 201).1 (run_spec 201).2.1 (by decide +kernel)⟩

def Q (n : ℕ) : Prop := P n ∨ n ∈ [61,82,93,114,125,136,147,158,169,180,191]

lemma Q_next (n : ℕ) (h : Q n) :
    (M n .B1 ∧ Q (n+11)) ∨ (M n .B2 ∧ M (n+11) .A ∧ Q (n+21)) := by
  rcases h with h | h
  · rcases P_next n h with ⟨a, b⟩ | ⟨a, b, d⟩
    · exact Or.inl ⟨a, Or.inl b⟩
    · exact Or.inr ⟨a, b, Or.inl d⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact Or.inr ⟨M_of 60 _ (by decide +kernel), M_of 71 _ (by decide +kernel), Or.inr (by decide)⟩
    · exact Or.inl ⟨M_of 81 _ (by decide +kernel), Or.inr (by decide)⟩
    · exact Or.inr ⟨M_of 92 _ (by decide +kernel), M_of 103 _ (by decide +kernel), Or.inr (by decide)⟩
    · exact Or.inl ⟨M_of 113 _ (by decide +kernel), Or.inr (by decide)⟩
    · exact Or.inl ⟨M_of 124 _ (by decide +kernel), Or.inr (by decide)⟩
    · exact Or.inl ⟨M_of 135 _ (by decide +kernel), Or.inr (by decide)⟩
    · exact Or.inl ⟨M_of 146 _ (by decide +kernel), Or.inr (by decide)⟩
    · exact Or.inl ⟨M_of 157 _ (by decide +kernel), Or.inr (by decide)⟩
    · exact Or.inl ⟨M_of 168 _ (by decide +kernel), Or.inr (by decide)⟩
    · exact Or.inl ⟨M_of 179 _ (by decide +kernel), Or.inr (by decide)⟩
    · exact Or.inl ⟨M_of 190 _ (by decide +kernel), Or.inl P202⟩

def Good (n : ℕ) : Block → Prop
  | .A => M n .A ∧ Q (n+10)
  | .B1 => M n .B1 ∧ Q (n+11)
  | .B2 => M n .B2 ∧ M (n+11) .A ∧ Q (n+21)

lemma Good_M (n : ℕ) (b : Block) (h : Good n b) : M n b := by
  cases b <;> exact h.1

lemma Good_of_Q (n : ℕ) (h : Q n) : ∃ b, Good n b ∧ b ≠ .A := by
  rcases Q_next n h with h | h
  · exact ⟨.B1, h, by simp⟩
  · exact ⟨.B2, h, by simp⟩

lemma Good_next (n : ℕ) (b : Block) (h : Good n b) :
    ∃ b', Good (n + (word b).length) b' ∧ (b' = .A ↔ b = .B2) := by
  cases b with
  | A =>
    obtain ⟨b', h1, h2⟩ := Good_of_Q _ h.2
    exact ⟨b', h1, by simp [h2]⟩
  | B1 =>
    obtain ⟨b', h1, h2⟩ := Good_of_Q _ h.2
    exact ⟨b', h1, by simp [h2]⟩
  | B2 => exact ⟨.A, ⟨h.2.1, h.2.2⟩, by simp⟩

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_457091_c2.main := by
  have h51 : Good 51 .A := ⟨M_of 50 _ (by decide +kernel), Or.inr (by decide)⟩
  choose f hf1 hf2 using Good_next
  let s : ℕ → {p : ℕ × OMA.S_mo_457091_c2.Block // Good p.1 p.2} := fun i =>
    Nat.rec ⟨(51, .A), h51⟩ (fun _ p => ⟨(p.1.1 + (OMA.S_mo_457091_c2.word p.1.2).length,
      f p.1.1 p.1.2 p.2), hf1 p.1.1 p.1.2 p.2⟩) i
  refine ⟨fun i => (s i).1.1, fun i => (s i).1.2, rfl, fun i => ⟨rfl, ?_, ?_⟩⟩
  · exact Good_M _ _ (s i).2
  · exact hf2 _ _ (s i).2
