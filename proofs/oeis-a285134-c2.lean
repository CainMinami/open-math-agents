import OMAStatements.S_oeis_a285134_c2
open OMA.S_oeis_a285134_c2
namespace A285134Proof
noncomputable section

def s : ℝ := Real.sqrt (1/3)
def D (u : List ℕ) : ℝ := (u.count 0 : ℝ) * r - u.length

lemma sq : s^2 = 1/3 := Real.sq_sqrt (by norm_num)
lemma bounds : 1/2 < s ∧ s < 3/5 := by
  have h : 0 ≤ s := Real.sqrt_nonneg _
  constructor <;> nlinarith [sq]

lemma add (u v : List ℕ) : D (u ++ v) = D u + D v := by
  simp [D]
  ring

lemma scale (u : List ℕ) : D (u.flatMap sigma) = (1-3*s)*D u := by
  induction u with
  | nil => simp [D]
  | cons a u ih =>
    rw [List.flatMap_cons, add, ih, show a :: u = [a] ++ u from rfl, add, mul_add]
    congr 1
    cases a <;> norm_num [D, sigma, List.count_cons, r, ← show s = Real.sqrt (1/3) from rfl] <;>
      nlinarith [sq]

lemma growth (u : List ℕ) :
    u.length ≤ (u.flatMap sigma).count 0 ∧ 2*u.length ≤ (u.flatMap sigma).length := by
  induction u with
  | nil => simp
  | cons a u ih =>
    cases a <;> simp [sigma] at ih ⊢ <;> omega

lemma splitWord (w u v : List ℕ) (h : w.flatMap sigma = u ++ v) :
    ∃ x y t : List ℕ, w = x ++ y ∧ u = x.flatMap sigma ++ t ∧ t.length ≤ 4 := by
  induction w generalizing u with
  | nil =>
    simp at h
    exact ⟨[], [], [], rfl, h.1, by simp⟩
  | cons a w ih =>
    rw [List.flatMap_cons] at h
    rcases List.append_eq_append_iff.mp h with ⟨b, rfl, hb⟩ | ⟨b, hb, _⟩
    · obtain ⟨x,y,t,hx,ht,hl⟩ := ih b hb
      exact ⟨a::x,y,t,by simp [hx],by simp [ht],hl⟩
    · refine ⟨[],a::w,u,rfl,rfl,?_⟩
      have ha : (sigma a).length ≤ 4 := by cases a <;> simp [sigma]
      rw [hb, List.length_append] at ha
      omega

lemma small (t : List ℕ) (ht : t.length ≤ 4) : |D t| ≤ 8 := by
  have hc : (t.count 0 : ℝ) ≤ 4 := by exact_mod_cast (List.count_le_length.trans ht : t.count 0 ≤ 4)
  have hl : (t.length : ℝ) ≤ 4 := by exact_mod_cast ht
  change |(t.count 0 : ℝ) * (1+s) - t.length| ≤ 8
  rw [abs_le]
  constructor <;> nlinarith [bounds.1,bounds.2,Nat.cast_nonneg (α := ℝ) (t.count 0),Nat.cast_nonneg (α := ℝ) t.length]

lemma bound (k : ℕ) (u v : List ℕ) (h : word k = u ++ v) : |D u| ≤ 40 := by
  induction k generalizing u v with
  | zero =>
    have hl := congrArg List.length h
    simp [word] at hl
    exact (small u (by omega)).trans (by norm_num)
  | succ k ih =>
    obtain ⟨x,y,t,hx,rfl,ht⟩ := splitWord (word k) u v h
    rw [add, scale]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have hs : |1-3*s| ≤ 4/5 := abs_le.mpr (by constructor <;> linarith [bounds.1,bounds.2])
    linarith [mul_le_mul hs (ih x y hx) (abs_nonneg (D x)) (by norm_num), small t ht]

lemma twice (k : ℕ) : ∃ v, word (k+2) = word k ++ word k ++ v := by
  induction k with
  | zero => exact ⟨[0,1,1,0],rfl⟩
  | succ k ih =>
    obtain ⟨v,hv⟩ := ih
    refine ⟨v.flatMap sigma, ?_⟩
    change (word (k+2)).flatMap sigma = _
    rw [hv, List.flatMap_append, List.flatMap_append]
    rfl

lemma evenD (k : ℕ) : 0 ≤ D (word (2*k)) := by
  induction k with
  | zero =>
    change 0 ≤ (1 : ℕ) * r - ((1 : ℕ) : ℝ)
    unfold r
    simp [Real.sqrt_nonneg]
  | succ k ih =>
    rw [Nat.mul_succ, word, word, scale, scale, ← mul_assoc, ← pow_two]
    exact mul_nonneg (sq_nonneg _) ih

lemma starts (k : ℕ) : ∃ v, word (2*(k+1)) = [0,0,0] ++ v := by
  induction k with
  | zero => exact ⟨[1,1,0],rfl⟩
  | succ k ih =>
    obtain ⟨v,hv⟩ := ih
    rw [Nat.mul_succ 2 (k+1)]
    obtain ⟨t,ht⟩ := twice (2*(k+1))
    rw [ht,hv]
    exact ⟨v ++ (([0,0,0] ++ v) ++ t),by simp only [List.append_assoc]⟩

lemma size (k : ℕ) : k+1 ≤ (word k).length := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [word]
    have := (growth (word k)).2
    omega

end
end A285134Proof
open A285134Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a285134_c2.main := by
  constructor
  · intro ε he
    obtain ⟨N,hN⟩ := exists_nat_gt (40 / ε)
    refine ⟨N, ?_⟩
    rintro n i hn ⟨k,u,v,h,rfl,rfl⟩
    have hp : (0 : ℝ) < ↑(u.count 0 + 1) := by positivity
    have hh := (div_lt_iff₀ he).mp (hN.trans_le (Nat.cast_le.mpr hn))
    rw [div_sub' hp.ne', abs_div, abs_of_pos hp, div_lt_iff₀ hp, abs_sub_comm, mul_comm ε]
    have hb := bound (2*k) (u ++ [0]) v h
    simp [D] at hb
    push_cast at *
    rw [abs_lt]
    constructor <;> linarith [(abs_le.mp hb).1, (abs_le.mp hb).2]
  · intro N
    let k := 2*(N+1)
    let w := word k
    obtain ⟨v,hv⟩ := twice k
    obtain ⟨t,ht⟩ := starts N
    have hw : w = [0,0,0] ++ t := ht
    have hc : N ≤ w.count 0 := by
      unfold w k
      rw [Nat.mul_succ,word]
      exact le_trans (by have := size (2*N+1); omega) (growth _).1
    refine ⟨(w ++ [0]).count 0 + 1, (w ++ [0]).length + 1, ?_, ?_, ?_⟩
    · simp only [List.count_append]; omega
    · refine ⟨N+1+1,w ++ [0], [0] ++ t ++ v, ?_,rfl,rfl⟩
      rw [Nat.mul_succ 2 (N+1),hv]
      change w ++ w ++ v = _
      rw [hw]
      simp
    · intro h
      have hd : 0 ≤ D w := evenD (N+1)
      change 0 ≤ (w.count 0 : ℝ) * (1+s) - w.length at hd
      have hu := h.2
      simp at hu
      unfold r at hu
      unfold s at hd
      have hs := bounds.1
      unfold s at hs
      nlinarith
