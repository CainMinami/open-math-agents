import OMAStatements.S_mo_87037_c2

namespace Expanding127

/- 第 i 位是集合的指示函数值。该位串可由初值 1,0,0,0,0,0,0
按 b(i+7) = b(i+1) + b(i) 在二元域上生成，再将前 127 位取反得到。
以下直接检验位串的重量及其循环递推式。 -/
def f (x : ZMod 127) : ZMod 2 :=
  ((1777756784679256057453474591240855422 / 2 ^ x.val % 2 : ℕ) : ZMod 2)

def A : Finset (ZMod 127) := Finset.univ.filter (fun x => f x ≠ 0)

set_option maxRecDepth 4096 in
theorem size : A.card = 63 := by
  decide +kernel

set_option maxRecDepth 4096 in
theorem recurrence (x : ZMod 127) :
    f (x + 8) = f (x + 7) + f (x + 2) + f x := by
  have hc : ∀ i : Fin 127, let y : ZMod 127 := i.val
                           f (y + 8) = f (y + 7) + f (y + 2) + f y := by
    decide +kernel
  simpa using hc ⟨x.val, x.val_lt⟩

/- 满足该递推式的函数由前八项唯一确定。 -/
theorem vanish (g : ZMod 127 → ZMod 2)
    (step : ∀ x, g (x + 8) = g (x + 7) + g (x + 2) + g x)
    (init : ∀ i : Fin 8, g i.val = 0) (x : ZMod 127) : g x = 0 := by
  have h : ∀ n : ℕ, g n = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n < 8
      · exact init ⟨n, hn⟩
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 := ⟨n - 8, by omega⟩
      have h7 := ih (m + 7) (by omega)
      have h2 := ih (m + 2) (by omega)
      push_cast at h7 h2 ⊢
      rw [step, h7, h2, ih m (by omega), zero_add, zero_add]
  simpa using h x.val

def combo (a : ℕ → ZMod 127) (c : Fin 9 → ZMod 2) (x : ZMod 127) : ZMod 2 :=
  ∑ i : Fin 9, c i * f (x - a i.val)

theorem combo_step (a : ℕ → ZMod 127) (c : Fin 9 → ZMod 2) (x : ZMod 127) :
    combo a c (x + 8) = combo a c (x + 7) + combo a c (x + 2) + combo a c x := by
  unfold combo
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [add_sub_right_comm x 8, add_sub_right_comm x 7, add_sub_right_comm x 2,
    recurrence, mul_add, mul_add]

theorem short (a : ℕ → ZMod 127)
    (fresh : ∀ i < 9, ∃ x ∈ A, ∀ j < i, x + a i ∉ A.image (fun y => y + a j)) :
    False := by
  let encode : (Fin 9 → ZMod 2) → (Fin 8 → ZMod 2) :=
    fun c i => combo a c i.val
  have hinj : Function.Injective encode := by
    intro c d heq
    let e : Fin 9 → ZMod 2 := fun i => c i - d i
    have init : ∀ i : Fin 8, combo a e i.val = 0 := by
      intro i
      have hi : combo a c i.val = combo a d i.val := congrFun heq i
      simp only [combo, e, sub_mul, Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr hi
    have hz := vanish (combo a e) (combo_step a e) init
    by_contra hne
    let s := Finset.univ.filter (fun i => c i ≠ d i)
    have hs : s.Nonempty := by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    -- 取两组系数最后一个不同的位置，在该平移引入的新元素处求值。
    let i := s.max' hs
    have hei : e i ≠ 0 := sub_ne_zero.mpr (Finset.mem_filter.mp (s.max'_mem hs)).2
    obtain ⟨x, hx, hnew⟩ := fresh i.val i.isLt
    have hfx : f x ≠ 0 := (Finset.mem_filter.mp hx).2
    have hzero := hz (x + a i.val)
    unfold combo at hzero
    rw [Finset.sum_eq_single i, add_sub_cancel_right] at hzero
    · exact mul_ne_zero hei hfx hzero
    · intro j _ hji
      by_cases hj : c j = d j
      · simp [e, hj]
      have hjmem : j ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
      have hlt : j < i := lt_of_le_of_ne (s.le_max' j hjmem) hji
      have hfj : f (x + a i.val - a j.val) = 0 := by
        by_contra hnonzero
        apply hnew j.val hlt
        exact Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hnonzero⟩, sub_add_cancel _ _⟩
      rw [hfj, mul_zero]
    · simp
  have hcard := Fintype.card_le_of_injective encode hinj
  norm_num [Fintype.card_fun, ZMod.card] at hcard

theorem log_bound : (8 : ℝ) < 127 * Real.log 63 / 63 := by
  have h : (4 : ℝ) < Real.log 63 := by
    apply (Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 63)).mpr
    calc
      Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ (2.7182818286 : ℝ) ^ 4 :=
        pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le 4
      _ < 63 := by norm_num
  linarith

end Expanding127

open Expanding127 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_87037_c2.main) := by
  intro h
  let hp : Fact (Nat.Prime 127) := ⟨by norm_num⟩
  have hA : A.Nonempty := Finset.card_pos.mp (by rw [size]; decide)
  obtain ⟨k, a, hk, fresh⟩ := h 127 A hA (by rw [size]; decide)
  rw [size] at hk
  push_cast at hk
  have h8 : 8 < k := by exact_mod_cast log_bound.trans_le hk
  exact short a (fun i hi => fresh i (by omega))
