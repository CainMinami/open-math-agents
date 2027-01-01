import OMAStatements.S_oeis_a206815_c2

open OMA.S_oeis_a206815_c2 Set

namespace JointRanking

private def Spacing (f : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ f n ∧ f n < f (n+1) ∧
    f (n+1) ≤ f n + 2 ∧ f n + 2 ≤ f (n+2)

private lemma xStep (n : ℕ) : X n + 1 ≤ X (n+1) ∧ X (n+1) ≤ X n + 2 := by
  unfold X Nat.primeCounting Nat.primeCounting'
  rw [Nat.count_succ Nat.Prime (n+1)]
  split <;> push_cast <;> constructor <;> linarith

private lemma xSpace : Spacing X := by
  intro n _
  obtain ⟨a,b⟩ := xStep n
  refine ⟨?_, by linarith, b, ?_⟩
  · unfold X
    simp
  · linarith [(xStep (n+1)).1]

private lemma ratio (x : ℝ) (hx : 3 ≤ x) :
    x / Real.log x ≤ (x+1) / Real.log (x+1) ∧
    (x+1) / Real.log (x+1) ≤ x / Real.log x + 1 := by
  have xp : 0 < x := by linarith
  have hl : 1 ≤ Real.log x := by
    linarith [Real.log_three_gt_d9, Real.log_le_log (by norm_num : (0:ℝ) < 3) hx]
  have hm := Real.log_le_log xp (show x ≤ x+1 by linarith)
  have lp : 0 < Real.log x := by linarith
  constructor
  · have h := Real.log_le_sub_one_of_pos (show 0 < (x+1)/x by positivity)
    rw [Real.log_div (by positivity) xp.ne', le_sub_iff_add_le, le_div_iff₀ xp] at h
    apply (div_le_div_iff₀ lp (by linarith : 0 < Real.log (x+1))).2
    nlinarith
  · refine le_trans (div_le_div_of_nonneg_left (by positivity) lp hm) ?_
    rw [add_div]
    exact add_le_add le_rfl ((div_le_iff₀ lp).2 (by linarith))

private lemma yStep (n : ℕ) (hn : 2 ≤ n) :
    Y n + 1 ≤ Y (n+1) ∧ Y (n+1) ≤ Y n + 2 := by
  have h : (2:ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨a,b⟩ := ratio (n+1) (by linarith)
  unfold Y
  push_cast
  constructor <;> linarith

private lemma ySpace : Spacing Y := by
  intro n hn
  refine ⟨?_, ?_⟩
  · unfold Y
    have h : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    exact le_add_of_nonneg_right (div_nonneg (by positivity) (Real.log_nonneg (by linarith)))
  by_cases h : n = 1
  · subst n
    have a : 2 < (2:ℝ) / Real.log 2 :=
      (lt_div_iff₀ (by linarith [Real.log_two_gt_d9])).2 (by linarith [Real.log_two_lt_d9])
    have b : (2:ℝ) / Real.log 2 < 3 :=
      (div_lt_iff₀ (by linarith [Real.log_two_gt_d9])).2 (by linarith [Real.log_two_gt_d9])
    have c : 2 < (3:ℝ) / Real.log 3 :=
      (lt_div_iff₀ (by linarith [Real.log_three_gt_d9])).2 (by linarith [Real.log_three_lt_d9])
    have d : (3:ℝ) / Real.log 3 < 3 :=
      (div_lt_iff₀ (by linarith [Real.log_three_gt_d9])).2 (by linarith [Real.log_three_gt_d9])
    have e : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
      norm_num
    norm_num [Y, e]
    refine ⟨by linarith, by linarith, ?_⟩
    apply le_of_eq
    have hp : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
    field_simp
    ring
  · obtain ⟨a,b⟩ := yStep n (by omega)
    exact ⟨by linarith, b, by linarith [(yStep (n+1) (by omega)).1]⟩

private lemma monoFrom {f : ℕ → ℝ} (hf : Spacing f) {i j : ℕ}
    (hi : 1 ≤ i) (h : i ≤ j) : f i ≤ f j := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj ih => exact ih.trans (hf j (hi.trans hj)).2.1.le

private lemma finitePart {f : ℕ → ℝ} (hf : Spacing f) (t : ℝ) :
    (f '' Ici 1 ∩ Iic t).Finite := by
  obtain ⟨m, hm⟩ := exists_nat_gt t
  apply ((Set.finite_Iic m).image f).subset
  rintro _ ⟨⟨i, hi, rfl⟩, hit⟩
  have h : (i : ℝ) < m := lt_of_le_of_lt ((hf i hi).1.trans hit) hm
  exact ⟨i, Nat.le_of_lt (by exact_mod_cast h), rfl⟩

private lemma gap {f g : ℕ → ℝ} (hf : Spacing f) (hg : Spacing g)
    (n : ℕ) (hn : 1 ≤ n) :
    ((f '' Ici 1 ∪ g '' Ici 1) ∩ Iic (f (n+1))).ncard -
      ((f '' Ici 1 ∪ g '' Ici 1) ∩ Iic (f n)).ncard ∈ ({1,2,3} : Finset ℕ) := by
  classical
  let S := f '' Ici 1 ∪ g '' Ici 1
  let A := S ∩ Iic (f n)
  let B := S ∩ Iic (f (n+1))
  change B.ncard - A.ncard ∈ _
  have fin (t : ℝ) : (S ∩ Iic t).Finite := by
    unfold S
    rw [union_inter_distrib_right]
    exact (finitePart hf t).union (finitePart hg t)
  have lt : A.ncard < B.ncard := by
    apply Set.ncard_lt_ncard _ (fin _)
    constructor
    · exact inter_subset_inter_right S (Iic_subset_Iic.mpr (hf n hn).2.1.le)
    · intro h
      have hb : f (n+1) ∈ B :=
        ⟨Or.inl ⟨n+1, show 1 ≤ n+1 by omega, rfl⟩, mem_Iic.mpr le_rfl⟩
      exact (hf n hn).2.1.not_ge (h hb).2
  have ex : ∃ k : ℕ, 1 ≤ k ∧ f n < g k := by
    obtain ⟨j,hj⟩ := exists_nat_gt (f n)
    refine ⟨j+1, by omega, lt_of_lt_of_le ?_ (hg (j+1) (by omega)).1⟩
    push_cast
    linarith
  let k := Nat.find ex
  have hk : 1 ≤ k ∧ f n < g k := Nat.find_spec ex
  have sub : B ⊆ insert (f (n+1)) (insert (g k) (insert (g (k+1)) A)) := by
    rintro x ⟨hx, htop⟩
    change x ≤ f (n+1) at htop
    by_cases low : x ≤ f n
    · exact Or.inr (Or.inr (Or.inr ⟨hx, low⟩))
    rcases hx with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · have h : n+1 ≤ i := Nat.lt_of_not_ge (fun h => low (monoFrom hf hi h))
      exact Or.inl (le_antisymm htop (monoFrom hf (by omega) h))
    · have hki : k ≤ i := Nat.find_min' ex ⟨hi, lt_of_not_ge low⟩
      have hik : i < k+2 := by
        by_contra! h
        have h' := monoFrom hg (show 1 ≤ k+2 by omega) h
        linarith [hk.2, (hg k hk.1).2.2.2, (hf n hn).2.2.1]
      rcases (show i = k ∨ i = k+1 by omega) with rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
  have upper := Set.ncard_le_ncard sub (((fin (f n)).insert (g (k+1))).insert (g k) |>.insert (f (n+1)))
  have u1 := Set.ncard_insert_le (g (k+1)) A
  have u2 := Set.ncard_insert_le (g k) (insert (g (k+1)) A)
  have u3 := Set.ncard_insert_le (f (n+1)) (insert (g k) (insert (g (k+1)) A))
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

end JointRanking

open JointRanking

theorem OMA.solution : type_of% @OMA.S_oeis_a206815_c2.main := by
  intro n hn
  refine ⟨gap xSpace ySpace n hn, ?_⟩
  unfold position
  rw [union_comm (X '' Ici 1)]
  exact gap ySpace xSpace n hn
