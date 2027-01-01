import OMAStatements.S_mo_245652_c2

namespace OMA.S_mo_245652_c2

variable {r N M : ℕ}

private theorem fill (l u : Fin r → ℝ) (hl : Monotone l) (hu : ∀ i, l i < u i) :
    ∃ x : Fin r → ℝ, StrictMono x ∧ LinearIndependent ℚ x ∧
      ∀ i, l i < x i ∧ x i < u i := by
  classical
  induction r with
  | zero =>
    exact ⟨fun _ => 0, fun {i} => Fin.elim0 i, linearIndependent_empty_type, fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨v, hv, hi, hb⟩ := ih (fun i => l i.succ) (fun i => u i.succ)
      (fun _ _ h => hl (Fin.succ_le_succ_iff.mpr h)) (fun i => hu i.succ)
    let t := insert (u 0) (Finset.univ.image v)
    obtain ⟨b, hbt, hmin⟩ := t.exists_min_image id ⟨u 0, by simp [t]⟩
    have hlt : l 0 < b := by
      simp only [t, Finset.mem_insert, Finset.mem_image] at hbt
      rcases hbt with rfl | ⟨i, _, rfl⟩
      · exact hu 0
      · exact lt_of_le_of_lt (hl (Fin.zero_le _)) (hb i).1
    have hc : (↑(Submodule.span ℚ (Set.range v)) : Set ℝ).Countable := by
      apply (Set.countable_range (fun c : Fin n → ℚ => ∑ i, c i • v i)).mono
      intro z hz
      exact (Submodule.mem_span_range_iff_exists_fun ℚ).mp hz
    obtain ⟨a, ha, hal, hab⟩ := (hc.dense_compl ℝ).exists_between hlt
    refine ⟨Fin.cons a v, ?_, hi.finCons ha, ?_⟩
    · intro i j hij
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => exact (lt_irrefl _ hij).elim
        | succ j =>
          simp only [Fin.cons_zero, Fin.cons_succ]
          exact hab.trans_le (hmin (v j) (by simp [t]))
      | succ i =>
        cases j using Fin.cases with
        | zero => exact (not_lt_of_ge (Fin.zero_le _) hij).elim
        | succ j =>
          simp only [Fin.cons_succ]
          exact hv (Fin.succ_lt_succ_iff.mp hij)
    · intro i
      cases i using Fin.cases with
      | zero =>
        simp only [Fin.cons_zero]
        exact ⟨hal, hab.trans_le (hmin (u 0) (by simp [t]))⟩
      | succ i => simpa only [Fin.cons_succ] using hb i

private theorem least (hr : 5 ≤ r) (hn : 5 ≤ N) (x : Fin r → ℝ) :
    IsLeast (Gaps N x) (sep N x) := by
  classical
  have hf : (Gaps N x).Finite := by
    apply (Set.finite_range (fun p : (Fin r → Fin (N+1)) × (Fin r → Fin (N+1)) =>
      |value x p.1 - value x p.2|)).subset
    rintro d ⟨a,b,_,h⟩
    exact ⟨(a,b),h⟩
  have he : hf.toFinset.Nonempty := by
    let a : Fin r → Fin (N+1) := fun _ => ⟨0, by omega⟩
    let b : Fin r → Fin (N+1) := fun _ => ⟨1, by omega⟩
    refine ⟨_, hf.mem_toFinset.mpr ⟨a,b,?_,rfl⟩⟩
    intro h
    have := congrArg Fin.val (congrFun h ⟨0,by omega⟩)
    exact Nat.zero_ne_one this
  obtain ⟨d,hd,hm⟩ := hf.toFinset.exists_min_image id he
  have h : IsLeast (Gaps N x) d :=
    ⟨hf.mem_toFinset.mp hd, fun y hy => hm y (hf.mem_toFinset.mpr hy)⟩
  unfold sep
  rw [h.csInf_eq]
  exact h

private theorem cell_exists (hm : 0 < M) {k : Fin r → Fin M} (hk : Monotone k) :
    ∃ x, Cell k x := by
  have hp : (0 : ℝ) < M := by exact_mod_cast hm
  have hg : Monotone (grid k) := by
    intro i j hij
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Fin.le_def.mp (hk hij))) hp.le
  obtain ⟨x,hx,hi,hb⟩ := fill (grid k) (fun i => grid k i + 1 / (M : ℝ))
    hg (fun i => lt_add_of_pos_right _ (by positivity))
  refine ⟨x, ⟨hx, ?_, hi⟩, hb⟩
  intro i
  refine ⟨lt_of_le_of_lt (by unfold grid; positivity) (hb i).1, (hb i).2.trans_le ?_⟩
  unfold grid
  rw [← add_div, div_le_iff₀ hp, one_mul]
  exact_mod_cast (k i).isLt

private theorem compare_sep (hr : 5 ≤ r) (hn : 5 ≤ N) (x y : Fin r → ℝ)
    (h : ∀ i, |x i - y i| ≤ 1 / (M : ℝ)) :
    sep N x - sep N y ≤ (r : ℝ) * N / M := by
  obtain ⟨a,b,hab,he⟩ := (least hr hn y).1
  have hx : sep N x ≤ |value x a - value x b| := (least hr hn x).2 ⟨a,b,hab,rfl⟩
  rw [← he]
  refine (sub_le_sub hx (le_refl _)).trans
    ((abs_sub_abs_le_abs_sub _ _).trans ?_)
  unfold value
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin r, (N : ℝ) * (1 / (M : ℝ)) := by
      apply Finset.sum_le_sum
      intro i _
      rw [show (a i).val * x i - (b i).val * x i -
          ((a i).val * y i - (b i).val * y i) =
          ((a i).val - ((b i).val : ℝ)) * (x i - y i) by ring, abs_mul]
      have ha : ((a i).val : ℝ) ≤ N := by exact_mod_cast Nat.le_of_lt_succ (a i).isLt
      have hb : ((b i).val : ℝ) ≤ N := by exact_mod_cast Nat.le_of_lt_succ (b i).isLt
      apply mul_le_mul _ (h i) (abs_nonneg _) (by positivity)
      rw [abs_le]
      constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (a i).val,
        Nat.cast_nonneg (α := ℝ) (b i).val]
    _ = _ := by simp [div_eq_mul_inv, mul_assoc]

private theorem positive_sep (hr : 5 ≤ r) (hn : 5 ≤ N) {x : Fin r → ℝ}
    (hx : Admissible x) : 0 < sep N x := by
  obtain ⟨a,b,hab,he⟩ := (least hr hn x).1
  rw [← he, abs_pos, sub_ne_zero]
  intro heq
  have hz : ∑ i, (((a i).val : ℚ) - (b i).val) • x i = 0 := by
    simp only [Rat.smul_def, Rat.cast_sub, Rat.cast_natCast, sub_mul, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr heq
  apply hab
  funext i
  apply Fin.ext
  exact_mod_cast sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hx.2.2 _ hz i)

private theorem improve (hr : 5 ≤ r) (hn : 5 ≤ N) {x : Fin r → ℝ}
    (hx : Admissible x) : ∃ y : Fin r → ℝ, Admissible y ∧ sep N x < sep N y := by
  obtain ⟨i,_,hmax⟩ := Finset.univ.exists_max_image x ⟨⟨0,by omega⟩, Finset.mem_univ _⟩
  obtain ⟨hi,hi'⟩ := hx.2.1 i
  obtain ⟨c,hc,hc'⟩ := exists_between (show (1 : ℝ) < 1 / x i by
    rw [lt_div_iff₀ hi, one_mul]; exact hi')
  have hp : 0 < c := by linarith
  let y := fun j => c * x j
  refine ⟨y, ⟨fun _ _ h => mul_lt_mul_of_pos_left (hx.1 h) hp, ?_, ?_⟩, ?_⟩
  · intro j
    exact ⟨mul_pos hp (hx.2.1 j).1,
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hmax j (Finset.mem_univ _)) hp.le)
        ((lt_div_iff₀ hi).mp hc')⟩
  · apply Fintype.linearIndependent_iff.mpr
    intro g hg
    apply Fintype.linearIndependent_iff.mp hx.2.2 g
    apply (mul_eq_zero.mp (show c * (∑ j, g j • x j) = 0 from ?_)).resolve_left hp.ne'
    rw [Finset.mul_sum, ← hg]
    apply Finset.sum_congr rfl
    intro j _
    simp only [y, Rat.smul_def]
    ring
  · obtain ⟨a,b,hab,he⟩ := (least hr hn y).1
    have hv (d : Fin r → Fin (N+1)) : value y d = c * value x d := by
      unfold value
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      unfold y
      ring
    rw [← he, hv, hv, ← mul_sub, abs_mul, abs_of_pos hp]
    exact (lt_mul_of_one_lt_left (positive_sep hr hn hx) hc).trans_le
      (mul_le_mul_of_nonneg_left ((least hr hn x).2 ⟨a,b,hab,rfl⟩) hp.le)

private theorem winner (r N : ℕ) (hm : 0 < M) :
    ∃ k : Fin r → Fin M, Monotone k ∧
      ∀ j : Fin r → Fin M, Monotone j → sep N (grid j) ≤ sep N (grid k) := by
  classical
  let t := (Finset.univ : Finset (Fin r → Fin M)).filter Monotone
  have ht : t.Nonempty :=
    ⟨fun _ => ⟨0,hm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, monotone_const⟩⟩
  obtain ⟨k,hk,h⟩ := t.exists_max_image (fun j => sep N (grid j)) ht
  exact ⟨k, (Finset.mem_filter.mp hk).2, fun j hj =>
    h j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩)⟩

private theorem upper (hr : 5 ≤ r) (hn : 5 ≤ N) (hm : 0 < M)
    {k : Fin r → Fin M}
    (hw : ∀ j : Fin r → Fin M, Monotone j → sep N (grid j) ≤ sep N (grid k))
    {x : Fin r → ℝ} (hx : Admissible x) :
    sep N x ≤ sep N (grid k) + (r : ℝ) * N / M := by
  have hp : (0 : ℝ) < M := by exact_mod_cast hm
  have h0 (i) := mul_nonneg (hx.2.1 i).1.le hp.le
  let j : Fin r → Fin M := fun i => ⟨⌊x i * M⌋₊, (Nat.floor_lt (h0 i)).mpr
    (mul_lt_of_lt_one_left hp (hx.2.1 i).2)⟩
  have hj : Monotone j := by
    intro i l hil
    exact Fin.le_def.mpr (Nat.floor_mono (mul_le_mul_of_nonneg_right (hx.1.monotone hil) hp.le))
  have hd (i) : |x i - grid j i| ≤ 1 / (M : ℝ) := by
    have ha : grid j i ≤ x i := (div_le_iff₀ hp).mpr (Nat.floor_le (h0 i))
    rw [abs_of_nonneg (sub_nonneg.mpr ha), sub_le_iff_le_add, grid, ← add_div,
      le_div_iff₀ hp, add_comm]
    exact (Nat.lt_floor_add_one _).le
  linarith [compare_sep hr hn x (grid j) hd, hw j hj]

end OMA.S_mo_245652_c2

open OMA.S_mo_245652_c2

theorem OMA.solution : type_of% @OMA.S_mo_245652_c2.main := by
  intro r N hr hn
  let D := {d | ∃ x : Fin r → ℝ, Admissible x ∧ sep N x = d}
  have hs : IsLUB D (sSup D) := by
    obtain ⟨k,hk,hw⟩ := winner r N (show 0 < 1 by decide)
    obtain ⟨x,hx⟩ := cell_exists (by decide : 0 < 1) hk
    refine isLUB_csSup (s := D) ⟨sep N x,x,hx.1,rfl⟩ ?_
    refine ⟨sep N (grid k) + (r : ℝ) * N / (1 : ℕ), ?_⟩
    rintro d ⟨y,hy,rfl⟩
    exact upper hr hn (by decide) hw hy
  refine ⟨sSup D, hs, ?_, ?_⟩
  · intro x hx
    obtain ⟨y,hy,hxy⟩ := improve hr hn hx
    exact ⟨least hr hn x, positive_sep hr hn hx, hxy.trans_le (hs.1 ⟨y,hy,rfl⟩)⟩
  intro M hm
  refine ⟨winner r N hm, ?_⟩
  intro k hk hw
  have hu : sSup D ≤ sep N (grid k) + (r : ℝ) * N / M := by
    apply hs.2
    rintro d ⟨y,hy,rfl⟩
    exact upper hr hn hm hw hy
  have hd (x) (hx : Cell k x) : sep N (grid k) - sep N x ≤ (r : ℝ) * N / M := by
    apply compare_sep hr hn
    intro i
    obtain ⟨hl,hh⟩ := hx.2 i
    rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hl)]
    linarith
  obtain ⟨y,hy⟩ := cell_exists hm hk
  refine ⟨abs_le.mpr ?_, ⟨y,hy⟩, ?_⟩
  · have hy' : sep N y ≤ sSup D := hs.1 ⟨y,hy.1,rfl⟩
    constructor <;> linarith [hd y hy]
  · intro x hx
    rw [mul_assoc, mul_div_assoc]
    linarith [hd x hx]
