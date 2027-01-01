import OMAStatements.S_mo_203225_c2

namespace OMA.S_mo_203225_c2
noncomputable section


private theorem diag_eq (c d : ℝ) (n : ℕ) (p : Point) (a : Finset Point) :
    run c d 0 n ⟨p, false, a⟩ = diagonal c d n p a := by
  induction n using Nat.twoStepInduction generalizing p a with
  | zero => rfl
  | one => rfl
  | more n ih _ =>
    simp only [run, child, target, hop, sign, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, if_false, if_true, diagonal, ih, sub_eq_add_neg]

private abbrev live := run 0 0 1
private abbrev stuck := run 0 1 0
private abbrev closeP := run 1 0 0

private lemma bounds {c d l : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1)
    (hd : d ∈ Set.Icc (0 : ℝ) 1) (hl : l ∈ Set.Icc (0 : ℝ) 1)
    (n : ℕ) (s : State) : run c d l n s ∈ Set.Icc (0 : ℝ) 1 := by
  induction n generalizing s with
  | zero => exact hl
  | succ n ih =>
    have hx := ih (child s true)
    have hy := ih (child s false)
    simp only [Set.mem_Icc] at *
    rw [run]
    unfold choose
    split_ifs <;> constructor <;> linarith

private lemma total (n : ℕ) (s : State) :
    closeP n s + stuck n s + live n s = 1 := by
  unfold closeP stuck live
  induction n generalizing s with
  | zero => norm_num [run]
  | succ n ih =>
    have hx := ih (child s true)
    have hy := ih (child s false)
    simp only [run, choose]
    split_ifs <;> linarith

private lemma growth (c d : ℝ) (hc : 0 ≤ c) (hd : 0 ≤ d) (s : State) :
    Monotone (fun n => run c d 0 n s) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n generalizing s with
  | zero =>
    simp only [run, choose]
    split_ifs <;> linarith
  | succ n ih =>
    have hx := ih (child s true)
    have hy := ih (child s false)
    conv_lhs => rw [run]
    conv_rhs => rw [run]
    unfold choose
    split_ifs <;> linarith

private lemma stuck_range (n : ℕ) (s : State) : 0 ≤ stuck n s ∧ stuck n s ≤ 1 :=
  bounds (by simp) (by simp) (by simp) n s

private lemma live_range (n : ℕ) (s : State) : 0 ≤ live n s ∧ live n s ≤ 1 :=
  bounds (by simp) (by simp) (by simp) n s

private lemma closed_range (n : ℕ) (s : State) : 0 ≤ closeP n s ∧ closeP n s ≤ 1 :=
  bounds (by simp) (by simp) (by simp) n s

/-- 一条指定的合法路径，最后一次检查时两侧皆被挡。 -/
private inductive Route : State → ℕ → Prop
  | dead (s : State) (h : s.pos ≠ (0,0)) (hp : target s true ∈ s.past)
      (hm : target s false ∈ s.past) : Route s 1
  | step (s : State) (b : Bool) {n : ℕ} (h : s.pos ≠ (0,0))
      (hf : target s b ∉ s.past) (tail : Route (child s b) n) : Route s (n+1)

private lemma route_mass {s : State} {n : ℕ} (hr : Route s n) :
    2 * (1/2 : ℝ)^n ≤ stuck n s := by
  induction hr with
  | dead s h hp hm =>
    norm_num [stuck, run, choose, h, hp, hm]
  | @step s b n h hf _ ih =>
    have hx := (stuck_range n (child s true)).1
    have hy := (stuck_range n (child s false)).1
    unfold stuck at *
    rw [run, if_neg h, pow_succ]
    unfold choose
    cases b <;> split_ifs <;> first | contradiction | linarith

/- 从新纪录点进入空的半平面。坐标第一轴指向方框外，第二轴沿边。 -/
set_option maxHeartbeats 1200000 in
private lemma pattern (f : ℤ → ℤ → Point) (a : Finset Point) (h b : Bool)
    (inj : ∀ x y u v, f x y = f u v ↔ x = u ∧ y = v)
    (empty : ∀ x y, 0 ≤ x → f x y ∉ a)
    (nz : ∀ x y, 0 ≤ x → f x y ≠ (0,0))
    (up : ∀ x y, hop h (f x y) true = f x (y+1))
    (down : ∀ x y, hop h (f x y) false = f x (y-1))
    (outward : ∀ x y, hop (!h) (f x y) b = f (x+1) y)
    (inward : ∀ x y, hop (!h) (f x y) (!b) = f (x-1) y) :
    Route ⟨f 0 0, h, a⟩ 12 := by
  refine Route.step _ true (nz _ _ (by decide)) ?_ ?_
  · norm_num [target, up, inj, empty]
  norm_num only [child, target, up, Bool.not_not]
  refine Route.step _ b (nz _ _ (by decide)) ?_ ?_
  · norm_num [target, outward, inj, empty]
  norm_num only [child, target, outward, Bool.not_not]
  refine Route.step _ true (nz _ _ (by decide)) ?_ ?_
  · norm_num [target, up, inj, empty]
  norm_num only [child, target, up, Bool.not_not]
  refine Route.step _ b (nz _ _ (by decide)) ?_ ?_
  · norm_num [target, outward, inj, empty]
  norm_num only [child, target, outward, Bool.not_not]
  refine Route.step _ false (nz _ _ (by decide)) ?_ ?_
  · norm_num [target, down, inj, empty]
  norm_num only [child, target, down, Bool.not_not]
  refine Route.step _ b (nz _ _ (by decide)) ?_ ?_
  · norm_num [target, outward, inj, empty]
  norm_num only [child, target, outward, Bool.not_not]
  refine Route.step _ false (nz _ _ (by decide)) ?_ ?_
  · norm_num [target, down, inj, empty]
  norm_num only [child, target, down, Bool.not_not]
  refine Route.step _ (!b) (nz _ _ (by decide)) ?_ ?_
  · norm_num [target, inward, inj, empty]
  norm_num only [child, target, inward, Bool.not_not]
  refine Route.step _ false (nz _ _ (by decide)) ?_ ?_
  · norm_num [target, down, inj, empty]
  norm_num only [child, target, down, Bool.not_not]
  refine Route.step _ (!b) (nz _ _ (by decide)) ?_ ?_
  · norm_num [target, inward, inj, empty]
  norm_num only [child, target, inward, Bool.not_not]
  refine Route.step _ true (nz _ _ (by decide)) ?_ ?_
  · norm_num [target, up, inj, empty]
  norm_num only [child, target, up, Bool.not_not]
  apply Route.dead _ (nz _ _ (by decide))
  · by_cases hb : b = true
    · subst b
      norm_num [target, outward, inj]
    · have he : (!b) = true := by cases b <;> simp [*] at *
      rw [← he]
      norm_num [target, inward, inj]
  · by_cases hb : b = false
    · subst b
      norm_num [target, outward, inj]
    · have he : (!b) = false := by cases b <;> simp [*] at *
      rw [← he]
      norm_num [target, inward, inj]


/-- 每个位置读一个公平比特，强制转向时忽略它。计数的分母是 2^n。 -/
private def tally (c d : ℕ) : ℕ → State → ℕ
  | 0, _ => 0
  | n+1, s =>
    if s.pos = (0,0) then 2^(n+1)*c else
    if target s true ∈ s.past then
      if target s false ∈ s.past then 2^(n+1)*d else 2*tally c d n (child s false)
    else if target s false ∈ s.past then 2*tally c d n (child s true)
    else tally c d n (child s true) + tally c d n (child s false)

private lemma tally_eq (c d n : ℕ) (s : State) :
    (tally c d n s : ℝ) = 2^n * run c d 0 n s := by
  induction n generalizing s with
  | zero => simp [tally, run]
  | succ n ih =>
    rw [tally, run]
    unfold choose
    split_ifs <;> push_cast <;> simp only [ih] <;> ring

set_option maxHeartbeats 4000000 in
private lemma initial_counts :
    tally 1 0 12 start = 1104 ∧ tally 0 1 12 start = 16 ∧ tally 0 1 14 start = 192 := by
  decide +kernel

private lemma initial_probs :
    closedBy 12 = 69/256 ∧ stuckBy 12 = 1/256 ∧ stuckBy 14 = 3/256 := by
  obtain ⟨hc, hd, he⟩ := initial_counts
  have h := tally_eq 1 0 12 start
  have i := tally_eq 0 1 12 start
  have j := tally_eq 0 1 14 start
  rw [hc] at h
  rw [hd] at i
  rw [he] at j
  norm_num at h i j
  unfold closedBy stuckBy
  exact ⟨by linarith, by linarith, by linarith⟩

private def between (r : ℕ) (z : ℤ) : Prop := -(r : ℤ) ≤ z ∧ z ≤ r
private def inside (r : ℕ) (p : Point) : Prop := between r p.1 ∧ between r p.2

private structure Good (r : ℕ) (s : State) : Prop where
  past : ∀ p ∈ s.past, inside r p
  fresh : s.pos ∉ s.past
  near : inside (r+1) s.pos
  along : between r (if s.horizontal then s.pos.1 else s.pos.2)

private lemma start_good : Good 0 start := by
  constructor <;> simp [start, inside, between]

private lemma grow {s : State} {r R : ℕ} (g : Good r s) (hr : r ≤ R)
    (hin : inside R s.pos) (b : Bool) (hb : target s b ∉ s.past) :
    Good R (child s b) := by
  constructor
  · intro p hp
    rcases Finset.mem_insert.mp hp with eq | mem
    · exact eq.symm ▸ hin
    · have := g.past p mem
      unfold inside between at *
      omega
  · simp only [child, Finset.mem_insert, not_or]
    refine ⟨?_, hb⟩
    cases hh : s.horizontal <;> cases b <;> simp [target, hop, hh, sign, Prod.ext_iff]
  · unfold inside between at hin
    cases hh : s.horizontal <;> cases b <;>
      simp [inside, between, child, target, hop, hh, sign] <;> omega
  · unfold inside between at hin
    cases hh : s.horizontal <;> simp [between, child, target, hop, hh] <;> omega

private lemma size {r : ℕ} {s : State} (g : Good r s) :
    s.past.card ≤ (2*r+1)^2 := by
  let I := Finset.Icc (-(r : ℤ)) (r : ℤ)
  have sub : s.past ⊆ I ×ˢ I := by
    intro p hp
    simpa only [I, Finset.mem_product, Finset.mem_Icc, inside, between] using g.past p hp
  have card : I.card = 2*r+1 := by
    unfold I
    rw [Int.card_Icc]
    omega
  simpa only [Finset.card_product, card, sq] using Finset.card_le_card sub

private lemma record_traps {r : ℕ} {s : State} (g : Good r s)
    (hout : ¬ inside r s.pos) : Route s 12 := by
  obtain ⟨⟨x,y⟩,h,a⟩ := s
  have ha := g.along
  have hp := g.past
  cases h <;> simp only [inside, between, Bool.false_eq_true, if_false, if_true] at ha hout hp
  · by_cases hz : x ≤ r
    · rw [← sub_zero x, ← add_zero y]
      refine pattern (fun i j => (x-i, y+j)) a false false ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · simp only [Prod.mk.injEq]
        intros
        omega
      · intro i j hi hm
        have := hp _ hm
        dsimp only at this
        omega
      · intro i j hi
        simp only [ne_eq, Prod.mk.injEq]
        omega
      all_goals intros; simp [hop, sign, Prod.ext_iff]; omega
    · rw [← add_zero x, ← add_zero y]
      refine pattern (fun i j => (x+i, y+j)) a false true ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · simp only [Prod.mk.injEq]
        intros
        omega
      · intro i j hi hm
        have := hp _ hm
        dsimp only at this
        omega
      · intro i j hi
        simp only [ne_eq, Prod.mk.injEq]
        omega
      all_goals intros; simp [hop, sign, Prod.ext_iff]; omega
  · by_cases hz : y ≤ r
    · rw [← add_zero x, ← sub_zero y]
      refine pattern (fun i j => (x+j, y-i)) a true false ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · simp only [Prod.mk.injEq]
        intros
        omega
      · intro i j hi hm
        have := hp _ hm
        dsimp only at this
        omega
      · intro i j hi
        simp only [ne_eq, Prod.mk.injEq]
        omega
      all_goals intros; simp [hop, sign, Prod.ext_iff]; omega
    · rw [← add_zero x, ← add_zero y]
      refine pattern (fun i j => (x+j, y+i)) a true true ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · simp only [Prod.mk.injEq]
        intros
        omega
      · intro i j hi hm
        have := hp _ hm
        dsimp only at this
        omega
      · intro i j hi
        simp only [ne_eq, Prod.mk.injEq]
        omega
      all_goals intros; simp [hop, sign, Prod.ext_iff]; omega

private lemma record_live {r : ℕ} {s : State} (g : Good r s)
    (hout : ¬ inside r s.pos) : live 12 s ≤ 2047/2048 := by
  have ht := route_mass (record_traps g hout)
  linarith [total 12 s, (closed_range 12 s).1]

private lemma single {s : State} {n : ℕ} {x : ℝ} (hx : 0 ≤ x)
    (hb : ∀ b, target s b ∉ s.past → live n (child s b) ≤ x) :
    live (n+1) s ≤ x := by
  unfold live at *
  rw [run]
  unfold choose
  split_ifs <;> first | exact hx | exact hb true (by assumption) |
    exact hb false (by assumption) | linarith [hb true (by assumption), hb false (by assumption)]

/-- 在头 j 步之后，对所有仍活跃的分支使用同一上界。 -/
private lemma block (j n : ℕ) {s : State} {r : ℕ} (g : Good r s)
    {x : ℝ}
    (hb : ∀ t, Good (r+j) t → s.past.card ≤ t.past.card → live n t ≤ x) :
    live (n+j) s ≤ live j s * x := by
  induction j generalizing r s with
  | zero =>
    simpa only [Nat.add_zero, live, run, one_mul] using hb s g le_rfl
  | succ j ih =>
    have step (b : Bool) (hf : target s b ∉ s.past) :
        live (n+j) (child s b) ≤ live j (child s b) * x := by
      apply ih (grow g (Nat.le_succ r) g.near b hf)
      intro t ht hc
      apply hb t
      · rwa [show r + (j+1) = r+1+j by omega]
      · exact le_trans (Finset.card_le_card (Finset.subset_insert _ _)) hc
    unfold live at *
    rw [← Nat.add_assoc]
    conv_lhs => rw [run]
    conv_rhs => lhs; rw [run]
    unfold choose
    split_ifs <;> first | solve | simp only [zero_mul, le_refl] |
      exact step true (by assumption) | exact step false (by assumption) |
      linarith [step true (by assumption), step false (by assumption)]

private def budget (r k : ℕ) := (2*(r+12*k)+1)^2 + 12*k

private lemma decay (k n : ℕ) {s : State} {r : ℕ}
    (g : Good r s) (h : budget r k ≤ n + s.past.card) :
    live n s ≤ errorBound k := by
  induction k generalizing n r s with
  | zero => simpa [errorBound] using (live_range n s).2
  | succ k ih =>
    induction n using Nat.strong_induction_on generalizing s with
    | h n hn =>
      have hsz := size g
      have hsq : (2*r+1)^2 ≤ (2*(r+12*(k+1))+1)^2 := by gcongr; omega
      have hn12 : 12 ≤ n := by unfold budget at h; omega
      by_cases hin : inside r s.pos
      · obtain _ | m := n
        · omega
        apply single (by unfold errorBound; positivity)
        intro b hb
        apply hn m (by omega) (grow g le_rfl hin b hb)
        simp only [child, Finset.card_insert_of_notMem g.fresh]
        omega
      · have cap (t : State) (gt : Good (r+12) t) (ht : s.past.card ≤ t.past.card) :
            live (n-12) t ≤ errorBound k := by
          apply ih _ gt
          have eq : budget r (k+1) = budget (r+12) k + 12 := by unfold budget; ring
          omega
        calc
          live n s = live (n-12+12) s := by rw [Nat.sub_add_cancel hn12]
          _ ≤ live 12 s * errorBound k := block 12 (n-12) g cap
          _ ≤ (2047/2048) * errorBound k :=
            mul_le_mul_of_nonneg_right (record_live g hin) (by unfold errorBound; positivity)
          _ = errorBound (k+1) := by simp only [errorBound, pow_succ']

private lemma tail_bound {n k : ℕ} (hn : cutoff k ≤ n) : live n start ≤ errorBound k := by
  apply decay k n start_good
  simp only [start, Finset.card_empty, Nat.add_zero, budget, zero_add, ← mul_assoc]
  change (24*k+1)^2 + 12*k ≤ n
  unfold cutoff at hn
  omega

private lemma cm : Monotone closedBy := growth 1 0 (by norm_num) le_rfl start
private lemma dm : Monotone stuckBy := growth 0 1 le_rfl (by norm_num) start

private lemma c_le (n : ℕ) : closedBy n ≤ polygon := by
  apply le_ciSup (f := closedBy) _ n
  exact ⟨1, by rintro _ ⟨m,rfl⟩; exact (closed_range m start).2⟩

private lemma d_le (n : ℕ) : stuckBy n ≤ trap := by
  apply le_ciSup (f := stuckBy) _ n
  exact ⟨1, by rintro _ ⟨m,rfl⟩; exact (stuck_range m start).2⟩

private lemma mass (n : ℕ) : closedBy n + stuckBy n + live n start = 1 :=
  total n start

private lemma normalized : polygon + trap = 1 := by
  apply le_antisymm
  · apply le_sub_iff_add_le.mp
    apply ciSup_le
    intro n
    apply le_sub_comm.mp
    apply ciSup_le
    intro m
    have hc := cm (le_max_left n m)
    have hd := dm (le_max_right n m)
    linarith [mass (max n m), (live_range (max n m) start).1]
  · by_contra! h
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr h)
      (show (2047/2048 : ℝ) < 1 by norm_num)
    have ht := tail_bound (le_refl (cutoff k))
    unfold errorBound at ht
    linarith [mass (cutoff k), c_le (cutoff k), d_le (cutoff k)]

private lemma trap_bound : 3/256 ≤ trap :=
  initial_probs.2.2.ge.trans (d_le 14)

private lemma cond_bound (n t : ℕ) {e : ℝ} (he : trap - stuckBy n ≤ e) :
    |stuckBy t / trap - stuckBy (min t n) / stuckBy n| ≤ (256/3) * e := by
  have ht : 0 < trap := by linarith [trap_bound]
  have hn : 0 ≤ stuckBy n := (stuck_range n start).1
  have hm : 0 ≤ stuckBy (min t n) := (stuck_range _ start).1
  have hmn := dm (min_le_right t n)
  have hmt := dm (min_le_left t n)
  let B := stuckBy (min t n) / stuckBy n
  have hb0 : 0 ≤ B := div_nonneg hm hn
  have hb1 : B ≤ 1 := by
    rcases hn.eq_or_lt with h | h
    · simp [B, ← h]
    · exact (div_le_one h).mpr hmn
  have hmul : B * stuckBy n = stuckBy (min t n) := by
    rcases hn.eq_or_lt with h | h
    · rw [← h, mul_zero]
      linarith
    · exact div_mul_cancel₀ _ h.ne'
  have gap : stuckBy t - stuckBy (min t n) ≤ trap - stuckBy n := by
    rcases le_total t n with h | h
    · rw [min_eq_left h]
      linarith [d_le n]
    · rw [min_eq_right h]
      linarith [d_le t]
  have hdiff := sub_nonneg.mpr (d_le n)
  have he0 := hdiff.trans he
  change |stuckBy t / trap - B| ≤ _
  rw [show stuckBy t / trap - B = (stuckBy t - B * trap) / trap by
    rw [sub_div, mul_div_cancel_right₀ _ ht.ne'], abs_div, abs_of_pos ht, div_le_iff₀ ht]
  apply le_trans (b := e)
  · rw [abs_le]
    constructor
    · linarith [mul_le_of_le_one_left hdiff hb1]
    · linarith [mul_nonneg hb0 hdiff]
  · nlinarith [mul_le_mul_of_nonneg_right trap_bound he0]

private lemma quantile (t : ℕ) :
    1/2 ≤ stuckBy t / trap ↔ ∀ k, diagonal 0 1 (cutoff k) (1,0) ∅ ≤
      2 * diagonal 0 1 t (1,0) ∅ := by
  have ht : 0 < trap := by linarith [trap_bound]
  rw [le_div_iff₀ ht]
  simp only [← diag_eq]
  change _ ↔ ∀ k, stuckBy (cutoff k) ≤ 2 * stuckBy t
  constructor
  · intro h k
    linarith [d_le (cutoff k)]
  · intro h
    suffices trap ≤ 2 * stuckBy t by linarith
    apply ciSup_le
    intro n
    exact (dm (show n ≤ cutoff n by unfold cutoff; omega)).trans (h n)

private lemma median_exists :
    ∃ m : ℕ, 12 < m ∧ IsLeast {t : ℕ | 1/2 ≤ stuckBy t / trap} m ∧
      ∀ t : ℕ, m ≤ t ↔ ∀ k, diagonal 0 1 (cutoff k) (1,0) ∅ ≤
        2 * diagonal 0 1 t (1,0) ∅ := by
  have ht : 0 < trap := by linarith [trap_bound]
  let S := {t : ℕ | 1/2 ≤ stuckBy t / trap}
  have hn : S.Nonempty := by
    by_contra h
    have hu : trap ≤ 1/2 * trap := by
      apply ciSup_le
      intro n
      exact le_of_not_ge (fun hn => h ⟨n, (le_div_iff₀ ht).mpr hn⟩)
    linarith
  have hm : 1/2 ≤ stuckBy (sInf S) / trap := Nat.sInf_mem hn
  have h12 : 12 < sInf S := by
    by_contra! h
    have := (le_div_iff₀ ht).mp hm
    linarith [dm h, initial_probs.2.1, trap_bound]
  refine ⟨sInf S, h12, ⟨hm, fun _ h => Nat.sInf_le h⟩, ?_⟩
  intro t
  rw [← quantile]
  exact ⟨fun h => hm.trans (div_le_div_of_nonneg_right (dm h) ht.le),
    fun h => Nat.sInf_le (s := S) h⟩

end
end OMA.S_mo_203225_c2

open OMA.S_mo_203225_c2

theorem OMA.solution : type_of% @OMA.S_mo_203225_c2.main := by
  obtain ⟨hc12, hd12, hd14⟩ := initial_probs
  refine ⟨normalized, hc12, hd12, hd14, hc12.ge.trans (c_le 12), trap_bound,
    ?_, ?_, median_exists⟩
  · intro n
    exact ⟨diag_eq 1 0 n (1,0) ∅, diag_eq 0 1 n (1,0) ∅⟩
  · intro k n hn
    have hc := sub_nonneg.mpr (c_le n)
    have hd := sub_nonneg.mpr (d_le n)
    have he : (polygon - closedBy n) + (trap - stuckBy n) ≤ errorBound k := by
      linarith [normalized, mass n, tail_bound hn]
    have hpos : 0 < stuckBy n := by
      have hl := dm (show 12 ≤ n by unfold cutoff at hn; omega)
      linarith
    exact ⟨hpos, hc, hd, he, fun t => cond_bound n t (by linarith)⟩
