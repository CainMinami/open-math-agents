import OMAReductions.R_knotted_polygon_growth_rate_equals_unknot_R2_H2_R1_H2_R1

-- Reduction knotted-polygon-growth-rate-equals-unknot.R2.H2.R1.H2.R1.H1.R1 of step knotted-polygon-growth-rate-equals-unknot.R2.H2.R1.H2.R1.H1
-- Credit: @bigdog69-lab
-- Generation step by @PythonProgrammer77.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/425347
-- Mathematical proof of the two geometric inputs, with an illustrated construction:
-- Source: https://github.com/bigdog69-lab/open-math-agents/blob/bbd79cdbc0c66763e9ab6b483120a9446dad0b6c/research/chemistry/knot-switches/Switches.pdf

/-!
The two inputs concern geometry. Neither mentions a permutation or an induction
principle. Starting with the first diagram, we choose the signs of all the
bridges. We verify all intermediate polygons, the transpositions of the
directions, and the descending order needed by the second input. The length
of a representative need not be the length of the original polygon.
-/

namespace OMA.R_knotted_polygon_growth_rate_equals_unknot_R2_H2_R1_H2_R1_H1_R1

open OMA.S_knotted_polygon_growth_rate_equals_unknot

/-- Each type has a lattice diagram with disjoint four-step bridges.
The projection uses each nonconstant edge only once and has only double
visits, away from the base. A bridge at s has plateau height v s on indices
s+1 through s+3. Every nonconsecutive double visit is its midpoint and
the zero-height visit c s, in some order. See pp. 2–4 of the source. -/
def H1 : Prop :=
  ∀ n (q : Fin n → Fin 3 → ℤ), q ∈ polygons n →
    ∃ (m : ℕ) (x : Fin m → Fin 3 → ℤ) (S : Finset ℕ) (v : ℕ → ℤ) (c : ℕ → ℕ),
      x ∈ polygons m ∧ AmbientIsotopic (curve x) (curve q) ∧
      let p : Fin m → ℤ × ℤ := fun i => (x i 0, x i 1)
      (∀ i j : Fin m, i.val < j.val → p i = p j →
        0 < i.val ∧ ∀ k, p k = p i → k = i ∨ k = j) ∧
      (∀ i j, p i ≠ p (finRotate m i) →
        ((p i = p j ∧ p (finRotate m i) = p (finRotate m j)) ∨
          (p i = p (finRotate m j) ∧ p (finRotate m i) = p j)) → i = j) ∧
      (∀ i j, p i = p j → x i 2 ≠ 0 → x j 2 ≠ 0 → i = j) ∧
      (∀ s ∈ S, ∀ t ∈ S, s < t → s + 4 ≤ t) ∧
      (∀ s ∈ S, s + 4 < m ∧ v s ≠ 0 ∧
        (∀ i : Fin m, i.val = s ∨ i.val = s + 4 ∨ i.val = c s → x i 2 = 0) ∧
        ∀ i : Fin m, s < i.val → i.val ≤ s + 3 → x i 2 = v s) ∧
      (∀ i j : Fin m, i.val + 1 < j.val → p i = p j →
        ∃ s ∈ S, (i.val = s + 2 ∧ j.val = c s) ∨ (j.val = s + 2 ∧ i.val = c s))

/-- The descending diagram criterion. Collapse consecutive equal visits
in projection (isolated vertical steps), then earlier visits lie strictly
above later ones. See the height construction on p. 4 of the source. -/
def H2 : Prop :=
  ∀ m (y : Fin m → Fin 3 → ℤ), y ∈ polygons m →
    let p : Fin m → ℤ × ℤ := fun i => (y i 0, y i 1)
    (∀ i j : Fin m, i.val < j.val → p i = p j →
      0 < i.val ∧ ∀ k, p k = p i → k = i ∨ k = j) ∧
    (∀ i j, p i ≠ p (finRotate m i) →
      ((p i = p j ∧ p (finRotate m i) = p (finRotate m j)) ∨
        (p i = p (finRotate m j) ∧ p (finRotate m i) = p j)) → i = j) →
    (∀ i j : Fin m, i.val + 1 < j.val → p i = p j → y j 2 < y i 2) →
    AmbientIsotopic (curve y) (curve square)

theorem cyclic_next {m : ℕ} (i : Fin m) :
    (finRotate m i).val = i.val + 1 ∨
      (finRotate m i).val = 0 ∧ i.val + 1 = m := by
  cases m with
  | zero => exact Fin.elim0 i
  | succ n =>
    rw [finRotate_apply, Fin.val_add_one]
    split
    · subst i
      exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl rfl

theorem same_curve {m : ℕ} (x : Fin m → Fin 3 → ℤ) :
    AmbientIsotopic (curve x) (curve x) :=
  ⟨fun _ => Homeomorph.refl _, continuous_snd, rfl, Set.image_id _⟩

theorem square_valid : square ∈ polygons 4 := by
  refine ⟨by decide, ?_, ?_, ?_⟩
  · intro i j hij
    have h0 := congrFun hij 0
    have h1 := congrFun hij 1
    fin_cases i <;> fin_cases j <;> first | rfl | contradiction
  · intro i hi
    have : i = 0 := Fin.ext hi
    subst i
    funext k
    fin_cases k <;> rfl
  · intro i
    fin_cases i <;> unfold Adjacent <;> rw [Fin.sum_univ_three] <;> decide

theorem vertical_coordinates {u w : Fin 3 → ℤ} (ha : Adjacent u w)
    (hz : u 2 ≠ w 2) (k : Fin 3) (hk : k ≠ 2) : u k = w k := by
  unfold Adjacent at ha
  rw [Fin.sum_univ_three] at ha
  have a := abs_nonneg (u 0 - w 0)
  have b := abs_nonneg (u 1 - w 1)
  have c := abs_pos.mpr (sub_ne_zero.mpr hz)
  have h0 : u 0 = w 0 := sub_eq_zero.mp (abs_eq_zero.mp (by omega))
  have h1 : u 1 = w 1 := sub_eq_zero.mp (abs_eq_zero.mp (by omega))
  fin_cases k
  · exact h0
  · exact h1
  · exact False.elim (hk rfl)

section
variable {m : ℕ} {x : Fin m → Fin 3 → ℤ}
variable {F : Finset ℕ → Fin m → Fin 3 → ℤ}

/- F U is obtained by negating the heights inside the bridges in U.
We separate the horizontal coordinates from the height equation. -/
variable (hp : ∀ U i k, k ≠ 2 → F U i k = x i k)
variable (hz : ∀ (U : Finset ℕ) (i : Fin m),
  F U i 2 = if ∃ s ∈ U, s < i.val ∧ i.val ≤ s + 3 then -x i 2 else x i 2)

include hp in
theorem projected (U : Finset ℕ) :
    (fun i => (F U i 0, F U i 1)) = (fun i => (x i 0, x i 1)) := by
  funext i
  exact Prod.ext (hp U i 0 (by decide)) (hp U i 1 (by decide))

include hz in
theorem zero_iff (U : Finset ℕ) (i : Fin m) : F U i 2 = 0 ↔ x i 2 = 0 := by
  rw [hz]
  split <;> simp

include hp hz in
theorem initial : F ∅ = x := by
  funext i k
  by_cases h : k = 2
  · subst k
    simp [hz]
  · exact hp ∅ i k h

include hp hz in
theorem simple_lift (hx : Function.Injective x)
    (hn : ∀ i j, (x i 0, x i 1) = (x j 0, x j 1) → x i 2 ≠ 0 → x j 2 ≠ 0 → i = j)
    (U : Finset ℕ) : Function.Injective (F U) := by
  intro i j hij
  have horiz (k : Fin 3) (hk : k ≠ 2) : x i k = x j k := by
    rw [← hp U i k hk, ← hp U j k hk, hij]
  have he : x i 2 = 0 ↔ x j 2 = 0 := by
    rw [← zero_iff hz U i, ← zero_iff hz U j, hij]
  by_cases hi : x i 2 = 0
  · apply hx
    funext k
    by_cases hk : k = 2
    · rw [hk, hi, he.mp hi]
    · exact horiz k hk
  · exact hn i j (Prod.ext (horiz 0 (by decide)) (horiz 1 (by decide))) hi
      (fun h => hi (he.mpr h))

include hp hz in
theorem rooted_lift (hr : ∀ i : Fin m, i.val = 0 → x i = 0)
    (U : Finset ℕ) (i : Fin m) (hi : i.val = 0) : F U i = 0 := by
  have h := hr i hi
  funext k
  by_cases hk : k = 2
  · subst k
    exact (zero_iff hz U i).mpr (congrFun h 2)
  · rw [hp U i k hk, h]

include hz in
theorem untouched (U : Finset ℕ) (s : ℕ) (i : Fin m)
    (h : i.val ≤ s ∨ s + 3 < i.val) :
    F (insert s U) i 2 = F U i 2 := by
  have eqv : (∃ t ∈ insert s U, t < i.val ∧ i.val ≤ t + 3) ↔
      (∃ t ∈ U, t < i.val ∧ i.val ≤ t + 3) := by
    constructor
    · rintro ⟨t, ht, hl, hr⟩
      rcases Finset.mem_insert.mp ht with rfl | hb
      · omega
      · exact ⟨t, hb, hl, hr⟩
    · rintro ⟨t, ht, hpair⟩
      exact ⟨t, Finset.mem_insert_of_mem ht, hpair⟩
  rw [hz, hz]
  simp only [eqv]

variable {S : Finset ℕ} {v : ℕ → ℤ} {c : ℕ → ℕ}
variable (gap : ∀ s ∈ S, ∀ t ∈ S, s < t → s + 4 ≤ t)
variable (bridges : ∀ s ∈ S, s + 4 < m ∧ v s ≠ 0 ∧
  (∀ i : Fin m, i.val = s ∨ i.val = s + 4 ∨ i.val = c s → x i 2 = 0) ∧
  ∀ i : Fin m, s < i.val → i.val ≤ s + 3 → x i 2 = v s)

include hz gap bridges in
theorem plateau {U : Finset ℕ} (hU : U ⊆ S) {s : ℕ} (hs : s ∈ S)
    (i : Fin m) (hl : s < i.val) (hr : i.val ≤ s + 3) :
    F U i 2 = if s ∈ U then -v s else v s := by
  have hxy := (bridges s hs).2.2.2 i hl hr
  rw [hz, hxy]
  by_cases h : s ∈ U
  · exact (if_pos (show ∃ t ∈ U, t < i.val ∧ i.val ≤ t + 3 from
      ⟨s, h, hl, hr⟩)).trans (if_pos h).symm
  have none : ¬ ∃ t ∈ U, t < i.val ∧ i.val ≤ t + 3 := by
    rintro ⟨t, ht, a, b⟩
    rcases lt_trichotomy s t with hst | rfl | hts
    · have := gap s hs t (hU ht) hst
      omega
    · exact h ht
    · have := gap t (hU ht) s hs hts
      omega
  rw [if_neg none, if_neg h]

include hp hz gap bridges in
/-- On switching one bridge the two vertical directions trade places.
No endpoint of a bridge crosses the base point in cyclic order. -/
theorem change_one (hadj : ∀ i, Adjacent (x i) (x (finRotate m i)))
    {U : Finset ℕ} (hU : U ⊆ S) {s : ℕ} (hs : s ∈ S) (hu : s ∉ U) :
    ∃ a b : Fin m, a.val = s ∧ b.val = s + 3 ∧
      ∀ l, F U (finRotate m l) - F U l =
        F (insert s U) (finRotate m (Equiv.swap a b l)) -
          F (insert s U) (Equiv.swap a b l) := by
  obtain ⟨hsize, hv, hzero, hhigh⟩ := bridges s hs
  let a : Fin m := ⟨s, by omega⟩
  let b : Fin m := ⟨s + 3, by omega⟩
  have ha : a.val = s := rfl
  have hb : b.val = s + 3 := rfl
  have ha' : (finRotate m a).val = s + 1 := by
    have := cyclic_next a
    omega
  have hb' : (finRotate m b).val = s + 4 := by
    have := cyclic_next b
    omega
  have hu' : insert s U ⊆ S := Finset.insert_subset hs hU
  have lowA := hzero a (.inl ha)
  have lowB := hzero (finRotate m b) (.inr (.inl hb'))
  have upA := hhigh (finRotate m a) (by omega) (by omega)
  have upB := hhigh b (by omega) (by omega)
  have va := vertical_coordinates (hadj a) (by rw [lowA, upA]; exact Ne.symm hv)
  have vb := vertical_coordinates (hadj b) (by rw [upB, lowB]; exact hv)
  have before (i : Fin m) (hl : s < i.val) (hr : i.val ≤ s + 3) :
      F U i 2 = v s := by
    rw [plateau hz gap bridges hU hs i hl hr, if_neg hu]
  have after (i : Fin m) (hl : s < i.val) (hr : i.val ≤ s + 3) :
      F (insert s U) i 2 = -v s := by
    rw [plateau hz gap bridges hu' hs i hl hr, if_pos (Finset.mem_insert_self s U)]
  refine ⟨a, b, ha, hb, ?_⟩
  intro l
  funext k
  simp only [Pi.sub_apply]
  by_cases la : l = a
  · subst l
    rw [Equiv.swap_apply_left]
    by_cases hk : k = 2
    · subst k
      rw [before (finRotate m a) (by omega) (by omega),
        after b (by omega) (by omega), (zero_iff hz U a).mpr lowA,
        (zero_iff hz (insert s U) _).mpr lowB]
      simp
    · rw [hp _ _ _ hk, hp _ _ _ hk, hp _ _ _ hk, hp _ _ _ hk, va k hk, vb k hk]
      simp
  by_cases lb : l = b
  · subst l
    rw [Equiv.swap_apply_right]
    by_cases hk : k = 2
    · subst k
      rw [before b (by omega) (by omega),
        after (finRotate m a) (by omega) (by omega), (zero_iff hz U _).mpr lowB,
        (zero_iff hz (insert s U) _).mpr lowA]
      simp
    · rw [hp _ _ _ hk, hp _ _ _ hk, hp _ _ _ hk, hp _ _ _ hk, va k hk, vb k hk]
      simp
  rw [Equiv.swap_apply_of_ne_of_ne la lb]
  by_cases hk : k = 2
  · subst k
    have hc := cyclic_next l
    have hla : l.val ≠ a.val := fun e => la (Fin.ext e)
    have hlb : l.val ≠ b.val := fun e => lb (Fin.ext e)
    by_cases mid : s < l.val ∧ l.val < s + 3
    · rw [before l (by omega) (by omega), before (finRotate m l) (by omega) (by omega),
          after l (by omega) (by omega), after (finRotate m l) (by omega) (by omega)]
      simp
    · rw [untouched hz U s l (by omega), untouched hz U s (finRotate m l) (by omega)]
  · rw [hp _ _ _ hk, hp _ _ _ hk, hp _ _ _ hk, hp _ _ _ hk]

end

/-- Adjacency transfers across a transposition because every direction
in the new polygon occurs in the old polygon. -/
theorem adjacent_directions {m : ℕ} {x y : Fin m → Fin 3 → ℤ}
    {a b : Fin m} (hx : ∀ i, Adjacent (x i) (x (finRotate m i)))
    (h : ∀ l, x (finRotate m l) - x l =
      y (finRotate m (Equiv.swap a b l)) - y (Equiv.swap a b l)) :
    ∀ i, Adjacent (y i) (y (finRotate m i)) := by
  intro i
  obtain ⟨l, rfl⟩ := (Equiv.swap a b).surjective i
  unfold Adjacent
  refine Eq.trans (Finset.sum_congr rfl ?_) (hx l)
  intro k _
  have hdir := congrFun (h l) k
  simp only [Pi.sub_apply] at hdir
  rw [abs_sub_comm, ← hdir, abs_sub_comm]

/-- Select precisely the bridges that put the later visit above the
earlier one. The induction is over arbitrary subsets of the available
bridges, without a bound on their number or on the polygon length. -/
theorem main : H1 → H2 → OMA.R_knotted_polygon_growth_rate_equals_unknot_R2_H2_R1_H2_R1.H1 := by
  intro diagram descending P hsq propagate d q hq
  obtain ⟨m, x, S, v, c, hx, hxq, visits, segments, separated, gap, bridges, cover⟩ :=
    diagram d q hq
  let F : Finset ℕ → Fin m → Fin 3 → ℤ := fun U i k =>
    if k = 2 ∧ ∃ s ∈ U, s < i.val ∧ i.val ≤ s + 3 then -x i k else x i k
  have hp : ∀ U i k, k ≠ 2 → F U i k = x i k := by
    intro U i k hk
    exact if_neg (fun h => hk h.1)
  have hz : ∀ (U : Finset ℕ) (i : Fin m),
      F U i 2 = if ∃ s ∈ U, s < i.val ∧ i.val ≤ s + 3 then -x i 2 else x i 2 := by
    intro U i
    simp [F]
  have hm : 3 ≤ m := hx.1
  let base : Fin m := ⟨0, by omega⟩
  -- The transposition at equal indices lets us change representatives.
  have identity (w : Fin m → Fin 3 → ℤ) :
      ∀ l, w (finRotate m l) - w l =
        w (finRotate m (Equiv.swap base base l)) - w (Equiv.swap base base l) := by
    intro l
    rw [Equiv.swap_self]
    rfl
  have reach (U : Finset ℕ) (hU : U ⊆ S) :
      F U ∈ polygons m ∧ (P m (F U) → P d q) := by
    induction U using Finset.induction_on with
    | empty =>
      rw [initial hp hz]
      exact ⟨hx, propagate d m m q x x x base base hq hx hx hx hxq
        (same_curve x) (identity x)⟩
    | @insert s U hu ih =>
      have hs : s ∈ S := hU (Finset.mem_insert_self s U)
      have sub : U ⊆ S := fun _ h => hU (Finset.mem_insert_of_mem h)
      obtain ⟨hprev, hreturn⟩ := ih sub
      obtain ⟨a, b, _, _, hswap⟩ := change_one hp hz gap bridges hx.2.2.2 sub hs hu
      have hnext : F (insert s U) ∈ polygons m :=
        ⟨hm, simple_lift hp hz hx.2.1 separated _, rooted_lift hp hz hx.2.2.1 _,
          adjacent_directions hprev.2.2.2 hswap⟩
      refine ⟨hnext, fun h => hreturn ?_⟩
      exact propagate m m m _ _ _ _ a b hprev hnext hprev hnext
        (same_curve _) (same_curve _) hswap h
  let D := S.filter fun s =>
    (s + 2 < c s ∧ v s < 0) ∨ (c s < s + 2 ∧ 0 < v s)
  have hD : D ⊆ S := Finset.filter_subset _ _
  obtain ⟨hvalid, backward⟩ := reach D hD
  apply backward
  have hend : AmbientIsotopic (curve (F D)) (curve square) := by
    apply descending m (F D) hvalid
    · rw [projected hp]
      exact ⟨visits, segments⟩
    · intro i j hij same
      rw [projected hp] at same
      obtain ⟨s, hs, hpair⟩ := cover i j hij same
      have hzero := (bridges s hs).2.2.1
      have hv := (bridges s hs).2.1
      have criterion : s ∈ D ↔
          (s + 2 < c s ∧ v s < 0) ∨ (c s < s + 2 ∧ 0 < v s) := by
        simp only [D, Finset.mem_filter, hs, true_and]
      rcases hpair with ⟨a, b⟩ | ⟨a, b⟩
      · have hzj := (zero_iff hz D j).mpr (hzero j (.inr (.inr b)))
        rw [hzj, plateau hz gap bridges hD hs i (by omega) (by omega)]
        by_cases hd : s ∈ D
        · rw [if_pos hd]
          have := criterion.mp hd
          omega
        · rw [if_neg hd]
          have := mt criterion.mpr hd
          omega
      · have hzi := (zero_iff hz D i).mpr (hzero i (.inr (.inr b)))
        rw [hzi, plateau hz gap bridges hD hs j (by omega) (by omega)]
        by_cases hd : s ∈ D
        · rw [if_pos hd]
          have := criterion.mp hd
          omega
        · rw [if_neg hd]
          have := mt criterion.mpr hd
          omega
  exact propagate m 4 m _ square _ _ base base hvalid square_valid hvalid hvalid
    (same_curve _) hend (identity _) hsq

end OMA.R_knotted_polygon_growth_rate_equals_unknot_R2_H2_R1_H2_R1_H1_R1
