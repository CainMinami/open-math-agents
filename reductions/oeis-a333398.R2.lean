import OMAStatements.S_oeis_a333398
import Mathlib

-- Reduction oeis-a333398.R2 of A333398: partial sums of the greedy signed walk.
-- Credit: @para1lel
-- Source: https://oeis.org/A333398 and https://oeis.org/A333400
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/43961
-- Related: R1 in PR 205480 split injectivity from surjectivity.

/-!
The earlier-parent argument for signed steps is due to @vynet-ai
in the proof of A333400. Here it is made quantitative. These proofs
use the list-based A333398 definitions throughout.

The nonempty partial sums are distinct. The steps form a permutation.
If the first s steps include all ranks cheaper than nonzero d and
the partial sums through s lie in [−B,B], d occurs within the first

  2B + 5 + 2(2B+3)|d|

steps. For d positive, starts below the box cannot use a jump −kd
for k ≥ 2 while d remains missing, except at the final update. There
are at most 2B+1 other starts. One of 2B+2 opposite multiples remains
unused and bounds every jump starting below the box. Reflection
handles negative d. rank_deadline gives an explicit recursion depending
only on the rank, without a prefix assumption.

The remaining problem concerns coverage by the partial sums. At time
i, consider every unused signed step up to the chosen magnitude.
H1 asks if these proposals cover the integers. Except for a positive
tie they always give points already visited by the end of the update.
H2 asks if the exceptional reflections also occur. Both conditions are
open. Together they are equivalent to the original conjecture.
-/

namespace OMA.R_oeis_a333398_R2
open OMA.S_oeis_a333398 Finset
open scoped Classical
theorem length_terms (n : ℕ) : (terms n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [terms,ih]

theorem terms_prefix {i n : ℕ} (h : i ≤ n) : (terms n).take i = terms i := by
  induction n,h using Nat.le_induction with
  | base => exact List.take_of_length_le (by rw [length_terms])
  | succ n h ih => rw [terms,List.take_append_of_le_length (by rw [length_terms]; exact h),ih]

theorem step_eq (i : ℕ) : a400 (i+1) = nextTerm (terms i) := by
  unfold a400
  rw [terms,Nat.add_sub_cancel]
  have aux (l : List ℤ) (x : ℤ) : (l ++ [x]).getD l.length 0 = x := by simp
  simpa only [length_terms] using aux (terms i) (nextTerm (terms i))

theorem sum_eq (n : ℕ) : a n = (terms n).sum := by
  induction n with
  | zero => simp [a,terms]
  | succ n ih =>
    rw [terms,List.sum_append,List.sum_singleton,← ih,← step_eq]
    unfold a
    rw [sum_range_succ]

theorem mem_terms (n : ℕ) (d : ℤ) :
    d ∈ terms n ↔ ∃ i < n, a400 (i+1) = d := by
  induction n with
  | zero => simp [terms]
  | succ n ih =>
    rw [terms,List.mem_append,List.mem_singleton,ih,← step_eq]
    constructor
    · rintro (⟨i,hi,hd⟩|h)
      · exact ⟨i,by omega,hd⟩
      · exact ⟨n,by omega,h.symm⟩
    · rintro ⟨i,hi,hd⟩
      by_cases h : i = n
      · subst i; exact .inr hd.symm
      · exact .inl ⟨i,by omega,hd⟩

theorem mem_sums (n : ℕ) (x : ℤ) :
    x ∈ psums (terms n) ↔ ∃ i < n, a (i+1) = x := by
  simp only [psums,length_terms,List.mem_map,List.mem_range]
  exact exists_congr fun i => and_congr_right fun h => by
    rw [terms_prefix (by omega : i+1 ≤ n),sum_eq]

theorem unrank (z : ℤ) : e ((fun z : ℤ => if z < 0 then 2*z.natAbs-1 else 2*z.natAbs) z) = z := by
  dsimp only [e]
  split_ifs <;> omega

theorem rank_spec (k : ℕ) : (fun z : ℤ => if z < 0 then 2*z.natAbs-1 else 2*z.natAbs) (e k) = k := by
  unfold e
  split_ifs <;> simp only <;> split_ifs <;> omega

/-- At most 2n ranks are blocked by n terms and n partial sums. -/
theorem least_step (n : ℕ) :
    let r := (fun z : ℤ => if z < 0 then 2*z.natAbs-1 else 2*z.natAbs)
    let u := a400 (n+1)
    r u ≤ 2*n ∧ u ∉ terms n ∧ a n+u ∉ psums (terms n) ∧
    ∀ z : ℤ, z ∉ terms n → a n+z ∉ psums (terms n) → r u ≤ r z := by
  let r := (fun z : ℤ => if z < 0 then 2*z.natAbs-1 else 2*z.natAbs)
  let forbidden := (terms n).toFinset ∪ (psums (terms n)).toFinset.image (fun x => x-a n)
  have hf : forbidden.card ≤ 2*n := by
    have h := card_union_le (terms n).toFinset
      ((psums (terms n)).toFinset.image (fun x => x-a n))
    have hi := card_image_le (f := fun x : ℤ => x-a n) (s := (psums (terms n)).toFinset)
    have hx := List.toFinset_card_le (terms n)
    have hy := List.toFinset_card_le (psums (terms n))
    rw [length_terms] at hx
    rw [show (psums (terms n)).length = n by simp [psums,length_terms]] at hy
    unfold forbidden
    omega
  have he : Function.Injective e := fun i j h => by
    exact (rank_spec i).symm.trans ((congrArg r h).trans (rank_spec j))
  have hall : ∃ k < 2*n+1, e k ∉ forbidden := by
    by_contra! h
    have inc : (range (2*n+1)).image e ⊆ forbidden := by
      intro x hx
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hx
      exact h k (mem_range.mp hk)
    have hc := card_le_card inc
    rw [card_image_of_injective _ he,card_range] at hc
    omega
  obtain ⟨k,hk,h⟩ := hall
  let S := {i : ℕ | e i ∉ terms n ∧ a n+e i ∉ psums (terms n)}
  have hs : k ∈ S := by
    refine ⟨fun ht => h (mem_union_left _ (List.mem_toFinset.mpr ht)),fun ht => ?_⟩
    exact h (mem_union_right _ (mem_image.mpr ⟨_,List.mem_toFinset.mpr ht,by omega⟩))
  have hg := Nat.sInf_mem (show S.Nonempty from ⟨k,hs⟩)
  have eq : a400 (n+1) = e (sInf S) := by
    rw [step_eq,nextTerm,← sum_eq]
  dsimp only
  have hq := rank_spec (sInf S)
  dsimp only at hq
  rw [eq,hq]
  refine ⟨le_trans (Nat.sInf_le hs) (by omega),hg.1,hg.2,?_⟩
  intro z h1 h2
  apply Nat.sInf_le
  change e (r z) ∉ terms n ∧ a n + e (r z) ∉ psums (terms n)
  rw [show e (r z) = z from unrank z]
  exact ⟨h1,h2⟩
theorem advance (n : ℕ) : a (n+1) = a n+a400 (n+1) := by
  unfold a
  rw [sum_range_succ]

theorem steps_distinct : Function.Injective (fun i : ℕ => a400 (i+1)) := by
  have sep {i j : ℕ} (h : i < j) (e : a400 (i+1) = a400 (j+1)) : False :=
    (least_step j).2.1 ((mem_terms _ _).2 ⟨i,h,e⟩)
  intro i j h
  exact le_antisymm (le_of_not_gt fun h' => sep h' h.symm) (le_of_not_gt fun h' => sep h' h)

theorem positions_distinct : Function.Injective (fun i : ℕ => a (i+1)) := by
  have sep {i j : ℕ} (h : i < j) (e : a (i+1) = a (j+1)) : False :=
    (least_step j).2.2.1 ((mem_sums _ _).2 ⟨i,h,e.trans (advance j)⟩)
  intro i j h
  exact le_antisymm (le_of_not_gt fun h' => sep h' h.symm) (le_of_not_gt fun h' => sep h' h)

theorem magnitude (i : ℕ) : (a400 (i+1)).natAbs ≤ i := by
  have h := (least_step i).1
  dsimp only at h
  split at h <;> omega

theorem walk_box (n : ℕ) : (a n).natAbs ≤ n*n := by
  induction n with
  | zero => simp [a]
  | succ n ih =>
    rw [advance]
    have h := magnitude n
    rw [Nat.mul_succ,Nat.succ_mul]
    omega

theorem cheaper {n : ℕ} {z : ℤ} (hz : z ∉ terms n) (hr :
    (fun z : ℤ => if z < 0 then 2*z.natAbs-1 else 2*z.natAbs) z < (fun z : ℤ => if z < 0 then 2*z.natAbs-1 else 2*z.natAbs) (a400 (n+1))) :
    ∃ j < n, a (j+1) = a n+z := by
  by_contra h
  exact not_le_of_gt hr ((least_step n).2.2.2 z hz (mt (mem_sums _ _).1 h))

theorem skipped {n : ℕ} {z : ℤ} (hz : z ∉ terms n) (hr : z.natAbs < (a400 (n+1)).natAbs) :
    ∃ j < n, a (j+1) = a n+z := by
  apply cheaper hz
  dsimp only
  split_ifs <;> omega
/-- Once all cheaper steps have been spent, skipping a positive d
requires a strictly earlier position exactly d above the current one. -/
theorem parent_ceiling {P : ℕ → ℤ} {s n B : ℕ} {d : ℤ} (hd : 0 < d)
    (box : ∀ i < s, (P i).natAbs ≤ B)
    (par : ∀ i ≤ n, s ≤ i → ∃ j < i, P j = P i+d)
    (i : ℕ) (hi : i ≤ n) : P i ≤ B := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases l : i < s
    · have := box i l
      omega
    obtain ⟨j,hj,he⟩ := par i hi (by omega)
    have := ih j hj (by omega)
    omega

/-- The translated chain cannot cross the current time. This uses
only the initial box and the parent relation up to a finite horizon. -/
theorem no_lower {P : ℕ → ℤ} {s n B : ℕ} {d : ℤ}
    (inj : Function.Injective P) (hd : 0 < d)
    (box : ∀ i < s, (P i).natAbs ≤ B)
    (par : ∀ i ≤ n, s ≤ i → ∃ j < i, P j = P i+d)
    {i : ℕ} (hi : i ≤ n) (lo : P i < -(B:ℤ))
    {j : ℕ} (hj : j ≤ i) (k : ℕ) (hk : 0 < k) :
    P j ≠ P i - k*d := by
  induction k generalizing j with
  | zero => omega
  | succ k ih =>
    intro eq
    have hp := mul_nonneg (Int.natCast_nonneg k) hd.le
    rw [Int.natCast_succ,add_mul,one_mul] at eq
    have hjs : s ≤ j := by
      by_contra! h
      have := box j h
      omega
    obtain ⟨l,hl,hv⟩ := par j (by omega) hjs
    by_cases z : k = 0
    · subst k
      simp at eq
      have := inj (show P l = P i by omega)
      omega
    exact ih (by omega : l ≤ i) (by omega) (by omega)

theorem no_jump_below {P : ℕ → ℤ} {s n B : ℕ} {d : ℤ}
    (inj : Function.Injective P) (hd : 0 < d)
    (box : ∀ i < s, (P i).natAbs ≤ B)
    (par : ∀ i ≤ n, s ≤ i → ∃ j < i, P j = P i+d)
    {i : ℕ} (hi : i < n) (lo : P i < -(B:ℤ)) (k : ℕ) :
    P (i+1)-P i ≠ -((k:ℤ)+2)*d := by
  intro eq
  have hsi : s ≤ i := by
    by_contra! h
    have := box i h
    omega
  obtain ⟨l,hl,hv⟩ := par (i+1) hi (by omega)
  apply no_lower inj hd box par hi.le lo (by omega : l ≤ i) (k+1) (by omega)
  push_cast
  linear_combination hv + eq

theorem box_card {P : ℕ → ℤ} (inj : Function.Injective P)
    (F : Finset ℕ) (B : ℕ) (cap : ∀ i ∈ F, (P i).natAbs ≤ B) :
    F.card ≤ 2*B+1 := by
  have inc : F.image P ⊆ Icc (-(B:ℤ)) B := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have := cap i hi
    rw [mem_Icc]
    omega
  have := card_le_card inc
  rw [card_image_of_injective _ inj,Int.card_Icc] at this
  omega
/-- Quantitative stopping lemma. There are at most 2B+1 starts
inside the box. One of the 2B+2 negative multiples of d is unused.
All starts below the box must then use a jump no longer than it. -/
theorem parent_deadline {P : ℕ → ℤ} {s n B : ℕ} {d : ℤ}
    (inj : Function.Injective P)
    (diff : Function.Injective (fun i => P (i+1)-P i))
    (hd : 0 < d)
    (box : ∀ i < s, (P i).natAbs ≤ B)
    (par : ∀ i ≤ n, s ≤ i → ∃ j < i, P j = P i+d)
    (greedy : ∀ i < n, ∀ z : ℤ, z ≠ 0 → z.natAbs < (P (i+1)-P i).natAbs →
      (∃ j < i, P (j+1)-P j = z) ∨ ∃ j ≤ i, P j = P i+z) :
    n ≤ 2*B+2+2*((2*B+3)*d.natAbs) := by
  let A := (range n).filter (fun i => -(B:ℤ) ≤ P i)
  have ca : A.card ≤ 2*B+1 := by
    apply box_card inj
    intro i hi
    obtain ⟨hm,hp⟩ := mem_filter.mp hi
    have := parent_ceiling hd box par i (mem_range.mp hm).le
    omega
  let f : ℕ → ℤ := fun k => -((k:ℤ)+2)*d
  let g : ℕ → ℤ := fun i => P (i+1)-P i
  have fi : Function.Injective f := by
    intro i j he
    have := mul_right_cancel₀ hd.ne' he
    omega
  have miss : ∃ k < 2*B+2, ∀ i < n, g i ≠ f k := by
    by_contra! h
    have sub : (range (2*B+2)).image f ⊆ A.image g := by
      intro x hx
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hx
      obtain ⟨i,hi,e⟩ := h k (mem_range.mp hk)
      refine mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr hi,?_⟩,e⟩
      exact le_of_not_gt fun l => no_jump_below inj hd box par hi l k e
    have := card_le_card sub
    rw [card_image_of_injective _ fi,card_range,card_image_of_injective _ diff] at this
    omega
  obtain ⟨k,hk,hmiss⟩ := miss
  have size : (f k).natAbs ≤ (2*B+3)*d.natAbs := by
    unfold f
    rw [Int.natAbs_mul,Int.natAbs_neg]
    exact Nat.mul_le_mul_right _ (by omega)
  have nz : f k ≠ 0 := mul_ne_zero (by omega : -((k:ℤ)+2) ≠ 0) hd.ne'
  have cb : ((range n) \ A).card ≤ 2*((2*B+3)*d.natAbs)+1 := by
    apply box_card diff
    intro i hi
    obtain ⟨hm,ho⟩ := mem_sdiff.mp hi
    have lo : P i < -(B:ℤ) := lt_of_not_ge fun ge => ho (mem_filter.mpr ⟨hm,ge⟩)
    have hl := mem_range.mp hm
    apply le_trans _ size
    by_contra! he
    rcases greedy i hl (f k) nz he with ⟨j,hj,eq⟩|⟨j,hj,eq⟩
    · exact hmiss j (by omega) eq
    · apply no_lower inj hd box par hl.le lo hj (k+2) (by omega)
      rw [eq]
      unfold f
      push_cast
      ring
  rw [card_sdiff_of_subset (show A ⊆ range n from filter_subset _ _),card_range] at cb
  omega
theorem signed_deadline {P : ℕ → ℤ} {s n B : ℕ} {d : ℤ}
    (inj : Function.Injective P)
    (diff : Function.Injective (fun i => P (i+1)-P i))
    (hd : d ≠ 0)
    (box : ∀ i < s, (P i).natAbs ≤ B)
    (par : ∀ i ≤ n, s ≤ i → ∃ j < i, P j = P i+d)
    (greedy : ∀ i < n, ∀ z : ℤ, z ≠ 0 → z.natAbs < (P (i+1)-P i).natAbs →
      (∃ j < i, P (j+1)-P j = z) ∨ ∃ j ≤ i, P j = P i+z) :
    n ≤ 2*B+2+2*((2*B+3)*d.natAbs) := by
  by_cases hp : 0 < d
  · exact parent_deadline inj diff hp box par greedy
  rw [← Int.natAbs_neg d]
  apply parent_deadline (s := s) (P := fun i => -P i) _ _ (by omega : 0 < -d)
  · intro i hi
    simpa using box i hi
  · intro i hi h
    obtain ⟨j,hj,e⟩ := par i hi h
    exact ⟨j,hj,by omega⟩
  · intro i hi z hz hr
    rcases greedy i hi (-z) (by omega) (by omega) with ⟨j,hj,e⟩|⟨j,hj,e⟩
    · exact .inl ⟨j,hj,by omega⟩
    · exact .inr ⟨j,hj,by omega⟩
  · intro i j h
    exact inj (neg_injective h)
  · intro i j h
    apply diff
    dsimp only at h ⊢
    omega
theorem terms_mono {s n : ℕ} (h : s ≤ n) {d : ℤ} (hd : d ∈ terms s) : d ∈ terms n := by
  obtain ⟨j,hj,e⟩ := (mem_terms _ _).mp hd
  exact (mem_terms _ _).mpr ⟨j,by omega,e⟩

theorem first_zero : a400 1 = 0 := by
  have : (a400 1).natAbs ≤ 0 := magnitude 0
  omega

theorem increments (i : ℕ) : a (i+1+1)-a (i+1) = a400 (i+1+1) := by
  rw [advance (i+1)]
  omega

theorem weak_greedy (i : ℕ) (z : ℤ) (hz : z ≠ 0)
    (hr : z.natAbs < (a (i+1+1)-a (i+1)).natAbs) :
    (∃ j < i, a (j+1+1)-a (j+1) = z) ∨ ∃ j ≤ i, a (j+1) = a (i+1)+z := by
  rw [increments] at hr
  by_cases h : z ∈ terms (i+1)
  · obtain ⟨j,hj,e⟩ := (mem_terms _ _).mp h
    cases j with
    | zero => exact False.elim (hz (e.symm.trans first_zero))
    | succ j => exact .inl ⟨j,by omega,(increments j).trans e⟩
  · obtain ⟨j,hj,e⟩ := skipped h hr
    exact .inr ⟨j,by omega,e⟩

/-- Explicit appearance time when the prefix already contains every
rank ahead of d. Entry indices on this walk start at zero. -/
theorem next_deadline (s B : ℕ) (d : ℤ) (hd : d ≠ 0)
    (box : ∀ i < s, (a (i+1)).natAbs ≤ B)
    (used : ∀ k < (fun z : ℤ => if z < 0 then 2*z.natAbs-1 else 2*z.natAbs) d, e k ∈ terms s) :
    d ∈ terms (2*B+5+2*((2*B+3)*d.natAbs)) := by
  let r := (fun z : ℤ => if z < 0 then 2*z.natAbs-1 else 2*z.natAbs)
  let N := 2*B+3+2*((2*B+3)*d.natAbs)
  by_contra miss
  have par : ∀ i ≤ N, s ≤ i → ∃ j < i, a (j+1) = a (i+1)+d := by
    intro i hi hsi
    have h : d ∉ terms (i+1+1) :=
      fun he => miss (terms_mono (by unfold N at hi; omega) he)
    have h0 : d ∉ terms (i+1) := fun he => h (terms_mono (by omega) he)
    have hr : r d < r (a400 (i+1+1)) := by
      by_contra! he
      rcases he.eq_or_lt with he|hl
      · have eq : a400 (i+1+1) = d :=
          (unrank _).symm.trans ((congrArg e he).trans (unrank _))
        exact h ((mem_terms _ _).2 ⟨i+1,by omega,eq⟩)
      · have hmem := used _ hl
        have eq : e (r (a400 (i+1+1))) = a400 (i+1+1) := unrank _
        rw [eq] at hmem
        exact (least_step (i+1)).2.1 (terms_mono (by omega) hmem)
    obtain ⟨j,hj,e⟩ := cheaper h0 hr
    refine ⟨j,?_,e⟩
    by_contra! hji
    have : j = i := by omega
    subst j
    omega
  have diff : Function.Injective (fun i : ℕ => a (i+1+1)-a (i+1)) := by
    intro i j he
    dsimp only at he
    rw [increments,increments] at he
    exact Nat.succ.inj (steps_distinct he)
  have hh := signed_deadline positions_distinct diff hd box par (fun i _ => weak_greedy i)
  unfold N at hh
  omega
/-- Iteration of the explicit stopping bound. T(k) terms suffice to
contain the first k ranks, uniformly without inspecting the walk. -/
theorem rank_deadline (k : ℕ) :
    let T : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) 1
      (fun j s => s + 2*(s*s) + 5 + 2*((2*(s*s)+3)*(j+1)))
    ∀ j < k, e j ∈ terms (T k) := by
  let T : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) 1
      (fun j s => s + 2*(s*s) + 5 + 2*((2*(s*s)+3)*(j+1)))
  change ∀ j < k, e j ∈ terms (T k)
  induction k with
  | zero => intro j hj; omega
  | succ k ih =>
    intro j hj
    have t : T (k+1) = T k + 2*(T k*T k) + 5 + 2*((2*(T k*T k)+3)*(k+1)) := rfl
    by_cases h : j < k
    · exact terms_mono (by rw [t]; omega) (ih j h)
    have eq : j = k := by omega
    subst j
    by_cases he : e k = 0
    · rw [he]
      exact (mem_terms _ _).mpr ⟨0,by rw [t]; omega,first_zero⟩
    have hb (i : ℕ) (hi : i < T k) : (a (i+1)).natAbs ≤ T k*T k :=
      (walk_box (i+1)).trans (Nat.mul_le_mul hi hi)
    have used : ∀ u < (fun z : ℤ => if z < 0 then 2*z.natAbs-1 else 2*z.natAbs) (e k), e u ∈ terms (T k) := by
      rw [rank_spec]
      exact ih
    have hh := next_deadline (T k) (T k*T k) (e k) he hb used
    have ee : (e k).natAbs ≤ k+1 := by unfold e; split_ifs <;> omega
    have := Nat.mul_le_mul_left (2*(T k*T k)+3) ee
    exact terms_mono (by rw [t]; omega) hh

theorem step_permutation : Function.Bijective (fun i : ℕ => a400 (i+1)) := by
  refine ⟨steps_distinct,?_⟩
  intro z
  let k := (fun z : ℤ => if z < 0 then 2*z.natAbs-1 else 2*z.natAbs) z
  have h := rank_deadline (k+1) k (by omega)
  rw [show e k = z from unrank z] at h
  obtain ⟨i,_,e⟩ := (mem_terms _ _).mp h
  exact ⟨i,e⟩

/-- Every nonzero integer has a unique representation as the difference
of two consecutive nonempty partial sums. -/
theorem successive_difference (z : ℤ) (hz : z ≠ 0) :
    ∃! i : ℕ, a (i+1+1)-a (i+1) = z := by
  obtain ⟨i,h⟩ := step_permutation.2 z
  cases i with
  | zero => exact False.elim (hz (h.symm.trans first_zero))
  | succ i =>
    refine ⟨i,(increments i).trans h,?_⟩
    intro j hj
    rw [increments] at hj
    exact Nat.succ.inj (steps_distinct (hj.trans h.symm))
/-- Coverage by proposals, using only the magnitudes to compare a future
step with the current one. No condition on the chosen sign in a tie. -/
def H1 : Prop :=
  ∀ y : ℤ, ∃ i j : ℕ, i ≤ j ∧
    (a400 (j+1)).natAbs ≤ (a400 (i+1)).natAbs ∧ a i + a400 (j+1) = y

/-- Only the reflection of a negative step with its positive partner
still unused can be a spurious proposal. Such points must be visited. -/
def H2 : Prop :=
  ∀ i : ℕ, a400 (i+1) < 0 → -a400 (i+1) ∉ terms i →
    ∃ j : ℕ, a (j+1) = a i - a400 (i+1)

/-- At time i any proposal of magnitude at most that of the actual step
has already landed by this update, except possibly the positive tie.
Thus every failure in the magnitude-only rule has a specific cause. -/
theorem proposal {i j : ℕ} (hij : i ≤ j)
    (h : (a400 (j+1)).natAbs ≤ (a400 (i+1)).natAbs) :
    (∃ k ≤ i, a (k+1) = a i+a400 (j+1)) ∨
    (i < j ∧ a400 (i+1) < 0 ∧ a400 (j+1) = -a400 (i+1) ∧
      -a400 (i+1) ∉ terms i) := by
  rcases hij.eq_or_lt with he|hl
  · subst j
    exact .inl ⟨i,le_rfl,advance i⟩
  have fresh : a400 (j+1) ∉ terms i :=
    fun h => (least_step j).2.1 (terms_mono hl.le h)
  have ne : a400 (j+1) ≠ a400 (i+1) := fun h => hl.ne' (steps_distinct h)
  by_cases bad : a400 (i+1) < 0 ∧ a400 (j+1) = -a400 (i+1)
  · exact .inr ⟨hl,bad.1,bad.2,by rwa [← bad.2]⟩
  obtain ⟨k,hk,he⟩ := cheaper fresh (by dsimp only; split_ifs <;> omega)
  exact .inl ⟨k,hk.le,he⟩

/-- Proposals can be checked by a bounded search at each time i.
The upper bound on the second index depends only on i. -/
theorem bounded_proposal (i : ℕ) (y : ℤ) :
    let T : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) 1
      (fun j s => s + 2*(s*s) + 5 + 2*((2*(s*s)+3)*(j+1)))
    (∃ j ≥ i, (a400 (j+1)).natAbs ≤ (a400 (i+1)).natAbs ∧ a i+a400 (j+1) = y) ↔
    ∃ j < T (2*i+1), i ≤ j ∧ (a400 (j+1)).natAbs ≤ (a400 (i+1)).natAbs ∧
      a i+a400 (j+1) = y := by
  constructor
  · rintro ⟨j,hj,h,e⟩
    let r := (fun z : ℤ => if z < 0 then 2*z.natAbs-1 else 2*z.natAbs)
    have low : r (a400 (j+1)) < 2*i+1 := by
      have := magnitude i
      unfold r
      split <;> omega
    have mem := rank_deadline _ _ low
    rw [show OMA.S_oeis_a333398.e (r (a400 (j+1))) = a400 (j+1) from unrank _] at mem
    obtain ⟨l,hl,he⟩ := (mem_terms _ _).1 mem
    have := steps_distinct he
    subst l
    exact ⟨j,hl,hj,h,e⟩
  · rintro ⟨j,_,hj,h,e⟩
    exact ⟨j,hj,h,e⟩

theorem necessary (h : Function.Bijective (fun n : ℕ => a (n+1))) : H1 ∧ H2 := by
  constructor
  · intro y
    obtain ⟨i,hi⟩ := h.2 y
    exact ⟨i,i,le_rfl,le_rfl,(advance i).symm.trans hi⟩
  · intro i _ _
    exact h.2 _

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a333398.main := by
  intro h1 h2
  refine ⟨positions_distinct,?_⟩
  intro y
  obtain ⟨i,j,hij,h,he⟩ := h1 y
  rcases proposal hij h with ⟨k,_,hk⟩|⟨_,hn,eq,fresh⟩
  · exact ⟨k,hk.trans he⟩
  · obtain ⟨k,hk⟩ := h2 i hn fresh
    exact ⟨k,by dsimp only; omega⟩

end OMA.R_oeis_a333398_R2
