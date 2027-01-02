import OMAReductions.R_uniform_rwise_t_intersection_extremal_R2

/-
Source: https://arxiv.org/abs/2612.29659, Section 1.
Credit: @djinyus. Trace formulation and scoring from @MonMothma1ABY
in uniform-rwise-t-intersection-extremal.R2.

Instead of testing families of all traces, use only antichains of
minimal rows. A bad tuple stays bad on replacing any row by a subset.
In the record family this replacement cannot be strict: it would
increase the sum of the holes, which is fixed on all bad tuples.
Thus all pivot rows are minimal and the critical hypergraph is
unchanged. All rows above a generator except that generator itself
are free. The reverse operation on a competitor is safe because
any bad tuple in its upper shadow would descend to the generators.

The remaining comparisons concern antichains with every generator
active (H1) and those with additional free generators (H2).
-/

namespace OMA.R_uniform_rwise_t_intersection_extremal_R2_H2_R1

open Finset OMA.S_uniform_rwise_t_intersection_extremal
open scoped Classical

def H1 : Prop :=
  ∀ r t k n p : ℕ, 3 ≤ r → 2 ≤ t → t+r ≤ k → r*k ≤ (r-1)*n →
  (n-t).choose (k-t) < k.choose (t+(r-2)) * (n-(t+(r-2))).choose (k-(t+(r-2))) →
  t+r ≤ p → p < n →
  let M := initialSegment n p
  let q := n-(p+1)
  let x := fun A : Finset (Fin n) => k-A.card
  let a := fun A : Finset (Fin n) => (M \ A).card
  let bad := fun G : Fin r → Finset (Fin n) =>
    ∀ l ≤ p, l < t + ∑ i, (initialSegment n l \ G i).card
  let shadow := fun C : Finset (Finset (Fin n)) =>
    M.powerset.filter fun A => A.card ≤ k ∧ ∃ B ∈ C, B ⊆ A
  let anti := fun C : Finset (Finset (Fin n)) =>
    ∀ A ∈ C, ∀ B ∈ C, B ⊆ A → B = A
  ∀ C P : Finset (Finset (Fin n)),
  anti C → P = C →
  let E := fun G => (∀ i, G i ∈ C) ∧ bad G
  let w := ∑ A ∈ shadow C, if A ∈ P then q.choose (x A-1) else (q+1).choose (x A)
  (∀ A ∈ C, A ⊆ M ∧ A.card ≤ k ∧ x A ≤ n-p) →
  (∀ A ∈ C, ∀ D ⊆ M, D.card ≤ k →
    (∀ l ≤ p, (initialSegment n l \ D).card ≤ (initialSegment n l \ A).card) →
    ∃ B ∈ C, B ⊆ D) →
  (∀ G, E G → t + ∑ i, a (G i) = p+1) →
  (∀ A, A ∈ P ↔ ∃ G, E G ∧ ∃ i, G i = A) →
  P.Nonempty → (∀ A ∈ P, 1 ≤ x A ∧ 1 ≤ a A) →
  (∀ I ⊆ P, ∀ J ⊆ P, Disjoint I J → J.Nonempty →
    (∀ G, E G → (∃ i, G i ∈ I) → ∃ i, G i ∈ J) →
    (∑ A ∈ I, q.choose (x A)) < ∑ A ∈ J, q.choose (x A-1)) →
  n+t+r-2 ≤ 2*k →
  (∃ G, E G ∧ ∃ i j, p+1-t < r * a (G i) ∧ r * a (G j) < p+1-t ∧
    q+1 < x (G i) + x (G j)) →
  (∀ U : Finset (Finset (Fin n)), anti U → (∀ A ∈ U, A ⊆ M ∧ A.card ≤ k) →
    (∀ G, (∀ i, G i ∈ U) → ¬bad G) → (∑ A ∈ shadow U, (q+1).choose (x A)) < w) →
  ∃ s ≤ min (k-t) ((n-t)/r), p+1 ≤ t+r*s ∧ w ≤ (H n k s (initialSegment n (t+r*s))).card

def H2 : Prop :=
  ∀ r t k n p : ℕ, 3 ≤ r → 2 ≤ t → t+r ≤ k → r*k ≤ (r-1)*n →
  (n-t).choose (k-t) < k.choose (t+(r-2)) * (n-(t+(r-2))).choose (k-(t+(r-2))) →
  t+r ≤ p → p < n →
  let M := initialSegment n p
  let q := n-(p+1)
  let x := fun A : Finset (Fin n) => k-A.card
  let a := fun A : Finset (Fin n) => (M \ A).card
  let bad := fun G : Fin r → Finset (Fin n) =>
    ∀ l ≤ p, l < t + ∑ i, (initialSegment n l \ G i).card
  let shadow := fun C : Finset (Finset (Fin n)) =>
    M.powerset.filter fun A => A.card ≤ k ∧ ∃ B ∈ C, B ⊆ A
  let anti := fun C : Finset (Finset (Fin n)) =>
    ∀ A ∈ C, ∀ B ∈ C, B ⊆ A → B = A
  ∀ C P : Finset (Finset (Fin n)),
  anti C → P ⊂ C →
  let E := fun G => (∀ i, G i ∈ C) ∧ bad G
  let w := ∑ A ∈ shadow C, if A ∈ P then q.choose (x A-1) else (q+1).choose (x A)
  (∀ A ∈ C, A ⊆ M ∧ A.card ≤ k ∧ x A ≤ n-p) →
  (∀ A ∈ C, ∀ D ⊆ M, D.card ≤ k →
    (∀ l ≤ p, (initialSegment n l \ D).card ≤ (initialSegment n l \ A).card) →
    ∃ B ∈ C, B ⊆ D) →
  (∀ G, E G → t + ∑ i, a (G i) = p+1) →
  (∀ A, A ∈ P ↔ ∃ G, E G ∧ ∃ i, G i = A) →
  P.Nonempty → (∀ A ∈ P, 1 ≤ x A ∧ 1 ≤ a A) →
  (∀ I ⊆ P, ∀ J ⊆ P, Disjoint I J → J.Nonempty →
    (∀ G, E G → (∃ i, G i ∈ I) → ∃ i, G i ∈ J) →
    (∑ A ∈ I, q.choose (x A)) < ∑ A ∈ J, q.choose (x A-1)) →
  n+t+r-2 ≤ 2*k →
  (∃ G, E G ∧ ∃ i j, p+1-t < r * a (G i) ∧ r * a (G j) < p+1-t ∧
    q+1 < x (G i) + x (G j)) →
  (∀ U : Finset (Finset (Fin n)), anti U → (∀ A ∈ U, A ⊆ M ∧ A.card ≤ k) →
    (∀ G, (∀ i, G i ∈ U) → ¬bad G) → (∑ A ∈ shadow U, (q+1).choose (x A)) < w) →
  ∃ s ≤ min (k-t) ((n-t)/r), p+1 ≤ t+r*s ∧ w ≤ (H n k s (initialSegment n (t+r*s))).card

set_option maxHeartbeats 1300000 in
theorem main : H1 → H2 → OMA.R_uniform_rwise_t_intersection_extremal_R2.H2 := by
  intro one two r t k n p hr ht hk hd big lo hp M q x a bad T P E w
    valid sat total active ne good exc dense pair record
  let C := T.filter fun A => ∀ B ∈ T, B ⊆ A → B = A
  let shadow := fun U : Finset (Finset (Fin n)) =>
    M.powerset.filter fun A => A.card ≤ k ∧ ∃ B ∈ U, B ⊆ A
  have sub : C ⊆ T := filter_subset _ _
  have anti (A) (ha : A ∈ C) (B) (hb : B ∈ C) (le : B ⊆ A) : B = A :=
    (mem_filter.mp ha).2 B (sub hb) le
  have contain (A) (ha : A ∈ T) : ∃ B ∈ C, B ⊆ A := by
    let V := T.filter (· ⊆ A)
    obtain ⟨B,hb,mn⟩ := V.exists_min_image Finset.card ⟨A,mem_filter.mpr ⟨ha,Subset.rfl⟩⟩
    obtain ⟨bt,ba⟩ := mem_filter.mp hb
    refine ⟨B,mem_filter.mpr ⟨bt,?_⟩,ba⟩
    intro D dt db
    exact eq_of_subset_of_card_le db (mn D (mem_filter.mpr ⟨dt,db.trans ba⟩))
  have mono {F G : Fin r → Finset (Fin n)} (le : ∀ i, F i ⊆ G i) (h : bad G) :
      bad F := by
    intro l hl
    apply (h l hl).trans_le
    exact Nat.add_le_add_left (sum_le_sum fun i _ =>
      card_le_card (sdiff_subset_sdiff (Subset.refl _) (le i))) _
  have pc : P ⊆ C := by
    intro A ha
    obtain ⟨G,hg,j,rfl⟩ := (active A).mp ha
    refine mem_filter.mpr ⟨hg.1 j,?_⟩
    intro B hb hB
    by_contra hn
    let F := Function.update G j B
    have le (i) : F i ⊆ G i := by
      by_cases h : i = j
      · subst i; simpa [F] using hB
      · simp [F,h]
    have hf : E F := by
      refine ⟨?_,mono le hg.2⟩
      intro i
      by_cases h : i = j
      · subst i; simpa [F] using hb
      · simpa [F,h] using hg.1 i
    have strict : a (G j) < a (F j) := by
      have small := card_lt_card (show B ⊂ G j from
        ⟨hB,fun rev => hn (Subset.antisymm hB rev)⟩)
      have bound := card_le_card (valid _ (hg.1 j)).1
      unfold a
      rw [show F j = B from Function.update_self ..,
        card_sdiff_of_subset (valid B hb).1,card_sdiff_of_subset (valid _ (hg.1 j)).1]
      omega
    have less : (∑ i, a (G i)) < ∑ i, a (F i) :=
      sum_lt_sum (fun i _ => card_le_card (sdiff_subset_sdiff (Subset.refl _) (le i)))
        ⟨j,mem_univ _,strict⟩
    have tg := total G hg
    have := total F hf
    omega
  have gen : shadow C = T := by
    ext A
    constructor
    · intro h
      obtain ⟨hm,hkA,B,hb,le⟩ := mem_filter.mp h
      exact sat B (sub hb) A (mem_powerset.mp hm) hkA fun l _ =>
        card_le_card (sdiff_subset_sdiff (Subset.refl _) le)
    · intro h
      exact mem_filter.mpr ⟨mem_powerset.mpr (valid A h).1,(valid A h).2.1,contain A h⟩
  have lift (U : Finset (Finset (Fin n)))
      (_ : ∀ A ∈ U, ∀ B ∈ U, B ⊆ A → B = A)
      (_ : ∀ A ∈ U, A ⊆ M ∧ A.card ≤ k)
      (no : ∀ G, (∀ i, G i ∈ U) → ¬ bad G) :
      (∑ A ∈ shadow U, (q+1).choose (x A)) < w := by
    apply record
    · intro A h
      exact ⟨mem_powerset.mp (mem_filter.mp h).1,(mem_filter.mp h).2.1⟩
    · intro G hg violation
      have ex (i : Fin r) : ∃ B ∈ U, B ⊆ G i := (mem_filter.mp (hg i)).2.2
      choose F hf le using ex
      exact no F hf (mono le violation)
  have he (G : Fin r → Finset (Fin n)) : ((∀ i, G i ∈ C) ∧ bad G) ↔ E G := by
    -- Being critical is equivalent on the two domains.
    exact ⟨fun h => ⟨fun i => sub (h.1 i),h.2⟩,
      fun h => ⟨fun i => pc ((active _).mpr ⟨G,h,i,rfl⟩),h.2⟩⟩
  have step := if h : P = C then
      one r t k n p hr ht hk hd big lo hp C P anti h
    else two r t k n p hr ht hk hd big lo hp C P anti
      ⟨pc,fun rev => h (Subset.antisymm pc rev)⟩
  have raw : M.powerset.filter (fun A => A.card ≤ k ∧ ∃ B ∈ C, B ⊆ A) = T := gen
  dsimp only at step
  unfold bad at he
  unfold M at raw
  simp only [raw,he] at step
  exact step (fun A h => valid A (sub h))
    (fun A h D hd' hd'' pref => contain D (sat A (sub h) D hd' hd'' pref))
    total active ne good exc dense pair lift

end OMA.R_uniform_rwise_t_intersection_extremal_R2_H2_R1
