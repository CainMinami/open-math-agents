import OMAReductions.R_oeis_a274318_R2

-- Reduction oeis-a274318.R2.H1.R1 of step oeis-a274318.R2.H1
-- Credit: @kumagi

/-!
OEIS A269526 and A274318. Draw an arrow i → j if T i j = v.
The intersection counted by the parent consists of peaks i → n → k
with both endpoints smaller than n. Use instead a triangular weight
on two-step returns, with no sign condition on the second step.

For a path going up twice, its endpoint distance is the sum of two
positive gaps. In each of the two positions these are distinct by the
Sudoku diagonal rule. The total spurious weight is at most w(w-1).
This part uses only nonrepetition, via the parent lemma mem.

H1 is proved. The remaining sufficient H2 asks for a lower bound
only at powers of two. It is stronger than the parent density claim.
-/
namespace OMA.R_oeis_a274318_R2_H1_R1

open OMA.S_oeis_a274318 Finset
open scoped Classical
noncomputable section

/-- A uniform bound for any family of paths and any kernel width. -/
def H1 : Prop := ∀ T : ℕ → ℕ → ℕ, IsSudokuArray T → ∀ v w : ℕ,
    ∀ (S : Finset ℕ) (a b : ℕ → ℕ),
    (∀ n ∈ S, 1 ≤ a n ∧ a n < n ∧ 1 ≤ b n ∧ T (a n) n = v ∧ T n (b n) = v) →
    (∑ n ∈ S, (2*w - Nat.dist (a n) (b n))) ≤
      2*w * (S.filter fun n => b n < n).card + w*(w-1)

/-- Open input on the column-position function f, which at value 1 is
the Greedy Queens permutation A065188. Only the step from f c to f (f c)
has a sign restriction. Test approximate returns to c, at dyadic scales. -/
def H2 : Prop := ∀ T : ℕ → ℕ → ℕ, IsSudokuArray T → ∀ v : ℕ, 1 ≤ v →
    ∀ f : ℕ → ℕ, (∀ c, 1 ≤ c → 1 ≤ f c ∧ f c ≤ v + 3*(c-1) ∧ T (f c) c = v) →
    ∃ K : ℕ, ∀ k ≥ K, let N : ℕ := 2^k
    ∃ w : ℕ, 0 < w ∧ 100*w ≤ N ∧
      21*N*w ≤ 100 * ∑ c ∈ Icc 1 (N + 2*w) with f c ≤ N ∧ f (f c) < f c,
        (2*w - Nat.dist (f (f c)) c)

/-- An upper-diagonal displacement labels at most one arrow. -/
lemma rigid {T : ℕ → ℕ → ℕ} (hT : IsSudokuArray T)
    {a b c d : ℕ} (ha : 1 ≤ a) (ab : a < b) (hc : 1 ≤ c) (cd : c < d)
    (color : T a b = T c d) (gap : b-a = d-c) : a = c ∧ b = d := by
  rcases lt_trichotomy a c with h|h|h
  · exact ((OMA.R_oeis_a274318_R2.mem T hT c d hc (by omega)).2 a b ha (by omega)
      (Or.inl (by omega)) (Or.inr (Or.inr (Or.inr (by omega)))) color).elim
  · omega
  · exact ((OMA.R_oeis_a274318_R2.mem T hT a b ha (by omega)).2 c d hc (by omega)
      (Or.inl (by omega)) (Or.inr (Or.inr (Or.inr (by omega)))) color.symm).elim

lemma triangle (w : ℕ) :
    2 * (∑ i ∈ range w, (w - (i+1))) = w*(w-1) := by
  induction w with
  | zero => simp
  | succ w ih =>
    rw [sum_range_succ']
    simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
    cases w with
    | zero => simp
    | succ w =>
      simp only [Nat.succ_sub_one] at ih ⊢
      nlinarith

lemma charge (w : ℕ) (s : Finset ℕ) (g : ℕ → ℕ)
    (pos : ∀ i ∈ s, 0 < g i) (inj : Set.InjOn g s) :
    2 * (∑ i ∈ s, (w - g i)) ≤ w*(w-1) := by
  let f (i : ℕ) := g i - 1
  let B := s.filter fun i => g i ≤ w
  have sub : B.image f ⊆ range w := by
    intro k hk
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
    obtain ⟨h,b⟩ := mem_filter.mp hi
    rw [mem_range]
    have := pos i h
    unfold f; omega
  have fi : Set.InjOn f B := by
    intro i hi j hj e
    have a := (mem_filter.mp hi).1
    have b := (mem_filter.mp hj).1
    have := pos i a
    have := pos j b
    unfold f at e
    exact inj a b (by omega)
  have h := sum_le_sum_of_subset (f := fun i => w - (i+1)) sub
  rw [sum_image fi] at h
  rw [← triangle w]
  apply Nat.mul_le_mul_left
  refine le_trans ?_ h
  have eq : (∑ i ∈ s, (w - g i)) = ∑ i ∈ B, (w - g i) := by
    symm
    apply sum_subset (filter_subset _ _)
    intro i hi hn
    have gt : ¬ g i ≤ w := fun e => hn (mem_filter.mpr ⟨hi,e⟩)
    omega
  rw [eq]
  apply sum_le_sum
  intro i hi
  have := pos i (mem_filter.mp hi).1
  unfold f
  omega

/-- Nonrepetition in a column. Transposition is not used since the
tie-breaking order is asymmetric. -/
lemma col_unique {T : ℕ → ℕ → ℕ} (hT : IsSudokuArray T)
    {a b j : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hj : 1 ≤ j)
    (e : T a j = T b j) : a = b := by
  rcases lt_trichotomy a b with h|h|h
  · exact ((OMA.R_oeis_a274318_R2.mem T hT b j hb hj).2 a j ha hj
      (Or.inl (by omega)) (Or.inr (Or.inl rfl)) e).elim
  · exact h
  · exact ((OMA.R_oeis_a274318_R2.mem T hT a j ha hj).2 b j hb hj
      (Or.inl (by omega)) (Or.inr (Or.inl rfl)) e.symm).elim

lemma row_unique {T : ℕ → ℕ → ℕ} (hT : IsSudokuArray T)
    {i a b : ℕ} (hi : 1 ≤ i) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (e : T i a = T i b) : a = b := by
  rcases lt_trichotomy a b with h|h|h
  · exact ((OMA.R_oeis_a274318_R2.mem T hT i b hi hb).2 i a hi ha
      (Or.inl (by omega)) (Or.inl rfl) e).elim
  · exact h
  · exact ((OMA.R_oeis_a274318_R2.mem T hT i a hi ha).2 i b hi hb
      (Or.inl (by omega)) (Or.inl rfl) e.symm).elim

/-- Quantitative version of the column argument of Bob Selcoe (OEIS
A269526). Count all three possible projections from a column to its
right. For the equal-sum projection use the prescribed tie order. -/
theorem column {T : ℕ → ℕ → ℕ} (hT : IsSudokuArray T)
    {v j : ℕ} (hv : 1 ≤ v) (hj : 1 ≤ j) :
    ∃ i, 1 ≤ i ∧ i ≤ v + 3*(j-1) ∧ T i j = v := by
  classical
  let N := v + 3*(j-1)
  by_contra! miss
  have aux (c : ℕ) : ∃ a, ∀ r, 1 ≤ r → 1 ≤ c → T r c = v → r = a := by
    by_cases hit : ∃ r, 1 ≤ r ∧ T r c = v
    · obtain ⟨r,hr,e⟩ := hit
      exact ⟨r,fun s hs hc h => col_unique hT hs hr hc (h.trans e.symm)⟩
    · exact ⟨0,fun r hr _ h => (hit ⟨r,hr,h⟩).elim⟩
  choose a ha using aux
  let J := Ico 1 j
  let B := (J.image a ∪ J.image (fun c => a c + c - j)) ∪ J.image (fun c => a c + j - c)
  have few : B.card ≤ 3*(j-1) := by
    have jc : J.card = j-1 := Nat.card_Ico ..
    unfold B
    apply le_trans (card_union_le _ _)
    apply le_trans (Nat.add_le_add (card_union_le _ _) card_image_le)
    have one := card_image_le (s := J) (f := a)
    have two := card_image_le (s := J) (f := fun c => a c + c - j)
    omega
  let U := Icc 1 N \ B
  have small (i) (hi : i ∈ U) : T i j ∈ Ico 1 v := by
    obtain ⟨h,free⟩ := mem_sdiff.mp hi
    obtain ⟨il,iu⟩ := mem_Icc.mp h
    have le : T i j ≤ v := by
      rw [hT i j il hj]
      apply Nat.sInf_le
      refine ⟨hv,?_⟩
      intro r c hr hc early line eq
      unfold Precedes at early
      unfold SameLine at line
      by_cases e : c = j
      · subst c
        exact miss r hr (by unfold N at iu; omega) eq
      have cj : c ∈ J := mem_Ico.mpr ⟨hc,by omega⟩
      have u := ha c r hr hc eq
      apply free
      rcases line with t|t|t|t
      · exact mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨c,cj,by omega⟩))
      · contradiction
      · exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨c,cj,by omega⟩))
      · exact mem_union_right _ (mem_image.mpr ⟨c,cj,by omega⟩)
    exact mem_Ico.mpr ⟨(OMA.R_oeis_a274318_R2.mem T hT i j il hj).1,
      lt_of_le_of_ne le (miss i il iu)⟩
  have sz : U.card ≤ (Ico 1 v).card := by
    apply card_le_card_of_injOn (fun i => T i j)
    · exact small
    · intro i hi k hk eq
      exact col_unique hT (mem_Icc.mp (mem_sdiff.mp hi).1).1
        (mem_Icc.mp (mem_sdiff.mp hk).1).1 hj eq
  have total : (Icc 1 N).card ≤ U.card + B.card := by
    apply le_trans _ (card_union_le U B)
    apply card_le_card
    intro i hi
    by_cases h : i ∈ B
    · exact mem_union_right _ h
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hi,h⟩)
  rw [Nat.card_Icc] at total
  rw [Nat.card_Ico] at sz
  unfold N at total
  omega

/-- Reindex by the middle point n = f c. This changes the
second-iterate statistic into a sum over paths a n → n → b n. -/
lemma convert_paths {T : ℕ → ℕ → ℕ} (hT : IsSudokuArray T)
    (v N w : ℕ) (f : ℕ → ℕ)
    (hit : ∀ c, 1 ≤ c → 1 ≤ f c ∧ f c ≤ v + 3*(c-1) ∧ T (f c) c = v) :
    ∃ (S : Finset ℕ) (b : ℕ → ℕ), S ⊆ Icc 1 N ∧
      (∀ n ∈ S, 1 ≤ f n ∧ f n < n ∧ 1 ≤ b n ∧ T (f n) n = v ∧ T n (b n) = v) ∧
      (∑ c ∈ Icc 1 (N + 2*w) with f c ≤ N ∧ f (f c) < f c,
        (2*w - Nat.dist (f (f c)) c)) = ∑ n ∈ S, (2*w - Nat.dist (f n) (b n)) := by
  let A := (Icc 1 (N + 2*w)).filter fun c => f c ≤ N ∧ f (f c) < f c
  have pos (c) (hc : c ∈ A) : 1 ≤ c := (mem_Icc.mp (mem_filter.mp hc).1).1
  have inj : Set.InjOn f A := by
    intro i hi j hj e
    have a := hit i (pos i hi)
    have b := hit j (pos j hj)
    exact row_unique hT a.1 (pos i hi) (pos j hj) (a.2.2.trans (by rw [e,b.2.2]))
  have aux (n : ℕ) : ∃ j, ∀ i ∈ A, f i = n → j = i := by
    by_cases h : ∃ i ∈ A, f i = n
    · obtain ⟨i,hi,rfl⟩ := h
      exact ⟨i,fun _ hu e => inj hi hu e.symm⟩
    · exact ⟨0,fun i hi e => (h ⟨i,hi,e⟩).elim⟩
  choose b hb using aux
  refine ⟨A.image f,b,?_,?_,?_⟩
  · intro n hn
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hn
    exact mem_Icc.mpr ⟨(hit c (pos c hc)).1,(mem_filter.mp hc).2.1⟩
  · intro n hn
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hn
    have h := hit c (pos c hc)
    have g := hit _ h.1
    rw [hb _ c hc rfl]
    exact ⟨g.1,(mem_filter.mp hc).2.2,pos c hc,g.2.2,h.2.2⟩
  · rw [sum_image inj]
    apply sum_congr rfl
    intro c hc
    rw [hb _ c hc rfl]

/-- The up-up part of the return statistic is bounded independently
of the size of the sample and of the value v. -/
theorem noise {T : ℕ → ℕ → ℕ} (hT : IsSudokuArray T) (v w : ℕ)
    (U : Finset ℕ) (a b : ℕ → ℕ)
    (up : ∀ n ∈ U, 1 ≤ a n ∧ a n < n ∧ n < b n ∧ T (a n) n = v ∧ T n (b n) = v) :
    (∑ n ∈ U, (2*w - Nat.dist (a n) (b n))) ≤ w*(w-1) := by
  have l := charge w U (fun i => i - a i)
    (fun i hi => Nat.sub_pos_of_lt (up i hi).2.1) (by
      intro i hi j hj e
      obtain ⟨ai,pi,_,ci,_⟩ := up i hi
      obtain ⟨aj,pj,_,cj,_⟩ := up j hj
      exact (rigid hT ai pi aj pj (ci.trans cj.symm) e).2)
  have r := charge w U (fun i => b i - i)
    (fun i hi => Nat.sub_pos_of_lt (up i hi).2.2.1) (by
      intro i hi j hj e
      obtain ⟨ai,pi,bi,_,ci⟩ := up i hi
      obtain ⟨aj,pj,bj,_,cj⟩ := up j hj
      exact (rigid hT (by omega : 1 ≤ i) bi (by omega : 1 ≤ j) bj (ci.trans cj.symm) e).1)
  have bound : (∑ n ∈ U, (2*w - Nat.dist (a n) (b n))) ≤
      ∑ n ∈ U, ((w - (n - a n)) + (w - (b n - n))) := by
    apply sum_le_sum
    intro n hn
    obtain ⟨_,p,q,_⟩ := up n hn
    rw [Nat.dist_eq_sub_of_le (p.trans q).le]
    omega
  rw [sum_add_distrib] at bound
  omega

theorem estimate : H1 := by
  intro T hT v w S a b paths
  let P := S.filter fun n => b n < n
  let U := S.filter fun n => ¬ b n < n
  have up (n) (hn : n ∈ U) :
      1 ≤ a n ∧ a n < n ∧ n < b n ∧ T (a n) n = v ∧ T n (b n) = v := by
    obtain ⟨h,le⟩ := mem_filter.mp hn
    obtain ⟨lo,lt,_,c,d⟩ := paths n h
    refine ⟨lo,lt,?_,c,d⟩
    have ne : b n ≠ n := by
      intro e
      rw [e] at d
      exact (OMA.R_oeis_a274318_R2.mem T hT n n (by omega) (by omega)).2 (a n) n lo
        (by omega) (Or.inl (by omega)) (Or.inr (Or.inl rfl)) (c.trans d.symm)
    omega
  have peaks : (∑ n ∈ P, (2*w - Nat.dist (a n) (b n))) ≤ 2*w * P.card := by
    calc
      _ ≤ ∑ _n ∈ P, 2*w := sum_le_sum fun _ _ => Nat.sub_le _ _
      _ = _ := by simp [Nat.mul_comm]
  rw [← sum_filter_add_sum_filter_not S (fun n => b n < n)]
  exact Nat.add_le_add peaks (noise hT v w U a b up)

/-- A dyadic prefix has enough peaks to pay for every prefix
up to twice its length. -/
lemma density {N w P A : ℕ} (pos : 0 < w) (small : 100*w ≤ N)
    (mass : 21*N*w ≤ 100*A) (est : A ≤ 2*w*P + w*(w-1)) : N ≤ 10*P := by
  have e : 100 * (w*(w-1)) ≤ N*w := calc
    _ ≤ 100*(w*w) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    _ = (100*w)*w := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ small
  apply Nat.le_of_mul_le_mul_right _ pos
  nlinarith only [e,mass,est]

theorem main : H1 → H2 → OMA.R_oeis_a274318_R2.H1 := by
  intro bound lower T hT v hv
  have aux (c : ℕ) : ∃ i, 1 ≤ c → 1 ≤ i ∧ i ≤ v + 3*(c-1) ∧ T i c = v := by
    by_cases hc : 1 ≤ c
    · obtain ⟨i,h⟩ := column hT hv hc
      exact ⟨i,fun _ => h⟩
    · exact ⟨0,fun h => (hc h).elim⟩
  choose a hit using aux
  obtain ⟨K,hK⟩ := lower T hT v hv a hit
  refine ⟨2^K,?_⟩
  intro N hN
  have nz : N ≠ 0 := (lt_of_lt_of_le (Nat.two_pow_pos K) hN).ne'
  obtain ⟨w,pos,small,mass⟩ := hK N.log2 ((Nat.le_log2 nz).mpr hN)
  obtain ⟨S,b,sub,paths,eq⟩ := convert_paths hT v (2^N.log2) w a hit
  rw [eq] at mass
  have cap := density pos small mass (bound T hT v w S a b paths)
  have incl : (S.filter fun n => b n < n) ⊆
      ((Icc 1 N).filter fun n =>
        (∃ j : ℕ, 1 ≤ j ∧ j < n ∧ T n j = v) ∧
        (∃ j : ℕ, 1 ≤ j ∧ j < n ∧ T j n = v)) := by
    intro n hn
    obtain ⟨ns,bn⟩ := mem_filter.mp hn
    obtain ⟨an,pn,lb,c,d⟩ := paths n ns
    obtain ⟨lo,hi⟩ := mem_Icc.mp (sub ns)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨lo,hi.trans (Nat.log2_self_le nz)⟩,
      ⟨b n,lb,bn,d⟩,a n,an,pn,c⟩
  have hi := Nat.lt_log2_self (n := N)
  rw [pow_succ] at hi
  have := card_le_card incl
  omega

end
end OMA.R_oeis_a274318_R2_H1_R1

