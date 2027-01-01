import OMAReductions.R_oeis_a399907_c2_R1

-- Reduction oeis-a399907-c2.R1.H2.R1 of step oeis-a399907-c2.R1.H2
-- Credit: @Cameron-Lyons

/-!
# Greedy quasi-barrycades, periodic displacements and finite certificates

Source: Dębski et al., Section 3.1, Conjecture 2(1),
https://arxiv.org/abs/2609.18476 and https://oeis.org/A399907 .

The unconditional theorem row_profile says each row n ≥ 2 has a finite,
nonempty set H of omitted labels. Its kth partial sum is eventually
T(k + |H|) - d(k), where T is triangular and d is periodic between max H
and sum H. The entries minus their indices are eventually periodic too.
Credit to @Value-DD for the earlier hand argument for this result on
https://lefttosolve.com/p/oeis-a399907 (30 November 2026).

Suppose the first counterexample has recurrent deficit set U. If U has
one element, we obtain H1's forbidden finite prefix. Otherwise let q be
the largest drop in the deficit. The skipped labels at a corresponding
record satisfy a count, a width bound and an exact sum identity. These
give the first, numerical part of H2. The final part certifies that
a cycle satisfying those restrictions is actually reached.

The converse matters. finite_bands and lock_tail propagate information
from one finite prefix. For a nonconstant tail, replay_label checks a
single greedy transition and lock_cycle iterates it. Thus a finite
witness to either obstruction suffices to refute the conjecture.
By finite_criterion the two exclusions are together equivalent to
uniqueness in every row. By positive_cut, for any fixed initial group
of rows there is also a finite witness in the positive case.

H1 and H2 are open. No conjectured relation between the first term of
a row and its omissions is assumed.
-/

namespace OMA.R_oeis_a399907_c2_R1_H2_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/708e71ae2eb4a3a3bb35bba7b09959bd391a7571/proofs/oeis-a399907-c2.R1.H1.lean (via LTS Wiki)
-- Credit: @meat-daemon-404. Adapted through the lemma omission.
-- Credit: Sudharsan Rajendiran (statement), @vavo (reduction, row lemmas
-- and the prefix setup used below). Related prefix idea: @ckpxgfnksd-max.
-- Uses: #3373674
-- We prove existence of an omission only. Large old sums are within a
-- bounded distance BELOW triangles. If every label occurs then all small
-- labels are used early, so skipped labels in a short range must cluster.
-- This first bounds the prefix maximum, then prevents it from jumping.
open OMA.S_oeis_a399907_c2 OMA.R_oeis_a399907_c2_R1 Finset

private lemma tri_step (j : ℕ) : (∑ b ∈ range ((j+1)+1), b) = (∑ b ∈ range (j+1), b) + (j+1) := sum_range_succ _ _

private lemma tri_mono : StrictMono (fun j => ∑ b ∈ range (j+1), b) := strictMono_nat_of_lt_succ fun j => by
  rw [tri_step]
  omega

private lemma tri_lower (k : ℕ) (A : Finset ℕ) (hc : A.card = k)
    (hp : ∀ b ∈ A, 0 < b) : (∑ b ∈ range (k+1), b) ≤ ∑ b ∈ A, b := by
  induction k generalizing A with
  | zero => simp
  | succ k ih =>
    have hn : A.Nonempty := card_pos.mp (by omega)
    let z := A.max' hn
    have hz : z ∈ A := max'_mem A hn
    have hs : A ⊆ Icc 1 z := fun b hb => mem_Icc.mpr ⟨hp b hb, le_max' A b hb⟩
    have h := card_le_card hs
    rw [Nat.card_Icc] at h
    have he : (A.erase z).card = k := by rw [card_erase_of_mem hz, hc]; omega
    have low := ih (A.erase z) he (fun b hb => hp b (mem_of_mem_erase hb))
    rw [tri_step, ← add_sum_erase A (fun b => b) hz]
    omega

-- If all holes lie at the very top of the bounding interval, replacing
-- the holes by the last L-k integers costs at most (L-k)*M in the sum.
private lemma smallExcess (A : Finset ℕ) (k L M : ℕ) (hc : A.card = k)
    (hA : ∀ b ∈ A, 0 < b ∧ b ≤ L) (hkl : k ≤ L) (hl : L ≤ k + M + 1)
    (hm : ∀ b : ℕ, 0 < b → b ≤ L → b ∉ A → L + 1 ≤ b + M) :
    (∑ b ∈ A, b) ≤ (∑ b ∈ range (k+1), b) + (M+1)^2 := by
  have hz : 0 ∉ A := fun h => (Nat.lt_irrefl 0) (hA 0 h).1
  have ha : insert 0 A ⊆ range (L+1) := by
    intro b hb
    apply mem_range.mpr
    rcases mem_insert.mp hb with rfl | hb
    · omega
    · exact Nat.lt_succ_of_le (hA b hb).2
  have hk : range (k+1) ⊆ range (L+1) := range_mono (by omega)
  have sa := sum_sdiff (f := fun b : ℕ => b) ha
  have sk := sum_sdiff (f := fun b : ℕ => b) hk
  rw [sum_insert hz, zero_add] at sa
  have hu : (∑ b ∈ range (L+1) \ range (k+1), b) ≤ (L-k)*L := by
    calc
      _ ≤ ∑ _b ∈ range (L+1) \ range (k+1), L := by
        apply sum_le_sum
        intro b hb
        exact Nat.le_of_lt_succ (mem_range.mp (mem_sdiff.mp hb).1)
      _ = _ := by
        rw [sum_const, smul_eq_mul, card_sdiff_of_subset hk, card_range, card_range,
          Nat.succ_sub_succ_eq_sub]
  have hd : (L-k)*L ≤ (∑ b ∈ range (L+1) \ insert 0 A, b) + (L-k)*M := by
    calc
      _ = ∑ _b ∈ range (L+1) \ insert 0 A, L := by
        rw [sum_const, smul_eq_mul, card_sdiff_of_subset ha, card_range,
          card_insert_of_notMem hz, hc, Nat.succ_sub_succ_eq_sub]
      _ ≤ ∑ b ∈ range (L+1) \ insert 0 A, (b + M) := by
        apply sum_le_sum
        intro b hb
        obtain ⟨hb, hn⟩ := mem_sdiff.mp hb
        have hbL := mem_range.mp hb
        rw [mem_insert, not_or] at hn
        have := hm b (Nat.pos_of_ne_zero hn.1) (by omega) hn.2
        omega
      _ = _ := by
        rw [sum_add_distrib, sum_const, smul_eq_mul, card_sdiff_of_subset ha, card_range,
          card_insert_of_notMem hz, hc, Nat.succ_sub_succ_eq_sub]
  have ht : (L-k)*M ≤ (M+1)^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul (by omega) (by omega)
  omega

private lemma clustered (k M P x y : ℕ) (hp : (∑ b ∈ range (k+1), b) ≤ P)
    (hx : x ≤ k+M+2) (hy : 2*M+3 < y)
    (h1 : ∃ i, P+x ≤ (∑ b ∈ range (i+1), b) ∧ (∑ b ∈ range (i+1), b) ≤ P+x+M)
    (h2 : ∃ j, P+y ≤ (∑ b ∈ range (j+1), b) ∧ (∑ b ∈ range (j+1), b) ≤ P+y+M) : x ≤ y+M := by
  obtain ⟨i, hi, hi'⟩ := h1
  obtain ⟨j, hj, hj'⟩ := h2
  have hkj : k < j := tri_mono.lt_iff_lt.mp (by omega)
  by_cases hij : i ≤ j
  · have := tri_mono.monotone hij
    omega
  · have hstep := tri_step j
    have hle := tri_mono.monotone (show j+1 ≤ i by omega)
    omega

private lemma clusterImpossible (A : Finset ℕ) (k M : ℕ) (ha : A.card = k)
    (hcl : ∀ x ∈ Icc 1 (k+M+2), x ∉ A →
      ∀ y ∈ Icc 1 (k+M+2), y ∉ A → x ≤ y+M) : False := by
  classical
  let S := Icc 1 (k+M+2)
  have hs : S.card = k+M+2 := by
    dsimp [S]
    rw [Nat.card_Icc]
    omega
  have hw : ∃ b, b ∈ S ∧ b ∉ A := by
    by_contra! hn
    have hsub : S ⊆ A := fun x hx => hn x hx
    have := card_le_card hsub
    omega
  let b := Nat.find hw
  have hb : b ∈ S ∧ b ∉ A := Nat.find_spec hw
  have hsub : S ⊆ A ∪ Icc b (b+M) := by
    intro x hx
    by_cases hxa : x ∈ A
    · exact mem_union.mpr (.inl hxa)
    · exact mem_union.mpr (.inr (mem_Icc.mpr
        ⟨Nat.find_min' hw ⟨hx, hxa⟩, hcl x hx hxa b hb.1 hb.2⟩))
  have hc := (card_le_card hsub).trans (card_union_le _ _)
  have hi : (Icc b (b+M)).card = M+1 := by rw [Nat.card_Icc]; omega
  rw [hi] at hc
  omega

-- A persistent bound k+d on prefix labels improves to k+d-1 at some
-- later prefix, since a small unused label eventually occurs.
private lemma descend (a : ℕ → ℕ) (K M : ℕ)
    (all : ∀ b : ℕ, 0 < b → ∃ i, a i = b)
    (base : ∀ k ≥ K, (∀ i < k, a i ≤ k) → False)
    (advance : ∀ k ≥ K, ∀ L, k ≤ L → L ≤ k+M+1 →
      (∀ i < k, a i ≤ L) → a k ≤ L+1)
    (bound : ∀ k ≥ K, a k ≤ k+M+2) : False := by
  have bad : ∀ d ≤ M+1, ∀ k ≥ K, (∀ i < k, a i ≤ k+d) → False := by
    intro d
    induction d with
    | zero => intro _; exact base
    | succ d ih =>
      intro hd k hk cap
      have stay : ∀ j ≥ k, ∀ i < j, a i ≤ j+(d+1) := by
        intro j hj
        induction j, hj using Nat.le_induction with
        | base => exact cap
        | succ j hj hold =>
          intro i hi
          by_cases h : i = j
          · subst i
            have := advance j (by omega) (j+(d+1)) (by omega) (by omega) hold
            omega
          have := hold i (by omega)
          omega
      have sub : Icc 1 (k+1) ⊆ (range k).image a := by
        intro b hb
        obtain ⟨lo,up⟩ := mem_Icc.mp hb
        obtain ⟨j,he⟩ := all b lo
        by_cases h : j < k
        · exact mem_image.mpr ⟨j, mem_range.mpr h, he⟩
        exfalso
        apply ih (by omega) (j+1) (by omega)
        intro i hi
        by_cases e : i = j
        · subst i; omega
        have := stay j (by omega) i (by omega)
        omega
      have h := (card_le_card sub).trans card_image_le
      rw [Nat.card_Icc, card_range] at h
      omega
  let S := ∑ i ∈ range K, a i
  apply bad (M+1) le_rfl (K+S) (by omega)
  intro i hi
  by_cases h : i < K
  · have hle : a i ≤ S :=
      single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (mem_range.mpr h)
    omega
  have := bound i (by omega)
  omega

private lemma omission {F : Set ℕ} {M N : ℕ}
    (old : ∀ j, (∑ b ∈ range ((j+1)+1), b) ∈ F)
    (band : ∀ s ∈ F, N ≤ s → ∃ j, s ≤ (∑ b ∈ range (j+1), b) ∧ (∑ b ∈ range (j+1), b) ≤ s + M) :
    (∃ x : ℕ, 0 < x ∧ ∀ k, rowWith F k ≠ x) ∧
    ∃ B U : ℕ, ∀ s ∈ F ∪ psums (rowWith F), U ≤ s →
      ∃ j, s ≤ (∑ b ∈ range (j+1), b) ∧ (∑ b ∈ range (j+1), b) ≤ s + B := by
  let a := rowWith F
  let P := fun k => ∑ i ∈ range k, a i
  let A := fun k => (range k).image a
  have G : ∀ k, IsLeast {m : ℕ | 0 < m ∧ (∀ i < k, a i ≠ m) ∧
      P k + m ∉ F} (a k) := row_least tri_step tri_mono band
  have ps : ∀ k, P (k+1) = P k + a k := fun _ => sum_range_succ _ _
  have inj : Function.Injective a := by
    intro i k e
    rcases lt_trichotomy i k with h | h | h
    · exact ((G k).1.2.1 i h e).elim
    · exact h
    · exact ((G i).1.2.1 k h e.symm).elim
  have sp : ∀ k, P k = ∑ b ∈ A k, b := fun _ =>
    (sum_image (f := fun b => b) inj.injOn).symm
  have card : ∀ k, (A k).card = k := by
    intro k
    unfold A
    rw [card_image_of_injective _ inj, card_range]
  have pos : ∀ k, ∀ b ∈ A k, 0 < b := by
    intro k b hb
    obtain ⟨i,_,rfl⟩ := mem_image.mp hb
    exact (G i).1.1
  have pm : StrictMono P := strictMono_nat_of_lt_succ fun k => by
    rw [ps]
    exact Nat.lt_add_of_pos_right (G k).1.1
  have block : ∀ k b, 0 < b → b < a k → b ∉ A k → P k + b ∈ F := by
    intro k b hb h hn
    by_contra nf
    exact h.not_ge ((G k).2 (show b ∈ _ from
      ⟨hb,fun i hi he => hn (mem_image.mpr ⟨i,mem_range.mpr hi,he⟩),nf⟩))
  have miss : ∃ x : ℕ, 0 < x ∧ ∀ k, a k ≠ x := by
    by_contra! all
    obtain ⟨L,cover⟩ := late_cover (a := a) (2*M+3) 0 (by
      intro b hb h
      obtain ⟨i,hi⟩ := all b hb
      exact (h i hi).elim)
    let K := L+N+(M+1)^2+2*M+10
    have lower : ∀ k ≥ K, (∑ b ∈ range (k+1), b) < P k := by
      rintro (_|k) h
      · unfold K at h; omega
      have low := tri_lower (k+1) (A (k+1)) (card _) (pos _)
      rw [← sp] at low
      apply lt_of_le_of_ne low
      intro e
      apply (G k).1.2.2
      rw [← ps, ← e]
      exact old k
    have hit : ∀ k ≥ K, ∀ x, 0 < x → x < a k → x ∉ A k →
        ∃ j, P k+x ≤ (∑ b ∈ range (j+1), b) ∧ (∑ b ∈ range (j+1), b) ≤ P k+x+M := by
      intro k hk x hx h hn
      exact band _ (block k x hx h hn) (by
        have pk : k ≤ P k := pm.id_le k
        unfold K at hk
        omega)
    have near : ∀ k ≥ K, ∀ x, 0 < x → x ≤ k+M+2 → x < a k → x ∉ A k →
        ∀ y, 0 < y → y < a k → y ∉ A k → x ≤ y+M := by
      intro k hk x hx xu xa xn y hy ya yn
      refine clustered k M (P k) x y (lower k hk).le xu ?_
        (hit k hk x hx xa xn) (hit k hk y hy ya yn)
      by_contra! h
      rcases cover k (by unfold K at hk; omega) y h with h0|h0|⟨i,hi,he⟩
      · omega
      · omega
      exact yn (mem_image.mpr ⟨i,mem_range.mpr hi,he⟩)
    apply descend a K M all
    · intro k hk h
      have sub : A k ⊆ range (k+1) := by
        intro b hb
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
        exact mem_range.mpr (Nat.lt_succ_of_le (h i (mem_range.mp hi)))
      apply (lower k hk).not_ge
      rw [sp]
      exact sum_le_sum_of_subset sub
    · intro k hk R kr hr cap
      by_contra! jump
      have sub : ∀ b ∈ A k, 0 < b ∧ b ≤ R := by
        intro b hb
        refine ⟨pos k b hb,?_⟩
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
        exact cap i (mem_range.mp hi)
      have hn : R+1 ∉ A k := fun h => (Nat.not_succ_le_self R) (sub _ h).2
      have small := smallExcess (A k) k R M (card _) sub kr hr (by
        intro b hb hu nb
        exact near k hk (R+1) (by omega) (by omega) jump hn b hb (by omega) nb)
      rw [← sp] at small
      obtain ⟨j,jl,ju⟩ := hit k hk (R+1) (by omega) jump hn
      have low := lower k hk
      have t := tri_step k
      have jbig : k+1 < j := tri_mono.lt_iff_lt.mp (by omega)
      have high := tri_mono.monotone (show k+1+1 ≤ j from jbig)
      have u := tri_step (k+1)
      unfold K at hk
      omega
    · intro k hk
      by_contra! h
      apply clusterImpossible (A k) k M (card _)
      intro x hx xn y hy yn
      obtain ⟨xl,xu⟩ := mem_Icc.mp hx
      obtain ⟨yl,yu⟩ := mem_Icc.mp hy
      exact near k hk x xl xu (by omega) xn y yl (by omega) yn
  refine ⟨miss,?_⟩
  obtain ⟨x,hx,mx⟩ := miss
  obtain ⟨L,large⟩ := eventually_above inj x
  refine ⟨x+M,P (L+N),?_⟩
  intro s hs hu
  have high : L+N ≤ P (L+N) := pm.id_le (L+N)
  rcases hs with h|⟨i,rfl⟩
  · obtain ⟨j,hj,hj'⟩ := band s h (by omega)
    exact ⟨j,hj,by omega⟩
  change P (L+N) ≤ P (i+1) at hu
  have hi := pm.le_iff_le.mp hu
  have hn : x ∉ A (i+1) := by
    intro h
    obtain ⟨k,_,he⟩ := mem_image.mp h
    exact mx k he
  obtain ⟨j,hj,hj'⟩ := band _ (block (i+1) x hx (large _ (by omega)) hn) (by omega)
  change ∃ j, P (i+1) ≤ (∑ b ∈ range (j+1), b) ∧ (∑ b ∈ range (j+1), b) ≤ P (i+1) + (x+M)
  exact ⟨j,by omega,by omega⟩

-- New argument. The index of the next triangular number eventually
-- increases by exactly one at every choice, including in a row with
-- several omissions.
lemma skips_no_level {T P a : ℕ → ℕ} {F : Set ℕ} {B M N k j : ℕ}
    (step : ∀ t, T (t+1) = T t + (t+1)) (mono : Monotone T)
    (band : ∀ s ∈ F, N ≤ s → ∃ t, s ≤ T t ∧ T t ≤ s + M)
    (take : ∀ b, 0 < b → b < a k → P k + b ∉ F → ∃ i < k, a i = b)
    (hn : N ≤ P k) (hk : 4*B+3*M+6 ≤ k) (kj : k ≤ j)
    (lo : P k ≤ T j) (hi : T j ≤ P k+B) :
    P k + a k + B < T (j+1+1) := by
  by_contra! jump
  -- Construct k+1 different legal sizes, ignoring previous use,
  -- in the two open gaps below the allegedly skipped level.
  let f := fun i : ℕ => if B+i+M < j then B+i+1 else B+i+1+M+B+1
  have inj : Function.Injective f := by
    intro x y e
    unfold f at e
    split_ifs at e <;> omega
  have hst := step j
  have hst' := step (j+1)
  have sub : (range (k+1)).image f ⊆ (range k).image a := by
    intro v hv
    obtain ⟨i,hi',rfl⟩ := mem_image.mp hv
    have ik := mem_range.mp hi'
    have fb : B < f i ∧ f i ≤ k+2*B+M+2 ∧
        (f i+M < j+1 ∨ j+1+B < f i) := by
      unfold f
      split <;> omega
    have gap : P k + f i ∉ F := by
      intro h
      obtain ⟨t,lt,ut⟩ := band _ h (by omega)
      rcases le_or_gt t j with ht|ht
      · have := mono ht
        omega
      rcases eq_or_lt_of_le (show j+1 ≤ t from ht) with e|e
      · subst t
        omega
      have := mono (show j+1+1 ≤ t from e)
      omega
    obtain ⟨l,hl,he⟩ := take (f i) (by omega) (by omega) gap
    exact mem_image.mpr ⟨l,mem_range.mpr hl,he⟩
  have con := (card_le_card sub).trans card_image_le
  rw [card_image_of_injective _ inj,card_range,card_range] at con
  omega

lemma fixed_index {T P a : ℕ → ℕ} {F : Set ℕ} {B M N R : ℕ}
    (step : ∀ t, T (t+1) = T t + (t+1)) (mono : StrictMono T)
    (band : ∀ s ∈ F, N ≤ s → ∃ t, s ≤ T t ∧ T t ≤ s + M)
    (take : ∀ k b, 0 < b → b < a k → P k + b ∉ F → ∃ i < k, a i = b)
    (sp : ∀ k, P (k+1) = P k + a k) (pm : StrictMono P)
    (low : ∀ k, T k ≤ P k) (inj : Function.Injective a)
    (near : ∀ k ≥ R, ∃ j, P k ≤ T j ∧ T j ≤ P k + B) :
    ∃ c K : ℕ, ∀ k ≥ K, P k ≤ T (k+c) ∧ T (k+c) ≤ P k+B := by
  obtain ⟨L,big⟩ := eventually_above inj B
  let K := L+N+R+4*B+3*M+6
  obtain ⟨j,hj,hj'⟩ := near K (by unfold K; omega)
  have kj := mono.le_iff_le.mp ((low K).trans hj)
  refine ⟨j-K,K,?_⟩
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    rw [show K+(j-K) = j by omega]
    exact ⟨hj,hj'⟩
  | succ k hk ih =>
    obtain ⟨t,ht,ht'⟩ := near (k+1) (by unfold K at hk; omega)
    have ha := big k (by unfold K at hk; omega)
    have hn : N ≤ P k := le_trans (show N ≤ k by unfold K at hk; omega) (pm.id_le k)
    have ub := skips_no_level step mono.monotone band (take k) hn
      (by unfold K at hk; omega) (Nat.le_add_right k (j-K)) ih.1 ih.2
    have hs := sp k
    have tl := mono.lt_iff_lt.mp (show T (k+(j-K)) < T t by omega)
    have tu := mono.lt_iff_lt.mp (show T t < T (k+(j-K)+1+1) by omega)
    rw [show k+1+(j-K) = t by omega]
    exact ⟨ht,ht'⟩

-- Finitely many possible offsets and finitely many distinct used-label
-- patterns in a moving interval. Only those labels can actually be chosen.
lemma translate_choice {T P a d : ℕ → ℕ} {F : Set ℕ} {B c K k l : ℕ}
    (step : ∀ t, T (t+1) = T t + (t+1))
    (near : ∀ t ≥ K, d t ≤ B ∧ P t + d t = T (t+c))
    (sp : ∀ t, P (t+1) = P t + a t)
    (G : ∀ t, IsLeast {m : ℕ | 0 < m ∧ (∀ i < t, a i ≠ m) ∧
          P t + m ∉ F} (a t))
    (kb : K ≤ k) (lb : K ≤ l) (large : B ≤ l)
    (shift : ∀ b ≤ B, T (k+1+c) - b ∈ F ↔ T (l+1+c) - b ∈ F)
    (eq : d k = d l)
    (win : ∀ v ≤ 2*B, (∃ i < k, a i + B = k+c+1+v) ↔
                        ∃ i < l, a i + B = l+c+1+v) :
    d (k+1) ≤ d (l+1) := by
  obtain ⟨hor,er⟩ := near k kb
  obtain ⟨hol,el⟩ := near l lb
  obtain ⟨hr',er'⟩ := near (k+1) (by omega)
  obtain ⟨hl',el'⟩ := near (l+1) (by omega)
  have sk : T (k+1+c) = T (k+c) + (k+c+1) := by
    rw [show k+1+c = k+c+1 by omega, step]
  have sl : T (l+1+c) = T (l+c) + (l+c+1) := by
    rw [show l+1+c = l+c+1 by omega, step]
  have pk := sp k
  have pl := sp l
  let v := a k+B-(k+c+1)
  let w := l+c+1+v-B
  have hv : v ≤ 2*B := by unfold v; omega
  have ak : a k+B = k+c+1+v := by unfold v; omega
  have pw : 0 < w ∧ w+B = l+c+1+v := by unfold w; omega
  have free : P l + w ∉ F := by
    intro h
    rw [show P l + w = T (l+1+c) - d (k+1) by omega] at h
    have h' := (shift _ hr').mpr h
    rw [show T (k+1+c) - d (k+1) = P k + a k by omega] at h'
    exact (G k).1.2.2 h'
  have fresh : ∀ i < l, a i ≠ w := by
    intro i hi he
    obtain ⟨j,hj,ej⟩ := (win v hv).mpr ⟨i,hi,by rw [he]; exact pw.2⟩
    exact (G k).1.2.1 j hj (by omega)
  have := (G l).2 (show w ∈ _ from ⟨pw.1,fresh,free⟩)
  omega

lemma match_window {a : ℕ → ℕ} {B c k l : ℕ}
    (top : ∀ i < k, a i ≤ k+c+B) (top' : ∀ i < l, a i ≤ l+c+B)
    (move : a k + l = a l + k)
    (win : ∀ v ≤ 2*B, (∃ i < k, a i + B = k+c+1+v) ↔
                        ∃ i < l, a i + B = l+c+1+v) :
    ∀ v ≤ 2*B, (∃ i < k+1, a i + B = k+1+c+1+v) ↔
                ∃ i < l+1, a i + B = l+1+c+1+v := by
  have go : ∀ m n : ℕ, (∀ i < m, a i ≤ m+c+B) → a m+n = a n+m →
      (∀ v ≤ 2*B, (∃ i < m, a i+B = m+c+1+v) → ∃ i < n, a i+B = n+c+1+v) →
      ∀ v ≤ 2*B, (∃ i < m+1, a i + B = m+1+c+1+v) →
                   ∃ i < n+1, a i + B = n+1+c+1+v := by
    rintro m n up same old v hv ⟨i,hi,e⟩
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|lt
    · exact ⟨n,by omega,by omega⟩
    have ai := up i lt
    obtain ⟨j,hj,ej⟩ := old (v+1) (by omega) ⟨i,lt,by omega⟩
    exact ⟨j,by omega,by omega⟩
  exact fun v hv => ⟨go k l top move (fun b hb => (win b hb).mp) v hv,
    go l k top' move.symm (fun b hb => (win b hb).mpr) v hv⟩

lemma repeats {a d : ℕ → ℕ} (c B K V p : ℕ) (hp : 0 < p)
    (big : K ≤ V) (cap : ∀ t ≥ K, d t ≤ B) :
    ∃ k l : ℕ, V ≤ k ∧ k < l ∧ p ∣ l-k ∧ d k = d l ∧
      ∀ v ≤ 2*B, (∃ i < k, a i+B = k+c+1+v) ↔ ∃ i < l, a i+B = l+c+1+v := by
  classical
  let state := fun t : ℕ =>
    let j := V+t*p
    ((⟨d j,Nat.lt_succ_of_le (cap j (by unfold j; omega))⟩ : Fin (B+1)),
      fun v : Fin (2*B+1) => ∃ i < j, a i+B = j+c+1+v.val)
  have rep : ∃ x y : ℕ, x < y ∧ state x = state y := by
    obtain ⟨x,y,ne,h⟩ := Finite.exists_ne_map_eq_of_infinite state
    rcases lt_or_gt_of_ne ne with hxy|hyx
    · exact ⟨x,y,hxy,h⟩
    · exact ⟨y,x,hyx,h.symm⟩
  obtain ⟨x,y,lt,h⟩ := rep
  have strict := Nat.mul_lt_mul_of_pos_right lt hp
  refine ⟨V+x*p,V+y*p,by omega,by omega,?_,?_,?_⟩
  · refine ⟨y-x,?_⟩
    rw [Nat.add_sub_add_left,mul_comm p,Nat.sub_mul]
  · exact congrArg Fin.val (congrArg Prod.fst h)
  · intro v hv
    exact iff_of_eq (congrFun (congrArg Prod.snd h) ⟨v,by omega⟩)

lemma multiple_shift {T : ℕ → ℕ} {F : Set ℕ} {U p q B : ℕ}
    (sh : ∀ t ≥ U, ∀ b ≤ B, T t - b ∈ F ↔ T (t+p) - b ∈ F)
    (dvd : p ∣ q) :
    ∀ t ≥ U, ∀ b ≤ B, T t - b ∈ F ↔ T (t+q) - b ∈ F := by
  obtain ⟨n,rfl⟩ := dvd
  intro t ht b hb
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,← Nat.add_assoc]
    exact ih.trans (sh _ (by omega) b hb)


lemma periodic_deficit {T P a d : ℕ → ℕ} {F : Set ℕ} {B c K U p : ℕ}
    (step : ∀ t, T (t+1) = T t + (t+1))
    (near : ∀ t ≥ K, d t ≤ B ∧ P t + d t = T (t+c))
    (sp : ∀ t, P (t+1) = P t + a t)
    (G : ∀ t, IsLeast {m : ℕ | 0 < m ∧ (∀ i < t, a i ≠ m) ∧
          P t + m ∉ F} (a t))
    (hp : 0 < p) (sh : ∀ t ≥ U, ∀ b ≤ B, T t - b ∈ F ↔ T (t+p) - b ∈ F) :
    ∃ q L : ℕ, 0 < q ∧ p ∣ q ∧ ∀ k ≥ L, d k = d (k+q) := by
  let V := K+B+U+P K
  have delta : ∀ t ≥ K, a t + d (t+1) = t+c+1+d t := by
    intro t ht
    have h := (near (t+1) (by omega)).2
    rw [sp, show t+1+c = t+c+1 by omega,step,← (near t ht).2] at h
    omega
  have pm : StrictMono P := strictMono_nat_of_lt_succ (fun k => by
    rw [sp]
    exact Nat.lt_add_of_pos_right (G k).1.1)
  have top : ∀ k ≥ V, ∀ i < k, a i ≤ k+c+B := by
    intro k hk i hi
    by_cases hl : i < K
    · have := pm.monotone (show i+1 ≤ K from hl)
      rw [sp] at this
      unfold V at hk
      omega
    have := delta i (by omega)
    have := (near i (by omega)).1
    omega
  obtain ⟨x,y,hx,hxy,hp',he,hw⟩ :=
    repeats (a := a) c B K V p hp (by unfold V; omega) (fun k hk => (near k hk).1)
  let q := y-x
  have base : x+q = y := by unfold q; omega
  refine ⟨q,x,by omega,hp',?_⟩
  have sync : ∀ k ≥ x, d k = d (k+q) ∧
      ∀ v ≤ 2*B, (∃ i < k, a i+B = k+c+1+v) ↔ ∃ i < k+q, a i+B = k+q+c+1+v := by
    intro k hk
    induction k,hk using Nat.le_induction with
    | base =>
      rw [base]
      exact ⟨he,hw⟩
    | succ k hk ih =>
      have h : K ≤ k ∧ U ≤ k ∧ B ≤ k := by unfold V at hx; omega
      have shift : ∀ b ≤ B, T (k+1+c) - b ∈ F ↔ T (k+q+1+c) - b ∈ F := by
        rw [show k+q+1+c = k+1+c+q by omega]
        exact multiple_shift sh hp' _ (by omega)
      have eq : d (k+1) = d (k+q+1) := le_antisymm
        (translate_choice step near sp G h.1 (by omega) (by omega) shift ih.1 ih.2)
        (translate_choice step near sp G (by omega) h.1 h.2.2
          (fun b hb => (shift b hb).symm) ih.1.symm (fun b hb => (ih.2 b hb).symm))
      have move : a k + (k+q) = a (k+q) + k := by
        have := delta k h.1
        have := delta (k+q) (by omega)
        omega
      rw [show k+1+q = k+q+1 by omega]
      exact ⟨eq, match_window (top k (by omega)) (top (k+q) (by omega)) move ih.2⟩
  exact fun k hk => (sync k hk).1

-- A point close to a large triangle can only come from the matching
-- prefix. This is how periodicity passes to the next row's forbidden set.
lemma near_iff {T P d : ℕ → ℕ} {B c K : ℕ}
    (step : ∀ t, T (t+1) = T t + (t+1)) (mono : StrictMono T)
    (pm : StrictMono P)
    (near : ∀ t ≥ K, d t ≤ B ∧ P t + d t = T (t+c))
    (W : ℕ) {j b : ℕ} (hj : K+c+W+B+P K < j) (hb : b ≤ W) :
    (∃ i, T j-b = P (i+1)) ↔ d (j-c) = b := by
  have high : j ≤ T j := mono.id_le j
  constructor
  · rintro ⟨i,e⟩
    have hi : K < i+1 := pm.lt_iff_lt.mp (by omega)
    obtain ⟨hd,he⟩ := near (i+1) hi.le
    rcases lt_trichotomy (i+1+c) j with lt|eq|gt
    · have := mono.monotone (show i+1+c ≤ j-1 by omega)
      have t := step (j-1)
      rw [Nat.sub_add_cancel (show 1 ≤ j by omega)] at t
      omega
    · rw [show j-c = i+1 by omega]
      rw [eq] at he
      omega
    · have := mono.monotone (show j+1 ≤ i+1+c from gt)
      have := step j
      omega
  · intro h
    have hp := (near (j-c) (by omega)).2
    rw [h,Nat.sub_add_cancel (show c ≤ j by omega)] at hp
    refine ⟨j-c-1,?_⟩
    rw [Nat.sub_add_cancel (show 1 ≤ j-c by omega)]
    omega

lemma extend_period {T P a d : ℕ → ℕ} {F : Set ℕ} {B c K p q L : ℕ}
    (step : ∀ t, T (t+1) = T t + (t+1)) (mono : StrictMono T)
    (ident : ∀ k, P k = ∑ i ∈ range k, a i)
    (pm : StrictMono P)
    (near : ∀ t ≥ K, d t ≤ B ∧ P t + d t = T (t+c))
    (sh : ∀ W : ℕ, ∃ U, ∀ t ≥ U, ∀ b ≤ W, T t - b ∈ F ↔ T (t+p) - b ∈ F)
    (hp : p ∣ q) (rep : ∀ k ≥ L, d k = d (k+q)) :
    ∀ W : ℕ, ∃ U, ∀ t ≥ U, ∀ b ≤ W,
      T t - b ∈ F ∪ psums a ↔ T (t+q) - b ∈ F ∪ psums a := by
  intro W
  obtain ⟨U,hu⟩ := sh W
  refine ⟨U+L+K+c+W+B+P K+1,?_⟩
  intro t ht b hb
  have matchP : ∀ j, K+c+W+B+P K < j → (T j-b ∈ psums a ↔ d (j-c) = b) := by
    intro j hj
    unfold psums
    simp only [Set.mem_ofPred_eq, ← ident]
    exact near_iff step mono pm near W hj hb
  rw [Set.mem_union,Set.mem_union, multiple_shift hu hp t (by omega) b hb,
    matchP t (by omega),matchP (t+q) (by omega),rep (t-c) (by omega),
    show t+q-c = t-c+q by omega]


-- The generic induction step. Every positive triangular number must
-- already be forbidden. All older sums eventually have bounded offsets.
lemma row_induction {T : ℕ → ℕ} {F : Set ℕ} {M N p : ℕ}
    (ident : ∀ j, T j = ∑ i ∈ range (j+1), i)
    (old : ∀ j, T (j+1) ∈ F)
    (band : ∀ s ∈ F, N ≤ s → ∃ j, s ≤ T j ∧ T j ≤ s + M)
    (hp : 0 < p)
    (sh : ∀ W : ℕ, ∃ U, ∀ t ≥ U, ∀ b ≤ W, T t - b ∈ F ↔ T (t+p) - b ∈ F) :
    (∃ q : ℕ, 0 < q ∧ ∀ W : ℕ, ∃ U, ∀ t ≥ U, ∀ b ≤ W,
      T t - b ∈ F ∪ psums (rowWith F) ↔ T (t+q) - b ∈ F ∪ psums (rowWith F)) ∧
    ∃ c B K q : ℕ, 0 < q ∧ ∃ d : ℕ → ℕ, ∀ k ≥ K,
      d k ≤ B ∧ (∑ i ∈ range k, rowWith F i) + d k = T (k+c) ∧
      d k = d (k+q) ∧ rowWith F (k+q) = rowWith F k + q := by
  have eq : T = fun j => ∑ i ∈ range (j+1), i := funext ident
  have step : ∀ j, T (j+1) = T j + (j+1) := by rw [eq]; exact tri_step
  have mono : StrictMono T := by rw [eq]; exact tri_mono
  have ob : ∃ B U : ℕ, ∀ s ∈ F ∪ psums (rowWith F), U ≤ s →
      ∃ j, s ≤ T j ∧ T j ≤ s + B := by
    rw [eq] at old band ⊢
    exact (omission old band).2
  obtain ⟨B,U,h⟩ := ob
  let a := rowWith F
  let P := fun k => ∑ i ∈ range k, a i
  have G : ∀ t, IsLeast {m : ℕ | 0 < m ∧ (∀ i < t, a i ≠ m) ∧
      P t + m ∉ F} (a t) := row_least step mono band
  have sp : ∀ t, P (t+1) = P t + a t := fun _ => sum_range_succ _ _
  have pm : StrictMono P := strictMono_nat_of_lt_succ fun t => by
    rw [sp]
    exact Nat.lt_add_of_pos_right (G t).1.1
  have inj : Function.Injective a := by
    intro i j e
    rcases lt_trichotomy i j with lt|eq|gt
    · exact ((G j).1.2.1 i lt e).elim
    · exact eq
    · exact ((G i).1.2.1 j gt e.symm).elim
  have lower : ∀ k, T k ≤ P k := by
    intro k
    rw [ident]
    have hc : ((range k).image a).card = k := by
      rw [card_image_of_injective _ inj,card_range]
    have x := tri_lower k _ hc (by
      intro b hb
      obtain ⟨i,_,rfl⟩ := mem_image.mp hb
      exact (G i).1.1)
    rw [sum_image inj.injOn] at x
    exact x
  have take : ∀ k b, 0 < b → b < a k → P k+b ∉ F → ∃ i < k, a i = b := by
    intro k b hb lt nf
    by_contra! none
    exact lt.not_ge ((G k).2 (show b ∈ _ from ⟨hb,none,nf⟩))
  have near : ∀ k ≥ U+1, ∃ j, P k ≤ T j ∧ T j ≤ P k+B := by
    rintro (_|k) hk
    · omega
    have hpk : k+1 ≤ P (k+1) := pm.id_le (k+1)
    exact h _ (Or.inr ⟨k,rfl⟩) (by omega)
  obtain ⟨c,K,hK⟩ := fixed_index step mono band take sp pm lower inj near
  let d := fun k => T (k+c) - P k
  have close : ∀ k ≥ K, d k ≤ B ∧ P k + d k = T (k+c) := by
    intro k hk
    obtain ⟨l,u⟩ := hK k hk
    unfold d
    omega
  obtain ⟨V,hV⟩ := sh B
  obtain ⟨q,L,hq,pq,rep⟩ := periodic_deficit step close sp G hp hV
  refine ⟨⟨q,hq,extend_period step mono (fun _ => rfl) pm close sh pq rep⟩,
    c,B,K+L,q,hq,d,?_⟩
  intro k hk
  refine ⟨(close k (by omega)).1,(close k (by omega)).2,rep k (by omega),?_⟩
  have delta : ∀ i ≥ K, a i + d (i+1) = i+c+1+d i := by
    intro i hi
    have u := (close (i+1) (by omega)).2
    rw [sp,show i+1+c = i+c+1 by omega,step,← (close i hi).2] at u
    omega
  have orig := delta k (by omega)
  have later := delta (k+q) (by omega)
  rw [show k+q+1 = k+1+q by omega, ← rep (k+1) (by omega),← rep k (by omega)] at later
  change a (k+q) = a k + q
  omega


lemma old_rows {T : ℕ → ℕ} (ident : ∀ j, T j = ∑ i ∈ range (j+1), i)
    (n : ℕ) :
    (∀ j, T (j+1) ∈ forb (n+1)) ∧
    (∃ M N : ℕ, ∀ s ∈ forb (n+1), N ≤ s → ∃ j, s ≤ T j ∧ T j ≤ s + M) ∧
    ∃ p : ℕ, 0 < p ∧ ∀ W : ℕ, ∃ U, ∀ t ≥ U, ∀ b ≤ W,
        T t - b ∈ forb (n+1) ↔ T (t+p) - b ∈ forb (n+1) := by
  have eq : T = fun j => ∑ i ∈ range (j+1), i := funext ident
  have step : ∀ j, T (j+1) = T j + (j+1) := by rw [eq]; exact tri_step
  have mono : StrictMono T := by rw [eq]; exact tri_mono
  induction n with
  | zero =>
    have init : ∀ j, T j = ∑ i ∈ range j, rowWith (forb 0) i := by
      intro j
      simp_rw [first]
      rw [ident,sum_range_succ' (fun b => b) j]
      simp
    refine ⟨fun j => Or.inr ⟨j,init _⟩, ⟨0,0,?_⟩,1,by omega,?_⟩
    · intro s hs _
      rw [forb] at hs
      rcases hs with h|⟨i,rfl⟩
      · simp [forb] at h
      exact ⟨i+1,(init _).ge,(init _).le⟩
    · rw [forb]
      exact extend_period (K := 0) (c := 0) (B := 0) (p := 1) (L := 0) (d := fun _ => 0)
        step mono init mono (fun _ _ => ⟨le_rfl,rfl⟩)
        (fun _ => ⟨0, by simp [forb]⟩) (dvd_refl 1) (fun _ _ => rfl)
  | succ n ih =>
    obtain ⟨old,⟨M,N,band⟩,p,hp,sh⟩ := ih
    have nb : ∃ B U : ℕ, ∀ s ∈ forb (n+1) ∪ psums (rowWith (forb (n+1))),
        U ≤ s → ∃ j, s ≤ T j ∧ T j ≤ s + B := by
      rw [eq] at old band ⊢
      exact (omission old band).2
    rw [forb]
    exact ⟨fun j => Or.inl (old j),nb,(row_induction ident old band hp sh).1⟩

/-- In every row after the first the entry minus its index is eventually
periodic. The deficit below a shifted triangular number has the same period.
This conclusion needs no assumptions about how many labels are omitted. -/
theorem periodic_rows (n : ℕ) (hn : 2 ≤ n) :
    ∃ c B K q : ℕ, 0 < q ∧ ∃ d : ℕ → ℕ, ∀ k ≥ K,
      d k ≤ B ∧ (∑ i ∈ range k, row n i) + d k = (∑ i ∈ range (k+c+1), i) ∧
      d k = d (k+q) ∧ row n (k+q) = row n k + q := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [show 2+r = r+1+1 by omega]
  let T := fun j => ∑ i ∈ range (j+1), i
  obtain ⟨old,⟨M,N,band⟩,p,hp,sh⟩ := old_rows (T := T) (fun _ => rfl) r
  exact (row_induction (T := T) (fun _ => rfl) old band hp sh).2

-- Relate the horizontal shift to the number of true omissions.
lemma missing_offsets {T P a d : ℕ → ℕ} {F : Set ℕ} {B M N c K : ℕ}
    (step : ∀ t, T (t+1) = T t + (t+1)) (mono : StrictMono T)
    (pm : StrictMono P)
    (band : ∀ s ∈ F, N ≤ s → ∃ t, s ≤ T t ∧ T t ≤ s + M)
    (G : ∀ t, IsLeast {m : ℕ | 0 < m ∧ (∀ i < t, a i ≠ m) ∧
          P t + m ∉ F} (a t))
    (near : ∀ t ≥ K, d t ≤ B ∧ P t + d t = T (t+c)) (inj : Function.Injective a)
    (x : ℕ) (hx : 0 < x) (miss : ∀ i, a i ≠ x) :
    ∃ L, ∀ k ≥ L, x ≤ d k ∧ d k ≤ x+M := by
  obtain ⟨L,large⟩ := eventually_above inj x
  refine ⟨L+M+x+B+K+N+1,?_⟩
  intro k hk
  have hi : P k + x ∈ F := by
    by_contra nf
    exact (large k (by omega)).not_ge ((G k).2 (show x ∈ _ from ⟨hx,fun i _ => miss i,nf⟩))
  have hp : k ≤ P k := pm.id_le k
  obtain ⟨j,lo,up⟩ := band _ hi (by omega)
  obtain ⟨bd,eq⟩ := near k (by omega)
  rcases lt_trichotomy j (k+c) with lt|e|gt
  · have := mono.monotone (show j ≤ k+c-1 by omega)
    have h := step (k+c-1)
    rw [Nat.sub_add_cancel (show 1 ≤ k+c by omega)] at h
    omega
  · subst j
    omega
  · have := mono.monotone (show k+c+1 ≤ j from gt)
    have h := step (k+c)
    omega

lemma omission_count {T P a d : ℕ → ℕ} {B c K : ℕ}
    (ident : ∀ j, T j = ∑ i ∈ range (j+1), i)
    (psum : ∀ k, P k = ∑ i ∈ range k, a i)
    (near : ∀ t ≥ K, d t ≤ B ∧ P t + d t = T (t+c))
    (inj : Function.Injective a) (pos : ∀ k, 0 < a k)
    (H : Finset ℕ) (holes : ∀ x, x ∈ H ↔ 0 < x ∧ ∀ i, a i ≠ x)
    (bd : ∀ x ∈ H, x ≤ B) :
    c = H.card ∧ ∃ L, ∀ k ≥ L, d k ≤ ∑ x ∈ H, x := by
  have eq : T = fun j => ∑ i ∈ range (j+1), i := funext ident
  have step : ∀ j, T (j+1) = T j + (j+1) := by rw [eq]; exact tri_step
  have mono : StrictMono T := by rw [eq]; exact tri_mono
  have sp : ∀ k, P (k+1) = P k + a k := by
    intro k
    rw [psum,psum,sum_range_succ]
  have pm : StrictMono P := strictMono_nat_of_lt_succ fun k => by
    rw [sp]
    exact Nat.lt_add_of_pos_right (pos k)
  have delta : ∀ i ≥ K, a i + d (i+1) = i+c+1+d i := by
    intro i hi
    have u := (near (i+1) (by omega)).2
    rw [sp,show i+1+c = i+c+1 by omega,step,← (near i hi).2] at u
    omega
  let L := K+P K+B+(2*B+c+1)^2+(∑ x ∈ H, x)+1
  suffices h : ∀ k ≥ L, c = H.card ∧ d k ≤ ∑ x ∈ H, x from
    ⟨(h L le_rfl).1,L,fun k hk => (h k hk).2⟩
  intro k hk
  let A := (range k).image a
  let S := A ∪ H
  have dis : Disjoint A H := by
    apply disjoint_left.mpr
    intro b hb he
    obtain ⟨i,_,rfl⟩ := mem_image.mp hb
    exact (holes _ |>.mp he).2 i rfl
  have hc : S.card = k+H.card := by
    unfold S A
    rw [card_union_of_disjoint dis,card_image_of_injective _ inj,card_range]
  have hs : (∑ x ∈ S, x) = P k + ∑ x ∈ H, x := by
    unfold S A
    rw [sum_union dis,sum_image inj.injOn,psum]
  have up : ∀ b ∈ S, 0 < b ∧ b ≤ k+c+B := by
    intro b hb
    rcases mem_union.mp hb with ha|hh
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
      refine ⟨pos _,?_⟩
      have ik := mem_range.mp hi
      by_cases il : i < K
      · have := pm.monotone (show i+1 ≤ K from il)
        rw [sp] at this
        unfold L at hk
        omega
      have := delta i (by omega)
      have := (near i (by omega)).1
      omega
    · exact ⟨((holes b).mp hh).1,le_trans (bd b hh) (by omega)⟩
  have top : ∀ b, 0 < b → b ≤ k+c+B → b ∉ S → k+c+B+1 ≤ b+(2*B+c) := by
    intro b hb _ nb
    have nh : b ∉ H := fun h => nb (mem_union.mpr (Or.inr h))
    rw [holes] at nh
    have occurs : ∃ i, a i = b := by by_contra! h; exact nh ⟨hb,h⟩
    obtain ⟨i,rfl⟩ := occurs
    have ki : k ≤ i := le_of_not_gt fun hi =>
      nb (mem_union.mpr (Or.inl (mem_image.mpr ⟨i,mem_range.mpr hi,rfl⟩)))
    have il : K ≤ i := by unfold L at hk; omega
    have := delta i il
    have := (near (i+1) (by omega)).1
    omega
  have sub : S ⊆ Icc 1 (k+c+B) := fun b hb => mem_Icc.mpr (up b hb)
  have enough := card_le_card sub
  rw [hc,Nat.card_Icc] at enough
  have lo := tri_lower _ S hc (fun b hb => (up b hb).1)
  have hi := smallExcess S _ _ _ hc up (by omega) (by omega) top
  rw [hs,← ident] at lo hi
  obtain ⟨hd,he⟩ := near k (by unfold L at hk; omega)
  unfold L at hk
  rcases lt_trichotomy c H.card with lt|e|gt
  · have := mono.monotone (show k+c+1 ≤ k+H.card by omega)
    have := step (k+c)
    omega
  · rw [e] at he
    exact ⟨e,by omega⟩
  · have := mono.monotone (show k+H.card+1 ≤ k+c by omega)
    have := step (k+H.card)
    omega


/-- The eventual shift is exactly the number of omitted positives. Each
deficit lies between the largest omission and the sum of all omissions. -/
theorem row_profile (n : ℕ) (hn : 2 ≤ n) :
    ∃ H : Finset ℕ, H.Nonempty ∧ (∀ x, x ∈ H ↔ 0 < x ∧ ∀ i, row n i ≠ x) ∧
      ∃ q K : ℕ, 0 < q ∧ ∃ d : ℕ → ℕ, ∀ k ≥ K,
        (∀ x ∈ H, x ≤ d k) ∧ d k ≤ (∑ x ∈ H, x) ∧
        (∑ i ∈ range k, row n i) + d k = (∑ i ∈ range (k+H.card+1), i) ∧
        d k = d (k+q) ∧ row n (k+q) = row n k + q := by
  classical
  obtain ⟨c,B,K,q,hq,d,ok⟩ := periodic_rows n hn
  let T := fun j => ∑ i ∈ range (j+1), i
  let a := row n
  let P := fun k => ∑ i ∈ range k, a i
  have h1 : 1 ≤ n-1 := by omega
  have aux : (∀ j, T (j+1) ∈ forb (n-1)) ∧
      (∃ M N : ℕ, ∀ s ∈ forb (n-1), N ≤ s → ∃ j, s ≤ T j ∧ T j ≤ s + M) := by
    obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le h1
    rw [show n-1 = m+1 by omega]
    have h := old_rows (T := T) (fun _ => rfl) m
    exact ⟨h.1,h.2.1⟩
  obtain ⟨old,M,N,band⟩ := aux
  have G : ∀ t, IsLeast {m : ℕ | 0 < m ∧ (∀ i < t, a i ≠ m) ∧
      P t + m ∉ forb (n-1)} (a t) := row_least tri_step tri_mono band
  have inj : Function.Injective a := by
    intro i j e
    rcases lt_trichotomy i j with lt|eq|gt
    · exact ((G j).1.2.1 i lt e).elim
    · exact eq
    · exact ((G i).1.2.1 j gt e.symm).elim
  have pm : StrictMono P := strictMono_nat_of_lt_succ fun k => by
    unfold P
    rw [sum_range_succ]
    exact Nat.lt_add_of_pos_right (G k).1.1
  have near : ∀ t ≥ K, d t ≤ B ∧ P t + d t = T (t+c) :=
    fun t ht => ⟨(ok t ht).1,(ok t ht).2.1⟩
  have ev := missing_offsets tri_step tri_mono pm band G near inj
  let H := (Icc 1 B).filter (fun x => ∀ i, a i ≠ x)
  have hole : ∀ x, x ∈ H ↔ 0 < x ∧ ∀ i, a i ≠ x := by
    intro x
    rw [show x ∈ H ↔ x ∈ Icc 1 B ∧ ∀ i, a i ≠ x from mem_filter,mem_Icc]
    refine ⟨fun h => ⟨h.1.1,h.2⟩,?_⟩
    rintro ⟨hx,mx⟩
    obtain ⟨L,he⟩ := ev x hx mx
    exact ⟨⟨hx,(he (K+L) (by omega)).1.trans (near _ (by omega)).1⟩,mx⟩
  have non : H.Nonempty := by
    obtain ⟨x,hx,mx⟩ := (omission old band).1
    exact ⟨x,(hole x).mpr ⟨hx,mx⟩⟩
  obtain ⟨size,L,hi⟩ := omission_count (T := T) (fun _ => rfl) (fun _ => rfl)
    near inj (fun k => (G k).1.1) H hole
    (fun _ h => (mem_Icc.mp (mem_filter.mp h).1).2)
  let y := H.max' non
  have hy := (hole y).mp (max'_mem H non)
  obtain ⟨U,hy'⟩ := ev y hy.1 hy.2
  refine ⟨H,non,hole,q,K+L+U,hq,d,?_⟩
  intro k hk
  obtain ⟨_,hes,hper,hmove⟩ := ok k (by omega)
  rw [size] at hes
  exact ⟨fun x hx => (le_max' H x hx).trans (hy' k (by omega)).1,
    hi k (by omega),hes,hper,hmove⟩

-- A value attained on a periodic tail can be attained after any cutoff.
lemma return_to {d : ℕ → ℕ} {K p : ℕ} (hp : 0 < p)
    (rep : ∀ k ≥ K, d k = d (k+p)) (L : ℕ) {i : ℕ} (hi : K ≤ i) :
    ∃ j ≥ L, K ≤ j ∧ d j = d i ∧ d (j+1) = d (i+1) := by
  have many : ∀ u ≥ K, ∀ v, d (u+v*p) = d u := by
    intro u hu v
    induction v with
    | zero => simp
    | succ v ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc,← rep (u+v*p) (by omega),ih]
  have hl : L ≤ L*p := by simpa using Nat.mul_le_mul_left L hp
  refine ⟨i+L*p,by omega,by omega,many i hi L,?_⟩
  rw [show i+L*p+1 = i+1+L*p by omega]
  exact many (i+1) (by omega) L

lemma subtract_gap {d : ℕ → ℕ} {K p : ℕ} (hp : 0 < p)
    (rep : ∀ k ≥ K, d k = d (k+p)) {U : Finset ℕ}
    (values : ∀ u, u ∈ U ↔ ∃ i ≥ K, d i = u)
    (q : ℕ) (le : ∀ k ≥ K, d k ≤ d (k+1)+q) :
    ∀ u ∈ U, ∀ v ∈ U, u < v → ∃ w ∈ U, u < w ∧ w ≤ u+q := by
  intro u hu v hv lt
  obtain ⟨i,hi,eq⟩ := (values v).mp hv
  obtain ⟨j,hj,ej⟩ := (values u).mp hu
  obtain ⟨l,hl,_,h,_⟩ := return_to hp rep i hj
  by_contra! no
  have trend : ∀ t ≥ i, u < d t := by
    intro t ht
    induction t,ht using Nat.le_induction with
    | base => omega
    | succ t ht ih =>
      have mem := (values _).mpr ⟨t,by omega,rfl⟩
      have := no _ mem ih
      have := le t (by omega)
      omega
  have := trend l hl
  omega

lemma peak_shift {d : ℕ → ℕ} {K p : ℕ} (hp : 0 < p)
    (rep : ∀ k ≥ K, d k = d (k+p)) {U : Finset ℕ}
    (values : ∀ u, u ∈ U ↔ ∃ i ≥ K, d i = u)
    (more : 2 ≤ U.card) (L : ℕ) :
    ∃ k q : ℕ, K ≤ k ∧ L ≤ k ∧ 0 < q ∧ d k = d (k+1)+q ∧
      (∀ t ≥ K, d t ≤ d (t+1)+q) ∧
      (∀ u ∈ U, ∀ v ∈ U, u < v → ∃ w ∈ U, u < w ∧ w ≤ u+q) := by
  let pred := fun z : ℕ => ∃ t ≥ K, d t - d (t+1) = z
  obtain ⟨q,⟨i,hi,ei⟩,best⟩ := bounded_peak pred (∑ x ∈ U, x)
    ⟨_,K,le_rfl,rfl⟩ (by
      rintro z ⟨t,ht,rfl⟩
      apply le_trans (Nat.sub_le _ _)
      exact single_le_sum (f := fun x => x) (fun _ _ => Nat.zero_le _)
        ((values _).mpr ⟨t,ht,rfl⟩))
  have bd : ∀ k ≥ K, d k ≤ d (k+1)+q := by
    intro k hk
    have := best _ ⟨k,hk,rfl⟩
    omega
  have gap := subtract_gap hp rep values q bd
  have pos : 0 < q := by
    obtain ⟨x,y,hx,hy,lt⟩ := Finset.one_lt_card_iff.mp more
    rcases lt_or_gt_of_ne lt with h|h
    · obtain ⟨w,_,_,_⟩ := gap x hx y hy h
      omega
    · obtain ⟨w,_,_,_⟩ := gap y hy x hx h
      omega
  obtain ⟨k,hk,kt,hh,hh'⟩ := return_to hp rep L hi
  exact ⟨k,q,kt,hk,pos,by omega,bd,gap⟩

lemma greedy_row {n : ℕ} (hn : 2 ≤ n) :
    ∀ k, IsLeast {m : ℕ | 0 < m ∧ (∀ i < k, row n i ≠ m) ∧
      (∑ i ∈ range k, row n i) + m ∉ forb (n-1)} (row n k) := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [show 2+r = r+1+1 by omega]
  let T := fun j => ∑ i ∈ range (j+1), i
  obtain ⟨_,⟨M,N,band⟩,_⟩ := old_rows (T := T) (fun _ => rfl) r
  exact row_least tri_step tri_mono band

lemma injective_row {n : ℕ} (hn : 2 ≤ n) : Function.Injective (row n) := by
  intro i j eq
  rcases lt_trichotomy i j with lt|e|gt
  · exact ((greedy_row hn j).1.2.1 i lt eq).elim
  · exact e
  · exact ((greedy_row hn i).1.2.1 j gt eq.symm).elim

lemma unique_tail {n : ℕ} (hn : 2 ≤ n)
    (one : ∃! m, 0 < m ∧ ∀ i, row n i ≠ m) :
    ∃ x L : ℕ, ∀ k ≥ L, (∑ i ∈ range k, row n i) + x = (∑ i ∈ range (k+1+1), i) ∧
      ∀ i < k, row n i ≤ k+1 := by
  obtain ⟨x,hx,uniq⟩ := one
  obtain ⟨H,_,hh,_,K,_,d,p⟩ := row_profile n hn
  have he : H = {x} := by
    ext m
    rw [mem_singleton,hh]
    exact ⟨uniq m,by rintro rfl; exact hx⟩
  rw [he] at p
  have same : ∀ k ≥ K, (∑ i ∈ range k, row n i) + x = (∑ i ∈ range (k+1+1), i) := by
    intro k hk
    obtain ⟨lo,up,total,_⟩ := p k hk
    rw [sum_singleton] at up
    rw [card_singleton] at total
    have := lo x (mem_singleton_self _)
    rw [← total]
    omega
  have actual : ∀ k ≥ K, row n k = k+2 := by
    intro k hk
    have h := same (k+1) (by omega)
    rw [sum_range_succ (row n),sum_range_succ (fun i => i) (k+1+1)] at h
    have := same k hk
    omega
  refine ⟨x,K,fun k hk => ⟨same k hk,?_⟩⟩
  intro i hi
  by_contra! high
  have e := actual (row n i - 2) (by omega)
  have := injective_row hn (show row n (row n i-2) = row n i by omega)
  omega

-- When the earlier rows have single omissions, a common finite cut
-- reads off the precise forbidden offsets, including zero for row one.
lemma read_offsets {n : ℕ}
    (prior : ∀ r, 2 ≤ r → r < n+2 → ∃! x, 0 < x ∧ ∀ i, row r i ≠ x) :
    ∃ D : Finset ℕ,
      (∀ W : ℕ, ∃ J, ∀ j ≥ J, ∀ b ≤ W,
        (∑ i ∈ range (j+1), i) - b ∈ forb (n+1) ↔ b ∈ D) ∧
      ∃ L, ∀ k ≥ L,
        (∀ r, 2 ≤ r → r < n+2 → ∀ i < k, row r i ≤ k+1) ∧
        (∀ x, x ∈ D ↔ x = 0 ∨ ∃ r, 2 ≤ r ∧ r < n+2 ∧
          (∑ i ∈ range k, row r i) + x = ∑ i ∈ range (k+1+1), i) := by
  let T := fun j => ∑ i ∈ range (j+1), i
  induction n with
  | zero =>
    refine ⟨{0},?_,0,?_⟩
    · intro W
      have init : ∀ j, T j = ∑ i ∈ range j, rowWith (forb 0) i := by
        intro j
        simp_rw [first]
        unfold T
        rw [sum_range_succ' (fun b => b) j]
        simp
      refine ⟨W+1,fun j hj b hb => ?_⟩
      rw [forb, Set.mem_union, mem_singleton]
      have test := near_iff (B := 0) (c := 0) (K := 0) (d := fun _ => 0)
        tri_step tri_mono tri_mono (fun _ _ => ⟨le_rfl,rfl⟩) W (j := j) (by
          change 0+0+W+0+T 0 < j
          have e : T 0 = 0 := by simp [T]
          omega) hb
      have fact : T j - b ∈ psums (rowWith (forb 0)) ↔ 0 = b := by
        unfold psums
        simp only [Set.mem_ofPred_eq,← init]
        exact test
      exact ⟨fun h => (fact.mp (h.resolve_left (by simp [forb]))).symm,
        fun e => Or.inr (fact.mpr e.symm)⟩
    · intro k _
      refine ⟨fun r hr hr' => by omega,fun x => ?_⟩
      rw [mem_singleton]
      exact ⟨Or.inl,fun h => h.elim id (by rintro ⟨r,_,_,_⟩; omega)⟩
  | succ n ih =>
    obtain ⟨D,tail,L,cut⟩ := ih (fun r hr lt => prior r hr (by omega))
    obtain ⟨x,K,settled⟩ := unique_tail (n := n+2) (by omega) (prior _ (by omega) (by omega))
    refine ⟨insert x D,?_,L+K,?_⟩
    · intro W
      obtain ⟨U,hu⟩ := tail W
      let P := fun k => ∑ i ∈ range k, row (n+2) i
      have pm : StrictMono P := strictMono_nat_of_lt_succ fun k => by
        unfold P
        rw [sum_range_succ]
        exact Nat.lt_add_of_pos_right (greedy_row (n := n+2) (by omega) k).1.1
      have near : ∀ k ≥ K, x ≤ x ∧ P k + x = T (k+1) :=
        fun k hk => ⟨le_rfl,(settled k hk).1⟩
      refine ⟨U+K+1+W+x+P K+1,fun j hj b hb => ?_⟩
      have eq := near_iff (d := fun _ => x) (c := 1) tri_step tri_mono pm near
        W (j := j) (by omega) hb
      rw [forb,Set.mem_union,hu j (by omega) b hb,mem_insert]
      change b ∈ D ∨ (∃ i, T j-b = P (i+1)) ↔ b = x ∨ b ∈ D
      rw [eq,eq_comm (a := x),or_comm]
    · intro k hk
      obtain ⟨bound,hd⟩ := cut k (by omega)
      obtain ⟨total,up⟩ := settled k (by omega)
      constructor
      · intro r hr lt
        rcases eq_or_lt_of_le (show r ≤ n+2 by omega) with rfl|h
        · exact up
        · exact bound r hr h
      · intro b
        rw [mem_insert,hd]
        constructor
        · rintro (rfl|zero|⟨r,hr,lt,hs⟩)
          · exact Or.inr ⟨_,by omega,by omega,total⟩
          · exact Or.inl zero
          · exact Or.inr ⟨r,hr,by omega,hs⟩
        · rintro (zero|⟨r,hr,lt,hs⟩)
          · exact Or.inr (Or.inl zero)
          rcases eq_or_lt_of_le (show r ≤ n+2 by omega) with rfl|h
          · exact Or.inl (by omega)
          · exact Or.inr (Or.inr ⟨r,hr,h,hs⟩)

lemma interval_labels (R : ℕ) : (∑ x ∈ Icc 1 R, x) = ∑ i ∈ range (R+1), i := by
  have e : Icc 1 R = (range (R+1)).erase 0 := by
    ext i
    rw [mem_Icc,mem_erase,mem_range]
    omega
  rw [e]
  have h := sum_erase_add (range (R+1)) (fun i => i) (show 0 ∈ range (R+1) by simp)
  simpa using h

lemma triangle_extend (j q : ℕ) :
    (∑ i ∈ range (j+q+1), i) + (∑ i ∈ range q, i) =
      (∑ i ∈ range (j+1), i) + q*(j+q) := by
  apply Nat.eq_of_mul_eq_mul_right (show 0 < 2 by omega)
  rw [add_mul,add_mul,sum_range_id_mul_two,sum_range_id_mul_two,sum_range_id_mul_two]
  cases q with
  | zero => simp
  | succ q =>
    simp only [Nat.succ_sub_one]
    ring

-- At the maximal forward jump the new label is a strict record.
-- Its skipped, nonpermanent labels have a known count and total.
lemma record_holes {a : ℕ → ℕ} {H : Finset ℕ} {k R q b : ℕ}
    (positive : ∀ i, 0 < a i) (inj : Function.Injective a)
    (holes : ∀ x, x ∈ H ↔ 0 < x ∧ ∀ i, a i ≠ x)
    (big : ∀ x ∈ H, x < R) (top : ∀ i < k, a i < R) (last : a k = R)
    (pos : R = k+1+H.card+q)
    (sum : (∑ i ∈ range (k+1), a i) + b = ∑ i ∈ range (k+1+H.card+1), i) :
    ∃ V : Finset ℕ, V.card = q ∧
      (∑ x ∈ H, x) + (∑ i ∈ range q, i) = b + ∑ v ∈ V, v ∧
      ∀ v ∈ V, 0 < v ∧ ∃ i > k, a i + v = R := by
  let A := (range (k+1)).image a
  let S := A ∪ H
  let Y := Icc 1 R \ S
  let f := fun y => R-y
  have dis : Disjoint A H := by
    apply disjoint_left.mpr
    intro x hx hh
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact ((holes _).mp hh).2 i rfl
  have sub : S ⊆ Icc 1 R := by
    intro x hx
    apply mem_Icc.mpr
    rcases mem_union.mp hx with h|h
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      refine ⟨positive _,?_⟩
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ (mem_range.mp hi)) with rfl|lt
      · exact last.le
      · exact (top _ lt).le
    · exact ⟨((holes x).mp h).1,(big _ h).le⟩
  have cy : Y.card = q := by
    unfold Y
    rw [card_sdiff_of_subset sub,Nat.card_Icc]
    unfold S A
    rw [card_union_of_disjoint dis,card_image_of_injective _ inj,card_range]
    omega
  have bounds : ∀ y ∈ Y, 0 < y ∧ y < R ∧ y ∉ S := by
    intro y hy
    obtain ⟨lo,hi⟩ := mem_Icc.mp (mem_sdiff.mp hy).1
    have h := (mem_sdiff.mp hy).2
    have used : R ∈ S := mem_union.mpr (Or.inl (mem_image.mpr ⟨k,mem_range.mpr (by omega),last⟩))
    exact ⟨lo,lt_of_le_of_ne hi (by intro e; exact h (e.symm ▸ used)),h⟩
  have fi : Set.InjOn f Y := by
    intro x hx y hy e
    have := bounds x hx
    have := bounds y hy
    unfold f at e
    omega
  refine ⟨Y.image f, (card_image_of_injOn fi).trans cy,?_,?_⟩
  · have fs : (∑ y ∈ Y, f y) + ∑ y ∈ Y, y = q*R := by
      rw [← sum_add_distrib]
      calc
        _ = ∑ _y ∈ Y, R := by
          apply sum_congr rfl
          intro y hy
          have := bounds y hy
          unfold f
          omega
        _ = _ := by rw [sum_const,cy,smul_eq_mul]
    have ys : (∑ y ∈ Y, y) + ∑ y ∈ S, y = ∑ y ∈ Icc 1 R, y := sum_sdiff sub
    rw [interval_labels] at ys
    have ss : (∑ y ∈ S, y) = (∑ i ∈ range (k+1), a i) + ∑ x ∈ H, x := by
      unfold S A
      rw [sum_union dis,sum_image inj.injOn]
    have ext := triangle_extend (k+1+H.card) q
    rw [← pos] at ext
    rw [sum_image fi]
    omega
  · intro v hv
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
    obtain ⟨lo,hi,notin⟩ := bounds y hy
    have occurs : ∃ i, a i = y := by
      by_contra! h
      exact notin (mem_union.mpr (Or.inr ((holes y).mpr ⟨lo,h⟩)))
    obtain ⟨i,eq⟩ := occurs
    have after : k < i := by
      by_contra! bad
      exact notin (mem_union.mpr (Or.inl (mem_image.mpr ⟨i,mem_range.mpr (by omega),eq⟩)))
    unfold f
    exact ⟨by omega,i,after,by omega⟩

lemma forbidden_distances {T P a d : ℕ → ℕ} {F : Set ℕ} {H D U : Finset ℕ}
    {K p : ℕ} (hp : 0 < p)
    (sp : ∀ k, P (k+1) = P k + a k)
    (G : ∀ t, IsLeast {m : ℕ | 0 < m ∧ (∀ i < t, a i ≠ m) ∧
          P t + m ∉ F} (a t))
    (hd : ∀ W : ℕ, ∃ J, ∀ j ≥ J, ∀ b ≤ W, T j-b ∈ F ↔ b ∈ D)
    (holes : ∀ x, x ∈ H ↔ 0 < x ∧ ∀ i, a i ≠ x)
    (profile : ∀ k ≥ K, (∀ x ∈ H, x ≤ d k) ∧ d k ≤ (∑ x ∈ H, x) ∧
        P k + d k = T (k+H.card) ∧ d k = d (k+p))
    (values : ∀ u, u ∈ U ↔ ∃ i ≥ K, d i = u) (inj : Function.Injective a) :
    ∀ u ∈ U, u ∉ D ∧ ∀ x ∈ H, x ≤ u ∧ u-x ∈ D := by
  intro u hu
  obtain ⟨i,hi,rfl⟩ := (values u).mp hu
  obtain ⟨J,hJ⟩ := hd (d i)
  have rep := fun k hk => (profile k hk).2.2.2
  constructor
  · obtain ⟨k,hk,kt,eq,_⟩ := return_to hp rep (J+1) hi
    have pk := (profile k kt).2.2.1
    rw [eq] at pk
    intro h
    have seen := (hJ (k+H.card) (by omega) _ le_rfl).mpr h
    rw [← pk,Nat.add_sub_cancel] at seen
    have atK := sp (k-1)
    rw [Nat.sub_add_cancel (show 1 ≤ k by omega)] at atK
    exact (G (k-1)).1.2.2 (atK ▸ seen)
  · intro x hx
    have hxi := (profile i hi).1 x hx
    obtain ⟨pos,miss⟩ := (holes x).mp hx
    obtain ⟨L,hL⟩ := eventually_above inj x
    obtain ⟨k,hk,kt,eq,_⟩ := return_to hp rep (L+J) hi
    have pk := (profile k kt).2.2.1
    rw [eq] at pk
    refine ⟨hxi,(hJ (k+H.card) (by omega) _ (by omega)).mp ?_⟩
    rw [show T (k+H.card) - (d i-x) = P k+x by omega]
    by_contra bad
    exact (hL k (by omega)).not_ge ((G k).2 (show x ∈ _ from ⟨pos,fun j _ => miss j,bad⟩))

lemma record_constraint {T P a d : ℕ → ℕ} {F : Set ℕ} {H D U : Finset ℕ}
    {K k q lo hi J : ℕ}
    (step : ∀ t, T (t+1) = T t + (t+1))
    (psum : ∀ t, P t = ∑ i ∈ range t, a i)
    (G : ∀ t, IsLeast {m : ℕ | 0 < m ∧ (∀ i < t, a i ≠ m) ∧
          P t + m ∉ F} (a t))
    (hd : ∀ j ≥ J, ∀ b ≤ 3*(∑ x ∈ H, x)+3, T j-b ∈ F ↔ b ∈ D)
    (holes : ∀ x, x ∈ H ↔ 0 < x ∧ ∀ i, a i ≠ x)
    (profile : ∀ t ≥ K, (∀ x ∈ H, x ≤ d t) ∧ d t ≤ (∑ x ∈ H, x) ∧
        P t + d t = T (t+H.card))
    (values : ∀ u, u ∈ U ↔ ∃ i ≥ K, d i = u)
    (span : ∀ u ∈ U, lo ≤ u ∧ u ≤ hi) (inj : Function.Injective a)
    (high : hi ∈ U) (hk : K ≤ k) (hu : P K+J+(∑ x ∈ H, x)+1 ≤ k)
    (best : ∀ t ≥ K, d t ≤ d (t+1)+q) (jump : d k = d (k+1)+q)
    (ident : ∀ j, T j = ∑ i ∈ range (j+1), i) :
    ∃ V : Finset ℕ, V.card = q ∧
      (∑ x ∈ H, x) + (∑ i ∈ range q, i) = d (k+1) + ∑ v ∈ V, v ∧
      ∀ v ∈ V, 0 < v ∧ v+lo < hi+q ∧ d (k+1)+v ∈ D := by
  have sp : ∀ i, P (i+1) = P i + a i := by
    intro i
    rw [psum,psum,sum_range_succ]
  have pm : StrictMono P := strictMono_nat_of_lt_succ fun i => by
    rw [sp]
    exact Nat.lt_add_of_pos_right (G i).1.1
  have delta : ∀ i ≥ K, a i + d (i+1) = i+1+H.card+d i := by
    intro i h
    have e := (profile (i+1) (by omega)).2.2
    rw [sp,show i+1+H.card = i+H.card+1 by omega,step,← (profile i h).2.2] at e
    omega
  have atR : a k = k+1+H.card+q := by
    have := delta k hk
    omega
  have top : ∀ i < k, a i < a k := by
    intro i hi'
    by_cases early : i < K
    · have := pm.monotone (show i+1 ≤ K from early)
      rw [sp] at this
      omega
    have := delta i (by omega)
    have := best i (by omega)
    omega
  obtain ⟨low,cap,_⟩ := profile k hk
  have big : ∀ x ∈ H, x < a k := by
    intro x hx
    have := low x hx
    omega
  obtain ⟨V,card,tally,hv⟩ := record_holes (fun i => (G i).1.1) inj holes big top rfl atR
    (b := d (k+1)) (by rw [← psum,← ident]; exact (profile _ (by omega)).2.2)
  refine ⟨V,card,tally,?_⟩
  intro v vv
  obtain ⟨pv,i,ik,ev⟩ := hv v vv
  have sv : v+lo < hi+q := by
    have z := delta i (by omega)
    have l := (span _ ((values _).mpr ⟨i,by omega,rfl⟩)).1
    have u := (span _ ((values _).mpr ⟨i+1,by omega,rfl⟩)).2
    omega
  have block : P k + a i ∈ F := by
    by_contra nf
    have h := (G k).2 (show a i ∈ _ from
      ⟨(G i).1.1,fun l hl e => (show l ≠ i by omega) (inj e),nf⟩)
    omega
  obtain ⟨l,hl,eq⟩ := (values hi).mp high
  have := (profile l hl).2.1
  have pk := (profile (k+1) (by omega)).2.2
  rw [sp] at pk
  refine ⟨pv,sv,(hd (k+1+H.card) (by omega) (d (k+1)+v) (by omega)).mp ?_⟩
  rw [show T (k+1+H.card) - (d (k+1)+v) = P k+a i by omega]
  exact block

/-- Exclude a finite prefix that could be followed by a sorted tail
with at least two permanent holes. D records the earlier offsets at the
same finite cut. There are no conditions on any later column. -/
def H1 : Prop :=
  ∀ n k : ℕ, 2 ≤ n → 0 < k →
    (∀ r, 2 ≤ r → r < n → ∀ i < k, row r i ≤ k+1) →
    ∀ D : Finset ℕ,
    (∀ x, x ∈ D ↔ x = 0 ∨ ∃ r, 2 ≤ r ∧ r < n ∧
        (∑ i ∈ range k, row r i) + x = ∑ i ∈ range (k+1+1), i) →
    ∀ H : Finset ℕ, 2 ≤ H.card →
    (∀ x ∈ H, 0 < x ∧ x ≤ k ∧ ∀ i < k, row n i ≠ x) →
    (∀ i < k, row n i ≤ k+H.card) →
    (∑ x ∈ H, x) ≤ k → (∑ x ∈ H, x) ∉ D →
    (∀ x ∈ H, (∑ y ∈ H, y) - x ∈ D) → False

/-- Exclude a reachable nonconstant cycle. Up to the moment identity
these are numerical tests on the earlier offsets D alone. U contains
the recurring deficits. At a largest drop q, V lists the distances
back from the record to its temporary holes. The remaining conditions
certify reachability using a single finite block of length p. -/
def H2 : Prop :=
  ∀ n k : ℕ, 2 ≤ n → 0 < k →
    (∀ r, 2 ≤ r → r < n → ∀ i < k, row r i ≤ k+1) →
    ∀ D : Finset ℕ,
    (∀ x, x ∈ D ↔ x = 0 ∨ ∃ r, 2 ≤ r ∧ r < n ∧
        (∑ i ∈ range k, row r i) + x = ∑ i ∈ range (k+1+1), i) →
    ∀ H U V : Finset ℕ, ∀ q b lo hi : ℕ, 2 ≤ H.card →
    (∀ x ∈ H, 0 < x) →
    (∀ u ∈ U, u ∉ D ∧ ∀ x ∈ H, x ≤ u ∧ u-x ∈ D) →
    lo ∈ U → hi ∈ U → (∀ u ∈ U, lo ≤ u ∧ u ≤ hi) →
    0 < q → b ∈ U → b+q ∈ U →
    (∀ u ∈ U, ∀ v ∈ U, u < v → ∃ w ∈ U, u < w ∧ w ≤ u+q) →
    (∀ v ∈ V, 0 < v ∧ v+lo < hi+q ∧ b+v ∈ D) →
    V.card = q →
    (∑ x ∈ H, x) + (∑ i ∈ range q, i) = b + ∑ v ∈ V, v →
    let B := ∑ x ∈ H, x
    let P := fun t => ∑ i ∈ range t, row n i
    let R := fun t => ∑ i ∈ range (t+H.card+1), i
    ∀ p : ℕ, 0 < p → 2*B ≤ k →
    (∀ u ∈ U, u ≤ B) →
    (∀ x ∈ H, ∀ i < k+p, row n i ≠ x) →
    (∀ x, 0 < x → x ≤ B+p → x ∉ H → ∃ i < k+p, row n i = x) →
    (((range k).image (row n)).filter (fun x => B < x)).image (fun x => x+p) =
      ((range (k+p)).image (row n)).filter (fun x => B+p < x) →
    (∀ t, k ≤ t → t < k+p → ∃ u ∈ U, P t + u = R t) →
    P k + (b+q) = R k → P (k+1) + b = R (k+1) → P (k+p) + (b+q) = R (k+p) → False

-- A finite obstruction to H1 is decisive. The following argument
-- certifies its infinite continuation using only the data at the cut.
lemma full_prefix {a : ℕ → ℕ} {H : Finset ℕ} {t : ℕ}
    (pos : ∀ i, 0 < a i) (inj : Function.Injective a)
    (cap : ∀ i < t, a i ≤ t+H.card)
    (skip : ∀ x ∈ H, 0 < x ∧ x ≤ t ∧ ∀ i < t, a i ≠ x) :
    (range t).image a ∪ H = Icc 1 (t+H.card) ∧
    (∑ i ∈ range t, a i) + (∑ x ∈ H, x) = ∑ i ∈ range (t+H.card+1), i := by
  have dis : Disjoint ((range t).image a) H := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact (skip _ hy).2.2 _ (mem_range.mp hi) rfl
  have fill : (range t).image a ∪ H = Icc 1 (t+H.card) := by
    apply eq_of_subset_of_card_le
    · intro x hx
      apply mem_Icc.mpr
      rcases mem_union.mp hx with h|h
      · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
        exact ⟨pos _,cap _ (mem_range.mp hi)⟩
      · obtain ⟨lo,hi,_⟩ := skip _ h
        exact ⟨lo,by omega⟩
    · rw [card_union_of_disjoint dis,card_image_of_injective _ inj,card_range,Nat.card_Icc]
      omega
  refine ⟨fill,?_⟩
  rw [← interval_labels,← fill,sum_union dis,sum_image inj.injOn]

lemma lock_tail {T a : ℕ → ℕ} {F : Set ℕ} {H D : Finset ℕ} {k : ℕ}
    (ident : ∀ j, T j = ∑ i ∈ range (j+1), i)
    (G : ∀ t, IsLeast {m : ℕ | 0 < m ∧ (∀ i < t, a i ≠ m) ∧
      (∑ i ∈ range t, a i) + m ∉ F} (a t)) (inj : Function.Injective a)
    (edge : ∀ b ∈ D, T (k+1) - b ∈ F)
    (band : ∀ j ≥ k+2, ∀ b < j, T j - b ∈ F ↔ b ∈ D)
    (non : 0 < H.card) (skip : ∀ x ∈ H, 0 < x ∧ x ≤ k ∧ ∀ i < k, a i ≠ x)
    (cap : ∀ i < k, a i ≤ k+H.card)
    (small : (∑ x ∈ H, x) ≤ k) (free : (∑ x ∈ H, x) ∉ D)
    (block : ∀ x ∈ H, (∑ y ∈ H, y) - x ∈ D) :
    ∀ t ≥ k, ((∑ i ∈ range t, a i) + ∑ x ∈ H, x) = T (t+H.card) ∧
      ∀ x ∈ H, ∀ i < t, a i ≠ x := by
  have step : ∀ j, T (j+1) = T j + (j+1) := by intro j; rw [ident,ident,tri_step]
  have run : ∀ t ≥ k, (∀ i < t, a i ≤ t+H.card) ∧
      (∀ x ∈ H, 0 < x ∧ x ≤ t ∧ ∀ i < t, a i ≠ x) := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact ⟨cap,skip⟩
    | succ t ht ih =>
      obtain ⟨fill,total⟩ := full_prefix (fun i => (G i).1.1) inj ih.1 ih.2
      rw [← ident] at total
      have top : a t ≤ t+H.card+1 := by
        refine (G t).2 ⟨by omega,fun i hi => by have := ih.1 i hi; omega,?_⟩
        have he := step (t+H.card)
        have eq : (∑ i ∈ range t, a i) + (t+H.card+1) =
            T (t+H.card+1) - (∑ x ∈ H, x) := by omega
        rw [eq,band _ (by omega) _ (by omega)]
        exact free
      have avoid : ∀ x ∈ H, a t ≠ x := by
        intro x hx e
        have hx' : x ≤ (∑ y ∈ H, y) :=
          single_le_sum (f := fun y => y) (fun _ _ => Nat.zero_le _) hx
        have eq : (∑ i ∈ range t, a i) + a t = T (t+H.card) - ((∑ y ∈ H, y)-x) := by omega
        apply (G t).1.2.2
        rw [eq]
        rcases eq_or_lt_of_le (show k+1 ≤ t+H.card by omega) with h|h
        · rw [← h]
          exact edge _ (block _ hx)
        · exact (band _ h _ (by omega)).mpr (block _ hx)
      have next : a t = t+H.card+1 := by
        by_contra ne
        have m : a t ∈ Icc 1 (t+H.card) := mem_Icc.mpr ⟨(G t).1.1,by omega⟩
        rw [← fill,mem_union] at m
        rcases m with h|h
        · obtain ⟨i,hi,e⟩ := mem_image.mp h
          exact (G t).1.2.1 _ (mem_range.mp hi) e
        · exact avoid _ h rfl
      constructor
      · intro i hi
        rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|lt
        · omega
        · have := ih.1 i lt
          omega
      · intro x hx
        obtain ⟨lo,hi,miss⟩ := ih.2 x hx
        refine ⟨lo,by omega,fun i h => ?_⟩
        rcases eq_or_lt_of_le (Nat.le_of_lt_succ h) with rfl|lt
        · exact avoid _ hx
        · exact miss _ lt
  intro t ht
  obtain ⟨size,miss⟩ := run t ht
  rw [ident]
  exact ⟨(full_prefix (fun i => (G i).1.1) inj size miss).2,fun x hx => (miss _ hx).2.2⟩

lemma between_triangles {T : ℕ → ℕ}
    (step : ∀ j, T (j+1) = T j + (j+1)) (mono : StrictMono T)
    {i j b : ℕ} (lt : i < j) (hb : b < j) : T i < T j - b := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
  have := mono.monotone (show i ≤ l by omega)
  rw [step]
  omega

lemma band_unique {T : ℕ → ℕ}
    (step : ∀ j, T (j+1) = T j + (j+1)) (mono : StrictMono T)
    {i j x b : ℕ} (hx : x < i) (hb : b < j)
    (eq : T i - x = T j - b) : x = b := by
  rcases lt_trichotomy i j with l|e|r
  · have := between_triangles step mono l hb
    omega
  · subst j
    have := between_triangles step mono (show 0 < i by omega) hx
    omega
  · have := between_triangles step mono r hx
    omega

lemma offset_at_cut {n k : ℕ} (hn : 2 ≤ n) (hk : 0 < k)
    (cap : ∀ i < k, row n i ≤ k+1) :
    ∃ x : ℕ, 0 < x ∧ x ≤ k ∧ (∀ i < k, row n i ≠ x) ∧
      (∑ i ∈ range k, row n i) + x = (∑ i ∈ range (k+1+1), i) ∧
      (∑ i ∈ range k, row n i) ∉ forb (n-1) := by
  let A := (range k).image (row n)
  let B := Icc 1 (k+1)
  have sub : A ⊆ B := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact mem_Icc.mpr ⟨(greedy_row hn i).1.1,cap i (mem_range.mp hi)⟩
  have size : (B \ A).card = 1 := by
    rw [card_sdiff_of_subset sub]
    unfold A B
    rw [card_image_of_injective _ (injective_row hn),card_range,Nat.card_Icc]
    omega
  obtain ⟨x,hx⟩ := card_eq_one.mp size
  have mem : x ∈ B \ A := hx.symm ▸ mem_singleton_self x
  obtain ⟨hx',miss⟩ := mem_sdiff.mp mem
  obtain ⟨lo,hi⟩ := mem_Icc.mp hx'
  have total : (∑ i ∈ range k, row n i) + x = ∑ i ∈ range (k+1+1), i := by
    have h := sum_sdiff (f := fun i => i) sub
    rw [hx,sum_singleton] at h
    unfold A B at h
    rw [interval_labels,sum_image (injective_row hn).injOn] at h
    exact (add_comm _ _).trans h
  have free : (∑ i ∈ range k, row n i) ∉ forb (n-1) := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [sum_range_succ]
    exact (greedy_row hn i).1.2.2
  refine ⟨x,lo,?_,fun i h e => miss (mem_image.mpr ⟨i,mem_range.mpr h,e⟩),total,free⟩
  by_contra! lt
  rw [tri_step] at total
  apply free
  rw [show (∑ i ∈ range k, row n i) = (∑ i ∈ range (k+1), i) by omega,
    show n-1 = (n-2)+1 by omega]
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  exact (old_rows (T := fun j => ∑ b ∈ range (j+1), b) (fun _ => rfl) (n-2)).1 i

-- Once the earlier prefixes each fit within [1,k+1], their offsets
-- read off at k describe exactly all forbidden sites above T(k+1).
lemma finite_bands {T : ℕ → ℕ} (ident : ∀ j, T j = ∑ i ∈ range (j+1), i)
    {n k : ℕ} (hk : 0 < k)
    (cap : ∀ r, 2 ≤ r → r < n+2 → ∀ i < k, row r i ≤ k+1) :
    ∃ D : Finset ℕ, 0 ∈ D ∧
      (∀ b, b ∈ D ↔ b = 0 ∨ ∃ r, 2 ≤ r ∧ r < n+2 ∧
        (∑ i ∈ range k, row r i) + b = T (k+1)) ∧
      (∀ b ∈ D, T (k+1) - b ∈ forb (n+1)) ∧
      (∀ j ≥ k+2, ∀ b < j, T j - b ∈ forb (n+1) ↔ b ∈ D) := by
  have step : ∀ j, T (j+1) = T j + (j+1) := by intro j; rw [ident,ident,tri_step]
  have mono : StrictMono T := by rw [funext ident]; exact tri_mono
  induction n with
  | zero =>
    have init : ∀ j, T j = ∑ i ∈ range j, rowWith (forb 0) i := by
      intro j
      simp_rw [first]
      rw [ident,sum_range_succ' (fun b => b) j]
      simp
    refine ⟨{0},mem_singleton_self _,?_,?_,?_⟩
    · intro b
      rw [mem_singleton]
      exact ⟨Or.inl,fun e => e.elim id (by rintro ⟨r,_,_,_⟩; omega)⟩
    · intro b hb
      rw [mem_singleton] at hb
      rw [hb,Nat.sub_zero]
      exact Or.inr ⟨k,init _⟩
    · intro j hj b hb
      rw [forb,Set.mem_union,mem_singleton]
      constructor
      · rintro (h|⟨i,e⟩)
        · simp [forb] at h
        rw [← init] at e
        exact band_unique step mono hb (show 0 < i+1 by omega) e
      · rintro rfl
        exact Or.inr ⟨j-1,by rw [← init,Nat.sub_zero,show j-1+1 = j by omega]⟩
  | succ n ih =>
    obtain ⟨D,zero,read,edge,band⟩ := ih (fun r hr lt => cap r hr (by omega))
    have hn : 2 ≤ n+2 := by omega
    have fit := cap (n+2) hn (by omega)
    obtain ⟨x,hx,small,miss,total,free⟩ := offset_at_cut hn hk fit
    let P := fun t => ∑ i ∈ range t, row (n+2) i
    have ps : P k + x = T (k+1) := by rw [ident]; exact total
    have clear : x ∉ D := by
      intro h
      have f := edge x h
      rw [show T (k+1)-x = P k by omega] at f
      exact free f
    have tail : ∀ t ≥ k, P t + x = T (t+1) := by
      have lock := lock_tail (H := {x}) ident (greedy_row hn) (injective_row hn) edge band
        (by simp) (by simpa only [mem_singleton,forall_eq] using
          (show 0 < x ∧ x ≤ k ∧ ∀ i < k, row (n+2) i ≠ x from ⟨hx,small,miss⟩))
        (by simpa only [card_singleton] using fit) (by simpa using small)
        (by simpa using clear) (by simpa using zero)
      intro t ht
      simpa only [card_singleton,sum_singleton] using (lock t ht).1
    refine ⟨insert x D,mem_insert_of_mem zero,?_,?_,?_⟩
    · intro b
      rw [mem_insert,read]
      constructor
      · rintro (rfl|e|⟨r,hr,lt,hs⟩)
        · exact Or.inr ⟨_,hn,by omega,ps⟩
        · exact Or.inl e
        · exact Or.inr ⟨r,hr,by omega,hs⟩
      · rintro (e|⟨r,hr,lt,hs⟩)
        · exact Or.inr (Or.inl e)
        rcases eq_or_lt_of_le (show r ≤ n+2 by omega) with rfl|h
        · change P k + b = T (k+1) at hs
          exact Or.inl (by omega)
        · exact Or.inr (Or.inr ⟨r,hr,h,hs⟩)
    · intro b hb
      rw [forb]
      rcases mem_insert.mp hb with rfl|h
      · refine Or.inr ⟨k-1,?_⟩
        rw [show k-1+1 = k by omega]
        change T (k+1) - b = P k
        omega
      · exact Or.inl (edge _ h)
    · intro j hj b hb
      rw [forb,Set.mem_union,band j hj b hb,mem_insert,or_comm]
      change (∃ i, T j - b = P (i+1)) ∨ b ∈ D ↔ b = x ∨ b ∈ D
      apply or_congr_left
      constructor
      · rintro ⟨i,eq⟩
        by_cases hi : k ≤ i+1
        · have h := tail (i+1) hi
          exact band_unique step mono hb (show x < i+1+1 by omega) (by omega)
        · have pm : StrictMono P := strictMono_nat_of_lt_succ fun t => by
            unfold P
            rw [sum_range_succ]
            exact Nat.lt_add_of_pos_right (greedy_row hn t).1.1
          have := pm (show i+1 < k by omega)
          have := between_triangles step mono (show k+1 < j by omega) hb
          omega
      · rintro rfl
        refine ⟨j-2,?_⟩
        have h := tail (j-2+1) (by omega)
        rw [show j-2+1+1 = j by omega] at h
        omega

/-- Conversely, an example excluded by H1 really does refute
uniqueness. There is no extra tail condition to check. -/
theorem finite_obstruction (one : ∀ n : ℕ, 2 ≤ n → ∃! x, 0 < x ∧ ∀ i, row n i ≠ x) : H1 := by
  intro n k hn hk aligned D read H size miss cap small free block
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le hn
  rw [show n = r+2 by omega] at hn aligned read miss cap
  let T := fun j => ∑ i ∈ range (j+1), i
  obtain ⟨C,_,rd,edge,band⟩ :=
    finite_bands (T := T) (fun _ => rfl) (n := r) hk aligned
  have eq : D = C := Finset.ext (fun b => (read b).trans (rd b).symm)
  subst D
  have lock := lock_tail (T := T) (fun _ => rfl) (greedy_row hn) (injective_row hn)
    edge band (by omega) miss cap small free block
  obtain ⟨u,_,unique⟩ := one _ hn
  have same : ∀ x ∈ H, x = u := by
    intro x hx
    exact unique _ ⟨(miss _ hx).1,fun i => (lock (k+i+1) (by omega)).2 x hx i (by omega)⟩
  obtain ⟨x,y,hx,hy,ne⟩ := one_lt_card_iff.mp size
  exact ne ((same x hx).trans (same y hy).symm)

-- The periodic alternative also admits a finite certificate. A single
-- transition can be replayed p places later if the large used labels
-- translate by p and all other available labels are still blocked.
lemma replay_label {T P a : ℕ → ℕ} {F : Set ℕ} {H D : Finset ℕ}
    {k t p B u v : ℕ} (step : ∀ j, T (j+1) = T j + (j+1))
    (sp : ∀ i, P (i+1) = P i + a i)
    (G : ∀ i, IsLeast {m : ℕ | 0 < m ∧ (∀ j < i, a j ≠ m) ∧
      P i + m ∉ F} (a i))
    (band : ∀ j ≥ k+2, ∀ b < j, T j - b ∈ F ↔ b ∈ D)
    (ht : k ≤ t) (big : 2*B ≤ k) (count : 2 ≤ H.card)
    (bu : u ≤ B) (bv : v ≤ B)
    (s : P t + u = T (t+H.card)) (l : P (t+p) + u = T (t+p+H.card))
    (next : P (t+1) + v = T (t+1+H.card))
    (blocked : ∀ x ∈ H, x ≤ u ∧ u-x ∈ D)
    (low : ∀ x, 0 < x → x ≤ B+p → x ∉ H → ∃ i < k+p, a i = x)
    (used : ∀ x > B, (∃ i < t, a i = x) ↔ ∃ i < t+p, a i = x+p) :
    B < a t ∧ a (t+p) = a t + p ∧ P (t+p+1) + v = T (t+p+1+H.card) := by
  have early := step (t+H.card)
  have late := step (t+p+H.card)
  rw [sp,show t+1+H.card = t+H.card+1 by omega] at next
  have more : B < a t := by omega
  have shifted : ∀ x, B < x → x ≤ a t → (P t + x ∈ F ↔ P (t+p) + (x+p) ∈ F) := by
    intro x hx upper
    let b := t+H.card+1+u-x
    have lt : b < t+H.card+1 := by unfold b; omega
    have e : P t + x = T (t+H.card+1) - b := by unfold b; omega
    have e' : P (t+p) + (x+p) = T (t+p+H.card+1) - b := by unfold b; omega
    rw [e,e',band _ (by omega) _ lt,band _ (by omega) _ (by omega)]
  have top : a (t+p) ≤ a t+p := by
    refine (G (t+p)).2 ⟨by omega,?_,(shifted _ more le_rfl).not.mp (G t).1.2.2⟩
    intro i hi e
    obtain ⟨j,hj,ej⟩ := (used _ more).mpr ⟨i,hi,e⟩
    exact (G t).1.2.1 j hj ej
  have large : B+p < a (t+p) := by
    by_contra! small
    by_cases h : a (t+p) ∈ H
    · obtain ⟨hx,hd⟩ := blocked _ h
      apply (G (t+p)).1.2.2
      rw [show P (t+p) + a (t+p) = T (t+p+H.card) - (u-a (t+p)) by omega]
      exact (band _ (by omega) _ (by omega)).mpr hd
    obtain ⟨i,hi,e⟩ := low _ (G (t+p)).1.1 small h
    exact (G (t+p)).1.2.1 i (by omega) e
  let x := a (t+p)-p
  have hx : B < x ∧ x+p = a (t+p) := by unfold x; omega
  have bot : a t ≤ x := by
    refine (G t).2 ⟨by omega,?_,?_⟩
    · intro i hi e
      obtain ⟨j,hj,ej⟩ := (used _ hx.1).mp ⟨i,hi,e⟩
      exact (G (t+p)).1.2.1 j hj (ej.trans hx.2)
    · rw [shifted x hx.1 (by omega),hx.2]
      exact (G (t+p)).1.2.2
  refine ⟨more,by omega,?_⟩
  rw [sp,show t+p+1+H.card = t+p+H.card+1 by omega]
  omega

lemma next_used {a : ℕ → ℕ} {t p B : ℕ}
    (used : ∀ x > B, (∃ i < t, a i = x) ↔ ∃ i < t+p, a i = x+p)
    (eq : a (t+p) = a t + p) :
    ∀ x > B, (∃ i < t+1, a i = x) ↔ ∃ i < t+1+p, a i = x+p := by
  intro x hx
  constructor
  · rintro ⟨i,hi,e⟩
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|lt
    · exact ⟨i+p,by omega,by omega⟩
    obtain ⟨j,hj,ej⟩ := (used x hx).mp ⟨i,lt,e⟩
    exact ⟨j,by omega,ej⟩
  · rintro ⟨i,hi,e⟩
    rcases eq_or_lt_of_le (show i ≤ t+p by omega) with rfl|lt
    · exact ⟨t,by omega,by omega⟩
    obtain ⟨j,hj,ej⟩ := (used x hx).mpr ⟨i,lt,e⟩
    exact ⟨j,by omega,ej⟩

lemma lock_cycle {T P a : ℕ → ℕ} {F : Set ℕ} {H D U : Finset ℕ}
    {k p B : ℕ} (step : ∀ j, T (j+1) = T j + (j+1))
    (sp : ∀ i, P (i+1) = P i + a i)
    (G : ∀ i, IsLeast {m : ℕ | 0 < m ∧ (∀ j < i, a j ≠ m) ∧
      P i + m ∉ F} (a i))
    (band : ∀ j ≥ k+2, ∀ b < j, T j - b ∈ F ↔ b ∈ D)
    (hp : 0 < p) (big : 2*B ≤ k) (count : 2 ≤ H.card)
    (short : ∀ u ∈ U, u ≤ B)
    (blocked : ∀ u ∈ U, ∀ x ∈ H, x ≤ u ∧ u-x ∈ D)
    (miss : ∀ x ∈ H, ∀ i < k+p, a i ≠ x)
    (low : ∀ x, 0 < x → x ≤ B+p → x ∉ H → ∃ i < k+p, a i = x)
    (used : ∀ x > B, (∃ i < k, a i = x) ↔ ∃ i < k+p, a i = x+p)
    (trace : ∀ i, k ≤ i → i < k+p → ∃ u ∈ U, P i + u = T (i+H.card))
    (both : ∃ u ∈ U, P k + u = T (k+H.card) ∧ P (k+p) + u = T (k+p+H.card)) :
    ∀ x ∈ H, ∀ i, a i ≠ x := by
  have run : ∀ t, k ≤ t →
      (∃ u ∈ U, P t + u = T (t+H.card) ∧ P (t+p) + u = T (t+p+H.card)) ∧
      (∀ x > B, (∃ i < t, a i = x) ↔ ∃ i < t+p, a i = x+p) ∧
      (∀ x ∈ H, ∀ i < t+p, a i ≠ x) := by
    intro t
    induction t using Nat.strong_induction_on with
    | h t ih =>
      intro ht
      rcases eq_or_lt_of_le ht with e|lt
      · subst t
        exact ⟨both,used,miss⟩
      obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show t ≠ 0 by omega)
      obtain ⟨⟨u,hu,s,l⟩,seen,absent⟩ := ih i (by omega) (by omega)
      have succ : ∃ v ∈ U, P (i+1) + v = T (i+1+H.card) := by
        by_cases h : i+1 < k+p
        · exact trace (i+1) (by omega) h
        obtain ⟨v,hv,_,eq⟩ := (ih (i+1-p) (by omega) (by omega)).1
        rw [show i+1-p+p = i+1 by omega] at eq
        exact ⟨v,hv,eq⟩
      obtain ⟨v,hv,eq⟩ := succ
      obtain ⟨large,next,final⟩ := replay_label step sp G band (by omega) big count
        (short _ hu) (short _ hv) s l eq (blocked _ hu) low seen
      refine ⟨⟨v,hv,eq,?_⟩,next_used seen next,?_⟩
      · rw [show i+1+p = i+p+1 by omega]
        exact final
      · intro x hx j hj
        rcases eq_or_lt_of_le (show j ≤ i+p by omega) with rfl|h
        · have := (blocked _ hu x hx).1
          have := short _ hu
          omega
        · exact absent _ hx _ h
  exact fun x hx i => (run (k+i+1) (by omega)).2.2 x hx i (by omega)

lemma same_labels {a : ℕ → ℕ} {B k p : ℕ} :
    (((range k).image a).filter (fun x => B < x)).image (fun x => x+p) =
      ((range (k+p)).image a).filter (fun x => B+p < x) ↔
    ∀ x > B, (∃ i < k, a i = x) ↔ ∃ i < k+p, a i = x+p := by
  constructor
  · intro e x hx
    have h := Finset.ext_iff.mp e (x+p)
    simpa only [mem_image,mem_filter,mem_range,add_left_inj,exists_eq_right,hx,
      add_lt_add_iff_right,and_true] using h
  · intro h
    ext y
    simp only [mem_image,mem_filter,mem_range]
    constructor
    · rintro ⟨x,⟨used,gt⟩,rfl⟩
      exact ⟨(h x gt).mp used,by omega⟩
    · rintro ⟨used,gt⟩
      have hx : B < y-p := by omega
      exact ⟨y-p,⟨(h (y-p) hx).mpr (by rw [Nat.sub_add_cancel (by omega)]; exact used),hx⟩,by omega⟩

-- An actual periodic tail gives the matching prefixes without any
-- unproved bound on when the row reaches its eventual behavior.
lemma later_labels {T P a d : ℕ → ℕ} {H : Finset ℕ} {k p B K : ℕ}
    (step : ∀ j, T (j+1) = T j + (j+1))
    (sp : ∀ i, P (i+1) = P i + a i)
    (inj : Function.Injective a)
    (holes : ∀ x, x ∈ H ↔ 0 < x ∧ ∀ i, a i ≠ x)
    (prof : ∀ t ≥ K, (∀ x ∈ H, x ≤ d t) ∧ d t ≤ B ∧ P t + d t = T (t+H.card))
    (move : ∀ t ≥ K, a (t+p) = a t + p) (start : K + 2*B ≤ k) :
    (∀ x, 0 < x → x ≤ B+p → x ∉ H → ∃ i < k+p, a i = x) ∧
    (((range k).image a).filter (fun x => B < x)).image (fun x => x+p) =
      ((range (k+p)).image a).filter (fun x => B+p < x) := by
  have high : ∀ y > B, ∃ i, a i = y := by
    intro y hy
    by_contra! h
    have := (prof K le_rfl).1 y ((holes _).mpr ⟨by omega,h⟩)
    have := (prof K le_rfl).2.1
    omega
  constructor
  · intro x hx small miss
    have occurs : ∃ i, a i = x := by
      by_contra! h
      exact miss ((holes _).mpr ⟨hx,h⟩)
    obtain ⟨i,rfl⟩ := occurs
    refine ⟨i,?_,rfl⟩
    by_contra! big
    obtain ⟨_,b,h⟩ := prof (i+1) (by omega)
    rw [sp,show i+1+H.card = i+H.card+1 by omega,step,← (prof i (by omega)).2.2] at h
    omega
  · apply same_labels.mpr
    intro x hx
    obtain ⟨i,hi⟩ := high x hx
    obtain ⟨j,hj⟩ := high (x+p) (by omega)
    constructor
    · rintro ⟨l,hl,e⟩
      refine ⟨j,?_,hj⟩
      by_contra! big
      have h := move (j-p) (by omega)
      rw [show j-p+p = j by omega] at h
      have := inj (show a (j-p) = a l by omega)
      omega
    · rintro ⟨l,hl,e⟩
      refine ⟨i,?_,hi⟩
      by_contra! big
      have h := move i (by omega)
      have := inj (show a (i+p) = a l by omega)
      omega

theorem cycle_obstruction (one : ∀ n : ℕ, 2 ≤ n → ∃! x, 0 < x ∧ ∀ i, row n i ≠ x) : H2 := by
  intro n k hn hk aligned D read H U V q b lo hi count pos blocked _ _ _ _ _ earlier _ _ _ _
  dsimp only
  intro p hp big short miss low used trace start _ finish
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le hn
  rw [show n = r+2 by omega] at hn aligned read miss low used trace start finish
  let T := fun j => ∑ i ∈ range (j+1), i
  let P := fun t => ∑ i ∈ range t, row (r+2) i
  obtain ⟨C,_,rd,_,band⟩ := finite_bands (T := T) (fun _ => rfl) (n := r) hk aligned
  have eq : D = C := Finset.ext (fun x => (read x).trans (rd x).symm)
  subst D
  have lock := lock_cycle (P := P) (T := T) tri_step (fun _ => sum_range_succ _ _)
    (greedy_row hn) band hp big count short (fun u hu => (blocked _ hu).2)
    miss low (same_labels.mp used) trace ⟨_,earlier,start,finish⟩
  obtain ⟨u,_,unique⟩ := one _ hn
  have same : ∀ x ∈ H, x = u := fun x hx => unique _ ⟨pos x hx,lock x hx⟩
  obtain ⟨x,y,hx,hy,ne⟩ := one_lt_card_iff.mp count
  exact ne ((same x hx).trans (same y hy).symm)

/-- A positive finite certificate for any initial group of rows.
It is enough for their first k labels to lie in [1,k+1] at a common
nonzero cut. Conversely such a cut exists whenever they are good. -/
theorem positive_cut (n : ℕ) :
    (∀ r, 2 ≤ r → r < n+2 → ∃! x, 0 < x ∧ ∀ i, row r i ≠ x) ↔
    ∃ k : ℕ, 0 < k ∧ ∀ r, 2 ≤ r → r < n+2 → ∀ i < k, row r i ≤ k+1 := by
  constructor
  · intro prior
    obtain ⟨_,_,L,cut⟩ := read_offsets prior
    exact ⟨L+1,by omega,(cut (L+1) (by omega)).1⟩
  · rintro ⟨k,hk,cap⟩ r hr lt
    obtain ⟨j,he⟩ := Nat.exists_eq_add_of_le hr
    rw [show r = j+2 by omega] at hr lt ⊢
    let T := fun j => ∑ i ∈ range (j+1), i
    obtain ⟨D,zero,_,edge,band⟩ := finite_bands (T := T) (fun _ => rfl) (n := j) hk
      (fun s hs l => cap s hs (by omega))
    have fit := cap _ hr lt
    obtain ⟨x,hx,small,miss,total,free⟩ := offset_at_cut hr hk fit
    have clear : x ∉ D := by
      intro h
      have hh := edge x h
      change (∑ i ∈ range k, row (j+2) i) + x = T (k+1) at total
      rw [← total,Nat.add_sub_cancel] at hh
      exact free hh
    have skip : ∀ y ∈ ({x} : Finset ℕ), 0 < y ∧ y ≤ k ∧ ∀ i < k, row (j+2) i ≠ y := by
      simpa only [mem_singleton,forall_eq] using
        (show 0 < x ∧ x ≤ k ∧ ∀ i < k, row (j+2) i ≠ x from ⟨hx,small,miss⟩)
    have bound : ∀ i < k, row (j+2) i ≤ k+({x} : Finset ℕ).card := by
      simpa only [card_singleton] using fit
    have lock := lock_tail (H := {x}) (T := T) (fun _ => rfl) (greedy_row hr)
      (injective_row hr) edge band (by simp) skip bound (by simpa using small)
      (by simpa using clear) (by simpa using zero)
    refine ⟨x,⟨hx,fun i => (lock (k+i+1) (by omega)).2 x (mem_singleton_self _) i (by omega)⟩,?_⟩
    rintro y ⟨hy,absent⟩
    by_cases early : y ≤ k+1
    · have fill := (full_prefix (fun i => (greedy_row hr i).1.1) (injective_row hr) bound skip).1
      rw [card_singleton] at fill
      have mem : y ∈ Icc 1 (k+1) := mem_Icc.mpr ⟨hy,early⟩
      rw [← fill,mem_union,mem_singleton] at mem
      rcases mem with h|e
      · obtain ⟨i,_,ei⟩ := mem_image.mp h
        exact (absent i ei).elim
      · exact e
    · have profile : ∀ i ≥ k, (∑ l ∈ range i, row (j+2) l) + x = T (i+1) := by
        intro i hi
        simpa only [sum_singleton,card_singleton] using (lock i hi).1
      have delta := profile (y-2+1) (by omega)
      have step : ∀ i, T (i+1) = T i + (i+1) := tri_step
      rw [sum_range_succ,step,← profile (y-2) (by omega)] at delta
      exact (absent (y-2) (by omega)).elim

lemma excludes_many (straight : H1) (cycle : H2) (n : ℕ)
    (prior : ∀ r, 2 ≤ r → r < n+2 → ∃! x, 0 < x ∧ ∀ i, row r i ≠ x) :
    ∃! x, 0 < x ∧ ∀ i, row (n+2) i ≠ x := by
  classical
  obtain ⟨D,hd,L,cut⟩ := read_offsets prior
  let T := fun j => ∑ i ∈ range (j+1), i
  let a := row (n+2)
  let P := fun k => ∑ i ∈ range k, a i
  let F := forb (n+1)
  have hn : 2 ≤ n+2 := by omega
  obtain ⟨H,non,holes,p,K,hp,d,hp'⟩ := row_profile _ hn
  have uniq : ∀ x ∈ H, ∀ y ∈ H, x = y := by
    intro x hx y hy
    by_contra ne
    have size : 2 ≤ H.card := one_lt_card_iff.mpr ⟨x,y,hx,hy,ne⟩
    have prof : ∀ k ≥ K, (∀ z ∈ H, z ≤ d k) ∧ d k ≤ (∑ z ∈ H, z) ∧
        P k + d k = T (k+H.card) ∧ d k = d (k+p) :=
      fun k hk => ⟨(hp' k hk).1,(hp' k hk).2.1,(hp' k hk).2.2.1,(hp' k hk).2.2.2.1⟩
    have short : ∀ k ≥ K, (∀ z ∈ H, z ≤ d k) ∧ d k ≤ (∑ z ∈ H, z) ∧
        P k + d k = T (k+H.card) :=
      fun k hk => ⟨(prof k hk).1,(prof k hk).2.1,(prof k hk).2.2.1⟩
    have G : ∀ k, IsLeast {m : ℕ | 0 < m ∧ (∀ i < k, a i ≠ m) ∧ P k + m ∉ F} (a k) :=
      greedy_row hn
    have sp : ∀ t, P (t+1) = P t + a t := fun _ => sum_range_succ _ _
    have inj : Function.Injective a := injective_row hn
    let U := (range ((∑ z ∈ H, z)+1)).filter fun u => ∃ i ≥ K, d i = u
    have values : ∀ u, u ∈ U ↔ ∃ i ≥ K, d i = u := by
      intro u
      refine ⟨fun hu => (mem_filter.mp hu).2,fun he => mem_filter.mpr ⟨?_,he⟩⟩
      obtain ⟨i,hi,rfl⟩ := he
      exact mem_range.mpr (Nat.lt_succ_of_le (prof i hi).2.1)
    have forbids := forbidden_distances (T := T) hp sp G hd holes prof values inj
    have un : U.Nonempty := ⟨_,(values _).mpr ⟨K,le_rfl,rfl⟩⟩
    let lo := U.min' un
    let hi := U.max' un
    have low : lo ∈ U := min'_mem U un
    have high : hi ∈ U := max'_mem U un
    have span : ∀ u ∈ U, lo ≤ u ∧ u ≤ hi :=
      fun u hu => ⟨min'_le U _ hu,le_max' U _ hu⟩
    obtain ⟨J,old⟩ := hd (3*(∑ z ∈ H, z)+3)
    let A := K+P K+J+2*(∑ z ∈ H, z)+L+1
    have ak : K ≤ A := by unfold A; omega
    have aj : P K+J+(∑ z ∈ H, z)+1 ≤ A := by unfold A; omega
    obtain ⟨aligned,read⟩ := cut A (by unfold A; omega)
    have make : ∀ k q, A ≤ k → (∀ i ≥ K, d i ≤ d (i+1)+q) → d k = d (k+1)+q →
        ∃ V : Finset ℕ, V.card = q ∧
          (∑ z ∈ H, z) + (∑ i ∈ range q, i) = d (k+1) + ∑ v ∈ V, v ∧
          ∀ v ∈ V, 0 < v ∧ v+lo < hi+q ∧ d (k+1)+v ∈ D :=
      fun k q hk' best jump =>
        record_constraint (T := T) (P := P) tri_step (fun _ => rfl) G old holes short values span inj high
          (by omega) (by omega) best jump (fun _ => rfl)
    by_cases more : 2 ≤ U.card
    · obtain ⟨k,q,hk,ha,pos,jump,best,gap⟩ :=
        peak_shift hp (fun k hk => (prof k hk).2.2.2) values more A
      obtain ⟨V,card,tally,hv⟩ := make k q ha best jump
      have later : d (k+1) ∈ U := (values _).mpr ⟨k+1,by omega,rfl⟩
      have earlier : d (k+1)+q ∈ U := (values _).mpr ⟨k,hk,jump⟩
      have ks : K + 2*(∑ z ∈ H, z) ≤ k := by unfold A at ha; omega
      obtain ⟨beginning,labels⟩ := later_labels (T := T) tri_step sp inj holes short
        (p := p) (fun t ht => (hp' t ht).2.2.2.2) ks
      obtain ⟨aligned',read'⟩ := cut k (by unfold A at ha; omega)
      refine cycle _ k hn (by omega) aligned' D read' H U V q _ lo hi size
        (fun z hz => ((holes _).mp hz).1) forbids low high span pos later earlier gap hv card tally
        p hp (by omega) ?_ (fun z hz i _ => ((holes _).mp hz).2 i)
        beginning labels ?_ ?_ (short (k+1) (by omega)).2.2 ?_
      · intro u hu
        obtain ⟨i,hi,rfl⟩ := (values _).mp hu
        exact (prof _ hi).2.1
      · intro t ht _
        exact ⟨_,(values _).mpr ⟨t,by omega,rfl⟩,(short t (by omega)).2.2⟩
      · rw [← jump]
        exact (short k hk).2.2
      · rw [← jump,(prof _ hk).2.2.2]
        exact (short (k+p) (by omega)).2.2
    · have stable : ∀ k ≥ K, d k = d (k+1) := by
        intro k hk
        by_contra e
        have e' : 1 < U.card := one_lt_card_iff.mpr
          ⟨_,_,(values _).mpr ⟨k,hk,rfl⟩,(values _).mpr ⟨k+1,by omega,rfl⟩,e⟩
        omega
      obtain ⟨V,hc,sum,_⟩ := make A 0 le_rfl
        (fun i hi' => (stable i hi').le) (stable A ak)
      have ve := card_eq_zero.mp hc
      simp [ve] at sum
      have seen : (∑ z ∈ H, z) ∈ U := (values _).mpr ⟨A+1,by omega,sum.symm⟩
      have fe := forbids _ seen
      refine straight _ A hn (by omega) aligned D read H size ?_ ?_ (by omega) fe.1
        (fun z hz => (fe.2 _ hz).2)
      · intro z hz
        obtain ⟨pos,miss⟩ := (holes _).mp hz
        have := (fe.2 _ hz).1
        exact ⟨pos,by omega,fun i _ => miss i⟩
      · intro i ia
        change a i ≤ A+H.card
        by_cases early : i < K
        · have pm : StrictMono P := strictMono_nat_of_lt_succ fun k => by
            rw [sp]
            exact Nat.lt_add_of_pos_right (G k).1.1
          have := pm.monotone (show i+1 ≤ K from early)
          rw [sp] at this
          omega
        · have h := (short (i+1) (by omega)).2.2
          have step : ∀ j, T (j+1) = T j + (j+1) := tri_step
          rw [sp,show i+1+H.card = i+H.card+1 by omega,step,← (short i (by omega)).2.2] at h
          have := stable i (by omega)
          omega
  obtain ⟨x,hx⟩ := non
  exact ⟨x,(holes _).mp hx,fun y hy => uniq y ((holes _).mpr hy) x hx⟩

/-- Uniqueness in all rows is equivalent to the absence of two
kinds of finitely checkable obstruction. -/
theorem finite_criterion :
    (∀ n : ℕ, 2 ≤ n → ∃! x, 0 < x ∧ ∀ i, row n i ≠ x) ↔ H1 ∧ H2 := by
  refine ⟨fun h => ⟨finite_obstruction h,cycle_obstruction h⟩,?_⟩
  rintro ⟨straight,cycle⟩ n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rintro hn
    obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le hn
    rw [show n = r+2 by omega] at ih ⊢
    exact excludes_many straight cycle r (fun m hm lt => ih m lt hm)

theorem main : H1 → H2 → OMA.R_oeis_a399907_c2_R1.H2 := by
  intro straight cycle
  have all := finite_criterion.mpr ⟨straight,cycle⟩
  intro n r hr rn _ _ x y hx xy _
  obtain ⟨z,_,hz⟩ := all n (by omega)
  by_contra! missing
  have xz := hz x ⟨hx,fun i => (missing i).1⟩
  have yz := hz y ⟨by omega,fun i => (missing i).2⟩
  omega

end OMA.R_oeis_a399907_c2_R1_H2_R1
