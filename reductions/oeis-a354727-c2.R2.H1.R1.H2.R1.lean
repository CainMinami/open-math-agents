import OMAReductions.R_oeis_a354727_c2_R2_H1_R1

-- Credit: @al5ar8
/-!
# A354727. From the order of rising sources to the order of drop sizes

Write x(i) = a(i+2). The first question concerns the starting labels of
positive edges. The second counts pairs of consecutive negative edges.
Both are open. Neither assumes a bound on either sign of displacement.

The key estimate is crossing_bound. Take a band of positive magnitudes
unused by a prefix. For rises larger than the band starting below R, add
any compatible unused shift. The result must be an earlier label by
greediness. It cannot itself start a rise by the near ordering of those
sources. Except for consecutive drops, it was reached by a rise. The
source order makes that earlier rise at least as large as the shift up to
a small error. Cut off destinations at R plus the upper end of the band.
The large earlier rises staying below the cutoff cancel from the count.
The remaining crossings are bounded by the band width and the errors.

A grid of label cutoffs now bounds the positive tail at every prefix.
Two consecutive large rises need a large change in their ordered sources,
so there are few such pairs. A drop between two rises is at most the
preceding rise plus a small error. This bounds the negative tail at every
prefix. A second grid, this time of index cutoffs, counts the inversions.

Uses the arithmetic theorem of @al5ar8 in #424789, including its bound on
translations subject to the common-factor rule. The signed prefix facts in
#423801 credit @YutaViriato and @csjune. The sign identity also appears in
@al5ar8's #425308. The label cutoff and cancellation argument is new here.
-/

namespace OMA.R_oeis_a354727_c2_R2_H1_R1_H2_R1

open Finset OMA.S_oeis_a354727_c2 OMA.R_oeis_a354727_c2_R2

/-- After discarding few rows, the origins of rises have small backwards
excursions. Both tolerances can be arbitrarily small fractions of n. -/
def H1 : Prop :=
  let v := fun i => a (i+2)
  ∀ C : ℕ, 0 < C → ∃ B : ℕ, ∀ n ≥ B, ∃ J : Finset ℕ, C*J.card ≤ n ∧
    ∀ i < n, ∀ j < n, i < j → i ∉ J → j ∉ J →
      v i < v (i+1) → v j < v (j+1) → v i ≤ v j+n/C

/-- Two consecutive drops occur on a set of indices of density zero. -/
def H2 : Prop :=
  let v := fun i => a (i+2)
  ∀ C : ℕ, 0 < C → ∃ B : ℕ, ∀ n ≥ B, C*((range n).filter
    (fun i => ¬v i < v (i+1) ∧ ¬v (i+1) < v (i+1+1))).card ≤ n

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem main : H1 → H2 → OMA.R_oeis_a354727_c2_R2_H1_R1.H2 := by
  intro hsource hsign
  classical
  let x (i : ℕ) := (terms i).headD 0
  let asc (i : ℕ) := x i < x (i+1)
  let U (n : ℕ) := ((range n).filter asc).card
  let D (n : ℕ) := ((range n).filter fun i => ¬asc i).card
  let drop (i : ℕ) := x i - x (i+1)
  let rise (i : ℕ) := x (i+1) - x i
  let largeD (n s : ℕ) := ((range n).filter fun i => s < drop i).card
  have ud (n : ℕ) : U n + D n = n := by
    simpa only [U,D,card_range] using card_filter_add_card_filter_not (s := range n) asc

  have ustep {n : ℕ} (h : asc n) : U (n+1) = U n + 1 := by
    unfold U
    rw [range_add_one, filter_insert, if_pos h, card_insert_of_notMem]
    simp

  have dstep {n : ℕ} (h : ¬asc n) : D (n+1) = D n + 1 := by
    unfold D
    rw [range_add_one, filter_insert, if_pos h, card_insert_of_notMem]
    simp

  let vals (n : ℕ) := (range (n+1)).image x

  have val_mem {i n : ℕ} (h : i ≤ n) : x i ∈ vals n :=
    mem_image_of_mem _ (mem_range.mpr (Nat.lt_succ_of_le h))

  have fresh (i : ℕ) : ((x (i+1) : ℤ) - x i) ∉ diffs (terms i) := by
    let S := {v : ℕ | 0 < v ∧ v ∉ terms i ∧ 1 < Nat.gcd v (x i) ∧
      (v : ℤ) - x i ∉ diffs (terms i)}
    have he : x (i+1) = sInf S := rfl
    have hm : x (i+1) ∈ S := by
      rw [he]
      apply Nat.sInf_mem
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty.mp h,Nat.sInf_empty] at he
      exact (zero_lt_one.trans (large (i+1))).ne he.symm
    exact hm.2.2.2

  have diff_mem {i j : ℕ} (h : i < j) :
      ((x (i+1) : ℤ) - x i) ∈ diffs (terms j) := by
    have step (k : ℕ) : diffs (terms (k+1)) =
        ((x (k+1) : ℤ) - x k) :: diffs (terms k) := by
      have hn : terms k ≠ [] := by cases k <;> simp [terms]
      have aux (m : ℕ) (l : List ℕ) (h : l ≠ []) :
          diffs (m :: l) = ((m : ℤ) - l.headD 0) :: diffs l := by
        cases l with
        | nil => contradiction
        | cons => rfl
      rw [terms,aux _ _ hn]
      rfl
    induction j, h using Nat.le_induction with
    | base => rw [step]; exact List.mem_cons_self ..
    | succ j _ ih => rw [step]; exact List.mem_cons_of_mem _ ih

  have drop_inj {i j : ℕ} (hi : ¬asc i) (hj : ¬asc j)
      (he : drop i = drop j) : i = j := by
    have heq : (x (i+1) : ℤ) - x i = (x (j+1) : ℤ) - x j := by
      unfold drop at he
      unfold asc at hi hj
      omega
    rcases lt_trichotomy i j with h | h | h
    · exact False.elim (fresh j (heq ▸ diff_mem h))
    · exact h
    · exact False.elim (fresh i (heq.symm ▸ diff_mem h))

  have rise_inj {i j : ℕ} (hi : asc i) (hj : asc j)
      (he : rise i = rise j) : i = j := by
    have heq : (x (i+1) : ℤ) - x i = (x (j+1) : ℤ) - x j := by
      unfold rise at he
      unfold asc at hi hj
      omega
    rcases lt_trichotomy i j with h | h | h
    · exact False.elim (fresh j (heq ▸ diff_mem h))
    · exact h
    · exact False.elim (fresh i (heq.symm ▸ diff_mem h))

  have rankD (i : ℕ) : D (i+1) = D i + if asc i then 0 else 1 := by
    by_cases h : asc i
    · have := ustep h
      have h1 := ud i
      have h2 := ud (i+1)
      rw [if_pos h]
      omega
    rw [if_neg h,dstep h]

  let consecutiveU (n : ℕ) := (range n).filter (fun i => asc i ∧ asc (i+1))
  let consecutiveD (n : ℕ) := (range n).filter (fun i => ¬asc i ∧ ¬asc (i+1))

  have sign_pairs (n : ℕ) :
      2*U n + (consecutiveD n).card + (if asc n then 1 else 0) =
      n + (consecutiveU n).card + (if asc 0 then 1 else 0) := by
    induction n with
    | zero => simp [U,consecutiveU,consecutiveD]
    | succ n ih =>
      have h1 := rankD n
      have h2 := ud n
      have h3 := ud (n+1)
      have hu : (consecutiveU (n+1)).card =
          (consecutiveU n).card + if asc n ∧ asc (n+1) then 1 else 0 := by
        unfold consecutiveU
        rw [range_add_one,filter_insert]
        split
        · rw [card_insert_of_notMem (by simp)]
        · simp
      have hd : (consecutiveD (n+1)).card =
          (consecutiveD n).card + if ¬asc n ∧ ¬asc (n+1) then 1 else 0 := by
        unfold consecutiveD
        rw [range_add_one,filter_insert]
        split
        · rw [card_insert_of_notMem (by simp)]
        · simp
      by_cases ha : asc n <;> by_cases hb : asc (n+1) <;>
        simp only [ha,hb,not_true_eq_false,not_false_eq_true,if_true,if_false,
          true_and,false_and] at hu hd h1 ih ⊢ <;> omega

  have shift_prior {n i t : ℕ} (hi : i < n) (ht : 1 < t)
      (hg : 1 < Nat.gcd t (x i)) (hl : t < rise i)
      (hu : ∀ j < n, rise j ≠ t) : ∃ k ≤ i, x k = x i+t := by
    by_contra! h
    have hg' : 1 < Nat.gcd (x i+t) (x i) := by
      rw [Nat.add_comm,Nat.gcd_add_self_left]
      exact hg
    unfold rise at hl
    have hc := prior (i := i) (t := x i+t) (by omega)
      (show x i+t < x (i+1) by omega) hg' h
    rcases hc with he|⟨j,hj,he⟩
    · change ((x i+t : ℕ) : ℤ) - x i = 1 at he
      omega
    apply hu j (by omega)
    change ((x i+t : ℕ) : ℤ) - x i = (x (j+1) : ℤ) - x j at he
    unfold rise
    omega

  obtain ⟨local_control,shift_control⟩ := OMA.R_oeis_a354727_c2_R2_H1_R1.arithmetic

  /- The source order identifies the earlier edge producing a skipped label. -/
  let sourceFrame (n s : ℕ) (J : Finset ℕ) : Prop :=
    J.card ≤ s ∧ ∀ i < n, i ∉ J → x i ≤ 3*n ∧ (asc i ∨ asc (i+1)) ∧
      ∀ j < n, i < j → j ∉ J → asc i → asc j → x i ≤ x j+s

  let shiftBound (n s : ℕ) : Prop := ∀ S T V : Finset ℕ,
      S ⊆ vals n → T ⊆ Icc 1 n → V ⊆ vals n → s < S.card → s < T.card →
      (∀ u ∈ S, ∀ t ∈ T, 1 < Nat.gcd t u → u+t ∈ V) → S.card ≤ V.card + 4*s

  let fringeRows (J : Finset ℕ) := insert 0 (J ∪ J.image (fun j => j+1))

  have fringeRows_card {n s : ℕ} {J : Finset ℕ} (hf : sourceFrame n s J) :
      (fringeRows J).card ≤ 2*s+1 := by
    have h1 := card_insert_le 0 (J ∪ J.image (fun j => j+1))
    have h2 := card_union_le J (J.image (fun j => j+1))
    have h3 := card_image_le (s := J) (f := fun j => j+1)
    have := hf.1
    unfold fringeRows
    omega

  have earlier_rise {n s h a t i : ℕ} {J : Finset ℕ}
      (hf : sourceFrame n s J) (hh : h ≤ n) (hi : i < h) (hj : i ∉ J)
      (ha : 2*s+1 ≤ a) (ht : a < t) (hl : t < rise i)
      (hu : ∀ j < h, rise j ≠ t) (hg : 1 < Nat.gcd t (x i)) :
      x i+t ∈ (fringeRows J).image x ∨
        ∃ j < h,a-s < rise j ∧ x (j+1) = x i+t := by
    obtain ⟨k,hk,he⟩ := shift_prior hi (by omega) hg hl hu
    by_cases hbad : k ∈ fringeRows J
    · exact Or.inl (mem_image.mpr ⟨k,hbad,he⟩)
    simp only [fringeRows,mem_insert,mem_union,mem_image,not_or,not_exists,not_and] at hbad
    obtain ⟨h0,h1,h2⟩ := hbad
    have hit : asc i := Nat.sub_pos_iff_lt.mp (show 0 < rise i by omega)
    have hki : k < i := by
      by_contra! h
      have : k=i := by omega
      subst k
      omega
    have h3 : ¬asc k := by
      intro h3
      have := (hf.2 k (by omega) h1).2.2 i (by omega) hki hj h3 hit
      omega
    have h4 : k-1 ∉ J := fun h => h2 _ h (by omega)
    have h5 := hf.2 (k-1) (by omega) h4
    have h6 : asc (k-1) := h5.2.1.resolve_right (by rwa [Nat.sub_add_cancel (by omega : 1 ≤ k)])
    have h7 := h5.2.2 i (by omega) (by omega) hj h6 hit
    refine Or.inr ⟨k-1,by omega,?_,?_⟩
    · unfold rise
      rw [Nat.sub_add_cancel (by omega : 1 ≤ k)]
      omega
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ k)]

  /- Cancel large rises whose destinations remain below the cutoff. -/
  let risingBand (h a b : ℕ) := (range h).filter (fun i => a < rise i ∧ rise i ≤ b)

  have rising_count (h a b : ℕ) : (risingBand h a b).card ≤ b-a := by
    have hc : (risingBand h a b).card ≤ (Ioc a b).card := by
      refine card_le_card_of_injOn rise (fun i hi => mem_Ioc.mpr (mem_filter.mp hi).2) ?_
      intro i hi j hj
      have ha : ∀ k ∈ risingBand h a b,asc k := by
        intro k hk
        exact Nat.sub_pos_iff_lt.mp (Nat.zero_lt_of_lt (mem_filter.mp hk).2.1)
      exact rise_inj (ha _ hi) (ha _ hj)
    rwa [Nat.card_Ioc] at hc

  let crossers (h b R : ℕ) (J : Finset ℕ) :=
    (range h).filter (fun i => i ∉ J ∧ b < rise i ∧ x i ≤ R ∧ R+b < x (i+1))

  have crossing_bound {n s h a b : ℕ} {J T : Finset ℕ} (hf : sourceFrame n s J)
      (hs : shiftBound n s) (hh : h ≤ n) (ha : 2*s+1 ≤ a) (hab : a ≤ b) (hb : b ≤ n)
      (ht : s < T.card) (hm : ∀ t ∈ T,a < t ∧ t ≤ b ∧ ∀ j < h, rise j ≠ t)
      (R : ℕ) : (crossers h b R J).card ≤ b-a+8*s+1 := by
    let S := (range h).filter (fun i => i ∉ J ∧ b < rise i ∧ x i ≤ R)
    let A := S.filter (fun i => x (i+1) ≤ R+b)
    let B := A ∪ J ∪ risingBand h (a-s) b
    let V := ((fringeRows J).image x ∪ B.image (fun j => x (j+1))) ∩ vals n
    have he : S.card = A.card + (crossers h b R J).card := by
      have h1 := card_filter_add_card_filter_not (s := S) (fun i => x (i+1) ≤ R+b)
      have h2 : S.filter (fun i => ¬x (i+1) ≤ R+b) = crossers h b R J := by
        ext i
        simp only [S,crossers,mem_filter,not_le,and_assoc]
      rw [h2] at h1
      exact h1.symm
    by_cases h0 : S.card ≤ s
    · omega
    have hS : S.image x ⊆ vals n := by
      intro v hv
      obtain ⟨i,hI,rfl⟩ := mem_image.mp hv
      exact val_mem ((mem_range.mp (mem_filter.mp hI).1).le.trans hh)
    have hT : T ⊆ Icc 1 n := by
      intro t h
      obtain ⟨h1,h2,_⟩ := hm t h
      exact mem_Icc.mpr ⟨by omega,by omega⟩
    have hout : ∀ v ∈ S.image x,∀ t ∈ T,1 < Nat.gcd t v → v+t ∈ V := by
      intro v hv t ht' hg
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
      obtain ⟨hi,hj,hu,hx⟩ := mem_filter.mp hi
      replace hi := mem_range.mp hi
      obtain ⟨ha',hb',hm'⟩ := hm t ht'
      obtain ⟨k,hk,he⟩ := shift_prior hi (by omega) hg (by omega) hm'
      apply mem_inter.mpr
      refine ⟨?_,mem_image.mpr ⟨k,mem_range.mpr (by omega),he⟩⟩
      rcases earlier_rise hf hh hi hj ha ha' (by omega) hm' hg with h|⟨j,hj',hr,he'⟩
      · exact mem_union_left _ h
      refine mem_union_right _ (mem_image.mpr ⟨j,?_,he'⟩)
      by_cases hjj : rise j ≤ b
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_range.mpr hj',hr,hjj⟩)
      apply mem_union_left
      by_cases hjk : j ∈ J
      · exact mem_union_right _ hjk
      apply mem_union_left
      unfold rise at hjj
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hj',hjk,by unfold rise; omega,by omega⟩,
        by omega⟩
    have hx : (S.image x).card = S.card := card_image_of_injective _ inj
    have h4 := hs _ _ V hS hT (inter_subset_right ..) (by omega) ht hout
    have h5 : V.card ≤ (fringeRows J).card + B.card := (card_le_card (inter_subset_left ..)).trans
      ((card_union_le ..).trans (Nat.add_le_add card_image_le card_image_le))
    have h6 := fringeRows_card hf
    have h7 : B.card ≤ A.card + J.card + (risingBand h (a-s) b).card :=
      (card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _)
    have h8 := rising_count h (a-s) b
    have := hf.1
    omega

  /- Large consecutive rises occupy distinct source intervals. -/
  let meshSize (L s : ℕ) := 100*L*L*s

  let meshOK (n L s : ℕ) : Prop :=
    20 ≤ L ∧ 0 < s ∧ L*meshSize L s ≤ n ∧ n ≤ 2*L*meshSize L s

  have mesh_info {n L s : ℕ} (hs : meshOK n L s) :
      20*meshSize L s ≤ n ∧ 100*s ≤ meshSize L s ∧
      6*L+1 ≤ meshSize L s ∧ 4*L*s ≤ meshSize L s := by
    obtain ⟨h,h',h1,_⟩ := hs
    refine ⟨(Nat.mul_le_mul_right _ h).trans h1,?_,?_,?_⟩
    · unfold meshSize
      exact Nat.mul_le_mul_right _ (by nlinarith only [h])
    · unfold meshSize
      nlinarith only [h,Nat.mul_le_mul_left (100*L*L) h']
    unfold meshSize
    exact Nat.mul_le_mul_right _ (by nlinarith only [h])

  have adjacent_rises {n L s h : ℕ} {J : Finset ℕ}
      (hf : sourceFrame n s J) (hs : meshOK n L s) (hh : h ≤ n) :
      U h ≤ D h + 3*meshSize L s := by
    let v := meshSize L s
    let A := consecutiveU h
    let Q := A.filter (fun i => i < n ∧ i+1 < n ∧ i ∉ J ∧ i+1 ∉ J ∧ v+s < rise i)
    have h0 := hf.1
    obtain ⟨_,h1,h2,_⟩ := mesh_info hs
    have h3 := hs.2.1
    have h4 := hs.2.2.2
    have hv : 0<v := by unfold v; omega
    have hc : Q.card ≤ 6*L+1 := by
      have hor (i : ℕ) (hi : i ∈ Q) (j : ℕ) (hj : j ∈ Q) (hij : i<j) :
          x i+v ≤ x j := by
        obtain ⟨hai,_,hi',_,hji,hr⟩ := mem_filter.mp hi
        obtain ⟨haj,hj',_,hjj,_⟩ := mem_filter.mp hj
        obtain ⟨_,_,hi''⟩ := mem_filter.mp hai
        obtain ⟨_,hj'',_⟩ := mem_filter.mp haj
        have hu : x (i+1) ≤ x j+s := by
          rcases Nat.eq_or_lt_of_le hij with he | he
          · rw [show i+1=j from he]; omega
          exact (hf.2 _ hi' hji).2.2 _ hj' he hjj hi'' hj''
        unfold rise at hr
        omega
      have hfun (i : ℕ) (hi : i ∈ Q) (j : ℕ) (hj : j ∈ Q) (hij : i<j) :
          x i/v < x j/v := by
        have h5 := hor i hi j hj hij
        have h6 := Nat.div_mul_le_self (x i) v
        refine (Nat.le_div_iff_mul_le hv).mpr ?_
        rw [Nat.succ_mul]
        omega
      have hq : Q.card ≤ (range (6*L+1)).card := by
        refine card_le_card_of_injOn (fun i => x i/v) ?_ ?_
        · intro i hi
          obtain ⟨_,hi',_,hji,_⟩ := mem_filter.mp hi
          have h5 := (hf.2 _ hi' hji).1
          change x i/v ∈ range _
          rw [mem_range,Nat.div_lt_iff_lt_mul hv,add_mul,one_mul]
          change n ≤ 2*L*v at h4
          rw [mul_assoc] at h4 ⊢
          omega
        intro i hi j hj he
        exact le_antisymm (not_lt.mp (fun h => (hfun j hj i hi h).ne he.symm))
          (not_lt.mp (fun h => (hfun i hi j hj h).ne he))
      rwa [card_range] at hq
    let F := insert (n-1) (J ∪ J.image (fun i => i-1))
    have hF : F.card ≤ 2*s+1 := by
      have h5 := card_insert_le (n-1) (J ∪ J.image (fun i => i-1))
      have h6 := card_union_le J (J.image (fun i => i-1))
      have h7 := card_image_le (s := J) (f := fun i => i-1)
      unfold F
      omega
    have hsub : A ⊆ Q ∪ F ∪ risingBand h 0 (v+s) := by
      intro i hi
      obtain ⟨hh',ha,_⟩ := mem_filter.mp hi
      replace hh' := mem_range.mp hh'
      by_cases hb : rise i ≤ v+s
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_range.mpr hh',Nat.sub_pos_iff_lt.mpr ha,hb⟩)
      apply mem_union_left
      by_cases hfix : i ∈ F
      · exact mem_union_right _ hfix
      simp only [F,mem_insert,mem_union,mem_image,not_or,not_exists,not_and] at hfix
      exact mem_union_left _ (mem_filter.mpr ⟨hi,by omega,by omega,hfix.2.1,
        fun h => hfix.2.2 _ h (by omega),by omega⟩)
    have h5 := (card_le_card hsub).trans (card_union_le ..)
    have h6 := card_union_le Q F
    have h7 := rising_count h 0 (v+s)
    have h8 := sign_pairs h
    have h9 := ud h
    change (consecutiveU h).card ≤ _ at h5
    unfold v at *
    split at h8 <;> split at h8 <;> omega

  /- Find many unused magnitudes in a narrow band. -/
  have missing_band {n L s h : ℕ} {J : Finset ℕ}
      (hf : sourceFrame n s J) (hs : meshOK n L s) (hh : h ≤ n) :
      ∃ a b : ℕ,∃ T : Finset ℕ, 2*s+1 ≤ a ∧ a ≤ b ∧ b ≤ n ∧ b ≤ U h+2*meshSize L s ∧
        b-a ≤ 4*L*s ∧ s < T.card ∧ ∀ t ∈ T,a < t ∧ t ≤ b ∧ ∀ j < h,rise j ≠ t := by
    let v := meshSize L s
    let w := 4*L*s
    let m := 50*L*L
    have h0 := adjacent_rises hf hs hh
    obtain ⟨h1,h2,_,h3⟩ := mesh_info hs
    have h4 := hs.2.1
    have h5 := hs.1
    have h6 := ud h
    have hw : 0<w := by
      have : 0<L := by omega
      unfold w
      positivity
    have hmw : n ≤ m*w := by
      refine hs.2.2.2.trans ?_
      unfold meshSize m w
      exact le_of_eq (by ring)
    let R := (range h).filter asc
    let F := Ioc (2*s+1) (U h+v) \ R.image rise
    have hF : m*s < F.card := by
      have ht := card_sdiff_add_card_inter (Ioc (2*s+1) (U h+v)) (R.image rise)
      have hi : (Ioc (2*s+1) (U h+v) ∩ R.image rise).card ≤ U h :=
        (card_le_card (inter_subset_right ..)).trans card_image_le
      rw [Nat.card_Ioc] at ht
      have hms : v = 2*(m*s) := by unfold v meshSize m; ring
      change F.card + _ = _ at ht
      change 100*s ≤ v at h2
      omega
    let T := fun k => F.filter (fun t => (t-(2*s+2))/w=k)
    have ht : ∃ k ∈ range m,s < (T k).card := by
      by_contra! he
      have hsub : F ⊆ (range m).biUnion T := by
        intro t ht0
        obtain ⟨ht,_⟩ := mem_sdiff.mp ht0
        obtain ⟨ht,hu⟩ := mem_Ioc.mp ht
        refine mem_biUnion.mpr ⟨_,?_,mem_filter.mpr ⟨ht0,rfl⟩⟩
        · rw [mem_range,Nat.div_lt_iff_lt_mul hw]
          unfold v at hu
          omega
      have hc := ((card_le_card hsub).trans card_biUnion_le).trans (sum_le_sum he)
      rw [sum_const,smul_eq_mul,card_range] at hc
      exact hF.not_ge hc
    obtain ⟨k,_,hk⟩ := ht
    let a := 2*s+1+k*w
    have hT' (t : ℕ) (ht : t ∈ T k) : t ∈ F ∧ a < t ∧ t ≤ a+w := by
      obtain ⟨ht,he⟩ := mem_filter.mp ht
      have hl := (mem_Ioc.mp (mem_sdiff.mp ht).1).1
      have hl' := Nat.div_mul_le_self (t-(2*s+2)) w
      have hu' := Nat.lt_div_mul_add (a := t-(2*s+2)) hw
      rw [he] at hl' hu'
      unfold a
      exact ⟨ht,by omega,by omega⟩
    obtain ⟨t,ht⟩ := card_pos.mp (Nat.zero_lt_of_lt hk)
    obtain ⟨ht,ht',_⟩ := hT' t ht
    have hu := (mem_Ioc.mp (mem_sdiff.mp ht).1).2
    change w ≤ v at h3
    change 20*v ≤ n at h1
    change U h ≤ D h + 3*v at h0
    refine ⟨a,a+w,T k,by unfold a; omega,by omega,by omega,?_,?_,hk,?_⟩
    · change a+w ≤ U h + 2*v
      omega
    · change a+w-a ≤ w
      omega
    intro t ht
    obtain ⟨ht,lo,hi⟩ := hT' t ht
    refine ⟨lo,hi,?_⟩
    intro j hj hj'
    have hjr : asc j := Nat.sub_pos_iff_lt.mp (show 0<rise j by omega)
    exact (mem_sdiff.mp ht).2 (mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_range.mpr hj,hjr⟩,hj'⟩)

  /- Sum the crossing estimate over a grid of source labels. -/
  have high_rises {n s L h : ℕ} {J : Finset ℕ}
      (hf : sourceFrame n s J) (hs : meshOK n L s) (hh : h ≤ n) (hb : shiftBound n s) :
      ((range h).filter (fun i => U h+3*meshSize L s < rise i)).card ≤ 2*meshSize L s := by
    obtain ⟨a,b,T,ha,hab,hn,hb',hw,ht,hm⟩ := missing_band hf hs hh
    let v := meshSize L s
    let X := fun k => crossers h b ((k+1)*v) J
    have hx (k : ℕ) : (X k).card ≤ 4*L*s+8*s+1 :=
      (crossing_bound hf hb hh ha hab hn ht hm _).trans (by omega)
    have h1 := hf.1
    have h2 := hs.1
    have h3 := hs.2.1
    have h4 : n ≤ 2*L*v := hs.2.2.2
    have h5 : 100*s ≤ v := (mesh_info hs).2.1
    have hv : 0<v := by omega
    let A := (range h).filter (fun i => U h+3*v < rise i)
    have hsub : A ⊆ J ∪ (range (6*L+1)).biUnion X := by
      intro i hi
      by_cases hj : i ∈ J
      · exact mem_union_left _ hj
      obtain ⟨hi,hhi⟩ := mem_filter.mp hi
      have hu := (hf.2 i ((mem_range.mp hi).trans_le hh) hj).1
      let k := x i/v
      have hk : k ∈ range (6*L+1) := by
        unfold k
        rw [mem_range,Nat.div_lt_iff_lt_mul hv,add_mul,one_mul,mul_assoc]
        rw [mul_assoc] at h4
        omega
      have hn1 : k*v ≤ x i := Nat.div_mul_le_self _ _
      have hn2 : x i < k*v+v := Nat.lt_div_mul_add hv
      change b ≤ U h+2*v at hb'
      unfold rise at hhi
      refine mem_union_right _ (mem_biUnion.mpr ⟨k,hk,mem_filter.mpr ⟨hi,hj,
        by unfold rise; omega,?_,?_⟩⟩)
      · rw [add_mul,one_mul]; omega
      rw [add_mul,one_mul]; omega
    have hc := ((card_le_card hsub).trans (card_union_le ..)).trans
      (Nat.add_le_add h1 (card_biUnion_le.trans (sum_le_sum (fun k _ => hx k))))
    rw [sum_const,smul_eq_mul,card_range] at hc
    refine hc.trans ?_
    unfold meshSize
    have h6 : L*s ≤ L*L*s := Nat.mul_le_mul_right _ (by nlinarith)
    have h7 : s ≤ L*s := Nat.le_mul_of_pos_left _ (by omega)
    nlinarith only [h6,h7,h3,Nat.mul_le_mul_left L h3]

  /- Transfer the upper bound to drops between two rises. -/
  have high_drops {n s L h : ℕ} {J : Finset ℕ}
      (hf : sourceFrame n s J) (hs : meshOK n L s) (hh : h ≤ n) (hb : shiftBound n s) :
      largeD h (D h+7*meshSize L s) ≤ 3*meshSize L s := by
    let v := meshSize L s
    let A := (range h).filter (fun i => U h+3*v < rise i)
    let H := (range h).filter (fun i => D h+7*v < drop i)
    let F := insert (n-1) (fringeRows J ∪ J.image (fun i => i-1))
    have hA : A.card ≤ 2*v := high_rises hf hs hh hb
    have h0 := hf.1
    have h1 : 100*s ≤ v := (mesh_info hs).2.1
    have h2 := hs.2.1
    have h3 : U h ≤ D h + 3*v := adjacent_rises hf hs hh
    have hF : F.card ≤ 3*s+2 := by
      have h4 := fringeRows_card hf
      have h5 := card_insert_le (n-1) (fringeRows J ∪ J.image (fun i => i-1))
      have h6 := card_union_le (fringeRows J) (J.image (fun i => i-1))
      have h7 := card_image_le (s := J) (f := fun i => i-1)
      unfold F
      omega
    have hsub : H ⊆ F ∪ A.image (fun i => i+1) := by
      intro i hi
      obtain ⟨hi,hd⟩ := mem_filter.mp hi
      replace hi := mem_range.mp hi
      by_cases hfi : i ∈ F
      · exact mem_union_left _ hfi
      simp only [F,fringeRows,mem_insert,mem_union,mem_image,not_or,not_exists,not_and] at hfi
      obtain ⟨hn,⟨hzero,hj,hj'⟩,hj''⟩ := hfi
      have hne : ¬asc i := by unfold drop at hd; unfold asc; omega
      have hp : i-1 ∉ J := fun h => hj' _ h (by omega)
      have hq : i+1 ∉ J := fun h => hj'' _ h (by omega)
      have he : i-1+1=i := by omega
      have hpa := hf.2 (i-1) (by omega) hp
      have ha : asc (i-1) := hpa.2.1.resolve_right (by rwa [he])
      have ha' := (hf.2 i (by omega) hj).2.1.resolve_left hne
      have hx := hpa.2.2 (i+1) (by omega) (by omega) hq ha ha'
      refine mem_union_right _ (mem_image.mpr ⟨i-1,mem_filter.mpr
        ⟨mem_range.mpr (by omega),?_⟩,he⟩)
      unfold rise
      rw [he]
      unfold drop at hd
      omega
    have hc := ((card_le_card hsub).trans (card_union_le ..)).trans
      (Nat.add_le_add hF (card_image_le.trans hA))
    change H.card ≤ 3*v
    omega

  /- Bound the two kinds of exceptions at an index cutoff. -/
  let smallLate (n h v : ℕ) := (range n).filter (fun i =>
    h ≤ i ∧ ¬asc i ∧ drop i ≤ D h+7*v)

  have late_bound {n h v : ℕ} (hl : largeD h (D h+7*v) ≤ 3*v) :
      (smallLate n h v).card ≤ 10*v := by
    let A := (range h).filter (fun i => ¬asc i ∧ drop i ≤ D h+7*v)
    let B := smallLate n h v
    have h1 : D h ≤ A.card + largeD h (D h+7*v) := by
      unfold D largeD
      refine le_trans (card_le_card ?_) (card_union_le ..)
      intro i hi
      obtain ⟨hi,ha⟩ := mem_filter.mp hi
      rcases le_or_gt (drop i) (D h+7*v) with h|h
      · exact mem_union_left _ (mem_filter.mpr ⟨hi,ha,h⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨hi,h⟩)
    have h2 (i : ℕ) (hi : i ∈ A ∪ B) : ¬asc i ∧ drop i ≤ D h+7*v := by
      rcases mem_union.mp hi with h|h
      · exact (mem_filter.mp h).2
      exact (mem_filter.mp h).2.2
    have h3 : (A ∪ B).card ≤ (Icc 1 (D h+7*v)).card := by
      refine card_le_card_of_injOn drop ?_ (fun i hi j hj => drop_inj (h2 i hi).1 (h2 j hj).1)
      intro i hi
      obtain ⟨ha,he⟩ := h2 i hi
      have hne : x i ≠ x (i+1) := distinct (Nat.lt_succ_self _)
      unfold asc at ha
      exact mem_Icc.mpr ⟨by unfold drop; omega,he⟩
    have h4 : Disjoint A B := by
      refine disjoint_left.mpr (fun i hi hj => ?_)
      exact (mem_range.mp (mem_filter.mp hi).1).not_ge (mem_filter.mp hj).2.1
    rw [card_union_of_disjoint h4,Nat.card_Icc] at h3
    change B.card ≤ 10*v
    omega

  have early_bound {i h v w : ℕ} (hi : i < h+w)
      (hd : D h+7*v < drop i) (hl : largeD h (D h+7*v) ≤ 3*v) :
      largeD i (drop i) ≤ 3*v+w := by
    have hsub : (range i).filter (fun j => drop i < drop j) ⊆
        (range h).filter (fun j => D h+7*v < drop j) ∪ Ico h (h+w) := by
      intro j hj
      obtain ⟨hj,hd'⟩ := mem_filter.mp hj
      replace hj := mem_range.mp hj
      rcases lt_or_ge j h with he|he
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr he,hd.trans hd'⟩)
      exact mem_union_right _ (mem_Ico.mpr ⟨he,by omega⟩)
    exact ((card_le_card hsub).trans (card_union_le ..)).trans
      (Nat.add_le_add hl (by rw [Nat.card_Ico]; omega))

  /- Count inversions within the same interval and across cutoffs. -/
  let dropInversions (n : ℕ) := ∑ i ∈ range n, if asc i then 0 else largeD i (drop i)

  have inversion_grid {n K v w : ℕ} (hw : 0<w) (hn : n ≤ K*w)
      (hl : ∀ h ≤ n, largeD h (D h+7*v) ≤ 3*v) :
      dropInversions n ≤ (3*v+w+K*(10*v))*n := by
    let A := fun r => smallLate n (min n (r*w)) v
    let F := (range K).biUnion A
    have hF : F.card ≤ K*(10*v) := by
      refine card_biUnion_le.trans ?_
      have h1 := sum_le_sum (s := range K)
        (fun r _ => late_bound (n := n) (hl (min n (r*w)) (min_le_left ..)))
      rw [sum_const,smul_eq_mul,card_range] at h1
      exact h1
    have h1 (i : ℕ) (hi : i ∈ range n) :
        (if asc i then 0 else largeD i (drop i)) ≤ 3*v+w+(if i ∈ F then n else 0) := by
      replace hi := mem_range.mp hi
      by_cases ha : asc i
      · rw [if_pos ha]; omega
      rw [if_neg ha]
      by_cases he : i ∈ F
      · rw [if_pos he]
        have h2 : largeD i (drop i) ≤ i := (card_filter_le ..).trans (card_range _).le
        omega
      rw [if_neg he,add_zero]
      have h2 := Nat.div_mul_le_self i w
      have h3 : i/w ∈ range K := mem_range.mpr ((Nat.div_lt_iff_lt_mul hw).mpr (by omega))
      have h4 : D (i/w*w)+7*v < drop i := by
        by_contra! h
        apply he
        refine mem_biUnion.mpr ⟨i/w,h3,?_⟩
        unfold A
        rw [min_eq_right (by omega : i/w*w ≤ n)]
        exact mem_filter.mpr ⟨mem_range.mpr hi,h2,ha,h⟩
      exact early_bound (Nat.lt_div_mul_add hw) h4 (hl _ (by omega))
    refine (sum_le_sum h1).trans ?_
    rw [sum_add_distrib,sum_const,card_range,smul_eq_mul]
    have h2 : ∑ i ∈ range n,(if i ∈ F then n else 0) ≤ F.card*n := by
      rw [← sum_filter,sum_const,smul_eq_mul]
      exact Nat.mul_le_mul_right _ (card_le_card (fun i hi => (mem_filter.mp hi).2))
    rw [add_mul,mul_comm (3*v+w)]
    exact Nat.add_le_add_left (h2.trans (Nat.mul_le_mul_right _ hF)) _

  /- Choose the finite parameters and combine the exceptional sets. -/
  have drop_finite {C n s L : ℕ} {J : Finset ℕ}
      (hf : sourceFrame n s J) (hs : meshOK n L s) (hb : shiftBound n s)
      (hL : L = 100*(C+1)*(C+1)) (hn : 4*(C+1) ≤ n) :
      C*dropInversions n ≤ n*n := by
    let K := 4*(C+1)
    let w := n/(2*(C+1))
    let v := meshSize L s
    have hw : 0<w := Nat.div_pos (by omega) (by omega)
    have h1 : 2*(C+1)*w ≤ n := Nat.mul_div_le _ _
    have h2 : n ≤ K*w := by
      have h := Nat.lt_div_mul_add (a := n) (show 0 < 2*(C+1) by omega)
      change n < w*(2*(C+1))+_ at h
      unfold K
      nlinarith only [h,Nat.mul_le_mul_left (2*(C+1)) hw]
    have h3 : 2*C*(3+K*10) ≤ L := by
      unfold K
      rw [hL]
      nlinarith
    have h4 : L*v ≤ n := hs.2.2.1
    have h5 : C*(3*v+w+K*(10*v)) ≤ n := by
      nlinarith only [Nat.mul_le_mul_right v h3,h1,h4,Nat.zero_le w]
    have hh := inversion_grid hw h2 (fun h h' => high_drops hf hs h' hb)
    refine (Nat.mul_le_mul_left C hh).trans ?_
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ h5

  let risingOrder : Prop := ∀ C : ℕ,0<C → ∃ B,∀ n ≥ B,∃ J : Finset ℕ,C*J.card ≤ n ∧
    ∀ i < n,∀ j < n,i<j → i ∉ J → j ∉ J → asc i → asc j → x i ≤ x j+n/C

  let sparseDD : Prop := ∀ C : ℕ,0<C → ∃ B,∀ n ≥ B,C*(consecutiveD n).card ≤ n

  have frame_exists (h1 : risingOrder) (h2 : sparseDD) (Q : ℕ) (hQ : 0<Q) :
      ∃ B,∀ n ≥ B,∃ J : Finset ℕ,sourceFrame n (n/Q) J := by
    obtain ⟨B,hB⟩ := h1 (4*Q) (by omega)
    obtain ⟨D,hD⟩ := h2 (4*Q) (by omega)
    obtain ⟨A,hA⟩ := local_control (4*Q)
    refine ⟨A+B+D,fun n hn => ?_⟩
    obtain ⟨E,hE,he⟩ := hB n (by omega)
    obtain ⟨e,F,hf,hF,ht⟩ := hA n (by omega)
    have hd := hD n (by omega)
    let G := insert 0 (F.image (fun i => i+1))
    let J := E ∪ consecutiveD n ∪ G
    have hG : G.card ≤ e+1 :=
      (card_insert_le ..).trans (Nat.add_le_add_right (card_image_le.trans hF) _)
    have hJ : J.card ≤ E.card+(consecutiveD n).card+(e+1) :=
      (card_union_le ..).trans (Nat.add_le_add (card_union_le ..) hG)
    refine ⟨J,?_,?_⟩
    · rw [Nat.le_div_iff_mul_le hQ]
      nlinarith only [Nat.mul_le_mul_right Q hJ,hE,hf,hd,Nat.zero_le n]
    intro i hi hj
    simp only [J,G,mem_union,mem_insert,mem_image,not_or,not_exists,not_and] at hj
    obtain ⟨⟨hje,hjd⟩,hi',hjf⟩ := hj
    have hfi : i-1 ∉ F := fun h => hjf _ h (by omega)
    have hxi := (ht (i-1) (by omega) hfi).1
    rw [Nat.sub_add_cancel (by omega : 1 ≤ i)] at hxi
    change x i ≤ 2*(i-1)+2*e+2 at hxi
    have he1 : 4*(e+1) ≤ n := by nlinarith only [hf,Nat.mul_le_mul_right (e+1) hQ]
    refine ⟨by omega,?_,?_⟩
    · by_contra! hh
      exact hjd (mem_filter.mpr ⟨mem_range.mpr hi,hh.1,hh.2⟩)
    intro j hj hij hj' hai haj
    have hje' : j ∉ E := fun h => hj' (mem_union_left _ (mem_union_left _ h))
    exact (he i hi j hj hij hje hje' hai haj).trans
      (Nat.add_le_add_left (Nat.div_le_div_left (by omega : Q ≤ 4*Q) hQ) _)

  /- The coarse time grid is fixed before the arithmetic tolerance. -/
  have source_to_drop (h1 : risingOrder) (h2 : sparseDD) (C : ℕ) :
      ∃ B : ℕ,∀ n ≥ B,C*dropInversions n ≤ n*n := by
    let L := 100*(C+1)*(C+1)
    have hL : 20 ≤ L := by unfold L; nlinarith
    let Q := L*(100*L*L)
    have hQ : 0<Q := by unfold Q; positivity
    obtain ⟨A,hA⟩ := frame_exists h1 h2 Q hQ
    obtain ⟨B,hB⟩ := shift_control _ (show 0 < 2*Q from Nat.mul_pos (by decide) hQ)
    refine ⟨max (max A B) (max Q (4*(C+1))),fun n hn => ?_⟩
    obtain ⟨⟨ha,hb⟩,hq,hc⟩ := show (A ≤ n ∧ B ≤ n) ∧ Q ≤ n ∧ 4*(C+1) ≤ n by
      simpa only [max_le_iff] using hn
    let s := n/Q
    have h0 : 0<s := Nat.div_pos hq hQ
    have hu : n ≤ 2*Q*s := by
      have h := Nat.lt_div_mul_add (a := n) hQ
      change n < s*Q+Q at h
      rw [mul_comm s Q] at h
      rw [mul_assoc,two_mul]
      exact h.le.trans (Nat.add_le_add le_rfl (Nat.le_mul_of_pos_right Q h0))
    have hs : meshOK n L s := by
      have hx : Q*s = L*meshSize L s := by unfold Q meshSize; ring
      have hy : 2*Q*s = 2*L*meshSize L s := by unfold Q meshSize; ring
      refine ⟨hL,h0,?_,?_⟩
      · rw [← hx]; exact Nat.mul_div_le _ _
      rwa [← hy]
    obtain ⟨J,hJ⟩ := hA n ha
    exact drop_finite hJ hs (hB n hb s hu) rfl hc

  unfold H1 at hsource
  unfold H2 at hsign
  simp only [x_eq] at hsource hsign
  unfold OMA.R_oeis_a354727_c2_R2_H1_R1.H2
  simp only [x_eq]
  exact source_to_drop hsource hsign

end OMA.R_oeis_a354727_c2_R2_H1_R1_H2_R1
