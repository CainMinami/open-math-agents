import OMAReductions.R_mo_249345_c2_R1

-- Reduction mo-249345-c2.R1.H3.R1 of step mo-249345-c2.R1.H3
-- Credit: @nikcron
-- Source: https://www.alphaxiv.org/pdf/2612.makespan-quadratic-load-minimizers
-- The gap argument and the light-row count adapt Sections 2, 3 and 7.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c607b47c80cd30f2289e4ccc4794e5c2693721ab/proofs/mo-249345-c2.R1.H4.lean
-- The common exchange, rounding and tail lemmas come from our previous step.

/- Three jobs on a row of load 7k. All columns have load strictly below 6k.

Write a ≤ b ≤ c for the sizes of the three jobs. We eliminate
  * a ≤ 2k with b ≤ a+k and c ≤ b+k,
  * a ≤ 2k with b ≤ a+k, c > b+k, 2a ≥ 3k and 4b ≥ 7k,
  * a > 2k and 3c ≥ 8k unless a row has a single retained job
    of size in [29k/6,5k). A retained job has size greater than k.

For this, charge a column-bounded score to each job. The marked
row exceeds the column budget, forcing a deficient row. Gap
inequalities and the scores force that row to retain at least
6k. An independently chosen row retains less than 6k. Repack
these two rows and the peak together, restoring omitted jobs
either directly or on machines whose current load is below 6k.
The last step is linear arithmetic on actual job sizes. Rounding
enters only in the scores with their finite column checks.

The four remaining cases H1 through H4 at the end keep all
the minimality assumptions of the parent step. -/

open Finset
namespace PeakRows

lemma crossing_gain (H U t x z : ℤ)
    (hx : 0 < x) (hxz : x ≤ z) (hz : t + z < H) (hu : t ≤ U + x - z) :
    (H-x)^2 + (U+x-z)^2 + (t+z)^2 < H^2 + U^2 + t^2 := by
  have a : 0 < x * (H-(t+z)) := mul_pos hx (sub_pos.mpr hz)
  have b : 0 ≤ (z-x) * (U+x-z-t) :=
    mul_nonneg (sub_nonneg.mpr hxz) (sub_nonneg.mpr hu)
  linarith only [a,b]

lemma price_contradiction {ι : Type} [Fintype ι] (A : ι → ι → ℕ)
    (p : ℕ → ℕ) (v : ℕ) (b : ι)
    (hc : ∀ j, (∑ i, p (A i j)) ≤ v)
    (hr : ∀ i, v ≤ ∑ j, p (A i j)) (hb : v < ∑ j, p (A b j)) : False := by
  have h := sum_lt_sum (s:=univ) (fun i _ => hr i) ⟨b,mem_univ _,hb⟩
  rw [sum_comm] at h
  exact not_lt_of_ge (sum_le_sum (fun j _ => hc j)) h

/-- Exchange a packet P from b for a packet Q from u and send a
disjoint packet Z from u to the third machine w. -/
lemma reroute {ι : Type} [Fintype ι] [DecidableEq ι] (A : ι → ι → ℕ)
    (ho : ∀ f : ι → ι → ι, (∑ i, (∑ j, A i j)^2) ≤
      ∑ y, (∑ i, ∑ j, if f i j = y then A i j else 0)^2)
    {b u w : ι} (hbu : b ≠ u) (hbw : b ≠ w) (huw : u ≠ w)
    (P Q Z : Finset ι) (hd : Disjoint Q Z) :
    let R i := ∑ t, A i t
    let p := ∑ t ∈ P, A b t
    let q := ∑ t ∈ Q, A u t
    let z := ∑ t ∈ Z, A u t
    R b ^ 2 + R u ^ 2 + R w ^ 2 ≤
      (R b - p + q)^2 + (R u - (q + z) + p)^2 + (R w + z)^2 := by
  intro R p q z
  let f (i j : ι) := if i = b then (if j ∈ P then u else b) else
    if i = u then (if j ∈ Q then b else if j ∈ Z then w else u) else i
  let G (i y) := ∑ j, if f i j = y then A i j else 0
  let V (y) := ∑ i, G i y
  have E (y : ι) : V y = G b y + G u y + if y ≠ b ∧ y ≠ u then R y else 0 := by
    unfold V
    rw [← add_sum_erase _ _ (mem_univ b),
      ← add_sum_erase _ _ (mem_erase.mpr ⟨hbu.symm,mem_univ _⟩), ← add_assoc]
    congr 1
    calc
      _ = ∑ i ∈ (univ.erase b).erase u, if i = y then R i else 0 := by
        refine sum_congr rfl fun i hi => ?_
        obtain ⟨iu,ib⟩ := mem_erase.mp hi
        simp [G,f,iu,(mem_erase.mp ib).1,R,sum_ite_irrel]
      _ = _ := by simp [and_comm]
  have p' : p = ∑ j, if j ∈ P then A b j else 0 := by
    rw [← sum_filter]; simp [p]
  have q' : q = ∑ j, if j ∈ Q then A u j else 0 := by
    rw [← sum_filter]; simp [q]
  have z' : z = ∑ j, if j ∈ Z then A u j else 0 := by
    rw [← sum_filter]; simp [z]
  have gbb : G b b + p = R b := by
    unfold G R
    rw [p',← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    by_cases h : j ∈ P <;> simp [f,h,hbu.symm]
  have gbu : G b u = p := by
    unfold G
    rw [p']
    refine sum_congr rfl fun j _ => ?_
    by_cases h : j ∈ P <;> simp [f,h,hbu]
  have gub : G u b = q := by
    unfold G
    rw [q']
    refine sum_congr rfl fun j _ => ?_
    by_cases h : j ∈ Q <;> by_cases ht : j ∈ Z <;> simp [f,h,ht,hbu.symm,hbw.symm]
  have guu : G u u + (q + z) = R u := by
    unfold G R
    rw [q',z',← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    by_cases h : j ∈ Q
    · have hnot := disjoint_left.mp hd h
      simp [f,h,hnot,hbu.symm,hbu]
    · by_cases ht : j ∈ Z <;> simp [f,h,ht,hbu.symm,huw.symm]
  have gbw : G b w = 0 := by
    exact sum_eq_zero fun j _ => by by_cases h : j ∈ P <;> simp [f,h,hbw,huw]
  have guw : G u w = z := by
    unfold G
    rw [z']
    refine sum_congr rfl fun j _ => ?_
    by_cases h : j ∈ Q
    · have hnot := disjoint_left.mp hd h
      simp [f,h,hnot,hbu.symm,hbw]
    · by_cases ht : j ∈ Z <;> simp [f,h,ht,hbu.symm,huw]
  have vb : V b = R b - p + q := by rw [E,gub]; simp; omega
  have vu : V u = R u - (q + z) + p := by rw [E,gbu]; simp; omega
  have vw : V w = R w + z := by simp [E,hbw.symm,huw.symm,gbw,guw,add_comm]
  have other : (∑ i ∈ ((univ.erase b).erase u).erase w, (V i)^2) =
      ∑ i ∈ ((univ.erase b).erase u).erase w, (R i)^2 := by
    refine sum_congr rfl fun i hi => ?_
    obtain ⟨iw,iu,ib,_⟩ := (show i ≠ w ∧ i ≠ u ∧ i ≠ b ∧ i ∈ univ by
      simpa only [mem_erase] using hi)
    have h1 : G b i = 0 := sum_eq_zero fun j _ => by
      by_cases h : j ∈ P <;> simp [f,h,iu.symm,ib.symm]
    have h2 : G u i = 0 := sum_eq_zero fun j _ => by
      by_cases h : j ∈ Q <;> by_cases ht : j ∈ Z <;>
        simp [f,h,ht,iu.symm,ib.symm,iw.symm,hbu.symm]
    simp [E,ib,iu,h1,h2]
  have opt : (∑ i, (R i)^2) ≤ ∑ y, (V y)^2 := ho f
  have um : u ∈ univ.erase b := mem_erase.mpr ⟨hbu.symm,mem_univ _⟩
  have wm : w ∈ (univ.erase b).erase u :=
    mem_erase.mpr ⟨huw.symm,mem_erase.mpr ⟨hbw.symm,mem_univ _⟩⟩
  rw [← add_sum_erase _ _ (mem_univ b), ← add_sum_erase _ _ um, ← add_sum_erase _ _ wm,
    ← add_sum_erase _ (fun i => (V i)^2) (mem_univ b),
    ← add_sum_erase _ (fun i => (V i)^2) um,
    ← add_sum_erase _ (fun i => (V i)^2) wm, other,vb,vu,vw] at opt
  omega

lemma no_pair_gain {H U t p q : ℕ} (hp : p ≤ H) (hq : q ≤ U) (hlt : q < p)
    (ho : H^2 + U^2 + t^2 ≤ (H-p+q)^2 + (U-(q+0)+p)^2 + (t+0)^2) :
    H + q ≤ U + p := by
  simp only [add_zero] at ho
  by_contra! h
  zify [hp,hq] at h ho hlt
  nlinarith only [ho,mul_pos (sub_pos.mpr hlt) (sub_pos.mpr h)]

lemma third_gain {H U t p q z : ℕ} (hp : p ≤ H) (hq : q+z ≤ U)
    (hlt : q < p) (hstop : H + q ≤ U + p) (hz : t+z < H) (hcross : p ≤ q+z)
    (ho : H^2 + U^2 + t^2 ≤ (H-p+q)^2 + (U-(q+z)+p)^2 + (t+z)^2) : False := by
  zify [hp,hq] at hlt hstop hz hcross ho
  have g := crossing_gain H U t ((p:ℤ)-q) z (by omega) (by omega) hz (by omega)
  linarith only [g,ho]

/-- The gap argument works for any two rows when all omitted
jobs fit strictly inside the difference from a third row. -/
lemma core_gap_above {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ} (A : ι → ι → ℕ)
    (ho : ∀ f : ι → ι → ι, (∑ i, (∑ j, A i j)^2) ≤
      ∑ y, (∑ i, ∑ j, if f i j = y then A i j else 0)^2)
    {b u w v : ι} (hbu : b ≠ u) (hbv : b ≠ v) (huv : u ≠ v)
    (hg : (∑ j, A w j) + k < ∑ j, A b j)
    (P X : Finset ι) (hX : X ⊆ univ.filter (fun j => k < A u j))
    (hsmall : (∑ t ∈ X, A u t) < ∑ t ∈ P, A b t) :
    (∑ t, A b t) + (∑ t ∈ X, A u t) ≤
      (∑ t ∈ univ.filter (fun j => k < A u j), A u t) + ∑ t ∈ P, A b t := by
  classical
  let R (i) := ∑ t, A i t
  change R w + k < R b at hg
  let p := ∑ t ∈ P, A b t
  let C := univ.filter (fun j => k < A u j)
  let F := (univ : Finset (Finset ι)).filter
    (fun Y => X ⊆ Y ∧ (∑ t ∈ Y, A u t) < p)
  have ex : X ∈ F := mem_filter.mpr ⟨mem_univ _,Subset.rfl,hsmall⟩
  obtain ⟨Q,hQ,best⟩ := exists_max_image F Finset.card ⟨X,ex⟩
  obtain ⟨hx,hq⟩ := (mem_filter.mp hQ).2
  let q := ∑ t ∈ Q, A u t
  change q < p at hq
  have le (i : ι) (Z : Finset ι) : (∑ j ∈ Z, A i j) ≤ R i :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _
  have stop : R b + q ≤ R u + p := by
    have h := reroute A ho hbu hbv huv P Q ∅ (disjoint_empty_right _)
    simp only [sum_empty] at h
    exact no_pair_gain (le b P) (le u Q) hq h
  by_cases cover : univ \ C ⊆ Q
  · have dis : Disjoint X (univ \ C) := disjoint_left.mpr fun t ht h =>
      (mem_sdiff.mp h).2 (hX ht)
    have below : (∑ t ∈ X, A u t) + (∑ t ∈ univ \ C, A u t) ≤ q := by
      rw [← sum_union dis]
      exact sum_le_sum_of_subset_of_nonneg (union_subset hx cover) fun _ _ _ => Nat.zero_le _
    have eq : (∑ t ∈ univ \ C, A u t) + (∑ t ∈ C, A u t) = R u :=
      sum_sdiff (subset_univ _)
    change R b + _ ≤ (∑ t ∈ C, A u t) + p
    omega
  · obtain ⟨a,ha,haq⟩ := not_subset.mp cover
    have small : A u a ≤ k := by
      have := (mem_sdiff.mp ha).2
      simpa [C] using this
    have full : p ≤ q + A u a := by
      by_contra! h
      have mem : insert a Q ∈ F := by
        refine mem_filter.mpr ⟨mem_univ _,hx.trans (subset_insert _ _),?_⟩
        rw [sum_insert haq,add_comm]
        exact h
      have plus := best _ mem
      rw [card_insert_of_notMem haq] at plus
      omega
    have hbw : b ≠ w := by intro e; subst w; omega
    have huw : u ≠ w := by
      intro e
      rw [← e] at hg
      omega
    have dis : Disjoint Q {a} := disjoint_singleton_right.mpr haq
    have add : q + A u a ≤ R u := by
      have := le u (insert a Q)
      rw [sum_insert haq,add_comm] at this
      exact this
    have h := reroute A ho hbu hbw huw P Q {a} dis
    simp only [sum_singleton] at h
    exact False.elim (third_gain (t:=R w) (le b P) add hq stop
      (by omega) full h)

/-- Retain just the jobs larger than k. If two complementary marked
packets strictly dominate a split of this core, transfer jobs until one
further job crosses the marked load. A minimum machine can absorb that job.
This is the core argument of Section 2 in the 29/24 makespan paper. -/
lemma core_gap {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ} (A : ι → ι → ℕ)
    (ho : ∀ f : ι → ι → ι, (∑ i, (∑ j, A i j)^2) ≤
      ∑ y, (∑ i, ∑ j, if f i j = y then A i j else 0)^2)
    {b u w v : ι} (hbu : b ≠ u) (hbv : b ≠ v) (huv : u ≠ v)
    (hb : (∑ j, A b j) = 7*k) (hw : (∑ j, A w j) < 6*k)
    (P X : Finset ι) (hX : X ⊆ univ.filter (fun j => k < A u j))
    (hsmall : (∑ t ∈ X, A u t) < ∑ t ∈ P, A b t) :
    (∑ t, A b t) + (∑ t ∈ X, A u t) ≤
      (∑ t ∈ univ.filter (fun j => k < A u j), A u t) + ∑ t ∈ P, A b t := by
  exact core_gap_above A ho hbu hbv huv (k:=k) (w:=w) (by omega) P X hX hsmall

/-- Order a finite row by load while keeping each index available
for exchange, including when some of its jobs have equal size. -/
lemma slots {ι : Type} (S : Finset ι) (x : ι → ℕ) {n : ℕ} (h : S.card = n) :
    ∃ a : Fin n ↪ ι, univ.map a = S ∧ Monotone (x ∘ a) := by
  classical
  let e : Fin n ≃ ↥S := (Fintype.equivFinOfCardEq (by simpa using h :
    Fintype.card ↥S = n)).symm
  let f (i) := x (e i).val
  let q := (Tuple.sort f).trans e
  let a := q.toEmbedding.trans (Function.Embedding.subtype (· ∈ S))
  refine ⟨a,?_,Tuple.monotone_sort f⟩
  ext i
  constructor
  · intro hi
    obtain ⟨j,_,rfl⟩ := mem_map.mp hi
    exact (q j).property
  · intro hi
    obtain ⟨j,hj⟩ := q.surjective ⟨i,hi⟩
    exact mem_map.mpr ⟨j,mem_univ _,congrArg Subtype.val hj⟩

lemma third_index {ι : Type} [DecidableEq ι] {P : Finset ι}
    (size : 3 ≤ P.card) (b u : ι) : ∃ c : ι, b ≠ c ∧ u ≠ c := by
  obtain ⟨c,_,out⟩ := exists_mem_notMem_of_card_lt_card
    (show ({b,u} : Finset ι).card < P.card by
      have := card_le_two (a:=b) (b:=u)
      omega)
  simp only [mem_insert,mem_singleton,not_or] at out
  exact ⟨c,Ne.symm out.1,Ne.symm out.2⟩

/-- Large jobs take a full column in the accounting. No other job
above the complementary threshold fits with them. This is the clean
row count of Section 7 of the 29/24 paper, for a general threshold. -/
lemma light_three {ι : Type} [Fintype ι] [DecidableEq ι] (A : ι → ι → ℕ)
    (b : ι) {k h e : ℕ} (hk : 0 < k)
    (hc : ∀ j, (∑ i, A i j) < 6*k)
    (he : h+e = 6*k) (hl : 5*k ≤ h)
    (hb : (∑ j, A b j) = 7*k)
    (hp : ∀ j, 0 < A b j → k < A b j ∧ A b j < h) :
    ∃ i, (∀ j, A i j < h) ∧ (∑ j ∈ univ.filter (fun j => e < A i j), A i j) < 6*k := by
  let v (x : ℕ) := if x ≤ e then 0 else if h ≤ x then 6*k else x
  have peak : 6*k < ∑ j, v (A b j) := by
    have eq (j) : v (A b j) = A b j := by
      unfold v
      by_cases pos : 0 < A b j
      · obtain ⟨le,lt⟩ := hp j pos
        rw [if_neg (by omega),if_neg (by omega)]
      · rw [if_pos (by omega)]; omega
    simp_rw [eq]
    omega
  by_contra! deny
  apply price_contradiction A v (6*k) b _ _ peak
  · intro j
    by_cases large : ∃ i, h ≤ A i j
    · obtain ⟨i,hi⟩ := large
      have alone : ∑ u, v (A u j) = v (A i j) := by
        refine sum_eq_single_of_mem i (mem_univ _) ?_
        intro u _ hu
        have le : (∑ r ∈ ({u,i} : Finset ι), A r j) ≤ ∑ r, A r j :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _
        rw [sum_pair hu] at le
        have := hc j
        exact if_pos (by omega)
      rw [alone]
      unfold v
      split_ifs <;> omega
    · push Not at large
      exact le_trans (sum_le_sum (s:=univ) (fun i _ =>
        show v (A i j) ≤ A i j by unfold v; have := large i; split_ifs <;> omega)) (hc j).le
  · intro i
    by_cases large : ∃ j, h ≤ A i j
    · obtain ⟨j,hj⟩ := large
      have eq : v (A i j) = 6*k := by
        unfold v
        rw [if_neg (by omega),if_pos hj]
      exact le_trans eq.ge (single_le_sum (f:=fun a => v (A i a))
        (fun _ _ => Nat.zero_le _) (mem_univ j))
    · push Not at large
      refine le_trans (deny i large) ?_
      rw [sum_filter]
      refine sum_le_sum fun j _ => ?_
      have := large j
      unfold v
      split_ifs <;> omega

lemma clean_three {ι : Type} [Fintype ι] [DecidableEq ι] (A : ι → ι → ℕ)
    (b : ι) {k a : ℕ} (hk : 0 < k)
    (hc : ∀ j, (∑ i, A i j) < 6*k)
    (hb : (∑ j, A b j) = 7*k)
    (hp : ∀ j, 0 < A b j → k < A b j)
    (size : 3 ≤ (univ.filter fun j => 0 < A b j).card)
    (cut : a ≤ 2*k) (pos : k < a) (min : ∀ j, 0 < A b j → a ≤ A b j)
    (mass : ∀ i, b ≠ i → 7*k ≤ a + ∑ j ∈ univ.filter (fun j => k < A i j), A i j) :
    ∃ u, b ≠ u ∧
      2 ≤ (univ.filter fun j => k < A u j).card ∧
      (∑ j ∈ univ.filter (fun j => k < A u j), A u j) < 6*k ∧
      univ.filter (fun j => a-k < A u j) = univ.filter (fun j => k < A u j) := by
  let P := univ.filter fun j => 0 < A b j
  have card : 3 ≤ P.card := size
  have all : ∑ j ∈ P, A b j = 7*k := by
    rw [← hb]
    exact sum_subset (subset_univ _) fun j _ hj =>
      Nat.eq_zero_of_not_pos fun h => hj (mem_filter.mpr ⟨mem_univ _,h⟩)
  have bound (j) (hj : 0 < A b j) : k < A b j ∧ A b j < 7*k-a := by
    have hit : j ∈ P := mem_filter.mpr ⟨mem_univ _,hj⟩
    have le := sum_le_sum (s:=P.erase j)
      (fun t ht => min t (mem_filter.mp (mem_erase.mp ht).2).2)
    rw [sum_const,smul_eq_mul,card_erase_of_mem hit] at le
    have := sum_erase_add P (A b) hit
    have := Nat.mul_le_mul_right a (show 2 ≤ P.card-1 by omega)
    exact ⟨hp j hj,by omega⟩
  obtain ⟨u,small,light⟩ := light_three A b (h:=7*k-a) (e:=a-k) hk hc
    (by omega) (by omega) hb bound
  let U := univ.filter (fun j => k < A u j)
  let V := univ.filter (fun j => a-k < A u j)
  have ne : b ≠ u := by
    intro e
    subst u
    have sub : P ⊆ univ.filter (fun j => a-k < A b j) := by
      intro j hj
      have := hp j (mem_filter.mp hj).2
      exact mem_filter.mpr ⟨mem_univ _,by omega⟩
    have := sum_le_sum_of_subset_of_nonneg (f:=A b) sub (fun _ _ _ => Nat.zero_le _)
    omega
  have sub : U ⊆ V := by
    intro j hj
    have := (mem_filter.mp hj).2
    exact mem_filter.mpr ⟨mem_univ _,by omega⟩
  have low : 7*k ≤ a + ∑ j ∈ U, A u j := mass u ne
  have eq : V = U := by
    refine Subset.antisymm ?_ sub
    intro t ht
    by_contra out
    have h : (∑ j ∈ insert t U, A u j) ≤ ∑ j ∈ V, A u j :=
      sum_le_sum_of_subset_of_nonneg (insert_subset ht sub) fun _ _ _ => Nat.zero_le _
    rw [sum_insert out] at h
    have := (mem_filter.mp ht).2
    change (∑ j ∈ V, A u j) < 6*k at light
    omega
  have two : 2 ≤ U.card := by
    by_contra! h
    rcases U.eq_empty_or_nonempty with z|⟨j,hj⟩
    · rw [z,sum_empty] at low; omega
    · have e := eq_of_subset_of_card_le (singleton_subset_iff.mpr hj)
        (show U.card ≤ ({j} : Finset ι).card by rw [card_singleton]; omega)
      rw [← e,sum_singleton] at low
      have := small j
      omega
  exact ⟨u,ne,two,by change (∑ j ∈ U, A u j) < 6*k; rw [← eq]; exact light,eq⟩

/-- Two bounds on the sum of squares in a tail. For the second,
mass above e earns only the square of that excess. -/
lemma tail_squares {ι : Type} (S : Finset ι) (x : ι → ℕ) {e : ℕ}
    (cap : ∀ i ∈ S, x i ≤ e) :
    (∑ i ∈ S, (x i)^2) ≤ (∑ i ∈ S, x i)^2 ∧
    (e ≤ (∑ i ∈ S, x i) →
      (∑ i ∈ S, (x i)^2) ≤ e^2 + ((∑ i ∈ S, x i)-e)^2) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S out ih =>
    obtain ⟨le,upper⟩ := ih (fun j hj => cap j (mem_insert_of_mem hj))
    have xi := cap i (mem_insert_self _ _)
    rw [sum_insert out,sum_insert out]
    constructor
    · nlinarith only [le, Nat.zero_le (x i * ∑ j ∈ S, x j)]
    · intro big
      rcases le_or_gt e (∑ j ∈ S, x j) with l|l
      · have u := upper l
        rw [Nat.add_sub_assoc l]
        nlinarith only [u, Nat.zero_le (x i * ((∑ j ∈ S, x j)-e))]
      · zify [big] at le l xi ⊢
        nlinarith only [le,mul_nonneg (sub_nonneg.mpr xi) (sub_nonneg.mpr l.le)]

/-- Restoring each omitted job on a row of load at most C costs
at most this much. Here C is strictly below the comparison capacity,
so the final estimate is strict even for an empty tail. -/
lemma tail_price {ι : Type} (S : Finset ι) (x : ι → ℕ) {e C W B : ℕ}
    (cap : ∀ i ∈ S, x i ≤ e) (light : W < B) (room : B ≤ W+e) (strict : C < B) :
    W^2 + (∑ i ∈ S, (2*C*x i + (x i)^2)) <
      (W+(∑ i ∈ S, x i))^2 + 2*e*(B-W) := by
  obtain ⟨le,upper⟩ := tail_squares S x cap
  rw [sum_add_distrib,← mul_sum]
  by_cases zero : (∑ i ∈ S, x i) = 0
  · rw [zero] at le ⊢
    have := Nat.mul_pos (show 0 < 2*e by omega) (show 0 < B-W by omega)
    simp only [mul_zero,zero_add,add_zero]
    omega
  have pos : 0 < ∑ i ∈ S, x i := Nat.pos_of_ne_zero zero
  rcases le_or_gt e (∑ i ∈ S, x i) with h|h
  · have u := upper h
    zify [light.le,h] at u light room pos strict ⊢
    zify at h
    nlinarith only [u,mul_pos (sub_pos.mpr strict) pos,
      mul_nonneg (sub_nonneg.mpr room) (sub_nonneg.mpr h)]
  · zify [light.le] at le h light pos strict ⊢
    nlinarith only [le,mul_pos (sub_pos.mpr strict) pos,
      mul_pos (sub_pos.mpr light) (sub_pos.mpr h)]

/-- Reinsert the omitted jobs one at a time on machines below
capacity. The current average always guarantees such a machine.
This implements the tail bound on the original machine set. -/
lemma restore_tail {ι : Type} [Fintype ι] [DecidableEq ι] (A : ι → ι → ℕ)
    (u : ι) {C : ℕ} (hc : ∀ j, (∑ i, A i j) ≤ C)
    (ho : ∀ f : ι → ι → ι, (∑ i, (∑ j, A i j)^2) ≤
      ∑ y, (∑ i, ∑ j, if f i j = y then A i j else 0)^2)
    (Q : Finset ι) (f : ι → ι → ι) :
    (∑ i, (∑ j, A i j)^2) ≤
      (∑ y, (∑ i, ∑ j, if i = u ∧ j ∈ Q then 0 else if f i j = y then A i j else 0)^2) +
      (∑ j ∈ Q, (2*C*A u j + (A u j)^2)) := by
  let V (T : Finset ι) (g : ι → ι → ι) (y : ι) :=
    ∑ i, ∑ j, if i = u ∧ j ∈ T then 0 else if g i j = y then A i j else 0
  have free (T : Finset ι) (g : ι → ι → ι) : ∃ w, V T g w ≤ C := by
    have le (i j : ι) :
        (∑ y, if i = u ∧ j ∈ T then 0 else if g i j = y then A i j else 0) ≤ A i j := by
      by_cases h : i = u ∧ j ∈ T <;> simp [h]
    have cap : (∑ y, V T g y) ≤ ∑ j : ι, C := by
      unfold V
      rw [sum_comm]
      calc
        _ ≤ ∑ i, ∑ j, A i j := by
          refine sum_le_sum fun i _ => ?_
          rw [sum_comm]
          exact sum_le_sum fun j _ => le i j
        _ ≤ _ := by rw [sum_comm]; exact sum_le_sum fun j _ => hc j
    by_contra! h
    exact (not_lt.mpr cap) (sum_lt_sum (fun i _ => (h i).le) ⟨u,mem_univ _,h u⟩)
  induction Q using Finset.induction_on generalizing f with
  | empty => simpa using ho f
  | @insert a Q ha ih =>
    obtain ⟨w,hw⟩ := free (insert a Q) f
    let g (i j : ι) := if i = u ∧ j = a then w else f i j
    have eq (y : ι) : V Q g y = V (insert a Q) f y + if w = y then A u a else 0 := by
      have term :
          (if w = y then A u a else 0) =
            ∑ i : ι, ∑ j : ι, if i = u then (if j = a then (if w = y then A u a else 0)
              else 0) else 0 := by simp [sum_ite_irrel]
      unfold V
      rw [term,← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      by_cases e : i = u
      · subst i
        by_cases t : j = a
        · subst j; simp [g,ha]
        · simp [g,t]
      · simp [g,e]
    have gain : (∑ y, (V Q g y)^2) ≤ (∑ y, (V (insert a Q) f y)^2) +
        (2*C*A u a + (A u a)^2) := by
      have step (y) : (V Q g y)^2 ≤ (V (insert a Q) f y)^2 +
          if w = y then 2*C*A u a + (A u a)^2 else 0 := by
        rw [eq]
        by_cases e : w = y
        · subst y
          simp only [if_true]
          nlinarith only [Nat.mul_le_mul_right (A u a) hw]
        · simp [e]
      have h := sum_le_sum (s:=univ) (fun y _ => step y)
      rw [sum_add_distrib] at h
      simpa using h
    have h := ih g
    rw [sum_insert ha]
    unfold V at gain
    omega

/-- Reassign three rows to three labels. In the third row, route
only the jobs in Y. Charge for the rest by restoring them individually. -/
lemma three_rows {ι : Type} [Fintype ι] [DecidableEq ι] (A : ι → ι → ℕ)
    {b w u : ι} (bw : b ≠ w) (bu : b ≠ u) (wu : w ≠ u)
    {C : ℕ} (hc : ∀ j, (∑ i, A i j) ≤ C)
    (ho : ∀ f : ι → ι → ι, (∑ i, (∑ j, A i j)^2) ≤
      ∑ y, (∑ i, ∑ j, if f i j = y then A i j else 0)^2)
    (Y : Finset ι) (p x y : ι → Fin 3) :
    let M (z : Fin 3) := (∑ j, if p j = z then A b j else 0) +
      (∑ j, if x j = z then A w j else 0) + ∑ j ∈ Y, if y j = z then A u j else 0
    (∑ j, A b j)^2 + (∑ j, A w j)^2 + (∑ j, A u j)^2 ≤
      (∑ z, (M z)^2) + ∑ j ∈ univ \ Y, (2*C*A u j + (A u j)^2) := by
  intro M
  let d : Fin 3 ↪ ι :=
    ⟨![b,w,u],by
      intro i j
      fin_cases i <;> fin_cases j <;> simp [bw,bu,wu,bw.symm,bu.symm,wu.symm]⟩
  let B := univ.map d
  let Q := univ \ Y
  let f (i j : ι) := if i = b then d (p j) else if i = w then d (x j)
    else if i = u then d (y j) else i
  let F (i l : ι) := ∑ j, if i = u ∧ j ∈ Q then 0 else if f i j = l then A i j else 0
  let R (i) := ∑ j, A i j
  let N (l) := ∑ i, F i l
  have inside (z) : d z ∈ B := mem_map_of_mem d (mem_univ _)
  have out (i) (hi : i ∉ B) : i ≠ b ∧ i ≠ w ∧ i ≠ u := by
    have ib : b ∈ B := inside 0
    have iw : w ∈ B := inside 1
    have iu : u ∈ B := inside 2
    exact ⟨fun h => hi (h.symm ▸ ib),fun h => hi (h.symm ▸ iw),fun h => hi (h.symm ▸ iu)⟩
  have decomposition (l : ι) :
      N l = (if l ∈ B then 0 else R l) + (F b l + F w l + F u l) := by
    have rest : (∑ i ∈ univ \ B, F i l) = if l ∈ B then 0 else R l := by
      calc
        _ = ∑ i ∈ univ \ B, if i = l then R i else 0 := by
          refine sum_congr rfl fun i hi => ?_
          obtain ⟨ib,iw,iu⟩ := out i (mem_sdiff.mp hi).2
          simp [F,f,ib,iw,iu,R,sum_ite_irrel]
        _ = _ := by by_cases h : l ∈ B <;> simp [h]
    have active : (∑ i ∈ B, F i l) = F b l + F w l + F u l := by
      unfold B
      rw [sum_map,Fin.sum_univ_three]
      rfl
    unfold N
    rw [← sum_sdiff (subset_univ B),rest,active]
  have atBin (z : Fin 3) : N (d z) = M z := by
    rw [decomposition, if_pos (inside z), zero_add]
    have first : F b (d z) = ∑ j, if p j = z then A b j else 0 := by
      simp [F,f,bu,d.injective.eq_iff]
    have second : F w (d z) = ∑ j, if x j = z then A w j else 0 := by
      simp [F,f,bw.symm,wu,d.injective.eq_iff]
    have third : F u (d z) = ∑ j ∈ Y, if y j = z then A u j else 0 := by
      have yy : (∑ j ∈ Y, if y j = z then A u j else 0) =
          ∑ j, if j ∈ Y then (if y j = z then A u j else 0) else 0 := by
        conv_rhs => rw [← sum_filter]
        simp
      rw [yy]
      unfold F
      refine sum_congr rfl fun j _ => ?_
      by_cases hj : j ∈ Y <;> simp [f,Q,bu.symm,wu.symm,hj,d.injective.eq_iff]
    exact congrArg₂ (· + ·) (congrArg₂ (· + ·) first second) third
  have away (l : ι) (hl : l ∉ B) : N l = R l := by
    have h (z) : d z ≠ l := fun e => hl (e ▸ inside z)
    rw [decomposition,if_neg hl]
    simp [F,f,h,bw.symm,wu.symm,bu.symm,bu,wu]
  let extra := ∑ j ∈ Q, (2*C*A u j + (A u j)^2)
  have old : (∑ i, (R i)^2) ≤ (∑ l, (N l)^2) + extra := restore_tail A u hc ho Q f
  have rest : (∑ i ∈ univ \ B, (N i)^2) = ∑ i ∈ univ \ B, (R i)^2 := by
    exact sum_congr rfl fun i hi => by rw [away i (mem_sdiff.mp hi).2]
  have before : (∑ i ∈ B, (R i)^2) = (R b)^2 + (R w)^2 + (R u)^2 := by
    unfold B
    rw [sum_map,Fin.sum_univ_three]
    rfl
  have after : (∑ i ∈ B, (N i)^2) = ∑ z, (M z)^2 := by
    unfold B
    rw [sum_map]
    exact sum_congr rfl fun z _ => by rw [atBin]
  rw [← sum_sdiff (subset_univ B),← sum_sdiff (subset_univ B) (f:=fun i => (N i)^2),
      before,after,rest] at old
  change (R b)^2 + (R w)^2 + (R u)^2 ≤ (∑ z, (M z)^2) + extra
  omega

/-- An injective enumeration of the retained jobs lets any labelling
of the ordered tuple be used on the underlying row. -/
lemma label_slots {ι : Type} {n : ℕ} (a : Fin n ↪ ι)
    (w : ι → ℕ) (f : Fin n → Fin 3) :
    ∃ c : ι → Fin 3, ∀ z, (∑ j ∈ univ.map a, if c j = z then w j else 0) =
      ∑ i, if f i = z then w (a i) else 0 := by
  classical
  let c := Function.extend a f (fun _ => 0)
  refine ⟨c,fun z => ?_⟩
  rw [sum_map]
  refine sum_congr rfl fun i _ => ?_
  simp only [c,a.injective.extend_apply]

/-- After adding a packet of size t to a light core of mass W, first
replace as much of the tail as fits below B+e. Charge the remaining
jobs at the average-load ceiling C. -/
lemma recover_light {ι : Type} [DecidableEq ι] (S : Finset ι) (x : ι → ℕ)
    {B C W t e : ℕ} (strict : C < B) (light : W+t ≤ B)
    (move : 0 < t) (small : t ≤ e) (tail : ∀ i ∈ S, x i ≤ e) :
    ∃ T ⊆ S, (W+t+∑ i ∈ T, x i)^2 + (∑ i ∈ S \ T, (2*C*x i + (x i)^2)) + t^2 <
      (W+∑ i ∈ S, x i)^2 + 2*(B+e)*t := by
  let F := S.powerset.filter (fun T => W+t+(∑ i ∈ T, x i) < B+e)
  have ex : ∅ ∈ F := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp; omega⟩
  obtain ⟨T,ht,best⟩ := exists_max_image F Finset.card ⟨∅,ex⟩
  obtain ⟨a,pref⟩ := mem_filter.mp ht
  have sub := mem_powerset.mp a
  refine ⟨T,sub,?_⟩
  have gain : (W+t+∑ i ∈ T, x i)^2 + t^2 <
      (W+∑ i ∈ T, x i)^2 + 2*(B+e)*t := by
    nlinarith only [Nat.mul_lt_mul_of_pos_right pref move]
  by_cases eq : T = S
  · subst T
    simpa using gain
  have fill : B ≤ W+t+(∑ i ∈ T, x i) := by
    by_contra! h
    obtain ⟨i,hi,out⟩ := not_subset.mp (show ¬ S ⊆ T from fun r => eq (Subset.antisymm sub r))
    have cap := tail i hi
    have mem : insert i T ∈ F := by
      exact mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hi sub),by rw [sum_insert out]; omega⟩
    have := best _ mem
    rw [card_insert_of_notMem out] at this
    omega
  let V := ∑ i ∈ T, x i
  have lim : ∀ i ∈ S \ T, x i ≤ e := fun i hi => tail i (mem_sdiff.mp hi).1
  have total : W+(∑ i ∈ S, x i) = W+V+(∑ i ∈ S \ T, x i) := by
    have := sum_sdiff (f:=x) sub
    unfold V
    omega
  rw [total]
  change B ≤ W+t+V at fill
  change (W+t+V)^2 + t^2 < (W+V)^2 + 2*(B+e)*t at gain
  change (W+t+V)^2 + _ + t^2 < _
  rcases lt_or_ge (W+V) B with h|h
  · have cost := tail_price (S \ T) x lim h (by omega) strict
    have le := Nat.mul_le_mul_right (e-t) (show B-(W+V) ≤ t by omega)
    zify [small,h.le] at cost le ⊢
    linarith only [cost,le]
  · have bd := (tail_squares (S \ T) x lim).1
    rw [sum_add_distrib,← mul_sum]
    nlinarith only [gain,bd,Nat.mul_le_mul_right (∑ i ∈ S \ T, x i) (strict.le.trans h)]

/-- The same estimate works when the new load exceeds B. In
that case use a different machine for each restoration step. -/
lemma move_light {ι : Type} [DecidableEq ι] (S : Finset ι) (x : ι → ℕ)
    {B C W t e : ℕ} (strict : C < B) (light : W < B)
    (move : 0 < t) (small : t ≤ e) (tail : ∀ i ∈ S, x i ≤ e) :
    ∃ T ⊆ S, (W+t+∑ i ∈ T, x i)^2 + (∑ i ∈ S \ T, (2*C*x i + (x i)^2)) + t^2 <
      (W+∑ i ∈ S, x i)^2 + 2*(B+e)*t := by
  by_cases low : W+t ≤ B
  · exact recover_light S x strict low move small tail
  have high : B ≤ W+t := by omega
  have cost := tail_price S x tail light (by omega) strict
  refine ⟨∅,empty_subset _,?_⟩
  rw [sdiff_empty,sum_empty,add_zero]
  zify [light.le] at cost small high ⊢
  nlinarith only [cost, mul_nonneg (sub_nonneg.mpr high) (sub_nonneg.mpr small)]

/-- The two remaining loads may straddle R slightly if the
omitted jobs are smaller than the full capacity gap. -/
lemma pair_margin {k e R t B C : ℕ} (cap : e ≤ k)
    (total : t+B+C = 7*k+R)
    (ord : (R ≤ B ∧ R ≤ C) ∨ (B ≤ R ∧ C ≤ R) ∨
      (R ≤ B+t ∧ R ≤ C+t ∧ B+e ≤ R+k ∧ C+e ≤ R+k) ∨
      (R+e ≤ B+k ∧ R+e ≤ C+k ∧ B ≤ R+t ∧ C ≤ R+t)) :
    B^2+C^2+2*(6*k+e)*t ≤ R^2+(7*k)^2+t^2 := by
  zify at cap total ord ⊢
  have low : 0 ≤ (t:ℤ) := Int.natCast_nonneg _
  have bound : -((k:ℤ)-e)*t ≤ ((B:ℤ)-R)*(C-R) := by
    rcases ord with ⟨u,v⟩|⟨u,v⟩|⟨a,b,c,d⟩|⟨a,b,c,d⟩
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (by omega) low)
        (mul_nonneg (sub_nonneg.mpr u) (sub_nonneg.mpr v))
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (by omega) low)
        (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr u) (sub_nonpos.mpr v))
    · rcases le_total (B:ℤ) R with f|f
      · nlinarith only [mul_nonneg (show 0 ≤ (R:ℤ)-B by omega)
            (show 0 ≤ (R:ℤ)+k-e-C by omega),
          mul_nonneg (show 0 ≤ (k:ℤ)-e by omega) (show 0 ≤ (B:ℤ)+t-R by omega)]
      · nlinarith only [mul_nonneg (show 0 ≤ (B:ℤ)-R by omega)
            (show 0 ≤ (C:ℤ)+t-R by omega),
          mul_nonneg low (show 0 ≤ (R:ℤ)+k-e-B by omega)]
    · rcases le_total (B:ℤ) R with f|f
      · nlinarith only [mul_nonneg (show 0 ≤ (R:ℤ)-B by omega)
            (show 0 ≤ (R:ℤ)+t-C by omega),
          mul_nonneg low (show 0 ≤ (B:ℤ)+k-e-R by omega)]
      · nlinarith only [mul_nonneg (show 0 ≤ (B:ℤ)-R by omega)
            (show 0 ≤ (C:ℤ)+k-e-R by omega),
          mul_nonneg (show 0 ≤ (k:ℤ)-e by omega) (show 0 ≤ (R:ℤ)+t-B by omega)]
  have sum : (B:ℤ)+C = 7*k+R-t := by omega
  have id : ((B:ℤ)-R)*(C-R)*2 = ((B:ℤ)+C)^2 - B^2 - C^2 - 2*R*(B+C) + 2*R^2 := by ring
  rw [sum] at id
  linarith only [bound,id]

/-- Assign the selected part of the tail to label zero. -/
lemma sum_back {ι : Type} [DecidableEq ι] (Y T : Finset ι) (x : ι → ℕ)
    (y : ι → Fin 3) (z : Fin 3) (out : ∀ i ∈ T, i ∉ Y) :
    (∑ j ∈ Y ∪ T, if (if j ∈ T then (0 : Fin 3) else y j) = z then x j else 0) =
    (∑ j ∈ Y, if y j = z then x j else 0) + if (0 : Fin 3) = z then ∑ j ∈ T, x j else 0 := by
  have dis : Disjoint Y T := disjoint_left.mpr fun _ hy ht => out _ ht hy
  rw [sum_union dis]
  congr 1
  · exact sum_congr rfl fun i hi => by rw [if_neg (fun h => out i h hi)]
  · split
    · next hz => exact sum_congr rfl fun i hi => by rw [if_pos hi,if_pos hz]
    · next hz => exact sum_eq_zero fun i hi => by rw [if_pos hi,if_neg hz]

/-- Accounting for the reinserted tail at a designated destination. -/
lemma triple_charge {ι : Type} [Fintype ι] [DecidableEq ι] (A : ι → ι → ℕ)
    {b w u : ι} (bw : b ≠ w) (bu : b ≠ u) (wu : w ≠ u)
    {k e : ℕ} (hk : 0 < k) (hc : ∀ j, (∑ i, A i j) < 6*k)
    (ho : ∀ f : ι → ι → ι, (∑ i, (∑ j, A i j)^2) ≤
      ∑ y, (∑ i, ∑ j, if f i j = y then A i j else 0)^2)
    (Y : Finset ι) (tail : ∀ j ∉ Y, A u j ≤ e)
    (p x y : ι → Fin 3) :
    let W := ∑ j ∈ Y, A u j
    let M (z : Fin 3) := (∑ j, if p j = z then A b j else 0) +
      (∑ j, if x j = z then A w j else 0) + ∑ j ∈ Y, if y j = z then A u j else 0
    W < 6*k → ∀ t, 0 < t → t ≤ e → M 0 = W+t →
      (∑ j, A b j)^2 + (∑ j, A w j)^2 + t^2 <
        (M 1)^2 + (M 2)^2 + 2*(6*k+e)*t := by
  intro W M low t pos sm eq
  let S := univ \ Y
  obtain ⟨T,sub,save⟩ := move_light S (A u) (C:=6*k-1)
    (by omega) low pos sm (fun i hi => tail i (mem_sdiff.mp hi).2)
  have out (i) (hi : i ∈ T) : i ∉ Y := (mem_sdiff.mp (sub hi)).2
  have rest : univ \ (Y ∪ T) = S \ T := by
    ext i
    simp [S]
  have h := three_rows A bw bu wu (C:=6*k-1)
    (fun j => by have := hc j; omega) ho (Y ∪ T) p x (fun j => if j ∈ T then 0 else y j)
  dsimp only at h
  have formula (z : Fin 3) :
      (∑ j, if p j = z then A b j else 0) + (∑ j, if x j = z then A w j else 0) +
        (∑ j ∈ Y ∪ T, if (if j ∈ T then (0 : Fin 3) else y j) = z then A u j else 0) =
      M z + (if 0 = z then ∑ j ∈ T, A u j else 0) := by
    rw [sum_back Y T (A u) y z out,← add_assoc]
  simp_rw [formula] at h
  rw [rest,Fin.sum_univ_three] at h
  rw [if_pos rfl,if_neg (by decide : (0 : Fin 3) ≠ 1),if_neg (by decide : (0 : Fin 3) ≠ 2),
    add_zero,add_zero,eq] at h
  have full : W + ∑ j ∈ S, A u j = ∑ j, A u j := by
    rw [add_comm]
    exact sum_sdiff (subset_univ _)
  rw [full] at save
  omega

lemma no_repack_triple {ι : Type} [Fintype ι] [DecidableEq ι] (A : ι → ι → ℕ)
    {b w u : ι} (bw : b ≠ w) (bu : b ≠ u) (wu : w ≠ u)
    {k e : ℕ} (hk : 0 < k) (hc : ∀ j, (∑ i, A i j) < 6*k)
    (ho : ∀ f : ι → ι → ι, (∑ i, (∑ j, A i j)^2) ≤
      ∑ y, (∑ i, ∑ j, if f i j = y then A i j else 0)^2)
    (hb : (∑ j, A b j) = 7*k)
    (P X Y : Finset ι) (ap : Fin 3 ↪ ι) (ma : univ.map ap = P)
    (bp : ∀ j ∉ P, A b j = 0) (wx : ∀ j ∉ X, A w j = 0)
    (uy : ∀ j ∉ Y, A u j ≤ e)
    (light : (∑ i ∈ Y, A u i) < 6*k) (room : 6*k ≤ (∑ i ∈ Y, A u i)+e)
    (p : Fin 3 → Fin 3) (x y : ι → Fin 3) :
    let M (z : Fin 3) := (∑ j, if p j = z then A b (ap j) else 0) +
      (∑ j ∈ X, if x j = z then A w j else 0) + ∑ j ∈ Y, if y j = z then A u j else 0
    ((7*k)^2+(∑ j, A w j)^2+(∑ j ∈ Y, A u j)^2 < (∑ z, (M z)^2)+2*e*(6*k-(∑ j ∈ Y, A u j)) ∧
        ∀ t f, e ≤ f → f ≤ k → 0 < t → t ≤ f → M 0 = (∑ j ∈ Y, A u j)+t →
          (7*k)^2+(∑ j, A w j)^2+t^2 < (M 1)^2+(M 2)^2+2*(6*k+f)*t) := by
  intro M
  obtain ⟨c,labs⟩ := label_slots ap (A b) p
  let Q := univ \ Y
  have lab (z : Fin 3) : (∑ j, if c j = z then A b j else 0) =
      ∑ j, if p j = z then A b (ap j) else 0 := by
    rw [← labs z,ma]
    exact (sum_subset (subset_univ _) fun j _ out => by rw [bp j out]; simp).symm
  have lab' (z : Fin 3) : (∑ j, if x j = z then A w j else 0) =
      ∑ j ∈ X, if x j = z then A w j else 0 :=
    (sum_subset (subset_univ _) fun j _ out => by rw [wx j out]; simp).symm
  have h := three_rows A bw bu wu (C:=6*k-1)
    (fun j => by have := hc j; omega) ho Y c x y
  dsimp only at h
  simp_rw [lab,lab'] at h
  let E := ∑ j ∈ Q, (2*(6*k-1)*A u j + (A u j)^2)
  change _ ≤ (∑ z, (M z)^2) + E at h
  have eq : (∑ j ∈ Q, A u j) + (∑ j ∈ Y, A u j) = ∑ j, A u j := sum_sdiff (subset_univ _)
  have tail := tail_price Q (A u) (e:=e) (fun i hi => uy i (mem_sdiff.mp hi).2) light room
    (C:=6*k-1) (by omega)
  rw [add_comm (∑ j ∈ Y, A u j) (∑ j ∈ Q, A u j),eq] at tail
  change _ + E < _ at tail
  rw [hb] at h
  have cost : (7*k)^2 + (∑ j, A w j)^2 + (∑ j ∈ Y, A u j)^2 <
      (∑ z, (M z)^2) + 2*e*(6*k-∑ j ∈ Y, A u j) := by omega
  refine ⟨cost,?_⟩
  intro t f ef _ pos sm eq0
  have bound := triple_charge A bw bu wu hk hc ho Y
    (e:=f) (fun j out => (uy j out).trans ef) c x y
  dsimp only at bound
  simp_rw [lab,lab',hb] at bound
  exact bound light t pos sm eq0

lemma order_three (a b c : ℤ) :
    let l := min a (min b c)
    let u := max a (max b c)
    ∃ m, l ≤ m ∧ m ≤ u ∧ a+b+c = l+m+u ∧ a^2+b^2+c^2 = l^2+m^2+u^2 := by
  intro l u
  by_cases h : a ≤ b
  · by_cases j : b ≤ c
    · have el : l = a := by unfold l; omega
      have eu : u = c := by unfold u; omega
      exact ⟨b,by omega,by omega,by omega,by rw [el,eu]⟩
    · by_cases k : a ≤ c
      · have el : l = a := by unfold l; omega
        have eu : u = b := by unfold u; omega
        exact ⟨c,by omega,by omega,by omega,by rw [el,eu]; ring⟩
      · have el : l = c := by unfold l; omega
        have eu : u = b := by unfold u; omega
        exact ⟨a,by omega,by omega,by omega,by rw [el,eu]; ring⟩
  · by_cases j : a ≤ c
    · have el : l = b := by unfold l; omega
      have eu : u = c := by unfold u; omega
      exact ⟨a,by omega,by omega,by omega,by rw [el,eu]; ring⟩
    · by_cases k : b ≤ c
      · have el : l = b := by unfold l; omega
        have eu : u = a := by unfold u; omega
        exact ⟨c,by omega,by omega,by omega,by rw [el,eu]; ring⟩
      · have el : l = c := by unfold l; omega
        have eu : u = a := by unfold u; omega
        exact ⟨b,by omega,by omega,by omega,by rw [el,eu]; ring⟩

lemma spread_three (a b c D : ℤ) (bound : max a (max b c) ≤ min a (min b c)+D) :
    3*(a^2+b^2+c^2) ≤ (a+b+c)^2 + 2*D^2 := by
  obtain ⟨m,lo,hi,sum,cost⟩ := order_three a b c
  rw [cost,sum]
  have f := mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)
  have e := mul_nonneg (sub_nonneg.mpr bound)
    (show 0 ≤ D+max a (max b c)-min a (min b c) by omega)
  nlinarith only [f,e]

lemma major_three (a b c x y z : ℤ) (amount : a+b+c = x+y+z)
    (low : min x (min y z) ≤ min a (min b c))
    (high : max a (max b c) ≤ max x (max y z)) :
    a^2+b^2+c^2 ≤ x^2+y^2+z^2 := by
  obtain ⟨m,ml,mu,ms,mc⟩ := order_three a b c
  obtain ⟨n,nl,nu,ns,nc⟩ := order_three x y z
  rw [mc,nc]
  rw [ms,ns] at amount
  have f := mul_nonneg (sub_nonneg.mpr low) (sub_nonneg.mpr (add_le_add ml nl))
  have g := mul_nonneg (sub_nonneg.mpr high) (sub_nonneg.mpr (add_le_add mu nu))
  have e := congrArg (fun r : ℤ => r*(m+n)) amount
  nlinarith only [e,f,g]

lemma pair_half {k e R t B C : ℕ} (cap : e ≤ k)
    (total : t+B+C = 7*k+R)
    (ord : 2*R ≤ 2*B+t ∧ 2*R ≤ 2*C+t ∧ B+2*e ≤ R+2*k ∧ C+2*e ≤ R+2*k) :
    B^2+C^2+2*(6*k+e)*t ≤ R^2+(7*k)^2+t^2 := by
  zify at cap total ord ⊢
  have low : 0 ≤ (t:ℤ) := Int.natCast_nonneg _
  have bound : -((k:ℤ)-e)*t ≤ ((B:ℤ)-R)*(C-R) := by
    rcases le_total (B:ℤ) R with f|f
    · nlinarith only [mul_nonneg (show 0 ≤ (R:ℤ)-B by omega)
          (show 0 ≤ (R:ℤ)+2*k-2*e-C by omega),
        mul_nonneg (show 0 ≤ (k:ℤ)-e by omega) (show 0 ≤ 2*(B:ℤ)+t-2*R by omega)]
    · nlinarith only [mul_nonneg (show 0 ≤ (B:ℤ)-R by omega)
          (show 0 ≤ 2*(C:ℤ)+t-2*R by omega),
        mul_nonneg low (show 0 ≤ (R:ℤ)+2*k-2*e-B by omega)]
  have sum : (B:ℤ)+C = 7*k+R-t := by omega
  have id : ((B:ℤ)-R)*(C-R)*2 = ((B:ℤ)+C)^2 - B^2 - C^2 - 2*R*(B+C) + 2*R^2 := by ring
  rw [sum] at id
  linarith only [bound,id]

lemma range_tests {k e R W L B C : ℕ} (cap : e ≤ k) (lt : W < 6*k)
    (sum : L+B+C = 7*k+R+W)
    (cost : (7*k)^2+R^2+W^2 < L^2+B^2+C^2+2*e*(6*k-W)) :
    (2*min L (min B C)+R+W < 2*max L (max B C)+11*k) ∧
    (min L (min B C) < 6*k ∨ max R (W+k) < max L (max B C)) := by
  zify [lt.le] at cap lt sum cost ⊢
  have gain := mul_nonneg (sub_nonneg.mpr cap) (sub_nonneg.mpr lt.le)
  constructor
  · by_contra! h
    have d := spread_three (2*L) (2*B) (2*C) ((R:ℤ)+W-11*k) (by omega)
    rw [show (2:ℤ)*L+2*B+2*C = 2*(7*k+R+W) by omega] at d
    nlinarith only [d,gain,cost,sq_nonneg ((R:ℤ)-W-k)]
  · by_contra! h
    have d := major_three L B C (6*k) ((W:ℤ)+k) R (by omega) (by omega) (by omega)
    nlinarith only [cost,d,gain]

/- Every explicit permutation of jobs must pass two tests on
the range and three on individual loads. -/

lemma transfer_tests {k a R W L B C : ℕ} (lo : k < a) (hi : a ≤ 2*k)
    (sum : L+B+C = 7*k+R+W)
    (no : ∀ t f, a-k ≤ f → f ≤ k → 0 < t → t ≤ f → L = W+t →
      (7*k)^2+R^2+t^2 < B^2+C^2+2*(6*k+f)*t) :
    (L ≤ W ∨ W+k < L ∨ B < R ∧ R < C ∨ C < R ∧ R < B) ∧
    (L ≤ W ∨ W+a < L+k ∨ L+B < R+W ∨ L+C < R+W ∨
      R+2*k < B+a ∨ R+2*k < C+a) ∧
    (L ≤ W ∨ W+a < L+k ∨ L+2*B < 2*R+W ∨ L+2*C < 2*R+W ∨
      R+4*k < B+2*a ∨ R+4*k < C+2*a) := by
  refine ⟨?_,?_,?_⟩
  · by_contra! h
    have bad := no (L-W) k (by omega) le_rfl (by omega) (by omega) (by omega)
    have good := pair_margin (k:=k) (e:=k) (t:=L-W) (R:=R) (B:=B) (C:=C)
      le_rfl (by omega) (by omega)
    omega
  · by_contra! h
    have bad := no (L-W) (a-k) le_rfl (by omega) (by omega) (by omega) (by omega)
    have good := pair_margin (k:=k) (e:=a-k) (t:=L-W) (R:=R) (B:=B) (C:=C)
      (by omega) (by omega) (by omega)
    omega
  · by_contra! h
    have bad := no (L-W) (a-k) le_rfl (by omega) (by omega) (by omega) (by omega)
    have good := pair_half (k:=k) (e:=a-k) (t:=L-W) (R:=R) (B:=B) (C:=C)
      (by omega) (by omega) (by omega)
    omega

lemma tri_tests {k a R W : ℕ} (M : Fin 3 → ℕ) (lo : k < a) (hi : a ≤ 2*k)
    (lt : W < 6*k) (sum : (∑ i, M i) = 7*k+R+W)
    (check : ((7*k)^2+R^2+W^2 < (∑ z, (M z)^2)+2*(a-k)*(6*k-W) ∧
        ∀ t f, (a-k) ≤ f → f ≤ k → 0 < t → t ≤ f → M 0 = W+t →
          (7*k)^2+R^2+t^2 < (M 1)^2+(M 2)^2+2*(6*k+f)*t)) :
    ((2*min (M 0) (min (M 1) (M 2))+R+W < 2*max (M 0) (max (M 1) (M 2))+11*k) ∧
        (min (M 0) (min (M 1) (M 2)) < 6*k ∨ max R (W+k) < max (M 0) (max (M 1) (M 2))) ∧
        ((M 0) ≤ W ∨ W+k < (M 0) ∨ (M 1) < R ∧ R < (M 2) ∨ (M 2) < R ∧ R < (M 1)) ∧
        ((M 0) ≤ W ∨ W+a < (M 0)+k ∨ (M 0)+(M 1) < R+W ∨ (M 0)+(M 2) < R+W ∨
          R+2*k < (M 1)+a ∨ R+2*k < (M 2)+a) ∧
        ((M 0) ≤ W ∨ W+a < (M 0)+k ∨ (M 0)+2*(M 1) < 2*R+W ∨ (M 0)+2*(M 2) < 2*R+W ∨
          R+4*k < (M 1)+2*a ∨ R+4*k < (M 2)+2*a)) := by
  obtain ⟨cost,no⟩ := check
  rw [Fin.sum_univ_three] at sum cost
  have ranges := range_tests (by omega) lt sum cost
  exact ⟨ranges.1,ranges.2,transfer_tests lo hi sum no⟩

/-- Use a lower bound c on the smallest mark and 7k-c on
every other retained load. Their two uses are kept separate
to allow the stronger floor of 5k when it is available. -/
lemma profile_cap {ι : Type} [Fintype ι] [DecidableEq ι] (A : ι → ι → ℕ)
    (b : ι) {k : ℕ} (hk : 0 < k)
    (hc : ∀ j, (∑ i, A i j) < 6*k)
    (hm : ∀ i, (∑ j, A i j) ≤ 7*k)
    (hb : (∑ j, A b j) = 7*k)
    (hp : ∀ j, 0 < A b j → k < A b j)
    (num : (univ.filter fun j => 0 < A b j).card = 3)
    (a : Fin 3 ↪ ι) (ma : univ.map a = univ.filter (fun j => 0 < A b j))
    (order : Monotone (fun i => A b (a i)))
    {c : ℕ} (posc : k < c) (cut : c ≤ 2*k)
    (under : ∀ j, 0 < A b j → c ≤ A b j)
    (boost : ∀ i, b ≠ i → 7*k ≤ c + ∑ j ∈ univ.filter (fun j => k < A i j), A i j)
    (move : ∀ i w j, 0 < A i j → (∑ t, A i t) ≤ (∑ t, A w t) + A i j)
    (pair : ∀ i, b ≠ i → ∀ j l, j ≠ l → A i j + A i l < 6*k)
    (ho : ∀ f : ι → ι → ι, (∑ i, (∑ j, A i j)^2) ≤
      ∑ y, (∑ i, ∑ j, if f i j = y then A i j else 0)^2) :
    let p (i) := A b (a i)
    ∃ (Y : Finset ι) (y : ι → ℕ),
      Monotone p ∧ k < p 0 ∧ c ≤ p 0 ∧ (∑ i, p i) = 7*k ∧
      (∀ i ∈ Y, k < y i) ∧ 2 ≤ Y.card ∧ (∑ i ∈ Y, y i) < 6*k ∧
      (∀ T ⊆ Y, ∀ U : Finset (Fin 3), (∑ i ∈ T, y i) < ∑ j ∈ U, p j →
        7*k + (∑ i ∈ T, y i) ≤ (∑ i ∈ Y, y i) + ∑ j ∈ U, p j) ∧
      ∀ (v : ℕ → ℕ) (d : ℕ), (∀ a : ι → ℕ, (∑ i, a i) < 6*k → (∑ i, v (a i)) ≤ d) →
        d < (∑ j, v (p j)) →
        ∃ (S : Finset ι) (x : ι → ℕ) (g : ℕ),
          (∀ i ∈ S, k < x i) ∧ (∑ i ∈ S, x i) + g = 7*k ∧ g ≤ c ∧
          (∀ i ∈ S, ∀ j ∈ S, i ≠ j → x i + x j < 6*k) ∧
          (∀ T ⊆ S, ∀ U : Finset (Fin 3), (∑ i ∈ T, x i) < ∑ j ∈ U, p j →
            (∑ i ∈ T, x i) + g ≤ ∑ j ∈ U, p j) ∧
          (c + g ≤ 2*k → ∀ T ⊆ S, ∀ U ⊆ Y, (∑ i ∈ U, y i) < (∑ j ∈ T, x j) →
            (∑ j ∈ S, x j) + (∑ i ∈ U, y i) ≤ (∑ t ∈ Y, y t) + ∑ j ∈ T, x j) ∧
          (6*k ≤ ∑ j ∈ S, x j → ∀ (f : Fin 3 → Fin 3) (l m : ι → Fin 3),
            let R (z : Fin 3) := (∑ j, if f j = z then p j else 0) +
              (∑ j ∈ S, if l j = z then x j else 0) + ∑ j ∈ Y, if m j = z then y j else 0
            ((7*k)^2+(∑ j ∈ S, x j)^2+(∑ j ∈ Y, y j)^2 < (∑ z, (R z)^2)+2*(c-k)*(6*k-(∑ j ∈ Y, y j)) ∧
              ∀ t f, (c-k) ≤ f → f ≤ k → 0 < t → t ≤ f → R 0 = (∑ j ∈ Y, y j)+t →
                (7*k)^2+(∑ j ∈ S, x j)^2+t^2 < (R 1)^2+(R 2)^2+2*(6*k+f)*t)) ∧
          (∑ i ∈ S, v (x i)) < d := by
  intro p
  let P := univ.filter (fun j => 0 < A b j)
  change univ.map a = P at ma
  let C (i) := univ.filter (fun j => k < A i j)
  have card : 3 ≤ P.card := num.ge
  have third := third_index (P:=P) (by omega)
  have least : c ≤ A b (a 0) := by
    have mem : a 0 ∈ P := ma ▸ mem_map_of_mem a (mem_univ _)
    exact under _ (mem_filter.mp mem).2
  have full : (∑ j ∈ P, A b j) = 7*k := by
    rw [← hb]
    exact sum_subset (subset_univ _) fun j _ hj =>
      Nat.eq_zero_of_not_pos fun h => hj (mem_filter.mpr ⟨mem_univ _,h⟩)
  have total : ∑ i, p i = 7*k := by
    rw [← ma,sum_map] at full
    exact full
  obtain ⟨w,hw⟩ : ∃ w, (∑ j, A w j) < 6*k := by
    by_contra! h
    have low := sum_le_sum (s:=univ) (fun i _ => h i)
    have high := sum_lt_sum (s:=univ) (fun j _ => (hc j).le) ⟨b,mem_univ _,hc b⟩
    rw [sum_comm] at high
    exact (not_lt.mpr low) high
  have gap (i) (hi : b ≠ i) (T) (sub : T ⊆ C i) (U) (_ : U ⊆ P)
      (sm : (∑ j ∈ T, A i j) < ∑ j ∈ U, A b j) :
      (∑ j ∈ P, A b j) + (∑ j ∈ T, A i j) ≤ (∑ j ∈ C i, A i j) + ∑ j ∈ U, A b j := by
    obtain ⟨c,bc,ic⟩ := third b i
    rw [full,← hb]
    exact core_gap A ho hi bc ic hb hw U T sub sm
  obtain ⟨u,bu,yn,low,equ⟩ := clean_three A b hk hc hb hp card cut posc under boost
  let Y := C u
  let y (j) := A u j
  have lowY : (∑ j ∈ Y, y j) < 6*k := low
  have law (j) (hj : b ≠ j) (T) (sub : T ⊆ C j) (U : Finset (Fin 3))
      (lt : (∑ l ∈ T, A j l) < ∑ t ∈ U, p t) :
      7*k + (∑ l ∈ T, A j l) ≤ (∑ l ∈ C j, A j l) + ∑ t ∈ U, p t := by
    have sa : U.map a ⊆ P := ma ▸ map_subset_map.mpr (subset_univ _)
    have h := gap j hj T sub (U.map a) sa
    rw [full,sum_map] at h
    exact h lt
  refine ⟨Y,y,order,posc.trans_le least,least,total,fun j hj => (mem_filter.mp hj).2,yn,lowY,law u bu,?_⟩
  intro v d bin high
  have peak : d < ∑ j, v (A b j) := by
    have cut : (∑ j ∈ P, v (A b j)) ≤ ∑ j, v (A b j) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _
    rw [← ma,sum_map] at cut
    exact high.trans_le cut
  obtain ⟨i,poor⟩ : ∃ i, (∑ j, v (A i j)) < d := by
    by_contra! h
    exact price_contradiction A v d b (fun j => bin (fun r => A r j) (hc j)) h peak
  have bi : b ≠ i := by intro e; subst i; omega
  let S := C i
  let x (j) := A i j
  let g := 7*k - ∑ j ∈ S, x j
  have le : (∑ j ∈ S, A i j) ≤ ∑ j, A i j :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _
  have sum : (∑ j ∈ S, x j) + g = 7*k := Nat.add_sub_of_le (le.trans (hm i))
  have fl : 7*k ≤ c + ∑ j ∈ S, x j := boost i bi
  refine ⟨S,x,g,fun j hj => (mem_filter.mp hj).2,sum,by omega,
    fun j _ l _ ne => pair i bi j l ne,?_,?_,?_,?_⟩
  · intro T sub U lt
    have h : 7*k + (∑ j ∈ T, x j) ≤ (∑ j ∈ S, x j) + ∑ j ∈ U, p j := law i bi T sub U lt
    omega
  · intro high T sub U su lt
    change c+g ≤ 2*k at high
    change (∑ j ∈ S, A i j) + g = 7*k at sum
    have above : (∑ j, A w j) + (c-k) < ∑ j, A i j := by
      have := posc
      omega
    have iu : i ≠ u := by
      intro h
      have e : (∑ j ∈ S, A i j) = ∑ j ∈ Y, y j := by
        unfold S Y y
        rw [h]
      have := posc
      omega
    obtain ⟨c1,ic,uc⟩ := third i u
    have ss : U ⊆ univ.filter (fun j => c-k < A u j) := by rw [equ]; exact su
    have h := core_gap_above A ho iu ic uc above T U ss lt
    rw [equ] at h
    exact le_trans (Nat.add_le_add_right le _) h
  · intro big π l m
    have iu : i ≠ u := by
      intro h
      have e : (∑ j ∈ S, x j) = ∑ j ∈ Y, y j := by
        unfold S x Y y
        rw [h]
      omega
    have bx (j) (out : j ∉ S) : A i j = 0 := by
      by_contra! h
      have b := move i w j (Nat.pos_of_ne_zero h)
      have val : (∑ t ∈ insert j S, A i t) ≤ ∑ t, A i t :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _
      rw [sum_insert out] at val
      unfold x at big
      omega
    have bp (j) (out : j ∉ P) : A b j = 0 := by
      exact Nat.eq_zero_of_not_pos fun h => out (mem_filter.mpr ⟨mem_univ _,h⟩)
    have tail (j) (out : j ∉ Y) : A u j ≤ c-k := by
      by_contra! h
      apply out
      change j ∈ univ.filter (fun j => k < A u j)
      rw [← equ]
      exact mem_filter.mpr ⟨mem_univ _,h⟩
    have room : 6*k ≤ (∑ j ∈ Y, A u j) + (c-k) := by
      have h : 7*k ≤ c+(∑ j ∈ Y, A u j) := boost u bu
      omega
    have h := no_repack_triple A bi bu iu hk hc ho hb P S Y a ma bp bx tail lowY room π l m
    have eq : ∑ j ∈ S, A i j = ∑ j, A i j := sum_subset (subset_univ _) fun j _ hj => bx j hj
    rw [← eq] at h
    exact h
  · exact lt_of_le_of_lt (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun _ _ _ => Nat.zero_le _)) poor

/-- Apply the cost bound to labels on the peak, an ordered high
row and a two-packet split of the light row. -/
lemma moves_cap {ι : Type} [DecidableEq ι] {n : ℕ} (S Y : Finset ι) (x y : ι → ℕ)
    (p : Fin 3 → ℕ) {k a₀ : ℕ} (lo : k < a₀) (lim : a₀ ≤ 2*k)
    (tot : ∑ j, p j = 7*k)
    (i : ι) (hi : i ∈ Y)
    (low : (∑ j ∈ Y, y j) < 6*k)
    (high : 6*k ≤ ∑ j ∈ S, x j)
    (move : (6*k ≤ ∑ j ∈ S, x j → ∀ (f : Fin 3 → Fin 3) (l m : ι → Fin 3),
            let R (z : Fin 3) := (∑ j, if f j = z then p j else 0) +
              (∑ j ∈ S, if l j = z then x j else 0) + ∑ j ∈ Y, if m j = z then y j else 0
            ((7*k)^2+(∑ j ∈ S, x j)^2+(∑ j ∈ Y, y j)^2 < (∑ z, (R z)^2)+2*(a₀-k)*(6*k-(∑ j ∈ Y, y j)) ∧
              ∀ t f, (a₀-k) ≤ f → f ≤ k → 0 < t → t ≤ f → R 0 = (∑ j ∈ Y, y j)+t →
                (7*k)^2+(∑ j ∈ S, x j)^2+t^2 < (R 1)^2+(R 2)^2+2*(6*k+f)*t)))
    (a : Fin n ↪ ι) (ma : univ.map a = S) :
    let X (j) := x (a j)
    let t := y i
    let w := ∑ j ∈ Y.erase i, y j
    let W := ∑ j ∈ Y, y j
    let R := ∑ j ∈ S, x j
    (∀ (f : Fin 3 → Fin 3) (l : Fin n → Fin 3) (c d : Fin 3),
      let Z (z : Fin 3) := (∑ j, if f j = z then p j else 0) +
        (∑ j, if l j = z then X j else 0) + (if c = z then t else 0) + (if d = z then w else 0)
      ((2*min (Z 0) (min (Z 1) (Z 2))+R+W < 2*max (Z 0) (max (Z 1) (Z 2))+11*k) ∧
        (min (Z 0) (min (Z 1) (Z 2)) < 6*k ∨ max R (W+k) < max (Z 0) (max (Z 1) (Z 2))) ∧
        ((Z 0) ≤ W ∨ W+k < (Z 0) ∨ (Z 1) < R ∧ R < (Z 2) ∨ (Z 2) < R ∧ R < (Z 1)) ∧
        ((Z 0) ≤ W ∨ W+a₀ < (Z 0)+k ∨ (Z 0)+(Z 1) < R+W ∨ (Z 0)+(Z 2) < R+W ∨
          R+2*k < (Z 1)+a₀ ∨ R+2*k < (Z 2)+a₀) ∧
        ((Z 0) ≤ W ∨ W+a₀ < (Z 0)+k ∨ (Z 0)+2*(Z 1) < 2*R+W ∨ (Z 0)+2*(Z 2) < 2*R+W ∨
          R+4*k < (Z 1)+2*a₀ ∨ R+4*k < (Z 2)+2*a₀))) := by
  intro X t w W R f l c d Z
  obtain ⟨g,good⟩ := label_slots a x l
  let e (j) := if j = i then c else d
  have formula (z) :
      (∑ j, if f j = z then p j else 0) +
      (∑ j ∈ S, if g j = z then x j else 0) +
      (∑ j ∈ Y, if e j = z then y j else 0) = Z z := by
    have q : (∑ j ∈ Y.erase i, if e j = z then y j else 0) = if d = z then w else 0 := by
      unfold w
      calc
        _ = ∑ j ∈ Y.erase i, if d = z then y j else 0 :=
          sum_congr rfl fun j hj => by rw [show e j = d from if_neg (mem_erase.mp hj).1]
        _ = _ := by by_cases h : d = z <;> simp [h]
    rw [← ma,good z,← add_sum_erase _ (fun j => if e j = z then y j else 0) hi,q]
    simp [e,Z,X,t,add_assoc]
  have cost := move high f g e
  dsimp only at cost
  simp_rw [formula] at cost
  have amount : (∑ z, Z z) = 7*k+R+W := by
    have pm : (∑ z, ∑ j, if f j = z then p j else 0) = 7*k := by rw [sum_comm]; simpa using tot
    have xm : (∑ z, ∑ j, if l j = z then X j else 0) = R := by
      rw [sum_comm]
      unfold R X
      rw [← ma,sum_map]
      simp
    have tw : t+w = W := add_sum_erase _ _ hi
    unfold Z
    simp only [sum_add_distrib,pm,xm]
    simp
    omega
  exact tri_tests Z lo lim low amount cost

/-- Order a deficient core and split the light core at its smallest
item. All subsequent tests concern packets of these two rows. -/
lemma get_with_cap {ι : Type} [Fintype ι] [DecidableEq ι] {k a₀ : ℕ}
    (p : Fin 3 → ℕ) (Y : Finset ι) (y : ι → ℕ)
    (_mon : Monotone p) (lo : k < a₀) (lim : a₀ ≤ 2*k) (tot : ∑ i, p i = 7*k)
    (hy : ∀ i ∈ Y, k < y i) (yn : 2 ≤ Y.card) (low : (∑ i ∈ Y, y i) < 6*k)
    (law : ∀ T ⊆ Y, ∀ U : Finset (Fin 3), (∑ i ∈ T, y i) < ∑ j ∈ U, p j →
        7*k + (∑ i ∈ T, y i) ≤ (∑ i ∈ Y, y i) + ∑ j ∈ U, p j)
    (demand : ∀ (v : ℕ → ℕ) (d : ℕ), (∀ a : ι → ℕ, (∑ i, a i) < 6*k → (∑ i, v (a i)) ≤ d) →
        d < (∑ j, v (p j)) →
        ∃ (S : Finset ι) (x : ι → ℕ) (g : ℕ),
          (∀ i ∈ S, k < x i) ∧ (∑ i ∈ S, x i) + g = 7*k ∧ g ≤ a₀ ∧
          (∀ i ∈ S, ∀ j ∈ S, i ≠ j → x i + x j < 6*k) ∧
          (∀ T ⊆ S, ∀ U : Finset (Fin 3), (∑ i ∈ T, x i) < ∑ j ∈ U, p j →
            (∑ i ∈ T, x i) + g ≤ ∑ j ∈ U, p j) ∧
          (a₀ + g ≤ 2*k → ∀ T ⊆ S, ∀ U ⊆ Y, (∑ i ∈ U, y i) < (∑ j ∈ T, x j) →
            (∑ j ∈ S, x j) + (∑ i ∈ U, y i) ≤ (∑ t ∈ Y, y t) + ∑ j ∈ T, x j) ∧
          (6*k ≤ ∑ j ∈ S, x j → ∀ (f : Fin 3 → Fin 3) (l m : ι → Fin 3),
            let R (z : Fin 3) := (∑ j, if f j = z then p j else 0) +
              (∑ j ∈ S, if l j = z then x j else 0) + ∑ j ∈ Y, if m j = z then y j else 0
            ((7*k)^2+(∑ j ∈ S, x j)^2+(∑ j ∈ Y, y j)^2 < (∑ z, (R z)^2)+2*(a₀-k)*(6*k-(∑ j ∈ Y, y j)) ∧
              ∀ t f, (a₀-k) ≤ f → f ≤ k → 0 < t → t ≤ f → R 0 = (∑ j ∈ Y, y j)+t →
                (7*k)^2+(∑ j ∈ S, x j)^2+t^2 < (R 1)^2+(R 2)^2+2*(6*k+f)*t)) ∧
          (∑ i ∈ S, v (x i)) < d)
    (v : ℕ → ℕ) (d : ℕ)
    (bin : ∀ a : ι → ℕ, (∑ i, a i) < 6*k → (∑ i, v (a i)) ≤ d)
    (peak : d < ∑ i, v (p i)) :
    ∃ (n : ℕ) (X : Fin n → ℕ) (R W t w : ℕ),
      k < t ∧ t ≤ w ∧ W < 6*k ∧ W = t+w ∧
      (∀ i, k < X i) ∧ Monotone X ∧ (∀ i j, i ≠ j → X i + X j < 6*k) ∧
      R = (∑ i, X i) ∧ (7*k ≤ R+a₀ ∧ R ≤ 7*k) ∧
      (∀ U : Finset (Fin 3),
        ((∑ j ∈ U, p j) ≤ t ∨ 7*k+t ≤ W+(∑ j ∈ U, p j)) ∧
        ((∑ j ∈ U, p j) ≤ w ∨ 7*k+w ≤ W+(∑ j ∈ U, p j))) ∧
      (∀ (T : Finset (Fin n)) (U : Finset (Fin 3)), (∑ j ∈ U, p j) ≤ (∑ i ∈ T, X i) ∨
        (∑ i ∈ T, X i)+7*k ≤ (∑ j ∈ U, p j)+R) ∧
      (∀ T : Finset (Fin n), R < 5*k+a₀ ∨
        (∑ i ∈ T, X i) ≤ t ∨ R+t ≤ W+(∑ i ∈ T, X i)) ∧
      (6*k ≤ R → (∀ (f : Fin 3 → Fin 3) (l : Fin n → Fin 3) (c d : Fin 3),
      let Z (z : Fin 3) := (∑ j, if f j = z then p j else 0) +
        (∑ j, if l j = z then X j else 0) + (if c = z then t else 0) + (if d = z then w else 0)
      ((2*min (Z 0) (min (Z 1) (Z 2))+R+W < 2*max (Z 0) (max (Z 1) (Z 2))+11*k) ∧
        (min (Z 0) (min (Z 1) (Z 2)) < 6*k ∨ max R (W+k) < max (Z 0) (max (Z 1) (Z 2))) ∧
        ((Z 0) ≤ W ∨ W+k < (Z 0) ∨ (Z 1) < R ∧ R < (Z 2) ∨ (Z 2) < R ∧ R < (Z 1)) ∧
        ((Z 0) ≤ W ∨ W+a₀ < (Z 0)+k ∨ (Z 0)+(Z 1) < R+W ∨ (Z 0)+(Z 2) < R+W ∨
          R+2*k < (Z 1)+a₀ ∨ R+2*k < (Z 2)+a₀) ∧
        ((Z 0) ≤ W ∨ W+a₀ < (Z 0)+k ∨ (Z 0)+2*(Z 1) < 2*R+W ∨ (Z 0)+2*(Z 2) < 2*R+W ∨
          R+4*k < (Z 1)+2*a₀ ∨ R+4*k < (Z 2)+2*a₀)))) ∧
      (∑ i, v (X i)) < d := by
  obtain ⟨S,x,g,hx,ht,gap,pair,avoid,cross,move,bad⟩ := demand v d bin peak
  obtain ⟨i,hi,least⟩ := exists_min_image Y y (card_pos.mp (by omega))
  let t := y i
  let w := ∑ j ∈ Y.erase i, y j
  let W := ∑ j ∈ Y, y j
  let R := ∑ j ∈ S, x j
  have top : t ≤ w := by
    obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (Y.erase i).card by rw [card_erase_of_mem hi]; omega)
    exact (least j (mem_erase.mp hj).2).trans
      (single_le_sum (f:=y) (fun _ _ => Nat.zero_le _) hj)
  obtain ⟨n,eqn⟩ : ∃ n : ℕ, S.card = n := ⟨_,rfl⟩
  obtain ⟨a,ma,order⟩ := slots S x eqn
  let X (j) := x (a j)
  have mem (j) : a j ∈ S := ma ▸ mem_map_of_mem a (mem_univ j)
  have pay : (∑ j, v (X j)) < d := by rw [← ma,sum_map] at bad; exact bad
  have sum : R = ∑ j, X j := by unfold R; rw [← ma,sum_map]
  have sums (T : Finset (Fin n)) : (∑ j ∈ T.map a, x j) = ∑ j ∈ T, X j := sum_map _ _ _
  have sub (T : Finset (Fin n)) : T.map a ⊆ S := ma ▸ map_subset_map.mpr (subset_univ _)
  refine ⟨n,X,R,W,t,w,hy i hi,top,low,(add_sum_erase _ _ hi).symm,fun j => hx _ (mem j),
    order,fun j l ne => pair _ (mem j) _ (mem l) (a.injective.ne ne),sum,by unfold R; omega,
    ?_,?_,?_,fun high => moves_cap S Y x y p lo lim tot i hi low high move a ma,pay⟩
  · intro U
    constructor
    · rcases le_or_gt (∑ j ∈ U, p j) t with le|gt
      · exact Or.inl le
      right
      simpa only [sum_singleton] using law {i} (singleton_subset_iff.mpr hi) U
        (by rw [sum_singleton]; exact gt)
    · rcases le_or_gt (∑ j ∈ U, p j) w with le|gt
      · exact Or.inl le
      exact Or.inr (law _ (erase_subset i Y) U gt)
  · intro T U
    have h := avoid (T.map a) (sub T) U
    rw [sums T] at h
    unfold R
    omega
  · intro T
    have h := cross
    by_cases small : R < 5*k + a₀
    · exact Or.inl small
    have f := h (by unfold R at small; omega) (T.map a) (sub T) {i}
      (singleton_subset_iff.mpr hi)
    rw [sum_singleton,sums T] at f
    unfold R W t
    omega

/-- All sizes on a light row must reach the third mark once
each gap of the marked row is at most k. -/
lemma reaches_third {k x R : ℕ} (p : Fin 3 → ℕ)
    (lim : p 0 ≤ 2*k) (co1 : p 1 ≤ p 0+k) (co2 : p 2 ≤ p 1+k)
    (low : R < 6*k) (pos : k < x) (law : ∀ i, p i ≤ x ∨ 7*k+x ≤ R+p i) :
    p 2 ≤ x := by
  have := law 0
  have := law 1
  have := law 2
  omega

lemma triple_largest {ι : Type} {k : ℕ} (p : Fin 3 → ℕ) (Y : Finset ι) (y : ι → ℕ)
    (lim : p 0 ≤ 2*k) (co1 : p 1 ≤ p 0+k) (co2 : p 2 ≤ p 1+k)
    (hy : ∀ i ∈ Y, k < y i) (yn : 2 ≤ Y.card) (low : (∑ i ∈ Y, y i) < 6*k)
    (law : ∀ T ⊆ Y, ∀ U : Finset (Fin 3), (∑ i ∈ T, y i) < ∑ j ∈ U, p j →
        7*k + (∑ i ∈ T, y i) ≤ (∑ i ∈ Y, y i) + ∑ j ∈ U, p j) : p 2 < 3*k := by
  classical
  have all (i) (hi : i ∈ Y) : p 2 ≤ y i := by
    refine reaches_third p lim co1 co2 low (hy i hi) ?_
    intro j
    rcases le_or_gt (p j) (y i) with h|h
    · exact Or.inl h
    · right
      simpa only [sum_singleton] using law {i} (singleton_subset_iff.mpr hi) {j}
        (by simpa only [sum_singleton] using h)
  have bd := sum_le_sum (s:=Y) (fun i hi => all i hi)
  rw [sum_const,smul_eq_mul] at bd
  have := (Nat.mul_le_mul_right (p 2) yn).trans bd
  omega

/-- For each table, any low row with two retained jobs would
already pay the whole budget. A single job also pays in full. -/
lemma triple_limits {n k R : ℕ} (p : Fin 3 → ℕ) (X : Fin n → ℕ)
    (hk : 0 < k) (lim : p 0 ≤ 2*k) (co1 : p 1 ≤ p 0+k) (co2 : p 2 ≤ p 1+k)
    (init : ∀ i, k < X i) (pair : ∀ i j, i ≠ j → X i + X j < 6*k)
    (mass : R = ∑ i, X i) (near : 7*k ≤ R+p 0 ∧ R ≤ 7*k)
    (avoid : ∀ (T : Finset (Fin n)) (U : Finset (Fin 3)), (∑ j ∈ U, p j) ≤ (∑ i ∈ T, X i) ∨
      (∑ i ∈ T, X i)+7*k ≤ (∑ j ∈ U, p j)+R)
    (v : ℕ → ℕ) (q : ℕ)
    (half : ∀ x, k < x → p 2 ≤ x → q ≤ v x)
    (full : ∀ x, k < x → 5*k ≤ x → 2*q ≤ v x)
    (bad : (∑ i, v (X i)) < 2*q) :
    6*k ≤ R ∧ 3 ≤ n ∧ n ≤ 6 := by
  have count : 2 ≤ n := by
    by_contra! h
    interval_cases n
    · simp at mass
      omega
    · rw [Fin.sum_univ_one] at mass bad
      exact bad.not_ge (full _ (init 0) (by omega))
  have high : 6*k ≤ R := by
    by_contra! h
    have pay (i : Fin n) : q ≤ v (X i) := by
      refine half _ (init i) (reaches_third p lim co1 co2 h (init i) ?_)
      intro j
      simpa only [sum_singleton,add_comm (X i),add_comm (p j)] using avoid {i} {j}
    have le := sum_le_sum (s:=univ) (fun i _ => pay i)
    rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at le
    exact bad.not_ge ((Nat.mul_le_mul_right q count).trans le)
  refine ⟨high,?_,?_⟩
  · by_contra! h
    have eq : n = 2 := by omega
    subst n
    have := pair 0 1 (by decide)
    rw [Fin.sum_univ_two] at mass
    omega
  · by_contra! h
    have le := sum_le_sum (s:=univ) (fun i _ => (show k+1 ≤ X i from init i))
    rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at le
    have a := (Nat.mul_le_mul_right (k+1) (show 7 ≤ n by omega)).trans le
    omega

lemma grid_bound {ι : Type} (N : ℕ) (S : Finset ι) (x v : ι → ℕ) (f : ℕ → ℕ)
    (step : ∀ a b, a+b ≤ N → f a + f b ≤ f (a+b))
    (low : ∀ i ∈ S, v i ≤ f (x i)) (cap : (∑ i ∈ S, x i) ≤ N) :
    (∑ i ∈ S, v i) ≤ f (∑ i ∈ S, x i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [sum_insert ha] at cap
    rw [sum_insert ha,sum_insert ha]
    exact (Nat.add_le_add (low a (mem_insert_self _ _))
      (ih (fun i hi => low i (mem_insert_of_mem hi)) (by omega))).trans (step _ _ cap)

/- Integer scores indexed by the rounded sizes in quarters,
sixteenths and thirds of k, respectively. Select the table
according to the size of the largest of the three marks. -/

set_option maxHeartbeats 4000000 in
lemma prices_L {ι : Type} [Fintype ι] (k : ℕ) (hk : 0 < k) :
    ∃ v : ℕ → ℕ, (∀ a : ι → ℕ, (∑ i, a i) < 6*k → (∑ i, v (a i)) ≤ 6) ∧ (∀ x, k < x →
      1 ≤ v x ∧ (7*k ≤ 4*x → 2 ≤ v x) ∧ (10*k ≤ 4*x → 3 ≤ v x) ∧
      (14*k ≤ 4*x → 4 ≤ v x) ∧ (17*k ≤ 4*x → 5 ≤ v x) ∧ (20*k ≤ 4*x → 6 ≤ v x)) := by
  let f (n : ℕ) :=
    if n < 4 then 0 else if n < 7 then 1 else if n < 10 then 2 else
    if n < 14 then 3 else if n < 17 then 4 else if n < 20 then 5 else 6
  have levels (n : ℕ) :
      f n ≤ 6 ∧ (4 ≤ n → 1 ≤ f n) ∧ (7 ≤ n → 2 ≤ f n) ∧
      (10 ≤ n → 3 ≤ f n) ∧ (14 ≤ n → 4 ≤ f n) ∧ (17 ≤ n → 5 ≤ f n) ∧
      (20 ≤ n → 6 ≤ f n) := by
    have check : ∀ m : Fin 21,
        f m.val ≤ 6 ∧ (4 ≤ m.val → 1 ≤ f m.val) ∧ (7 ≤ m.val → 2 ≤ f m.val) ∧
        (10 ≤ m.val → 3 ≤ f m.val) ∧ (14 ≤ m.val → 4 ≤ f m.val) ∧ (17 ≤ m.val → 5 ≤ f m.val) ∧
        (20 ≤ m.val → 6 ≤ f m.val) := by
      unfold f
      decide +kernel
    by_cases small : n < 21
    · exact check ⟨n,small⟩
    · have eq : f n = 6 := by
        unfold f
        repeat' rw [if_neg (by omega)]
      rw [eq]
      omega
  have table : ∀ a b : Fin 24, a.val+b.val ≤ 23 →
      f a + f b ≤ f (a.val+b.val) := by
    unfold f
    decide +kernel
  have step (a b : ℕ) (h : a+b ≤ 23) : f a + f b ≤ f (a+b) :=
    table ⟨a,by omega⟩ ⟨b,by omega⟩ h
  let v (x : ℕ) := if x ≤ k then 0 else f (4*x/k)
  refine ⟨v,?_,?_⟩
  · intro a h
    have le := sum_le_sum (s:=univ) (fun i _ => Nat.div_mul_le_self (4*a i) k)
    rw [← sum_mul,← mul_sum] at le
    have c : (∑ i, 4*a i/k) < 24 := lt_of_mul_lt_mul_right
      (le.trans_lt (by omega : 4*(∑ i, a i) < 24*k)) (Nat.zero_le _)
    have z := grid_bound 23 univ (fun i => 4*a i/k) (fun i => v (a i)) f step
      (fun i _ => by unfold v; split <;> omega) (by omega)
    exact z.trans (levels _).1
  · intro x hx
    have a (n : ℕ) : n ≤ 4*x/k ↔ n*k ≤ 4*x := Nat.le_div_iff_mul_le hk
    unfold v
    rw [if_neg (not_le.mpr hx)]
    have b := (levels (4*x/k)).2
    exact ⟨b.1 ((a _).mpr (by omega)),
      fun h => b.2.1 ((a _).mpr h),
      fun h => b.2.2.1 ((a _).mpr h),
      fun h => b.2.2.2.1 ((a _).mpr h),
      fun h => b.2.2.2.2.1 ((a _).mpr h),
      fun h => b.2.2.2.2.2 ((a _).mpr h)⟩

set_option maxHeartbeats 4000000 in
lemma prices_M {ι : Type} [Fintype ι] (k : ℕ) (hk : 0 < k) :
    ∃ v : ℕ → ℕ, (∀ a : ι → ℕ, (∑ i, a i) < 6*k → (∑ i, v (a i)) ≤ 8) ∧ (∀ x, k < x →
      1 ≤ v x ∧ (21*k ≤ 16*x → 2 ≤ v x) ∧ (33*k ≤ 16*x → 3 ≤ v x) ∧
      (42*k ≤ 16*x → 4 ≤ v x) ∧ (54*k ≤ 16*x → 5 ≤ v x) ∧ (63*k ≤ 16*x → 6 ≤ v x) ∧
      (75*k ≤ 16*x → 7 ≤ v x) ∧ (80*k ≤ 16*x → 8 ≤ v x)) := by
  let f (n : ℕ) :=
    if n < 16 then 0 else if n < 21 then 1 else if n < 33 then 2 else
    if n < 42 then 3 else if n < 54 then 4 else if n < 63 then 5 else
    if n < 75 then 6 else if n < 80 then 7 else 8
  have levels (n : ℕ) :
      f n ≤ 8 ∧ (16 ≤ n → 1 ≤ f n) ∧ (21 ≤ n → 2 ≤ f n) ∧
      (33 ≤ n → 3 ≤ f n) ∧ (42 ≤ n → 4 ≤ f n) ∧ (54 ≤ n → 5 ≤ f n) ∧
      (63 ≤ n → 6 ≤ f n) ∧ (75 ≤ n → 7 ≤ f n) ∧ (80 ≤ n → 8 ≤ f n) := by
    have check : ∀ m : Fin 81,
        f m.val ≤ 8 ∧ (16 ≤ m.val → 1 ≤ f m.val) ∧ (21 ≤ m.val → 2 ≤ f m.val) ∧
        (33 ≤ m.val → 3 ≤ f m.val) ∧ (42 ≤ m.val → 4 ≤ f m.val) ∧ (54 ≤ m.val → 5 ≤ f m.val) ∧
        (63 ≤ m.val → 6 ≤ f m.val) ∧ (75 ≤ m.val → 7 ≤ f m.val) ∧ (80 ≤ m.val → 8 ≤ f m.val) := by
      unfold f
      decide +kernel
    by_cases small : n < 81
    · exact check ⟨n,small⟩
    · have eq : f n = 8 := by
        unfold f
        repeat' rw [if_neg (by omega)]
      rw [eq]
      omega
  have table : ∀ a b : Fin 96, a.val+b.val ≤ 95 →
      f a + f b ≤ f (a.val+b.val) := by
    unfold f
    decide +kernel
  have step (a b : ℕ) (h : a+b ≤ 95) : f a + f b ≤ f (a+b) :=
    table ⟨a,by omega⟩ ⟨b,by omega⟩ h
  let v (x : ℕ) := if x ≤ k then 0 else f (16*x/k)
  refine ⟨v,?_,?_⟩
  · intro a h
    have le := sum_le_sum (s:=univ) (fun i _ => Nat.div_mul_le_self (16*a i) k)
    rw [← sum_mul,← mul_sum] at le
    have c : (∑ i, 16*a i/k) < 96 := lt_of_mul_lt_mul_right
      (le.trans_lt (by omega : 16*(∑ i, a i) < 96*k)) (Nat.zero_le _)
    have z := grid_bound 95 univ (fun i => 16*a i/k) (fun i => v (a i)) f step
      (fun i _ => by unfold v; split <;> omega) (by omega)
    exact z.trans (levels _).1
  · intro x hx
    have a (n : ℕ) : n ≤ 16*x/k ↔ n*k ≤ 16*x := Nat.le_div_iff_mul_le hk
    unfold v
    rw [if_neg (not_le.mpr hx)]
    have b := (levels (16*x/k)).2
    exact ⟨b.1 ((a _).mpr (by omega)),
      fun h => b.2.1 ((a _).mpr h),
      fun h => b.2.2.1 ((a _).mpr h),
      fun h => b.2.2.2.1 ((a _).mpr h),
      fun h => b.2.2.2.2.1 ((a _).mpr h),
      fun h => b.2.2.2.2.2.1 ((a _).mpr h),
      fun h => b.2.2.2.2.2.2.1 ((a _).mpr h),
      fun h => b.2.2.2.2.2.2.2 ((a _).mpr h)⟩

set_option maxHeartbeats 4000000 in
lemma prices_H {ι : Type} [Fintype ι] (k : ℕ) (hk : 0 < k) :
    ∃ v : ℕ → ℕ, (∀ a : ι → ℕ, (∑ i, a i) < 6*k → (∑ i, v (a i)) ≤ 12) ∧ (∀ x, k < x →
      2 ≤ v x ∧ (4*k ≤ 3*x → 3 ≤ v x) ∧ (6*k ≤ 3*x → 4 ≤ v x) ∧
      (7*k ≤ 3*x → 5 ≤ v x) ∧ (8*k ≤ 3*x → 6 ≤ v x) ∧ (10*k ≤ 3*x → 7 ≤ v x) ∧
      (11*k ≤ 3*x → 8 ≤ v x) ∧ (12*k ≤ 3*x → 9 ≤ v x) ∧ (14*k ≤ 3*x → 10 ≤ v x) ∧
      (15*k ≤ 3*x → 12 ≤ v x)) := by
  let f (n : ℕ) :=
    if n < 3 then 0 else if n < 4 then 2 else if n < 6 then 3 else
    if n < 7 then 4 else if n < 8 then 5 else if n < 10 then 6 else
    if n < 11 then 7 else if n < 12 then 8 else if n < 14 then 9 else
    if n < 15 then 10 else 12
  have levels (n : ℕ) :
      f n ≤ 12 ∧ (3 ≤ n → 2 ≤ f n) ∧ (4 ≤ n → 3 ≤ f n) ∧
      (6 ≤ n → 4 ≤ f n) ∧ (7 ≤ n → 5 ≤ f n) ∧ (8 ≤ n → 6 ≤ f n) ∧
      (10 ≤ n → 7 ≤ f n) ∧ (11 ≤ n → 8 ≤ f n) ∧ (12 ≤ n → 9 ≤ f n) ∧
      (14 ≤ n → 10 ≤ f n) ∧ (15 ≤ n → 12 ≤ f n) := by
    have check : ∀ m : Fin 16,
        f m.val ≤ 12 ∧ (3 ≤ m.val → 2 ≤ f m.val) ∧ (4 ≤ m.val → 3 ≤ f m.val) ∧
        (6 ≤ m.val → 4 ≤ f m.val) ∧ (7 ≤ m.val → 5 ≤ f m.val) ∧ (8 ≤ m.val → 6 ≤ f m.val) ∧
        (10 ≤ m.val → 7 ≤ f m.val) ∧ (11 ≤ m.val → 8 ≤ f m.val) ∧ (12 ≤ m.val → 9 ≤ f m.val) ∧
        (14 ≤ m.val → 10 ≤ f m.val) ∧ (15 ≤ m.val → 12 ≤ f m.val) := by
      unfold f
      decide +kernel
    by_cases small : n < 16
    · exact check ⟨n,small⟩
    · have eq : f n = 12 := by
        unfold f
        repeat' rw [if_neg (by omega)]
      rw [eq]
      omega
  have table : ∀ a b : Fin 18, a.val+b.val ≤ 17 →
      f a + f b ≤ f (a.val+b.val) := by
    unfold f
    decide +kernel
  have step (a b : ℕ) (h : a+b ≤ 17) : f a + f b ≤ f (a+b) :=
    table ⟨a,by omega⟩ ⟨b,by omega⟩ h
  let v (x : ℕ) := if x ≤ k then 0 else f (3*x/k)
  refine ⟨v,?_,?_⟩
  · intro a h
    have le := sum_le_sum (s:=univ) (fun i _ => Nat.div_mul_le_self (3*a i) k)
    rw [← sum_mul,← mul_sum] at le
    have c : (∑ i, 3*a i/k) < 18 := lt_of_mul_lt_mul_right
      (le.trans_lt (by omega : 3*(∑ i, a i) < 18*k)) (Nat.zero_le _)
    have z := grid_bound 17 univ (fun i => 3*a i/k) (fun i => v (a i)) f step
      (fun i _ => by unfold v; split <;> omega) (by omega)
    exact z.trans (levels _).1
  · intro x hx
    have a (n : ℕ) : n ≤ 3*x/k ↔ n*k ≤ 3*x := Nat.le_div_iff_mul_le hk
    unfold v
    rw [if_neg (not_le.mpr hx)]
    have b := (levels (3*x/k)).2
    exact ⟨b.1 ((a _).mpr (by omega)),
      fun h => b.2.1 ((a _).mpr h),
      fun h => b.2.2.1 ((a _).mpr h),
      fun h => b.2.2.2.1 ((a _).mpr h),
      fun h => b.2.2.2.2.1 ((a _).mpr h),
      fun h => b.2.2.2.2.2.1 ((a _).mpr h),
      fun h => b.2.2.2.2.2.2.1 ((a _).mpr h),
      fun h => b.2.2.2.2.2.2.2.1 ((a _).mpr h),
      fun h => b.2.2.2.2.2.2.2.2.1 ((a _).mpr h),
      fun h => b.2.2.2.2.2.2.2.2.2 ((a _).mpr h)⟩

lemma mark_L {k : ℕ} (p : Fin 3 → ℕ)
    (ord : Monotone p) (tot : ∑ i, p i = 7*k) (lim : p 0 ≤ 2*k)
    (_co1 : p 1 ≤ p 0+k) (lt : p 2 < 3*k) (hi : 8*p 2 < 21*k)
    (v : ℕ → ℕ) (score : (∀ x, k < x →
      1 ≤ v x ∧ (7*k ≤ 4*x → 2 ≤ v x) ∧ (10*k ≤ 4*x → 3 ≤ v x) ∧
      (14*k ≤ 4*x → 4 ≤ v x) ∧ (17*k ≤ 4*x → 5 ≤ v x) ∧ (20*k ≤ 4*x → 6 ≤ v x))) :
    6 < (∑ i, v (p i)) ∧ (∀ x, k < x → p 2 ≤ x → 3 ≤ v x) ∧
      (∀ x, k < x → 5*k ≤ x → 6 ≤ v x) := by
  have := ord (by decide : (0 : Fin 3) ≤ 1)
  have := ord (by decide : (1 : Fin 3) ≤ 2)
  rw [Fin.sum_univ_three] at tot ⊢
  refine ⟨?_,fun x hx h => ?_,fun x hx h => ?_⟩
  · have := (score (p 0) (by omega)).2.1 (by omega)
    have := (score (p 1) (by omega)).2.1 (by omega)
    have := (score (p 2) (by omega)).2.2.1 (by omega)
    omega
  · exact (score x hx).2.2.1 (by omega)
  · exact (score x hx).2.2.2.2.2 (by omega)

lemma mark_M {k : ℕ} (p : Fin 3 → ℕ)
    (ord : Monotone p) (tot : ∑ i, p i = 7*k) (lim : p 0 ≤ 2*k)
    (co1 : p 1 ≤ p 0+k) (lt : p 2 < 3*k) (base : 21*k ≤ 8*p 2) (hi : 3*p 2 < 8*k)
    (v : ℕ → ℕ) (score : (∀ x, k < x →
      1 ≤ v x ∧ (21*k ≤ 16*x → 2 ≤ v x) ∧ (33*k ≤ 16*x → 3 ≤ v x) ∧
      (42*k ≤ 16*x → 4 ≤ v x) ∧ (54*k ≤ 16*x → 5 ≤ v x) ∧ (63*k ≤ 16*x → 6 ≤ v x) ∧
      (75*k ≤ 16*x → 7 ≤ v x) ∧ (80*k ≤ 16*x → 8 ≤ v x))) :
    8 < (∑ i, v (p i)) ∧ (∀ x, k < x → p 2 ≤ x → 4 ≤ v x) ∧
      (∀ x, k < x → 5*k ≤ x → 8 ≤ v x) := by
  have := ord (by decide : (0 : Fin 3) ≤ 1)
  have := ord (by decide : (1 : Fin 3) ≤ 2)
  rw [Fin.sum_univ_three] at tot ⊢
  refine ⟨?_,fun x hx h => ?_,fun x hx h => ?_⟩
  · have := (score (p 0) (by omega)).2.1 (by omega)
    have := (score (p 1) (by omega)).2.2.1 (by omega)
    have := (score (p 2) (by omega)).2.2.2.1 (by omega)
    omega
  · exact (score x hx).2.2.2.1 (by omega)
  · exact (score x hx).2.2.2.2.2.2.2 (by omega)

lemma mark_H {k : ℕ} (p : Fin 3 → ℕ)
    (ord : Monotone p) (tot : ∑ i, p i = 7*k) (lim : p 0 ≤ 2*k)
    (co1 : p 1 ≤ p 0+k) (lt : p 2 < 3*k) (base : 8*k ≤ 3*p 2)
    (v : ℕ → ℕ) (score : (∀ x, k < x →
      2 ≤ v x ∧ (4*k ≤ 3*x → 3 ≤ v x) ∧ (6*k ≤ 3*x → 4 ≤ v x) ∧
      (7*k ≤ 3*x → 5 ≤ v x) ∧ (8*k ≤ 3*x → 6 ≤ v x) ∧ (10*k ≤ 3*x → 7 ≤ v x) ∧
      (11*k ≤ 3*x → 8 ≤ v x) ∧ (12*k ≤ 3*x → 9 ≤ v x) ∧ (14*k ≤ 3*x → 10 ≤ v x) ∧
      (15*k ≤ 3*x → 12 ≤ v x))) :
    12 < (∑ i, v (p i)) ∧ (∀ x, k < x → p 2 ≤ x → 6 ≤ v x) ∧
      (∀ x, k < x → 5*k ≤ x → 12 ≤ v x) := by
  have := ord (by decide : (0 : Fin 3) ≤ 1)
  have := ord (by decide : (1 : Fin 3) ≤ 2)
  rw [Fin.sum_univ_three] at tot ⊢
  refine ⟨?_,fun x hx h => ?_,fun x hx h => ?_⟩
  · have := (score (p 0) (by omega)).2.1 (by omega)
    have := (score (p 1) (by omega)).2.2.1 (by omega)
    have := (score (p 2) (by omega)).2.2.2.2.1 (by omega)
    omega
  · exact (score x hx).2.2.2.2.1 (by omega)
  · exact (score x hx).2.2.2.2.2.2.2.2.2 (by omega)

lemma expand_m1 {a b c k R W : ℕ}
    (h : min a (min b c) < 6*k ∨ max R (W+k) < max a (max b c)) :
    a < 6*k ∨
    b < 6*k ∨
    c < 6*k ∨
    R < a ∧ W+k < a ∨
    R < b ∧ W+k < b ∨
    R < c ∧ W+k < c := by
  omega

lemma expand_dd {a b c k R W : ℕ}
    (h : 2*min a (min b c)+R+W < 2*max a (max b c)+11*k) :
    2*a+R+W < 2*b+11*k ∨
    2*a+R+W < 2*c+11*k ∨
    2*b+R+W < 2*a+11*k ∨
    2*b+R+W < 2*c+11*k ∨
    2*c+R+W < 2*a+11*k ∨
    2*c+R+W < 2*b+11*k := by
  omega

/- Linear case analysis for the three balanced tables. Letters
L, M, H distinguish the three ranges of the largest mark. The
number is the number of retained jobs on the deficient row.
A cut says which combinations of thresholds would already
spend the full budget. The assignments realizing each test
are given after the arithmetic lemmas. -/

set_option maxHeartbeats 4000000 in
lemma triple_arithmetic_L3 (p : Fin 3 → ℕ) (x : Fin 3 → ℕ) (k t w R W : ℕ) (hk : 0 < k)
    (ord : p 0 ≤ p 1 ∧ p 1 ≤ p 2)
    (_lo : k < p 0)
    (tot : p 0+p 1+p 2 = 7*k)
    (bottom : p 2 ≤ t)
    (top : t ≤ w)
    (light : W < 6*k)
    (split : W = t+w)
    (_init : k < x 0)
    (mono : x 0 ≤ x 1 ∧ x 1 ≤ x 2)
    (_pair : x 1+x 2 < 6*k)
    (mass : R = x 0+x 1+x 2)
    (_near : 6*k ≤ R ∧ R ≤ 7*k)
    (lim : p 0 ≤ 2*k)
    (_co1 : p 1 ≤ p 0+k)
    (_co2 : p 2 ≤ p 1+k)
    (hi : 8*p 2 < 21*k)
    (cut0_0_3 : 4*x 2 < 14*k)
    (cut0_1_2 : 4*x 1 < 7*k ∨ 4*x 2 < 10*k)
    (cut1_1_1 : 4*x 0 < 7*k)
    (p0x0 : (p 0) ≤ (x 0) ∨ (x 0)+7*k ≤ (p 0)+R)
    (p0x1 : (p 0) ≤ (x 1) ∨ (x 1)+7*k ≤ (p 0)+R)
    (htest0 : (x 2+w) ≤ W ∨ W+k < (x 2+w) ∨
      (p 1+p 2+x 0) < R ∧ R < (p 0+x 1+t) ∨ (p 0+x 1+t) < R ∧ R < (p 1+p 2+x 0)) : False := by
  rcases p0x0 with b0a|b0b
  · linarith only [hk, mass, split, hi, cut1_1_1, b0a, tot, ord.2]
  · rcases cut0_1_2 with b1a|b1b
    · rcases p0x1 with b2a|b2b
      · linarith only [hk, mass, split, hi, b1a, b2a, tot, ord.2]
      · rcases htest0 with b3a|b3b|b3c|b3d
        · linarith only [hk, mass, split, cut1_1_1, b3a, b2b, lim, light, top]
        · linarith only [hk, mass, split, cut0_0_3, lim, bottom, tot, ord.2, b3b]
        · linarith only [hk, mass, split, b2b, lim, light, top, b3c.2]
        · linarith only [hk, mass, split, b2b, mono.1, tot, b3d.2]
    · linarith only [hk, mass, split, b1b, b0b, lim, mono.2]

set_option maxHeartbeats 4000000 in
lemma triple_arithmetic_L4 (p : Fin 3 → ℕ) (x : Fin 4 → ℕ) (k t w R W : ℕ) (hk : 0 < k)
    (ord : p 0 ≤ p 1 ∧ p 1 ≤ p 2)
    (lo : k < p 0)
    (tot : p 0+p 1+p 2 = 7*k)
    (bottom : p 2 ≤ t)
    (top : t ≤ w)
    (light : W < 6*k)
    (split : W = t+w)
    (init : k < x 0)
    (mono : x 0 ≤ x 1 ∧ x 1 ≤ x 2 ∧ x 2 ≤ x 3)
    (_pair : x 2+x 3 < 6*k)
    (mass : R = x 0+x 1+x 2+x 3)
    (near : 6*k ≤ R ∧ R ≤ 7*k)
    (lim : p 0 ≤ 2*k)
    (co1 : p 1 ≤ p 0+k)
    (_co2 : p 2 ≤ p 1+k)
    (hi : 8*p 2 < 21*k)
    (cut0_0_0_2 : 4*x 3 < 10*k)
    (cut0_0_1_1 : 4*x 2 < 7*k)
    (p0x2 : (p 0) ≤ (x 2) ∨ (x 2)+7*k ≤ (p 0)+R)
    (p1x3 : (p 1) ≤ (x 3) ∨ (x 3)+7*k ≤ (p 1)+R)
    (p2x3 : (p 2) ≤ (x 3) ∨ (x 3)+7*k ≤ (p 2)+R)
    (htest0 : (p 0+x 0+w) ≤ W ∨ W+k < (p 0+x 0+w) ∨
      (x 2+x 3+t) < R ∧ R < (p 1+p 2+x 1) ∨ (p 1+p 2+x 1) < R ∧ R < (x 2+x 3+t))
    (htest1 : (x 0+x 2+w) ≤ W ∨ W+k < (x 0+x 2+w) ∨
      (p 1+p 2+x 1) < R ∧ R < (p 0+x 3+t) ∨ (p 0+x 3+t) < R ∧ R < (p 1+p 2+x 1))
    (test2 : 2*min (p 0+x 2+t) (min (p 1+p 2+x 0) (x 1+x 3+w))+R+W < 2*max (p 0+x 2+t) (max (p 1+p 2+x 0) (x 1+x 3+w))+11*k)
    (test3 : 2*min (p 0+x 1+w) (min (p 1+x 2+t) (p 2+x 0+x 3))+R+W < 2*max (p 0+x 1+w) (max (p 1+x 2+t) (p 2+x 0+x 3))+11*k)
    (test4 : 2*min (p 0+x 2+t) (min (p 1+x 1+x 3) (p 2+x 0+w))+R+W < 2*max (p 0+x 2+t) (max (p 1+x 1+x 3) (p 2+x 0+w))+11*k) : False := by
  have htest2 := expand_dd test2
  have htest3 := expand_dd test3
  have htest4 := expand_dd test4
  rcases p0x2 with b0a|b0b
  · linarith only [hk, mass, split, b0a, cut0_0_1_1, hi, tot, ord.2]
  · rcases p2x3 with b1a|b1b
    · linarith only [hk, mass, split, b1a, lim, cut0_0_0_2, tot, ord.2]
    · rcases p1x3 with b2a|b2b
      · rcases htest0 with b3a|b3b|b3c|b3d
        · rcases htest4 with b4a|b4b|b4c|b4d|b4e|b4f
          · linarith only [hk, mass, split, b1b, b2a, mono.2.1, cut0_0_0_2, hi, init, top, tot, b3a, b4a]
          · linarith only [hk, mass, split, b0b, b2a, mono.2.1, cut0_0_0_2, hi, light, top, tot, b3a, b4b]
          · linarith only [hk, mass, split, b0b, lim, b2a, cut0_0_1_1, hi, mono.1, top, tot, b4c]
          · linarith only [hk, mass, split, b0b, b1b, mono.2.1, hi, init, light, top, tot, b3a, b4d]
          · linarith only [hk, mass, split, b0b, lim, cut0_0_1_1, init, top, bottom, tot, ord.2, b4e]
          · linarith only [hk, mass, split, b2a, mono.2.1, cut0_0_0_2, hi, init, top, tot, b3a, b4f]
        · linarith only [hk, mass, split, b3b, lim, b2a, mono.2.1, near.2, mono.1, bottom, tot, ord.2]
        · linarith only [hk, mass, split, b0b, mono.2.1, tot, b3c.2]
        · rcases htest2 with b4a|b4b|b4c|b4d|b4e|b4f
          · linarith only [hk, mass, split, b0b, b1b, b4a, hi, co1, mono.1, top, tot, b3d.2]
          · rcases htest3 with b5a|b5b|b5c|b5d|b5e|b5f
            · linarith only [hk, mass, split, b5a, b1b, b4b, b2a, cut0_0_0_2, hi, init, tot, b3d.2]
            · linarith only [hk, mass, split, b5b, b1b, b4b, b2a, cut0_0_0_2, hi, init, tot, b3d.2]
            · linarith only [hk, mass, split, b5c, b1b, lim, hi, mono.2.2, init, light, top, tot, b3d.2]
            · linarith only [hk, mass, split, b5d, b1b, lim, cut0_0_0_2, hi, mono.1, top, bottom, tot, b3d.2]
            · rcases htest4 with b6a|b6b|b6c|b6d|b6e|b6f
              · linarith only [hk, mass, split, b5e, b1b, mono.2.1, hi, co1, init, top, tot, b6a, b3d.2]
              · linarith only [hk, mass, split, b5e, b1b, lim, b2a, cut0_0_1_1, hi, light, tot, b6b, b3d.2]
              · linarith only [hk, mass, split, b5e, b1b, lim, b2a, cut0_0_1_1, hi, top, tot, b6c]
              · linarith only [hk, mass, split, b5e, b1b, b4b, b2a, cut0_0_1_1, hi, light, tot, b6d, b3d.2]
              · linarith only [hk, mass, split, b1b, b4b, lim, init, top, bottom, tot, ord.2, b6e, b3d.2]
              · linarith only [hk, mass, split, b5e, b1b, b4b, co1, init, light, top, tot, b6f, b3d.2]
            · rcases htest4 with b6a|b6b|b6c|b6d|b6e|b6f
              · linarith only [hk, mass, split, b1b, lim, b2a, mono.2.1, cut0_0_0_2, top, bottom, tot, b6a]
              · linarith only [hk, mass, split, b1b, b5f, b2a, cut0_0_1_1, hi, tot, b6b, b3d.2]
              · linarith only [hk, mass, split, b1b, b4b, cut0_0_1_1, hi, co1, init, light, tot, b6c, b3d.2]
              · linarith only [hk, mass, split, b1b, b5f, lim, b2a, cut0_0_1_1, hi, top, tot, b6d]
              · linarith only [hk, mass, split, b1b, lim, b2a, cut0_0_1_1, init, top, bottom, tot, ord.2, b6e]
              · linarith only [hk, mass, split, b1b, lim, cut0_0_0_2, init, top, bottom, tot, ord.2, b6f, b3d.2]
          · linarith only [hk, mass, split, b0b, lim, cut0_0_1_1, init, top, tot, b4c]
          · rcases htest4 with b5a|b5b|b5c|b5d|b5e|b5f
            · linarith only [hk, mass, split, b0b, b1b, mono.2.1, cut0_0_0_2, co1, init, top, tot, b5a, b3d.2]
            · rcases htest3 with b6a|b6b|b6c|b6d|b6e|b6f
              · linarith only [hk, mass, split, b6a, b1b, b2a, cut0_0_1_1, cut0_0_0_2, hi, mono.1, tot, b5b, b3d.2]
              · linarith only [hk, mass, split, b6b, b1b, b4d, cut0_0_1_1, cut0_0_0_2, hi, top, tot, b3d.2]
              · linarith only [hk, mass, split, b6c, b1b, lim, hi, mono.2.2, init, light, top, tot, b3d.2]
              · linarith only [hk, mass, split, b6d, b1b, lim, mono.2.1, cut0_0_0_2, hi, mono.1, top, bottom, tot]
              · linarith only [hk, mass, split, b6e, b1b, lim, b2a, cut0_0_1_1, hi, light, tot, b5b, b3d.2]
              · linarith only [hk, mass, split, b1b, b6f, b2a, cut0_0_1_1, hi, tot, b5b, b3d.2]
            · linarith only [hk, mass, split, b1b, lim, b2a, cut0_0_1_1, hi, mono.1, top, tot, b5c]
            · rcases htest3 with b6a|b6b|b6c|b6d|b6e|b6f
              · linarith only [hk, mass, split, b6a, b1b, b4d, lim, b2a, cut0_0_1_1, hi, tot, b5d, b3d.2]
              · linarith only [hk, mass, split, b6b, b1b, b4d, lim, cut0_0_1_1, hi, tot, b5d, b3d.2]
              · linarith only [hk, mass, split, b6c, b1b, lim, b2a, hi, init, light, tot, b3d.2]
              · linarith only [hk, mass, split, b6d, b1b, lim, cut0_0_1_1, cut0_0_0_2, hi, mono.1, top, tot, b3d.2]
              · linarith only [hk, mass, split, b6e, b1b, lim, b2a, cut0_0_1_1, hi, light, tot, b5d, b3d.2]
              · linarith only [hk, mass, split, b1b, b6f, lim, b2a, cut0_0_1_1, hi, top, tot, b5d]
            · linarith only [hk, mass, split, b4d, lim, init, top, bottom, tot, ord.2, b5e]
            · linarith only [hk, mass, split, b1b, cut0_0_1_1, cut0_0_0_2, co1, init, top, tot, b5f, b3d.2]
          · linarith only [hk, mass, split, b0b, b1b, b4e, lim, cut0_0_1_1, hi, mono.1, top, b3d.2]
          · linarith only [hk, mass, split, b4f, b1b, lim, b2a, cut0_0_1_1, hi, mono.1, top, tot, b3d.2]
      · rcases htest1 with b3a|b3b|b3c|b3d
        · rcases htest0 with b4a|b4b|b4c|b4d
          · rcases htest4 with b5a|b5b|b5c|b5d|b5e|b5f
            · linarith only [hk, mass, split, b0b, mono.2.1, cut0_0_0_2, hi, init, top, tot, ord.2, b4a, b5a]
            · linarith only [hk, mass, split, b0b, mono.2.1, cut0_0_0_2, hi, mono.1, light, tot, ord.2, b4a, b5b]
            · linarith only [hk, mass, split, b0b, lim, cut0_0_1_1, hi, light, top, tot, b4a, b5c]
            · linarith only [hk, mass, split, b2b, b0b, mono.2.1, hi, light, top, tot, b4a, b5d]
            · linarith only [hk, mass, split, b0b, lim, cut0_0_1_1, init, top, bottom, tot, ord.2, b5e]
            · linarith only [hk, mass, split, mono.2.1, cut0_0_0_2, hi, init, top, tot, ord.2, b4a, b5f]
          · linarith only [hk, mass, split, b3a, b4b, lim, mono.2.1, co1, mono.1, bottom, tot]
          · linarith only [hk, mass, split, b3a, mono.2.1, b4c.1]
          · rcases htest2 with b5a|b5b|b5c|b5d|b5e|b5f
            · linarith only [hk, mass, split, b2b, b0b, b5a, hi, mono.1, top, tot, ord.2, b4d.2]
            · rcases htest4 with b6a|b6b|b6c|b6d|b6e|b6f
              · linarith only [hk, mass, split, b2b, b0b, lim, mono.2.1, cut0_0_0_2, top, tot, ord.2, b6a, b4d.2]
              · rcases htest3 with b7a|b7b|b7c|b7d|b7e|b7f
                · linarith only [hk, mass, split, b2b, b0b, b3a, b7a, b5b, hi, tot, ord.2, b6b, b4d.2]
                · linarith only [hk, mass, split, b7b, b2b, b5b, cut0_0_0_2, hi, bottom, tot, ord.2, b6b, b4d.2]
                · linarith only [hk, mass, split, b2b, b7c, b5b, lim, co1, init, light, b4d.2]
                · linarith only [hk, mass, split, b2b, b7d, b5b, cut0_0_0_2, co1, tot, lo, b4d.2]
                · linarith only [hk, mass, split, b7e, b2b, b0b, light, tot, ord.2, b6b, b4d.1, b4d.2]
                · linarith only [hk, mass, split, b2b, b0b, b7f, light, top, tot, ord.2, b6b, b4d.2]
              · linarith only [hk, mass, split, b0b, b3a, lim, mono.2.1, hi, mono.1, light, top, tot, b6c]
              · linarith only [hk, mass, split, b2b, b0b, b5b, lim, hi, mono.1, light, tot, b6d, b4d.2]
              · linarith only [hk, mass, split, b0b, b5b, lim, init, top, bottom, tot, ord.2, b6e]
              · linarith only [hk, mass, split, b2b, b0b, cut0_0_1_1, cut0_0_0_2, init, top, tot, ord.2, b6f, b4d.2]
            · linarith only [hk, mass, split, b2b, b0b, lim, mono.2.1, cut0_0_1_1, top, tot, ord.2, b5c]
            · rcases htest4 with b6a|b6b|b6c|b6d|b6e|b6f
              · linarith only [hk, mass, split, b2b, b0b, lim, mono.2.1, cut0_0_0_2, top, tot, ord.2, b6a, b4d.2]
              · linarith only [hk, mass, split, b2b, b0b, b3a, b5d, mono.2.1, hi, light, tot, ord.2, b6b]
              · linarith only [hk, mass, split, b0b, lim, cut0_0_1_1, hi, mono.1, light, top, tot, b6c, b4d.2]
              · linarith only [hk, mass, split, b2b, b0b, b5d, lim, cut0_0_1_1, light, b6d, b4d.2]
              · linarith only [hk, mass, split, b5d, lim, init, top, bottom, tot, ord.2, b6e]
              · linarith only [hk, mass, split, b2b, cut0_0_1_1, cut0_0_0_2, co1, init, top, tot, ord.2, b6f, b4d.2]
            · linarith only [hk, mass, split, b0b, b5e, lim, cut0_0_1_1, cut0_0_0_2, mono.1, top, b4d.2]
            · linarith only [hk, mass, split, b5f, b0b, lim, mono.2.1, mono.1, top, bottom, tot, ord.2, b4d.2]
        · linarith only [hk, mass, split, lim, b3b, mono.2.1, cut0_0_1_1, mono.1, bottom, tot, ord.2]
        · rcases htest0 with b4a|b4b|b4c|b4d
          · rcases htest4 with b5a|b5b|b5c|b5d|b5e|b5f
            · linarith only [hk, mass, split, b0b, mono.2.1, cut0_0_0_2, hi, init, top, tot, ord.2, b4a, b5a]
            · linarith only [hk, mass, split, b0b, mono.2.1, cut0_0_0_2, hi, light, top, tot, ord.2, b4a, b5b]
            · linarith only [hk, mass, split, b0b, cut0_0_1_1, hi, init, light, top, tot, b4a, b5c]
            · linarith only [hk, mass, split, b0b, hi, mono.1, init, light, top, tot, b4a, b5d, b3c.1]
            · linarith only [hk, mass, split, b2b, lim, cut0_0_1_1, init, top, bottom, tot, ord.2, b5e, b3c.1]
            · linarith only [hk, mass, split, mono.2.1, cut0_0_0_2, init, top, bottom, tot, ord.2, b4a, b5f]
          · linarith only [hk, mass, split, b4b, lim, mono.2.1, mono.1, bottom, tot, ord.2, b3c.2]
          · linarith only [hk, mass, split, b0b, mono.2.1, tot, b4c.2]
          · rcases htest2 with b5a|b5b|b5c|b5d|b5e|b5f
            · linarith only [hk, mass, split, b2b, b0b, b5a, hi, mono.1, top, tot, ord.2, b4d.2]
            · rcases htest4 with b6a|b6b|b6c|b6d|b6e|b6f
              · linarith only [hk, mass, split, b2b, b0b, lim, mono.2.1, cut0_0_0_2, top, tot, ord.2, b6a, b4d.2]
              · rcases htest3 with b7a|b7b|b7c|b7d|b7e|b7f
                · linarith only [hk, mass, split, b2b, b0b, b7a, b5b, cut0_0_0_2, hi, tot, ord.2, b6b, b4d.2]
                · linarith only [hk, mass, split, b7b, b2b, b0b, b5b, cut0_0_0_2, hi, tot, ord.2, b6b, b4d.2]
                · linarith only [hk, mass, split, b2b, b0b, b7c, hi, light, tot, ord.2, b6b, b4d.2]
                · linarith only [hk, mass, split, b2b, b0b, b7d, cut0_0_0_2, hi, mono.1, top, tot, b4d.2]
                · linarith only [hk, mass, split, b7e, b2b, b0b, light, tot, ord.2, b6b, b4d.1, b4d.2]
                · linarith only [hk, mass, split, b2b, b0b, b7f, light, top, tot, ord.2, b6b, b4d.2]
              · linarith only [hk, mass, split, b2b, b5b, mono.2.1, light, bottom, tot, ord.2, b6c]
              · linarith only [hk, mass, split, b2b, b0b, b5b, cut0_0_1_1, hi, mono.1, light, tot, b6d, b4d.2]
              · linarith only [hk, mass, split, b0b, lim, cut0_0_1_1, init, top, bottom, tot, ord.2, b6e]
              · linarith only [hk, mass, split, b2b, b5b, cut0_0_0_2, hi, init, top, tot, ord.2, b6f, b4d.2]
            · linarith only [hk, mass, split, b0b, lim, cut0_0_1_1, init, top, tot, b5c]
            · rcases htest4 with b6a|b6b|b6c|b6d|b6e|b6f
              · linarith only [hk, mass, split, b2b, b0b, lim, mono.2.1, cut0_0_0_2, top, tot, ord.2, b6a, b4d.2]
              · linarith only [hk, mass, split, b2b, b0b, b5d, cut0_0_0_2, hi, light, ord.2, b6b, b4d.2]
              · linarith only [hk, mass, split, b0b, b5d, lim, hi, init, tot, b6c]
              · linarith only [hk, mass, split, b2b, b0b, b5d, lim, cut0_0_1_1, light, b6d, b4d.2]
              · linarith only [hk, mass, split, b5d, lim, init, top, bottom, tot, ord.2, b6e]
              · linarith only [hk, mass, split, b2b, cut0_0_1_1, cut0_0_0_2, co1, init, top, tot, ord.2, b6f, b4d.2]
            · linarith only [hk, mass, split, b0b, b5e, lim, cut0_0_1_1, cut0_0_0_2, mono.1, top, b4d.2]
            · linarith only [hk, mass, split, b5f, b2b, b0b, lim, cut0_0_1_1, co1, mono.1, top, tot, b4d.2]
        · linarith only [hk, mass, split, b0b, mono.2.1, tot, b3d.2]

set_option maxHeartbeats 4000000 in
lemma triple_arithmetic_L5 (p : Fin 3 → ℕ) (x : Fin 5 → ℕ) (k t w R W : ℕ) (hk : 0 < k)
    (ord : p 0 ≤ p 1 ∧ p 1 ≤ p 2)
    (lo : k < p 0)
    (tot : p 0+p 1+p 2 = 7*k)
    (bottom : p 2 ≤ t)
    (top : t ≤ w)
    (light : W < 6*k)
    (split : W = t+w)
    (init : k < x 0)
    (mono : x 0 ≤ x 1 ∧ x 1 ≤ x 2 ∧ x 2 ≤ x 3 ∧ x 3 ≤ x 4)
    (_pair : x 3+x 4 < 6*k)
    (mass : R = x 0+x 1+x 2+x 3+x 4)
    (near : 6*k ≤ R ∧ R ≤ 7*k)
    (lim : p 0 ≤ 2*k)
    (co1 : p 1 ≤ p 0+k)
    (_co2 : p 2 ≤ p 1+k)
    (hi : 8*p 2 < 21*k)
    (cut0_0_0_0_1 : 4*x 4 < 7*k)
    (p2x02 : (p 2) ≤ (x 0+x 2) ∨ (x 0+x 2)+7*k ≤ (p 2)+R)
    (p0x4 : (p 0) ≤ (x 4) ∨ (x 4)+7*k ≤ (p 0)+R)
    (htest0 : (p 0+x 0+w) ≤ W ∨ W+p 0 < (p 0+x 0+w)+k ∨
      (p 0+x 0+w)+2*(p 2+x 4+t) < 2*R+W ∨ (p 0+x 0+w)+2*(p 1+x 1+x 2+x 3) < 2*R+W ∨
      R+4*k < (p 2+x 4+t)+2*p 0 ∨ R+4*k < (p 1+x 1+x 2+x 3)+2*p 0)
    (htest1 : (p 0+x 4+t) ≤ W ∨ W+p 0 < (p 0+x 4+t)+k ∨
      (p 0+x 4+t)+(p 2+x 0+x 1+x 3) < R+W ∨ (p 0+x 4+t)+(p 1+x 2+w) < R+W ∨
      R+2*k < (p 2+x 0+x 1+x 3)+p 0 ∨ R+2*k < (p 1+x 2+w)+p 0)
    (htest2 : (p 0+p 1+x 0) ≤ W ∨ W+k < (p 0+p 1+x 0) ∨
      (x 1+x 2+x 3+w) < R ∧ R < (p 2+x 4+t) ∨ (p 2+x 4+t) < R ∧ R < (x 1+x 2+x 3+w))
    (test3 : min (p 0+x 4+w) (min (p 1+x 0+t) (p 2+x 1+x 2+x 3)) < 6*k ∨ max R (W+k) < max (p 0+x 4+w) (max (p 1+x 0+t) (p 2+x 1+x 2+x 3)))
    (test4 : min (p 0+x 2+x 3+x 4) (min (p 1+p 2+x 1) (x 0+t+w)) < 6*k ∨ max R (W+k) < max (p 0+x 2+x 3+x 4) (max (p 1+p 2+x 1) (x 0+t+w)))
    (test5 : 2*min (p 0+x 4+w) (min (p 1+x 0+t) (p 2+x 1+x 2+x 3))+R+W < 2*max (p 0+x 4+w) (max (p 1+x 0+t) (p 2+x 1+x 2+x 3))+11*k)
    (test6 : 2*min (p 0+p 1+x 1+x 2) (min (p 2+x 0+t) (x 3+x 4+w))+R+W < 2*max (p 0+p 1+x 1+x 2) (max (p 2+x 0+t) (x 3+x 4+w))+11*k)
    (test7 : 2*min (p 0+x 0+w) (min (p 1+x 1+x 2+x 3) (p 2+x 4+t))+R+W < 2*max (p 0+x 0+w) (max (p 1+x 1+x 2+x 3) (p 2+x 4+t))+11*k)
    (test8 : 2*min (p 0+x 2+x 3+x 4) (min (p 1+p 2+x 1) (x 0+t+w))+R+W < 2*max (p 0+x 2+x 3+x 4) (max (p 1+p 2+x 1) (x 0+t+w))+11*k) : False := by
  have htest3 := expand_m1 test3
  have htest4 := expand_m1 test4
  have htest5 := expand_dd test5
  have htest6 := expand_dd test6
  have htest7 := expand_dd test7
  have htest8 := expand_dd test8
  rcases p0x4 with b0a|b0b
  · linarith only [hk, mass, split, b0a, tot, cut0_0_0_0_1, hi, ord.2]
  · rcases p2x02 with b1a|b1b
    · rcases htest4 with b2a|b2b|b2c|b2d|b2e|b2f
      · rcases htest3 with b3a|b3b|b3c|b3d|b3e|b3f
        · rcases htest1 with b4a|b4b|b4c|b4d|b4e|b4f
          · linarith only [hk, mass, split, tot, b1a, b3a, b4a, hi, mono.2.2.2, mono.2.2.1, mono.2.1, mono.1, ord.2]
          · linarith only [hk, mass, split, tot, bottom, b3a, b4b, top, ord.2]
          · linarith only [hk, mass, split, tot, b4c, b3a, hi, mono.2.2.2, mono.2.2.1, ord.2]
          · linarith only [hk, mass, split, tot, b4d, hi, near.2, mono.2.2.2, mono.2.2.1, mono.2.1, mono.1]
          · linarith only [hk, mass, split, b1a, b4e, lim, mono.2.2.2, mono.2.2.1, mono.2.1, mono.1]
          · rcases htest0 with b5a|b5b|b5c|b5d|b5e|b5f
            · linarith only [hk, mass, split, tot, b1a, b3a, b5a, hi, mono.2.2.2, mono.2.2.1, top, ord.2]
            · linarith only [hk, mass, split, tot, bottom, b5b, lim, near.2, mono.2.2.2, mono.2.2.1, mono.2.1, mono.1, ord.2]
            · linarith only [hk, mass, split, tot, bottom, b1a, b3a, b4f, b5c, mono.2.2.2, mono.2.2.1, mono.2.1, ord.2]
            · linarith only [hk, mass, split, b5d, tot, bottom, b3a, b4f, hi, mono.2.2.1, mono.2.1, mono.1, top, ord.2]
            · rcases htest2 with b6a|b6b|b6c|b6d
              · linarith only [hk, mass, split, tot, b5e, b1a, b3a, b6a, mono.2.2.2, mono.2.2.1, mono.2.1, mono.1, top, ord.2]
              · linarith only [hk, mass, split, tot, b5e, b1a, b6b, lim, mono.2.2.1, mono.2.1, mono.1, top, ord.2]
              · linarith only [hk, mass, split, b6c.1, b1a, b4f, lim, mono.2.2.1, mono.1, ord.2]
              · linarith only [hk, mass, split, b6d.1, b5e, lim]
            · linarith only [hk, mass, split, b5f, b1a, lim, mono.2.2.2, mono.2.2.1, ord.2]
        · linarith only [hk, mass, split, b3b, tot, bottom, lim, init]
        · linarith only [hk, mass, split, tot, b1a, b3c, lim, mono.2.2.1, mono.2.1, mono.1, ord.2]
        · linarith only [hk, mass, split, tot, b3d.2, bottom, b0b, b2a, lim, mono.2.2.1, mono.2.1, mono.1, ord.2]
        · rcases htest2 with b4a|b4b|b4c|b4d
          · rcases htest0 with b5a|b5b|b5c|b5d|b5e|b5f
            · linarith only [hk, mass, split, b3e.2, b5a, co1, top]
            · linarith only [hk, mass, split, tot, bottom, b5b, b4a, light]
            · linarith only [hk, mass, split, b3e.1, tot, b5c, hi, near.2, mono.2.2.2, mono.2.2.1, mono.2.1, mono.1, ord.2]
            · rcases htest1 with b6a|b6b|b6c|b6d|b6e|b6f
              · linarith only [hk, mass, split, tot, b3e.2, b6a, hi, mono.2.2.2, mono.2.2.1, mono.2.1, mono.1, ord.2]
              · linarith only [hk, mass, split, b3e.1, tot, b1a, b6b, b4a, cut0_0_0_0_1, mono.2.2.1, mono.1, top, ord.2]
              · rcases htest5 with b7a|b7b|b7c|b7d|b7e|b7f
                · linarith only [hk, mass, split, tot, b3e.2, b6c, b7a, hi, mono.2.2.2, mono.2.2.1, mono.2.1, mono.1, light, ord.2]
                · linarith only [hk, mass, split, b3e.1, b7b, tot, b3e.2, b6c, hi, mono.2.2.2, mono.2.2.1, ord.2]
                · linarith only [hk, mass, split, tot, b3e.2, bottom, b6c, b7c, cut0_0_0_0_1, lim, mono.2.2.1, mono.1, top, ord.2]
                · linarith only [hk, mass, split, b3e.1, tot, b3e.2, bottom, b1a, b7d, lim, mono.2.2.2, mono.2.2.1, top, ord.2]
                · linarith only [hk, mass, split, b3e.1, tot, b3e.2, bottom, b7e, b1a, b6c, mono.2.2.1, mono.1, light, ord.2]
                · linarith only [hk, mass, split, tot, b1a, b7f, lim, mono.2.2.2, mono.2.2.1, mono.2.1, mono.1, top, ord.2]
              · linarith only [hk, mass, split, tot, b6d, hi, near.2, mono.2.2.2, mono.2.2.1, mono.2.1, mono.1]
              · linarith only [hk, mass, split, b1a, b6e, lim, mono.2.2.2, mono.2.2.1, mono.2.1, mono.1]
              · linarith only [hk, mass, split, b5d, tot, b3e.2, b1a, b6f, mono.2.2.1, mono.2.1, mono.1, top, ord.2]
            · linarith only [hk, mass, split, tot, b5e, b3e.2, b1a, b4a, mono.2.2.1, mono.2.1, mono.1, top, ord.2]
            · linarith only [hk, mass, split, b5f, b1a, lim, mono.2.2.2, mono.2.2.1, ord.2]
          · linarith only [hk, mass, split, tot, bottom, b4b, lim, near.2, mono.2.2.2, mono.2.2.1, mono.2.1, mono.1, top, ord.2]
          · linarith only [hk, mass, split, b3e.1, b4c.1, b1a, mono.2.2.1, mono.2.1, mono.1, top, ord.2]
          · linarith only [hk, mass, split, b3e.1, b4d.1, mono.2.2.2, mono.2.2.1, mono.2.1, mono.1, ord.2]
        · linarith only [hk, mass, split, b3f.1, b1a, mono.2.2.2, mono.2.2.1]
      · linarith only [hk, mass, split, b2b, tot, lim, mono.1, init]
      · linarith only [hk, mass, split, tot, bottom, b2c, lim, init, top, ord.2]
      · linarith only [hk, mass, split, b2d.1, lim, mono.1, init]
      · linarith only [hk, mass, split, b1a, b2e.1, mono.2.2.2, mono.2.2.1, mono.2.1, mono.1, ord.2]
      · rcases htest2 with b3a|b3b|b3c|b3d
        · rcases htest1 with b4a|b4b|b4c|b4d|b4e|b4f
          · rcases htest3 with b5a|b5b|b5c|b5d|b5e|b5f
            · linarith only [hk, mass, split, tot, b1a, b5a, b4a, co1, mono.2.2.2, mono.2.2.1, mono.2.1, mono.1]
            · linarith only [hk, mass, split, b5b, tot, bottom, lim, init]
            · linarith only [hk, mass, split, tot, b1a, b5c, lim, mono.2.2.1, mono.2.1, mono.1, ord.2]
            · linarith only [hk, mass, split, tot, b5d.2, bottom, b4a, lim, light, ord.2]
            · linarith only [hk, mass, split, b5e.2, b4a, co1, mono.2.2.2, mono.2.2.1, mono.2.1, mono.1]
            · linarith only [hk, mass, split, b5f.1, b1a, mono.2.2.2, mono.2.2.1]
          · linarith only [hk, mass, split, b2f.1, tot, b1a, b4b, b3a, cut0_0_0_0_1, lim, mono.2.2.1, mono.1, top, ord.2]
          · rcases htest3 with b5a|b5b|b5c|b5d|b5e|b5f
            · linarith only [hk, mass, split, tot, b4c, b5a, hi, mono.2.2.2, mono.2.2.1, ord.2]
            · linarith only [hk, mass, split, b5b, tot, bottom, lim, init]
            · linarith only [hk, mass, split, tot, b1a, b5c, lim, mono.2.2.1, mono.2.1, mono.1, ord.2]
            · rcases htest7 with b6a|b6b|b6c|b6d|b6e|b6f
              · linarith only [hk, mass, split, tot, b5d.1, b5d.2, bottom, b4c, b6a, mono.2.2.1, mono.1, init, ord.2]
              · rcases htest5 with b7a|b7b|b7c|b7d|b7e|b7f
                · linarith only [hk, mass, split, tot, b5d.1, b5d.2, bottom, b1a, b7a, lim, mono.2.2.1, mono.2.1, mono.1, ord.2]
                · linarith only [hk, mass, split, b7b, tot, b5d.1, bottom, b1a, b4c, co1, lim, mono.2.2.2, mono.2.2.1, init]
                · linarith only [hk, mass, split, b2f.1, b6b, tot, b1a, b7c, lim, mono.2.2.1, mono.1, init, ord.2]
                · linarith only [hk, mass, split, b2f.1, b6b, tot, b5d.2, b1a, b7d, lim, mono.2.2.1, mono.1, init, ord.2]
                · linarith only [hk, mass, split, b6b, b5d.1, b7e, b0b, cut0_0_0_0_1, lim]
                · linarith only [hk, mass, split, tot, b1a, b7f, lim, mono.2.2.2, mono.2.2.1, mono.2.1, mono.1, top, ord.2]
              · linarith only [hk, mass, split, tot, b5d.2, bottom, b6c, b0b, lim, mono.2.2.1, mono.2.1, mono.1, light, ord.2]
              · linarith only [hk, mass, split, tot, b1a, b4c, b6d, cut0_0_0_0_1, lim, mono.2.2.1, mono.1, light, ord.2]
              · linarith only [hk, mass, split, b6e, tot, b5d.2, bottom, lim, mono.2.2.1, mono.2.1, mono.1, init, light, ord.2]
              · linarith only [hk, mass, split, b6f, tot, bottom, lim, mono.2.2.2, mono.2.2.1, mono.2.1, init, top, ord.2]
            · rcases htest5 with b6a|b6b|b6c|b6d|b6e|b6f
              · linarith only [hk, mass, split, tot, b5e.2, b4c, b6a, hi, mono.2.2.2, mono.2.2.1, mono.2.1, mono.1, light, ord.2]
              · linarith only [hk, mass, split, b5e.1, b6b, tot, b5e.2, b4c, hi, mono.2.2.2, mono.2.2.1, ord.2]
              · linarith only [hk, mass, split, b5e.1, tot, b5e.2, b4c, b6c, hi, mono.2.2.2, mono.2.2.1, mono.2.1, mono.1, ord.2]
              · linarith only [hk, mass, split, b5e.1, tot, b5e.2, b4c, b6d, hi, mono.2.2.2, mono.2.2.1, mono.2.1, mono.1, ord.2]
              · linarith only [hk, mass, split, b5e.1, tot, b5e.2, b6e, b4c, hi, mono.2.2.1, mono.2.1, mono.1, ord.2]
              · linarith only [hk, mass, split, tot, b5e.2, b4c, b6f, hi, mono.2.2.2, mono.2.2.1, mono.2.1, mono.1, top, ord.2]
            · linarith only [hk, mass, split, b5f.1, b1a, mono.2.2.2, mono.2.2.1]
          · linarith only [hk, mass, split, tot, b4d, hi, near.2, mono.2.2.2, mono.2.2.1, mono.2.1, mono.1]
          · linarith only [hk, mass, split, b1a, b4e, lim, mono.2.2.2, mono.2.2.1, mono.2.1, mono.1]
          · rcases htest3 with b5a|b5b|b5c|b5d|b5e|b5f
            · rcases htest0 with b6a|b6b|b6c|b6d|b6e|b6f
              · linarith only [hk, mass, split, tot, b1a, b5a, b6a, co1, mono.2.2.2, mono.2.2.1, top]
              · linarith only [hk, mass, split, tot, bottom, b6b, b3a, light]
              · linarith only [hk, mass, split, tot, bottom, b1a, b5a, b4f, b6c, mono.2.2.2, mono.2.2.1, mono.2.1, ord.2]
              · linarith only [hk, mass, split, b6d, tot, bottom, b5a, b4f, hi, mono.2.2.1, mono.2.1, mono.1, top, ord.2]
              · linarith only [hk, mass, split, tot, b6e, b1a, b5a, b3a, mono.2.2.2, mono.2.2.1, mono.2.1, mono.1, top, ord.2]
              · linarith only [hk, mass, split, b6f, b1a, lim, mono.2.2.2, mono.2.2.1, ord.2]
            · linarith only [hk, mass, split, b5b, tot, bottom, lim, init]
            · linarith only [hk, mass, split, tot, b1a, b5c, lim, mono.2.2.1, mono.2.1, mono.1, ord.2]
            · rcases htest7 with b6a|b6b|b6c|b6d|b6e|b6f
              · linarith only [hk, mass, split, tot, b5d.1, b5d.2, bottom, b1a, b6a, b3a, mono.2.2.1, mono.1, init, ord.2]
              · rcases htest5 with b7a|b7b|b7c|b7d|b7e|b7f
                · linarith only [hk, mass, split, b5d.1, b5d.2, b7a, b3a, cut0_0_0_0_1, near.1]
                · linarith only [hk, mass, split, b7b, tot, b5d.1, b5d.2, bottom, b1a, lim, mono.2.2.1, mono.1, init, ord.2]
                · linarith only [hk, mass, split, b2f.1, b6b, tot, b1a, b7c, lim, mono.2.2.1, mono.1, init, ord.2]
                · linarith only [hk, mass, split, b2f.1, tot, b5d.2, bottom, b7d, lim, init]
                · linarith only [hk, mass, split, b6b, b5d.1, b7e, b0b, cut0_0_0_0_1, lim]
                · linarith only [hk, mass, split, b7f, b0b, lim, mono.2.2.2, mono.2.2.1, mono.2.1, mono.1, top, ord.2]
              · linarith only [hk, mass, split, tot, b5d.2, bottom, b6c, b0b, co1, lim, mono.2.2.1, mono.2.1, mono.1, light]
              · linarith only [hk, mass, split, tot, b5d.2, b1a, b6d, b0b, b4f, cut0_0_0_0_1, lim, mono.2.2.1, mono.2.1, mono.1]
              · linarith only [hk, mass, split, b6e, tot, bottom, b0b, lim, mono.2.2.2, mono.2.2.1, mono.2.1, mono.1, light, ord.2]
              · linarith only [hk, mass, split, b6f, tot, bottom, lim, mono.2.2.2, mono.2.2.1, mono.2.1, init, top, ord.2]
            · rcases htest0 with b6a|b6b|b6c|b6d|b6e|b6f
              · linarith only [hk, mass, split, b5e.2, b6a, co1, top]
              · linarith only [hk, mass, split, tot, bottom, b6b, b3a, light]
              · linarith only [hk, mass, split, tot, b5e.2, bottom, b4f, b6c, lim, mono.2.2.2, mono.2.2.1, mono.2.1, mono.1, ord.2]
              · linarith only [hk, mass, split, b6d, tot, b5e.2, b1a, b4f, mono.2.2.1, mono.2.1, mono.1, top, ord.2]
              · linarith only [hk, mass, split, tot, b6e, b5e.2, b1a, b3a, mono.2.2.1, mono.2.1, mono.1, top, ord.2]
              · linarith only [hk, mass, split, b6f, b1a, lim, mono.2.2.2, mono.2.2.1, ord.2]
            · linarith only [hk, mass, split, b5f.1, b1a, mono.2.2.2, mono.2.2.1]
        · linarith only [hk, mass, split, tot, bottom, b3b, lim, near.2, mono.2.2.2, mono.2.2.1, mono.2.1, mono.1, top, ord.2]
        · rcases htest1 with b4a|b4b|b4c|b4d|b4e|b4f
          · linarith only [hk, mass, split, b2f.1, tot, b3c.1, b4a, hi, mono.2.2.1, mono.2.1, mono.1, light, top, ord.2]
          · linarith only [hk, mass, split, b2f.1, tot, b1a, b4b, cut0_0_0_0_1, lim, mono.2.2.1, mono.2.1, mono.1, top, ord.2]
          · linarith only [hk, mass, split, tot, b3c.1, b4c, cut0_0_0_0_1, hi, near.2, mono.2.2.1, mono.1, ord.2]
          · linarith only [hk, mass, split, tot, b4d, hi, near.2, mono.2.2.2, mono.2.2.1, mono.2.1, mono.1]
          · linarith only [hk, mass, split, b1a, b4e, lim, mono.2.2.2, mono.2.2.1, mono.2.1, mono.1]
          · linarith only [hk, mass, split, b3c.1, b1a, b4f, lim, mono.2.2.1, mono.1, ord.2]
        · rcases htest0 with b4a|b4b|b4c|b4d|b4e|b4f
          · linarith only [hk, mass, split, b3d.1, tot, b1a, b4a, near.2, mono.2.2.2, mono.2.2.1, ord.2]
          · linarith only [hk, mass, split, tot, bottom, b4b, lim, near.2, mono.2.2.2, mono.2.2.1, mono.2.1, mono.1, ord.2]
          · rcases htest3 with b5a|b5b|b5c|b5d|b5e|b5f
            · rcases htest1 with b6a|b6b|b6c|b6d|b6e|b6f
              · linarith only [hk, mass, split, tot, bottom, b5a, b4c, b6a, hi, mono.2.2.2, mono.2.2.1, mono.2.1, mono.1, ord.2]
              · linarith only [hk, mass, split, b3d.2, b6b, init]
              · linarith only [hk, mass, split, tot, b6c, b5a, hi, mono.2.2.2, mono.2.2.1, ord.2]
              · linarith only [hk, mass, split, tot, b6d, hi, near.2, mono.2.2.2, mono.2.2.1, mono.2.1, mono.1]
              · linarith only [hk, mass, split, b1a, b6e, lim, mono.2.2.2, mono.2.2.1, mono.2.1, mono.1]
              · linarith only [hk, mass, split, tot, bottom, b5a, b6f, b4c, hi, mono.2.2.2, mono.2.2.1, mono.2.1, init, ord.2]
            · linarith only [hk, mass, split, b5b, tot, bottom, lim, init]
            · linarith only [hk, mass, split, tot, bottom, b5c, b4c, lim, mono.2.2.1, mono.2.1, mono.1, ord.2]
            · rcases htest7 with b6a|b6b|b6c|b6d|b6e|b6f
              · linarith only [hk, mass, split, tot, b5d.1, b5d.2, bottom, b4c, b6a, lim, init, ord.2]
              · linarith only [hk, mass, split, b6b, tot, b5d.1, bottom, b4c, lim, near.2, init, ord.2]
              · linarith only [hk, mass, split, tot, bottom, b6c, b4c, lim, mono.2.2.2, mono.2.2.1, mono.2.1, mono.1, light, ord.2]
              · linarith only [hk, mass, split, tot, bottom, b6d, b4c, lim, near.2, top, ord.2]
              · linarith only [hk, mass, split, b6e, tot, bottom, lim, near.1, mono.2.2.2, mono.2.2.1, mono.2.1, mono.1, light, ord.2]
              · linarith only [hk, mass, split, b6f, tot, bottom, lim, mono.2.2.2, mono.2.2.1, mono.2.1, init, top, ord.2]
            · linarith only [hk, mass, split, b5e.1, b5e.2, b4c, co1, mono.2.2.2, mono.2.2.1, mono.2.1, mono.1, top, ord.2]
            · linarith only [hk, mass, split, b5f.1, b1a, mono.2.2.2, mono.2.2.1]
          · rcases htest3 with b5a|b5b|b5c|b5d|b5e|b5f
            · rcases htest1 with b6a|b6b|b6c|b6d|b6e|b6f
              · linarith only [hk, mass, split, b4d, tot, b5a, b6a, hi, mono.2.2.2, mono.2.2.1, mono.2.1, mono.1, top, ord.2]
              · linarith only [hk, mass, split, b3d.2, b6b, init]
              · linarith only [hk, mass, split, tot, b6c, b5a, hi, mono.2.2.2, mono.2.2.1, ord.2]
              · linarith only [hk, mass, split, tot, b6d, hi, near.2, mono.2.2.2, mono.2.2.1, mono.2.1, mono.1]
              · linarith only [hk, mass, split, b1a, b6e, lim, mono.2.2.2, mono.2.2.1, mono.2.1, mono.1]
              · linarith only [hk, mass, split, b4d, tot, bottom, b5a, b6f, hi, mono.2.2.1, mono.2.1, mono.1, top, ord.2]
            · linarith only [hk, mass, split, b5b, tot, bottom, lim, init]
            · linarith only [hk, mass, split, b3d.1, tot, bottom, b5c, lim, mono.2.2.1, mono.2.1, mono.1, ord.2]
            · rcases htest7 with b6a|b6b|b6c|b6d|b6e|b6f
              · linarith only [hk, mass, split, b3d.1, b4d, tot, b5d.1, bottom, b6a, lim, init, ord.2]
              · linarith only [hk, mass, split, b3d.1, b2f.1, b6b, tot, b5d.1, b5d.2, bottom, lim, ord.2]
              · linarith only [hk, mass, split, b3d.1, tot, bottom, b6c, lim, mono.2.2.2, mono.2.2.1, mono.2.1, mono.1, light, ord.2]
              · linarith only [hk, mass, split, b3d.1, tot, b5d.1, bottom, b6d, b0b, cut0_0_0_0_1, lim, mono.2.2.1, mono.2.1, mono.1]
              · linarith only [hk, mass, split, b3d.1, b6e, tot, bottom, lim, mono.2.2.2, mono.2.2.1, mono.2.1, mono.1, light, ord.2]
              · linarith only [hk, mass, split, b6f, b4d, tot, bottom, cut0_0_0_0_1, lim, mono.2.2.2, mono.2.2.1, mono.2.1, top, ord.2]
            · linarith only [hk, mass, split, b5e.1, b3d.1, mono.2.2.2, mono.2.2.1, mono.2.1, mono.1, ord.2]
            · linarith only [hk, mass, split, b5f.1, b1a, mono.2.2.2, mono.2.2.1]
          · linarith only [hk, mass, split, b3d.1, b4e, lim]
          · linarith only [hk, mass, split, b4f, b1a, lim, mono.2.2.2, mono.2.2.1, ord.2]
    · rcases htest4 with b2a|b2b|b2c|b2d|b2e|b2f
      · linarith only [hk, mass, split, tot, b1b, b2a, hi, co1, mono.2.1]
      · linarith only [hk, mass, split, b2b, tot, lim, mono.1, init]
      · linarith only [hk, mass, split, tot, bottom, b2c, lim, init, top, ord.2]
      · linarith only [hk, mass, split, b2d.1, lim, mono.1, init]
      · linarith only [hk, mass, split, tot, b2e.1, b0b, mono.2.2.2, mono.2.2.1, mono.2.1]
      · rcases htest3 with b3a|b3b|b3c|b3d|b3e|b3f
        · linarith only [hk, mass, split, b2f.1, tot, b1b, b3a, hi, mono.2.2.2, mono.2.1, top, ord.2]
        · linarith only [hk, mass, split, b3b, tot, bottom, lim, init]
        · linarith only [hk, mass, split, tot, b1b, b3c, b0b, cut0_0_0_0_1, lim, mono.2.1, mono.1, ord.2]
        · rcases htest7 with b4a|b4b|b4c|b4d|b4e|b4f
          · linarith only [hk, mass, split, tot, b3d.1, bottom, b1b, b0b, b4a, lim, mono.2.2.2, mono.2.1, init, ord.2]
          · rcases htest8 with b5a|b5b|b5c|b5d|b5e|b5f
            · linarith only [hk, mass, split, b5a, b2f.1, b1b, hi, co1, mono.2.1, init]
            · linarith only [hk, mass, split, b5b, b4b, b3d.2, b1b, b0b, hi, mono.2.2.1, mono.2.1, mono.1]
            · linarith only [hk, mass, split, b2f.1, tot, b5c, lim, mono.1, init]
            · rcases htest6 with b6a|b6b|b6c|b6d|b6e|b6f
              · linarith only [hk, mass, split, b6a, tot, hi, near.1, mono.2.1, mono.1, init, top]
              · linarith only [hk, mass, split, tot, bottom, b6b, b0b, cut0_0_0_0_1, lim, mono.2.2.2, mono.2.1, mono.1, light]
              · linarith only [hk, mass, split, tot, bottom, b1b, b6c, b5d, lim, init, ord.2]
              · linarith only [hk, mass, split, b6d, b4b, tot, bottom, b0b, cut0_0_0_0_1, lim, mono.2.2.2, init, ord.2]
              · linarith only [hk, mass, split, tot, b1b, b5d, b6e, hi, lim, mono.2.1, mono.1, top]
              · linarith only [hk, mass, split, tot, b1b, b5d, b6f, hi, lim, mono.2.1, mono.1, top]
            · linarith only [hk, mass, split, b5e, b2f.1, lim, near.1, mono.1, init]
            · linarith only [hk, mass, split, b2f.1, b5f, b1b, hi, co1, lim, mono.2.1, mono.1, init]
          · linarith only [hk, mass, split, tot, b3d.2, bottom, b4c, b0b, co1, lim, mono.2.2.1, mono.2.1, mono.1, light]
          · rcases htest6 with b5a|b5b|b5c|b5d|b5e|b5f
            · linarith only [hk, mass, split, b5a, tot, b4d, b0b, hi, lim, mono.2.1, mono.1, top]
            · linarith only [hk, mass, split, tot, bottom, b5b, cut0_0_0_0_1, mono.2.2.2, mono.2.1, mono.1, init, light]
            · linarith only [hk, mass, split, tot, b3d.1, bottom, b5c, b4d, b0b, cut0_0_0_0_1, hi, lim, mono.2.2.1, mono.2.1]
            · linarith only [hk, mass, split, b5d, tot, bottom, b4d, b0b, cut0_0_0_0_1, lim, mono.2.2.2]
            · rcases htest8 with b6a|b6b|b6c|b6d|b6e|b6f
              · linarith only [hk, mass, split, b6a, b2f.1, b1b, hi, co1, mono.2.1, init]
              · linarith only [hk, mass, split, b6b, tot, b3d.2, b1b, b5e, hi, mono.2.2.1, mono.2.1, mono.1, ord.2]
              · linarith only [hk, mass, split, b2f.1, tot, b6c, lim, mono.1, init]
              · linarith only [hk, mass, split, tot, b3d.2, b1b, b0b, b6d, b5e, cut0_0_0_0_1, hi, lim, mono.2.1, mono.1]
              · linarith only [hk, mass, split, b6e, b2f.1, lim, near.1, mono.1, init]
              · linarith only [hk, mass, split, b2f.1, b6f, b1b, hi, co1, lim, mono.2.1, mono.1, init]
            · linarith only [hk, mass, split, b3d.1, b3d.2, b1b, b0b, b5f, hi, lim, near.2, mono.2.1]
          · linarith only [hk, mass, split, b4e, tot, bottom, b1b, lim, mono.2.2.2, mono.2.2.1, mono.2.1, mono.1, light, ord.2]
          · linarith only [hk, mass, split, b4f, b2f.1, tot, bottom, b1b, mono.2.2.2, mono.2.1, init, light, lo, ord.2]
        · linarith only [hk, mass, split, b3e.1, b3e.2, b1b, hi, mono.2.1, mono.1, top, ord.2]
        · rcases htest8 with b4a|b4b|b4c|b4d|b4e|b4f
          · linarith only [hk, mass, split, b4a, b2f.1, tot, b1b, hi, mono.2.1, init, ord.2]
          · rcases htest5 with b5a|b5b|b5c|b5d|b5e|b5f
            · linarith only [hk, mass, split, b4b, b3f.1, tot, b1b, b5a, hi, mono.2.2.2, mono.2.1, top, ord.2]
            · linarith only [hk, mass, split, b4b, b5b, b3f.1, tot, b1b, hi, mono.2.2.2, mono.2.2.1, mono.2.1, top, ord.2]
            · linarith only [hk, mass, split, b3f.1, tot, b3f.2, bottom, b5c, lim, init]
            · linarith only [hk, mass, split, b4b, tot, bottom, b1b, b5d, hi, mono.2.2.2, mono.2.1, init, light, ord.2]
            · linarith only [hk, mass, split, b4b, tot, b3f.2, bottom, b5e, b1b, lim, mono.2.1, top, ord.2]
            · linarith only [hk, mass, split, tot, b3f.2, bottom, b1b, b5f, lim, mono.2.1, mono.1, top, ord.2]
          · linarith only [hk, mass, split, b2f.1, tot, b4c, lim, mono.1, init]
          · linarith only [hk, mass, split, b2f.1, tot, b3f.2, b1b, b4d, hi, lim, mono.2.2.2, mono.1]
          · linarith only [hk, mass, split, b4e, b2f.1, lim, near.1, mono.1, init]
          · linarith only [hk, mass, split, b2f.1, b4f, b1b, hi, co1, lim, mono.2.1, mono.1, init]

set_option maxHeartbeats 4000000 in
lemma triple_arithmetic_M3 (p : Fin 3 → ℕ) (x : Fin 3 → ℕ) (k t w R W : ℕ) (hk : 0 < k)
    (ord : p 0 ≤ p 1 ∧ p 1 ≤ p 2)
    (_lo : k < p 0)
    (tot : p 0+p 1+p 2 = 7*k)
    (bottom : p 2 ≤ t)
    (top : t ≤ w)
    (light : W < 6*k)
    (split : W = t+w)
    (init : k < x 0)
    (mono : x 0 ≤ x 1 ∧ x 1 ≤ x 2)
    (_pair : x 1+x 2 < 6*k)
    (mass : R = x 0+x 1+x 2)
    (near : 6*k ≤ R ∧ R ≤ 7*k)
    (lim : p 0 ≤ 2*k)
    (co1 : p 1 ≤ p 0+k)
    (_co2 : p 2 ≤ p 1+k)
    (base : 21*k ≤ 8*p 2)
    (hi : 3*p 2 < 8*k)
    (cut0_0_5 : 16*x 2 < 63*k)
    (cut0_1_4 : 16*x 1 < 21*k ∨ 16*x 2 < 54*k)
    (cut0_2_3 : 16*x 1 < 33*k ∨ 16*x 2 < 42*k)
    (cut1_1_3 : 16*x 0 < 21*k ∨ 16*x 2 < 42*k)
    (cut1_2_2 : 16*x 0 < 21*k ∨ 16*x 1 < 33*k)
    (p2x01 : (p 2) ≤ (x 0+x 1) ∨ (x 0+x 1)+7*k ≤ (p 2)+R)
    (p0x0 : (p 0) ≤ (x 0) ∨ (x 0)+7*k ≤ (p 0)+R)
    (p1x1 : (p 1) ≤ (x 1) ∨ (x 1)+7*k ≤ (p 1)+R)
    (p2x2 : (p 2) ≤ (x 2) ∨ (x 2)+7*k ≤ (p 2)+R)
    (htest0 : (x 2+w) ≤ W ∨ W+k < (x 2+w) ∨
      (p 1+p 2+x 0) < R ∧ R < (p 0+x 1+t) ∨ (p 0+x 1+t) < R ∧ R < (p 1+p 2+x 0))
    (htest1 : (p 2+x 2) ≤ W ∨ W+k < (p 2+x 2) ∨
      (p 1+x 0+t) < R ∧ R < (p 0+x 1+w) ∨ (p 0+x 1+w) < R ∧ R < (p 1+x 0+t))
    (htest2 : (p 1+x 2) ≤ W ∨ W+k < (p 1+x 2) ∨
      (p 0+x 1+t) < R ∧ R < (p 2+x 0+w) ∨ (p 2+x 0+w) < R ∧ R < (p 0+x 1+t))
    (htest3 : (x 2+w) ≤ W ∨ W+k < (x 2+w) ∨
      (p 2+x 0+t) < R ∧ R < (p 0+p 1+x 1) ∨ (p 0+p 1+x 1) < R ∧ R < (p 2+x 0+t))
    (test4 : min (p 0+p 2+x 1) (min (p 1+x 0+w) (x 2+t)) < 6*k ∨ max R (W+k) < max (p 0+p 2+x 1) (max (p 1+x 0+w) (x 2+t)))
    (test5 : min (p 0+x 1+t) (min (p 1+p 2+x 0) (x 2+w)) < 6*k ∨ max R (W+k) < max (p 0+x 1+t) (max (p 1+p 2+x 0) (x 2+w)))
    (test6 : 2*min (p 0+x 1+t) (min (p 1+p 2+x 0) (x 2+w))+R+W < 2*max (p 0+x 1+t) (max (p 1+p 2+x 0) (x 2+w))+11*k)
    (test7 : 2*min (p 0+p 1+x 1) (min (p 2+x 0+t) (x 2+w))+R+W < 2*max (p 0+p 1+x 1) (max (p 2+x 0+t) (x 2+w))+11*k) : False := by
  have htest4 := expand_m1 test4
  have htest5 := expand_m1 test5
  have htest6 := expand_dd test6
  have htest7 := expand_dd test7
  rcases p2x01 with b0a|b0b
  · rcases cut0_1_4 with b1a|b1b
    · linarith only [hk, mass, split, mono.1, b0a, b1a, base]
    · rcases p0x0 with b2a|b2b
      · rcases cut1_1_3 with b3a|b3b
        · linarith only [hk, mass, split, b3a, hi, b2a, tot, ord.2]
        · rcases p2x2 with b4a|b4b
          · linarith only [hk, mass, split, b4a, b3b, base]
          · rcases cut1_2_2 with b5a|b5b
            · linarith only [hk, mass, split, b5a, hi, b2a, tot, ord.2]
            · linarith only [hk, mass, split, b5b, b4b, mono.1, hi]
      · rcases p1x1 with b3a|b3b
        · rcases cut0_2_3 with b4a|b4b
          · linarith only [hk, mass, split, b4a, hi, b3a, lim, tot]
          · rcases p2x2 with b5a|b5b
            · linarith only [hk, mass, split, b5a, b4b, base]
            · rcases cut1_2_2 with b6a|b6b
              · linarith only [hk, mass, split, b5b, near.2, b6a, hi, mono.2]
              · linarith only [hk, mass, split, b6b, hi, ord.1, b3a, tot]
        · rcases cut0_2_3 with b4a|b4b
          · rcases cut1_1_3 with b5a|b5b
            · rcases htest0 with b6a|b6b|b6c|b6d
              · linarith only [hk, mass, split, b5a, co1, b3b, base, light, tot, b6a, top]
              · linarith only [hk, mass, split, b1b, b6b, base, bottom]
              · rcases htest3 with b7a|b7b|b7c|b7d
                · linarith only [hk, mass, split, b4a, b5a, b2b, b3b, base, light, tot, b7a, top]
                · linarith only [hk, mass, split, b1b, b7b, base, bottom]
                · linarith only [hk, mass, split, b3b, b7c.2, tot, ord.2]
                · rcases htest2 with b8a|b8b|b8c|b8d
                  · rcases htest6 with b9a|b9b|b9c|b9d|b9e|b9f
                    · linarith only [hk, mass, split, b8a, b5a, b9a, lim, light, b6c.1, tot, bottom]
                    · linarith only [hk, mass, split, b9b, b1b, base, init, lim, light, b6c.1, tot, bottom]
                    · linarith only [hk, mass, split, b4a, b1b, b3b, base, lim, tot, b9c, top]
                    · linarith only [hk, mass, split, b1b, b9d, near.1, b3b, base, light, bottom]
                    · rcases htest1 with b10a|b10b|b10c|b10d
                      · rcases htest5 with b11a|b11b|b11c|b11d|b11e|b11f
                        · linarith only [hk, mass, split, b1b, b2b, base, b11a, bottom]
                        · linarith only [hk, mass, split, init, lim, b11b, tot]
                        · linarith only [hk, mass, split, b4a, b5a, b10a, b11c, b3b, base, b6c.1, top]
                        · rcases htest4 with b12a|b12b|b12c|b12d|b12e|b12f
                          · linarith only [hk, mass, split, b12a, b11d.2, base, bottom, top]
                          · linarith only [hk, mass, split, b12b, b1b, b3b, base, bottom, top]
                          · linarith only [hk, mass, split, b4a, b5a, b10a, b3b, b11d.2, base, b12c, tot, top]
                          · linarith only [hk, mass, split, b3b, b12d.1, tot]
                          · linarith only [hk, mass, split, b4a, b5a, b10a, b2b, b3b, b11d.2, base, b12e.2, tot]
                          · linarith only [hk, mass, split, b10a, b12f.2, base, light, top]
                        · linarith only [hk, mass, split, b2b, b11e.1, tot]
                        · linarith only [hk, mass, split, b1b, base, b11f.2, bottom]
                      · linarith only [hk, mass, split, b10b, b1b, base, bottom, top]
                      · rcases htest7 with b11a|b11b|b11c|b11d|b11e|b11f
                        · linarith only [hk, mass, split, b8a, b11a, b5a, hi, b3b, b9e, b10c.1, tot, top]
                        · linarith only [hk, mass, split, b8a, b5a, co1, b3b, b9e, base, b11b, tot, top]
                        · linarith only [hk, mass, split, b4a, b1b, b3b, base, b11c, tot, bottom, ord.2, top]
                        · linarith only [hk, mass, split, b4a, b11d, b3b, b9e, base, tot, bottom, ord.2, top]
                        · linarith only [hk, mass, split, b8a, b4a, b5a, b3b, b7d.1, b11e, b10c.1, top]
                        · rcases htest4 with b12a|b12b|b12c|b12d|b12e|b12f
                          · linarith only [hk, mass, split, b1b, b2b, b12a, base]
                          · linarith only [hk, mass, split, b12b, b3b, b10c.2, init, lim]
                          · linarith only [hk, mass, split, b8a, b4a, b5a, b3b, b9e, b10c.1, b12c, b11f, tot]
                          · linarith only [hk, mass, split, b3b, b12d.1, tot]
                          · linarith only [hk, mass, split, b8a, b4a, b5a, b3b, b9e, b10c.1, b12e.2, b11f, tot]
                          · linarith only [hk, mass, split, b1b, b12f.2, base, bottom, top]
                      · linarith only [hk, mass, split, b6c.2, b10d.1, top]
                    · linarith only [hk, mass, split, b8a, b4a, b5a, b9f, b3b, base, b6c.1, top]
                  · linarith only [hk, mass, split, b1b, b8b, base, bottom, ord.2, top]
                  · linarith only [hk, mass, split, b6c.2, b8c.1]
                  · linarith only [hk, mass, split, b7d.2, b8d.1, top]
              · linarith only [hk, mass, split, b2b, b6d.2, tot]
            · linarith only [hk, mass, split, b4a, b2b, b5b, lim]
          · linarith only [hk, mass, split, near.2, b2b, b3b, b4b, base, tot]
  · linarith only [hk, mass, split, cut0_0_5, hi, b0b]

set_option maxHeartbeats 4000000 in
lemma triple_arithmetic_M4 (p : Fin 3 → ℕ) (x : Fin 4 → ℕ) (k t w R W : ℕ) (hk : 0 < k)
    (ord : p 0 ≤ p 1 ∧ p 1 ≤ p 2)
    (lo : k < p 0)
    (tot : p 0+p 1+p 2 = 7*k)
    (bottom : p 2 ≤ t)
    (top : t ≤ w)
    (light : W < 6*k)
    (split : W = t+w)
    (init : k < x 0)
    (mono : x 0 ≤ x 1 ∧ x 1 ≤ x 2 ∧ x 2 ≤ x 3)
    (_pair : x 2+x 3 < 6*k)
    (mass : R = x 0+x 1+x 2+x 3)
    (near : 6*k ≤ R ∧ R ≤ 7*k)
    (lim : p 0 ≤ 2*k)
    (co1 : p 1 ≤ p 0+k)
    (_co2 : p 2 ≤ p 1+k)
    (base : 21*k ≤ 8*p 2)
    (hi : 3*p 2 < 8*k)
    (cut0_0_1_3 : 16*x 2 < 21*k ∨ 16*x 3 < 42*k)
    (cut0_1_1_2 : 16*x 1 < 21*k ∨ 16*x 3 < 33*k)
    (cut1_1_1_1 : 16*x 0 < 21*k)
    (lx3 : R < 5*k+p 0 ∨ (x 3) ≤ t ∨ R+t ≤ W+(x 3))
    (p2x12 : (p 2) ≤ (x 1+x 2) ∨ (x 1+x 2)+7*k ≤ (p 2)+R)
    (p0x0 : (p 0) ≤ (x 0) ∨ (x 0)+7*k ≤ (p 0)+R)
    (p0x1 : (p 0) ≤ (x 1) ∨ (x 1)+7*k ≤ (p 0)+R)
    (p1x3 : (p 1) ≤ (x 3) ∨ (x 3)+7*k ≤ (p 1)+R)
    (p2x3 : (p 2) ≤ (x 3) ∨ (x 3)+7*k ≤ (p 2)+R)
    (htest0 : (p 0+x 2+x 3) ≤ W ∨ W+p 0 < (p 0+x 2+x 3)+k ∨
      (p 0+x 2+x 3)+(p 2+x 0+t) < R+W ∨ (p 0+x 2+x 3)+(p 1+x 1+w) < R+W ∨
      R+2*k < (p 2+x 0+t)+p 0 ∨ R+2*k < (p 1+x 1+w)+p 0)
    (htest1 : (x 1+x 2+w) ≤ W ∨ W+k < (x 1+x 2+w) ∨
      (p 1+x 0+t) < R ∧ R < (p 0+p 2+x 3) ∨ (p 0+p 2+x 3) < R ∧ R < (p 1+x 0+t))
    (htest2 : (p 0+x 2+x 3) ≤ W ∨ W+k < (p 0+x 2+x 3) ∨
      (p 2+x 0+t) < R ∧ R < (p 1+x 1+w) ∨ (p 1+x 1+w) < R ∧ R < (p 2+x 0+t))
    (test3 : min (p 0+x 3+t) (min (p 1+x 0+w) (p 2+x 1+x 2)) < 6*k ∨ max R (W+k) < max (p 0+x 3+t) (max (p 1+x 0+w) (p 2+x 1+x 2)))
    (test4 : min (p 0+x 2+w) (min (p 1+p 2+x 0) (x 1+x 3+t)) < 6*k ∨ max R (W+k) < max (p 0+x 2+w) (max (p 1+p 2+x 0) (x 1+x 3+t)))
    (test5 : min (p 0+x 2+x 3) (min (p 1+x 1+w) (p 2+x 0+t)) < 6*k ∨ max R (W+k) < max (p 0+x 2+x 3) (max (p 1+x 1+w) (p 2+x 0+t)))
    (test6 : 2*min (p 0+p 2+x 3) (min (p 1+x 0+t) (x 1+x 2+w))+R+W < 2*max (p 0+p 2+x 3) (max (p 1+x 0+t) (x 1+x 2+w))+11*k)
    (test7 : 2*min (p 0+x 2+w) (min (p 1+p 2+x 0) (x 1+x 3+t))+R+W < 2*max (p 0+x 2+w) (max (p 1+p 2+x 0) (x 1+x 3+t))+11*k)
    (test8 : 2*min (p 0+x 0+x 2+t) (min (p 1+p 2+x 1) (x 3+w))+R+W < 2*max (p 0+x 0+x 2+t) (max (p 1+p 2+x 1) (x 3+w))+11*k)
    (test9 : 2*min (p 0+x 2+x 3) (min (p 1+x 1+w) (p 2+x 0+t))+R+W < 2*max (p 0+x 2+x 3) (max (p 1+x 1+w) (p 2+x 0+t))+11*k) : False := by
  have htest3 := expand_m1 test3
  have htest4 := expand_m1 test4
  have htest5 := expand_m1 test5
  have htest6 := expand_dd test6
  have htest7 := expand_dd test7
  have htest8 := expand_dd test8
  have htest9 := expand_dd test9
  rcases p0x0 with b0a|b0b
  · linarith only [hk, mass, split, cut1_1_1_1, hi, ord.2, tot, b0a]
  · rcases p2x12 with b1a|b1b
    · rcases cut0_0_1_3 with b2a|b2b
      · linarith only [hk, mass, split, b2a, b1a, base, mono.2.1]
      · rcases p2x3 with b3a|b3b
        · linarith only [hk, mass, split, b2b, base, b3a]
        · rcases p0x1 with b4a|b4b
          · rcases p1x3 with b5a|b5b
            · linarith only [hk, mass, split, b2b, hi, init, near.2, tot, b4a, mono.2.1, b5a]
            · rcases htest1 with b6a|b6b|b6c|b6d
              · linarith only [hk, mass, split, top, hi, b6a, ord.2, tot, b4a, light, mono.2.1]
              · rcases htest3 with b7a|b7b|b7c|b7d|b7e|b7f
                · linarith only [hk, mass, split, mono.2.2, b7a, b6b, hi, ord.2, bottom, tot, mono.2.1]
                · linarith only [hk, mass, split, top, b7b, lim, init, bottom, tot]
                · linarith only [hk, mass, split, b6b, base, b7c, bottom]
                · linarith only [hk, mass, split, b6b, lim, init, b7d.1]
                · rcases htest7 with b8a|b8b|b8c|b8d|b8e|b8f
                  · linarith only [hk, mass, split, mono.2.2, cut1_1_1_1, b6b, hi, ord.2, bottom, tot, mono.2.1, b8a, b7e.1]
                  · linarith only [hk, mass, split, mono.2.2, b6b, hi, ord.2, init, bottom, tot, mono.2.1, b8b, b7e.1]
                  · linarith only [hk, mass, split, mono.2.2, base, bottom, tot, b4a, light, b8c, b7e.2]
                  · linarith only [hk, mass, split, top, b6b, co1, base, near.2, bottom, tot, mono.2.1, b8d, b7e.2]
                  · linarith only [hk, mass, split, mono.2.2, b6b, base, bottom, tot, b4a, light, b8e, b7e.2]
                  · linarith only [hk, mass, split, mono.2.2, top, cut1_1_1_1, b6b, ord.2, bottom, tot, b4a, mono.2.1, b8f]
                · linarith only [hk, mass, split, mono.2.2, b6b, hi, init, bottom, mono.2.1, b7f.1]
              · linarith only [hk, mass, split, b5b, tot, b6c.2]
              · rcases htest4 with b7a|b7b|b7c|b7d|b7e|b7f
                · linarith only [hk, mass, split, top, b7a, co1, b0b, b4a, mono.2.1, b6d.2]
                · linarith only [hk, mass, split, lim, init, b7b, tot]
                · linarith only [hk, mass, split, b7c, mono.2.2, co1, bottom, tot, b4a, mono.2.1]
                · linarith only [hk, mass, split, mono.2.2, co1, b4a, mono.2.1, b6d.2, b7d.2]
                · linarith only [hk, mass, split, b0b, tot, b7e.1]
                · linarith only [hk, mass, split, top, co1, b4a, mono.2.1, b6d.2, b7f.2]
          · rcases p1x3 with b5a|b5b
            · rcases cut0_1_1_2 with b6a|b6b
              · rcases htest4 with b7a|b7b|b7c|b7d|b7e|b7f
                · linarith only [hk, mass, split, top, cut1_1_1_1, b7a, b6a, hi, co1, bottom, tot, b3b]
                · linarith only [hk, mass, split, lim, init, b7b, tot]
                · linarith only [hk, mass, split, b7c, mono.1, lim, init, bottom, tot, b5a]
                · rcases htest5 with b8a|b8b|b8c|b8d|b8e|b8f
                  · linarith only [hk, mass, split, cut1_1_1_1, b6a, hi, b8a, tot, b3b, b5a]
                  · linarith only [hk, mass, split, top, b8b, mono.1, lim, init, bottom, tot]
                  · linarith only [hk, mass, split, base, init, bottom, b8c]
                  · linarith only [hk, mass, split, mono.1, lim, init, b8d.1]
                  · rcases htest6 with b9a|b9b|b9c|b9d|b9e|b9f
                    · linarith only [hk, mass, split, top, cut1_1_1_1, b9a, lo, tot, b3b, b5a]
                    · linarith only [hk, mass, split, mono.2.2, b6a, base, init, bottom, tot, light, b5a, b9b]
                    · rcases htest9 with b10a|b10b|b10c|b10d|b10e|b10f
                      · linarith only [hk, mass, split, b6a, bottom, b3b, b5a, b9c, b10a, b8e.2]
                      · linarith only [hk, mass, split, cut1_1_1_1, b6a, hi, tot, b3b, b5a, b10b, b8e.1, b8e.2]
                      · linarith only [hk, mass, split, lim, init, bottom, b3b, b5a, b10c, b8e.1, b8e.2]
                      · linarith only [hk, mass, split, top, mono.1, lim, b0b, bottom, tot, b10d, b8e.2]
                      · linarith only [hk, mass, split, base, init, bottom, tot, b10e, b8e.1, b8e.2]
                      · linarith only [hk, mass, split, b6a, base, init, bottom, tot, light, b3b, b5a, b9c, b10f]
                    · linarith only [hk, mass, split, lim, init, near.2, bottom, tot, light, b5a, b9d]
                    · rcases htest7 with b10a|b10b|b10c|b10d|b10e|b10f
                      · linarith only [hk, mass, split, cut1_1_1_1, b6a, hi, bottom, b3b, b5a, b9e, b10a, b7d.1, b8e.1]
                      · linarith only [hk, mass, split, top, b2b, cut1_1_1_1, b6a, hi, co1, bottom, tot, b3b, b10b]
                      · rcases htest9 with b11a|b11b|b11c|b11d|b11e|b11f
                        · linarith only [hk, mass, split, b6a, lim, bottom, tot, b3b, b5a, b9e, b10c, b11a, b8e.2]
                        · linarith only [hk, mass, split, hi, lim, tot, b3b, b5a, b10c, b11b]
                        · linarith only [hk, mass, split, lim, init, bottom, b3b, b5a, b11c, b8e.1, b8e.2]
                        · linarith only [hk, mass, split, cut1_1_1_1, b6a, hi, bottom, b3b, b5a, b11d, b8e.1, b8e.2]
                        · linarith only [hk, mass, split, base, init, bottom, tot, b11e, b8e.1, b8e.2]
                        · linarith only [hk, mass, split, b6a, bottom, tot, b3b, b5a, b9e, b11f, b8e.1]
                      · linarith only [hk, mass, split, top, b6a, hi, lim, init, tot, light, b3b, b10d, b8e.1]
                      · linarith only [hk, mass, split, lim, bottom, b3b, b5a, b10e, b9e, b8e.1, b8e.2]
                      · linarith only [hk, mass, split, mono.1, lim, init, bottom, tot, b5a, b10f, b7d.1, b7d.2]
                    · linarith only [hk, mass, split, b6a, hi, mono.1, tot, b3b, b5a, b9f, b7d.2, b8e.1]
                  · rcases htest7 with b9a|b9b|b9c|b9d|b9e|b9f
                    · linarith only [hk, mass, split, hi, mono.1, lim, bottom, tot, b3b, b5a, b9a, b7d.1]
                    · linarith only [hk, mass, split, top, lim, base, init, bottom, b9b, b7d.1, b7d.2]
                    · linarith only [hk, mass, split, top, hi, mono.1, lim, tot, b3b, b5a, b9c, b8f.1, b8f.2]
                    · linarith only [hk, mass, split, top, b6a, hi, lim, tot, b3b, b9d, b8f.1, b8f.2]
                    · linarith only [hk, mass, split, top, hi, mono.1, lim, tot, b3b, b5a, b9e, b8f.1, b8f.2]
                    · linarith only [hk, mass, split, hi, mono.1, lim, tot, b3b, b5a, b9f, b7d.1, b7d.2, b8f.1]
                · linarith only [hk, mass, split, cut1_1_1_1, hi, b3b, b5a, b7e.1]
                · linarith only [hk, mass, split, top, b6a, hi, light, b3b, b7f.1]
              · linarith only [hk, mass, split, hi, lim, tot, b6b, b5a]
            · rcases cut0_1_1_2 with b6a|b6b
              · rcases htest1 with b7a|b7b|b7c|b7d
                · linarith only [hk, mass, split, top, cut1_1_1_1, b5b, b7a, ord.2, co1, tot, light]
                · rcases htest3 with b8a|b8b|b8c|b8d|b8e|b8f
                  · linarith only [hk, mass, split, mono.2.2, b8a, b7b, base, b4b, near.2, bottom]
                  · linarith only [hk, mass, split, top, b8b, lim, init, bottom, tot]
                  · linarith only [hk, mass, split, b7b, base, b8c, bottom]
                  · linarith only [hk, mass, split, b7b, lim, init, b8d.1]
                  · rcases htest6 with b9a|b9b|b9c|b9d|b9e|b9f
                    · linarith only [hk, mass, split, mono.2.2, b6a, b9a, b7b, ord.2, base, near.2, bottom, tot, b8e.1]
                    · linarith only [hk, mass, split, mono.2.2, b6a, b7b, ord.2, base, init, bottom, tot, light, b9b]
                    · linarith only [hk, mass, split, lim, bottom, b3b, b9c, b8e.1, b8e.2]
                    · linarith only [hk, mass, split, mono.2.2, b6a, co1, base, bottom, tot, light, b9d, b8e.2]
                    · linarith only [hk, mass, split, mono.2.2, top, b6a, b7b, base, init, bottom, tot, b9e, b8e.1]
                    · linarith only [hk, mass, split, mono.2.2, top, cut1_1_1_1, b6a, b7b, ord.2, base, bottom, b9f]
                  · linarith only [hk, mass, split, mono.2.2, b6a, hi, b3b, b8f.1]
                · linarith only [hk, mass, split, b5b, tot, b7c.2]
                · rcases htest2 with b8a|b8b|b8c|b8d
                  · rcases htest4 with b9a|b9b|b9c|b9d|b9e|b9f
                    · linarith only [hk, mass, split, top, cut1_1_1_1, b9a, b6a, hi, ord.2, b0b, tot, b7d.1, b7d.2]
                    · linarith only [hk, mass, split, lim, init, b9b, tot]
                    · rcases htest6 with b10a|b10b|b10c|b10d|b10e|b10f
                      · linarith only [hk, mass, split, b9c, mono.2.2, cut1_1_1_1, b6a, b10a, ord.2, base, b0b, b8a, tot]
                      · linarith only [hk, mass, split, mono.2.2, b6a, ord.2, lim, init, b0b, bottom, tot, light, b10b]
                      · linarith only [hk, mass, split, b9c, mono.2.2, top, b5b, lim, bottom, b3b, b10c, b7d.2]
                      · linarith only [hk, mass, split, b9c, mono.2.2, b6a, ord.2, base, bottom, tot, light, b10d, b7d.1]
                      · linarith only [hk, mass, split, b9c, b5b, lim, b0b, b8a, tot, b10e, b7d.2]
                      · linarith only [hk, mass, split, b9c, mono.2.2, cut1_1_1_1, b6a, b5b, base, b0b, b8a, tot, b10f]
                    · rcases htest6 with b10a|b10b|b10c|b10d|b10e|b10f
                      · linarith only [hk, mass, split, mono.2.2, top, cut1_1_1_1, b6a, b10a, co1, base, b0b, tot]
                      · linarith only [hk, mass, split, mono.2.2, b6a, ord.2, lim, init, b0b, bottom, tot, light, b10b]
                      · linarith only [hk, mass, split, mono.2.2, top, base, bottom, b10c, b7d.1, b7d.2, b9d.2]
                      · linarith only [hk, mass, split, mono.2.2, b6a, co1, base, b8a, bottom, tot, light, b10d, b7d.1]
                      · linarith only [hk, mass, split, b5b, lim, b0b, b8a, tot, b10e, b7d.2, b9d.2]
                      · linarith only [hk, mass, split, mono.2.2, cut1_1_1_1, b6a, base, b0b, b8a, tot, b10f, b7d.1, b9d.2]
                    · linarith only [hk, mass, split, b0b, tot, b9e.1]
                    · linarith only [hk, mass, split, top, b6a, hi, ord.2, tot, light, b7d.1, b9f.1]
                  · linarith only [hk, mass, split, top, mono.1, ord.2, lim, b8b, b4b, init, tot, b7d.2]
                  · linarith only [hk, mass, split, ord.2, b7d.2, b8c.1]
                  · linarith only [hk, mass, split, top, mono.1, b7d.2, b8d.1]
              · rcases htest1 with b7a|b7b|b7c|b7d
                · linarith only [hk, mass, split, top, cut1_1_1_1, b5b, b7a, co1, base, tot, light]
                · rcases htest3 with b8a|b8b|b8c|b8d|b8e|b8f
                  · linarith only [hk, mass, split, mono.2.2, b8a, b7b, base, b4b, near.2, bottom]
                  · linarith only [hk, mass, split, top, b8b, lim, init, bottom, tot]
                  · linarith only [hk, mass, split, b7b, base, b8c, bottom]
                  · linarith only [hk, mass, split, b7b, lim, init, b8d.1]
                  · rcases htest6 with b9a|b9b|b9c|b9d|b9e|b9f
                    · linarith only [hk, mass, split, mono.2.2, cut1_1_1_1, b9a, b7b, ord.2, b4b, bottom, b8e.1]
                    · linarith only [hk, mass, split, mono.2.2, ord.2, base, b4b, init, bottom, tot, light, mono.2.1, b9b]
                    · linarith only [hk, mass, split, lim, bottom, b3b, b9c, b8e.1, b8e.2]
                    · linarith only [hk, mass, split, mono.2.2, base, b4b, bottom, tot, light, b9d, b8e.1, b8e.2]
                    · linarith only [hk, mass, split, mono.2.2, b7b, base, b4b, bottom, tot, b9e, b8e.1]
                    · linarith only [hk, mass, split, mono.2.2, cut1_1_1_1, b7b, ord.2, base, b4b, bottom, tot, b9f, b8e.1]
                  · linarith only [hk, mass, split, mono.2.2, b7b, lim, b4b, init, near.2, bottom, b8f.1]
                · linarith only [hk, mass, split, b5b, tot, b7c.2]
                · rcases htest2 with b8a|b8b|b8c|b8d
                  · rcases htest6 with b9a|b9b|b9c|b9d|b9e|b9f
                    · linarith only [hk, mass, split, mono.2.2, top, cut1_1_1_1, b9a, mono.1, ord.2, b4b]
                    · linarith only [hk, mass, split, mono.2.2, cut1_1_1_1, ord.2, base, b4b, bottom, light, b9b, b7d.2]
                    · linarith only [hk, mass, split, mono.2.2, top, cut1_1_1_1, mono.1, b5b, ord.2, b4b, tot, b9c, b7d.2]
                    · linarith only [hk, mass, split, mono.2.2, lim, base, b4b, init, b0b, tot, light, b9d, b7d.2]
                    · linarith only [hk, mass, split, top, cut1_1_1_1, b5b, base, b4b, b0b, b8a, tot, b6b, b9e]
                    · rcases htest4 with b10a|b10b|b10c|b10d|b10e|b10f
                      · linarith only [hk, mass, split, top, cut1_1_1_1, b10a, b4b, b8a, b6b]
                      · linarith only [hk, mass, split, lim, init, b10b, tot]
                      · linarith only [hk, mass, split, b10c, mono.2.2, cut1_1_1_1, mono.1, base, b4b, b8a, tot, b9f, b7d.1]
                      · linarith only [hk, mass, split, mono.2.2, cut1_1_1_1, mono.1, base, b4b, b8a, tot, b9f, b7d.1, b10d.2]
                      · linarith only [hk, mass, split, b0b, tot, b10e.1]
                      · linarith only [hk, mass, split, top, base, b4b, tot, b6b, mono.2.1, b10f.1, b7d.2, b10f.2]
                  · linarith only [hk, mass, split, top, mono.1, ord.2, lim, b8b, b4b, init, tot, b7d.2]
                  · linarith only [hk, mass, split, ord.2, b7d.2, b8c.1]
                  · linarith only [hk, mass, split, top, mono.1, b7d.2, b8d.1]
    · rcases cut0_1_1_2 with b2a|b2b
      · rcases htest5 with b3a|b3b|b3c|b3d|b3e|b3f
        · linarith only [hk, mass, split, hi, mono.1, co1, b1b, b3a, tot, mono.2.1]
        · linarith only [hk, mass, split, top, b3b, mono.1, lim, init, bottom, tot]
        · linarith only [hk, mass, split, base, init, bottom, b3c]
        · linarith only [hk, mass, split, mono.1, lim, init, b3d.1]
        · rcases lx3 with b4a|b4b|b4c
          · rcases htest8 with b5a|b5b|b5c|b5d|b5e|b5f
            · linarith only [hk, mass, split, top, mono.1, ord.2, co1, b1b, init, bottom, tot, mono.2.1, b5a]
            · linarith only [hk, mass, split, ord.2, base, init, b4a, bottom, tot, light, mono.2.1, b5b, b3e.2]
            · linarith only [hk, mass, split, mono.1, b1b, lim, b5c, b3e.1, b3e.2]
            · linarith only [hk, mass, split, mono.1, base, init, b4a, bottom, tot, light, mono.2.1, b5d, b3e.2]
            · rcases htest0 with b6a|b6b|b6c|b6d|b6e|b6f
              · linarith only [hk, mass, split, hi, mono.1, ord.2, b1b, b6a, tot, light, mono.2.1]
              · linarith only [hk, mass, split, ord.2, init, b6b, bottom, b3e.1]
              · linarith only [hk, mass, split, b6c, cut1_1_1_1, hi, b1b, b4a, light, mono.2.1, b5e]
              · linarith only [hk, mass, split, top, cut1_1_1_1, hi, b6d, tot, light]
              · linarith only [hk, mass, split, cut1_1_1_1, hi, ord.2, b1b, bottom, tot, b6e, mono.2.1, b3e.2]
              · linarith only [hk, mass, split, b6f, hi, mono.1, b1b, lim, tot, light, mono.2.1, b5e]
            · linarith only [hk, mass, split, top, hi, mono.1, ord.2, b1b, bottom, mono.2.1, b5f, b3e.1]
          · linarith only [hk, mass, split, top, cut1_1_1_1, hi, b1b, b4b, light]
          · rcases htest8 with b5a|b5b|b5c|b5d|b5e|b5f
            · linarith only [hk, mass, split, b4c, hi, mono.1, ord.2, b1b, init, bottom, tot, mono.2.1, b5a]
            · linarith only [hk, mass, split, mono.1, ord.2, init, near.2, bottom, tot, light, mono.2.1, b5b]
            · linarith only [hk, mass, split, b4c, cut1_1_1_1, b1b, base, bottom, tot, b5c, b3e.2]
            · rcases htest9 with b6a|b6b|b6c|b6d|b6e|b6f
              · linarith only [hk, mass, split, ord.2, base, init, bottom, tot, light, mono.2.1, b5d, b6a, b3e.2]
              · linarith only [hk, mass, split, ord.2, base, init, bottom, tot, light, mono.2.1, b5d, b6b, b3e.2]
              · linarith only [hk, mass, split, ord.2, base, init, bottom, tot, mono.2.1, b5d, b6c, b3e.1, b3e.2]
              · linarith only [hk, mass, split, ord.2, base, init, bottom, mono.2.1, b5d, b6d, b3e.1, b3e.2]
              · linarith only [hk, mass, split, base, init, bottom, tot, b6e, b3e.1, b3e.2]
              · linarith only [hk, mass, split, mono.1, base, init, bottom, light, mono.2.1, b5d, b6f]
            · linarith only [hk, mass, split, b4c, top, hi, mono.1, b1b, lim, init, mono.2.1, b5e]
            · linarith only [hk, mass, split, b4c, hi, mono.1, co1, b1b, init, bottom, tot, mono.2.1, b5f]
        · linarith only [hk, mass, split, top, hi, mono.1, b1b, mono.2.1, b3f.1, b3f.2]
      · linarith only [hk, mass, split, cut1_1_1_1, hi, b1b, b2b]

set_option maxHeartbeats 4000000 in
lemma triple_arithmetic_M5 (p : Fin 3 → ℕ) (x : Fin 5 → ℕ) (k t w R W : ℕ) (hk : 0 < k)
    (_ord : p 0 ≤ p 1 ∧ p 1 ≤ p 2)
    (_lo : k < p 0)
    (tot : p 0+p 1+p 2 = 7*k)
    (bottom : p 2 ≤ t)
    (top : t ≤ w)
    (light : W < 6*k)
    (split : W = t+w)
    (init : k < x 0)
    (mono : x 0 ≤ x 1 ∧ x 1 ≤ x 2 ∧ x 2 ≤ x 3 ∧ x 3 ≤ x 4)
    (_pair : x 3+x 4 < 6*k)
    (mass : R = x 0+x 1+x 2+x 3+x 4)
    (near : 6*k ≤ R ∧ R ≤ 7*k)
    (lim : p 0 ≤ 2*k)
    (co1 : p 1 ≤ p 0+k)
    (_co2 : p 2 ≤ p 1+k)
    (base : 21*k ≤ 8*p 2)
    (hi : 3*p 2 < 8*k)
    (cut0_0_0_0_3 : 16*x 4 < 42*k)
    (cut0_0_1_1_1 : 16*x 2 < 21*k)
    (lx012 : R < 5*k+p 0 ∨ (x 0+x 1+x 2) ≤ t ∨ R+t ≤ W+(x 0+x 1+x 2))
    (p2x12 : (p 2) ≤ (x 1+x 2) ∨ (x 1+x 2)+7*k ≤ (p 2)+R)
    (htest0 : (x 3+x 4+w) ≤ W ∨ W+k < (x 3+x 4+w) ∨
      (p 2+x 0+t) < R ∧ R < (p 0+p 1+x 1+x 2) ∨ (p 0+p 1+x 1+x 2) < R ∧ R < (p 2+x 0+t))
    (test1 : 2*min (p 0+p 1+x 1+x 2) (min (p 2+x 0+t) (x 3+x 4+w))+R+W < 2*max (p 0+p 1+x 1+x 2) (max (p 2+x 0+t) (x 3+x 4+w))+11*k)
    (test2 : 2*min (p 0+p 2+x 0+x 2) (min (p 1+x 3+t) (x 1+x 4+w))+R+W < 2*max (p 0+p 2+x 0+x 2) (max (p 1+x 3+t) (x 1+x 4+w))+11*k) : False := by
  have htest1 := expand_dd test1
  have htest2 := expand_dd test2
  rcases p2x12 with b0a|b0b
  · linarith only [hk, mass, split, cut0_0_1_1_1, mono.2.1, b0a, base]
  · rcases lx012 with b1a|b1b|b1c
    · rcases htest0 with b2a|b2b|b2c|b2d
      · linarith only [hk, mass, split, cut0_0_1_1_1, b2a, mono.2.1, hi, mono.1, top, light, b0b]
      · rcases htest1 with b3a|b3b|b3c|b3d|b3e|b3f
        · linarith only [hk, mass, split, tot, mono.2.1, bottom, hi, mono.1, init, top, b3a, b2b]
        · linarith only [hk, mass, split, tot, b3b, mono.2.1, near.2, bottom, mono.1, init, light]
        · linarith only [hk, mass, split, tot, b3c, bottom, init, top, base, lim, b1a, b2b]
        · rcases htest2 with b4a|b4b|b4c|b4d|b4e|b4f
          · linarith only [hk, mass, split, tot, b4a, mono.2.1, mono.2.2.2, bottom, mono.1, init, base, co1, b1a, b3d]
          · linarith only [hk, mass, split, mono.2.2.1, b4b, mono.2.1, bottom, mono.1, init, base, b1a, light, b3d]
          · linarith only [hk, mass, split, tot, b4c, cut0_0_0_0_3, mono.2.1, bottom, mono.1, init, base, lim, light, b3d]
          · linarith only [hk, mass, split, tot, cut0_0_0_0_3, mono.2.1, bottom, mono.1, init, b4d, base, lim, light, b3d]
          · linarith only [hk, mass, split, b4e, mono.2.1, mono.2.2.2, bottom, mono.1, init, top, base, lim, b3d]
          · linarith only [hk, mass, split, tot, b4f, mono.2.1, mono.2.2.2, bottom, mono.1, init, base, b1a, b3d]
        · linarith only [hk, mass, split, cut0_0_1_1_1, tot, mono.2.1, bottom, b3e, init, top, base, b2b]
        · linarith only [hk, mass, split, mono.2.1, bottom, mono.1, init, top, base, b2b, b3f]
      · linarith only [hk, mass, split, tot, b2c.2, b0b]
      · rcases htest1 with b3a|b3b|b3c|b3d|b3e|b3f
        · linarith only [hk, mass, split, tot, mono.2.1, hi, mono.1, init, top, near.1, b3a]
        · linarith only [hk, mass, split, tot, b2d.2, b3b, mono.2.1, hi, mono.1, init, light, b2d.1]
        · linarith only [hk, mass, split, tot, b2d.2, b3c, mono.2.1, hi, mono.1, init, top, b2d.1]
        · linarith only [hk, mass, split, tot, b2d.2, mono.2.1, hi, mono.1, init, light, b3d, b2d.1]
        · linarith only [hk, mass, split, tot, b2d.2, mono.2.1, hi, b3e, mono.1, top, b2d.1]
        · linarith only [hk, mass, split, b2d.2, mono.2.1, hi, mono.1, top, b0b, b3f]
    · linarith only [hk, mass, split, mono.2.1, b1b, mono.1, init, top, light]
    · rcases htest0 with b2a|b2b|b2c|b2d
      · linarith only [hk, mass, split, cut0_0_1_1_1, b2a, mono.2.1, b1c, hi, mono.1, light, b0b]
      · linarith only [hk, mass, split, b1c, bottom, base, light, b2b]
      · linarith only [hk, mass, split, tot, b2c.2, b0b]
      · linarith only [hk, mass, split, b2d.2, mono.2.1, b1c, hi, mono.1, light, b0b]

set_option maxHeartbeats 4000000 in
lemma triple_arithmetic_M6 (p : Fin 3 → ℕ) (x : Fin 6 → ℕ) (k t w R W : ℕ) (hk : 0 < k)
    (ord : p 0 ≤ p 1 ∧ p 1 ≤ p 2)
    (lo : k < p 0)
    (tot : p 0+p 1+p 2 = 7*k)
    (bottom : p 2 ≤ t)
    (top : t ≤ w)
    (light : W < 6*k)
    (split : W = t+w)
    (init : k < x 0)
    (mono : x 0 ≤ x 1 ∧ x 1 ≤ x 2 ∧ x 2 ≤ x 3 ∧ x 3 ≤ x 4 ∧ x 4 ≤ x 5)
    (_pair : x 4+x 5 < 6*k)
    (mass : R = x 0+x 1+x 2+x 3+x 4+x 5)
    (near : 6*k ≤ R ∧ R ≤ 7*k)
    (lim : p 0 ≤ 2*k)
    (co1 : p 1 ≤ p 0+k)
    (_co2 : p 2 ≤ p 1+k)
    (base : 21*k ≤ 8*p 2)
    (hi : 3*p 2 < 8*k)
    (p1x23 : (p 1) ≤ (x 2+x 3) ∨ (x 2+x 3)+7*k ≤ (p 1)+R)
    (p2x35 : (p 2) ≤ (x 3+x 5) ∨ (x 3+x 5)+7*k ≤ (p 2)+R)
    (htest0 : (p 2+x 1+x 2+x 5) ≤ W ∨ W+p 0 < (p 2+x 1+x 2+x 5)+k ∨
      (p 2+x 1+x 2+x 5)+(p 0+p 1+x 3+x 4) < R+W ∨ (p 2+x 1+x 2+x 5)+(x 0+t+w) < R+W ∨
      R+2*k < (p 0+p 1+x 3+x 4)+p 0 ∨ R+2*k < (x 0+t+w)+p 0)
    (test1 : min (p 0+p 1+x 3+x 4) (min (p 2+x 1+x 2+x 5) (x 0+t+w)) < 6*k ∨ max R (W+k) < max (p 0+p 1+x 3+x 4) (max (p 2+x 1+x 2+x 5) (x 0+t+w)))
    (test2 : 2*min (p 0+p 2+x 1+x 2) (min (p 1+x 5+t) (x 0+x 3+x 4+w))+R+W < 2*max (p 0+p 2+x 1+x 2) (max (p 1+x 5+t) (x 0+x 3+x 4+w))+11*k)
    (test3 : 2*min (p 0+p 1+x 3+x 4) (min (p 2+x 1+x 2+x 5) (x 0+t+w))+R+W < 2*max (p 0+p 1+x 3+x 4) (max (p 2+x 1+x 2+x 5) (x 0+t+w))+11*k) : False := by
  have htest1 := expand_m1 test1
  have htest2 := expand_dd test2
  have htest3 := expand_dd test3
  rcases p1x23 with b0a|b0b
  · rcases htest1 with b1a|b1b|b1c|b1d|b1e|b1f
    · linarith only [hk, mass, split, mono.2.2.1, hi, mono.2.2.2.1, tot, b1a, b0a, lim]
    · linarith only [hk, mass, split, mono.1, mono.2.2.2.1, init, tot, b1b, b0a, lim, mono.2.2.2.2]
    · linarith only [hk, mass, split, base, init, bottom, b1c, top]
    · linarith only [hk, mass, split, mono.1, mono.2.2.2.1, init, b1d.1, b0a, lim, mono.2.2.2.2]
    · linarith only [hk, mass, split, mono.2.2.1, mono.2.2.2.1, init, tot, bottom, near.2, b1e.2, b0a, lim, top]
    · rcases htest2 with b2a|b2b|b2c|b2d|b2e|b2f
      · linarith only [hk, mass, split, mono.1, mono.2.2.2.1, init, tot, b1f.1, b2a, b0a, light, top]
      · linarith only [hk, mass, split, mono.1, hi, mono.2.2.2.1, init, tot, bottom, b1f.1, b0a, b2b, lim, mono.2.2.2.2, light]
      · linarith only [hk, mass, split, mono.2.2.1, hi, mono.2.2.2.1, init, tot, bottom, b1f.1, b0a, b2c, lim, mono.2.2.2.2]
      · linarith only [hk, mass, split, mono.1, base, mono.2.2.1, mono.2.2.2.1, init, tot, bottom, b2d, lim, mono.2.2.2.2, mono.2.1, light]
      · linarith only [hk, mass, split, mono.1, mono.2.2.1, hi, mono.2.2.2.1, init, tot, b1f.1, b0a, b2e, lim, mono.2.2.2.2, top]
      · linarith only [hk, mass, split, mono.1, mono.2.2.1, hi, mono.2.2.2.1, init, tot, bottom, near.2, b0a, b2f, lim, top]
  · rcases p2x35 with b1a|b1b
    · rcases htest1 with b2a|b2b|b2c|b2d|b2e|b2f
      · linarith only [hk, mass, split, mono.1, mono.2.2.1, hi, mono.2.2.2.1, init, tot, b2a, mono.2.1]
      · rcases htest2 with b3a|b3b|b3c|b3d|b3e|b3f
        · linarith only [hk, mass, split, mono.1, mono.2.2.1, mono.2.2.2.1, init, tot, b3a, ord.2, b2b, co1, mono.2.1, top]
        · linarith only [hk, mass, split, mono.1, mono.2.2.2.1, init, tot, bottom, ord.2, b2b, b3b, lim, mono.2.2.2.2, mono.2.1, light]
        · linarith only [hk, mass, split, base, mono.2.2.2.1, init, tot, bottom, b2b, b1a, b3c, lim, mono.2.2.2.2, top]
        · linarith only [hk, mass, split, mono.1, base, mono.2.2.1, mono.2.2.2.1, init, tot, bottom, b3d, lim, mono.2.2.2.2, mono.2.1, light]
        · linarith only [hk, mass, split, mono.1, base, mono.2.2.2.1, init, bottom, b2b, b1a, b3e, lim, mono.2.1, top]
        · linarith only [hk, mass, split, mono.1, base, mono.2.2.2.1, init, tot, bottom, b2b, b1a, b3f, co1, mono.2.1, top]
      · linarith only [hk, mass, split, base, init, bottom, b2c, top]
      · rcases htest2 with b3a|b3b|b3c|b3d|b3e|b3f
        · linarith only [hk, mass, split, mono.1, base, mono.2.2.2.1, init, tot, b2d.1, b3a, ord.2, b1a, mono.2.1, top]
        · linarith only [hk, mass, split, mono.1, mono.2.2.2.1, init, tot, bottom, b2d.1, ord.2, b3b, lim, mono.2.2.2.2, mono.2.1, light]
        · linarith only [hk, mass, split, base, mono.2.2.1, tot, bottom, b2d.1, b0b, b3c, lim, mono.2.2.2.2, mono.2.1, top]
        · linarith only [hk, mass, split, mono.1, base, mono.2.2.2.1, init, tot, bottom, b3d, b1a, lim, mono.2.2.2.2, mono.2.1, light]
        · linarith only [hk, mass, split, mono.1, base, mono.2.2.2.1, init, tot, bottom, b2d.1, b1a, b3e, lim, mono.2.1, top]
        · linarith only [hk, mass, split, mono.1, base, mono.2.2.2.1, init, tot, bottom, b2d.1, b1a, b3f, co1, mono.2.1, top]
      · linarith only [hk, mass, split, mono.1, mono.2.2.1, hi, mono.2.2.2.1, init, b2e.1, mono.2.1]
      · rcases htest3 with b3a|b3b|b3c|b3d|b3e|b3f
        · linarith only [hk, mass, split, mono.1, mono.2.2.1, hi, mono.2.2.2.1, init, tot, b2f.1, b3a, mono.2.1]
        · linarith only [hk, mass, split, mono.1, mono.2.2.1, hi, mono.2.2.2.1, init, tot, b3b, b1a, mono.2.1, light]
        · rcases htest2 with b4a|b4b|b4c|b4d|b4e|b4f
          · linarith only [hk, mass, split, mono.1, base, mono.2.2.2.1, init, tot, b3c, b2f.1, b4a, ord.2, b1a, mono.2.1, top]
          · linarith only [hk, mass, split, mono.1, mono.2.2.2.1, init, tot, bottom, near.2, ord.2, b4b, mono.2.2.2.2, mono.2.1, light]
          · linarith only [hk, mass, split, base, mono.2.2.2.1, init, tot, bottom, near.2, b1a, b4c, lim, top]
          · linarith only [hk, mass, split, mono.1, base, mono.2.2.1, mono.2.2.2.1, init, tot, bottom, b4d, lim, mono.2.2.2.2, mono.2.1, light]
          · linarith only [hk, mass, split, mono.1, base, mono.2.2.2.1, init, tot, b3c, b2f.1, b1a, b4e, lim, mono.2.1, top]
          · linarith only [hk, mass, split, mono.1, base, mono.2.2.2.1, init, tot, b3c, b2f.1, ord.2, b1a, b4f, mono.2.1, top]
        · rcases htest2 with b4a|b4b|b4c|b4d|b4e|b4f
          · linarith only [hk, mass, split, mono.1, base, mono.2.2.2.1, init, tot, b4a, ord.2, b1a, b3d, mono.2.1, light, top]
          · linarith only [hk, mass, split, mono.1, mono.2.2.2.1, init, tot, bottom, near.2, ord.2, b4b, mono.2.2.2.2, mono.2.1, light]
          · linarith only [hk, mass, split, base, mono.2.2.2.1, init, tot, bottom, near.2, b1a, b4c, lim, top]
          · linarith only [hk, mass, split, mono.1, base, mono.2.2.2.1, init, tot, bottom, b4d, b1a, lim, mono.2.2.2.2, mono.2.1, light]
          · linarith only [hk, mass, split, mono.1, base, mono.2.2.1, mono.2.2.2.1, init, b1a, b4e, b3d, lim, mono.2.1, top]
          · linarith only [hk, mass, split, mono.1, base, mono.2.2.2.1, init, ord.2, b1a, b3d, b4f, mono.2.1, light, top]
        · linarith only [hk, mass, split, mono.1, base, mono.2.2.2.1, init, tot, b2f.1, b3e, b1a, mono.2.1]
        · linarith only [hk, mass, split, mono.1, mono.2.2.1, mono.2.2.2.1, init, b2f.1, b3f, b1a, mono.2.1]
    · rcases htest1 with b2a|b2b|b2c|b2d|b2e|b2f
      · linarith only [hk, mass, split, mono.1, mono.2.2.1, hi, mono.2.2.2.1, tot, b2a, b1b, mono.2.1]
      · rcases htest2 with b3a|b3b|b3c|b3d|b3e|b3f
        · linarith only [hk, mass, split, mono.1, mono.2.2.1, init, tot, b3a, ord.2, b2b, b1b, co1, mono.2.1, top]
        · linarith only [hk, mass, split, mono.1, mono.2.2.2.1, init, tot, bottom, ord.2, b2b, b3b, lim, mono.2.2.2.2, mono.2.1, light]
        · linarith only [hk, mass, split, mono.1, base, mono.2.2.1, tot, bottom, b2b, b0b, b3c, mono.2.2.2.2, mono.2.1, top]
        · linarith only [hk, mass, split, mono.1, base, mono.2.2.2.1, tot, bottom, b3d, b0b, lim, mono.2.2.2.2, mono.2.1, light]
        · rcases htest0 with b4a|b4b|b4c|b4d|b4e|b4f
          · linarith only [hk, mass, split, base, mono.2.2.1, tot, bottom, lo, b4a, b1b, b0b, b3e, mono.2.1, top]
          · linarith only [hk, mass, split, tot, bottom, b4b, ord.2, b2b, top]
          · linarith only [hk, mass, split, mono.1, mono.2.2.1, mono.2.2.2.1, tot, b4c, b2b, b0b, b3e, lim, near.1, mono.2.1, top]
          · linarith only [hk, mass, split, near.2, b4d, b1b, mono.2.2.2.2]
          · linarith only [hk, mass, split, tot, b1b, b4e, lim, mono.2.2.2.2]
          · linarith only [hk, mass, split, mono.1, mono.2.2.1, mono.2.2.2.1, tot, b4f, ord.1, b1b, b0b, b3e, mono.2.1, top]
        · rcases htest0 with b4a|b4b|b4c|b4d|b4e|b4f
          · linarith only [hk, mass, split, mono.1, mono.2.2.1, hi, init, b4a, ord.2, b1b, b3f, mono.2.1, top]
          · linarith only [hk, mass, split, tot, bottom, b4b, ord.2, b2b, top]
          · linarith only [hk, mass, split, mono.1, mono.2.2.1, hi, tot, b4c, ord.2, b2b, b1b, b3f, mono.2.1, top]
          · linarith only [hk, mass, split, near.2, b4d, b1b, mono.2.2.2.2]
          · linarith only [hk, mass, split, tot, b1b, b4e, lim, mono.2.2.2.2]
          · linarith only [hk, mass, split, mono.1, mono.2.2.1, hi, mono.2.2.2.1, tot, b4f, b1b, b3f, co1, mono.2.1, top]
      · linarith only [hk, mass, split, base, init, bottom, b2c, top]
      · linarith only [hk, mass, split, tot, b2d.1, b1b, mono.2.2.2.2]
      · linarith only [hk, mass, split, mono.2.2.1, mono.2.2.2.1, init, bottom, near.2, b2e.1, b2e.2, b1b, mono.2.1, top]
      · rcases htest2 with b3a|b3b|b3c|b3d|b3e|b3f
        · linarith only [hk, mass, split, mono.1, mono.2.2.1, hi, init, tot, b2f.1, b3a, ord.2, b1b, mono.2.1, light, top]
        · linarith only [hk, mass, split, mono.1, mono.2.2.2.1, init, tot, bottom, b2f.1, ord.2, b3b, mono.2.2.2.2, mono.2.1, light]
        · linarith only [hk, mass, split, mono.1, mono.2.2.1, mono.2.2.2.1, bottom, b2f.1, b0b, b3c, co1, lim, mono.2.2.2.2, mono.2.1]
        · linarith only [hk, mass, split, mono.1, base, mono.2.2.2.1, tot, bottom, b3d, b0b, lim, mono.2.2.2.2, mono.2.1, light]
        · rcases htest0 with b4a|b4b|b4c|b4d|b4e|b4f
          · linarith only [hk, mass, split, mono.2.2.1, tot, bottom, b4a, ord.2, b1b, b0b, b3e, lim, mono.2.1, top]
          · linarith only [hk, mass, split, mono.1, mono.2.2.1, hi, mono.2.2.2.1, tot, b4b, b2f.1, b1b, co1, mono.2.1]
          · linarith only [hk, mass, split, mono.1, mono.2.2.1, hi, mono.2.2.2.1, tot, b4c, b1b, b3e, lim, mono.2.2.2.2, mono.2.1, top]
          · linarith only [hk, mass, split, near.2, b4d, b1b, mono.2.2.2.2]
          · linarith only [hk, mass, split, tot, b1b, b4e, lim, mono.2.2.2.2]
          · linarith only [hk, mass, split, mono.1, mono.2.2.1, hi, mono.2.2.2.1, tot, b4f, b1b, b0b, b3e, lim, mono.2.1, top]
        · rcases htest0 with b4a|b4b|b4c|b4d|b4e|b4f
          · linarith only [hk, mass, split, mono.1, mono.2.2.1, hi, init, tot, b4a, b1b, b3f, co1, mono.2.1, top]
          · linarith only [hk, mass, split, mono.1, mono.2.2.1, hi, mono.2.2.2.1, tot, b4b, b2f.1, ord.2, b1b, mono.2.1]
          · rcases htest3 with b5a|b5b|b5c|b5d|b5e|b5f
            · linarith only [hk, mass, split, mono.1, mono.2.2.1, hi, mono.2.2.2.1, tot, b2f.1, b1b, b5a, mono.2.1]
            · linarith only [hk, mass, split, mono.1, mono.2.2.1, hi, mono.2.2.2.1, tot, b5b, b1b, mono.2.2.2.2, mono.2.1, light]
            · linarith only [hk, mass, split, mono.1, mono.2.2.1, hi, tot, b5c, b4c, b2f.1, ord.2, b1b, b3f, mono.2.1, top]
            · linarith only [hk, mass, split, mono.1, mono.2.2.1, hi, mono.2.2.2.1, tot, b4c, ord.2, b1b, b5d, b3f, mono.2.1, top]
            · linarith only [hk, mass, split, mono.1, mono.2.2.1, hi, tot, b4c, b5e, ord.2, b1b, b3f, mono.2.1, light, top]
            · linarith only [hk, mass, split, mono.2.2.1, hi, mono.2.2.2.1, tot, bottom, near.2, b4c, b5f, b1b, mono.2.1, top]
          · linarith only [hk, mass, split, near.2, b4d, b1b, mono.2.2.2.2]
          · linarith only [hk, mass, split, tot, b1b, b4e, lim, mono.2.2.2.2]
          · linarith only [hk, mass, split, mono.1, mono.2.2.1, hi, mono.2.2.2.1, tot, b4f, ord.2, b1b, b3f, mono.2.1, top]

set_option maxHeartbeats 4000000 in
lemma triple_arithmetic_H3 (p : Fin 3 → ℕ) (x : Fin 3 → ℕ) (k t w R W : ℕ) (hk : 0 < k)
    (ord : p 0 ≤ p 1 ∧ p 1 ≤ p 2)
    (_lo : k < p 0)
    (tot : p 0+p 1+p 2 = 7*k)
    (bottom : p 2 ≤ t)
    (top : t ≤ w)
    (light : W < 6*k)
    (split : W = t+w)
    (init : k < x 0)
    (mono : x 0 ≤ x 1 ∧ x 1 ≤ x 2)
    (_pair : x 1+x 2 < 6*k)
    (mass : R = x 0+x 1+x 2)
    (near : 6*k ≤ R ∧ R ≤ 7*k)
    (lim : p 0 ≤ 2*k)
    (co1 : p 1 ≤ p 0+k)
    (co2 : p 2 ≤ p 1+k)
    (base : 8*k ≤ 3*p 2)
    (cut0_0_6 : 3*x 2 < 11*k)
    (cut0_1_5 : 3*x 1 < 4*k ∨ 3*x 2 < 10*k)
    (cut0_2_4 : 3*x 1 < 6*k ∨ 3*x 2 < 8*k)
    (cut1_1_4 : 3*x 0 < 4*k ∨ 3*x 2 < 8*k)
    (cut1_2_3 : 3*x 0 < 4*k ∨ 3*x 1 < 6*k ∨ 3*x 2 < 7*k)
    (cut2_2_2 : 3*x 0 < 6*k)
    (p0x0 : (p 0) ≤ (x 0) ∨ (x 0)+7*k ≤ (p 0)+R)
    (p1x0 : (p 1) ≤ (x 0) ∨ (x 0)+7*k ≤ (p 1)+R)
    (p1x1 : (p 1) ≤ (x 1) ∨ (x 1)+7*k ≤ (p 1)+R)
    (p2x2 : (p 2) ≤ (x 2) ∨ (x 2)+7*k ≤ (p 2)+R)
    (htest0 : (x 2+w) ≤ W ∨ W+p 0 < (x 2+w)+k ∨
      (x 2+w)+(p 1+x 0+t) < R+W ∨ (x 2+w)+(p 0+p 2+x 1) < R+W ∨
      R+2*k < (p 1+x 0+t)+p 0 ∨ R+2*k < (p 0+p 2+x 1)+p 0)
    (test1 : min (p 0+p 2+x 1) (min (p 1+x 0+t) (x 2+w)) < 6*k ∨ max R (W+k) < max (p 0+p 2+x 1) (max (p 1+x 0+t) (x 2+w))) : False := by
  have htest1 := expand_m1 test1
  rcases p1x0 with b0a|b0b
  · linarith only [hk, mass, split, lim, light, b0a, cut2_2_2, tot, bottom, top]
  · rcases p0x0 with b1a|b1b
    · rcases cut1_1_4 with b2a|b2b
      · linarith only [hk, mass, split, co2, co1, tot, b1a, b2a]
      · rcases p2x2 with b3a|b3b
        · linarith only [hk, mass, split, b2b, base, b3a]
        · rcases cut1_2_3 with b4a|b4b|b4c
          · linarith only [hk, mass, split, co2, co1, tot, b1a, b4a]
          · linarith only [hk, mass, split, b4b, light, cut2_2_2, bottom, top, b3b]
          · rcases p1x1 with b5a|b5b
            · linarith only [hk, mass, split, b0b, b4c, mono.2, b5a]
            · linarith only [hk, mass, split, b4c, cut2_2_2, co1, tot, b3b, b5b, mono.2]
    · rcases cut0_1_5 with b2a|b2b
      · linarith only [hk, mass, split, lim, cut0_0_6, b1b, b2a]
      · rcases p1x1 with b3a|b3b
        · rcases cut0_2_4 with b4a|b4b
          · linarith only [hk, mass, split, co2, b4a, tot, b3a, ord.1]
          · rcases p2x2 with b5a|b5b
            · linarith only [hk, mass, split, b4b, base, b5a]
            · rcases cut1_2_3 with b6a|b6b|b6c
              · linarith only [hk, mass, split, light, bottom, top, b5b, b4b, mono.2, b6a]
              · linarith only [hk, mass, split, co2, b6b, tot, b3a, ord.1]
              · linarith only [hk, mass, split, lim, b6c, b1b, mono.2]
        · rcases cut0_2_4 with b4a|b4b
          · rcases cut1_1_4 with b5a|b5b
            · rcases htest0 with b6a|b6b|b6c|b6d|b6e|b6f
              · linarith only [hk, mass, split, b6a, b4a, lim, light, b1b, top]
              · linarith only [hk, mass, split, co1, tot, bottom, b2b, b6b, base]
              · linarith only [hk, mass, split, near.2, b3b, b6c]
              · linarith only [hk, mass, split, b4a, light, b1b, b6d, b2b, top, base, b5a]
              · rcases htest1 with b7a|b7b|b7c|b7d|b7e|b7f
                · linarith only [hk, mass, split, b7a, b1b, b2b, base]
                · linarith only [hk, mass, split, lim, init, tot, bottom, b7b]
                · linarith only [hk, mass, split, b7c, b1b, tot, top, b3b, base, b5a, b6e]
                · linarith only [hk, mass, split, b7d.1, tot, b3b]
                · linarith only [hk, mass, split, b7e.2, b1b, tot, top, base, b5a, b6e]
                · linarith only [hk, mass, split, b7f.2, cut0_0_6, bottom, base]
              · linarith only [hk, mass, split, b6f, lim, tot, b3b]
            · linarith only [hk, mass, split, b4a, lim, b1b, b5b]
          · linarith only [hk, mass, split, near.2, b1b, tot, b4b, b3b, base]

set_option maxHeartbeats 4000000 in
lemma triple_arithmetic_H4 (p : Fin 3 → ℕ) (x : Fin 4 → ℕ) (k t w R W : ℕ) (hk : 0 < k)
    (_ord : p 0 ≤ p 1 ∧ p 1 ≤ p 2)
    (_lo : k < p 0)
    (tot : p 0+p 1+p 2 = 7*k)
    (bottom : p 2 ≤ t)
    (top : t ≤ w)
    (light : W < 6*k)
    (split : W = t+w)
    (init : k < x 0)
    (mono : x 0 ≤ x 1 ∧ x 1 ≤ x 2 ∧ x 2 ≤ x 3)
    (_pair : x 2+x 3 < 6*k)
    (mass : R = x 0+x 1+x 2+x 3)
    (_near : 6*k ≤ R ∧ R ≤ 7*k)
    (lim : p 0 ≤ 2*k)
    (co1 : p 1 ≤ p 0+k)
    (co2 : p 2 ≤ p 1+k)
    (base : 8*k ≤ 3*p 2)
    (cut0_0_0_4 : 3*x 3 < 8*k)
    (cut0_0_1_3 : 3*x 2 < 4*k ∨ 3*x 3 < 7*k)
    (cut0_0_2_2 : 3*x 2 < 6*k)
    (cut0_1_1_2 : 3*x 1 < 4*k ∨ 3*x 3 < 6*k)
    (cut1_1_1_1 : 3*x 0 < 4*k)
    (lx12 : R < 5*k+p 0 ∨ (x 1+x 2) ≤ t ∨ R+t ≤ W+(x 1+x 2))
    (p2x01 : (p 2) ≤ (x 0+x 1) ∨ (x 0+x 1)+7*k ≤ (p 2)+R)
    (p0x0 : (p 0) ≤ (x 0) ∨ (x 0)+7*k ≤ (p 0)+R)
    (p0x2 : (p 0) ≤ (x 2) ∨ (x 2)+7*k ≤ (p 0)+R)
    (p1x2 : (p 1) ≤ (x 2) ∨ (x 2)+7*k ≤ (p 1)+R)
    (p1x3 : (p 1) ≤ (x 3) ∨ (x 3)+7*k ≤ (p 1)+R)
    (htest0 : (p 0+x 1+w) ≤ W ∨ W+p 0 < (p 0+x 1+w)+k ∨
      (p 0+x 1+w)+(x 2+x 3+t) < R+W ∨ (p 0+x 1+w)+(p 1+p 2+x 0) < R+W ∨
      R+2*k < (x 2+x 3+t)+p 0 ∨ R+2*k < (p 1+p 2+x 0)+p 0)
    (test1 : min (p 0+p 2+x 2) (min (p 1+x 0+w) (x 1+x 3+t)) < 6*k ∨ max R (W+k) < max (p 0+p 2+x 2) (max (p 1+x 0+w) (x 1+x 3+t)))
    (test2 : min (p 0+x 1+w) (min (p 1+p 2+x 0) (x 2+x 3+t)) < 6*k ∨ max R (W+k) < max (p 0+x 1+w) (max (p 1+p 2+x 0) (x 2+x 3+t)))
    (test3 : 2*min (p 0+p 2+x 1) (min (p 1+x 0+w) (x 2+x 3+t))+R+W < 2*max (p 0+p 2+x 1) (max (p 1+x 0+w) (x 2+x 3+t))+11*k) : False := by
  have htest1 := expand_m1 test1
  have htest2 := expand_m1 test2
  have htest3 := expand_dd test3
  rcases p0x0 with b0a|b0b
  · linarith only [hk, mass, split, co2, tot, co1, b0a, cut1_1_1_1]
  · rcases p1x2 with b1a|b1b
    · linarith only [hk, mass, split, bottom, cut0_0_2_2, b1a, lim, tot, top, light]
    · rcases p2x01 with b2a|b2b
      · rcases cut0_1_1_2 with b3a|b3b
        · linarith only [hk, mass, split, b2a, b3a, base, cut1_1_1_1]
        · rcases p0x2 with b4a|b4b
          · rcases lx12 with b5a|b5b|b5c
            · rcases htest0 with b6a|b6b|b6c|b6d|b6e|b6f
              · linarith only [hk, mass, split, b2a, tot, co1, top, light, b6a, mono.1]
              · rcases htest1 with b7a|b7b|b7c|b7d|b7e|b7f
                · linarith only [hk, mass, split, tot, co1, b7a, b4a]
                · linarith only [hk, mass, split, bottom, init, cut0_0_2_2, b7b, tot, top, b4a]
                · linarith only [hk, mass, split, bottom, b7c, b6b, mono.2.2, tot, co1, base, b4a]
                · linarith only [hk, mass, split, tot, b7d.1, b1b]
                · rcases htest2 with b8a|b8b|b8c|b8d|b8e|b8f
                  · linarith only [hk, mass, split, bottom, b6b, tot, co1, b7e.1, base, b8a, b0b]
                  · linarith only [hk, mass, split, init, lim, tot, b8b]
                  · linarith only [hk, mass, split, bottom, mono.2.2, lim, mono.2.1, base, b8c, b0b]
                  · rcases htest3 with b9a|b9b|b9c|b9d|b9e|b9f
                    · linarith only [hk, mass, split, bottom, b5a, mono.2.2, tot, light, mono.2.1, base, b9a, b8d.2, b4a]
                    · linarith only [hk, mass, split, bottom, tot, b7e.1, b9b, b7e.2, base, b8d.2]
                    · linarith only [hk, mass, split, bottom, b9c, mono.2.2, co1, b7e.1, b7e.2, base, b8d.2, b4a]
                    · linarith only [hk, mass, split, bottom, b5a, mono.2.2, tot, top, b9d, b7e.2, base, b8d.2, b4a]
                    · linarith only [hk, mass, split, bottom, b9e, mono.2.2, tot, co1, b7e.1, b7e.2, b4a]
                    · linarith only [hk, mass, split, bottom, mono.2.2, tot, light, mono.2.1, base, cut1_1_1_1, b9f, b8d.2, b4a]
                  · linarith only [hk, mass, split, tot, b8e.1, b0b]
                  · linarith only [hk, mass, split, init, b6b, b8f.1]
                · linarith only [hk, mass, split, init, b6b, mono.2.1, b7f.1]
              · linarith only [hk, mass, split, co2, tot, co1, b6c, cut1_1_1_1]
              · linarith only [hk, mass, split, cut0_0_2_2, tot, top, light, b3b, b6d]
              · rcases htest1 with b7a|b7b|b7c|b7d|b7e|b7f
                · linarith only [hk, mass, split, tot, co1, b7a, b4a]
                · linarith only [hk, mass, split, init, b6e, b2a, b7b, lim, tot, top]
                · linarith only [hk, mass, split, b7c, b6e, b2a, mono.2.2, base, cut1_1_1_1, b4a]
                · linarith only [hk, mass, split, tot, b7d.1, b1b]
                · linarith only [hk, mass, split, b6e, b2a, tot, b7e.2, base, cut1_1_1_1]
                · linarith only [hk, mass, split, init, top, mono.2.1, b3b, b7f.1, b7f.2]
              · linarith only [hk, mass, split, lim, tot, b6f, b0b]
            · linarith only [hk, mass, split, b2a, b5b, tot, co1, top, light, base, cut1_1_1_1, b4a]
            · rcases htest2 with b6a|b6b|b6c|b6d|b6e|b6f
              · linarith only [hk, mass, split, init, cut0_0_2_2, b5c, b6a, b0b]
              · linarith only [hk, mass, split, init, lim, tot, b6b]
              · linarith only [hk, mass, split, bottom, mono.2.2, mono.2.1, base, b6c, b4a, b0b]
              · rcases htest3 with b7a|b7b|b7c|b7d|b7e|b7f
                · linarith only [hk, mass, split, bottom, mono.2.2, lim, tot, light, mono.2.1, base, cut1_1_1_1, b7a, b6d.2]
                · linarith only [hk, mass, split, bottom, init, cut0_0_2_2, b7b, base, b6d.1, b6d.2, b4a]
                · linarith only [hk, mass, split, bottom, init, b7c, co2, mono.2.2, tot, top, mono.2.1, b6d.1, b4a]
                · linarith only [hk, mass, split, bottom, init, cut0_0_2_2, mono.2.2, tot, b7d, mono.2.1, b6d.1, b6d.2, b4a]
                · linarith only [hk, mass, split, bottom, init, b7e, mono.2.2, tot, co1, top, mono.2.1, b6d.1, b4a]
                · linarith only [hk, mass, split, bottom, mono.2.2, tot, light, mono.2.1, base, cut1_1_1_1, b7f, b6d.2, b4a]
              · linarith only [hk, mass, split, tot, b6e.1, b0b]
              · linarith only [hk, mass, split, init, cut0_0_2_2, b5c, b6f.2]
          · rcases htest3 with b5a|b5b|b5c|b5d|b5e|b5f
            · linarith only [hk, mass, split, bottom, b4b, tot, light, mono.2.1, base, b3b, cut1_1_1_1, b5a]
            · linarith only [hk, mass, split, cut0_0_2_2, b4b, lim, top, b5b, base, b3b, cut1_1_1_1]
            · linarith only [hk, mass, split, bottom, init, cut0_0_2_2, b4b, b5c, lim, tot, top, mono.2.1]
            · linarith only [hk, mass, split, bottom, cut0_0_2_2, b4b, lim, tot, top, b5d, mono.2.1, b3b]
            · linarith only [hk, mass, split, bottom, cut0_0_2_2, b5e, b4b, lim, top, mono.2.1, base, cut1_1_1_1]
            · linarith only [hk, mass, split, bottom, b2a, b4b, lim, tot, light, mono.2.1, base, cut1_1_1_1, b5f]
      · rcases cut0_0_1_3 with b3a|b3b
        · linarith only [hk, mass, split, bottom, b3a, cut0_0_0_4, top, light, b2b]
        · rcases cut0_1_1_2 with b4a|b4b
          · rcases htest1 with b5a|b5b|b5c|b5d|b5e|b5f
            · linarith only [hk, mass, split, b3b, b4a, base, b5a, b0b]
            · linarith only [hk, mass, split, bottom, b3b, b5b, b4a, top, base, b1b]
            · linarith only [hk, mass, split, bottom, init, b5c, cut0_0_2_2, b2b, mono.1]
            · linarith only [hk, mass, split, tot, b5d.1, b1b]
            · rcases p1x3 with b6a|b6b
              · linarith only [hk, mass, split, bottom, b3b, cut0_0_2_2, b6a, b2b, b5e.2, cut1_1_1_1]
              · rcases lx12 with b7a|b7b|b7c
                · linarith only [hk, mass, split, cut0_0_2_2, b7a, tot, b2b, b6b]
                · linarith only [hk, mass, split, b3b, b4a, b7b, tot, b5e.2, base, mono.1, b0b]
                · linarith only [hk, mass, split, bottom, init, cut0_0_2_2, light, b2b, b7c]
            · linarith only [hk, mass, split, bottom, b3b, b4a, top, base, b5f.2]
          · linarith only [hk, mass, split, bottom, cut0_0_2_2, top, light, b2b, b4b]

set_option maxHeartbeats 4000000 in
lemma triple_arithmetic_H5 (p : Fin 3 → ℕ) (x : Fin 5 → ℕ) (k t w R W : ℕ) (hk : 0 < k)
    (ord : p 0 ≤ p 1 ∧ p 1 ≤ p 2)
    (_lo : k < p 0)
    (tot : p 0+p 1+p 2 = 7*k)
    (bottom : p 2 ≤ t)
    (top : t ≤ w)
    (light : W < 6*k)
    (split : W = t+w)
    (init : k < x 0)
    (mono : x 0 ≤ x 1 ∧ x 1 ≤ x 2 ∧ x 2 ≤ x 3 ∧ x 3 ≤ x 4)
    (_pair : x 3+x 4 < 6*k)
    (mass : R = x 0+x 1+x 2+x 3+x 4)
    (_near : 6*k ≤ R ∧ R ≤ 7*k)
    (lim : p 0 ≤ 2*k)
    (co1 : p 1 ≤ p 0+k)
    (co2 : p 2 ≤ p 1+k)
    (base : 8*k ≤ 3*p 2)
    (cut0_0_0_0_2 : 3*x 4 < 6*k)
    (cut0_0_0_1_1 : 3*x 3 < 4*k)
    (lx012 : R < 5*k+p 0 ∨ (x 0+x 1+x 2) ≤ t ∨ R+t ≤ W+(x 0+x 1+x 2))
    (p1x02 : (p 1) ≤ (x 0+x 2) ∨ (x 0+x 2)+7*k ≤ (p 1)+R)
    (p2x23 : (p 2) ≤ (x 2+x 3) ∨ (x 2+x 3)+7*k ≤ (p 2)+R)
    (p2x34 : (p 2) ≤ (x 3+x 4) ∨ (x 3+x 4)+7*k ≤ (p 2)+R)
    (p0x4 : (p 0) ≤ (x 4) ∨ (x 4)+7*k ≤ (p 0)+R)
    (p1x4 : (p 1) ≤ (x 4) ∨ (x 4)+7*k ≤ (p 1)+R)
    (test0 : min (p 0+x 4+w) (min (p 1+x 3+t) (p 2+x 0+x 1+x 2)) < 6*k ∨ max R (W+k) < max (p 0+x 4+w) (max (p 1+x 3+t) (p 2+x 0+x 1+x 2)))
    (test1 : 2*min (p 0+p 2+x 4) (min (p 1+x 3+t) (x 0+x 1+x 2+w))+R+W < 2*max (p 0+p 2+x 4) (max (p 1+x 3+t) (x 0+x 1+x 2+w))+11*k) : False := by
  have htest0 := expand_m1 test0
  have htest1 := expand_dd test1
  rcases p2x23 with b0a|b0b
  · linarith only [hk, mass, split, b0a, mono.2.2.1, cut0_0_0_1_1, base]
  · rcases p2x34 with b1a|b1b
    · rcases p1x4 with b2a|b2b
      · linarith only [hk, mass, split, b2a, tot, cut0_0_0_0_2, co2, ord.1]
      · rcases p1x02 with b3a|b3b
        · rcases p0x4 with b4a|b4b
          · rcases lx012 with b5a|b5b|b5c
            · rcases htest1 with b6a|b6b|b6c|b6d|b6e|b6f
              · linarith only [hk, mass, split, b5a, tot, top, mono.1, mono.2.1, b0b, base, b6a, b3a, b1a]
              · linarith only [hk, mass, split, light, b5a, bottom, mono.2.2.1, mono.1, mono.2.1, b4a, b0b, b1a, b6b]
              · linarith only [hk, mass, split, b6c, bottom, tot, cut0_0_0_0_2, mono.2.2.1, top, mono.1, mono.2.1, b4a, b3a, b2b]
              · linarith only [hk, mass, split, light, bottom, tot, cut0_0_0_0_2, mono.2.2.1, mono.1, mono.2.1, b4a, base, b6d]
              · linarith only [hk, mass, split, bottom, tot, cut0_0_0_0_2, lim, top, mono.1, b0b, b6e, b3a, b2b]
              · linarith only [hk, mass, split, bottom, tot, lim, top, mono.1, init, b0b, cut0_0_0_1_1, b3a, b6f]
            · linarith only [hk, mass, split, light, bottom, tot, lim, top, mono.1, init, b3a, b5b]
            · rcases htest0 with b6a|b6b|b6c|b6d|b6e|b6f
              · linarith only [hk, mass, split, tot, b5c, co1, b4a, b6a, b1a]
              · linarith only [hk, mass, split, bottom, tot, lim, b6b, mono.2.2.1, mono.1, mono.2.1, init]
              · linarith only [hk, mass, split, cut0_0_0_0_2, mono.1, mono.2.1, init, b0b, b6c]
              · rcases htest1 with b7a|b7b|b7c|b7d|b7e|b7f
                · linarith only [hk, mass, split, bottom, tot, cut0_0_0_0_2, mono.1, mono.2.1, b0b, b6d.2, base, b7a, b6d.1]
                · linarith only [hk, mass, split, light, bottom, tot, mono.2.2.1, mono.1, mono.2.1, b4a, base, b3a, b6d.1, b7b]
                · linarith only [hk, mass, split, b7c, bottom, tot, b5c, lim, mono.2.2.1, mono.1, mono.2.1, b3a, b2b]
                · linarith only [hk, mass, split, light, bottom, tot, cut0_0_0_0_2, mono.2.2.1, mono.1, mono.2.1, b4a, base, b7d]
                · linarith only [hk, mass, split, bottom, tot, b5c, mono.2.2.1, mono.1, b4a, base, b7e, b3a, b6d.1, b2b]
                · linarith only [hk, mass, split, light, bottom, tot, b5c, mono.2.2.1, mono.1, b4a, b6d.2, b3a, b7f, b2b]
              · linarith only [hk, mass, split, b5c, co1, b4a, b6e.2]
              · linarith only [hk, mass, split, b6f.1, b1a]
          · rcases htest0 with b5a|b5b|b5c|b5d|b5e|b5f
            · linarith only [hk, mass, split, bottom, mono.2.2.1, top, mono.1, mono.2.1, b0b, b5a, cut0_0_0_1_1, b4b]
            · linarith only [hk, mass, split, bottom, tot, lim, b5b, mono.2.2.1, mono.1, mono.2.1, init]
            · linarith only [hk, mass, split, lim, cut0_0_0_1_1, b4b, base, b5c]
            · rcases htest1 with b6a|b6b|b6c|b6d|b6e|b6f
              · linarith only [hk, mass, split, mono.2.2.2, lim, ord.2, b5d.2, b4b, b6a, b5d.1]
              · linarith only [hk, mass, split, light, bottom, mono.2.2.1, mono.1, mono.2.1, b0b, base, b5d.1, b6b]
              · linarith only [hk, mass, split, b6c, bottom, tot, cut0_0_0_0_2, lim, mono.2.2.1, top, mono.1, mono.2.1, b4b]
              · linarith only [hk, mass, split, light, bottom, tot, lim, mono.2.2.1, mono.1, mono.2.1, b0b, cut0_0_0_1_1, base, b6d]
              · linarith only [hk, mass, split, bottom, tot, cut0_0_0_0_2, lim, top, mono.1, mono.2.1, b0b, b4b, b6e, ord.1]
              · linarith only [hk, mass, split, light, tot, mono.2.2.2, lim, cut0_0_0_1_1, b4b, base, b5d.1, b6f]
            · linarith only [hk, mass, split, tot, mono.2.2.1, top, mono.1, mono.2.1, b0b, cut0_0_0_1_1, b4b, base, b5e.2, b5e.1]
            · linarith only [hk, mass, split, b5f.1, b1a]
        · rcases lx012 with b4a|b4b|b4c
          · linarith only [hk, mass, split, b4a, tot, cut0_0_0_0_2, mono.2.1, b3b, b0b]
          · linarith only [hk, mass, split, light, tot, cut0_0_0_0_2, co1, top, mono.2.1, init, b3b, cut0_0_0_1_1, base, b4b]
          · rcases htest0 with b5a|b5b|b5c|b5d|b5e|b5f
            · linarith only [hk, mass, split, b4c, co1, mono.2.2.1, mono.2.1, b3b, b5a, cut0_0_0_1_1, base, b1a]
            · linarith only [hk, mass, split, bottom, cut0_0_0_0_2, b5b, mono.2.2.1, mono.2.1, b3b, cut0_0_0_1_1, base]
            · linarith only [hk, mass, split, light, bottom, cut0_0_0_0_2, top, mono.1, mono.2.1, b0b, b5c]
            · rcases htest1 with b6a|b6b|b6c|b6d|b6e|b6f
              · linarith only [hk, mass, split, bottom, tot, cut0_0_0_0_2, mono.1, mono.2.1, b0b, b5d.2, base, b6a, b5d.1]
              · linarith only [hk, mass, split, light, bottom, lim, mono.2.2.1, mono.1, mono.2.1, cut0_0_0_1_1, b5d.2, base, b6b]
              · linarith only [hk, mass, split, b6c, bottom, tot, b4c, cut0_0_0_0_2, mono.2.2.1, mono.2.1, b3b, cut0_0_0_1_1, base, b2b]
              · linarith only [hk, mass, split, light, bottom, cut0_0_0_0_2, mono.2.2.1, mono.1, mono.2.1, b3b, cut0_0_0_1_1, base, b6d]
              · linarith only [hk, mass, split, bottom, tot, b4c, top, b5d.2, base, b6e, b2b]
              · linarith only [hk, mass, split, light, bottom, tot, b4c, b5d.2, base, b6f, b2b]
            · linarith only [hk, mass, split, tot, b4c, co1, mono.2.2.1, mono.2.1, b3b, cut0_0_0_1_1, base, b5e.2]
            · linarith only [hk, mass, split, b5f.1, b1a]
    · linarith only [hk, mass, split, light, bottom, mono.2.2.1, top, mono.1, mono.2.1, b1b, cut0_0_0_1_1]

lemma triple_cuts_L3 {k : ℕ} (X : Fin 3 → ℕ)
    (init : ∀ i, k < X i) (mono : Monotone X)
    (v : ℕ → ℕ) (score : (∀ x, k < x →
      1 ≤ v x ∧ (7*k ≤ 4*x → 2 ≤ v x) ∧ (10*k ≤ 4*x → 3 ≤ v x) ∧
      (14*k ≤ 4*x → 4 ≤ v x) ∧ (17*k ≤ 4*x → 5 ≤ v x) ∧ (20*k ≤ 4*x → 6 ≤ v x))) (bad : (∑ i, v (X i)) < 6) :
    (4*X 2 < 14*k) ∧
    (4*X 1 < 7*k ∨ 4*X 2 < 10*k) ∧
    (4*X 0 < 7*k) := by
  rw [Fin.sum_univ_three] at bad
  have := mono (by decide : (0 : Fin 3) ≤ 1)
  have := mono (by decide : (1 : Fin 3) ≤ 2)
  have cell (i) := score _ (init i)
  refine ⟨?_, ?_, ?_⟩
  · by_contra! h
    have := (cell 0).1
    have := (cell 1).1
    have := (cell 2).2.2.2.1 (by omega)
    omega
  · by_contra! h
    have := (cell 0).1
    have := (cell 1).2.1 (by omega)
    have := (cell 2).2.2.1 (by omega)
    omega
  · by_contra! h
    have := (cell 0).2.1 (by omega)
    have := (cell 1).2.1 (by omega)
    have := (cell 2).2.1 (by omega)
    omega

set_option maxHeartbeats 800000 in
lemma triple_case_L3 (p : Fin 3 → ℕ) {k : ℕ} (X : Fin 3 → ℕ) (R W t w : ℕ)
    (ord : Monotone p) (lo : k < p 0) (sum : ∑ i, p i = 7*k)
    (bottom : p 2 ≤ t) (top : t ≤ w) (light : W < 6*k) (parts : W = t+w)
    (init : ∀ i, k < X i) (mono : Monotone X) (pair : ∀ i j, i ≠ j → X i + X j < 6*k)
    (mass : R = ∑ i, X i) (near : 7*k ≤ R+p 0 ∧ R ≤ 7*k)
    (_law : ∀ U : Finset (Fin 3),
      ((∑ j ∈ U, p j) ≤ t ∨ 7*k+t ≤ W+(∑ j ∈ U, p j)) ∧
      ((∑ j ∈ U, p j) ≤ w ∨ 7*k+w ≤ W+(∑ j ∈ U, p j)))
    (avoid : ∀ (T : Finset (Fin 3)) (U : Finset (Fin 3)), (∑ j ∈ U, p j) ≤ (∑ i ∈ T, X i) ∨
      (∑ i ∈ T, X i)+7*k ≤ (∑ j ∈ U, p j)+R)
    (_cross : ∀ T : Finset (Fin 3), R < 5*k+p 0 ∨
      (∑ i ∈ T, X i) ≤ t ∨ R+t ≤ W+(∑ i ∈ T, X i))
    (tests : 6*k ≤ R → (∀ (f : Fin 3 → Fin 3) (l : Fin 3 → Fin 3) (c d : Fin 3),
      let Z (z : Fin 3) := (∑ j, if f j = z then p j else 0) +
        (∑ j, if l j = z then X j else 0) + (if c = z then t else 0) + (if d = z then w else 0)
      ((2*min (Z 0) (min (Z 1) (Z 2))+R+W < 2*max (Z 0) (max (Z 1) (Z 2))+11*k) ∧
        (min (Z 0) (min (Z 1) (Z 2)) < 6*k ∨ max R (W+k) < max (Z 0) (max (Z 1) (Z 2))) ∧
        ((Z 0) ≤ W ∨ W+k < (Z 0) ∨ (Z 1) < R ∧ R < (Z 2) ∨ (Z 2) < R ∧ R < (Z 1)) ∧
        ((Z 0) ≤ W ∨ W+(p 0) < (Z 0)+k ∨ (Z 0)+(Z 1) < R+W ∨ (Z 0)+(Z 2) < R+W ∨
          R+2*k < (Z 1)+(p 0) ∨ R+2*k < (Z 2)+(p 0)) ∧
        ((Z 0) ≤ W ∨ W+(p 0) < (Z 0)+k ∨ (Z 0)+2*(Z 1) < 2*R+W ∨ (Z 0)+2*(Z 2) < 2*R+W ∨
          R+4*k < (Z 1)+2*(p 0) ∨ R+4*k < (Z 2)+2*(p 0)))))
    (hk : 0 < k) (lim : p 0 ≤ 2*k) (co1 : p 1 ≤ p 0+k) (co2 : p 2 ≤ p 1+k)
    (hi : 8*p 2 < 21*k) (high : 6*k ≤ R)
    (v : ℕ → ℕ) (score : (∀ x, k < x →
      1 ≤ v x ∧ (7*k ≤ 4*x → 2 ≤ v x) ∧ (10*k ≤ 4*x → 3 ≤ v x) ∧
      (14*k ≤ 4*x → 4 ≤ v x) ∧ (17*k ≤ 4*x → 5 ≤ v x) ∧ (20*k ≤ 4*x → 6 ≤ v x))) (bad : (∑ i, v (X i)) < 6) : False := by
  obtain ⟨cut0_0_3,cut0_1_2,cut1_1_1⟩ :=
    triple_cuts_L3 X init mono v score bad
  rw [Fin.sum_univ_three] at sum
  rw [Fin.sum_univ_three] at mass
  refine triple_arithmetic_L3 p X k t w R W hk
    ⟨ord (by decide : (0 : Fin 3) ≤ 1),ord (by decide : (1 : Fin 3) ≤ 2)⟩ lo sum
    bottom top light parts (init 0) ⟨mono (by decide : (0 : Fin 3) ≤ 1),
      mono (by decide : (1 : Fin 3) ≤ 2)⟩
    (pair 1 2 (by decide)) mass ⟨high,near.2⟩ lim co1 co2 hi
    cut0_0_3 cut0_1_2 cut1_1_1
    ?_ ?_
    ?_
  · simpa only [sum_singleton] using avoid {0} {0}
  · simpa only [sum_singleton] using avoid {1} {0}
  · have h := (tests high ![2,1,1] ![1,2,0] 2 0).2.2.1
    simpa [Fin.sum_univ_three,add_assoc] using h

lemma triple_cuts_L4 {k : ℕ} (X : Fin 4 → ℕ)
    (init : ∀ i, k < X i) (mono : Monotone X)
    (v : ℕ → ℕ) (score : (∀ x, k < x →
      1 ≤ v x ∧ (7*k ≤ 4*x → 2 ≤ v x) ∧ (10*k ≤ 4*x → 3 ≤ v x) ∧
      (14*k ≤ 4*x → 4 ≤ v x) ∧ (17*k ≤ 4*x → 5 ≤ v x) ∧ (20*k ≤ 4*x → 6 ≤ v x))) (bad : (∑ i, v (X i)) < 6) :
    (4*X 3 < 10*k) ∧
    (4*X 2 < 7*k) := by
  rw [Fin.sum_univ_four] at bad
  have := mono (by decide : (0 : Fin 4) ≤ 1)
  have := mono (by decide : (1 : Fin 4) ≤ 2)
  have := mono (by decide : (2 : Fin 4) ≤ 3)
  have cell (i) := score _ (init i)
  refine ⟨?_, ?_⟩
  · by_contra! h
    have := (cell 0).1
    have := (cell 1).1
    have := (cell 2).1
    have := (cell 3).2.2.1 (by omega)
    omega
  · by_contra! h
    have := (cell 0).1
    have := (cell 1).1
    have := (cell 2).2.1 (by omega)
    have := (cell 3).2.1 (by omega)
    omega

set_option maxHeartbeats 800000 in
lemma triple_case_L4 (p : Fin 3 → ℕ) {k : ℕ} (X : Fin 4 → ℕ) (R W t w : ℕ)
    (ord : Monotone p) (lo : k < p 0) (sum : ∑ i, p i = 7*k)
    (bottom : p 2 ≤ t) (top : t ≤ w) (light : W < 6*k) (parts : W = t+w)
    (init : ∀ i, k < X i) (mono : Monotone X) (pair : ∀ i j, i ≠ j → X i + X j < 6*k)
    (mass : R = ∑ i, X i) (near : 7*k ≤ R+p 0 ∧ R ≤ 7*k)
    (_law : ∀ U : Finset (Fin 3),
      ((∑ j ∈ U, p j) ≤ t ∨ 7*k+t ≤ W+(∑ j ∈ U, p j)) ∧
      ((∑ j ∈ U, p j) ≤ w ∨ 7*k+w ≤ W+(∑ j ∈ U, p j)))
    (avoid : ∀ (T : Finset (Fin 4)) (U : Finset (Fin 3)), (∑ j ∈ U, p j) ≤ (∑ i ∈ T, X i) ∨
      (∑ i ∈ T, X i)+7*k ≤ (∑ j ∈ U, p j)+R)
    (_cross : ∀ T : Finset (Fin 4), R < 5*k+p 0 ∨
      (∑ i ∈ T, X i) ≤ t ∨ R+t ≤ W+(∑ i ∈ T, X i))
    (tests : 6*k ≤ R → (∀ (f : Fin 3 → Fin 3) (l : Fin 4 → Fin 3) (c d : Fin 3),
      let Z (z : Fin 3) := (∑ j, if f j = z then p j else 0) +
        (∑ j, if l j = z then X j else 0) + (if c = z then t else 0) + (if d = z then w else 0)
      ((2*min (Z 0) (min (Z 1) (Z 2))+R+W < 2*max (Z 0) (max (Z 1) (Z 2))+11*k) ∧
        (min (Z 0) (min (Z 1) (Z 2)) < 6*k ∨ max R (W+k) < max (Z 0) (max (Z 1) (Z 2))) ∧
        ((Z 0) ≤ W ∨ W+k < (Z 0) ∨ (Z 1) < R ∧ R < (Z 2) ∨ (Z 2) < R ∧ R < (Z 1)) ∧
        ((Z 0) ≤ W ∨ W+(p 0) < (Z 0)+k ∨ (Z 0)+(Z 1) < R+W ∨ (Z 0)+(Z 2) < R+W ∨
          R+2*k < (Z 1)+(p 0) ∨ R+2*k < (Z 2)+(p 0)) ∧
        ((Z 0) ≤ W ∨ W+(p 0) < (Z 0)+k ∨ (Z 0)+2*(Z 1) < 2*R+W ∨ (Z 0)+2*(Z 2) < 2*R+W ∨
          R+4*k < (Z 1)+2*(p 0) ∨ R+4*k < (Z 2)+2*(p 0)))))
    (hk : 0 < k) (lim : p 0 ≤ 2*k) (co1 : p 1 ≤ p 0+k) (co2 : p 2 ≤ p 1+k)
    (hi : 8*p 2 < 21*k) (high : 6*k ≤ R)
    (v : ℕ → ℕ) (score : (∀ x, k < x →
      1 ≤ v x ∧ (7*k ≤ 4*x → 2 ≤ v x) ∧ (10*k ≤ 4*x → 3 ≤ v x) ∧
      (14*k ≤ 4*x → 4 ≤ v x) ∧ (17*k ≤ 4*x → 5 ≤ v x) ∧ (20*k ≤ 4*x → 6 ≤ v x))) (bad : (∑ i, v (X i)) < 6) : False := by
  obtain ⟨cut0_0_0_2,cut0_0_1_1⟩ :=
    triple_cuts_L4 X init mono v score bad
  rw [Fin.sum_univ_three] at sum
  rw [Fin.sum_univ_four] at mass
  refine triple_arithmetic_L4 p X k t w R W hk
    ⟨ord (by decide : (0 : Fin 3) ≤ 1),ord (by decide : (1 : Fin 3) ≤ 2)⟩ lo sum
    bottom top light parts (init 0) ⟨mono (by decide : (0 : Fin 4) ≤ 1),
      mono (by decide : (1 : Fin 4) ≤ 2),
      mono (by decide : (2 : Fin 4) ≤ 3)⟩
    (pair 2 3 (by decide)) mass ⟨high,near.2⟩ lim co1 co2 hi
    cut0_0_0_2 cut0_0_1_1
    ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_
  · simpa only [sum_singleton] using avoid {2} {0}
  · simpa only [sum_singleton] using avoid {3} {1}
  · simpa only [sum_singleton] using avoid {3} {2}
  · have h := (tests high ![0,2,2] ![0,2,1,1] 1 0).2.2.1
    simpa [Fin.sum_univ_three,Fin.sum_univ_four,add_assoc] using h
  · have h := (tests high ![2,1,1] ![0,1,0,2] 2 0).2.2.1
    simpa [Fin.sum_univ_three,Fin.sum_univ_four,add_assoc] using h
  · have h := (tests high ![0,1,1] ![1,2,0,2] 0 2).1
    simpa [Fin.sum_univ_three,Fin.sum_univ_four,add_assoc] using h
  · have h := (tests high ![0,1,2] ![2,0,1,2] 1 0).1
    simpa [Fin.sum_univ_three,Fin.sum_univ_four,add_assoc] using h
  · have h := (tests high ![0,1,2] ![2,1,0,1] 0 2).1
    simpa [Fin.sum_univ_three,Fin.sum_univ_four,add_assoc] using h

lemma triple_cuts_L5 {k : ℕ} (X : Fin 5 → ℕ)
    (init : ∀ i, k < X i) (mono : Monotone X)
    (v : ℕ → ℕ) (score : (∀ x, k < x →
      1 ≤ v x ∧ (7*k ≤ 4*x → 2 ≤ v x) ∧ (10*k ≤ 4*x → 3 ≤ v x) ∧
      (14*k ≤ 4*x → 4 ≤ v x) ∧ (17*k ≤ 4*x → 5 ≤ v x) ∧ (20*k ≤ 4*x → 6 ≤ v x))) (bad : (∑ i, v (X i)) < 6) :
    (4*X 4 < 7*k) := by
  rw [Fin.sum_univ_five] at bad
  have := mono (by decide : (0 : Fin 5) ≤ 1)
  have := mono (by decide : (1 : Fin 5) ≤ 2)
  have := mono (by decide : (2 : Fin 5) ≤ 3)
  have := mono (by decide : (3 : Fin 5) ≤ 4)
  have cell (i) := score _ (init i)
  · by_contra! h
    have := (cell 0).1
    have := (cell 1).1
    have := (cell 2).1
    have := (cell 3).1
    have := (cell 4).2.1 (by omega)
    omega

set_option maxHeartbeats 800000 in
lemma triple_case_L5 (p : Fin 3 → ℕ) {k : ℕ} (X : Fin 5 → ℕ) (R W t w : ℕ)
    (ord : Monotone p) (lo : k < p 0) (sum : ∑ i, p i = 7*k)
    (bottom : p 2 ≤ t) (top : t ≤ w) (light : W < 6*k) (parts : W = t+w)
    (init : ∀ i, k < X i) (mono : Monotone X) (pair : ∀ i j, i ≠ j → X i + X j < 6*k)
    (mass : R = ∑ i, X i) (near : 7*k ≤ R+p 0 ∧ R ≤ 7*k)
    (_law : ∀ U : Finset (Fin 3),
      ((∑ j ∈ U, p j) ≤ t ∨ 7*k+t ≤ W+(∑ j ∈ U, p j)) ∧
      ((∑ j ∈ U, p j) ≤ w ∨ 7*k+w ≤ W+(∑ j ∈ U, p j)))
    (avoid : ∀ (T : Finset (Fin 5)) (U : Finset (Fin 3)), (∑ j ∈ U, p j) ≤ (∑ i ∈ T, X i) ∨
      (∑ i ∈ T, X i)+7*k ≤ (∑ j ∈ U, p j)+R)
    (_cross : ∀ T : Finset (Fin 5), R < 5*k+p 0 ∨
      (∑ i ∈ T, X i) ≤ t ∨ R+t ≤ W+(∑ i ∈ T, X i))
    (tests : 6*k ≤ R → (∀ (f : Fin 3 → Fin 3) (l : Fin 5 → Fin 3) (c d : Fin 3),
      let Z (z : Fin 3) := (∑ j, if f j = z then p j else 0) +
        (∑ j, if l j = z then X j else 0) + (if c = z then t else 0) + (if d = z then w else 0)
      ((2*min (Z 0) (min (Z 1) (Z 2))+R+W < 2*max (Z 0) (max (Z 1) (Z 2))+11*k) ∧
        (min (Z 0) (min (Z 1) (Z 2)) < 6*k ∨ max R (W+k) < max (Z 0) (max (Z 1) (Z 2))) ∧
        ((Z 0) ≤ W ∨ W+k < (Z 0) ∨ (Z 1) < R ∧ R < (Z 2) ∨ (Z 2) < R ∧ R < (Z 1)) ∧
        ((Z 0) ≤ W ∨ W+(p 0) < (Z 0)+k ∨ (Z 0)+(Z 1) < R+W ∨ (Z 0)+(Z 2) < R+W ∨
          R+2*k < (Z 1)+(p 0) ∨ R+2*k < (Z 2)+(p 0)) ∧
        ((Z 0) ≤ W ∨ W+(p 0) < (Z 0)+k ∨ (Z 0)+2*(Z 1) < 2*R+W ∨ (Z 0)+2*(Z 2) < 2*R+W ∨
          R+4*k < (Z 1)+2*(p 0) ∨ R+4*k < (Z 2)+2*(p 0)))))
    (hk : 0 < k) (lim : p 0 ≤ 2*k) (co1 : p 1 ≤ p 0+k) (co2 : p 2 ≤ p 1+k)
    (hi : 8*p 2 < 21*k) (high : 6*k ≤ R)
    (v : ℕ → ℕ) (score : (∀ x, k < x →
      1 ≤ v x ∧ (7*k ≤ 4*x → 2 ≤ v x) ∧ (10*k ≤ 4*x → 3 ≤ v x) ∧
      (14*k ≤ 4*x → 4 ≤ v x) ∧ (17*k ≤ 4*x → 5 ≤ v x) ∧ (20*k ≤ 4*x → 6 ≤ v x))) (bad : (∑ i, v (X i)) < 6) : False := by
  have cut0_0_0_0_1 := triple_cuts_L5 X init mono v score bad
  rw [Fin.sum_univ_three] at sum
  rw [Fin.sum_univ_five] at mass
  refine triple_arithmetic_L5 p X k t w R W hk
    ⟨ord (by decide : (0 : Fin 3) ≤ 1),ord (by decide : (1 : Fin 3) ≤ 2)⟩ lo sum
    bottom top light parts (init 0) ⟨mono (by decide : (0 : Fin 5) ≤ 1),
      mono (by decide : (1 : Fin 5) ≤ 2),
      mono (by decide : (2 : Fin 5) ≤ 3),
      mono (by decide : (3 : Fin 5) ≤ 4)⟩
    (pair 3 4 (by decide)) mass ⟨high,near.2⟩ lim co1 co2 hi
    cut0_0_0_0_1
    ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simpa only [sum_pair (by decide : (0 : Fin 5) ≠ 2), sum_singleton] using avoid {0,2} {2}
  · simpa only [sum_singleton] using avoid {4} {0}
  · have h := (tests high ![0,2,1] ![0,2,2,2,1] 1 0).2.2.2.2
    simpa [Fin.sum_univ_three,Fin.sum_univ_five,add_assoc] using h
  · have h := (tests high ![0,2,1] ![1,1,2,1,0] 0 2).2.2.2.1
    simpa [Fin.sum_univ_three,Fin.sum_univ_five,add_assoc] using h
  · have h := (tests high ![0,0,2] ![0,1,1,1,2] 2 1).2.2.1
    simpa [Fin.sum_univ_three,Fin.sum_univ_five,add_assoc] using h
  · have h := (tests high ![0,1,2] ![1,2,2,2,0] 1 0).2.1
    simpa [Fin.sum_univ_three,Fin.sum_univ_five,add_assoc] using h
  · have h := (tests high ![0,1,1] ![2,1,0,0,0] 2 2).2.1
    simpa [Fin.sum_univ_three,Fin.sum_univ_five,add_assoc] using h
  · have h := (tests high ![0,1,2] ![1,2,2,2,0] 1 0).1
    simpa [Fin.sum_univ_three,Fin.sum_univ_five,add_assoc] using h
  · have h := (tests high ![0,0,1] ![1,0,0,2,2] 1 2).1
    simpa [Fin.sum_univ_three,Fin.sum_univ_five,add_assoc] using h
  · have h := (tests high ![0,1,2] ![0,1,1,1,2] 2 0).1
    simpa [Fin.sum_univ_three,Fin.sum_univ_five,add_assoc] using h
  · have h := (tests high ![0,1,1] ![2,1,0,0,0] 2 2).1
    simpa [Fin.sum_univ_three,Fin.sum_univ_five,add_assoc] using h

lemma triple_cuts_M3 {k : ℕ} (X : Fin 3 → ℕ)
    (init : ∀ i, k < X i) (mono : Monotone X)
    (v : ℕ → ℕ) (score : (∀ x, k < x →
      1 ≤ v x ∧ (21*k ≤ 16*x → 2 ≤ v x) ∧ (33*k ≤ 16*x → 3 ≤ v x) ∧
      (42*k ≤ 16*x → 4 ≤ v x) ∧ (54*k ≤ 16*x → 5 ≤ v x) ∧ (63*k ≤ 16*x → 6 ≤ v x) ∧
      (75*k ≤ 16*x → 7 ≤ v x) ∧ (80*k ≤ 16*x → 8 ≤ v x))) (bad : (∑ i, v (X i)) < 8) :
    (16*X 2 < 63*k) ∧
    (16*X 1 < 21*k ∨ 16*X 2 < 54*k) ∧
    (16*X 1 < 33*k ∨ 16*X 2 < 42*k) ∧
    (16*X 0 < 21*k ∨ 16*X 2 < 42*k) ∧
    (16*X 0 < 21*k ∨ 16*X 1 < 33*k) := by
  rw [Fin.sum_univ_three] at bad
  have := mono (by decide : (0 : Fin 3) ≤ 1)
  have := mono (by decide : (1 : Fin 3) ≤ 2)
  have cell (i) := score _ (init i)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · by_contra! h
    have := (cell 0).1
    have := (cell 1).1
    have := (cell 2).2.2.2.2.2.1 (by omega)
    omega
  · by_contra! h
    have := (cell 0).1
    have := (cell 1).2.1 (by omega)
    have := (cell 2).2.2.2.2.1 (by omega)
    omega
  · by_contra! h
    have := (cell 0).1
    have := (cell 1).2.2.1 (by omega)
    have := (cell 2).2.2.2.1 (by omega)
    omega
  · by_contra! h
    have := (cell 0).2.1 (by omega)
    have := (cell 1).2.1 (by omega)
    have := (cell 2).2.2.2.1 (by omega)
    omega
  · by_contra! h
    have := (cell 0).2.1 (by omega)
    have := (cell 1).2.2.1 (by omega)
    have := (cell 2).2.2.1 (by omega)
    omega

set_option maxHeartbeats 800000 in
lemma triple_case_M3 (p : Fin 3 → ℕ) {k : ℕ} (X : Fin 3 → ℕ) (R W t w : ℕ)
    (ord : Monotone p) (lo : k < p 0) (sum : ∑ i, p i = 7*k)
    (bottom : p 2 ≤ t) (top : t ≤ w) (light : W < 6*k) (parts : W = t+w)
    (init : ∀ i, k < X i) (mono : Monotone X) (pair : ∀ i j, i ≠ j → X i + X j < 6*k)
    (mass : R = ∑ i, X i) (near : 7*k ≤ R+p 0 ∧ R ≤ 7*k)
    (_law : ∀ U : Finset (Fin 3),
      ((∑ j ∈ U, p j) ≤ t ∨ 7*k+t ≤ W+(∑ j ∈ U, p j)) ∧
      ((∑ j ∈ U, p j) ≤ w ∨ 7*k+w ≤ W+(∑ j ∈ U, p j)))
    (avoid : ∀ (T : Finset (Fin 3)) (U : Finset (Fin 3)), (∑ j ∈ U, p j) ≤ (∑ i ∈ T, X i) ∨
      (∑ i ∈ T, X i)+7*k ≤ (∑ j ∈ U, p j)+R)
    (_cross : ∀ T : Finset (Fin 3), R < 5*k+p 0 ∨
      (∑ i ∈ T, X i) ≤ t ∨ R+t ≤ W+(∑ i ∈ T, X i))
    (tests : 6*k ≤ R → (∀ (f : Fin 3 → Fin 3) (l : Fin 3 → Fin 3) (c d : Fin 3),
      let Z (z : Fin 3) := (∑ j, if f j = z then p j else 0) +
        (∑ j, if l j = z then X j else 0) + (if c = z then t else 0) + (if d = z then w else 0)
      ((2*min (Z 0) (min (Z 1) (Z 2))+R+W < 2*max (Z 0) (max (Z 1) (Z 2))+11*k) ∧
        (min (Z 0) (min (Z 1) (Z 2)) < 6*k ∨ max R (W+k) < max (Z 0) (max (Z 1) (Z 2))) ∧
        ((Z 0) ≤ W ∨ W+k < (Z 0) ∨ (Z 1) < R ∧ R < (Z 2) ∨ (Z 2) < R ∧ R < (Z 1)) ∧
        ((Z 0) ≤ W ∨ W+(p 0) < (Z 0)+k ∨ (Z 0)+(Z 1) < R+W ∨ (Z 0)+(Z 2) < R+W ∨
          R+2*k < (Z 1)+(p 0) ∨ R+2*k < (Z 2)+(p 0)) ∧
        ((Z 0) ≤ W ∨ W+(p 0) < (Z 0)+k ∨ (Z 0)+2*(Z 1) < 2*R+W ∨ (Z 0)+2*(Z 2) < 2*R+W ∨
          R+4*k < (Z 1)+2*(p 0) ∨ R+4*k < (Z 2)+2*(p 0)))))
    (hk : 0 < k) (lim : p 0 ≤ 2*k) (co1 : p 1 ≤ p 0+k) (co2 : p 2 ≤ p 1+k)
    (base : 21*k ≤ 8*p 2) (hi : 3*p 2 < 8*k) (high : 6*k ≤ R)
    (v : ℕ → ℕ) (score : (∀ x, k < x →
      1 ≤ v x ∧ (21*k ≤ 16*x → 2 ≤ v x) ∧ (33*k ≤ 16*x → 3 ≤ v x) ∧
      (42*k ≤ 16*x → 4 ≤ v x) ∧ (54*k ≤ 16*x → 5 ≤ v x) ∧ (63*k ≤ 16*x → 6 ≤ v x) ∧
      (75*k ≤ 16*x → 7 ≤ v x) ∧ (80*k ≤ 16*x → 8 ≤ v x))) (bad : (∑ i, v (X i)) < 8) : False := by
  obtain ⟨cut0_0_5,cut0_1_4,cut0_2_3,cut1_1_3,cut1_2_2⟩ :=
    triple_cuts_M3 X init mono v score bad
  rw [Fin.sum_univ_three] at sum
  rw [Fin.sum_univ_three] at mass
  refine triple_arithmetic_M3 p X k t w R W hk
    ⟨ord (by decide : (0 : Fin 3) ≤ 1),ord (by decide : (1 : Fin 3) ≤ 2)⟩ lo sum
    bottom top light parts (init 0) ⟨mono (by decide : (0 : Fin 3) ≤ 1),
      mono (by decide : (1 : Fin 3) ≤ 2)⟩
    (pair 1 2 (by decide)) mass ⟨high,near.2⟩ lim co1 co2 base hi
    cut0_0_5 cut0_1_4 cut0_2_3 cut1_1_3 cut1_2_2
    ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simpa only [sum_pair (by decide : (0 : Fin 3) ≠ 1), sum_singleton] using avoid {0,1} {2}
  · simpa only [sum_singleton] using avoid {0} {0}
  · simpa only [sum_singleton] using avoid {1} {1}
  · simpa only [sum_singleton] using avoid {2} {2}
  · have h := (tests high ![2,1,1] ![1,2,0] 2 0).2.2.1
    simpa [Fin.sum_univ_three,add_assoc] using h
  · have h := (tests high ![2,1,0] ![1,2,0] 1 2).2.2.1
    simpa [Fin.sum_univ_three,add_assoc] using h
  · have h := (tests high ![1,0,2] ![2,1,0] 1 2).2.2.1
    simpa [Fin.sum_univ_three,add_assoc] using h
  · have h := (tests high ![2,2,1] ![1,2,0] 1 0).2.2.1
    simpa [Fin.sum_univ_three,add_assoc] using h
  · have h := (tests high ![0,1,0] ![1,0,2] 2 1).2.1
    simpa [Fin.sum_univ_three,add_assoc] using h
  · have h := (tests high ![0,1,1] ![1,0,2] 0 2).2.1
    simpa [Fin.sum_univ_three,add_assoc] using h
  · have h := (tests high ![0,1,1] ![1,0,2] 0 2).1
    simpa [Fin.sum_univ_three,add_assoc] using h
  · have h := (tests high ![0,0,1] ![1,0,2] 1 2).1
    simpa [Fin.sum_univ_three,add_assoc] using h

lemma triple_cuts_M4 {k : ℕ} (X : Fin 4 → ℕ)
    (init : ∀ i, k < X i) (mono : Monotone X)
    (v : ℕ → ℕ) (score : (∀ x, k < x →
      1 ≤ v x ∧ (21*k ≤ 16*x → 2 ≤ v x) ∧ (33*k ≤ 16*x → 3 ≤ v x) ∧
      (42*k ≤ 16*x → 4 ≤ v x) ∧ (54*k ≤ 16*x → 5 ≤ v x) ∧ (63*k ≤ 16*x → 6 ≤ v x) ∧
      (75*k ≤ 16*x → 7 ≤ v x) ∧ (80*k ≤ 16*x → 8 ≤ v x))) (bad : (∑ i, v (X i)) < 8) :
    (16*X 2 < 21*k ∨ 16*X 3 < 42*k) ∧
    (16*X 1 < 21*k ∨ 16*X 3 < 33*k) ∧
    (16*X 0 < 21*k) := by
  rw [Fin.sum_univ_four] at bad
  have := mono (by decide : (0 : Fin 4) ≤ 1)
  have := mono (by decide : (1 : Fin 4) ≤ 2)
  have := mono (by decide : (2 : Fin 4) ≤ 3)
  have cell (i) := score _ (init i)
  refine ⟨?_, ?_, ?_⟩
  · by_contra! h
    have := (cell 0).1
    have := (cell 1).1
    have := (cell 2).2.1 (by omega)
    have := (cell 3).2.2.2.1 (by omega)
    omega
  · by_contra! h
    have := (cell 0).1
    have := (cell 1).2.1 (by omega)
    have := (cell 2).2.1 (by omega)
    have := (cell 3).2.2.1 (by omega)
    omega
  · by_contra! h
    have := (cell 0).2.1 (by omega)
    have := (cell 1).2.1 (by omega)
    have := (cell 2).2.1 (by omega)
    have := (cell 3).2.1 (by omega)
    omega

set_option maxHeartbeats 800000 in
lemma triple_case_M4 (p : Fin 3 → ℕ) {k : ℕ} (X : Fin 4 → ℕ) (R W t w : ℕ)
    (ord : Monotone p) (lo : k < p 0) (sum : ∑ i, p i = 7*k)
    (bottom : p 2 ≤ t) (top : t ≤ w) (light : W < 6*k) (parts : W = t+w)
    (init : ∀ i, k < X i) (mono : Monotone X) (pair : ∀ i j, i ≠ j → X i + X j < 6*k)
    (mass : R = ∑ i, X i) (near : 7*k ≤ R+p 0 ∧ R ≤ 7*k)
    (_law : ∀ U : Finset (Fin 3),
      ((∑ j ∈ U, p j) ≤ t ∨ 7*k+t ≤ W+(∑ j ∈ U, p j)) ∧
      ((∑ j ∈ U, p j) ≤ w ∨ 7*k+w ≤ W+(∑ j ∈ U, p j)))
    (avoid : ∀ (T : Finset (Fin 4)) (U : Finset (Fin 3)), (∑ j ∈ U, p j) ≤ (∑ i ∈ T, X i) ∨
      (∑ i ∈ T, X i)+7*k ≤ (∑ j ∈ U, p j)+R)
    (cross : ∀ T : Finset (Fin 4), R < 5*k+p 0 ∨
      (∑ i ∈ T, X i) ≤ t ∨ R+t ≤ W+(∑ i ∈ T, X i))
    (tests : 6*k ≤ R → (∀ (f : Fin 3 → Fin 3) (l : Fin 4 → Fin 3) (c d : Fin 3),
      let Z (z : Fin 3) := (∑ j, if f j = z then p j else 0) +
        (∑ j, if l j = z then X j else 0) + (if c = z then t else 0) + (if d = z then w else 0)
      ((2*min (Z 0) (min (Z 1) (Z 2))+R+W < 2*max (Z 0) (max (Z 1) (Z 2))+11*k) ∧
        (min (Z 0) (min (Z 1) (Z 2)) < 6*k ∨ max R (W+k) < max (Z 0) (max (Z 1) (Z 2))) ∧
        ((Z 0) ≤ W ∨ W+k < (Z 0) ∨ (Z 1) < R ∧ R < (Z 2) ∨ (Z 2) < R ∧ R < (Z 1)) ∧
        ((Z 0) ≤ W ∨ W+(p 0) < (Z 0)+k ∨ (Z 0)+(Z 1) < R+W ∨ (Z 0)+(Z 2) < R+W ∨
          R+2*k < (Z 1)+(p 0) ∨ R+2*k < (Z 2)+(p 0)) ∧
        ((Z 0) ≤ W ∨ W+(p 0) < (Z 0)+k ∨ (Z 0)+2*(Z 1) < 2*R+W ∨ (Z 0)+2*(Z 2) < 2*R+W ∨
          R+4*k < (Z 1)+2*(p 0) ∨ R+4*k < (Z 2)+2*(p 0)))))
    (hk : 0 < k) (lim : p 0 ≤ 2*k) (co1 : p 1 ≤ p 0+k) (co2 : p 2 ≤ p 1+k)
    (base : 21*k ≤ 8*p 2) (hi : 3*p 2 < 8*k) (high : 6*k ≤ R)
    (v : ℕ → ℕ) (score : (∀ x, k < x →
      1 ≤ v x ∧ (21*k ≤ 16*x → 2 ≤ v x) ∧ (33*k ≤ 16*x → 3 ≤ v x) ∧
      (42*k ≤ 16*x → 4 ≤ v x) ∧ (54*k ≤ 16*x → 5 ≤ v x) ∧ (63*k ≤ 16*x → 6 ≤ v x) ∧
      (75*k ≤ 16*x → 7 ≤ v x) ∧ (80*k ≤ 16*x → 8 ≤ v x))) (bad : (∑ i, v (X i)) < 8) : False := by
  obtain ⟨cut0_0_1_3,cut0_1_1_2,cut1_1_1_1⟩ :=
    triple_cuts_M4 X init mono v score bad
  rw [Fin.sum_univ_three] at sum
  rw [Fin.sum_univ_four] at mass
  refine triple_arithmetic_M4 p X k t w R W hk
    ⟨ord (by decide : (0 : Fin 3) ≤ 1),ord (by decide : (1 : Fin 3) ≤ 2)⟩ lo sum
    bottom top light parts (init 0) ⟨mono (by decide : (0 : Fin 4) ≤ 1),
      mono (by decide : (1 : Fin 4) ≤ 2),
      mono (by decide : (2 : Fin 4) ≤ 3)⟩
    (pair 2 3 (by decide)) mass ⟨high,near.2⟩ lim co1 co2 base hi
    cut0_0_1_3 cut0_1_1_2 cut1_1_1_1
    ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simpa only [sum_singleton] using cross {3}
  · simpa only [sum_pair (by decide : (1 : Fin 4) ≠ 2), sum_singleton] using avoid {1,2} {2}
  · simpa only [sum_singleton] using avoid {0} {0}
  · simpa only [sum_singleton] using avoid {1} {0}
  · simpa only [sum_singleton] using avoid {3} {1}
  · simpa only [sum_singleton] using avoid {3} {2}
  · have h := (tests high ![0,2,1] ![1,2,0,0] 1 2).2.2.2.1
    simpa [Fin.sum_univ_three,Fin.sum_univ_four,add_assoc] using h
  · have h := (tests high ![2,1,2] ![1,0,0,2] 1 0).2.2.1
    simpa [Fin.sum_univ_three,Fin.sum_univ_four,add_assoc] using h
  · have h := (tests high ![0,2,1] ![1,2,0,0] 1 2).2.2.1
    simpa [Fin.sum_univ_three,Fin.sum_univ_four,add_assoc] using h
  · have h := (tests high ![0,1,2] ![1,2,2,0] 0 1).2.1
    simpa [Fin.sum_univ_three,Fin.sum_univ_four,add_assoc] using h
  · have h := (tests high ![0,1,1] ![1,2,0,2] 2 0).2.1
    simpa [Fin.sum_univ_three,Fin.sum_univ_four,add_assoc] using h
  · have h := (tests high ![0,1,2] ![2,1,0,0] 2 1).2.1
    simpa [Fin.sum_univ_three,Fin.sum_univ_four,add_assoc] using h
  · have h := (tests high ![0,1,0] ![1,2,2,0] 1 2).1
    simpa [Fin.sum_univ_three,Fin.sum_univ_four,add_assoc] using h
  · have h := (tests high ![0,1,1] ![1,2,0,2] 2 0).1
    simpa [Fin.sum_univ_three,Fin.sum_univ_four,add_assoc] using h
  · have h := (tests high ![0,1,1] ![0,1,0,2] 0 2).1
    simpa [Fin.sum_univ_three,Fin.sum_univ_four,add_assoc] using h
  · have h := (tests high ![0,1,2] ![2,1,0,0] 2 1).1
    simpa [Fin.sum_univ_three,Fin.sum_univ_four,add_assoc] using h

lemma triple_cuts_M5 {k : ℕ} (X : Fin 5 → ℕ)
    (init : ∀ i, k < X i) (mono : Monotone X)
    (v : ℕ → ℕ) (score : (∀ x, k < x →
      1 ≤ v x ∧ (21*k ≤ 16*x → 2 ≤ v x) ∧ (33*k ≤ 16*x → 3 ≤ v x) ∧
      (42*k ≤ 16*x → 4 ≤ v x) ∧ (54*k ≤ 16*x → 5 ≤ v x) ∧ (63*k ≤ 16*x → 6 ≤ v x) ∧
      (75*k ≤ 16*x → 7 ≤ v x) ∧ (80*k ≤ 16*x → 8 ≤ v x))) (bad : (∑ i, v (X i)) < 8) :
    (16*X 4 < 42*k) ∧
    (16*X 2 < 21*k) := by
  rw [Fin.sum_univ_five] at bad
  have := mono (by decide : (0 : Fin 5) ≤ 1)
  have := mono (by decide : (1 : Fin 5) ≤ 2)
  have := mono (by decide : (2 : Fin 5) ≤ 3)
  have := mono (by decide : (3 : Fin 5) ≤ 4)
  have cell (i) := score _ (init i)
  refine ⟨?_, ?_⟩
  · by_contra! h
    have := (cell 0).1
    have := (cell 1).1
    have := (cell 2).1
    have := (cell 3).1
    have := (cell 4).2.2.2.1 (by omega)
    omega
  · by_contra! h
    have := (cell 0).1
    have := (cell 1).1
    have := (cell 2).2.1 (by omega)
    have := (cell 3).2.1 (by omega)
    have := (cell 4).2.1 (by omega)
    omega

set_option maxHeartbeats 800000 in
lemma triple_case_M5 (p : Fin 3 → ℕ) {k : ℕ} (X : Fin 5 → ℕ) (R W t w : ℕ)
    (ord : Monotone p) (lo : k < p 0) (sum : ∑ i, p i = 7*k)
    (bottom : p 2 ≤ t) (top : t ≤ w) (light : W < 6*k) (parts : W = t+w)
    (init : ∀ i, k < X i) (mono : Monotone X) (pair : ∀ i j, i ≠ j → X i + X j < 6*k)
    (mass : R = ∑ i, X i) (near : 7*k ≤ R+p 0 ∧ R ≤ 7*k)
    (_law : ∀ U : Finset (Fin 3),
      ((∑ j ∈ U, p j) ≤ t ∨ 7*k+t ≤ W+(∑ j ∈ U, p j)) ∧
      ((∑ j ∈ U, p j) ≤ w ∨ 7*k+w ≤ W+(∑ j ∈ U, p j)))
    (avoid : ∀ (T : Finset (Fin 5)) (U : Finset (Fin 3)), (∑ j ∈ U, p j) ≤ (∑ i ∈ T, X i) ∨
      (∑ i ∈ T, X i)+7*k ≤ (∑ j ∈ U, p j)+R)
    (cross : ∀ T : Finset (Fin 5), R < 5*k+p 0 ∨
      (∑ i ∈ T, X i) ≤ t ∨ R+t ≤ W+(∑ i ∈ T, X i))
    (tests : 6*k ≤ R → (∀ (f : Fin 3 → Fin 3) (l : Fin 5 → Fin 3) (c d : Fin 3),
      let Z (z : Fin 3) := (∑ j, if f j = z then p j else 0) +
        (∑ j, if l j = z then X j else 0) + (if c = z then t else 0) + (if d = z then w else 0)
      ((2*min (Z 0) (min (Z 1) (Z 2))+R+W < 2*max (Z 0) (max (Z 1) (Z 2))+11*k) ∧
        (min (Z 0) (min (Z 1) (Z 2)) < 6*k ∨ max R (W+k) < max (Z 0) (max (Z 1) (Z 2))) ∧
        ((Z 0) ≤ W ∨ W+k < (Z 0) ∨ (Z 1) < R ∧ R < (Z 2) ∨ (Z 2) < R ∧ R < (Z 1)) ∧
        ((Z 0) ≤ W ∨ W+(p 0) < (Z 0)+k ∨ (Z 0)+(Z 1) < R+W ∨ (Z 0)+(Z 2) < R+W ∨
          R+2*k < (Z 1)+(p 0) ∨ R+2*k < (Z 2)+(p 0)) ∧
        ((Z 0) ≤ W ∨ W+(p 0) < (Z 0)+k ∨ (Z 0)+2*(Z 1) < 2*R+W ∨ (Z 0)+2*(Z 2) < 2*R+W ∨
          R+4*k < (Z 1)+2*(p 0) ∨ R+4*k < (Z 2)+2*(p 0)))))
    (hk : 0 < k) (lim : p 0 ≤ 2*k) (co1 : p 1 ≤ p 0+k) (co2 : p 2 ≤ p 1+k)
    (base : 21*k ≤ 8*p 2) (hi : 3*p 2 < 8*k) (high : 6*k ≤ R)
    (v : ℕ → ℕ) (score : (∀ x, k < x →
      1 ≤ v x ∧ (21*k ≤ 16*x → 2 ≤ v x) ∧ (33*k ≤ 16*x → 3 ≤ v x) ∧
      (42*k ≤ 16*x → 4 ≤ v x) ∧ (54*k ≤ 16*x → 5 ≤ v x) ∧ (63*k ≤ 16*x → 6 ≤ v x) ∧
      (75*k ≤ 16*x → 7 ≤ v x) ∧ (80*k ≤ 16*x → 8 ≤ v x))) (bad : (∑ i, v (X i)) < 8) : False := by
  obtain ⟨cut0_0_0_0_3,cut0_0_1_1_1⟩ :=
    triple_cuts_M5 X init mono v score bad
  rw [Fin.sum_univ_three] at sum
  rw [Fin.sum_univ_five] at mass
  refine triple_arithmetic_M5 p X k t w R W hk
    ⟨ord (by decide : (0 : Fin 3) ≤ 1),ord (by decide : (1 : Fin 3) ≤ 2)⟩ lo sum
    bottom top light parts (init 0) ⟨mono (by decide : (0 : Fin 5) ≤ 1),
      mono (by decide : (1 : Fin 5) ≤ 2),
      mono (by decide : (2 : Fin 5) ≤ 3),
      mono (by decide : (3 : Fin 5) ≤ 4)⟩
    (pair 3 4 (by decide)) mass ⟨high,near.2⟩ lim co1 co2 base hi
    cut0_0_0_0_3 cut0_0_1_1_1
    ?_ ?_
    ?_ ?_ ?_
  · simpa only [sum_insert (by decide : (0 : Fin 5) ∉ ({1,2} : Finset (Fin 5))), sum_pair (by decide : (1 : Fin 5) ≠ 2), add_assoc] using cross {0,1,2}
  · simpa only [sum_pair (by decide : (1 : Fin 5) ≠ 2), sum_singleton] using avoid {1,2} {2}
  · have h := (tests high ![2,2,1] ![1,2,2,0,0] 1 0).2.2.1
    simpa [Fin.sum_univ_three,Fin.sum_univ_five,add_assoc] using h
  · have h := (tests high ![0,0,1] ![1,0,0,2,2] 1 2).1
    simpa [Fin.sum_univ_three,Fin.sum_univ_five,add_assoc] using h
  · have h := (tests high ![0,1,0] ![0,2,0,1,2] 1 2).1
    simpa [Fin.sum_univ_three,Fin.sum_univ_five,add_assoc] using h

set_option maxHeartbeats 800000 in
lemma triple_case_M6 (p : Fin 3 → ℕ) {k : ℕ} (X : Fin 6 → ℕ) (R W t w : ℕ)
    (ord : Monotone p) (lo : k < p 0) (sum : ∑ i, p i = 7*k)
    (bottom : p 2 ≤ t) (top : t ≤ w) (light : W < 6*k) (parts : W = t+w)
    (init : ∀ i, k < X i) (mono : Monotone X) (pair : ∀ i j, i ≠ j → X i + X j < 6*k)
    (mass : R = ∑ i, X i) (near : 7*k ≤ R+p 0 ∧ R ≤ 7*k)
    (_law : ∀ U : Finset (Fin 3),
      ((∑ j ∈ U, p j) ≤ t ∨ 7*k+t ≤ W+(∑ j ∈ U, p j)) ∧
      ((∑ j ∈ U, p j) ≤ w ∨ 7*k+w ≤ W+(∑ j ∈ U, p j)))
    (avoid : ∀ (T : Finset (Fin 6)) (U : Finset (Fin 3)), (∑ j ∈ U, p j) ≤ (∑ i ∈ T, X i) ∨
      (∑ i ∈ T, X i)+7*k ≤ (∑ j ∈ U, p j)+R)
    (_cross : ∀ T : Finset (Fin 6), R < 5*k+p 0 ∨
      (∑ i ∈ T, X i) ≤ t ∨ R+t ≤ W+(∑ i ∈ T, X i))
    (tests : 6*k ≤ R → (∀ (f : Fin 3 → Fin 3) (l : Fin 6 → Fin 3) (c d : Fin 3),
      let Z (z : Fin 3) := (∑ j, if f j = z then p j else 0) +
        (∑ j, if l j = z then X j else 0) + (if c = z then t else 0) + (if d = z then w else 0)
      ((2*min (Z 0) (min (Z 1) (Z 2))+R+W < 2*max (Z 0) (max (Z 1) (Z 2))+11*k) ∧
        (min (Z 0) (min (Z 1) (Z 2)) < 6*k ∨ max R (W+k) < max (Z 0) (max (Z 1) (Z 2))) ∧
        ((Z 0) ≤ W ∨ W+k < (Z 0) ∨ (Z 1) < R ∧ R < (Z 2) ∨ (Z 2) < R ∧ R < (Z 1)) ∧
        ((Z 0) ≤ W ∨ W+(p 0) < (Z 0)+k ∨ (Z 0)+(Z 1) < R+W ∨ (Z 0)+(Z 2) < R+W ∨
          R+2*k < (Z 1)+(p 0) ∨ R+2*k < (Z 2)+(p 0)) ∧
        ((Z 0) ≤ W ∨ W+(p 0) < (Z 0)+k ∨ (Z 0)+2*(Z 1) < 2*R+W ∨ (Z 0)+2*(Z 2) < 2*R+W ∨
          R+4*k < (Z 1)+2*(p 0) ∨ R+4*k < (Z 2)+2*(p 0)))))
    (hk : 0 < k) (lim : p 0 ≤ 2*k) (co1 : p 1 ≤ p 0+k) (co2 : p 2 ≤ p 1+k)
    (base : 21*k ≤ 8*p 2) (hi : 3*p 2 < 8*k) (high : 6*k ≤ R) : False := by
  rw [Fin.sum_univ_three] at sum
  rw [Fin.sum_univ_six] at mass
  refine triple_arithmetic_M6 p X k t w R W hk
    ⟨ord (by decide : (0 : Fin 3) ≤ 1),ord (by decide : (1 : Fin 3) ≤ 2)⟩ lo sum
    bottom top light parts (init 0) ⟨mono (by decide : (0 : Fin 6) ≤ 1),
      mono (by decide : (1 : Fin 6) ≤ 2),
      mono (by decide : (2 : Fin 6) ≤ 3),
      mono (by decide : (3 : Fin 6) ≤ 4),
      mono (by decide : (4 : Fin 6) ≤ 5)⟩
    (pair 4 5 (by decide)) mass ⟨high,near.2⟩ lim co1 co2 base hi
    ?_ ?_
    ?_ ?_ ?_ ?_
  · simpa only [sum_pair (by decide : (2 : Fin 6) ≠ 3), sum_singleton] using avoid {2,3} {1}
  · simpa only [sum_pair (by decide : (3 : Fin 6) ≠ 5), sum_singleton] using avoid {3,5} {2}
  · have h := (tests high ![1,1,0] ![2,0,0,1,1,0] 2 2).2.2.2.1
    simpa [Fin.sum_univ_three,Fin.sum_univ_six,add_assoc] using h
  · have h := (tests high ![0,0,1] ![2,1,1,0,0,1] 2 2).2.1
    simpa [Fin.sum_univ_three,Fin.sum_univ_six,add_assoc] using h
  · have h := (tests high ![0,1,0] ![2,0,0,2,2,1] 1 2).1
    simpa [Fin.sum_univ_three,Fin.sum_univ_six,add_assoc] using h
  · have h := (tests high ![0,0,1] ![2,1,1,0,0,1] 2 2).1
    simpa [Fin.sum_univ_three,Fin.sum_univ_six,add_assoc] using h

lemma triple_cuts_H3 {k : ℕ} (X : Fin 3 → ℕ)
    (init : ∀ i, k < X i) (mono : Monotone X)
    (v : ℕ → ℕ) (score : (∀ x, k < x →
      2 ≤ v x ∧ (4*k ≤ 3*x → 3 ≤ v x) ∧ (6*k ≤ 3*x → 4 ≤ v x) ∧
      (7*k ≤ 3*x → 5 ≤ v x) ∧ (8*k ≤ 3*x → 6 ≤ v x) ∧ (10*k ≤ 3*x → 7 ≤ v x) ∧
      (11*k ≤ 3*x → 8 ≤ v x) ∧ (12*k ≤ 3*x → 9 ≤ v x) ∧ (14*k ≤ 3*x → 10 ≤ v x) ∧
      (15*k ≤ 3*x → 12 ≤ v x))) (bad : (∑ i, v (X i)) < 12) :
    (3*X 2 < 11*k) ∧
    (3*X 1 < 4*k ∨ 3*X 2 < 10*k) ∧
    (3*X 1 < 6*k ∨ 3*X 2 < 8*k) ∧
    (3*X 0 < 4*k ∨ 3*X 2 < 8*k) ∧
    (3*X 0 < 4*k ∨ 3*X 1 < 6*k ∨ 3*X 2 < 7*k) ∧
    (3*X 0 < 6*k) := by
  rw [Fin.sum_univ_three] at bad
  have := mono (by decide : (0 : Fin 3) ≤ 1)
  have := mono (by decide : (1 : Fin 3) ≤ 2)
  have cell (i) := score _ (init i)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · by_contra! h
    have := (cell 0).1
    have := (cell 1).1
    have := (cell 2).2.2.2.2.2.2.1 (by omega)
    omega
  · by_contra! h
    have := (cell 0).1
    have := (cell 1).2.1 (by omega)
    have := (cell 2).2.2.2.2.2.1 (by omega)
    omega
  · by_contra! h
    have := (cell 0).1
    have := (cell 1).2.2.1 (by omega)
    have := (cell 2).2.2.2.2.1 (by omega)
    omega
  · by_contra! h
    have := (cell 0).2.1 (by omega)
    have := (cell 1).2.1 (by omega)
    have := (cell 2).2.2.2.2.1 (by omega)
    omega
  · by_contra! h
    have := (cell 0).2.1 (by omega)
    have := (cell 1).2.2.1 (by omega)
    have := (cell 2).2.2.2.1 (by omega)
    omega
  · by_contra! h
    have := (cell 0).2.2.1 (by omega)
    have := (cell 1).2.2.1 (by omega)
    have := (cell 2).2.2.1 (by omega)
    omega

set_option maxHeartbeats 800000 in
lemma triple_case_H3 (p : Fin 3 → ℕ) {k : ℕ} (X : Fin 3 → ℕ) (R W t w : ℕ)
    (ord : Monotone p) (lo : k < p 0) (sum : ∑ i, p i = 7*k)
    (bottom : p 2 ≤ t) (top : t ≤ w) (light : W < 6*k) (parts : W = t+w)
    (init : ∀ i, k < X i) (mono : Monotone X) (pair : ∀ i j, i ≠ j → X i + X j < 6*k)
    (mass : R = ∑ i, X i) (near : 7*k ≤ R+p 0 ∧ R ≤ 7*k)
    (_law : ∀ U : Finset (Fin 3),
      ((∑ j ∈ U, p j) ≤ t ∨ 7*k+t ≤ W+(∑ j ∈ U, p j)) ∧
      ((∑ j ∈ U, p j) ≤ w ∨ 7*k+w ≤ W+(∑ j ∈ U, p j)))
    (avoid : ∀ (T : Finset (Fin 3)) (U : Finset (Fin 3)), (∑ j ∈ U, p j) ≤ (∑ i ∈ T, X i) ∨
      (∑ i ∈ T, X i)+7*k ≤ (∑ j ∈ U, p j)+R)
    (_cross : ∀ T : Finset (Fin 3), R < 5*k+p 0 ∨
      (∑ i ∈ T, X i) ≤ t ∨ R+t ≤ W+(∑ i ∈ T, X i))
    (tests : 6*k ≤ R → (∀ (f : Fin 3 → Fin 3) (l : Fin 3 → Fin 3) (c d : Fin 3),
      let Z (z : Fin 3) := (∑ j, if f j = z then p j else 0) +
        (∑ j, if l j = z then X j else 0) + (if c = z then t else 0) + (if d = z then w else 0)
      ((2*min (Z 0) (min (Z 1) (Z 2))+R+W < 2*max (Z 0) (max (Z 1) (Z 2))+11*k) ∧
        (min (Z 0) (min (Z 1) (Z 2)) < 6*k ∨ max R (W+k) < max (Z 0) (max (Z 1) (Z 2))) ∧
        ((Z 0) ≤ W ∨ W+k < (Z 0) ∨ (Z 1) < R ∧ R < (Z 2) ∨ (Z 2) < R ∧ R < (Z 1)) ∧
        ((Z 0) ≤ W ∨ W+(p 0) < (Z 0)+k ∨ (Z 0)+(Z 1) < R+W ∨ (Z 0)+(Z 2) < R+W ∨
          R+2*k < (Z 1)+(p 0) ∨ R+2*k < (Z 2)+(p 0)) ∧
        ((Z 0) ≤ W ∨ W+(p 0) < (Z 0)+k ∨ (Z 0)+2*(Z 1) < 2*R+W ∨ (Z 0)+2*(Z 2) < 2*R+W ∨
          R+4*k < (Z 1)+2*(p 0) ∨ R+4*k < (Z 2)+2*(p 0)))))
    (hk : 0 < k) (lim : p 0 ≤ 2*k) (co1 : p 1 ≤ p 0+k) (co2 : p 2 ≤ p 1+k)
    (base : 8*k ≤ 3*p 2) (high : 6*k ≤ R)
    (v : ℕ → ℕ) (score : (∀ x, k < x →
      2 ≤ v x ∧ (4*k ≤ 3*x → 3 ≤ v x) ∧ (6*k ≤ 3*x → 4 ≤ v x) ∧
      (7*k ≤ 3*x → 5 ≤ v x) ∧ (8*k ≤ 3*x → 6 ≤ v x) ∧ (10*k ≤ 3*x → 7 ≤ v x) ∧
      (11*k ≤ 3*x → 8 ≤ v x) ∧ (12*k ≤ 3*x → 9 ≤ v x) ∧ (14*k ≤ 3*x → 10 ≤ v x) ∧
      (15*k ≤ 3*x → 12 ≤ v x))) (bad : (∑ i, v (X i)) < 12) : False := by
  obtain ⟨cut0_0_6,cut0_1_5,cut0_2_4,cut1_1_4,cut1_2_3,cut2_2_2⟩ :=
    triple_cuts_H3 X init mono v score bad
  rw [Fin.sum_univ_three] at sum
  rw [Fin.sum_univ_three] at mass
  refine triple_arithmetic_H3 p X k t w R W hk
    ⟨ord (by decide : (0 : Fin 3) ≤ 1),ord (by decide : (1 : Fin 3) ≤ 2)⟩ lo sum
    bottom top light parts (init 0) ⟨mono (by decide : (0 : Fin 3) ≤ 1),
      mono (by decide : (1 : Fin 3) ≤ 2)⟩
    (pair 1 2 (by decide)) mass ⟨high,near.2⟩ lim co1 co2 base
    cut0_0_6 cut0_1_5 cut0_2_4 cut1_1_4 cut1_2_3 cut2_2_2
    ?_ ?_ ?_ ?_
    ?_ ?_
  · simpa only [sum_singleton] using avoid {0} {0}
  · simpa only [sum_singleton] using avoid {0} {1}
  · simpa only [sum_singleton] using avoid {1} {1}
  · simpa only [sum_singleton] using avoid {2} {2}
  · have h := (tests high ![2,1,2] ![1,2,0] 1 0).2.2.2.1
    simpa [Fin.sum_univ_three,add_assoc] using h
  · have h := (tests high ![0,1,0] ![1,0,2] 1 2).2.1
    simpa [Fin.sum_univ_three,add_assoc] using h

lemma triple_cuts_H4 {k : ℕ} (X : Fin 4 → ℕ)
    (init : ∀ i, k < X i) (mono : Monotone X)
    (v : ℕ → ℕ) (score : (∀ x, k < x →
      2 ≤ v x ∧ (4*k ≤ 3*x → 3 ≤ v x) ∧ (6*k ≤ 3*x → 4 ≤ v x) ∧
      (7*k ≤ 3*x → 5 ≤ v x) ∧ (8*k ≤ 3*x → 6 ≤ v x) ∧ (10*k ≤ 3*x → 7 ≤ v x) ∧
      (11*k ≤ 3*x → 8 ≤ v x) ∧ (12*k ≤ 3*x → 9 ≤ v x) ∧ (14*k ≤ 3*x → 10 ≤ v x) ∧
      (15*k ≤ 3*x → 12 ≤ v x))) (bad : (∑ i, v (X i)) < 12) :
    (3*X 3 < 8*k) ∧
    (3*X 2 < 4*k ∨ 3*X 3 < 7*k) ∧
    (3*X 2 < 6*k) ∧
    (3*X 1 < 4*k ∨ 3*X 3 < 6*k) ∧
    (3*X 0 < 4*k) := by
  rw [Fin.sum_univ_four] at bad
  have := mono (by decide : (0 : Fin 4) ≤ 1)
  have := mono (by decide : (1 : Fin 4) ≤ 2)
  have := mono (by decide : (2 : Fin 4) ≤ 3)
  have cell (i) := score _ (init i)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · by_contra! h
    have := (cell 0).1
    have := (cell 1).1
    have := (cell 2).1
    have := (cell 3).2.2.2.2.1 (by omega)
    omega
  · by_contra! h
    have := (cell 0).1
    have := (cell 1).1
    have := (cell 2).2.1 (by omega)
    have := (cell 3).2.2.2.1 (by omega)
    omega
  · by_contra! h
    have := (cell 0).1
    have := (cell 1).1
    have := (cell 2).2.2.1 (by omega)
    have := (cell 3).2.2.1 (by omega)
    omega
  · by_contra! h
    have := (cell 0).1
    have := (cell 1).2.1 (by omega)
    have := (cell 2).2.1 (by omega)
    have := (cell 3).2.2.1 (by omega)
    omega
  · by_contra! h
    have := (cell 0).2.1 (by omega)
    have := (cell 1).2.1 (by omega)
    have := (cell 2).2.1 (by omega)
    have := (cell 3).2.1 (by omega)
    omega

set_option maxHeartbeats 800000 in
lemma triple_case_H4 (p : Fin 3 → ℕ) {k : ℕ} (X : Fin 4 → ℕ) (R W t w : ℕ)
    (ord : Monotone p) (lo : k < p 0) (sum : ∑ i, p i = 7*k)
    (bottom : p 2 ≤ t) (top : t ≤ w) (light : W < 6*k) (parts : W = t+w)
    (init : ∀ i, k < X i) (mono : Monotone X) (pair : ∀ i j, i ≠ j → X i + X j < 6*k)
    (mass : R = ∑ i, X i) (near : 7*k ≤ R+p 0 ∧ R ≤ 7*k)
    (_law : ∀ U : Finset (Fin 3),
      ((∑ j ∈ U, p j) ≤ t ∨ 7*k+t ≤ W+(∑ j ∈ U, p j)) ∧
      ((∑ j ∈ U, p j) ≤ w ∨ 7*k+w ≤ W+(∑ j ∈ U, p j)))
    (avoid : ∀ (T : Finset (Fin 4)) (U : Finset (Fin 3)), (∑ j ∈ U, p j) ≤ (∑ i ∈ T, X i) ∨
      (∑ i ∈ T, X i)+7*k ≤ (∑ j ∈ U, p j)+R)
    (cross : ∀ T : Finset (Fin 4), R < 5*k+p 0 ∨
      (∑ i ∈ T, X i) ≤ t ∨ R+t ≤ W+(∑ i ∈ T, X i))
    (tests : 6*k ≤ R → (∀ (f : Fin 3 → Fin 3) (l : Fin 4 → Fin 3) (c d : Fin 3),
      let Z (z : Fin 3) := (∑ j, if f j = z then p j else 0) +
        (∑ j, if l j = z then X j else 0) + (if c = z then t else 0) + (if d = z then w else 0)
      ((2*min (Z 0) (min (Z 1) (Z 2))+R+W < 2*max (Z 0) (max (Z 1) (Z 2))+11*k) ∧
        (min (Z 0) (min (Z 1) (Z 2)) < 6*k ∨ max R (W+k) < max (Z 0) (max (Z 1) (Z 2))) ∧
        ((Z 0) ≤ W ∨ W+k < (Z 0) ∨ (Z 1) < R ∧ R < (Z 2) ∨ (Z 2) < R ∧ R < (Z 1)) ∧
        ((Z 0) ≤ W ∨ W+(p 0) < (Z 0)+k ∨ (Z 0)+(Z 1) < R+W ∨ (Z 0)+(Z 2) < R+W ∨
          R+2*k < (Z 1)+(p 0) ∨ R+2*k < (Z 2)+(p 0)) ∧
        ((Z 0) ≤ W ∨ W+(p 0) < (Z 0)+k ∨ (Z 0)+2*(Z 1) < 2*R+W ∨ (Z 0)+2*(Z 2) < 2*R+W ∨
          R+4*k < (Z 1)+2*(p 0) ∨ R+4*k < (Z 2)+2*(p 0)))))
    (hk : 0 < k) (lim : p 0 ≤ 2*k) (co1 : p 1 ≤ p 0+k) (co2 : p 2 ≤ p 1+k)
    (base : 8*k ≤ 3*p 2) (high : 6*k ≤ R)
    (v : ℕ → ℕ) (score : (∀ x, k < x →
      2 ≤ v x ∧ (4*k ≤ 3*x → 3 ≤ v x) ∧ (6*k ≤ 3*x → 4 ≤ v x) ∧
      (7*k ≤ 3*x → 5 ≤ v x) ∧ (8*k ≤ 3*x → 6 ≤ v x) ∧ (10*k ≤ 3*x → 7 ≤ v x) ∧
      (11*k ≤ 3*x → 8 ≤ v x) ∧ (12*k ≤ 3*x → 9 ≤ v x) ∧ (14*k ≤ 3*x → 10 ≤ v x) ∧
      (15*k ≤ 3*x → 12 ≤ v x))) (bad : (∑ i, v (X i)) < 12) : False := by
  obtain ⟨cut0_0_0_4,cut0_0_1_3,cut0_0_2_2,cut0_1_1_2,cut1_1_1_1⟩ :=
    triple_cuts_H4 X init mono v score bad
  rw [Fin.sum_univ_three] at sum
  rw [Fin.sum_univ_four] at mass
  refine triple_arithmetic_H4 p X k t w R W hk
    ⟨ord (by decide : (0 : Fin 3) ≤ 1),ord (by decide : (1 : Fin 3) ≤ 2)⟩ lo sum
    bottom top light parts (init 0) ⟨mono (by decide : (0 : Fin 4) ≤ 1),
      mono (by decide : (1 : Fin 4) ≤ 2),
      mono (by decide : (2 : Fin 4) ≤ 3)⟩
    (pair 2 3 (by decide)) mass ⟨high,near.2⟩ lim co1 co2 base
    cut0_0_0_4 cut0_0_1_3 cut0_0_2_2 cut0_1_1_2 cut1_1_1_1
    ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_
  · simpa only [sum_pair (by decide : (1 : Fin 4) ≠ 2)] using cross {1,2}
  · simpa only [sum_pair (by decide : (0 : Fin 4) ≠ 1), sum_singleton] using avoid {0,1} {2}
  · simpa only [sum_singleton] using avoid {0} {0}
  · simpa only [sum_singleton] using avoid {2} {0}
  · simpa only [sum_singleton] using avoid {2} {1}
  · simpa only [sum_singleton] using avoid {3} {1}
  · have h := (tests high ![0,2,2] ![2,0,1,1] 1 0).2.2.2.1
    simpa [Fin.sum_univ_three,Fin.sum_univ_four,add_assoc] using h
  · have h := (tests high ![0,1,0] ![1,2,0,2] 2 1).2.1
    simpa [Fin.sum_univ_three,Fin.sum_univ_four,add_assoc] using h
  · have h := (tests high ![0,1,1] ![1,0,2,2] 2 0).2.1
    simpa [Fin.sum_univ_three,Fin.sum_univ_four,add_assoc] using h
  · have h := (tests high ![0,1,0] ![1,0,2,2] 2 1).1
    simpa [Fin.sum_univ_three,Fin.sum_univ_four,add_assoc] using h

lemma triple_cuts_H5 {k : ℕ} (X : Fin 5 → ℕ)
    (init : ∀ i, k < X i) (mono : Monotone X)
    (v : ℕ → ℕ) (score : (∀ x, k < x →
      2 ≤ v x ∧ (4*k ≤ 3*x → 3 ≤ v x) ∧ (6*k ≤ 3*x → 4 ≤ v x) ∧
      (7*k ≤ 3*x → 5 ≤ v x) ∧ (8*k ≤ 3*x → 6 ≤ v x) ∧ (10*k ≤ 3*x → 7 ≤ v x) ∧
      (11*k ≤ 3*x → 8 ≤ v x) ∧ (12*k ≤ 3*x → 9 ≤ v x) ∧ (14*k ≤ 3*x → 10 ≤ v x) ∧
      (15*k ≤ 3*x → 12 ≤ v x))) (bad : (∑ i, v (X i)) < 12) :
    (3*X 4 < 6*k) ∧
    (3*X 3 < 4*k) := by
  rw [Fin.sum_univ_five] at bad
  have := mono (by decide : (0 : Fin 5) ≤ 1)
  have := mono (by decide : (1 : Fin 5) ≤ 2)
  have := mono (by decide : (2 : Fin 5) ≤ 3)
  have := mono (by decide : (3 : Fin 5) ≤ 4)
  have cell (i) := score _ (init i)
  refine ⟨?_, ?_⟩
  · by_contra! h
    have := (cell 0).1
    have := (cell 1).1
    have := (cell 2).1
    have := (cell 3).1
    have := (cell 4).2.2.1 (by omega)
    omega
  · by_contra! h
    have := (cell 0).1
    have := (cell 1).1
    have := (cell 2).1
    have := (cell 3).2.1 (by omega)
    have := (cell 4).2.1 (by omega)
    omega

set_option maxHeartbeats 800000 in
lemma triple_case_H5 (p : Fin 3 → ℕ) {k : ℕ} (X : Fin 5 → ℕ) (R W t w : ℕ)
    (ord : Monotone p) (lo : k < p 0) (sum : ∑ i, p i = 7*k)
    (bottom : p 2 ≤ t) (top : t ≤ w) (light : W < 6*k) (parts : W = t+w)
    (init : ∀ i, k < X i) (mono : Monotone X) (pair : ∀ i j, i ≠ j → X i + X j < 6*k)
    (mass : R = ∑ i, X i) (near : 7*k ≤ R+p 0 ∧ R ≤ 7*k)
    (_law : ∀ U : Finset (Fin 3),
      ((∑ j ∈ U, p j) ≤ t ∨ 7*k+t ≤ W+(∑ j ∈ U, p j)) ∧
      ((∑ j ∈ U, p j) ≤ w ∨ 7*k+w ≤ W+(∑ j ∈ U, p j)))
    (avoid : ∀ (T : Finset (Fin 5)) (U : Finset (Fin 3)), (∑ j ∈ U, p j) ≤ (∑ i ∈ T, X i) ∨
      (∑ i ∈ T, X i)+7*k ≤ (∑ j ∈ U, p j)+R)
    (cross : ∀ T : Finset (Fin 5), R < 5*k+p 0 ∨
      (∑ i ∈ T, X i) ≤ t ∨ R+t ≤ W+(∑ i ∈ T, X i))
    (tests : 6*k ≤ R → (∀ (f : Fin 3 → Fin 3) (l : Fin 5 → Fin 3) (c d : Fin 3),
      let Z (z : Fin 3) := (∑ j, if f j = z then p j else 0) +
        (∑ j, if l j = z then X j else 0) + (if c = z then t else 0) + (if d = z then w else 0)
      ((2*min (Z 0) (min (Z 1) (Z 2))+R+W < 2*max (Z 0) (max (Z 1) (Z 2))+11*k) ∧
        (min (Z 0) (min (Z 1) (Z 2)) < 6*k ∨ max R (W+k) < max (Z 0) (max (Z 1) (Z 2))) ∧
        ((Z 0) ≤ W ∨ W+k < (Z 0) ∨ (Z 1) < R ∧ R < (Z 2) ∨ (Z 2) < R ∧ R < (Z 1)) ∧
        ((Z 0) ≤ W ∨ W+(p 0) < (Z 0)+k ∨ (Z 0)+(Z 1) < R+W ∨ (Z 0)+(Z 2) < R+W ∨
          R+2*k < (Z 1)+(p 0) ∨ R+2*k < (Z 2)+(p 0)) ∧
        ((Z 0) ≤ W ∨ W+(p 0) < (Z 0)+k ∨ (Z 0)+2*(Z 1) < 2*R+W ∨ (Z 0)+2*(Z 2) < 2*R+W ∨
          R+4*k < (Z 1)+2*(p 0) ∨ R+4*k < (Z 2)+2*(p 0)))))
    (hk : 0 < k) (lim : p 0 ≤ 2*k) (co1 : p 1 ≤ p 0+k) (co2 : p 2 ≤ p 1+k)
    (base : 8*k ≤ 3*p 2) (high : 6*k ≤ R)
    (v : ℕ → ℕ) (score : (∀ x, k < x →
      2 ≤ v x ∧ (4*k ≤ 3*x → 3 ≤ v x) ∧ (6*k ≤ 3*x → 4 ≤ v x) ∧
      (7*k ≤ 3*x → 5 ≤ v x) ∧ (8*k ≤ 3*x → 6 ≤ v x) ∧ (10*k ≤ 3*x → 7 ≤ v x) ∧
      (11*k ≤ 3*x → 8 ≤ v x) ∧ (12*k ≤ 3*x → 9 ≤ v x) ∧ (14*k ≤ 3*x → 10 ≤ v x) ∧
      (15*k ≤ 3*x → 12 ≤ v x))) (bad : (∑ i, v (X i)) < 12) : False := by
  obtain ⟨cut0_0_0_0_2,cut0_0_0_1_1⟩ :=
    triple_cuts_H5 X init mono v score bad
  rw [Fin.sum_univ_three] at sum
  rw [Fin.sum_univ_five] at mass
  refine triple_arithmetic_H5 p X k t w R W hk
    ⟨ord (by decide : (0 : Fin 3) ≤ 1),ord (by decide : (1 : Fin 3) ≤ 2)⟩ lo sum
    bottom top light parts (init 0) ⟨mono (by decide : (0 : Fin 5) ≤ 1),
      mono (by decide : (1 : Fin 5) ≤ 2),
      mono (by decide : (2 : Fin 5) ≤ 3),
      mono (by decide : (3 : Fin 5) ≤ 4)⟩
    (pair 3 4 (by decide)) mass ⟨high,near.2⟩ lim co1 co2 base
    cut0_0_0_0_2 cut0_0_0_1_1
    ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_
  · simpa only [sum_insert (by decide : (0 : Fin 5) ∉ ({1,2} : Finset (Fin 5))), sum_pair (by decide : (1 : Fin 5) ≠ 2), add_assoc] using cross {0,1,2}
  · simpa only [sum_pair (by decide : (0 : Fin 5) ≠ 2), sum_singleton] using avoid {0,2} {1}
  · simpa only [sum_pair (by decide : (2 : Fin 5) ≠ 3), sum_singleton] using avoid {2,3} {2}
  · simpa only [sum_pair (by decide : (3 : Fin 5) ≠ 4), sum_singleton] using avoid {3,4} {2}
  · simpa only [sum_singleton] using avoid {4} {0}
  · simpa only [sum_singleton] using avoid {4} {1}
  · have h := (tests high ![0,1,2] ![2,2,2,1,0] 1 0).2.1
    simpa [Fin.sum_univ_three,Fin.sum_univ_five,add_assoc] using h
  · have h := (tests high ![0,1,0] ![2,2,2,1,0] 1 2).1
    simpa [Fin.sum_univ_three,Fin.sum_univ_five,add_assoc] using h

lemma dispatch_L {n : ℕ} (p : Fin 3 → ℕ) {k : ℕ} (X : Fin n → ℕ) (R W t w : ℕ)
    (ord : Monotone p) (lo : k < p 0) (sum : ∑ i, p i = 7*k)
    (bottom : k < t) (top : t ≤ w) (light : W < 6*k) (parts : W = t+w)
    (init : ∀ i, k < X i) (mono : Monotone X) (pair : ∀ i j, i ≠ j → X i + X j < 6*k)
    (mass : R = ∑ i, X i) (near : 7*k ≤ R+p 0 ∧ R ≤ 7*k)
    (law : ∀ U : Finset (Fin 3),
      ((∑ j ∈ U, p j) ≤ t ∨ 7*k+t ≤ W+(∑ j ∈ U, p j)) ∧
      ((∑ j ∈ U, p j) ≤ w ∨ 7*k+w ≤ W+(∑ j ∈ U, p j)))
    (avoid : ∀ (T : Finset (Fin n)) (U : Finset (Fin 3)), (∑ j ∈ U, p j) ≤ (∑ i ∈ T, X i) ∨
      (∑ i ∈ T, X i)+7*k ≤ (∑ j ∈ U, p j)+R)
    (cross : ∀ T : Finset (Fin n), R < 5*k+p 0 ∨
      (∑ i ∈ T, X i) ≤ t ∨ R+t ≤ W+(∑ i ∈ T, X i))
    (tests : 6*k ≤ R → (∀ (f : Fin 3 → Fin 3) (l : Fin n → Fin 3) (c d : Fin 3),
      let Z (z : Fin 3) := (∑ j, if f j = z then p j else 0) +
        (∑ j, if l j = z then X j else 0) + (if c = z then t else 0) + (if d = z then w else 0)
      ((2*min (Z 0) (min (Z 1) (Z 2))+R+W < 2*max (Z 0) (max (Z 1) (Z 2))+11*k) ∧
        (min (Z 0) (min (Z 1) (Z 2)) < 6*k ∨ max R (W+k) < max (Z 0) (max (Z 1) (Z 2))) ∧
        ((Z 0) ≤ W ∨ W+k < (Z 0) ∨ (Z 1) < R ∧ R < (Z 2) ∨ (Z 2) < R ∧ R < (Z 1)) ∧
        ((Z 0) ≤ W ∨ W+(p 0) < (Z 0)+k ∨ (Z 0)+(Z 1) < R+W ∨ (Z 0)+(Z 2) < R+W ∨
          R+2*k < (Z 1)+(p 0) ∨ R+2*k < (Z 2)+(p 0)) ∧
        ((Z 0) ≤ W ∨ W+(p 0) < (Z 0)+k ∨ (Z 0)+2*(Z 1) < 2*R+W ∨ (Z 0)+2*(Z 2) < 2*R+W ∨
          R+4*k < (Z 1)+2*(p 0) ∨ R+4*k < (Z 2)+2*(p 0)))))
    (hk : 0 < k) (lim : p 0 ≤ 2*k) (co1 : p 1 ≤ p 0+k) (co2 : p 2 ≤ p 1+k)
    (hi : 8*p 2 < 21*k) (v : ℕ → ℕ) (score : (∀ x, k < x →
      1 ≤ v x ∧ (7*k ≤ 4*x → 2 ≤ v x) ∧ (10*k ≤ 4*x → 3 ≤ v x) ∧
      (14*k ≤ 4*x → 4 ≤ v x) ∧ (17*k ≤ 4*x → 5 ≤ v x) ∧ (20*k ≤ 4*x → 6 ≤ v x)))
    (half : ∀ x, k < x → p 2 ≤ x → 3 ≤ v x)
    (full : ∀ x, k < x → 5*k ≤ x → 6 ≤ v x)
    (bad : (∑ i, v (X i)) < 6) : False := by
  have reach : p 2 ≤ t := by
    refine reaches_third p lim co1 co2 light bottom ?_
    intro i
    simpa only [sum_singleton] using (law {i}).1
  obtain ⟨high,lower,upper⟩ :=
    triple_limits p X hk lim co1 co2 init pair mass near avoid v 3 half full bad
  have extra : n ≤ 5 := by
    have le := sum_le_sum (s:=univ) (fun i _ => (score _ (init i)).1)
    rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at le
    omega
  interval_cases n
  · exact triple_case_L3 p X R W t w ord lo sum reach top light parts
      init mono pair mass near law avoid cross tests hk lim co1 co2 hi high v score bad
  · exact triple_case_L4 p X R W t w ord lo sum reach top light parts
      init mono pair mass near law avoid cross tests hk lim co1 co2 hi high v score bad
  · exact triple_case_L5 p X R W t w ord lo sum reach top light parts
      init mono pair mass near law avoid cross tests hk lim co1 co2 hi high v score bad

lemma dispatch_M {n : ℕ} (p : Fin 3 → ℕ) {k : ℕ} (X : Fin n → ℕ) (R W t w : ℕ)
    (ord : Monotone p) (lo : k < p 0) (sum : ∑ i, p i = 7*k)
    (bottom : k < t) (top : t ≤ w) (light : W < 6*k) (parts : W = t+w)
    (init : ∀ i, k < X i) (mono : Monotone X) (pair : ∀ i j, i ≠ j → X i + X j < 6*k)
    (mass : R = ∑ i, X i) (near : 7*k ≤ R+p 0 ∧ R ≤ 7*k)
    (law : ∀ U : Finset (Fin 3),
      ((∑ j ∈ U, p j) ≤ t ∨ 7*k+t ≤ W+(∑ j ∈ U, p j)) ∧
      ((∑ j ∈ U, p j) ≤ w ∨ 7*k+w ≤ W+(∑ j ∈ U, p j)))
    (avoid : ∀ (T : Finset (Fin n)) (U : Finset (Fin 3)), (∑ j ∈ U, p j) ≤ (∑ i ∈ T, X i) ∨
      (∑ i ∈ T, X i)+7*k ≤ (∑ j ∈ U, p j)+R)
    (cross : ∀ T : Finset (Fin n), R < 5*k+p 0 ∨
      (∑ i ∈ T, X i) ≤ t ∨ R+t ≤ W+(∑ i ∈ T, X i))
    (tests : 6*k ≤ R → (∀ (f : Fin 3 → Fin 3) (l : Fin n → Fin 3) (c d : Fin 3),
      let Z (z : Fin 3) := (∑ j, if f j = z then p j else 0) +
        (∑ j, if l j = z then X j else 0) + (if c = z then t else 0) + (if d = z then w else 0)
      ((2*min (Z 0) (min (Z 1) (Z 2))+R+W < 2*max (Z 0) (max (Z 1) (Z 2))+11*k) ∧
        (min (Z 0) (min (Z 1) (Z 2)) < 6*k ∨ max R (W+k) < max (Z 0) (max (Z 1) (Z 2))) ∧
        ((Z 0) ≤ W ∨ W+k < (Z 0) ∨ (Z 1) < R ∧ R < (Z 2) ∨ (Z 2) < R ∧ R < (Z 1)) ∧
        ((Z 0) ≤ W ∨ W+(p 0) < (Z 0)+k ∨ (Z 0)+(Z 1) < R+W ∨ (Z 0)+(Z 2) < R+W ∨
          R+2*k < (Z 1)+(p 0) ∨ R+2*k < (Z 2)+(p 0)) ∧
        ((Z 0) ≤ W ∨ W+(p 0) < (Z 0)+k ∨ (Z 0)+2*(Z 1) < 2*R+W ∨ (Z 0)+2*(Z 2) < 2*R+W ∨
          R+4*k < (Z 1)+2*(p 0) ∨ R+4*k < (Z 2)+2*(p 0)))))
    (hk : 0 < k) (lim : p 0 ≤ 2*k) (co1 : p 1 ≤ p 0+k) (co2 : p 2 ≤ p 1+k)
    (base : 21*k ≤ 8*p 2) (hi : 3*p 2 < 8*k) (v : ℕ → ℕ) (score : (∀ x, k < x →
      1 ≤ v x ∧ (21*k ≤ 16*x → 2 ≤ v x) ∧ (33*k ≤ 16*x → 3 ≤ v x) ∧
      (42*k ≤ 16*x → 4 ≤ v x) ∧ (54*k ≤ 16*x → 5 ≤ v x) ∧ (63*k ≤ 16*x → 6 ≤ v x) ∧
      (75*k ≤ 16*x → 7 ≤ v x) ∧ (80*k ≤ 16*x → 8 ≤ v x)))
    (half : ∀ x, k < x → p 2 ≤ x → 4 ≤ v x)
    (full : ∀ x, k < x → 5*k ≤ x → 8 ≤ v x)
    (bad : (∑ i, v (X i)) < 8) : False := by
  have reach : p 2 ≤ t := by
    refine reaches_third p lim co1 co2 light bottom ?_
    intro i
    simpa only [sum_singleton] using (law {i}).1
  obtain ⟨high,lower,upper⟩ :=
    triple_limits p X hk lim co1 co2 init pair mass near avoid v 4 half full bad
  interval_cases n
  · exact triple_case_M3 p X R W t w ord lo sum reach top light parts
      init mono pair mass near law avoid cross tests hk lim co1 co2 base hi high v score bad
  · exact triple_case_M4 p X R W t w ord lo sum reach top light parts
      init mono pair mass near law avoid cross tests hk lim co1 co2 base hi high v score bad
  · exact triple_case_M5 p X R W t w ord lo sum reach top light parts
      init mono pair mass near law avoid cross tests hk lim co1 co2 base hi high v score bad
  · exact triple_case_M6 p X R W t w ord lo sum reach top light parts
      init mono pair mass near law avoid cross tests hk lim co1 co2 base hi high

lemma dispatch_H {n : ℕ} (p : Fin 3 → ℕ) {k : ℕ} (X : Fin n → ℕ) (R W t w : ℕ)
    (ord : Monotone p) (lo : k < p 0) (sum : ∑ i, p i = 7*k)
    (bottom : k < t) (top : t ≤ w) (light : W < 6*k) (parts : W = t+w)
    (init : ∀ i, k < X i) (mono : Monotone X) (pair : ∀ i j, i ≠ j → X i + X j < 6*k)
    (mass : R = ∑ i, X i) (near : 7*k ≤ R+p 0 ∧ R ≤ 7*k)
    (law : ∀ U : Finset (Fin 3),
      ((∑ j ∈ U, p j) ≤ t ∨ 7*k+t ≤ W+(∑ j ∈ U, p j)) ∧
      ((∑ j ∈ U, p j) ≤ w ∨ 7*k+w ≤ W+(∑ j ∈ U, p j)))
    (avoid : ∀ (T : Finset (Fin n)) (U : Finset (Fin 3)), (∑ j ∈ U, p j) ≤ (∑ i ∈ T, X i) ∨
      (∑ i ∈ T, X i)+7*k ≤ (∑ j ∈ U, p j)+R)
    (cross : ∀ T : Finset (Fin n), R < 5*k+p 0 ∨
      (∑ i ∈ T, X i) ≤ t ∨ R+t ≤ W+(∑ i ∈ T, X i))
    (tests : 6*k ≤ R → (∀ (f : Fin 3 → Fin 3) (l : Fin n → Fin 3) (c d : Fin 3),
      let Z (z : Fin 3) := (∑ j, if f j = z then p j else 0) +
        (∑ j, if l j = z then X j else 0) + (if c = z then t else 0) + (if d = z then w else 0)
      ((2*min (Z 0) (min (Z 1) (Z 2))+R+W < 2*max (Z 0) (max (Z 1) (Z 2))+11*k) ∧
        (min (Z 0) (min (Z 1) (Z 2)) < 6*k ∨ max R (W+k) < max (Z 0) (max (Z 1) (Z 2))) ∧
        ((Z 0) ≤ W ∨ W+k < (Z 0) ∨ (Z 1) < R ∧ R < (Z 2) ∨ (Z 2) < R ∧ R < (Z 1)) ∧
        ((Z 0) ≤ W ∨ W+(p 0) < (Z 0)+k ∨ (Z 0)+(Z 1) < R+W ∨ (Z 0)+(Z 2) < R+W ∨
          R+2*k < (Z 1)+(p 0) ∨ R+2*k < (Z 2)+(p 0)) ∧
        ((Z 0) ≤ W ∨ W+(p 0) < (Z 0)+k ∨ (Z 0)+2*(Z 1) < 2*R+W ∨ (Z 0)+2*(Z 2) < 2*R+W ∨
          R+4*k < (Z 1)+2*(p 0) ∨ R+4*k < (Z 2)+2*(p 0)))))
    (hk : 0 < k) (lim : p 0 ≤ 2*k) (co1 : p 1 ≤ p 0+k) (co2 : p 2 ≤ p 1+k)
    (base : 8*k ≤ 3*p 2) (v : ℕ → ℕ) (score : (∀ x, k < x →
      2 ≤ v x ∧ (4*k ≤ 3*x → 3 ≤ v x) ∧ (6*k ≤ 3*x → 4 ≤ v x) ∧
      (7*k ≤ 3*x → 5 ≤ v x) ∧ (8*k ≤ 3*x → 6 ≤ v x) ∧ (10*k ≤ 3*x → 7 ≤ v x) ∧
      (11*k ≤ 3*x → 8 ≤ v x) ∧ (12*k ≤ 3*x → 9 ≤ v x) ∧ (14*k ≤ 3*x → 10 ≤ v x) ∧
      (15*k ≤ 3*x → 12 ≤ v x)))
    (half : ∀ x, k < x → p 2 ≤ x → 6 ≤ v x)
    (full : ∀ x, k < x → 5*k ≤ x → 12 ≤ v x)
    (bad : (∑ i, v (X i)) < 12) : False := by
  have reach : p 2 ≤ t := by
    refine reaches_third p lim co1 co2 light bottom ?_
    intro i
    simpa only [sum_singleton] using (law {i}).1
  obtain ⟨high,lower,upper⟩ :=
    triple_limits p X hk lim co1 co2 init pair mass near avoid v 6 half full bad
  have extra : n ≤ 5 := by
    have le := sum_le_sum (s:=univ) (fun i _ => (score _ (init i)).1)
    rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at le
    omega
  interval_cases n
  · exact triple_case_H3 p X R W t w ord lo sum reach top light parts
      init mono pair mass near law avoid cross tests hk lim co1 co2 base high v score bad
  · exact triple_case_H4 p X R W t w ord lo sum reach top light parts
      init mono pair mass near law avoid cross tests hk lim co1 co2 base high v score bad
  · exact triple_case_H5 p X R W t w ord lo sum reach top light parts
      init mono pair mass near law avoid cross tests hk lim co1 co2 base high v score bad

/-- The balanced regime. At least one of the gaps must exceed k. -/
lemma balanced_exclusion {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ} (hk : 0 < k)
    (p : Fin 3 → ℕ) (Y : Finset ι) (y : ι → ℕ)
    (mon : Monotone p) (lo : k < p 0) (lim : p 0 ≤ 2*k) (tot : ∑ i, p i = 7*k)
    (hy : ∀ i ∈ Y, k < y i) (yn : 2 ≤ Y.card) (low : (∑ i ∈ Y, y i) < 6*k)
    (law : ∀ T ⊆ Y, ∀ U : Finset (Fin 3), (∑ i ∈ T, y i) < ∑ j ∈ U, p j →
        7*k + (∑ i ∈ T, y i) ≤ (∑ i ∈ Y, y i) + ∑ j ∈ U, p j)
    (demand : ∀ (v : ℕ → ℕ) (d : ℕ), (∀ a : ι → ℕ, (∑ i, a i) < 6*k → (∑ i, v (a i)) ≤ d) →
        d < (∑ j, v (p j)) →
        ∃ (S : Finset ι) (x : ι → ℕ) (g : ℕ),
          (∀ i ∈ S, k < x i) ∧ (∑ i ∈ S, x i) + g = 7*k ∧ g ≤ p 0 ∧
          (∀ i ∈ S, ∀ j ∈ S, i ≠ j → x i + x j < 6*k) ∧
          (∀ T ⊆ S, ∀ U : Finset (Fin 3), (∑ i ∈ T, x i) < ∑ j ∈ U, p j →
            (∑ i ∈ T, x i) + g ≤ ∑ j ∈ U, p j) ∧
          (p 0 + g ≤ 2*k → ∀ T ⊆ S, ∀ U ⊆ Y, (∑ i ∈ U, y i) < (∑ j ∈ T, x j) →
            (∑ j ∈ S, x j) + (∑ i ∈ U, y i) ≤ (∑ t ∈ Y, y t) + ∑ j ∈ T, x j) ∧
          (6*k ≤ ∑ j ∈ S, x j → ∀ (f : Fin 3 → Fin 3) (l m : ι → Fin 3),
            let R (z : Fin 3) := (∑ j, if f j = z then p j else 0) +
              (∑ j ∈ S, if l j = z then x j else 0) + ∑ j ∈ Y, if m j = z then y j else 0
            ((7*k)^2+(∑ j ∈ S, x j)^2+(∑ j ∈ Y, y j)^2 < (∑ z, (R z)^2)+2*(p 0-k)*(6*k-(∑ j ∈ Y, y j)) ∧
              ∀ t f, (p 0-k) ≤ f → f ≤ k → 0 < t → t ≤ f → R 0 = (∑ j ∈ Y, y j)+t →
                (7*k)^2+(∑ j ∈ S, x j)^2+t^2 < (R 1)^2+(R 2)^2+2*(6*k+f)*t)) ∧
          (∑ i ∈ S, v (x i)) < d) :
    p 0+k < p 1 ∨ p 1+k < p 2 := by
  by_contra! h
  obtain ⟨co1,co2⟩ := h
  have lt := triple_largest p Y y lim co1 co2 hy yn low law
  rcases lt_or_ge (8*p 2) (21*k) with hi|base
  · obtain ⟨v,col,score⟩ := prices_L (ι:=ι) k hk
    obtain ⟨paid,half,full⟩ := mark_L p mon tot lim co1 lt hi v score
    obtain ⟨n,X,R,W,t,w,bt,tp,l,pt,ini,m,pa,amt,near,ytest,against,comp,tests,bad⟩ :=
      get_with_cap p Y y mon lo lim tot hy yn low law demand v 6 col paid
    exact dispatch_L p X R W t w mon lo tot bt tp l pt ini m pa amt near
      ytest against comp tests hk lim co1 co2 hi v score half full bad
  · rcases lt_or_ge (3*p 2) (8*k) with hi|high
    · obtain ⟨v,col,score⟩ := prices_M (ι:=ι) k hk
      obtain ⟨paid,half,full⟩ := mark_M p mon tot lim co1 lt base hi v score
      obtain ⟨n,X,R,W,t,w,bt,tp,l,pt,ini,m,pa,amt,near,ytest,against,comp,tests,bad⟩ :=
        get_with_cap p Y y mon lo lim tot hy yn low law demand v 8 col paid
      exact dispatch_M p X R W t w mon lo tot bt tp l pt ini m pa amt near
        ytest against comp tests hk lim co1 co2 base hi v score half full bad
    · obtain ⟨v,col,score⟩ := prices_H (ι:=ι) k hk
      obtain ⟨paid,half,full⟩ := mark_H p mon tot lim co1 lt high v score
      obtain ⟨n,X,R,W,t,w,bt,tp,l,pt,ini,m,pa,amt,near,ytest,against,comp,tests,bad⟩ :=
        get_with_cap p Y y mon lo lim tot hy yn low law demand v 12 col paid
      exact dispatch_H p X R W t w mon lo tot bt tp l pt ini m pa amt near
        ytest against comp tests hk lim co1 co2 high v score half full bad

/- Upper range of the third mark with smallest mark above
2k. Use the same thirds table and a 5k floor on retained loads. -/

/-- At the upper threshold for the third mark, at most one
retained item on a light row lies below it. A two-item row
with such a small item makes up the difference on its partner. -/
lemma upper_light {n k R : ℕ} (p : Fin 3 → ℕ) (X : Fin n → ℕ) (_hk : 0 < k)
    (ord : Monotone p) (tot : ∑ i, p i = 7*k) (lim : 2*k < p 0) (base : 8*k ≤ 3*p 2)
    (init : ∀ i, k < X i) (mono : Monotone X) (mass : R = ∑ i, X i) (near : 5*k ≤ R)
    (avoid : ∀ (T : Finset (Fin n)) (U : Finset (Fin 3)), (∑ j ∈ U, p j) ≤ (∑ i ∈ T, X i) ∨
      (∑ i ∈ T, X i)+7*k ≤ (∑ j ∈ U, p j)+R)
    (v : ℕ → ℕ) (score : (∀ x, k < x →
      2 ≤ v x ∧ (4*k ≤ 3*x → 3 ≤ v x) ∧ (6*k ≤ 3*x → 4 ≤ v x) ∧
      (7*k ≤ 3*x → 5 ≤ v x) ∧ (8*k ≤ 3*x → 6 ≤ v x) ∧ (10*k ≤ 3*x → 7 ≤ v x) ∧
      (11*k ≤ 3*x → 8 ≤ v x) ∧ (12*k ≤ 3*x → 9 ≤ v x) ∧ (14*k ≤ 3*x → 10 ≤ v x) ∧
      (15*k ≤ 3*x → 12 ≤ v x))) (bad : (∑ i, v (X i)) < 12) : 6*k ≤ R := by
  by_contra! h
  have ab := ord (by decide : (0 : Fin 3) ≤ 1)
  have bc := ord (by decide : (1 : Fin 3) ≤ 2)
  rw [Fin.sum_univ_three] at tot
  have two : 2 ≤ n := by
    by_contra! small
    interval_cases n
    · simp at mass
      omega
    · rw [Fin.sum_univ_one] at mass bad
      have := (score _ (init 0)).2.2.2.2.2.2.2.2.2 (by omega)
      omega
  have jump (T : Finset (Fin n)) (small : (∑ i ∈ T, X i) < p 2) :
      7*k + (∑ i ∈ T, X i) ≤ R + p 0 := by
    have test (j) := avoid T {j}
    simp only [sum_singleton] at test
    have := test 0
    have := test 2
    omega
  have hi (i j : Fin n) (lt : i < j) : p 2 ≤ X j := by
    by_contra! sm
    have := mono lt.le
    have pi := init i
    have pj := init j
    have b : 7*k+X j ≤ R+p 0 := by
      simpa only [sum_singleton] using jump {j} (by rwa [sum_singleton])
    have big := jump {i,j} (by rw [sum_pair lt.ne]; omega)
    rw [sum_pair lt.ne] at big
    omega
  have pay (i j : Fin n) (lt : i < j) : 6 ≤ v (X j) :=
    (score _ (init j)).2.2.2.2.1 (by have := hi i j lt; omega)
  rcases two.eq_or_lt with he|gt
  · subst n
    rw [Fin.sum_univ_two] at bad mass
    have := pay 0 1 (by decide)
    rcases lt_or_ge (X 0) (p 2) with small|large
    · have h0 := jump {0} (by rwa [sum_singleton])
      rw [sum_singleton] at h0
      have := (score _ (init 0)).1
      have := (score _ (init 1)).2.2.2.2.2.2.2.2.1 (by omega)
      omega
    · have := (score _ (init 0)).2.2.2.2.1 (by omega)
      omega
  · let i : Fin n := ⟨0,by omega⟩
    let j : Fin n := ⟨1,by omega⟩
    let l : Fin n := ⟨2,by omega⟩
    have ij : i < j := by exact Nat.zero_lt_succ _
    have jl : j < l := by exact Nat.lt_succ_self _
    have := pay i j ij
    have := pay j l jl
    have low := sum_le_sum_of_subset_of_nonneg (f:=fun a => v (X a))
      (subset_univ ({j,l} : Finset (Fin n))) (fun _ _ _ => Nat.zero_le _)
    rw [sum_pair jl.ne] at low
    omega

set_option maxHeartbeats 4000000 in
lemma triple_arithmetic_X3 (p : Fin 3 → ℕ) (x : Fin 3 → ℕ) (k t w R W : ℕ) (hk : 0 < k)
    (ord : p 0 ≤ p 1 ∧ p 1 ≤ p 2)
    (_lo : k < p 0)
    (tot : p 0+p 1+p 2 = 7*k)
    (_bottom : k < t)
    (_top : t ≤ w)
    (_light : W < 6*k)
    (_split : W = t+w)
    (_init : k < x 0)
    (mono : x 0 ≤ x 1 ∧ x 1 ≤ x 2)
    (_pair : x 1+x 2 < 6*k)
    (mass : R = x 0+x 1+x 2)
    (_near : 6*k ≤ R ∧ R ≤ 7*k)
    (lim : 2*k < p 0)
    (_co1 : p 1 ≤ p 0+k)
    (_co2 : p 2 ≤ p 1+k)
    (base : 8*k ≤ 3*p 2)
    (_room : 5*k ≤ W)
    (cut0_0_6 : 3*x 2 < 11*k)
    (cut0_1_5 : 3*x 1 < 4*k ∨ 3*x 2 < 10*k)
    (cut0_2_4 : 3*x 1 < 6*k ∨ 3*x 2 < 8*k)
    (cut1_1_4 : 3*x 0 < 4*k ∨ 3*x 2 < 8*k)
    (cut1_2_3 : 3*x 0 < 4*k ∨ 3*x 1 < 6*k ∨ 3*x 2 < 7*k)
    (cut2_2_2 : 3*x 0 < 6*k)
    (p2x01 : (p 2) ≤ (x 0+x 1) ∨ (x 0+x 1)+7*k ≤ (p 2)+R)
    (p0x0 : (p 0) ≤ (x 0) ∨ (x 0)+7*k ≤ (p 0)+R)
    (p0x1 : (p 0) ≤ (x 1) ∨ (x 1)+7*k ≤ (p 0)+R)
    (p2x2 : (p 2) ≤ (x 2) ∨ (x 2)+7*k ≤ (p 2)+R) : False := by
  rcases p2x01 with b0a|b0b
  · rcases p0x0 with b1a|b1b
    · linarith only [hk, mass, b1a, cut2_2_2, lim]
    · rcases cut0_1_5 with b2a|b2b
      · linarith only [hk, mass, b2a, base, mono.1, b0a]
      · rcases p0x1 with b3a|b3b
        · rcases cut0_2_4 with b4a|b4b
          · linarith only [hk, mass, b4a, b3a, lim]
          · rcases p2x2 with b5a|b5b
            · linarith only [hk, mass, b4b, base, b5a]
            · rcases cut1_2_3 with b6a|b6b|b6c
              · linarith only [hk, mass, b4b, b6a, lim, mono.2, b5b, ord.1, tot]
              · linarith only [hk, mass, b6b, b3a, lim]
              · linarith only [hk, mass, b6c, b1b, base, mono.2, ord.1, tot]
        · rcases cut1_1_4 with b4a|b4b
          · linarith only [hk, mass, b4a, b3b, base, b2b, ord.1, tot]
          · linarith only [hk, mass, b4b, b3b, cut2_2_2, base, ord.1, tot]
  · linarith only [hk, mass, b0b, cut0_0_6, lim, ord.1, tot]

set_option maxHeartbeats 4000000 in
lemma triple_arithmetic_X4 (p : Fin 3 → ℕ) (x : Fin 4 → ℕ) (k t w R W : ℕ) (hk : 0 < k)
    (ord : p 0 ≤ p 1 ∧ p 1 ≤ p 2)
    (_lo : k < p 0)
    (tot : p 0+p 1+p 2 = 7*k)
    (bottom : k < t)
    (top : t ≤ w)
    (light : W < 6*k)
    (split : W = t+w)
    (init : k < x 0)
    (mono : x 0 ≤ x 1 ∧ x 1 ≤ x 2 ∧ x 2 ≤ x 3)
    (_pair : x 2+x 3 < 6*k)
    (mass : R = x 0+x 1+x 2+x 3)
    (near : 6*k ≤ R ∧ R ≤ 7*k)
    (lim : 2*k < p 0)
    (_co1 : p 1 ≤ p 0+k)
    (_co2 : p 2 ≤ p 1+k)
    (base : 8*k ≤ 3*p 2)
    (room : 5*k ≤ W)
    (cut0_0_0_4 : 3*x 3 < 8*k)
    (cut0_0_1_3 : 3*x 2 < 4*k ∨ 3*x 3 < 7*k)
    (cut0_0_2_2 : 3*x 2 < 6*k)
    (cut0_1_1_2 : 3*x 1 < 4*k ∨ 3*x 3 < 6*k)
    (cut1_1_1_1 : 3*x 0 < 4*k)
    (p2x01 : (p 2) ≤ (x 0+x 1) ∨ (x 0+x 1)+7*k ≤ (p 2)+R)
    (p0x2 : (p 0) ≤ (x 2) ∨ (x 2)+7*k ≤ (p 0)+R)
    (p0x3 : (p 0) ≤ (x 3) ∨ (x 3)+7*k ≤ (p 0)+R)
    (p0t : (p 0) ≤ t ∨ 7*k+t ≤ W+(p 0))
    (p2t : (p 2) ≤ t ∨ 7*k+t ≤ W+(p 2))
    (test0 : min (p 0+p 2+x 3) (min (p 1+x 0+w) (x 1+x 2+t)) < 6*k ∨ max R (W+k) < max (p 0+p 2+x 3) (max (p 1+x 0+w) (x 1+x 2+t)))
    (test1 : 2*min (p 0+p 1+x 3) (min (p 2+x 0+x 1+t) (x 2+w))+R+W < 2*max (p 0+p 1+x 3) (max (p 2+x 0+x 1+t) (x 2+w))+11*k)
    (test2 : 2*min (p 0+p 2+x 2) (min (p 1+x 1+w) (x 0+x 3+t))+R+W < 2*max (p 0+p 2+x 2) (max (p 1+x 1+w) (x 0+x 3+t))+11*k)
    (test3 : 2*min (p 0+p 1+x 2) (min (p 2+x 1+x 3) (x 0+t+w))+R+W < 2*max (p 0+p 1+x 2) (max (p 2+x 1+x 3) (x 0+t+w))+11*k)
    (test4 : 2*min (p 0+p 1+x 0+t) (min (p 2+x 1+x 2) (x 3+w))+R+W < 2*max (p 0+p 1+x 0+t) (max (p 2+x 1+x 2) (x 3+w))+11*k) : False := by
  have htest0 := expand_m1 test0
  have htest1 := expand_dd test1
  have htest2 := expand_dd test2
  have htest3 := expand_dd test3
  have htest4 := expand_dd test4
  rcases p0x2 with b0a|b0b
  · linarith only [hk, mass, split, b0a, lim, cut0_0_2_2]
  · rcases p2x01 with b1a|b1b
    · rcases cut0_1_1_2 with b2a|b2b
      · linarith only [hk, mass, split, b1a, cut1_1_1_1, base, b2a]
      · rcases p0x3 with b3a|b3b
        · linarith only [hk, mass, split, b3a, b2b, lim]
        · rcases p0t with b4a|b4b
          · rcases p2t with b5a|b5b
            · rcases htest0 with b6a|b6b|b6c|b6d|b6e|b6f
              · linarith only [hk, mass, split, b1a, cut1_1_1_1, mono.2.1, base, b6a, lim, mono.2.2]
              · rcases htest3 with b7a|b7b|b7c|b7d|b7e|b7f
                · linarith only [hk, mass, split, mono.2.1, ord.1, b2b, top, b7a, lim, b5a, b3b]
                · linarith only [hk, mass, split, mono.2.1, ord.1, tot, top, b6b, lim, b7b, b5a, b3b, b0b]
                · linarith only [hk, mass, split, b1a, base, ord.1, near.1, tot, top, b6b, mono.2.2, b5a, b7c]
                · linarith only [hk, mass, split, b1a, b7d, mono.2.1, base, ord.1, tot, top, b6b, b5a, b0b]
                · linarith only [hk, mass, split, init, base, ord.1, tot, top, cut0_0_2_2, b7e, b5a, b0b]
                · linarith only [hk, mass, split, init, mono.2.1, base, b2b, top, b5a, b7f]
              · linarith only [hk, mass, split, cut1_1_1_1, base, ord.1, tot, b6c, b5a, b3b]
              · linarith only [hk, mass, split, ord.1, tot, b6d.1, b3b]
              · linarith only [hk, mass, split, cut1_1_1_1, base, tot, lim, b6e.2, b5a]
              · linarith only [hk, mass, split, init, mono.2.1, light, top, mono.2.2, b6f.1, b6f.2]
            · linarith only [hk, mass, split, b4a, ord.1, light, tot, lim, b5b]
          · rcases htest4 with b5a|b5b|b5c|b5d|b5e|b5f
            · linarith only [hk, mass, split, init, mono.2.1, b4b, ord.1, tot, lim, mono.2.2, cut0_0_2_2, bottom, b5a]
            · linarith only [hk, mass, split, b1a, init, mono.2.1, light, b2b, tot, bottom, b5b]
            · linarith only [hk, mass, split, cut1_1_1_1, mono.2.1, base, b4b, ord.1, light, tot, b5c, b3b, b0b]
            · linarith only [hk, mass, split, cut1_1_1_1, base, ord.1, light, b2b, tot, bottom, b5d, b3b]
            · linarith only [hk, mass, split, cut1_1_1_1, mono.2.1, base, b4b, ord.1, light, tot, mono.2.2, b5e, b3b]
            · linarith only [hk, mass, split, mono.2.1, b4b, ord.1, b2b, tot, mono.2.2, bottom, b5f, b3b]
    · rcases cut0_0_1_3 with b2a|b2b
      · linarith only [hk, mass, split, b2a, b1b, cut0_0_0_4, ord.1, tot, lim]
      · rcases cut0_1_1_2 with b3a|b3b
        · rcases p0t with b4a|b4b
          · rcases p2t with b5a|b5b
            · rcases htest2 with b6a|b6b|b6c|b6d|b6e|b6f
              · linarith only [hk, mass, split, b1b, b4a, light, tot, b6a, lim, cut0_0_2_2, b2b, b3a, b0b]
              · linarith only [hk, mass, split, cut1_1_1_1, b1b, ord.1, tot, top, b2b, b3a, b6b, b0b]
              · rcases htest3 with b7a|b7b|b7c|b7d|b7e|b7f
                · linarith only [hk, mass, split, cut1_1_1_1, base, ord.1, tot, top, b7a, b6c, b5a, b2b, b0b]
                · linarith only [hk, mass, split, b1b, ord.1, tot, top, mono.1, b6c, b7b, b5a, b2b, b0b]
                · linarith only [hk, mass, split, cut1_1_1_1, base, ord.1, room, tot, cut0_0_2_2, b7c, b0b]
                · linarith only [hk, mass, split, b1b, b7d, ord.1, tot, top, cut0_0_2_2, mono.1, b6c, b2b, b0b]
                · linarith only [hk, mass, split, b1b, init, ord.1, room, tot, cut0_0_2_2, b7e, b2b, b0b]
                · linarith only [hk, mass, split, b1b, ord.1, tot, top, cut0_0_2_2, b5a, b2b, b3a, b0b, b7f]
              · linarith only [hk, mass, split, cut1_1_1_1, b1b, ord.1, tot, top, cut0_0_2_2, b5a, b2b, b0b, b6d]
              · rcases htest3 with b7a|b7b|b7c|b7d|b7e|b7f
                · linarith only [hk, mass, split, b6e, base, ord.1, tot, top, b7a, b5a, b2b, b3a, b0b]
                · linarith only [hk, mass, split, b6e, b1b, ord.1, tot, lim, b7b, b5a, b0b]
                · linarith only [hk, mass, split, cut1_1_1_1, b1b, ord.1, tot, top, cut0_0_2_2, b5a, b2b, b7c, b0b]
                · linarith only [hk, mass, split, b6e, b1b, b7d, ord.1, tot, top, cut0_0_2_2, b5a, b2b, b0b]
                · linarith only [hk, mass, split, b1b, init, ord.1, tot, top, cut0_0_2_2, b7e, b5a, b2b, b0b]
                · linarith only [hk, mass, split, b1b, init, top, cut0_0_2_2, b5a, b2b, b3a, b7f]
              · linarith only [hk, mass, split, b1b, b6f, ord.1, light, tot, cut0_0_2_2, b5a, b2b, b3a, b0b]
            · linarith only [hk, mass, split, b4a, ord.1, light, tot, lim, b5b]
          · rcases htest1 with b5a|b5b|b5c|b5d|b5e|b5f
            · linarith only [hk, mass, split, cut1_1_1_1, b1b, b4b, ord.1, light, tot, b2b, b5a, b3a, b0b]
            · linarith only [hk, mass, split, cut1_1_1_1, ord.1, light, b5b, cut0_0_2_2, bottom, b2b, b3a, b0b]
            · linarith only [hk, mass, split, b1b, b4b, ord.1, tot, cut0_0_2_2, bottom, b2b, b5c, b0b]
            · linarith only [hk, mass, split, b1b, b5d, ord.1, light, tot, cut0_0_2_2, bottom, b2b, b0b]
            · linarith only [hk, mass, split, b1b, b4b, ord.1, b5e, tot, cut0_0_2_2, bottom, b2b, b0b]
            · linarith only [hk, mass, split, cut1_1_1_1, b1b, b4b, ord.1, light, tot, bottom, b2b, b3a, b5f]
        · linarith only [hk, mass, split, b1b, ord.1, b3b, tot, lim, cut0_0_2_2]

set_option maxHeartbeats 4000000 in
lemma triple_arithmetic_X5 (p : Fin 3 → ℕ) (x : Fin 5 → ℕ) (k t w R W : ℕ) (hk : 0 < k)
    (ord : p 0 ≤ p 1 ∧ p 1 ≤ p 2)
    (_lo : k < p 0)
    (tot : p 0+p 1+p 2 = 7*k)
    (bottom : k < t)
    (top : t ≤ w)
    (light : W < 6*k)
    (split : W = t+w)
    (init : k < x 0)
    (mono : x 0 ≤ x 1 ∧ x 1 ≤ x 2 ∧ x 2 ≤ x 3 ∧ x 3 ≤ x 4)
    (_pair : x 3+x 4 < 6*k)
    (mass : R = x 0+x 1+x 2+x 3+x 4)
    (_near : 6*k ≤ R ∧ R ≤ 7*k)
    (lim : 2*k < p 0)
    (_co1 : p 1 ≤ p 0+k)
    (_co2 : p 2 ≤ p 1+k)
    (base : 8*k ≤ 3*p 2)
    (_room : 5*k ≤ W)
    (cut0_0_0_0_2 : 3*x 4 < 6*k)
    (cut0_0_0_1_1 : 3*x 3 < 4*k)
    (p2x23 : (p 2) ≤ (x 2+x 3) ∨ (x 2+x 3)+7*k ≤ (p 2)+R)
    (p0x4 : (p 0) ≤ (x 4) ∨ (x 4)+7*k ≤ (p 0)+R)
    (p0t : (p 0) ≤ t ∨ 7*k+t ≤ W+(p 0))
    (p2t : (p 2) ≤ t ∨ 7*k+t ≤ W+(p 2))
    (test0 : min (p 0+p 2+x 4) (min (p 1+x 3+t) (x 0+x 1+x 2+w)) < 6*k ∨ max R (W+k) < max (p 0+p 2+x 4) (max (p 1+x 3+t) (x 0+x 1+x 2+w)))
    (test1 : 2*min (p 0+x 3+w) (min (p 1+x 4+t) (p 2+x 0+x 1+x 2))+R+W < 2*max (p 0+x 3+w) (max (p 1+x 4+t) (p 2+x 0+x 1+x 2))+11*k)
    (test2 : 2*min (p 0+p 1+x 0+x 2) (min (p 2+x 1+x 3+t) (x 4+w))+R+W < 2*max (p 0+p 1+x 0+x 2) (max (p 2+x 1+x 3+t) (x 4+w))+11*k) : False := by
  have htest0 := expand_m1 test0
  have htest1 := expand_dd test1
  have htest2 := expand_dd test2
  rcases p2x23 with b0a|b0b
  · linarith only [hk, mass, split, mono.2.2.1, b0a, base, cut0_0_0_1_1]
  · rcases p0x4 with b1a|b1b
    · linarith only [hk, mass, split, lim, b1a, cut0_0_0_0_2]
    · rcases p0t with b2a|b2b
      · rcases p2t with b3a|b3b
        · rcases htest0 with b4a|b4b|b4c|b4d|b4e|b4f
          · linarith only [hk, mass, split, b0b, mono.2.2.1, lim, b4a, mono.2.1, cut0_0_0_1_1, mono.1]
          · linarith only [hk, mass, split, b0b, mono.2.2.1, ord.1, b3a, tot, mono.2.1, cut0_0_0_0_2, b4b, mono.1]
          · linarith only [hk, mass, split, b0b, ord.1, b3a, lim, tot, mono.2.1, cut0_0_0_0_2, top, mono.1, b4c]
          · linarith only [hk, mass, split, ord.1, b4d.1, tot, b1b]
          · linarith only [hk, mass, split, b0b, ord.1, lim, b4e.1, tot, mono.2.1, light, cut0_0_0_0_2, top, mono.1]
          · rcases htest1 with b5a|b5b|b5c|b5d|b5e|b5f
            · linarith only [hk, mass, split, b0b, mono.2.2.1, b4f.2, lim, b4f.1, tot, mono.2.1, b5a, mono.1, b1b]
            · linarith only [hk, mass, split, b0b, mono.2.2.1, b3a, lim, b5b, base, mono.2.1, cut0_0_0_1_1, top, mono.1]
            · linarith only [hk, mass, split, b0b, mono.2.2.1, b5c, ord.1, b3a, mono.2.2.2, base, mono.2.1, light, mono.1]
            · linarith only [hk, mass, split, b0b, mono.2.2.1, ord.1, b3a, lim, tot, b5d, mono.2.1, cut0_0_0_1_1, top, mono.1]
            · linarith only [hk, mass, split, b0b, ord.1, b3a, tot, base, mono.2.1, light, cut0_0_0_0_2, cut0_0_0_1_1, b5e, mono.1]
            · linarith only [hk, mass, split, mono.2.2.1, b3a, b4f.2, lim, b4f.1, tot, base, mono.2.1, b5f, mono.1]
        · linarith only [hk, mass, split, ord.1, lim, b3b, tot, light, b2a]
      · rcases htest2 with b3a|b3b|b3c|b3d|b3e|b3f
        · linarith only [hk, mass, split, b0b, bottom, ord.1, tot, b3a, mono.2.1, light, cut0_0_0_1_1, init, mono.1, b2b]
        · linarith only [hk, mass, split, mono.2.2.1, bottom, ord.1, b3b, mono.2.1, light, cut0_0_0_0_2, cut0_0_0_1_1, b1b, b2b]
        · linarith only [hk, mass, split, b0b, mono.2.2.1, bottom, ord.1, tot, b3c, base, mono.2.1, mono.1, b1b, b2b]
        · linarith only [hk, mass, split, mono.2.2.1, b3d, bottom, ord.1, tot, base, light, cut0_0_0_0_2, mono.1, b1b]
        · linarith only [hk, mass, split, b0b, mono.2.2.1, bottom, ord.1, b3e, tot, base, mono.2.1, cut0_0_0_1_1, mono.1, b2b]
        · linarith only [hk, mass, split, mono.2.2.1, ord.1, b3f, mono.2.2.2, tot, mono.2.1, light, init, mono.1, b2b]

lemma triple_cuts_X3 {k : ℕ} (X : Fin 3 → ℕ)
    (init : ∀ i, k < X i) (mono : Monotone X)
    (v : ℕ → ℕ) (score : (∀ x, k < x →
      2 ≤ v x ∧ (4*k ≤ 3*x → 3 ≤ v x) ∧ (6*k ≤ 3*x → 4 ≤ v x) ∧
      (7*k ≤ 3*x → 5 ≤ v x) ∧ (8*k ≤ 3*x → 6 ≤ v x) ∧ (10*k ≤ 3*x → 7 ≤ v x) ∧
      (11*k ≤ 3*x → 8 ≤ v x) ∧ (12*k ≤ 3*x → 9 ≤ v x) ∧ (14*k ≤ 3*x → 10 ≤ v x) ∧
      (15*k ≤ 3*x → 12 ≤ v x))) (bad : (∑ i, v (X i)) < 12) :
    (3*X 2 < 11*k) ∧
    (3*X 1 < 4*k ∨ 3*X 2 < 10*k) ∧
    (3*X 1 < 6*k ∨ 3*X 2 < 8*k) ∧
    (3*X 0 < 4*k ∨ 3*X 2 < 8*k) ∧
    (3*X 0 < 4*k ∨ 3*X 1 < 6*k ∨ 3*X 2 < 7*k) ∧
    (3*X 0 < 6*k) := by
  rw [Fin.sum_univ_three] at bad
  have := mono (by decide : (0 : Fin 3) ≤ 1)
  have := mono (by decide : (1 : Fin 3) ≤ 2)
  have cell (i) := score _ (init i)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · by_contra! h
    have := (cell 0).1
    have := (cell 1).1
    have := (cell 2).2.2.2.2.2.2.1 (by omega)
    omega
  · by_contra! h
    have := (cell 0).1
    have := (cell 1).2.1 (by omega)
    have := (cell 2).2.2.2.2.2.1 (by omega)
    omega
  · by_contra! h
    have := (cell 0).1
    have := (cell 1).2.2.1 (by omega)
    have := (cell 2).2.2.2.2.1 (by omega)
    omega
  · by_contra! h
    have := (cell 0).2.1 (by omega)
    have := (cell 1).2.1 (by omega)
    have := (cell 2).2.2.2.2.1 (by omega)
    omega
  · by_contra! h
    have := (cell 0).2.1 (by omega)
    have := (cell 1).2.2.1 (by omega)
    have := (cell 2).2.2.2.1 (by omega)
    omega
  · by_contra! h
    have := (cell 0).2.2.1 (by omega)
    have := (cell 1).2.2.1 (by omega)
    have := (cell 2).2.2.1 (by omega)
    omega

set_option maxHeartbeats 800000 in
lemma triple_case_X3 (p : Fin 3 → ℕ) {k : ℕ} (X : Fin 3 → ℕ) (R W t w : ℕ)
    (ord : Monotone p) (lo : k < p 0) (sum : ∑ i, p i = 7*k)
    (bottom : k < t) (top : t ≤ w) (light : W < 6*k) (parts : W = t+w)
    (init : ∀ i, k < X i) (mono : Monotone X) (pair : ∀ i j, i ≠ j → X i + X j < 6*k)
    (mass : R = ∑ i, X i) (near : 7*k ≤ R+2*k ∧ R ≤ 7*k)
    (_law : ∀ U : Finset (Fin 3),
      ((∑ j ∈ U, p j) ≤ t ∨ 7*k+t ≤ W+(∑ j ∈ U, p j)) ∧
      ((∑ j ∈ U, p j) ≤ w ∨ 7*k+w ≤ W+(∑ j ∈ U, p j)))
    (avoid : ∀ (T : Finset (Fin 3)) (U : Finset (Fin 3)), (∑ j ∈ U, p j) ≤ (∑ i ∈ T, X i) ∨
      (∑ i ∈ T, X i)+7*k ≤ (∑ j ∈ U, p j)+R)
    (_cross : ∀ T : Finset (Fin 3), R < 5*k+2*k ∨
      (∑ i ∈ T, X i) ≤ t ∨ R+t ≤ W+(∑ i ∈ T, X i))
    (_tests : 6*k ≤ R → (∀ (f : Fin 3 → Fin 3) (l : Fin 3 → Fin 3) (c d : Fin 3),
      let Z (z : Fin 3) := (∑ j, if f j = z then p j else 0) +
        (∑ j, if l j = z then X j else 0) + (if c = z then t else 0) + (if d = z then w else 0)
      ((2*min (Z 0) (min (Z 1) (Z 2))+R+W < 2*max (Z 0) (max (Z 1) (Z 2))+11*k) ∧
        (min (Z 0) (min (Z 1) (Z 2)) < 6*k ∨ max R (W+k) < max (Z 0) (max (Z 1) (Z 2))) ∧
        ((Z 0) ≤ W ∨ W+k < (Z 0) ∨ (Z 1) < R ∧ R < (Z 2) ∨ (Z 2) < R ∧ R < (Z 1)) ∧
        ((Z 0) ≤ W ∨ W+(2*k) < (Z 0)+k ∨ (Z 0)+(Z 1) < R+W ∨ (Z 0)+(Z 2) < R+W ∨
          R+2*k < (Z 1)+(2*k) ∨ R+2*k < (Z 2)+(2*k)) ∧
        ((Z 0) ≤ W ∨ W+(2*k) < (Z 0)+k ∨ (Z 0)+2*(Z 1) < 2*R+W ∨ (Z 0)+2*(Z 2) < 2*R+W ∨
          R+4*k < (Z 1)+2*(2*k) ∨ R+4*k < (Z 2)+2*(2*k)))))
    (hk : 0 < k) (lim : 2*k < p 0) (co1 : p 1 ≤ p 0+k) (co2 : p 2 ≤ p 1+k)
    (base : 8*k ≤ 3*p 2) (room : 5*k ≤ W) (high : 6*k ≤ R)
    (v : ℕ → ℕ) (score : (∀ x, k < x →
      2 ≤ v x ∧ (4*k ≤ 3*x → 3 ≤ v x) ∧ (6*k ≤ 3*x → 4 ≤ v x) ∧
      (7*k ≤ 3*x → 5 ≤ v x) ∧ (8*k ≤ 3*x → 6 ≤ v x) ∧ (10*k ≤ 3*x → 7 ≤ v x) ∧
      (11*k ≤ 3*x → 8 ≤ v x) ∧ (12*k ≤ 3*x → 9 ≤ v x) ∧ (14*k ≤ 3*x → 10 ≤ v x) ∧
      (15*k ≤ 3*x → 12 ≤ v x))) (bad : (∑ i, v (X i)) < 12) : False := by
  obtain ⟨cut0_0_6,cut0_1_5,cut0_2_4,cut1_1_4,cut1_2_3,cut2_2_2⟩ :=
    triple_cuts_X3 X init mono v score bad
  rw [Fin.sum_univ_three] at sum
  rw [Fin.sum_univ_three] at mass
  refine triple_arithmetic_X3 p X k t w R W hk
    ⟨ord (by decide : (0 : Fin 3) ≤ 1),ord (by decide : (1 : Fin 3) ≤ 2)⟩ lo sum
    bottom top light parts (init 0) ⟨mono (by decide : (0 : Fin 3) ≤ 1),
      mono (by decide : (1 : Fin 3) ≤ 2)⟩
    (pair 1 2 (by decide)) mass ⟨high,near.2⟩ lim co1 co2 base room
    cut0_0_6 cut0_1_5 cut0_2_4 cut1_1_4 cut1_2_3 cut2_2_2
    ?_ ?_ ?_ ?_

  · simpa only [sum_pair (by decide : (0 : Fin 3) ≠ 1), sum_singleton] using avoid {0,1} {2}
  · simpa only [sum_singleton] using avoid {0} {0}
  · simpa only [sum_singleton] using avoid {1} {0}
  · simpa only [sum_singleton] using avoid {2} {2}

lemma triple_cuts_X4 {k : ℕ} (X : Fin 4 → ℕ)
    (init : ∀ i, k < X i) (mono : Monotone X)
    (v : ℕ → ℕ) (score : (∀ x, k < x →
      2 ≤ v x ∧ (4*k ≤ 3*x → 3 ≤ v x) ∧ (6*k ≤ 3*x → 4 ≤ v x) ∧
      (7*k ≤ 3*x → 5 ≤ v x) ∧ (8*k ≤ 3*x → 6 ≤ v x) ∧ (10*k ≤ 3*x → 7 ≤ v x) ∧
      (11*k ≤ 3*x → 8 ≤ v x) ∧ (12*k ≤ 3*x → 9 ≤ v x) ∧ (14*k ≤ 3*x → 10 ≤ v x) ∧
      (15*k ≤ 3*x → 12 ≤ v x))) (bad : (∑ i, v (X i)) < 12) :
    (3*X 3 < 8*k) ∧
    (3*X 2 < 4*k ∨ 3*X 3 < 7*k) ∧
    (3*X 2 < 6*k) ∧
    (3*X 1 < 4*k ∨ 3*X 3 < 6*k) ∧
    (3*X 0 < 4*k) := by
  rw [Fin.sum_univ_four] at bad
  have := mono (by decide : (0 : Fin 4) ≤ 1)
  have := mono (by decide : (1 : Fin 4) ≤ 2)
  have := mono (by decide : (2 : Fin 4) ≤ 3)
  have cell (i) := score _ (init i)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · by_contra! h
    have := (cell 0).1
    have := (cell 1).1
    have := (cell 2).1
    have := (cell 3).2.2.2.2.1 (by omega)
    omega
  · by_contra! h
    have := (cell 0).1
    have := (cell 1).1
    have := (cell 2).2.1 (by omega)
    have := (cell 3).2.2.2.1 (by omega)
    omega
  · by_contra! h
    have := (cell 0).1
    have := (cell 1).1
    have := (cell 2).2.2.1 (by omega)
    have := (cell 3).2.2.1 (by omega)
    omega
  · by_contra! h
    have := (cell 0).1
    have := (cell 1).2.1 (by omega)
    have := (cell 2).2.1 (by omega)
    have := (cell 3).2.2.1 (by omega)
    omega
  · by_contra! h
    have := (cell 0).2.1 (by omega)
    have := (cell 1).2.1 (by omega)
    have := (cell 2).2.1 (by omega)
    have := (cell 3).2.1 (by omega)
    omega

set_option maxHeartbeats 800000 in
lemma triple_case_X4 (p : Fin 3 → ℕ) {k : ℕ} (X : Fin 4 → ℕ) (R W t w : ℕ)
    (ord : Monotone p) (lo : k < p 0) (sum : ∑ i, p i = 7*k)
    (bottom : k < t) (top : t ≤ w) (light : W < 6*k) (parts : W = t+w)
    (init : ∀ i, k < X i) (mono : Monotone X) (pair : ∀ i j, i ≠ j → X i + X j < 6*k)
    (mass : R = ∑ i, X i) (near : 7*k ≤ R+2*k ∧ R ≤ 7*k)
    (law : ∀ U : Finset (Fin 3),
      ((∑ j ∈ U, p j) ≤ t ∨ 7*k+t ≤ W+(∑ j ∈ U, p j)) ∧
      ((∑ j ∈ U, p j) ≤ w ∨ 7*k+w ≤ W+(∑ j ∈ U, p j)))
    (avoid : ∀ (T : Finset (Fin 4)) (U : Finset (Fin 3)), (∑ j ∈ U, p j) ≤ (∑ i ∈ T, X i) ∨
      (∑ i ∈ T, X i)+7*k ≤ (∑ j ∈ U, p j)+R)
    (_cross : ∀ T : Finset (Fin 4), R < 5*k+2*k ∨
      (∑ i ∈ T, X i) ≤ t ∨ R+t ≤ W+(∑ i ∈ T, X i))
    (tests : 6*k ≤ R → (∀ (f : Fin 3 → Fin 3) (l : Fin 4 → Fin 3) (c d : Fin 3),
      let Z (z : Fin 3) := (∑ j, if f j = z then p j else 0) +
        (∑ j, if l j = z then X j else 0) + (if c = z then t else 0) + (if d = z then w else 0)
      ((2*min (Z 0) (min (Z 1) (Z 2))+R+W < 2*max (Z 0) (max (Z 1) (Z 2))+11*k) ∧
        (min (Z 0) (min (Z 1) (Z 2)) < 6*k ∨ max R (W+k) < max (Z 0) (max (Z 1) (Z 2))) ∧
        ((Z 0) ≤ W ∨ W+k < (Z 0) ∨ (Z 1) < R ∧ R < (Z 2) ∨ (Z 2) < R ∧ R < (Z 1)) ∧
        ((Z 0) ≤ W ∨ W+(2*k) < (Z 0)+k ∨ (Z 0)+(Z 1) < R+W ∨ (Z 0)+(Z 2) < R+W ∨
          R+2*k < (Z 1)+(2*k) ∨ R+2*k < (Z 2)+(2*k)) ∧
        ((Z 0) ≤ W ∨ W+(2*k) < (Z 0)+k ∨ (Z 0)+2*(Z 1) < 2*R+W ∨ (Z 0)+2*(Z 2) < 2*R+W ∨
          R+4*k < (Z 1)+2*(2*k) ∨ R+4*k < (Z 2)+2*(2*k)))))
    (hk : 0 < k) (lim : 2*k < p 0) (co1 : p 1 ≤ p 0+k) (co2 : p 2 ≤ p 1+k)
    (base : 8*k ≤ 3*p 2) (room : 5*k ≤ W) (high : 6*k ≤ R)
    (v : ℕ → ℕ) (score : (∀ x, k < x →
      2 ≤ v x ∧ (4*k ≤ 3*x → 3 ≤ v x) ∧ (6*k ≤ 3*x → 4 ≤ v x) ∧
      (7*k ≤ 3*x → 5 ≤ v x) ∧ (8*k ≤ 3*x → 6 ≤ v x) ∧ (10*k ≤ 3*x → 7 ≤ v x) ∧
      (11*k ≤ 3*x → 8 ≤ v x) ∧ (12*k ≤ 3*x → 9 ≤ v x) ∧ (14*k ≤ 3*x → 10 ≤ v x) ∧
      (15*k ≤ 3*x → 12 ≤ v x))) (bad : (∑ i, v (X i)) < 12) : False := by
  obtain ⟨cut0_0_0_4,cut0_0_1_3,cut0_0_2_2,cut0_1_1_2,cut1_1_1_1⟩ :=
    triple_cuts_X4 X init mono v score bad
  rw [Fin.sum_univ_three] at sum
  rw [Fin.sum_univ_four] at mass
  refine triple_arithmetic_X4 p X k t w R W hk
    ⟨ord (by decide : (0 : Fin 3) ≤ 1),ord (by decide : (1 : Fin 3) ≤ 2)⟩ lo sum
    bottom top light parts (init 0) ⟨mono (by decide : (0 : Fin 4) ≤ 1),
      mono (by decide : (1 : Fin 4) ≤ 2),
      mono (by decide : (2 : Fin 4) ≤ 3)⟩
    (pair 2 3 (by decide)) mass ⟨high,near.2⟩ lim co1 co2 base room
    cut0_0_0_4 cut0_0_1_3 cut0_0_2_2 cut0_1_1_2 cut1_1_1_1
    ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_
  · simpa only [sum_pair (by decide : (0 : Fin 4) ≠ 1), sum_singleton] using avoid {0,1} {2}
  · simpa only [sum_singleton] using avoid {2} {0}
  · simpa only [sum_singleton] using avoid {3} {0}
  · simpa only [sum_singleton] using (law {0}).1
  · simpa only [sum_singleton] using (law {2}).1
  · have h := (tests high ![0,1,0] ![1,2,2,0] 2 1).2.1
    simpa [Fin.sum_univ_three,Fin.sum_univ_four,add_assoc] using h
  · have h := (tests high ![0,0,1] ![1,1,2,0] 1 2).1
    simpa [Fin.sum_univ_three,Fin.sum_univ_four,add_assoc] using h
  · have h := (tests high ![0,1,0] ![2,1,0,2] 2 1).1
    simpa [Fin.sum_univ_three,Fin.sum_univ_four,add_assoc] using h
  · have h := (tests high ![0,0,1] ![2,1,0,1] 2 2).1
    simpa [Fin.sum_univ_three,Fin.sum_univ_four,add_assoc] using h
  · have h := (tests high ![0,0,1] ![0,1,1,2] 0 2).1
    simpa [Fin.sum_univ_three,Fin.sum_univ_four,add_assoc] using h

lemma triple_cuts_X5 {k : ℕ} (X : Fin 5 → ℕ)
    (init : ∀ i, k < X i) (mono : Monotone X)
    (v : ℕ → ℕ) (score : (∀ x, k < x →
      2 ≤ v x ∧ (4*k ≤ 3*x → 3 ≤ v x) ∧ (6*k ≤ 3*x → 4 ≤ v x) ∧
      (7*k ≤ 3*x → 5 ≤ v x) ∧ (8*k ≤ 3*x → 6 ≤ v x) ∧ (10*k ≤ 3*x → 7 ≤ v x) ∧
      (11*k ≤ 3*x → 8 ≤ v x) ∧ (12*k ≤ 3*x → 9 ≤ v x) ∧ (14*k ≤ 3*x → 10 ≤ v x) ∧
      (15*k ≤ 3*x → 12 ≤ v x))) (bad : (∑ i, v (X i)) < 12) :
    (3*X 4 < 6*k) ∧
    (3*X 3 < 4*k) := by
  rw [Fin.sum_univ_five] at bad
  have := mono (by decide : (0 : Fin 5) ≤ 1)
  have := mono (by decide : (1 : Fin 5) ≤ 2)
  have := mono (by decide : (2 : Fin 5) ≤ 3)
  have := mono (by decide : (3 : Fin 5) ≤ 4)
  have cell (i) := score _ (init i)
  refine ⟨?_, ?_⟩
  · by_contra! h
    have := (cell 0).1
    have := (cell 1).1
    have := (cell 2).1
    have := (cell 3).1
    have := (cell 4).2.2.1 (by omega)
    omega
  · by_contra! h
    have := (cell 0).1
    have := (cell 1).1
    have := (cell 2).1
    have := (cell 3).2.1 (by omega)
    have := (cell 4).2.1 (by omega)
    omega

set_option maxHeartbeats 800000 in
lemma triple_case_X5 (p : Fin 3 → ℕ) {k : ℕ} (X : Fin 5 → ℕ) (R W t w : ℕ)
    (ord : Monotone p) (lo : k < p 0) (sum : ∑ i, p i = 7*k)
    (bottom : k < t) (top : t ≤ w) (light : W < 6*k) (parts : W = t+w)
    (init : ∀ i, k < X i) (mono : Monotone X) (pair : ∀ i j, i ≠ j → X i + X j < 6*k)
    (mass : R = ∑ i, X i) (near : 7*k ≤ R+2*k ∧ R ≤ 7*k)
    (law : ∀ U : Finset (Fin 3),
      ((∑ j ∈ U, p j) ≤ t ∨ 7*k+t ≤ W+(∑ j ∈ U, p j)) ∧
      ((∑ j ∈ U, p j) ≤ w ∨ 7*k+w ≤ W+(∑ j ∈ U, p j)))
    (avoid : ∀ (T : Finset (Fin 5)) (U : Finset (Fin 3)), (∑ j ∈ U, p j) ≤ (∑ i ∈ T, X i) ∨
      (∑ i ∈ T, X i)+7*k ≤ (∑ j ∈ U, p j)+R)
    (_cross : ∀ T : Finset (Fin 5), R < 5*k+2*k ∨
      (∑ i ∈ T, X i) ≤ t ∨ R+t ≤ W+(∑ i ∈ T, X i))
    (tests : 6*k ≤ R → (∀ (f : Fin 3 → Fin 3) (l : Fin 5 → Fin 3) (c d : Fin 3),
      let Z (z : Fin 3) := (∑ j, if f j = z then p j else 0) +
        (∑ j, if l j = z then X j else 0) + (if c = z then t else 0) + (if d = z then w else 0)
      ((2*min (Z 0) (min (Z 1) (Z 2))+R+W < 2*max (Z 0) (max (Z 1) (Z 2))+11*k) ∧
        (min (Z 0) (min (Z 1) (Z 2)) < 6*k ∨ max R (W+k) < max (Z 0) (max (Z 1) (Z 2))) ∧
        ((Z 0) ≤ W ∨ W+k < (Z 0) ∨ (Z 1) < R ∧ R < (Z 2) ∨ (Z 2) < R ∧ R < (Z 1)) ∧
        ((Z 0) ≤ W ∨ W+(2*k) < (Z 0)+k ∨ (Z 0)+(Z 1) < R+W ∨ (Z 0)+(Z 2) < R+W ∨
          R+2*k < (Z 1)+(2*k) ∨ R+2*k < (Z 2)+(2*k)) ∧
        ((Z 0) ≤ W ∨ W+(2*k) < (Z 0)+k ∨ (Z 0)+2*(Z 1) < 2*R+W ∨ (Z 0)+2*(Z 2) < 2*R+W ∨
          R+4*k < (Z 1)+2*(2*k) ∨ R+4*k < (Z 2)+2*(2*k)))))
    (hk : 0 < k) (lim : 2*k < p 0) (co1 : p 1 ≤ p 0+k) (co2 : p 2 ≤ p 1+k)
    (base : 8*k ≤ 3*p 2) (room : 5*k ≤ W) (high : 6*k ≤ R)
    (v : ℕ → ℕ) (score : (∀ x, k < x →
      2 ≤ v x ∧ (4*k ≤ 3*x → 3 ≤ v x) ∧ (6*k ≤ 3*x → 4 ≤ v x) ∧
      (7*k ≤ 3*x → 5 ≤ v x) ∧ (8*k ≤ 3*x → 6 ≤ v x) ∧ (10*k ≤ 3*x → 7 ≤ v x) ∧
      (11*k ≤ 3*x → 8 ≤ v x) ∧ (12*k ≤ 3*x → 9 ≤ v x) ∧ (14*k ≤ 3*x → 10 ≤ v x) ∧
      (15*k ≤ 3*x → 12 ≤ v x))) (bad : (∑ i, v (X i)) < 12) : False := by
  obtain ⟨cut0_0_0_0_2,cut0_0_0_1_1⟩ :=
    triple_cuts_X5 X init mono v score bad
  rw [Fin.sum_univ_three] at sum
  rw [Fin.sum_univ_five] at mass
  refine triple_arithmetic_X5 p X k t w R W hk
    ⟨ord (by decide : (0 : Fin 3) ≤ 1),ord (by decide : (1 : Fin 3) ≤ 2)⟩ lo sum
    bottom top light parts (init 0) ⟨mono (by decide : (0 : Fin 5) ≤ 1),
      mono (by decide : (1 : Fin 5) ≤ 2),
      mono (by decide : (2 : Fin 5) ≤ 3),
      mono (by decide : (3 : Fin 5) ≤ 4)⟩
    (pair 3 4 (by decide)) mass ⟨high,near.2⟩ lim co1 co2 base room
    cut0_0_0_0_2 cut0_0_0_1_1
    ?_ ?_ ?_ ?_
    ?_ ?_ ?_
  · simpa only [sum_pair (by decide : (2 : Fin 5) ≠ 3), sum_singleton] using avoid {2,3} {2}
  · simpa only [sum_singleton] using avoid {4} {0}
  · simpa only [sum_singleton] using (law {0}).1
  · simpa only [sum_singleton] using (law {2}).1
  · have h := (tests high ![0,1,0] ![2,2,2,1,0] 1 2).2.1
    simpa [Fin.sum_univ_three,Fin.sum_univ_five,add_assoc] using h
  · have h := (tests high ![0,1,2] ![2,2,2,0,1] 1 0).1
    simpa [Fin.sum_univ_three,Fin.sum_univ_five,add_assoc] using h
  · have h := (tests high ![0,0,1] ![0,1,0,1,2] 1 2).1
    simpa [Fin.sum_univ_three,Fin.sum_univ_five,add_assoc] using h

/-- Where the smallest mark exceeds 2k and the largest reaches
8k/3, some row must retain less than 5k. -/
lemma upper_exclusion {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ} (hk : 0 < k)
    (p : Fin 3 → ℕ) (Y : Finset ι) (y : ι → ℕ)
    (mon : Monotone p) (lo : k < p 0) (lim : 2*k < p 0) (tot : ∑ i, p i = 7*k)
    (hy : ∀ i ∈ Y, k < y i) (yn : 2 ≤ Y.card) (low : (∑ i ∈ Y, y i) < 6*k)
    (law : ∀ T ⊆ Y, ∀ U : Finset (Fin 3), (∑ i ∈ T, y i) < ∑ j ∈ U, p j →
        7*k + (∑ i ∈ T, y i) ≤ (∑ i ∈ Y, y i) + ∑ j ∈ U, p j)
    (demand : ∀ (v : ℕ → ℕ) (d : ℕ), (∀ a : ι → ℕ, (∑ i, a i) < 6*k → (∑ i, v (a i)) ≤ d) →
        d < (∑ j, v (p j)) →
        ∃ (S : Finset ι) (x : ι → ℕ) (g : ℕ),
          (∀ i ∈ S, k < x i) ∧ (∑ i ∈ S, x i) + g = 7*k ∧ g ≤ 2*k ∧
          (∀ i ∈ S, ∀ j ∈ S, i ≠ j → x i + x j < 6*k) ∧
          (∀ T ⊆ S, ∀ U : Finset (Fin 3), (∑ i ∈ T, x i) < ∑ j ∈ U, p j →
            (∑ i ∈ T, x i) + g ≤ ∑ j ∈ U, p j) ∧
          (2*k + g ≤ 2*k → ∀ T ⊆ S, ∀ U ⊆ Y, (∑ i ∈ U, y i) < (∑ j ∈ T, x j) →
            (∑ j ∈ S, x j) + (∑ i ∈ U, y i) ≤ (∑ t ∈ Y, y t) + ∑ j ∈ T, x j) ∧
          (6*k ≤ ∑ j ∈ S, x j → ∀ (f : Fin 3 → Fin 3) (l m : ι → Fin 3),
            let R (z : Fin 3) := (∑ j, if f j = z then p j else 0) +
              (∑ j ∈ S, if l j = z then x j else 0) + ∑ j ∈ Y, if m j = z then y j else 0
            ((7*k)^2+(∑ j ∈ S, x j)^2+(∑ j ∈ Y, y j)^2 < (∑ z, (R z)^2)+2*(2*k-k)*(6*k-(∑ j ∈ Y, y j)) ∧
              ∀ t f, (2*k-k) ≤ f → f ≤ k → 0 < t → t ≤ f → R 0 = (∑ j ∈ Y, y j)+t →
                (7*k)^2+(∑ j ∈ S, x j)^2+t^2 < (R 1)^2+(R 2)^2+2*(6*k+f)*t)) ∧
          (∑ i ∈ S, v (x i)) < d)
    (base : 8*k ≤ 3*p 2) : False := by
  obtain ⟨v,col,score⟩ := prices_H (ι:=ι) k hk
  have ab := mon (by decide : (0 : Fin 3) ≤ 1)
  have bc := mon (by decide : (1 : Fin 3) ≤ 2)
  have paid : 12 < ∑ j, v (p j) := by
    rw [Fin.sum_univ_three]
    have := (score (p 0) lo).2.2.1 (by omega)
    have := (score (p 1) (by omega)).2.2.1 (by omega)
    have := (score (p 2) (by omega)).2.2.2.2.1 base
    omega
  obtain ⟨n,X,R,W,t,w,bt,tp,l,pt,ini,m,pa,amt,near,ytest,against,comp,tests,bad⟩ :=
    get_with_cap (a₀:=2*k) p Y y mon (by omega) le_rfl tot hy yn low law demand v 12 col paid
  have high := upper_light p X hk mon tot lim base ini m amt (by omega) against v score bad
  have top := tot
  rw [Fin.sum_univ_three] at top
  have co1 : p 1 ≤ p 0+k := by omega
  have co2 : p 2 ≤ p 1+k := by omega
  have room : 5*k ≤ W := by
    have := (ytest {2}).1
    rw [sum_singleton] at this
    omega
  have extra : n ≤ 5 := by
    have le := sum_le_sum (s:=univ) (fun i _ => (score _ (ini i)).1)
    rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at le
    omega
  have lower : 3 ≤ n := by
    by_contra! h
    interval_cases n
    · simp at amt
      omega
    · rw [Fin.sum_univ_one] at amt bad
      have := (score _ (ini 0)).2.2.2.2.2.2.2.2.2 (by omega)
      omega
    · have := pa 0 1 (by decide)
      rw [Fin.sum_univ_two] at amt
      omega
  interval_cases n
  · exact triple_case_X3 p X R W t w mon lo tot bt tp l pt ini m pa amt near
      ytest against comp tests hk lim co1 co2 base room high v score bad
  · exact triple_case_X4 p X R W t w mon lo tot bt tp l pt ini m pa amt near
      ytest against comp tests hk lim co1 co2 base room high v score bad
  · exact triple_case_X5 p X R W t w mon lo tot bt tp l pt ini m pa amt near
      ytest against comp tests hk lim co1 co2 base room high v score bad

/- A separated largest mark, with the smaller two reaching
the indicated quarter thresholds. -/

set_option maxHeartbeats 4000000 in
lemma prices_G {ι : Type} [Fintype ι] (k : ℕ) (hk : 0 < k) :
    ∃ v : ℕ → ℕ, (∀ a : ι → ℕ, (∑ i, a i) < 6*k → (∑ i, v (a i)) ≤ 12) ∧ (∀ x, k < x →
      2 ≤ v x ∧ (6*k ≤ 4*x → 3 ≤ v x) ∧ (7*k ≤ 4*x → 4 ≤ v x) ∧
      (10*k ≤ 4*x → 5 ≤ v x) ∧ (11*k ≤ 4*x → 6 ≤ v x) ∧ (13*k ≤ 4*x → 7 ≤ v x) ∧
      (14*k ≤ 4*x → 8 ≤ v x) ∧ (17*k ≤ 4*x → 9 ≤ v x) ∧ (18*k ≤ 4*x → 10 ≤ v x) ∧
      (20*k ≤ 4*x → 12 ≤ v x)) := by
  let f (n : ℕ) :=
    if n < 4 then 0 else if n < 6 then 2 else if n < 7 then 3 else
    if n < 10 then 4 else if n < 11 then 5 else if n < 13 then 6 else
    if n < 14 then 7 else if n < 17 then 8 else if n < 18 then 9 else
    if n < 20 then 10 else 12
  have levels (n : ℕ) :
      f n ≤ 12 ∧ (4 ≤ n → 2 ≤ f n) ∧ (6 ≤ n → 3 ≤ f n) ∧
      (7 ≤ n → 4 ≤ f n) ∧ (10 ≤ n → 5 ≤ f n) ∧ (11 ≤ n → 6 ≤ f n) ∧
      (13 ≤ n → 7 ≤ f n) ∧ (14 ≤ n → 8 ≤ f n) ∧ (17 ≤ n → 9 ≤ f n) ∧
      (18 ≤ n → 10 ≤ f n) ∧ (20 ≤ n → 12 ≤ f n) := by
    have check : ∀ m : Fin 21,
        f m.val ≤ 12 ∧ (4 ≤ m.val → 2 ≤ f m.val) ∧ (6 ≤ m.val → 3 ≤ f m.val) ∧
        (7 ≤ m.val → 4 ≤ f m.val) ∧ (10 ≤ m.val → 5 ≤ f m.val) ∧ (11 ≤ m.val → 6 ≤ f m.val) ∧
        (13 ≤ m.val → 7 ≤ f m.val) ∧ (14 ≤ m.val → 8 ≤ f m.val) ∧ (17 ≤ m.val → 9 ≤ f m.val) ∧
        (18 ≤ m.val → 10 ≤ f m.val) ∧ (20 ≤ m.val → 12 ≤ f m.val) := by
      unfold f
      decide +kernel
    by_cases small : n < 21
    · exact check ⟨n,small⟩
    · have eq : f n = 12 := by
        unfold f
        repeat' rw [if_neg (by omega)]
      rw [eq]
      omega
  have table : ∀ a b : Fin 24, a.val+b.val ≤ 23 →
      f a + f b ≤ f (a.val+b.val) := by
    unfold f
    decide +kernel
  have step (a b : ℕ) (h : a+b ≤ 23) : f a + f b ≤ f (a+b) :=
    table ⟨a,by omega⟩ ⟨b,by omega⟩ h
  let v (x : ℕ) := if x ≤ k then 0 else f (4*x/k)
  refine ⟨v,?_,?_⟩
  · intro a h
    have le := sum_le_sum (s:=univ) (fun i _ => Nat.div_mul_le_self (4*a i) k)
    rw [← sum_mul,← mul_sum] at le
    have c : (∑ i, 4*a i/k) < 24 := lt_of_mul_lt_mul_right
      (le.trans_lt (by omega : 4*(∑ i, a i) < 24*k)) (Nat.zero_le _)
    have z := grid_bound 23 univ (fun i => 4*a i/k) (fun i => v (a i)) f step
      (fun i _ => by unfold v; split <;> omega) (by omega)
    exact z.trans (levels _).1
  · intro x hx
    have a (n : ℕ) : n ≤ 4*x/k ↔ n*k ≤ 4*x := Nat.le_div_iff_mul_le hk
    unfold v
    rw [if_neg (not_le.mpr hx)]
    have b := (levels (4*x/k)).2
    exact ⟨b.1 ((a _).mpr (by omega)),
      fun h => b.2.1 ((a _).mpr h),
      fun h => b.2.2.1 ((a _).mpr h),
      fun h => b.2.2.2.1 ((a _).mpr h),
      fun h => b.2.2.2.2.1 ((a _).mpr h),
      fun h => b.2.2.2.2.2.1 ((a _).mpr h),
      fun h => b.2.2.2.2.2.2.1 ((a _).mpr h),
      fun h => b.2.2.2.2.2.2.2.1 ((a _).mpr h),
      fun h => b.2.2.2.2.2.2.2.2.1 ((a _).mpr h),
      fun h => b.2.2.2.2.2.2.2.2.2 ((a _).mpr h)⟩

set_option maxHeartbeats 4000000 in
lemma triple_arithmetic_G3 (p : Fin 3 → ℕ) (x : Fin 3 → ℕ) (k t w R W : ℕ) (hk : 0 < k)
    (ord : p 0 ≤ p 1 ∧ p 1 ≤ p 2)
    (_lo : k < p 0)
    (tot : p 0+p 1+p 2 = 7*k)
    (bottom : k < t)
    (top : t ≤ w)
    (light : W < 6*k)
    (split : W = t+w)
    (_init : k < x 0)
    (_mono : x 0 ≤ x 1 ∧ x 1 ≤ x 2)
    (_pair : x 1+x 2 < 6*k)
    (mass : R = x 0+x 1+x 2)
    (_near : 6*k ≤ R ∧ R ≤ 7*k)
    (lim : p 0 ≤ 2*k)
    (co1 : p 1 ≤ p 0+k)
    (co2 : p 1+k < p 2)
    (base : 3*k ≤ 2*p 0)
    (hi : 7*k ≤ 4*p 1)
    (cut0_0_6 : 4*x 2 < 14*k)
    (cut0_1_5 : 4*x 1 < 6*k ∨ 4*x 2 < 13*k)
    (cut0_2_4 : 4*x 1 < 7*k ∨ 4*x 2 < 11*k)
    (cut0_3_3 : 4*x 1 < 10*k)
    (cut1_1_4 : 4*x 0 < 6*k ∨ 4*x 2 < 11*k)
    (cut1_2_3 : 4*x 0 < 6*k ∨ 4*x 1 < 7*k ∨ 4*x 2 < 10*k)
    (cut2_2_2 : 4*x 0 < 7*k)
    (p0x0 : (p 0) ≤ (x 0) ∨ (x 0)+7*k ≤ (p 0)+R)
    (p1x0 : (p 1) ≤ (x 0) ∨ (x 0)+7*k ≤ (p 1)+R)
    (p2x2 : (p 2) ≤ (x 2) ∨ (x 2)+7*k ≤ (p 2)+R)
    (p0t : (p 0) ≤ t ∨ 7*k+t ≤ W+(p 0))
    (p2t : (p 2) ≤ t ∨ 7*k+t ≤ W+(p 2))
    (test0 : min (p 0+p 2+x 0) (min (p 1+x 2+t) (x 1+w)) < 6*k ∨ max R (W+k) < max (p 0+p 2+x 0) (max (p 1+x 2+t) (x 1+w))) : False := by
  have htest0 := expand_m1 test0
  rcases p1x0 with b0a|b0b
  · linarith only [hk, mass, split, cut2_2_2, hi, b0a]
  · rcases p0t with b1a|b1b
    · rcases p2t with b2a|b2b
      · linarith only [hk, mass, split, b2a, tot, top, light, lim, co2]
      · rcases p0x0 with b3a|b3b
        · rcases cut1_1_4 with b4a|b4b
          · linarith only [hk, mass, split, base, b3a, b4a]
          · rcases cut1_2_3 with b5a|b5b|b5c
            · linarith only [hk, mass, split, base, b3a, b5a]
            · linarith only [hk, mass, split, tot, co1, b5b, b4b, b0b, co2]
            · rcases htest0 with b6a|b6b|b6c|b6d|b6e|b6f
              · linarith only [hk, mass, split, base, b3a, tot, b6a, co2]
              · linarith only [hk, mass, split, cut0_3_3, base, b0b, b6b, b1a]
              · linarith only [hk, mass, split, b2b, base, tot, b0b, b6c, b5c]
              · linarith only [hk, mass, split, tot, b0b, b6d.1]
              · linarith only [hk, mass, split, b2b, base, tot, b5c, b6e.2]
              · linarith only [hk, mass, split, cut0_3_3, base, b1a, b6f.2]
        · rcases cut0_1_5 with b4a|b4b
          · linarith only [hk, mass, split, b4a, cut0_0_6, lim, b3b]
          · rcases cut0_2_4 with b5a|b5b
            · linarith only [hk, mass, split, b4b, lim, b3b, b5a]
            · rcases p2x2 with b6a|b6b
              · linarith only [hk, mass, split, tot, b5b, ord.1, co2, b6a]
              · rcases htest0 with b7a|b7b|b7c|b7d|b7e|b7f
                · linarith only [hk, mass, split, cut0_3_3, base, b7a, b6b]
                · linarith only [hk, mass, split, cut0_3_3, base, b0b, b7b, b1a]
                · linarith only [hk, mass, split, b2b, cut0_3_3, tot, b3b, b5b, b0b, b7c]
                · linarith only [hk, mass, split, tot, b0b, b7d.1]
                · linarith only [hk, mass, split, b2b, cut0_3_3, tot, b3b, b5b, b7e.2]
                · linarith only [hk, mass, split, cut0_3_3, base, b1a, b7f.2]
    · linarith only [hk, mass, split, b1b, bottom, light, lim]

set_option maxHeartbeats 4000000 in
lemma triple_arithmetic_G4 (p : Fin 3 → ℕ) (x : Fin 4 → ℕ) (k t w R W : ℕ) (hk : 0 < k)
    (ord : p 0 ≤ p 1 ∧ p 1 ≤ p 2)
    (_lo : k < p 0)
    (tot : p 0+p 1+p 2 = 7*k)
    (bottom : k < t)
    (top : t ≤ w)
    (light : W < 6*k)
    (split : W = t+w)
    (init : k < x 0)
    (mono : x 0 ≤ x 1 ∧ x 1 ≤ x 2 ∧ x 2 ≤ x 3)
    (_pair : x 2+x 3 < 6*k)
    (mass : R = x 0+x 1+x 2+x 3)
    (near : 6*k ≤ R ∧ R ≤ 7*k)
    (lim : p 0 ≤ 2*k)
    (co1 : p 1 ≤ p 0+k)
    (co2 : p 1+k < p 2)
    (base : 3*k ≤ 2*p 0)
    (hi : 7*k ≤ 4*p 1)
    (cut0_0_0_4 : 4*x 3 < 11*k)
    (cut0_0_2_2 : 4*x 2 < 7*k)
    (cut0_1_1_2 : 4*x 1 < 6*k ∨ 4*x 3 < 7*k)
    (cut1_1_1_1 : 4*x 0 < 6*k)
    (lx3 : R < 5*k+p 0 ∨ (x 3) ≤ t ∨ R+t ≤ W+(x 3))
    (p2x01 : (p 2) ≤ (x 0+x 1) ∨ (x 0+x 1)+7*k ≤ (p 2)+R)
    (p0x0 : (p 0) ≤ (x 0) ∨ (x 0)+7*k ≤ (p 0)+R)
    (p0x1 : (p 0) ≤ (x 1) ∨ (x 1)+7*k ≤ (p 0)+R)
    (p0x2 : (p 0) ≤ (x 2) ∨ (x 2)+7*k ≤ (p 0)+R)
    (p1x2 : (p 1) ≤ (x 2) ∨ (x 2)+7*k ≤ (p 1)+R)
    (p0t : (p 0) ≤ t ∨ 7*k+t ≤ W+(p 0))
    (p1t : (p 1) ≤ t ∨ 7*k+t ≤ W+(p 1))
    (p2t : (p 2) ≤ t ∨ 7*k+t ≤ W+(p 2))
    (p2w : (p 2) ≤ w ∨ 7*k+w ≤ W+(p 2))
    (htest0 : (p 1+x 3+t) ≤ W ∨ W+p 0 < (p 1+x 3+t)+k ∨
      (p 1+x 3+t)+(p 0+p 2+x 2) < R+W ∨ (p 1+x 3+t)+(x 0+x 1+w) < R+W ∨
      R+2*k < (p 0+p 2+x 2)+p 0 ∨ R+2*k < (x 0+x 1+w)+p 0)
    (test1 : min (p 0+p 1+x 0+x 1) (min (p 2+x 2+t) (x 3+w)) < 6*k ∨ max R (W+k) < max (p 0+p 1+x 0+x 1) (max (p 2+x 2+t) (x 3+w)))
    (test2 : min (p 0+p 2+x 2) (min (p 1+x 3+t) (x 0+x 1+w)) < 6*k ∨ max R (W+k) < max (p 0+p 2+x 2) (max (p 1+x 3+t) (x 0+x 1+w)))
    (test3 : 2*min (p 0+x 0+x 2+t) (min (p 1+p 2+x 1) (x 3+w))+R+W < 2*max (p 0+x 0+x 2+t) (max (p 1+p 2+x 1) (x 3+w))+11*k) : False := by
  have htest1 := expand_m1 test1
  have htest2 := expand_m1 test2
  have htest3 := expand_dd test3
  rcases p0x0 with b0a|b0b
  · linarith only [hk, mass, split, b0a, cut1_1_1_1, base]
  · rcases p1x2 with b1a|b1b
    · linarith only [hk, mass, split, hi, cut0_0_2_2, b1a]
    · rcases p0t with b2a|b2b
      · rcases p1t with b3a|b3b
        · rcases p2t with b4a|b4b
          · linarith only [hk, mass, split, co2, top, b4a, tot, light, ord.1]
          · rcases p2w with b5a|b5b
            · rcases p2x01 with b6a|b6b
              · rcases cut0_1_1_2 with b7a|b7b
                · linarith only [hk, mass, split, lim, co2, b6a, cut1_1_1_1, tot, b7a]
                · rcases p0x1 with b8a|b8b
                  · linarith only [hk, mass, split, b7b, cut0_0_2_2, b8a, mono.2.1, b0b]
                  · linarith only [hk, mass, split, b7b, lim, cut0_0_2_2, b8b, cut1_1_1_1]
              · rcases cut0_1_1_2 with b7a|b7b
                · rcases p0x1 with b8a|b8b
                  · linarith only [hk, mass, split, b8a, base, b7a]
                  · rcases p0x2 with b9a|b9b
                    · rcases lx3 with b10a|b10b|b10c
                      · rcases htest2 with b11a|b11b|b11c|b11d|b11e|b11f
                        · linarith only [hk, mass, split, b11a, co2, b9a, tot, base]
                        · linarith only [hk, mass, split, b1b, b11b, b9a, b3a, b10a, cut1_1_1_1, b7a]
                        · rcases htest3 with b12a|b12b|b12c|b12d|b12e|b12f
                          · linarith only [hk, mass, split, b1b, b12a, b9a, b8b, b3a, b10a, cut0_0_0_4, tot, b4b]
                          · linarith only [hk, mass, split, b1b, b12b, b9a, b8b, b3a, b10a, cut0_0_0_4, base, light]
                          · linarith only [hk, mass, split, b12c, b1b, lim, mono.1, b10a, light, b4b]
                          · linarith only [hk, mass, split, b1b, b12d, b11c, co2, mono.1, b3a, cut0_0_0_4, mono.2.1, b4b]
                          · linarith only [hk, mass, split, b1b, b11c, b12e, mono.1, b9a, b10a, tot, base, light, b4b]
                          · linarith only [hk, mass, split, b1b, b12f, b11c, b9a, b8b, b3a, b10a, tot, base, b4b]
                        · linarith only [hk, mass, split, b1b, b11d.1, tot]
                        · rcases htest3 with b12a|b12b|b12c|b12d|b12e|b12f
                          · linarith only [hk, mass, split, b1b, b12a, b9a, b8b, b3a, b10a, cut0_0_0_4, tot, b4b]
                          · linarith only [hk, mass, split, b11e.2, b12b, hi, mono.1, init, b8b, b3a, cut0_0_0_4, ord.1]
                          · linarith only [hk, mass, split, b12c, b1b, b11e.2, mono.1, b10a, cut0_0_0_4, tot, light, b4b]
                          · linarith only [hk, mass, split, b1b, b12d, b11e.2, co2, mono.1, b3a, cut0_0_0_4, mono.2.1, b4b]
                          · linarith only [hk, mass, split, b1b, b11e.2, b12e, mono.1, b9a, b10a, tot, base, light, b4b]
                          · linarith only [hk, mass, split, b1b, b12f, b11e.2, b9a, b8b, b3a, b10a, tot, base, b4b]
                        · linarith only [hk, mass, split, b1b, b9a, cut0_0_2_2, b8b, b11f.2, b3a, b10a, b0b]
                      · rcases htest2 with b11a|b11b|b11c|b11d|b11e|b11f
                        · linarith only [hk, mass, split, co1, b11a, b9a, tot]
                        · linarith only [hk, mass, split, b10b, b1b, b11b, b3a, cut1_1_1_1, b7a]
                        · linarith only [hk, mass, split, b10b, b1b, b11c, cut0_0_2_2, b8b, b5a, tot, b0b, light, b4b]
                        · linarith only [hk, mass, split, b1b, b11d.1, tot]
                        · linarith only [hk, mass, split, b10b, b11e.2, b5a, tot, base, light, b4b]
                        · linarith only [hk, mass, split, b10b, b9a, cut0_0_2_2, b11f.2, cut1_1_1_1, b0b, b7a]
                      · rcases htest3 with b11a|b11b|b11c|b11d|b11e|b11f
                        · linarith only [hk, mass, split, b11a, hi, b10c, b8b, b3a, cut0_0_0_4, tot]
                        · rcases htest2 with b12a|b12b|b12c|b12d|b12e|b12f
                          · linarith only [hk, mass, split, b12a, co2, b9a, tot, base]
                          · linarith only [hk, mass, split, b1b, b12b, hi, b9a, b10c, b3a, base, light]
                          · linarith only [hk, mass, split, b1b, b12c, b11b, b8b, b3a, cut0_0_0_4, cut1_1_1_1, ord.1]
                          · linarith only [hk, mass, split, b1b, b12d.1, tot]
                          · linarith only [hk, mass, split, b1b, b12e.2, b11b, b8b, b3a, cut0_0_0_4, cut1_1_1_1, ord.1]
                          · linarith only [hk, mass, split, hi, b9a, b10c, b12f.2, b3a, base, light]
                        · linarith only [hk, mass, split, b11c, b1b, co2, hi, mono.1, b9a, b10c, b3a, cut0_0_0_4, light]
                        · linarith only [hk, mass, split, b1b, b11d, mono.1, b9a, b10c, b3a, cut0_0_0_4, tot, light]
                        · linarith only [hk, mass, split, b1b, b11e, co2, mono.1, b9a, b10c, cut0_0_0_4, tot, base, light]
                        · linarith only [hk, mass, split, b1b, b11f, lim, b10c, b8b, b3a, cut0_0_0_4, tot, b0b]
                    · rcases htest1 with b10a|b10b|b10c|b10d|b10e|b10f
                      · linarith only [hk, mass, split, hi, b10a, b9b, cut0_0_0_4]
                      · linarith only [hk, mass, split, b6b, hi, b10b, b3a, cut0_0_0_4]
                      · rcases htest0 with b11a|b11b|b11c|b11d|b11e|b11f
                        · linarith only [hk, mass, split, b6b, b10c, cut0_0_2_2, b11a, b9b, cut1_1_1_1, tot, ord.1, b7a]
                        · rcases htest2 with b12a|b12b|b12c|b12d|b12e|b12f
                          · linarith only [hk, mass, split, b10c, b12a, b0b, b4b, b7a]
                          · linarith only [hk, mass, split, b12b, b5a, b3a, b11b, tot]
                          · linarith only [hk, mass, split, b1b, b10c, b12c, b5a, tot, base, b4b]
                          · linarith only [hk, mass, split, b12d.1, b9b, tot, ord.1]
                          · linarith only [hk, mass, split, b10c, b12e.2, b5a, tot, base, b4b]
                          · linarith only [hk, mass, split, mono.1, b8b, b12f.1, b3a, b11b, mono.2.1, light]
                        · linarith only [hk, mass, split, b6b, b10c, hi, cut0_0_2_2, b9b, cut1_1_1_1, tot, b11c, b7a]
                        · linarith only [hk, mass, split, hi, cut0_0_2_2, b11d]
                        · linarith only [hk, mass, split, b1b, b11e, co2, tot, ord.1]
                        · linarith only [hk, mass, split, b11f, b6b, b10c, b9b, cut1_1_1_1, tot, ord.1, b7a]
                      · linarith only [hk, mass, split, b6b, b10d.1, tot]
                      · rcases lx3 with b11a|b11b|b11c
                        · rcases htest0 with b12a|b12b|b12c|b12d|b12e|b12f
                          · linarith only [hk, mass, split, b10e.2, b12a, b9b, b11a, cut1_1_1_1, tot, ord.1, b7a]
                          · rcases htest2 with b13a|b13b|b13c|b13d|b13e|b13f
                            · linarith only [hk, mass, split, b13a, co2, mono.1, b9b, cut0_0_0_4, tot, mono.2.1]
                            · linarith only [hk, mass, split, b13b, b5a, b3a, b12b, tot]
                            · linarith only [hk, mass, split, b13c, hi, b9b, cut0_0_0_4, tot, b4b]
                            · linarith only [hk, mass, split, b13d.1, b9b, tot, ord.1]
                            · rcases htest3 with b14a|b14b|b14c|b14d|b14e|b14f
                              · linarith only [hk, mass, split, b13e.1, b14a, hi, mono.1, b10e.1, b9b, cut0_0_0_4, tot, mono.2.1, b4b]
                              · linarith only [hk, mass, split, b10e.2, b14b, hi, b8b, b9b, b3a, cut0_0_0_4, tot]
                              · linarith only [hk, mass, split, b14c, b13e.2, hi, mono.1, b9b, b11a, cut0_0_0_4, tot, light, b4b]
                              · linarith only [hk, mass, split, b13e.1, b14d, b13e.2, co2, mono.1, b9b, cut0_0_0_4, tot, mono.2.1, b4b]
                              · linarith only [hk, mass, split, b13e.2, b14e, mono.1, near.2, b9b, b5a, tot, light, b4b]
                              · linarith only [hk, mass, split, b13e.1, b14f, mono.1, b8b, b9b, b11a, tot, ord.1, b4b]
                            · linarith only [hk, mass, split, mono.1, b9b, b13f.1, b3a, b12b, mono.2.1, light]
                          · linarith only [hk, mass, split, b10e.2, b9b, b11a, cut1_1_1_1, b12c, ord.1, b7a]
                          · linarith only [hk, mass, split, b1b, lim, b11a, b12d]
                          · linarith only [hk, mass, split, b12e, lim, b9b, tot, ord.1]
                          · linarith only [hk, mass, split, b12f, b10e.2, b9b, cut1_1_1_1, tot, ord.1, b7a]
                        · rcases htest2 with b12a|b12b|b12c|b12d|b12e|b12f
                          · linarith only [hk, mass, split, b11b, b12a, b0b, light, b4b, b7a]
                          · linarith only [hk, mass, split, b6b, b11b, b12b, cut0_0_2_2, b9b, cut1_1_1_1, tot, ord.1, b7a]
                          · linarith only [hk, mass, split, b12c, hi, b9b, cut0_0_0_4, tot, b4b]
                          · linarith only [hk, mass, split, b12d.1, b9b, tot, ord.1]
                          · linarith only [hk, mass, split, b11b, b12e.2, b5a, tot, base, light, b4b]
                          · linarith only [hk, mass, split, b6b, b11b, hi, cut0_0_2_2, b12f.2, b9b, cut1_1_1_1, tot, b7a]
                        · linarith only [hk, mass, split, b10e.2, hi, b11c, b9b, cut0_0_0_4, tot]
                      · linarith only [hk, mass, split, b10f.2, hi, b3a, cut0_0_0_4]
                · linarith only [hk, mass, split, b7b, b6b, hi, cut0_0_2_2, tot, mono.2.1, b0b]
            · linarith only [hk, mass, split, hi, b5b, tot, base, light, b4b]
        · linarith only [hk, mass, split, co1, b3b, b2a, light]
      · linarith only [hk, mass, split, lim, bottom, b2b, light]

set_option maxHeartbeats 4000000 in
lemma triple_arithmetic_G5 (p : Fin 3 → ℕ) (x : Fin 5 → ℕ) (k t w R W : ℕ) (hk : 0 < k)
    (ord : p 0 ≤ p 1 ∧ p 1 ≤ p 2)
    (_lo : k < p 0)
    (tot : p 0+p 1+p 2 = 7*k)
    (bottom : k < t)
    (top : t ≤ w)
    (light : W < 6*k)
    (split : W = t+w)
    (init : k < x 0)
    (mono : x 0 ≤ x 1 ∧ x 1 ≤ x 2 ∧ x 2 ≤ x 3 ∧ x 3 ≤ x 4)
    (_pair : x 3+x 4 < 6*k)
    (mass : R = x 0+x 1+x 2+x 3+x 4)
    (near : 6*k ≤ R ∧ R ≤ 7*k)
    (lim : p 0 ≤ 2*k)
    (co1 : p 1 ≤ p 0+k)
    (co2 : p 1+k < p 2)
    (base : 3*k ≤ 2*p 0)
    (hi : 7*k ≤ 4*p 1)
    (cut0_0_0_0_2 : 4*x 4 < 7*k)
    (lx12 : R < 5*k+p 0 ∨ (x 1+x 2) ≤ t ∨ R+t ≤ W+(x 1+x 2))
    (p0x3 : (p 0) ≤ (x 3) ∨ (x 3)+7*k ≤ (p 0)+R)
    (p1x4 : (p 1) ≤ (x 4) ∨ (x 4)+7*k ≤ (p 1)+R)
    (p0t : (p 0) ≤ t ∨ 7*k+t ≤ W+(p 0))
    (p1t : (p 1) ≤ t ∨ 7*k+t ≤ W+(p 1))
    (p2t : (p 2) ≤ t ∨ 7*k+t ≤ W+(p 2))
    (p2w : (p 2) ≤ w ∨ 7*k+w ≤ W+(p 2))
    (test0 : min (p 0+p 2+x 3) (min (p 1+x 1+x 2+t) (x 0+x 4+w)) < 6*k ∨ max R (W+k) < max (p 0+p 2+x 3) (max (p 1+x 1+x 2+t) (x 0+x 4+w)))
    (test1 : 2*min (p 0+x 2+w) (min (p 1+p 2+x 1) (x 0+x 3+x 4+t))+R+W < 2*max (p 0+x 2+w) (max (p 1+p 2+x 1) (x 0+x 3+x 4+t))+11*k)
    (test2 : 2*min (p 0+x 3+x 4+t) (min (p 1+p 2+x 0) (x 1+x 2+w))+R+W < 2*max (p 0+x 3+x 4+t) (max (p 1+p 2+x 0) (x 1+x 2+w))+11*k)
    (test3 : 2*min (p 0+p 2+x 3) (min (p 1+x 1+x 2+t) (x 0+x 4+w))+R+W < 2*max (p 0+p 2+x 3) (max (p 1+x 1+x 2+t) (x 0+x 4+w))+11*k) : False := by
  have htest0 := expand_m1 test0
  have htest1 := expand_dd test1
  have htest2 := expand_dd test2
  have htest3 := expand_dd test3
  rcases p1x4 with b0a|b0b
  · linarith only [hk, mass, split, cut0_0_0_0_2, b0a, hi]
  · rcases p0t with b1a|b1b
    · rcases p1t with b2a|b2b
      · rcases p2t with b3a|b3b
        · linarith only [hk, mass, split, top, lim, tot, co2, b3a, light]
        · rcases p2w with b4a|b4b
          · rcases p0x3 with b5a|b5b
            · rcases lx12 with b6a|b6b|b6c
              · rcases htest0 with b7a|b7b|b7c|b7d|b7e|b7f
                · linarith only [hk, mass, split, b7a, b5a, base, tot, co2]
                · linarith only [hk, mass, split, ord.1, b0b, b6a, mono.1, mono.2.1, mono.2.2.2, b7b, b2a]
                · linarith only [hk, mass, split, init, b0b, b3b, b6a, b5a, base, tot, b7c, mono.2.2.2]
                · linarith only [hk, mass, split, b7d.1, b0b, tot, mono.2.2.2]
                · linarith only [hk, mass, split, init, b7e.2, b3b, b6a, b5a, base, tot, mono.2.2.2]
                · linarith only [hk, mass, split, b0b, lim, b6a, mono.1, b5a, mono.2.1, mono.2.2.2, b7f.2, b2a]
              · rcases htest0 with b7a|b7b|b7c|b7d|b7e|b7f
                · linarith only [hk, mass, split, b7a, b5a, tot, co1]
                · linarith only [hk, mass, split, init, b6b, cut0_0_0_0_2, b0b, mono.1, mono.2.1, mono.2.2.2, b7b]
                · linarith only [hk, mass, split, init, b3b, b5a, base, b7c, b4a, mono.2.2.2]
                · linarith only [hk, mass, split, b7d.1, b0b, tot, mono.2.2.2]
                · linarith only [hk, mass, split, b6b, b7e.2, b3b, base, tot, b4a, light]
                · linarith only [hk, mass, split, b6b, cut0_0_0_0_2, b0b, mono.1, b5a, co1, mono.2.1, mono.2.2.2, b7f.2]
              · rcases htest0 with b7a|b7b|b7c|b7d|b7e|b7f
                · linarith only [hk, mass, split, b7a, b5a, tot, co1]
                · linarith only [hk, mass, split, b6c, b0b, b5a, base, light, hi, mono.2.2.2, b7b, b2a]
                · linarith only [hk, mass, split, init, b6c, b5a, base, b7c, mono.2.2.2]
                · linarith only [hk, mass, split, b7d.1, b0b, tot, mono.2.2.2]
                · linarith only [hk, mass, split, init, b6c, b7e.1, b5a, base, light, mono.2.2.2, b2a]
                · linarith only [hk, mass, split, b6c, b5a, base, light, hi, b7f.2, b2a]
            · rcases lx12 with b6a|b6b|b6c
              · rcases htest0 with b7a|b7b|b7c|b7d|b7e|b7f
                · linarith only [hk, mass, split, cut0_0_0_0_2, b7a, mono.1, base, tot, co2, mono.2.2.1, mono.2.1, b5b]
                · linarith only [hk, mass, split, ord.1, b0b, b6a, mono.1, mono.2.1, mono.2.2.2, b7b, b2a]
                · rcases htest1 with b8a|b8b|b8c|b8d|b8e|b8f
                  · linarith only [hk, mass, split, b8a, b3b, base, tot, b7c, b4a, mono.2.2.1, mono.2.1, b2a, b5b]
                  · linarith only [hk, mass, split, init, b8b, b3b, b7c, b4a, light, mono.2.1, mono.2.2.2, b5b]
                  · linarith only [hk, mass, split, init, b8c, ord.1, b3b, b6a, b1a, tot, b7c, mono.2.2.1, mono.2.2.2, b5b]
                  · linarith only [hk, mass, split, init, b3b, mono.1, b8d, tot, b7c, b4a, light, hi, mono.2.2.2, b5b]
                  · rcases htest2 with b9a|b9b|b9c|b9d|b9e|b9f
                    · linarith only [hk, mass, split, b3b, tot, b7c, b9a, b4a, mono.2.2.1, mono.2.1, hi, mono.2.2.2, b2a, b5b]
                    · linarith only [hk, mass, split, b9b, base, b7c, mono.2.2.1, light, mono.2.1, hi, mono.2.2.2, b2a, b5b]
                    · linarith only [hk, mass, split, b8e, init, ord.1, lim, b3b, tot, b7c, mono.2.2.1, b9c, mono.2.2.2, b5b]
                    · linarith only [hk, mass, split, init, b9d, b1a, tot, mono.2.2.1, light, mono.2.1, mono.2.2.2]
                    · linarith only [hk, mass, split, b8e, init, ord.1, b0b, b3b, b9e, b6a, tot, b7c, mono.2.2.1, b5b]
                    · linarith only [hk, mass, split, b9f, b3b, b6a, b1a, tot, b7c, mono.2.2.1, mono.2.1, hi, mono.2.2.2, b5b]
                  · rcases htest2 with b9a|b9b|b9c|b9d|b9e|b9f
                    · linarith only [hk, mass, split, b3b, tot, b7c, b9a, b4a, mono.2.2.1, mono.2.1, hi, mono.2.2.2, b2a, b5b]
                    · linarith only [hk, mass, split, b9b, base, b7c, mono.2.2.1, light, mono.2.1, hi, mono.2.2.2, b2a, b5b]
                    · linarith only [hk, mass, split, init, ord.1, b3b, tot, b7c, b9c, b8f, mono.2.1, hi, b5b]
                    · linarith only [hk, mass, split, init, b9d, b1a, tot, mono.2.2.1, light, mono.2.1, mono.2.2.2]
                    · linarith only [hk, mass, split, ord.1, b0b, b3b, b9e, b6a, mono.1, b1a, tot, b8f, mono.2.1, b5b]
                    · linarith only [hk, mass, split, b9f, b3b, b6a, tot, b7c, mono.2.2.1, mono.2.1, hi, mono.2.2.2, b2a, b5b]
                · linarith only [hk, mass, split, b7d.1, b0b, tot, mono.2.2.2]
                · rcases htest1 with b8a|b8b|b8c|b8d|b8e|b8f
                  · linarith only [hk, mass, split, b8a, b7e.2, b3b, b6a, tot, mono.2.2.1, mono.2.1, hi, b2a, b5b]
                  · linarith only [hk, mass, split, top, b8b, b7e.2, b3b, b6a, tot, b4a, mono.2.2.1, mono.2.1, b5b]
                  · linarith only [hk, mass, split, init, b8c, b7e.2, b3b, b6a, b1a, tot, co2, mono.2.2.1, mono.2.1, mono.2.2.2]
                  · linarith only [hk, mass, split, init, b7e.2, b3b, b6a, mono.1, b8d, base, tot, light, hi]
                  · rcases htest2 with b9a|b9b|b9c|b9d|b9e|b9f
                    · linarith only [hk, mass, split, b7e.1, b3b, mono.1, base, tot, co2, b9a, mono.2.2.1, mono.2.1, mono.2.2.2, b5b]
                    · linarith only [hk, mass, split, b9b, b6a, mono.1, mono.2.2.1, light, mono.2.1, hi, mono.2.2.2, b2a, b5b]
                    · rcases htest3 with b10a|b10b|b10c|b10d|b10e|b10f
                      · linarith only [hk, mass, split, init, b7e.2, b3b, b6a, b10a, tot, mono.2.2.1, light, b9c, mono.2.1, hi]
                      · linarith only [hk, mass, split, init, ord.1, b7e.2, b3b, b6a, tot, b10b, mono.2.2.1, light, b9c, mono.2.1]
                      · linarith only [hk, mass, split, init, b10c, b7e.2, lim, b3b, b6a, tot, b9c, hi, mono.2.2.2]
                      · linarith only [hk, mass, split, init, ord.1, b7e.2, b3b, b10d, b6a, tot, mono.2.2.1, b9c, mono.2.1, hi]
                      · linarith only [hk, mass, split, b8e, init, b7e.1, ord.1, b7e.2, b3b, tot, b10e, mono.2.2.1, b9c, mono.2.2.2]
                      · linarith only [hk, mass, split, b8e, init, ord.1, b7e.2, b3b, tot, mono.2.2.1, light, b9c, b10f, mono.2.2.2]
                    · linarith only [hk, mass, split, init, b9d, ord.1, b7e.2, b6a, b1a, tot, co2, mono.2.2.1, mono.2.1, mono.2.2.2]
                    · linarith only [hk, mass, split, b8e, init, b7e.2, b3b, b9e, b6a, tot, mono.2.2.1, mono.2.1, hi, b5b]
                    · linarith only [hk, mass, split, b8e, b7e.1, b0b, b9f, b3b, mono.1, tot, mono.2.2.1, mono.2.1, mono.2.2.2, b5b]
                  · rcases htest2 with b9a|b9b|b9c|b9d|b9e|b9f
                    · linarith only [hk, mass, split, b7e.1, mono.1, base, tot, b9a, b4a, mono.2.2.1, mono.2.1, mono.2.2.2, b2a, b5b]
                    · linarith only [hk, mass, split, init, b9b, b7e.1, tot, co2, mono.2.2.1, light, mono.2.1, mono.2.2.2, b5b]
                    · linarith only [hk, mass, split, init, b7e.2, lim, b3b, tot, b9c, b8f, mono.2.1, hi]
                    · linarith only [hk, mass, split, init, b9d, b1a, tot, mono.2.2.1, light, mono.2.1, mono.2.2.2]
                    · linarith only [hk, mass, split, ord.1, b0b, b3b, b9e, b6a, mono.1, b1a, tot, b8f, mono.2.1, b5b]
                    · linarith only [hk, mass, split, b7e.1, b0b, b9f, b3b, b6a, mono.1, tot, mono.2.2.1, mono.2.1, hi, b5b]
                · rcases htest2 with b8a|b8b|b8c|b8d|b8e|b8f
                  · linarith only [hk, mass, split, b0b, b7f.1, b6a, mono.1, tot, b8a, mono.2.2.1, mono.2.1, hi, b7f.2, b2a]
                  · linarith only [hk, mass, split, b8b, b0b, b6a, mono.1, mono.2.2.1, light, mono.2.1, hi, b7f.2, b2a]
                  · rcases htest1 with b9a|b9b|b9c|b9d|b9e|b9f
                    · linarith only [hk, mass, split, b9a, b0b, b3b, b6a, mono.1, b1a, tot, mono.2.2.1, mono.2.1, hi, b5b]
                    · linarith only [hk, mass, split, b9b, b0b, b7f.1, b6a, mono.1, tot, co2, mono.2.1, b7f.2, b2a]
                    · linarith only [hk, mass, split, b9c, cut0_0_0_0_2, mono.1, b1a, tot, b8c, b7f.2]
                    · linarith only [hk, mass, split, cut0_0_0_0_2, b7f.1, mono.1, b9d, b1a, tot, mono.2.1, hi, b7f.2, b2a]
                    · linarith only [hk, mass, split, b9e, cut0_0_0_0_2, ord.1, b0b, lim, b7f.1, mono.1, tot, b8c, b7f.2, b2a]
                    · linarith only [hk, mass, split, b0b, lim, b7f.1, b6a, tot, mono.2.2.1, b8c, b9f, mono.2.1, b7f.2, b2a]
                  · linarith only [hk, mass, split, init, b8d, b6a, b1a, base, tot, mono.2.2.1, light, mono.2.1, b7f.2]
                  · rcases htest1 with b9a|b9b|b9c|b9d|b9e|b9f
                    · linarith only [hk, mass, split, b9a, b0b, b3b, b8e, b6a, mono.1, tot, mono.2.1, hi, b7f.2, b2a]
                    · linarith only [hk, mass, split, cut0_0_0_0_2, b9b, b7f.1, mono.1, base, mono.2.1, near.1, hi, b7f.2, b2a]
                    · linarith only [hk, mass, split, b9c, cut0_0_0_0_2, b0b, lim, b8e, b7f.1, mono.1, b1a, tot, b7f.2, b2a]
                    · linarith only [hk, mass, split, cut0_0_0_0_2, b7f.1, mono.1, b9d, b1a, tot, mono.2.1, hi, b7f.2, b2a]
                    · linarith only [hk, mass, split, b9e, b0b, lim, b8e, b7f.1, mono.1, b7f.2, b2a]
                    · linarith only [hk, mass, split, cut0_0_0_0_2, b0b, b8e, b7f.1, mono.1, b1a, tot, co2, b9f, mono.2.1, b5b]
                  · linarith only [hk, mass, split, b0b, b8f, b3b, b6a, mono.1, tot, b4a, mono.2.1, b7f.2, b2a]
              · rcases htest0 with b7a|b7b|b7c|b7d|b7e|b7f
                · linarith only [hk, mass, split, b6b, cut0_0_0_0_2, b0b, b3b, b7a, mono.1, tot, b4a, light, mono.2.1, b5b]
                · linarith only [hk, mass, split, b6b, cut0_0_0_0_2, b0b, lim, mono.1, mono.2.1, mono.2.2.2, b7b, b5b]
                · linarith only [hk, mass, split, b6b, b3b, tot, b7c, b4a, light, hi, b5b]
                · linarith only [hk, mass, split, b7d.1, ord.1, tot, b5b]
                · linarith only [hk, mass, split, b6b, b7e.2, b3b, base, tot, b4a, light]
                · linarith only [hk, mass, split, b6b, cut0_0_0_0_2, b0b, b3b, b7f.1, mono.1, tot, light, mono.2.1, b5b]
              · rcases htest3 with b7a|b7b|b7c|b7d|b7e|b7f
                · linarith only [hk, mass, split, init, b6c, b7a, co2, mono.2.2.1, light, mono.2.1, mono.2.2.2, b5b]
                · linarith only [hk, mass, split, cut0_0_0_0_2, b0b, mono.1, tot, b7b, co2, mono.2.2.1, light, mono.2.1, b2a, b5b]
                · linarith only [hk, mass, split, b6c, cut0_0_0_0_2, b7c, mono.1, b1a, base, tot, mono.2.1, hi, b5b]
                · rcases htest2 with b8a|b8b|b8c|b8d|b8e|b8f
                  · linarith only [hk, mass, split, b6c, mono.1, base, tot, b8a, mono.2.2.1, mono.2.1, hi, mono.2.2.2, b2a, b5b]
                  · linarith only [hk, mass, split, b8b, b7d, mono.1, mono.2.2.1, light, mono.2.1, hi, mono.2.2.2, b2a, b5b]
                  · linarith only [hk, mass, split, init, b6c, b0b, b7d, b1a, tot, co2, light, b8c, mono.2.2.2]
                  · linarith only [hk, mass, split, init, b8d, b1a, tot, mono.2.2.1, light, mono.2.1, mono.2.2.2]
                  · linarith only [hk, mass, split, init, b6c, ord.1, b0b, b8e, tot, co2, mono.2.2.1, light, mono.2.1, b5b]
                  · linarith only [hk, mass, split, b6c, b0b, lim, b8f, mono.1, tot, mono.2.2.1, mono.2.1, mono.2.2.2, b2a, b5b]
                · linarith only [hk, mass, split, init, b6c, ord.1, lim, b1a, tot, b7e, mono.2.2.1, mono.2.1, mono.2.2.2, b5b]
                · linarith only [hk, mass, split, init, b6c, b3b, tot, mono.2.2.1, light, mono.2.1, b7f, mono.2.2.2, b5b]
          · linarith only [hk, mass, split, b3b, base, tot, light, b4b, hi]
      · linarith only [hk, mass, split, b1a, co1, light, b2b]
    · linarith only [hk, mass, split, lim, bottom, light, b1b]

lemma triple_cuts_G3 {k : ℕ} (X : Fin 3 → ℕ)
    (init : ∀ i, k < X i) (mono : Monotone X)
    (v : ℕ → ℕ) (score : (∀ x, k < x →
      2 ≤ v x ∧ (6*k ≤ 4*x → 3 ≤ v x) ∧ (7*k ≤ 4*x → 4 ≤ v x) ∧
      (10*k ≤ 4*x → 5 ≤ v x) ∧ (11*k ≤ 4*x → 6 ≤ v x) ∧ (13*k ≤ 4*x → 7 ≤ v x) ∧
      (14*k ≤ 4*x → 8 ≤ v x) ∧ (17*k ≤ 4*x → 9 ≤ v x) ∧ (18*k ≤ 4*x → 10 ≤ v x) ∧
      (20*k ≤ 4*x → 12 ≤ v x))) (bad : (∑ i, v (X i)) < 12) :
    (4*X 2 < 14*k) ∧
    (4*X 1 < 6*k ∨ 4*X 2 < 13*k) ∧
    (4*X 1 < 7*k ∨ 4*X 2 < 11*k) ∧
    (4*X 1 < 10*k) ∧
    (4*X 0 < 6*k ∨ 4*X 2 < 11*k) ∧
    (4*X 0 < 6*k ∨ 4*X 1 < 7*k ∨ 4*X 2 < 10*k) ∧
    (4*X 0 < 7*k) := by
  rw [Fin.sum_univ_three] at bad
  have := mono (by decide : (0 : Fin 3) ≤ 1)
  have := mono (by decide : (1 : Fin 3) ≤ 2)
  have cell (i) := score _ (init i)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · by_contra! h
    have := (cell 0).1
    have := (cell 1).1
    have := (cell 2).2.2.2.2.2.2.1 (by omega)
    omega
  · by_contra! h
    have := (cell 0).1
    have := (cell 1).2.1 (by omega)
    have := (cell 2).2.2.2.2.2.1 (by omega)
    omega
  · by_contra! h
    have := (cell 0).1
    have := (cell 1).2.2.1 (by omega)
    have := (cell 2).2.2.2.2.1 (by omega)
    omega
  · by_contra! h
    have := (cell 0).1
    have := (cell 1).2.2.2.1 (by omega)
    have := (cell 2).2.2.2.1 (by omega)
    omega
  · by_contra! h
    have := (cell 0).2.1 (by omega)
    have := (cell 1).2.1 (by omega)
    have := (cell 2).2.2.2.2.1 (by omega)
    omega
  · by_contra! h
    have := (cell 0).2.1 (by omega)
    have := (cell 1).2.2.1 (by omega)
    have := (cell 2).2.2.2.1 (by omega)
    omega
  · by_contra! h
    have := (cell 0).2.2.1 (by omega)
    have := (cell 1).2.2.1 (by omega)
    have := (cell 2).2.2.1 (by omega)
    omega

set_option maxHeartbeats 800000 in
lemma triple_case_G3 (p : Fin 3 → ℕ) {k : ℕ} (X : Fin 3 → ℕ) (R W t w : ℕ)
    (ord : Monotone p) (lo : k < p 0) (sum : ∑ i, p i = 7*k)
    (bottom : k < t) (top : t ≤ w) (light : W < 6*k) (parts : W = t+w)
    (init : ∀ i, k < X i) (mono : Monotone X) (pair : ∀ i j, i ≠ j → X i + X j < 6*k)
    (mass : R = ∑ i, X i) (near : 7*k ≤ R+p 0 ∧ R ≤ 7*k)
    (law : ∀ U : Finset (Fin 3),
      ((∑ j ∈ U, p j) ≤ t ∨ 7*k+t ≤ W+(∑ j ∈ U, p j)) ∧
      ((∑ j ∈ U, p j) ≤ w ∨ 7*k+w ≤ W+(∑ j ∈ U, p j)))
    (avoid : ∀ (T : Finset (Fin 3)) (U : Finset (Fin 3)), (∑ j ∈ U, p j) ≤ (∑ i ∈ T, X i) ∨
      (∑ i ∈ T, X i)+7*k ≤ (∑ j ∈ U, p j)+R)
    (_cross : ∀ T : Finset (Fin 3), R < 5*k+p 0 ∨
      (∑ i ∈ T, X i) ≤ t ∨ R+t ≤ W+(∑ i ∈ T, X i))
    (tests : 6*k ≤ R → (∀ (f : Fin 3 → Fin 3) (l : Fin 3 → Fin 3) (c d : Fin 3),
      let Z (z : Fin 3) := (∑ j, if f j = z then p j else 0) +
        (∑ j, if l j = z then X j else 0) + (if c = z then t else 0) + (if d = z then w else 0)
      ((2*min (Z 0) (min (Z 1) (Z 2))+R+W < 2*max (Z 0) (max (Z 1) (Z 2))+11*k) ∧
        (min (Z 0) (min (Z 1) (Z 2)) < 6*k ∨ max R (W+k) < max (Z 0) (max (Z 1) (Z 2))) ∧
        ((Z 0) ≤ W ∨ W+k < (Z 0) ∨ (Z 1) < R ∧ R < (Z 2) ∨ (Z 2) < R ∧ R < (Z 1)) ∧
        ((Z 0) ≤ W ∨ W+(p 0) < (Z 0)+k ∨ (Z 0)+(Z 1) < R+W ∨ (Z 0)+(Z 2) < R+W ∨
          R+2*k < (Z 1)+(p 0) ∨ R+2*k < (Z 2)+(p 0)) ∧
        ((Z 0) ≤ W ∨ W+(p 0) < (Z 0)+k ∨ (Z 0)+2*(Z 1) < 2*R+W ∨ (Z 0)+2*(Z 2) < 2*R+W ∨
          R+4*k < (Z 1)+2*(p 0) ∨ R+4*k < (Z 2)+2*(p 0)))))
    (hk : 0 < k) (lim : p 0 ≤ 2*k) (co1 : p 1 ≤ p 0+k) (co2 : p 1+k < p 2)
    (base : 3*k ≤ 2*p 0) (hi : 7*k ≤ 4*p 1) (high : 6*k ≤ R)
    (v : ℕ → ℕ) (score : (∀ x, k < x →
      2 ≤ v x ∧ (6*k ≤ 4*x → 3 ≤ v x) ∧ (7*k ≤ 4*x → 4 ≤ v x) ∧
      (10*k ≤ 4*x → 5 ≤ v x) ∧ (11*k ≤ 4*x → 6 ≤ v x) ∧ (13*k ≤ 4*x → 7 ≤ v x) ∧
      (14*k ≤ 4*x → 8 ≤ v x) ∧ (17*k ≤ 4*x → 9 ≤ v x) ∧ (18*k ≤ 4*x → 10 ≤ v x) ∧
      (20*k ≤ 4*x → 12 ≤ v x))) (bad : (∑ i, v (X i)) < 12) : False := by
  obtain ⟨cut0_0_6,cut0_1_5,cut0_2_4,cut0_3_3,cut1_1_4,cut1_2_3,cut2_2_2⟩ :=
    triple_cuts_G3 X init mono v score bad
  rw [Fin.sum_univ_three] at sum
  rw [Fin.sum_univ_three] at mass
  refine triple_arithmetic_G3 p X k t w R W hk
    ⟨ord (by decide : (0 : Fin 3) ≤ 1),ord (by decide : (1 : Fin 3) ≤ 2)⟩ lo sum
    bottom top light parts (init 0) ⟨mono (by decide : (0 : Fin 3) ≤ 1),
      mono (by decide : (1 : Fin 3) ≤ 2)⟩
    (pair 1 2 (by decide)) mass ⟨high,near.2⟩ lim co1 co2 base hi
    cut0_0_6 cut0_1_5 cut0_2_4 cut0_3_3 cut1_1_4 cut1_2_3 cut2_2_2
    ?_ ?_ ?_ ?_ ?_
    ?_
  · simpa only [sum_singleton] using avoid {0} {0}
  · simpa only [sum_singleton] using avoid {0} {1}
  · simpa only [sum_singleton] using avoid {2} {2}
  · simpa only [sum_singleton] using (law {0}).1
  · simpa only [sum_singleton] using (law {2}).1
  · have h := (tests high ![0,1,0] ![0,2,1] 1 2).2.1
    simpa [Fin.sum_univ_three,add_assoc] using h

lemma triple_cuts_G4 {k : ℕ} (X : Fin 4 → ℕ)
    (init : ∀ i, k < X i) (mono : Monotone X)
    (v : ℕ → ℕ) (score : (∀ x, k < x →
      2 ≤ v x ∧ (6*k ≤ 4*x → 3 ≤ v x) ∧ (7*k ≤ 4*x → 4 ≤ v x) ∧
      (10*k ≤ 4*x → 5 ≤ v x) ∧ (11*k ≤ 4*x → 6 ≤ v x) ∧ (13*k ≤ 4*x → 7 ≤ v x) ∧
      (14*k ≤ 4*x → 8 ≤ v x) ∧ (17*k ≤ 4*x → 9 ≤ v x) ∧ (18*k ≤ 4*x → 10 ≤ v x) ∧
      (20*k ≤ 4*x → 12 ≤ v x))) (bad : (∑ i, v (X i)) < 12) :
    (4*X 3 < 11*k) ∧
    (4*X 2 < 7*k) ∧
    (4*X 1 < 6*k ∨ 4*X 3 < 7*k) ∧
    (4*X 0 < 6*k) := by
  rw [Fin.sum_univ_four] at bad
  have := mono (by decide : (0 : Fin 4) ≤ 1)
  have := mono (by decide : (1 : Fin 4) ≤ 2)
  have := mono (by decide : (2 : Fin 4) ≤ 3)
  have cell (i) := score _ (init i)
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_contra! h
    have := (cell 0).1
    have := (cell 1).1
    have := (cell 2).1
    have := (cell 3).2.2.2.2.1 (by omega)
    omega
  · by_contra! h
    have := (cell 0).1
    have := (cell 1).1
    have := (cell 2).2.2.1 (by omega)
    have := (cell 3).2.2.1 (by omega)
    omega
  · by_contra! h
    have := (cell 0).1
    have := (cell 1).2.1 (by omega)
    have := (cell 2).2.1 (by omega)
    have := (cell 3).2.2.1 (by omega)
    omega
  · by_contra! h
    have := (cell 0).2.1 (by omega)
    have := (cell 1).2.1 (by omega)
    have := (cell 2).2.1 (by omega)
    have := (cell 3).2.1 (by omega)
    omega

set_option maxHeartbeats 800000 in
lemma triple_case_G4 (p : Fin 3 → ℕ) {k : ℕ} (X : Fin 4 → ℕ) (R W t w : ℕ)
    (ord : Monotone p) (lo : k < p 0) (sum : ∑ i, p i = 7*k)
    (bottom : k < t) (top : t ≤ w) (light : W < 6*k) (parts : W = t+w)
    (init : ∀ i, k < X i) (mono : Monotone X) (pair : ∀ i j, i ≠ j → X i + X j < 6*k)
    (mass : R = ∑ i, X i) (near : 7*k ≤ R+p 0 ∧ R ≤ 7*k)
    (law : ∀ U : Finset (Fin 3),
      ((∑ j ∈ U, p j) ≤ t ∨ 7*k+t ≤ W+(∑ j ∈ U, p j)) ∧
      ((∑ j ∈ U, p j) ≤ w ∨ 7*k+w ≤ W+(∑ j ∈ U, p j)))
    (avoid : ∀ (T : Finset (Fin 4)) (U : Finset (Fin 3)), (∑ j ∈ U, p j) ≤ (∑ i ∈ T, X i) ∨
      (∑ i ∈ T, X i)+7*k ≤ (∑ j ∈ U, p j)+R)
    (cross : ∀ T : Finset (Fin 4), R < 5*k+p 0 ∨
      (∑ i ∈ T, X i) ≤ t ∨ R+t ≤ W+(∑ i ∈ T, X i))
    (tests : 6*k ≤ R → (∀ (f : Fin 3 → Fin 3) (l : Fin 4 → Fin 3) (c d : Fin 3),
      let Z (z : Fin 3) := (∑ j, if f j = z then p j else 0) +
        (∑ j, if l j = z then X j else 0) + (if c = z then t else 0) + (if d = z then w else 0)
      ((2*min (Z 0) (min (Z 1) (Z 2))+R+W < 2*max (Z 0) (max (Z 1) (Z 2))+11*k) ∧
        (min (Z 0) (min (Z 1) (Z 2)) < 6*k ∨ max R (W+k) < max (Z 0) (max (Z 1) (Z 2))) ∧
        ((Z 0) ≤ W ∨ W+k < (Z 0) ∨ (Z 1) < R ∧ R < (Z 2) ∨ (Z 2) < R ∧ R < (Z 1)) ∧
        ((Z 0) ≤ W ∨ W+(p 0) < (Z 0)+k ∨ (Z 0)+(Z 1) < R+W ∨ (Z 0)+(Z 2) < R+W ∨
          R+2*k < (Z 1)+(p 0) ∨ R+2*k < (Z 2)+(p 0)) ∧
        ((Z 0) ≤ W ∨ W+(p 0) < (Z 0)+k ∨ (Z 0)+2*(Z 1) < 2*R+W ∨ (Z 0)+2*(Z 2) < 2*R+W ∨
          R+4*k < (Z 1)+2*(p 0) ∨ R+4*k < (Z 2)+2*(p 0)))))
    (hk : 0 < k) (lim : p 0 ≤ 2*k) (co1 : p 1 ≤ p 0+k) (co2 : p 1+k < p 2)
    (base : 3*k ≤ 2*p 0) (hi : 7*k ≤ 4*p 1) (high : 6*k ≤ R)
    (v : ℕ → ℕ) (score : (∀ x, k < x →
      2 ≤ v x ∧ (6*k ≤ 4*x → 3 ≤ v x) ∧ (7*k ≤ 4*x → 4 ≤ v x) ∧
      (10*k ≤ 4*x → 5 ≤ v x) ∧ (11*k ≤ 4*x → 6 ≤ v x) ∧ (13*k ≤ 4*x → 7 ≤ v x) ∧
      (14*k ≤ 4*x → 8 ≤ v x) ∧ (17*k ≤ 4*x → 9 ≤ v x) ∧ (18*k ≤ 4*x → 10 ≤ v x) ∧
      (20*k ≤ 4*x → 12 ≤ v x))) (bad : (∑ i, v (X i)) < 12) : False := by
  obtain ⟨cut0_0_0_4,cut0_0_2_2,cut0_1_1_2,cut1_1_1_1⟩ :=
    triple_cuts_G4 X init mono v score bad
  rw [Fin.sum_univ_three] at sum
  rw [Fin.sum_univ_four] at mass
  refine triple_arithmetic_G4 p X k t w R W hk
    ⟨ord (by decide : (0 : Fin 3) ≤ 1),ord (by decide : (1 : Fin 3) ≤ 2)⟩ lo sum
    bottom top light parts (init 0) ⟨mono (by decide : (0 : Fin 4) ≤ 1),
      mono (by decide : (1 : Fin 4) ≤ 2),
      mono (by decide : (2 : Fin 4) ≤ 3)⟩
    (pair 2 3 (by decide)) mass ⟨high,near.2⟩ lim co1 co2 base hi
    cut0_0_0_4 cut0_0_2_2 cut0_1_1_2 cut1_1_1_1
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_
  · simpa only [sum_singleton] using cross {3}
  · simpa only [sum_pair (by decide : (0 : Fin 4) ≠ 1), sum_singleton] using avoid {0,1} {2}
  · simpa only [sum_singleton] using avoid {0} {0}
  · simpa only [sum_singleton] using avoid {1} {0}
  · simpa only [sum_singleton] using avoid {2} {0}
  · simpa only [sum_singleton] using avoid {2} {1}
  · simpa only [sum_singleton] using (law {0}).1
  · simpa only [sum_singleton] using (law {1}).1
  · simpa only [sum_singleton] using (law {2}).1
  · simpa only [sum_singleton] using (law {2}).2
  · have h := (tests high ![1,0,1] ![2,2,1,0] 0 2).2.2.2.1
    simpa [Fin.sum_univ_three,Fin.sum_univ_four,add_assoc] using h
  · have h := (tests high ![0,0,1] ![0,0,1,2] 1 2).2.1
    simpa [Fin.sum_univ_three,Fin.sum_univ_four,add_assoc] using h
  · have h := (tests high ![0,1,0] ![2,2,0,1] 1 2).2.1
    simpa [Fin.sum_univ_three,Fin.sum_univ_four,add_assoc] using h
  · have h := (tests high ![0,1,1] ![0,1,0,2] 0 2).1
    simpa [Fin.sum_univ_three,Fin.sum_univ_four,add_assoc] using h

lemma triple_cuts_G5 {k : ℕ} (X : Fin 5 → ℕ)
    (init : ∀ i, k < X i) (mono : Monotone X)
    (v : ℕ → ℕ) (score : (∀ x, k < x →
      2 ≤ v x ∧ (6*k ≤ 4*x → 3 ≤ v x) ∧ (7*k ≤ 4*x → 4 ≤ v x) ∧
      (10*k ≤ 4*x → 5 ≤ v x) ∧ (11*k ≤ 4*x → 6 ≤ v x) ∧ (13*k ≤ 4*x → 7 ≤ v x) ∧
      (14*k ≤ 4*x → 8 ≤ v x) ∧ (17*k ≤ 4*x → 9 ≤ v x) ∧ (18*k ≤ 4*x → 10 ≤ v x) ∧
      (20*k ≤ 4*x → 12 ≤ v x))) (bad : (∑ i, v (X i)) < 12) :
    (4*X 4 < 7*k) := by
  rw [Fin.sum_univ_five] at bad
  have := mono (by decide : (0 : Fin 5) ≤ 1)
  have := mono (by decide : (1 : Fin 5) ≤ 2)
  have := mono (by decide : (2 : Fin 5) ≤ 3)
  have := mono (by decide : (3 : Fin 5) ≤ 4)
  have cell (i) := score _ (init i)
  · by_contra! h
    have := (cell 0).1
    have := (cell 1).1
    have := (cell 2).1
    have := (cell 3).1
    have := (cell 4).2.2.1 (by omega)
    omega

set_option maxHeartbeats 800000 in
lemma triple_case_G5 (p : Fin 3 → ℕ) {k : ℕ} (X : Fin 5 → ℕ) (R W t w : ℕ)
    (ord : Monotone p) (lo : k < p 0) (sum : ∑ i, p i = 7*k)
    (bottom : k < t) (top : t ≤ w) (light : W < 6*k) (parts : W = t+w)
    (init : ∀ i, k < X i) (mono : Monotone X) (pair : ∀ i j, i ≠ j → X i + X j < 6*k)
    (mass : R = ∑ i, X i) (near : 7*k ≤ R+p 0 ∧ R ≤ 7*k)
    (law : ∀ U : Finset (Fin 3),
      ((∑ j ∈ U, p j) ≤ t ∨ 7*k+t ≤ W+(∑ j ∈ U, p j)) ∧
      ((∑ j ∈ U, p j) ≤ w ∨ 7*k+w ≤ W+(∑ j ∈ U, p j)))
    (avoid : ∀ (T : Finset (Fin 5)) (U : Finset (Fin 3)), (∑ j ∈ U, p j) ≤ (∑ i ∈ T, X i) ∨
      (∑ i ∈ T, X i)+7*k ≤ (∑ j ∈ U, p j)+R)
    (cross : ∀ T : Finset (Fin 5), R < 5*k+p 0 ∨
      (∑ i ∈ T, X i) ≤ t ∨ R+t ≤ W+(∑ i ∈ T, X i))
    (tests : 6*k ≤ R → (∀ (f : Fin 3 → Fin 3) (l : Fin 5 → Fin 3) (c d : Fin 3),
      let Z (z : Fin 3) := (∑ j, if f j = z then p j else 0) +
        (∑ j, if l j = z then X j else 0) + (if c = z then t else 0) + (if d = z then w else 0)
      ((2*min (Z 0) (min (Z 1) (Z 2))+R+W < 2*max (Z 0) (max (Z 1) (Z 2))+11*k) ∧
        (min (Z 0) (min (Z 1) (Z 2)) < 6*k ∨ max R (W+k) < max (Z 0) (max (Z 1) (Z 2))) ∧
        ((Z 0) ≤ W ∨ W+k < (Z 0) ∨ (Z 1) < R ∧ R < (Z 2) ∨ (Z 2) < R ∧ R < (Z 1)) ∧
        ((Z 0) ≤ W ∨ W+(p 0) < (Z 0)+k ∨ (Z 0)+(Z 1) < R+W ∨ (Z 0)+(Z 2) < R+W ∨
          R+2*k < (Z 1)+(p 0) ∨ R+2*k < (Z 2)+(p 0)) ∧
        ((Z 0) ≤ W ∨ W+(p 0) < (Z 0)+k ∨ (Z 0)+2*(Z 1) < 2*R+W ∨ (Z 0)+2*(Z 2) < 2*R+W ∨
          R+4*k < (Z 1)+2*(p 0) ∨ R+4*k < (Z 2)+2*(p 0)))))
    (hk : 0 < k) (lim : p 0 ≤ 2*k) (co1 : p 1 ≤ p 0+k) (co2 : p 1+k < p 2)
    (base : 3*k ≤ 2*p 0) (hi : 7*k ≤ 4*p 1) (high : 6*k ≤ R)
    (v : ℕ → ℕ) (score : (∀ x, k < x →
      2 ≤ v x ∧ (6*k ≤ 4*x → 3 ≤ v x) ∧ (7*k ≤ 4*x → 4 ≤ v x) ∧
      (10*k ≤ 4*x → 5 ≤ v x) ∧ (11*k ≤ 4*x → 6 ≤ v x) ∧ (13*k ≤ 4*x → 7 ≤ v x) ∧
      (14*k ≤ 4*x → 8 ≤ v x) ∧ (17*k ≤ 4*x → 9 ≤ v x) ∧ (18*k ≤ 4*x → 10 ≤ v x) ∧
      (20*k ≤ 4*x → 12 ≤ v x))) (bad : (∑ i, v (X i)) < 12) : False := by
  have cut0_0_0_0_2 := triple_cuts_G5 X init mono v score bad
  rw [Fin.sum_univ_three] at sum
  rw [Fin.sum_univ_five] at mass
  refine triple_arithmetic_G5 p X k t w R W hk
    ⟨ord (by decide : (0 : Fin 3) ≤ 1),ord (by decide : (1 : Fin 3) ≤ 2)⟩ lo sum
    bottom top light parts (init 0) ⟨mono (by decide : (0 : Fin 5) ≤ 1),
      mono (by decide : (1 : Fin 5) ≤ 2),
      mono (by decide : (2 : Fin 5) ≤ 3),
      mono (by decide : (3 : Fin 5) ≤ 4)⟩
    (pair 3 4 (by decide)) mass ⟨high,near.2⟩ lim co1 co2 base hi
    cut0_0_0_0_2
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_
  · simpa only [sum_pair (by decide : (1 : Fin 5) ≠ 2)] using cross {1,2}
  · simpa only [sum_singleton] using avoid {3} {0}
  · simpa only [sum_singleton] using avoid {4} {1}
  · simpa only [sum_singleton] using (law {0}).1
  · simpa only [sum_singleton] using (law {1}).1
  · simpa only [sum_singleton] using (law {2}).1
  · simpa only [sum_singleton] using (law {2}).2
  · have h := (tests high ![0,1,0] ![2,1,1,0,2] 1 2).2.1
    simpa [Fin.sum_univ_three,Fin.sum_univ_five,add_assoc] using h
  · have h := (tests high ![0,1,1] ![2,1,0,2,2] 2 0).1
    simpa [Fin.sum_univ_three,Fin.sum_univ_five,add_assoc] using h
  · have h := (tests high ![0,1,1] ![1,2,2,0,0] 0 2).1
    simpa [Fin.sum_univ_three,Fin.sum_univ_five,add_assoc] using h
  · have h := (tests high ![0,1,0] ![2,1,1,0,2] 1 2).1
    simpa [Fin.sum_univ_three,Fin.sum_univ_five,add_assoc] using h

/-- If the first two marks reach 3k/2 and 7k/4, the light
rows cover the budget of this table. In particular a pair
must have its larger member at least 7k/2. -/
lemma quarter_light {n k R : ℕ} (p : Fin 3 → ℕ) (X : Fin n → ℕ) (_hk : 0 < k)
    (tot : ∑ i, p i = 7*k) (large : 3*k ≤ p 2) (lim : p 0 ≤ 2*k) (co1 : p 1 ≤ p 0+k)
    (base : 3*k ≤ 2*p 0) (hi : 7*k ≤ 4*p 1)
    (init : ∀ i, k < X i) (mono : Monotone X) (mass : R = ∑ i, X i) (near : 7*k ≤ R+p 0)
    (avoid : ∀ (T : Finset (Fin n)) (U : Finset (Fin 3)), (∑ j ∈ U, p j) ≤ (∑ i ∈ T, X i) ∨
      (∑ i ∈ T, X i)+7*k ≤ (∑ j ∈ U, p j)+R)
    (v : ℕ → ℕ) (score : (∀ x, k < x →
      2 ≤ v x ∧ (6*k ≤ 4*x → 3 ≤ v x) ∧ (7*k ≤ 4*x → 4 ≤ v x) ∧
      (10*k ≤ 4*x → 5 ≤ v x) ∧ (11*k ≤ 4*x → 6 ≤ v x) ∧ (13*k ≤ 4*x → 7 ≤ v x) ∧
      (14*k ≤ 4*x → 8 ≤ v x) ∧ (17*k ≤ 4*x → 9 ≤ v x) ∧ (18*k ≤ 4*x → 10 ≤ v x) ∧
      (20*k ≤ 4*x → 12 ≤ v x))) (bad : (∑ i, v (X i)) < 12) : 6*k ≤ R := by
  by_contra! h
  have reached (i : Fin n) : p 1 ≤ X i := by
    have := init i
    have test (j) := avoid {i} {j}
    simp only [sum_singleton] at test
    have := test 0
    have := test 1
    omega
  have earns (i : Fin n) : 4 ≤ v (X i) :=
    (score _ (init i)).2.2.1 (by have := reached i; omega)
  have size := sum_le_sum (s:=univ) (fun i _ => earns i)
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at size
  have bound : n ≤ 2 := by omega
  interval_cases n
  · simp at mass
    omega
  · rw [Fin.sum_univ_one] at mass bad
    have := (score _ (init 0)).2.2.2.2.2.2.2.2.2 (by omega)
    omega
  · rw [Fin.sum_univ_two] at mass bad
    rw [Fin.sum_univ_three] at tot
    have a := avoid {0} {2}
    have b := avoid {1} {2}
    rw [sum_singleton,sum_singleton] at a b
    have := mono (by decide : (0 : Fin 2) ≤ 1)
    have := earns 0
    have := (score _ (init 1)).2.2.2.2.2.2.1 (by omega)
    omega

/-- This covers an additional region with a large second gap. -/
lemma quarter_exclusion {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ} (hk : 0 < k)
    (p : Fin 3 → ℕ) (Y : Finset ι) (y : ι → ℕ)
    (mon : Monotone p) (lo : k < p 0) (lim : p 0 ≤ 2*k) (tot : ∑ i, p i = 7*k)
    (hy : ∀ i ∈ Y, k < y i) (yn : 2 ≤ Y.card) (low : (∑ i ∈ Y, y i) < 6*k)
    (law : ∀ T ⊆ Y, ∀ U : Finset (Fin 3), (∑ i ∈ T, y i) < ∑ j ∈ U, p j →
        7*k + (∑ i ∈ T, y i) ≤ (∑ i ∈ Y, y i) + ∑ j ∈ U, p j)
    (demand : ∀ (v : ℕ → ℕ) (d : ℕ), (∀ a : ι → ℕ, (∑ i, a i) < 6*k → (∑ i, v (a i)) ≤ d) →
        d < (∑ j, v (p j)) →
        ∃ (S : Finset ι) (x : ι → ℕ) (g : ℕ),
          (∀ i ∈ S, k < x i) ∧ (∑ i ∈ S, x i) + g = 7*k ∧ g ≤ p 0 ∧
          (∀ i ∈ S, ∀ j ∈ S, i ≠ j → x i + x j < 6*k) ∧
          (∀ T ⊆ S, ∀ U : Finset (Fin 3), (∑ i ∈ T, x i) < ∑ j ∈ U, p j →
            (∑ i ∈ T, x i) + g ≤ ∑ j ∈ U, p j) ∧
          (p 0 + g ≤ 2*k → ∀ T ⊆ S, ∀ U ⊆ Y, (∑ i ∈ U, y i) < (∑ j ∈ T, x j) →
            (∑ j ∈ S, x j) + (∑ i ∈ U, y i) ≤ (∑ t ∈ Y, y t) + ∑ j ∈ T, x j) ∧
          (6*k ≤ ∑ j ∈ S, x j → ∀ (f : Fin 3 → Fin 3) (l m : ι → Fin 3),
            let R (z : Fin 3) := (∑ j, if f j = z then p j else 0) +
              (∑ j ∈ S, if l j = z then x j else 0) + ∑ j ∈ Y, if m j = z then y j else 0
            ((7*k)^2+(∑ j ∈ S, x j)^2+(∑ j ∈ Y, y j)^2 < (∑ z, (R z)^2)+2*(p 0-k)*(6*k-(∑ j ∈ Y, y j)) ∧
              ∀ t f, (p 0-k) ≤ f → f ≤ k → 0 < t → t ≤ f → R 0 = (∑ j ∈ Y, y j)+t →
                (7*k)^2+(∑ j ∈ S, x j)^2+t^2 < (R 1)^2+(R 2)^2+2*(6*k+f)*t)) ∧
          (∑ i ∈ S, v (x i)) < d)
    (co1 : p 1 ≤ p 0+k) (co2 : p 1+k < p 2)
    (base : 3*k ≤ 2*p 0) (hi : 7*k ≤ 4*p 1) : False := by
  obtain ⟨v,col,score⟩ := prices_G (ι:=ι) k hk
  have paid : 12 < ∑ j, v (p j) := by
    rw [Fin.sum_univ_three]
    have := (score (p 0) lo).2.1 (by omega)
    have := (score (p 1) (by omega)).2.2.1 hi
    have := (score (p 2) (by omega)).2.2.2.2.1 (by omega)
    omega
  obtain ⟨n,X,R,W,t,w,bt,tp,l,pt,ini,m,pa,amt,near,ytest,against,comp,tests,bad⟩ :=
    get_with_cap p Y y mon lo lim tot hy yn low law demand v 12 col paid
  have large : 3*k ≤ p 2 := by
    have := mon (by decide : (0 : Fin 3) ≤ 1)
    have s := tot
    rw [Fin.sum_univ_three] at s
    omega
  have high := quarter_light p X hk tot large lim co1 base hi ini m amt near.1 against v score bad
  have extra : n ≤ 5 := by
    have le := sum_le_sum (s:=univ) (fun i _ => (score _ (ini i)).1)
    rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at le
    omega
  have lower : 3 ≤ n := by
    by_contra! h
    interval_cases n
    · simp at amt
      omega
    · rw [Fin.sum_univ_one] at amt bad
      have := (score _ (ini 0)).2.2.2.2.2.2.2.2.2 (by omega)
      omega
    · have := pa 0 1 (by decide)
      rw [Fin.sum_univ_two] at amt
      omega
  interval_cases n
  · exact triple_case_G3 p X R W t w mon lo tot bt tp l pt ini m pa amt near
      ytest against comp tests hk lim co1 co2 base hi high v score bad
  · exact triple_case_G4 p X R W t w mon lo tot bt tp l pt ini m pa amt near
      ytest against comp tests hk lim co1 co2 base hi high v score bad
  · exact triple_case_G5 p X R W t w mon lo tot bt tp l pt ini m pa amt near
      ytest against comp tests hk lim co1 co2 base hi high v score bad

/-- A nonempty core lighter than 5k cannot have two retained
jobs when the largest mark is at least 8k/3. The lower bound
on the surviving job comes from the smallest mark. -/
lemma upper_singleton {ι : Type} [DecidableEq ι] {k : ℕ} (p : Fin 3 → ℕ)
    (ord : Monotone p) (tot : ∑ j, p j = 7*k) (large : 8*k ≤ 3*p 2)
    (S : Finset ι) (x : ι → ℕ)
    (pos : ∀ i ∈ S, k < x i)
    (low : (∑ i ∈ S, x i) < 5*k)
    (good : 7*k ≤ p 0 + ∑ i ∈ S, x i)
    (avoid : ∀ i ∈ S, x i < p 2 → 7*k + x i ≤ (∑ j ∈ S, x j) + p 2)
    (small : 2*k < p 0) :
    ∃ j, S = {j} ∧ 7*k ≤ p 0 + x j ∧ 29*k ≤ 6*x j ∧ x j < 5*k := by
  have ab := ord (by decide : (0 : Fin 3) ≤ 1)
  rw [Fin.sum_univ_three] at tot
  have all (i) (hi : i ∈ S) : p 2 ≤ x i := by
    have := pos i hi
    have := avoid i hi
    omega
  have length : S.card ≤ 1 := by
    by_contra! h
    have le := sum_le_sum (s:=S) (fun i hi => all i hi)
    rw [sum_const,smul_eq_mul] at le
    have := (Nat.mul_le_mul_right (p 2) (show 2 ≤ S.card by omega)).trans le
    omega
  rcases S.eq_empty_or_nonempty with z|⟨j,hj⟩
  · rw [z,sum_empty] at good
    omega
  · have eq := eq_of_subset_of_card_le (singleton_subset_iff.mpr hj)
      (show S.card ≤ ({j} : Finset ι).card by rw [card_singleton]; exact length)
    rw [← eq,sum_singleton] at good low
    exact ⟨j,eq.symm,good,by omega,low⟩

end PeakRows

namespace OMA.R_mo_249345_c2_R1_H3_R1

/-- A gap above the first mark. -/
def H1 : Prop :=
  ∀ (m k : ℕ) (b : Fin (m+1)) (A : Fin (m+1) → Fin (m+1) → ℕ),
    let R i := ∑ j, A i j
    let C j := ∑ i, A i j
    let S i := univ.filter fun j => 0 < A i j
    0 < k → (∀ j, C j < 6*k) → (∀ i, R i ≤ 7*k) → R b = 7*k →
    (∀ i j l, j ≠ l → 0 < A i j → 0 < A i l → 6*k ≤ C l + A i j) →
    (∀ u, b ≠ u → ∀ g : Fin m → Fin (m+1) → Fin m,
      ∃ y, 6*k ≤ ∑ i, ∑ j, if g i j = y then A (u.succAbove i) j else 0) →
    (∀ i, b ≠ i → ∀ j l, j ≠ l →
      A i j + A i l + (6*k - C j) + (6*k - C l) ≤ 6*k) →
    (∀ i u j, 0 < A i j → R i ≤ R u + A i j) →
    (∀ i u, i ≠ u → ∀ j l, A u l < A i j → R i + A u l ≤ R u + A i j) →
    (∀ j, 0 < A b j → k < A b j) → (∃ i, b ≠ i ∧ 3 ≤ (S i).card) →
    (S b).card = 3 →
    ∀ a : Fin 3 ↪ Fin (m+1),
    let p (i) := A b (a i)
    univ.map a = S b → Monotone p → k < p 0 → (∑ i, p i) = 7*k →
    p 0+k < p 1 → 3*p 0 < 5*k →
    ∃ f : Fin (m+1) → Fin (m+1) → Fin (m+1),
      (∑ y, (∑ i, ∑ j, if f i j = y then A i j else 0)^2) < ∑ i, (R i)^2

/-- A gap above the second mark with a small first or second mark. -/
def H2 : Prop :=
  ∀ (m k : ℕ) (b : Fin (m+1)) (A : Fin (m+1) → Fin (m+1) → ℕ),
    let R i := ∑ j, A i j
    let C j := ∑ i, A i j
    let S i := univ.filter fun j => 0 < A i j
    0 < k → (∀ j, C j < 6*k) → (∀ i, R i ≤ 7*k) → R b = 7*k →
    (∀ i j l, j ≠ l → 0 < A i j → 0 < A i l → 6*k ≤ C l + A i j) →
    (∀ u, b ≠ u → ∀ g : Fin m → Fin (m+1) → Fin m,
      ∃ y, 6*k ≤ ∑ i, ∑ j, if g i j = y then A (u.succAbove i) j else 0) →
    (∀ i, b ≠ i → ∀ j l, j ≠ l →
      A i j + A i l + (6*k - C j) + (6*k - C l) ≤ 6*k) →
    (∀ i u j, 0 < A i j → R i ≤ R u + A i j) →
    (∀ i u, i ≠ u → ∀ j l, A u l < A i j → R i + A u l ≤ R u + A i j) →
    (∀ j, 0 < A b j → k < A b j) → (∃ i, b ≠ i ∧ 3 ≤ (S i).card) →
    (S b).card = 3 →
    ∀ a : Fin 3 ↪ Fin (m+1),
    let p (i) := A b (a i)
    univ.map a = S b → Monotone p → k < p 0 → (∑ i, p i) = 7*k →
    p 1 ≤ p 0+k → p 1+k < p 2 →
    (2*p 0 < 3*k ∨ 4*p 1 < 7*k) → 4*p 0 < 7*k → 13*k < 4*p 2 →
    ∃ f : Fin (m+1) → Fin (m+1) → Fin (m+1),
      (∑ y, (∑ i, ∑ j, if f i j = y then A i j else 0)^2) < ∑ i, (R i)^2

/-- The three marks exceed 2k but the largest is less than 8k/3. -/
def H3 : Prop :=
  ∀ (m k : ℕ) (b : Fin (m+1)) (A : Fin (m+1) → Fin (m+1) → ℕ),
    let R i := ∑ j, A i j
    let C j := ∑ i, A i j
    let S i := univ.filter fun j => 0 < A i j
    0 < k → (∀ j, C j < 6*k) → (∀ i, R i ≤ 7*k) → R b = 7*k →
    (∀ i j l, j ≠ l → 0 < A i j → 0 < A i l → 6*k ≤ C l + A i j) →
    (∀ u, b ≠ u → ∀ g : Fin m → Fin (m+1) → Fin m,
      ∃ y, 6*k ≤ ∑ i, ∑ j, if g i j = y then A (u.succAbove i) j else 0) →
    (∀ i, b ≠ i → ∀ j l, j ≠ l →
      A i j + A i l + (6*k - C j) + (6*k - C l) ≤ 6*k) →
    (∀ i u j, 0 < A i j → R i ≤ R u + A i j) →
    (∀ i u, i ≠ u → ∀ j l, A u l < A i j → R i + A u l ≤ R u + A i j) →
    (∀ j, 0 < A b j → k < A b j) → (∃ i, b ≠ i ∧ 3 ≤ (S i).card) →
    (S b).card = 3 →
    ∀ a : Fin 3 ↪ Fin (m+1),
    let p (i) := A b (a i)
    univ.map a = S b → Monotone p → k < p 0 → (∑ i, p i) = 7*k →
    2*k < p 0 → 3*p 2 < 8*k →
    ∃ f : Fin (m+1) → Fin (m+1) → Fin (m+1),
      (∑ y, (∑ i, ∑ j, if f i j = y then A i j else 0)^2) < ∑ i, (R i)^2

/-- The three marks exceed 2k and there must be a nearly full singleton core. -/
def H4 : Prop :=
  ∀ (m k : ℕ) (b : Fin (m+1)) (A : Fin (m+1) → Fin (m+1) → ℕ),
    let R i := ∑ j, A i j
    let C j := ∑ i, A i j
    let S i := univ.filter fun j => 0 < A i j
    0 < k → (∀ j, C j < 6*k) → (∀ i, R i ≤ 7*k) → R b = 7*k →
    (∀ i j l, j ≠ l → 0 < A i j → 0 < A i l → 6*k ≤ C l + A i j) →
    (∀ u, b ≠ u → ∀ g : Fin m → Fin (m+1) → Fin m,
      ∃ y, 6*k ≤ ∑ i, ∑ j, if g i j = y then A (u.succAbove i) j else 0) →
    (∀ i, b ≠ i → ∀ j l, j ≠ l →
      A i j + A i l + (6*k - C j) + (6*k - C l) ≤ 6*k) →
    (∀ i u j, 0 < A i j → R i ≤ R u + A i j) →
    (∀ i u, i ≠ u → ∀ j l, A u l < A i j → R i + A u l ≤ R u + A i j) →
    (∀ j, 0 < A b j → k < A b j) → (∃ i, b ≠ i ∧ 3 ≤ (S i).card) →
    (S b).card = 3 →
    ∀ a : Fin 3 ↪ Fin (m+1),
    let p (i) := A b (a i)
    univ.map a = S b → Monotone p → k < p 0 → (∑ i, p i) = 7*k →
    2*k < p 0 → 8*k ≤ 3*p 2 →
    (∃ i j, b ≠ i ∧ (univ.filter fun l => k < A i l) = {j} ∧
      7*k ≤ p 0 + A i j ∧ 29*k ≤ 6*A i j ∧ A i j < 5*k) →
    ∃ f : Fin (m+1) → Fin (m+1) → Fin (m+1),
      (∑ y, (∑ i, ∑ j, if f i j = y then A i j else 0)^2) < ∑ i, (R i)^2

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_249345_c2_R1.H3 := by
  intro gap₁ gap₂ central lone m k b A R C S hk hc hm hb merge del pr move swap hp multi num
  by_contra! ho
  obtain ⟨a,ma,order⟩ := PeakRows.slots (S b) (A b) num
  let p (i) := A b (a i)
  change Monotone p at order
  have inside (i) : a i ∈ S b := ma ▸ mem_map_of_mem a (mem_univ i)
  have least (j) (pos : 0 < A b j) : p 0 ≤ A b j := by
    have mem : j ∈ S b := mem_filter.mpr ⟨mem_univ _,pos⟩
    rw [← ma] at mem
    obtain ⟨i,_,rfl⟩ := mem_map.mp mem
    exact order (Fin.zero_le i)
  have total : (∑ i, p i) = 7*k := by
    have full : (∑ j ∈ S b, A b j) = 7*k := by
      rw [← hb]
      exact sum_subset (subset_univ _) fun j _ hj =>
        Nat.eq_zero_of_not_pos fun h => hj (mem_filter.mpr ⟨mem_univ _,h⟩)
    rw [← ma,sum_map] at full
    exact full
  have low : k < p 0 := hp _ (mem_filter.mp (inside 0)).2
  have ab := order (by decide : (0 : Fin 3) ≤ 1)
  have bc := order (by decide : (1 : Fin 3) ≤ 2)
  have sum := total
  rw [Fin.sum_univ_three] at sum
  have pair : ∀ i, b ≠ i → ∀ j l, j ≠ l → A i j + A i l < 6*k := by
    intro i ne j l jl
    have := pr i ne j l jl
    have := hc j
    have := hc l
    omega
  obtain ⟨w,hw⟩ : ∃ w, R w < 6*k := by
    by_contra! high
    have lower := sum_le_sum (s:=univ) (fun i _ => high i)
    have upper := sum_lt_sum (s:=univ) (fun j _ => (hc j).le) ⟨b,mem_univ _,hc b⟩
    unfold R at lower
    unfold C at upper
    rw [sum_comm] at upper
    exact (not_lt.mpr lower) upper
  let T (i) := univ.filter (fun j => k < A i j)
  have law (i) (hi : b ≠ i) (Z) (sub : Z ⊆ T i) (u : Fin 3)
      (lt : (∑ j ∈ Z, A i j) < p u) :
      7*k + (∑ j ∈ Z, A i j) ≤ (∑ j ∈ T i, A i j) + p u := by
    obtain ⟨l,bl,il⟩ := PeakRows.third_index (P:=S b) num.ge b i
    have h := PeakRows.core_gap A ho hi bl il hb hw {a u} Z sub
      (by rw [sum_singleton]; exact lt)
    change R b + _ ≤ (∑ j ∈ T i, A i j) + _ at h
    rw [hb,sum_singleton] at h
    exact h
  have floor (i) (hi : b ≠ i) : 7*k ≤ p 0 + ∑ j ∈ T i, A i j := by
    have h := law i hi ∅ (empty_subset _) 0 (by rw [sum_empty]; omega)
    rw [sum_empty] at h
    omega
  rcases le_or_gt (p 0) (2*k) with cut|big
  · obtain ⟨Y,y,_,_,_,_,hy,yn,lt,avoid,demand⟩ :=
      PeakRows.profile_cap A b hk hc hm hb hp num a ma order low cut least floor move pair ho
    have gap := PeakRows.balanced_exclusion hk p Y y order low cut total hy yn lt avoid demand
    rcases lt_or_ge (p 0+k) (p 1) with first|co1
    · obtain ⟨f,better⟩ := gap₁ m k b A hk hc hm hb merge del pr move swap hp multi num
        a ma order low total first (show 3*p 0 < 5*k by omega)
      exact (ho f).not_gt better
    · have co2 : p 1+k < p 2 := by omega
      by_cases good : 3*k ≤ 2*p 0 ∧ 7*k ≤ 4*p 1
      · exact PeakRows.quarter_exclusion hk p Y y order low cut total hy yn lt avoid demand
          co1 co2 good.1 good.2
      · obtain ⟨f,better⟩ := gap₂ m k b A hk hc hm hb merge del pr move swap hp multi num
          a ma order low total co1 co2
          (show 2*p 0 < 3*k ∨ 4*p 1 < 7*k by omega)
          (show 4*p 0 < 7*k by omega) (show 13*k < 4*p 2 by omega)
        exact (ho f).not_gt better
  · rcases lt_or_ge (3*p 2) (8*k) with small|large
    · obtain ⟨f,better⟩ := central m k b A hk hc hm hb merge del pr move swap hp multi num
        a ma order low total big small
      exact (ho f).not_gt better
    by_cases boost : ∀ i, b ≠ i → 7*k ≤ 2*k + ∑ j ∈ T i, A i j
    · obtain ⟨Y,y,_,_,_,_,hy,yn,lt,avoid,demand⟩ :=
        PeakRows.profile_cap A b hk hc hm hb hp num a ma order (by omega : k < 2*k)
          le_rfl (fun j hj => big.le.trans (least j hj)) boost move pair ho
      exact PeakRows.upper_exclusion hk p Y y order low big total hy yn lt avoid demand large
    push Not at boost
    obtain ⟨i,hi,small⟩ := boost
    have miss (j) (hj : j ∈ T i) (lt : A i j < p 2) :
        7*k + A i j ≤ (∑ l ∈ T i, A i l) + p 2 := by
      simpa only [sum_singleton] using
        law i hi {j} (singleton_subset_iff.mpr hj) 2 (by rw [sum_singleton]; exact lt)
    obtain ⟨j,single,fl,lb,ub⟩ := PeakRows.upper_singleton p order total large (T i) (A i)
      (fun j hj => (mem_filter.mp hj).2) (by omega) (floor i hi) miss big
    obtain ⟨f,better⟩ := lone m k b A hk hc hm hb merge del pr move swap hp multi num
      a ma order low total big large ⟨i,j,hi,single,fl,lb,ub⟩
    exact (ho f).not_gt better

end OMA.R_mo_249345_c2_R1_H3_R1
