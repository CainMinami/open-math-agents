import OMAStatements.S_uniform_rwise_t_intersection_extremal

-- Reduction uniform-rwise-t-intersection-extremal.R2 of Uniform extremal conjecture for $r$-wise $t$-intersecting families
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
This reduction uses Frankl's circle argument for t = 1, a direct
two-block argument for k < t+r, and a covering bound from the intersection
of two members for the sparse range.

For the rest, a trace is the set of hits on the first p points. Consider
a new record at p+1. A tuple is critical if its first p points give no
certificate. The total number of holes must then be p+1-t, and the next
point is compulsory in every row of that tuple. The pivot set P consists of
the rows that occur in such tuples. If x hits are still needed in the q+1
remaining positions, a pivot has weight choose(q,x-1) and gains choose(q,x)
when all its critical tuples are broken.

Maximize the score and then minimize the number of traces. Every feasible
improvement of a trace is present. Every exchange that removes a nonempty
group of pivots to free others strictly loses weight. Finite summation by
parts turns this into a dichotomy. Either all pivot ranks agree or some
opposing ranks in one tuple need more than q+1 hits between them. In the
latter case we also prove the high density inequality. Only the two local
weight comparisons H1 and H2 are left open. In either test the competing
shorter family U can use new traces.

The exchange argument is inspired by Yulai Ma, arXiv:2612.29659, section 3.
The normalization from singleton_shift_eq through PrefixWitness.witness
is adapted from @grosslynne397-ai, uniform-rwise-t-intersection-extremal.R1
in this repository, lines 23-300. The statement is by @cenyejinxi.
-/

namespace OMA.R_uniform_rwise_t_intersection_extremal_R2

open Finset OMA.S_uniform_rwise_t_intersection_extremal

lemma singleton_shift_eq {n : ℕ} {i j : Fin n} {A : Finset (Fin n)} (hij : i < j)
    (hi : i ∉ A) (hj : j ∈ A) :
    UV.compress {i} {j} A = insert i (A.erase j) := by
  have hd : Disjoint ({i} : Finset (Fin n)) A := disjoint_singleton_left.mpr hi
  have hs : ({j} : Finset (Fin n)) ≤ A := singleton_subset_iff.mpr hj
  rw [UV.compress_of_disjoint_of_le hd hs, sup_eq_union, union_singleton,
    sdiff_singleton_eq_erase, erase_insert_of_ne hij.ne]

/-- For a tuple with at least one new member, lift every new member to its preimage.
For a retained member lift to its compression, which also belongs to the original family.
Then swapping the two coordinates embeds the old intersection into the new one. -/
lemma shift_preserves_rwise {n r t : ℕ} {F : Finset (Finset (Fin n))}
    (hh : IsRWiseTIntersecting n r t F) {i j : Fin n} (hij : i < j) :
    IsRWiseTIntersecting n r t (UV.compression {i} {j} F) := by
  classical
  intro G hG
  by_cases hold : ∀ z, G z ∈ F
  · exact hh G hold
  obtain ⟨a, ha⟩ := not_forall.mp hold
  have lift : ∀ z, ∃ X ∈ F, (G z ∉ F → i ∉ X) ∧ (j ∈ X → i ∈ G z) ∧
      ∀ x ∈ X, x ≠ i → x ≠ j → x ∈ G z := by
    intro z
    rcases UV.mem_compression.mp (hG z) with ⟨ho, hc⟩ | ⟨hn, X, hx, he⟩
    · refine ⟨_, hc, fun hn => (hn ho).elim, ?_, ?_⟩
      · intro hj
        by_contra hi
        unfold UV.compress at hj
        split at hj
        · exact (mem_sdiff.mp hj).2 (mem_singleton_self _)
        · rename_i h
          exact h ⟨disjoint_singleton_left.mpr hi, singleton_subset_iff.mpr hj⟩
      · intro x hxi hne _
        unfold UV.compress at hxi
        split at hxi
        · rw [sup_eq_union] at hxi
          exact (mem_union.mp (mem_sdiff.mp hxi).1).resolve_right
            (fun h => hne (mem_singleton.mp h))
        · exact hxi
    · have hmove : Disjoint ({i} : Finset (Fin n)) X ∧ ({j} : Finset (Fin n)) ≤ X := by
        by_contra nh
        rw [UV.compress, if_neg nh] at he
        exact hn (he ▸ hx)
      have hi := disjoint_singleton_left.mp hmove.1
      have hj := singleton_subset_iff.mp hmove.2
      rw [singleton_shift_eq hij hi hj] at he
      refine ⟨X, hx, fun _ => hi, ?_, ?_⟩
      · intro _
        rw [← he]
        exact mem_insert_self _ _
      · intro x hm _ hne
        rw [← he]
        exact mem_insert_of_mem (mem_erase.mpr ⟨hne, hm⟩)
  choose X hX hmiss hjump hkeep using lift
  refine (hh X hX).trans (card_le_card_of_injOn (Equiv.swap i j) ?_
    (Equiv.swap i j).injective.injOn)
  intro x hx
  have hall := (mem_filter.mp hx).2
  have hxi : x ≠ i := by
    rintro rfl
    exact hmiss a ha (hall a)
  refine mem_filter.mpr ⟨mem_univ _, fun z => ?_⟩
  by_cases hxj : x = j
  · subst x
    rw [Equiv.swap_apply_right]
    exact hjump z (hall z)
  · rw [Equiv.swap_apply_of_ne_of_ne hxi hxj]
    exact hkeep z _ (hall z) hxi hxj

/-- Minimize the sum of all labels in all members among families with the same
size, uniformity and intersection condition. Each nontrivial shift decreases it. -/
lemma compress_uniform {n k r t : ℕ} (F : Finset (Finset (Fin n)))
    (hu : F ⊆ powersetCard k (univ : Finset (Fin n))) (hh : IsRWiseTIntersecting n r t F) :
    ∃ C : Finset (Finset (Fin n)), C.card = F.card ∧
      C ⊆ powersetCard k (univ : Finset (Fin n)) ∧ IsRWiseTIntersecting n r t C ∧
      ∀ A ∈ C, ∀ i j : Fin n, i < j → i ∉ A → j ∈ A → insert i (A.erase j) ∈ C := by
  classical
  let w : Finset (Fin n) → ℕ := fun B => ∑ x ∈ B, x.val
  let D := (univ : Finset (Finset (Finset (Fin n)))).filter (fun C =>
    C.card = F.card ∧ C ⊆ powersetCard k univ ∧ IsRWiseTIntersecting n r t C)
  have hd : F ∈ D := mem_filter.mpr ⟨mem_univ _, rfl, hu, hh⟩
  obtain ⟨C, hC, hmin⟩ := D.exists_min_image (fun C => ∑ A ∈ C, w A) ⟨F, hd⟩
  obtain ⟨he, hk, ht⟩ := (mem_filter.mp hC).2
  refine ⟨C, he, hk, ht, ?_⟩
  intro A hA i j hij hi hj
  by_contra hbad
  have hD : UV.compression {i} {j} C ∈ D := by
    refine mem_filter.mpr ⟨mem_univ _, (UV.card_compression _ _ _).trans he, ?_,
      shift_preserves_rwise ht hij⟩
    intro B hb
    rcases UV.mem_compression.mp hb with ⟨hb', _⟩ | ⟨_, X, hx, rfl⟩
    · exact hk hb'
    · refine mem_powersetCard.mpr ⟨subset_univ _, ?_⟩
      rw [UV.card_compress (by simp : ({i} : Finset (Fin n)).card = ({j} : Finset (Fin n)).card)]
      exact (mem_powersetCard.mp (hk hx)).2
  refine (not_lt_of_ge (hmin _ hD)) ?_
  have hmoved : {B ∈ C | UV.compress {i} {j} B ∉ C}.Nonempty :=
    ⟨A, mem_filter.mpr ⟨hA, by rwa [singleton_shift_eq hij hi hj]⟩⟩
  change ∑ B ∈ UV.compression {i} {j} C, w B < ∑ B ∈ C, w B
  rw [UV.compression, sum_union UV.compress_disjoint, filter_image, sum_image UV.compress_injOn,
    ← sum_filter_add_sum_filter_not C (fun B => UV.compress {i} {j} B ∈ C) w,
    add_lt_add_iff_left]
  refine sum_lt_sum_of_nonempty hmoved fun B hB => ?_
  obtain ⟨hb, hnot⟩ := mem_filter.mp hB
  have hmove : Disjoint ({i} : Finset (Fin n)) B ∧ ({j} : Finset (Fin n)) ≤ B := by
    by_contra nh
    rw [UV.compress, if_neg nh] at hnot
    exact hnot hb
  have hbi := disjoint_singleton_left.mp hmove.1
  have hbj := singleton_subset_iff.mp hmove.2
  change (∑ x ∈ UV.compress {i} {j} B, x.val) < ∑ x ∈ B, x.val
  rw [singleton_shift_eq hij hbi hbj, sum_insert (fun h => hbi (mem_of_mem_erase h)),
    ← add_sum_erase B Fin.val hbj]
  rw [add_lt_add_iff_right]
  exact hij

namespace PrefixWitness

lemma weight_drop {n : ℕ} {A : Finset (Fin n)} {i j : Fin n}
    (hi : i ∉ A) (hj : j ∈ A) (hij : i.val + 1 = j.val) :
    (∑ x ∈ insert i (A.erase j), x.val) < ∑ x ∈ A, x.val := by
  rw [sum_insert (by simp [hi])]
  have h := sum_erase_add A (fun x : Fin n => x.val) hj
  omega

lemma downward {n : ℕ} (C : Finset (Fin n))
    (h : ∀ i j : Fin n, i.val + 1 = j.val → j ∈ C → i ∈ C)
    {i j : Fin n} (hij : i ≤ j) (hj : j ∈ C) : i ∈ C := by
  suffices aux : ∀ d : ℕ, ∀ y : Fin n, y.val = i.val + d → y ∈ C → i ∈ C by
    exact aux (j.val-i.val) j (by omega) hj
  intro d
  induction d with
  | zero =>
    intro y he hy
    have : y = i := Fin.ext (by omega)
    exact this ▸ hy
  | succ d ih =>
    intro y he hy
    let z : Fin n := ⟨i.val + d, by omega⟩
    exact ih z rfl (h z y (by dsimp [z]; omega) hy)

lemma transport_cost {n : ℕ} {A : Finset (Fin n)} {i j : Fin n}
    (hj : j ∈ A) (step : i.val + 1 = j.val) (m : ℕ) :
    (initialSegment n m \ A).card ≤
      (initialSegment n m \ insert i (A.erase j)).card +
        (if m = j.val then 1 else 0) := by
  let P := initialSegment n m
  let U := P \ A
  let V := P \ insert i (A.erase j)
  have keep : U.erase i ⊆ V := by
    intro x hx
    obtain ⟨hxi,hx⟩ := mem_erase.mp hx
    obtain ⟨hp,ha⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨hp, fun hh => ha
      (mem_of_mem_erase ((mem_insert.mp hh).resolve_left hxi))⟩
  change U.card ≤ V.card + _
  by_cases he : i ∈ U
  · have hU := card_erase_add_one he
    by_cases hm : m = j.val
    · rw [if_pos hm]
      exact hU ▸ Nat.add_le_add_right (card_le_card keep) 1
    · have hlt : i.val < m := (mem_filter.mp (mem_sdiff.mp he).1).2
      have hv : j ∈ V := by
        have hji : j ≠ i := by intro e; subst i; omega
        refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, by omega⟩, ?_⟩
        simp [hji]
      have hne : j ∉ U.erase i :=
        fun h => (mem_sdiff.mp (mem_of_mem_erase h)).2 hj
      have hlt' := card_lt_card (show U.erase i ⊂ V from
        ⟨keep, fun h => hne (h hv)⟩)
      omega
  · rw [erase_eq_of_notMem he] at keep
    exact (card_le_card keep).trans (Nat.le_add_right _ _)

lemma cost_extend {n : ℕ} (A : Finset (Fin n)) (j : Fin n) (hj : j ∈ A) :
    initialSegment n (j.val+1) \ A = initialSegment n j.val \ A := by
  ext x
  simp only [mem_sdiff,initialSegment,mem_filter,mem_univ,true_and]
  by_cases h : x ∈ A
  · simp [h]
  · have he : x.val ≠ j.val := fun e => h ((Fin.ext e).symm ▸ hj)
    simp only [h,not_false_eq_true,and_true]
    omega

lemma lower_tuple {n r t : ℕ} {G H : Fin r → Finset (Fin n)} {a : Fin r}
    {i j : Fin n} (step : i.val + 1 = j.val) (hj : ∀ b, j ∈ G b)
    (ha : H a = insert i ((G a).erase j)) (hne : ∀ b, b ≠ a → H b = G b)
    (m : ℕ) (hm : m ≤ n)
    (hc : t + ∑ b, (initialSegment n m \ H b).card ≤ m) :
    ∃ l ≤ n, t + ∑ b, (initialSegment n l \ G b).card ≤ l := by
  have cost :
      (∑ b, (initialSegment n m \ G b).card) ≤
      (∑ b, (initialSegment n m \ H b).card) + (if m = j.val then 1 else 0) := by
    rw [← sum_erase_add univ (fun b => (initialSegment n m \ G b).card) (mem_univ a),
      ← sum_erase_add univ (fun b => (initialSegment n m \ H b).card) (mem_univ a)]
    have heq : (∑ b ∈ univ.erase a, (initialSegment n m \ G b).card) =
        ∑ b ∈ univ.erase a, (initialSegment n m \ H b).card := by
      refine sum_congr rfl (fun b hb => ?_)
      rw [hne b (mem_erase.mp hb).1]
    rw [heq, ha, add_assoc]
    exact Nat.add_le_add_left (transport_cost (hj a) step m) _
  by_cases e : m = j.val
  · subst m
    refine ⟨j.val+1, j.isLt, ?_⟩
    have eq : (∑ b, (initialSegment n (j.val+1) \ G b).card) =
        ∑ b, (initialSegment n j.val \ G b).card :=
      sum_congr rfl fun b _ => congrArg Finset.card (cost_extend _ _ (hj b))
    rw [eq]
    simp only [if_true] at cost
    omega
  · rw [if_neg e] at cost
    exact ⟨m,hm,by omega⟩

/-- Lower one entry of a tuple just before a common coordinate. Any
certificate for the lowered tuple lifts, possibly one position later. -/
lemma witness {n r t : ℕ} {F : Finset (Finset (Fin n))}
    (inter : IsRWiseTIntersecting n r t F)
    (shift : ∀ A ∈ F, ∀ i j : Fin n, i < j → i ∉ A → j ∈ A → insert i (A.erase j) ∈ F)
    (G : Fin r → Finset (Fin n)) (hg : ∀ b, G b ∈ F) :
    ∃ l ≤ n, t + ∑ b, (initialSegment n l \ G b).card ≤ l := by
  classical
  suffices aux : ∀ w : ℕ, ∀ G : Fin r → Finset (Fin n), (∀ b, G b ∈ F) →
      (∑ b, ∑ x ∈ G b, x.val) = w →
      ∃ l ≤ n, t + ∑ b, (initialSegment n l \ G b).card ≤ l from aux _ G hg rfl
  intro w
  induction w using Nat.strong_induction_on with
  | h w ih =>
    intro A hA hw
    let C := univ.filter (fun x : Fin n => ∀ b, x ∈ A b)
    have ht : t ≤ C.card := inter A hA
    by_cases mono : ∀ i j : Fin n, i.val + 1 = j.val → j ∈ C → i ∈ C
    · have hsub : ∀ b, initialSegment n t ⊆ A b := by
        intro b x hx
        have hxt : x.val < t := (mem_filter.mp hx).2
        have hxC : x ∈ C := by
          by_contra hn
          have hs : C ⊆ Iio x := by
            intro y hy
            exact mem_Iio.mpr (lt_of_not_ge fun h => hn (downward C mono h hy))
          have := card_le_card hs
          rw [Fin.card_Iio] at this
          omega
        exact (mem_filter.mp hxC).2 b
      have hc : C.card ≤ n := by simpa using card_le_univ C
      refine ⟨t,ht.trans hc,?_⟩
      have hz : ∀ b, initialSegment n t \ A b = ∅ :=
        fun b => sdiff_eq_empty_iff_subset.mpr (hsub b)
      simp [hz]
    · push Not at mono
      obtain ⟨i,j,hij,hj,hi⟩ := mono
      have allj : ∀ b, j ∈ A b := (mem_filter.mp hj).2
      obtain ⟨a,hia⟩ : ∃ a, i ∉ A a :=
        not_forall.mp (fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩))
      let B := Function.update A a (insert i ((A a).erase j))
      have ha : B a = insert i ((A a).erase j) := Function.update_self ..
      have he : ∀ b, b ≠ a → B b = A b := fun b hb => Function.update_of_ne hb ..
      have hB (b) : B b ∈ F := by
        by_cases e : b = a
        · subst b
          rw [ha]
          exact shift _ (hA a) i j (by omega) hia (allj a)
        · rw [he b e]
          exact hA b
      have drop : (∑ b, ∑ x ∈ B b, x.val) < w := by
        rw [← hw]
        apply sum_lt_sum
        · intro b _
          by_cases e : b = a
          · subst b
            rw [ha]
            exact (weight_drop hia (allj a) hij).le
          · rw [he b e]
        · refine ⟨a,mem_univ _,?_⟩
          rw [ha]
          exact weight_drop hia (allj a) hij
      obtain ⟨m,hm,hc⟩ := ih _ drop B hB rfl
      exact lower_tuple hij allj ha he m hm hc

end PrefixWitness

/-- Number of lifted sets for a critical row plus the gain when it is freed. -/
lemma parts (q x : ℕ) (hx : 1 ≤ x) :
    q.choose (x - 1) + q.choose x = (q+1).choose x := by
  obtain _ | x := x
  · omega
  · exact (Nat.choose_succ_succ _ _).symm

/-- Finite summation by parts. Compare the two tails at each threshold. -/
lemma compare_tails {α : Type} (S T : Finset α) (u v : α → ℕ)
    (a b : α → ℕ) (q : ℕ) (f : ℕ → ℚ)
    (hf : f 0 = 0) (hm : ∀ i < q, f i ≤ f (i+1))
    (hu : ∀ x ∈ S, u x ≤ q) (hv : ∀ y ∈ T, v y ≤ q)
    (hc : ∀ i < q, (∑ x ∈ S with i < u x, a x) ≤ ∑ y ∈ T with i < v y, b y) :
    (∑ x ∈ S, f (u x) * (a x : ℚ)) ≤ ∑ y ∈ T, f (v y) * (b y : ℚ) := by
  have repr (A : Finset α) (w d : α → ℕ) (hw : ∀ x ∈ A, w x ≤ q) :
      (∑ x ∈ A, f (w x) * (d x : ℚ)) =
        ∑ i ∈ range q, (f (i+1) - f i) * ((∑ x ∈ A with i < w x, d x : ℕ) : ℚ) := by
    simp only [Nat.cast_sum, sum_filter, mul_sum, apply_ite Nat.cast, Nat.cast_zero, mul_ite, mul_zero]
    rw [sum_comm (s := range q)]
    refine sum_congr rfl fun x hx => ?_
    rw [← sum_filter]
    have he : (range q).filter (fun i => i < w x) = range (w x) := by
      ext i
      simp only [mem_filter, mem_range]
      exact and_iff_right_of_imp fun h => h.trans_le (hw x hx)
    rw [he, ← sum_mul, sum_range_sub, hf, sub_zero]
  rw [repr S u a hu, repr T v b hv]
  apply sum_le_sum
  intro i hi
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hc i (mem_range.mp hi))
    (sub_nonneg.mpr (hm i (mem_range.mp hi)))

lemma rank_id (q x : ℕ) (hx : 1 ≤ x) :
    x * q.choose x = (q+1-x) * q.choose (x-1) := by
  obtain _|i := x
  · omega
  · simpa [mul_comm] using Nat.choose_succ_right_eq q i

lemma rank_compare {α : Type} (A B : Finset α) (x : α → ℕ) (q : ℕ)
    (ha : ∀ u ∈ A, 1 ≤ x u ∧ x u ≤ q) (hb : ∀ u ∈ B, 1 ≤ x u)
    (hc : ∀ i < q, (∑ u ∈ A with i < x u, q.choose (x u)) ≤
      ∑ u ∈ B with i < q+1-x u, q.choose (x u-1)) :
    (∑ u ∈ A, q.choose (x u-1)) ≤ ∑ u ∈ B, q.choose (x u) := by
  let f : ℕ → ℚ := fun i => (i : ℚ) / ((q+1-i : ℕ) : ℚ)
  have fm : ∀ i < q, f i ≤ f (i+1) := by
    intro i hi
    exact div_le_div₀ (by positivity) (by exact_mod_cast Nat.le_succ i)
      (by exact_mod_cast (by omega : 0 < q+1-(i+1))) (by exact_mod_cast (by omega : q+1-(i+1) ≤ q+1-i))
  have hc' := compare_tails A B x (fun u => q+1-x u) (fun u => q.choose (x u))
    (fun u => q.choose (x u-1)) q f (by simp [f]) fm (fun u hu => (ha u hu).2)
    (by intro u hu; have := hb u hu; omega) hc
  have h1 (u) (hu : u ∈ A) : f (x u) * (q.choose (x u) : ℚ) = q.choose (x u-1) := by
    obtain ⟨h,h'⟩ := ha u hu
    unfold f
    rw [div_mul_eq_mul_div, div_eq_iff (by exact_mod_cast (by omega : q+1-x u ≠ 0)), mul_comm _ ((q+1-x u : ℕ) : ℚ)]
    exact_mod_cast rank_id q (x u) h
  have h2 (u) (hu : u ∈ B) : f (q+1-x u) * (q.choose (x u-1) : ℚ) = q.choose (x u) := by
    have h := hb u hu
    by_cases h' : x u ≤ q+1
    · unfold f
      rw [Nat.sub_sub_self h', div_mul_eq_mul_div, div_eq_iff (by exact_mod_cast (by omega : x u ≠ 0)),
        mul_comm _ (x u : ℚ)]
      exact_mod_cast (rank_id q (x u) h).symm
    · simp [f, Nat.sub_eq_zero_of_le (by omega : q+1 ≤ x u), Nat.choose_eq_zero_of_lt (by omega : q < x u)]
  rw [sum_congr rfl h1, sum_congr rfl h2] at hc'
  exact_mod_cast hc'

/-- A finite weighted version of the opposite-rank exchange in Ma, Lemma 3.3.
Only the two entries on opposite sides of the mean need to satisfy the price test. -/
lemma opposite_prices {α : Type} {r : ℕ} (P : Finset α) (E : (Fin r → α) → Prop)
    (a x : α → ℕ) (L q : ℕ)
    (hp : ∀ A, A ∈ P ↔ ∃ G, E G ∧ ∃ i, G i = A)
    (hx : ∀ A ∈ P, 1 ≤ x A)
    (hs : ∀ G, E G → ∑ i, a (G i) = L)
    (he : ∀ I ⊆ P, ∀ J ⊆ P, Disjoint I J → J.Nonempty →
        (∀ G, E G → (∃ i, G i ∈ I) → ∃ i, G i ∈ J) →
        (∑ A ∈ I, q.choose (x A)) < ∑ A ∈ J, q.choose (x A - 1)) :
    (∀ A ∈ P, r * a A = L) ∨
      ∃ G, E G ∧ ∃ i j, L < r * a (G i) ∧ r * a (G j) < L ∧ q+1 < x (G i) + x (G j) := by
  classical
  let U := P.filter fun A => L < r * a A
  let V := P.filter fun A => r * a A < L
  have mem (G) (h : E G) (i) := (hp (G i)).mpr ⟨G,h,i,rfl⟩
  have total (G) (h : E G) : (∑ i, r * a (G i)) = ∑ _i : Fin r, L := by
    rw [← mul_sum, hs G h, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  have up (G) (h : E G) (i) (hi : r * a (G i) < L) : ∃ j, G j ∈ U := by
    by_contra! hn
    have hl (j) : r * a (G j) ≤ L := le_of_not_gt
      fun z => hn j (mem_filter.mpr ⟨mem G h j,z⟩)
    exact (total G h).not_lt (sum_lt_sum (fun j _ => hl j) ⟨i,mem_univ _,hi⟩)
  have down (G) (h : E G) (i) (hi : L < r * a (G i)) : ∃ j, G j ∈ V := by
    by_contra! hn
    have hl (j) : L ≤ r * a (G j) := le_of_not_gt
      fun z => hn j (mem_filter.mpr ⟨mem G h j,z⟩)
    exact (total G h).symm.not_lt (sum_lt_sum (fun j _ => hl j) ⟨i,mem_univ _,hi⟩)
  by_cases hu : U.Nonempty
  case neg =>
    left
    intro A hA
    obtain ⟨G,h,i,rfl⟩ := (hp A).mp hA
    rcases lt_trichotomy (r * a (G i)) L with hl|hl|hl
    · obtain ⟨j,hj⟩ := up G h i hl
      exact (hu ⟨_,hj⟩).elim
    · exact hl
    · exact (hu ⟨_,mem_filter.mpr ⟨hA,hl⟩⟩).elim
  right
  by_contra hn
  have pair (G) (h : E G) (i j) (hi : G i ∈ U) (hj : G j ∈ V) :
      x (G i) + x (G j) ≤ q+1 :=
    le_of_not_gt fun z => hn ⟨G,h,i,j,(mem_filter.mp hi).2,(mem_filter.mp hj).2,z⟩
  have hd : Disjoint U V := disjoint_left.mpr fun _ hU hV =>
    (mem_filter.mp hU).2.not_ge (mem_filter.mp hV).2.le
  have hU : U ⊆ P := filter_subset _ _
  have hV : V ⊆ P := filter_subset _ _
  have lt := he V hV U hU hd.symm hu (by
    rintro G h ⟨i,hi⟩
    exact up G h i (mem_filter.mp hi).2)
  refine lt.not_ge (rank_compare U V x q ?_ (fun _ hz => hx _ (hV hz)) ?_)
  · intro A hA
    obtain ⟨G,h,i,rfl⟩ := (hp A).mp (hU hA)
    obtain ⟨j,hj⟩ := down G h i (mem_filter.mp hA).2
    have := pair G h i j hA hj
    have := hx _ (hV hj)
    exact ⟨hx _ (hU hA), by omega⟩
  · intro b _
    let I := U.filter (fun A => b < x A)
    let J := V.filter (fun A => b < q+1-x A)
    have hit : ∀ G, E G → (∃ i, G i ∈ I) → ∃ j, G j ∈ J := by
      rintro G h ⟨i,hi⟩
      obtain ⟨hi,hb⟩ := mem_filter.mp hi
      obtain ⟨j,hj⟩ := down G h i (mem_filter.mp hi).2
      have := pair G h i j hi hj
      exact ⟨j,mem_filter.mpr ⟨hj,by omega⟩⟩
    by_cases hi : I.Nonempty
    · obtain ⟨A,hA⟩ := hi
      obtain ⟨G,hg,i,rfl⟩ := (hp A).mp (hU (mem_filter.mp hA).1)
      obtain ⟨j,hj⟩ := hit G hg ⟨i,hA⟩
      exact (he I ((filter_subset _ _).trans hU) J ((filter_subset _ _).trans hV)
        (hd.mono (filter_subset _ _) (filter_subset _ _)) ⟨_,hj⟩ hit).le
    · change (∑ A ∈ I, q.choose (x A)) ≤ _
      rw [not_nonempty_iff_eq_empty.mp hi, sum_empty]
      exact Nat.zero_le _

/-- Remove J. Every row of I becomes unrestricted. Other surviving rows
can only gain weight. Minimality makes the exchange inequality strict. -/
lemma exchange {α : Type} [DecidableEq α] {r : ℕ} (T : Finset α)
    (E : (Fin r → α) → Prop) (P : Finset α → Finset α) (x : α → ℕ) (q : ℕ)
    (hp : ∀ U A, A ∈ P U ↔ ∃ G, ((∀ i, G i ∈ U) ∧ E G) ∧ ∃ j, G j = A)
    (hx : ∀ A ∈ P T, 1 ≤ x A)
    (hm : ∀ U ⊂ T,
      (∑ A ∈ U, if A ∈ P U then q.choose (x A - 1) else (q+1).choose (x A)) <
        ∑ A ∈ T, if A ∈ P T then q.choose (x A - 1) else (q+1).choose (x A)) :
    ∀ I ⊆ P T, ∀ J ⊆ P T, Disjoint I J → J.Nonempty →
      (∀ G, ((∀ i, G i ∈ T) ∧ E G) → (∃ i, G i ∈ I) → ∃ i, G i ∈ J) →
      (∑ A ∈ I, q.choose (x A)) < ∑ A ∈ J, q.choose (x A - 1) := by
  intro I hi J hj hd hn hit
  have hpt : P T ⊆ T := by
    intro A hA
    obtain ⟨G,⟨hg,_⟩,i,rfl⟩ := (hp T A).mp hA
    exact hg i
  let U := T \ J
  let w := fun (B : Finset α) (A : α) =>
    if A ∈ P B then q.choose (x A - 1) else (q+1).choose (x A)
  have hU : U ⊆ T := sdiff_subset
  have hiu : I ⊆ U := fun _ ha => mem_sdiff.mpr ⟨hpt (hi ha),disjoint_left.mp hd ha⟩
  have hu : P U ⊆ P T := by
    intro A ha
    obtain ⟨G,⟨hg,hg'⟩,he⟩ := (hp U A).mp ha
    exact (hp T A).mpr ⟨G,⟨fun i => hU (hg i),hg'⟩,he⟩
  have cmp : (∑ A ∈ U, w T A) + (∑ A ∈ I, q.choose (x A)) ≤ ∑ A ∈ U, w U A := by
    conv_lhs => rhs; rw [← inter_eq_right.mpr hiu, ← sum_ite_mem]
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro A _
    by_cases ha : A ∈ I
    · have hn' : A ∉ P U := by
        intro hm'
        obtain ⟨G,⟨hg,hg'⟩,i,rfl⟩ := (hp U A).mp hm'
        obtain ⟨j,hj'⟩ := hit G ⟨fun i => hU (hg i),hg'⟩ ⟨i,ha⟩
        exact (mem_sdiff.mp (hg j)).2 hj'
      simp only [w,if_pos ha,if_pos (hi ha),if_neg hn']
      exact (parts q (x A) (hx _ (hi ha))).le
    · simp only [w,if_neg ha,add_zero]
      by_cases hz : A ∈ P U
      · simp [hz,hu hz]
      rw [if_neg hz]
      split
      · rename_i h
        rw [← parts q (x A) (hx _ h)]
        exact Nat.le_add_right _ _
      · exact le_rfl
  have eq : (∑ A ∈ U, w T A) + (∑ A ∈ J, q.choose (x A - 1)) = ∑ A ∈ T, w T A := by
    have jeq : (∑ A ∈ J, q.choose (x A - 1)) = ∑ A ∈ J, w T A :=
      sum_congr rfl fun A hA => by simp only [w,if_pos (hj hA)]
    rw [jeq]
    exact sum_sdiff (hj.trans hpt)
  have lt : (∑ A ∈ U, w U A) < ∑ A ∈ T, w T A := hm U (sdiff_ssubset (hj.trans hpt) hn)
  rw [← eq] at lt
  exact Nat.lt_of_add_lt_add_left (cmp.trans_lt lt)

lemma init_card {n p : ℕ} (hp : p ≤ n) :
    (initialSegment n p).card = p := by
  rcases hp.eq_or_lt with h|h
  · subst p
    have he : initialSegment n n = univ :=
      eq_univ_of_forall fun x => mem_filter.mpr ⟨mem_univ _,x.isLt⟩
    rw [he,card_univ,Fintype.card_fin]
  · have he : initialSegment n p = Iio (⟨p,h⟩ : Fin n) := by
      ext x
      simp only [initialSegment,mem_filter,mem_univ,true_and,mem_Iio]
      rfl
    rw [he,Fin.card_Iio]

lemma init_mono {n a b : ℕ} (h : a ≤ b) :
    initialSegment n a ⊆ initialSegment n b :=
  fun _ hm => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hm).2.trans_le h⟩

lemma init_step {n p : ℕ} (h : p < n) :
    initialSegment n (p+1) = insert (⟨p,h⟩ : Fin n) (initialSegment n p) := by
  ext x
  simp only [initialSegment,mem_insert,mem_filter,mem_univ,true_and,Fin.ext_iff]
  omega

lemma trace_diff {n p : ℕ} (A : Finset (Fin n)) {l : ℕ} (hl : l ≤ p) :
    initialSegment n l \ (initialSegment n p ∩ A) = initialSegment n l \ A := by
  ext x
  simp only [mem_sdiff,mem_inter]
  exact and_congr_right fun hx => by simp [init_mono hl hx]

lemma count_block {n k p : ℕ} {M : Finset (Fin n)} (hp : M.card = p) {A : Finset (Fin n)}
    (ha : A ⊆ M) (hk : A.card ≤ k) :
    ((powersetCard k (univ : Finset (Fin n))).filter fun B =>
      M ∩ B = A).card = (n-p).choose (k-A.card) := by
  have hw : (univ \ M).card = n-p := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,hp]
  rw [← hw, ← card_powersetCard]
  apply card_bij' (fun B _ => B \ M) (fun C _ => A ∪ C)
  · intro B hB
    obtain ⟨h,he⟩ := mem_filter.mp hB
    refine mem_powersetCard.mpr ⟨sdiff_subset_sdiff (subset_univ _) le_rfl,?_⟩
    have : (B \ M).card + (M ∩ B).card = B.card := by
      rw [inter_comm, card_sdiff_add_card_inter]
    change M ∩ B = A at he
    rw [he,(mem_powersetCard.mp h).2] at this
    omega
  · intro C hC
    obtain ⟨hc,he⟩ := mem_powersetCard.mp hC
    have hd : Disjoint A C := disjoint_left.mpr fun _ h1 h2 => (mem_sdiff.mp (hc h2)).2 (ha h1)
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,?_⟩,?_⟩
    · rw [card_union_of_disjoint hd,he,Nat.add_sub_of_le hk]
    · ext x
      simp only [mem_inter,mem_union]
      exact ⟨fun ⟨hx,h⟩ => h.resolve_right (fun h' => (mem_sdiff.mp (hc h')).2 hx),
        fun hx => ⟨ha hx,Or.inl hx⟩⟩
  · intro B hB
    have he : M ∩ B = A := (mem_filter.mp hB).2
    rw [← he]
    ext x
    simp only [mem_union,mem_inter,mem_sdiff]
    tauto
  · intro C hC
    have hc := (mem_powersetCard.mp hC).1
    ext x
    simp only [mem_sdiff,mem_union]
    exact ⟨fun ⟨h,hx⟩ => h.resolve_left (fun h' => hx (ha h')),
      fun h => ⟨Or.inr h,(mem_sdiff.mp (hc h)).2⟩⟩

lemma count_trace {n k p : ℕ} (hp : p ≤ n) {A : Finset (Fin n)}
    (ha : A ⊆ initialSegment n p) (hk : A.card ≤ k) :
    ((powersetCard k (univ : Finset (Fin n))).filter fun B =>
      initialSegment n p ∩ B = A).card = (n-p).choose (k-A.card) := by
  exact count_block (init_card hp) ha hk

/-- Without a common t-set each reduction in the number of rows forces
one more common point. -/
lemma pair_strength {n r t : ℕ} {F : Finset (Finset (Fin n))}
    (hr : 3 ≤ r) (hf : IsRWiseTIntersecting n r t F)
    (no : ¬ ∃ C : Finset (Fin n), t ≤ C.card ∧ ∀ A ∈ F, C ⊆ A)
    (A : Finset (Fin n)) (ha : A ∈ F) (B : Finset (Fin n)) (hb : B ∈ F) :
    t + (r-2) ≤ (A ∩ B).card := by
  classical
  have aux (u j : ℕ) (he : j+u = r) : IsRWiseTIntersecting n j (t+u) F := by
    induction u generalizing j with
    | zero =>
      simp only [add_zero] at he ⊢
      exact he.symm ▸ hf
    | succ u ih =>
      intro G hg
      let C := univ.filter fun x : Fin n => ∀ i, x ∈ G i
      have step (D) (hD : D ∈ F) : t+u ≤ (C ∩ D).card := by
        let H : Fin (j+1) → Finset (Fin n) := Fin.cons D G
        have hh : ∀ i, H i ∈ F := by
          intro i
          cases i using Fin.cases with
          | zero => simpa [H] using hD
          | succ i => simpa [H] using hg i
        refine (ih (j+1) (by omega) H hh).trans (card_le_card ?_)
        intro x hx
        have hx' := (mem_filter.mp hx).2
        exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,fun i => by
          simpa [H] using hx' i.succ⟩,by simpa [H] using hx' 0⟩
      change t+u.succ ≤ C.card
      by_contra! h
      have hle : t+u ≤ C.card := (step A ha).trans (card_le_card inter_subset_left)
      refine no ⟨C,by omega,?_⟩
      intro D hD
      have eq : C ∩ D = C := eq_of_subset_of_card_le inter_subset_left
        (le_trans (by omega : C.card ≤ t+u) (step D hD))
      exact inter_eq_left.mp eq
  let G : Fin 2 → Finset (Fin n) := fun i => if i = 0 then A else B
  have hg : ∀ i, G i ∈ F := by intro i; unfold G; split <;> assumption
  refine (aux (r-2) 2 (by omega) G hg).trans (card_le_card ?_)
  intro x hx
  have hx' := (mem_filter.mp hx).2
  exact mem_inter.mpr ⟨by simpa [G] using hx' 0,by simpa [G] using hx' 1⟩

lemma star_count {n k t : ℕ} (ht : t ≤ k) (M : Finset (Fin n)) (hm : M.card = t) :
    (H n k 0 M).card = (n-t).choose (k-t) := by
  have eq : H n k 0 M = (powersetCard k univ).filter fun A => M ∩ A = M := by
    ext A
    simp [H,sdiff_eq_empty_iff_subset,inter_eq_left]
  rw [eq,count_block hm (Subset.refl M) (hm.le.trans ht),hm]

/-- A second unconditional range from counting subfamilies over the
(t+r-2)-subsets of one member. -/
lemma sparse {n k r t : ℕ} (hr : 3 ≤ r) (hk : t ≤ k) (hn : t ≤ n)
    (F : Finset (Finset (Fin n)))
    (hu : F ⊆ powersetCard k (univ : Finset (Fin n)))
    (hi : IsRWiseTIntersecting n r t F)
    (small : k.choose (t+(r-2)) * (n-(t+(r-2))).choose (k-(t+(r-2))) ≤
        (n-t).choose (k-t)) :
    F.card ≤ (H n k 0 (initialSegment n t)).card := by
  rw [star_count hk _ (init_card hn)]
  by_cases core : ∃ C : Finset (Fin n), t ≤ C.card ∧ ∀ A ∈ F, C ⊆ A
  · obtain ⟨C,hc,h⟩ := core
    obtain ⟨D,hd⟩ := powersetCard_nonempty.mpr hc
    obtain ⟨hs,hd⟩ := mem_powersetCard.mp hd
    rw [← star_count hk D hd]
    apply card_le_card
    intro A ha
    exact mem_filter.mpr ⟨hu ha,by rw [sdiff_eq_empty_iff_subset.mpr (hs.trans (h A ha)),card_empty]⟩
  by_cases h : F.Nonempty
  case neg => simp [not_nonempty_iff_eq_empty.mp h]
  obtain ⟨A,ha⟩ := h
  let s := t+(r-2)
  have hA := (mem_powersetCard.mp (hu ha)).2
  have hs : s ≤ k := (pair_strength hr hi core A ha A ha).trans (by rw [inter_self,hA])
  have sub : F ⊆ (powersetCard s A).biUnion (fun C => H n k 0 C) := by
    intro B hb
    obtain ⟨C,hh⟩ := powersetCard_nonempty.mpr (pair_strength hr hi core A ha B hb)
    obtain ⟨hc,he⟩ := mem_powersetCard.mp hh
    refine mem_biUnion.mpr ⟨C,mem_powersetCard.mpr ⟨hc.trans inter_subset_left,he⟩,
      mem_filter.mpr ⟨hu hb,?_⟩⟩
    rw [sdiff_eq_empty_iff_subset.mpr (hc.trans inter_subset_right),card_empty]
  refine ((card_le_card sub).trans card_biUnion_le).trans (le_trans ?_ small)
  rw [sum_congr rfl (g := fun _ => (n-s).choose (k-s))
    (fun C hC => star_count hs C (mem_powersetCard.mp hC).2),sum_const,smul_eq_mul,
    card_powersetCard,hA]

/-- Transitivity on sets of a given cardinality. -/
lemma transport {n : ℕ} (A B : Finset (Fin n)) (h : A.card = B.card) :
    ∃ σ : Equiv.Perm (Fin n), A.image σ = B := by
  classical
  let e : {i // i ∈ A} ≃ {i // i ∈ B} := equivOfCardEq h
  let f : {i // i ∉ A} ≃ {i // i ∉ B} :=
    Fintype.equivOfCardEq (by simp [Fintype.card_subtype_compl,h])
  refine ⟨Equiv.subtypeCongr e f,eq_of_subset_of_card_le ?_ ?_⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    have he : Equiv.subtypeCongr e f x = (e ⟨x,hx⟩).val := by
      simp [Equiv.subtypeCongr,Equiv.sumCompl,hx]
    rw [he]
    exact (e ⟨x,hx⟩).property
  · rw [card_image_of_injective _ (Equiv.injective _),h]

lemma orbit_equal {n : ℕ} (S A B : Finset (Fin n)) (h : A.card = B.card) :
    (univ.filter fun σ : Equiv.Perm (Fin n) => S.image σ = A).card =
    (univ.filter fun σ : Equiv.Perm (Fin n) => S.image σ = B).card := by
  obtain ⟨τ,hτ⟩ := transport A B h
  refine card_bij' (fun σ _ => σ.trans τ) (fun σ _ => σ.trans τ.symm) ?_ ?_ ?_ ?_
  · intro σ hσ
    exact mem_filter.mpr ⟨mem_univ _,by
      change S.image (τ ∘ σ) = B
      rw [← image_image,(mem_filter.mp hσ).2,hτ]⟩
  · intro σ hσ
    exact mem_filter.mpr ⟨mem_univ _,by
      change S.image (τ.symm ∘ σ) = A
      rw [← image_image,(mem_filter.mp hσ).2,← hτ,image_image]
      simp⟩
  · intro σ _
    ext x
    simp
  · intro σ _
    ext x
    simp

lemma orbit_sum {n k : ℕ} (S : Finset (Fin n)) (hs : S.card = k)
    (F : Finset (Finset (Fin n))) (hf : F ⊆ powersetCard k univ) :
    (∑ σ : Equiv.Perm (Fin n), if S.image σ ∈ F then 1 else 0 : ℕ) =
    F.card * (univ.filter fun σ : Equiv.Perm (Fin n) => S.image σ = S).card := by
  rw [sum_boole, Nat.cast_id,← sum_card_fiberwise_eq_card_filter]
  conv_rhs => rw [← smul_eq_mul,← sum_const]
  exact sum_congr rfl fun A hA => orbit_equal S A S ((mem_powersetCard.mp (hf hA)).2.trans hs.symm)

/-- Start the d-intervals at u, u+d, ..., replacing starts off the
line by zero. They cover the circle, including the wrap at zero. -/
lemma cover_circle {n r d : ℕ} [NeZero n] (hr : 1 ≤ r) (hd : 0 < d)
    (hl : n ≤ r*d) (u : Fin d) (x : Fin n) :
    ∃ i : Fin r, let z := u.val + i.val*d
                 (x - (if h : z < n then (⟨z,h⟩ : Fin n) else 0)).val < d := by
  by_cases h : u.val ≤ x.val
  · let j := (x.val-u.val) / d
    have hj : j < r := (Nat.div_lt_iff_lt_mul hd).mpr (by omega)
    refine ⟨⟨j,hj⟩,?_⟩
    have hle : u.val + j*d ≤ x.val := by
      have := Nat.div_mul_le_self (x.val-u.val) d
      unfold j; omega
    dsimp only
    rw [dif_pos (by omega : u.val + j*d < n),Fin.sub_val_of_le (by exact hle)]
    have := Nat.mod_lt (x.val-u.val) hd
    have eq := Nat.mod_add_div (x.val-u.val) d
    rw [mul_comm d] at eq
    change x.val - (u.val + j*d) < d
    unfold j
    omega
  · refine ⟨⟨r-1,by omega⟩,?_⟩
    dsimp only
    have he : (r-1)*d + d = r*d := by
      rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel hr]
    split
    · rename_i hh
      rw [Fin.val_sub,Nat.mod_eq_of_lt (by dsimp; omega)]
      dsimp
      omega
    · rw [sub_zero]
      omega

/-- At most n-d starts can avoid covering the circle with any r of
their d-intervals. For each residue class mod d we exhibit a missing start. -/
lemma starts_bound {n r d : ℕ} [NeZero n] (hr : 1 ≤ r) (hd : 0 < d)
    (hl : n ≤ r*d) (S : Finset (Fin n))
    (hS : ∀ G : Fin r → Fin n, (∀ i, G i ∈ S) →
        ∃ x : Fin n, ∀ i, d ≤ (x - G i).val) : S.card ≤ n-d := by
  classical
  by_cases h : S.Nonempty
  case neg => simp [not_nonempty_iff_eq_empty.mp h]
  obtain ⟨s,hs⟩ := h
  have missed (u : Fin d) : ∃ t : Fin n, s+t ∉ S ∧ t.val % d = u.val := by
    by_contra! h
    let z := fun i : Fin r => u.val + i.val*d
    let f := fun i : Fin r => if he : z i < n then (⟨z i,he⟩ : Fin n) else 0
    have hf (i) : s + f i ∈ S := by
      unfold f
      split
      · rename_i H
        by_contra hn
        apply h ⟨z i,H⟩ hn
        exact (Nat.add_mul_mod_self_right _ _ _).trans (Nat.mod_eq_of_lt u.isLt)
      · simpa using hs
    obtain ⟨x,hx⟩ := hS (fun i => s+f i) hf
    obtain ⟨i,hi⟩ := cover_circle hr hd hl u (x-s)
    have hi' : (x-s-f i).val < d := hi
    rw [sub_sub] at hi'
    exact hi'.not_ge (hx i)
  choose t ht ht' using missed
  have hle : (univ : Finset (Fin d)).card ≤ (univ \ S).card := by
    refine card_le_card_of_injOn (fun u => s+t u)
      (fun u _ => mem_sdiff.mpr ⟨mem_univ _,ht u⟩) ?_
    intro u _ v _ he
    have he' : t u = t v := add_left_cancel he
    exact Fin.ext (by rw [← ht' u,← ht' v,he'])
  rw [card_univ,Fintype.card_fin,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin] at hle
  omega

lemma window_size {n d : ℕ} (hd : d ≤ n) (e : Equiv.Perm (Fin n)) :
    (univ.filter fun x => d ≤ (e x).val).card = n-d := by
  have eq : (univ.filter fun x => (e x).val < d).card = d := by
    apply Eq.trans _ (init_card hd)
    refine card_bij (fun i _ => e i) (fun _ hi => mem_filter.mpr
      ⟨mem_univ _,(mem_filter.mp hi).2⟩) (fun _ _ _ _ hh => e.injective hh) ?_
    intro j hj
    exact ⟨e.symm j,mem_filter.mpr ⟨mem_univ _,by
      rw [e.apply_symm_apply]; exact (mem_filter.mp hj).2⟩,e.apply_symm_apply _⟩
  have gg := card_filter_add_card_filter_not (s := univ) (fun x => (e x).val < d)
  simp only [not_lt,card_univ,Fintype.card_fin] at gg
  omega

/- Frankl's r-wise intersection theorem (t = 1) by the circle argument.
Average the starting positions of intervals over all labelings, comparing
each count with that for the full star. -/
set_option maxHeartbeats 800000 in
lemma frankl_one {n k r : ℕ} (hr : 3 ≤ r) (hk : 1 ≤ k)
    (hd : r*k ≤ (r-1)*n)
    (F : Finset (Finset (Fin n)))
    (hu : F ⊆ powersetCard k (univ : Finset (Fin n)))
    (hi : IsRWiseTIntersecting n r 1 F) :
    F.card ≤ (H n k 0 (initialSegment n 1)).card := by
  classical
  have hkn : k < n := by
    by_contra! h
    have h' := Nat.mul_le_mul_left (r-1) h
    have := Nat.mul_lt_mul_of_pos_right (by omega : r-1 < r) (by omega : 0 < k)
    omega
  let _ : NeZero n := ⟨by omega⟩
  let d := n-k
  have hdk : n-d = k := by unfold d; omega
  have hdn : d ≤ n := by unfold d; omega
  have hl : n ≤ r*d := by
    have h1 : (r-1)*n+n = r*n := by rw [← Nat.succ_mul,show (r-1).succ = r by omega]
    have h2 : r*n = r*k + r*d := by rw [← mul_add,show k+d = n by unfold d; omega]
    omega
  let W := fun s : Fin n => univ.filter (fun x : Fin n => d ≤ (x-s).val)
  have hw (s) : (W s).card = k := (window_size hdn (Equiv.subRight s)).trans hdk
  let D := H n k 0 (initialSegment n 1)
  have hd' : D ⊆ powersetCard k (univ : Finset (Fin n)) := filter_subset _ _
  have block : initialSegment n 1 = {0} := by
    ext x
    simp only [initialSegment,mem_filter,mem_univ,true_and,mem_singleton,Fin.ext_iff,Fin.val_zero]
    omega
  have compare (σ : Equiv.Perm (Fin n)) :
      (∑ s, if (W s).image σ ∈ F then 1 else 0 : ℕ) ≤
      ∑ s, if (W s).image σ ∈ D then 1 else 0 := by
    rw [sum_boole,sum_boole,Nat.cast_id,Nat.cast_id]
    have sub : (univ.filter fun s : Fin n => d ≤ (σ.symm 0-s).val) ⊆
        (univ.filter fun s => (W s).image σ ∈ D) := by
      intro s hs
      refine mem_filter.mpr ⟨mem_univ _,mem_filter.mpr
        ⟨mem_powersetCard.mpr ⟨subset_univ _,?_⟩,?_⟩⟩
      · rw [card_image_of_injective _ σ.injective,hw]
      · have hh : initialSegment n 1 ⊆ (W s).image σ := by
          rw [block,singleton_subset_iff]
          exact mem_image.mpr ⟨σ.symm 0,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hs).2⟩,
            σ.apply_symm_apply _⟩
        rw [sdiff_eq_empty_iff_subset.mpr hh,card_empty]
    apply le_trans _ (card_le_card sub)
    change _ ≤ (univ.filter fun s => d ≤ (Equiv.subLeft (σ.symm 0) s).val).card
    rw [window_size hdn]
    apply starts_bound (by omega : 1 ≤ r) (by unfold d; omega) hl
    intro G hG
    have h := hi (fun i => (W (G i)).image σ) (fun i => (mem_filter.mp (hG i)).2)
    obtain ⟨x,hx⟩ := card_pos.mp h
    refine ⟨σ.symm x,fun i => ?_⟩
    obtain ⟨y,hy,e⟩ := mem_image.mp ((mem_filter.mp hx).2 i)
    rw [← e,σ.symm_apply_apply]
    exact (mem_filter.mp hy).2
  by_contra! h
  have more (s : Fin n) :
      (∑ σ : Equiv.Perm (Fin n), if (W s).image σ ∈ D then 1 else 0 : ℕ) <
      ∑ σ : Equiv.Perm (Fin n), if (W s).image σ ∈ F then 1 else 0 := by
    rw [orbit_sum _ (hw s) D hd',orbit_sum _ (hw s) F hu]
    apply Nat.mul_lt_mul_of_pos_right h
    exact card_pos.mpr ⟨Equiv.refl _,mem_filter.mpr ⟨mem_univ _,by simp⟩⟩
  have contra := sum_lt_sum_of_nonempty univ_nonempty (fun s _ => more s)
  rw [sum_comm, sum_comm (s := (univ : Finset (Fin n)))] at contra
  exact contra.not_ge (sum_le_sum (fun σ _ => compare σ))

/-- If every certificate stops by t+r, then one block works for the whole
family. Also covers all k < t+r, since every witness has a size bound. -/
lemma first_two {n r t k m : ℕ} (hr : 3 ≤ r)
    {F : Finset (Finset (Fin n))}
    (hu : F ⊆ powersetCard k (univ : Finset (Fin n)))
    (hp : m ≤ n)
    (hc : ∀ G : Fin r → Finset (Fin n), (∀ i, G i ∈ F) →
        ∃ l ≤ m, t + ∑ i, (initialSegment n l \ G i).card ≤ l)
    (small : m ≤ t+r ∨ k < t+r) :
    F.card ≤ (range (min (k-t) ((n-t)/r)+1)).sup
      (fun i => (H n k i (initialSegment n (t+r*i))).card) := by
  classical
  have bound (G : Fin r → Finset (Fin n)) (hg : ∀ i, G i ∈ F) :
      ∃ l ≤ t+r, t + ∑ i, (initialSegment n l \ G i).card ≤ l ∧ l ≤ n := by
    obtain ⟨l,hl,h⟩ := hc G hg
    have hn := hl.trans hp
    refine ⟨l,?_,h,hn⟩
    rcases small with hm|hk
    · exact hl.trans hm
    by_contra! hlt
    have h1 (i : Fin r) : l-k ≤ (initialSegment n l \ G i).card := by
      have hh := card_sdiff_add_card_inter (initialSegment n l) (G i)
      rw [init_card hn] at hh
      have hle : (initialSegment n l ∩ G i).card ≤ k :=
        (card_le_card inter_subset_right).trans_eq (mem_powersetCard.mp (hu (hg i))).2
      omega
    have h2 := sum_le_sum (s := univ) (fun i _ => h1 i)
    rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at h2
    have ht : l = k+(l-k) := by omega
    have h3 : 2*(r-1) ≤ (l-k)*(r-1) := Nat.mul_le_mul_right _ (by omega)
    have he : (l-k)*(r-1) + (l-k) = r*(l-k) := by
      rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ r),mul_comm]
    omega
  by_cases core : ∀ A ∈ F, (initialSegment n t \ A).card = 0
  · apply le_trans _ (le_sup (f := fun i => (H n k i (initialSegment n (t+r*i))).card)
      (mem_range.mpr (Nat.succ_pos _)))
    apply card_le_card
    intro A ha
    exact mem_filter.mpr ⟨hu ha,by simpa using (core A ha).le⟩
  push Not at core
  obtain ⟨A,ha,hA⟩ := core
  have ha' (l : ℕ) (hl : t ≤ l) : 1 ≤ (initialSegment n l \ A).card :=
    (Nat.one_le_iff_ne_zero.mpr hA).trans (card_le_card (sdiff_subset_sdiff (init_mono hl) le_rfl))
  obtain ⟨l,hl,h,hn⟩ := bound (fun _ => A) (fun _ => ha)
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h
  have hl' : t+r ≤ l := by
    have h' := Nat.mul_le_mul_left r (ha' l (by omega))
    omega
  have hk : t < k := by
    have hd := card_sdiff_add_card_inter (initialSegment n l) A
    rw [init_card hn] at hd
    have hle : (initialSegment n l ∩ A).card ≤ k :=
      (card_le_card inter_subset_right).trans_eq (mem_powersetCard.mp (hu ha)).2
    have : 3 * (initialSegment n l \ A).card ≤ r * (initialSegment n l \ A).card :=
      Nat.mul_le_mul_right _ hr
    omega
  have idx : 1 ∈ range (min (k-t) ((n-t)/r)+1) :=
    mem_range.mpr (Nat.lt_succ_of_le (le_min (by omega)
      ((Nat.le_div_iff_mul_le (by omega : 0 < r)).mpr (by omega))))
  apply le_trans _ (le_sup (f := fun i => (H n k i (initialSegment n (t+r*i))).card) idx)
  apply card_le_card
  intro B hb
  refine mem_filter.mpr ⟨hu hb,?_⟩
  rw [mul_one]
  let j : Fin r := ⟨0,by omega⟩
  let G : Fin r → Finset (Fin n) := fun i => if i = j then B else A
  obtain ⟨u,hu',h',_⟩ := bound G (by intro i; dsimp [G]; split <;> assumption)
  rw [← sum_erase_add _ _ (mem_univ j)] at h'
  have he : (∑ i ∈ univ.erase j, (initialSegment n u \ G i).card) =
      (r-1) * (initialSegment n u \ A).card := by
    rw [sum_congr rfl (g := fun _ => (initialSegment n u \ A).card)
      (fun i hi => by simp [G,(mem_erase.mp hi).1]),sum_const,card_erase_of_mem (mem_univ j),
      card_univ,Fintype.card_fin,smul_eq_mul]
  rw [he,show G j = B by simp [G]] at h'
  have h1 := Nat.mul_le_mul_left (r-1) (ha' u (by omega))
  have gg := card_sdiff_add_card_inter (initialSegment n u) B
  have gg' := card_sdiff_add_card_inter (initialSegment n (t+r)) B
  rw [init_card (hu'.trans (hl'.trans hn))] at gg
  rw [init_card (hl'.trans hn)] at gg'
  have := card_le_card (inter_subset_inter (init_mono hu') (Subset.refl B))
  omega

/-- The full completion count for a shorter prefix can be realized, with
all the same early witnesses. -/
lemma lift_prefix {n k p r t : ℕ} (hp : p ≤ n)
    (T : Finset (Finset (Fin n)))
    (hu : ∀ A ∈ T, A ⊆ initialSegment n p ∧ A.card ≤ k)
    (hc : ∀ G : Fin r → Finset (Fin n), (∀ i, G i ∈ T) →
        ∃ l ≤ p, t + ∑ i, (initialSegment n l \ G i).card ≤ l) :
    ∃ F ⊆ powersetCard k (univ : Finset (Fin n)),
      (∀ G : Fin r → Finset (Fin n), (∀ i, G i ∈ F) →
        ∃ l ≤ p, t + ∑ i, (initialSegment n l \ G i).card ≤ l) ∧
      (∑ A ∈ T, (n-p).choose (k-A.card)) = F.card := by
  let K := powersetCard k (univ : Finset (Fin n))
  let tr := fun B => initialSegment n p ∩ B
  refine ⟨K.filter (fun B => tr B ∈ T),filter_subset _ _,?_,?_⟩
  · intro G hG
    obtain ⟨l,hl,hw⟩ := hc (fun i => tr (G i)) (fun i => (mem_filter.mp (hG i)).2)
    exact ⟨l,hl,by simpa only [tr,trace_diff _ hl] using hw⟩
  · rw [← sum_card_fiberwise_eq_card_filter K T tr]
    exact sum_congr rfl fun A ha => (count_trace hp (hu A ha).1 (hu A ha).2).symm

/-- At the first successful prefix every row contains the new point and
the total deficit is exactly the budget. -/
lemma late_tuple {n p t r : ℕ} (hp : p < n) (G : Fin r → Finset (Fin n))
    (hc : ∃ l ≤ p+1, t + ∑ i, (initialSegment n l \ G i).card ≤ l)
    (hb : ∀ l ≤ p, l < t + ∑ i, (initialSegment n l \ G i).card) :
    t + ∑ i, (initialSegment n p \ G i).card = p+1 ∧ ∀ i, (⟨p,hp⟩ : Fin n) ∈ G i := by
  obtain ⟨l,hl,h⟩ := hc
  have he : l = p+1 := by
    by_contra h'
    exact (hb l (by omega)).not_ge h
  subst l
  have h1 := hb p le_rfl
  have h2 (i : Fin r) : (initialSegment n p \ G i).card ≤
      (initialSegment n (p+1) \ G i).card :=
    card_le_card (sdiff_subset_sdiff (init_mono (Nat.le_succ p)) le_rfl)
  have h3 := sum_le_sum (s := univ) fun i _ => h2 i
  refine ⟨by omega,?_⟩
  intro i
  by_contra hi
  have h4 : (initialSegment n p \ G i).card < (initialSegment n (p+1) \ G i).card := by
    rw [init_step hp,insert_sdiff_of_notMem _ hi,card_insert_of_notMem]
    · omega
    · simp [initialSegment]
  have := sum_lt_sum (fun i _ => h2 i) ⟨i,mem_univ _,h4⟩
  omega

lemma projection {n p t r k : ℕ} (hp : p < n) (F : Finset (Finset (Fin n)))
    (hu : F ⊆ powersetCard k (univ : Finset (Fin n)))
    (hc : ∀ G : Fin r → Finset (Fin n), (∀ i, G i ∈ F) →
        ∃ l ≤ p+1, t + ∑ i, (initialSegment n l \ G i).card ≤ l)
    (B : (Fin r → Finset (Fin n)) → Prop)
    (hb : ∀ G, B G ↔ ∀ l ≤ p, l < t + ∑ i, (initialSegment n l \ G i).card)
    (P : Finset (Finset (Fin n)) → Finset (Finset (Fin n)))
    (hP : ∀ U A, A ∈ P U ↔ ∃ G, ((∀ i, G i ∈ U) ∧ B G) ∧ ∃ i, G i = A) :
    ∃ T : Finset (Finset (Fin n)),
      (∀ A ∈ T, A ⊆ initialSegment n p ∧ A.card ≤ k ∧ k-A.card ≤ n-p) ∧
      (∀ G, (∀ i, G i ∈ T) → B G → t + ∑ i, (initialSegment n p \ G i).card = p+1) ∧
      (∀ A ∈ P T, A.card < k) ∧
      F.card ≤ ∑ A ∈ T, if A ∈ P T then (n-(p+1)).choose (k-A.card-1)
        else (n-p).choose (k-A.card) := by
  classical
  let M := initialSegment n p
  let j : Fin n := ⟨p,hp⟩
  let T := F.image (fun A => M ∩ A)
  have ht (A) (ha : A ∈ T) : A ⊆ M ∧ A.card ≤ k ∧ k-A.card ≤ n-p := by
    obtain ⟨D,hd,rfl⟩ := mem_image.mp ha
    have hh := (mem_powersetCard.mp (hu hd)).2
    have h1 := card_sdiff_add_card_inter D M
    rw [inter_comm] at h1
    have h2 := card_le_card (sdiff_subset_sdiff (subset_univ D) (Subset.refl M))
    rw [card_sdiff_of_subset (subset_univ M),card_univ,Fintype.card_fin] at h2
    have hm : M.card = p := init_card hp.le
    exact ⟨inter_subset_left,by omega,by omega⟩
  have pass (G D : Fin r → Finset (Fin n)) (h : ∀ i, D i ∈ F)
      (eq : ∀ i, M ∩ D i = G i) (bad : B G) :
      t + ∑ i, (M \ G i).card = p+1 ∧ ∀ i, j ∈ D i := by
    have same (l) (hl : l ≤ p) :
        (∑ i, (initialSegment n l \ G i).card) = ∑ i, (initialSegment n l \ D i).card :=
      sum_congr rfl fun i _ => by rw [← eq i,trace_diff _ hl]
    have b := (hb G).mp bad
    have hb' := late_tuple hp D (hc D h) (fun l hl => (same l hl) ▸ b l hl)
    exact ⟨by rw [show M = initialSegment n p from rfl,same p le_rfl]; exact hb'.1,hb'.2⟩
  have must (A) (ha : A ∈ P T) (C) (hC : C ∈ F) (he : M ∩ C = A) : j ∈ C := by
    obtain ⟨G,⟨h,bad⟩,i,rfl⟩ := (hP T A).mp ha
    have lift (b) : ∃ D ∈ F, M ∩ D = G b ∧ (b = i → D = C) := by
      by_cases e : b = i
      · exact ⟨C,hC,by rw [e]; exact he,fun _ => rfl⟩
      obtain ⟨D,hD,hD'⟩ := mem_image.mp (h b)
      exact ⟨D,hD,hD',fun h => (e h).elim⟩
    choose D hd eq hd' using lift
    exact (hd' i rfl) ▸ (pass G D hd eq bad).2 i
  have hj (A) (hA : A ∈ T) : j ∉ A :=
    fun h => (Nat.lt_irrefl p) (mem_filter.mp ((ht A hA).1 h)).2
  have cost (A) (ha : A ∈ P T) : A.card < k := by
    obtain ⟨G,⟨h,_⟩,i,e⟩ := (hP T A).mp ha
    have hA : A ∈ T := e ▸ h i
    obtain ⟨C,hC,he⟩ := mem_image.mp hA
    have hs : insert j A ⊆ C :=
      insert_subset (must A ha C hC he) (by rw [← he]; exact inter_subset_right)
    have := card_le_card hs
    rw [card_insert_of_notMem (hj A hA),(mem_powersetCard.mp (hu hC)).2] at this
    exact this
  refine ⟨T,ht,?_,cost,?_⟩
  · intro G h bad
    choose D hd eq using fun i => mem_image.mp (h i)
    exact (pass G D hd eq bad).1
  · have hx : F.card = ∑ A ∈ T, (F.filter fun C => M ∩ C = A).card := by
      rw [sum_card_fiberwise_eq_card_filter]
      exact congrArg Finset.card (filter_true_of_mem (fun C h => mem_image_of_mem _ h)).symm
    rw [hx]
    apply sum_le_sum
    intro A hA
    by_cases ha : A ∈ P T
    · rw [if_pos ha]
      have hsub : insert j A ⊆ initialSegment n (p+1) := by
        rw [init_step hp]
        exact insert_subset_insert j (ht A hA).1
      have hk : (insert j A).card ≤ k := by rw [card_insert_of_notMem (hj A hA)]; exact cost A ha
      have hcount := count_trace hp hsub hk
      rw [card_insert_of_notMem (hj A hA),← Nat.sub_sub] at hcount
      rw [← hcount]
      apply card_le_card
      intro C hC
      obtain ⟨hC,e⟩ := mem_filter.mp hC
      refine mem_filter.mpr ⟨hu hC,?_⟩
      rw [init_step hp,insert_inter_of_mem (must A ha C hC e),e]
    · rw [if_neg ha,← count_trace hp.le (ht A hA).1 (ht A hA).2.1]
      exact card_le_card (filter_subset_filter _ hu)

/-- In a tight tuple with positive total cost there is no zero-cost row.
Replacing such a row by a positive one preserves all early failures. -/
lemma positive_row {n p t r : ℕ} (ht : t ≤ p) (T : Finset (Finset (Fin n)))
    (E : (Fin r → Finset (Fin n)) → Prop)
    (he : ∀ G, E G ↔ (∀ i, G i ∈ T) ∧
        ∀ l ≤ p, l < t + ∑ i, (initialSegment n l \ G i).card)
    (htot : ∀ G, E G → t + ∑ i, (initialSegment n p \ G i).card = p+1)
    (G) (hg : E G) (j : Fin r) : 1 ≤ (initialSegment n p \ G j).card := by
  obtain ⟨hm,hb⟩ := (he G).mp hg
  let f := fun (l : ℕ) (A : Finset (Fin n)) => (initialSegment n l \ A).card
  by_contra! hn
  have hj : ∀ l ≤ p, f l (G j) = 0 := by
    intro l hl
    exact Nat.eq_zero_of_le_zero ((card_le_card
      (sdiff_subset_sdiff (init_mono hl) (Subset.refl (G j)))).trans (by omega))
  obtain ⟨i,hi⟩ : ∃ i, f p (G i) ≠ 0 := by
    by_contra! h
    have hz := htot G hg
    change t + ∑ i, f p (G i) = p+1 at hz
    simp only [h,sum_const_zero,add_zero] at hz
    omega
  let D := Function.update G j (G i)
  have hd (l) (hl : l ≤ p) : (∑ b, f l (D b)) = (∑ b, f l (G b)) + f l (G i) := by
    rw [← sum_erase_add univ (fun b => f l (D b)) (mem_univ j),
        ← sum_erase_add univ (fun b => f l (G b)) (mem_univ j),
        hj l hl,add_zero,show D j = G i from Function.update_self ..]
    exact congrArg (· + f l (G i)) (sum_congr rfl fun b hb' =>
      congrArg (f l) (Function.update_of_ne (mem_erase.mp hb').1 ..))
  have he' : E D := by
    refine (he D).mpr ⟨?_,?_⟩
    · intro b
      by_cases h : b = j
      · subst b; simpa [D] using hm i
      · simpa [D,h] using hm b
    · intro l hl
      change l < t + ∑ b, f l (D b)
      rw [hd l hl,← add_assoc]
      exact lt_of_lt_of_le (hb l hl) (Nat.le_add_right _ _)
  have hx := htot D he'
  change t + ∑ b, f p (D b) = p+1 at hx
  rw [hd p le_rfl,← add_assoc,show t + ∑ b, f p (G b) = p+1 from htot G hg] at hx
  omega

lemma dense_pair {n k t p r : ℕ} (hp : p < n) (G : Fin r → Finset (Fin n))
    (hs : ∀ i, G i ⊆ initialSegment n p)
    (hu : ∀ i, (G i).card ≤ k)
    (ht : t + ∑ i, (initialSegment n p \ G i).card = p+1)
    (hz : ∀ i, 1 ≤ (initialSegment n p \ G i).card)
    (i j : Fin r) (hne : j ≠ i)
    (h : n-(p+1)+1 < (k-(G i).card)+(k-(G j).card)) :
    n+t+r-2 ≤ 2*k := by
  let f := fun b => (initialSegment n p \ G b).card
  have hj : j ∈ univ.erase i := mem_erase.mpr ⟨hne,mem_univ _⟩
  have hh := sum_le_sum (s := (univ.erase i).erase j) (fun b _ => hz b)
  rw [sum_const,card_erase_of_mem hj,card_erase_of_mem (mem_univ i),
      card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at hh
  rw [← sum_erase_add univ f (mem_univ i),← sum_erase_add _ f hj] at ht
  unfold f at ht
  rw [card_sdiff_of_subset (hs i), card_sdiff_of_subset (hs j),init_card hp.le] at ht
  have := hu i
  have := hu j
  omega

/-- Choose a maximum-score trace family, breaking ties by size. -/
lemma choose_best {α : Type} [Fintype α] (ok : Finset α → Prop)
    (w : Finset α → ℕ) (sub : ∀ U T, U ⊆ T → ok T → ok U)
    (S : Finset α) (hS : ok S) :
    ∃ T, ok T ∧ (∀ U, ok U → w U ≤ w T) ∧ ∀ U ⊂ T, w U < w T := by
  classical
  let D := univ.filter ok
  obtain ⟨V,hv,hmax⟩ := D.exists_max_image w ⟨S,mem_filter.mpr ⟨mem_univ _,hS⟩⟩
  let C := D.filter (fun U => w V ≤ w U)
  obtain ⟨T,ht,hmin⟩ := C.exists_min_image Finset.card ⟨V,mem_filter.mpr ⟨hv,le_rfl⟩⟩
  obtain ⟨hu,hv'⟩ := mem_filter.mp ht
  have good := (mem_filter.mp hu).2
  refine ⟨T,good,fun U h => (hmax U (mem_filter.mpr ⟨mem_univ _,h⟩)).trans hv',?_⟩
  intro U hU
  by_contra! he
  exact (card_lt_card hU).not_ge (hmin U (mem_filter.mpr
    ⟨mem_filter.mpr ⟨mem_univ _,sub U T hU.1 good⟩,hv'.trans he⟩))

/- A maximizer includes every feasible row with weakly fewer omissions
at each time than some existing row. A critical tuple using such a row
must have the same final costs after replacing it by the old row. -/
set_option maxHeartbeats 800000 in
lemma saturated {n p t r k : ℕ} (hp : p < n)
    (P : Finset (Finset (Fin n)) → Finset (Finset (Fin n)))
    (hP : ∀ U A, A ∈ P U ↔ ∃ G : Fin r → Finset (Fin n), ((∀ i, G i ∈ U) ∧
      ∀ l ≤ p, l < t + ∑ i, (initialSegment n l \ G i).card) ∧ ∃ i, G i = A)
    (ok : Finset (Finset (Fin n)) → Prop)
    (hok : ∀ U, ok U ↔
      (∀ A ∈ U, A ⊆ initialSegment n p ∧ A.card ≤ k ∧ k-A.card ≤ n-p) ∧
      (∀ G : Fin r → Finset (Fin n), ((∀ i, G i ∈ U) ∧
        ∀ l ≤ p, l < t + ∑ i, (initialSegment n l \ G i).card) →
        t + ∑ i, (initialSegment n p \ G i).card = p+1) ∧
      (∀ A ∈ P U, A.card < k))
    (T) (ht : ok T)
    (best : ∀ U, ok U →
      (∑ A ∈ U, if A ∈ P U then (n-(p+1)).choose (k-A.card-1) else (n-p).choose (k-A.card)) ≤
      ∑ A ∈ T, if A ∈ P T then (n-(p+1)).choose (k-A.card-1) else (n-p).choose (k-A.card)) :
    ∀ A ∈ T, ∀ D ⊆ initialSegment n p, D.card ≤ k →
      (∀ l ≤ p, (initialSegment n l \ D).card ≤ (initialSegment n l \ A).card) → D ∈ T := by
  classical
  intro A ha D hd hk hle
  by_contra hn
  obtain ⟨fit,total,cost⟩ := (hok T).mp ht
  let M := initialSegment n p
  let U := insert D T
  let f := fun X => if X = D then A else X
  have close (X) (hx : X ∈ U) : f X ∈ T := by
    unfold f
    split
    · exact ha
    · exact (mem_insert.mp hx).resolve_left (by assumption)
  have mono (X) (l) (hl : l ≤ p) :
      (initialSegment n l \ X).card ≤ (initialSegment n l \ f X).card := by
    unfold f
    split
    · subst X; exact hle l hl
    · exact le_rfl
  have fits (X) (hx : X ∈ U) : X ⊆ M ∧ X.card ≤ k ∧ k-X.card ≤ n-p := by
    rcases mem_insert.mp hx with h|h
    · subst X
      have h1 := hle p le_rfl
      obtain ⟨h2,_,h3⟩ := fit A ha
      rw [card_sdiff_of_subset hd,card_sdiff_of_subset h2,init_card hp.le] at h1
      have := card_le_card h2
      rw [init_card hp.le] at this
      exact ⟨hd,hk,by omega⟩
    · exact fit X h
  have send (G : Fin r → Finset (Fin n)) (g : ∀ i, G i ∈ U)
      (b : ∀ l ≤ p, l < t + ∑ i, (initialSegment n l \ G i).card) :
      (∀ l ≤ p, l < t + ∑ i, (initialSegment n l \ f (G i)).card) ∧
      t + ∑ i, (M \ G i).card = p+1 ∧
      ∀ i, (G i).card = (f (G i)).card := by
    have h' (l) (hl : l ≤ p) := sum_le_sum (s := univ) fun i _ => mono (G i) l hl
    have bad (l) (hl : l ≤ p) : l < t + ∑ i, (initialSegment n l \ f (G i)).card :=
      (b l hl).trans_le (Nat.add_le_add_left (h' l hl) _)
    have eq := total (fun i => f (G i)) ⟨fun i => close _ (g i),bad⟩
    have h1 := h' p le_rfl
    have h2 := b p le_rfl
    refine ⟨bad,by unfold M; omega,?_⟩
    intro i
    have hx : (M \ G i).card = (M \ f (G i)).card := by
      refine (mono _ p le_rfl).eq_of_not_lt ?_
      intro h
      have := sum_lt_sum (fun j _ => mono (G j) p le_rfl) ⟨i,mem_univ _,h⟩
      omega
    have h3 : f (G i) ⊆ M := (fit _ (close _ (g i))).1
    have h4 := (fits _ (g i)).1
    rw [card_sdiff_of_subset h3,card_sdiff_of_subset h4] at hx
    have := card_le_card h3
    have := card_le_card h4
    omega
  have piv (X) (hx : X ∈ P U) : f X ∈ P T ∧ X.card = (f X).card := by
    obtain ⟨G,⟨hg,hb⟩,i,rfl⟩ := (hP U X).mp hx
    obtain ⟨b,_,hc⟩ := send G hg hb
    exact ⟨(hP T _).mpr ⟨fun j => f (G j),⟨fun j => close _ (hg j),b⟩,i,rfl⟩,hc i⟩
  have okU : ok U := (hok U).mpr ⟨fits,fun G h => (send G h.1 h.2).2.1,
    fun X hx => (piv X hx).2.trans_lt (cost _ (piv X hx).1)⟩
  have le := best U okU
  unfold U at le
  rw [sum_insert hn] at le
  have eq : (∑ X ∈ T, if X ∈ P U then (n-(p+1)).choose (k-X.card-1)
      else (n-p).choose (k-X.card)) =
      ∑ X ∈ T, if X ∈ P T then (n-(p+1)).choose (k-X.card-1) else (n-p).choose (k-X.card) := by
    refine sum_congr rfl fun X hx => ?_
    have h : X ∈ P U ↔ X ∈ P T := by
      constructor
      · intro h
        have ne : X ≠ D := fun e => hn (e ▸ hx)
        simpa only [f,if_neg ne] using (piv X h).1
      · intro h
        obtain ⟨G,⟨g,b⟩,i,rfl⟩ := (hP T X).mp h
        exact (hP U _).mpr ⟨G,⟨fun j => mem_insert_of_mem (g j),b⟩,i,rfl⟩
    simp only [h]
  unfold U at eq
  rw [eq] at le
  have hD : k-D.card ≤ n-p := (fits D (mem_insert_self _ _)).2.2
  have hpos : 0 < (if D ∈ P U then (n-(p+1)).choose (k-D.card-1)
      else (n-p).choose (k-D.card)) := by
    split <;> apply Nat.choose_pos <;> omega
  unfold U at hpos
  omega

/-- Local record test at a common pivot rank. The previous optimum is a
comparison over arbitrary traces on one fewer point. -/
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
  ∀ T P : Finset (Finset (Fin n)),
  let E := fun G => (∀ i, G i ∈ T) ∧ bad G
  let w := ∑ A ∈ T, if A ∈ P then q.choose (x A-1) else (q+1).choose (x A)
  (∀ A ∈ T, A ⊆ M ∧ A.card ≤ k ∧ x A ≤ n-p) →
  (∀ A ∈ T, ∀ D ⊆ M, D.card ≤ k →
    (∀ l ≤ p, (initialSegment n l \ D).card ≤ (initialSegment n l \ A).card) → D ∈ T) →
  (∀ G, E G → t + ∑ i, a (G i) = p+1) →
  (∀ A, A ∈ P ↔ ∃ G, E G ∧ ∃ i, G i = A) →
  P.Nonempty → (∀ A ∈ P, 1 ≤ x A ∧ 1 ≤ a A) →
  (∀ I ⊆ P, ∀ J ⊆ P, Disjoint I J → J.Nonempty →
    (∀ G, E G → (∃ i, G i ∈ I) → ∃ i, G i ∈ J) →
    (∑ A ∈ I, q.choose (x A)) < ∑ A ∈ J, q.choose (x A-1)) →
  (∀ A ∈ P, r * a A = p+1-t) →
  (∀ U : Finset (Finset (Fin n)), (∀ A ∈ U, A ⊆ M ∧ A.card ≤ k) →
    (∀ G, (∀ i, G i ∈ U) → ¬bad G) → (∑ A ∈ U, (q+1).choose (x A)) < w) →
  ∃ s ≤ min (k-t) ((n-t)/r), p+1 = t+r*s ∧ w ≤ (H n k s (initialSegment n (t+r*s))).card

/-- The crossing case. Only pairs with too few tail positions to accommodate
both demands can obstruct the rank comparison. -/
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
  ∀ T P : Finset (Finset (Fin n)),
  let E := fun G => (∀ i, G i ∈ T) ∧ bad G
  let w := ∑ A ∈ T, if A ∈ P then q.choose (x A-1) else (q+1).choose (x A)
  (∀ A ∈ T, A ⊆ M ∧ A.card ≤ k ∧ x A ≤ n-p) →
  (∀ A ∈ T, ∀ D ⊆ M, D.card ≤ k →
    (∀ l ≤ p, (initialSegment n l \ D).card ≤ (initialSegment n l \ A).card) → D ∈ T) →
  (∀ G, E G → t + ∑ i, a (G i) = p+1) →
  (∀ A, A ∈ P ↔ ∃ G, E G ∧ ∃ i, G i = A) →
  P.Nonempty → (∀ A ∈ P, 1 ≤ x A ∧ 1 ≤ a A) →
  (∀ I ⊆ P, ∀ J ⊆ P, Disjoint I J → J.Nonempty →
    (∀ G, E G → (∃ i, G i ∈ I) → ∃ i, G i ∈ J) →
    (∑ A ∈ I, q.choose (x A)) < ∑ A ∈ J, q.choose (x A-1)) →
  n+t+r-2 ≤ 2*k →
  (∃ G, E G ∧ ∃ i j, p+1-t < r * a (G i) ∧ r * a (G j) < p+1-t ∧
    q+1 < x (G i) + x (G j)) →
  (∀ U : Finset (Finset (Fin n)), (∀ A ∈ U, A ⊆ M ∧ A.card ≤ k) →
    (∀ G, (∀ i, G i ∈ U) → ¬bad G) → (∑ A ∈ U, (q+1).choose (x A)) < w) →
  ∃ s ≤ min (k-t) ((n-t)/r), p+1 ≤ t+r*s ∧ w ≤ (H n k s (initialSegment n (t+r*s))).card

/- At a first violation, use as few traces as possible. The two tests need
only be applied to a strict record over all shorter-prefix families. -/
set_option maxHeartbeats 1600000 in
lemma record_step (balanced : H1) (crossing : H2)
    {n r t p k : ℕ} (hr : 3 ≤ r) (ht : 2 ≤ t) (hk : t+r ≤ k)
    (hd : r*k ≤ (r-1)*n)
    (hbig : (n-t).choose (k-t) < k.choose (t+(r-2)) * (n-(t+(r-2))).choose (k-(t+(r-2))))
    (hm : t+r ≤ p) (hp : p < n)
    (F : Finset (Finset (Fin n))) (hu : F ⊆ powersetCard k (univ : Finset (Fin n)))
    (hc : ∀ G : Fin r → Finset (Fin n), (∀ i, G i ∈ F) →
        ∃ l ≤ p+1, t + ∑ i, (initialSegment n l \ G i).card ≤ l)
    (ih : ∀ D ⊆ powersetCard k (univ : Finset (Fin n)),
      (∀ G : Fin r → Finset (Fin n), (∀ i, G i ∈ D) →
        ∃ l ≤ p, t + ∑ i, (initialSegment n l \ G i).card ≤ l) →
      D.card ≤ (range (min (k-t) ((n-t)/r)+1)).sup
        (fun i => (H n k i (initialSegment n (t+r*i))).card)) :
    F.card ≤ (range (min (k-t) ((n-t)/r)+1)).sup
      (fun i => (H n k i (initialSegment n (t+r*i))).card) := by
  classical
  let cap := (range (min (k-t) ((n-t)/r)+1)).sup
      (fun i => (H n k i (initialSegment n (t+r*i))).card)
  let M := initialSegment n p
  let q := n-(p+1)
  have qeq : n-p = q+1 := by unfold q; omega
  let x := fun A : Finset (Fin n) => k-A.card
  let a := fun A : Finset (Fin n) => (M \ A).card
  let B := fun G : Fin r → Finset (Fin n) =>
    ∀ l ≤ p, l < t + ∑ i, (initialSegment n l \ G i).card
  let E := fun (T : Finset (Finset (Fin n))) (G : Fin r → Finset (Fin n)) =>
    (∀ i, G i ∈ T) ∧ B G
  let P := fun T => (univ : Finset (Finset (Fin n))).filter fun A =>
      ∃ G, E T G ∧ ∃ i, G i = A
  have hP (U A) : A ∈ P U ↔ ∃ G, E U G ∧ ∃ i, G i = A := by
    simp only [P,mem_filter,mem_univ,true_and]
  let W := fun T => ∑ A ∈ T, if A ∈ P T then q.choose (x A-1) else (q+1).choose (x A)
  obtain ⟨S,hS,hsum,hcost,hcard⟩ := projection hp F hu hc B (fun _ => Iff.rfl) P hP
  rw [qeq] at hcard
  change F.card ≤ W S at hcard
  change F.card ≤ cap
  by_contra! hf
  let ok := fun T => (∀ A ∈ T, A ⊆ M ∧ A.card ≤ k ∧ x A ≤ n-p) ∧
    (∀ G, E T G → t + ∑ i, a (G i) = p+1) ∧ (∀ A ∈ P T, A.card < k)
  have sub : ∀ U T, U ⊆ T → ok T → ok U := by
    rintro U T hh ⟨f,g,c⟩
    refine ⟨fun A h => f A (hh h),fun G h => g G ⟨fun i => hh (h.1 i),h.2⟩,?_⟩
    intro A ha
    obtain ⟨G,⟨hg,hb⟩,hj⟩ := (hP U A).mp ha
    exact c A ((hP T A).mpr ⟨G,⟨fun i => hh (hg i),hb⟩,hj⟩)
  have hs : ok S := ⟨hS,fun G h => hsum G h.1 h.2,hcost⟩
  obtain ⟨T,hT,hbest,hmin'⟩ := choose_best ok W sub S hs
  have hw : cap < W T := hf.trans_le (hcard.trans (hbest S hs))
  have hsat := saturated (r := r) (t := t) (k := k) hp P hP ok (fun _ => Iff.rfl) T hT
    (by rw [qeq]; exact hbest)
  obtain ⟨ht',htot,hx⟩ := hT
  have hpos (A) (h : A ∈ P T) : 1 ≤ x A := by
    have := hx A h
    unfold x
    omega
  have hpos' (G) (h : E T G) := positive_row (by omega : t ≤ p) T (E T)
    (fun _ => Iff.rfl) htot G h
  have pos (A) (h : A ∈ P T) : 1 ≤ x A ∧ 1 ≤ a A := by
    obtain ⟨G,hg,i,rfl⟩ := (hP T A).mp h
    exact ⟨hpos _ h,hpos' G hg i⟩
  have record (U : Finset (Finset (Fin n))) (hU : ∀ A ∈ U, A ⊆ M ∧ A.card ≤ k)
      (early : ∀ G, (∀ i, G i ∈ U) → ¬ B G) :
      (∑ A ∈ U, (q+1).choose (x A)) < W T := by
    have h' (G : Fin r → Finset (Fin n)) (h : ∀ i, G i ∈ U) : ∃ l ≤ p, t + ∑ i, (initialSegment n l \ G i).card ≤ l := by
      by_contra! hn
      exact early G h hn
    obtain ⟨D,hD,ok,eq⟩ := lift_prefix hp.le U hU h'
    rw [qeq] at eq
    exact lt_of_le_of_lt (eq.le.trans (ih D hD ok)) hw
  have hne : (P T).Nonempty := by
    by_contra he
    have early (G : Fin r → Finset (Fin n)) (hg : ∀ i, G i ∈ T) (b : B G) : False :=
      he ⟨_,(hP T _).mpr ⟨G,⟨hg,b⟩,⟨0,by omega⟩,rfl⟩⟩
    have h := record T (fun A ha => ⟨(ht' A ha).1,(ht' A ha).2.1⟩) early
    simp [W,not_nonempty_iff_eq_empty.mp he] at h
  have ex := exchange T B P x q hP hpos hmin'
  have tot (G) (h : E T G) : (∑ i, a (G i)) = p+1-t := by have := htot G h; omega
  have finish (s) (hs : s ≤ min (k-t) ((n-t)/r))
      (hv : W T ≤ (H n k s (initialSegment n (t+r*s))).card) : False :=
    hw.not_ge (hv.trans (le_sup (f := fun i => (H n k i (initialSegment n (t+r*i))).card)
        (mem_range.mpr (Nat.lt_succ_of_le hs))))
  rcases opposite_prices (P T) (E T) a x (p+1-t) q (hP T) hpos tot ex with he|he
  · obtain ⟨s,hs,_,hv⟩ := balanced r t k n p hr ht hk hd hbig hm hp T (P T)
      ht' hsat htot (hP T) hne pos ex he record
    exact finish s hs hv
  · obtain ⟨G,hg,i,j,hi,hj,pr⟩ := he
    have hj' : j ≠ i := by rintro rfl; omega
    have dens := dense_pair hp G (fun z => (ht' _ (hg.1 z)).1)
      (fun z => (ht' _ (hg.1 z)).2.1) (htot G hg) (hpos' G hg) i j hj' pr
    obtain ⟨s,hs,_,hv⟩ := crossing r t k n p hr ht hk hd hbig hm hp T (P T)
      ht' hsat htot (hP T) hne pos ex dens ⟨G,hg,i,j,hi,hj,pr⟩ record
    exact finish s hs hv

theorem main : H1 → H2 → type_of% @OMA.S_uniform_rwise_t_intersection_extremal.main := by
  intro balanced crossing r t k n hr ht htk hd F hu hi
  have z : (H n k 0 (initialSegment n t)).card ≤
      (range (min (k-t) ((n-t)/r)+1)).sup
        (fun i => (H n k i (initialSegment n (t+r*i))).card) := by
    simpa only [Nat.mul_zero,Nat.add_zero] using
      (le_sup (s := range (min (k-t) ((n-t)/r)+1))
        (f := fun i => (H n k i (initialSegment n (t+r*i))).card)
        (mem_range.mpr (Nat.succ_pos _)))
  by_cases hone : t = 1
  · subst t
    exact (frankl_one hr htk hd F hu hi).trans z
  have hn : t ≤ n := by
    by_contra! h
    have h' := Nat.mul_lt_mul_of_pos_left (by omega : n < k) (by omega : 0 < r)
    have h'' := Nat.mul_le_mul_right n (Nat.sub_le r 1)
    omega
  by_cases hbig : (n-t).choose (k-t) < k.choose (t+(r-2)) * (n-(t+(r-2))).choose (k-(t+(r-2)))
  case neg => exact (sparse hr htk hn F hu hi (le_of_not_gt hbig)).trans z
  obtain ⟨C,eq,hk,hc,hs⟩ := compress_uniform F hu hi
  rw [← eq]
  suffices aux : ∀ m ≤ n, ∀ D ⊆ powersetCard k (univ : Finset (Fin n)),
      (∀ G : Fin r → Finset (Fin n), (∀ i, G i ∈ D) →
        ∃ l ≤ m, t + ∑ i, (initialSegment n l \ G i).card ≤ l) →
      D.card ≤ (range (min (k-t) ((n-t)/r)+1)).sup
        (fun i => (H n k i (initialSegment n (t+r*i))).card) from
    aux n le_rfl C hk (PrefixWitness.witness hc hs)
  intro m
  induction m with
  | zero =>
    intro hm D hD h
    exact first_two hr hD hm h (Or.inl (Nat.zero_le _))
  | succ p ih =>
    intro hm D hD h
    by_cases small : p+1 ≤ t+r ∨ k < t+r
    · exact first_two hr hD hm h small
    push Not at small
    exact record_step balanced crossing hr (by omega) small.2 hd hbig (by omega) hm D hD h
      (ih (by omega))

end OMA.R_uniform_rwise_t_intersection_extremal_R2
