import OMAReductions.R_opg_limiting_subsequence_sums_in_z_n_x_z_n_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1

-- Credit: @Qwert-ly

/-!
For prime modulus, take successive differences of the point mass at zero.
The resulting weights annihilate all products of fewer affine factors than
there are terms. Isolating a point in one column of their support gives
a lower bound on the size of that column in terms of the number of columns.

For every modulus, count translates of distinct kernel sums in separate
fibers of an additive map. Only composites failing this count for every
map and every kernel subsequence remain. Split them by divisibility by two
and four.
-/

namespace OMA.R_opg_limiting_subsequence_sums_in_z_n_x_z_n_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1

open OMA.S_opg_limiting_subsequence_sums_in_z_n_x_z_n
open Finset

section Differences

variable {G K : Type} [AddCommGroup G] [Field K]

/- Degree strictly below d, expressed by vanishing of all d-fold differences. -/
private def below : ℕ → (G → K) → Prop
  | 0, f => ∀ x, f x = 0
  | d + 1, f => ∀ v : G, below d (fun x => f x - f (x + v))

private theorem below_zero (d : ℕ) : below d (fun _ : G => (0 : K)) := by
  induction d with
  | zero => rw [below]; exact fun _ => rfl
  | succ d ih =>
    rw [below]
    intro _
    simp only [sub_self]
    exact ih

private theorem below_linear {d : ℕ} (f g : G → K) (hf : below d f) (hg : below d g)
    (c : K) : below d (fun x => f x + c * g x) := by
  induction d generalizing f g with
  | zero =>
    rw [below] at hf hg ⊢
    intro x
    change f x + c * g x = 0
    rw [hf x, hg x, mul_zero, add_zero]
  | succ d ih =>
    rw [below] at hf hg ⊢
    intro v
    have he : (fun x => f x + c * g x - (f (x + v) + c * g (x + v))) =
        (fun x => (f x - f (x + v)) + c * (g x - g (x + v))) := by
      funext x
      ring
    change below d (fun x => f x + c * g x - (f (x + v) + c * g (x + v)))
    rw [he]
    exact ih _ _ (hf v) (hg v)

private theorem below_affine {d : ℕ} (f A : G → K) (hf : below d f)
    (hA : ∀ v : G, ∃ c : K, ∀ x : G, A (x + v) = A x + c) :
    below (d + 1) (fun x => A x * f x) := by
  induction d generalizing f A with
  | zero =>
    rw [below] at hf
    rw [below]
    intro v
    rw [below]
    intro x
    change A x * f x - A (x + v) * f (x + v) = 0
    rw [hf x, hf (x + v), mul_zero, mul_zero, sub_self]
  | succ d ih =>
    rw [below]
    intro v
    obtain ⟨c, hc⟩ := hA v
    have he : (fun x => A x * f x - A (x + v) * f (x + v)) =
        (fun x => A (x + v) * (f x - f (x + v)) + (-c) * f x) := by
      funext x
      rw [hc x]
      ring
    change below (d + 1) (fun x => A x * f x - A (x + v) * f (x + v))
    rw [he]
    refine below_linear (fun x => A (x + v) * (f x - f (x + v))) f ?_ hf (-c)
    have hd : below d (fun x => f x - f (x + v)) := by
      rw [below] at hf
      exact hf v
    refine ih _ (fun x => A (x + v)) hd ?_
    intro u
    obtain ⟨b, hb⟩ := hA u
    refine ⟨b, fun x => ?_⟩
    change A (x + u + v) = A (x + v) + b
    rw [add_right_comm x u v, hb]

private theorem below_prod {ι : Type} (s : Finset ι) (A : ι → G → K)
    (hA : ∀ (i : ι) (v : G), ∃ c : K, ∀ x : G, A i (x + v) = A i x + c)
    {d : ℕ} {f : G → K} (hf : below d f) :
    below (d + s.card) (fun x => (∏ i ∈ s, A i x) * f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [card_empty, Nat.add_zero, prod_empty, one_mul] using hf
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi, ← Nat.add_assoc]
    simp only [prod_insert hi, mul_assoc]
    exact below_affine _ (A i) ih (hA i)

private theorem grid_degree {ι : Type} (s : Finset K) (t : Finset ι) (b : ι → K)
    {d : ℕ} (hd : s.card + t.card < d) :
    below d (fun x : K × K =>
      (∏ i ∈ s, (x.1 - i)) * ∏ j ∈ t, (x.2 - b j)) := by
  let r := d - (s.card + t.card)
  have hr : 0 < r := by unfold r; omega
  have h : below r (fun _ : K × K => (1 : K)) := by
    rw [show r = (r - 1) + 1 by omega, below]
    intro _
    simp only [sub_self]
    exact below_zero _
  have ht := below_prod t (fun j (x : K × K) => x.2 - b j)
    (fun j v => ⟨v.2, fun x => by change x.2 + v.2 - b j = _; ring⟩) h
  have hs := below_prod s (fun i (x : K × K) => x.1 - i)
    (fun i v => ⟨v.1, fun x => by change x.1 + v.1 - i = _; ring⟩) ht
  rw [show r + t.card + s.card = d by unfold r; omega] at hs
  simpa only [mul_one] using hs

private theorem extend_sum {ℓ : ℕ} (a : Fin ℓ → G) {s t : Finset (Fin ℓ)}
    {i : Fin ℓ} (hi : i ∉ s) (ht : t ⊆ s) {x : G} (hx : ∑ j ∈ t, a j = x - a i) :
    ∑ j ∈ insert i t, a j = x := by
  have hit : i ∉ t := fun h => hi (ht h)
  rw [sum_insert hit, hx, add_comm, sub_add_cancel]

private theorem sum_mem_with_zero [DecidableEq G] {ℓ : ℕ} (a : Fin ℓ → G)
    (s : Finset (Fin ℓ)) : ∑ i ∈ s, a i ∈ insert 0 (subseqSums a) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · rw [sum_empty]
    exact mem_insert_self _ _
  · exact mem_insert_of_mem (mem_image.mpr
      ⟨s, mem_filter.mpr ⟨mem_powerset.mpr (subset_univ s), hs⟩, rfl⟩)

/- Inserting i subtracts a translate. At zero that translate vanishes since
a representation of -a i by earlier terms would make a nonempty zero sum. -/
private theorem weights [Fintype G] [DecidableEq G] {ℓ : ℕ} (a : Fin ℓ → G)
    (ha : 0 ∉ subseqSums a) (s : Finset (Fin ℓ)) :
    ∃ w : G → K, w 0 = 1 ∧
      (∀ x, w x ≠ 0 → ∃ t ⊆ s, ∑ j ∈ t, a j = x) ∧
      ∀ f : G → K, below s.card f → ∑ x, w x * f x = 0 := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun x => if x = 0 then 1 else 0, if_pos rfl, ?_, ?_⟩
    · intro x hx
      by_cases he : x = 0
      · exact ⟨∅, Subset.rfl, by rw [sum_empty, he]⟩
      · exact (hx (if_neg he)).elim
    · intro f hf
      rw [card_empty, below] at hf
      exact sum_eq_zero fun x _ => by rw [hf x, mul_zero]
  | @insert i s hi ih =>
    obtain ⟨w, hw, hs, hm⟩ := ih
    refine ⟨fun x => w x - w (x - a i), ?_, ?_, ?_⟩
    · have hz : w (0 - a i) = 0 := by
        by_contra h
        obtain ⟨t, ht, hx⟩ := hs _ h
        apply ha
        exact mem_image.mpr ⟨insert i t, mem_filter.mpr
          ⟨mem_powerset.mpr (subset_univ _), insert_nonempty _ _⟩, extend_sum a hi ht hx⟩
      change w 0 - w (0 - a i) = 1
      rw [hw, hz, sub_zero]
    · intro x hx
      by_cases h : w x = 0
      · have hn : w (x - a i) ≠ 0 := fun e => hx (sub_eq_zero.mpr (h.trans e.symm))
        obtain ⟨t, ht, he⟩ := hs _ hn
        exact ⟨insert i t, insert_subset_insert i ht, extend_sum a hi ht he⟩
      · obtain ⟨t, ht, he⟩ := hs x h
        exact ⟨t, Finset.Subset.trans ht (subset_insert i s), he⟩
    · intro f hf
      rw [card_insert_of_notMem hi, below] at hf
      have shift : (∑ x, w (x - a i) * f x) = ∑ x, w x * f (x + a i) := by
        refine Fintype.sum_equiv (Equiv.subRight (a i)) _ _ ?_
        intro x
        rw [Equiv.subRight_apply, sub_add_cancel]
      simp only [sub_mul, sum_sub_distrib, shift]
      have h := hm _ (hf (a i))
      simp only [mul_sub, sum_sub_distrib] at h
      exact h

end Differences

section Support

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

/- Kill every other column, then every other point in the chosen column. -/
private theorem column_bound (S : Finset (K × K)) (w : K × K → K)
    (hs : ∀ x, x ∈ S ↔ w x ≠ 0) {d : ℕ}
    (hm : ∀ f : K × K → K, below d f → ∑ x, w x * f x = 0)
    (z : K × K) (hz : z ∈ S) :
    d + 2 ≤ (S.image Prod.fst).card + (S.filter fun x => x.1 = z.1).card := by
  let X := S.image Prod.fst
  let T := S.filter fun x => x.1 = z.1
  have hx : z.1 ∈ X := mem_image_of_mem Prod.fst hz
  have ht : z ∈ T := mem_filter.mpr ⟨hz, rfl⟩
  change d + 2 ≤ X.card + T.card
  by_contra h
  have hd : (X.erase z.1).card + (T.erase z).card < d := by
    have h₁ := card_erase_add_one hx
    have h₂ := card_erase_add_one ht
    omega
  let F := fun x : K × K =>
    (∏ i ∈ X.erase z.1, (x.1 - i)) * ∏ y ∈ T.erase z, (x.2 - y.2)
  have hn : F z ≠ 0 := by
    unfold F
    refine mul_ne_zero (prod_ne_zero_iff.mpr ?_) (prod_ne_zero_iff.mpr ?_)
    · intro i hi
      exact sub_ne_zero.mpr (mem_erase.mp hi).1.symm
    · intro y hy
      obtain ⟨hne, hyT⟩ := mem_erase.mp hy
      exact sub_ne_zero.mpr fun e => hne (Prod.ext (mem_filter.mp hyT).2 e.symm)
  have he : (∑ x, w x * F x) = w z * F z := by
    apply sum_eq_single_of_mem z (mem_univ _)
    intro x _ hne
    by_cases hxs : x ∈ S
    · suffices F x = 0 by rw [this, mul_zero]
      unfold F
      by_cases hcol : x.1 = z.1
      · have hm' : x ∈ T.erase z := mem_erase.mpr ⟨hne, mem_filter.mpr ⟨hxs, hcol⟩⟩
        exact mul_eq_zero_of_right _ (prod_eq_zero (f := fun y : K × K => x.2 - y.2) hm' (sub_self _))
      · have hm' : x.1 ∈ X.erase z.1 :=
          mem_erase.mpr ⟨hcol, mem_image_of_mem Prod.fst hxs⟩
        exact mul_eq_zero_of_left (prod_eq_zero (f := fun i : K => x.1 - i) hm' (sub_self _)) _
    · have hw : w x = 0 := Classical.byContradiction fun h' => hxs ((hs x).mpr h')
      rw [hw, zero_mul]
  have hzero := hm F (grid_degree _ _ Prod.snd hd)
  exact mul_ne_zero ((hs z).mp hz) hn (he.symm.trans hzero)

private theorem support_bound (S : Finset (K × K)) (w : K × K → K)
    (hs : ∀ x, x ∈ S ↔ w x ≠ 0) (hz : (0 : K × K) ∈ S)
    (hm : ∀ f : K × K → K, below (Fintype.card K + 1) f → ∑ x, w x * f x = 0) :
    Fintype.card K * 3 ≤ S.card := by
  let k := (S.image Prod.fst).card
  let p := Fintype.card K
  have hkp : k ≤ p := card_le_univ _
  have h3 : 3 ≤ k := by
    let T := S.filter fun x => x.1 = (0 : K × K).1
    have ht : T.card ≤ p := by
      have hinj : Set.InjOn Prod.snd (↑T : Set (K × K)) := by
        intro x hx y hy he
        exact Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) he
      rw [← card_image_of_injOn hinj]
      exact card_le_univ _
    have hb : p + 1 + 2 ≤ k + T.card := column_bound S w hs hm 0 hz
    omega
  calc
    p * 3 ≤ (p + 3 - k) * k := by
      obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le h3
      obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le hkp
      rw [show p + 3 - k = b + 3 by omega, hb, ha]
      calc
        (3 + a + b) * 3 ≤ (3 + a + b) * 3 + a * b := Nat.le_add_right _ _
        _ = _ := by ring
    _ ≤ S.card := by
      apply mul_card_image_le_card (f := Prod.fst)
      intro c hc
      obtain ⟨z, hzS, rfl⟩ := mem_image.mp hc
      have hb : p + 1 + 2 ≤ k + (S.filter fun x => x.1 = z.1).card :=
        column_bound S w hs hm z hzS
      omega

end Support

private theorem prime_bound {n : ℕ} (hp : n.Prime)
    (a : Fin (n - 1 + 2) → ZMod n × ZMod n) (ha : 0 ∉ subseqSums a) :
    n * 3 - 1 ≤ (subseqSums a).card := by
  let : Fact n.Prime := ⟨hp⟩
  let : NeZero n := ⟨hp.ne_zero⟩
  obtain ⟨w, hw, hs, hm⟩ := weights (K := ZMod n) a ha univ
  let S := univ.filter fun x => w x ≠ 0
  have hS : ∀ x, x ∈ S ↔ w x ≠ 0 := fun x =>
    ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨mem_univ x, h⟩⟩
  have hz : (0 : ZMod n × ZMod n) ∈ S := (hS 0).mpr (by rw [hw]; exact one_ne_zero)
  have hsub : S ⊆ insert 0 (subseqSums a) := by
    intro x hx
    obtain ⟨t, _, rfl⟩ := hs x ((hS x).mp hx)
    exact sum_mem_with_zero a t
  have he : (univ : Finset (Fin (n - 1 + 2))).card = Fintype.card (ZMod n) + 1 := by
    rw [card_univ, Fintype.card_fin, ZMod.card]
    have := hp.two_le
    omega
  rw [he] at hm
  have h := (support_bound S w hS hz hm).trans (card_le_card hsub)
  rw [ZMod.card, card_insert_of_notMem ha] at h
  omega

section Fibers

variable {G : Type} [AddCommGroup G] [DecidableEq G] {ℓ : ℕ}

/- At each insertion translate the old sums and adjoin zero. Zero-freeness
keeps the new point separate from the translate. -/
private theorem distinct_sums (a : Fin ℓ → G) (ha : 0 ∉ subseqSums a)
    (s : Finset (Fin ℓ)) :
    ∃ u : Finset G, u.card = s.card + 1 ∧ ∀ x ∈ u, ∃ t ⊆ s, ∑ i ∈ t, a i = x := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨{0}, by simp, ?_⟩
    intro x hx
    exact ⟨∅, Subset.rfl, by rw [sum_empty, mem_singleton.mp hx]⟩
  | @insert i s hi ih =>
    obtain ⟨u, hu, hs⟩ := ih
    let v := u.image fun x => a i + x
    have hv : ∀ x ∈ v, ∃ t ⊆ insert i s, t.Nonempty ∧ ∑ j ∈ t, a j = x := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
      obtain ⟨t, ht, rfl⟩ := hs y hy
      exact ⟨insert i t, insert_subset_insert i ht, insert_nonempty _ _,
        sum_insert (fun h => hi (ht h))⟩
    have hz : 0 ∉ v := by
      intro h
      obtain ⟨t, _, ht, he⟩ := hv 0 h
      exact ha (mem_image.mpr
        ⟨t, mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), ht⟩, he⟩)
    refine ⟨insert 0 v, ?_, ?_⟩
    · have hc : v.card = u.card :=
        card_image_of_injOn (f := fun x : G => a i + x) (fun _ _ _ _ h => add_left_cancel h)
      rw [card_insert_of_notMem hz, hc, hu, card_insert_of_notMem hi]
    · intro x hx
      rcases mem_insert.mp hx with rfl | h
      · exact ⟨∅, empty_subset _, sum_empty⟩
      · obtain ⟨t, ht, _, he⟩ := hv x h
        exact ⟨t, ht, he⟩

private theorem fiber_count {B : Type} [AddCommGroup B] [DecidableEq B]
    (a : Fin ℓ → G) (ha : 0 ∉ subseqSums a) (π : G →+ B)
    (s : Finset (Fin ℓ)) (hs : ∀ i ∈ s, π (a i) = 0) :
    (s.card + 1) * ((univ \ s).powerset.image fun t => π (∑ j ∈ t, a j)).card ≤
      (subseqSums a).card + 1 := by
  let S := insert 0 (subseqSums a)
  let T := (univ \ s).powerset.image fun t => π (∑ j ∈ t, a j)
  obtain ⟨u, hu, hrep⟩ := distinct_sums a ha s
  have hf : ∀ b ∈ T, s.card + 1 ≤ (S.filter fun x => π x = b).card := by
    intro b hb
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hb
    have hd : Disjoint s t := disjoint_of_subset_right (mem_powerset.mp ht) disjoint_sdiff
    rw [← hu]
    apply card_le_card_of_injOn (fun x : G => x + ∑ j ∈ t, a j)
    · intro x hx
      obtain ⟨r, hr, rfl⟩ := hrep x hx
      refine mem_filter.mpr ⟨?_, ?_⟩
      · dsimp only
        rw [← sum_union (disjoint_of_subset_left hr hd)]
        exact sum_mem_with_zero a _
      · dsimp only
        have he : π (∑ i ∈ r, a i) = 0 := by
          rw [map_sum]
          exact sum_eq_zero fun i hi => hs i (hr hi)
        rw [map_add, he, zero_add]
    · exact fun _ _ _ _ h => add_right_cancel h
  calc
    (s.card + 1) * T.card = ∑ _b ∈ T, (s.card + 1) := by
      rw [sum_const, Nat.nsmul_eq_mul, mul_comm]
    _ ≤ ∑ b ∈ T, (S.filter fun x => π x = b).card := sum_le_sum hf
    _ = (S.filter fun x => π x ∈ T).card := sum_card_fiberwise_eq_card_filter S T π
    _ ≤ S.card := card_filter_le _ _
    _ = _ := card_insert_of_notMem ha

end Fibers

def H1 : Prop :=
  ∀ n : ℕ, 378 < n → n ≤ 454 → ¬ n.Prime → 4 ∣ n →
    ∀ a : Fin (n - 1 + 2) → ZMod n × ZMod n, 0 ∉ subseqSums a →
      (∀ (π : (ZMod n × ZMod n) →+ ZMod n) (s : Finset (Fin (n - 1 + 2))),
        (∀ i ∈ s, π (a i) = 0) →
          (s.card + 1) * ((univ \ s).powerset.image fun t => π (∑ j ∈ t, a j)).card < n * 3) →
      n * 3 - 1 ≤ (subseqSums a).card

def H2 : Prop :=
  ∀ n : ℕ, 378 < n → n ≤ 454 → ¬ n.Prime → 2 ∣ n → ¬ 4 ∣ n →
    ∀ a : Fin (n - 1 + 2) → ZMod n × ZMod n, 0 ∉ subseqSums a →
      (∀ (π : (ZMod n × ZMod n) →+ ZMod n) (s : Finset (Fin (n - 1 + 2))),
        (∀ i ∈ s, π (a i) = 0) →
          (s.card + 1) * ((univ \ s).powerset.image fun t => π (∑ j ∈ t, a j)).card < n * 3) →
      n * 3 - 1 ≤ (subseqSums a).card

def H3 : Prop :=
  ∀ n : ℕ, 378 < n → n ≤ 454 → ¬ n.Prime → ¬ 2 ∣ n →
    ∀ a : Fin (n - 1 + 2) → ZMod n × ZMod n, 0 ∉ subseqSums a →
      (∀ (π : (ZMod n × ZMod n) →+ ZMod n) (s : Finset (Fin (n - 1 + 2))),
        (∀ i ∈ s, π (a i) = 0) →
          (s.card + 1) * ((univ \ s).powerset.image fun t => π (∑ j ∈ t, a j)).card < n * 3) →
      n * 3 - 1 ≤ (subseqSums a).card

theorem main : H1 → H2 → H3 → OMA.R_opg_limiting_subsequence_sums_in_z_n_x_z_n_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 h3 n hlo hhi a ha
  by_cases hp : n.Prime
  · exact prime_bound hp a ha
  by_contra h
  have small : ∀ (π : (ZMod n × ZMod n) →+ ZMod n) (s : Finset (Fin (n - 1 + 2))),
      (∀ i ∈ s, π (a i) = 0) →
        (s.card + 1) * ((univ \ s).powerset.image fun t => π (∑ j ∈ t, a j)).card < n * 3 := by
    intro π s hs
    exact lt_of_le_of_lt (fiber_count a ha π s hs) (by omega)
  by_cases h4 : 4 ∣ n
  · exact h (h1 n hlo hhi hp h4 a ha small)
  by_cases he : 2 ∣ n
  · exact h (h2 n hlo hhi hp he h4 a ha small)
  · exact h (h3 n hlo hhi hp he a ha small)

end OMA.R_opg_limiting_subsequence_sums_in_z_n_x_z_n_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
