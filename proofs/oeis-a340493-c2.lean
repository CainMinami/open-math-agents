import OMAStatements.S_oeis_a340493_c2

open OMA.S_oeis_a340493_c2
open scoped Classical

namespace A340493

variable {n k : ℕ} {r q : Parts}

def Positive (s : Parts) := ∀ x ∈ s, 0 < x

lemma row : r ∈ rows n ↔ Positive r ∧ r.sum = n := by
  constructor
  · intro h
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp h
    exact ⟨fun _ hx => x.parts_pos hx, x.parts_sum⟩
  · rintro ⟨hp, hs⟩
    exact Finset.mem_image.mpr ⟨⟨r, fun {x} hx => hp x hx, hs⟩, Finset.mem_univ _, rfl⟩

lemma col : q ∈ cols n ↔ Positive q ∧ q.sum < n := by
  simp only [cols, Finset.mem_biUnion, Finset.mem_range, row]
  constructor
  · rintro ⟨j,h,hp,rfl⟩
    exact ⟨hp,h⟩
  · rintro ⟨hp,h⟩
    exact ⟨_,h,hp,rfl⟩

lemma rowCard (m : ℕ) : (rows m).card = p m := by
  unfold rows p
  rw [Finset.card_image_of_injective _ (fun _ _ h => Nat.Partition.ext h),
    Finset.card_univ]

lemma size (m : ℕ) : (cells m).card = area m := by
  have hd : (↑(Finset.range m) : Set ℕ).PairwiseDisjoint rows := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro x hi hj
    exact hij ((row.mp hi).2.symm.trans (row.mp hj).2)
  simp only [cells, area, cols, Finset.card_product, Finset.card_biUnion hd, rowCard]

lemma padInj : Function.Injective pad := by
  intro a b h
  change ({1} : Parts) + a = {1} + b at h
  exact add_left_cancel h

lemma positivePad (hp : Positive q) : Positive (pad q) := by
  intro x hx
  rcases Multiset.mem_cons.mp hx with h | h
  · omega
  · exact hp x h

lemma oldCol (h : q ∈ cols (n-1)) : pad q ∈ cols n := by
  obtain ⟨hp,hs⟩ := col.mp h
  apply col.mpr
  refine ⟨positivePad hp, ?_⟩
  simp only [pad, Multiset.sum_cons]
  omega

lemma sectionSize (hn : 1 ≤ n) : a n = (sectionCells n).card := by
  have hi : Function.Injective (fun x : Parts × Parts => (pad x.1, pad x.2)) := by
    intro x y h
    exact Prod.ext (padInj (congrArg Prod.fst h)) (padInj (congrArg Prod.snd h))
  have hs : (cells (n-1)).image (fun x => (pad x.1, pad x.2)) ⊆ cells n := by
    intro x hx
    obtain ⟨⟨s,t⟩,hst,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hr,hc⟩ := Finset.mem_product.mp hst
    obtain ⟨hp,he⟩ := row.mp hr
    apply Finset.mem_product.mpr
    refine ⟨row.mpr ⟨positivePad hp, ?_⟩, oldCol hc⟩
    change (pad s).sum = n
    rw [pad, Multiset.sum_cons, he]
    omega
  rw [sectionCells, Finset.card_sdiff_of_subset hs,
    Finset.card_image_of_injective _ hi, size, size, a]

lemma labels (hk : 1 ≤ k) (hkn : k ≤ n) :
    ((cols n).filter fun q => n - q.sum = k).card = p (n-k) := by
  have he : ((cols n).filter fun q => n - q.sum = k) = rows (n-k) := by
    ext x
    simp only [Finset.mem_filter, col, row]
    constructor
    · rintro ⟨⟨hp,hs⟩,h⟩
      exact ⟨hp, by omega⟩
    · rintro ⟨hp,hs⟩
      exact ⟨⟨hp, by omega⟩, by omega⟩
  rw [he, rowCard]

lemma triangle (hk : 1 ≤ k) (hkn : k ≤ n) :
    ((fresh n).filter fun q => n - q.sum = k).card = block n k := by
  let f (i : ℕ) := (cols i).filter fun x => i - x.sum = k
  have he : ((fresh n).filter fun q => n - q.sum = k) =
      f n \ (f (n-1)).image pad := by
    ext x
    simp only [fresh, f, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_image]
    constructor
    · rintro ⟨⟨hx,ho⟩,hl⟩
      exact ⟨⟨hx,hl⟩, fun ⟨y,hy,h⟩ => ho ⟨y,hy.1,h⟩⟩
    · rintro ⟨⟨hx,hl⟩,ho⟩
      refine ⟨⟨hx, ?_⟩,hl⟩
      rintro ⟨y,hy,rfl⟩
      rw [pad, Multiset.sum_cons] at hl
      exact ho ⟨y,⟨hy,by omega⟩,rfl⟩
  have hs : (f (n-1)).image pad ⊆ f n := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hc,hl⟩ := Finset.mem_filter.mp hy
    apply Finset.mem_filter.mpr
    refine ⟨oldCol hc, ?_⟩
    rw [pad, Multiset.sum_cons]
    omega
  rw [he, Finset.card_sdiff_of_subset hs, Finset.card_image_of_injective _ padInj]
  unfold f
  rw [labels hk hkn, block]
  split
  · next h =>
      have hem : ((cols (n-1)).filter fun q => n-1-q.sum = k) = ∅ := by
        ext x
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
        omega
      rw [hem, Finset.card_empty, Nat.sub_zero, h, Nat.sub_self]
  · rw [labels hk (show k ≤ n-1 by omega), show n-1-k = n-k-1 by omega]

lemma preserved (d : ℕ) : entry (pad r) (pad q) d ↔ entry r q d := by
  unfold entry
  simp only [pad, Multiset.cons_add]
  exact ⟨fun ⟨i,hi,h⟩ => ⟨i,hi,padInj h⟩,
    fun ⟨i,hi,h⟩ => ⟨i,hi,congrArg pad h⟩⟩

lemma unique {d e : ℕ} (hd : entry r q d) (he : entry r q e) : d = e := by
  obtain ⟨i,hi,hr⟩ := hd
  obtain ⟨j,_,hs⟩ := he
  have h := add_left_cancel (hr.symm.trans hs)
  have hm : d ∈ Multiset.replicate i d := Multiset.mem_replicate.mpr ⟨hi.ne',rfl⟩
  rw [h] at hm
  exact (Multiset.mem_replicate.mp hm).2

lemma total (q : Parts) (i d : ℕ) :
    (q + Multiset.replicate i d).sum = q.sum + i * d := by
  rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul]

lemma rowEntries (hr : r ∈ rows n) (d : ℕ) :
    ((cols n).filter fun q => entry r q d).card = r.count d := by
  obtain ⟨hp,hs⟩ := row.mp hr
  let f (i : ℕ) := r - Multiset.replicate i d
  have restore (i : ℕ) (hi : i ∈ Finset.Icc 1 (r.count d)) :
      f i + Multiset.replicate i d = r := by
    apply tsub_add_cancel_of_le
    apply Multiset.le_iff_count.mpr
    intro x
    by_cases h : x = d
    · subst x
      rw [Multiset.count_replicate_self]
      exact (Finset.mem_Icc.mp hi).2
    · have hx : x ∉ Multiset.replicate i d := by simp [Multiset.mem_replicate, h]
      rw [Multiset.count_eq_zero_of_notMem hx]
      exact Nat.zero_le _
  have hc : (Finset.Icc 1 (r.count d)).card = r.count d := by
    rw [Nat.card_Icc]
    omega
  refine (Finset.card_bij (s := Finset.Icc 1 (r.count d))
    (t := (cols n).filter fun q => entry r q d) (fun i _ => f i) ?_ ?_ ?_).symm.trans hc
  · intro i hi
    have h := restore i hi
    have hi' : 0 < i := (Finset.mem_Icc.mp hi).1
    refine Finset.mem_filter.mpr ⟨col.mpr ⟨?_,?_⟩, i, hi', h.symm⟩
    · intro x hx
      apply hp x
      rw [← h]
      exact Multiset.mem_add.mpr (.inl hx)
    · have hd : 0 < d := by
        apply hp d
        rw [← h]
        exact Multiset.mem_add.mpr (.inr (Multiset.mem_replicate.mpr ⟨hi'.ne',rfl⟩))
      rw [← h, total] at hs
      exact hs ▸ (by have := Nat.mul_pos hi' hd; omega)
  · intro i hi j hj he
    have h := (restore i hi).trans (restore j hj).symm
    rw [he] at h
    simpa using congrArg Multiset.card (add_left_cancel h)
  · intro x hx
    obtain ⟨_,i,hi,h⟩ := Finset.mem_filter.mp hx
    refine ⟨i,Finset.mem_Icc.mpr ⟨hi,?_⟩,?_⟩
    · rw [h, Multiset.count_add, Multiset.count_replicate_self]
      omega
    · unfold f
      rw [h, add_tsub_cancel_right]

lemma colEntries (hq : q ∈ cols n) (d : ℕ) :
    ((rows n).filter fun r => entry r q d).card =
      if d ∈ (n - q.sum).divisors then 1 else 0 := by
  obtain ⟨hp,hs⟩ := col.mp hq
  split
  · next h =>
      obtain ⟨⟨i,he⟩,hne⟩ := Nat.mem_divisors.mp h
      rw [mul_comm] at he
      have hi : 0 < i := Nat.pos_of_ne_zero (fun h => hne (by simp [he,h]))
      have hd : 0 < d := Nat.pos_of_ne_zero (fun h => hne (by simp [he,h]))
      apply Finset.card_eq_one.mpr
      refine ⟨q + Multiset.replicate i d, ?_⟩
      ext x
      rw [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hr,j,hj,rfl⟩
        have ht := (row.mp hr).2
        rw [total] at ht
        have hij : j = i := Nat.eq_of_mul_eq_mul_right hd (by omega)
        rw [hij]
      · rintro rfl
        refine ⟨row.mpr ⟨?_,?_⟩, i, hi, rfl⟩
        · intro x hx
          rcases Multiset.mem_add.mp hx with h | h
          · exact hp x h
          · rw [(Multiset.mem_replicate.mp h).2]
            exact hd
        · rw [total]
          omega
  · next h =>
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨hr,i,_,rfl⟩ := Finset.mem_filter.mp hx
      have ht := (row.mp hr).2
      rw [total] at ht
      apply h
      exact Nat.mem_divisors.mpr ⟨⟨i, by rw [mul_comm]; omega⟩, by omega⟩

end A340493

open A340493 in
theorem OMA.solution : type_of% @OMA.S_oeis_a340493_c2.main := by
  intro n hn
  refine ⟨fun _ hk hkn => triangle hk hkn, fun _ _ _ _ d => preserved d, ?_, sectionSize hn⟩
  exact ⟨fun _ _ _ _ _ _ => A340493.unique, fun _ h => rowEntries h, fun _ h => colEntries h⟩
