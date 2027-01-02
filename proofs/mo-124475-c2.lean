import OMAStatements.S_mo_124475_c2

open Finset Matrix OMA.S_mo_124475_c2
namespace PollakGraph
variable {n : ℕ} {L : Mat n} {a p x y : V n} {m : ℤ}

lemma contact (h : Rooted L) (le : x ≤ y) {i} (eq : x i = y i) :
    L.mulVec y i ≤ L.mulVec x i := by
  simp only [Matrix.mulVec,dotProduct]
  apply Finset.sum_le_sum
  intro j _
  change L i j * y j ≤ L i j * x j
  by_cases e : i = j
  · subst j; rw [eq]
  exact mul_le_mul_of_nonpos_left (le j) (h.2.1 i j e)

def Good (L : Mat n) (p : V n) :=
  ∀ S : Finset (Fin n), S.Nonempty → ∃ i ∈ S, p i < cut L S i

lemma burns (g : Good L p) (S : Finset (Fin n)) : Fires L p S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with e | ne
    · subst S; exact .done
    obtain ⟨i, hi, r⟩ := g S ne
    let T := S.filter fun j => p j < cut L S j
    have ht : T.Nonempty := ⟨i, mem_filter.mpr ⟨hi,r⟩⟩
    obtain ⟨hj,hr⟩ := mem_filter.mp (T.min'_mem ht)
    exact .step _ hj hr (fun k hk hk' => T.min'_le k (mem_filter.mpr ⟨hk,hk'⟩))
      (ih _ (erase_ssubset hj))

lemma criterion {S : Finset (Fin n)} (h : Rooted L) (f : Fires L p S)
    (T : Finset (Fin n)) (ne : T.Nonempty) (sub : T ⊆ S) :
    ∃ i ∈ T, p i < cut L T i := by
  induction f with
  | done => simp_all
  | @step S i hi ready first rest ih =>
    by_cases ht : i ∈ T
    · refine ⟨i, ht, ready.trans_le (contact h (x := chips T) (y := chips S) ?_ ?_)⟩
      · intro j
        by_cases hj : j ∈ T
        · simp [chips,hj,sub hj]
        · simp [chips,hj]; split <;> omega
      · simp [chips,hi,ht]
    exact ih fun j hj => mem_erase.mpr ⟨by rintro rfl; contradiction, sub hj⟩

lemma peak (h : Rooted L) (pos : ∃ i, 0 < x i) :
    ∃ S : Finset (Fin n), S.Nonempty ∧ ∀ i ∈ S, cut L S i ≤ L.mulVec x i := by
  obtain ⟨j,hj⟩ := pos
  obtain ⟨k,_,hk⟩ := exists_max_image univ x ⟨j,mem_univ j⟩
  let S := univ.filter fun i => x i = x k
  have mem (i) : i ∈ S ↔ x i = x k := by simp [S]
  refine ⟨S, ⟨k,(mem k).mpr rfl⟩, ?_⟩
  intro i hi
  let b : V n := fun _ => x k - 1
  have bound : x ≤ b + chips S := by
    intro l
    have := hk l (mem_univ l)
    simp only [Pi.add_apply,b,chips,mem]
    split <;> omega
  have eq : x i = (b + chips S) i := by simp [b,chips,hi,(mem i).mp hi]
  have c := contact h bound eq
  rw [mulVec_add,Pi.add_apply] at c
  have nb : 0 ≤ L.mulVec b i := by
    change 0 ≤ ∑ l, L i l * (x k - 1)
    rw [← sum_mul]
    exact mul_nonneg (h.2.2.1 i) (by have := hk j (mem_univ j); omega)
  exact le_trans (le_add_of_nonneg_left nb) c

lemma comparison (h : Rooted L) (le : L.mulVec x ≤ L.mulVec y) : x ≤ y := by
  intro i
  by_contra! e
  obtain ⟨S,ne,b⟩ := peak h (x := x-y) ⟨i,sub_pos.mpr e⟩
  obtain ⟨j,hj,r⟩ := h.2.2.2 S ne
  have := r.trans_le (b j hj)
  rw [mulVec_sub,Pi.sub_apply] at this
  exact (le j).not_gt (sub_pos.mp this)

def Period (L : Mat n) (m : ℤ) := ∀ a : V n, ∃ z, L.mulVec z = m • a

lemma period_exists (h : Rooted L) :
    ∃ m : ℤ, 0 < m ∧ (∀ i, L i i < m) ∧ Period L m := by
  have d : L.det ≠ 0 := by
    intro e
    obtain ⟨v,hv,ev⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr e
    apply hv
    exact le_antisymm (comparison h (by simp [ev])) (comparison h (by simp [ev]))
  let b := (∑ i, |L i i|) + 1
  have bp : 0 < b := by unfold b; positivity
  refine ⟨L.det ^ 2 * b, by positivity, ?_, ?_⟩
  · intro i
    have u : |L i i| ≤ ∑ j, |L j j| :=
      single_le_sum (f := fun j => |L j j|) (fun j _ => abs_nonneg _) (mem_univ i)
    have v : 1 ≤ L.det ^ 2 := by have : 0 < L.det ^ 2 := (by positivity); omega
    exact lt_of_lt_of_le (show L i i < b by unfold b; have := le_abs_self (L i i); omega)
      (le_mul_of_one_le_left bp.le v)
  intro a
  refine ⟨L.adjugate.mulVec ((L.det * b) • a), ?_⟩
  rw [mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec, smul_smul, pow_two, mul_assoc]

lemma reduce (h : Rooted L) (hm : 0 < m) (per : Period L m) (ha : 0 ≤ a) :
    ∃ x, Parking L (a - L.mulVec x) := by
  obtain ⟨z,hz⟩ := per a
  have az : a ≤ L.mulVec z := by
    rw [hz]
    intro i
    change a i ≤ m * a i
    exact le_mul_of_one_le_left (ha i) (by omega)
  let P := fun k : ℤ => ∃ x, L.mulVec x ≤ a ∧ ∑ i, x i = k
  have bd : ∃ b, ∀ k, P k → k ≤ b := by
    refine ⟨∑ i, z i, ?_⟩
    rintro _ ⟨x,hx,rfl⟩
    exact sum_le_sum fun i _ => comparison h (hx.trans az) i
  obtain ⟨_,⟨x,hx,rfl⟩,mx⟩ := Int.exists_greatest_of_bdd bd
    ⟨_,0,by simpa using ha,rfl⟩
  refine ⟨x,sub_nonneg.mpr hx,burns ?_ _⟩
  intro S ne
  by_contra! bad
  have feas : L.mulVec (x + chips S) ≤ a := by
    rw [mulVec_add]
    intro i
    rw [Pi.add_apply]
    by_cases hi : i ∈ S
    · have bi := bad i hi
      rw [Pi.sub_apply] at bi
      exact add_comm (L.mulVec x i) _ ▸ (show L.mulVec (chips S) i + L.mulVec x i ≤ a i from
        le_sub_iff_add_le.mp bi)
    have c := contact h (x := 0) (y := chips S)
      (fun j => by simp [chips]; split <;> omega) (i := i) (by simp [chips,hi])
    simp only [mulVec_zero,Pi.zero_apply] at c
    exact (add_le_of_nonpos_right c).trans (hx i)
  have t := mx _ ⟨_,feas,rfl⟩
  apply t.not_gt
  obtain ⟨i,hi⟩ := ne
  exact sum_lt_sum (fun j _ => by simp [chips]; split <;> omega)
    ⟨i,mem_univ i,by simp [chips,hi]⟩

lemma maximal (h : Rooted L) (hp : Parking L p) (le : L.mulVec x ≤ p) : x ≤ 0 := by
  intro i
  by_contra! e
  obtain ⟨S,ne,b⟩ := peak h (x := x) ⟨i,e⟩
  obtain ⟨j,hj,r⟩ := criterion h hp.2 S ne (subset_univ _)
  exact r.not_ge ((b j hj).trans (le j))

lemma bounded (h : Rooted L) (big : ∀ i, L i i < m) (hp : Parking L p) : Dial m p := by
  intro i
  obtain ⟨j,hj,r⟩ := criterion h hp.2 {i} (singleton_nonempty _) (subset_univ _)
  simp only [mem_singleton] at hj
  subst j
  refine ⟨hp.1 i, lt_trans ?_ (big i)⟩
  simpa [cut,mulVec,dotProduct,chips] using r

lemma range_wrap (hm : 0 < m) (a : V n) : Dial m (wrap m a) :=
  fun i => ⟨Int.emod_nonneg (a i) hm.ne', Int.emod_lt_of_pos _ hm⟩

lemma fixed (ha : Dial m a) : wrap m a = a :=
  funext fun i => Int.emod_eq_of_lt (ha i).1 (ha i).2

lemma lift_wrap (per : Period L m) (a : V n) : ∃ z, wrap m a = a - L.mulVec z := by
  obtain ⟨z,hz⟩ := per (fun i => a i / m)
  refine ⟨z, ?_⟩
  rw [hz]
  funext i
  change a i % m = a i - m * (a i / m)
  exact eq_sub_of_add_eq (Int.emod_add_mul_ediv _ _)

lemma cancel (ha : Dial m a) (p : V n) : wrap m (wrap m (p+a) - p) = a := by
  conv_rhs => rw [← fixed ha]
  funext i
  change ((p i + a i) % m - p i) % m = a i % m
  rw [Int.sub_emod, Int.emod_emod, ← Int.sub_emod, add_sub_cancel_left]

lemma restore (ha : Dial m a) (r : V n) : wrap m (wrap m (a-r) + r) = a := by
  conv_rhs => rw [← fixed ha]
  funext i
  change ((a i - r i) % m + r i) % m = a i % m
  rw [Int.add_emod, Int.emod_emod, ← Int.add_emod, sub_add_cancel]

lemma representation (per : Period L m) {r : V n} (hr : Rotation L m r) (p : V n) :
    ∃ x, wrap m (p+r) = p + L.mulVec x := by
  obtain ⟨u,rfl⟩ := hr
  obtain ⟨v,hv⟩ := lift_wrap per (L.mulVec u)
  obtain ⟨w,hw⟩ := lift_wrap per (p + wrap m (L.mulVec u))
  refine ⟨u-v-w, ?_⟩
  rw [hw,hv,mulVec_sub,mulVec_sub]
  abel

lemma circle (h : Rooted L) (hm : 0 < m) (big : ∀ i, L i i < m)
    (per : Period L m) : Circle L m := by
  have inj : Set.InjOn (fun t : V n × V n => wrap m (t.1 + t.2))
      {t | Parking L t.1 ∧ Rotation L m t.2} := by
    rintro ⟨p,r⟩ ⟨hp,hr⟩ ⟨q,s⟩ ⟨hq,hs⟩ eq
    change wrap m (p+r) = wrap m (q+s) at eq
    obtain ⟨x,hx⟩ := representation per hr p
    obtain ⟨y,hy⟩ := representation per hs q
    have e : p + L.mulVec x = q + L.mulVec y := hx.symm.trans (eq.trans hy)
    have xy : x ≤ y := by
      apply sub_nonpos.mp
      apply maximal h hq
      rw [mulVec_sub,sub_le_iff_le_add,← e]
      exact le_add_of_nonneg_left hp.1
    have yx : y ≤ x := by
      apply sub_nonpos.mp
      apply maximal h hp
      rw [mulVec_sub,sub_le_iff_le_add,e]
      exact le_add_of_nonneg_left hq.1
    have ex := le_antisymm xy yx
    subst y
    have ep := add_right_cancel e
    subst q
    obtain ⟨u,rfl⟩ := hr
    obtain ⟨v,rfl⟩ := hs
    exact Prod.ext rfl ((cancel (range_wrap hm _) p).symm.trans
      ((congrArg (fun z => wrap m (z-p)) eq).trans (cancel (range_wrap hm _) p)))
  have sur : ∀ a, Dial m a → ∃ p r, Parking L p ∧ Rotation L m r ∧ wrap m (p+r) = a := by
    intro a ha
    obtain ⟨x,hx⟩ := reduce h hm per (a := a) (fun i => (ha i).1)
    refine ⟨_,_,hx,⟨x,rfl⟩,?_⟩
    rw [add_comm]
    funext i
    change (L.mulVec x i % m + (a i - L.mulVec x i)) % m = a i
    rw [Int.add_emod, Int.emod_emod, ← Int.add_emod, add_sub_cancel,
      Int.emod_eq_of_lt (ha i).1 (ha i).2]
  refine ⟨hm,big,⟨fun _ _ => range_wrap hm _, inj, ?_⟩, ?_⟩
  · intro a ha
    obtain ⟨p,r,hp,hr,e⟩ := sur a ha
    exact ⟨(p,r),⟨hp,hr⟩,e⟩
  intro a ha
  constructor
  · intro hp r hr pr
    have rz : Rotation L m 0 := ⟨0,by simp [wrap,funext_iff]⟩
    have eq := @inj (wrap m (a-r),r) ⟨pr,hr⟩ (a,0) ⟨hp,rz⟩
      (show wrap m (wrap m (a-r) + r) = wrap m (a+0) by rw [restore ha,add_zero,fixed ha])
    exact congrArg Prod.snd eq
  intro onlyZero
  obtain ⟨p,r,hp,hr,e⟩ := sur a ha
  have pe : wrap m (a-r) = p := by
    rw [← e,add_comm]
    exact cancel (bounded h big hp) r
  have z := onlyZero r hr (pe.symm ▸ hp)
  rw [z,sub_zero,fixed ha] at pe
  exact pe.symm ▸ hp

lemma formula (x : V n) (i : Fin n) :
    (complete n).mulVec x i = (n + 1 : ℤ) * x i - ∑ j, x j := by
  have e (j : Fin n) : complete n i j * x j =
      (if j = i then ((n : ℤ)+1) * x j else 0) - x j := by
    by_cases hj : j = i
    · subst j; simp [complete]; ring
    simp [complete,hj,Ne.symm hj]
  simp only [mulVec,dotProduct,e,sum_sub_distrib]
  simp

lemma connectedComplete (n : ℕ) : Rooted (complete n) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i j
    simp [complete,eq_comm]
  · intro i j hij
    simp [complete,hij]
  · intro i
    have u := formula (fun _ : Fin n => 1) i
    simp [mulVec,dotProduct] at u
    omega
  intro S ne
  obtain ⟨i,hi⟩ := ne
  refine ⟨i,hi,?_⟩
  unfold cut
  rw [formula]
  have c := card_le_univ S
  simp [chips,hi] at c ⊢
  omega

lemma completePeriod (n : ℕ) : Period (complete n) (n+1) := by
  intro a
  refine ⟨fun i => a i + ∑ j, a j, ?_⟩
  funext i
  rw [formula,sum_add_distrib]
  simp
  ring

lemma rotations (r : V n) : Rotation (complete n) (n+1) r ↔
    ∃ k : ℤ, 0 ≤ k ∧ k < (n : ℤ) + 1 ∧ ∀ i, r i = k := by
  have hm : 0 < (n : ℤ) + 1 := by positivity
  constructor
  · rintro ⟨x,rfl⟩
    refine ⟨(-(∑ j, x j)) % ((n : ℤ)+1), Int.emod_nonneg _ hm.ne',
      Int.emod_lt_of_pos _ hm, ?_⟩
    intro i
    unfold wrap
    rw [formula,sub_eq_neg_add,Int.add_mul_emod_self_left]
  rintro ⟨k,hk,lt,eq⟩
  refine ⟨fun _ => k, ?_⟩
  funext i
  unfold wrap
  rw [eq,formula]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [show ((n : ℤ)+1)*k - n*k = k by ring, Int.emod_eq_of_lt hk lt]

end PollakGraph

open PollakGraph in
theorem OMA.solution : type_of% @OMA.S_mo_124475_c2.main := by
  constructor
  · intro n L h
    obtain ⟨m,hm,big,per⟩ := period_exists h
    exact ⟨m,circle h hm big per⟩
  intro n
  exact ⟨circle (connectedComplete n) (by positivity) (by intro i; simp [complete])
    (completePeriod n), rotations⟩
