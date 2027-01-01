import OMAReductions.R_oeis_a375281_R2_H2_R1_H1_R1

open OMA.S_oeis_a375281 OMA.R_oeis_a375281_R2 Nat Finset

private lemma first_cross {a : ℕ → ℕ} (ha : IsLexEarliest a) {i q r : ℕ}
    (hq : q.Prime) (hqr : q < r) (hr : r ∈ (a (i+1)).primeFactors)
    (old : ∀ t ∈ (a i).primeFactors, t < q) :
    ∃ k ≤ i, q ∈ (a k).primeFactors := by
  let A := (a i).primeFactors
  let B := (a (i+1)).primeFactors
  let b := B.max' ⟨r, hr⟩
  have hb : b ∈ B := max'_mem _ _
  have qb := hqr.trans_le (le_max' B r hr)
  change q < b at qb
  let T := B.erase b
  obtain ⟨_,m,hm⟩ := (adjacency (ha.1.1 _) (ha.1.1 _)).mp (ha.1.2.2 i)
  change A ∪ B = primesLE m at hm
  have bm : b ≤ m := (mem_primesLE.mp (hm ▸ mem_union_right A hb)).1
  have un : A ∪ T = primesBelow b := by
    ext t
    constructor
    · intro ht
      rcases mem_union.mp ht with h|h
      · exact mem_primesBelow.mpr ⟨(old t h).trans qb,prime_of_mem_primeFactors h⟩
      obtain ⟨hne,ht⟩ := mem_erase.mp h
      exact mem_primesBelow.mpr ⟨lt_of_le_of_ne (le_max' B t ht) hne, prime_of_mem_primeFactors ht⟩
    · intro ht
      obtain ⟨tb,pt⟩ := mem_primesBelow.mp ht
      have ha' : t ∈ A ∪ B := hm.symm ▸ mem_primesLE.mpr ⟨tb.le.trans bm,pt⟩
      exact mem_union.mpr ((mem_union.mp ha').imp_right (fun h => mem_erase.mpr ⟨tb.ne,h⟩))
  have qa : q ∉ A := fun h => (old q h).false
  have qt : q ∈ T := by
    have hu : q ∈ A ∪ T := un.symm ▸ mem_primesBelow.mpr ⟨qb,hq⟩
    exact (mem_union.mp hu).resolve_left qa
  let u := ∏ t ∈ T, t
  have pt (t : ℕ) (h : t ∈ T) : t.Prime := prime_of_mem_primeFactors (mem_of_mem_erase h)
  have pu : 0 < u := prod_pos fun t ht => (pt t ht).pos
  have bu : b*u ≤ a (i+1) := by
    rw [show b*u = ∏ t ∈ B, t from mul_prod_erase B id hb]
    exact Nat.le_of_dvd (ha.1.1 _) (a (i+1)).prod_primeFactors_dvd
  have pf : u.primeFactors = T := Nat.primeFactors_prod pt
  have use (v : ℕ) (pos : 0 < v) (lt : v < b*u) (mem : q ∈ v.primeFactors)
      (diff : A.card ≠ v.primeFactors.card) (cover : A ∪ v.primeFactors = primesBelow b) :
      ∃ k ≤ i, q ∈ (a k).primeFactors := by
    have adj : Adj (a i) v := (adjacency (ha.1.1 _) pos).mpr
      ⟨diff,b-1,cover.trans (primesBelow_eq_primesLE_sub_one _)⟩
    obtain ⟨k,hk,he⟩ := smaller_used ha pos adj (lt.trans_le bu)
    exact ⟨k,hk,he.symm ▸ mem⟩
  by_cases h : A.card = T.card
  · have hne : ¬ A ⊆ T := by
      intro hs
      exact qa ((eq_of_subset_of_card_le hs h.ge).symm ▸ qt)
    obtain ⟨c,hc,hct⟩ := not_subset.mp hne
    have pc := prime_of_mem_primeFactors hc
    have pf' : (c*u).primeFactors = insert c T := by
      rw [Nat.primeFactors_mul pc.ne_zero pu.ne', pc.primeFactors, pf, singleton_union]
    apply use (c*u) (Nat.mul_pos pc.pos pu) (Nat.mul_lt_mul_of_pos_right ((old c hc).trans qb) pu)
    · rw [pf']; exact mem_insert_of_mem qt
    · rw [pf', card_insert_of_notMem hct,h]; omega
    · rw [pf',union_insert, insert_eq_of_mem (mem_union_left T hc),un]
  · apply use u pu (by simpa using Nat.mul_lt_mul_of_pos_right (show 1 < b by have := hq.two_le; omega) pu)
    · rwa [pf]
    · rwa [pf]
    · rwa [pf]

private theorem prior_prime_factor {a : ℕ → ℕ} (ha : IsLexEarliest a) (n q r : ℕ)
    (hq : q.Prime) (hqr : q < r) (hr : r ∈ (a n).primeFactors) :
    ∃ k < n, q ∈ (a k).primeFactors := by
  induction n generalizing r with
  | zero => rw [start ha] at hr; simp at hr
  | succ n ih =>
    by_cases small : ∀ t ∈ (a n).primeFactors, t < q
    · simpa only [Nat.lt_succ_iff] using first_cross ha hq hqr hr small
    push Not at small
    obtain ⟨t,ht,hle⟩ := small
    rcases hle.eq_or_lt with e|l
    · exact ⟨n,by omega,e.symm ▸ ht⟩
    obtain ⟨k,hk,hm⟩ := ih t l ht
    exact ⟨k,by omega,hm⟩

private theorem record_adj {a : ℕ → ℕ} (ha : IsLexEarliest a) {n r : ℕ}
    (hr : r ∈ (a (n+1)).primeFactors) (fresh : ∀ i < n+1, r ∉ (a i).primeFactors) :
    (a n).primeFactors ∪ (a (n+1)).primeFactors = primesLE r := by
  have pr := prime_of_mem_primeFactors hr
  obtain ⟨_,m,hm⟩ := (adjacency (ha.1.1 _) (ha.1.1 _)).mp (ha.1.2.2 n)
  have rm := (mem_primesLE.mp (hm ▸ mem_union_right (a n).primeFactors hr)).1
  apply Subset.antisymm
  · intro t ht
    rcases mem_union.mp ht with h|h
    · refine mem_primesLE.mpr ⟨?_,prime_of_mem_primeFactors h⟩
      by_contra! l
      obtain ⟨j,hj,he⟩ := prior_prime_factor ha n r t pr l h
      exact fresh j (by omega) he
    · refine mem_primesLE.mpr ⟨?_,prime_of_mem_primeFactors h⟩
      by_contra! l
      obtain ⟨j,hj,he⟩ := prior_prime_factor ha (n+1) r t pr l h
      exact fresh j hj he
  · rw [hm]
    intro t ht
    exact mem_primesLE.mpr ⟨(mem_primesLE.mp ht).1.trans rm,(mem_primesLE.mp ht).2⟩

theorem OMA.solution : OMA.R_oeis_a375281_R2_H2_R1_H1_R1.H1 := by
  intro a ha n r hr hf
  have fr : ∀ i < n+1, r ∉ (a i).primeFactors := fun i h => hf i (by omega)
  have pr := prime_of_mem_primeFactors hr
  constructor
  · intro t
    constructor
    · intro ht
      obtain ⟨lt,pt⟩ := mem_primesBelow.mp ht
      obtain ⟨j,hj,h⟩ := prior_prime_factor ha (n+1) t r pt lt hr
      exact ⟨j,by omega,h⟩
    · rintro ⟨j,hj,h⟩
      refine mem_primesBelow.mpr ⟨?_,prime_of_mem_primeFactors h⟩
      by_contra! bad
      rcases bad.eq_or_lt with e|l
      · exact hf j hj (e.symm ▸ h)
      obtain ⟨i,hi,he⟩ := prior_prime_factor ha j r t pr l h
      exact hf i (by omega) he
  let A := (a n).primeFactors
  let B := (a (n+1)).primeFactors
  let T := primesLE r \ A
  have hu : A ∪ B = primesLE r := record_adj ha hr fr
  have sub : T ⊆ B := by
    intro x hx
    obtain ⟨h,h'⟩ := mem_sdiff.mp hx
    rw [← hu] at h
    exact (mem_union.mp h).resolve_left h'
  have ht : A ∪ T = primesLE r := union_sdiff_of_subset (show A ⊆ primesLE r by
    rw [← hu]; exact subset_union_left)
  have rt : r ∈ T := mem_sdiff.mpr ⟨mem_primesLE.mpr ⟨le_rfl,pr⟩,hf n le_rfl⟩
  have opt (V : Finset ℕ) (vb : V ⊆ B) (vr : r ∈ V) (diff : A.card ≠ V.card)
      (vu : A ∪ V = primesLE r) : a (n+1) = ∏ t ∈ V, t := by
    have primes (t : ℕ) (h : t ∈ V) : t.Prime := prime_of_mem_primeFactors (vb h)
    have pos : 0 < ∏ t ∈ V, t := prod_pos fun t h => (primes t h).pos
    have pf := Nat.primeFactors_prod primes
    apply le_antisymm _ (Nat.le_of_dvd (ha.1.1 _)
      (dvd_trans (prod_dvd_prod_of_subset _ _ _ vb) (a (n+1)).prod_primeFactors_dvd))
    apply local_le ha _ _ pos
    · intro i hi he
      exact fr i hi (by rw [he,pf]; exact vr)
    · intro i hi
      rw [Nat.succ.inj hi, adjacency (ha.1.1 _) pos, pf]
      exact ⟨diff,r,vu⟩
  by_cases eq : A.card = T.card
  · have diff : A.card ≠ B.card := ((adjacency (ha.1.1 _) (ha.1.1 _)).mp (ha.1.2.2 n)).1
    have hne : ¬ B ⊆ T := fun h => diff (eq.trans (congrArg Finset.card (Subset.antisymm sub h)))
    obtain ⟨c,hc,hct⟩ := not_subset.mp hne
    have ca : c ∈ A := by
      by_contra h
      exact hct (mem_sdiff.mpr ⟨hu ▸ mem_union_right A hc,h⟩)
    refine ⟨c, by rw [if_pos eq]; exact ca, ?_⟩
    change a (n+1) = c * ∏ t ∈ T, t
    rw [← show (∏ t ∈ insert c T, t) = c * ∏ t ∈ T, t from prod_insert hct]
    apply opt _ (insert_subset hc sub) (mem_insert_of_mem rt)
    · rw [card_insert_of_notMem hct,eq]; omega
    · rw [union_insert,insert_eq_of_mem (mem_union_left T ca),ht]
  · refine ⟨1, by rw [if_neg eq], ?_⟩
    rw [one_mul]
    exact opt T sub rt eq ht

