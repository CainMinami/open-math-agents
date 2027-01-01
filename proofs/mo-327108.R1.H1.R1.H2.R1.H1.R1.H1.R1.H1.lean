import OMAReductions.R_mo_327108_R1_H1_R1_H2_R1_H1_R1_H1_R1

namespace OMA.P_mo_327108_H1_helper

private def PLe (n k : ℕ) : Finset (Nat.Partition n) :=
  Finset.univ.filter (fun p => ∀ x ∈ p.parts, x ≤ k)

private lemma PLe_eq_univ_of_le {n k : ℕ} (hnk : n ≤ k) : PLe n k = Finset.univ := by
  ext p
  simp only [PLe, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  intro x hx
  have hle : x ≤ p.parts.sum := Multiset.le_sum_of_mem hx
  rw [p.parts_sum] at hle
  omega

private lemma card_PLe_of_le {n k : ℕ} (hnk : n ≤ k) :
    (PLe n k).card = Fintype.card (Nat.Partition n) := by
  rw [PLe_eq_univ_of_le hnk, Finset.card_univ]

private lemma card_PLe_zero_left (k : ℕ) : (PLe 0 k).card = 1 := by
  rw [card_PLe_of_le (Nat.zero_le k)]
  have : Unique (Nat.Partition 0) :=
    { default := ⟨0, by simp, by simp⟩
      uniq := fun p => by
        ext1
        by_contra hne
        obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hne
        have hpos : 0 < x := p.parts_pos hx
        have hle : x ≤ p.parts.sum := Multiset.le_sum_of_mem hx
        rw [p.parts_sum] at hle
        omega }
  exact Fintype.card_unique

private lemma card_PLe_succ_zero (n : ℕ) : (PLe (n + 1) 0).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro p hp
  simp only [PLe, Finset.mem_filter, Finset.mem_univ, true_and] at hp
  have hne : p.parts ≠ 0 := by
    intro h0
    have hs := p.parts_sum
    rw [h0, Multiset.sum_zero] at hs
    omega
  obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hne
  have hpos : 0 < x := p.parts_pos hx
  have hle : x ≤ 0 := hp x hx
  omega

private lemma card_PLe_succ (n k : ℕ) :
    (PLe n (k + 1)).card =
      (PLe n k).card + if k + 1 ≤ n then (PLe (n - (k + 1)) (k + 1)).card else 0 := by
  classical
  have hsplit := (Finset.card_filter_add_card_filter_not
    (s := PLe n (k + 1)) (p := fun p : Nat.Partition n => k + 1 ∈ p.parts)).symm
  rw [hsplit, add_comm]
  congr 1
  · congr 1
    ext p
    simp only [PLe, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hle, hnot⟩ x hx
      have := hle x hx
      have hne : x ≠ k + 1 := fun h => hnot (h ▸ hx)
      omega
    · intro hle
      refine ⟨fun x hx => Nat.le_succ_of_le (hle x hx), fun hmem => ?_⟩
      have := hle (k + 1) hmem
      omega
  · split_ifs with hkn
    · refine Finset.card_bij
        (fun p hp =>
          ⟨p.parts.erase (k + 1),
           fun {x} hx => p.parts_pos (Multiset.mem_of_mem_erase hx),
           by
             have hmem : k + 1 ∈ p.parts := (Finset.mem_filter.mp hp).2
             have hs := Multiset.sum_erase hmem
             rw [p.parts_sum] at hs
             omega⟩)
        (fun p hp => ?_) (fun p₁ hp₁ p₂ hp₂ heq => ?_) (fun q hq => ?_)
      · simp only [PLe, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        intro x hx
        exact hp.1 x (Multiset.mem_of_mem_erase hx)
      · have h1 : k + 1 ∈ p₁.parts := (Finset.mem_filter.mp hp₁).2
        have h2 : k + 1 ∈ p₂.parts := (Finset.mem_filter.mp hp₂).2
        have he : p₁.parts.erase (k + 1) = p₂.parts.erase (k + 1) := congrArg Nat.Partition.parts heq
        ext1
        rw [← Multiset.cons_erase h1, ← Multiset.cons_erase h2, he]
      · simp only [PLe, Finset.mem_filter, Finset.mem_univ, true_and] at hq
        refine ⟨⟨(k + 1) ::ₘ q.parts, ?_, ?_⟩, ?_, ?_⟩
        · intro x hx
          rcases Multiset.mem_cons.mp hx with rfl | hx'
          · omega
          · exact q.parts_pos hx'
        · rw [Multiset.sum_cons, q.parts_sum]; omega
        · simp only [PLe, Finset.mem_filter, Finset.mem_univ, true_and, Multiset.mem_cons,
            true_or, and_true]
          intro x hx
          rcases hx with rfl | hx'
          · exact le_rfl
          · exact hq x hx'
        · ext1
          simp [Multiset.erase_cons_head]
    · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro p hp
      have hmem : k + 1 ∈ p.parts := (Finset.mem_filter.mp hp).2
      have hle : k + 1 ≤ p.parts.sum := Multiset.le_sum_of_mem hmem
      rw [p.parts_sum] at hle
      omega

private def addChunk (M : ℕ) : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | a :: as, [] => a :: as
  | a :: as, b :: bs => ((a + b) % M) :: addChunk M as bs

private def stepAux (M k : ℕ) : ℕ → List ℕ → List ℕ → List ℕ
  | 0, _, _ => []
  | _ + 1, [], _ => []
  | fuel + 1, rem, prevChunk =>
    let cur := addChunk M (rem.take k) prevChunk
    cur ++ stepAux M k fuel (rem.drop k) cur

private def stepRow (M k : ℕ) (row : List ℕ) : List ℕ :=
  if k = 0 then row
  else
    let c0 := row.take k
    c0 ++ stepAux M k row.length (row.drop k) c0

private def dpTable (M N : ℕ) : List ℕ :=
  (List.range N).foldl (fun row i => stepRow M (i + 1) row) (1 :: List.replicate N 0)

private def coversAllFour : Bool :=
  let tbl := dpTable 2116800 255
  ([25, 27, 49, 64] : List ℕ).all (fun m =>
    (List.range m).all (fun r => tbl.any (fun v => v % m == r)))

private lemma addChunk_length (M : ℕ) : ∀ (xs ys : List ℕ), (addChunk M xs ys).length = xs.length
  | [], _ => rfl
  | _ :: _, [] => rfl
  | _ :: as, _ :: bs => by simp [addChunk, addChunk_length M as bs]

private lemma addChunk_getElem? (M : ℕ) :
    ∀ (xs ys : List ℕ) (j : ℕ), j < xs.length → j < ys.length →
      (addChunk M xs ys)[j]? =
        match xs[j]?, ys[j]? with
        | some a, some b => some ((a + b) % M)
        | _, _ => none
  | [], _, _, hj, _ => by simp at hj
  | _ :: _, [], _, _, hj => by simp at hj
  | a :: as, b :: bs, 0, _, _ => by simp [addChunk]
  | a :: as, b :: bs, j + 1, h1, h2 => by
    simp only [addChunk, List.getElem?_cons_succ]
    exact addChunk_getElem? M as bs j (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2)

private lemma stepAux_spec (M k : ℕ) (hk : 1 ≤ k) :
    ∀ (fuel : ℕ) (off : ℕ) (rem prev : List ℕ),
      k ≤ off →
      rem.length ≤ fuel * k →
      prev.length = k →
      (∀ j, j < rem.length → rem[j]? = some ((PLe (off + j) (k - 1)).card % M)) →
      (∀ j, j < k → prev[j]? = some ((PLe (off - k + j) k).card % M)) →
      (stepAux M k fuel rem prev).length = rem.length ∧
      (∀ j, j < rem.length →
        (stepAux M k fuel rem prev)[j]? = some ((PLe (off + j) k).card % M))
  | 0, off, rem, prev, _, hlen, _, _, _ => by
    have h0 : rem = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst h0
    simp [stepAux]
  | fuel + 1, off, [], prev, _, _, _, _, _ => by
    simp [stepAux]
  | fuel + 1, off, r :: rs, prev, hoff, hlen, hprev_len, hrem, hprev => by
    set rem := r :: rs
    set cur := addChunk M (rem.take k) prev
    have hcur_len : cur.length = min k rem.length := by
      simp [cur, addChunk_length]
    have hcur_get : ∀ j, j < cur.length → cur[j]? = some ((PLe (off + j) k).card % M) := by
      intro j hj
      have hj1 : j < (rem.take k).length := by rw [← addChunk_length M _ prev]; exact hj
      have hj_lt_k : j < k := by rw [List.length_take] at hj1; omega
      have hj_lt_rem : j < rem.length := by rw [List.length_take] at hj1; omega
      have hget := addChunk_getElem? M (rem.take k) prev j hj1 (by omega)
      rw [List.getElem?_take_of_lt hj_lt_k, hrem j hj_lt_rem, hprev j hj_lt_k] at hget
      rw [hget]
      dsimp only
      congr 1
      have hk1 : k = (k - 1) + 1 := by omega
      have hrec := card_PLe_succ (off + j) (k - 1)
      rw [← hk1, if_pos (by omega)] at hrec
      have hsub : off + j - k = off - k + j := by omega
      rw [hrec, hsub, Nat.mod_add_mod, Nat.add_mod_mod]
    have hdrop_len : (rem.drop k).length ≤ fuel * k := by
      rw [List.length_drop]
      have : (fuel + 1) * k = fuel * k + k := by ring
      omega
    by_cases hrem_le : rem.length ≤ k
    · have hdrop_nil : rem.drop k = [] := List.drop_eq_nil_of_le hrem_le
      have haux : stepAux M k (fuel + 1) rem prev = cur := by
        simp only [stepAux, rem, cur, hdrop_nil]
        cases fuel <;> simp [stepAux]
      rw [haux]
      refine ⟨by omega, fun j hj => hcur_get j (by omega)⟩
    · have hcur_k : cur.length = k := by omega
      have ih := stepAux_spec M k hk fuel (off + k) (rem.drop k) cur (by omega) hdrop_len hcur_k
        (fun j hj => by
          rw [List.length_drop] at hj
          rw [List.getElem?_drop, hrem (k + j) (by omega)]
          rw [show off + (k + j) = off + k + j by omega])
        (fun j hj => by
          have := hcur_get j (by omega)
          rwa [show off + k - k + j = off + j by omega])
      have haux : stepAux M k (fuel + 1) rem prev = cur ++ stepAux M k fuel (rem.drop k) cur := by
        rfl
      rw [haux, List.length_append, ih.1, List.length_drop]
      refine ⟨by omega, fun j hj => ?_⟩
      by_cases hjk : j < k
      · rw [List.getElem?_append_left (by omega)]
        exact hcur_get j (by omega)
      · rw [List.getElem?_append_right (by omega), hcur_k]
        have := ih.2 (j - k) (by rw [List.length_drop]; omega)
        rwa [show off + k + (j - k) = off + j by omega] at this

private lemma stepRow_spec (M N k : ℕ) (hk : 1 ≤ k) (row : List ℕ)
    (hlen : row.length = N + 1)
    (hrow : ∀ n ≤ N, row[n]? = some ((PLe n (k - 1)).card % M)) :
    (stepRow M k row).length = N + 1 ∧
    (∀ n ≤ N, (stepRow M k row)[n]? = some ((PLe n k).card % M)) := by
  have hk0 : k ≠ 0 := by omega
  simp only [stepRow, if_neg hk0]
  by_cases hkn : N + 1 ≤ k
  · have hdrop : row.drop k = [] := List.drop_eq_nil_of_le (by omega)
    have htake : row.take k = row := List.take_of_length_le (by omega)
    have haux : stepAux M k row.length [] row = [] := by
      cases row.length <;> simp [stepAux]
    rw [hdrop, htake, haux, List.append_nil]
    refine ⟨hlen, fun n hn => ?_⟩
    rw [hrow n hn]
    congr 2
    have hrec := card_PLe_succ n (k - 1)
    rw [show k - 1 + 1 = k by omega, if_neg (by omega), add_zero] at hrec
    exact hrec.symm
  · have htake_len : (row.take k).length = k := by rw [List.length_take, hlen]; omega
    have htake_get : ∀ j, j < k → (row.take k)[j]? = some ((PLe j k).card % M) := by
      intro j hj
      rw [List.getElem?_take_of_lt hj, hrow j (by omega)]
      congr 2
      have hrec := card_PLe_succ j (k - 1)
      rw [show k - 1 + 1 = k by omega, if_neg (by omega), add_zero] at hrec
      exact hrec.symm
    have hdrop_le : (row.drop k).length ≤ row.length * k := by
      rw [List.length_drop]
      have : row.length ≤ row.length * k := Nat.le_mul_of_pos_right _ (by omega)
      omega
    have hspec := stepAux_spec M k hk row.length k (row.drop k) (row.take k) le_rfl hdrop_le htake_len
      (fun j hj => by
        rw [List.length_drop, hlen] at hj
        rw [List.getElem?_drop]
        exact hrow (k + j) (by omega))
      (fun j hj => by
        rw [Nat.sub_self, zero_add]
        exact htake_get j hj)
    rw [List.length_append, htake_len, hspec.1, List.length_drop, hlen]
    refine ⟨by omega, fun n hn => ?_⟩
    by_cases hnk : n < k
    · rw [List.getElem?_append_left (by omega)]
      exact htake_get n hnk
    · rw [List.getElem?_append_right (by omega), htake_len]
      have := hspec.2 (n - k) (by rw [List.length_drop, hlen]; omega)
      rw [show k + (n - k) = n by omega] at this
      rw [← hlen]
      exact this

private lemma foldl_stepRow_spec (M N : ℕ) (hM : 2 ≤ M) :
    ∀ (m : ℕ),
      ((List.range m).foldl (fun row i => stepRow M (i + 1) row) (1 :: List.replicate N 0)).length = N + 1 ∧
      ∀ n ≤ N,
        ((List.range m).foldl (fun row i => stepRow M (i + 1) row) (1 :: List.replicate N 0))[n]? =
          some ((PLe n m).card % M)
  | 0 => by
    simp only [List.range_zero, List.foldl_nil, List.length_cons, List.length_replicate]
    refine ⟨trivial, fun n hn => ?_⟩
    cases n with
    | zero =>
      simp [card_PLe_zero_left, Nat.mod_eq_of_lt (by omega : 1 < M)]
    | succ n =>
      simp [card_PLe_succ_zero, show n < N by omega]
  | m + 1 => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have ih := foldl_stepRow_spec M N hM m
    exact stepRow_spec M N (m + 1) (by omega) _ ih.1 ih.2

private lemma cov_all : coversAllFour = true := by decide +kernel

private lemma exists_of_mem_four {m : ℕ} (hm : m ∈ ([25, 27, 49, 64] : List ℕ))
    (hdvd : m ∣ 2116800) :
    ∀ r < m, ∃ n : ℕ, Fintype.card (Nat.Partition n) % m = r := by
  intro r hr
  have hcov := cov_all
  unfold coversAllFour at hcov
  rw [List.all_eq_true] at hcov
  have hm_cov := hcov m hm
  rw [List.all_eq_true] at hm_cov
  have hr_cov := hm_cov r (List.mem_range.mpr hr)
  rw [List.any_eq_true] at hr_cov
  obtain ⟨v, hv_mem, hv_eq⟩ := hr_cov
  have hvr : v % m = r := beq_iff_eq.mp hv_eq
  obtain ⟨n, hn_lt, hn_get⟩ := List.getElem_of_mem hv_mem
  have hspec := foldl_stepRow_spec 2116800 255 (by omega) 255
  have hlen : (dpTable 2116800 255).length = 256 := hspec.1
  have hn_le : n ≤ 255 := by omega
  have hget : (dpTable 2116800 255)[n]? = some ((PLe n 255).card % 2116800) := hspec.2 n hn_le
  rw [List.getElem?_eq_getElem hn_lt] at hget
  have heq : (PLe n 255).card % 2116800 = v := (Option.some.inj hget).symm.trans hn_get
  rw [card_PLe_of_le hn_le] at heq
  refine ⟨n, ?_⟩
  rw [← Nat.mod_mod_of_dvd _ hdvd, heq, hvr]

private lemma of_dvd {M M' : ℕ} (hM'_pos : 0 < M') (hdvd : M ∣ M')
    (h : ∀ r < M', ∃ n : ℕ, Fintype.card (Nat.Partition n) % M' = r) :
    ∀ r < M, ∃ n : ℕ, Fintype.card (Nat.Partition n) % M = r := by
  intro r hr
  have hle : M ≤ M' := Nat.le_of_dvd hM'_pos hdvd
  obtain ⟨n, hn⟩ := h r (lt_of_lt_of_le hr hle)
  refine ⟨n, ?_⟩
  rw [← Nat.mod_mod_of_dvd _ hdvd, hn, Nat.mod_eq_of_lt hr]

end OMA.P_mo_327108_H1_helper

theorem OMA.solution : OMA.R_mo_327108_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro M hM hpp hnp
  obtain ⟨p, k, hp, hk, rfl⟩ := hpp
  have hp' : p.Prime := hp.nat_prime
  have hk2 : 2 ≤ k := by
    by_contra hlt
    have hk1 : k = 1 := by omega
    subst hk1
    simp at hnp
    exact hnp hp'
  have hp_le : p ≤ 8 := by
    by_contra hgt
    have : 9 ^ 2 ≤ p ^ k :=
      le_trans (Nat.pow_le_pow_left (by omega) 2) (Nat.pow_le_pow_right (by omega) hk2)
    omega
  have hp_cases : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 := by
    have hp2 := hp'.two_le
    interval_cases p
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact absurd hp' (by decide)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact absurd hp' (by decide)
    · exact Or.inr (Or.inr (Or.inr rfl))
    · exact absurd hp' (by decide)
  rcases hp_cases with rfl | rfl | rfl | rfl
  · have hk6 : k ≤ 6 := by
      by_contra hgt
      have : 2 ^ 7 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    exact OMA.P_mo_327108_H1_helper.of_dvd (by omega) (Nat.pow_dvd_pow 2 hk6)
      (OMA.P_mo_327108_H1_helper.exists_of_mem_four (by decide) (by decide))
  · have hk3 : k ≤ 3 := by
      by_contra hgt
      have : 3 ^ 4 ≤ 3 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    exact OMA.P_mo_327108_H1_helper.of_dvd (by omega) (Nat.pow_dvd_pow 3 hk3)
      (OMA.P_mo_327108_H1_helper.exists_of_mem_four (by decide) (by decide))
  · have hk2' : k = 2 := by
      by_contra hne
      have : 5 ^ 3 ≤ 5 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    subst hk2'
    exact OMA.P_mo_327108_H1_helper.exists_of_mem_four (by decide) (by decide)
  · have hk2' : k = 2 := by
      by_contra hne
      have : 7 ^ 3 ≤ 7 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    subst hk2'
    exact OMA.P_mo_327108_H1_helper.exists_of_mem_four (by decide) (by decide)
