import OMAReductions.R_oeis_a392329_R1_H1_R1_H2_R1

namespace A392329H1

open OMA.S_oeis_a392329

private def noDivFrom (n d fuel : ℕ) : Bool :=
  match fuel with
  | 0 => d * d > n
  | fuel + 1 =>
    if d * d > n then true
    else if n % d == 0 then false
    else noDivFrom n (d + 2) fuel

private theorem noDivFrom_sound (n d fuel : ℕ) (hd : 3 ≤ d) (hodd : d % 2 = 1)
    (h : noDivFrom n d fuel = true) :
    ∀ k, d ≤ k → k * k ≤ n → k % 2 = 1 → ¬ k ∣ n := by
  induction fuel generalizing d with
  | zero =>
    simp only [noDivFrom, decide_eq_true_eq] at h
    intro k hdk hk2 _; nlinarith
  | succ f ih =>
    unfold noDivFrom at h
    split at h
    · rename_i hgt; intro k hdk hk2 _; nlinarith
    · split at h
      · simp at h
      · rename_i hle hndiv
        simp only [beq_iff_eq] at hndiv
        intro k hdk hk2 hkodd hdvd
        rcases eq_or_lt_of_le hdk with rfl | hlt
        · exact hndiv (Nat.mod_eq_zero_of_dvd hdvd)
        · exact ih (d + 2) (by omega) (by omega) h k (by omega) hk2 hkodd hdvd

private def isPrimeFast (n : ℕ) : Bool :=
  if n == 2 then true
  else if n < 2 || n % 2 == 0 then false
  else noDivFrom n 3 90

private theorem isPrimeFast_sound (n : ℕ) (h : isPrimeFast n = true) : n.Prime := by
  unfold isPrimeFast at h
  split at h
  · rename_i h2; simp at h2; subst h2; exact Nat.prime_two
  · split at h
    · simp at h
    · rename_i hne2 hlt
      simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, not_or, not_lt] at hne2 hlt
      rw [Nat.prime_def_lt']
      refine ⟨hlt.1, ?_⟩
      intro m hm2 hmlt hdvd
      by_cases hmeven : m % 2 = 0
      · exact hlt.2 (Nat.mod_eq_zero_of_dvd (dvd_trans (Nat.dvd_of_mod_eq_zero hmeven) hdvd))
      · by_cases hmsq : m * m ≤ n
        · exact noDivFrom_sound n 3 90 (by omega) (by omega) h m (by omega) hmsq (by omega) hdvd
        · obtain ⟨q, hq⟩ := hdvd
          have hqge2 : 2 ≤ q := by nlinarith
          have hqsq : q * q ≤ n := by nlinarith
          have hqdvd : q ∣ n := ⟨m, by linarith⟩
          by_cases hqeven : q % 2 = 0
          · exact hlt.2 (Nat.mod_eq_zero_of_dvd (dvd_trans (Nat.dvd_of_mod_eq_zero hqeven) hqdvd))
          · exact noDivFrom_sound n 3 90 (by omega) (by omega) h q (by omega) hqsq (by omega) hqdvd

private theorem dvd_list_prod_prime {r : ℕ} (hr : r.Prime) :
    ∀ (ps : List ℕ), r ∣ ps.prod → ∃ s ∈ ps, r ∣ s
  | [], h => by
    simp only [List.prod_nil] at h
    exact absurd (Nat.dvd_one.mp h) hr.ne_one
  | a :: rest, h => by
    simp only [List.prod_cons] at h
    rcases hr.dvd_mul.mp h with ha | hrest
    · exact ⟨a, by simp, ha⟩
    · obtain ⟨s, hs, hds⟩ := dvd_list_prod_prime hr rest hrest
      exact ⟨s, by simp [hs], hds⟩

private theorem gpf_eq_of_list (m q : ℕ) (ps : List ℕ)
    (hprod : ps.prod = m) (hmem : q ∈ ps)
    (hpr : ∀ r ∈ ps, r.Prime ∧ r ≤ q) :
    gpf m = q := by
  have hm0 : m ≠ 0 := by
    rw [← hprod]
    intro h0
    exact (hpr 0 (List.prod_eq_zero_iff.mp h0)).1.ne_zero rfl
  have hq : q ∈ m.primeFactors := by
    rw [Nat.mem_primeFactors]
    refine ⟨(hpr q hmem).1, ?_, hm0⟩
    rw [← hprod]; exact List.dvd_prod hmem
  unfold gpf
  apply le_antisymm
  · refine Finset.sup_le fun r hr => ?_
    rw [Nat.mem_primeFactors] at hr
    have hdp : r ∣ ps.prod := by rw [hprod]; exact hr.2.1
    obtain ⟨s, hs, hrs⟩ := dvd_list_prod_prime hr.1 ps hdp
    have hs_eq : r = s := ((hpr s hs).1.eq_one_or_self_of_dvd r hrs).resolve_left hr.1.ne_one
    rw [hs_eq]; exact (hpr s hs).2
  · exact Finset.le_sup (f := id) hq

private def edgeTable : List (ℕ × ℕ × List ℕ) := [
  (7, 43, [43]),
  (11, 67, [67]),
  (13, 79, [79]),
  (17, 103, [103]),
  (19, 23, [5, 23]),
  (23, 139, [139]),
  (29, 7, [5, 5, 7]),
  (31, 17, [11, 17]),
  (37, 223, [223]),
  (41, 19, [13, 19]),
  (43, 37, [7, 37]),
  (47, 283, [283]),
  (53, 29, [11, 29]),
  (59, 71, [5, 71]),
  (61, 367, [367]),
  (67, 31, [13, 31]),
  (71, 61, [7, 61]),
  (73, 439, [439]),
  (79, 19, [5, 5, 19]),
  (89, 107, [5, 107]),
  (97, 53, [11, 53]),
  (103, 619, [619]),
  (107, 643, [643]),
  (109, 131, [5, 131]),
  (127, 109, [7, 109]),
  (131, 787, [787]),
  (139, 167, [5, 167]),
  (151, 907, [907]),
  (157, 41, [23, 41]),
  (163, 89, [11, 89]),
  (167, 59, [17, 59]),
  (181, 1087, [1087]),
  (193, 61, [19, 61]),
  (199, 239, [5, 239]),
  (211, 181, [7, 181]),
  (223, 103, [13, 103]),
  (227, 47, [29, 47]),
  (229, 11, [5, 5, 5, 11]),
  (239, 41, [5, 7, 41]),
  (241, 1447, [1447]),
  (271, 1627, [1627]),
  (277, 1663, [1663]),
  (283, 1699, [1699]),
  (367, 2203, [2203]),
  (439, 31, [5, 17, 31]),
  (457, 211, [13, 211]),
  (509, 47, [5, 13, 47]),
  (523, 73, [43, 73]),
  (547, 67, [7, 7, 67]),
  (587, 271, [13, 271]),
  (593, 3559, [3559]),
  (619, 743, [5, 743]),
  (643, 227, [17, 227]),
  (743, 13, [7, 7, 7, 13]),
  (751, 4507, [4507]),
  (769, 71, [5, 13, 71]),
  (787, 4723, [4723]),
  (907, 5443, [5443]),
  (1087, 593, [11, 593]),
  (1373, 107, [7, 11, 107]),
  (1429, 7, [5, 5, 7, 7, 7]),
  (1447, 457, [19, 457]),
  (1627, 751, [13, 751]),
  (1663, 587, [17, 587]),
  (1667, 1429, [7, 1429]),
  (1699, 2039, [5, 2039]),
  (2039, 2447, [5, 2447]),
  (2203, 13219, [13219]),
  (2447, 14683, [14683]),
  (2969, 509, [5, 7, 509]),
  (3559, 4271, [5, 4271]),
  (4271, 523, [7, 7, 523]),
  (4507, 27043, [27043]),
  (4723, 1667, [17, 1667]),
  (5443, 2969, [11, 2969]),
  (8009, 1373, [5, 7, 1373]),
  (13219, 547, [5, 29, 547]),
  (14683, 8009, [11, 8009]),
  (27043, 769, [211, 769])
]

private def checkEdge (e : ℕ × ℕ × List ℕ) : Bool :=
  let (x, q, ps) := e
  decide (ps.prod = 6 * x + 1 ∧ q ∈ ps) && ps.all (fun r => isPrimeFast r && decide (r ≤ q))

private theorem edges_ok : edgeTable.all checkEdge = true := by decide +kernel

private theorem g_of_mem_edgeTable (x q : ℕ) (ps : List ℕ)
    (hmem : (x, q, ps) ∈ edgeTable) : g x = q := by
  have hchk := List.all_eq_true.mp edges_ok (x, q, ps) hmem
  simp only [checkEdge, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hchk
  exact gpf_eq_of_list (6 * x + 1) q ps hchk.1.1 hchk.1.2 (fun r hr =>
    ⟨isPrimeFast_sound r (hchk.2 r hr).1, (hchk.2 r hr).2⟩)

private def nextInTable (x : ℕ) : Option ℕ :=
  (edgeTable.find? (fun e => e.1 == x)).map (fun e => e.2.1)

private theorem nextInTable_sound (x y : ℕ) (h : nextInTable x = some y) : g x = y := by
  unfold nextInTable at h
  cases hf : edgeTable.find? (fun e => e.1 == x) with
  | none => rw [hf] at h; simp at h
  | some e =>
    rw [hf] at h; simp only [Option.map_some, Option.some.injEq] at h
    have hmem := List.mem_of_find?_eq_some hf
    have hpred := List.find?_some hf
    simp only [beq_iff_eq] at hpred
    rcases e with ⟨x', q', ps'⟩
    dsimp at h hpred
    subst hpred; subst h
    exact g_of_mem_edgeTable x' q' ps' hmem

private def checkChain : List ℕ → ℕ → Bool
  | [], _ => true
  | [x], last => nextInTable x == some last
  | x :: y :: rest, last => (nextInTable x == some y) && checkChain (y :: rest) last

private theorem checkChain_iter (l : List ℕ) (last : ℕ) (h : checkChain l last = true) :
    ∀ k, k < l.length →
      g^[k] (l.getD 0 0) = l.getD k 0 ∧
      (k + 1 = l.length → g^[k + 1] (l.getD 0 0) = last) := by
  induction l with
  | nil => intro k hk; simp at hk
  | cons x rest ih =>
    cases rest with
    | nil =>
      simp only [checkChain, beq_iff_eq] at h
      intro k hk
      have hk0 : k = 0 := by simpa using hk
      subst hk0
      refine ⟨rfl, fun _ => ?_⟩
      simpa using nextInTable_sound x last h
    | cons y rest' =>
      simp only [checkChain, Bool.and_eq_true, beq_iff_eq] at h
      have hxy : g x = y := nextInTable_sound x y h.1
      intro k hk
      cases k with
      | zero =>
        refine ⟨rfl, fun hlen => by simp at hlen⟩
      | succ k' =>
        have hk' : k' < (y :: rest').length := by simpa using hk
        have ⟨h1, h2⟩ := ih h.2 k' hk'
        have hstep : g^[k' + 1] x = g^[k'] y := by
          rw [Function.iterate_succ_apply, hxy]
        refine ⟨by simpa [hstep] using h1, fun hlen => ?_⟩
        simpa [Function.iterate_succ_apply, hxy] using h2 (by simpa using hlen)

private def isNodupBool : List ℕ → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && isNodupBool xs

private theorem isNodupBool_sound (l : List ℕ) (h : isNodupBool l = true) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [isNodupBool, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, List.contains_iff_mem] at h
    exact List.nodup_cons.mpr ⟨h.1, ih h.2⟩

private theorem getD_inj_of_nodup {l : List ℕ} (hnd : l.Nodup) {a b : ℕ}
    (ha : a < l.length) (hb : b < l.length) (heq : l.getD a 0 = l.getD b 0) : a = b := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hb, Option.getD_some] at heq
  exact (List.Nodup.getElem_inj_iff hnd).mp heq

private theorem iter_mod_cycle {f : ℕ → ℕ} {p cs L : ℕ}
    (hL : 0 < L) (hcyc : f^[L] (f^[cs] p) = f^[cs] p) :
    ∀ k, cs ≤ k → f^[k] p = f^[cs + (k - cs) % L] p := by
  have hmul : ∀ q : ℕ, f^[q * L] (f^[cs] p) = f^[cs] p := by
    intro q; induction q with
    | zero => simp
    | succ q ih =>
      rw [show (q + 1) * L = L + q * L by ring, Function.iterate_add_apply, ih, hcyc]
  intro k hk
  have hdiv : k - cs = (k - cs) % L + ((k - cs) / L) * L := by
    have := Nat.mod_add_div (k - cs) L; linarith
  have hk_eq : k = (k - cs) % L + ((k - cs) / L * L + cs) := by omega
  have hr_eq : cs + (k - cs) % L = (k - cs) % L + cs := by omega
  conv_lhs => rw [hk_eq]
  rw [hr_eq, Function.iterate_add_apply, Function.iterate_add_apply,
      Function.iterate_add_apply, hmul]

private theorem orbit_hits_target (p cs L ti tgt : ℕ) (l : List ℕ)
    (hL : 0 < L) (hti1 : cs ≤ ti) (hti2 : ti < cs + L)
    (htgt1 : 0 < tgt) (htgt2 : tgt ≤ 47)
    (hlen : l.length = cs + L) (h0 : l.getD 0 0 = p) (ht : l.getD ti 0 = tgt)
    (hchain : checkChain l (l.getD cs 0) = true) (hnd : isNodupBool l = true) :
    ∀ i j : ℕ, i < j → g^[i] p = g^[j] p →
      ∃ t : ℕ, i ≤ t ∧ t < j ∧ 0 < g^[t] p ∧ g^[t] p ≤ 47 := by
  have hnodup : l.Nodup := isNodupBool_sound l hnd
  have hiter : ∀ k, k < cs + L → g^[k] p = l.getD k 0 := by
    intro k hk
    rw [← h0]; exact (checkChain_iter l (l.getD cs 0) hchain k (by omega)).1
  have hgfull : g^[cs + L] p = g^[cs] p := by
    rw [hiter cs (by omega), ← h0, show cs + L = (cs + L - 1) + 1 by omega]
    exact (checkChain_iter l (l.getD cs 0) hchain (cs + L - 1) (by omega)).2 (by omega)
  have hcyc : g^[L] (g^[cs] p) = g^[cs] p := by
    rw [← Function.iterate_add_apply, Nat.add_comm]; exact hgfull
  have hgti : g^[ti] p = tgt := by rw [hiter ti hti2, ht]
  intro i j hij heq
  by_cases hi : i < cs
  · -- Impossible: g^[i] p cannot equal g^[j] p for j > i!
    exfalso
    by_cases hj : j < cs
    · rw [hiter i (by omega), hiter j (by omega)] at heq
      have := getD_inj_of_nodup hnodup (by omega) (by omega) heq; omega
    · have hrj := iter_mod_cycle hL hcyc j (by omega)
      rw [hrj] at heq
      have h2 : cs + (j - cs) % L < cs + L := by have := Nat.mod_lt (j - cs) hL; omega
      rw [hiter i (by omega), hiter _ h2] at heq
      have := getD_inj_of_nodup hnodup (by omega) (by omega) heq; omega
  · have hi : cs ≤ i := Nat.le_of_not_lt hi
    have hri := iter_mod_cycle hL hcyc i hi
    have hrj := iter_mod_cycle hL hcyc j (by omega)
    have hmod_eq : (i - cs) % L = (j - cs) % L := by
      rw [hri, hrj] at heq
      have h1 : cs + (i - cs) % L < cs + L := by have := Nat.mod_lt (i - cs) hL; omega
      have h2 : cs + (j - cs) % L < cs + L := by have := Nat.mod_lt (j - cs) hL; omega
      rw [hiter _ h1, hiter _ h2] at heq
      have := getD_inj_of_nodup hnodup (by omega) (by omega) heq; omega
    have hgap : i + L ≤ j := by
      have hdvd : L ∣ (j - i) := by
        have hdi := Nat.mod_add_div (i - cs) L
        have hdj := Nat.mod_add_div (j - cs) L
        have hqle : (i - cs) / L ≤ (j - cs) / L := Nat.div_le_div_right (by omega)
        refine ⟨(j - cs) / L - (i - cs) / L, ?_⟩
        rw [Nat.mul_sub]
        omega
      have hle := Nat.le_of_dvd (by omega) hdvd
      omega
    -- Pick t in [i, i + L) with (t - cs) % L = ti - cs
    set r := (i - cs) % L
    set d := ti - cs
    have hr : r < L := Nat.mod_lt _ hL
    have hd : d < L := by omega
    let off := if r ≤ d then d - r else L + d - r
    let t := i + off
    have ht_lo : i ≤ t := by dsimp [t]; omega
    have ht_hi : t < j := by dsimp [t, off]; split_ifs <;> omega
    have ht_mod : (t - cs) % L = d := by
      have hdiv : i - cs = r + ((i - cs) / L) * L := by
        have := Nat.mod_add_div (i - cs) L; rw [Nat.mul_comm] at this; exact this.symm
      dsimp [t, off]; split_ifs with hrd
      · have h1 : i + (d - r) - cs = d + ((i - cs) / L) * L := by omega
        rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hd]
      · have h1 : i + (L + d - r) - cs = d + ((i - cs) / L + 1) * L := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hd]
    have hgt : g^[t] p = tgt := by
      rw [iter_mod_cycle hL hcyc t (by omega), ht_mod, show cs + d = ti by omega, hgti]
    exact ⟨t, ht_lo, ht_hi, by rw [hgt]; exact htgt1, by rw [hgt]; exact htgt2⟩

private def orbitTable : List (ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ) := [
  (7, 4, 19, 7, 13, [7, 43, 37, 223, 103, 619, 743, 13, 79, 19, 23, 139, 167, 59, 71, 61, 367, 2203, 13219, 547, 67, 31, 17]),
  (13, 0, 19, 0, 13, [13, 79, 19, 23, 139, 167, 59, 71, 61, 367, 2203, 13219, 547, 67, 31, 17, 103, 619, 743]),
  (19, 0, 19, 17, 13, [19, 23, 139, 167, 59, 71, 61, 367, 2203, 13219, 547, 67, 31, 17, 103, 619, 743, 13, 79]),
  (31, 0, 19, 5, 13, [31, 17, 103, 619, 743, 13, 79, 19, 23, 139, 167, 59, 71, 61, 367, 2203, 13219, 547, 67]),
  (37, 2, 19, 5, 13, [37, 223, 103, 619, 743, 13, 79, 19, 23, 139, 167, 59, 71, 61, 367, 2203, 13219, 547, 67, 31, 17]),
  (43, 3, 19, 6, 13, [43, 37, 223, 103, 619, 743, 13, 79, 19, 23, 139, 167, 59, 71, 61, 367, 2203, 13219, 547, 67, 31, 17]),
  (61, 0, 19, 11, 13, [61, 367, 2203, 13219, 547, 67, 31, 17, 103, 619, 743, 13, 79, 19, 23, 139, 167, 59, 71]),
  (67, 0, 19, 6, 13, [67, 31, 17, 103, 619, 743, 13, 79, 19, 23, 139, 167, 59, 71, 61, 367, 2203, 13219, 547]),
  (73, 2, 19, 7, 13, [73, 439, 31, 17, 103, 619, 743, 13, 79, 19, 23, 139, 167, 59, 71, 61, 367, 2203, 13219, 547, 67]),
  (79, 0, 19, 18, 13, [79, 19, 23, 139, 167, 59, 71, 61, 367, 2203, 13219, 547, 67, 31, 17, 103, 619, 743, 13]),
  (97, 7, 19, 10, 13, [97, 53, 29, 7, 43, 37, 223, 103, 619, 743, 13, 79, 19, 23, 139, 167, 59, 71, 61, 367, 2203, 13219, 547, 67, 31, 17]),
  (103, 0, 19, 3, 13, [103, 619, 743, 13, 79, 19, 23, 139, 167, 59, 71, 61, 367, 2203, 13219, 547, 67, 31, 17]),
  (109, 10, 19, 13, 13, [109, 131, 787, 4723, 1667, 1429, 7, 43, 37, 223, 103, 619, 743, 13, 79, 19, 23, 139, 167, 59, 71, 61, 367, 2203, 13219, 547, 67, 31, 17]),
  (127, 11, 19, 14, 13, [127, 109, 131, 787, 4723, 1667, 1429, 7, 43, 37, 223, 103, 619, 743, 13, 79, 19, 23, 139, 167, 59, 71, 61, 367, 2203, 13219, 547, 67, 31, 17]),
  (139, 0, 19, 15, 13, [139, 167, 59, 71, 61, 367, 2203, 13219, 547, 67, 31, 17, 103, 619, 743, 13, 79, 19, 23]),
  (151, 5, 11, 5, 47, [151, 907, 5443, 2969, 509, 47, 283, 1699, 2039, 2447, 14683, 8009, 1373, 107, 643, 227]),
  (157, 2, 19, 19, 13, [157, 41, 19, 23, 139, 167, 59, 71, 61, 367, 2203, 13219, 547, 67, 31, 17, 103, 619, 743, 13, 79]),
  (163, 2, 11, 5, 47, [163, 89, 107, 643, 227, 47, 283, 1699, 2039, 2447, 14683, 8009, 1373]),
  (181, 8, 19, 13, 13, [181, 1087, 593, 3559, 4271, 523, 73, 439, 31, 17, 103, 619, 743, 13, 79, 19, 23, 139, 167, 59, 71, 61, 367, 2203, 13219, 547, 67]),
  (193, 1, 19, 12, 13, [193, 61, 367, 2203, 13219, 547, 67, 31, 17, 103, 619, 743, 13, 79, 19, 23, 139, 167, 59, 71]),
  (199, 3, 19, 20, 13, [199, 239, 41, 19, 23, 139, 167, 59, 71, 61, 367, 2203, 13219, 547, 67, 31, 17, 103, 619, 743, 13, 79]),
  (211, 9, 19, 14, 13, [211, 181, 1087, 593, 3559, 4271, 523, 73, 439, 31, 17, 103, 619, 743, 13, 79, 19, 23, 139, 167, 59, 71, 61, 367, 2203, 13219, 547, 67]),
  (223, 1, 19, 4, 13, [223, 103, 619, 743, 13, 79, 19, 23, 139, 167, 59, 71, 61, 367, 2203, 13219, 547, 67, 31, 17]),
  (229, 2, 19, 8, 13, [229, 11, 67, 31, 17, 103, 619, 743, 13, 79, 19, 23, 139, 167, 59, 71, 61, 367, 2203, 13219, 547]),
  (241, 12, 19, 17, 13, [241, 1447, 457, 211, 181, 1087, 593, 3559, 4271, 523, 73, 439, 31, 17, 103, 619, 743, 13, 79, 19, 23, 139, 167, 59, 71, 61, 367, 2203, 13219, 547, 67]),
  (271, 6, 19, 18, 13, [271, 1627, 751, 4507, 27043, 769, 71, 61, 367, 2203, 13219, 547, 67, 31, 17, 103, 619, 743, 13, 79, 19, 23, 139, 167, 59]),
  (277, 9, 19, 21, 13, [277, 1663, 587, 271, 1627, 751, 4507, 27043, 769, 71, 61, 367, 2203, 13219, 547, 67, 31, 17, 103, 619, 743, 13, 79, 19, 23, 139, 167, 59]),
  (283, 0, 11, 10, 47, [283, 1699, 2039, 2447, 14683, 8009, 1373, 107, 643, 227, 47])
]

private def checkOrbit (o : ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ) : Bool :=
  let (p, cs, L, ti, tgt, l) := o
  decide (0 < L ∧ cs ≤ ti ∧ ti < cs + L ∧ 0 < tgt ∧ tgt ≤ 47 ∧
    l.length = cs + L ∧ l.getD 0 0 = p ∧ l.getD ti 0 = tgt) &&
    checkChain l (l.getD cs 0) && isNodupBool l

private theorem orbits_ok : orbitTable.all checkOrbit = true := by decide +kernel

private def primeList : List ℕ := [7, 13, 19, 31, 37, 43, 61, 67, 73, 79, 97, 103, 109, 127, 139, 151, 157, 163, 181, 193, 199, 211, 223, 229, 241, 271, 277, 283]

private theorem primes_covered :
    ∀ p : ℕ, p ≤ 300 → p.Prime → p % 6 = 1 → p ∈ primeList := by
  intro p hle hp hmod
  have hdec : (List.range 301).all (fun n => !decide (n.Prime ∧ n % 6 = 1) || primeList.contains n) = true := by
    decide +kernel
  have hmem := List.all_eq_true.mp hdec p (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, List.contains_iff_mem] at hmem
  exact hmem.resolve_left (not_not.mpr ⟨hp, hmod⟩)

private theorem primeList_in_orbits :
    primeList.all (fun p => orbitTable.any (fun o => o.1 == p)) = true := by decide +kernel

theorem proved :
    ∀ p : ℕ, p ≤ 300 → p.Prime → p % 6 = 1 → ∀ i j : ℕ,
      i < j → g^[i] p = g^[j] p →
        ∃ t : ℕ, i ≤ t ∧ t < j ∧ 0 < g^[t] p ∧ g^[t] p ≤ 47 := by
  intro p hle hp hmod
  have hp_mem := primes_covered p hle hp hmod
  have hany := List.all_eq_true.mp primeList_in_orbits p hp_mem
  obtain ⟨⟨p', cs, L, ti, tgt, l⟩, ho_mem, hpeq⟩ := List.any_eq_true.mp hany
  simp only [beq_iff_eq] at hpeq
  subst hpeq
  have hchk := List.all_eq_true.mp orbits_ok (p', cs, L, ti, tgt, l) ho_mem
  simp only [checkOrbit, Bool.and_eq_true, decide_eq_true_eq] at hchk
  exact orbit_hits_target p' cs L ti tgt l
    hchk.1.1.1 hchk.1.1.2.1 hchk.1.1.2.2.1 hchk.1.1.2.2.2.1 hchk.1.1.2.2.2.2.1
    hchk.1.1.2.2.2.2.2.1 hchk.1.1.2.2.2.2.2.2.1 hchk.1.1.2.2.2.2.2.2.2
    hchk.1.2 hchk.2

end A392329H1

theorem OMA.solution : OMA.R_oeis_a392329_R1_H1_R1_H2_R1.H1 :=
  A392329H1.proved
