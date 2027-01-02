-- Credit: @CainMinami
import OMAReductions.R_oeis_a005434_R1_H2_R1
import Mathlib

/-!
# Verification of the eleven initial even cases of Rowland's inequality

We establish an exact fiber recurrence for binary word autocorrelation sets
grouped by their least positive period (using an elementary crossing-period
argument for the binary extension step), encode autocorrelation sets as
natural-number bitmasks, and verify the resulting counts for lengths up to 35
by pure kernel reduction.
-/

namespace AutocorrelationBase

open Finset OMA.S_oeis_a005434

private def sigs (n : ℕ) : Finset (Finset ℕ) :=
  univ.image (@autocorrelation n)

private def minPer (n : ℕ) (s : Finset ℕ) : ℕ :=
  (insert n (s.erase 0)).min' (by simp)

private def lowCount (n : ℕ) : ℕ :=
  ((sigs n).filter (fun s => 2 * minPer n s ≤ n)).card

private def isPer (w : ℕ → Bool) (n q : ℕ) : Prop :=
  ∀ j : ℕ, j + q < n → w j = w (j + q)

private def wordSig (w : ℕ → Bool) (n : ℕ) : Finset ℕ :=
  autocorrelation (fun i : Fin n => w i.val)

private def shiftSet (p : ℕ) (s : Finset ℕ) : Finset ℕ :=
  insert 0 (s.image (· + p))

private def ExtOK (b p : ℕ) (s : Finset ℕ) : Prop :=
  b < p ∨ (p ∈ insert b s ∧ ∀ j ∈ s, 0 < j → j < p → p - j ∉ s)

private instance instDecidableExtOK (b p : ℕ) : DecidablePred (ExtOK b p) := fun s => by
  unfold ExtOK
  infer_instance

private lemma mem_wordSig (w : ℕ → Bool) (n q : ℕ) :
    q ∈ wordSig w n ↔ q < n ∧ isPer w n q := by
  simp only [wordSig, autocorrelation, mem_filter, mem_range, isPer]
  constructor
  · rintro ⟨hq, hw⟩
    exact ⟨hq, fun j hj => hw ⟨j, by omega⟩ hj⟩
  · rintro ⟨hq, hw⟩
    exact ⟨hq, fun j hj => hw j.val hj⟩

private lemma mem_sigs_iff (n : ℕ) (s : Finset ℕ) :
    s ∈ sigs n ↔ ∃ w : ℕ → Bool, wordSig w n = s := by
  classical
  simp only [sigs, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨fun i => if h : i < n then u ⟨i, h⟩ else false, ?_⟩
    exact congrArg autocorrelation (funext fun i => dif_pos i.isLt)
  · rintro ⟨w, rfl⟩
    exact ⟨fun i => w i.val, rfl⟩

private lemma zero_mem_wordSig {n : ℕ} (hn : 0 < n) (w : ℕ → Bool) :
    0 ∈ wordSig w n :=
  (mem_wordSig w n 0).mpr ⟨hn, fun _ _ => rfl⟩

private lemma sigs_zero : sigs 0 = {∅} := by
  ext s
  rw [mem_sigs_iff, mem_singleton]
  constructor
  · rintro ⟨w, rfl⟩
    ext q
    simp [mem_wordSig]
  · rintro rfl
    refine ⟨fun _ => false, ?_⟩
    ext q
    simp [mem_wordSig]

private lemma minPer_le (n : ℕ) (s : Finset ℕ) : minPer n s ≤ n :=
  min'_le _ _ (by simp)

private lemma minPer_pos {n : ℕ} (hn : 0 < n) (s : Finset ℕ) : 0 < minPer n s := by
  have hm : minPer n s ∈ insert n (s.erase 0) := min'_mem _ _
  rcases mem_insert.mp hm with h | h
  · omega
  · have := (mem_erase.mp h).1
    omega

private lemma minPer_le_of_mem {n q : ℕ} {s : Finset ℕ} (hq : q ≠ 0) (hs : q ∈ s) :
    minPer n s ≤ q :=
  min'_le _ _ (mem_insert_of_mem (mem_erase.mpr ⟨hq, hs⟩))

private lemma minPer_mem {n : ℕ} {s : Finset ℕ} (h : minPer n s < n) :
    minPer n s ∈ s := by
  have hm : minPer n s ∈ insert n (s.erase 0) := min'_mem _ _
  rcases mem_insert.mp hm with heq | hmem
  · omega
  · exact (mem_erase.mp hmem).2

private lemma shiftSet_injective {p : ℕ} (hp : 0 < p) : Function.Injective (shiftSet p) := by
  intro s t h
  ext q
  have hmem : q + p ∈ shiftSet p s ↔ q + p ∈ shiftSet p t := by rw [h]
  simp only [shiftSet, mem_insert, mem_image, show q + p ≠ 0 by omega, false_or,
    Nat.add_right_cancel_iff] at hmem
  simpa using hmem

private lemma minPer_shiftSet {p n : ℕ} (hp : 0 < p) (hpn : p < n)
    {s : Finset ℕ} (h0 : 0 ∈ s) : minPer n (shiftSet p s) = p := by
  apply le_antisymm
  · apply minPer_le_of_mem (by omega)
    exact mem_insert_of_mem (mem_image.mpr ⟨0, h0, Nat.zero_add p⟩)
  · apply le_min'
    intro q hq
    simp only [mem_insert, mem_erase, shiftSet, mem_image] at hq
    rcases hq with rfl | ⟨hq0, rfl | ⟨r, _, rfl⟩⟩ <;> omega

private lemma cut_wordSig {p b : ℕ} (hp : 0 < p) (hb : 0 < b) (w : ℕ → Bool)
    (hbase : minPer (p + b) (wordSig w (p + b)) = p) :
    wordSig w (p + b) = shiftSet p (wordSig w b) := by
  have hpmem : p ∈ wordSig w (p + b) := by
    have hlt : minPer (p + b) (wordSig w (p + b)) < p + b := by omega
    have hm := minPer_mem hlt
    rwa [hbase] at hm
  have hper : isPer w (p + b) p := ((mem_wordSig w (p + b) p).mp hpmem).2
  ext q
  simp only [shiftSet, mem_insert, mem_image]
  by_cases hq0 : q = 0
  · subst hq0
    simp [zero_mem_wordSig (by omega : 0 < p + b)]
  · constructor
    · intro hq
      obtain ⟨hqlt, hqw⟩ := (mem_wordSig w (p + b) q).mp hq
      have hple : p ≤ q := hbase ▸ minPer_le_of_mem hq0 hq
      refine Or.inr ⟨q - p, ?_, by omega⟩
      apply (mem_wordSig w b (q - p)).mpr
      refine ⟨by omega, fun j hj => ?_⟩
      have h1 := hqw j (by omega)
      have h2 := hper (j + (q - p)) (by omega)
      rw [show j + (q - p) + p = j + q by omega] at h2
      exact h1.trans h2.symm
    · rintro (rfl | ⟨r, hr, rfl⟩)
      · exact False.elim (hq0 rfl)
      · obtain ⟨hrlt, hrw⟩ := (mem_wordSig w b r).mp hr
        apply (mem_wordSig w (p + b) (r + p)).mpr
        refine ⟨by omega, fun j hj => ?_⟩
        have h1 := hrw j (by omega)
        have h2 := hper (j + r) (by omega)
        rw [show j + (r + p) = j + r + p by omega]
        exact h1.trans h2

private lemma periodic_mod {w : ℕ → Bool} {p : ℕ} (hp : 0 < p)
    (hper : ∀ j, w (j + p) = w j) (j : ℕ) : w j = w (j % p) := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases hjp : j < p
    · rw [Nat.mod_eq_of_lt hjp]
    · have hsub : j - p + p = j := by omega
      calc w j = w (j - p + p) := by rw [hsub]
        _ = w (j - p) := hper (j - p)
        _ = w ((j - p) % p) := ih (j - p) (by omega)
        _ = w (j % p) := by nth_rw 2 [← hsub]; rw [Nat.add_mod_right]

/-- Elementary crossing-period binary extension for `0 < b < p`. -/
private lemma short_extension {b p : ℕ} (hb : 0 < b) (hbp : b < p) (u : ℕ → Bool) :
    ∃ w : ℕ → Bool, wordSig w (p + b) = shiftSet p (wordSig u b) := by
  let pad (c : Bool) (j : ℕ) : Bool := if j % p < b then u (j % p) else c
  have pad_per (c : Bool) (j : ℕ) : pad c (j + p) = pad c j := by
    simp [pad]
  have pad_head (c : Bool) {j : ℕ} (hj : j < b) : pad c j = u j := by
    simp [pad, Nat.mod_eq_of_lt (by omega : j < p), hj]
  have pad_mid (c : Bool) {j : ℕ} (h1 : b ≤ j) (h2 : j < p) : pad c j = c := by
    simp [pad, Nat.mod_eq_of_lt h2, Nat.not_lt_of_ge h1]
  have reduce (c : Bool) (q : ℕ) (hq0 : 0 < q) (hqp : q < p) (hw : isPer (pad c) (p + b) q) :
      ∃ d : ℕ, 0 < d ∧ d ≤ b ∧ isPer (pad c) (p + b) d := by
    by_cases hqb : q ≤ b
    · exact ⟨q, hq0, hqb, hw⟩
    · have hconst_head : ∀ j < b, pad c j = c := by
        intro j
        induction j using Nat.strong_induction_on with
        | h j ih =>
          intro hj
          have hstep := hw j (by omega)
          rw [hstep]
          by_cases hlt : j + q < p
          · exact pad_mid c (by omega) hlt
          · have he : j + q = (j + q - p) + p := by omega
            rw [he, pad_per]
            exact ih (j + q - p) (by omega) (by omega)
      have hconst_all : ∀ j, pad c j = c := by
        intro j
        rw [periodic_mod (by omega : 0 < p) (pad_per c) j]
        have hlt := Nat.mod_lt j (by omega : 0 < p)
        by_cases hsm : j % p < b
        · exact hconst_head (j % p) hsm
        · exact pad_mid c (by omega) hlt
      exact ⟨1, by omega, hb, fun j _ => (hconst_all j).trans (hconst_all (j + 1)).symm⟩
  have hexists_c : ∃ c : Bool, ∀ q, 0 < q → q < p → ¬ isPer (pad c) (p + b) q := by
    by_contra! hboth
    obtain ⟨qF, hqF0, hqFp, hwF⟩ := hboth false
    obtain ⟨qT, hqT0, hqTp, hwT⟩ := hboth true
    obtain ⟨d, hd0, hdb, hwd⟩ := reduce false qF hqF0 hqFp hwF
    obtain ⟨e, he0, heb, hwe⟩ := reduce true qT hqT0 hqTp hwT
    have hval : ∀ (c : Bool) (r : ℕ), 0 < r → r ≤ b → isPer (pad c) (p + b) r → u (r - 1) = c := by
      intro c r hr0 hrb hwr
      have h1 := hwr (p - 1) (by omega)
      rw [pad_mid c (by omega) (by omega)] at h1
      have h2 : p - 1 + r = (r - 1) + p := by omega
      rw [h2, pad_per, pad_head c (by omega)] at h1
      exact h1.symm
    have hud : u (d - 1) = false := hval false d hd0 hdb hwd
    have hue : u (e - 1) = true := hval true e he0 heb hwe
    have hFidx : pad false (d + e - 1) = true := by
      have h1 := hwd (e - 1) (by omega)
      rw [pad_head false (by omega), hue, show e - 1 + d = d + e - 1 by omega] at h1
      exact h1.symm
    have hTidx : pad true (d + e - 1) = false := by
      have h1 := hwe (d - 1) (by omega)
      rw [pad_head true (by omega), hud, show d - 1 + e = d + e - 1 by omega] at h1
      exact h1.symm
    simp only [pad] at hFidx hTidx
    by_cases hmod : (d + e - 1) % p < b
    · rw [if_pos hmod] at hFidx hTidx
      exact Bool.false_ne_true (hTidx.symm.trans hFidx)
    · rw [if_neg hmod] at hFidx
      exact Bool.false_ne_true hFidx
  obtain ⟨c, hnoshort⟩ := hexists_c
  refine ⟨pad c, ?_⟩
  ext q
  simp only [shiftSet, mem_insert, mem_image]
  by_cases hq0 : q = 0
  · subst hq0
    simp [zero_mem_wordSig (by omega : 0 < p + b)]
  · by_cases hqp : q < p
    · have hnot : q ∉ wordSig (pad c) (p + b) := fun hm =>
        hnoshort q (by omega) hqp ((mem_wordSig _ _ _).mp hm).2
      constructor
      · exact fun h => False.elim (hnot h)
      · rintro (rfl | ⟨r, _, hr⟩) <;> omega
    · constructor
      · intro hq
        obtain ⟨hqlt, hqw⟩ := (mem_wordSig _ _ _).mp hq
        refine Or.inr ⟨q - p, ?_, by omega⟩
        apply (mem_wordSig u b (q - p)).mpr
        refine ⟨by omega, fun j hj => ?_⟩
        have h1 := hqw j (by omega)
        rw [pad_head c (by omega), show j + q = j + (q - p) + p by omega,
          pad_per, pad_head c (by omega)] at h1
        exact h1
      · rintro (rfl | ⟨r, hr, rfl⟩)
        · exact False.elim (hq0 rfl)
        · obtain ⟨hrlt, hrw⟩ := (mem_wordSig u b r).mp hr
          apply (mem_wordSig _ _ _).mpr
          refine ⟨by omega, fun j hj => ?_⟩
          rw [pad_head c (by omega), show j + (r + p) = j + r + p by omega,
            pad_per, pad_head c (by omega)]
          exact hrw j (by omega)

/-- Exact fiber characterization of autocorrelation spectra with least positive period `p`. -/
private theorem fiber_eq {b p : ℕ} (hp : 0 < p) :
    ((sigs (p + b)).filter (fun t => minPer (p + b) t = p)) =
      ((sigs b).filter (ExtOK b p)).image (shiftSet p) := by
  by_cases hb0 : b = 0
  · subst hb0
    rw [Nat.add_zero, sigs_zero]
    have hok : ExtOK 0 p ∅ := Or.inl hp
    ext t
    simp only [filter_singleton, if_pos hok, image_singleton, shiftSet, image_empty,
      insert_empty_eq, mem_filter, mem_singleton]
    constructor
    · rintro ⟨ht, hmin⟩
      obtain ⟨w, rfl⟩ := (mem_sigs_iff p t).mp ht
      ext q
      rw [mem_singleton]
      constructor
      · intro hq
        by_contra hq0
        have hle := minPer_le_of_mem (n := p) hq0 hq
        have hlt := ((mem_wordSig w p q).mp hq).1
        omega
      · rintro rfl
        exact zero_mem_wordSig hp w
    · rintro rfl
      refine ⟨?_, ?_⟩
      · apply (mem_sigs_iff p {0}).mpr
        refine ⟨fun j => decide (j = 0), ?_⟩
        ext q
        rw [mem_wordSig, mem_singleton]
        constructor
        · rintro ⟨hq, hw⟩
          have h0 := hw 0 (by simpa using hq)
          simpa using h0.symm
        · rintro rfl
          exact ⟨hp, fun _ _ => rfl⟩
      · simp [minPer]
  · have hb : 0 < b := by omega
    by_cases hbp : b < p
    · ext t
      simp only [mem_filter, mem_image, ExtOK, hbp, true_or, and_true]
      constructor
      · rintro ⟨ht, hmin⟩
        obtain ⟨w, rfl⟩ := (mem_sigs_iff (p + b) t).mp ht
        exact ⟨wordSig w b, (mem_sigs_iff b _).mpr ⟨w, rfl⟩, (cut_wordSig hp hb w hmin).symm⟩
      · rintro ⟨s, hs, rfl⟩
        obtain ⟨u, rfl⟩ := (mem_sigs_iff b s).mp hs
        obtain ⟨w, hw⟩ := short_extension hb hbp u
        refine ⟨(mem_sigs_iff (p + b) _).mpr ⟨w, hw⟩, ?_⟩
        exact minPer_shiftSet hp (by omega) (zero_mem_wordSig hb u)
    · ext t
      rw [mem_filter, mem_image]
      constructor
      · rintro ⟨ht, hmin⟩
        obtain ⟨w, rfl⟩ := (mem_sigs_iff (p + b) t).mp ht
        have hcut := cut_wordSig hp hb w hmin
        have hpmem : p ∈ wordSig w (p + b) := by
          have hlt : minPer (p + b) (wordSig w (p + b)) < p + b := by omega
          have hm := minPer_mem hlt
          rwa [hmin] at hm
        have hper : isPer w (p + b) p := ((mem_wordSig w (p + b) p).mp hpmem).2
        refine ⟨wordSig w b, mem_filter.mpr ⟨(mem_sigs_iff b _).mpr ⟨w, rfl⟩, Or.inr ⟨?_, ?_⟩⟩,
          hcut.symm⟩
        · by_cases hpb : p = b
          · exact mem_insert.mpr (Or.inl hpb)
          · exact mem_insert.mpr (Or.inr ((mem_wordSig w b p).mpr
              ⟨by omega, fun j hj => hper j (by omega)⟩))
        · intro k hk hk0 hkp hsub
          have hkw : isPer w b k := ((mem_wordSig w b k).mp hk).2
          have hsw : isPer w b (p - k) := ((mem_wordSig w b (p - k)).mp hsub).2
          have hsmall : k ∈ wordSig w (p + b) := by
            apply (mem_wordSig w (p + b) k).mpr
            refine ⟨by omega, fun j hj => ?_⟩
            by_cases h1 : j + k < b
            · exact hkw j h1
            · by_cases h2 : p ≤ j
              · have e1 := hper (j - p) (by omega)
                have e2 := hper (j - p + k) (by omega)
                rw [show j - p + p = j by omega] at e1
                rw [show j - p + k + p = j + k by omega] at e2
                exact e1.symm.trans ((hkw (j - p) (by omega)).trans e2)
              · have e1 := hsw (j + k - p) (by omega)
                have e2 := hper (j + k - p) (by omega)
                rw [show j + k - p + (p - k) = j by omega] at e1
                rw [show j + k - p + p = j + k by omega] at e2
                exact e1.symm.trans e2
          have hle := minPer_le_of_mem (n := p + b) (by omega) hsmall
          omega
      · rintro ⟨s, hs, rfl⟩
        obtain ⟨hs, hok⟩ := mem_filter.mp hs
        obtain ⟨hpin, hprim⟩ := hok.resolve_left hbp
        obtain ⟨u, rfl⟩ := (mem_sigs_iff b s).mp hs
        let w (i : ℕ) : Bool := if i < b then u i else u (i - p)
        have hhead : wordSig w b = wordSig u b := by
          apply congrArg autocorrelation
          funext i
          exact if_pos i.isLt
        have hper : isPer w (p + b) p := by
          intro j hj
          simp only [w, if_pos (show j < b by omega)]
          split_ifs with hjp
          · rcases mem_insert.mp hpin with hpeq | hpmem
            · omega
            · exact ((mem_wordSig u b p).mp hpmem).2 j hjp
          · simp
        have hpmem : p ∈ wordSig w (p + b) :=
          (mem_wordSig w (p + b) p).mpr ⟨by omega, hper⟩
        have hmin : minPer (p + b) (wordSig w (p + b)) = p := by
          apply le_antisymm (minPer_le_of_mem (by omega) hpmem)
          by_contra! hlt
          set k := minPer (p + b) (wordSig w (p + b))
          have hk0 : 0 < k := minPer_pos (by omega) _
          have hkmem : k ∈ wordSig w (p + b) := minPer_mem (by omega)
          have hkw : isPer w (p + b) k := ((mem_wordSig w (p + b) k).mp hkmem).2
          have hk_in : k ∈ wordSig w b :=
            (mem_wordSig w b k).mpr ⟨by omega, fun j hj => hkw j (by omega)⟩
          have hsub_in : p - k ∈ wordSig w b := by
            apply (mem_wordSig w b (p - k)).mpr
            refine ⟨by omega, fun j hj => ?_⟩
            have e1 := hper j (by omega)
            have e2 := hkw (j + (p - k)) (by omega)
            rw [show j + (p - k) + k = j + p by omega] at e2
            exact e1.trans e2.symm
          rw [hhead] at hk_in hsub_in
          exact hprim k hk_in hk0 hlt hsub_in
        have hcut := cut_wordSig hp hb w hmin
        rw [hhead] at hcut
        exact ⟨(mem_sigs_iff (p + b) _).mpr ⟨w, hcut⟩, hcut ▸ hmin⟩

/-! ### Bitmask representation and dynamic programming -/

private def hasBit (m i : ℕ) : Bool :=
  (m / 2 ^ i) % 2 == 1

private def maskSet (n m : ℕ) : Finset ℕ :=
  (range n).filter (fun i => hasBit m i = true)

private def noPairSumAux (m p : ℕ) : ℕ → Bool
  | 0 => true
  | j + 1 =>
    if hasBit m (j + 1) && hasBit m (p - (j + 1)) then false
    else noPairSumAux m p j

private def noPairSum (m p : ℕ) : Bool :=
  noPairSumAux m p (p / 2)

private def goodLow (b p m : ℕ) : Bool :=
  (p == b || hasBit m p) && noPairSum m p

private def shiftMask (p m : ℕ) : ℕ :=
  1 + m * 2 ^ p

private def stepRows (p b : ℕ) : List (List ℕ) → List ℕ
  | [] => []
  | r :: rs =>
    let cur :=
      if b < p then r.map (shiftMask p)
      else (r.filter (goodLow b p)).map (shiftMask p)
    cur ++ stepRows (p + 1) (b - 1) rs

private def countLowAux (p b : ℕ) : List (List ℕ) → ℕ
  | [] => 0
  | r :: rs =>
    if b < p then 0
    else (r.filter (goodLow b p)).length + countLowAux (p + 1) (b - 1) rs

private def buildAll : ℕ → List (List ℕ) × List ℕ × List ℕ
  | 0 => ([[0]], [1], [1])
  | n + 1 =>
    match buildAll n with
    | (prev, lows, as) =>
      let row := stepRows 1 n prev
      let lowN := countLowAux 1 n prev
      (row :: prev, lowN :: lows, row.length :: as)

private def summary35 : List ℕ × List ℕ :=
  match buildAll 34 with
  | (prev, lows, as) => (countLowAux 1 34 prev :: lows, as)

private def expectedLowsRev : List ℕ :=
  [243, 249, 192, 195, 154, 165, 132, 132, 109, 111, 77, 81, 67, 69, 49, 51, 37, 39,
   27, 27, 22, 22, 12, 13, 10, 10, 6, 6, 3, 4, 2, 2, 1, 1, 0, 1]

private def expectedAsRev : List ℕ :=
  [595, 538, 479, 438, 392, 359, 312, 289, 254, 220, 194, 180, 155, 135, 116, 102, 87,
   75, 62, 57, 47, 37, 30, 27, 21, 17, 13, 10, 8, 6, 4, 3, 2, 1, 1]

private lemma two_pow_ge_two {k : ℕ} (hk : 0 < k) : 2 ≤ 2 ^ k := by
  have := Nat.pow_le_pow_right (by omega : 0 < 2) hk
  simpa using this

private lemma hasBit_shiftMask_zero {p m : ℕ} (hp : 0 < p) :
    hasBit (shiftMask p m) 0 = true := by
  unfold hasBit shiftMask
  obtain ⟨k, hk⟩ : 2 ∣ 2 ^ p := dvd_pow_self 2 (by omega)
  rw [pow_zero, Nat.div_one, hk, Nat.mul_left_comm]
  simp only [beq_iff_eq, Nat.add_mul_mod_self_left]

private lemma hasBit_shiftMask_lt {p q m : ℕ} (hq0 : 0 < q) (hqp : q < p) :
    hasBit (shiftMask p m) q = false := by
  unfold hasBit shiftMask
  have hpow : 2 ^ p = 2 ^ (p - q) * 2 ^ q := by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
  have hge : 2 ≤ 2 ^ q := two_pow_ge_two hq0
  have hpos : 0 < 2 ^ q := by omega
  have hdiv : (1 + m * 2 ^ p) / 2 ^ q = m * 2 ^ (p - q) := by
    rw [hpow, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ hpos,
      Nat.div_eq_of_lt (by omega : 1 < 2 ^ q), Nat.zero_add]
  rw [hdiv]
  obtain ⟨k, hk⟩ : 2 ∣ 2 ^ (p - q) := dvd_pow_self 2 (by omega)
  rw [hk, Nat.mul_left_comm]
  simp only [beq_eq_false_iff_ne, Nat.mul_mod_right, ne_eq, zero_ne_one, not_false_eq_true]

private lemma hasBit_shiftMask_ge {p q m : ℕ} (hp : 0 < p) (hpq : p ≤ q) :
    hasBit (shiftMask p m) q = hasBit m (q - p) := by
  unfold hasBit shiftMask
  have hpow : 2 ^ q = 2 ^ p * 2 ^ (q - p) := by
    rw [← pow_add, Nat.add_sub_of_le hpq]
  have hge : 2 ≤ 2 ^ p := two_pow_ge_two hp
  have hpos : 0 < 2 ^ p := by omega
  have hdiv1 : (1 + m * 2 ^ p) / 2 ^ p = m := by
    rw [Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt (by omega : 1 < 2 ^ p), Nat.zero_add]
  rw [hpow, ← Nat.div_div_eq_div_mul, hdiv1]

private lemma maskSet_shiftMask {p b m : ℕ} (hp : 0 < p) :
    maskSet (p + b) (shiftMask p m) = shiftSet p (maskSet b m) := by
  ext q
  simp only [maskSet, shiftSet, mem_filter, mem_range, mem_insert, mem_image]
  by_cases hq0 : q = 0
  · subst hq0
    simp [hasBit_shiftMask_zero hp, show 0 < p + b by omega]
  · by_cases hqp : q < p
    · simp only [hasBit_shiftMask_lt (by omega) hqp, Bool.false_eq_true, and_false, false_iff,
        not_or, not_exists, not_and]
      exact ⟨hq0, fun _ _ _ => by omega⟩
    · rw [hasBit_shiftMask_ge hp (by omega)]
      constructor
      · rintro ⟨hqlt, hbit⟩
        exact Or.inr ⟨q - p, ⟨by omega, hbit⟩, by omega⟩
      · rintro (rfl | ⟨r, ⟨hrlt, hbit⟩, rfl⟩)
        · exact False.elim (hq0 rfl)
        · rw [Nat.add_sub_cancel]
          exact ⟨by omega, hbit⟩

private lemma noPairSumAux_iff (m p k : ℕ) :
    noPairSumAux m p k = true ↔
      ∀ j, 1 ≤ j → j ≤ k → ¬ (hasBit m j = true ∧ hasBit m (p - j) = true) := by
  induction k with
  | zero =>
    simp only [noPairSumAux, true_iff]
    intro j hj1 hj0
    omega
  | succ k ih =>
    unfold noPairSumAux
    by_cases h : (hasBit m (k + 1) && hasBit m (p - (k + 1))) = true
    · rw [if_pos h]
      simp only [Bool.false_eq_true, false_iff, not_forall, not_not]
      rw [Bool.and_eq_true] at h
      exact ⟨k + 1, by omega, by omega, h⟩
    · rw [if_neg h, ih]
      simp only [Bool.and_eq_true, not_and] at h
      constructor
      · intro hall j hj1 hjk ⟨h1, h2⟩
        by_cases hje : j = k + 1
        · subst hje
          exact h h1 h2
        · exact hall j hj1 (by omega) ⟨h1, h2⟩
      · intro hall j hj1 hjk
        exact hall j hj1 (by omega)

private lemma noPairSum_iff (m p : ℕ) :
    noPairSum m p = true ↔
      ∀ j, 0 < j → j < p → hasBit m j = true → hasBit m (p - j) ≠ true := by
  rw [noPairSum, noPairSumAux_iff]
  constructor
  · intro h j hj0 hjp hbj hbpj
    by_cases hle : j ≤ p / 2
    · exact h j (by omega) hle ⟨hbj, hbpj⟩
    · have h1 : 1 ≤ p - j := by omega
      have h2 : p - j ≤ p / 2 := by omega
      have h3 : p - (p - j) = j := by omega
      have hbj' : hasBit m (p - (p - j)) = true := by rwa [h3]
      exact h (p - j) h1 h2 ⟨hbpj, hbj'⟩
  · intro h j hj1 hjle ⟨h1, h2⟩
    exact h j (by omega) (by omega) h1 h2

private lemma goodLow_iff {b p m : ℕ} (hpb : p ≤ b) :
    goodLow b p m = true ↔ ExtOK b p (maskSet b m) := by
  unfold goodLow ExtOK
  have hnb : ¬ b < p := by omega
  simp only [hnb, false_or, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, noPairSum_iff,
    maskSet, mem_insert, mem_filter, mem_range, not_and]
  constructor
  · rintro ⟨hpbit, hpair⟩
    refine ⟨?_, fun j ⟨_, hjb⟩ hj0 hjp _ => hpair j hj0 hjp hjb⟩
    rcases hpbit with rfl | hbit
    · exact Or.inl rfl
    · by_cases hpe : p = b
      · exact Or.inl hpe
      · exact Or.inr ⟨by omega, hbit⟩
  · rintro ⟨hpin, hpair⟩
    refine ⟨?_, fun j hj0 hjp hjb => hpair j ⟨by omega, hjb⟩ hj0 hjp (by omega)⟩
    rcases hpin with rfl | ⟨_, hbit⟩
    · exact Or.inl rfl
    · exact Or.inr hbit

private lemma map_filter_of_iff {α β : Type*}
    (f : α → β) (q : α → Bool) (P : β → Prop) [DecidablePred P]
    (hiff : ∀ x, q x = true ↔ P (f x)) (l : List α) :
    (l.filter q).map f = (l.map f).filter (fun y => decide (P y)) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    by_cases h : q x = true
    · simp [h, (hiff x).mp h, ih]
    · have hf : q x = false := Bool.eq_false_iff.mpr h
      have hnp : ¬ P (f x) := mt (hiff x).mpr h
      simp [hf, hnp, ih]

private lemma toFinset_map_eq {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α → β) (l : List α) :
    (l.map f).toFinset = l.toFinset.image f := by
  ext y
  simp

private def RowOK (k : ℕ) (r : List ℕ) : Prop :=
  (r.map (maskSet k)).Nodup ∧ (r.map (maskSet k)).toFinset = sigs k

private def HistInv : ℕ → List (List ℕ) → Prop
  | 0, H => ∃ r, H = [r] ∧ RowOK 0 r
  | b + 1, H => ∃ r H', H = r :: H' ∧ RowOK (b + 1) r ∧ HistInv b H'

private lemma cur_row_spec {p b : ℕ} {r : List ℕ} (hp : 0 < p) (hr : RowOK b r) :
    let cur :=
      if b < p then r.map (shiftMask p)
      else (r.filter (goodLow b p)).map (shiftMask p)
    (cur.map (maskSet (p + b))).Nodup ∧
      (cur.map (maskSet (p + b))).toFinset =
        (sigs (p + b)).filter (fun t => minPer (p + b) t = p) := by
  dsimp only
  have hmap : ∀ l : List ℕ,
      (l.map (shiftMask p)).map (maskSet (p + b)) = (l.map (maskSet b)).map (shiftSet p) := by
    intro l
    simp only [List.map_map]
    exact List.map_congr_left fun m _ => maskSet_shiftMask hp
  by_cases hbp : b < p
  · rw [if_pos hbp, hmap]
    refine ⟨hr.1.map (shiftSet_injective hp), ?_⟩
    rw [toFinset_map_eq, hr.2, fiber_eq hp]
    congr 1
    ext s
    simp [ExtOK, hbp]
  · rw [if_neg hbp, hmap]
    have hfilt : (r.filter (goodLow b p)).map (maskSet b) =
        (r.map (maskSet b)).filter (fun s => decide (ExtOK b p s)) :=
      map_filter_of_iff (maskSet b) (goodLow b p) (ExtOK b p) (fun _ => goodLow_iff (by omega)) r
    rw [hfilt]
    refine ⟨(hr.1.filter _).map (shiftSet_injective hp), ?_⟩
    rw [toFinset_map_eq, List.toFinset_filter, hr.2, fiber_eq hp]
    congr 1
    ext s
    simp

private lemma stepRows_spec : ∀ {b p : ℕ} {H : List (List ℕ)},
    0 < p → HistInv b H →
    ((stepRows p b H).map (maskSet (p + b))).Nodup ∧
      ((stepRows p b H).map (maskSet (p + b))).toFinset =
        (sigs (p + b)).filter (fun t => p ≤ minPer (p + b) t)
  | 0, p, H, hp, hinv => by
    obtain ⟨r, rfl, hr⟩ := hinv
    have hcur := cur_row_spec hp hr
    simp only [stepRows, List.append_nil, Nat.add_zero] at hcur ⊢
    refine ⟨hcur.1, hcur.2.trans ?_⟩
    ext t
    simp only [mem_filter]
    constructor
    · rintro ⟨ht, hmin⟩
      exact ⟨ht, by omega⟩
    · rintro ⟨ht, hle⟩
      have := minPer_le p t
      exact ⟨ht, by omega⟩
  | b + 1, p, H, hp, hinv => by
    obtain ⟨r, H', rfl, hr, hinv'⟩ := hinv
    have hcur := cur_row_spec hp hr
    have hrest := stepRows_spec (b := b) (p := p + 1) (by omega) hinv'
    have heq : p + (b + 1) = (p + 1) + b := by omega
    rw [heq] at hcur ⊢
    simp only [stepRows, Nat.add_sub_cancel, List.map_append, List.toFinset_append]
    refine ⟨?_, ?_⟩
    · rw [List.nodup_append]
      refine ⟨hcur.1, hrest.1, fun x hx y hy hxy => ?_⟩
      subst hxy
      have hx' : x ∈ ((sigs ((p + 1) + b)).filter (fun t => minPer ((p + 1) + b) t = p)) := by
        rw [← hcur.2]
        exact List.mem_toFinset.mpr hx
      have hy' : x ∈ ((sigs ((p + 1) + b)).filter (fun t => p + 1 ≤ minPer ((p + 1) + b) t)) := by
        rw [← hrest.2]
        exact List.mem_toFinset.mpr hy
      have h1 := (mem_filter.mp hx').2
      have h2 := (mem_filter.mp hy').2
      omega
    · rw [hcur.2, hrest.2]
      ext t
      simp only [mem_union, mem_filter]
      constructor
      · rintro (⟨ht, h1⟩ | ⟨ht, h2⟩) <;> exact ⟨ht, by omega⟩
      · rintro ⟨ht, hle⟩
        by_cases hpe : minPer ((p + 1) + b) t = p
        · exact Or.inl ⟨ht, hpe⟩
        · exact Or.inr ⟨ht, by omega⟩

private lemma countLowAux_spec : ∀ {b p : ℕ} {H : List (List ℕ)},
    0 < p → HistInv b H →
    countLowAux p b H =
      ((sigs (p + b)).filter (fun t => p ≤ minPer (p + b) t ∧ 2 * minPer (p + b) t ≤ p + b)).card
  | 0, p, H, hp, hinv => by
    obtain ⟨r, rfl, _⟩ := hinv
    simp only [countLowAux, if_pos hp, Nat.add_zero]
    symm
    rw [card_eq_zero, filter_eq_empty_iff]
    intro t _
    omega
  | b + 1, p, H, hp, hinv => by
    obtain ⟨r, H', rfl, hr, hinv'⟩ := hinv
    by_cases hbp : b + 1 < p
    · simp only [countLowAux, if_pos hbp]
      symm
      rw [card_eq_zero, filter_eq_empty_iff]
      intro t _
      omega
    · simp only [countLowAux, if_neg hbp, Nat.add_sub_cancel]
      have hrest := countLowAux_spec (b := b) (p := p + 1) (by omega) hinv'
      have heq : p + (b + 1) = (p + 1) + b := by omega
      rw [hrest, heq]
      have hfilt : (r.filter (goodLow (b + 1) p)).map (maskSet (b + 1)) =
          (r.map (maskSet (b + 1))).filter (fun s => decide (ExtOK (b + 1) p s)) :=
        map_filter_of_iff (maskSet (b + 1)) (goodLow (b + 1) p) (ExtOK (b + 1) p)
          (fun _ => goodLow_iff (by omega)) r
      have hlen : (r.filter (goodLow (b + 1) p)).length =
          ((sigs ((p + 1) + b)).filter (fun t => minPer ((p + 1) + b) t = p)).card := by
        calc (r.filter (goodLow (b + 1) p)).length
            = ((r.filter (goodLow (b + 1) p)).map (maskSet (b + 1))).length :=
                (List.length_map _).symm
          _ = ((r.filter (goodLow (b + 1) p)).map (maskSet (b + 1))).toFinset.card :=
                (List.toFinset_card_of_nodup (hfilt ▸ hr.1.filter _)).symm
          _ = ((sigs (b + 1)).filter (ExtOK (b + 1) p)).card := by
                rw [hfilt, List.toFinset_filter, hr.2]
                apply congrArg Finset.card
                ext s
                simp
          _ = (((sigs (b + 1)).filter (ExtOK (b + 1) p)).image (shiftSet p)).card :=
                (card_image_of_injective _ (shiftSet_injective hp)).symm
          _ = ((sigs ((p + 1) + b)).filter (fun t => minPer ((p + 1) + b) t = p)).card := by
                rw [← heq, fiber_eq hp]
      rw [hlen]
      have hdisj : Disjoint
          ((sigs ((p + 1) + b)).filter (fun t => minPer ((p + 1) + b) t = p))
          ((sigs ((p + 1) + b)).filter (fun t =>
            p + 1 ≤ minPer ((p + 1) + b) t ∧ 2 * minPer ((p + 1) + b) t ≤ (p + 1) + b)) := by
        rw [disjoint_left]
        intro t ht1 ht2
        have h1 := (mem_filter.mp ht1).2
        have h2 := (mem_filter.mp ht2).2.1
        omega
      rw [← card_union_of_disjoint hdisj]
      apply congrArg Finset.card
      ext t
      simp only [mem_union, mem_filter]
      constructor
      · rintro (⟨ht, h1⟩ | ⟨ht, h2, h3⟩)
        · exact ⟨ht, by omega, by omega⟩
        · exact ⟨ht, by omega, h3⟩
      · rintro ⟨ht, h1, h2⟩
        by_cases hpe : minPer ((p + 1) + b) t = p
        · exact Or.inl ⟨ht, hpe⟩
        · exact Or.inr ⟨ht, by omega, h2⟩

private lemma rowOK_zero : RowOK 0 [0] := by
  refine ⟨by simp, ?_⟩
  rw [sigs_zero]
  ext s
  simp [maskSet]

private lemma lowCount_zero : lowCount 0 = 1 := by
  unfold lowCount
  rw [sigs_zero, filter_singleton, if_pos (by simp [minPer])]
  simp

private lemma a_zero : a 0 = 1 := by
  change (sigs 0).card = 1
  rw [sigs_zero]
  simp

private lemma buildAll_spec (n : ℕ) :
    let res := buildAll n
    HistInv n res.1 ∧
      (∀ m ≤ n, res.2.1.getD (n - m) 0 = lowCount m) ∧
      (∀ m ≤ n, res.2.2.getD (n - m) 0 = a m) := by
  induction n with
  | zero =>
    refine ⟨⟨[0], rfl, rowOK_zero⟩, ?_, ?_⟩
    · intro m hm
      have hm0 : m = 0 := by omega
      subst hm0
      simpa [buildAll] using lowCount_zero.symm
    · intro m hm
      have hm0 : m = 0 := by omega
      subst hm0
      simpa [buildAll] using a_zero.symm
  | succ n ih =>
    rcases h : buildAll n with ⟨prev, lows, as⟩
    rw [h] at ih
    obtain ⟨hhist, hlows, has⟩ := ih
    have hstep := stepRows_spec (b := n) (p := 1) (by omega) hhist
    have hrow : RowOK (n + 1) (stepRows 1 n prev) := by
      have heq : 1 + n = n + 1 := by omega
      rw [heq] at hstep
      refine ⟨hstep.1, hstep.2.trans ?_⟩
      ext t
      simp only [mem_filter, and_iff_left_iff_imp]
      intro _
      exact minPer_pos (by omega) t
    have hlowN : countLowAux 1 n prev = lowCount (n + 1) := by
      have hc := countLowAux_spec (b := n) (p := 1) (by omega) hhist
      have heq : 1 + n = n + 1 := by omega
      rw [heq] at hc
      rw [hc]
      unfold lowCount
      apply congrArg Finset.card
      ext t
      have hp : 1 ≤ minPer (n + 1) t := minPer_pos (n := n + 1) (by omega) t
      simp [hp]
    have haN : (stepRows 1 n prev).length = a (n + 1) := by
      calc (stepRows 1 n prev).length
          = ((stepRows 1 n prev).map (maskSet (n + 1))).length := (List.length_map _).symm
        _ = ((stepRows 1 n prev).map (maskSet (n + 1))).toFinset.card :=
              (List.toFinset_card_of_nodup hrow.1).symm
        _ = (sigs (n + 1)).card := by rw [hrow.2]
        _ = a (n + 1) := rfl
    simp only [buildAll, h]
    refine ⟨⟨stepRows 1 n prev, prev, rfl, hrow, hhist⟩, ?_, ?_⟩
    · intro m hm
      by_cases hmn : m = n + 1
      · subst hmn
        simp [hlowN]
      · rw [show n + 1 - m = (n - m) + 1 by omega]
        simpa using hlows m (by omega)
    · intro m hm
      by_cases hmn : m = n + 1
      · subst hmn
        simp [haN]
      · rw [show n + 1 - m = (n - m) + 1 by omega]
        simpa using has m (by omega)

private theorem summary35_eq : summary35 = (expectedLowsRev, expectedAsRev) := by
  decide +kernel

private lemma lowCount_eq (m : ℕ) (hm : m ≤ 35) :
    lowCount m = expectedLowsRev.getD (35 - m) 0 := by
  have hspec := buildAll_spec 34
  rcases h : buildAll 34 with ⟨prev, lows, as⟩
  rw [h] at hspec
  obtain ⟨hhist, hlows, _⟩ := hspec
  have hsum : summary35.1 = expectedLowsRev := congrArg Prod.fst summary35_eq
  rw [← hsum]
  simp only [summary35, h]
  by_cases hm35 : m = 35
  · subst hm35
    have hc := countLowAux_spec (b := 34) (p := 1) (by omega) hhist
    change countLowAux 1 34 prev = ((sigs 35).filter (fun t =>
      1 ≤ minPer 35 t ∧ 2 * minPer 35 t ≤ 35)).card at hc
    simp only [Nat.sub_self, List.getD_cons_zero]
    rw [hc]
    unfold lowCount
    apply congrArg Finset.card
    ext t
    have hp : 1 ≤ minPer 35 t := minPer_pos (n := 35) (by omega) t
    simp [hp]
  · rw [show 35 - m = (34 - m) + 1 by omega]
    simpa using (hlows m (by omega)).symm

private lemma a_eq (m : ℕ) (hm : m ≤ 34) :
    a m = expectedAsRev.getD (34 - m) 0 := by
  have hspec := buildAll_spec 34
  rcases h : buildAll 34 with ⟨prev, lows, as⟩
  rw [h] at hspec
  obtain ⟨_, _, has⟩ := hspec
  have hsum : summary35.2 = expectedAsRev := congrArg Prod.snd summary35_eq
  rw [← hsum]
  simp only [summary35, h]
  exact (has m hm).symm

end AutocorrelationBase

theorem OMA.solution : OMA.R_oeis_a005434_R1_H2_R1.H1 := by
  intro k hk1 hk12
  change (AutocorrelationBase.lowCount (2 * k + 1) : ℤ) - AutocorrelationBase.lowCount (2 * k) -
      (AutocorrelationBase.lowCount (2 * k + 13) - AutocorrelationBase.lowCount (2 * k + 12)) <
    (OMA.S_oeis_a005434.a (k + 6) : ℤ) - OMA.S_oeis_a005434.a k
  rw [AutocorrelationBase.lowCount_eq (2 * k + 1) (by omega),
      AutocorrelationBase.lowCount_eq (2 * k) (by omega),
      AutocorrelationBase.lowCount_eq (2 * k + 13) (by omega),
      AutocorrelationBase.lowCount_eq (2 * k + 12) (by omega),
      AutocorrelationBase.a_eq (k + 6) (by omega),
      AutocorrelationBase.a_eq k (by omega)]
  interval_cases k <;> decide +kernel
