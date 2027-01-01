import OMAStatements.S_oeis_a298113_c2

open OMA.S_oeis_a298113_c2

namespace OMA.P_oeis_a298113_c2

lemma bracket {a b : ℕ → ℕ} (ha : StrictMono a) (hb : StrictMono b)
    (ha0 : a 0 = 1) (ha1 : a 1 = 2) (hb0 : b 0 = 3)
    (hc : ∀ m : ℕ, 1 ≤ m → (m ∈ Set.range b ↔ m ∉ Set.range a)) (n : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ a k < b n ∧ b n < a (k + 1) ∧ b n = n + k + 2 := by
  classical
  have bn : 3 ≤ b n := hb0 ▸ hb.monotone (Nat.zero_le n)
  have hex : ∃ i, b n < a i := ⟨b n + 1, by have := ha.le_apply (x := b n + 1); omega⟩
  let k := Nat.find hex - 1
  have hfind : b n < a (Nat.find hex) := Nat.find_spec hex
  have hf : 1 < Nat.find hex := by
    by_contra! h
    have := ha.monotone h
    omega
  have hk : k + 1 = Nat.find hex := by dsimp [k]; omega
  have hlo : a k < b n := by
    have h := Nat.find_min hex (m := k) (by omega)
    have hn := (hc (b n) (by omega)).mp ⟨n, rfl⟩
    by_contra! hh
    exact hn ⟨k, by omega⟩
  have hhi : b n < a (k + 1) := hk ▸ hfind
  have hap (i : ℕ) : 1 ≤ a i := ha0 ▸ ha.monotone (Nat.zero_le i)
  have hbp (i : ℕ) : 1 ≤ b i := le_trans (by decide : 1 ≤ 3)
    (hb0 ▸ hb.monotone (Nat.zero_le i))
  let A := (Finset.range (k + 1)).map ⟨a, ha.injective⟩
  let B := (Finset.range (n + 1)).map ⟨b, hb.injective⟩
  have hd : Disjoint A B := by
    refine Finset.disjoint_left.mpr ?_
    intro m hA hB
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hA
    obtain ⟨j, _, hj⟩ := Finset.mem_map.mp hB
    exact (hc (a i) (hap i)).mp ⟨j, hj⟩ ⟨i, rfl⟩
  have hu : A ∪ B = Finset.Icc 1 (b n) := by
    ext m
    simp only [A, B, Finset.mem_union, Finset.mem_map, Finset.mem_range,
      Function.Embedding.coeFn_mk, Finset.mem_Icc]
    constructor
    · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
      · exact ⟨hap i, le_trans (ha.monotone (by omega)) hlo.le⟩
      · exact ⟨hbp i, hb.monotone (by omega)⟩
    · intro ⟨hm, hmn⟩
      by_cases hA : m ∈ Set.range a
      · obtain ⟨i, rfl⟩ := hA
        exact Or.inl ⟨i, ha.lt_iff_lt.mp (hmn.trans_lt hhi), rfl⟩
      · obtain ⟨i, rfl⟩ := (hc m hm).mpr hA
        exact Or.inr ⟨i, by have := hb.le_iff_le.mp hmn; omega, rfl⟩
  have hcard := Finset.card_union_of_disjoint hd
  rw [hu] at hcard
  exact ⟨k, by dsimp [k]; omega, hlo, hhi, by simp [A, B] at hcard; omega⟩

end OMA.P_oeis_a298113_c2

open OMA.P_oeis_a298113_c2

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a298113_c2.main := by
  intro a b hs
  obtain ⟨ha0, ha1, hb0, hb1, hb2, hr, ha, hb, hc⟩ := hs
  have recZ (j : ℕ) (hj : 2 ≤ j) :
      (a j : ℤ) = 2 * b j - b (j - 1) + 4 * (j : ℤ) := by
    simpa [ha0, ha1] using hr j hj
  have a2 : a 2 = 14 := by have h := recZ 2 (by decide); norm_num [hb1, hb2] at h; omega
  have sep (j : ℕ) (hj : 1 ≤ j) (hg : b j ≤ b (j - 1) + 2) : a j + 2 ≤ a (j + 1) := by
    by_cases h : j = 1
    · subst j; norm_num [ha1, a2]
    · have h₁ := recZ j (by omega)
      have h₂ := recZ (j + 1) (by omega)
      have h₃ := hb (show j < j + 1 by omega)
      have h₄ := hb (show j - 1 < j by omega)
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at h₂
      omega
  have missing {m : ℕ} (hm : 3 < m) (hn : m ∉ Set.range b) :
      ∃ i, 2 ≤ i ∧ a i = m := by
    have ha' : m ∈ Set.range a := by
      by_contra h
      exact hn ((hc m (by omega)).mpr h)
    obtain ⟨i, hi⟩ := ha'
    refine ⟨i, ?_, hi⟩
    by_contra! hh
    have := ha.monotone (show i ≤ 1 by omega)
    omega
  have prev (j : ℕ) (hj : 1 ≤ j) : b (j - 1) < b j := hb (by omega)
  have skipped {j m : ℕ} (hl : b (j - 1) < m) (hu : m < b j) : m ∉ Set.range b := by
    rintro ⟨i, rfl⟩
    have := hb.lt_iff_lt.mp hl
    have := hb.lt_iff_lt.mp hu
    omega
  have gap (j : ℕ) (hj : 1 ≤ j) : b j ≤ b (j - 1) + 2 := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      by_cases hsmall : j ≤ 2
      · interval_cases j <;> norm_num [hb0, hb1, hb2]
      by_contra! h
      have hp : 3 ≤ b (j - 1) := hb0 ▸ hb.monotone (Nat.zero_le _)
      obtain ⟨i, hi, hei⟩ := missing (m := b (j - 1) + 1) (by omega) (skipped (j := j) (by omega) (by omega))
      obtain ⟨l, _, hel⟩ := missing (m := b (j - 1) + 2) (by omega) (skipped (j := j) (by omega) (by omega))
      have hil : i < l := ha.lt_iff_lt.mp (by omega)
      have := ha.monotone (show i + 1 ≤ l by omega)
      have hrec := recZ (j - 1) (by omega)
      have hm := hb.monotone (show j - 1 - 1 ≤ j - 1 by omega)
      have hi' : i < j - 1 := ha.lt_iff_lt.mp (show a i < a (j - 1) by omega)
      have := sep i (by omega) (ih i (by omega) (by omega))
      omega
  let s := Real.sqrt 5
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hss : s ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hslo : (11 : ℝ) / 5 < s := by nlinarith
  have hshi : s < (9 : ℝ) / 4 := by nlinarith
  have hspos : 0 ≤ s + 2 := by linarith
  let D (j : ℕ) : ℝ := b j - (j : ℝ) * (s - 1)
  let G (j : ℕ) : ℝ := (b j : ℝ) - b (j - 1)
  have hG (j : ℕ) (hj : 1 ≤ j) : 1 ≤ G j ∧ G j ≤ 2 := by
    have hp : b (j - 1) + 1 ≤ b j := prev j hj
    have hl : (b (j - 1) : ℝ) + 1 ≤ b j := by exact_mod_cast hp
    have hu : (b j : ℝ) ≤ b (j - 1) + 2 := by exact_mod_cast gap j hj
    dsimp [G]; constructor <;> linarith
  have recR (j : ℕ) (hj : 2 ≤ j) :
      (a j : ℝ) = (s + 3) * j + D j + G j := by
    have h : (a j : ℝ) = 2 * b j - b (j - 1) + 4 * (j : ℝ) := by
      exact_mod_cast recZ j hj
    dsimp [D, G]; linarith
  have bounds (n : ℕ) : 1 ≤ n → (1 : ℝ) / 2 < D n ∧ D n < 3 ∧ D n + G n < 4 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      by_cases hsmall : n ≤ 2
      · interval_cases n <;> norm_num [D, G, hb0, hb1, hb2] <;>
          (repeat' apply And.intro) <;> linarith
      obtain ⟨k, hk, hlo, hhi, hbn⟩ := bracket ha hb ha0 ha1 hb0 hc n
      have hklt : k + 1 < n := by
        have hx := recZ (n - 1) (by omega)
        have hp := hb.monotone (show n - 1 - 1 ≤ n - 1 by omega)
        have hgap := gap n hn
        have hlt : k < n - 1 := ha.lt_iff_lt.mp (show a k < a (n - 1) by omega)
        omega
      have hkR : (b n : ℝ) = n + k + 2 := by exact_mod_cast hbn
      have algebra : (b n : ℝ) - (s + 3) * k = 2 * (s + 3) - (s + 2) * D n := by
        dsimp [D]
        linear_combination (s + 3) * hkR - (n : ℝ) * hss
      have hhiR : (b n : ℝ) + 1 ≤ a (k + 1) := by exact_mod_cast hhi
      have next := recR (k + 1) (by omega)
      push_cast at next
      have lower : (1 : ℝ) / 2 < D n := by
        have h := (ih (k + 1) hklt (by omega)).2.2
        by_contra! hh
        have := mul_nonneg hspos (sub_nonneg.mpr hh)
        linarith
      by_cases hk1 : k = 1
      · have hg : b n ≤ b (n - 1) + 1 := by
          by_contra! h
          have hp : 3 ≤ b (n - 1) := hb0 ▸ hb.monotone (Nat.zero_le _)
          obtain ⟨i, hi, hei⟩ := missing (m := b (n - 1) + 1) (by omega)
            (skipped (j := n) (by omega) (by omega))
          have := ha.monotone (show 2 ≤ i from hi)
          have : b n < a 2 := by simpa [hk1] using hhi
          omega
        have hgR : (b n : ℝ) ≤ b (n - 1) + 1 := by exact_mod_cast hg
        have hD : D n < 3 := by
          have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
          have hh := mul_pos hnpos (show 0 < s - 2 by linarith)
          rw [hk1] at hkR
          norm_num at hkR
          dsimp [D]
          linarith
        exact ⟨lower, hD, by dsimp [G]; linarith⟩
      · have hloR : (a k : ℝ) + 1 ≤ b n := by exact_mod_cast hlo
        have earlier := recR k (by omega)
        have hl := (ih k (by omega) hk).1
        have hg := (hG k hk).1
        have upper : D n < 2 := by
          by_contra! hh
          have := mul_nonneg hspos (sub_nonneg.mpr hh)
          linarith
        exact ⟨lower, by linarith, by linarith [(hG n hn).2]⟩
  intro n hn
  exact ⟨(bounds n hn).1, (bounds n hn).2.1⟩
