import OMAStatements.S_mo_288210_c2

/-!
# Collinearity in the Calkin-Wilf and Stern-Brocot sequences: proof

Places are counted from `0`. Write `L (a,b) = (a, a+b)` and `R (a,b) = (a+b, b)`. Both maps are
linear with determinant `1`, so they send collinear triples to collinear triples.

1. Collinearity. For lattice points `p ≠ q`, `Collinear ℝ {p, q, r}` holds if and only if
   `(q₁ - p₁)(r₂ - p₂) = (q₂ - p₂)(r₁ - p₁)` (`collinear_iff_cross`). Both sequences have no
   repeated values (`cw_inj`, `sb_inj`), so this applies to every earlier pair.
2. Calkin-Wilf growth. The children of the node `p` in place `m` are `L p` in place `2m+1` and `R p`
   in place `2m+2`. The maps `i ↦ 2i+1` and `i ↦ 2i+2` are strictly increasing, so two different
   earlier pairs for place `m` give two different earlier pairs for each child of place `m`.
3. Stern-Brocot growth. Here the whole left subtree is the image of the tree under `L`, and the whole
   right subtree is its image under `R` (`bd_shift`, by induction on the level, because mediants
   commute with linear maps). A node in place `n` on level `d` goes to place `n + 2^d`,
   respectively `n + 2^(d+1)`. These changes of place are strictly increasing, so again two earlier
   pairs for `n` give two earlier pairs for both images, and every place `n ≥ 1` is such an image.
4. Finite tables. In both sequences the places `0, 1, 2, 4, 5` have no earlier pair, and `3` and `6`
   have exactly one. Place `10` (Calkin-Wilf) and place `8` (Stern-Brocot) have exactly one. Every
   other place from `7` to `22` (Calkin-Wilf) or from `7` to `30` (Stern-Brocot) has at least two,
   shown by two explicit pairs.
5. By strong induction with steps 2 and 3, every later place has at least two earlier pairs. Hence
   the two sets are as stated (`finish`).

Prior work: the earlier statement mo-288210 gave the answer to the first question for the Calkin-Wilf
tree. Nothing else was found on this question. The self-similarity of the two trees used in steps 2
and 3 is classical.
Statement and proof: @mjkang-estrella with Claude Opus 5.6.
-/

namespace OMA_mo_288210_c2_aux
open OMA.S_mo_288210_c2

/-- The integer form of collinearity. -/
def Cross (p q r : ℤ × ℤ) : Prop :=
  (q.1 - p.1) * (r.2 - p.2) = (q.2 - p.2) * (r.1 - p.1)

instance (p q r : ℤ × ℤ) : Decidable (Cross p q r) := by unfold Cross; infer_instance

/-- For lattice points `p ≠ q` and any `r`, Mathlib's `Collinear` is the cross product
condition. -/
lemma collinear_iff_cross {p q r : ℤ × ℤ} (hpq : p ≠ q) :
    Collinear ℝ ({toPlane p, toPlane q, toPlane r} : Set (ℝ × ℝ)) ↔ Cross p q r := by
  rw [collinear_iff_of_mem (p₀ := toPlane p) (by simp)]
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨s, hs⟩ := hv (toPlane q) (by simp)
    obtain ⟨t, ht⟩ := hv (toPlane r) (by simp)
    simp only [toPlane, vadd_eq_add, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul] at hs ht
    have h : ((q.1 : ℝ) - p.1) * (r.2 - p.2) = (q.2 - p.2) * (r.1 - p.1) := by
      rw [hs.1, hs.2, ht.1, ht.2]; ring
    unfold Cross
    exact_mod_cast h
  · intro h
    have h' : ((q.1 : ℝ) - p.1) * (r.2 - p.2) = (q.2 - p.2) * (r.1 - p.1) := by
      unfold Cross at h; exact_mod_cast h
    refine ⟨((q.1 : ℝ) - p.1, (q.2 : ℝ) - p.2), ?_⟩
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp [toPlane]⟩
    · by_cases h1 : (q.1 : ℝ) - p.1 = 0
      · have h2 : (q.2 : ℝ) - p.2 ≠ 0 := by
          intro h2
          apply hpq
          have e1 : (p.1 : ℝ) = q.1 := by linarith
          have e2 : (p.2 : ℝ) = q.2 := by linarith
          exact Prod.ext (by exact_mod_cast e1) (by exact_mod_cast e2)
        refine ⟨((r.2 : ℝ) - p.2) / (q.2 - p.2), ?_⟩
        rw [h1, zero_mul] at h'
        have h3 : (r.1 : ℝ) - p.1 = 0 := (mul_eq_zero.mp h'.symm).resolve_left h2
        simp only [toPlane, vadd_eq_add, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
          Prod.smul_snd, smul_eq_mul]
        constructor
        · rw [h1]; linarith
        · rw [div_mul_cancel₀ _ h2]; ring
      · refine ⟨((r.1 : ℝ) - p.1) / (q.1 - p.1), ?_⟩
        simp only [toPlane, vadd_eq_add, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
          Prod.smul_snd, smul_eq_mul]
        constructor
        · rw [div_mul_cancel₀ _ h1]; ring
        · field_simp
          linarith

/-- The left and right maps `(a,b) ↦ (a,a+b)` and `(a,b) ↦ (a+b,b)`. -/
def L (p : ℤ × ℤ) : ℤ × ℤ := (p.1, p.1 + p.2)
def R (p : ℤ × ℤ) : ℤ × ℤ := (p.1 + p.2, p.2)

lemma cross_L {p q r : ℤ × ℤ} (h : Cross p q r) : Cross (L p) (L q) (L r) := by
  unfold Cross L at *; simp only; linear_combination h

lemma cross_R {p q r : ℤ × ℤ} (h : Cross p q r) : Cross (R p) (R q) (R r) := by
  unfold Cross R at *; simp only; linear_combination h

/-! ### The Calkin-Wilf sequence -/

lemma cw_zero : calkinWilf 0 = (1, 1) := by rw [calkinWilf]

lemma cw_left (m : ℕ) : calkinWilf (2 * m + 1) = L (calkinWilf m) := by
  rw [calkinWilf]
  have h1 : 2 * m / 2 = m := by omega
  have h2 : 2 * m % 2 = 0 := by omega
  simp only [h1, h2, if_true, L]

lemma cw_right (m : ℕ) : calkinWilf (2 * m + 2) = R (calkinWilf m) := by
  rw [show 2 * m + 2 = (2 * m + 1) + 1 from rfl, calkinWilf]
  have h1 : (2 * m + 1) / 2 = m := by omega
  have h2 : ¬ (2 * m + 1) % 2 = 0 := by omega
  simp only [h1, h2, if_false, R]

/-- All coordinates are positive. -/
lemma cw_pos (n : ℕ) : 0 < (calkinWilf n).1 ∧ 0 < (calkinWilf n).2 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · rw [cw_zero]; simp
    · rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
      · have := ih m (by omega)
        rw [cw_left]; unfold L; constructor <;> simp only <;> omega
      · have := ih m (by omega)
        rw [show 2 * m + 1 + 1 = 2 * m + 2 from rfl, cw_right]; unfold R
        constructor <;> simp only <;> omega

lemma cw_inj : ∀ n m : ℕ, calkinWilf n = calkinWilf m → n = m := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro m h
    have key : ∀ k : ℕ, k = 0 ∨ (∃ a, k = 2 * a + 1) ∨ (∃ a, k = 2 * a + 2) := by
      intro k; rcases k with _ | k
      · exact Or.inl rfl
      · rcases Nat.even_or_odd' k with ⟨a, ha | ha⟩
        · exact Or.inr (Or.inl ⟨a, by omega⟩)
        · exact Or.inr (Or.inr ⟨a, by omega⟩)
    rcases key n with rfl | ⟨a, rfl⟩ | ⟨a, rfl⟩ <;> rcases key m with rfl | ⟨b, rfl⟩ | ⟨b, rfl⟩
    · rfl
    · have := cw_pos b
      rw [cw_zero, cw_left] at h; simp only [L, Prod.ext_iff] at h; omega
    · have := cw_pos b
      rw [cw_zero, cw_right] at h; simp only [R, Prod.ext_iff] at h; omega
    · have := cw_pos a
      rw [cw_zero, cw_left] at h; simp only [L, Prod.ext_iff] at h; omega
    · rw [cw_left, cw_left] at h; simp only [L, Prod.ext_iff] at h
      have := ih a (by omega) b (Prod.ext h.1 (by omega)); omega
    · have := cw_pos a; have := cw_pos b
      rw [cw_left, cw_right] at h; simp only [L, R, Prod.ext_iff] at h; omega
    · have := cw_pos a
      rw [cw_zero, cw_right] at h; simp only [R, Prod.ext_iff] at h; omega
    · have := cw_pos a; have := cw_pos b
      rw [cw_left, cw_right] at h; simp only [L, R, Prod.ext_iff] at h; omega
    · rw [cw_right, cw_right] at h; simp only [R, Prod.ext_iff] at h
      have := ih a (by omega) b (Prod.ext (by omega) h.2); omega

/-! ### The Stern-Brocot sequence -/

/-- A linear map applied to both bounds. -/
def both (f : ℤ × ℤ → ℤ × ℤ) (b : (ℤ × ℤ) × (ℤ × ℤ)) : (ℤ × ℤ) × (ℤ × ℤ) := (f b.1, f b.2)

lemma mediant_L (p q : ℤ × ℤ) : mediant (L p) (L q) = L (mediant p q) := by
  unfold mediant L; ext <;> simp only; ring

lemma mediant_R (p q : ℤ × ℤ) : mediant (R p) (R q) = R (mediant p q) := by
  unfold mediant R; ext <;> simp only; ring

lemma bd_zero : sternBrocotBounds 0 = ((0, 1), (1, 0)) := by rw [sternBrocotBounds]

lemma bd_left (m : ℕ) : sternBrocotBounds (2 * m + 1) =
    ((sternBrocotBounds m).1, mediant (sternBrocotBounds m).1 (sternBrocotBounds m).2) := by
  rw [sternBrocotBounds]
  have h1 : 2 * m / 2 = m := by omega
  have h2 : 2 * m % 2 = 0 := by omega
  simp only [h1, h2, if_true]

lemma bd_right (m : ℕ) : sternBrocotBounds (2 * m + 2) =
    (mediant (sternBrocotBounds m).1 (sternBrocotBounds m).2, (sternBrocotBounds m).2) := by
  rw [show 2 * m + 2 = (2 * m + 1) + 1 from rfl, sternBrocotBounds]
  have h1 : (2 * m + 1) / 2 = m := by omega
  have h2 : ¬ (2 * m + 1) % 2 = 0 := by omega
  simp only [h1, h2, if_false]

/-- Self-similarity: the left subtree is the image of the whole tree under `L`, the right subtree is
the image under `R`. A node in place `n` on level `d` goes to place `n + 2^d`, respectively
`n + 2^(d+1)`. -/
lemma bd_shift (d : ℕ) : ∀ n : ℕ, 2 ^ d ≤ n + 1 → n + 1 < 2 ^ (d + 1) →
    sternBrocotBounds (n + 2 ^ d) = both L (sternBrocotBounds n) ∧
    sternBrocotBounds (n + 2 ^ (d + 1)) = both R (sternBrocotBounds n) := by
  induction d with
  | zero =>
    intro n h1 h2
    obtain rfl : n = 0 := by simp at h2; omega
    have e1 := bd_left 0
    have e2 := bd_right 0
    norm_num at e1 e2
    norm_num
    rw [e1, e2, bd_zero]
    simp [both, L, R, mediant]
  | succ d ih =>
    intro n h1 h2
    have p1 : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
    have p2 : 2 ^ (d + 1 + 1) = 2 * 2 ^ (d + 1) := by ring
    have hpos : 0 < 2 ^ d := by positivity
    rcases n with _ | n
    · omega
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · obtain ⟨i1, i2⟩ := ih m (by omega) (by omega)
      rw [show 2 * m + 1 + 2 ^ (d + 1) = 2 * (m + 2 ^ d) + 1 by omega,
        show 2 * m + 1 + 2 ^ (d + 1 + 1) = 2 * (m + 2 ^ (d + 1)) + 1 by omega,
        bd_left, bd_left, bd_left, i1, i2]
      simp only [both, mediant_L, mediant_R, and_self]
    · obtain ⟨i1, i2⟩ := ih m (by omega) (by omega)
      rw [show 2 * m + 1 + 1 + 2 ^ (d + 1) = 2 * (m + 2 ^ d) + 2 by omega,
        show 2 * m + 1 + 1 + 2 ^ (d + 1 + 1) = 2 * (m + 2 ^ (d + 1)) + 2 by omega,
        show 2 * m + 1 + 1 = 2 * m + 2 from rfl,
        bd_right, bd_right, bd_right, i1, i2]
      simp only [both, mediant_L, mediant_R, and_self]

/-- The level of place `n`. -/
def lev (n : ℕ) : ℕ := Nat.log 2 (n + 1)

lemma lev_spec (n : ℕ) : 2 ^ lev n ≤ n + 1 ∧ n + 1 < 2 ^ (lev n + 1) :=
  ⟨Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by norm_num) _⟩

lemma lev_mono {i j : ℕ} (h : i < j) : 2 ^ lev i ≤ 2 ^ lev j :=
  Nat.pow_le_pow_right (by norm_num) (Nat.log_mono_right (by omega))

lemma sb_L (n : ℕ) : sternBrocot (n + 2 ^ lev n) = L (sternBrocot n) := by
  have h := (bd_shift (lev n) n (lev_spec n).1 (lev_spec n).2).1
  unfold sternBrocot; rw [h]; simp only [both, mediant_L]

lemma sb_R (n : ℕ) : sternBrocot (n + 2 ^ (lev n + 1)) = R (sternBrocot n) := by
  have h := (bd_shift (lev n) n (lev_spec n).1 (lev_spec n).2).2
  unfold sternBrocot; rw [h]; simp only [both, mediant_R]

/-- Every place `n ≥ 1` is the image of an earlier place under one of the two shifts, and the
earlier place `m` satisfies `n + 1 ≤ 3 * (m + 1)`. -/
lemma unshift (n : ℕ) (hn : 1 ≤ n) :
    ∃ m < n, n + 1 ≤ 3 * (m + 1) ∧ (n = m + 2 ^ lev m ∨ n = m + 2 ^ (lev m + 1)) := by
  obtain ⟨h1, h2⟩ := lev_spec n
  have hl : 1 ≤ lev n := by
    by_contra h
    have : lev n = 0 := by omega
    rw [this] at h2; norm_num at h2; omega
  obtain ⟨e, he⟩ : ∃ e, lev n = e + 1 := ⟨lev n - 1, by omega⟩
  rw [he] at h1 h2
  have p1 : 2 ^ (e + 1) = 2 * 2 ^ e := by ring
  have p2 : 2 ^ (e + 1 + 1) = 4 * 2 ^ e := by ring
  have hpos : 0 < 2 ^ e := by positivity
  have hlev : ∀ m, 2 ^ e ≤ m + 1 → m + 1 < 2 ^ (e + 1) → lev m = e := by
    intro m a b
    exact Nat.log_eq_of_pow_le_of_lt_pow a b
  by_cases h : n + 1 < 3 * 2 ^ e
  · refine ⟨n - 2 ^ e, by omega, by omega, Or.inl ?_⟩
    rw [hlev (n - 2 ^ e) (by omega) (by omega)]; omega
  · refine ⟨n - 2 ^ (e + 1), by omega, by omega, Or.inr ?_⟩
    rw [hlev (n - 2 ^ (e + 1)) (by omega) (by omega)]; omega

lemma bd_pos (n : ℕ) : 0 ≤ (sternBrocotBounds n).1.1 ∧ 0 < (sternBrocotBounds n).1.2 ∧
    0 < (sternBrocotBounds n).2.1 ∧ 0 ≤ (sternBrocotBounds n).2.2 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · rw [bd_zero]; simp
    · rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
      · have := ih m (by omega)
        rw [bd_left]; simp only [mediant]; omega
      · have := ih m (by omega)
        rw [show 2 * m + 1 + 1 = 2 * m + 2 from rfl, bd_right]; simp only [mediant]; omega

lemma sb_pos (n : ℕ) : 0 < (sternBrocot n).1 ∧ 0 < (sternBrocot n).2 := by
  have := bd_pos n
  unfold sternBrocot mediant; simp only; omega

lemma sb_zero : sternBrocot 0 = (1, 1) := by
  unfold sternBrocot; rw [bd_zero]; simp [mediant]

lemma sb_inj : ∀ n m : ℕ, sternBrocot n = sternBrocot m → n = m := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro m h
    rcases Nat.eq_zero_or_pos n with rfl | hn <;> rcases Nat.eq_zero_or_pos m with rfl | hm
    · rfl
    · obtain ⟨b, -, -, hb | hb⟩ := unshift m hm <;> have := sb_pos b <;>
        rw [hb, sb_zero] at h
      · rw [sb_L] at h; simp only [L, Prod.ext_iff] at h; omega
      · rw [sb_R] at h; simp only [R, Prod.ext_iff] at h; omega
    · obtain ⟨b, -, -, hb | hb⟩ := unshift n hn <;> have := sb_pos b <;>
        rw [hb, sb_zero] at h
      · rw [sb_L] at h; simp only [L, Prod.ext_iff] at h; omega
      · rw [sb_R] at h; simp only [R, Prod.ext_iff] at h; omega
    · obtain ⟨a, ha, -, ha' | ha'⟩ := unshift n hn <;>
      obtain ⟨b, -, -, hb | hb⟩ := unshift m hm <;>
      have pa := sb_pos a <;> have pb := sb_pos b <;> rw [ha', hb] at h
      · rw [sb_L, sb_L] at h; simp only [L, Prod.ext_iff] at h
        have := ih a ha b (Prod.ext h.1 (by omega)); subst this; omega
      · rw [sb_L, sb_R] at h; simp only [L, R, Prod.ext_iff] at h; omega
      · rw [sb_R, sb_L] at h; simp only [L, R, Prod.ext_iff] at h; omega
      · rw [sb_R, sb_R] at h; simp only [R, Prod.ext_iff] at h
        have := ih a ha b (Prod.ext (by omega) h.2); subst this; omega

/-! ### Earlier pairs -/

lemma pair_iff {P : ℕ → ℤ × ℤ} (hP : ∀ n m, P n = P m → n = m) (k i j : ℕ) :
    EarlierPair P k (i, j) ↔ i < j ∧ j < k ∧ Cross (P i) (P j) (P k) := by
  unfold EarlierPair
  refine and_congr_right fun h => and_congr_right fun _ => ?_
  exact collinear_iff_cross fun e => absurd (hP _ _ e) (by simp only at h; omega)

/-- At least two earlier pairs. -/
def Two (P : ℕ → ℤ × ℤ) (k : ℕ) : Prop :=
  ∃ i j i' j' : ℕ, (i, j) ≠ (i', j') ∧ (i < j ∧ j < k ∧ Cross (P i) (P j) (P k)) ∧
    (i' < j' ∧ j' < k ∧ Cross (P i') (P j') (P k))

/-- A strictly increasing change of places that comes from a map keeping collinearity carries two
pairs to two pairs. -/
lemma Two.map {P : ℕ → ℤ × ℤ} {k : ℕ} (h : Two P k) (f : ℕ → ℕ) (F : ℤ × ℤ → ℤ × ℤ)
    (hf : ∀ i j, i < j → f i < f j) (hF : ∀ p q r, Cross p q r → Cross (F p) (F q) (F r))
    (hP : ∀ n, P (f n) = F (P n)) : Two P (f k) := by
  have finj : ∀ a b, f a = f b → a = b := by
    intro a b hab
    rcases lt_trichotomy a b with h | h | h
    · have := hf _ _ h; omega
    · exact h
    · have := hf _ _ h; omega
  obtain ⟨i, j, i', j', hne, ⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩⟩ := h
  refine ⟨f i, f j, f i', f j', ?_, ⟨hf _ _ a1, hf _ _ a2, ?_⟩, ⟨hf _ _ b1, hf _ _ b2, ?_⟩⟩
  · intro e
    rw [Prod.mk.injEq] at e
    exact hne (by rw [finj _ _ e.1, finj _ _ e.2])
  · rw [hP, hP, hP]; exact hF _ _ _ a3
  · rw [hP, hP, hP]; exact hF _ _ _ b3

/-- From the finite table and the growth of `Two` to the two sets. `t` is the single place on the
fourth level with exactly one pair, and `(a, b)` is that pair. -/
lemma finish {P : ℕ → ℤ × ℤ} (hP : ∀ n m, P n = P m → n = m) (t a b : ℕ)
    (ht : 7 ≤ t ∧ t ≤ 10)
    (h0 : ∀ k ∈ ({0, 1, 2, 4, 5} : Finset ℕ), ∀ j < k, ∀ i < j, ¬ Cross (P i) (P j) (P k))
    (h3 : ∀ j < 3, ∀ i < j, Cross (P i) (P j) (P 3) ↔ (i = 0 ∧ j = 1))
    (h6 : ∀ j < 6, ∀ i < j, Cross (P i) (P j) (P 6) ↔ (i = 0 ∧ j = 2))
    (hab : a < b ∧ b < t)
    (h10 : ∀ j < t, ∀ i < j, Cross (P i) (P j) (P t) ↔ (i = a ∧ j = b))
    (h2 : ∀ k, 7 ≤ k → k ≠ t → Two P k) :
    {k : ℕ | ∃ q, EarlierPair P k q} = {0, 1, 2, 4, 5}ᶜ ∧
      {k : ℕ | ∃! q, EarlierPair P k q} = {3, 6, t} := by
  have none : ∀ k ∈ ({0, 1, 2, 4, 5} : Finset ℕ), ¬ ∃ q, EarlierPair P k q := by
    rintro k hk ⟨⟨i, j⟩, hq⟩
    rw [pair_iff hP] at hq
    exact h0 k hk j hq.2.1 i hq.1 hq.2.2
  have one : ∀ k c d : ℕ, c < d → d < k →
      (∀ j < k, ∀ i < j, Cross (P i) (P j) (P k) ↔ (i = c ∧ j = d)) →
      ∃! q, EarlierPair P k q := by
    intro k c d hcd hdk h
    refine ⟨(c, d), (pair_iff hP _ _ _).2 ⟨hcd, hdk, (h d hdk c hcd).2 ⟨rfl, rfl⟩⟩, ?_⟩
    rintro ⟨i, j⟩ hq
    rw [pair_iff hP] at hq
    obtain ⟨rfl, rfl⟩ := (h j hq.2.1 i hq.1).1 hq.2.2
    rfl
  have o3 := one 3 0 1 (by norm_num) (by norm_num) h3
  have o6 := one 6 0 2 (by norm_num) (by norm_num) h6
  have ot := one t a b hab.1 hab.2 h10
  have many : ∀ k, Two P k →
      (∃ q, EarlierPair P k q) ∧ ¬ ∃! q, EarlierPair P k q := by
    rintro k ⟨i, j, i', j', hne, h, h'⟩
    have e := (pair_iff hP _ _ _).2 h
    have e' := (pair_iff hP _ _ _).2 h'
    exact ⟨⟨_, e⟩, fun hu => hne (hu.unique e e')⟩
  have cases7 : ∀ k : ℕ, k ∈ ({0, 1, 2, 4, 5} : Finset ℕ) ∨ k = 3 ∨ k = 6 ∨ k = t ∨
      (7 ≤ k ∧ k ≠ t) := by
    intro k
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  constructor
  · ext k
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases cases7 k with h | rfl | rfl | rfl | ⟨h, h'⟩
    · have := none k h
      simp only [Finset.mem_insert, Finset.mem_singleton] at h
      exact ⟨fun h' => absurd h' this, fun h' => absurd h h'⟩
    · exact ⟨fun _ => by omega, fun _ => o3.exists⟩
    · exact ⟨fun _ => by omega, fun _ => o6.exists⟩
    · exact ⟨fun _ => by omega, fun _ => ot.exists⟩
    · exact ⟨fun _ => by omega, fun _ => (many k (h2 k h h')).1⟩
  · ext k
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases cases7 k with h | rfl | rfl | rfl | ⟨h, h'⟩
    · have := none k h
      simp only [Finset.mem_insert, Finset.mem_singleton] at h
      exact ⟨fun h' => absurd h'.exists this, fun h' => by omega⟩
    · exact ⟨fun _ => by omega, fun _ => o3⟩
    · exact ⟨fun _ => by omega, fun _ => o6⟩
    · exact ⟨fun _ => by omega, fun _ => ot⟩
    · exact ⟨fun h'' => absurd h'' (many k (h2 k h h')).2, fun _ => by omega⟩

/-! ### The finite tables -/

lemma cw1 : calkinWilf 1 = (1, 2) := by
  have h := cw_left 0
  norm_num at h
  rw [h, cw_zero]; norm_num [L]
lemma cw2 : calkinWilf 2 = (2, 1) := by
  have h := cw_right 0
  norm_num at h
  rw [h, cw_zero]; norm_num [R]
lemma cw3 : calkinWilf 3 = (1, 3) := by
  have h := cw_left 1
  norm_num at h
  rw [h, cw1]; norm_num [L]
lemma cw4 : calkinWilf 4 = (3, 2) := by
  have h := cw_right 1
  norm_num at h
  rw [h, cw1]; norm_num [R]
lemma cw5 : calkinWilf 5 = (2, 3) := by
  have h := cw_left 2
  norm_num at h
  rw [h, cw2]; norm_num [L]
lemma cw6 : calkinWilf 6 = (3, 1) := by
  have h := cw_right 2
  norm_num at h
  rw [h, cw2]; norm_num [R]
lemma cw7 : calkinWilf 7 = (1, 4) := by
  have h := cw_left 3
  norm_num at h
  rw [h, cw3]; norm_num [L]
lemma cw8 : calkinWilf 8 = (4, 3) := by
  have h := cw_right 3
  norm_num at h
  rw [h, cw3]; norm_num [R]
lemma cw9 : calkinWilf 9 = (3, 5) := by
  have h := cw_left 4
  norm_num at h
  rw [h, cw4]; norm_num [L]
lemma cw10 : calkinWilf 10 = (5, 2) := by
  have h := cw_right 4
  norm_num at h
  rw [h, cw4]; norm_num [R]
lemma cw11 : calkinWilf 11 = (2, 5) := by
  have h := cw_left 5
  norm_num at h
  rw [h, cw5]; norm_num [L]
lemma cw12 : calkinWilf 12 = (5, 3) := by
  have h := cw_right 5
  norm_num at h
  rw [h, cw5]; norm_num [R]
lemma cw13 : calkinWilf 13 = (3, 4) := by
  have h := cw_left 6
  norm_num at h
  rw [h, cw6]; norm_num [L]
lemma cw14 : calkinWilf 14 = (4, 1) := by
  have h := cw_right 6
  norm_num at h
  rw [h, cw6]; norm_num [R]
lemma cw15 : calkinWilf 15 = (1, 5) := by
  have h := cw_left 7
  norm_num at h
  rw [h, cw7]; norm_num [L]
lemma cw16 : calkinWilf 16 = (5, 4) := by
  have h := cw_right 7
  norm_num at h
  rw [h, cw7]; norm_num [R]
lemma cw17 : calkinWilf 17 = (4, 7) := by
  have h := cw_left 8
  norm_num at h
  rw [h, cw8]; norm_num [L]
lemma cw18 : calkinWilf 18 = (7, 3) := by
  have h := cw_right 8
  norm_num at h
  rw [h, cw8]; norm_num [R]
lemma cw19 : calkinWilf 19 = (3, 8) := by
  have h := cw_left 9
  norm_num at h
  rw [h, cw9]; norm_num [L]
lemma cw20 : calkinWilf 20 = (8, 5) := by
  have h := cw_right 9
  norm_num at h
  rw [h, cw9]; norm_num [R]
lemma cw21 : calkinWilf 21 = (5, 7) := by
  have h := cw_left 10
  norm_num at h
  rw [h, cw10]; norm_num [L]
lemma cw22 : calkinWilf 22 = (7, 2) := by
  have h := cw_right 10
  norm_num at h
  rw [h, cw10]; norm_num [R]
lemma bd1 : sternBrocotBounds 1 = ((0, 1), (1, 1)) := by
  have h := bd_left 0
  norm_num at h
  rw [h, bd_zero]; norm_num [mediant]
lemma sb1 : sternBrocot 1 = (1, 2) := by
  unfold sternBrocot; rw [bd1]; norm_num [mediant]
lemma bd2 : sternBrocotBounds 2 = ((1, 1), (1, 0)) := by
  have h := bd_right 0
  norm_num at h
  rw [h, bd_zero]; norm_num [mediant]
lemma sb2 : sternBrocot 2 = (2, 1) := by
  unfold sternBrocot; rw [bd2]; norm_num [mediant]
lemma bd3 : sternBrocotBounds 3 = ((0, 1), (1, 2)) := by
  have h := bd_left 1
  norm_num at h
  rw [h, bd1]; norm_num [mediant]
lemma sb3 : sternBrocot 3 = (1, 3) := by
  unfold sternBrocot; rw [bd3]; norm_num [mediant]
lemma bd4 : sternBrocotBounds 4 = ((1, 2), (1, 1)) := by
  have h := bd_right 1
  norm_num at h
  rw [h, bd1]; norm_num [mediant]
lemma sb4 : sternBrocot 4 = (2, 3) := by
  unfold sternBrocot; rw [bd4]; norm_num [mediant]
lemma bd5 : sternBrocotBounds 5 = ((1, 1), (2, 1)) := by
  have h := bd_left 2
  norm_num at h
  rw [h, bd2]; norm_num [mediant]
lemma sb5 : sternBrocot 5 = (3, 2) := by
  unfold sternBrocot; rw [bd5]; norm_num [mediant]
lemma bd6 : sternBrocotBounds 6 = ((2, 1), (1, 0)) := by
  have h := bd_right 2
  norm_num at h
  rw [h, bd2]; norm_num [mediant]
lemma sb6 : sternBrocot 6 = (3, 1) := by
  unfold sternBrocot; rw [bd6]; norm_num [mediant]
lemma bd7 : sternBrocotBounds 7 = ((0, 1), (1, 3)) := by
  have h := bd_left 3
  norm_num at h
  rw [h, bd3]; norm_num [mediant]
lemma sb7 : sternBrocot 7 = (1, 4) := by
  unfold sternBrocot; rw [bd7]; norm_num [mediant]
lemma bd8 : sternBrocotBounds 8 = ((1, 3), (1, 2)) := by
  have h := bd_right 3
  norm_num at h
  rw [h, bd3]; norm_num [mediant]
lemma sb8 : sternBrocot 8 = (2, 5) := by
  unfold sternBrocot; rw [bd8]; norm_num [mediant]
lemma bd9 : sternBrocotBounds 9 = ((1, 2), (2, 3)) := by
  have h := bd_left 4
  norm_num at h
  rw [h, bd4]; norm_num [mediant]
lemma sb9 : sternBrocot 9 = (3, 5) := by
  unfold sternBrocot; rw [bd9]; norm_num [mediant]
lemma bd10 : sternBrocotBounds 10 = ((2, 3), (1, 1)) := by
  have h := bd_right 4
  norm_num at h
  rw [h, bd4]; norm_num [mediant]
lemma sb10 : sternBrocot 10 = (3, 4) := by
  unfold sternBrocot; rw [bd10]; norm_num [mediant]
lemma bd11 : sternBrocotBounds 11 = ((1, 1), (3, 2)) := by
  have h := bd_left 5
  norm_num at h
  rw [h, bd5]; norm_num [mediant]
lemma sb11 : sternBrocot 11 = (4, 3) := by
  unfold sternBrocot; rw [bd11]; norm_num [mediant]
lemma bd12 : sternBrocotBounds 12 = ((3, 2), (2, 1)) := by
  have h := bd_right 5
  norm_num at h
  rw [h, bd5]; norm_num [mediant]
lemma sb12 : sternBrocot 12 = (5, 3) := by
  unfold sternBrocot; rw [bd12]; norm_num [mediant]
lemma bd13 : sternBrocotBounds 13 = ((2, 1), (3, 1)) := by
  have h := bd_left 6
  norm_num at h
  rw [h, bd6]; norm_num [mediant]
lemma sb13 : sternBrocot 13 = (5, 2) := by
  unfold sternBrocot; rw [bd13]; norm_num [mediant]
lemma bd14 : sternBrocotBounds 14 = ((3, 1), (1, 0)) := by
  have h := bd_right 6
  norm_num at h
  rw [h, bd6]; norm_num [mediant]
lemma sb14 : sternBrocot 14 = (4, 1) := by
  unfold sternBrocot; rw [bd14]; norm_num [mediant]
lemma bd15 : sternBrocotBounds 15 = ((0, 1), (1, 4)) := by
  have h := bd_left 7
  norm_num at h
  rw [h, bd7]; norm_num [mediant]
lemma sb15 : sternBrocot 15 = (1, 5) := by
  unfold sternBrocot; rw [bd15]; norm_num [mediant]
lemma bd16 : sternBrocotBounds 16 = ((1, 4), (1, 3)) := by
  have h := bd_right 7
  norm_num at h
  rw [h, bd7]; norm_num [mediant]
lemma sb16 : sternBrocot 16 = (2, 7) := by
  unfold sternBrocot; rw [bd16]; norm_num [mediant]
lemma bd17 : sternBrocotBounds 17 = ((1, 3), (2, 5)) := by
  have h := bd_left 8
  norm_num at h
  rw [h, bd8]; norm_num [mediant]
lemma sb17 : sternBrocot 17 = (3, 8) := by
  unfold sternBrocot; rw [bd17]; norm_num [mediant]
lemma bd18 : sternBrocotBounds 18 = ((2, 5), (1, 2)) := by
  have h := bd_right 8
  norm_num at h
  rw [h, bd8]; norm_num [mediant]
lemma sb18 : sternBrocot 18 = (3, 7) := by
  unfold sternBrocot; rw [bd18]; norm_num [mediant]
lemma bd19 : sternBrocotBounds 19 = ((1, 2), (3, 5)) := by
  have h := bd_left 9
  norm_num at h
  rw [h, bd9]; norm_num [mediant]
lemma sb19 : sternBrocot 19 = (4, 7) := by
  unfold sternBrocot; rw [bd19]; norm_num [mediant]
lemma bd20 : sternBrocotBounds 20 = ((3, 5), (2, 3)) := by
  have h := bd_right 9
  norm_num at h
  rw [h, bd9]; norm_num [mediant]
lemma sb20 : sternBrocot 20 = (5, 8) := by
  unfold sternBrocot; rw [bd20]; norm_num [mediant]
lemma bd21 : sternBrocotBounds 21 = ((2, 3), (3, 4)) := by
  have h := bd_left 10
  norm_num at h
  rw [h, bd10]; norm_num [mediant]
lemma sb21 : sternBrocot 21 = (5, 7) := by
  unfold sternBrocot; rw [bd21]; norm_num [mediant]
lemma bd22 : sternBrocotBounds 22 = ((3, 4), (1, 1)) := by
  have h := bd_right 10
  norm_num at h
  rw [h, bd10]; norm_num [mediant]
lemma sb22 : sternBrocot 22 = (4, 5) := by
  unfold sternBrocot; rw [bd22]; norm_num [mediant]
lemma bd23 : sternBrocotBounds 23 = ((1, 1), (4, 3)) := by
  have h := bd_left 11
  norm_num at h
  rw [h, bd11]; norm_num [mediant]
lemma sb23 : sternBrocot 23 = (5, 4) := by
  unfold sternBrocot; rw [bd23]; norm_num [mediant]
lemma bd24 : sternBrocotBounds 24 = ((4, 3), (3, 2)) := by
  have h := bd_right 11
  norm_num at h
  rw [h, bd11]; norm_num [mediant]
lemma sb24 : sternBrocot 24 = (7, 5) := by
  unfold sternBrocot; rw [bd24]; norm_num [mediant]
lemma bd25 : sternBrocotBounds 25 = ((3, 2), (5, 3)) := by
  have h := bd_left 12
  norm_num at h
  rw [h, bd12]; norm_num [mediant]
lemma sb25 : sternBrocot 25 = (8, 5) := by
  unfold sternBrocot; rw [bd25]; norm_num [mediant]
lemma bd26 : sternBrocotBounds 26 = ((5, 3), (2, 1)) := by
  have h := bd_right 12
  norm_num at h
  rw [h, bd12]; norm_num [mediant]
lemma sb26 : sternBrocot 26 = (7, 4) := by
  unfold sternBrocot; rw [bd26]; norm_num [mediant]
lemma bd27 : sternBrocotBounds 27 = ((2, 1), (5, 2)) := by
  have h := bd_left 13
  norm_num at h
  rw [h, bd13]; norm_num [mediant]
lemma sb27 : sternBrocot 27 = (7, 3) := by
  unfold sternBrocot; rw [bd27]; norm_num [mediant]
lemma bd28 : sternBrocotBounds 28 = ((5, 2), (3, 1)) := by
  have h := bd_right 13
  norm_num at h
  rw [h, bd13]; norm_num [mediant]
lemma sb28 : sternBrocot 28 = (8, 3) := by
  unfold sternBrocot; rw [bd28]; norm_num [mediant]
lemma bd29 : sternBrocotBounds 29 = ((3, 1), (4, 1)) := by
  have h := bd_left 14
  norm_num at h
  rw [h, bd14]; norm_num [mediant]
lemma sb29 : sternBrocot 29 = (7, 2) := by
  unfold sternBrocot; rw [bd29]; norm_num [mediant]
lemma bd30 : sternBrocotBounds 30 = ((4, 1), (1, 0)) := by
  have h := bd_right 14
  norm_num at h
  rw [h, bd14]; norm_num [mediant]
lemma sb30 : sternBrocot 30 = (5, 1) := by
  unfold sternBrocot; rw [bd30]; norm_num [mediant]
lemma cwtwo7 : Two calkinWilf 7 :=
  ⟨0, 1, 0, 3, by decide, ⟨by norm_num, by norm_num, by rw [cw_zero, cw1, cw7]; decide⟩,
    ⟨by norm_num, by norm_num, by rw [cw_zero, cw3, cw7]; decide⟩⟩
lemma cwtwo8 : Two calkinWilf 8 :=
  ⟨2, 4, 3, 5, by decide, ⟨by norm_num, by norm_num, by rw [cw2, cw4, cw8]; decide⟩,
    ⟨by norm_num, by norm_num, by rw [cw3, cw5, cw8]; decide⟩⟩
lemma cwtwo9 : Two calkinWilf 9 :=
  ⟨0, 5, 4, 6, by decide, ⟨by norm_num, by norm_num, by rw [cw_zero, cw5, cw9]; decide⟩,
    ⟨by norm_num, by norm_num, by rw [cw4, cw6, cw9]; decide⟩⟩
lemma cwtwo11 : Two calkinWilf 11 :=
  ⟨2, 5, 8, 10, by decide, ⟨by norm_num, by norm_num, by rw [cw2, cw5, cw11]; decide⟩,
    ⟨by norm_num, by norm_num, by rw [cw8, cw10, cw11]; decide⟩⟩
lemma cwtwo12 : Two calkinWilf 12 :=
  ⟨0, 4, 3, 5, by decide, ⟨by norm_num, by norm_num, by rw [cw_zero, cw4, cw12]; decide⟩,
    ⟨by norm_num, by norm_num, by rw [cw3, cw5, cw12]; decide⟩⟩
lemma cwtwo13 : Two calkinWilf 13 :=
  ⟨1, 5, 4, 6, by decide, ⟨by norm_num, by norm_num, by rw [cw1, cw5, cw13]; decide⟩,
    ⟨by norm_num, by norm_num, by rw [cw4, cw6, cw13]; decide⟩⟩
lemma cwtwo14 : Two calkinWilf 14 :=
  ⟨0, 2, 4, 5, by decide, ⟨by norm_num, by norm_num, by rw [cw_zero, cw2, cw14]; decide⟩,
    ⟨by norm_num, by norm_num, by rw [cw4, cw5, cw14]; decide⟩⟩
lemma cwtwo15 : Two calkinWilf 15 :=
  ⟨0, 1, 0, 3, by decide, ⟨by norm_num, by norm_num, by rw [cw_zero, cw1, cw15]; decide⟩,
    ⟨by norm_num, by norm_num, by rw [cw_zero, cw3, cw15]; decide⟩⟩
lemma cwtwo16 : Two calkinWilf 16 :=
  ⟨2, 4, 2, 8, by decide, ⟨by norm_num, by norm_num, by rw [cw2, cw4, cw16]; decide⟩,
    ⟨by norm_num, by norm_num, by rw [cw2, cw8, cw16]; decide⟩⟩
lemma cwtwo17 : Two calkinWilf 17 :=
  ⟨0, 5, 0, 9, by decide, ⟨by norm_num, by norm_num, by rw [cw_zero, cw5, cw17]; decide⟩,
    ⟨by norm_num, by norm_num, by rw [cw_zero, cw9, cw17]; decide⟩⟩
lemma cwtwo18 : Two calkinWilf 18 :=
  ⟨3, 5, 3, 8, by decide, ⟨by norm_num, by norm_num, by rw [cw3, cw5, cw18]; decide⟩,
    ⟨by norm_num, by norm_num, by rw [cw3, cw8, cw18]; decide⟩⟩
lemma cwtwo19 : Two calkinWilf 19 :=
  ⟨4, 6, 4, 9, by decide, ⟨by norm_num, by norm_num, by rw [cw4, cw6, cw19]; decide⟩,
    ⟨by norm_num, by norm_num, by rw [cw4, cw9, cw19]; decide⟩⟩
lemma cwtwo20 : Two calkinWilf 20 :=
  ⟨9, 11, 2, 12, by decide, ⟨by norm_num, by norm_num, by rw [cw9, cw11, cw20]; decide⟩,
    ⟨by norm_num, by norm_num, by rw [cw2, cw12, cw20]; decide⟩⟩
lemma cwtwo21 : Two calkinWilf 21 :=
  ⟨3, 9, 10, 12, by decide, ⟨by norm_num, by norm_num, by rw [cw3, cw9, cw21]; decide⟩,
    ⟨by norm_num, by norm_num, by rw [cw10, cw12, cw21]; decide⟩⟩
lemma cwtwo22 : Two calkinWilf 22 :=
  ⟨1, 4, 7, 8, by decide, ⟨by norm_num, by norm_num, by rw [cw1, cw4, cw22]; decide⟩,
    ⟨by norm_num, by norm_num, by rw [cw7, cw8, cw22]; decide⟩⟩
lemma sbtwo7 : Two sternBrocot 7 :=
  ⟨0, 1, 0, 3, by decide, ⟨by norm_num, by norm_num, by rw [sb_zero, sb1, sb7]; decide⟩,
    ⟨by norm_num, by norm_num, by rw [sb_zero, sb3, sb7]; decide⟩⟩
lemma sbtwo9 : Two sternBrocot 9 :=
  ⟨0, 4, 5, 6, by decide, ⟨by norm_num, by norm_num, by rw [sb_zero, sb4, sb9]; decide⟩,
    ⟨by norm_num, by norm_num, by rw [sb5, sb6, sb9]; decide⟩⟩
lemma sbtwo10 : Two sternBrocot 10 :=
  ⟨1, 4, 5, 6, by decide, ⟨by norm_num, by norm_num, by rw [sb1, sb4, sb10]; decide⟩,
    ⟨by norm_num, by norm_num, by rw [sb5, sb6, sb10]; decide⟩⟩
lemma sbtwo11 : Two sternBrocot 11 :=
  ⟨3, 4, 2, 5, by decide, ⟨by norm_num, by norm_num, by rw [sb3, sb4, sb11]; decide⟩,
    ⟨by norm_num, by norm_num, by rw [sb2, sb5, sb11]; decide⟩⟩
lemma sbtwo12 : Two sternBrocot 12 :=
  ⟨3, 4, 0, 5, by decide, ⟨by norm_num, by norm_num, by rw [sb3, sb4, sb12]; decide⟩,
    ⟨by norm_num, by norm_num, by rw [sb_zero, sb5, sb12]; decide⟩⟩
lemma sbtwo13 : Two sternBrocot 13 :=
  ⟨1, 5, 8, 10, by decide, ⟨by norm_num, by norm_num, by rw [sb1, sb5, sb13]; decide⟩,
    ⟨by norm_num, by norm_num, by rw [sb8, sb10, sb13]; decide⟩⟩
lemma sbtwo14 : Two sternBrocot 14 :=
  ⟨0, 2, 4, 5, by decide, ⟨by norm_num, by norm_num, by rw [sb_zero, sb2, sb14]; decide⟩,
    ⟨by norm_num, by norm_num, by rw [sb4, sb5, sb14]; decide⟩⟩
lemma sbtwo15 : Two sternBrocot 15 :=
  ⟨0, 1, 0, 3, by decide, ⟨by norm_num, by norm_num, by rw [sb_zero, sb1, sb15]; decide⟩,
    ⟨by norm_num, by norm_num, by rw [sb_zero, sb3, sb15]; decide⟩⟩
lemma sbtwo16 : Two sternBrocot 16 :=
  ⟨2, 4, 2, 8, by decide, ⟨by norm_num, by norm_num, by rw [sb2, sb4, sb16]; decide⟩,
    ⟨by norm_num, by norm_num, by rw [sb2, sb8, sb16]; decide⟩⟩
lemma sbtwo17 : Two sternBrocot 17 :=
  ⟨5, 6, 1, 8, by decide, ⟨by norm_num, by norm_num, by rw [sb5, sb6, sb17]; decide⟩,
    ⟨by norm_num, by norm_num, by rw [sb1, sb8, sb17]; decide⟩⟩
lemma sbtwo18 : Two sternBrocot 18 :=
  ⟨5, 6, 3, 8, by decide, ⟨by norm_num, by norm_num, by rw [sb5, sb6, sb18]; decide⟩,
    ⟨by norm_num, by norm_num, by rw [sb3, sb8, sb18]; decide⟩⟩
lemma sbtwo19 : Two sternBrocot 19 :=
  ⟨0, 4, 7, 8, by decide, ⟨by norm_num, by norm_num, by rw [sb_zero, sb4, sb19]; decide⟩,
    ⟨by norm_num, by norm_num, by rw [sb7, sb8, sb19]; decide⟩⟩
lemma sbtwo20 : Two sternBrocot 20 :=
  ⟨7, 8, 1, 9, by decide, ⟨by norm_num, by norm_num, by rw [sb7, sb8, sb20]; decide⟩,
    ⟨by norm_num, by norm_num, by rw [sb1, sb9, sb20]; decide⟩⟩
lemma sbtwo21 : Two sternBrocot 21 :=
  ⟨3, 9, 0, 10, by decide, ⟨by norm_num, by norm_num, by rw [sb3, sb9, sb21]; decide⟩,
    ⟨by norm_num, by norm_num, by rw [sb_zero, sb10, sb21]; decide⟩⟩
lemma sbtwo22 : Two sternBrocot 22 :=
  ⟨1, 4, 8, 9, by decide, ⟨by norm_num, by norm_num, by rw [sb1, sb4, sb22]; decide⟩,
    ⟨by norm_num, by norm_num, by rw [sb8, sb9, sb22]; decide⟩⟩
lemma sbtwo23 : Two sternBrocot 23 :=
  ⟨2, 5, 7, 10, by decide, ⟨by norm_num, by norm_num, by rw [sb2, sb5, sb23]; decide⟩,
    ⟨by norm_num, by norm_num, by rw [sb7, sb10, sb23]; decide⟩⟩
lemma sbtwo24 : Two sternBrocot 24 :=
  ⟨8, 9, 0, 11, by decide, ⟨by norm_num, by norm_num, by rw [sb8, sb9, sb24]; decide⟩,
    ⟨by norm_num, by norm_num, by rw [sb_zero, sb11, sb24]; decide⟩⟩
lemma sbtwo25 : Two sternBrocot 25 :=
  ⟨8, 9, 2, 12, by decide, ⟨by norm_num, by norm_num, by rw [sb8, sb9, sb25]; decide⟩,
    ⟨by norm_num, by norm_num, by rw [sb2, sb12, sb25]; decide⟩⟩
lemma sbtwo26 : Two sternBrocot 26 :=
  ⟨0, 5, 7, 10, by decide, ⟨by norm_num, by norm_num, by rw [sb_zero, sb5, sb26]; decide⟩,
    ⟨by norm_num, by norm_num, by rw [sb7, sb10, sb26]; decide⟩⟩
lemma sbtwo27 : Two sternBrocot 27 :=
  ⟨3, 4, 3, 11, by decide, ⟨by norm_num, by norm_num, by rw [sb3, sb4, sb27]; decide⟩,
    ⟨by norm_num, by norm_num, by rw [sb3, sb11, sb27]; decide⟩⟩
lemma sbtwo28 : Two sternBrocot 28 :=
  ⟨3, 4, 3, 11, by decide, ⟨by norm_num, by norm_num, by rw [sb3, sb4, sb28]; decide⟩,
    ⟨by norm_num, by norm_num, by rw [sb3, sb11, sb28]; decide⟩⟩
lemma sbtwo29 : Two sternBrocot 29 :=
  ⟨1, 5, 7, 11, by decide, ⟨by norm_num, by norm_num, by rw [sb1, sb5, sb29]; decide⟩,
    ⟨by norm_num, by norm_num, by rw [sb7, sb11, sb29]; decide⟩⟩
lemma sbtwo30 : Two sternBrocot 30 :=
  ⟨0, 2, 3, 5, by decide, ⟨by norm_num, by norm_num, by rw [sb_zero, sb2, sb30]; decide⟩,
    ⟨by norm_num, by norm_num, by rw [sb3, sb5, sb30]; decide⟩⟩

/-- Two earlier pairs from place 7 on, except in place 10. -/
lemma cw_two (k : ℕ) (h7 : 7 ≤ k) (hk : k ≠ 10) : Two calkinWilf k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    by_cases h : k ≤ 22
    · interval_cases k
      · exact cwtwo7
      · exact cwtwo8
      · exact cwtwo9
      · exact absurd rfl hk
      · exact cwtwo11
      · exact cwtwo12
      · exact cwtwo13
      · exact cwtwo14
      · exact cwtwo15
      · exact cwtwo16
      · exact cwtwo17
      · exact cwtwo18
      · exact cwtwo19
      · exact cwtwo20
      · exact cwtwo21
      · exact cwtwo22
    · obtain ⟨m, hm | hm⟩ : ∃ m, k = 2 * m + 1 ∨ k = 2 * m + 2 := ⟨(k - 1) / 2, by omega⟩
      · subst hm
        exact (ih m (by omega) (by omega) (by omega)).map (fun n => 2 * n + 1) L
          (fun i j h => by omega) (fun _ _ _ => cross_L) cw_left
      · subst hm
        exact (ih m (by omega) (by omega) (by omega)).map (fun n => 2 * n + 2) R
          (fun i j h => by omega) (fun _ _ _ => cross_R) cw_right

theorem cw_main : {k : ℕ | ∃ q, EarlierPair calkinWilf k q} = {0, 1, 2, 4, 5}ᶜ ∧
    {k : ℕ | ∃! q, EarlierPair calkinWilf k q} = {3, 6, 10} := by
  refine finish cw_inj 10 1 4 (by norm_num) ?_ ?_ ?_ (by norm_num) ?_ cw_two
  · intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl <;> intro j hj i hi <;> interval_cases j <;>
      interval_cases i <;> simp only [cw_zero, cw1, cw2, cw3, cw4, cw5] <;> decide
  · intro j hj i hi
    interval_cases j <;> interval_cases i <;> simp only [cw_zero, cw1, cw2, cw3] <;> decide
  · intro j hj i hi
    interval_cases j <;> interval_cases i <;> simp only [cw_zero, cw1, cw2, cw3, cw4, cw5, cw6] <;> decide
  · intro j hj i hi
    interval_cases j <;> interval_cases i <;> simp only [cw_zero, cw1, cw2, cw3, cw4, cw5, cw6, cw7, cw8, cw9, cw10] <;> decide


/-- Two earlier pairs from place 7 on, except in place 8. -/
lemma sb_two (k : ℕ) (h7 : 7 ≤ k) (hk : k ≠ 8) : Two sternBrocot k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    by_cases h : k ≤ 30
    · interval_cases k
      · exact sbtwo7
      · exact absurd rfl hk
      · exact sbtwo9
      · exact sbtwo10
      · exact sbtwo11
      · exact sbtwo12
      · exact sbtwo13
      · exact sbtwo14
      · exact sbtwo15
      · exact sbtwo16
      · exact sbtwo17
      · exact sbtwo18
      · exact sbtwo19
      · exact sbtwo20
      · exact sbtwo21
      · exact sbtwo22
      · exact sbtwo23
      · exact sbtwo24
      · exact sbtwo25
      · exact sbtwo26
      · exact sbtwo27
      · exact sbtwo28
      · exact sbtwo29
      · exact sbtwo30
    · obtain ⟨m, hm, hm', hs | hs⟩ := unshift k (by omega)
      · rw [hs]
        exact (ih m hm (by omega) (by omega)).map (fun n => n + 2 ^ lev n) L
          (fun i j h => by have := lev_mono h; omega) (fun _ _ _ => cross_L) sb_L
      · rw [hs]
        exact (ih m hm (by omega) (by omega)).map (fun n => n + 2 ^ (lev n + 1)) R
          (fun i j h => by have := lev_mono h; simp only [pow_succ]; omega)
          (fun _ _ _ => cross_R) sb_R

theorem sb_main : {k : ℕ | ∃ q, EarlierPair sternBrocot k q} = {0, 1, 2, 4, 5}ᶜ ∧
    {k : ℕ | ∃! q, EarlierPair sternBrocot k q} = {3, 6, 8} := by
  refine finish sb_inj 8 2 4 (by norm_num) ?_ ?_ ?_ (by norm_num) ?_ sb_two
  · intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl <;> intro j hj i hi <;> interval_cases j <;>
      interval_cases i <;> simp only [sb_zero, sb1, sb2, sb3, sb4, sb5] <;> decide
  · intro j hj i hi
    interval_cases j <;> interval_cases i <;> simp only [sb_zero, sb1, sb2, sb3] <;> decide
  · intro j hj i hi
    interval_cases j <;> interval_cases i <;> simp only [sb_zero, sb1, sb2, sb3, sb4, sb5, sb6] <;> decide
  · intro j hj i hi
    interval_cases j <;> interval_cases i <;> simp only [sb_zero, sb1, sb2, sb3, sb4, sb5, sb6, sb7, sb8] <;> decide

end OMA_mo_288210_c2_aux

theorem OMA.solution : type_of% @OMA.S_mo_288210_c2.main :=
  ⟨OMA_mo_288210_c2_aux.cw_main, OMA_mo_288210_c2_aux.sb_main⟩
