import OMAStatements.S_mo_210195_c2

open OMA.S_mo_210195_c2 Module
noncomputable section
namespace SparsePlane
variable {t : Finset (ℝ × ℝ)}

def M (i j : ℕ) (p : ↥t) : ℝ := p.val.1 ^ i * p.val.2 ^ j

lemma full (V : Submodule ℝ (↥t → ℝ)) (h : ∀ i j, M i j ∈ V) : V = ⊤ := by
  classical
  have sep (p : ↥t) (u : Finset (↥t)) (hp : p ∉ u) :
      ∃ g : ↥t → ℝ, g p = 1 ∧ (∀ q ∈ u, g q = 0) ∧
        ∀ i j, (fun r => g r * M i j r) ∈ V := by
    induction u using Finset.induction_on with
    | empty => exact ⟨fun _ => 1, rfl, by simp, by simpa using h⟩
    | @insert q u _ ih =>
      simp only [Finset.mem_insert, not_or] at hp
      obtain ⟨hne, hu⟩ := hp
      obtain ⟨g, hg, hz, hm⟩ := ih hu
      have step (f : ↥t → ℝ) (hf : f p ≠ f q)
          (hs : ∀ i j, (fun r => g r * M i j r * f r) ∈ V) :
          ∃ w : ↥t → ℝ, w p = 1 ∧ (∀ r ∈ insert q u, w r = 0) ∧
            ∀ i j, (fun r => w r * M i j r) ∈ V := by
        refine ⟨fun r => g r * (f r - f q) / (f p - f q), ?_, ?_, ?_⟩
        · simp [hg, sub_ne_zero.mpr hf]
        · intro r hr
          rcases Finset.mem_insert.mp hr with rfl | hr
          · simp
          · simp [hz r hr]
        · intro i j
          convert V.smul_mem (f p - f q)⁻¹ (V.sub_mem (hs i j)
            (V.smul_mem (f q) (hm i j))) using 1
          ext r
          simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, div_eq_mul_inv]
          ring
      by_cases hx : p.val.1 = q.val.1
      · apply step (fun r => r.val.2) (fun e => hne (Subtype.ext (Prod.ext hx e)))
        intro i j
        convert hm i (j+1) using 1
        ext r
        simp only [M, pow_succ]
        ring
      · apply step (fun r => r.val.1) hx
        intro i j
        convert hm (i+1) j using 1
        ext r
        simp only [M, pow_succ]
        ring
  apply top_unique
  intro f _
  have one (p : ↥t) : (fun r => if p = r then f p else 0) ∈ V := by
    obtain ⟨g, hg, hz, hm⟩ := sep p (Finset.univ.erase p) (by simp)
    convert V.smul_mem (f p) (hm 0 0) using 1
    ext r
    by_cases he : p = r
    · subst r; simp [hg, M]
    · simp [he, hz r (by simp [Ne.symm he]), M]
  convert V.sum_mem (t := Finset.univ) (fun p _ => one p) using 1
  ext r
  simp

lemma reduceM (V : Submodule ℝ (↥t → ℝ)) (a b u v : ℕ) (z : ℝ) (hz : z ≠ 0)
    (s : Finset (ℕ × ℕ)) (w : ℕ × ℕ → ℝ) (A B : ℕ × ℕ → ℕ)
    (eq : ∀ p : ↥t, z * M a b p + ∑ k ∈ s, w k * M (A k) (B k) p = 0)
    (mem : ∀ k ∈ s, w k ≠ 0 → M (A k + u) (B k + v) ∈ V) :
    M (a+u) (b+v) ∈ V := by
  apply (V.smul_mem_iff hz).mp
  have e : z • (M (a+u) (b+v) : ↥t → ℝ) =
      -(∑ k ∈ s, w k • (M (A k + u) (B k + v) : ↥t → ℝ)) := by
    ext p
    simp only [Pi.smul_apply, Pi.neg_apply, Finset.sum_apply, smul_eq_mul]
    have h := congrArg (fun r : ℝ => r * M u v p) (eq p)
    simp only [add_mul, Finset.sum_mul, zero_mul] at h
    rw [eq_neg_iff_add_eq_zero]
    convert h using 2
    · simp only [M, pow_add]; ring
    · apply Finset.sum_congr rfl
      intro k _
      simp only [M, pow_add]; ring
  rw [e]
  apply V.neg_mem
  apply V.sum_mem
  intro k hk
  by_cases hw : w k = 0
  · simp [hw]
  exact V.smul_mem _ (mem k hk hw)

lemma mulPred (x : ℝ) (i : ℕ) : (i : ℝ) * x ^ (i-1) * x = i * x ^ i := by
  cases i with
  | zero => simp
  | succ i => simp [pow_succ, mul_assoc]

def E (n : ℕ) (c : ℕ × ℕ → ℝ) (k : ℕ × ℕ) :=
  (n + 1 - (k.1 : ℝ) - k.2) * c k

lemma euler {n : ℕ} {s : Finset (ℕ × ℕ)} {c : ℕ × ℕ → ℝ}
    (p : ↥t) (h : singular n s c p.val) :
    ∑ k ∈ s, E n c k * M k.1 k.2 p = 0 := by
  obtain ⟨hf, hx, hy⟩ := h
  have eq : ∑ k ∈ s, E n c k * M k.1 k.2 p =
      (n+1 : ℝ) * (∑ k ∈ s, c k * p.val.1 ^ k.1 * p.val.2 ^ k.2) -
      (∑ k ∈ s, c k * k.1 * p.val.1 ^ (k.1-1) * p.val.2 ^ k.2) * p.val.1 -
      (∑ k ∈ s, c k * k.2 * p.val.1 ^ k.1 * p.val.2 ^ (k.2-1)) * p.val.2 := by
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    unfold E M
    linear_combination c k * p.val.2 ^ k.2 * mulPred p.val.1 k.1 +
      c k * p.val.1 ^ k.1 * mulPred p.val.2 k.2
  rw [eq]
  simp only [pow_succ] at hf
  linear_combination ((n : ℝ)+1) * hf - p.val.1 * hx - p.val.2 * hy

lemma generate {n d : ℕ} (hd : d < n) {s : Finset (ℕ × ℕ)} {c : ℕ × ℕ → ℝ}
    (hs : ∀ k ∈ s, k.1 + k.2 ≤ d) (ht : ∀ p ∈ t, singular n s c p)
    (l : ℕ × ℕ) (hl : l ∈ s) (hc : c l ≠ 0)
    (lead : ∀ k ∈ s, c k ≠ 0 → k ≠ l →
      k.1 + k.2 < l.1 + l.2 ∨ (k.1 + k.2 = l.1 + l.2 ∧ k.1 < l.1))
    (V : Submodule ℝ (↥t → ℝ))
    (base : ∀ i j, i < n → j < n → (i < d ∨ j < d) → M i j ∈ V)
    (i j : ℕ) : M i j ∈ V := by
  have hn : (n+1 : ℝ) ≠ 0 := by positivity
  by_cases hi : n ≤ i
  · obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hi
    rw [← Nat.zero_add j]
    refine reduceM V n 0 u j _ hn s (fun k => c k * k.1)
      (fun k => k.1-1) Prod.snd ?_ ?_
    · intro p
      simpa [M, mul_assoc] using (ht p.val p.property).2.1
    · intro k hk _
      have h := hs k hk
      exact generate hd hs ht l hl hc lead V base (k.1-1+u) (k.2+j)
  by_cases hj : n ≤ j
  · obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [← Nat.zero_add i]
    refine reduceM V 0 n i v _ hn s (fun k => c k * k.2)
      Prod.fst (fun k => k.2-1) ?_ ?_
    · intro p
      simpa [M, mul_assoc] using (ht p.val p.property).2.2
    · intro k hk _
      have h := hs k hk
      exact generate hd hs ht l hl hc lead V base (k.1+i) (k.2-1+v)
  by_cases small : i < d ∨ j < d
  · exact base i j (by omega) (by omega) small
  have h := hs l hl
  have hz : E n c l ≠ 0 := by
    apply mul_ne_zero _ hc
    have h' : (l.1 : ℝ) + l.2 ≤ d := by exact_mod_cast h
    have hd' : (d : ℝ) < n := by exact_mod_cast hd
    linarith
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le (show l.1 ≤ i by omega)
  obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le (show l.2 ≤ j by omega)
  refine reduceM V l.1 l.2 u v _ hz (s.erase l) (E n c) Prod.fst Prod.snd ?_ ?_
  · intro p
    rw [Finset.add_sum_erase _ (fun k => E n c k * M k.1 k.2 p) hl]
    exact euler p (ht p.val p.property)
  · intro k hk hw
    obtain ⟨hne, hks⟩ := Finset.mem_erase.mp hk
    have ord := lead k hks (fun e => hw (by simp [E, e])) hne
    exact generate hd hs ht l hl hc lead V base (k.1+u) (k.2+v)
termination_by (i+j, i)
decreasing_by all_goals omega

end SparsePlane
open SparsePlane

theorem OMA.solution : type_of% @OMA.S_mo_210195_c2.main := by
  classical
  intro n d hd s c hs t ht
  let r := s.filter (fun k => c k ≠ 0)
  by_cases hr : r.Nonempty
  · let D : ℕ × ℕ → ℕ := fun k => k.1 + k.2
    obtain ⟨a, ha, hmax⟩ := r.exists_max_image D hr
    obtain ⟨l, hl, hx⟩ := (r.filter (fun k => D k = D a)).exists_max_image
      Prod.fst ⟨a, Finset.mem_filter.mpr ⟨ha, rfl⟩⟩
    obtain ⟨hlr, he⟩ := Finset.mem_filter.mp hl
    obtain ⟨hls, hc⟩ := Finset.mem_filter.mp hlr
    have lead : ∀ k ∈ s, c k ≠ 0 → k ≠ l →
        D k < D l ∨ (D k = D l ∧ k.1 < l.1) := by
      intro k hk hck hne
      have hkr : k ∈ r := Finset.mem_filter.mpr ⟨hk, hck⟩
      rw [he]
      rcases (hmax k hkr).lt_or_eq with h | h
      · exact Or.inl h
      have hle := hx k (Finset.mem_filter.mpr ⟨hkr, h⟩)
      refine Or.inr ⟨h, lt_of_le_of_ne hle ?_⟩
      intro e
      apply hne
      dsimp [D] at h he
      exact Prod.ext e (by omega)
    let b := (Finset.range d ×ˢ Finset.range n) ∪ (Finset.range n ×ˢ Finset.range d)
    let w := b.image (fun k => (M k.1 k.2 : ↥t → ℝ))
    let V := Submodule.span ℝ (↑w : Set (↥t → ℝ))
    have top : V = ⊤ := by
      apply full
      apply generate hd hs ht l hls hc lead
      intro i j hi hj h
      apply Submodule.subset_span
      exact Finset.mem_image.mpr ⟨(i,j), by simp [b, hi, hj, h], rfl⟩
    have bound : finrank ℝ V ≤ w.card := finrank_span_finset_le_card w
    rw [top, finrank_top, finrank_pi, Fintype.card_coe] at bound
    apply le_max_of_le_right
    refine bound.trans (Finset.card_image_le.trans ?_)
    apply (Finset.card_union_le _ _).trans
    simp only [Finset.card_product, Finset.card_range]
    exact le_of_eq (by ring)
  · have origin (p : ℝ × ℝ) (hp : p ∈ t) : p = (0, 0) := by
      obtain ⟨_, hx, hy⟩ := ht p hp
      have zero (k) (hk : k ∈ s) : c k = 0 := by
        by_contra h
        exact hr ⟨k, Finset.mem_filter.mpr ⟨hk, h⟩⟩
      rw [Finset.sum_eq_zero (fun k hk => by rw [zero k hk]; ring), add_zero] at hx hy
      have hn : (n+1 : ℝ) ≠ 0 := by positivity
      apply Prod.ext
      · by_contra h
        exact mul_ne_zero hn (pow_ne_zero n h) hx
      · by_contra h
        exact mul_ne_zero hn (pow_ne_zero n h) hy
    apply le_max_of_le_left
    exact Finset.card_le_one.mpr fun p hp q hq => (origin p hp).trans (origin q hq).symm
