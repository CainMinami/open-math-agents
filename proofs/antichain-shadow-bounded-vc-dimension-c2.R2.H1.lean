import OMAReductions.R_antichain_shadow_bounded_vc_dimension_c2_R2
-- Credit: @Qwert-ly

open Finset
open scoped Classical
open OMA.S_antichain_shadow_bounded_vc_dimension_c2

noncomputable section

namespace UniformShadow

variable {n d r : ℕ}
private abbrev Block (n : ℕ) := Finset (Fin n)
private abbrev Family (n : ℕ) := Finset (Block n)
private abbrev W (F : Family n) (d : ℕ) := shadow n d F

variable {F : Family n} {S T P N D B E : Block n} {x : Fin n}

private theorem level (e : ↥(W F d)) : e.val.card = d := by
  obtain ⟨_, _, h⟩ := mem_biUnion.mp e.property
  exact (mem_powersetCard.mp h).2

private def point (hB : B ∈ F) (hE : E ⊆ B) (hc : E.card = d) : ↥(W F d) :=
  ⟨E, mem_biUnion.mpr ⟨B, hB, mem_powersetCard.mpr ⟨hE, hc⟩⟩⟩

private def X (F : Family n) (S : Block n) : ↥F → ℚ :=
  fun a => if S ⊆ a.val then 1 else 0

private def Y (F : Family n) (P N : Block n) : ↥F → ℚ :=
  fun a => if P ⊆ a.val ∧ Disjoint N a.val then 1 else 0

private theorem unrestricted (F : Family n) (P : Block n) : Y F P ∅ = X F P := by
  funext a
  simp [X, Y]

private theorem splitTrace (F : Family n) (P N : Block n) (x : Fin n) :
    Y F P (insert x N) = Y F P N - Y F (insert x P) N := by
  funext a
  by_cases hx : x ∈ a.val
  · simp [Y, disjoint_insert_left, insert_subset_iff, hx]
  · simp [Y, disjoint_insert_left, insert_subset_iff, hx]

private theorem missing (hv : F.vcDim ≤ d) (hc : d < S.card) :
    ∃ P N : Block n, Disjoint P N ∧ P ∪ N = S ∧ Y F P N = 0 := by
  by_contra h
  have hs : F.Shatters S := by
    intro P hp
    have hn : Y F P (S \ P) ≠ 0 :=
      fun hz => h ⟨P, S \ P, disjoint_left.mpr (fun _ hy hz' => (mem_sdiff.mp hz').2 hy),
        by
          ext y
          simp only [mem_union, mem_sdiff]
          constructor
          · exact fun hy => hy.elim (fun h' => hp h') And.left
          · intro hy
            by_cases hpy : y ∈ P
            · exact Or.inl hpy
            · exact Or.inr ⟨hy, hpy⟩, hz⟩
    have hex : ∃ a : ↥F, P ⊆ a.val ∧ Disjoint (S \ P) a.val := by
      by_contra hno
      apply hn
      funext a
      have hn' : ¬ (P ⊆ a.val ∧ Disjoint (S \ P) a.val) := fun ha => hno ⟨a, ha⟩
      exact if_neg hn'
    obtain ⟨a, ha, hd⟩ := hex
    have he : S ∩ a.val = P := by
      ext y
      rw [mem_inter]
      exact ⟨fun hy => by
        by_contra hpy
        exact disjoint_left.mp hd (mem_sdiff.mpr ⟨hy.1, hpy⟩) hy.2,
        fun hy => ⟨hp hy, ha hy⟩⟩
    exact ⟨a.val, a.property, he⟩
  exact (not_le.mpr hc) ((Finset.le_sup (f := Finset.card) (mem_shatterer.mpr hs)).trans hv)

private def f (r d p : ℕ) : ℚ := 1 / ((r - p).choose (d - p) : ℚ)

private theorem f_pos (hr : d < r) (p : ℕ) : 0 < f r d p := by
  apply div_pos one_pos
  exact_mod_cast Nat.choose_pos (Nat.sub_le_sub_right hr.le p)

/- The range of the incidence map is the span of the shadow columns. -/
private def synth (F : Family n) (d : ℕ) : (↥(W F d) → ℚ) →ₗ[ℚ] (↥F → ℚ) where
  toFun v := ∑ e : ↥(W F d), v e • X F e.val
  map_add' u v := by simp only [Pi.add_apply, add_smul, sum_add_distrib]
  map_smul' c v := by
    change (∑ e : ↥(W F d), (c * v e) • X F e.val) =
      c • ∑ e : ↥(W F d), v e • X F e.val
    rw [smul_sum]
    exact sum_congr rfl fun _ _ => mul_smul _ _ _

private def coeff (F : Family n) (r d : ℕ) (S : Block n) (e : ↥(W F d)) : ℚ :=
  if S ⊆ e.val then f r d S.card else 0

private theorem countRow (hu : ∀ A ∈ F, A.card = r) (a : ↥F)
    (hs : S ⊆ a.val) (hc : S.card ≤ d) :
    (univ.filter (fun e : ↥(W F d) => S ⊆ e.val ∧ e.val ⊆ a.val)).card =
      (r - S.card).choose (d - S.card) := by
  rw [← hu a.val a.property, ← card_sdiff_of_subset hs, ← card_powersetCard]
  apply card_bij (fun (e : ↥(W F d)) _ => e.val \ S)
  · intro e he
    obtain ⟨_, hse, hea⟩ := mem_filter.mp he
    refine mem_powersetCard.mpr ⟨?_, by rw [card_sdiff_of_subset hse, level]⟩
    intro y hy
    exact mem_sdiff.mpr ⟨hea (mem_sdiff.mp hy).1, (mem_sdiff.mp hy).2⟩
  · intro e he g hg h
    apply Subtype.ext
    have hse := (mem_filter.mp he).2.1
    have hsg := (mem_filter.mp hg).2.1
    ext y
    by_cases hy : y ∈ S
    · exact iff_of_true (hse hy) (hsg hy)
    · simpa only [mem_sdiff, hy, not_false_eq_true, and_true] using
        (show y ∈ e.val \ S ↔ y ∈ g.val \ S by rw [h])
  · intro U hU
    obtain ⟨hua, huc⟩ := mem_powersetCard.mp hU
    have hu' : Disjoint S U := disjoint_left.mpr fun _ hy hz => (mem_sdiff.mp (hua hz)).2 hy
    have hsub : S ∪ U ⊆ a.val :=
      union_subset hs (fun _ hy => (mem_sdiff.mp (hua hy)).1)
    have hcard : (S ∪ U).card = d := by rw [card_union_of_disjoint hu', huc]; omega
    refine ⟨point a.property hsub hcard, mem_filter.mpr
      ⟨mem_univ _, subset_union_left, hsub⟩, ?_⟩
    change (S ∪ U) \ S = U
    ext y
    simp only [mem_sdiff, mem_union]
    exact ⟨fun h => h.1.resolve_left h.2,
      fun h => ⟨Or.inr h, (mem_sdiff.mp (hua h)).2⟩⟩

private theorem low (hu : ∀ A ∈ F, A.card = r) (hr : d < r) (hc : S.card ≤ d) :
    synth F d (coeff F r d S) = X F S := by
  funext a
  change (∑ e : ↥(W F d), coeff F r d S e • X F e.val) a = _
  rw [Fintype.sum_apply]
  by_cases hs : S ⊆ a.val
  · let p := fun e : ↥(W F d) => S ⊆ e.val ∧ e.val ⊆ a.val
    have hsum : (∑ e : ↥(W F d), (coeff F r d S e • X F e.val) a) =
        ∑ _e ∈ univ.filter p, f r d S.card := by
      rw [sum_filter]
      refine sum_congr rfl fun e _ => ?_
      by_cases he : S ⊆ e.val
      · by_cases ha : e.val ⊆ a.val <;> simp [coeff, X, he, ha]
      · simp [coeff, he]
    have hpos : (0 : ℚ) < ((r - S.card).choose (d - S.card) : ℚ) := by
      exact_mod_cast Nat.choose_pos (Nat.sub_le_sub_right hr.le S.card)
    rw [hsum, sum_const, nsmul_eq_mul, countRow hu a hs hc]
    rw [f, one_div, mul_inv_cancel₀ hpos.ne', X, if_pos hs]
  · rw [show X F S a = 0 from if_neg hs]
    refine sum_eq_zero fun e _ => ?_
    by_cases he : e.val ⊆ a.val
    · simp [coeff, show ¬ S ⊆ e.val from fun h => hs (h.trans he)]
    · simp [X, he]

/- A trace is computed by successive differences. If all lower degrees are
   known, only the term indexed by the full union can have an error. -/
private theorem traceError {V : Type} [AddCommGroup V] [Module ℚ V]
    (L : (↥F → ℚ) →ₗ[ℚ] V) (v : Block n → Block n → V)
    (step : ∀ P N : Block n, ∀ x ∉ N, x ∉ P →
      v P (insert x N) = v P N - v (insert x P) N)
    (m : ℕ) (base : ∀ S : Block n, S.card < m → L (X F S) = v S ∅)
    (hd : Disjoint P N) (hc : (P ∪ N).card ≤ m) :
    L (Y F P N) = v P N + (-1 : ℚ) ^ N.card • (L (X F (P ∪ N)) - v (P ∪ N) ∅) := by
  induction N using Finset.induction_on generalizing P with
  | empty =>
    rw [unrestricted, union_empty, card_empty, pow_zero, one_smul]
    abel
  | @insert x N hx ih =>
    obtain ⟨hp, hnp⟩ := disjoint_insert_left.mp hd.symm
    have hpn := hnp.symm
    have hnot : x ∉ P ∪ N := by simp [hp, hx]
    rw [union_insert, card_insert_of_notMem hnot] at hc
    have hl := ih (P := P) hpn (Nat.le_of_succ_le hc)
    rw [base _ hc, sub_self, smul_zero, add_zero] at hl
    have hh := ih (P := insert x P) (disjoint_insert_left.mpr ⟨hx, hpn⟩)
      (by rw [insert_union, card_insert_of_notMem hnot]; exact hc)
    rw [splitTrace, map_sub, hl, hh, step P N x hx hp, insert_union, union_insert,
      card_insert_of_notMem hx, pow_succ, mul_neg_one, neg_smul]
    abel

private theorem spans (hv : F.vcDim ≤ d) (hu : ∀ A ∈ F, A.card = r) (hr : d < r)
    (S : Block n) : X F S ∈ LinearMap.range (synth F d) := by
  let R := LinearMap.range (synth F d)
  suffices ∀ m : ℕ, ∀ U : Block n, U.card = m → X F U ∈ R from this _ S rfl
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro U hu'
    by_cases hm : m ≤ d
    · exact ⟨coeff F r d U, low hu hr (S := U) (by rw [hu']; exact hm)⟩
    obtain ⟨P, N, hd, he, hz⟩ := missing hv (show d < U.card by omega)
    have hb : ∀ S : Block n, S.card < m → R.mkQ (X F S) = 0 :=
      fun S hS => (Submodule.Quotient.mk_eq_zero R).mpr (ih _ hS S rfl)
    have h := traceError R.mkQ (fun _ _ => 0) (by intros; exact (sub_zero _).symm)
      m hb hd ((congrArg Finset.card he).trans hu').le
    rw [hz, map_zero, he, zero_add, sub_zero] at h
    have hq := (smul_eq_zero.mp h.symm).resolve_left
      (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    exact (Submodule.Quotient.mk_eq_zero R).mp hq

private theorem onto (hv : F.vcDim ≤ d) (hu : ∀ A ∈ F, A.card = r) (hr : d < r) :
    Function.Surjective (synth F d) := by
  intro v
  have h : (∑ a : ↥F, v a • X F a.val) = v := by
    funext b
    rw [Fintype.sum_apply, sum_eq_single b]
    · simp [X]
    · intro a _ hab
      have hn : ¬ a.val ⊆ b.val := fun hs =>
        hab (Subtype.ext (eq_of_subset_of_card_le hs (by rw [hu _ a.property, hu _ b.property])))
      simp [X, hn]
    · exact fun hn => (hn (mem_univ b)).elim
  change v ∈ LinearMap.range (synth F d)
  rw [← h]
  exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (spans hv hu hr a.val)

private structure Square (F : Family n) (r d : ℕ) where
  pos : 1 ≤ d
  lt : d < r
  uniform : ∀ A ∈ F, A.card = r
  vc : F.vcDim ≤ d
  inv : (↥F → ℚ) ≃ₗ[ℚ] (↥(W F d) → ℚ)
  small : ∀ S : Block n, S.card ≤ d → inv (X F S) = coeff F r d S

/- Forward differences of the reciprocal extension counts. -/
private def diff (r d : ℕ) : ℕ → ℕ → ℚ
  | 0, p => f r d p
  | k + 1, p => diff r d k (p + 1) - diff r d k p

private theorem f_ratio (hr : d < r) {p : ℕ} (hp : p < d) :
    f r d (p + 1) * ((d : ℚ) - p) = f r d p * ((r : ℚ) - p) := by
  let a := r - (p + 1)
  let b := d - (p + 1)
  have ha : r - p = a + 1 := by dsimp [a]; omega
  have hb : d - p = b + 1 := by dsimp [b]; omega
  have h : (a + 1).choose (b + 1) * (b + 1) = a.choose b * (a + 1) := by
    rw [Nat.choose_succ_succ, Nat.add_mul, Nat.choose_succ_right_eq]
    have e : a + 1 = b + 1 + (a - b) := by dsimp [a, b]; omega
    calc
      _ = a.choose b * (b + 1 + (a - b)) := by ring
      _ = _ := by rw [← e]
  have hc : (((a + 1).choose (b + 1) : ℕ) : ℚ) * ↑(b + 1) =
      (a.choose b : ℚ) * ↑(a + 1) := by exact_mod_cast h
  have h₁ : (0 : ℚ) < (a.choose b : ℚ) := by
    exact_mod_cast Nat.choose_pos (show b ≤ a by dsimp [a, b]; omega)
  have h₂ : (0 : ℚ) < ((a + 1).choose (b + 1) : ℚ) := by
    exact_mod_cast Nat.choose_pos (show b + 1 ≤ a + 1 by dsimp [a, b]; omega)
  rw [← Nat.cast_sub hp.le, ← Nat.cast_sub (hp.trans hr).le, f, f, ha, hb]
  change 1 / (a.choose b : ℚ) * ↑(b + 1) = 1 / (((a + 1).choose (b + 1)) : ℚ) * ↑(a + 1)
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, one_mul, one_mul,
    div_eq_div_iff h₁.ne' h₂.ne', mul_comm, mul_comm _ (a.choose b : ℚ)]
  exact hc

private theorem diff_ratio (hr : d < r) (k p : ℕ) (hp : p + k < d) :
    diff r d k (p + 1) * ((d : ℚ) - p - k) = diff r d k p * ((r : ℚ) - p) := by
  induction k generalizing p with
  | zero =>
    rw [Nat.cast_zero, sub_zero]
    exact f_ratio hr (by omega)
  | succ k ih =>
    have h₁ := ih p (by omega)
    have h₂ := ih (p + 1) (by omega)
    rw [Nat.cast_add, Nat.cast_one] at h₂
    rw [diff, diff, Nat.cast_succ]
    linear_combination h₂ - h₁

private theorem diff_pos (hr : d < r) (k p : ℕ) (hp : p + k ≤ d) :
    0 < diff r d k p := by
  induction k with
  | zero => exact f_pos hr p
  | succ k ih =>
    have h := diff_ratio hr k p (by omega)
    have h₁ : (0 : ℚ) < (d : ℚ) - p - k := by
      have h' : (p : ℚ) + k < d := by exact_mod_cast (show p + k < d by omega)
      linarith
    have h₂ : (0 : ℚ) < (r : ℚ) - d + k := by
      have h' : (d : ℚ) < r := by exact_mod_cast hr
      linarith [Nat.cast_nonneg (α := ℚ) k]
    refine pos_of_mul_pos_left ?_ h₁.le
    rw [diff]
    have he : (diff r d k (p + 1) - diff r d k p) * ((d : ℚ) - p - k) =
        diff r d k p * ((r : ℚ) - d + k) := by linear_combination h
    rw [he]
    exact mul_pos (ih (by omega)) h₂

private def model (r d : ℕ) (E P N : Block n) : ℚ :=
  if P ⊆ E then (-1 : ℚ) ^ (N ∩ E).card * diff r d (N ∩ E).card P.card else 0

private theorem model_step (r d : ℕ) (E P N : Block n) (x : Fin n)
    (hx : x ∉ N) (hp : x ∉ P) :
    model r d E P (insert x N) = model r d E P N - model r d E (insert x P) N := by
  by_cases he : x ∈ E
  · have hi : insert x N ∩ E = insert x (N ∩ E) := by
      ext y
      by_cases hy : y = x
      · subst y
        simp [he]
      · simp [hy]
    have hn : x ∉ N ∩ E := fun h => hx (mem_inter.mp h).1
    by_cases hs : P ⊆ E
    · simp only [model, hi, card_insert_of_notMem hn, card_insert_of_notMem hp,
        insert_subset_iff, he, hs, and_self, if_true, pow_succ, diff]
      ring
    · simp [model, hs, insert_subset_iff]
  · have hi : insert x N ∩ E = N ∩ E := by
      ext y
      by_cases hy : y = x
      · subst y
        simp [he]
      · simp [hy]
    simp [model, hi, he, insert_subset_iff]

private theorem inter_size (hs : P ⊆ E) (hd : Disjoint P N) :
    ((P ∪ N) ∩ E).card = P.card + (N ∩ E).card := by
  have h : (P ∪ N) ∩ E = P ∪ (N ∩ E) := by
    ext y
    simp only [mem_inter, mem_union]
    constructor
    · rintro ⟨hy | hy, he⟩
      · exact Or.inl hy
      · exact Or.inr ⟨hy, he⟩
    · rintro (hy | hy)
      · exact ⟨Or.inl hy, hs hy⟩
      · exact ⟨Or.inr hy.1, hy.2⟩
  have hd' : Disjoint P (N ∩ E) :=
    disjoint_left.mpr fun _ hy hz => disjoint_left.mp hd hy (mem_inter.mp hz).1
  rw [h, card_union_of_disjoint hd']

namespace Square

variable (q : Square F r d) (e : ↥(W F d))

private def L : (↥F → ℚ) →ₗ[ℚ] ℚ :=
  (LinearMap.proj e).comp q.inv.toLinearMap

private theorem formula (hd : Disjoint P N) (hc : (P ∪ N).card ≤ d + 1) :
    L q e (Y F P N) = model r d e.val P N +
      (-1 : ℚ) ^ N.card * (L q e (X F (P ∪ N)) - model r d e.val (P ∪ N) ∅) := by
  have hb : ∀ S : Block n, S.card < d + 1 → L q e (X F S) = model r d e.val S ∅ := by
    intro S hs
    change q.inv (X F S) e = _
    rw [q.small S (Nat.le_of_lt_succ hs)]
    simp [coeff, model, diff]
  exact traceError (L q e) (model r d e.val) (model_step r d e.val) _ hb hd hc

private theorem avoidance (hc : D.card = d) :
    L q e (Y F ∅ D) = (-1 : ℚ) ^ (D ∩ e.val).card * diff r d (D ∩ e.val).card 0 := by
  have hle : ((∅ : Block n) ∪ D).card ≤ d + 1 := by
    simpa only [empty_union, hc] using Nat.le_succ d
  rw [formula q e (P := ∅) (N := D) (by simp) hle, empty_union]
  have h : L q e (X F D) = model r d e.val D ∅ := by
    change q.inv (X F D) e = _
    rw [q.small D hc.le]
    simp [coeff, model, diff]
  rw [h, sub_self, mul_zero, add_zero]
  simp [model]

private def signed (T : Block n) : ℚ := -((-1 : ℚ) ^ (d + 1) * L q e (X F T))

private theorem top (hc : T.card = d + 1) (hd : Disjoint P N)
    (he : P ∪ N = T) (hz : Y F P N = 0) :
    signed q e T = (-1 : ℚ) ^ P.card * model r d e.val P N := by
  have h := formula q e hd ((congrArg Finset.card he).trans hc).le
  have hn : ¬ T ⊆ e.val := fun ht => by
    have hle := card_le_card ht
    rw [hc, level] at hle
    omega
  have hm : model r d e.val T ∅ = 0 := if_neg hn
  rw [hz, map_zero, he, hm, sub_zero] at h
  have hcard : d + 1 = P.card + N.card := by
    rw [← hc, ← he, card_union_of_disjoint hd]
  unfold signed
  rw [hcard, pow_add, mul_assoc]
  linear_combination (-1 : ℚ) ^ P.card * h

private theorem sign (hc : T.card = d + 1) (hne : signed q e T ≠ 0) :
    0 < (-1 : ℚ) ^ (T ∩ e.val).card * signed q e T ∧
      ((T ∩ e.val).card = 0 → Y F ∅ T = 0) := by
  obtain ⟨P, N, hd, he, hz⟩ := missing q.vc (show d < T.card by omega)
  have h := top q e hc hd he hz
  have hs : P ⊆ e.val := by
    by_contra ha
    rw [h, model, if_neg ha, mul_zero] at hne
    exact hne rfl
  have hj := inter_size hs hd
  rw [he] at hj
  constructor
  · have hb := card_le_card (show T ∩ e.val ⊆ e.val from inter_subset_right)
    rw [level, hj] at hb
    rw [h, model, if_pos hs, hj, pow_add, ← mul_assoc ((-1 : ℚ) ^ P.card),
      ← mul_assoc]
    have hn (k : ℕ) : (-1 : ℚ) ^ k ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
    exact mul_pos (mul_self_pos.mpr (mul_ne_zero (hn _) (hn _))) (diff_pos q.lt _ _ hb)
  · intro hzero
    have hp : P = ∅ := card_eq_zero.mp (by omega)
    rw [hp, empty_union] at he
    rw [hp, he] at hz
    exact hz

private theorem extensions (hc : D.card = d) (hn : ¬ D ⊆ e.val) :
    ∑ i ∈ Dᶜ, signed q e (insert i D) = 0 := by
  have hsum : (∑ i ∈ Dᶜ, X F (insert i D)) = ((r - d : ℕ) : ℚ) • X F D := by
    funext a
    rw [Finset.sum_apply, Pi.smul_apply]
    by_cases hs : D ⊆ a.val
    · have he : Dᶜ.filter (fun i => i ∈ a.val) = a.val \ D := by
        ext i
        simp [and_comm]
      simp only [X, insert_subset_iff, hs, and_true, if_true, smul_eq_mul, mul_one]
      rw [← sum_filter, sum_const, he, card_sdiff_of_subset hs, hc, q.uniform _ a.property,
        nsmul_eq_mul, mul_one]
    · rw [sum_eq_zero fun i _ => by
          simp only [X, if_neg (fun h => hs (subset_trans (subset_insert i D) h))]]
      simp [X, hs]
  have hz : L q e (X F D) = 0 := by
    change q.inv (X F D) e = 0
    rw [q.small D hc.le]
    exact if_neg hn
  unfold signed
  rw [sum_neg_distrib, ← mul_sum, ← map_sum, hsum, map_smul, hz, smul_zero, mul_zero, neg_zero]

private theorem chooseSubset {m : ℕ} (h : m ≤ B.card) :
    ∃ E : Block n, E ⊆ B ∧ E.card = m := by
  obtain ⟨E, _, he, hc⟩ := exists_subsuperset_card_eq (empty_subset B)
    (by simp : (∅ : Block n).card ≤ m) h
  exact ⟨E, he, hc⟩

include q in
private theorem transversal (hne : F.Nonempty) :
    ∃ (e : ↥(W F d)) (T : Block n), T.card = d + 1 ∧
      Disjoint T e.val ∧ Y F ∅ T = 0 := by
  obtain ⟨A, hA⟩ := hne
  obtain ⟨U, hu, huc⟩ := chooseSubset
    (show d + 1 ≤ A.card by rw [q.uniform _ hA]; exact q.lt)
  have hn : X F U ≠ 0 := fun h => by
    have hh := congrFun h ⟨A, hA⟩
    simp [X, hu] at hh
  have hex : ∃ e : ↥(W F d), L q e (X F U) ≠ 0 := by
    by_contra! h
    apply hn
    apply q.inv.injective
    rw [map_zero]
    exact funext h
  obtain ⟨e, he⟩ := hex
  let C := univ.filter (fun T : Block n => T.card = d + 1 ∧ signed q e T ≠ 0)
  have huC : U ∈ C := mem_filter.mpr
    ⟨mem_univ _, huc, neg_ne_zero.mpr (mul_ne_zero
      (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) he)⟩
  obtain ⟨T, ht, hmin⟩ := exists_min_image C (fun T => (T ∩ e.val).card) ⟨U, huC⟩
  obtain ⟨_, hc, hne'⟩ := mem_filter.mp ht
  have hsign := sign q e hc hne'
  suffices hz : (T ∩ e.val).card = 0 from
    ⟨e, T, hc, disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp hz), hsign.2 hz⟩
  by_contra hz
  obtain ⟨x, hx⟩ := card_pos.mp (Nat.pos_of_ne_zero hz)
  obtain ⟨hxt, hxe⟩ := mem_inter.mp hx
  let D := T.erase x
  have hdc : D.card = d := by
    dsimp [D]
    rw [card_erase_of_mem hxt, hc, Nat.add_sub_cancel]
  have hxd : x ∉ D := notMem_erase _ _
  have hde : ¬ D ⊆ e.val := fun h =>
    hxd ((eq_of_subset_of_card_le h (by rw [hdc, level])).symm ▸ hxe)
  have hbound (i : Fin n) : (insert i D ∩ e.val).card ≤ (T ∩ e.val).card := by
    have hsub : insert i D ∩ e.val ⊆ insert i ((T ∩ e.val).erase x) := by
      intro y hy
      obtain ⟨hy, hye⟩ := mem_inter.mp hy
      rcases mem_insert.mp hy with rfl | hym
      · exact mem_insert_self _ _
      · obtain ⟨hyx, hyt⟩ := mem_erase.mp hym
        exact mem_insert.mpr (Or.inr (mem_erase.mpr ⟨hyx, mem_inter.mpr ⟨hyt, hye⟩⟩))
    have h := (card_le_card hsub).trans (card_insert_le _ _)
    rw [card_erase_of_mem hx] at h
    omega
  let c := (-1 : ℚ) ^ (T ∩ e.val).card
  have hp : 0 < ∑ i ∈ Dᶜ, c * signed q e (insert i D) := by
    apply sum_pos'
    · intro i hi
      by_cases h : signed q e (insert i D) = 0
      · exact (show c * signed q e (insert i D) = 0 by rw [h, mul_zero]).ge
      have hci : (insert i D).card = d + 1 := by
        rw [card_insert_of_notMem (mem_compl.mp hi), hdc]
      have hiC : insert i D ∈ C := mem_filter.mpr ⟨mem_univ _, hci, h⟩
      have heq := le_antisymm (hbound i) (hmin _ hiC)
      have hs := (sign q e hci h).1
      rw [heq] at hs
      exact hs.le
    · refine ⟨x, mem_compl.mpr hxd, ?_⟩
      rw [show insert x D = T from insert_erase hxt]
      exact hsign.1
  rw [← mul_sum, extensions q e hdc hde, mul_zero] at hp
  exact lt_irrefl _ hp

private theorem hit_iff (D : Block n) :
    Y F ∅ D = 0 ↔ ∀ A ∈ F, ¬ Disjoint D A := by
  constructor
  · intro h A ha hd
    have he := congrFun h ⟨A, ha⟩
    simp [Y, hd] at he
  · intro h
    funext a
    simp [Y, h _ a.property]

private theorem disjoint_value (hc : D.card = d) (hd : Disjoint D e.val) :
    L q e (Y F ∅ D) = f r d 0 := by
  rw [avoidance q e hc, disjoint_iff_inter_eq_empty.mp hd]
  simp [diff]

include q in
private theorem exists_avoiding (hc : D.card = d) (hd : Disjoint D e.val) :
    ∃ B ∈ F, Disjoint D B := by
  by_contra h
  have he := disjoint_value q e hc hd
  rw [(hit_iff D).mpr (fun A ha hd => h ⟨A, ha, hd⟩), map_zero] at he
  exact (f_pos q.lt 0).ne he

private theorem insert_count (hd : Disjoint D E) (i : Fin n) :
    (insert i D ∩ E).card = if i ∈ E then 1 else 0 := by
  by_cases hi : i ∈ E
  · have h : insert i D ∩ E = {i} := by
      ext y
      rw [mem_inter, mem_insert, mem_singleton]
      exact ⟨fun h => h.1.resolve_right (fun hy => disjoint_left.mp hd hy h.2),
        by rintro rfl; exact ⟨Or.inl rfl, hi⟩⟩
    rw [h, card_singleton, if_pos hi]
  · rw [disjoint_iff_inter_eq_empty.mp (disjoint_insert_left.mpr ⟨hi, hd⟩), card_empty, if_neg hi]

/- For a member B avoiding D, a missing trace contained in e ⊆ B
   must be empty. Indeed B itself realizes the only possible singleton. -/
private theorem extension_value (hc : D.card = d) (hB : B ∈ F) (hd : Disjoint D B)
    (he : e.val ⊆ B) (i : Fin n) (hi : i ∉ D) :
    signed q e (insert i D) =
      if Y F ∅ (insert i D) = 0 then
        (if i ∈ e.val then -diff r d 1 0 else f r d 0)
      else 0 := by
  have hcard : (insert i D).card = d + 1 := by rw [card_insert_of_notMem hi, hc]
  have hde : Disjoint D e.val := disjoint_left.mpr fun _ hy hz => disjoint_left.mp hd hy (he hz)
  by_cases hz : Y F ∅ (insert i D) = 0
  · rw [if_pos hz, top q e hcard (by simp : Disjoint (∅ : Block n) (insert i D))
      (empty_union _) hz]
    rw [model, if_pos (empty_subset _), insert_count hde, card_empty, pow_zero, one_mul]
    by_cases hie : i ∈ e.val
    · rw [if_pos hie, if_pos hie, pow_one, neg_one_mul]
    · rw [if_neg hie, if_neg hie, pow_zero, one_mul, diff]
  rw [if_neg hz]
  obtain ⟨P, N, hpn, hen, hy⟩ := missing q.vc (show d < (insert i D).card by omega)
  rw [top q e hcard hpn hen hy]
  by_cases hp : P ⊆ e.val
  · have hne : P.Nonempty := by
      by_contra hn
      rw [not_nonempty_iff_eq_empty.mp hn, empty_union] at hen
      rw [not_nonempty_iff_eq_empty.mp hn, hen] at hy
      exact hz hy
    obtain ⟨j, hj⟩ := hne
    have hji : j = i := by
      have hmem : j ∈ P ∪ N := mem_union.mpr (Or.inl hj)
      rw [hen, mem_insert] at hmem
      exact hmem.resolve_right (fun h => disjoint_left.mp hd h (he (hp hj)))
    have hnb : Disjoint N B := by
      refine disjoint_left.mpr fun y hyn hyb => ?_
      have hmem : y ∈ P ∪ N := mem_union.mpr (Or.inr hyn)
      rw [hen, mem_insert] at hmem
      have hyi := hmem.resolve_right (fun h => disjoint_left.mp hd h hyb)
      exact disjoint_left.mp hpn hj ((hyi.trans hji.symm) ▸ hyn)
    have hh := congrFun hy ⟨B, hB⟩
    simp [Y, hp.trans he, hnb] at hh
  · rw [model, if_neg hp, mul_zero]

private theorem no_subset (hd : 1 ≤ d) (hc : D.card = d) (he : Disjoint D E) : ¬ D ⊆ E := by
  obtain ⟨i, hi⟩ := card_pos.mp (show 0 < D.card by omega)
  exact fun h => disjoint_left.mp he hi (h hi)

include q in
private theorem separate (hB : B ∈ F) {b c : Fin n} (hb : b ∈ B) (hc : c ∈ B) (hne : b ≠ c) :
    ∃ U : Block n, U ⊆ B ∧ b ∉ U ∧ c ∉ U ∧ U.card + 1 = d := by
  have hsize : d - 1 ≤ ((B.erase b).erase c).card := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hne.symm, hc⟩), card_erase_of_mem hb, q.uniform _ hB]
    have := q.lt
    omega
  obtain ⟨U, hu, huc⟩ := chooseSubset hsize
  have hp := q.pos
  exact ⟨U, fun _ hy => mem_of_mem_erase (mem_of_mem_erase (hu hy)),
    fun h => notMem_erase _ _ (mem_of_mem_erase (hu h)),
    fun h => notMem_erase _ _ (hu h), by omega⟩

include q in
private theorem unique (hc : D.card = d) (hB : B ∈ F) (hd : Disjoint D B)
    (hx : x ∉ D) (hz : Y F ∅ (insert x D) = 0) :
    ∀ A ∈ F, Disjoint D A → A = B := by
  intro A ha hda
  have force (C : Block n) (hC : C ∈ F) (hDC : Disjoint D C) : x ∈ C := by
    by_contra hn
    exact ((hit_iff _).mp hz) C hC (disjoint_insert_left.mpr ⟨hn, hDC⟩)
  have hxb := force B hB hd
  have hxa := force A ha hda
  suffices hsub : B ⊆ A from
    (eq_of_subset_of_card_le hsub (by rw [q.uniform _ ha, q.uniform _ hB])).symm
  intro y hy
  by_contra hya
  have hxy : x ≠ y := fun h => hya (h ▸ hxa)
  obtain ⟨U, hu, hxu, hyu, huc⟩ := separate q hB hxb hy hxy
  let e := point hB (show insert x U ⊆ B from insert_subset_iff.mpr ⟨hxb, hu⟩)
    (show (insert x U).card = d by rw [card_insert_of_notMem hxu, huc])
  let g := point hB (show insert y U ⊆ B from insert_subset_iff.mpr ⟨hy, hu⟩)
    (show (insert y U).card = d by rw [card_insert_of_notMem hyu, huc])
  have heb : e.val ⊆ B := insert_subset_iff.mpr ⟨hxb, hu⟩
  have hgb : g.val ⊆ B := insert_subset_iff.mpr ⟨hy, hu⟩
  have zero (t : ↥(W F d)) (ht : t.val ⊆ B) :
      ∑ i ∈ Dᶜ, signed q t (insert i D) = 0 :=
    extensions q t hc (no_subset q.pos hc
      (disjoint_left.mpr fun _ hi hj => disjoint_left.mp hd hi (ht hj)))
  have hs : (∑ i ∈ Dᶜ, (signed q e (insert i D) - signed q g (insert i D))) = 0 := by
    rw [sum_sub_distrib, zero e heb, zero g hgb, sub_zero]
  have hny : Y F ∅ (insert y D) ≠ 0 :=
    fun h => ((hit_iff _).mp h) A ha (disjoint_insert_left.mpr ⟨hya, hda⟩)
  rw [sum_eq_single_of_mem x (mem_compl.mpr hx)] at hs
  · rw [extension_value q e hc hB hd heb x hx, extension_value q g hc hB hd hgb x hx,
      if_pos hz, if_pos hz, if_pos (show x ∈ e.val from mem_insert_self _ _),
      if_neg (show x ∉ g.val from fun h => (mem_insert.mp h).elim hxy hxu)] at hs
    linarith [diff_pos q.lt 1 0 q.pos, f_pos q.lt 0]
  · intro i hi hix
    rw [extension_value q e hc hB hd heb i (mem_compl.mp hi),
      extension_value q g hc hB hd hgb i (mem_compl.mp hi)]
    by_cases hiy : i = y
    · subst i
      rw [if_neg hny, if_neg hny, sub_zero]
    · have hm : i ∈ e.val ↔ i ∈ g.val := by
        change i ∈ insert x U ↔ i ∈ insert y U
        simp [hix, hiy]
      simp only [hm, sub_self]

private def Pair (F : Family n) (d : ℕ) (D B : Block n) : Prop :=
  D.card = d ∧ B ∈ F ∧ Disjoint D B ∧ ∀ A ∈ F, Disjoint D A → A = B

include q in
private theorem start (hne : F.Nonempty) : ∃ D B, Pair F d D B := by
  obtain ⟨e, T, hc, hd, hz⟩ := transversal q hne
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < T.card by omega)
  have hdc : (T.erase x).card = d := by rw [card_erase_of_mem hx, hc, Nat.add_sub_cancel]
  obtain ⟨B, hb, hdb⟩ := exists_avoiding q e hdc
    (disjoint_left.mpr fun _ hy => disjoint_left.mp hd (mem_of_mem_erase hy))
  exact ⟨T.erase x, B, hdc, hb, hdb,
    unique q hdc hb hdb (show x ∉ T.erase x by simp) (by rw [insert_erase hx]; exact hz)⟩

/- Exchanging y for b gives a unique avoiding member containing y. -/
include q in
private theorem neighbor (h : Pair F d D B) {y b : Fin n} (hy : y ∈ D) (hb : b ∈ B) :
    ∃ C, Pair F d (insert b (D.erase y)) C ∧ y ∈ C := by
  obtain ⟨hc, hB, hd, hu⟩ := h
  have hbd : b ∉ D := fun hh => disjoint_left.mp hd hh hb
  have hyb : y ≠ b := fun he => hbd (he ▸ hy)
  have hcard : (insert b (D.erase y)).card = d := by
    have hn : b ∉ D.erase y := fun hi => hbd (mem_of_mem_erase hi)
    rw [card_insert_of_notMem hn, card_erase_of_mem hy, hc]
    have := q.pos
    omega
  have hsize : d ≤ (B.erase b).card := by
    rw [card_erase_of_mem hb, q.uniform _ hB]
    have := q.lt
    omega
  obtain ⟨E, he, hec⟩ := chooseSubset hsize
  have heb : E ⊆ B := he.trans (erase_subset _ _)
  have hdis : Disjoint (insert b (D.erase y)) E :=
    disjoint_insert_left.mpr ⟨fun h' => notMem_erase _ _ (he h'),
      disjoint_left.mpr fun _ hi hj => disjoint_left.mp hd (mem_of_mem_erase hi) (heb hj)⟩
  obtain ⟨C, hC, hdc⟩ := exists_avoiding q (point hB heb hec) hcard hdis
  have force (A : Block n) (ha : A ∈ F) (hda : Disjoint (insert b (D.erase y)) A) :
      y ∈ A := by
    obtain ⟨hna, hea⟩ := disjoint_insert_left.mp hda
    by_contra hn
    have hav : Disjoint D A := by
      have hh := disjoint_insert_left.mpr ⟨hn, hea⟩
      rwa [insert_erase hy] at hh
    exact hna ((hu A ha hav).symm ▸ hb)
  have hny : y ∉ insert b (D.erase y) := by simp [hyb]
  have hz : Y F ∅ (insert y (insert b (D.erase y))) = 0 := by
    apply (hit_iff _).mpr
    intro A ha hav
    obtain ⟨hn, hh⟩ := disjoint_insert_left.mp hav
    exact hn (force A ha hh)
  exact ⟨C, ⟨hcard, hC, hdc, unique q hcard hC hdc hny hz⟩, force C hC hdc⟩

private theorem same_avoidance {D' C : Block n} (h : Pair F d D B) (h' : Pair F d D' C)
    (he : B = C) : Y F ∅ D = Y F ∅ D' := by
  subst C
  funext a
  have hi : Disjoint D a.val ↔ Disjoint D' a.val := by
    constructor
    · intro hd
      rw [h.2.2.2 _ a.property hd]
      exact h'.2.2.1
    · intro hd
      rw [h'.2.2.2 _ a.property hd]
      exact h.2.2.1
  simp only [Y, hi]

include q in
private theorem exchange (h : Pair F d D B) {y b : Fin n} (hy : y ∈ D) (hb : b ∈ B) :
    Pair F d (insert b (D.erase y)) (insert y (B.erase b)) := by
  obtain ⟨C, hC, hyc⟩ := neighbor q h hy hb
  have hB := h.2.1
  have hd := h.2.2.1
  have hsub : B.erase b ⊆ C := by
    intro c hc
    obtain ⟨hcb, hcb'⟩ := mem_erase.mp hc
    by_contra hn
    obtain ⟨A, hA, _⟩ := neighbor q h hy hcb'
    have hav : Disjoint (insert c (D.erase y)) C :=
      disjoint_insert_left.mpr ⟨hn, (disjoint_insert_left.mp hC.2.2.1).2⟩
    have heq := same_avoidance hC hA (hA.2.2.2 _ hC.2.1 hav)
    obtain ⟨U, hu, hbu, hcu, huc⟩ := separate q hB hb hcb' hcb.symm
    have heb : insert b U ⊆ B := insert_subset_iff.mpr ⟨hb, hu⟩
    let e := point hB heb (show (insert b U).card = d by rw [card_insert_of_notMem hbu, huc])
    have hde : Disjoint (D.erase y) e.val :=
      disjoint_left.mpr fun _ hi hj => disjoint_left.mp hd (mem_of_mem_erase hi) (heb hj)
    have hbe : b ∈ e.val := mem_insert_self _ _
    have hce : c ∉ e.val := fun hc' => (mem_insert.mp hc').elim hcb hcu
    have hl := congrArg (L q e) heq
    rw [avoidance q e hC.1, avoidance q e hA.1, insert_count hde, insert_count hde,
      if_pos hbe, if_neg hce, pow_one, pow_zero, one_mul] at hl
    linarith [diff_pos q.lt 1 0 q.pos, diff_pos q.lt 0 0 (Nat.zero_le _)]
  have he : insert y (B.erase b) = C := by
    apply eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨hyc, hsub⟩)
    have hyn : y ∉ B.erase b := fun hi => disjoint_left.mp hd hy (mem_of_mem_erase hi)
    rw [card_insert_of_notMem hyn, card_erase_of_mem hb, q.uniform _ hB, q.uniform _ hC.2.1]
    have := q.lt
    omega
  rw [he]
  exact hC

/- Keep the union fixed and decrease the intersection of D with any
   prescribed member A. When it is empty, uniqueness identifies A. -/
include q in
private theorem confined (h : Pair F d D B) {A : Block n} (ha : A ∈ F) : A ⊆ D ∪ B := by
  suffices ∀ k : ℕ, ∀ D B : Block n, Pair F d D B → (D ∩ A).card = k → A ⊆ D ∪ B from
    this _ D B h rfl
  intro k
  induction k with
  | zero =>
    intro D B hp hk
    have hd := disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp hk)
    rw [hp.2.2.2 _ ha hd]
    exact subset_union_right
  | succ k ih =>
    intro D B hp hk
    obtain ⟨y, hy⟩ := card_pos.mp (show 0 < (D ∩ A).card by omega)
    obtain ⟨hyd, hya⟩ := mem_inter.mp hy
    have hn : ¬ B ⊆ A := fun hs => by
      have he := eq_of_subset_of_card_le hs (by rw [q.uniform _ ha, q.uniform _ hp.2.1])
      exact disjoint_left.mp hp.2.2.1 hyd (he.symm ▸ hya)
    obtain ⟨b, hb, hba⟩ : ∃ b ∈ B, b ∉ A := by
      by_contra! ha'
      exact hn (fun _ hi => ha' _ hi)
    have hi : insert b (D.erase y) ∩ A = (D ∩ A).erase y := by
      ext z
      by_cases hz : z = b
      · simp [hz, hba]
      · simp [hz, and_assoc]
    have hk' : (insert b (D.erase y) ∩ A).card = k := by
      rw [hi, card_erase_of_mem hy, hk, Nat.add_sub_cancel]
    apply (ih _ _ (exchange q hp hyd hb) hk').trans
    exact union_subset
      (insert_subset_iff.mpr ⟨mem_union.mpr (Or.inr hb), (erase_subset _ _).trans subset_union_left⟩)
      (insert_subset_iff.mpr ⟨mem_union.mpr (Or.inl hyd), (erase_subset _ _).trans subset_union_right⟩)

include q in
private theorem bound (hne : F.Nonempty) : (F.biUnion id).card ≤ r + d := by
  obtain ⟨D, B, h⟩ := start q hne
  have hs : F.biUnion id ⊆ D ∪ B := by
    intro x hx
    obtain ⟨A, ha, hxa⟩ := mem_biUnion.mp hx
    exact confined q h ha hxa
  have hh := card_le_card hs
  rw [card_union_of_disjoint h.2.2.1, h.1, q.uniform _ h.2.1, Nat.add_comm] at hh
  exact hh

end Square
end UniformShadow

open UniformShadow

theorem OMA.solution : OMA.R_antichain_shadow_bounded_vc_dimension_c2_R2.H1 := by
  intro n d r hd F hne hv hu hr hbig
  have hs := onto hv hu (show d < r from hr)
  have hle := LinearMap.finrank_le_finrank_of_surjective (f := synth F d) hs
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hle
  apply lt_of_le_of_ne hle
  intro he
  have hdim : Module.finrank ℚ (↥(W F d) → ℚ) = Module.finrank ℚ (↥F → ℚ) := by
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
      Fintype.card_coe, Fintype.card_coe]
    exact he.symm
  have hinj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr hs
  let u := LinearEquiv.ofBijective (synth F d) ⟨hinj, hs⟩
  have hsmall : ∀ S : Block n, S.card ≤ d → u.symm (X F S) = coeff F r d S := by
    intro S hc
    apply u.injective
    rw [LinearEquiv.apply_symm_apply]
    exact (low hu hr hc).symm
  let q : Square F r d := ⟨hd, hr, hu, hv, u.symm, hsmall⟩
  exact (not_le.mpr hbig) (Square.bound q hne)
