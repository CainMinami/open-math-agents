import OMAStatements.S_arxiv_1903_03998_c2
import Mathlib

open MvPolynomial OMA.S_arxiv_1903_03998_c2

namespace LLTLine

/-- The sum over strictly increasing maps from a finite chain is an elementary symmetric polynomial. -/
lemma esymm_chain {β : Type} [Fintype β] [LinearOrder β] (m : ℕ) (R : Type) [CommRing R]
    [DecidablePred fun f : β → Fin m => StrictMono f] :
    ∑ f : β → Fin m with StrictMono f, ∏ b, (X (f b) : MvPolynomial (Fin m) R)
      = esymm (Fin m) R (Fintype.card β) := by
  rw [esymm]
  refine Finset.sum_bij (fun f _ => Finset.univ.image f) ?_ ?_ ?_ ?_
  · intro f hf
    have hf := (Finset.mem_filter.1 hf).2
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, by rw [Finset.card_image_of_injective _ hf.injective, Finset.card_univ]⟩
  · intro f hf g hg h
    have hf := (Finset.mem_filter.1 hf).2
    have hg := (Finset.mem_filter.1 hg).2
    have h' := congrArg (fun S : Finset (Fin m) => (S : Set (Fin m))) h
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ] at h'
    exact (StrictMono.range_inj hf hg).1 h'
  · intro S hS
    have hS := (Finset.mem_powersetCard.1 hS).2
    let e : β ≃o Fin (Fintype.card β) := (Fintype.orderIsoFinOfCardEq β rfl).symm
    refine ⟨fun b => S.orderEmbOfFin hS (e b), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (S.orderEmbOfFin hS).strictMono.comp e.strictMono
    · ext x
      have h1 : x ∈ S ↔ x ∈ Set.range (S.orderEmbOfFin hS) := by
        rw [Finset.range_orderEmbOfFin]; rfl
      rw [h1]
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Set.mem_range]
      exact ⟨fun ⟨b, hb⟩ => ⟨e b, hb⟩, fun ⟨i, hi⟩ => ⟨e.symm i, by simpa using hi⟩⟩
  · intro f hf
    have hf := (Finset.mem_filter.1 hf).2
    rw [Finset.prod_image fun x _ y _ h => hf.injective h]

/-- Colorings increasing on each fibre of `h`. -/
lemma fibre_sum {n m : ℕ} (R : Type) [CommRing R] (h : Fin n → Fin n)
    [DecidablePred fun κ : Fin n → Fin m => ∀ u v, h u = h v → u < v → κ u < κ v] :
    ∑ κ : Fin n → Fin m with ∀ u v, h u = h v → u < v → κ u < κ v, ∏ i, (X (κ i) : MvPolynomial (Fin m) R)
      = ∏ v, esymm (Fin m) R (Finset.univ.filter fun u => h u = v).card := by
  classical
  have h1 : ∀ v, esymm (Fin m) R (Finset.univ.filter fun u => h u = v).card
      = ∑ f ∈ (Finset.univ.filter fun f : {u // h u = v} → Fin m => StrictMono f),
        ∏ b, (X (f b) : MvPolynomial (Fin m) R) := by
    intro v
    have h2 := esymm_chain (β := {u // h u = v}) m R
    rw [Fintype.card_subtype] at h2
    rw [← h2]
    exact Finset.sum_congr (by ext; simp) fun _ _ => rfl
  simp_rw [h1]
  rw [Finset.prod_univ_sum]
  refine Finset.sum_bij' (fun κ _ v u => κ u.1) (fun p _ u => p (h u) ⟨u, rfl⟩) ?_ ?_ ?_ ?_ ?_
  · intro κ hκ
    have hκ := (Finset.mem_filter.1 hκ).2
    rw [Fintype.mem_piFinset]
    intro v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro x y hxy
    exact hκ _ _ (x.2.trans y.2.symm) hxy
  · intro p hp
    rw [Fintype.mem_piFinset] at hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    intro u v huv hlt
    have key : ∀ w (hw : h v = w), p w ⟨v, hw⟩ = p (h v) ⟨v, rfl⟩ := by
      rintro _ rfl; rfl
    rw [← key (h u) huv.symm]
    exact hp (h u) hlt
  · intro κ _
    rfl
  · intro p _
    funext v ⟨u, hu⟩
    subst hu
    rfl
  · intro κ _
    rw [← Finset.prod_fiberwise (s := Finset.univ) (g := h)]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [← Finset.prod_subtype (Finset.univ.filter fun u => h u = v) (by simp) fun u => (X (κ u) : MvPolynomial (Fin m) R)]

section reach
variable {n : ℕ} {T : Finset (Fin n × Fin n)}

lemma le_hrv {u v : Fin n} (h : Relation.ReflTransGen (fun x y => (x, y) ∈ T) u v) : v ≤ hrv T u := by
  classical
  exact Finset.le_max' _ _ (by simpa using h)

lemma reach_hrv (u : Fin n) : Relation.ReflTransGen (fun x y => (x, y) ∈ T) u (hrv T u) := by
  classical
  unfold hrv
  exact (Finset.mem_filter.1 (Finset.max'_mem _ _)).2

lemma hrv_step (hT : ∀ e ∈ T, e.2.val = e.1.val + 1) {u v : Fin n} (h : (u, v) ∈ T) :
    hrv T u = hrv T v := by
  have huv := hT _ h
  apply le_antisymm
  · rcases Relation.ReflTransGen.cases_head (reach_hrv (T := T) u) with h1 | ⟨x, h1, h2⟩
    · rw [← h1]
      refine le_trans ?_ (le_hrv (T := T) (Relation.ReflTransGen.refl (a := v)))
      rw [Fin.le_def]
      simp only at huv
      omega
    · obtain rfl : x = v := Fin.ext (by rw [hT _ h1, huv])
      exact le_hrv h2
  · exact le_hrv (.head h (reach_hrv v))

lemma lt_of_reach {m : ℕ} (hT : ∀ e ∈ T, e.2.val = e.1.val + 1) {κ : Fin n → Fin m}
    (hκ : ∀ e ∈ T, κ e.1 < κ e.2) {u w : Fin n}
    (h : Relation.ReflTransGen (fun x y => (x, y) ∈ T) u w) : ∀ v, u < v → v ≤ w → κ u < κ v := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact fun v h1 h2 => absurd (h1.trans_le h2) (lt_irrefl _)
  | @head a x h1 _ ih =>
    intro v h2 h3
    have h4 := hT _ h1
    have h5 := hκ _ h1
    simp only at h4 h5
    have h6 : x ≤ v := by
      rw [Fin.lt_def] at h2
      rw [Fin.le_def]
      omega
    rcases h6.eq_or_lt with rfl | h6
    · exact h5
    · exact h5.trans (ih v h6 h3)

lemma strict_iff {m : ℕ} (hT : ∀ e ∈ T, e.2.val = e.1.val + 1) (κ : Fin n → Fin m) :
    (∀ e ∈ T, κ e.1 < κ e.2) ↔ ∀ u v, hrv T u = hrv T v → u < v → κ u < κ v := by
  refine ⟨fun h u v huv hlt => ?_, fun h e he => ?_⟩
  · refine lt_of_reach hT h (reach_hrv u) v hlt ?_
    rw [huv]
    exact le_hrv .refl
  · refine h _ _ (hrv_step hT he) ?_
    rw [Fin.lt_def, hT e he]
    omega

end reach

end LLTLine

open LLTLine in
theorem OMA.solution : type_of% @OMA.S_arxiv_1903_03998_c2.main := by
  classical
  intro n m R _ a s q _ ha hs
  have hE : ∀ e ∈ edges a, e.2.val = e.1.val + 1 := by
    intro e he
    have h := (Finset.mem_filter.1 he).2
    have h1 := ha e.2
    have h2 := h.1
    rw [Fin.lt_def] at h2
    omega
  have hexp : ∀ κ : Fin n → Fin m,
      (C ((q + 1) ^ ((edges a).filter fun e => κ e.1 < κ e.2).card) : MvPolynomial (Fin m) R)
        = ∑ A ∈ (edges a).powerset, if ∀ e ∈ A, κ e.1 < κ e.2 then C (q ^ A.card) else 0 := by
    intro κ
    rw [← Finset.sum_pow_mul_eq_add_pow, map_sum, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun A _ => by simp
    ext A
    simp only [Finset.mem_powerset, Finset.mem_filter, Finset.subset_iff]
    exact ⟨fun h => ⟨fun e he => (h he).1, fun e he => (h he).2⟩, fun h e he => ⟨h.1 he, h.2 e he⟩⟩
  unfold llt orientationSum
  simp_rw [hexp, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun A hA => ?_
  have hT : ∀ e ∈ A ∪ s, e.2.val = e.1.val + 1 := by
    intro e he
    rcases Finset.mem_union.1 he with h | h
    · exact hE e (Finset.mem_powerset.1 hA h)
    · exact (hs e h).1
  rw [← fibre_sum R (hrv (A ∪ s)), Finset.mul_sum]
  simp_rw [ite_mul, zero_mul]
  rw [← Finset.sum_filter, Finset.filter_filter]
  refine Finset.sum_congr (Finset.filter_congr fun κ _ => ?_) fun _ _ => rfl
  rw [← strict_iff hT]
  simp only [Finset.mem_union]
  exact ⟨fun h e he => he.elim (h.2 e) (h.1 e), fun h => ⟨fun e he => h e (.inr he), fun e he => h e (.inl he)⟩⟩
