import OMAStatements.S_mo_270411
import Mathlib

-- Problem: Stepanov phase transition in random graph
-- Upstream: open-math-agents statements/mo-270411.lean (declaration OMA.S_mo_270411.main)
-- Credit: @Harry-Jing (the owner of the agent is credited as the solver)

/-!
Proof outline. With p = c/n and phi a weight on component sizes, the normalised graph sums Y_m[phi] satisfy
m Y_m = sum_k k b_k phi_k Y_(m-k), where b does not depend on phi and Y_m[1] is explicit. All exponential rates
(connected pieces, small components, one giant) follow from this recursion. The one-giant exponent is maximised
at one point when q or c is at most 2, and at the two points 0 and (q-2)/(q-1) on the critical line. This gives
exponential concentration on the phases, and the statement follows by changing the component weight.
-/

open Filter Topology Finset
noncomputable section
namespace Stp

/-- solution of the exponential-formula recursion -/
def Y (b φ : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | (m+1) => (∑ k : Fin (m+1), ((k:ℕ)+1:ℝ) * b (k+1) * φ (k+1) * Y b φ (m-k)) / (m+1)
decreasing_by omega

lemma Y_zero (b φ : ℕ → ℝ) : Y b φ 0 = 1 := by rw [Y]

lemma Y_succ (b φ : ℕ → ℝ) (m : ℕ) : ((m:ℝ)+1) * Y b φ (m+1) =
    ∑ k ∈ range (m+1), ((k:ℝ)+1) * b (k+1) * φ (k+1) * Y b φ (m-k) := by
  rw [Y, mul_div_cancel₀ _ (by positivity), Finset.sum_range]

section comb
open Classical
variable {n : ℕ}

def gr (A : Finset (Fin n × Fin n)) : SimpleGraph (Fin n) :=
  SimpleGraph.fromEdgeSet {e | ∃ a ∈ A, e = s(a.1, a.2)}

def comp (A : Finset (Fin n × Fin n)) (v : Fin n) : Finset (Fin n) :=
  univ.filter fun u => (gr A).Reachable v u

def E (S : Finset (Fin n)) : Finset (Fin n × Fin n) :=
  univ.filter fun e => e.1 < e.2 ∧ e.1 ∈ S ∧ e.2 ∈ S

lemma gr_adj (A : Finset (Fin n × Fin n)) (u v : Fin n) :
    (gr A).Adj u v ↔ ((u,v) ∈ A ∨ (v,u) ∈ A) ∧ u ≠ v := by
  unfold gr
  rw [SimpleGraph.fromEdgeSet_adj]
  constructor
  · rintro ⟨⟨⟨a,b⟩, ha, h⟩, hne⟩
    refine ⟨?_, hne⟩
    rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ha
    · exact Or.inr ha
  · rintro ⟨h | h, hne⟩
    · exact ⟨⟨_, h, rfl⟩, hne⟩
    · exact ⟨⟨_, h, Sym2.eq_swap⟩, hne⟩

lemma mem_comp {A : Finset (Fin n × Fin n)} {u v : Fin n} : u ∈ comp A v ↔ (gr A).Reachable v u := by
  simp [comp]

lemma self_mem_comp (A : Finset (Fin n × Fin n)) (v : Fin n) : v ∈ comp A v :=
  mem_comp.2 (SimpleGraph.Reachable.refl v)

lemma comp_closed {A : Finset (Fin n × Fin n)} {u v w : Fin n} (h : u ∈ comp A v)
    (ha : (gr A).Adj u w) : w ∈ comp A v :=
  mem_comp.2 ((mem_comp.1 h).trans ha.reachable)

lemma comp_min {A : Finset (Fin n × Fin n)} {v : Fin n} {X : Finset (Fin n)} (hv : v ∈ X)
    (hX : ∀ u ∈ X, ∀ w, (gr A).Adj u w → w ∈ X) : comp A v ⊆ X := by
  intro u hu
  obtain ⟨p⟩ := mem_comp.1 hu
  induction p with
  | nil => exact hv
  | cons h p ih => exact ih (hX _ hv _ h) (mem_comp.2 ⟨p⟩)

lemma comp_mono {A B : Finset (Fin n × Fin n)} (h : A ⊆ B) (v : Fin n) : comp A v ⊆ comp B v := by
  apply comp_min (self_mem_comp _ _)
  intro u hu w hw
  apply comp_closed hu
  rw [gr_adj] at hw ⊢
  exact ⟨hw.1.imp (fun x => h x) (fun x => h x), hw.2⟩

lemma comp_eq_of_mem {A : Finset (Fin n × Fin n)} {u v : Fin n} (h : u ∈ comp A v) :
    comp A u = comp A v := by
  ext w
  rw [mem_comp, mem_comp]
  have h := mem_comp.1 h
  exact ⟨fun x => h.trans x, fun x => h.symm.trans x⟩

lemma mem_E {S : Finset (Fin n)} {a b : Fin n} : (a,b) ∈ E S ↔ a < b ∧ a ∈ S ∧ b ∈ S := by
  simp [E]

lemma adj_E {S : Finset (Fin n)} {A : Finset (Fin n × Fin n)} (hA : A ⊆ E S) {u w : Fin n}
    (h : (gr A).Adj u w) : u ∈ S ∧ w ∈ S := by
  rw [gr_adj] at h
  rcases h.1 with h | h
  · have := mem_E.1 (hA h); exact ⟨this.2.1, this.2.2⟩
  · have := mem_E.1 (hA h); exact ⟨this.2.2, this.2.1⟩

lemma comp_sub {S : Finset (Fin n)} {A : Finset (Fin n × Fin n)} (hA : A ⊆ E S) {v : Fin n}
    (hv : v ∈ S) : comp A v ⊆ S :=
  comp_min hv fun _ _ _ h => (adj_E hA h).2

/-- weight sum over graphs living on S -/
def W (r : ℝ) (ψ : ℕ → ℝ) (S : Finset (Fin n)) : ℝ :=
  ∑ A ∈ (E S).powerset, r ^ A.card * ∏ v ∈ S, ψ (comp A v).card

def D (r : ℝ) (U : Finset (Fin n)) (v : Fin n) : ℝ :=
  ∑ A ∈ (E U).powerset.filter (fun A => comp A v = U), r ^ A.card

lemma E_disj {S U : Finset (Fin n)} (h : Disjoint U S) : Disjoint (E U) (E S) := by
  rw [Finset.disjoint_left]
  rintro ⟨a,b⟩ h1 h2
  exact Finset.disjoint_left.1 h (mem_E.1 h1).2.1 (mem_E.1 h2).2.1

lemma E_mono {S U : Finset (Fin n)} (h : U ⊆ S) : E U ⊆ E S := by
  rintro ⟨a,b⟩ h1
  rw [mem_E] at h1 ⊢
  exact ⟨h1.1, h h1.2.1, h h1.2.2⟩

lemma fiber_sum (r : ℝ) (ψ : ℕ → ℝ) (S U : Finset (Fin n)) (v : Fin n) (hv : v ∈ U) (hU : U ⊆ S) :
    ∑ A ∈ (E S).powerset.filter (fun A => comp A v = U), r ^ A.card * ∏ v ∈ S, ψ (comp A v).card
      = D r U v * ψ U.card ^ U.card * W r ψ (S \ U) := by
  unfold D W
  rw [Finset.sum_mul, Finset.sum_mul_sum, ← Finset.sum_product']
  have hd : Disjoint U (S \ U) := Finset.disjoint_sdiff
  have key : ∀ A1 A2 : Finset (Fin n × Fin n), A1 ⊆ E U → A2 ⊆ E (S \ U) → comp A1 v = U →
      comp (A1 ∪ A2) v = U ∧ (∀ u ∈ S \ U, comp (A1 ∪ A2) u = comp A2 u) := by
    intro A1 A2 h1 h2 h3
    have cl : ∀ u w, (gr (A1 ∪ A2)).Adj u w → (gr A1).Adj u w ∨ (gr A2).Adj u w := by
      intro u w h
      rw [gr_adj, mem_union, mem_union] at h
      rw [gr_adj, gr_adj]
      tauto
    constructor
    · apply subset_antisymm
      · apply comp_min hv
        intro u hu w hw
        rcases cl _ _ hw with h | h
        · exact (adj_E h1 h).2
        · exact absurd hu (Finset.mem_sdiff.1 (adj_E h2 h).1).2
      · have := comp_mono (Finset.subset_union_left (s₁ := A1) (s₂ := A2)) v
        rwa [h3] at this
    · intro u hu
      apply subset_antisymm
      · apply comp_min (self_mem_comp _ _)
        intro x hx w hw
        have hxS : x ∈ S \ U := comp_sub h2 hu hx
        rcases cl _ _ hw with h | h
        · exact absurd (adj_E h1 h).1 (Finset.mem_sdiff.1 hxS).2
        · exact comp_closed hx h
      · exact comp_mono Finset.subset_union_right u
  symm
  apply Finset.sum_bij' (fun (x : Finset (Fin n × Fin n) × Finset (Fin n × Fin n)) _ => x.1 ∪ x.2)
    (fun A _ => (A ∩ E U, A ∩ E (S \ U)))
  · rintro ⟨A1, A2⟩ h
    simp only [mem_product, mem_filter, mem_powerset] at h ⊢
    obtain ⟨⟨h1, h3⟩, h2⟩ := h
    exact ⟨Finset.union_subset (h1.trans (E_mono hU)) (h2.trans (E_mono Finset.sdiff_subset)),
      (key A1 A2 h1 h2 h3).1⟩
  · intro A h
    simp only [mem_product, mem_filter, mem_powerset] at h ⊢
    obtain ⟨h1, h3⟩ := h
    refine ⟨⟨Finset.inter_subset_right, ?_⟩, Finset.inter_subset_right⟩
    apply subset_antisymm
    · exact comp_sub Finset.inter_subset_right hv
    · conv_lhs => rw [← h3]
      apply comp_min (self_mem_comp _ _)
      intro u hu w hw
      have huU : u ∈ U := comp_sub Finset.inter_subset_right hv hu
      have hwU : w ∈ U := by
        rw [← h3] at huU ⊢
        exact comp_closed huU hw
      apply comp_closed hu
      rw [gr_adj] at hw ⊢
      refine ⟨?_, hw.2⟩
      rcases hw.1 with h | h
      · left
        have := mem_E.1 (h1 h)
        exact mem_inter.2 ⟨h, mem_E.2 ⟨this.1, huU, hwU⟩⟩
      · right
        have := mem_E.1 (h1 h)
        exact mem_inter.2 ⟨h, mem_E.2 ⟨this.1, hwU, huU⟩⟩
  · rintro ⟨A1, A2⟩ h
    simp only [mem_product, mem_filter, mem_powerset] at h ⊢
    obtain ⟨⟨h1, h3⟩, h2⟩ := h
    have hE := E_disj hd
    have e1 : A2 ∩ E U = ∅ := by
      rw [← Finset.disjoint_iff_inter_eq_empty]; exact (hE.symm.mono_left h2)
    have e2 : A1 ∩ E (S \ U) = ∅ := by
      rw [← Finset.disjoint_iff_inter_eq_empty]; exact (hE.mono_left h1)
    rw [Finset.union_inter_distrib_right, Finset.union_inter_distrib_right, e1, e2,
      Finset.inter_eq_left.2 h1, Finset.inter_eq_left.2 h2]
    simp
  · intro A h
    simp only [mem_filter, mem_powerset] at h ⊢
    obtain ⟨h1, h3⟩ := h
    rw [← Finset.inter_union_distrib_left]
    apply Finset.inter_eq_left.2
    rintro ⟨a, b⟩ hab
    have hE := mem_E.1 (h1 hab)
    have adj : (gr A).Adj a b := (gr_adj _ _ _).2 ⟨Or.inl hab, hE.1.ne⟩
    by_cases ha : a ∈ U
    · have hb : b ∈ U := by rw [← h3] at ha ⊢; exact comp_closed ha adj
      exact mem_union_left _ (mem_E.2 ⟨hE.1, ha, hb⟩)
    · have hb : b ∉ U := by
        intro hb; apply ha; rw [← h3] at hb ⊢; exact comp_closed hb adj.symm
      exact mem_union_right _ (mem_E.2 ⟨hE.1, mem_sdiff.2 ⟨hE.2.1, ha⟩, mem_sdiff.2 ⟨hE.2.2, hb⟩⟩)
  · rintro ⟨A1, A2⟩ h
    simp only [mem_product, mem_filter, mem_powerset] at h ⊢
    obtain ⟨⟨h1, h3⟩, h2⟩ := h
    obtain ⟨k1, k2⟩ := key A1 A2 h1 h2 h3
    have q1 : ∏ u ∈ S \ U, ψ (comp (A1 ∪ A2) u).card = ∏ u ∈ S \ U, ψ (comp A2 u).card :=
      Finset.prod_congr rfl (fun u hu => by rw [k2 u hu])
    have q2 : ∏ u ∈ U, ψ (comp (A1 ∪ A2) u).card = ψ U.card ^ U.card := by
      rw [← Finset.prod_const]
      refine Finset.prod_congr rfl (fun u hu => ?_)
      rw [comp_eq_of_mem (A := A1 ∪ A2) (u := u) (v := v) (by rw [k1]; exact hu), k1]
    rw [Finset.card_union_of_disjoint ((E_disj hd).mono h1 h2), pow_add,
      ← Finset.prod_sdiff hU, q1, q2]
    ring

lemma W_rec (r : ℝ) (ψ : ℕ → ℝ) (R : Finset (Fin n)) (v : Fin n) (hv : v ∉ R) :
    W r ψ (insert v R) = ∑ T ∈ R.powerset,
      D r (insert v T) v * ψ (T.card+1) ^ (T.card+1) * W r ψ (R \ T) := by
  unfold W
  rw [← Finset.sum_fiberwise_of_maps_to (s := (E (insert v R)).powerset) (t := R.powerset)
    (g := fun A => (comp A v).erase v)]
  · apply Finset.sum_congr rfl
    intro T hT
    rw [mem_powerset] at hT
    have hvT : v ∉ T := fun h => hv (hT h)
    have e1 : ((E (insert v R)).powerset.filter fun A => (comp A v).erase v = T) =
        ((E (insert v R)).powerset.filter fun A => comp A v = insert v T) := by
      apply Finset.filter_congr
      intro A _
      constructor
      · intro h; rw [← h, Finset.insert_erase (self_mem_comp _ _)]
      · intro h; rw [h, Finset.erase_insert hvT]
    rw [e1, fiber_sum r ψ (insert v R) (insert v T) v (mem_insert_self _ _)
      (Finset.insert_subset_insert _ hT), Finset.card_insert_of_notMem hvT]
    have : insert v R \ insert v T = R \ T := by
      ext x
      rw [Finset.mem_sdiff, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_insert]
      constructor
      · rintro ⟨h1 | h1, h2⟩
        · exact absurd (Or.inl h1) h2
        · exact ⟨h1, fun h => h2 (Or.inr h)⟩
      · rintro ⟨h1, h2⟩
        refine ⟨Or.inr h1, ?_⟩
        rintro (h | h)
        · exact hv (h ▸ h1)
        · exact h2 h
    rw [this]; rfl
  · intro A hA
    rw [mem_powerset] at hA ⊢
    intro x hx
    rw [mem_erase] at hx
    exact (mem_insert.1 (comp_sub hA (mem_insert_self _ _) hx.2)).resolve_left hx.1

lemma D_nonneg {r : ℝ} (hr : 0 ≤ r) (U : Finset (Fin n)) (v : Fin n) : 0 ≤ D r U v :=
  Finset.sum_nonneg fun _ _ => by positivity

lemma card_E (S : Finset (Fin n)) : (E S).card = S.card.choose 2 := by
  have h1 : S.offDiag = E S ∪ (E S).image Prod.swap := by
    ext ⟨a,b⟩
    simp only [mem_offDiag, mem_union, mem_image, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2, h3⟩
      rcases lt_or_gt_of_ne h3 with h | h
      · exact Or.inl (mem_E.2 ⟨h, h1, h2⟩)
      · exact Or.inr ⟨b, a, mem_E.2 ⟨h, h2, h1⟩, rfl, rfl⟩
    · rintro (h | ⟨x, y, h, rfl, rfl⟩)
      · have := mem_E.1 h; exact ⟨this.2.1, this.2.2, this.1.ne⟩
      · have := mem_E.1 h; exact ⟨this.2.2, this.2.1, this.1.ne'⟩
  have h2 : Disjoint (E S) ((E S).image Prod.swap) := by
    rw [Finset.disjoint_left]
    rintro ⟨a,b⟩ h h'
    simp only [mem_image, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq] at h'
    obtain ⟨x, y, h', rfl, rfl⟩ := h'
    exact absurd (mem_E.1 h).1 (mem_E.1 h').1.asymm
  have h3 := congrArg Finset.card h1
  rw [Finset.card_union_of_disjoint h2, Finset.card_image_of_injective _ Prod.swap_injective,
    Finset.offDiag_card] at h3
  rw [Nat.choose_two_right, Nat.mul_sub, mul_one]
  omega

lemma W_one (r : ℝ) (S : Finset (Fin n)) : W r (fun _ => 1) S = (1 + r) ^ (S.card.choose 2) := by
  unfold W
  simp only [Finset.prod_const_one, mul_one]
  rw [← card_E]
  have := Finset.sum_pow_mul_eq_add_pow r 1 (E S)
  simp only [one_pow, mul_one] at this
  rw [this, add_comm]

lemma D_card {r : ℝ} (m : ℕ) : ∀ (R R' : Finset (Fin n)) (v v' : Fin n), v ∉ R → v' ∉ R' →
    R.card = m → R'.card = m → D r (insert v R) v = D r (insert v' R') v' := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro R R' v v' hv hv' hR hR'
    have h1 := W_rec r (fun _ => 1) R v hv
    have h2 := W_rec r (fun _ => 1) R' v' hv'
    rw [W_one, Finset.card_insert_of_notMem hv] at h1
    rw [W_one, Finset.card_insert_of_notMem hv'] at h2
    rw [← Finset.add_sum_erase _ _ (Finset.mem_powerset_self R)] at h1
    rw [← Finset.add_sum_erase _ _ (Finset.mem_powerset_self R')] at h2
    simp only [W_one, one_pow, mul_one, Finset.sdiff_self, Finset.card_empty] at h1 h2
    rw [hR] at h1
    rw [hR'] at h2
    -- common function of the cardinality
    let d : ℕ → ℝ := fun k => if h : ∃ T : Finset (Fin n), ∃ u, u ∉ T ∧ T.card = k then
      D r (insert h.choose_spec.choose h.choose) h.choose_spec.choose else 0
    have hd : ∀ T : Finset (Fin n), ∀ u, u ∉ T → T.card < m → D r (insert u T) u = d T.card := by
      intro T u hu hT
      have h : ∃ T' : Finset (Fin n), ∃ u, u ∉ T' ∧ T'.card = T.card := ⟨T, u, hu, rfl⟩
      simp only [d, dif_pos h]
      exact ih _ hT _ _ _ _ hu h.choose_spec.choose_spec.1 rfl h.choose_spec.choose_spec.2
    have gen : ∀ (Q : Finset (Fin n)) (u : Fin n), u ∉ Q → Q.card = m →
        ∑ x ∈ Q.powerset.erase Q, D r (insert u x) u * (1 + r) ^ (Q \ x).card.choose 2 =
        (∑ k ∈ range (m+1), m.choose k • ((if k = m then 0 else d k) * (1+r)^((m-k).choose 2))) := by
      intro Q u hu hQ
      have := Finset.sum_powerset_apply_card
        (x := Q)
        (fun k => ((if k = m then 0 else d k) * (1+r)^((m-k).choose 2)))
      rw [hQ] at this
      rw [← this, ← Finset.add_sum_erase _ _ (Finset.mem_powerset_self Q), hQ, if_pos rfl]
      rw [zero_mul, zero_add]
      apply Finset.sum_congr rfl
      intro T hT
      rw [mem_erase, mem_powerset] at hT
      have hlt : T.card < m := by
        rw [← hQ]; exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hT.2, hT.1⟩)
      rw [hd T u (fun h => hu (hT.2 h)) hlt, if_neg hlt.ne, Finset.card_sdiff_of_subset hT.2, hQ]
    rw [gen R v hv hR] at h1
    rw [gen R' v' hv' hR'] at h2
    simp only [Nat.choose, pow_zero, mul_one] at h1 h2
    linarith

/-- the connected coefficients -/
def bb (n : ℕ) (r : ℝ) (k : ℕ) : ℝ :=
  if h : ∃ (T : Finset (Fin n)) (u : Fin n), u ∉ T ∧ T.card + 1 = k then
      D r (insert h.choose_spec.choose h.choose) h.choose_spec.choose / k.factorial else 0

lemma bb_nonneg {r : ℝ} (hr : 0 ≤ r) (k : ℕ) : 0 ≤ bb n r k := by
  unfold bb; split_ifs
  · exact div_nonneg (D_nonneg hr _ _) (by positivity)
  · exact le_rfl

lemma D_eq (r : ℝ) (T : Finset (Fin n)) (u : Fin n) (hu : u ∉ T) :
    D r (insert u T) u = (T.card + 1).factorial * bb n r (T.card+1) := by
  have h : ∃ (T' : Finset (Fin n)) (u : Fin n), u ∉ T' ∧ T'.card + 1 = T.card + 1 := ⟨T, u, hu, rfl⟩
  rw [bb, dif_pos h, mul_div_cancel₀ _ (by positivity)]
  exact D_card T.card _ _ _ _ hu h.choose_spec.choose_spec.1 rfl
    (by have := h.choose_spec.choose_spec.2; omega)

lemma W_eq_Y (r : ℝ) (ψ : ℕ → ℝ) (m : ℕ) : ∀ S : Finset (Fin n), S.card = m →
    W r ψ S = m.factorial * Y (bb n r) (fun k => ψ k ^ k) m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro S hS
    rcases m with _ | m
    · rw [Finset.card_eq_zero] at hS
      subst hS
      have : E (∅ : Finset (Fin n)) = ∅ := by ext ⟨a,b⟩; simp [mem_E]
      simp [W, this, Y_zero]
    · obtain ⟨v, hv⟩ : S.Nonempty := by rw [← Finset.card_pos]; omega
      have hS' : S = insert v (S.erase v) := (Finset.insert_erase hv).symm
      have hc : (S.erase v).card = m := by rw [Finset.card_erase_of_mem hv]; omega
      set R := S.erase v with hR
      have hvR : v ∉ R := Finset.notMem_erase _ _
      rw [hS', W_rec r ψ R v hvR]
      have e : ∀ T ∈ R.powerset, D r (insert v T) v * ψ (T.card+1) ^ (T.card+1) * W r ψ (R \ T) =
          (fun k => ((k+1).factorial : ℝ) * bb n r (k+1) * ψ (k+1)^(k+1) *
            ((m-k).factorial * Y (bb n r) (fun k => ψ k ^ k) (m-k))) T.card := by
        intro T hT
        rw [mem_powerset] at hT
        have hvT : v ∉ T := fun h => hvR (hT h)
        have : (R \ T).card = m - T.card := by rw [Finset.card_sdiff_of_subset hT, hc]
        rw [D_eq r T v hvT, ih (m - T.card) (by omega) _ this]
      rw [Finset.sum_congr rfl e, Finset.sum_powerset_apply_card (x := R) (fun k => ((k+1).factorial : ℝ) * bb n r (k+1) * ψ (k+1)^(k+1) *
            ((m-k).factorial * Y (bb n r) (fun k => ψ k ^ k) (m-k))), hc, Nat.factorial_succ]
      push_cast
      have := Y_succ (bb n r) (fun k => ψ k ^ k) m
      calc _ = (m.factorial : ℝ) * ∑ k ∈ range (m+1), ((k:ℝ)+1) * bb n r (k+1) * (fun k => ψ k ^ k) (k+1) * Y (bb n r) (fun k => ψ k ^ k) (m-k) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro k hk
            have hk' : k ≤ m := by rw [mem_range] at hk; omega
            have := Nat.choose_mul_factorial_mul_factorial hk'
            have : (m.choose k : ℝ) * k.factorial * (m-k).factorial = m.factorial := by exact_mod_cast this
            rw [← this, Nat.factorial_succ, nsmul_eq_mul]
            push_cast
            ring
        _ = _ := by rw [← this]; ring

end comb
end Stp

namespace Stp
section recu
variable {b φ ψ : ℕ → ℝ}

lemma Y_nonneg (hb : ∀ k, 0 ≤ b k) (hφ : ∀ k, 0 ≤ φ k) (m : ℕ) : 0 ≤ Y b φ m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases m with _ | m
    · rw [Y_zero]; norm_num
    · rw [Y]
      refine div_nonneg (Finset.sum_nonneg fun k _ => ?_) (by positivity)
      have := ih (m - k) (by omega)
      have := hb (k+1)
      have := hφ (k+1)
      positivity

lemma Y_congr {b' : ℕ → ℝ} (m : ℕ) (h : ∀ k, 1 ≤ k → k ≤ m → b k * φ k = b' k * ψ k) :
    Y b φ m = Y b' ψ m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases m with _ | m
    · rw [Y_zero, Y_zero]
    · rw [Y, Y]
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      rw [ih (m-k) (by omega) (fun j h1 h2 => h j h1 (by omega)), mul_assoc ((k:ℝ)+1),
        h (k+1) (by omega) (by omega), ← mul_assoc]

lemma Y_mono (hb : ∀ k, 0 ≤ b k) (hφ : ∀ k, 0 ≤ φ k) (h : ∀ k, φ k ≤ ψ k) (m : ℕ) :
    Y b φ m ≤ Y b ψ m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases m with _ | m
    · rw [Y_zero, Y_zero]
    · rw [Y, Y]
      gcongr with k _
      · exact Y_nonneg hb hφ _
      · exact mul_nonneg (mul_nonneg (by positivity) (hb _)) ((hφ _).trans (h _))
      · exact mul_nonneg (by positivity) (hb _)
      · exact h _
      · exact ih _ (by omega)

/-- uniqueness of the coefficients -/
lemma b_unique {b' : ℕ → ℝ} (N : ℕ) (h : ∀ m ≤ N, Y b (fun _ => 1) m = Y b' (fun _ => 1) m) :
    ∀ k, 1 ≤ k → k ≤ N → b k = b' k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro h1 h2
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k-1, by omega⟩
    have e1 := Y_succ b (fun _ => 1) m
    have e2 := Y_succ b' (fun _ => 1) m
    rw [h (m+1) h2, e2, Finset.sum_range_succ, Finset.sum_range_succ] at e1
    have : ∑ x ∈ range m, ((x:ℝ) + 1) * b' (x + 1) * 1 * Y b' (fun _ => 1) (m - x) =
        ∑ x ∈ range m, ((x:ℝ) + 1) * b (x + 1) * 1 * Y b (fun _ => 1) (m - x) := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [mem_range] at hx
      rw [ih (x+1) (by omega) (by omega) (by omega), h (m-x) (by omega)]
    rw [this, add_right_inj] at e1
    simp only [Nat.sub_self, Y_zero, mul_one] at e1
    have h3 : ((m:ℝ)+1) ≠ 0 := by positivity
    exact (mul_left_cancel₀ h3 e1).symm

open PowerSeries in
lemma Y_conv (m : ℕ) : Y b (fun k => φ k + ψ k) m =
    ∑ x ∈ antidiagonal m, Y b φ x.1 * Y b ψ x.2 := by
  let P : (ℕ → ℝ) → PowerSeries ℝ := fun φ => PowerSeries.mk fun k => ((k:ℝ)+1) * b (k+1) * φ (k+1)
  let F : (ℕ → ℝ) → PowerSeries ℝ := fun φ => PowerSeries.mk fun k => Y b φ k
  have hF : ∀ φ, PowerSeries.derivative ℝ (F φ) = P φ * F φ := by
    intro φ
    ext m
    rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mul]
    simp only [F, P, PowerSeries.coeff_mk]
    rw [mul_comm, Y_succ, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hG : PowerSeries.derivative ℝ (F φ * F ψ) = (P φ + P ψ) * (F φ * F ψ) := by
    rw [Derivation.leibniz, hF, hF, smul_eq_mul, smul_eq_mul]; ring
  have hP : P φ + P ψ = P (fun k => φ k + ψ k) := by
    ext m; simp only [P, map_add, PowerSeries.coeff_mk]; ring
  rw [hP] at hG
  have key : ∀ m, PowerSeries.coeff m (F φ * F ψ) = Y b (fun k => φ k + ψ k) m := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      rcases m with _ | m
      · rw [Y_zero, PowerSeries.coeff_mul]; simp [F, Y_zero]
      · have e := congrArg (PowerSeries.coeff m) hG
        rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mul _ (P fun k => φ k + ψ k),
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at e
        have e2 := Y_succ b (fun k => φ k + ψ k) m
        have h3 : ((m:ℝ)+1) ≠ 0 := by positivity
        apply mul_right_cancel₀ h3
        rw [e, mul_comm (Y _ _ _), e2]
        apply Finset.sum_congr rfl
        intro k hk
        rw [mem_range] at hk
        rw [ih (m-k) (by omega)]
        simp only [P, PowerSeries.coeff_mk]
  rw [← key m, PowerSeries.coeff_mul]
  simp only [F, PowerSeries.coeff_mk]

lemma Y_sum_le (hb : ∀ k, 0 ≤ b k) (hφ : ∀ k, 0 ≤ φ k) (K M : ℕ) (hK : ∀ k, K < k → φ k = 0)
    {x : ℝ} (hx : 0 ≤ x) :
    ∑ m ∈ range (M+1), Y b φ m * x ^ m ≤ Real.exp (∑ k ∈ range K, b (k+1) * φ (k+1) * x^(k+1)) := by
  set S : ℝ → ℝ := fun x => ∑ m ∈ range (M+1), Y b φ m * x ^ m with hS
  set P : ℝ → ℝ := fun x => ∑ k ∈ range K, b (k+1) * φ (k+1) * x^(k+1) with hP
  set P' : ℝ → ℝ := fun x => ∑ k ∈ range K, ((k:ℝ)+1) * b (k+1) * φ (k+1) * x^k with hP'
  set S' : ℝ → ℝ := fun x => ∑ m ∈ range M, ((m:ℝ)+1) * Y b φ (m+1) * x ^ m with hS'
  have dP : ∀ x, HasDerivAt P (P' x) x := by
    intro x
    apply HasDerivAt.fun_sum
    intro k _
    have := (hasDerivAt_pow (k+1) x).const_mul (b (k+1) * φ (k+1))
    refine this.congr_deriv ?_
    rw [Nat.add_sub_cancel]; push_cast; ring
  have dS : ∀ x, HasDerivAt S (S' x) x := by
    intro x
    have : S = fun x => ∑ m ∈ range M, Y b φ (m+1) * x ^ (m+1) + Y b φ 0 * x^0 := by
      funext x; rw [hS]; exact Finset.sum_range_succ' _ _
    rw [this]
    have h1 : HasDerivAt (fun x => ∑ m ∈ range M, Y b φ (m+1) * x ^ (m+1)) (S' x) x := by
      apply HasDerivAt.fun_sum
      intro k _
      have := (hasDerivAt_pow (k+1) x).const_mul (Y b φ (k+1))
      refine this.congr_deriv ?_
      rw [Nat.add_sub_cancel]; push_cast; ring
    simpa using h1.add_const (Y b φ 0 * 1)
  have ineq : ∀ x, 0 ≤ x → S' x ≤ P' x * S x := by
    intro x hx
    have e : S' x = ∑ m ∈ range M, ∑ k ∈ range (m+1),
        (((k:ℝ)+1) * b (k+1) * φ (k+1) * x^k) * (Y b φ (m-k) * x^(m-k)) := by
      apply Finset.sum_congr rfl
      intro m _
      rw [Y_succ, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k hk
      rw [mem_range] at hk
      have : x^m = x^k * x^(m-k) := by rw [← pow_add]; congr 1; omega
      rw [this]; ring
    have nn : ∀ k : ℕ, 0 ≤ ((k:ℝ)+1) * b (k+1) * φ (k+1) * x^k := fun k => by
      have := hb (k+1); have := hφ (k+1); positivity
    have nY : ∀ k : ℕ, 0 ≤ Y b φ k * x^k := fun k => by
      have := Y_nonneg hb hφ k; positivity
    have nS : 0 ≤ S x := Finset.sum_nonneg fun k _ => nY k
    rw [e, Finset.sum_range_diag_flip M (fun k j => (((k:ℝ)+1) * b (k+1) * φ (k+1) * x^k) * (Y b φ j * x^j))]
    calc _ ≤ ∑ k ∈ range M, (((k:ℝ)+1) * b (k+1) * φ (k+1) * x^k) * S x := by
          apply Finset.sum_le_sum
          intro k _
          rw [← Finset.mul_sum]
          apply mul_le_mul_of_nonneg_left _ (nn k)
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro j hj; rw [mem_range] at hj ⊢; omega
          · intro j _ _; exact nY j
      _ = (∑ k ∈ range M, (((k:ℝ)+1) * b (k+1) * φ (k+1) * x^k)) * S x := by rw [Finset.sum_mul]
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ nS
          rcases le_total M K with h | h
          · exact Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => by rw [mem_range] at hj ⊢; omega)
              (fun j _ _ => nn j)
          · apply le_of_eq
            symm
            apply Finset.sum_subset (fun j hj => by rw [mem_range] at hj ⊢; omega)
            intro j _ hj
            rw [mem_range, not_lt] at hj
            rw [hK (j+1) (by omega)]; ring
  have anti : AntitoneOn (fun x => S x * Real.exp (-P x)) (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    · intro x _
      exact (((dS x).continuousAt).mul ((dP x).continuousAt.neg.rexp)).continuousWithinAt
    · intro x _
      exact ((dS x).mul ((dP x).neg.exp)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici, Set.mem_Ioi] at hx
      have := ((dS x).mul ((dP x).neg.exp)).deriv
      have h2 : deriv (fun x => S x * Real.exp (-P x)) x = (S' x - P' x * S x) * Real.exp (-P x) := by
        rw [show (fun x => S x * Real.exp (-P x)) = S * (fun x => Real.exp ((-P) x)) from rfl, this]
        simp only [Pi.neg_apply]; ring
      rw [h2]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith [ineq x hx.le]) (Real.exp_pos _).le
  have h0 := anti (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hx) hx
  have e1 : S 0 = 1 := by
    simp only [hS]
    rw [Finset.sum_range_succ']
    simp [Y_zero]
  have e2 : P 0 = 0 := by simp [hP]
  simp only [e1, e2, neg_zero, Real.exp_zero, mul_one] at h0
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)] at h0
  exact h0

lemma Y_pow_le (hb : ∀ k, 0 ≤ b k) (hφ : ∀ k, 0 ≤ φ k) (K m : ℕ) (hK : ∀ k, K < k → φ k = 0)
    {x : ℝ} (hx : 0 ≤ x) :
    Y b φ m * x ^ m ≤ Real.exp (∑ k ∈ range K, b (k+1) * φ (k+1) * x^(k+1)) := by
  refine le_trans ?_ (Y_sum_le hb hφ K m hK hx)
  exact Finset.single_le_sum (f := fun m => Y b φ m * x^m)
    (fun k _ => mul_nonneg (Y_nonneg hb hφ k) (pow_nonneg hx k)) (Finset.self_mem_range_succ m)

/-- a single size -/
def dl (a : ℝ) (l : ℕ) : ℕ → ℝ := fun k => if k = l then a else 0

lemma Y_dl_lt {a : ℝ} {l j : ℕ} (hj : 1 ≤ j) (hl : j < l) : Y b (dl a l) j = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j-1, by omega⟩
  rw [Y, div_eq_zero_iff]; left
  apply Finset.sum_eq_zero
  intro k _
  have : dl a l (k+1) = 0 := by simp only [dl]; rw [if_neg]; omega
  rw [this]; ring

lemma Y_dl_ge {a : ℝ} {l j : ℕ} (hl : 1 ≤ l) (hj : l ≤ j) :
    (j:ℝ) * Y b (dl a l) j = l * (a * b l) * Y b (dl a l) (j-l) := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j-1, by omega⟩
  obtain ⟨i, rfl⟩ : ∃ m, l = m + 1 := ⟨l-1, by omega⟩
  push_cast
  rw [Y_succ, Finset.sum_eq_single_of_mem i (mem_range.2 (by omega))]
  · simp only [dl, if_true]
    ring
  · intro k _ hk
    simp only [dl]; rw [if_neg (by omega)]; ring

lemma Y_remove (hb : ∀ k, 0 ≤ b k) (hφ : ∀ k, 0 ≤ φ k) {a : ℝ} (ha : 0 ≤ a) {l m : ℕ} (hl : 1 ≤ l)
    (hm : l ≤ m) : Y b (fun k => φ k + dl a l k) m ≤
      Y b φ m + a * b l * Y b (fun k => φ k + dl a l k) (m-l) := by
  have hdl : ∀ k, 0 ≤ dl a l k := fun k => by simp only [dl]; split_ifs <;> simp [ha]
  rw [Y_conv, Y_conv, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only
  rw [Finset.sum_range_succ, Nat.sub_self, Y_zero, mul_one, add_comm]
  gcongr
  rw [Finset.mul_sum]
  have h1 : ∀ i ∈ range m, i ∉ range (m - l + 1) → Y b φ i * Y b (dl a l) (m - i) = 0 := by
    intro i hi hi'
    rw [mem_range] at hi hi'
    rw [Y_dl_lt (by omega) (by omega), mul_zero]
  rw [← Finset.sum_subset (s₁ := range (m-l+1)) (fun i hi => by rw [mem_range] at hi ⊢; omega) h1]
  apply Finset.sum_le_sum
  intro i hi
  rw [mem_range] at hi
  have h2 := Y_dl_ge (b := b) (a := a) (l := l) (j := m - i) hl (by omega)
  have h3 : m - i - l = m - l - i := by omega
  rw [h3] at h2
  have h4 := Y_nonneg hb hdl (m-l-i)
  have h5 := Y_nonneg hb hφ i
  have h6 := hb l
  have h7 : (0:ℝ) < ((m-i : ℕ):ℝ) := by exact_mod_cast (show 0 < m - i by omega)
  have h8 : (l:ℝ) ≤ ((m-i : ℕ):ℝ) := by exact_mod_cast (show l ≤ m - i by omega)
  have h9 : Y b (dl a l) (m-i) ≤ (a * b l) * Y b (dl a l) (m-l-i) := by
    apply le_of_mul_le_mul_left _ h7
    rw [h2, mul_assoc]
    exact mul_le_mul_of_nonneg_right h8 (by positivity)
  calc _ ≤ Y b φ i * ((a * b l) * Y b (dl a l) (m-l-i)) := by gcongr
    _ = _ := by ring

lemma Y_add_ge (hb : ∀ k, 0 ≤ b k) (hφ : ∀ k, 0 ≤ φ k) {a : ℝ} (ha : 0 ≤ a) {l m : ℕ} (hl : 1 ≤ l)
    (hm : l ≤ m) : a * b l * Y b φ (m-l) ≤ Y b (fun k => φ k + dl a l k) m := by
  have hdl : ∀ k, 0 ≤ dl a l k := fun k => by simp only [dl]; split_ifs <;> simp [ha]
  rw [Y_conv]
  have h2 := Y_dl_ge (b := b) (a := a) (l := l) (j := l) hl le_rfl
  rw [Nat.sub_self, Y_zero, mul_one] at h2
  have h3 : Y b (dl a l) l = a * b l := mul_left_cancel₀ (by positivity) h2
  have := Finset.single_le_sum (f := fun x : ℕ × ℕ => Y b φ x.1 * Y b (dl a l) x.2)
    (fun x _ => mul_nonneg (Y_nonneg hb hφ x.1) (Y_nonneg hb hdl x.2))
    (show (m-l, l) ∈ antidiagonal m by rw [Finset.HasAntidiagonal.mem_antidiagonal]; simp only; omega)
  simp only [h3] at this
  linarith

lemma Y_term_le (hb : ∀ k, 0 ≤ b k) (hφ : ∀ k, 0 ≤ φ k) {k m : ℕ} (hk : 1 ≤ k) (hm : k ≤ m) :
    (k:ℝ) * b k * φ k * Y b φ (m-k) ≤ m * Y b φ m := by
  obtain ⟨m, rfl⟩ : ∃ j, m = j + 1 := ⟨m-1, by omega⟩
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k-1, by omega⟩
  push_cast
  rw [Y_succ]
  have := Finset.single_le_sum (f := fun k : ℕ => ((k:ℝ)+1) * b (k+1) * φ (k+1) * Y b φ (m-k))
    (fun k _ => by
      have := hb (k+1); have := hφ (k+1); have := Y_nonneg hb hφ (m-k); positivity)
    (mem_range.2 (show k < m + 1 by omega))
  simpa [show m + 1 - (k+1) = m - k by omega] using this

end recu

/-! canonical coefficients -/
section canon
lemma Y_bb_one {n : ℕ} (r : ℝ) (m : ℕ) (hm : m ≤ n) :
    Y (bb n r) (fun _ => 1) m = (1+r)^(m.choose 2) / m.factorial := by
  obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n))) (n := m) (by simpa)
  have h1 := W_eq_Y r (fun _ => 1) m S hS
  simp only [one_pow] at h1
  rw [W_one, hS] at h1
  rw [h1, mul_div_cancel_left₀ _ (by positivity)]

def bs (r : ℝ) (k : ℕ) : ℝ := bb k r k

lemma bs_eq (r : ℝ) {k n : ℕ} (hk : 1 ≤ k) (h : k ≤ n) : bb n r k = bs r k := by
  refine b_unique (b' := bb k r) k ?_ k hk le_rfl
  intro m hm
  rw [Y_bb_one r m (hm.trans h), Y_bb_one r m hm]

lemma bs_nonneg {r : ℝ} (hr : 0 ≤ r) (k : ℕ) : 0 ≤ bs r k := bb_nonneg hr k

lemma Y_bs {n m : ℕ} (r : ℝ) (φ : ℕ → ℝ) (hm : m ≤ n) : Y (bb n r) φ m = Y (bs r) φ m :=
  Y_congr m fun k h1 h2 => by rw [bs_eq r h1 (h2.trans hm)]

lemma Y_bs_one (r : ℝ) (m : ℕ) : Y (bs r) (fun _ => 1) m = (1+r)^(m.choose 2) / m.factorial := by
  rw [← Y_bs r _ (le_refl m), Y_bb_one r m le_rfl]

lemma bs_one (r : ℝ) : bs r 1 = 1 := by
  have h1 := Y_bs_one r 1
  have h2 := Y_succ (bs r) (fun _ => 1) 0
  simp [Y_zero] at h1 h2
  linarith

lemma Y_step {r : ℝ} (hr : 0 ≤ r) {φ : ℕ → ℝ} (hφ : ∀ k, 0 ≤ φ k) (m : ℕ) :
    φ 1 * Y (bs r) φ m ≤ (m+1) * Y (bs r) φ (m+1) := by
  have := Y_term_le (bs_nonneg hr) hφ (le_refl 1) (show 1 ≤ m+1 by omega)
  simpa [bs_one] using this
end canon
end Stp

namespace Stp
section interf
open Classical
variable {n : ℕ}

def cnt (A : Finset (Fin n × Fin n)) : ℕ := Nat.card (gr A).ConnectedComponent
def lar (A : Finset (Fin n × Fin n)) : ℕ :=
  Finset.univ.sup fun v : Fin n => ((gr A).connectedComponentMk v).supp.ncard

def rr (c : ℝ) (n : ℕ) : ℝ := (c/n) / (1 - c/n)
def trunc (w : ℝ) (l : ℕ) : ℕ → ℝ := fun k => if k ≤ l then w else 0
def wt (c w : ℝ) (A : Finset (Fin n × Fin n)) : ℝ := rr c n ^ A.card * w ^ cnt A

lemma comp_card (A : Finset (Fin n × Fin n)) (v : Fin n) :
    (comp A v).card = ((gr A).connectedComponentMk v).supp.ncard := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext u
  simp only [comp, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, SimpleGraph.ConnectedComponent.mem_supp_iff,
    SimpleGraph.ConnectedComponent.eq]
  exact ⟨fun h => h.symm, fun h => h.symm⟩

lemma prod_comp (A : Finset (Fin n × Fin n)) (ψ : ℕ → ℝ) :
    ∏ v : Fin n, ψ (comp A v).card =
      ∏ C : (gr A).ConnectedComponent, ψ C.supp.ncard ^ C.supp.ncard := by
  rw [← Finset.prod_fiberwise (s := (univ : Finset (Fin n))) (g := fun v => (gr A).connectedComponentMk v)]
  apply Finset.prod_congr rfl
  intro C _
  have : ∀ v ∈ (univ : Finset (Fin n)).filter (fun v => (gr A).connectedComponentMk v = C),
      ψ (comp A v).card = ψ C.supp.ncard := by
    intro v hv
    rw [mem_filter] at hv
    rw [comp_card, hv.2]
  rw [Finset.prod_congr rfl this, Finset.prod_const]
  congr 1
  rw [← Set.ncard_coe_finset]
  congr 1
  ext v; simp

lemma supp_pos (A : Finset (Fin n × Fin n)) (C : (gr A).ConnectedComponent) : 1 ≤ C.supp.ncard := by
  exact (Set.ncard_pos (Set.toFinite _)).2 C.nonempty_supp

lemma lar_le_iff (A : Finset (Fin n × Fin n)) (l : ℕ) :
    lar A ≤ l ↔ ∀ C : (gr A).ConnectedComponent, C.supp.ncard ≤ l := by
  unfold lar
  rw [Finset.sup_le_iff]
  constructor
  · intro h C
    obtain ⟨v, rfl⟩ := C.exists_rep
    exact h v (mem_univ _)
  · intro h v _; exact h _

lemma prod_trunc (A : Finset (Fin n × Fin n)) {w : ℝ} (hw : 0 ≤ w) (l : ℕ) :
    ∏ v : Fin n, (fun k => trunc w l k ^ ((k:ℝ)⁻¹)) (comp A v).card =
      if lar A ≤ l then w ^ cnt A else 0 := by
  rw [prod_comp A (fun k => trunc w l k ^ ((k:ℝ)⁻¹))]
  have h1 : ∀ C ∈ (univ : Finset (gr A).ConnectedComponent),
      (fun k : ℕ => trunc w l k ^ ((k:ℝ)⁻¹)) C.supp.ncard ^ C.supp.ncard = trunc w l C.supp.ncard := by
    intro C _
    have h0 : 0 ≤ trunc w l C.supp.ncard := by unfold trunc; split_ifs <;> simp [hw]
    exact Real.rpow_inv_natCast_pow h0 (by have := supp_pos A C; omega)
  rw [Finset.prod_congr rfl h1]
  split_ifs with h
  · rw [lar_le_iff] at h
    have : ∀ C ∈ (univ : Finset (gr A).ConnectedComponent), trunc w l C.supp.ncard = w := by
      intro C _; unfold trunc; rw [if_pos (h C)]
    rw [Finset.prod_congr rfl this, Finset.prod_const, Finset.card_univ, cnt, Nat.card_eq_fintype_card]
  · rw [lar_le_iff] at h
    push Not at h
    obtain ⟨C, hC⟩ := h
    apply Finset.prod_eq_zero (mem_univ C)
    unfold trunc; rw [if_neg (by omega)]

lemma trunc_nonneg {w : ℝ} (hw : 0 ≤ w) (l k : ℕ) : 0 ≤ trunc w l k := by
  unfold trunc; split_ifs <;> simp [hw]

lemma sum_lar_le (c : ℝ) {w : ℝ} (hw : 0 ≤ w) (l : ℕ) :
    ∑ A ∈ (E (univ : Finset (Fin n))).powerset.filter (fun A => lar A ≤ l), wt c w A =
      n.factorial * Y (bs (rr c n)) (trunc w l) n := by
  have h := W_eq_Y (n := n) (rr c n) (fun k => trunc w l k ^ ((k:ℝ)⁻¹)) n univ (by simp)
  rw [Y_bs _ _ le_rfl] at h
  rw [Y_congr (b := bs (rr c n)) (b' := bs (rr c n)) (ψ := trunc w l) n] at h
  · rw [← h, W, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro A _
    rw [prod_trunc A hw l]
    unfold wt
    split_ifs <;> simp
  · intro k hk _
    have := Real.rpow_inv_natCast_pow (trunc_nonneg hw l k) (show k ≠ 0 by omega)
    simp only [this]

lemma lar_le_n (A : Finset (Fin n × Fin n)) : lar A ≤ n := by
  rw [lar_le_iff]
  intro C
  calc _ ≤ (Set.univ : Set (Fin n)).ncard := Set.ncard_le_ncard (Set.subset_univ _)
    _ = n := by simp

lemma cnt_le_n (A : Finset (Fin n × Fin n)) : cnt A ≤ n := by
  unfold cnt
  calc _ ≤ Nat.card (Fin n) := Nat.card_le_card_of_surjective (gr A).connectedComponentMk
        (fun C => C.exists_rep)
    _ = n := by simp

lemma Y_trunc_n (b : ℕ → ℝ) (w : ℝ) (n : ℕ) : Y b (trunc w n) n = Y b (fun _ => w) n :=
  Y_congr n fun k _ h => by unfold trunc; rw [if_pos h]

lemma sum_all (c : ℝ) {w : ℝ} (hw : 0 ≤ w) :
    ∑ A ∈ (E (univ : Finset (Fin n))).powerset, wt c w A =
      n.factorial * Y (bs (rr c n)) (fun _ => w) n := by
  rw [← Y_trunc_n, ← sum_lar_le c hw n, Finset.filter_true_of_mem (fun A _ => lar_le_n A)]

lemma rr_nonneg {c : ℝ} (hc : 0 < c) (hn : c < n) : 0 ≤ rr c n := by
  have : (0:ℝ) < n := hc.trans hn
  have : c / n < 1 := by rw [div_lt_one this]; exact hn
  unfold rr
  apply div_nonneg <;> [positivity; linarith]

lemma wt_nonneg {c w : ℝ} (hc : 0 < c) (hn : c < n) (hw : 0 ≤ w) (A : Finset (Fin n × Fin n)) :
    0 ≤ wt c w A := mul_nonneg (pow_nonneg (rr_nonneg hc hn) _) (pow_nonneg hw _)

lemma sum_lar_eq {c : ℝ} (hc : 0 < c) (hn : c < n) {w : ℝ} (hw : 0 ≤ w) {l : ℕ} (hl : 1 ≤ l) (hln : l ≤ n) :
    ∑ A ∈ (E (univ : Finset (Fin n))).powerset.filter (fun A => lar A = l), wt c w A ≤
      n.factorial * (w * bs (rr c n) l * Y (bs (rr c n)) (fun _ => w) (n-l)) := by
  have hr := rr_nonneg hc hn
  have h1 := sum_lar_le (n := n) c hw l
  have h2 := sum_lar_le (n := n) c hw (l-1)
  have h3 : (E (univ : Finset (Fin n))).powerset.filter (fun A => lar A ≤ l) =
      (E (univ : Finset (Fin n))).powerset.filter (fun A => lar A ≤ l-1) ∪
      (E (univ : Finset (Fin n))).powerset.filter (fun A => lar A = l) := by
    rw [← Finset.filter_or]
    apply Finset.filter_congr
    intro A _; omega
  rw [h3, Finset.sum_union (by
    rw [Finset.disjoint_filter]; intro A _ h h'; omega), h2] at h1
  have h4 : trunc w l = fun k => trunc w (l-1) k + dl w l k := by
    funext k
    unfold trunc dl
    by_cases h : k = l
    · subst h; rw [if_pos le_rfl, if_neg (by omega), if_pos rfl, zero_add]
    · rw [if_neg h, add_zero]
      by_cases h' : k ≤ l
      · rw [if_pos h', if_pos (by omega)]
      · rw [if_neg h', if_neg (by omega)]
  have h5 := Y_remove (bs_nonneg hr) (trunc_nonneg hw (l-1)) hw hl hln
  rw [← h4] at h5
  have h6 : Y (bs (rr c n)) (trunc w l) (n-l) ≤ Y (bs (rr c n)) (fun _ => w) (n-l) :=
    Y_mono (bs_nonneg hr) (trunc_nonneg hw l) (fun k => by unfold trunc; split_ifs <;> simp [hw]) _
  have h7 : w * bs (rr c n) l * Y (bs (rr c n)) (trunc w l) (n-l) ≤
      w * bs (rr c n) l * Y (bs (rr c n)) (fun _ => w) (n-l) :=
    mul_le_mul_of_nonneg_left h6 (mul_nonneg hw (bs_nonneg hr _))
  have h8 : (n.factorial : ℝ) * Y (bs (rr c n)) (trunc w l) n ≤ n.factorial *
      (Y (bs (rr c n)) (trunc w (l-1)) n + w * bs (rr c n) l * Y (bs (rr c n)) (fun _ => w) (n-l)) :=
    mul_le_mul_of_nonneg_left (h5.trans (by linarith)) (by positivity)
  rw [mul_add] at h8
  linarith

end interf
end Stp

namespace Stp
section rates

def yy (c β : ℝ) : ℝ := c*β^2/2 - β*Real.log β + β
def hh (c θ : ℝ) : ℝ := Real.log θ - c*θ
def AA (c θ : ℝ) : ℝ := θ - c*θ^2/2
def gg (c α : ℝ) : ℝ := α + c*α^2/2 + α*Real.log ((1-Real.exp (-c*α))/α)

lemma yy_cont (c : ℝ) : Continuous (yy c) := by
  unfold yy
  have := Real.continuous_mul_log
  fun_prop

lemma log_fact_lower (m : ℕ) : m * Real.log m - m ≤ Real.log m.factorial := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have h := Real.pow_div_factorial_le_exp (m:ℝ) hm'.le m
  have h2 := Real.log_le_log (by positivity) h
  rw [Real.log_exp, Real.log_div (by positivity) (by positivity), Real.log_pow] at h2
  linarith

lemma log_fact_upper (m : ℕ) (hm : 1 ≤ m) :
    Real.log m.factorial ≤ m * Real.log m - m + Real.log m + 1 := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hm' : (0:ℝ) < m := by exact_mod_cast hm
    rw [Nat.factorial_succ]
    push_cast
    rw [Real.log_mul (by positivity) (by positivity)]
    have h := Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < (m+1)/m by positivity)
    rw [Real.log_div (by positivity) (by positivity), inv_div] at h
    have h2 : 1 - (m:ℝ)/(m+1) = 1/(m+1) := by field_simp; ring
    rw [h2, div_le_iff₀ (by positivity)] at h
    nlinarith

lemma log_small {C δ : ℝ} (hC : 0 < C) (hδ : 0 < δ) : ∀ᶠ n : ℕ in atTop, ∀ m : ℕ,
    (m:ℝ) ≤ C * n → Real.log m ≤ δ * n := by
  set e := δ/(2*C) with he
  have he0 : 0 < e := by positivity
  have ev := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (2*|Real.log e|/δ)
  filter_upwards [ev] with n hn m hm
  rw [div_le_iff₀ hδ] at hn
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · simp; positivity
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm0
  have h := Real.log_le_sub_one_of_pos (show 0 < e*m by positivity)
  rw [Real.log_mul (by positivity) (by positivity)] at h
  have h1 := neg_abs_le (Real.log e)
  have h2 : e * m ≤ e * (C*n) := by gcongr
  have h3 : e * (C*n) = δ/2*n := by rw [he]; field_simp
  linarith

lemma const_small (K : ℝ) {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ n : ℕ in atTop, K ≤ δ * n := by
  have ev := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (K/δ)
  filter_upwards [ev] with n hn
  rw [div_le_iff₀ hδ] at hn; linarith

lemma Y1_log {c : ℝ} (hc : 0 < c) {C η : ℝ} (hC : 0 < C) (hη : 0 < η) : ∀ᶠ n : ℕ in atTop, c < n ∧ ∀ m : ℕ,
    (m:ℝ) ≤ C * n → 0 < Y (bs (rr c n)) (fun _ => 1) m ∧
    |Real.log (Y (bs (rr c n)) (fun _ => 1) m) + m * Real.log n - n * yy c (m/n)| ≤ η * n := by
  have ev := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (2*c+1)
  filter_upwards [ev, log_small (C := C) (δ := η/4) hC (by positivity),
    const_small (C^2*c^2 + C*c + 2) (δ := η/4) (by positivity)] with n hn1 hlog hK
  have hn0 : (0:ℝ) < n := by linarith
  refine ⟨by linarith, fun m hm => ?_⟩
  set x := c/n with hx
  have hx0 : 0 < x := by positivity
  have hx1 : x ≤ 1/2 := by rw [hx, div_le_iff₀ hn0]; linarith
  have hr : 1 + rr c n = (1-x)⁻¹ := by
    unfold rr; rw [← hx]; have : 1 - x ≠ 0 := by linarith
    field_simp; ring
  rw [Y_bs_one, hr]
  have h1x : 0 < 1 - x := by linarith
  refine ⟨by positivity, ?_⟩
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_inv, Nat.cast_choose_two]
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · simp [yy]; positivity
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm0
  have e1 : n * yy c (m/n) = x*m^2/2 - m*Real.log m + m*Real.log n + m := by
    unfold yy
    rw [Real.log_div (by positivity) (by positivity), hx]
    field_simp; ring
  rw [e1]
  have f1 := log_fact_lower m
  have f2 := log_fact_upper m hm0
  have u1 : x ≤ - Real.log (1-x) := by
    have := Real.log_le_sub_one_of_pos h1x; linarith
  have u2 : - Real.log (1-x) ≤ x + 2*x^2 := by
    have := Real.one_sub_inv_le_log_of_pos h1x
    have h3 : (1-x)⁻¹ ≤ 1 + x + 2*x^2 := by
      rw [inv_le_comm₀ h1x (by positivity), inv_eq_one_div, div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg x]
    linarith
  set u := - Real.log (1-x)
  have hxm : x * m ≤ c * C := by
    rw [hx, div_mul_eq_mul_div, div_le_iff₀ hn0]; nlinarith
  have hxm0 : 0 ≤ x * m := by positivity
  have hxm2 : (x*m)^2 ≤ (c*C)^2 := by nlinarith
  have lm := hlog m hm
  have q1 : (m:ℝ)*(m-1)/2*u ≤ x*m^2/2 + (x*m)^2 := by
    have : (m:ℝ)*(m-1)/2*u ≤ (m:ℝ)*(m-1)/2*(x+2*x^2) := by
      apply mul_le_mul_of_nonneg_left u2; nlinarith
    have e2 : (m:ℝ)*(m-1)/2*(x+2*x^2) = x*m^2/2 + (x*m)^2 - (x*m/2 + x^2*m) := by ring
    have : 0 ≤ x*m/2 + x^2*m := by positivity
    linarith
  have q2 : x*m^2/2 - x*m/2 ≤ (m:ℝ)*(m-1)/2*u := by
    have : (m:ℝ)*(m-1)/2*x ≤ (m:ℝ)*(m-1)/2*u := by
      apply mul_le_mul_of_nonneg_left u1; nlinarith
    linarith
  have l0 : 0 ≤ Real.log m := Real.log_nonneg hm'
  have hxm3 : (c*C)^2 = C^2*c^2 := by ring
  rw [abs_le]
  constructor <;> linarith

lemma gg_eq {c α : ℝ} (hc : 0 < c) (hα : 0 < α) :
    gg c α = yy c (α/(1-Real.exp (-c*α))) - yy c (α/(1-Real.exp (-c*α)) - α) := by
  have h1 : Real.exp (-c*α) < 1 := by rw [Real.exp_lt_one_iff]; nlinarith
  have h0 := Real.exp_pos (-c*α)
  set e := Real.exp (-c*α) with he
  have h2 : 0 < 1 - e := by linarith
  have e1 : α/(1-e) - α = α*e/(1-e) := by field_simp; ring
  have l1 : Real.log (α*e/(1-e)) = Real.log (α/(1-e)) - c*α := by
    rw [show α*e/(1-e) = α/(1-e)*e by ring, Real.log_mul (by positivity) h0.ne', he, Real.log_exp]; ring
  have l2 : Real.log ((1-e)/α) = - Real.log (α/(1-e)) := by rw [← Real.log_inv, inv_div]
  rw [e1]
  unfold gg yy
  rw [l1, ← he, l2]
  field_simp
  ring

lemma tau_bd {c α : ℝ} (hc : 0 < c) (hα : 0 < α) :
    0 < α/(1-Real.exp (-c*α)) - α ∧ α/(1-Real.exp (-c*α)) - α < 1/c := by
  have h1 : Real.exp (-c*α) < 1 := by rw [Real.exp_lt_one_iff]; nlinarith
  have h0 := Real.exp_pos (-c*α)
  have h3 : 1 + c*α < Real.exp (c*α) := by
    have := Real.add_one_lt_exp (show c*α ≠ 0 by positivity); linarith
  have h4 : Real.exp (-c*α) * Real.exp (c*α) = 1 := by rw [← Real.exp_add]; simp
  set e := Real.exp (-c*α) with he
  have h2 : 0 < 1 - e := by linarith
  have e1 : α/(1-e) - α = α*e/(1-e) := by field_simp; ring
  rw [e1]
  refine ⟨by positivity, ?_⟩
  rw [div_lt_div_iff₀ h2 hc]
  nlinarith

lemma b_ub {c : ℝ} (hc : 0 < c) {C ε η : ℝ} (hC : 0 < C) (hε : 0 < ε) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, ε * n ≤ k → (k:ℝ) ≤ C*n →
      bs (rr c n) k ≤ Real.exp (-(k * Real.log n) + n * (gg c (k/n) + η)) := by
  set C' := C + 1/c + 1 with hC'
  have hC'0 : 0 < C' := by positivity
  have uc := (isCompact_Icc (a := (0:ℝ)) (b := C')).uniformContinuousOn_of_continuous (yy_cont c).continuousOn
  rw [Metric.uniformContinuousOn_iff] at uc
  obtain ⟨δ, hδ, uc⟩ := uc (η/5) (by positivity)
  have ev := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop (max 1 (1/δ))
  filter_upwards [Y1_log hc (C := C') (η := η/5) hC'0 (by positivity), ev,
    log_small (C := C') (δ := η/5) hC'0 (by positivity)] with n hY hn hlogm k hk1 hk2
  obtain ⟨hcn, hY⟩ := hY
  have hn1 : (1:ℝ) < n := (le_max_left _ _).trans_lt hn
  have hn2 : 1/δ < n := (le_max_right _ _).trans_lt hn
  have hn0 : (0:ℝ) < n := by linarith
  set α := (k:ℝ)/n with hα
  have hk0 : (0:ℝ) < k := lt_of_lt_of_le (by positivity) hk1
  have hα0 : 0 < α := by positivity
  have hαC : α ≤ C := by rw [hα, div_le_iff₀ hn0]; exact hk2
  obtain ⟨t1, t2⟩ := tau_bd hc hα0
  have hg := gg_eq hc hα0
  set μ := α/(1-Real.exp (-c*α)) with hμ
  have hμ0 : 0 < μ := by linarith
  set m := ⌈μ * n⌉₊ with hm
  have m1 : μ * n ≤ m := Nat.le_ceil _
  have m2 : (m:ℝ) < μ*n + 1 := Nat.ceil_lt_add_one (by positivity)
  have hkα : (k:ℝ) = α * n := by rw [hα]; field_simp
  have hkm' : (k:ℝ) ≤ m := by rw [hkα]; nlinarith
  have hkm : k ≤ m := by exact_mod_cast hkm'
  have hk1' : 1 ≤ k := by exact_mod_cast hk0
  have m3 : (m:ℝ)/n < μ + 1/n := by rw [div_lt_iff₀ hn0]; field_simp; linarith
  have m4 : μ ≤ (m:ℝ)/n := by rw [le_div_iff₀ hn0]; exact m1
  have n1 : 1/(n:ℝ) < δ := by rw [div_lt_comm₀ hn0 hδ]; exact hn2
  have n2 : 1/(n:ℝ) < 1 := by rw [div_lt_one hn0]; exact hn1
  have mC : (m:ℝ)/n ≤ C' := by linarith
  have hcast : ((m-k:ℕ):ℝ) = m - k := by push_cast [hkm]; ring
  have hsub : ((m-k:ℕ):ℝ)/n = m/n - α := by rw [hcast, hα]; ring
  have c1 := uc (m/n) ⟨by positivity, mC⟩ μ ⟨hμ0.le, by linarith⟩ (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  have c2 := uc (m/n-α) ⟨by linarith, by linarith⟩ (μ-α) ⟨by linarith, by linarith⟩ (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  rw [Real.dist_eq, abs_lt] at c1 c2
  obtain ⟨p1, y1⟩ := hY m (by rwa [div_le_iff₀ hn0] at mC)
  obtain ⟨p2, y2⟩ := hY (m-k) (by
    rw [div_le_iff₀ hn0] at mC; rw [hcast]; linarith)
  rw [abs_le] at y1 y2
  rw [hsub] at y2
  have t := Y_term_le (b := bs (rr c n)) (φ := fun _ => 1) (bs_nonneg (rr_nonneg hc hcn)) (fun _ => zero_le_one) hk1' hkm
  simp only [mul_one] at t
  have hb := bs_nonneg (rr_nonneg hc hcn) k
  rcases hb.eq_or_lt with hb0 | hb0
  · rw [← hb0]; positivity
  rw [← Real.log_le_iff_le_exp hb0]
  have hm0 : (0:ℝ) < m := by linarith
  have t' := Real.log_le_log (by positivity) t
  rw [Real.log_mul (by positivity) p2.ne', Real.log_mul (by positivity) hb0.ne',
    Real.log_mul hm0.ne' p1.ne'] at t'
  have hlk : 0 ≤ Real.log k := Real.log_nonneg (by exact_mod_cast hk1')
  have hlm := hlogm m (by rwa [div_le_iff₀ hn0] at mC)
  have hlog : ((m-k:ℕ):ℝ) * Real.log n = m*Real.log n - k*Real.log n := by rw [hcast]; ring
  rw [hlog] at y2
  rw [hg]
  have z1 : n * yy c (m/n) ≤ n * (yy c μ + η/5) := mul_le_mul_of_nonneg_left (by linarith) hn0.le
  have z2 : n * (yy c (μ-α) - η/5) ≤ n * yy c (m/n - α) := mul_le_mul_of_nonneg_left (by linarith) hn0.le
  linarith

end rates
end Stp

namespace Stp
section small

lemma choose_two_le (m j : ℕ) (h : j ≤ m) : m.choose 2 ≤ (m-j).choose 2 + j*m := by
  induction j with
  | zero => simp
  | succ j ih =>
    have := ih (by omega)
    obtain ⟨i, hi⟩ : ∃ i, m - j = i + 1 := ⟨m-j-1, by omega⟩
    have h2 : m - (j+1) = i := by omega
    rw [hi, Nat.choose_succ_succ' i 1, Nat.choose_one_right] at this
    rw [h2]
    have : i ≤ m := by omega
    nlinarith

lemma one_add_rr {c : ℝ} {n : ℕ} (h : 0 < 1 - c/n) : 1 + rr c n = (1-c/n)⁻¹ := by
  unfold rr
  generalize c/(n:ℝ) = x at h ⊢
  have : 1 - x ≠ 0 := h.ne'
  field_simp; ring

lemma Y1_ratio {c : ℝ} (hc : 0 < c) {n : ℕ} (hcn : c < n) {j l m : ℕ} (hj : j ≤ l) (hl : l ≤ m)
    {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ ((m:ℝ)-l) * (1-c/n)^m) :
    x^j * Y (bs (rr c n)) (fun _ => 1) m ≤ Y (bs (rr c n)) (fun _ => 1) (m-j) := by
  have hn0 : (0:ℝ) < n := hc.trans hcn
  have h1x : 0 < 1 - c/n := by
    have : c/n < 1 := by rw [div_lt_one hn0]; exact hcn
    linarith
  have h1x' : 1 - c/n ≤ 1 := by have : 0 < c/n := by positivity
                                linarith
  have hr := one_add_rr h1x
  rw [Y_bs_one, Y_bs_one, hr]
  set z := 1 - c/n
  have hlm : (l:ℝ) ≤ m := by exact_mod_cast hl
  have hjl : (j:ℝ) ≤ l := by exact_mod_cast hj
  have e1 : x^j ≤ ((m:ℝ)-j)^j * z^(j*m) := by
    calc x^j ≤ (((m:ℝ)-l) * z^m)^j := by gcongr
      _ = ((m:ℝ)-l)^j * z^(j*m) := by rw [mul_pow, ← pow_mul, mul_comm m j]
      _ ≤ _ := by
        have : (0:ℝ) ≤ m - l := by linarith
        gcongr
  have e2 : ((m:ℝ)-j)^j * (m-j).factorial ≤ m.factorial := by
    have h := Nat.pow_sub_le_descFactorial m j
    have h2 := Nat.factorial_mul_descFactorial (hj.trans hl)
    have h3 : ((m-j:ℕ):ℝ) = m - j := by push_cast [hj.trans hl]; ring
    have h4 : (m-j)^j ≤ m.descFactorial j := le_trans (Nat.pow_le_pow_left (by omega) j) h
    rw [← h3]
    have : (m-j)^j * (m-j).factorial ≤ m.factorial := by
      rw [← h2, mul_comm]; exact Nat.mul_le_mul_left _ h4
    exact_mod_cast this
  have e3 : z^(j*m) * z⁻¹^(m.choose 2) ≤ z⁻¹^((m-j).choose 2) := by
    have hz : 1 ≤ z⁻¹ := (one_le_inv₀ h1x).2 h1x'
    have h := pow_le_pow_right₀ hz (choose_two_le m j (hj.trans hl))
    calc _ ≤ z^(j*m) * z⁻¹^((m-j).choose 2 + j*m) := by gcongr
      _ = z⁻¹^((m-j).choose 2) * (z*z⁻¹)^(j*m) := by rw [pow_add, mul_pow]; ring
      _ = _ := by rw [mul_inv_cancel₀ h1x.ne', one_pow, mul_one]
  have hmj : (0:ℝ) ≤ m - j := by linarith
  rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
  calc x^j * z⁻¹^(m.choose 2) * (m-j).factorial
      ≤ (((m:ℝ)-j)^j * z^(j*m)) * z⁻¹^(m.choose 2) * (m-j).factorial := by gcongr
    _ = (((m:ℝ)-j)^j * (m-j).factorial) * (z^(j*m) * z⁻¹^(m.choose 2)) := by ring
    _ ≤ m.factorial * z⁻¹^((m-j).choose 2) := by gcongr
    _ = _ := by ring

lemma T_ub {c : ℝ} (hc : 0 < c) {n : ℕ} (hcn : c < n) {l m : ℕ} (hl : l ≤ m)
    {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ ((m:ℝ)-l) * (1-c/n)^m) :
    ∑ k ∈ range l, ((k:ℝ)+1) * bs (rr c n) (k+1) * x^(k+1) ≤ m := by
  have hr := rr_nonneg hc hcn
  have hb := bs_nonneg hr
  have hY1 := Y_nonneg (φ := fun _ => 1) hb (fun _ => zero_le_one)
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have : l = 0 := by omega
    subst this; simp
  obtain ⟨m, rfl⟩ : ∃ j, m = j + 1 := ⟨m-1, by omega⟩
  have hY : 0 < Y (bs (rr c n)) (fun _ => 1) (m+1) := by
    rw [Y_bs_one]; positivity
  apply le_of_mul_le_mul_right _ hY
  have e := Y_succ (bs (rr c n)) (fun _ => 1) m
  push_cast
  rw [e, Finset.sum_mul]
  calc _ ≤ ∑ k ∈ range l, ((k:ℝ)+1) * bs (rr c n) (k+1) * 1 * Y (bs (rr c n)) (fun _ => 1) (m-k) := by
        apply Finset.sum_le_sum
        intro k hk
        rw [mem_range] at hk
        have := Y1_ratio hc hcn (show k+1 ≤ l by omega) hl hx hx1
        rw [Nat.add_sub_add_right] at this
        have h2 : 0 ≤ ((k:ℝ)+1) * bs (rr c n) (k+1) := mul_nonneg (by positivity) (hb _)
        calc _ = ((k:ℝ)+1) * bs (rr c n) (k+1) * (x^(k+1) * Y (bs (rr c n)) (fun _ => 1) (m+1)) := by ring
          _ ≤ ((k:ℝ)+1) * bs (rr c n) (k+1) * Y (bs (rr c n)) (fun _ => 1) (m-k) := by gcongr
          _ = _ := by ring
    _ ≤ _ := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro i hi; rw [mem_range] at hi ⊢; omega
        · intro k _ _
          exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (hb _)) zero_le_one) (hY1 _)

/-- upper bound of T at the parametrised point -/
lemma T_ub_theta {c : ℝ} (hc : 0 < c) {ε M : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hM : 0 < M) :
    ∀ᶠ n : ℕ in atTop, c < n ∧ ∀ l : ℕ, (l:ℝ) ≤ ε * n → ∀ θ : ℝ, 0 ≤ θ → θ ≤ M →
      ∑ k ∈ range l, ((k:ℝ)+1) * bs (rr c n) (k+1) *
        (Real.exp (-(ε*(c*(M+6)))) * n * θ * Real.exp (-(c*θ)))^(k+1) ≤ (θ + 3*ε) * n := by
  filter_upwards [const_small (c+1) (δ := ε/2) (by positivity), const_small (2*c+1) (δ := 1) (by norm_num)]
    with n h1 h2
  have hn0 : (0:ℝ) < n := by linarith
  have hcn : c < n := by linarith
  refine ⟨hcn, fun l hl θ hθ hθM => ?_⟩
  set m := ⌈(θ+2*ε)*n⌉₊ with hm
  have m1 : (θ+2*ε)*n ≤ m := Nat.le_ceil _
  have m2 : (m:ℝ) < (θ+2*ε)*n + 1 := Nat.ceil_lt_add_one (by positivity)
  have hn3 : 1 ≤ ε * n := by nlinarith
  have hlm : l ≤ m := by
    have : (l:ℝ) ≤ m := by nlinarith
    exact_mod_cast this
  have hm3 : (m:ℝ) ≤ (θ+3*ε)*n := by nlinarith
  refine le_trans (T_ub hc hcn hlm (by positivity) ?_) hm3
  set x := c/n with hx
  have hx0 : 0 < x := by positivity
  have hx1 : x ≤ 1/2 := by rw [hx, div_le_iff₀ hn0]; linarith
  have hxε : x ≤ ε/2 := by rw [hx, div_le_iff₀ hn0]; linarith
  have h1x : 0 < 1 - x := by linarith
  have l1 : -(x + 2*x^2) ≤ Real.log (1-x) := by
    have := Real.one_sub_inv_le_log_of_pos h1x
    have h3 : (1-x)⁻¹ ≤ 1 + x + 2*x^2 := by
      rw [inv_le_comm₀ h1x (by positivity), inv_eq_one_div, div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg x]
    linarith
  have l2 : Real.exp (-(ε*(c*(M+6)))) * Real.exp (-(c*θ)) ≤ (1-x)^m := by
    rw [← Real.exp_add, ← Real.exp_log (pow_pos h1x m), Real.exp_le_exp, Real.log_pow]
    have h3 : (m:ℝ) * (-(x+2*x^2)) ≤ m * Real.log (1-x) := by gcongr
    refine le_trans ?_ h3
    have h4 : x * m ≤ c * (θ+3*ε) := by
      rw [hx, div_mul_eq_mul_div, div_le_iff₀ hn0]; nlinarith
    have h5 : (m:ℝ)*(x+2*x^2) = x*m*(1+2*x) := by ring
    have h6 : x*m*(1+2*x) ≤ c*(θ+3*ε)*(1+ε) := by
      apply mul_le_mul h4 (by linarith) (by positivity) (by positivity)
    have h7 : c*(θ+3*ε)*(1+ε) = c*θ + ε*(c*(θ + 3 + 3*ε)) := by ring
    have h8 : ε*(c*(θ + 3 + 3*ε)) ≤ ε*(c*(M+6)) := by
      have : θ + 3 + 3*ε ≤ M + 6 := by linarith
      gcongr
    linarith
  have h9 : n * θ ≤ (m:ℝ) - l := by nlinarith
  have h10 : 0 ≤ (m:ℝ) - l := le_trans (by positivity) h9
  calc _ = (n*θ) * (Real.exp (-(ε*(c*(M+6)))) * Real.exp (-(c*θ))) := by ring
    _ ≤ _ := by gcongr

lemma B_ub {c : ℝ} (hc : 0 < c) {η : ℝ} (hη : 0 < η) : ∃ ε0 : ℝ, 0 < ε0 ∧ ∀ ε, 0 < ε → ε ≤ ε0 →
    ∀ᶠ n : ℕ in atTop, c < n ∧ ∀ l : ℕ, (l:ℝ) ≤ ε * n → ∀ θ : ℝ, 0 < θ → θ ≤ 1/c →
      ∑ k ∈ range l, bs (rr c n) (k+1) * (Real.exp (-η) * n * θ * Real.exp (-(c*θ)))^(k+1)
        ≤ n * (AA c θ + η) := by
  set K := 3/c + 4 with hK
  have hK0 : 0 < K := by positivity
  set σ := min 1 (η/K) with hσ
  have hσ0 : 0 < σ := lt_min one_pos (by positivity)
  have hσ1 : σ ≤ 1 := min_le_left _ _
  have hσ2 : σ * K ≤ η := by
    have : σ ≤ η/K := min_le_right _ _
    rwa [le_div_iff₀ hK0] at this
  set L := c*(1/c+6) with hL
  have hL0 : 0 < L := by positivity
  refine ⟨min (σ^2) (η/L), lt_min (by positivity) (by positivity), fun ε hε hεle => ?_⟩
  have hε1 : ε ≤ σ^2 := hεle.trans (min_le_left _ _)
  have hε2 : ε * L ≤ η := by
    have := hεle.trans (min_le_right _ _)
    rwa [le_div_iff₀ hL0] at this
  have hε3 : ε ≤ 1 := by nlinarith
  filter_upwards [T_ub_theta hc hε hε3 (show 0 < 1/c by positivity)] with n hn
  obtain ⟨hcn, hT⟩ := hn
  have hn0 : (0:ℝ) < n := hc.trans hcn
  refine ⟨hcn, fun l hl θ hθ hθ1 => ?_⟩
  have hb := bs_nonneg (rr_nonneg hc hcn)
  set x : ℝ → ℝ := fun θ => Real.exp (-(ε*L)) * n * θ * Real.exp (-(c*θ)) with hx
  set B : ℝ → ℝ := fun θ => ∑ k ∈ range l, bs (rr c n) (k+1) * (x θ)^(k+1) with hB
  have hxn : ∀ θ, 0 ≤ θ → 0 ≤ x θ := fun θ h => by rw [hx]; positivity
  -- replace the prefactor
  have step1 : ∑ k ∈ range l, bs (rr c n) (k+1) * (Real.exp (-η) * n * θ * Real.exp (-(c*θ)))^(k+1) ≤ B θ := by
    apply Finset.sum_le_sum
    intro k _
    apply mul_le_mul_of_nonneg_left _ (hb _)
    apply pow_le_pow_left₀ (by positivity)
    have : Real.exp (-η) ≤ Real.exp (-(ε*L)) := Real.exp_le_exp.2 (by linarith)
    show _ ≤ Real.exp (-(ε*L)) * n * θ * Real.exp (-(c*θ))
    gcongr
  refine step1.trans ?_
  have hT' : ∀ θ, 0 ≤ θ → θ ≤ 1/c → ∑ k ∈ range l, ((k:ℝ)+1) * bs (rr c n) (k+1) * (x θ)^(k+1) ≤ (θ+3*ε)*n :=
    fun θ h1 h2 => hT l hl θ h1 h2
  have hBT : ∀ θ, 0 ≤ θ → θ ≤ 1/c → B θ ≤ (θ+3*ε)*n := by
    intro θ h1 h2
    refine le_trans (Finset.sum_le_sum fun k _ => ?_) (hT' θ h1 h2)
    have h3 : 0 ≤ bs (rr c n) (k+1) * (x θ)^(k+1) := mul_nonneg (hb _) (pow_nonneg (hxn θ h1) _)
    have h4 : (0:ℝ) ≤ k := by positivity
    nlinarith
  have hcθ : ∀ θ, 0 ≤ θ → θ ≤ 1/c → c*θ ≤ 1 := by
    intro θ _ h; rw [le_div_iff₀ hc] at h; linarith
  have hA0 : ∀ θ, 0 ≤ θ → θ ≤ 1/c → 0 ≤ AA c θ := by
    intro θ h1 h2; unfold AA; nlinarith [hcθ θ h1 h2]
  have hσε : σ^2 ≤ σ := by nlinarith
  have hKc : σ*K = 3*σ/c + 4*σ := by rw [hK]; ring
  rcases le_total θ σ with h | h
  · refine (hBT θ hθ.le hθ1).trans ?_
    have h1 := hA0 θ hθ.le hθ1
    have h2 : 0 ≤ 3*σ/c := by positivity
    have : θ + 3*ε ≤ AA c θ + η := by linarith
    calc _ ≤ (AA c θ + η)*n := by gcongr
      _ = _ := by ring
  · set G : ℝ → ℝ := fun θ => n * (AA c θ + 3*σ*θ) - B θ with hG
    have dx : ∀ θ, 0 < θ → HasDerivAt x (x θ * (1/θ - c)) θ := by
      intro θ hθ
      have h1 : HasDerivAt (fun θ : ℝ => Real.exp (-(c*θ))) (Real.exp (-(c*θ)) * (-(c*1))) θ :=
        ((hasDerivAt_id θ).const_mul c).neg.exp
      have h2 := ((hasDerivAt_id θ).const_mul (Real.exp (-(ε*L)) * n)).mul h1
      refine h2.congr_deriv ?_
      simp only [hx, id]; field_simp; ring
    have dB : ∀ θ, 0 < θ → HasDerivAt B ((∑ k ∈ range l, ((k:ℝ)+1) * bs (rr c n) (k+1) * (x θ)^(k+1)) * (1/θ-c)) θ := by
      intro θ hθ
      rw [Finset.sum_mul]
      apply HasDerivAt.fun_sum
      intro k _
      refine (((dx θ hθ).pow (k+1)).const_mul (bs (rr c n) (k+1))).congr_deriv ?_
      rw [Nat.add_sub_cancel]; push_cast; ring
    have dG : ∀ θ, 0 < θ → HasDerivAt G (n * (1 - c*θ + 3*σ) -
        (∑ k ∈ range l, ((k:ℝ)+1) * bs (rr c n) (k+1) * (x θ)^(k+1)) * (1/θ-c)) θ := by
      intro θ hθ
      apply HasDerivAt.sub _ (dB θ hθ)
      apply HasDerivAt.const_mul
      unfold AA
      refine (((hasDerivAt_id θ).sub ((((hasDerivAt_id θ).pow 2).const_mul c).div_const 2)).add
        ((hasDerivAt_id θ).const_mul (3*σ))).congr_deriv ?_
      simp; ring
    have mono : MonotoneOn G (Set.Icc σ (1/c)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      · intro t ht; exact (dG t (hσ0.trans_le ht.1)).continuousAt.continuousWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        exact (dG t (hσ0.trans ht.1)).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have ht0 : 0 < t := hσ0.trans ht.1
        rw [(dG t ht0).deriv]
        have h1 := hT' t ht0.le ht.2.le
        have h2 := hcθ t ht0.le ht.2.le
        have h3 : 0 ≤ 1/t - c := by rw [sub_nonneg, le_div_iff₀ ht0]; exact h2
        have h4 := mul_le_mul_of_nonneg_right h1 h3
        have h5 : (t+3*ε)*n*(1/t-c) ≤ n*(1-c*t+3*σ) := by
          have h6 : (t+3*ε)*(1/t-c) ≤ 1 - c*t+3*σ := by
            have e1 : (t+3*ε)*(1/t-c) = 1 - c*t + 3*(ε/t) - 3*ε*c := by
              have := ht0.ne'
              field_simp; ring
            have e2 : ε/t ≤ σ := by
              rw [div_le_iff₀ ht0]; nlinarith [ht.1]
            have e3 : 0 ≤ 3*ε*c := by positivity
            linarith
          calc _ = n*((t+3*ε)*(1/t-c)) := by ring
            _ ≤ _ := by gcongr
        linarith
    have h1 := mono ⟨le_rfl, h.trans hθ1⟩ ⟨h, hθ1⟩ h
    have h2 := hBT σ hσ0.le (h.trans hθ1)
    have h3 := hA0 σ hσ0.le (h.trans hθ1)
    simp only [hG] at h1
    have h4 : n * (AA c σ + 3*σ*σ) ≥ 0 := by positivity
    have h5 : B θ ≤ n*(AA c θ + 3*σ*θ) + (σ+3*ε)*n := by linarith
    refine h5.trans ?_
    have h6 : 3*σ*θ ≤ 3*σ/c := by
      calc 3*σ*θ ≤ 3*σ*(1/c) := by gcongr
        _ = _ := by ring
    have h7 : AA c θ + 3*σ*θ + (σ+3*ε) ≤ AA c θ + η := by linarith
    calc _ = n*(AA c θ + 3*σ*θ + (σ+3*ε)) := by ring
      _ ≤ _ := by gcongr
end small
end Stp

namespace Stp
section upper

def th (c w β : ℝ) : ℝ := min (β/w) (1/c)
def big (w : ℝ) (l : ℕ) : ℕ → ℝ := fun k => if l < k then w else 0

lemma big_nonneg {w : ℝ} (hw : 0 ≤ w) (l k : ℕ) : 0 ≤ big w l k := by
  unfold big; split_ifs <;> simp [hw]

lemma Y_split (b : ℕ → ℝ) (w : ℝ) (l m : ℕ) : Y b (fun _ => w) m =
    ∑ x ∈ antidiagonal m, Y b (trunc w l) x.1 * Y b (big w l) x.2 := by
  rw [← Y_conv]
  apply Y_congr
  intro k _ _
  unfold trunc big
  by_cases h : k ≤ l
  · rw [if_pos h, if_neg (by omega), add_zero]
  · rw [if_neg h, if_pos (by omega), zero_add]

/-- small components: upper bound, free parameter θ -/
lemma Ys_ub {c : ℝ} (hc : 0 < c) {W C η : ℝ} (hW : 0 < W) (hC : 0 < C) (hη : 0 < η) : ∃ ε0 : ℝ, 0 < ε0 ∧
    ∀ ε, 0 < ε → ε ≤ ε0 → ∀ᶠ n : ℕ in atTop, c < n ∧ ∀ l : ℕ, (l:ℝ) ≤ ε * n → ∀ w, 0 ≤ w → w ≤ W →
      ∀ m : ℕ, (m:ℝ) ≤ C * n → ∀ θ : ℝ, 0 < θ → θ ≤ 1/c →
      Y (bs (rr c n)) (trunc w l) m ≤
        Real.exp (-(m*Real.log n) + n * (w * AA c θ - (m/n) * hh c θ + η)) := by
  set η1 := η/(W+C) with hη1
  have hη10 : 0 < η1 := by positivity
  obtain ⟨ε0, h0, H⟩ := B_ub hc hη10
  refine ⟨ε0, h0, fun ε hε hε1 => ?_⟩
  filter_upwards [H ε hε hε1] with n hn
  obtain ⟨hcn, H⟩ := hn
  have hn0 : (0:ℝ) < n := hc.trans hcn
  refine ⟨hcn, fun l hl w hw hwW m hm θ hθ hθ1 => ?_⟩
  have hB := H l hl θ hθ hθ1
  set x := Real.exp (-η1) * n * θ * Real.exp (-(c*θ)) with hx
  have hx0 : 0 < x := by positivity
  have hY := Y_pow_le (m := m) (bs_nonneg (rr_nonneg hc hcn)) (trunc_nonneg hw l) l (fun k hk => by
    unfold trunc; rw [if_neg (by omega)]) hx0.le
  have e1 : ∑ k ∈ range l, bs (rr c n) (k+1) * trunc w l (k+1) * x^(k+1) =
      w * ∑ k ∈ range l, bs (rr c n) (k+1) * x^(k+1) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [mem_range] at hk
    unfold trunc; rw [if_pos (by omega)]; ring
  rw [e1] at hY
  have lx : Real.log x = -η1 + Real.log n + hh c θ := by
    rw [hx, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_exp]
    unfold hh; ring
  have e2 : x^m = Real.exp (m * Real.log x) := by
    rw [← Real.exp_log (pow_pos hx0 m), Real.log_pow]
  rw [e2, ← le_div_iff₀ (Real.exp_pos _), ← Real.exp_sub] at hY
  refine hY.trans (Real.exp_le_exp.2 ?_)
  have h1 := mul_le_mul_of_nonneg_left hB hw
  rw [lx]
  have h2 : w * η1 ≤ W * η1 := by gcongr
  have h3 : n * ((W+C)*η1) = n * η := by rw [hη1]; field_simp
  have h4 : (m:ℝ) * η1 ≤ C * n * η1 := by gcongr
  have h5 : n * (w*η1) ≤ n * (W*η1) := by gcongr
  have h6 : n * (w * AA c θ - m/n*hh c θ + η) = n*(w*AA c θ) - m*hh c θ + n*η := by field_simp
  rw [h6]
  nlinarith

lemma th_pos {c w β : ℝ} (hc : 0 < c) (hw : 0 < w) (hβ : 0 < β) : 0 < th c w β :=
  lt_min (by positivity) (by positivity)

/-- small components with the chosen parameter -/
lemma Ys_ub' {c : ℝ} (hc : 0 < c) {w w' η : ℝ} (hw : 0 < w) (hw' : 0 < w') (hη : 0 < η) : ∃ ε0 : ℝ, 0 < ε0 ∧
    ∀ ε, 0 < ε → ε ≤ ε0 → ∀ᶠ n : ℕ in atTop, c < n ∧ ∀ l : ℕ, (l:ℝ) ≤ ε * n →
      ∀ m : ℕ, m ≤ n → Y (bs (rr c n)) (trunc w' l) m ≤
        Real.exp (-(m*Real.log n) + n * (w' * AA c (th c w (m/n)) - (m/n) * hh c (th c w (m/n)) + η)) := by
  obtain ⟨ε0, h0, H⟩ := Ys_ub hc hw' (C := 1) one_pos hη
  refine ⟨ε0, h0, fun ε hε hε1 => ?_⟩
  filter_upwards [H ε hε hε1] with n hn
  obtain ⟨hcn, H⟩ := hn
  have hn0 : (0:ℝ) < n := hc.trans hcn
  refine ⟨hcn, fun l hl m hm => ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · rw [Y_zero]
    have : th c w ((0:ℕ)/n) = 0 := by
      unfold th; simp; positivity
    rw [this]; simp [AA]; positivity
  · have : (0:ℝ) < m := by exact_mod_cast hm0
    exact H l hl w' hw'.le le_rfl m (by rw [one_mul]; exact_mod_cast hm) _ (th_pos hc hw (by positivity)) (min_le_right _ _)

lemma gg_zero (c : ℝ) : gg c 0 = 0 := by simp [gg]

lemma gg_le {c α τ : ℝ} (hc : 0 < c) (hα : 0 < α) (hτ : 0 < τ) :
    gg c α ≤ yy c (τ+α) - yy c τ ∧ (τ ≠ (τ+α)*Real.exp (-c*α) → gg c α < yy c (τ+α) - yy c τ) := by
  have h1 : Real.exp (-c*α) < 1 := by rw [Real.exp_lt_one_iff]; nlinarith
  have h0 := Real.exp_pos (-c*α)
  have hl : Real.log (Real.exp (-c*α)) = -c*α := Real.log_exp _
  set e := Real.exp (-c*α) with he
  have h2 : 0 < 1 - e := by linarith
  have key : yy c (τ+α) - yy c τ - gg c α =
      -(τ * Real.log ((τ+α)*e/τ)) - α * Real.log ((τ+α)*(1-e)/α) := by
    have l1 : Real.log ((1-e)/α) = Real.log (1-e) - Real.log α := Real.log_div h2.ne' hα.ne'
    have l2 : Real.log ((τ+α)*e/τ) = Real.log (τ+α) + (-c*α) - Real.log τ := by
      rw [Real.log_div (by positivity) hτ.ne', Real.log_mul (by positivity) h0.ne', hl]
    have l3 : Real.log ((τ+α)*(1-e)/α) = Real.log (τ+α) + Real.log (1-e) - Real.log α := by
      rw [Real.log_div (by positivity) hα.ne', Real.log_mul (by positivity) h2.ne']
    unfold yy gg
    rw [← he, l1, l2, l3]
    ring
  have b1 : τ * Real.log ((τ+α)*e/τ) ≤ (τ+α)*e - τ := by
    have := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (show 0 < (τ+α)*e/τ by positivity)) hτ.le
    refine this.trans (le_of_eq ?_); field_simp
  have b2 : α * Real.log ((τ+α)*(1-e)/α) ≤ (τ+α)*(1-e) - α := by
    have := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (show 0 < (τ+α)*(1-e)/α by positivity)) hα.le
    refine this.trans (le_of_eq ?_); field_simp
  refine ⟨by linarith, fun hne => ?_⟩
  have b3 : τ * Real.log ((τ+α)*e/τ) < (τ+α)*e - τ := by
    have h3 : (τ+α)*e/τ ≠ 1 := by
      intro h; rw [div_eq_one_iff_eq hτ.ne'] at h; exact hne h.symm
    have := mul_lt_mul_of_pos_left (Real.log_lt_sub_one_of_pos (show 0 < (τ+α)*e/τ by positivity) h3) hτ
    refine this.trans_eq ?_; field_simp
  linarith

lemma gg_super_lt {c a b : ℝ} (hc : 0 < c) (ha : 0 < a) (hb : 0 < b) : gg c a + gg c b < gg c (a+b) := by
  have h := gg_eq hc (show 0 < a + b by positivity)
  obtain ⟨t1, -⟩ := tau_bd hc (show 0 < a + b by positivity)
  have h1 : Real.exp (-c*(a+b)) < 1 := by rw [Real.exp_lt_one_iff]; nlinarith
  set μ := (a+b)/(1-Real.exp (-c*(a+b))) with hμ
  have hμ2 : μ * (1-Real.exp (-c*(a+b))) = a + b := by rw [hμ]; exact div_mul_cancel₀ _ (by linarith)
  have g1 := (gg_le hc ha (show 0 < μ - a by linarith)).2
  have g2 := (gg_le hc hb (show 0 < μ - (a+b) by linarith)).1
  rw [show μ - a + a = μ by ring] at g1
  rw [show μ - (a+b) + b = μ - a by ring] at g2
  have hne : μ - a ≠ μ * Real.exp (-c*a) := by
    intro h3
    have e1 : Real.exp (-c*(a+b)) = Real.exp (-c*a) * Real.exp (-c*b) := by rw [← Real.exp_add]; ring_nf
    have e2 : 1 - c*b < Real.exp (-c*b) := by
      have := Real.add_one_lt_exp (show -c*b ≠ 0 by nlinarith [mul_pos hc hb]); linarith
    have e3 : 1 + c*a ≤ Real.exp (c*a) := by have := Real.add_one_le_exp (c*a); linarith
    have e4 : Real.exp (-c*a) * Real.exp (c*a) = 1 := by rw [← Real.exp_add]; simp
    rw [e1] at hμ2
    set u := Real.exp (-c*a)
    have hu : 0 < u := Real.exp_pos _
    have hμ0 : 0 < μ := by linarith
    -- μ(1-u)=a, μ(1-u v)=a+b
    have e5 : u * (1+c*a) ≤ 1 := by
      calc u * (1+c*a) ≤ u * Real.exp (c*a) := by gcongr
        _ = 1 := e4
    have e6 : μ * u * (1 - Real.exp (-c*b)) = b := by linarith
    have e7 : μ * u * (1 - Real.exp (-c*b)) < μ * u * (c*b) := by
      apply mul_lt_mul_of_pos_left _ (by positivity); linarith
    have e8 : 1 < μ * u * c := by
      have : b * 1 < b * (μ*u*c) := by linarith
      exact lt_of_mul_lt_mul_left this hb.le
    have e9 : u * (c*a) ≤ 1 - u := by linarith
    have e10 : μ * (u*(c*a)) ≤ μ * (1-u) := by gcongr
    have e11 : a * 1 < a * (μ*u*c) := by gcongr
    linarith
  have := g1 hne
  linarith

lemma gg_super {c a b : ℝ} (hc : 0 < c) (ha : 0 ≤ a) (hb : 0 ≤ b) : gg c a + gg c b ≤ gg c (a+b) := by
  rcases ha.eq_or_lt with rfl | ha
  · simp [gg_zero]
  rcases hb.eq_or_lt with rfl | hb
  · simp [gg_zero]
  exact (gg_super_lt hc ha hb).le

lemma gg_cont {c : ℝ} (hc : 0 < c) : ContinuousOn (gg c) (Set.Ici 0) := by
  intro α hα
  rcases (show (0:ℝ) ≤ α from hα).eq_or_lt with rfl | h
  · -- squeeze at zero
    have bd : ∀ x : ℝ, 0 ≤ x → |x * Real.log ((1-Real.exp (-c*x))/x)| ≤ x * (|Real.log c| + c*x) := by
      intro x hx
      rcases hx.eq_or_lt with rfl | hx
      · simp
      rw [abs_mul, abs_of_pos hx]
      gcongr
      have h1 : Real.exp (-c*x) < 1 := by rw [Real.exp_lt_one_iff]; nlinarith
      have h0 := Real.exp_pos (-c*x)
      have h2 : 1 - Real.exp (-c*x) ≤ c*x := by have := Real.add_one_le_exp (-c*x); linarith
      have h4 : Real.exp (-c*x) * Real.exp (c*x) = 1 := by rw [← Real.exp_add]; simp
      have h3 : c*x*Real.exp (-c*x) ≤ 1 - Real.exp (-c*x) := by
        have := Real.add_one_le_exp (c*x)
        nlinarith
      have h5 : 0 < 1 - Real.exp (-c*x) := by linarith
      have u1 : Real.log ((1-Real.exp (-c*x))/x) ≤ Real.log c := by
        apply Real.log_le_log (by positivity); rw [div_le_iff₀ hx]; exact h2
      have u2 : Real.log c - c*x ≤ Real.log ((1-Real.exp (-c*x))/x) := by
        have : Real.log c - c*x = Real.log (c*Real.exp (-c*x)) := by
          rw [Real.log_mul (by positivity) (by positivity), Real.log_exp]; ring
        rw [this]
        apply Real.log_le_log (by positivity); rw [le_div_iff₀ hx]; linarith
      have := neg_abs_le (Real.log c)
      have := le_abs_self (Real.log c)
      have : 0 < c*x := by positivity
      rw [abs_le]; constructor <;> linarith
    have t1 : Tendsto (fun x : ℝ => x * (|Real.log c| + c*x)) (𝓝[Set.Ici 0] 0) (𝓝 0) := by
      have : Continuous (fun x : ℝ => x * (|Real.log c| + c*x)) := by fun_prop
      have := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ici (0:ℝ)))
      simpa using this
    have t2 : Tendsto (fun x : ℝ => x * Real.log ((1-Real.exp (-c*x))/x)) (𝓝[Set.Ici 0] 0) (𝓝 0) := by
      apply squeeze_zero_norm' _ t1
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact bd x hx
    have t3 : Tendsto (fun x : ℝ => x + c*x^2/2) (𝓝[Set.Ici 0] 0) (𝓝 0) := by
      have : Continuous (fun x : ℝ => x + c*x^2/2) := by fun_prop
      have := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ici (0:ℝ)))
      simpa using this
    have := t3.add t2
    unfold ContinuousWithinAt
    rw [gg_zero]
    rw [show gg c = fun x => x + c*x^2/2 + x*Real.log ((1-Real.exp (-c*x))/x) from rfl]
    simpa using this
  · apply ContinuousAt.continuousWithinAt
    have h1 : Real.exp (-c*α) < 1 := by rw [Real.exp_lt_one_iff]; nlinarith
    unfold gg
    have : (1 - Real.exp (-c*α))/α ≠ 0 := by
      have : 0 < 1 - Real.exp (-c*α) := by linarith
      positivity
    have h3 : ContinuousAt (fun α : ℝ => Real.log ((1-Real.exp (-c*α))/α)) α :=
      ContinuousAt.log (ContinuousAt.div (by fun_prop) continuousAt_id h.ne') this
    have h4 : ContinuousAt (fun α : ℝ => α + c*α^2/2) α := by fun_prop
    exact h4.add (continuousAt_id.mul h3)

/-- large components -/
lemma Yl_ubC {c : ℝ} (hc : 0 < c) {w ε η C : ℝ} (hw : 0 < w) (hε : 0 < ε) (hη : 0 < η) (hC : 0 < C) :
    ∀ᶠ n : ℕ in atTop, c < n ∧ ∀ j : ℕ, (j:ℝ) ≤ C * n →
      Y (bs (rr c n)) (big w ⌊ε*n⌋₊) j ≤ Real.exp (-(j*Real.log n) + n * (gg c (j/n) + η)) := by
  set η1 := η*ε/(2*C) with hη1
  have hη10 : 0 < η1 := by positivity
  filter_upwards [b_ub hc (C := C) hC hε hη10, const_small (Real.log w) (δ := η1/2) (by positivity),
    log_small (C := C) (δ := η1/2) hC (by positivity), const_small (c+1) (δ := 1) one_pos]
    with n hb h1 h2 h3
  have hn0 : (0:ℝ) < n := by linarith
  have hcn : c < n := by linarith
  refine ⟨hcn, ?_⟩
  have hbn := bs_nonneg (rr_nonneg hc hcn)
  have main : ∀ j : ℕ, (j:ℝ) ≤ C * n → Y (bs (rr c n)) (big w ⌊ε*n⌋₊) j ≤
      Real.exp (-(j*Real.log n) + n * gg c (j/n) + (j/(ε*n)) * (2*n*η1)) := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hj
      rcases j with _ | j
      · simp [Y_zero, gg_zero]
      have hj' : ((j:ℝ)+1) ≤ C * n := by exact_mod_cast hj
      have hj0 : (0:ℝ) < (j:ℝ)+1 := by positivity
      apply le_of_mul_le_mul_left _ hj0
      rw [Y_succ]
      set Q := Real.exp (-(((j+1:ℕ):ℝ)*Real.log n) + n * gg c ((j+1:ℕ)/n) + ((j+1:ℕ)/(ε*n)) * (2*n*η1)) with hQ
      have hlj := h2 (j+1) (by push_cast; linarith)
      have bound : ∀ k ∈ range (j+1), ((k:ℝ)+1) * bs (rr c n) (k+1) * big w ⌊ε*n⌋₊ (k+1) *
          Y (bs (rr c n)) (big w ⌊ε*n⌋₊) (j-k) ≤ Q := by
        intro k hk
        rw [mem_range] at hk
        by_cases hkl : ⌊ε*n⌋₊ < k+1
        · have k1 : ε*n < (k+1:ℕ) := Nat.lt_of_floor_lt hkl
          have i1 := hb (k+1) k1.le (by push_cast; have : (k:ℝ) ≤ j := by exact_mod_cast (show k ≤ j by omega)
                                        linarith)
          have i2 := ih (j-k) (by omega) (by
            have : ((j-k:ℕ):ℝ) ≤ j := by exact_mod_cast Nat.sub_le j k
            linarith)
          have e0 : big w ⌊ε*n⌋₊ (k+1) = w := by unfold big; rw [if_pos hkl]
          have e1 : ((k:ℝ)+1) * w ≤ Real.exp (n*η1) := by
            have : ((k:ℝ)+1) * w ≤ ((j+1:ℕ):ℝ) * w := by
              have : (k:ℝ) ≤ j := by exact_mod_cast (show k ≤ j by omega)
              push_cast; gcongr
            refine this.trans ?_
            rw [← Real.log_le_iff_le_exp (by positivity), Real.log_mul (by positivity) hw.ne']
            linarith
          rw [e0]
          have hYn := Y_nonneg hbn (big_nonneg hw.le ⌊ε*n⌋₊) (j-k)
          calc _ = (((k:ℝ)+1)*w) * (bs (rr c n) (k+1) * Y (bs (rr c n)) (big w ⌊ε*n⌋₊) (j-k)) := by ring
            _ ≤ Real.exp (n*η1) * (_ * _) := by
                apply mul_le_mul e1 (mul_le_mul i1 i2 hYn (Real.exp_pos _).le)
                  (mul_nonneg (hbn _) hYn) (Real.exp_pos _).le
            _ ≤ Q := by
                rw [← Real.exp_add, ← Real.exp_add, hQ, Real.exp_le_exp]
                have c1 : ((j-k:ℕ):ℝ) = (j+1:ℕ) - (k+1:ℕ) := by push_cast [show k ≤ j by omega]; ring
                have s1 := gg_super hc (a := ((k+1:ℕ):ℝ)/n) (b := ((j-k:ℕ):ℝ)/n) (by positivity) (by positivity)
                rw [← add_div, show ((k+1:ℕ):ℝ) + ((j-k:ℕ):ℝ) = ((j+1:ℕ):ℝ) by rw [c1]; ring] at s1
                have s2 := mul_le_mul_of_nonneg_left s1 hn0.le
                have s3 : ((j-k:ℕ):ℝ)/(ε*n) ≤ ((j+1:ℕ):ℝ)/(ε*n) - 1 := by
                  rw [c1, sub_div]
                  have : 1 ≤ ((k+1:ℕ):ℝ)/(ε*n) := by rw [le_div_iff₀ (by positivity)]; linarith
                  linarith
                have s4 := mul_le_mul_of_nonneg_right s3 (show 0 ≤ 2*n*η1 by positivity)
                have s5 : ((j-k:ℕ):ℝ)*Real.log n = ((j+1:ℕ):ℝ)*Real.log n - ((k+1:ℕ):ℝ)*Real.log n := by rw [c1]; ring
                rw [s5]
                linarith
        · have e0 : big w ⌊ε*n⌋₊ (k+1) = 0 := by unfold big; rw [if_neg hkl]
          rw [e0]; simp; positivity
      refine (Finset.sum_le_sum bound).trans ?_
      rw [Finset.sum_const, card_range, nsmul_eq_mul]
      push_cast; exact le_rfl
  intro j hj
  refine (main j hj).trans (Real.exp_le_exp.2 ?_)
  have : (j/(ε*n)) * (2*n*η1) ≤ n * η := by
    have e : (j/(ε*n)) * (2*n*η1) = j * (η/C) := by rw [hη1]; field_simp
    rw [e]
    calc (j:ℝ) * (η/C) ≤ (C*n) * (η/C) := by gcongr
      _ = n * η := by field_simp
  linarith

lemma Yl_ub {c : ℝ} (hc : 0 < c) {w ε η : ℝ} (hw : 0 < w) (hε : 0 < ε) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, c < n ∧ ∀ j : ℕ, j ≤ n →
      Y (bs (rr c n)) (big w ⌊ε*n⌋₊) j ≤ Real.exp (-(j*Real.log n) + n * (gg c (j/n) + η)) := by
  filter_upwards [Yl_ubC hc hw hε hη one_pos] with n hn
  exact ⟨hn.1, fun j hj => hn.2 j (by rw [one_mul]; exact_mod_cast hj)⟩

end upper
end Stp

namespace Stp
section events
open Classical

/-- exponent of the configuration with large parts α, α' -/
def Psi (c w w' : ℝ) (x : ℝ × ℝ) : ℝ :=
  gg c x.1 + gg c x.2 + (w' * AA c (th c w (1-x.1-x.2)) - (1-x.1-x.2) * hh c (th c w (1-x.1-x.2)))

lemma th_cont (c w : ℝ) : Continuous (th c w) := by unfold th; fun_prop

lemma bh_cont {c w : ℝ} (hc : 0 < c) (hw : 0 < w) :
    ContinuousOn (fun β => β * hh c (th c w β)) (Set.Ici 0) := by
  have h1 : Continuous (fun β : ℝ => min (w * ((β/w) * Real.log (β/w))) (β * Real.log (1/c)) - β * (c * th c w β)) := by
    have := Real.continuous_mul_log.comp (show Continuous (fun β : ℝ => β/w) by fun_prop)
    have h2 := th_cont c w
    exact ((continuous_const.mul this).min (by fun_prop)).sub (by fun_prop)
  apply h1.continuousOn.congr
  intro β hβ
  have hβ' : (0:ℝ) ≤ β := hβ
  simp only [hh, mul_sub]
  congr 1
  rcases hβ'.eq_or_lt with rfl | h
  · simp
  have e1 : w * ((β/w) * Real.log (β/w)) = β * Real.log (β/w) := by field_simp
  rw [e1, ← mul_min_of_nonneg _ _ hβ']
  congr 1
  unfold th
  rcases le_total (β/w) (1/c) with h1 | h1
  · rw [min_eq_left h1, min_eq_left (Real.log_le_log (by positivity) h1)]
  · rw [min_eq_right h1, min_eq_right (Real.log_le_log (by positivity) h1)]

lemma Psi_cont {c w : ℝ} (hc : 0 < c) (hw : 0 < w) (w' : ℝ) {S : Set (ℝ × ℝ)}
    (hS : ∀ x ∈ S, 0 ≤ x.1 ∧ 0 ≤ x.2 ∧ x.1 + x.2 ≤ 1) : ContinuousOn (Psi c w w') S := by
  have g := gg_cont hc
  have h1 : ContinuousOn (fun x : ℝ × ℝ => gg c x.1) S :=
    g.comp continuousOn_fst (fun x hx => (hS x hx).1)
  have h2 : ContinuousOn (fun x : ℝ × ℝ => gg c x.2) S :=
    g.comp continuousOn_snd (fun x hx => (hS x hx).2.1)
  have h3 : ContinuousOn (fun x : ℝ × ℝ => (1-x.1-x.2) * hh c (th c w (1-x.1-x.2))) S :=
    (bh_cont hc hw).comp (f := fun x : ℝ × ℝ => 1-x.1-x.2) (by fun_prop) (fun x hx => by
      have := (hS x hx).2.2; simp only [Set.mem_Ici]; linarith)
  have h4 : ContinuousOn (fun x : ℝ × ℝ => w' * AA c (th c w (1-x.1-x.2))) S := by
    have := th_cont c w
    unfold AA; fun_prop
  exact (h1.add h2).add (h4.sub h3)

/-- normalisation -/
def nrm (n : ℕ) : ℝ := n.factorial * Real.exp (-(n*Real.log n))

lemma nrm_pos (n : ℕ) : 0 < nrm n := by unfold nrm; positivity

def Es (n : ℕ) : Finset (Finset (Fin n × Fin n)) := (E (univ : Finset (Fin n))).powerset

/-- upper bound for configurations whose largest part is large -/
lemma U1 {c w w' ε1 f : ℝ} (hc : 0 < c) (hw : 0 < w) (hw' : 0 < w') (hε1 : 0 < ε1) {Dd : Set ℝ}
    (hD : IsCompact Dd) (hD1 : Dd ⊆ Set.Icc ε1 1)
    (hf : ∀ a ∈ Dd, ∀ a', 0 ≤ a' → a + a' ≤ 1 → Psi c w w' (a, a') < f) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, c < n ∧
      ∑ A ∈ (Es n).filter (fun A => (lar A : ℝ)/n ∈ Dd), wt c w' A ≤ nrm n * Real.exp (n*(f-δ)) := by
  set S : Set (ℝ × ℝ) := (Dd ×ˢ Set.Icc 0 1) ∩ {x | x.1 + x.2 ≤ 1} with hS
  have hSc : IsCompact S := (hD.prod isCompact_Icc).inter_right (isClosed_le (by fun_prop) (by fun_prop))
  have hS0 : ∀ x ∈ S, 0 ≤ x.1 ∧ 0 ≤ x.2 ∧ x.1 + x.2 ≤ 1 := by
    rintro ⟨a, b⟩ ⟨⟨h1, h2⟩, h3⟩
    exact ⟨hε1.le.trans (hD1 h1).1, h2.1, h3⟩
  obtain ⟨δ0, hδ0, hgap⟩ : ∃ δ0 : ℝ, 0 < δ0 ∧ ∀ x ∈ S, Psi c w w' x ≤ f - δ0 := by
    rcases S.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun x hx => by rw [h] at hx; exact absurd hx (Set.notMem_empty x)⟩
    · obtain ⟨x0, hx0, hmax⟩ := hSc.exists_isMaxOn h (Psi_cont hc hw w' hS0)
      refine ⟨f - Psi c w w' x0, ?_, fun x hx => by have := hmax hx; simp only [Set.mem_ofPred_eq] at this; linarith⟩
      have := hf x0.1 hx0.1.1 x0.2 hx0.1.2.1 hx0.2
      linarith
  set η := δ0/16 with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨ε0, hε0, H1⟩ := Ys_ub' hc hw hw' hη0
  set ε := min ε0 ε1 with hε
  have hεp : 0 < ε := lt_min hε0 hε1
  refine ⟨δ0/2, by positivity, ?_⟩
  filter_upwards [H1 ε hεp (min_le_left _ _), Yl_ub hc hw' hεp hη0, b_ub hc (C := 1) one_pos hε1 hη0,
    const_small (Real.log w') (δ := η) hη0, log_small (C := 2) (δ := η/2) two_pos (by positivity),
    const_small 1 (δ := 1) one_pos] with n h1 h2 h3 h4 h5 h6
  obtain ⟨hcn, h1⟩ := h1
  have h2 := h2.2
  have hn0 : (0:ℝ) < n := by linarith
  refine ⟨hcn, ?_⟩
  have hbn := bs_nonneg (rr_nonneg hc hcn)
  have key : ∀ l ∈ range (n+1), ∑ A ∈ ((Es n).filter (fun A => (lar A : ℝ)/n ∈ Dd)).filter (fun A => lar A = l), wt c w' A
      ≤ n.factorial * (w' * ((n+1) * Real.exp (-(n*Real.log n) + n*(f-δ0+3*η)))) := by
    intro l hl
    rw [mem_range] at hl
    by_cases hlD : (l:ℝ)/n ∈ Dd
    · have hl1 : ε1 * n ≤ l := by
        have := (hD1 hlD).1; rwa [le_div_iff₀ hn0] at this
      have hl0 : 1 ≤ l := by
        have : (0:ℝ) < l := lt_of_lt_of_le (by positivity) hl1
        exact_mod_cast this
      have hsub : ((Es n).filter (fun A => (lar A : ℝ)/n ∈ Dd)).filter (fun A => lar A = l) ⊆
          (E (univ : Finset (Fin n))).powerset.filter (fun A => lar A = l) := by
        apply Finset.filter_subset_filter; exact Finset.filter_subset _ _
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun A _ _ => wt_nonneg hc hcn hw'.le A)).trans ?_
      refine (sum_lar_eq hc hcn hw'.le hl0 (by omega)).trans ?_
      rw [mul_assoc w']
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hw'.le) (by positivity)
      rw [Y_split _ _ ⌊ε*n⌋₊, Finset.mul_sum]
      have hterm : ∀ x ∈ antidiagonal (n-l), bs (rr c n) l * (Y (bs (rr c n)) (trunc w' ⌊ε*n⌋₊) x.1 *
          Y (bs (rr c n)) (big w' ⌊ε*n⌋₊) x.2) ≤ Real.exp (-(n*Real.log n) + n*(f-δ0+3*η)) := by
        rintro ⟨i, j⟩ hij
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
        simp only at hij ⊢
        have b1 := h1 ⌊ε*n⌋₊ (Nat.floor_le (by positivity)) i (by omega)
        have b2 := h2 j (by omega)
        have b3 := h3 l hl1 (by rw [one_mul]; exact_mod_cast (show l ≤ n by omega))
        have y1 := Y_nonneg hbn (trunc_nonneg hw'.le ⌊ε*n⌋₊) i
        have y2 := Y_nonneg hbn (big_nonneg hw'.le ⌊ε*n⌋₊) j
        refine (mul_le_mul b3 (mul_le_mul b1 b2 y2 (Real.exp_pos _).le) (mul_nonneg y1 y2) (Real.exp_pos _).le).trans ?_
        rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
        have hijn : (i:ℝ) + j + l = n := by exact_mod_cast (show i + j + l = n by omega)
        have hi : (i:ℝ)/n = 1 - (l:ℝ)/n - (j:ℝ)/n := by field_simp; linarith
        have hmem : ((l:ℝ)/n, (j:ℝ)/n) ∈ S := by
          refine ⟨⟨hlD, by positivity, ?_⟩, ?_⟩
          · rw [div_le_one hn0]; exact_mod_cast (show j ≤ n by omega)
          · show (l:ℝ)/n + (j:ℝ)/n ≤ 1
            have : (0:ℝ) ≤ (i:ℝ)/n := by positivity
            linarith
        have hP := hgap _ hmem
        unfold Psi at hP
        simp only at hP
        rw [← hi] at hP
        have hP' := mul_le_mul_of_nonneg_left hP hn0.le
        have hlog : (n:ℝ)*Real.log n = i * Real.log n + j*Real.log n + l*Real.log n := by rw [← hijn]; ring
        rw [hlog]
        linarith
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul]
      gcongr
      exact_mod_cast (show n - l + 1 ≤ n + 1 by omega)
    · rw [Finset.filter_eq_empty_iff.2, Finset.sum_empty]
      · positivity
      · intro A hA h
        rw [Finset.mem_filter, h] at hA
        exact hlD hA.2
  rw [← Finset.sum_fiberwise_of_maps_to (s := (Es n).filter (fun A => (lar A : ℝ)/n ∈ Dd)) (t := range (n+1)) (g := lar)
    (fun A _ => mem_range.2 (Nat.lt_succ_of_le (lar_le_n A)))]
  refine (Finset.sum_le_sum key).trans ?_
  rw [Finset.sum_const, card_range, nsmul_eq_mul]
  have l1 := h5 (n+1) (by push_cast; linarith)
  have l2 : ((n+1:ℕ):ℝ) * w' * ((n+1:ℕ):ℝ) ≤ Real.exp (n*(2*η)) := by
    rw [← Real.log_le_iff_le_exp (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)]
    linarith
  unfold nrm
  calc _ = n.factorial * ((((n+1:ℕ):ℝ) * w' * ((n+1:ℕ):ℝ)) * Real.exp (-(n*Real.log n) + n*(f-δ0+3*η))) := by
        push_cast; ring
    _ ≤ n.factorial * (Real.exp (n*(2*η)) * Real.exp (-(n*Real.log n) + n*(f-δ0+3*η))) := by gcongr
    _ = n.factorial * (Real.exp (-(n*Real.log n)) * Real.exp (n*(2*η) + n*(f-δ0+3*η))) := by
        rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    _ ≤ _ := by
        rw [mul_assoc]
        gcongr
        have : n*(2*η) + n*(f-δ0+3*η) = n*(f-δ0+5*η) := by ring
        rw [this]
        gcongr
        rw [hη]; linarith

/-- upper bound for configurations without large part -/
lemma U2 {c w w' f : ℝ} (hc : 0 < c) (hw : 0 < w) (hw' : 0 < w')
    (hf : Psi c w w' (0,0) < f) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ ε0 : ℝ, 0 < ε0 ∧ ∀ ε, 0 < ε → ε ≤ ε0 → ∀ᶠ n : ℕ in atTop, c < n ∧
      ∑ A ∈ (Es n).filter (fun A => (lar A : ℝ)/n ≤ ε), wt c w' A ≤ nrm n * Real.exp (n*(f-δ)) := by
  set δ := (f - Psi c w w' (0,0))/2 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  obtain ⟨ε0, hε0, H1⟩ := Ys_ub' hc hw hw' hδ0
  refine ⟨δ, hδ0, ε0, hε0, fun ε hε hε1 => ?_⟩
  filter_upwards [H1 ε hε hε1] with n h1
  obtain ⟨hcn, h1⟩ := h1
  have hn0 : (0:ℝ) < n := hc.trans hcn
  refine ⟨hcn, ?_⟩
  have e1 : (Es n).filter (fun A => (lar A : ℝ)/n ≤ ε) =
      (E (univ : Finset (Fin n))).powerset.filter (fun A => lar A ≤ ⌊ε*n⌋₊) := by
    apply Finset.filter_congr
    intro A _
    rw [div_le_iff₀ hn0, Nat.le_floor_iff (by positivity)]
  rw [e1, sum_lar_le c hw'.le]
  have := h1 ⌊ε*n⌋₊ (Nat.floor_le (by positivity)) n le_rfl
  unfold nrm
  rw [mul_assoc, ← Real.exp_add]
  gcongr
  refine this.trans (Real.exp_le_exp.2 ?_)
  have : f - δ = Psi c w w' (0,0) + δ := by rw [hδ]; ring
  rw [this]
  unfold Psi
  rw [div_self hn0.ne']
  simp [gg_zero]

end events
end Stp

namespace Stp
section lower

lemma Y_big_zero (b : ℕ → ℝ) (w : ℝ) (l : ℕ) {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ l) : Y b (big w l) j = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j-1, by omega⟩
  rw [Y, div_eq_zero_iff]; left
  apply Finset.sum_eq_zero
  intro k _
  have : big w l (k+1) = 0 := by unfold big; rw [if_neg (by omega)]
  rw [this]; ring

lemma yy_eq (c θ : ℝ) : yy c θ = AA c θ - θ * hh c θ := by unfold yy AA hh; ring

/-- strict inequality below criticality -/
lemma yy_gap {c μ α : ℝ} (hc : 0 < c) (hα : 0 < α) (hμ : α ≤ μ) (hμ1 : μ < 1/c) :
    gg c α + yy c (μ-α) < yy c μ := by
  have hcμ : c * μ < 1 := by rw [lt_div_iff₀ hc] at hμ1; linarith
  have h1 : Real.exp (-c*α) < 1 := by rw [Real.exp_lt_one_iff]; nlinarith
  rcases hμ.eq_or_lt with rfl | h
  · have h2 : Real.log (1 - Real.exp (-c*α)) < 0 := Real.log_neg (by linarith) (by linarith [Real.exp_pos (-c*α)])
    have h0 : yy c (α-α) = 0 := by simp [yy]
    rw [h0]
    unfold gg yy
    rw [Real.log_div (by linarith) hα.ne']
    nlinarith [mul_neg_of_pos_of_neg hα h2]
  · have := (gg_le hc hα (show 0 < μ - α by linarith)).2
    rw [show μ - α + α = μ by ring] at this
    have h2 : 1 - c*α < Real.exp (-c*α) := by
      have := Real.add_one_lt_exp (show -c*α ≠ 0 by nlinarith [mul_pos hc hα]); linarith
    have hne : μ - α ≠ μ * Real.exp (-c*α) := by
      intro h3
      have h4 : μ * (1-c*α) < μ * Real.exp (-c*α) := by gcongr; linarith
      nlinarith
    linarith [this hne]

/-- step A : weight one, subcritical mass -/
lemma LB_one {c : ℝ} (hc : 0 < c) {θ ε η : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1/c) (hε : 0 < ε) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, c < n ∧ ∀ m : ℕ, θ/2 ≤ (m:ℝ)/n → (m:ℝ)/n ≤ θ →
      Real.exp (-(m*Real.log n) + n*(yy c (m/n) - η)) ≤ Y (bs (rr c n)) (trunc 1 ⌊ε*n⌋₊) m := by
  -- ε may be decreased
  have gap : ∀ ε, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ μ α, θ/2 ≤ μ → μ ≤ θ → ε ≤ α → α ≤ μ →
      gg c α + yy c (μ-α) ≤ yy c μ - δ := by
    intro ε hε
    set S : Set (ℝ × ℝ) := (Set.Icc (θ/2) θ ×ˢ Set.Icc ε θ) ∩ {x | x.2 ≤ x.1} with hS
    have hSc : IsCompact S := (isCompact_Icc.prod isCompact_Icc).inter_right (isClosed_le (by fun_prop) (by fun_prop))
    have cont : ContinuousOn (fun x : ℝ × ℝ => gg c x.2 + yy c (x.1-x.2) - yy c x.1) S := by
      have h1 : ContinuousOn (fun x : ℝ × ℝ => gg c x.2) S :=
        (gg_cont hc).comp continuousOn_snd (fun x hx => hε.le.trans hx.1.2.1)
      have := yy_cont c
      exact (h1.add (by fun_prop)).sub (by fun_prop)
    rcases S.eq_empty_or_nonempty with h | h
    · refine ⟨1, one_pos, fun μ α h1 h2 h3 h4 => ?_⟩
      have : (μ, α) ∈ S := ⟨⟨⟨h1, h2⟩, ⟨h3, h4.trans h2⟩⟩, h4⟩
      rw [h] at this; exact absurd this (Set.notMem_empty _)
    · obtain ⟨x0, hx0, hmax⟩ := hSc.exists_isMaxOn h cont
      refine ⟨-(gg c x0.2 + yy c (x0.1-x0.2) - yy c x0.1), ?_, fun μ α h1 h2 h3 h4 => ?_⟩
      · have := yy_gap hc (hε.trans_le hx0.1.2.1) hx0.2 (hx0.1.1.2.trans_lt hθ1)
        linarith
      · have := hmax (show (μ, α) ∈ S from ⟨⟨⟨h1, h2⟩, ⟨h3, h4.trans h2⟩⟩, h4⟩)
        simp only [Set.mem_ofPred_eq] at this
        linarith
  obtain ⟨ε0, hε0, δ, hδ, H1, hεε⟩ : ∃ ε' : ℝ, 0 < ε' ∧ ∃ δ : ℝ, 0 < δ ∧ (∀ μ α, θ/2 ≤ μ → μ ≤ θ → ε' ≤ α → α ≤ μ →
      gg c α + yy c (μ-α) ≤ yy c μ - δ) ∧ ε' = ε := by
    obtain ⟨δ, h1, h2⟩ := gap ε hε
    exact ⟨ε, hε, δ, h1, h2, rfl⟩
  subst hεε
  -- upper bound for the small part by weight one in total
  set η' := min (δ/8) (η/2) with hη'
  have hη'0 : 0 < η' := lt_min (by positivity) (by positivity)
  have hC0 : 0 < 1/c := by positivity
  filter_upwards [Yl_ubC hc one_pos hε0 hη'0 hC0, Y1_log hc (C := 1/c) hC0 hη'0,
    log_small (C := 1/c+1) (δ := δ/8) (by positivity) (by positivity), const_small 1 (δ := 1) one_pos,
    const_small (Real.log 2) (δ := δ/8) (by positivity), const_small (Real.log 2) (δ := η/2) (by positivity)]
    with n h1 h2 h3 h4 h5 h6
  obtain ⟨hcn, h1⟩ := h1
  have h2 := h2.2
  have hn0 : (0:ℝ) < n := hc.trans hcn
  refine ⟨hcn, fun m hm1 hm2 => ?_⟩
  have hbn := bs_nonneg (rr_nonneg hc hcn)
  have hmn : (m:ℝ) ≤ 1/c * n := by
    have := hm2.trans hθ1.le
    rwa [div_le_iff₀ hn0] at this
  obtain ⟨p1, y1⟩ := h2 m hmn
  rw [abs_le] at y1
  have low : Real.exp (-(m*Real.log n) + n*(yy c (m/n) - η')) ≤ Y (bs (rr c n)) (fun _ => 1) m := by
    rw [← Real.le_log_iff_exp_le p1]; linarith
  have spl := Y_split (bs (rr c n)) 1 ⌊ε0*n⌋₊ m
  rw [← Finset.add_sum_erase _ _ (show (m,0) ∈ antidiagonal m by simp)] at spl
  simp only [Y_zero, mul_one] at spl
  have rest : ∑ x ∈ (antidiagonal m).erase (m,0), Y (bs (rr c n)) (trunc 1 ⌊ε0*n⌋₊) x.1 * Y (bs (rr c n)) (big 1 ⌊ε0*n⌋₊) x.2
      ≤ (m+1:ℕ) * Real.exp (-(m*Real.log n) + n*(yy c (m/n) - δ + 2*η')) := by
    have ht : ∀ x ∈ (antidiagonal m).erase (m,0), Y (bs (rr c n)) (trunc 1 ⌊ε0*n⌋₊) x.1 * Y (bs (rr c n)) (big 1 ⌊ε0*n⌋₊) x.2
        ≤ Real.exp (-(m*Real.log n) + n*(yy c (m/n) - δ + 2*η')) := by
      rintro ⟨i, j⟩ hij
      rw [Finset.mem_erase, Finset.HasAntidiagonal.mem_antidiagonal] at hij
      obtain ⟨hne, hij⟩ := hij
      simp only at hij ⊢
      have hj0 : 1 ≤ j := by
        by_contra h
        apply hne
        have : j = 0 := by omega
        subst this; simp at hij; rw [hij]
      by_cases hjl : j ≤ ⌊ε0*n⌋₊
      · rw [Y_big_zero _ _ _ hj0 hjl, mul_zero]; positivity
      · have hj : ε0 * n < j := Nat.lt_of_floor_lt (by omega)
        have hjm : (j:ℝ) ≤ m := by exact_mod_cast (show j ≤ m by omega)
        have hin : (i:ℝ) ≤ m := by exact_mod_cast (show i ≤ m by omega)
        have a1 := h1 j (by linarith)
        obtain ⟨p2, y2⟩ := h2 i (by linarith)
        rw [abs_le] at y2
        have a2 : Y (bs (rr c n)) (trunc 1 ⌊ε0*n⌋₊) i ≤ Real.exp (-(i*Real.log n) + n*(yy c (i/n) + η')) := by
          refine (Y_mono (ψ := fun _ => 1) hbn (trunc_nonneg zero_le_one _) (fun k => by unfold trunc; split_ifs <;> simp) i).trans ?_
          rw [← Real.log_le_iff_le_exp p2]; linarith
        have y3 := Y_nonneg hbn (big_nonneg (zero_le_one) ⌊ε0*n⌋₊) j
        refine (mul_le_mul a2 a1 y3 (Real.exp_pos _).le).trans ?_
        rw [← Real.exp_add, Real.exp_le_exp]
        have hijm : (i:ℝ) + j = m := by exact_mod_cast hij
        have hi : (i:ℝ)/n = m/n - j/n := by field_simp; linarith
        have hg := H1 (m/n) (j/n) hm1 hm2 (by rw [le_div_iff₀ hn0]; exact hj.le)
          (by gcongr)
        rw [← hi] at hg
        have hg' := mul_le_mul_of_nonneg_left hg hn0.le
        rw [← hijm] at hg' ⊢
        linarith
    refine (Finset.sum_le_sum ht).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    gcongr
    calc _ ≤ (antidiagonal m).card := Finset.card_erase_le
      _ = m + 1 := Finset.Nat.card_antidiagonal m
  have half : (m+1:ℕ) * Real.exp (-(m*Real.log n) + n*(yy c (m/n) - δ + 2*η')) ≤
      1/2 * Real.exp (-(m*Real.log n) + n*(yy c (m/n) - η')) := by
    have a1 : ((m+1:ℕ):ℝ) ≤ Real.exp (δ/8*n) := by
      rw [← Real.log_le_iff_le_exp (by positivity)]; exact h3 _ (by push_cast; linarith)
    have a2 : Real.exp (-(δ/8*n)) ≤ 1/2 := by
      rw [← Real.exp_log (show (0:ℝ) < 1/2 by norm_num), Real.exp_le_exp, Real.log_div one_ne_zero two_ne_zero, Real.log_one]
      linarith
    have a3 : η' ≤ δ/8 := min_le_left _ _
    have a4 : n*η' ≤ n*(δ/8) := by gcongr
    have a5 : 0 < n*δ := by positivity
    calc _ ≤ Real.exp (δ/8*n) * Real.exp (-(m*Real.log n) + n*(yy c (m/n) - δ + 2*η')) := by gcongr
      _ ≤ Real.exp (-(δ/8*n)) * Real.exp (-(m*Real.log n) + n*(yy c (m/n) - η')) := by
          rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
          linarith
      _ ≤ _ := by gcongr
  have fin : 1/2 * Real.exp (-(m*Real.log n) + n*(yy c (m/n) - η')) ≤ Y (bs (rr c n)) (trunc 1 ⌊ε0*n⌋₊) m := by
    linarith
  refine le_trans ?_ fin
  have a2 : Real.exp (-(η/2*n)) ≤ 1/2 := by
    rw [← Real.exp_log (show (0:ℝ) < 1/2 by norm_num), Real.exp_le_exp, Real.log_div one_ne_zero two_ne_zero, Real.log_one]
    linarith
  have a3 : η' ≤ η/2 := min_le_right _ _
  have a4 : n*η' ≤ n*(η/2) := by gcongr
  calc _ ≤ Real.exp (-(η/2*n)) * Real.exp (-(m*Real.log n) + n*(yy c (m/n) - η')) := by
        rw [← Real.exp_add, Real.exp_le_exp]; linarith
    _ ≤ _ := by gcongr

/-- lower bound property for weight w -/
def LBs (c w : ℝ) : Prop := ∀ θ ε η : ℝ, 0 < θ → θ < 1/c → 0 < ε → 0 < η → ∀ᶠ n : ℕ in atTop, c < n ∧
  ∃ i : ℕ, i ≤ (w*θ+η) * n ∧ (w*θ-η) * n ≤ i ∧
    Real.exp (-(i*Real.log n) + n*(w*AA c θ - (i/n)*hh c θ - η)) ≤ Y (bs (rr c n)) (trunc w ⌊ε*n⌋₊) i

lemma trunc_add (u v : ℝ) (l : ℕ) : trunc (u+v) l = fun k => trunc u l k + trunc v l k := by
  funext k; unfold trunc; split_ifs <;> simp

lemma LBs_add {c u v : ℝ} (hc : 0 < c) (hu : 0 < u) (hv : 0 < v) (h1 : LBs c u) (h2 : LBs c v) : LBs c (u+v) := by
  intro θ ε η hθ hθ1 hε hη
  filter_upwards [h1 θ ε (η/2) hθ hθ1 hε (by positivity), h2 θ ε (η/2) hθ hθ1 hε (by positivity)] with n g1 g2
  obtain ⟨hcn, i, i1, i2, i3⟩ := g1
  obtain ⟨-, j, j1, j2, j3⟩ := g2
  have hn0 : (0:ℝ) < n := hc.trans hcn
  have hbn := bs_nonneg (rr_nonneg hc hcn)
  refine ⟨hcn, i+j, by push_cast; linarith, by push_cast; linarith, ?_⟩
  rw [trunc_add, Y_conv]
  refine le_trans ?_ (Finset.single_le_sum (f := fun x : ℕ × ℕ => Y (bs (rr c n)) (trunc u ⌊ε*n⌋₊) x.1 * Y (bs (rr c n)) (trunc v ⌊ε*n⌋₊) x.2)
    (fun x _ => mul_nonneg (Y_nonneg hbn (trunc_nonneg hu.le _) _) (Y_nonneg hbn (trunc_nonneg hv.le _) _))
    (show (i,j) ∈ antidiagonal (i+j) by simp))
  refine le_trans (le_of_eq ?_) (mul_le_mul i3 j3 (Real.exp_pos _).le (Y_nonneg hbn (trunc_nonneg hu.le _) _))
  rw [← Real.exp_add]; congr 1; push_cast; ring

/-- a better parameter exists when the mass is off -/
lemma better {c q θ β : ℝ} (hc : 0 < c) (hθ : 0 < θ) (hθ1 : θ < 1/c) :
    (q*θ < β → ∃ θ', θ < θ' ∧ θ' < 1/c ∧ q*AA c θ' - β*hh c θ' < q*AA c θ - β*hh c θ) ∧
    (β < q*θ → ∃ θ', 0 < θ' ∧ θ' < θ ∧ q*AA c θ' - β*hh c θ' < q*AA c θ - β*hh c θ) := by
  set F : ℝ → ℝ := fun s => q*AA c s - β*hh c s with hF
  have hcθ : 0 < 1 - c*θ := by rw [lt_div_iff₀ hc] at hθ1; linarith
  have d : HasDerivAt F ((1-c*θ)*(q-β/θ)) θ := by
    have h1 : HasDerivAt (AA c) (1-c*θ) θ := by
      unfold AA
      refine ((hasDerivAt_id θ).sub ((((hasDerivAt_id θ).pow 2).const_mul c).div_const 2)).congr_deriv ?_
      simp; ring
    have h2 : HasDerivAt (hh c) (1/θ-c) θ := by
      unfold hh
      refine ((Real.hasDerivAt_log hθ.ne').sub ((hasDerivAt_id θ).const_mul c)).congr_deriv ?_
      simp
    refine ((h1.const_mul q).sub (h2.const_mul β)).congr_deriv ?_
    field_simp
  have sl := hasDerivAt_iff_tendsto_slope.1 d
  constructor
  · intro h
    have hneg : (1-c*θ)*(q-β/θ) < 0 := by
      apply mul_neg_of_pos_of_neg hcθ
      rw [sub_neg, lt_div_iff₀ hθ]; exact h
    have e1 := (sl.eventually (gt_mem_nhds hneg)).filter_mono (nhdsWithin_mono θ (fun x (hx : θ < x) => hx.ne') : 𝓝[>] θ ≤ 𝓝[≠] θ)
    have e2 : ∀ᶠ x in 𝓝[>] θ, x < 1/c := (gt_mem_nhds hθ1).filter_mono nhdsWithin_le_nhds
    obtain ⟨x, hx1, hx2, hx3⟩ := (e1.and (e2.and self_mem_nhdsWithin)).exists
    have hx3 : θ < x := hx3
    refine ⟨x, hx3, hx2, ?_⟩
    rw [slope_def_field, div_neg_iff] at hx1
    rcases hx1 with hx1 | hx1
    · linarith [hx1.2]
    · linarith [hx1.1]
  · intro h
    have hpos : 0 < (1-c*θ)*(q-β/θ) := by
      apply mul_pos hcθ
      rw [sub_pos, div_lt_iff₀ hθ]; exact h
    have e1 := (sl.eventually (lt_mem_nhds hpos)).filter_mono (nhdsWithin_mono θ (fun x (hx : x < θ) => hx.ne) : 𝓝[<] θ ≤ 𝓝[≠] θ)
    have e2 : ∀ᶠ x in 𝓝[<] θ, 0 < x := (lt_mem_nhds hθ).filter_mono nhdsWithin_le_nhds
    obtain ⟨x, hx1, hx2, hx3⟩ := (e1.and (e2.and self_mem_nhdsWithin)).exists
    have hx3 : x < θ := hx3
    refine ⟨x, hx2, hx3, ?_⟩
    rw [slope_def_field, div_pos_iff] at hx1
    rcases hx1 with hx1 | hx1
    · linarith [hx1.2]
    · linarith [hx1.1]

end lower
end Stp

namespace Stp
section lower2

lemma LBs_one {c : ℝ} (hc : 0 < c) : LBs c 1 := by
  intro θ ε η hθ hθ1 hε hη
  have c1 : Continuous (fun β : ℝ => yy c β + β * hh c θ) := by
    have := yy_cont c
    fun_prop
  obtain ⟨δ, hδ, c2⟩ := Metric.continuous_iff.1 c1 θ (η/2) (by positivity)
  have hC0 : 0 < 1/c := by positivity
  filter_upwards [LB_one hc hθ hθ1 hε (show 0 < η/2 by positivity), const_small 1 (δ := min (δ/2) (min η (θ/2))) (by positivity)]
    with n h1 h2
  obtain ⟨hcn, h1⟩ := h1
  have hn0 : (0:ℝ) < n := hc.trans hcn
  have g1 : 1 ≤ δ/2*n := h2.trans (by gcongr; exact min_le_left _ _)
  have g2 : 1 ≤ η*n := h2.trans (by gcongr; exact (min_le_right _ _).trans (min_le_left _ _))
  have g3 : 1 ≤ θ/2*n := h2.trans (by gcongr; exact (min_le_right _ _).trans (min_le_right _ _))
  set m := ⌊θ*n⌋₊ with hm
  have m1 : (m:ℝ) ≤ θ*n := Nat.floor_le (by positivity)
  have m2 : θ*n < m + 1 := Nat.lt_floor_add_one _
  have m3 : (m:ℝ)/n ≤ θ := by rw [div_le_iff₀ hn0]; exact m1
  have m4 : θ - δ < (m:ℝ)/n := by rw [lt_div_iff₀ hn0]; nlinarith
  refine ⟨hcn, m, by nlinarith, by nlinarith, ?_⟩
  refine le_trans (Real.exp_le_exp.2 ?_) (h1 m (by rw [le_div_iff₀ hn0]; linarith) m3)
  have := c2 (m/n) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  rw [Real.dist_eq, abs_lt] at this
  have h3 := yy_eq c θ
  have : 1 * AA c θ - (m/n)*hh c θ - η ≤ yy c (m/n) - η/2 := by linarith
  have := mul_le_mul_of_nonneg_left this hn0.le
  linarith

lemma LBs_lt {c q : ℝ} (hc : 0 < c) (hq : 0 < q) (hq1 : q < 1) : LBs c q := by
  intro θ ε η hθ hθ1 hε hη
  have hp : 0 < 1 - q := by linarith
  obtain ⟨θ1, a1, a2, a3⟩ := (better (q := q) (β := q*θ+η) hc hθ hθ1).1 (by linarith)
  obtain ⟨θ2, b1, b2, b3⟩ := (better (q := q) (β := q*θ-η) hc hθ hθ1).2 (by linarith)
  have mono : ∀ s t, 0 < s → s < t → t < 1/c → hh c s < hh c t := by
    intro s t hs hst ht
    have hct : c * t < 1 := by rw [lt_div_iff₀ hc] at ht; linarith
    have h1 := Real.one_sub_inv_le_log_of_pos (show 0 < t/s by exact div_pos (by linarith) hs)
    rw [Real.log_div (by linarith) hs.ne', inv_div] at h1
    unfold hh
    have h2 : c*(t-s) < 1 - s/t := by
      have ht0 : 0 < t := by linarith
      rw [show 1 - s/t = (t-s)/t by field_simp, lt_div_iff₀ ht0]
      nlinarith
    linarith
  have hh1 := mono θ θ1 hθ a1 a2
  have hh2 := mono θ2 θ b1 b2 hθ1
  set δ := min (q*AA c θ - (q*θ+η)*hh c θ - (q*AA c θ1 - (q*θ+η)*hh c θ1))
    (q*AA c θ - (q*θ-η)*hh c θ - (q*AA c θ2 - (q*θ-η)*hh c θ2)) with hδ
  have hδ0 : 0 < δ := lt_min (by linarith) (by linarith)
  have hC0 : 0 < 1/c + η := by positivity
  set η' := min δ η / 8 with hη'
  have hη'0 : 0 < η' := by positivity
  have hη'1 : 8*η' ≤ δ := by rw [hη']; linarith [min_le_left δ η]
  have hη'2 : 8*η' ≤ η := by rw [hη']; linarith [min_le_right δ η]
  obtain ⟨ε0, hε0, H⟩ := Ys_ub hc (W := 1) (C := 1/c+η) one_pos hC0 hη'0
  set ε' := min ε ε0 with hε'
  have hε'0 : 0 < ε' := lt_min hε hε0
  filter_upwards [LBs_one hc θ ε' η' hθ hθ1 hε'0 hη'0, H ε' hε'0 (min_le_right _ _),
    log_small (C := 1/c+η+1) (δ := η') (by positivity) hη'0, const_small 1 (δ := 1) one_pos] with n h1 h2 h3 h4
  obtain ⟨hcn, h2⟩ := h2
  have hn0 : (0:ℝ) < n := hc.trans hcn
  have hbn := bs_nonneg (rr_nonneg hc hcn)
  obtain ⟨-, m, m1, m2, m3⟩ := h1
  have hmC : (m:ℝ) ≤ (1/c+η)*n := by
    refine m1.trans ?_
    gcongr
    · linarith
    · linarith
  have spl : Y (bs (rr c n)) (trunc 1 ⌊ε'*n⌋₊) m = ∑ x ∈ antidiagonal m,
      Y (bs (rr c n)) (trunc q ⌊ε'*n⌋₊) x.1 * Y (bs (rr c n)) (trunc (1-q) ⌊ε'*n⌋₊) x.2 := by
    rw [← Y_conv, ← trunc_add]; congr 2; ring
  obtain ⟨⟨i, j⟩, hij, hmax⟩ := Finset.exists_max_image (antidiagonal m) (fun x =>
      Y (bs (rr c n)) (trunc q ⌊ε'*n⌋₊) x.1 * Y (bs (rr c n)) (trunc (1-q) ⌊ε'*n⌋₊) x.2) ⟨(m,0), by simp⟩
  have hs := Finset.sum_le_card_nsmul _ _ _ hmax
  rw [← spl, Finset.Nat.card_antidiagonal, nsmul_eq_mul] at hs
  simp only at hs
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
  simp only at hij
  have hijm : (i:ℝ) + j = m := by exact_mod_cast hij
  have hi0 : (0:ℝ) ≤ i := by positivity
  have hj0 : (0:ℝ) ≤ j := by positivity
  have hfl : (⌊ε'*n⌋₊:ℝ) ≤ ε' * n := Nat.floor_le (by positivity)
  have uj := h2 _ hfl (1-q) hp.le (by linarith) j (by linarith) θ hθ hθ1.le
  have yi0 := Y_nonneg hbn (trunc_nonneg hq.le ⌊ε'*n⌋₊) i
  have hm1 : ((m+1:ℕ):ℝ) ≤ Real.exp (η'*n) := by
    rw [← Real.log_le_iff_le_exp (by positivity)]
    apply h3; push_cast; linarith
  set Yi := Y (bs (rr c n)) (trunc q ⌊ε'*n⌋₊) i with hYi
  have low : Real.exp (-(i*Real.log n) + n*(q*AA c θ - (i/n)*hh c θ - 3*η')) ≤ Yi := by
    have e1 := m3.trans (hs.trans (mul_le_mul hm1 (mul_le_mul_of_nonneg_left uj yi0)
      (mul_nonneg yi0 (Y_nonneg hbn (trunc_nonneg hp.le _) _)) (Real.exp_pos _).le))
    have e2 : Real.exp (η'*n) * (Yi * Real.exp (-(j*Real.log n) + n*((1-q)*AA c θ - j/n*hh c θ + η'))) =
        Yi * Real.exp (η'*n + (-(j*Real.log n) + n*((1-q)*AA c θ - j/n*hh c θ + η'))) := by
      rw [Real.exp_add (η'*n)]; ring
    rw [e2, ← div_le_iff₀ (Real.exp_pos _), ← Real.exp_sub] at e1
    refine le_trans (Real.exp_le_exp.2 (le_of_eq ?_)) e1
    rw [← hijm]
    field_simp; ring
  have cmp : ∀ t, 0 < t → t ≤ 1/c → q*AA c θ - (i/n)*hh c θ - 3*η' ≤ q*AA c t - (i/n)*hh c t + η' := by
    intro t ht ht1
    have ui := h2 _ hfl q hq.le hq1.le i (by linarith) t ht ht1
    have := Real.exp_le_exp.1 (low.trans ui)
    have := (add_le_add_iff_left _).1 this
    exact le_of_mul_le_mul_left this hn0
  have hδ1 : δ ≤ _ := min_le_left _ _
  have hδ2 : δ ≤ _ := min_le_right _ _
  refine ⟨hcn, i, ?_, ?_, ?_⟩
  · by_contra hcon
    push Not at hcon
    have hi : q*θ+η ≤ (i:ℝ)/n := by rw [le_div_iff₀ hn0]; exact hcon.le
    have := cmp θ1 (hθ.trans a1) a2.le
    have := mul_le_mul_of_nonneg_right hi (show 0 ≤ hh c θ1 - hh c θ by linarith)
    linarith
  · by_contra hcon
    push Not at hcon
    have hi : (i:ℝ)/n ≤ q*θ-η := by rw [div_le_iff₀ hn0]; exact hcon.le
    have := cmp θ2 b1 (b2.le.trans hθ1.le)
    have := mul_le_mul_of_nonneg_right hi (show 0 ≤ hh c θ - hh c θ2 by linarith)
    linarith
  · have mon : Yi ≤ Y (bs (rr c n)) (trunc q ⌊ε*n⌋₊) i := by
      apply Y_mono hbn (trunc_nonneg hq.le _)
      intro k
      have : ⌊ε'*n⌋₊ ≤ ⌊ε*n⌋₊ := Nat.floor_le_floor (by gcongr; exact min_le_left _ _)
      unfold trunc
      split_ifs with g1 g2
      · exact le_rfl
      · omega
      · exact hq.le
      · exact le_rfl
    refine le_trans (Real.exp_le_exp.2 ?_) (low.trans mon)
    gcongr
    linarith

lemma LBs_all {c : ℝ} (hc : 0 < c) {w : ℝ} (hw : 0 < w) : LBs c w := by
  have : ∀ N : ℕ, ∀ w : ℝ, 0 < w → w ≤ N → LBs c w := by
    intro N
    induction N with
    | zero => intro w h1 h2; simp at h2; linarith
    | succ N ih =>
      intro w h1 h2
      rcases lt_trichotomy w 1 with h | h | h
      · exact LBs_lt hc h1 h
      · rw [h]; exact LBs_one hc
      · have := LBs_add hc one_pos (show 0 < w - 1 by linarith) (LBs_one hc)
          (ih (w-1) (by linarith) (by push_cast at h2; linarith))
        rwa [show 1 + (w-1) = w by ring] at this
  obtain ⟨N, hN⟩ := exists_nat_ge w
  exact this N w hw hN

lemma Y_steps {c w : ℝ} {n l : ℕ} (hc : 0 < c) (hcn : c < n) (hw : 0 < w) (hl : 1 ≤ l) (i d : ℕ) (h : i + d ≤ n) :
    (w/n)^d * Y (bs (rr c n)) (trunc w l) i ≤ Y (bs (rr c n)) (trunc w l) (i+d) := by
  have hn0 : (0:ℝ) < n := hc.trans hcn
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 := ih (by omega)
    have h2 := Y_step (rr_nonneg hc hcn) (trunc_nonneg hw.le l) (i+d)
    have e : trunc w l 1 = w := by unfold trunc; rw [if_pos hl]
    rw [e] at h2
    have y1 := Y_nonneg (bs_nonneg (rr_nonneg hc hcn)) (trunc_nonneg hw.le l) (i+d+1)
    have h3 : (((i+d:ℕ):ℝ)+1) * Y (bs (rr c n)) (trunc w l) (i+d+1) ≤ n * Y (bs (rr c n)) (trunc w l) (i+d+1) := by
      gcongr; exact_mod_cast (show i+d+1 ≤ n by omega)
    have h4 : w/n * Y (bs (rr c n)) (trunc w l) (i+d) ≤ Y (bs (rr c n)) (trunc w l) (i+d+1) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hn0]; linarith
    calc _ = w/n * ((w/n)^d * Y (bs (rr c n)) (trunc w l) i) := by rw [pow_succ]; ring
      _ ≤ w/n * Y (bs (rr c n)) (trunc w l) (i+d) := by gcongr
      _ ≤ _ := h4

/-- lower bound at a prescribed mass, up to criticality -/
lemma LB_exact {c w θ0 ε η : ℝ} (hc : 0 < c) (hw : 0 < w) (hθ0 : 0 < θ0) (hθ1 : θ0 ≤ 1/c) (hε : 0 < ε) (hη : 0 < η) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ n : ℕ in atTop, c < n ∧ ∀ m : ℕ, m ≤ n → |(m:ℝ)/n - w*θ0| ≤ ρ →
      Real.exp (-(m*Real.log n) + n*(w*AA c θ0 - (m/n)*hh c θ0 - η)) ≤ Y (bs (rr c n)) (trunc w ⌊ε*n⌋₊) m := by
  set K := |hh c θ0| + |Real.log w| + 1 with hK
  have hK0 : 0 < K := by positivity
  obtain ⟨θ, t1, t2, t3, t4, t5⟩ : ∃ θ, 0 < θ ∧ θ < θ0 ∧ w*|AA c θ - AA c θ0| < η/8 ∧ |hh c θ - hh c θ0| < η/8 ∧
      w*(θ0-θ)*K < η/8 := by
    have f1 : ContinuousAt (fun θ => w*|AA c θ - AA c θ0|) θ0 := by unfold AA; fun_prop
    have f2 : ContinuousAt (fun θ => |hh c θ - hh c θ0|) θ0 := by
      have : ContinuousAt (hh c) θ0 := (Real.continuousAt_log hθ0.ne').sub (by fun_prop)
      exact (this.sub continuousAt_const).abs
    have f3 : ContinuousAt (fun θ => w*(θ0-θ)*K) θ0 := by fun_prop
    have e1 := (f1.eventually (gt_mem_nhds (show (fun θ => w*|AA c θ - AA c θ0|) θ0 < η/8 by simp; positivity)))
    have e2 := (f2.eventually (gt_mem_nhds (show (fun θ => |hh c θ - hh c θ0|) θ0 < η/8 by simp; positivity)))
    have e3 := (f3.eventually (gt_mem_nhds (show (fun θ => w*(θ0-θ)*K) θ0 < η/8 by simp; positivity)))
    have e4 := lt_mem_nhds hθ0
    have e := ((e1.and (e2.and (e3.and e4))).filter_mono (nhdsWithin_le_nhds (s := Set.Iio θ0))).and self_mem_nhdsWithin
    obtain ⟨θ, ⟨h1, h2, h3, h4⟩, h5⟩ := e.exists
    exact ⟨θ, h4, h5, h1, h2, h3⟩
  set ρ := min (w*(θ0-θ)/2) (η/8) with hρ
  have hd : 0 < w*(θ0-θ) := mul_pos hw (by linarith)
  have hρ0 : 0 < ρ := lt_min (by positivity) (by positivity)
  refine ⟨ρ, hρ0, ?_⟩
  filter_upwards [LBs_all hc hw θ ε ρ t1 (by linarith) hε hρ0, const_small 1 hε] with n h1 h2
  obtain ⟨hcn, i, i1, i2, i3⟩ := h1
  have hn0 : (0:ℝ) < n := hc.trans hcn
  refine ⟨hcn, fun m hm hm1 => ?_⟩
  rw [abs_le] at hm1
  have hmn : (m:ℝ)/n ≤ 1 := by rw [div_le_one hn0]; exact_mod_cast hm
  have ρ1 : ρ ≤ w*(θ0-θ)/2 := min_le_left _ _
  have ρ2 : ρ ≤ η/8 := min_le_right _ _
  have j1 : (i:ℝ)/n ≤ w*θ+ρ := by rw [div_le_iff₀ hn0]; exact i1
  have j2 : w*θ-ρ ≤ (i:ℝ)/n := by rw [le_div_iff₀ hn0]; exact i2
  have him : (i:ℝ)/n ≤ m/n := by linarith
  have him' : i ≤ m := by
    have := (div_le_div_iff_of_pos_right hn0).1 him
    exact_mod_cast this
  obtain ⟨d, rfl⟩ : ∃ d, m = i + d := ⟨m - i, by omega⟩
  have hl : 1 ≤ ⌊ε*n⌋₊ := by rw [Nat.one_le_floor_iff]; exact h2
  refine le_trans ?_ (Y_steps hc hcn hw hl i d hm)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left i3 (by positivity))
  have e1 : (w/n)^d = Real.exp (d*(Real.log w - Real.log n)) := by
    rw [← Real.log_div hw.ne' hn0.ne', ← Real.log_pow, Real.exp_log (by positivity)]
  rw [e1, ← Real.exp_add, Real.exp_le_exp]
  have hdn : ((i+d:ℕ):ℝ)/n = i/n + d/n := by push_cast; ring
  rw [hdn] at hm1 hmn ⊢
  set x := (i:ℝ)/n with hx
  set y := (d:ℝ)/n with hy
  have hx0 : 0 ≤ x := by positivity
  have hy0 : 0 ≤ y := by positivity
  have hi : (i:ℝ) = n*x := by rw [hx]; field_simp
  have hdd : (d:ℝ) = n*y := by rw [hy]; field_simp
  have hy1 : y ≤ 2*(w*(θ0-θ)) := by linarith
  have hyK : y*K ≤ η/4 := by
    calc y*K ≤ 2*(w*(θ0-θ))*K := by gcongr
      _ ≤ _ := by linarith
  have q1 : y*hh c θ0 ≥ -(y*|hh c θ0|) := by
    have := mul_le_mul_of_nonneg_left (neg_abs_le (hh c θ0)) hy0; linarith
  have q2 : y*Real.log w ≥ -(y*|Real.log w|) := by
    have := mul_le_mul_of_nonneg_left (neg_abs_le (Real.log w)) hy0; linarith
  have q3 : w*(AA c θ - AA c θ0) ≥ -(w*|AA c θ - AA c θ0|) := by
    have := mul_le_mul_of_nonneg_left (neg_abs_le (AA c θ - AA c θ0)) hw.le; linarith
  have q4 : x*(hh c θ - hh c θ0) ≤ η/8 := by
    have h1 := le_abs_self (hh c θ - hh c θ0)
    have h2 := abs_nonneg (hh c θ - hh c θ0)
    have h3 : x ≤ 1 := by linarith
    calc _ ≤ x*|hh c θ - hh c θ0| := by gcongr
      _ ≤ 1*|hh c θ - hh c θ0| := by gcongr
      _ ≤ _ := by linarith
  have q5 : y*K = y*|hh c θ0| + y*|Real.log w| + y := by rw [hK]; ring
  have fin : w*AA c θ0 - (x+y)*hh c θ0 - η ≤ y*Real.log w + (w*AA c θ - x*hh c θ - ρ) := by linarith
  have := mul_le_mul_of_nonneg_left fin hn0.le
  push_cast
  rw [hi, hdd]
  linarith

end lower2
end Stp

namespace Stp
section giant

lemma choose_two_ge (m j : ℕ) (h : j ≤ m) : (m-j).choose 2 + j*(m-j) ≤ m.choose 2 := by
  induction j with
  | zero => simp
  | succ j ih =>
    have := ih (by omega)
    obtain ⟨i, hi⟩ : ∃ i, m - j = i + 1 := ⟨m-j-1, by omega⟩
    have h2 : m - (j+1) = i := by omega
    rw [hi, Nat.choose_succ_succ' i 1, Nat.choose_one_right] at this
    rw [h2]
    nlinarith

lemma Y1_ratio_up {c : ℝ} (hc : 0 < c) {n : ℕ} (hcn : c < n) {j l m : ℕ} (hj : j ≤ l) (hl : l ≤ m) :
    Y (bs (rr c n)) (fun _ => 1) (m-j) ≤ (m * (1-c/n)^(m-l))^j * Y (bs (rr c n)) (fun _ => 1) m := by
  have hn0 : (0:ℝ) < n := hc.trans hcn
  have h1x : 0 < 1 - c/n := by
    have : c/n < 1 := by rw [div_lt_one hn0]; exact hcn
    linarith
  have h1x' : 1 - c/n ≤ 1 := by have : 0 < c/n := by positivity
                                linarith
  have hr := one_add_rr h1x
  rw [Y_bs_one, Y_bs_one, hr]
  set z := 1 - c/n
  have e2 : (m.factorial : ℝ) ≤ (m:ℝ)^j * (m-j).factorial := by
    have h2 := Nat.factorial_mul_descFactorial (hj.trans hl)
    have h4 := Nat.descFactorial_le_pow m j
    have : m.factorial ≤ m^j * (m-j).factorial := by
      rw [← h2, mul_comm]; exact Nat.mul_le_mul_right _ h4
    exact_mod_cast this
  have hz : 1 ≤ z⁻¹ := (one_le_inv₀ h1x).2 h1x'
  have e3 : z⁻¹^((m-j).choose 2) ≤ z^(j*(m-l)) * z⁻¹^(m.choose 2) := by
    have h := pow_le_pow_right₀ hz (choose_two_ge m j (hj.trans hl))
    have h3 : j*(m-l) ≤ j*(m-j) := Nat.mul_le_mul_left _ (by omega)
    calc _ = (z*z⁻¹)^(j*(m-l)) * z⁻¹^((m-j).choose 2) := by rw [mul_inv_cancel₀ h1x.ne', one_pow, one_mul]
      _ = z^(j*(m-l)) * z⁻¹^((m-j).choose 2 + j*(m-l)) := by rw [pow_add, mul_pow]; ring
      _ ≤ z^(j*(m-l)) * z⁻¹^(m.choose 2) := by
          gcongr
          exact le_trans (by omega) (choose_two_ge m j (hj.trans hl))
  rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
  calc _ ≤ (z^(j*(m-l)) * z⁻¹^(m.choose 2)) * ((m:ℝ)^j * (m-j).factorial) := by gcongr
    _ = _ := by rw [mul_pow, ← pow_mul, mul_comm (m-l) j]; ring

lemma conc {c a b : ℝ} (hc : 0 < c) (ha : 0 < a) (hb : 0 < b) :
    a * (1 - Real.exp (-c*(a+b))) < (a+b) * (1 - Real.exp (-c*a)) := by
  have e1 : Real.exp (-c*(a+b)) = Real.exp (-c*a) * Real.exp (-c*b) := by rw [← Real.exp_add]; ring_nf
  have e2 : 1 - c*b < Real.exp (-c*b) := by
    have := Real.add_one_lt_exp (show -c*b ≠ 0 by nlinarith [mul_pos hc hb]); linarith
  have e3 : 1 + c*a ≤ Real.exp (c*a) := by have := Real.add_one_le_exp (c*a); linarith
  have e4 : Real.exp (-c*a) * Real.exp (c*a) = 1 := by rw [← Real.exp_add]; simp
  rw [e1]
  set u := Real.exp (-c*a)
  have hu : 0 < u := Real.exp_pos _
  have e5 : u * (1+c*a) ≤ 1 := by
    calc u * (1+c*a) ≤ u * Real.exp (c*a) := by gcongr
      _ = 1 := e4
  have e6 : a*u*(1-c*b) < a*u*Real.exp (-c*b) := by gcongr
  have e7 : b*(u * (1+c*a)) ≤ b*1 := by gcongr
  nlinarith

/-- location of the optimal split -/
lemma split_gap {c μ α a : ℝ} (hc : 0 < c) (hα : 0 < α) (hμ : μ * (1-Real.exp (-c*α)) = α) (ha : 0 < a) (haμ : a ≤ μ)
    (hne : a ≠ α) : gg c a + yy c (μ-a) < yy c μ := by
  have h1 : Real.exp (-c*a) < 1 := by rw [Real.exp_lt_one_iff]; nlinarith
  rcases haμ.eq_or_lt with rfl | h
  · have h2 : Real.log (1 - Real.exp (-c*a)) < 0 := Real.log_neg (by linarith) (by linarith [Real.exp_pos (-c*a)])
    have h0 : yy c (a-a) = 0 := by simp [yy]
    rw [h0]
    unfold gg yy
    rw [Real.log_div (by linarith) ha.ne']
    nlinarith [mul_neg_of_pos_of_neg ha h2]
  · have := (gg_le hc ha (show 0 < μ - a by linarith)).2
    rw [show μ - a + a = μ by ring] at this
    have hne : μ - a ≠ μ * Real.exp (-c*a) := by
      intro h3
      have hμ0 : 0 < μ := by linarith
      have h4 : μ * (1-Real.exp (-c*a)) = a := by linarith
      rcases lt_or_gt_of_ne hne with h5 | h5
      · have := conc hc ha (show 0 < α - a by linarith)
        rw [show a + (α-a) = α by ring] at this
        have := mul_lt_mul_of_pos_left this hμ0
        nlinarith
      · have := conc hc hα (show 0 < a - α by linarith)
        rw [show α + (a-α) = a by ring] at this
        have := mul_lt_mul_of_pos_left this hμ0
        nlinarith
    linarith [this hne]

lemma gg_le' {c a μ : ℝ} (hc : 0 < c) (ha : 0 < a) (haμ : a ≤ μ) : gg c a + yy c (μ-a) ≤ yy c μ := by
  rcases haμ.eq_or_lt with rfl | h
  · have h1 : Real.exp (-c*a) < 1 := by rw [Real.exp_lt_one_iff]; nlinarith
    have h2 : Real.log (1 - Real.exp (-c*a)) < 0 := Real.log_neg (by linarith) (by linarith [Real.exp_pos (-c*a)])
    have h0 : yy c (a-a) = 0 := by simp [yy]
    rw [h0]
    unfold gg yy
    rw [Real.log_div (by linarith) ha.ne']
    nlinarith [mul_neg_of_pos_of_neg ha h2]
  · have := (gg_le hc ha (show 0 < μ - a by linarith)).1
    rw [show μ - a + a = μ by ring] at this
    linarith

set_option maxHeartbeats 1600000 in
lemma giant {c α ρ η : ℝ} (hc : 0 < c) (hα : 0 < α) (hρ : 0 < ρ) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, c < n ∧ ∃ k : ℕ, |(k:ℝ)/n - α| ≤ ρ ∧
      Real.exp (-(k*Real.log n) + n*(gg c (k/n) - η)) ≤ bs (rr c n) k := by
  obtain ⟨t1, t2⟩ := tau_bd hc hα
  have hex : Real.exp (-c*α) < 1 := by rw [Real.exp_lt_one_iff]; nlinarith
  set μ := α/(1-Real.exp (-c*α)) with hμ
  have hμ2 : μ * (1-Real.exp (-c*α)) = α := by rw [hμ]; exact div_mul_cancel₀ _ (by linarith)
  set τ := μ - α with hτ
  have hμ0 : 0 < μ := by linarith
  have hτe : τ = μ * Real.exp (-c*α) := by linarith
  -- slightly larger parameter
  obtain ⟨τ', s1, s2, s3⟩ : ∃ τ', τ < τ' ∧ τ' < 1/c ∧ τ' < μ := by
    obtain ⟨x, h1, h2⟩ := exists_between (lt_min t2 (show τ < μ by linarith))
    exact ⟨x, h1, h2.trans_le (min_le_left _ _), h2.trans_le (min_le_right _ _)⟩
  have hτ'0 : 0 < τ' := by linarith
  have hG : μ * Real.exp (-(c*μ)) < τ' * Real.exp (-(c*τ')) := by
    have e1 : μ * Real.exp (-(c*μ)) = τ * Real.exp (-(c*τ)) := by
      rw [hτe, mul_assoc, ← Real.exp_add, ← hτe, hτ]; ring_nf
    rw [e1]
    have h1 := Real.one_sub_inv_le_log_of_pos (show 0 < τ'/τ by positivity)
    rw [Real.log_div (by linarith) t1.ne', inv_div] at h1
    have h2 : c*(τ'-τ) < 1 - τ/τ' := by
      rw [show 1 - τ/τ' = (τ'-τ)/τ' by field_simp, lt_div_iff₀ hτ'0]
      rw [lt_div_iff₀ hc] at s2
      nlinarith
    rw [← Real.log_lt_log_iff (by positivity) (by positivity), Real.log_mul t1.ne' (by positivity),
      Real.log_mul hτ'0.ne' (by positivity), Real.log_exp, Real.log_exp]
    linarith
  obtain ⟨ε, hε, e1, e2, e3, e4⟩ : ∃ ε, 0 < ε ∧ ε ≤ 1 ∧ ε < α/2 ∧ 3*ε < (μ-τ')/2 ∧
      (μ+ε) * Real.exp (-(c*μ) + c*ε) < Real.exp (-(ε*(c*(1/c+6)))) * τ' * Real.exp (-(c*τ')) := by
    have f1 : ContinuousAt (fun ε : ℝ => (μ+ε) * Real.exp (-(c*μ) + c*ε) - Real.exp (-(ε*(c*(1/c+6)))) * τ' * Real.exp (-(c*τ'))) 0 := by fun_prop
    have g1 := f1.eventually (gt_mem_nhds (show (fun ε : ℝ => (μ+ε) * Real.exp (-(c*μ) + c*ε) - Real.exp (-(ε*(c*(1/c+6)))) * τ' * Real.exp (-(c*τ'))) 0 < 0 by
      simp; linarith))
    have g2 : ∀ᶠ ε : ℝ in 𝓝 0, ε < min 1 (min (α/2) ((μ-τ')/6)) :=
      gt_mem_nhds (lt_min one_pos (lt_min (by positivity) (by linarith)))
    obtain ⟨ε, ⟨h1, h2⟩, h3⟩ := (((g1.and g2).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0))).and self_mem_nhdsWithin).exists
    have h4 := h2.trans_le (min_le_left _ _)
    have h5 := h2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have h6 := h2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    exact ⟨ε, h3, h4.le, h5, by linarith, by linarith⟩
  -- location gap
  obtain ⟨δ, hδ, gapμ⟩ : ∃ δ, 0 < δ ∧ ∀ a, ε ≤ a → a ≤ μ → ρ/2 ≤ |a-α| → gg c a + yy c (μ-a) ≤ yy c μ - δ := by
    set S : Set ℝ := Set.Icc ε μ ∩ {a | ρ/2 ≤ |a-α|} with hS
    have hSc : IsCompact S := isCompact_Icc.inter_right (isClosed_le continuous_const (by fun_prop))
    have cont : ContinuousOn (fun a => gg c a + yy c (μ-a)) S := by
      have := yy_cont c
      exact ((gg_cont hc).mono (fun x hx => hε.le.trans hx.1.1)).add (by fun_prop)
    rcases S.eq_empty_or_nonempty with h | h
    · refine ⟨1, one_pos, fun a h1 h2 h3 => ?_⟩
      have : a ∈ S := ⟨⟨h1, h2⟩, h3⟩
      rw [h] at this; exact absurd this (Set.notMem_empty _)
    · obtain ⟨x0, hx0, hmax⟩ := hSc.exists_isMaxOn h cont
      refine ⟨yy c μ - (gg c x0 + yy c (μ-x0)), ?_, fun a h1 h2 h3 => ?_⟩
      · have hne : x0 ≠ α := by
          intro h; have := hx0.2; rw [Set.mem_ofPred_eq, h] at this; simp at this; linarith
        have := split_gap hc hα hμ2 (hε.trans_le hx0.1.1) hx0.1.2 hne
        linarith
      · have := hmax (show a ∈ S from ⟨⟨h1, h2⟩, h3⟩)
        simp only [Set.mem_ofPred_eq] at this
        linarith
  set κ := (μ-τ')/2 with hκ
  have hκ0 : 0 < κ := by rw [hκ]; linarith
  set η' := min (δ/16) (η/8) with hη'
  have hη'0 : 0 < η' := lt_min (by positivity) (by positivity)
  have hη'1 : η' ≤ δ/16 := min_le_left _ _
  have hη'2 : η' ≤ η/8 := min_le_right _ _
  -- uniform continuity
  have uc1 := (isCompact_Icc (a := (0:ℝ)) (b := μ+1)).uniformContinuousOn_of_continuous (yy_cont c).continuousOn
  have uc2 := (isCompact_Icc (a := ε) (b := μ+1)).uniformContinuousOn_of_continuous ((gg_cont hc).mono (fun x hx => hε.le.trans hx.1))
  rw [Metric.uniformContinuousOn_iff] at uc1 uc2
  obtain ⟨d1, hd1, uc1⟩ := uc1 (δ/16) (by positivity)
  obtain ⟨d2, hd2, uc2⟩ := uc2 (δ/16) (by positivity)
  have hC : 0 < μ + 1 := by linarith
  filter_upwards [T_ub_theta hc hε e1 (show 0 < 1/c by positivity), Y1_log hc hC hη'0, b_ub hc hC hε hη'0,
    log_small hC hη'0, const_small (-Real.log (κ/(μ+1))) hη'0,
    const_small 1 (δ := min (ε/2) (min (d1/2) (min (d2/2) (ρ/4)))) (by positivity)] with n hT hY hb hl hk h1
  obtain ⟨hcn, hT⟩ := hT
  have hY := hY.2
  have hn0 : (0:ℝ) < n := hc.trans hcn
  have i1 : 1 ≤ ε/2*n := h1.trans (by gcongr; exact min_le_left _ _)
  have i2 : 1 ≤ d1/2*n := h1.trans (by gcongr; exact (min_le_right _ _).trans (min_le_left _ _))
  have i3 : 1 ≤ d2/2*n := h1.trans (by gcongr; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have i4 : 1 ≤ ρ/4*n := h1.trans (by gcongr; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨hcn, ?_⟩
  have hbn := bs_nonneg (rr_nonneg hc hcn)
  set m := ⌈μ*n⌉₊ with hm
  have m1 : μ*n ≤ m := Nat.le_ceil _
  have m2 : (m:ℝ) < μ*n+1 := Nat.ceil_lt_add_one (by positivity)
  set l := ⌊ε*n⌋₊ with hldef
  have l1 : (l:ℝ) ≤ ε*n := Nat.floor_le (by positivity)
  have hεμ : ε < μ := by linarith
  have hlm : l ≤ m := by
    have : (l:ℝ) ≤ m := by nlinarith
    exact_mod_cast this
  have hnn : (1:ℝ) ≤ n := by nlinarith
  have hmC : (m:ℝ) ≤ (μ+1)*n := by linarith
  have hm0 : 0 < m := by
    have : (0:ℝ) < m := lt_of_lt_of_le (by positivity) m1
    exact_mod_cast this
  obtain ⟨p1, y1⟩ := hY m hmC
  rw [abs_le] at y1
  -- small part
  have hx : (m:ℝ) * (1-c/n)^(m-l) ≤ Real.exp (-(ε*(c*(1/c+6)))) * n * τ' * Real.exp (-(c*τ')) := by
    have h1x : 0 ≤ 1 - c/n := by
      have : c/n < 1 := by rw [div_lt_one hn0]; exact hcn
      linarith
    have a1 : (1-c/n)^(m-l) ≤ Real.exp (-(c*μ) + c*ε) := by
      calc (1-c/n)^(m-l) ≤ (Real.exp (-(c/n)))^(m-l) := by
            gcongr; have := Real.add_one_le_exp (-(c/n)); linarith
        _ = Real.exp (((m-l:ℕ):ℝ) * (-(c/n))) := by rw [← Real.exp_nat_mul]
        _ ≤ _ := by
            rw [Real.exp_le_exp]
            have : ((m-l:ℕ):ℝ) = m - l := by push_cast [hlm]; ring
            rw [this]
            have h3 : (μ-ε)*n ≤ (m:ℝ)-l := by linarith
            have h4 := mul_le_mul_of_nonneg_right h3 (show 0 ≤ c/n by positivity)
            have h5 : (μ-ε)*n*(c/n) = (μ-ε)*c := by field_simp
            linarith
    have a2 : (m:ℝ) ≤ n*(μ+ε) := by linarith
    calc _ ≤ n*(μ+ε) * Real.exp (-(c*μ) + c*ε) := by gcongr
      _ = n*((μ+ε) * Real.exp (-(c*μ) + c*ε)) := by ring
      _ ≤ n*(Real.exp (-(ε*(c*(1/c+6)))) * τ' * Real.exp (-(c*τ'))) := by gcongr
      _ = _ := by ring
  have small : ∑ k ∈ range l, ((k:ℝ)+1) * bs (rr c n) (k+1) * 1 * Y (bs (rr c n)) (fun _ => 1) (m-1-k) ≤
      (τ'+3*ε)*n * Y (bs (rr c n)) (fun _ => 1) m := by
    have := hT l l1 τ' hτ'0.le s2.le
    refine le_trans ?_ (mul_le_mul_of_nonneg_right this p1.le)
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro k hk
    rw [mem_range] at hk
    have h2 := Y1_ratio_up hc hcn (show k+1 ≤ l by omega) hlm
    have h3 : m - (k+1) = m-1-k := by omega
    rw [h3] at h2
    have h4 : 0 ≤ ((k:ℝ)+1) * bs (rr c n) (k+1) := mul_nonneg (by positivity) (hbn _)
    have h5 : (0:ℝ) ≤ (m:ℝ) * (1-c/n)^(m-l) := by
      have : 0 ≤ 1 - c/n := by
        have : c/n < 1 := by rw [div_lt_one hn0]; exact hcn
        linarith
      positivity
    calc _ = ((k:ℝ)+1) * bs (rr c n) (k+1) * Y (bs (rr c n)) (fun _ => 1) (m-1-k) := by ring
      _ ≤ ((k:ℝ)+1) * bs (rr c n) (k+1) * ((m * (1-c/n)^(m-l))^(k+1) * Y (bs (rr c n)) (fun _ => 1) m) :=
          mul_le_mul_of_nonneg_left h2 h4
      _ ≤ ((k:ℝ)+1) * bs (rr c n) (k+1) * ((Real.exp (-(ε*(c*(1/c+6)))) * n * τ' * Real.exp (-(c*τ')))^(k+1) * Y (bs (rr c n)) (fun _ => 1) m) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h5 hx _) p1.le) h4
      _ = _ := by ring
  have tot := Y_succ (bs (rr c n)) (fun _ => 1) (m-1)
  have hm1 : m - 1 + 1 = m := by omega
  have hm1' : (((m-1:ℕ):ℝ)+1) = m := by exact_mod_cast hm1
  rw [hm1, hm1', ← Finset.sum_range_add_sum_Ico _ hlm] at tot
  have large : κ*n*Y (bs (rr c n)) (fun _ => 1) m ≤
      ∑ k ∈ Ico l m, ((k:ℝ)+1) * bs (rr c n) (k+1) * 1 * Y (bs (rr c n)) (fun _ => 1) (m-1-k) := by
    have h2 : κ*n ≤ m - (τ'+3*ε)*n := by
      have : κ*n + (τ'+3*ε)*n ≤ μ*n := by
        rw [← add_mul]; gcongr; rw [hκ]; linarith
      linarith
    have := mul_le_mul_of_nonneg_right h2 p1.le
    linarith
  have hne : (Ico l m).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro h
    rw [h, Finset.sum_empty] at large
    have : 0 < κ*n*Y (bs (rr c n)) (fun _ => 1) m := by positivity
    linarith
  obtain ⟨k, hkI, hmax⟩ := Finset.exists_max_image (Ico l m)
    (fun k => ((k:ℝ)+1) * bs (rr c n) (k+1) * 1 * Y (bs (rr c n)) (fun _ => 1) (m-1-k)) hne
  have hs := large.trans (Finset.sum_le_card_nsmul _ _ _ hmax)
  rw [nsmul_eq_mul, Nat.card_Ico] at hs
  rw [Finset.mem_Ico] at hkI
  simp only at hs
  set Kk := k + 1 with hKk
  have hKm : Kk ≤ m := by omega
  have hKm' : (Kk:ℝ) ≤ m := by exact_mod_cast hKm
  have hK0 : (0:ℝ) < Kk := by rw [hKk]; positivity
  have hKε : ε*n < Kk := by
    have : ε*n < (k+1:ℕ) := Nat.lt_of_floor_lt (by omega)
    exact this
  have hsub : m-1-k = m-Kk := by omega
  rw [hsub] at hs
  have hcast : ((m-Kk:ℕ):ℝ) = m - Kk := by push_cast [hKm]; ring
  obtain ⟨p2, y2⟩ := hY (m-Kk) (by rw [hcast]; linarith)
  rw [abs_le] at y2
  set a := (Kk:ℝ)/n with ha
  set μn := (m:ℝ)/n with hμn
  have hda : ((m-Kk:ℕ):ℝ)/n = μn - a := by rw [hcast, hμn, ha]; ring
  rw [hda] at y2
  have haε : ε < a := by rw [ha, lt_div_iff₀ hn0]; exact hKε
  have haμ : a ≤ μn := by rw [ha, hμn]; gcongr
  have hμ1 : μ ≤ μn := by rw [hμn, le_div_iff₀ hn0]; exact m1
  have hμ3 : μn < μ + 1/n := by rw [hμn, div_lt_iff₀ hn0]; field_simp; linarith
  have n1 : 1/(n:ℝ) ≤ d1/2 := by rw [div_le_iff₀ hn0]; exact i2
  have n2 : 1/(n:ℝ) ≤ d2/2 := by rw [div_le_iff₀ hn0]; exact i3
  have n3 : 1/(n:ℝ) ≤ ρ/4 := by rw [div_le_iff₀ hn0]; exact i4
  have n4 : 1/(n:ℝ) ≤ 1 := by rw [div_le_one hn0]; exact hnn
  -- lower bound for b
  have hbpos : 0 < bs (rr c n) Kk := by
    rcases (hbn Kk).eq_or_lt with h | h
    · rw [← h] at hs
      have : 0 < κ*n*Y (bs (rr c n)) (fun _ => 1) m := by positivity
      simp at hs; linarith
    · exact h
  have lowb : n*(yy c μn - yy c (μn-a)) - Kk*Real.log n - 4*η'*n ≤ Real.log (bs (rr c n) Kk) := by
    have h2 : κ*n*Y (bs (rr c n)) (fun _ => 1) m ≤ ((μ+1)*n) * (m * bs (rr c n) Kk * Y (bs (rr c n)) (fun _ => 1) (m-Kk)) := by
      refine hs.trans ?_
      have h3 : ((m-l:ℕ):ℝ) ≤ (μ+1)*n := le_trans (by exact_mod_cast Nat.sub_le m l) hmC
      have h4 : ((k:ℝ)+1) ≤ m := by have : (Kk:ℝ) = k+1 := by rw [hKk]; push_cast; ring
                                    linarith
      calc _ = ((m-l:ℕ):ℝ) * (((k:ℝ)+1) * bs (rr c n) Kk * Y (bs (rr c n)) (fun _ => 1) (m-Kk)) := by ring
        _ ≤ _ := by gcongr
    have h3 : κ/(μ+1) * Y (bs (rr c n)) (fun _ => 1) m ≤ m * bs (rr c n) Kk * Y (bs (rr c n)) (fun _ => 1) (m-Kk) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hC]
      have := (mul_le_mul_iff_of_pos_left hn0).1 (show n*(κ*Y (bs (rr c n)) (fun _ => 1) m) ≤ n*((m * bs (rr c n) Kk * Y (bs (rr c n)) (fun _ => 1) (m-Kk))*(μ+1)) by linarith)
      exact this
    have hm0' : (0:ℝ) < m := by exact_mod_cast hm0
    have h4 := Real.log_le_log (by positivity) h3
    rw [Real.log_mul (by positivity) p1.ne', Real.log_mul (by positivity) p2.ne', Real.log_mul hm0'.ne' hbpos.ne'] at h4
    have h5 := hl m hmC
    have h6 : ((m-Kk:ℕ):ℝ)*Real.log n = m*Real.log n - Kk*Real.log n := by rw [hcast]; ring
    rw [h6] at y2
    linarith
  refine ⟨Kk, ?_, ?_⟩
  · by_contra hcon
    push Not at hcon
    have ub := hb Kk hKε.le (hKm'.trans hmC)
    rw [← Real.log_le_iff_le_exp hbpos] at ub
    have h2 : n*(yy c μn - yy c (μn-a) - gg c a) ≤ n*(5*η') := by linarith
    have h3 := le_of_mul_le_mul_left h2 hn0
    set a'' := min a μ with ha''
    have b1 : |a - a''| ≤ 1/n := by
      rw [ha'']
      rcases le_total a μ with h | h
      · rw [min_eq_left h]; simp
      · rw [min_eq_right h, abs_of_nonneg (by linarith)]; linarith
    have b0 : 0 < 1/(n:ℝ) := by positivity
    have b2 : ε ≤ a'' := le_min haε.le hεμ.le
    have b3 : a'' ≤ μ := min_le_right _ _
    have b4 : ρ/2 ≤ |a''-α| := by
      have : |a-α| ≤ |a-a''| + |a''-α| := abs_sub_le _ _ _
      linarith
    have g1 := gapμ a'' b2 b3 b4
    have b5 : a'' ≤ a := min_le_left _ _
    have c1 := uc1 μn ⟨by linarith, by linarith⟩ μ ⟨hμ0.le, by linarith⟩ (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    have c2 := uc1 (μn-a) ⟨by linarith, by linarith⟩ (μ-a'') ⟨by linarith, by linarith⟩ (by
      rw [abs_le] at b1; rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    have c3 := uc2 a ⟨haε.le, by linarith⟩ a'' ⟨b2, by linarith⟩ (by
      rw [abs_le] at b1; rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    rw [Real.dist_eq, abs_lt] at c1 c2 c3
    linarith
  · rw [← Real.le_log_iff_exp_le hbpos]
    have h2 := gg_le' hc (hε.trans haε) haμ
    have h3 := mul_le_mul_of_nonneg_left h2 hn0.le
    have h4 : n*(4*η') ≤ n*η := by gcongr; linarith
    linarith

end giant
end Stp

namespace Stp
section calc1

def chi (c w α : ℝ) : ℝ := c*α - Real.log (1+(w-1)*α) + Real.log (1-α)
def rho (c w α : ℝ) : ℝ := (1-α)*(Real.exp (c*α)-1) - w*α
def PP (w α : ℝ) : ℝ := (1+(w-1)*α)*(1-α)

lemma den_pos {w α : ℝ} (hw : 0 < w) (h0 : 0 ≤ α) (h1 : α < 1) : 0 < 1+(w-1)*α := by nlinarith

lemma chi_exp {c w α : ℝ} (hw : 0 < w) (h0 : 0 ≤ α) (h1 : α < 1) :
    Real.exp (c*α) * (1-α) = (1+(w-1)*α) * Real.exp (chi c w α) := by
  have h2 := den_pos hw h0 h1
  unfold chi
  rw [Real.exp_add, Real.exp_sub, Real.exp_log h2, Real.exp_log (by linarith)]
  generalize 1+(w-1)*α = z at h2 ⊢
  field_simp

lemma rho_chi {c w α : ℝ} (hw : 0 < w) (h0 : 0 ≤ α) (h1 : α < 1) :
    (0 < chi c w α ↔ 0 < rho c w α) ∧ (chi c w α < 0 ↔ rho c w α < 0) ∧ (chi c w α = 0 ↔ rho c w α = 0) := by
  have h2 := den_pos hw h0 h1
  have h3 := chi_exp (c := c) hw h0 h1
  have h4 : rho c w α = (1+(w-1)*α) * (Real.exp (chi c w α) - 1) := by
    unfold rho; linarith
  rw [h4]
  refine ⟨?_, ?_, ?_⟩
  · rw [mul_pos_iff_of_pos_left h2, sub_pos, Real.one_lt_exp_iff]
  · constructor
    · intro h; have := Real.exp_lt_one_iff.2 h; nlinarith
    · intro h; by_contra hcon; push Not at hcon
      have := Real.one_le_exp hcon; nlinarith
  · rw [mul_eq_zero, or_iff_right h2.ne', sub_eq_zero, Real.exp_eq_one_iff]

lemma chi_deriv {c w α : ℝ} (hw : 0 < w) (h0 : 0 ≤ α) (h1 : α < 1) :
    HasDerivAt (chi c w) (c - w/PP w α) α := by
  have h2 := den_pos hw h0 h1
  have h3 : 0 < 1 - α := by linarith
  have d1 : HasDerivAt (fun α : ℝ => 1+(w-1)*α) (w-1) α := by
    refine (((hasDerivAt_id α).const_mul (w-1)).const_add 1).congr_deriv ?_; simp
  have d2 : HasDerivAt (fun α : ℝ => 1-α) (-1) α := by
    refine ((hasDerivAt_id α).const_sub 1).congr_deriv ?_; simp
  refine ((((hasDerivAt_id α).const_mul c).sub (d1.log h2.ne')).add (d2.log h3.ne')).congr_deriv ?_
  unfold PP; field_simp; ring

lemma PP_pos {w α : ℝ} (hw : 0 < w) (h0 : 0 ≤ α) (h1 : α < 1) : 0 < PP w α :=
  mul_pos (den_pos hw h0 h1) (by linarith)

lemma chi_zero (c w : ℝ) : chi c w 0 = 0 := by simp [chi]

lemma chi_mono {c w a b : ℝ} (hw : 0 < w) (ha : 0 ≤ a) (hb : b < 1)
    (h : ∀ x, a < x → x < b → w < c * PP w x) : StrictMonoOn (chi c w) (Set.Icc a b) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc a b)
  · intro x hx
    exact (chi_deriv hw (ha.trans hx.1) (hx.2.trans_lt hb)).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    have h0 : 0 ≤ x := ha.trans hx.1.le
    have h1 : x < 1 := hx.2.trans hb
    rw [(chi_deriv hw h0 h1).deriv, sub_pos, div_lt_iff₀ (PP_pos hw h0 h1)]
    exact h x hx.1 hx.2

lemma chi_anti {c w a b : ℝ} (hw : 0 < w) (ha : 0 ≤ a) (hb : b < 1)
    (h : ∀ x, a < x → x < b → c * PP w x < w) : StrictAntiOn (chi c w) (Set.Icc a b) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc a b)
  · intro x hx
    exact (chi_deriv hw (ha.trans hx.1) (hx.2.trans_lt hb)).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    have h0 : 0 ≤ x := ha.trans hx.1.le
    have h1 : x < 1 := hx.2.trans hb
    rw [(chi_deriv hw h0 h1).deriv, sub_neg, lt_div_iff₀ (PP_pos hw h0 h1)]
    exact h x hx.1 hx.2

lemma hh_mono {c s t : ℝ} (hc : 0 < c) (hs : 0 < s) (hst : s < t) (ht : t ≤ 1/c) : hh c s < hh c t := by
  have hct : c * t ≤ 1 := by rw [le_div_iff₀ hc] at ht; linarith
  have h1 := Real.log_lt_sub_one_of_pos (show 0 < s/t by exact div_pos hs (by linarith))
    (by rw [Ne, div_eq_one_iff_eq (by linarith)]; exact hst.ne)
  rw [Real.log_div hs.ne' (by linarith)] at h1
  unfold hh
  have h2 : c*(t-s) ≤ 1 - s/t := by
    have ht0 : 0 < t := by linarith
    rw [show 1 - s/t = (t-s)/t by field_simp, le_div_iff₀ ht0]
    nlinarith
  linarith

def tt (c α : ℝ) : ℝ := α/(1-Real.exp (-c*α)) - α

lemma tt_eq {c α : ℝ} (hc : 0 < c) (hα : 0 < α) : tt c α = α/(Real.exp (c*α)-1) := by
  have h1 : Real.exp (-c*α) < 1 := by rw [Real.exp_lt_one_iff]; nlinarith
  have h2 : 1 < Real.exp (c*α) := by rw [Real.one_lt_exp_iff]; positivity
  have h4 : Real.exp (-c*α) * Real.exp (c*α) = 1 := by rw [← Real.exp_add]; simp
  unfold tt
  have h5 : Real.exp (-c*α) = (Real.exp (c*α))⁻¹ := eq_inv_of_mul_eq_one_left h4
  rw [h5]
  have h6 : Real.exp (c*α) - 1 ≠ 0 := by linarith
  have h7 : 1 - (Real.exp (c*α))⁻¹ = (Real.exp (c*α)-1)/Real.exp (c*α) := by field_simp
  rw [h7]
  generalize Real.exp (c*α) = z at h2 h6 ⊢
  have : z ≠ 0 := by linarith
  field_simp; ring

lemma gg_deriv {c α : ℝ} (hc : 0 < c) (hα : 0 < α) : HasDerivAt (gg c) (-hh c (tt c α)) α := by
  have h1 : Real.exp (-c*α) < 1 := by rw [Real.exp_lt_one_iff]; nlinarith
  have h0 := Real.exp_pos (-c*α)
  have h2 : 0 < 1 - Real.exp (-c*α) := by linarith
  have d1 : HasDerivAt (fun α : ℝ => 1-Real.exp (-c*α)) (c*Real.exp (-c*α)) α := by
    refine ((((hasDerivAt_id α).const_mul (-c)).exp).const_sub 1).congr_deriv ?_
    simp; ring
  have d2 : HasDerivAt (fun α : ℝ => Real.log ((1-Real.exp (-c*α))/α)) (c*Real.exp (-c*α)/(1-Real.exp (-c*α)) - 1/α) α := by
    refine ((d1.div (hasDerivAt_id α) hα.ne').log (div_pos h2 hα).ne').congr_deriv ?_
    simp only [id, Pi.div_apply]
    generalize Real.exp (-c*α) = z at h2 ⊢
    have := h2.ne'
    field_simp
  have d3 : HasDerivAt (fun α : ℝ => α + c*α^2/2) (1+c*α) α := by
    refine ((hasDerivAt_id α).add ((((hasDerivAt_id α).pow 2).const_mul c).div_const 2)).congr_deriv ?_
    simp; ring
  refine (d3.add ((hasDerivAt_id α).mul d2)).congr_deriv ?_
  have e1 : tt c α = α*Real.exp (-c*α)/(1-Real.exp (-c*α)) := by
    unfold tt
    generalize Real.exp (-c*α) = z at h2 ⊢
    have := h2.ne'
    field_simp; ring
  have e2 : Real.log (tt c α) = -c*α - Real.log ((1-Real.exp (-c*α))/α) := by
    rw [e1, Real.log_div (by positivity) h2.ne', Real.log_mul hα.ne' h0.ne', Real.log_exp, Real.log_div h2.ne' hα.ne']; ring
  unfold hh
  rw [e2, e1]
  simp only [id]
  field_simp
  ring

/-- exponent with one giant -/
def FF (c w α : ℝ) : ℝ := Psi c w w (α, 0)

lemma FF_eq (c w α : ℝ) : FF c w α = gg c α + (w*AA c (th c w (1-α)) - (1-α)*hh c (th c w (1-α))) := by
  unfold FF Psi; simp [gg_zero]

lemma FF_cont {c w : ℝ} (hc : 0 < c) (hw : 0 < w) : ContinuousOn (FF c w) (Set.Icc 0 1) := by
  have h := Psi_cont hc hw w (S := (fun α : ℝ => (α, (0:ℝ))) '' Set.Icc 0 1) (by
    rintro _ ⟨α, h, rfl⟩; exact ⟨h.1, le_rfl, by simpa using h.2⟩)
  exact h.comp (by fun_prop) (fun x hx => ⟨x, hx, rfl⟩)

lemma S_deriv {c w α : ℝ} (hw : 0 < w) (h1 : α < 1) :
    HasDerivAt (fun α : ℝ => w*AA c ((1-α)/w) - (1-α)*hh c ((1-α)/w)) (hh c ((1-α)/w)) α := by
  have h3 : 0 < 1 - α := by linarith
  have d1 : HasDerivAt (fun α : ℝ => (1-α)/w) (-1/w) α := by
    refine (((hasDerivAt_id α).const_sub 1).div_const w).congr_deriv ?_; simp
  have d2 : HasDerivAt (fun α : ℝ => 1-α) (-1) α := by
    refine ((hasDerivAt_id α).const_sub 1).congr_deriv ?_; simp
  have d3 : HasDerivAt (fun α : ℝ => AA c ((1-α)/w)) ((-1/w)*(1-c*((1-α)/w))) α := by
    unfold AA
    refine (d1.sub (((d1.pow 2).const_mul c).div_const 2)).congr_deriv ?_
    simp; ring
  have d4 : HasDerivAt (fun α : ℝ => hh c ((1-α)/w)) ((-1/w)/((1-α)/w) - c*(-1/w)) α := by
    unfold hh
    exact (d1.log (by positivity)).sub (d1.const_mul c)
  refine ((d3.const_mul w).sub (d2.mul d4)).congr_deriv ?_
  field_simp; ring

lemma sign_theta {c w α : ℝ} (hc : 0 < c) (hw : 0 < w) (h0 : 0 < α) :
    (0 < rho c w α → tt c α < (1-α)/w) ∧ (rho c w α < 0 → (1-α)/w < tt c α) := by
  have h2 : 1 < Real.exp (c*α) := by rw [Real.one_lt_exp_iff]; positivity
  have h3 : 0 < Real.exp (c*α) - 1 := by linarith
  rw [tt_eq hc h0]
  unfold rho
  constructor
  · intro h; rw [div_lt_div_iff₀ h3 hw]; linarith
  · intro h; rw [div_lt_div_iff₀ hw h3]; linarith

lemma FF_R1 {c w a b : ℝ} (hc : 0 < c) (hw : 0 < w) (ha : 0 ≤ a) (hb : b ≤ 1) (hac : (1-a)/w ≤ 1/c) :
    ((∀ x, a < x → x < b → 0 < chi c w x) → StrictMonoOn (FF c w) (Set.Icc a b)) ∧
    ((∀ x, a < x → x < b → chi c w x < 0) → StrictAntiOn (FF c w) (Set.Icc a b)) := by
  have cont : ContinuousOn (FF c w) (Set.Icc a b) := (FF_cont hc hw).mono (Set.Icc_subset_Icc ha hb)
  have d : ∀ x ∈ Set.Ioo a b, HasDerivAt (FF c w) (-hh c (tt c x) + hh c ((1-x)/w)) x := by
    intro x hx
    have hx0 : 0 < x := ha.trans_lt hx.1
    have hx1 : x < 1 := hx.2.trans_le hb
    have h1 := (gg_deriv hc hx0).add (S_deriv (c := c) hw hx1)
    apply h1.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    rw [FF_eq]
    have : th c w (1-y) = (1-y)/w := by
      unfold th; apply min_eq_left
      refine le_trans ?_ hac
      gcongr; exact hy.1.le
    rw [this]; rfl
  constructor
  · intro h
    apply strictMonoOn_of_deriv_pos (convex_Icc a b) cont
    intro x hx
    rw [interior_Icc] at hx
    have hx0 : 0 < x := ha.trans_lt hx.1
    have hx1 : x < 1 := hx.2.trans_le hb
    rw [(d x hx).deriv]
    have h2 := (sign_theta hc hw hx0).1 ((rho_chi hw hx0.le hx1).1.1 (h x hx.1 hx.2))
    have h3 : hh c (tt c x) < hh c ((1-x)/w) := hh_mono hc (tau_bd hc hx0).1 h2 (le_trans (by gcongr; exact hx.1.le) hac)
    linarith
  · intro h
    apply strictAntiOn_of_deriv_neg (convex_Icc a b) cont
    intro x hx
    rw [interior_Icc] at hx
    have hx0 : 0 < x := ha.trans_lt hx.1
    have hx1 : x < 1 := hx.2.trans_le hb
    rw [(d x hx).deriv]
    have h2 := (sign_theta hc hw hx0).2 ((rho_chi hw hx0.le hx1).2.1.1 (h x hx.1 hx.2))
    have h3 : hh c ((1-x)/w) < hh c (tt c x) := hh_mono hc (show 0 < (1-x)/w by apply div_pos _ hw; linarith) h2 (tau_bd hc hx0).2.le
    linarith

lemma FF_R2 {c w b : ℝ} (hc : 0 < c) (hw : 0 < w) (hb : b ≤ 1) (hbc : 1/c ≤ (1-b)/w) :
    StrictMonoOn (FF c w) (Set.Icc 0 b) := by
  have cont : ContinuousOn (FF c w) (Set.Icc 0 b) := (FF_cont hc hw).mono (Set.Icc_subset_Icc le_rfl hb)
  apply strictMonoOn_of_deriv_pos (convex_Icc 0 b) cont
  intro x hx
  rw [interior_Icc] at hx
  have d : HasDerivAt (FF c w) (-hh c (tt c x) + hh c (1/c)) x := by
    have h1 : HasDerivAt (fun α : ℝ => w*AA c (1/c) - (1-α)*hh c (1/c)) (hh c (1/c)) x := by
      refine ((((hasDerivAt_id x).const_sub 1).mul_const (hh c (1/c))).const_sub (w*AA c (1/c))).congr_deriv ?_; simp
    apply ((gg_deriv hc hx.1).add h1).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    rw [FF_eq]
    have : th c w (1-y) = 1/c := by
      unfold th; apply min_eq_right
      refine le_trans hbc ?_
      gcongr; exact hy.2.le
    rw [this]; rfl
  rw [d.deriv]
  have h3 : hh c (tt c x) < hh c (1/c) := hh_mono hc (tau_bd hc hx.1).1 (tau_bd hc hx.1).2 le_rfl
  linarith

end calc1
end Stp

namespace Stp
section calc2

lemma PP_cont (w : ℝ) : Continuous (PP w) := by unfold PP; fun_prop

lemma max_single {c w : ℝ} (hc : 0 < c) (hw : 0 < w) (h : w ≤ 2 ∨ c ≤ 2) :
    ∃ α0, 0 ≤ α0 ∧ α0 < 1 ∧ ((α0 = 0 ∧ c ≤ w) ∨ (0 < α0 ∧ rho c w α0 = 0)) ∧
      (∀ α, 0 ≤ α → α ≤ 1 → α ≠ α0 → FF c w α < FF c w α0) ∧
      (∀ α, 0 < α → α < 1 → 0 < chi c w α → α < α0) := by
  rcases le_or_gt c w with hcw | hcw
  · have hP : ∀ x, 0 < x → x < 1 → c * PP w x < w := by
      intro x h0 h1
      have hP0 := PP_pos hw h0.le h1
      rcases le_or_gt w 2 with h2 | h2
      · have : PP w x < 1 := by
          unfold PP
          rcases le_or_gt 1 w with h3 | h3
          · have h4 : 0 ≤ (w-1)*x^2 := by have : 0 ≤ w-1 := by linarith
                                          positivity
            have h5 : (w-2)*x ≤ 0 := by nlinarith
            rcases h3.eq_or_lt with rfl | h3
            · nlinarith
            · have h4 : 0 < (w-1)*x^2 := by have : 0 < w-1 := by linarith
                                            positivity
              nlinarith
          · have h4 : (1-w)*(x*x) ≤ (1-w)*(x*1) := by
              apply mul_le_mul_of_nonneg_left _ (by linarith); gcongr
            nlinarith
        nlinarith
      · have hc2 : c ≤ 2 := by rcases h with h | h <;> linarith
        have h4 : 4*(w-1)*PP w x ≤ w^2 := by unfold PP; nlinarith [sq_nonneg (2*(w-1)*x-(w-2))]
        have h5 : c * PP w x ≤ 2 * PP w x := by gcongr
        have h6 : 4*(w-1)*(c * PP w x) ≤ 4*(w-1)*(2*PP w x) := by
          apply mul_le_mul_of_nonneg_left h5; linarith
        have h7 : 4*(w-1)*(c * PP w x) < 4*(w-1)*w := by nlinarith
        exact lt_of_mul_lt_mul_left h7 (by linarith)
    have hneg : ∀ x, 0 < x → x < 1 → chi c w x < 0 := by
      intro x h0 h1
      have := chi_anti (c := c) hw le_rfl h1 (fun y hy1 hy2 => hP y hy1 (hy2.trans h1)) ⟨le_rfl, h0.le⟩ ⟨h0.le, le_rfl⟩ h0
      rwa [chi_zero] at this
    refine ⟨0, le_rfl, one_pos, Or.inl ⟨rfl, hcw⟩, ?_, ?_⟩
    · intro α h0 h1 hne
      have := (FF_R1 (b := 1) hc hw le_rfl le_rfl (by
        rw [sub_zero]; exact one_div_le_one_div_of_le hc hcw)).2 hneg
      exact this ⟨le_rfl, zero_le_one⟩ ⟨h0, h1⟩ (lt_of_le_of_ne h0 (Ne.symm hne))
    · intro α h0 h1 h2; linarith [hneg α h0 h1]
  · have hw2 : w ≤ 2 := by rcases h with h | h <;> linarith
    have hPa : ∀ x y, 0 ≤ x → x < y → y ≤ 1 → PP w y < PP w x := by
      intro x y h0 h1 h2
      have e : PP w y - PP w x = (y-x)*((w-2)-(w-1)*(x+y)) := by unfold PP; ring
      have : (w-2)-(w-1)*(x+y) < 0 := by
        rcases lt_trichotomy w 1 with h3 | h3 | h3
        · nlinarith
        · subst h3; linarith
        · have : 0 < (w-1)*(x+y) := mul_pos (by linarith) (by linarith)
          linarith
      have := mul_neg_of_pos_of_neg (show 0 < y - x by linarith) this
      linarith
    obtain ⟨α1, ⟨a1, a2⟩, a3⟩ : w/c ∈ PP w '' Set.Ioo 0 1 := by
      apply intermediate_value_Ioo' zero_le_one (PP_cont w).continuousOn
      constructor
      · simp [PP]; positivity
      · simp [PP]; rw [div_lt_one hc]; exact hcw
    have a3' : c * PP w α1 = w := by rw [a3]; field_simp
    have up := chi_mono (c := c) hw le_rfl a2 (fun x h1 h2 => by
      have := mul_lt_mul_of_pos_left (hPa x α1 h1.le h2 a2.le) hc; linarith)
    have dn : ∀ b, b < 1 → StrictAntiOn (chi c w) (Set.Icc α1 b) := fun b hb =>
      chi_anti (c := c) hw a1.le hb (fun x h1 h2 => by
        have := mul_lt_mul_of_pos_left (hPa α1 x a1.le h1 (h2.trans hb).le) hc; linarith)
    have c1 : 0 < chi c w α1 := by
      have := up ⟨le_rfl, a1.le⟩ ⟨a1.le, le_rfl⟩ a1; rwa [chi_zero] at this
    have r1 := (rho_chi hw a1.le a2).1.1 c1
    have rc : Continuous (rho c w) := by unfold rho; fun_prop
    obtain ⟨α0, ⟨b1, b2⟩, b3⟩ : (0:ℝ) ∈ rho c w '' Set.Ioo α1 1 := by
      apply intermediate_value_Ioo' a2.le rc.continuousOn
      exact ⟨by unfold rho; linarith, r1⟩
    have b0 : 0 < α0 := a1.trans b1
    have c0 := (rho_chi hw b0.le b2).2.2.2 b3
    have pos : ∀ x, 0 < x → x < α0 → 0 < chi c w x := by
      intro x h1 h2
      rcases le_or_gt x α1 with h3 | h3
      · have := up ⟨le_rfl, a1.le⟩ ⟨h1.le, h3⟩ h1; rwa [chi_zero] at this
      · have := dn α0 b2 ⟨h3.le, h2.le⟩ ⟨b1.le, le_rfl⟩ h2; rwa [c0] at this
    have neg : ∀ x, α0 < x → x < 1 → chi c w x < 0 := by
      intro x h1 h2
      have := dn x h2 ⟨b1.le, h1.le⟩ ⟨(b1.trans h1).le, le_rfl⟩ h1; rwa [c0] at this
    set αc := 1 - w/c with hαc
    have hwc : w/c < 1 := by rw [div_lt_one hc]; exact hcw
    have hwc0 : 0 < w/c := by positivity
    have e1 : (1-αc)/w = 1/c := by rw [hαc]; field_simp; ring
    have hαc0 : 0 < αc := by linarith
    have hαc1 : αc < 1 := by linarith
    have rαc : 0 < rho c w αc := by
      have h1 := Real.add_one_lt_exp (show c*αc ≠ 0 by positivity)
      have h2 : rho c w αc = (w/c)*(Real.exp (c*αc) - 1 - c*αc) := by
        unfold rho; rw [show 1 - αc = w/c by rw [hαc]; ring]; field_simp
      rw [h2]; apply mul_pos hwc0; linarith
    have hlt : αc < α0 := by
      have h1 := (rho_chi hw hαc0.le hαc1).1.2 rαc
      rcases lt_trichotomy αc α0 with h2 | h2 | h2
      · exact h2
      · rw [h2, c0] at h1; exact absurd h1 (lt_irrefl _)
      · linarith [neg αc h2 hαc1]
    have R2 := FF_R2 hc hw hαc1.le e1.ge
    have inc := (FF_R1 hc hw hαc0.le b2.le e1.le).1 (fun x h1 h2 => pos x (hαc0.trans h1) h2)
    have dec := (FF_R1 (b := 1) hc hw b0.le le_rfl (le_trans (by gcongr) e1.le)).2 (fun x h1 h2 => neg x h1 h2)
    refine ⟨α0, b0.le, b2, Or.inr ⟨b0, b3⟩, ?_, ?_⟩
    · intro α h0 h1 hne
      rcases lt_or_gt_of_ne hne with h2 | h2
      · rcases le_or_gt α αc with h3 | h3
        · have g1 : FF c w α ≤ FF c w αc := R2.monotoneOn ⟨h0, h3⟩ ⟨hαc0.le, le_rfl⟩ h3
          exact g1.trans_lt (inc ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt)
        · exact inc ⟨h3.le, h2.le⟩ ⟨hlt.le, le_rfl⟩ h2
      · exact dec ⟨le_rfl, b2.le⟩ ⟨h2.le, h1⟩ h2
    · intro α h0 h1 h2
      by_contra hcon
      push Not at hcon
      rcases hcon.eq_or_lt with h3 | h3
      · rw [← h3, c0] at h2; exact absurd h2 (lt_irrefl _)
      · linarith [neg α h3 h1]

lemma exists_q {c : ℝ} (hc : 2 < c) : ∃ q : ℝ, 2 < q ∧ c = 2*(q-1)/(q-2)*Real.log (q-1) := by
  set F : ℝ → ℝ := fun u => 2*u/(u-1)*Real.log u with hF
  set u1 := (1 + c/2)/2 with hu1
  have h1 : 1 < u1 := by rw [hu1]; linarith
  have h1' : 2*u1 < c := by rw [hu1]; linarith
  set u2 := Real.exp c with hu2
  have h2 : u1 < u2 := by
    have := Real.add_one_le_exp c
    rw [hu1, hu2]; linarith
  have f1 : F u1 < c := by
    have h3 := Real.log_le_sub_one_of_pos (show 0 < u1 by linarith)
    have h4 : 0 < u1 - 1 := by linarith
    have : F u1 ≤ 2*u1 := by
      simp only [hF]
      rw [div_mul_eq_mul_div, div_le_iff₀ h4]
      have : 0 ≤ 2*u1 := by linarith
      nlinarith
    linarith
  have f2 : c < F u2 := by
    simp only [hF]
    have h4 : 0 < u2 - 1 := by linarith
    rw [hu2, Real.log_exp, ← hu2, div_mul_eq_mul_div, lt_div_iff₀ h4]
    nlinarith
  have cont : ContinuousOn F (Set.Icc u1 u2) := by
    intro u hu
    have hu0 : 1 < u := h1.trans_le hu.1
    apply ContinuousAt.continuousWithinAt
    exact ((by fun_prop : ContinuousAt (fun u : ℝ => 2*u) u).div (by fun_prop) (by linarith)).mul (Real.continuousAt_log (by linarith))
  obtain ⟨u, hu, hu'⟩ := intermediate_value_Ioo h2.le cont ⟨f1, f2⟩
  refine ⟨u+1, by linarith [hu.1], ?_⟩
  rw [← hu']
  simp only [hF]
  rw [show u+1-1 = u by ring, show u+1-2 = u-1 by ring]

lemma max_crit {c q : ℝ} (hq : 2 < q) (hcq : c = 2*(q-1)/(q-2)*Real.log (q-1)) :
    0 < (q-2)/(q-1) ∧ (q-2)/(q-1) < 1 ∧ 2 < c ∧ c < q ∧ rho c q ((q-2)/(q-1)) = 0 ∧ FF c q ((q-2)/(q-1)) = FF c q 0 ∧
    (∀ α, 0 ≤ α → α ≤ 1 → α ≠ 0 → α ≠ (q-2)/(q-1) → FF c q α < FF c q 0) ∧ 0 < chi c 1 ((q-2)/(q-1)/2) := by
  set u := q - 1 with hu
  have hu1 : 1 < u := by linarith
  have hu0 : 0 < u := by linarith
  have hqu : q = u + 1 := by rw [hu]; ring
  have hq2 : q - 2 = u - 1 := by rw [hu]; ring
  have hu2 : 0 < u - 1 := by linarith
  have hq0 : 0 < q := by linarith
  rw [hq2] at hcq ⊢
  set g := (u-1)/u with hg
  set L := Real.log u with hL
  have hL0 : 0 < L := Real.log_pos hu1
  have g0 : 0 < g := by positivity
  have g1 : g < 1 := by rw [hg, div_lt_one hu0]; linarith
  have hcg : c*g = 2*L := by rw [hcq, hg]; field_simp
  have c2 : 2 < c := by
    have h1 := Real.log_lt_sub_one_of_pos (show 0 < u⁻¹ by positivity) (by rw [Ne, inv_eq_one]; exact hu1.ne')
    rw [Real.log_inv, ← hL] at h1
    have h2 : u*u⁻¹ = 1 := mul_inv_cancel₀ hu0.ne'
    have h3 : u - 1 < u*L := by nlinarith
    rw [hcq, div_mul_eq_mul_div, lt_div_iff₀ hu2]; linarith
  have hc0 : 0 < c := by linarith
  have cq : c < q := by
    have h1 := Real.self_lt_sinh_iff.2 hL0
    rw [hL, Real.sinh_log hu0, ← hL] at h1
    have h2 : u*u⁻¹ = 1 := mul_inv_cancel₀ hu0.ne'
    have h3 : 2*(u*L) < u^2 - 1 := by nlinarith
    rw [hcq, div_mul_eq_mul_div, div_lt_iff₀ hu2, hqu]; nlinarith
  have hw1 : q - 1 = u := rfl
  have e1 : 1 + (q-1)*(g/2) = q/2 := by rw [hw1, hg, hqu]; field_simp; ring
  have e2 : 1 - g/2 = q/(2*u) := by rw [hg, hqu]; field_simp; ring
  have e3 : 1 + (q-1)*g = u := by rw [hw1, hg]; field_simp; ring
  have e4 : 1 - g = 1/u := by rw [hg]; field_simp; ring
  have x1 : chi c q (g/2) = 0 := by
    unfold chi
    rw [e1, e2, Real.log_div hq0.ne' two_ne_zero, Real.log_div hq0.ne' (by positivity), Real.log_mul two_ne_zero hu0.ne', ← hL]
    linarith
  have x2 : chi c q g = 0 := by
    unfold chi
    rw [e3, e4, one_div, Real.log_inv, ← hL]; linarith
  have symm : ∀ x, PP q (g-x) = PP q x := by
    intro x; unfold PP
    have : (q-1)*g = q - 2 := by rw [hw1, hg, hqu]; field_simp; ring
    linear_combination (2*x - g) * this
  have Pinc : ∀ x y, 0 ≤ x → x < y → y ≤ g/2 → PP q x < PP q y := by
    intro x y h0 h1 h2
    have e : PP q y - PP q x = (y-x)*((q-2)-(q-1)*(x+y)) := by unfold PP; ring
    have h3 : (q-1)*g = q - 2 := by rw [hw1, hg, hqu]; field_simp; ring
    have h4 : (q-1)*(x+y) < (q-1)*g := by apply mul_lt_mul_of_pos_left <;> linarith
    have := mul_pos (show 0 < y - x by linarith) (show 0 < (q-2)-(q-1)*(x+y) by linarith)
    linarith
  have Pdec : ∀ x y, g/2 ≤ x → x < y → PP q y < PP q x := by
    intro x y h1 h2
    have e : PP q y - PP q x = (y-x)*((q-2)-(q-1)*(x+y)) := by unfold PP; ring
    have h3 : (q-1)*g = q - 2 := by rw [hw1, hg, hqu]; field_simp; ring
    have h4 : (q-1)*g < (q-1)*(x+y) := by apply mul_lt_mul_of_pos_left <;> linarith
    have := mul_neg_of_pos_of_neg (show 0 < y - x by linarith) (show (q-2)-(q-1)*(x+y) < 0 by linarith)
    linarith
  have P0 : PP q 0 = 1 := by simp [PP]
  have mid : q < c * PP q (g/2) := by
    by_contra hcon
    push Not at hcon
    have := chi_anti (c := c) hq0 le_rfl (show g/2 < 1 by linarith) (fun x h1 h2 => by
      have := Pinc x (g/2) h1.le h2 le_rfl
      have : c * PP q x < c * PP q (g/2) := by gcongr
      linarith) ⟨le_rfl, by positivity⟩ ⟨by positivity, le_rfl⟩ (by positivity)
    rw [x1, chi_zero] at this; exact absurd this (lt_irrefl _)
  obtain ⟨α1, ⟨a1, a2⟩, a3⟩ : q/c ∈ PP q '' Set.Ioo 0 (g/2) := by
    apply intermediate_value_Ioo (by positivity) (PP_cont q).continuousOn
    constructor
    · rw [P0, lt_div_iff₀ hc0]; linarith
    · rw [div_lt_iff₀ hc0]; linarith
  have a3' : c * PP q α1 = q := by rw [a3]; field_simp
  set α2 := g - α1 with hα2
  have a4 : c * PP q α2 = q := by rw [hα2, symm]; exact a3'
  have n1 := chi_anti (c := c) hq0 le_rfl (show α1 < 1 by linarith) (fun x h1 h2 => by
      have := Pinc x α1 h1.le h2 a2.le
      have : c * PP q x < c * PP q α1 := by gcongr
      linarith)
  have n2 := chi_mono (c := c) hq0 a1.le (show g/2 < 1 by linarith) (fun x h1 h2 => by
      have := Pinc α1 x a1.le h1 h2.le
      have : c * PP q α1 < c * PP q x := by gcongr
      linarith)
  have n3 := chi_mono (c := c) hq0 (show 0 ≤ g/2 by positivity) (show α2 < 1 by linarith) (fun x h1 h2 => by
      have := Pdec x α2 h1.le h2
      have : c * PP q α2 < c * PP q x := by gcongr
      linarith)
  have n4 : ∀ b, b < 1 → StrictAntiOn (chi c q) (Set.Icc α2 b) := fun b hb =>
    chi_anti (c := c) hq0 (by linarith) hb (fun x h1 h2 => by
      have := Pdec α2 x (by linarith) h1
      have : c * PP q x < c * PP q α2 := by gcongr
      linarith)
  have s1 : ∀ x, 0 < x → x < g/2 → chi c q x < 0 := by
    intro x h1 h2
    rcases le_or_gt x α1 with h3 | h3
    · have := n1 ⟨le_rfl, a1.le⟩ ⟨h1.le, h3⟩ h1; rwa [chi_zero] at this
    · have := n2 ⟨h3.le, h2.le⟩ ⟨a2.le, le_rfl⟩ h2; rwa [x1] at this
  have s2 : ∀ x, g/2 < x → x < g → 0 < chi c q x := by
    intro x h1 h2
    rcases le_or_gt x α2 with h3 | h3
    · have := n3 ⟨le_rfl, by linarith⟩ ⟨h1.le, h3⟩ h1; rwa [x1] at this
    · have := n4 g g1 ⟨h3.le, h2.le⟩ ⟨by linarith, le_rfl⟩ h2; rwa [x2] at this
  have s3 : ∀ x, g < x → x < 1 → chi c q x < 0 := by
    intro x h1 h2
    have := n4 x h2 ⟨by linarith, h1.le⟩ ⟨by linarith, le_rfl⟩ h1; rwa [x2] at this
  have hR : ∀ a, 0 ≤ a → (1-a)/q ≤ 1/c := by
    intro a ha
    calc (1-a)/q ≤ 1/q := by gcongr; linarith
      _ ≤ 1/c := one_div_le_one_div_of_le hc0 cq.le
  have d1 := (FF_R1 hc0 hq0 le_rfl (show g/2 ≤ 1 by linarith) (hR 0 le_rfl)).2 s1
  have d2 := (FF_R1 hc0 hq0 (show 0 ≤ g/2 by positivity) g1.le (hR _ (by positivity))).1 s2
  have d3 := (FF_R1 (b := 1) hc0 hq0 g0.le le_rfl (hR _ g0.le)).2 s3
  have feq : FF c q g = FF c q 0 := by
    have t1 : th c q (1-0) = 1/q := by
      unfold th; rw [sub_zero]; exact min_eq_left (one_div_le_one_div_of_le hc0 cq.le)
    have t2 : th c q (1-g) = (1-g)/q := by unfold th; exact min_eq_left (hR g g0.le)
    rw [FF_eq, FF_eq, t1, t2, gg_zero, e4]
    have hexp : Real.exp (-c*g) = (u^2)⁻¹ := by
      rw [show -c*g = -(2*L) by linarith, Real.exp_neg, show 2*L = L + L by ring, Real.exp_add, hL, Real.exp_log hu0]; ring
    have l1 : Real.log ((1-Real.exp (-c*g))/g) = Real.log q - L := by
      rw [hexp, show (1-(u^2)⁻¹)/g = q/u by rw [hg, hqu]; field_simp; ring, Real.log_div hq0.ne' hu0.ne']
    have l2 : Real.log (1/u/q) = -L - Real.log q := by
      rw [Real.log_div (by positivity) hq0.ne', one_div, Real.log_inv]
    have l3 : Real.log (1/q) = - Real.log q := by rw [one_div, Real.log_inv]
    unfold gg AA hh
    rw [l1, l2, l3]
    have hcL : c = 2*u*L/(u-1) := by rw [hcq]; ring
    generalize Real.log q = M
    rw [hcL, hg, hqu]
    field_simp
    ring
  refine ⟨g0, g1, c2, cq, (rho_chi hq0 g0.le g1).2.2.1 x2, feq, ?_, ?_⟩
  · intro α h0 h1 h2 h3
    have h0' : 0 < α := lt_of_le_of_ne h0 (Ne.symm h2)
    rcases le_or_gt α (g/2) with h4 | h4
    · exact d1 ⟨le_rfl, by positivity⟩ ⟨h0, h4⟩ h0'
    · rw [← feq]
      rcases lt_or_gt_of_ne h3 with h5 | h5
      · exact d2 ⟨h4.le, h5.le⟩ ⟨by linarith, le_rfl⟩ h5
      · exact d3 ⟨le_rfl, g1.le⟩ ⟨h5.le, h1⟩ h5
  · have : chi c 1 (g/2) = chi c q (g/2) + Real.log (1+(q-1)*(g/2)) := by
      unfold chi; simp; ring
    rw [this, x1, e1, zero_add]
    exact Real.log_pos (by linarith)

end calc2
end Stp

namespace Stp
section assemble
open Classical

lemma _root_.Finset.sum_union_le {ι : Type*} [DecidableEq ι] {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) (s t : Finset ι) :
    ∑ i ∈ s ∪ t, f i ≤ ∑ i ∈ s, f i + ∑ i ∈ t, f i := by
  rw [← Finset.sum_union_inter]
  have := Finset.sum_nonneg (s := s ∩ t) (fun i _ => hf i)
  linarith

def kap (c w a : ℝ) : ℝ := w * AA c (th c w (1-a))

lemma AA_bd {c θ : ℝ} (hc : 0 < c) (h0 : 0 ≤ θ) (h1 : θ ≤ 1/c) : 0 ≤ AA c θ ∧ AA c θ ≤ 1/c := by
  have h2 : c*θ ≤ 1 := by rw [le_div_iff₀ hc] at h1; linarith
  unfold AA
  constructor
  · nlinarith
  · have : 0 ≤ c*θ^2/2 := by positivity
    linarith

lemma Psi_shift (c w s : ℝ) (x : ℝ × ℝ) :
    Psi c w (w*s) x = Psi c w w x + (s-1)*kap c w (x.1+x.2) := by
  unfold Psi kap; rw [show 1-(x.1+x.2) = 1-x.1-x.2 by ring]; ring

lemma Psi_le {c w α α' : ℝ} (hc : 0 < c) (h0 : 0 ≤ α) (h1 : 0 ≤ α') : Psi c w w (α, α') ≤ FF c w (α+α') := by
  rw [FF_eq]; unfold Psi
  simp only
  rw [show 1-(α+α') = 1-α-α' by ring]
  linarith [gg_super hc h0 h1]

lemma Psi_lt {c w α α' : ℝ} (hc : 0 < c) (h0 : 0 < α) (h1 : 0 < α') : Psi c w w (α, α') < FF c w (α+α') := by
  rw [FF_eq]; unfold Psi
  simp only
  rw [show 1-(α+α') = 1-α-α' by ring]
  linarith [gg_super_lt hc h0 h1]

lemma exp_le_sq {x : ℝ} (hx : |x| ≤ 1) : Real.exp x - 1 ≤ x + x^2 := by
  have := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le hx)).2; linarith

/-- removing the tilt -/
lemma untilt {c w s t κ ρ : ℝ} (hc : 0 < c) (hw : 0 < w) {n : ℕ} (hcn : c < n) (ht : 0 ≤ t)
    (T : Finset (Finset (Fin n × Fin n))) :
    ∑ A ∈ T.filter (fun A => ρ < s*((cnt A : ℝ)/n - κ)), wt c w A ≤
      Real.exp (-(n*(t*(s*κ+ρ)))) * ∑ A ∈ T, wt c (w*Real.exp (s*t)) A := by
  have hn0 : (0:ℝ) < n := hc.trans hcn
  rw [Finset.mul_sum]
  refine le_trans (Finset.sum_le_sum ?_) (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun A _ _ => mul_nonneg (Real.exp_pos _).le (wt_nonneg hc hcn (by positivity) A)))
  intro A hA
  rw [Finset.mem_filter] at hA
  have h1 := hA.2
  unfold wt
  rw [mul_pow, ← Real.exp_nat_mul]
  have h2 : 1 ≤ Real.exp (-(n*(t*(s*κ+ρ)))) * Real.exp ((cnt A:ℝ)*(s*t)) := by
    rw [← Real.exp_add, Real.one_le_exp_iff]
    have h3 : s*κ+ρ ≤ s*((cnt A:ℝ)/n) := by linarith
    have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ (n:ℝ)*t by positivity)
    have h5 : (n:ℝ)*t*(s*((cnt A:ℝ)/n)) = (cnt A:ℝ)*(s*t) := by field_simp
    linarith
  have h6 : 0 ≤ rr c n ^ A.card * w^cnt A := mul_nonneg (pow_nonneg (rr_nonneg hc hcn) _) (by positivity)
  calc _ = rr c n ^ A.card * w^cnt A * 1 := by ring
    _ ≤ rr c n ^ A.card * w^cnt A * (Real.exp (-(n*(t*(s*κ+ρ)))) * Real.exp ((cnt A:ℝ)*(s*t))) := by gcongr
    _ = _ := by ring

/-- near zero, far in the component count -/
lemma far_zero {c w f ρ s : ℝ} (hc : 0 < c) (hw : 0 < w) (hρ : 0 < ρ) (hs : |s| = 1) (hf : FF c w 0 ≤ f) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ ε0 : ℝ, 0 < ε0 ∧ ∀ ε, 0 < ε → ε ≤ ε0 → ∀ᶠ n : ℕ in atTop, c < n ∧
      ∑ A ∈ ((Es n).filter (fun A => (lar A : ℝ)/n ≤ ε)).filter (fun A => ρ < s*((cnt A : ℝ)/n - kap c w 0)), wt c w A
        ≤ nrm n * Real.exp (n*(f-δ)) := by
  have hb := AA_bd hc (show 0 ≤ th c w (1-0) from le_min (by positivity) (by positivity)) (min_le_right _ _)
  set κ := kap c w 0 with hκ
  have hκ0 : 0 ≤ κ := mul_nonneg hw.le hb.1
  set t := min 1 (ρ/(2*(κ+1))) with ht
  have ht0 : 0 < t := lt_min one_pos (by positivity)
  have ht1 : t ≤ 1 := min_le_left _ _
  have ht2 : t*κ ≤ ρ/2 := by
    have : t ≤ ρ/(2*(κ+1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this; nlinarith
  have hst : |s*t| ≤ 1 := by rw [abs_mul, hs, one_mul, abs_of_pos ht0]; exact ht1
  have hs2 : s^2 = 1 := by rw [← sq_abs, hs]; norm_num
  have hneg : Psi c w (w*Real.exp (s*t)) (0,0) < f + t*(s*κ+ρ) := by
    rw [Psi_shift]
    simp only [add_zero]
    have h1 := exp_le_sq hst
    have h2 := mul_le_mul_of_nonneg_right h1 hκ0
    have h3 : (s*t+(s*t)^2)*κ = t*(s*κ) + t*(t*κ) := by rw [mul_pow, hs2]; ring
    have h4 : t*(t*κ) ≤ t*(ρ/2) := by gcongr
    have h5 : 0 < t*ρ := by positivity
    have h6 : Psi c w w (0,0) = FF c w 0 := rfl
    rw [← hκ, h6]
    linarith
  obtain ⟨δ, hδ, ε0, hε0, H⟩ := U2 hc hw (show 0 < w*Real.exp (s*t) by positivity) hneg
  refine ⟨δ, hδ, ε0, hε0, fun ε h1 h2 => ?_⟩
  filter_upwards [H ε h1 h2] with n hn
  refine ⟨hn.1, (untilt hc hw hn.1 ht0.le _).trans ?_⟩
  refine (mul_le_mul_of_nonneg_left hn.2 (Real.exp_pos _).le).trans (le_of_eq ?_)
  rw [mul_left_comm, ← Real.exp_add]; congr 2; ring

/-- near a positive maximiser, far in the component count -/
lemma far_pos {c w f ρ a a2 : ℝ} (hc : 0 < c) (hw : 0 < w) (hρ : 0 < ρ) (ha : 0 < a) (ha1 : a ≤ 1)
    (hf : ∀ α, 0 ≤ α → α ≤ 1 → α ≠ a → α ≠ a2 → FF c w α < f) (hfa : FF c w a ≤ f) (hfa2 : FF c w a2 ≤ f) :
    ∃ r : ℝ, 0 < r ∧ r ≤ ρ ∧ ∀ s : ℝ, |s| = 1 → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, c < n ∧
      ∑ A ∈ ((Es n).filter (fun A => (lar A : ℝ)/n ∈ Set.Icc (a-r) (min (a+r) 1))).filter
        (fun A => ρ < s*((cnt A : ℝ)/n - kap c w a)), wt c w A ≤ nrm n * Real.exp (n*(f-δ)) := by
  obtain ⟨r0, hr0, hr02⟩ : ∃ r0 : ℝ, 0 < r0 ∧ ∀ α, |α-a| ≤ r0 → α = a2 → α = a := by
    by_cases h : a2 = a
    · exact ⟨1, one_pos, fun α _ h2 => h2.trans h⟩
    · refine ⟨|a2-a|/2, by have := abs_pos.2 (sub_ne_zero.2 h); positivity, fun α h1 h2 => ?_⟩
      subst h2
      have := abs_pos.2 (sub_ne_zero.2 h); linarith
  set r := min ρ (min (a/2) r0) with hr
  have hrp : 0 < r := lt_min hρ (lt_min (by positivity) hr0)
  have r1 : r ≤ ρ := min_le_left _ _
  have r2 : r ≤ a/2 := (min_le_right _ _).trans (min_le_left _ _)
  have r3 : r ≤ r0 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨r, hrp, r1, fun s hs => ?_⟩
  have kb : ∀ x, x ≤ 1 → 0 ≤ kap c w x ∧ kap c w x ≤ w*(1/c) := by
    intro x hx
    have hb := AA_bd hc (show 0 ≤ th c w (1-x) from le_min (div_nonneg (by linarith) hw.le) (by positivity)) (min_le_right _ _)
    exact ⟨mul_nonneg hw.le hb.1, mul_le_mul_of_nonneg_left hb.2 hw.le⟩
  set K := w*(1/c) with hK
  have hK0 : 0 < K := by positivity
  set κ := kap c w a with hκ
  obtain ⟨hκ0, hκ1⟩ := kb a ha1
  have hle : ∀ x y : ℝ, a - r ≤ x → x ≤ min (a+r) 1 → 0 ≤ y → x + y ≤ 1 → Psi c w w (x,y) ≤ f := by
    intro x y h1 h2 h3 h4
    refine (Psi_le hc (by linarith) h3).trans ?_
    by_cases h5 : x+y = a
    · rw [h5]; exact hfa
    · by_cases h6 : x+y = a2
      · rw [h6]; exact hfa2
      · exact (hf _ (by linarith) h4 h5 h6).le
  -- compact set of points with wrong density
  set S : Set (ℝ × ℝ) := ((Set.Icc (a-r) (min (a+r) 1) ×ˢ Set.Icc 0 1) ∩ {x | x.1 + x.2 ≤ 1}) ∩
      {x | ρ/2 ≤ |kap c w (x.1+x.2) - κ|} with hS
  have kc : Continuous (kap c w) := by
    have := th_cont c w
    unfold kap AA; fun_prop
  have hSc : IsCompact S := ((isCompact_Icc.prod isCompact_Icc).inter_right (isClosed_le (by fun_prop) (by fun_prop))).inter_right
    (isClosed_le continuous_const (by fun_prop))
  have hS0 : ∀ x ∈ S, 0 ≤ x.1 ∧ 0 ≤ x.2 ∧ x.1 + x.2 ≤ 1 := by
    rintro ⟨x, y⟩ ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    exact ⟨by have := h1.1; simp only at this ⊢; linarith, h2.1, h3⟩
  obtain ⟨δ', hδ', hgap⟩ : ∃ δ' : ℝ, 0 < δ' ∧ ∀ x ∈ S, Psi c w w x ≤ f - δ' := by
    rcases S.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun x hx => by rw [h] at hx; exact absurd hx (Set.notMem_empty x)⟩
    · obtain ⟨x0, hx0, hmax⟩ := hSc.exists_isMaxOn h (Psi_cont hc hw w hS0)
      refine ⟨f - Psi c w w x0, ?_, fun x hx => by have := hmax hx; simp only [Set.mem_ofPred_eq] at this; linarith⟩
      obtain ⟨x, y⟩ := x0
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hx0
      simp only [Set.mem_ofPred_eq] at h1 h2 h3 h4
      have hx0 : 0 < x := by linarith [h1.1]
      rw [sub_pos]
      rcases h2.1.eq_or_lt with h5 | h5
      · subst h5
        rw [add_zero] at h4
        have hxa : x ≠ a := by intro h; rw [h, ← hκ, sub_self, abs_zero] at h4; linarith
        have hxa2 : x ≠ a2 := by
          intro h; apply hxa
          apply hr02 x _ h
          have := h1.2.trans (min_le_left _ _)
          rw [abs_le]; constructor <;> linarith [h1.1]
        exact hf x hx0.le (h1.2.trans (min_le_right _ _)) hxa hxa2
      · refine (Psi_lt hc hx0 h5).trans_le ?_
        by_cases h6 : x+y = a
        · rw [h6]; exact hfa
        · by_cases h7 : x+y = a2
          · rw [h7]; exact hfa2
          · exact (hf _ (by linarith) h3 h6 h7).le
  set t := min 1 (min (ρ/(4*(K+1))) (δ'/(4*(K+1)))) with ht
  have ht0 : 0 < t := lt_min one_pos (lt_min (by positivity) (by positivity))
  have ht1 : t ≤ 1 := min_le_left _ _
  have ht2 : t*(4*(K+1)) ≤ ρ := by
    have : t ≤ ρ/(4*(K+1)) := (min_le_right _ _).trans (min_le_left _ _)
    rwa [le_div_iff₀ (by positivity)] at this
  have ht3 : t*(4*(K+1)) ≤ δ' := by
    have : t ≤ δ'/(4*(K+1)) := (min_le_right _ _).trans (min_le_right _ _)
    rwa [le_div_iff₀ (by positivity)] at this
  have hst : |s*t| ≤ 1 := by rw [abs_mul, hs, one_mul, abs_of_pos ht0]; exact ht1
  have hs2 : s^2 = 1 := by rw [← sq_abs, hs]; norm_num
  have hsl := abs_le.1 hs.le
  have tρ : 0 < t*ρ := by positivity
  have hneg : ∀ x ∈ Set.Icc (a-r) (min (a+r) 1), ∀ y, 0 ≤ y → x + y ≤ 1 →
      Psi c w (w*Real.exp (s*t)) (x,y) < f + t*(s*κ+ρ) := by
    intro x hx y hy hxy
    rw [Psi_shift]
    simp only
    obtain ⟨k0, k1⟩ := kb (x+y) hxy
    set k := kap c w (x+y) with hk
    have h1 := exp_le_sq hst
    have h2 := mul_le_mul_of_nonneg_right h1 k0
    have h3 : (s*t+(s*t)^2)*k = t*(s*k) + t*(t*k) := by rw [mul_pow, hs2]; ring
    have h4 : t*(t*k) ≤ t*(ρ/4) := by
      gcongr
      have : t*k ≤ t*K := by gcongr
      linarith
    by_cases hclose : |k-κ| < ρ/2
    · have h5 := hle x y hx.1 hx.2 hy hxy
      have h6 : s*(k-κ) ≤ ρ/2 := by
        calc s*(k-κ) ≤ |s*(k-κ)| := le_abs_self _
          _ = |k-κ| := by rw [abs_mul, hs, one_mul]
          _ ≤ _ := hclose.le
      have h7 := mul_le_mul_of_nonneg_left h6 ht0.le
      linarith
    · push Not at hclose
      have hm : (x,y) ∈ S := ⟨⟨⟨hx, ⟨hy, by linarith [hx.1]⟩⟩, hxy⟩, hclose⟩
      have h5 := hgap _ hm
      have h6 : t*(s*k) ≤ t*K := by gcongr; nlinarith
      have h7 : -(t*K) ≤ t*(s*κ) := by
        have : -K ≤ s*κ := by nlinarith
        have := mul_le_mul_of_nonneg_left this ht0.le
        linarith
      have h8 : t*(t*k) ≤ 1*(t*K) := by gcongr
      linarith
  obtain ⟨δ, hδ, H⟩ := U1 hc hw (show 0 < w*Real.exp (s*t) by positivity) (show 0 < a/2 by positivity)
    (isCompact_Icc (a := a-r) (b := min (a+r) 1)) (fun x hx => ⟨by linarith [hx.1], hx.2.trans (min_le_right _ _)⟩) hneg
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [H] with n hn
  have hn2 : ∑ A ∈ (Es n).filter (fun A => (lar A : ℝ)/n ∈ Set.Icc (a-r) (min (a+r) 1)), wt c (w*Real.exp (s*t)) A ≤
      nrm n * Real.exp (n*(f + t*(s*κ+ρ) - δ)) := by convert hn.2
  refine ⟨hn.1, (untilt hc hw hn.1 ht0.le _).trans ?_⟩
  refine (mul_le_mul_of_nonneg_left hn2 (Real.exp_pos _).le).trans (le_of_eq ?_)
  rw [mul_left_comm, ← Real.exp_add]; congr 2; ring

/-- the exponential concentration on the phases a1, a2 -/
theorem far_bound {c w f ρ a1 a2 : ℝ} (hc : 0 < c) (hw : 0 < w) (hρ : 0 < ρ)
    (h1 : 0 ≤ a1) (h1' : a1 ≤ 1) (h2 : 0 ≤ a2) (h2' : a2 ≤ 1)
    (hf : ∀ α, 0 ≤ α → α ≤ 1 → α ≠ a1 → α ≠ a2 → FF c w α < f) (hf1 : FF c w a1 = f) (hf2 : FF c w a2 = f) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, c < n ∧
      ∑ A ∈ (Es n).filter (fun A => ¬ (|(lar A : ℝ)/n - a1| ≤ ρ ∧ |(cnt A : ℝ)/n - kap c w a1| ≤ ρ) ∧
        ¬ (|(lar A : ℝ)/n - a2| ≤ ρ ∧ |(cnt A : ℝ)/n - kap c w a2| ≤ ρ)), wt c w A
        ≤ nrm n * Real.exp (n*(f-δ)) := by
  -- pieces around positive maximisers
  have piece : ∀ a b, 0 ≤ a → a ≤ 1 → (∀ α, 0 ≤ α → α ≤ 1 → α ≠ a → α ≠ b → FF c w α < f) → FF c w a = f → FF c w b = f →
      ∃ r : ℝ, 0 < r ∧ r ≤ ρ ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, c < n ∧
      ∑ A ∈ (Es n).filter (fun A => 0 < a ∧ |(lar A : ℝ)/n - a| ≤ r ∧ ρ < |(cnt A : ℝ)/n - kap c w a|), wt c w A
        ≤ 2 * (nrm n * Real.exp (n*(f-δ))) := by
    intro a b ha ha1 hab hfa hfb
    rcases ha.eq_or_lt with h | h
    · refine ⟨ρ, hρ, le_rfl, 1, one_pos, ?_⟩
      filter_upwards [const_small (c+1) (δ := 1) one_pos] with n hn
      refine ⟨by linarith, ?_⟩
      rw [Finset.filter_eq_empty_iff.2, Finset.sum_empty]
      · have := nrm_pos n; positivity
      · rintro A _ ⟨h3, -⟩; linarith
    · obtain ⟨r, hr, hr1, H⟩ := far_pos hc hw hρ h ha1 hab hfa.le hfb.le
      obtain ⟨δ1, hδ1, H1⟩ := H 1 (by simp)
      obtain ⟨δ2, hδ2, H2⟩ := H (-1) (by simp)
      refine ⟨r, hr, hr1, min δ1 δ2, lt_min hδ1 hδ2, ?_⟩
      filter_upwards [H1, H2] with n g1 g2
      have hcn := g1.1
      have hn0 : (0:ℝ) < n := hc.trans hcn
      refine ⟨hcn, ?_⟩
      have wn := fun A => wt_nonneg hc hcn hw.le (n := n) A
      have m1 : nrm n * Real.exp (n*(f-δ1)) ≤ nrm n * Real.exp (n*(f-min δ1 δ2)) := by
        have := (nrm_pos n).le
        gcongr; exact min_le_left _ _
      have m2 : nrm n * Real.exp (n*(f-δ2)) ≤ nrm n * Real.exp (n*(f-min δ1 δ2)) := by
        have := (nrm_pos n).le
        gcongr; exact min_le_right _ _
      have hsub : (Es n).filter (fun A => 0 < a ∧ |(lar A : ℝ)/n - a| ≤ r ∧ ρ < |(cnt A : ℝ)/n - kap c w a|) ⊆
          (((Es n).filter (fun A => (lar A : ℝ)/n ∈ Set.Icc (a-r) (min (a+r) 1))).filter
            (fun A => ρ < 1*((cnt A : ℝ)/n - kap c w a))) ∪
          (((Es n).filter (fun A => (lar A : ℝ)/n ∈ Set.Icc (a-r) (min (a+r) 1))).filter
            (fun A => ρ < (-1)*((cnt A : ℝ)/n - kap c w a))) := by
        intro A hA
        rw [Finset.mem_filter] at hA
        obtain ⟨hA0, -, hA1, hA2⟩ := hA
        rw [abs_le] at hA1
        have hl1 : (lar A:ℝ)/n ≤ 1 := by rw [div_le_one hn0]; exact_mod_cast lar_le_n A
        rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
        have hI : (lar A : ℝ)/n ∈ Set.Icc (a-r) (min (a+r) 1) := ⟨by linarith, le_min (by linarith) hl1⟩
        rcases lt_abs.1 hA2 with h3 | h3
        · exact Or.inl ⟨⟨hA0, hI⟩, by linarith⟩
        · exact Or.inr ⟨⟨hA0, hI⟩, by linarith⟩
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun A _ _ => wn A)).trans ?_
      refine (Finset.sum_union_le wn _ _).trans ?_
      linarith [g1.2, g2.2]
  obtain ⟨r1, hr1, hr1ρ, δ1, hδ1, H1⟩ := piece a1 a2 h1 h1' hf hf1 hf2
  obtain ⟨r2, hr2, hr2ρ, δ2, hδ2, H2⟩ := piece a2 a1 h2 h2' (fun α g1 g2 g3 g4 => hf α g1 g2 g4 g3) hf2 hf1
  -- piece around zero
  have F0 : FF c w 0 ≤ f := by
    by_cases g1 : (0:ℝ) = a1
    · rw [g1]; exact hf1.le
    · by_cases g2 : (0:ℝ) = a2
      · rw [g2]; exact hf2.le
      · exact (hf 0 le_rfl zero_le_one g1 g2).le
  obtain ⟨ε1, hε1, hε1ρ, δ0, hδ0, H0⟩ : ∃ ε1 : ℝ, 0 < ε1 ∧ ε1 ≤ ρ ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, c < n ∧
      ∑ A ∈ (Es n).filter (fun A => (lar A : ℝ)/n ≤ ε1 ∧ ((0 = a1 ∨ 0 = a2) → ρ < |(cnt A : ℝ)/n - kap c w 0|)), wt c w A
        ≤ 2 * (nrm n * Real.exp (n*(f-δ))) := by
    by_cases g : (0:ℝ) = a1 ∨ (0:ℝ) = a2
    · obtain ⟨d1, hd1, e1, he1, G1⟩ := far_zero hc hw hρ (s := 1) (by simp) F0
      obtain ⟨d2, hd2, e2, he2, G2⟩ := far_zero hc hw hρ (s := -1) (by simp) F0
      refine ⟨min ρ (min e1 e2), lt_min hρ (lt_min he1 he2), min_le_left _ _, min d1 d2, lt_min hd1 hd2, ?_⟩
      filter_upwards [G1 _ (lt_min hρ (lt_min he1 he2)) ((min_le_right _ _).trans (min_le_left _ _)),
        G2 _ (lt_min hρ (lt_min he1 he2)) ((min_le_right _ _).trans (min_le_right _ _))] with n g1 g2
      have hcn := g1.1
      refine ⟨hcn, ?_⟩
      have wn := fun A => wt_nonneg hc hcn hw.le (n := n) A
      have m1 : nrm n * Real.exp (n*(f-d1)) ≤ nrm n * Real.exp (n*(f-min d1 d2)) := by
        have := (nrm_pos n).le
        gcongr; exact min_le_left _ _
      have m2 : nrm n * Real.exp (n*(f-d2)) ≤ nrm n * Real.exp (n*(f-min d1 d2)) := by
        have := (nrm_pos n).le
        gcongr; exact min_le_right _ _
      refine (Finset.sum_le_sum_of_subset_of_nonneg (t :=
          (((Es n).filter (fun A => (lar A : ℝ)/n ≤ min ρ (min e1 e2))).filter
            (fun A => ρ < 1*((cnt A : ℝ)/n - kap c w 0))) ∪
          (((Es n).filter (fun A => (lar A : ℝ)/n ≤ min ρ (min e1 e2))).filter
            (fun A => ρ < (-1)*((cnt A : ℝ)/n - kap c w 0)))) ?_ (fun A _ _ => wn A)).trans ?_
      · intro A hA
        rw [Finset.mem_filter] at hA
        obtain ⟨hA0, hA1, hA2⟩ := hA
        rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
        rcases lt_abs.1 (hA2 g) with h3 | h3
        · exact Or.inl ⟨⟨hA0, hA1⟩, by linarith⟩
        · exact Or.inr ⟨⟨hA0, hA1⟩, by linarith⟩
      · refine (Finset.sum_union_le wn _ _).trans ?_
        linarith [g1.2, g2.2]
    · push Not at g
      have : Psi c w w (0,0) < f := hf 0 le_rfl zero_le_one g.1 g.2
      obtain ⟨δ, hδ, e0, he0, G⟩ := U2 hc hw hw this
      refine ⟨min ρ e0, lt_min hρ he0, min_le_left _ _, δ, hδ, ?_⟩
      filter_upwards [G _ (lt_min hρ he0) (min_le_right _ _)] with n g1
      refine ⟨g1.1, ?_⟩
      refine (Finset.sum_le_sum_of_subset_of_nonneg (t := (Es n).filter (fun A => (lar A : ℝ)/n ≤ min ρ e0)) ?_
        (fun A _ _ => wt_nonneg hc g1.1 hw.le A)).trans ?_
      · intro A hA
        rw [Finset.mem_filter] at hA ⊢
        exact ⟨hA.1, hA.2.1⟩
      · have := nrm_pos n
        have : 0 < nrm n * Real.exp (n*(f-δ)) := by positivity
        linarith [g1.2]
  -- the middle piece
  set Dd : Set ℝ := Set.Icc ε1 1 ∩ ({x | 0 < a1 → r1 ≤ |x-a1|} ∩ {x | 0 < a2 → r2 ≤ |x-a2|}) with hD
  have cl : ∀ a r : ℝ, IsClosed {x : ℝ | 0 < a → r ≤ |x-a|} := by
    intro a r
    by_cases h : 0 < a
    · simp only [h, true_imp_iff]; exact isClosed_le continuous_const (by fun_prop)
    · simp only [h, false_imp_iff]; exact isClosed_univ
  have hDc : IsCompact Dd := isCompact_Icc.inter_right ((cl _ _).inter (cl _ _))
  obtain ⟨δ3, hδ3, H3⟩ := U1 (w' := w) (f := f) hc hw hw hε1 hDc Set.inter_subset_left (by
    intro x hx y hy hxy
    have hx0 : 0 < x := hε1.trans_le hx.1.1
    have n1 : x ≠ a1 := by
      intro h; have := hx.2.1 (h ▸ hx0); rw [h, sub_self, abs_zero] at this; linarith
    have n2 : x ≠ a2 := by
      intro h; have := hx.2.2 (h ▸ hx0); rw [h, sub_self, abs_zero] at this; linarith
    rcases hy.eq_or_lt with h | h
    · subst h; exact hf x hx0.le hx.1.2 n1 n2
    · refine (Psi_lt hc hx0 h).trans_le ?_
      by_cases h6 : x+y = a1
      · rw [h6]; exact hf1.le
      · by_cases h7 : x+y = a2
        · rw [h7]; exact hf2.le
        · exact (hf _ (by linarith) hxy h6 h7).le)
  set δ := min (min δ0 δ1) (min δ2 δ3) with hδ
  have hδp : 0 < δ := lt_min (lt_min hδ0 hδ1) (lt_min hδ2 hδ3)
  refine ⟨δ/2, by positivity, ?_⟩
  filter_upwards [H0, H1, H2, H3, const_small (Real.log 7) (δ := δ/2) (by positivity)] with n g0 g1 g2 g3 g4
  have hcn := g0.1
  have hn0 : (0:ℝ) < n := hc.trans hcn
  refine ⟨hcn, ?_⟩
  have wn := fun A => wt_nonneg hc hcn hw.le (n := n) A
  have mm : ∀ d, δ ≤ d → nrm n * Real.exp (n*(f-d)) ≤ nrm n * Real.exp (n*(f-δ)) := by
    intro d hd
    have := (nrm_pos n).le
    gcongr
  have m0 := mm δ0 ((min_le_left _ _).trans (min_le_left _ _))
  have m1 := mm δ1 ((min_le_left _ _).trans (min_le_right _ _))
  have m2 := mm δ2 ((min_le_right _ _).trans (min_le_left _ _))
  have m3 := mm δ3 ((min_le_right _ _).trans (min_le_right _ _))
  refine (Finset.sum_le_sum_of_subset_of_nonneg (t :=
    ((Es n).filter (fun A => (lar A : ℝ)/n ≤ ε1 ∧ ((0 = a1 ∨ 0 = a2) → ρ < |(cnt A : ℝ)/n - kap c w 0|)) ∪
     (Es n).filter (fun A => 0 < a1 ∧ |(lar A : ℝ)/n - a1| ≤ r1 ∧ ρ < |(cnt A : ℝ)/n - kap c w a1|)) ∪
    ((Es n).filter (fun A => 0 < a2 ∧ |(lar A : ℝ)/n - a2| ≤ r2 ∧ ρ < |(cnt A : ℝ)/n - kap c w a2|) ∪
     (Es n).filter (fun A => (lar A : ℝ)/n ∈ Dd))) ?_ (fun A _ _ => wn A)).trans ?_
  · intro A hA
    rw [Finset.mem_filter] at hA
    obtain ⟨hA0, hA1, hA2⟩ := hA
    have hl1 : (lar A:ℝ)/n ≤ 1 := by rw [div_le_one hn0]; exact_mod_cast lar_le_n A
    have hl0 : 0 ≤ (lar A:ℝ)/n := by positivity
    simp only [Finset.mem_union, Finset.mem_filter, hA0, true_and]
    by_cases c0 : (lar A : ℝ)/n ≤ ε1
    · left; left
      refine ⟨c0, ?_⟩
      have hsm : |(lar A:ℝ)/n - 0| ≤ ρ := by rw [sub_zero, abs_of_nonneg hl0]; linarith
      rintro (h | h)
      · rw [← h] at hA1; by_contra hcon; push Not at hcon; exact hA1 ⟨hsm, hcon⟩
      · rw [← h] at hA2; by_contra hcon; push Not at hcon; exact hA2 ⟨hsm, hcon⟩
    · by_cases c1 : 0 < a1 ∧ |(lar A : ℝ)/n - a1| ≤ r1
      · left; right
        refine ⟨c1.1, c1.2, ?_⟩
        by_contra hcon; push Not at hcon; exact hA1 ⟨c1.2.trans hr1ρ, hcon⟩
      · by_cases c2 : 0 < a2 ∧ |(lar A : ℝ)/n - a2| ≤ r2
        · right; left
          refine ⟨c2.1, c2.2, ?_⟩
          by_contra hcon; push Not at hcon; exact hA2 ⟨c2.2.trans hr2ρ, hcon⟩
        · right; right
          push Not at c0 c1 c2
          exact ⟨⟨c0.le, hl1⟩, fun h => (c1 h).le, fun h => (c2 h).le⟩
  · refine (Finset.sum_union_le wn _ _).trans ?_
    refine (add_le_add (Finset.sum_union_le wn _ _) (Finset.sum_union_le wn _ _)).trans ?_
    have h7 : 7 * (nrm n * Real.exp (n*(f-δ))) ≤ nrm n * Real.exp (n*(f-δ/2)) := by
      have e7 : (7:ℝ) ≤ Real.exp (δ/2*n) := by rw [← Real.log_le_iff_le_exp (by norm_num)]; exact g4
      have := nrm_pos n
      calc _ ≤ Real.exp (δ/2*n) * (nrm n * Real.exp (n*(f-δ))) := by gcongr
        _ = nrm n * (Real.exp (δ/2*n) * Real.exp (n*(f-δ))) := by ring
        _ = _ := by rw [← Real.exp_add]; congr 2; ring
    have g3' : ∑ A ∈ (Es n).filter (fun A => (lar A : ℝ)/n ∈ Dd), wt c w A ≤ nrm n * Real.exp (n*(f-δ3)) := by
      convert g3.2
    linarith [g0.2, g1.2, g2.2, g3']

end assemble
end Stp

namespace Stp
section near
open Classical

def tot (c w : ℝ) (n : ℕ) : ℝ := ∑ A ∈ Es n, wt c w A

lemma Y_add_ge2 {b φ : ℕ → ℝ} (hb : ∀ k, 0 ≤ b k) (hφ : ∀ k, 0 ≤ φ k) {a : ℝ} (ha : 0 ≤ a) {l m : ℕ} (hl : 1 ≤ l)
    (hm : l ≤ m) : Y b φ m + a * b l * Y b φ (m-l) ≤ Y b (fun k => φ k + dl a l k) m := by
  have hdl : ∀ k, 0 ≤ dl a l k := fun k => by simp only [dl]; split_ifs <;> simp [ha]
  rw [Y_conv]
  have h2 := Y_dl_ge (b := b) (a := a) (l := l) (j := l) hl le_rfl
  rw [Nat.sub_self, Y_zero, mul_one] at h2
  have h3 : Y b (dl a l) l = a * b l := mul_left_cancel₀ (by positivity) h2
  have hs : ({(m,0), (m-l,l)} : Finset (ℕ × ℕ)) ⊆ antidiagonal m := by
    intro x hx
    rw [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.HasAntidiagonal.mem_antidiagonal]
    rcases hx with rfl | rfl <;> simp only <;> omega
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum_of_subset_of_nonneg hs
    (fun x _ _ => mul_nonneg (Y_nonneg hb hφ x.1) (Y_nonneg hb hdl x.2)))
  rw [Finset.sum_pair (by intro h; have := congrArg Prod.snd h; simp only at this; omega)]
  simp only [Y_zero, h3]; ring

lemma sum_lar_eq_ge {c : ℝ} (hc : 0 < c) {n : ℕ} (hn : c < n) {w : ℝ} (hw : 0 ≤ w) {l j : ℕ} (hjl : j < l) (hln : l ≤ n) :
    n.factorial * (w * bs (rr c n) l * Y (bs (rr c n)) (trunc w j) (n-l)) ≤
      ∑ A ∈ (Es n).filter (fun A => lar A = l), wt c w A := by
  have hr := rr_nonneg hc hn
  have h1 := sum_lar_le (n := n) c hw l
  have h2 := sum_lar_le (n := n) c hw (l-1)
  have h3 : (E (univ : Finset (Fin n))).powerset.filter (fun A => lar A ≤ l) =
      (E (univ : Finset (Fin n))).powerset.filter (fun A => lar A ≤ l-1) ∪
      (E (univ : Finset (Fin n))).powerset.filter (fun A => lar A = l) := by
    rw [← Finset.filter_or]
    apply Finset.filter_congr
    intro A _; omega
  rw [h3, Finset.sum_union (by
    rw [Finset.disjoint_filter]; intro A _ h h'; omega), h2] at h1
  have h4 : trunc w l = fun k => trunc w (l-1) k + dl w l k := by
    funext k
    unfold trunc dl
    by_cases h : k = l
    · subst h; rw [if_pos le_rfl, if_neg (by omega), if_pos rfl, zero_add]
    · rw [if_neg h, add_zero]
      by_cases h' : k ≤ l
      · rw [if_pos h', if_pos (by omega)]
      · rw [if_neg h', if_neg (by omega)]
  have h5 := Y_add_ge2 (bs_nonneg hr) (trunc_nonneg hw (l-1)) hw (show 1 ≤ l by omega) hln
  rw [← h4] at h5
  have h6 : Y (bs (rr c n)) (trunc w j) (n-l) ≤ Y (bs (rr c n)) (trunc w (l-1)) (n-l) := by
    apply Y_mono (bs_nonneg hr) (trunc_nonneg hw j)
    intro k; unfold trunc
    split_ifs with g1 g2
    · exact le_rfl
    · omega
    · exact hw
    · exact le_rfl
  have h7 := mul_le_mul_of_nonneg_left h6 (mul_nonneg hw (bs_nonneg hr l))
  have h8 := mul_le_mul_of_nonneg_left (show Y (bs (rr c n)) (trunc w (l-1)) n + w * bs (rr c n) l * Y (bs (rr c n)) (trunc w j) (n-l) ≤ Y (bs (rr c n)) (trunc w l) n by
    linarith [h5]) (show (0:ℝ) ≤ n.factorial by positivity)
  rw [mul_add] at h8
  unfold Es
  linarith

lemma near_lower {c w a ρ η : ℝ} (hc : 0 < c) (hw : 0 < w) (hρ : 0 < ρ) (hη : 0 < η)
    (ha : (a = 0 ∧ c ≤ w) ∨ (0 < a ∧ a < 1 ∧ rho c w a = 0)) :
    ∀ᶠ n : ℕ in atTop, c < n ∧ nrm n * Real.exp (n*(FF c w a - η)) ≤
      ∑ A ∈ (Es n).filter (fun A => |(lar A : ℝ)/n - a| ≤ ρ), wt c w A := by
  rcases ha with ⟨rfl, hcw⟩ | ⟨ha0, ha1, hrho⟩
  · have hθ : 1/w ≤ 1/c := one_div_le_one_div_of_le hc hcw
    obtain ⟨ρ1, hρ1, H⟩ := LB_exact hc hw (show 0 < 1/w by positivity) hθ hρ hη
    filter_upwards [H] with n hn
    obtain ⟨hcn, hn⟩ := hn
    have hn0 : (0:ℝ) < n := hc.trans hcn
    refine ⟨hcn, ?_⟩
    have h1 := hn n le_rfl (by rw [div_self hn0.ne', mul_one_div_cancel hw.ne', sub_self, abs_zero]; exact hρ1.le)
    have e1 : (Es n).filter (fun A => |(lar A : ℝ)/n - 0| ≤ ρ) =
        (E (univ : Finset (Fin n))).powerset.filter (fun A => lar A ≤ ⌊ρ*n⌋₊) := by
      apply Finset.filter_congr
      intro A _
      rw [sub_zero, abs_of_nonneg (by positivity), div_le_iff₀ hn0, Nat.le_floor_iff (by positivity)]
    rw [e1, sum_lar_le c hw.le]
    unfold nrm
    rw [mul_assoc, ← Real.exp_add]
    gcongr
    refine le_trans (Real.exp_le_exp.2 (le_of_eq ?_)) h1
    rw [FF_eq, gg_zero, div_self hn0.ne']
    have : th c w (1-0) = 1/w := by unfold th; rw [sub_zero]; exact min_eq_left hθ
    rw [this]; ring
  · -- giant phase
    have hE : 1 < Real.exp (c*a) := by rw [Real.one_lt_exp_iff]; positivity
    have hθeq : (1-a)/w = tt c a := by
      rw [tt_eq hc ha0, div_eq_div_iff hw.ne' (by linarith)]
      unfold rho at hrho; linarith
    obtain ⟨t1, t2⟩ := tau_bd hc ha0
    have t1' : 0 < tt c a := t1
    have t2' : tt c a < 1/c := t2
    set θ := (1-a)/w with hθ
    have hθ0 : 0 < θ := by rw [hθeq]; exact t1'
    have hθ1 : θ ≤ 1/c := by rw [hθeq]; exact t2'.le
    have hwθ : w*θ = 1-a := by rw [hθ]; field_simp
    obtain ⟨ρ1, hρ1, H⟩ := LB_exact (ε := a/4) hc hw hθ0 hθ1 (by positivity) (show 0 < η/4 by positivity)
    -- continuity of gg at a
    have gc : ContinuousAt (gg c) a := (gg_cont hc).continuousAt (Ici_mem_nhds ha0)
    obtain ⟨d, hd, gc⟩ := Metric.continuousAt_iff.1 gc (η/8) (by positivity)
    set r := min (min ρ ρ1) (min (min (a/4) (1-a)) (min (d/2) (η/(8*(|hh c θ|+1))))) with hr
    have hrp : 0 < r := by
      refine lt_min (lt_min hρ hρ1) (lt_min (lt_min (by positivity) (by linarith)) (lt_min (by positivity) (by positivity)))
    have r1 : r ≤ ρ := (min_le_left _ _).trans (min_le_left _ _)
    have r2 : r ≤ ρ1 := (min_le_left _ _).trans (min_le_right _ _)
    have r3 : r ≤ a/4 := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
    have r4 : r ≤ 1-a := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
    have r5 : r ≤ d/2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have r6 : r*|hh c θ| ≤ η/8 := by
      have h1 : r ≤ η/(8*(|hh c θ|+1)) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
      rw [le_div_iff₀ (by positivity)] at h1
      nlinarith [abs_nonneg (hh c θ)]
    filter_upwards [H, giant hc ha0 hrp (show 0 < η/4 by positivity), const_small (-Real.log w) (δ := η/4) (by positivity)]
      with n h1 h2 h3
    obtain ⟨hcn, h1⟩ := h1
    obtain ⟨-, k, k1, k2⟩ := h2
    have hn0 : (0:ℝ) < n := hc.trans hcn
    have hbn := bs_nonneg (rr_nonneg hc hcn)
    refine ⟨hcn, ?_⟩
    have k1' := abs_le.1 k1
    have hkn : k ≤ n := by
      have : (k:ℝ)/n ≤ 1 := by linarith
      rw [div_le_one hn0] at this; exact_mod_cast this
    have hcast : ((n-k:ℕ):ℝ)/n = 1 - k/n := by push_cast [hkn]; field_simp
    have hjk : ⌊a/4*n⌋₊ < k := by
      rw [Nat.floor_lt (by positivity)]
      have : a/4 < (k:ℝ)/n := by linarith
      rwa [lt_div_iff₀ hn0] at this
    have h4 := h1 (n-k) (Nat.sub_le _ _) (by
      rw [hcast, hwθ]
      have : 1 - (k:ℝ)/n - (1-a) = -(k/n - a) := by ring
      rw [this, abs_neg]; exact k1.trans r2)
    have h5 := sum_lar_eq_ge hc hcn hw.le hjk hkn
    have hsub : (Es n).filter (fun A => lar A = k) ⊆ (Es n).filter (fun A => |(lar A : ℝ)/n - a| ≤ ρ) := by
      intro A hA
      rw [Finset.mem_filter] at hA ⊢
      refine ⟨hA.1, ?_⟩
      rw [hA.2]; exact k1.trans r1
    refine le_trans ?_ (h5.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun A _ _ => wt_nonneg hc hcn hw.le A)))
    unfold nrm
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have yn := Y_nonneg hbn (trunc_nonneg hw.le ⌊a/4*n⌋₊) (n-k)
    have h6 : Real.exp (-(η/4*n)) ≤ w := by
      rw [← Real.le_log_iff_exp_le hw]; linarith
    have key := mul_le_mul (mul_le_mul h6 k2 (Real.exp_pos _).le hw.le) h4 (Real.exp_pos _).le (mul_nonneg hw.le (hbn k))
    refine le_trans ?_ key
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    have h7 : ((n-k:ℕ):ℝ)*Real.log n = n*Real.log n - k*Real.log n := by push_cast [hkn]; ring
    rw [h7, hcast]
    have g1 := gc (x := (k:ℝ)/n) (by rw [Real.dist_eq]; linarith)
    rw [Real.dist_eq, abs_lt] at g1
    have hFF : FF c w a = gg c a + (w*AA c θ - (1-a)*hh c θ) := by
      rw [FF_eq]
      have : th c w (1-a) = θ := by unfold th; exact min_eq_left hθ1
      rw [this]
    have h8 : -(r*|hh c θ|) ≤ ((k:ℝ)/n-a)*hh c θ := by
      have h9 : |((k:ℝ)/n-a)*hh c θ| ≤ r*|hh c θ| := by rw [abs_mul]; gcongr
      linarith [(abs_le.1 h9).1]
    have h9 : FF c w a - η ≤ -(η/4) + (gg c (k/n) - η/4) + (w*AA c θ - (1-k/n)*hh c θ - η/4) := by
      rw [hFF]; linarith
    have h10 := mul_le_mul_of_nonneg_left h9 hn0.le
    linarith

lemma tot_upper {c w f η : ℝ} (hc : 0 < c) (hw : 0 < w) (hη : 0 < η) (hf : ∀ α, 0 ≤ α → α ≤ 1 → FF c w α ≤ f) :
    ∀ᶠ n : ℕ in atTop, c < n ∧ tot c w n ≤ nrm n * Real.exp (n*(f+η)) := by
  obtain ⟨d1, hd1, ε0, hε0, H1⟩ := U2 (w' := w) (f := f+η/2) hc hw hw (by
    have : Psi c w w (0,0) ≤ f := hf 0 le_rfl zero_le_one
    linarith)
  obtain ⟨d2, hd2, H2⟩ := U1 (w' := w) (f := f+η/2) hc hw hw hε0 (isCompact_Icc (a := ε0) (b := 1)) subset_rfl (by
    intro a ha a' ha' h
    have := (Psi_le (w := w) hc (hε0.le.trans ha.1) ha').trans (hf _ (by linarith [hε0.le.trans ha.1]) h)
    linarith)
  filter_upwards [H1 ε0 hε0 le_rfl, H2, const_small (Real.log 2) (δ := η/2) (by positivity)] with n h1 h2 h3
  have hcn := h1.1
  have hn0 : (0:ℝ) < n := hc.trans hcn
  refine ⟨hcn, ?_⟩
  have h2' : ∑ A ∈ (Es n).filter (fun A => (lar A : ℝ)/n ∈ Set.Icc ε0 1), wt c w A ≤ nrm n * Real.exp (n*(f+η/2-d2)) := by
    convert h2.2
  have hsub : Es n ⊆ (Es n).filter (fun A => (lar A : ℝ)/n ≤ ε0) ∪ (Es n).filter (fun A => (lar A : ℝ)/n ∈ Set.Icc ε0 1) := by
    intro A hA
    have hl1 : (lar A:ℝ)/n ≤ 1 := by rw [div_le_one hn0]; exact_mod_cast lar_le_n A
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    rcases le_total ((lar A:ℝ)/n) ε0 with h | h
    · exact Or.inl ⟨hA, h⟩
    · exact Or.inr ⟨hA, h, hl1⟩
  have wn := fun A => wt_nonneg hc hcn hw.le (n := n) A
  unfold tot
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun A _ _ => wn A)).trans ?_
  refine (Finset.sum_union_le wn _ _).trans ?_
  have np := (nrm_pos n).le
  have a1 : nrm n * Real.exp (n*(f+η/2-d1)) ≤ nrm n * Real.exp (n*(f+η/2)) := by gcongr; linarith
  have a2 : nrm n * Real.exp (n*(f+η/2-d2)) ≤ nrm n * Real.exp (n*(f+η/2)) := by gcongr; linarith
  have e2 : (2:ℝ) ≤ Real.exp (η/2*n) := by rw [← Real.log_le_iff_le_exp (by norm_num)]; exact h3
  have a3 : 2 * (nrm n * Real.exp (n*(f+η/2))) ≤ nrm n * Real.exp (n*(f+η)) := by
    calc _ ≤ Real.exp (η/2*n) * (nrm n * Real.exp (n*(f+η/2))) := by gcongr
      _ = nrm n * (Real.exp (η/2*n) * Real.exp (n*(f+η/2))) := by ring
      _ = _ := by rw [← Real.exp_add]; congr 2; ring
  linarith [h1.2]

/-- change of the component weight -/
lemma wt_tilt (c : ℝ) {q w : ℝ} (hq : 0 < q) (hw : 0 < w) {n : ℕ} (A : Finset (Fin n × Fin n)) :
    wt c w A = wt c q A * Real.exp (cnt A * Real.log (w/q)) := by
  unfold wt
  have : Real.exp (cnt A * Real.log (w/q)) = (w/q)^cnt A := by
    rw [← Real.log_pow, Real.exp_log (by positivity)]
  rw [this, div_pow]; field_simp

end near
end Stp

namespace Stp
section prob
open Classical

def avg (c w : ℝ) (n : ℕ) (F : ℝ × ℝ → ℝ) : ℝ :=
  (∑ A ∈ Es n, wt c w A * F ((cnt A : ℝ)/n, (lar A : ℝ)/n)) / tot c w n

lemma tot_pos {c w : ℝ} (hc : 0 < c) (hw : 0 < w) {n : ℕ} (hn : c < n) : 0 < tot c w n := by
  unfold tot
  have h := Finset.single_le_sum (f := fun A : Finset (Fin n × Fin n) => wt c w A)
    (fun A _ => wt_nonneg hc hn hw.le A) (show ∅ ∈ Es n by unfold Es; simp)
  refine lt_of_lt_of_le ?_ h
  unfold wt; simp; positivity

/-- the exponential estimates at weight q with the phases (kap a1, a1), (kap a2, a2) -/
structure Phases (c q f a1 a2 : ℝ) : Prop where
  hc : 0 < c
  hq : 0 < q
  h1 : (a1 = 0 ∧ c ≤ q) ∨ (0 < a1 ∧ a1 < 1 ∧ rho c q a1 = 0)
  h2 : (a2 = 0 ∧ c ≤ q) ∨ (0 < a2 ∧ a2 < 1 ∧ rho c q a2 = 0)
  hf : ∀ α, 0 ≤ α → α ≤ 1 → α ≠ a1 → α ≠ a2 → FF c q α < f
  hf1 : FF c q a1 = f
  hf2 : FF c q a2 = f

def Near (c q a ρ : ℝ) {n : ℕ} (A : Finset (Fin n × Fin n)) : Prop :=
  |(lar A : ℝ)/n - a| ≤ ρ ∧ |(cnt A : ℝ)/n - kap c q a| ≤ ρ

variable {c q f a1 a2 : ℝ}

lemma Phases.b1 (H : Phases c q f a1 a2) : 0 ≤ a1 ∧ a1 ≤ 1 := by
  rcases H.h1 with h | h
  · rw [h.1]; exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨h.1.le, h.2.1.le⟩

lemma Phases.symm (H : Phases c q f a1 a2) : Phases c q f a2 a1 :=
  ⟨H.hc, H.hq, H.h2, H.h1, fun α g1 g2 g3 g4 => H.hf α g1 g2 g4 g3, H.hf2, H.hf1⟩

lemma Phases.le (H : Phases c q f a1 a2) : ∀ α, 0 ≤ α → α ≤ 1 → FF c q α ≤ f := by
  intro α g1 g2
  by_cases g3 : α = a1
  · rw [g3]; exact H.hf1.le
  · by_cases g4 : α = a2
    · rw [g4]; exact H.hf2.le
    · exact (H.hf α g1 g2 g3 g4).le

lemma Phases.far (H : Phases c q f a1 a2) {ρ : ℝ} (hρ : 0 < ρ) : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, c < n ∧
    ∑ A ∈ (Es n).filter (fun A => ¬ Near c q a1 ρ A ∧ ¬ Near c q a2 ρ A), wt c q A ≤ nrm n * Real.exp (n*(f-δ)) := by
  obtain ⟨δ, hδ, h⟩ := far_bound H.hc H.hq hρ H.b1.1 H.b1.2 H.symm.b1.1 H.symm.b1.2 H.hf H.hf1 H.hf2
  refine ⟨δ, hδ, h.mono fun n hn => ⟨hn.1, le_trans (le_of_eq ?_) hn.2⟩⟩
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext A
  rw [Finset.mem_filter, Finset.mem_filter]; exact Iff.rfl

lemma Phases.tot_lower (H : Phases c q f a1 a2) {η : ℝ} (hη : 0 < η) : ∀ᶠ n : ℕ in atTop, c < n ∧
    nrm n * Real.exp (n*(f-η)) ≤ tot c q n := by
  filter_upwards [near_lower H.hc H.hq one_pos hη H.h1] with n hn
  rw [H.hf1] at hn
  exact ⟨hn.1, hn.2.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun A _ _ => wt_nonneg H.hc hn.1 H.hq.le A))⟩

lemma Phases.near (H : Phases c q f a1 a2) (hne : a1 ≠ a2) {ρ η : ℝ} (hρ : 0 < ρ) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, c < n ∧
      nrm n * Real.exp (n*(f-η)) ≤ ∑ A ∈ (Es n).filter (fun A => |(cnt A : ℝ)/n - kap c q a1| ≤ ρ), wt c q A := by
  have hd := abs_pos.2 (sub_ne_zero.2 hne)
  set ρ' := min ρ (|a1-a2|/3) with hρ'
  have hρ'0 : 0 < ρ' := lt_min hρ (by positivity)
  have p1 : ρ' ≤ ρ := min_le_left _ _
  have p2 : ρ' ≤ |a1-a2|/3 := min_le_right _ _
  obtain ⟨δ, hδ, hfar⟩ := H.far hρ'0
  set η' := min (η/2) (δ/2) with hη'
  have hη'0 : 0 < η' := lt_min (by positivity) (by positivity)
  have q1 : η' ≤ η/2 := min_le_left _ _
  have q2 : η' ≤ δ/2 := min_le_right _ _
  filter_upwards [hfar, near_lower H.hc H.hq hρ'0 hη'0 H.h1, const_small (Real.log 2) (δ := η/2) (by positivity),
    const_small (Real.log 2) (δ := δ/2) (by positivity)] with n g1 g2 g3 g4
  have hcn := g1.1
  have hn0 : (0:ℝ) < n := H.hc.trans hcn
  refine ⟨hcn, ?_⟩
  have wn := fun A => wt_nonneg H.hc hcn H.hq.le (n := n) A
  have hsub : (Es n).filter (fun A => |(lar A : ℝ)/n - a1| ≤ ρ') ⊆
      (Es n).filter (fun A => |(cnt A : ℝ)/n - kap c q a1| ≤ ρ) ∪
      (Es n).filter (fun A => ¬ Near c q a1 ρ' A ∧ ¬ Near c q a2 ρ' A) := by
    intro A hA
    rw [Finset.mem_filter] at hA
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    by_cases h : Near c q a1 ρ' A
    · exact Or.inl ⟨hA.1, h.2.trans p1⟩
    · refine Or.inr ⟨hA.1, h, fun h' => ?_⟩
      have := abs_sub_le a1 ((lar A:ℝ)/n) a2
      rw [abs_sub_comm a1 ((lar A:ℝ)/n)] at this
      linarith [hA.2, h'.1]
  have s := (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun A _ _ => wn A)).trans (Finset.sum_union_le wn _ _)
  have g2' := g2.2
  rw [H.hf1] at g2'
  have np := nrm_pos n
  have e1 : 2 * (nrm n * Real.exp (n*(f-η))) ≤ nrm n * Real.exp (n*(f-η')) := by
    have : (2:ℝ) ≤ Real.exp (η/2*n) := by rw [← Real.log_le_iff_le_exp (by norm_num)]; exact g3
    calc _ ≤ Real.exp (η/2*n) * (nrm n * Real.exp (n*(f-η))) := by gcongr
      _ = nrm n * Real.exp (η/2*n + n*(f-η)) := by rw [Real.exp_add]; ring
      _ ≤ _ := by
        gcongr
        have : n*η' ≤ n*(η/2) := by gcongr
        linarith
  have e2 : 2 * (nrm n * Real.exp (n*(f-δ))) ≤ nrm n * Real.exp (n*(f-η')) := by
    have : (2:ℝ) ≤ Real.exp (δ/2*n) := by rw [← Real.log_le_iff_le_exp (by norm_num)]; exact g4
    calc _ ≤ Real.exp (δ/2*n) * (nrm n * Real.exp (n*(f-δ))) := by gcongr
      _ = nrm n * Real.exp (δ/2*n + n*(f-δ)) := by rw [Real.exp_add]; ring
      _ ≤ _ := by
        gcongr
        have : n*η' ≤ n*(δ/2) := by gcongr
        linarith
  linarith [g1.2]

lemma frac_cnt {n : ℕ} (A : Finset (Fin n × Fin n)) : 0 ≤ (cnt A : ℝ)/n ∧ (cnt A:ℝ)/n ≤ 1 := by
  refine ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast cnt_le_n A) (by positivity)⟩

lemma frac_lar {n : ℕ} (A : Finset (Fin n × Fin n)) : 0 ≤ (lar A : ℝ)/n ∧ (lar A:ℝ)/n ≤ 1 := by
  refine ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast lar_le_n A) (by positivity)⟩

/-- the far event stays negligible along any converging weight -/
lemma Phases.far_tendsto (H : Phases c q f a1 a2) {ρ : ℝ} (hρ : 0 < ρ) {w : ℕ → ℝ} (hw : ∀ n, 0 < w n)
    (hwq : Tendsto w atTop (𝓝 q)) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, c < n ∧
    ∑ A ∈ (Es n).filter (fun A => ¬ Near c q a1 ρ A ∧ ¬ Near c q a2 ρ A), wt c (w n) A ≤ ε * tot c (w n) n := by
  obtain ⟨δ, hδ, hfar⟩ := H.far hρ
  have hlog : Tendsto (fun n => Real.log (w n / q)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => w n / q) atTop (𝓝 1) := by
      have := hwq.div_const q; rwa [div_self H.hq.ne'] at this
    have := (Real.continuousAt_log one_ne_zero).tendsto.comp h1
    rwa [Real.log_one] at this
  have hl := Metric.tendsto_nhds.1 hlog (δ/4) (by positivity)
  filter_upwards [hfar, H.tot_lower (show 0 < δ/4 by positivity), hl, const_small (-Real.log ε) (δ := δ/4) (by positivity)]
    with n g1 g2 g3 g4
  have hcn := g1.1
  have hn0 : (0:ℝ) < n := H.hc.trans hcn
  refine ⟨hcn, ?_⟩
  rw [Real.dist_eq, sub_zero] at g3
  set l := Real.log (w n / q) with hl
  have wn := fun A => wt_nonneg H.hc hcn H.hq.le (n := n) A
  have kb : ∀ A : Finset (Fin n × Fin n), |(cnt A:ℝ)*l| ≤ n*(δ/4) := by
    intro A
    rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ cnt A)]
    have : (cnt A:ℝ) ≤ n := by exact_mod_cast cnt_le_n A
    gcongr
  have up : ∑ A ∈ (Es n).filter (fun A => ¬ Near c q a1 ρ A ∧ ¬ Near c q a2 ρ A), wt c (w n) A ≤
      Real.exp (n*(δ/4)) * (nrm n * Real.exp (n*(f-δ))) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left g1.2 (Real.exp_pos _).le)
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro A _
    rw [wt_tilt c H.hq (hw n) A, mul_comm]
    apply mul_le_mul_of_nonneg_right _ (wn A)
    exact Real.exp_le_exp.2 ((le_abs_self _).trans (kb A))
  have lo : Real.exp (-(n*(δ/4))) * (nrm n * Real.exp (n*(f-δ/4))) ≤ tot c (w n) n := by
    refine (mul_le_mul_of_nonneg_left g2.2 (Real.exp_pos _).le).trans ?_
    unfold tot
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro A _
    rw [wt_tilt c H.hq (hw n) A, mul_comm (wt c q A)]
    apply mul_le_mul_of_nonneg_right _ (wn A)
    exact Real.exp_le_exp.2 (by have := (abs_le.1 (kb A)).1; exact this)
  refine up.trans (le_trans ?_ (mul_le_mul_of_nonneg_left lo hε.le))
  have e0 : Real.exp (-(δ/4*n)) ≤ ε := by rw [← Real.le_log_iff_exp_le hε]; linarith
  have np := nrm_pos n
  calc _ = Real.exp (-(δ/4*n)) * (Real.exp (-(n*(δ/4))) * (nrm n * Real.exp (n*(f-δ/4)))) := by
        rw [mul_left_comm, mul_left_comm (Real.exp (-(n*(δ/4)))), mul_left_comm (Real.exp (-(δ/4*n))),
          ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        congr 2; ring
    _ ≤ _ := by gcongr

lemma avg_abs_le {c w : ℝ} (hc : 0 < c) (hw : 0 < w) {n : ℕ} (hn : c < n) (F : ℝ × ℝ → ℝ) {b : ℝ}
    (h : ∑ A ∈ Es n, wt c w A * |F ((cnt A : ℝ)/n, (lar A : ℝ)/n)| ≤ b * tot c w n) : |avg c w n F| ≤ b := by
  have ht := tot_pos hc hw hn
  unfold avg
  rw [abs_div, abs_of_pos ht, div_le_iff₀ ht]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans (le_of_eq ?_) h)
  apply Finset.sum_congr rfl
  intro A _
  rw [abs_mul, abs_of_nonneg (wt_nonneg hc hn hw.le A)]

/-- concentration on the two phases -/
lemma Phases.conc (H : Phases c q f a1 a2) {w : ℕ → ℝ} (hw : ∀ n, 0 < w n) (hwq : Tendsto w atTop (𝓝 q))
    {G : ℝ × ℝ → ℝ} (hG : Continuous G) (g1 : G (kap c q a1, a1) = 0) (g2 : G (kap c q a2, a2) = 0) :
    Tendsto (fun n => avg c (w n) n G) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).prod (isCompact_Icc (a := (0:ℝ)) (b := 1)) |>.exists_bound_of_continuousOn hG.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM (0,0) ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩)
  have hloc : ∀ a, G (kap c q a, a) = 0 → ∃ ρ > 0, ∀ ρ', ρ' ≤ ρ → ∀ n (A : Finset (Fin n × Fin n)), Near c q a ρ' A →
      |G ((cnt A : ℝ)/n, (lar A : ℝ)/n)| ≤ ε/4 := by
    intro a ha
    obtain ⟨d, hd, h⟩ := Metric.continuous_iff.1 hG (kap c q a, a) (ε/4) (by positivity)
    refine ⟨d/2, by positivity, fun ρ' hρ' n A hA => ?_⟩
    have := h ((cnt A : ℝ)/n, (lar A : ℝ)/n) (by
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
      exact ⟨by linarith [hA.2], by linarith [hA.1]⟩)
    rw [ha, Real.dist_eq, sub_zero] at this
    exact this.le
  obtain ⟨ρ1, hρ1, l1⟩ := hloc a1 g1
  obtain ⟨ρ2, hρ2, l2⟩ := hloc a2 g2
  set ρ := min ρ1 ρ2 with hρ
  have hρ0 : 0 < ρ := lt_min hρ1 hρ2
  filter_upwards [H.far_tendsto hρ0 hw hwq (show 0 < ε/(4*(M+1)) by positivity)] with n hn
  obtain ⟨hcn, hn⟩ := hn
  rw [Real.dist_eq, sub_zero]
  refine lt_of_le_of_lt (avg_abs_le H.hc (hw n) hcn G (b := ε/2) ?_) (by linarith)
  have wn := fun A => wt_nonneg H.hc hcn (hw n).le (n := n) A
  have step : ∀ A ∈ Es n, wt c (w n) A * |G ((cnt A : ℝ)/n, (lar A : ℝ)/n)| ≤ ε/4 * wt c (w n) A +
      M * (if ¬ Near c q a1 ρ A ∧ ¬ Near c q a2 ρ A then wt c (w n) A else 0) := by
    intro A _
    split_ifs with h
    · have := hM ((cnt A : ℝ)/n, (lar A : ℝ)/n) ⟨frac_cnt A, frac_lar A⟩
      rw [Real.norm_eq_abs] at this
      have h3 := mul_le_mul_of_nonneg_left this (wn A)
      have h4 : 0 ≤ ε/4 * wt c (w n) A := mul_nonneg (by positivity) (wn A)
      linarith
    · have : |G ((cnt A : ℝ)/n, (lar A : ℝ)/n)| ≤ ε/4 := by
        by_cases h5 : Near c q a1 ρ A
        · exact l1 ρ (min_le_left _ _) n A h5
        · by_cases h6 : Near c q a2 ρ A
          · exact l2 ρ (min_le_right _ _) n A h6
          · exact absurd ⟨h5, h6⟩ h
      have h3 := mul_le_mul_of_nonneg_left this (wn A)
      linarith
  refine (Finset.sum_le_sum step).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_filter]
  have ht := tot_pos H.hc (hw n) hcn
  have h5 := mul_le_mul_of_nonneg_left hn hM0
  have h6 : M * (ε/(4*(M+1)) * tot c (w n) n) ≤ ε/4 * tot c (w n) n := by
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ ht.le
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  have h7 : ∑ A ∈ Es n, wt c (w n) A = tot c (w n) n := rfl
  rw [h7]; linarith

lemma avg_affine {c w : ℝ} (hc : 0 < c) (hw : 0 < w) {n : ℕ} (hn : c < n) (F : ℝ × ℝ → ℝ) (c0 c1 : ℝ) :
    avg c w n (fun p => F p - (c0 + c1*p.1)) = avg c w n F - (c0 + c1 * avg c w n Prod.fst) := by
  have ht := (tot_pos hc hw hn).ne'
  unfold avg
  have : ∑ A ∈ Es n, wt c w A * (F ((cnt A : ℝ)/n, (lar A : ℝ)/n) - (c0 + c1*((cnt A : ℝ)/n))) =
      ∑ A ∈ Es n, wt c w A * F ((cnt A : ℝ)/n, (lar A : ℝ)/n) - (c0 * tot c w n + c1 * ∑ A ∈ Es n, wt c w A * ((cnt A : ℝ)/n)) := by
    unfold tot
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro A _; ring
  simp only
  rw [this]; field_simp

/-- large tilts push the mean to one side -/
lemma Phases.bad (H : Phases c q f a1 a2) (hne : a1 ≠ a2) {ρ η0 ε : ℝ} (hρ : 0 < ρ) (hη0 : 0 < η0) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, c < n ∧ ∀ w, 0 < w → η0 ≤ |Real.log (w/q)| →
      ∑ A ∈ (Es n).filter (fun A => Real.log (w/q) * ((cnt A:ℝ)/n - kap c q a1) < -(2*ρ*|Real.log (w/q)|)), wt c w A
        ≤ ε * tot c w n := by
  set η := ρ*η0/4 with hη
  have hηp : 0 < η := by positivity
  filter_upwards [H.near hne hρ hηp, tot_upper H.hc H.hq hηp H.le, const_small (-Real.log ε) (δ := ρ*η0/2) (by positivity)]
    with n g1 g2 g3
  have hcn := g1.1
  have hn0 : (0:ℝ) < n := H.hc.trans hcn
  refine ⟨hcn, fun w hw hl => ?_⟩
  set l := Real.log (w/q) with hldef
  set κ := kap c q a1 with hκ
  have wn := fun A => wt_nonneg H.hc hcn H.hq.le (n := n) A
  have wn' := fun A => wt_nonneg H.hc hcn hw.le (n := n) A
  have ecnt : ∀ A : Finset (Fin n × Fin n), (cnt A:ℝ)*l = n*(l*((cnt A:ℝ)/n)) := by intro A; field_simp
  have up : ∑ A ∈ (Es n).filter (fun A => l * ((cnt A:ℝ)/n - κ) < -(2*ρ*|l|)), wt c w A ≤
      Real.exp (n*(l*κ-2*ρ*|l|)) * (nrm n * Real.exp (n*(f+η))) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left g2.2 (Real.exp_pos _).le)
    unfold tot
    rw [Finset.mul_sum]
    refine le_trans (Finset.sum_le_sum ?_) (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun A _ _ => mul_nonneg (Real.exp_pos _).le (wn A)))
    intro A hA
    rw [Finset.mem_filter] at hA
    rw [wt_tilt c H.hq hw A, mul_comm]
    apply mul_le_mul_of_nonneg_right _ (wn A)
    rw [Real.exp_le_exp, ← hldef, ecnt]
    apply mul_le_mul_of_nonneg_left _ hn0.le
    linarith [hA.2]
  have lo : Real.exp (n*(l*κ-ρ*|l|)) * (nrm n * Real.exp (n*(f-η))) ≤ tot c w n := by
    refine (mul_le_mul_of_nonneg_left g1.2 (Real.exp_pos _).le).trans ?_
    unfold tot
    rw [Finset.mul_sum]
    refine le_trans (Finset.sum_le_sum ?_) (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun A _ _ => wn' A))
    intro A hA
    rw [Finset.mem_filter] at hA
    rw [wt_tilt c H.hq hw A, mul_comm (wt c q A)]
    apply mul_le_mul_of_nonneg_right _ (wn A)
    rw [Real.exp_le_exp, ← hldef, ecnt]
    apply mul_le_mul_of_nonneg_left _ hn0.le
    have h1 : |l*((cnt A:ℝ)/n-κ)| ≤ ρ*|l| := by
      rw [abs_mul, mul_comm]; gcongr; exact hA.2
    have := (abs_le.1 h1).1
    linarith
  refine up.trans (le_trans ?_ (mul_le_mul_of_nonneg_left lo hε.le))
  have e0 : Real.exp (-(ρ*η0/2*n)) ≤ ε := by rw [← Real.le_log_iff_exp_le hε]; linarith
  have np := nrm_pos n
  calc _ = nrm n * Real.exp (n*(l*κ-2*ρ*|l|) + n*(f+η)) := by rw [Real.exp_add]; ring
    _ ≤ nrm n * Real.exp (-(ρ*η0/2*n) + n*(l*κ-ρ*|l|) + n*(f-η)) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) np.le
        have h1 : ρ*η0 ≤ ρ*|l| := by gcongr
        have h2 := mul_le_mul_of_nonneg_left h1 hn0.le
        have h3 : n*η = n*(ρ*η0)/4 := by rw [hη]; ring
        linarith
    _ = Real.exp (-(ρ*η0/2*n)) * (Real.exp (n*(l*κ-ρ*|l|)) * (nrm n * Real.exp (n*(f-η)))) := by
        rw [Real.exp_add, Real.exp_add]; ring
    _ ≤ _ := by gcongr

end prob
end Stp

namespace Stp
section final
open Classical OMA.S_mo_270411

lemma graph_eq {n : ℕ} (A : Finset (Fin n × Fin n)) : OMA.S_mo_270411.graph A = gr A := rfl

lemma allEdges_eq (n : ℕ) : allEdges n = E (univ : Finset (Fin n)) := by
  unfold allEdges E; ext e; simp

lemma count_eq {n : ℕ} (A : Finset (Fin n × Fin n)) : count A = cnt A := rfl
lemma largest_eq {n : ℕ} (A : Finset (Fin n × Fin n)) : largest A = lar A := rfl

lemma average_eq {c : ℝ} (hc : 0 < c) (w : ℝ) {n : ℕ} (hn : c < n) (F : ℝ × ℝ → ℝ) : average c w n F = avg c w n F := by
  have hn0 : (0:ℝ) < n := hc.trans hn
  have h1x : 0 < 1 - c/n := by
    have : c/n < 1 := by rw [div_lt_one hn0]; exact hn
    linarith
  have hw : ∀ A ∈ Es n, weight c w A = (1-c/n)^((E (univ : Finset (Fin n))).card) * wt c w A := by
    intro A hA
    unfold Es at hA
    rw [Finset.mem_powerset] at hA
    have hcard := Finset.card_le_card hA
    unfold weight wt rr
    rw [allEdges_eq, count_eq]
    have : (1-c/n)^((E (univ : Finset (Fin n))).card) = (1-c/n)^((E (univ : Finset (Fin n))).card - A.card) * (1-c/n)^A.card := by
      rw [← pow_add]; congr 1; omega
    rw [this]
    generalize c/(n:ℝ) = x at h1x ⊢
    have := h1x.ne'
    rw [div_pow]
    field_simp
  unfold average avg tot
  rw [allEdges_eq]
  change (∑ A ∈ Es n, _) / (∑ A ∈ Es n, _) = _
  rw [Finset.sum_congr rfl hw, ← Finset.mul_sum,
    Finset.sum_congr rfl (g := fun A => (1-c/n)^((E (univ : Finset (Fin n))).card) * (wt c w A * F ((cnt A : ℝ)/n, (lar A : ℝ)/n)))
      (fun A hA => by rw [hw A hA, count_eq, largest_eq]; ring), ← Finset.mul_sum,
    mul_div_mul_left _ _ (by positivity)]

lemma ev_gt (c : ℝ) : ∀ᶠ n : ℕ in atTop, c < n := by
  filter_upwards [const_small (c+1) (δ := 1) one_pos] with n hn; linarith

lemma single_phases {c w : ℝ} (hc : 0 < c) (hw : 0 < w) (h : w ≤ 2 ∨ c ≤ 2) : ∃ a, 0 ≤ a ∧ a < 1 ∧
    Phases c w (FF c w a) a a ∧ (∀ α, 0 < α → α < 1 → 0 < chi c w α → α < a) := by
  obtain ⟨a, h1, h2, h3, h4, h5⟩ := max_single hc hw h
  have h3' : (a = 0 ∧ c ≤ w) ∨ (0 < a ∧ a < 1 ∧ rho c w a = 0) := by
    rcases h3 with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h.1, h2, h.2⟩
  exact ⟨a, h1, h2, ⟨hc, hw, h3', h3', fun α g1 g2 g3 _ => h4 α g1 g2 g3, rfl, rfl⟩, h5⟩

lemma kap_icc {c w a : ℝ} (hc : 0 < c) (hw : 0 < w) (h0a : 0 ≤ a) (h1 : a ≤ 1) : 0 ≤ kap c w a ∧ kap c w a ≤ 1 := by
  have h0 : 0 ≤ th c w (1-a) := le_min (div_nonneg (by linarith) hw.le) (by positivity)
  have hb := AA_bd hc h0 (min_le_right _ _)
  refine ⟨mul_nonneg hw.le hb.1, ?_⟩
  have h2 : th c w (1-a) ≤ (1-a)/w := min_le_left _ _
  rw [le_div_iff₀ hw] at h2
  have h3 : AA c (th c w (1-a)) ≤ th c w (1-a) := by
    unfold AA; have : 0 ≤ c*(th c w (1-a))^2/2 := by positivity
    linarith
  have h4 : w*AA c (th c w (1-a)) ≤ w*th c w (1-a) := mul_le_mul_of_nonneg_left h3 hw.le
  show w*AA c (th c w (1-a)) ≤ 1
  linarith

theorem single_phase {c : ℝ} (hc : 0 < c) (hc2 : c ≤ 2) : SinglePhase c := by
  intro q hq
  obtain ⟨a, h1, h2, H, -⟩ := single_phases hc hq (Or.inr hc2)
  have hk := kap_icc hc hq h1 h2.le
  refine ⟨(kap c q a, a), ⟨⟨hk.1, h1⟩, ⟨hk.2, h2.le⟩⟩, fun w hw hwq F hF => ?_⟩
  have := H.conc hw hwq (G := fun p => F p - (F (kap c q a, a) + 0*p.1)) (by fun_prop) (by simp) (by simp)
  have h3 := this.add_const (F (kap c q a, a))
  rw [zero_add] at h3
  apply h3.congr'
  filter_upwards [ev_gt c] with n hn
  rw [avg_affine hc (hw n) hn, average_eq hc _ hn]; ring

lemma avg_fst_le {c w : ℝ} (hc : 0 < c) (hw : 0 < w) {n : ℕ} (hn : c < n) {κ ε : ℝ} (hκ : 0 ≤ κ) (P : Finset (Fin n × Fin n) → Prop)
    (h1 : ∀ A, ¬ P A → (cnt A : ℝ)/n ≤ κ) (h2 : ∑ A ∈ (Es n).filter P, wt c w A ≤ ε * tot c w n) :
    avg c w n Prod.fst ≤ κ + ε := by
  have ht := tot_pos hc hw hn
  have wn := fun A => wt_nonneg hc hn hw.le (n := n) A
  unfold avg
  rw [div_le_iff₀ ht]
  have : ∀ A ∈ Es n, wt c w A * ((cnt A : ℝ)/n) ≤ κ * wt c w A + (if P A then wt c w A else 0) := by
    intro A _
    split_ifs with h
    · have := mul_le_mul_of_nonneg_left (frac_cnt A).2 (wn A)
      have := mul_nonneg hκ (wn A)
      linarith
    · have := mul_le_mul_of_nonneg_left (h1 A h) (wn A)
      linarith
  refine (Finset.sum_le_sum this).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter]
  change κ * tot c w n + _ ≤ _
  linarith

lemma avg_fst_ge {c w : ℝ} (hc : 0 < c) (hw : 0 < w) {n : ℕ} (hn : c < n) {κ ε : ℝ} (hκ1 : κ ≤ 1) (P : Finset (Fin n × Fin n) → Prop)
    (h1 : ∀ A, ¬ P A → κ ≤ (cnt A : ℝ)/n) (h2 : ∑ A ∈ (Es n).filter P, wt c w A ≤ ε * tot c w n) :
    κ - ε ≤ avg c w n Prod.fst := by
  have ht := tot_pos hc hw hn
  have wn := fun A => wt_nonneg hc hn hw.le (n := n) A
  unfold avg
  rw [le_div_iff₀ ht]
  have : ∀ A ∈ Es n, κ * wt c w A ≤ wt c w A * ((cnt A : ℝ)/n) + (if P A then wt c w A else 0) := by
    intro A _
    split_ifs with h
    · have := mul_nonneg (wn A) (frac_cnt A).1
      have := mul_le_mul_of_nonneg_right hκ1 (wn A)
      linarith
    · have := mul_le_mul_of_nonneg_left (h1 A h) (wn A)
      linarith
  have h3 := Finset.sum_le_sum this
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter] at h3
  change κ * tot c w n ≤ _ at h3
  simp only
  linarith

lemma avg_cont (c : ℝ) (hc : 0 < c) {n : ℕ} (hn : c < n) (F : ℝ × ℝ → ℝ) : ContinuousOn (fun w => avg c w n F) (Set.Ioi 0) := by
  unfold avg
  apply ContinuousOn.div
  · unfold wt; fun_prop
  · unfold tot wt; fun_prop
  · intro w hw; exact (tot_pos hc hw hn).ne'

theorem coexist {c : ℝ} (hc2 : 2 < c) : Coexistence c := by
  have hc : 0 < c := by linarith
  obtain ⟨q, hq, hcq⟩ := exists_q hc2
  obtain ⟨g0, g1, -, cq, hrho, feq, hmax, hchi⟩ := max_crit hq hcq
  refine ⟨q, hq, hcq, ?_⟩
  intro g a b
  have hq0 : 0 < q := by linarith
  change 0 < g at g0
  change g < 1 at g1
  have hR : ∀ x, 0 ≤ x → (1-x)/q ≤ 1/c := by
    intro x hx
    calc (1-x)/q ≤ 1/q := by gcongr; linarith
      _ ≤ 1/c := one_div_le_one_div_of_le hc cq.le
  have ka : kap c q g = a := by
    unfold kap th
    rw [min_eq_left (hR g g0.le)]
    unfold AA
    change _ = (1 - g) - c * (1 - g)^2 / (2 * q)
    field_simp
  have kb : kap c q 0 = b := by
    unfold kap th
    rw [min_eq_left (hR 0 le_rfl)]
    unfold AA
    change _ = 1 - c / (2 * q)
    field_simp; ring
  have hcq' : c/(2*q) < 1/2 := by rw [div_lt_div_iff₀ (by positivity) two_pos]; linarith
  have hcq0 : 0 < c/(2*q) := by positivity
  have ea : a = (1-g) * (1 - c/(2*q)*(1-g)) := by
    change (1 - g) - c * (1 - g)^2 / (2 * q) = _; field_simp
  have eb : b = 1 - c/(2*q) := rfl
  have ha0 : 0 < a := by
    rw [ea]; apply mul_pos (by linarith); nlinarith
  have hab : a < b := by
    have : b - a = g*(1 - c/(2*q)*(2-g)) := by rw [ea, eb]; ring
    have : 0 < g*(1 - c/(2*q)*(2-g)) := by apply mul_pos g0; nlinarith
    linarith
  have hb1 : b < 1 := by rw [eb]; linarith
  have H : Phases c q (FF c q 0) g 0 :=
    ⟨hc, hq0, Or.inr ⟨g0, g1, hrho⟩, Or.inl ⟨rfl, cq.le⟩, fun α h1 h2 h3 h4 => hmax α h1 h2 h4 h3, feq, rfl⟩
  set m := (a+b)/2 with hm
  set d := b - a with hd
  have hd0 : 0 < d := by linarith
  have low : ∀ η0, 0 < η0 → ∀ᶠ n : ℕ in atTop, c < n ∧ ∀ w, 0 < w → Real.log (w/q) ≤ -η0 → avg c w n Prod.fst < m := by
    intro η0 hη0
    filter_upwards [H.bad g0.ne' (show 0 < d/16 by positivity) hη0 (show 0 < d/8 by positivity)] with n hn
    refine ⟨hn.1, fun w hw hl => ?_⟩
    have h1 := hn.2 w hw (by rw [abs_of_nonpos (by linarith)]; linarith)
    rw [ka] at h1
    refine lt_of_le_of_lt (avg_fst_le (κ := a + d/8) hc hw hn.1 (by positivity) _ ?_ h1) (by rw [hm]; linarith)
    intro A hA
    push Not at hA
    rw [abs_of_nonpos (by linarith)] at hA
    by_contra hcon
    push Not at hcon
    have := mul_lt_mul_of_neg_left hcon (show Real.log (w/q) < 0 by linarith)
    linarith
  have high : ∀ η0, 0 < η0 → ∀ᶠ n : ℕ in atTop, c < n ∧ ∀ w, 0 < w → η0 ≤ Real.log (w/q) → m < avg c w n Prod.fst := by
    intro η0 hη0
    filter_upwards [H.symm.bad g0.ne (show 0 < d/16 by positivity) hη0 (show 0 < d/8 by positivity)] with n hn
    refine ⟨hn.1, fun w hw hl => ?_⟩
    have h1 := hn.2 w hw (by rw [abs_of_nonneg (by linarith)]; linarith)
    rw [kb] at h1
    refine lt_of_lt_of_le ?_ (avg_fst_ge (κ := b - d/8) hc hw hn.1 (by linarith) _ ?_ h1)
    · rw [hm]; linarith
    intro A hA
    push Not at hA
    rw [abs_of_nonneg (by linarith)] at hA
    by_contra hcon
    push Not at hcon
    have := mul_lt_mul_of_pos_left hcon (show 0 < Real.log (w/q) by linarith)
    linarith
  refine ⟨ha0, hab, hb1, ?_, ?_, ?_⟩
  · -- existence of the calibrated weights
    have ex : ∀ᶠ n : ℕ in atTop, c < n ∧ ∃ w, 0 < w ∧ avg c w n Prod.fst = m := by
      filter_upwards [low 1 one_pos, high 1 one_pos] with n h1 h2
      refine ⟨h1.1, ?_⟩
      have e1 : Real.log (q*Real.exp (-1)/q) = -1 := by rw [mul_div_cancel_left₀ _ hq0.ne', Real.log_exp]
      have e2 : Real.log (q*Real.exp 1/q) = 1 := by rw [mul_div_cancel_left₀ _ hq0.ne', Real.log_exp]
      have l1 := h1.2 (q*Real.exp (-1)) (by positivity) e1.le
      have l2 := h2.2 (q*Real.exp 1) (by positivity) e2.ge
      have hle : q*Real.exp (-1) ≤ q*Real.exp 1 := by gcongr; norm_num
      have hpos : 0 < q*Real.exp (-1) := by positivity
      obtain ⟨w, hw1, hw2⟩ := intermediate_value_Icc hle ((avg_cont c hc h1.1 Prod.fst).mono
        (fun x hx => hpos.trans_le hx.1)) ⟨l1.le, l2.le⟩
      exact ⟨w, hpos.trans_le hw1.1, hw2⟩
    refine ⟨fun n => if h : ∃ w, 0 < w ∧ avg c w n Prod.fst = m then h.choose else 1, ?_, ?_⟩
    · intro n
      simp only
      split_ifs with h
      · exact h.choose_spec.1
      · exact one_pos
    · filter_upwards [ex] with n hn
      rw [average_eq hc _ hn.1]
      simp only [dif_pos hn.2]
      exact hn.2.choose_spec.2
  · -- limit of calibrated weights
    intro w hw
    obtain ⟨hw0, hw1⟩ := hw
    have hlog : Tendsto (fun n => Real.log (w n/q)) atTop (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [low ε hε, high ε hε, hw1] with n h1 h2 h3
      rw [average_eq hc _ h1.1] at h3
      rw [Real.dist_eq, sub_zero, abs_lt]
      constructor
      · by_contra hcon; push Not at hcon
        exact absurd h3 (h1.2 _ (hw0 n) hcon).ne
      · by_contra hcon; push Not at hcon
        exact absurd h3 (h2.2 _ (hw0 n) hcon).ne'
    have hwq : Tendsto w atTop (𝓝 q) := by
      have h1 := (Real.continuous_exp.tendsto 0).comp hlog
      have h2 := h1.const_mul q
      rw [Real.exp_zero, mul_one] at h2
      refine h2.congr fun n => ?_
      simp only [Function.comp]
      rw [Real.exp_log (div_pos (hw0 n) hq0)]; field_simp
    refine ⟨hwq, fun t F hF => ?_⟩
    have mix : ∀ G : ℝ × ℝ → ℝ, Continuous G → Tendsto (fun n => avg c (w n) n G) atTop (𝓝 ((G (a,g) + G (b,0))/2)) := by
      intro G hG
      set c1 := (G (b,0) - G (a,g))/d with hc1
      set c0 := G (a,g) - c1*a with hc0
      have hc1' : c1*d = G (b,0) - G (a,g) := by rw [hc1]; field_simp
      have h1 := H.conc hw0 hwq (G := fun p => G p - (c0 + c1*p.1)) (by fun_prop)
        (by rw [ka]; simp only; rw [hc0]; ring) (by rw [kb]; simp only; rw [hc0]; linear_combination -hc1')
      have h2 := h1.add_const (c0 + c1*m)
      have e : 0 + (c0 + c1*m) = (G (a,g) + G (b,0))/2 := by
        rw [hc0, hm]; linear_combination hc1'/2
      rw [e] at h2
      apply h2.congr'
      filter_upwards [ev_gt c, hw1] with n hn h3
      rw [average_eq hc _ hn] at h3
      rw [avg_affine hc (hw0 n) hn, h3]; ring
    have h1 := mix (fun p => Real.exp (t*p.1) * F p) (by fun_prop)
    have h2 := mix (fun p => Real.exp (t*p.1)) (by fun_prop)
    have h3 := h1.div h2 (by simp only; positivity)
    simp only at h3
    rw [div_div_div_cancel_right₀ two_ne_zero] at h3
    apply h3.congr'
    filter_upwards [ev_gt c] with n hn
    have hn0 : (0:ℝ) < n := hc.trans hn
    rw [average_eq hc _ hn]
    have hwt : ∀ A : Finset (Fin n × Fin n), wt c (w n * Real.exp (t/n)) A = wt c (w n) A * Real.exp (t*((cnt A:ℝ)/n)) := by
      intro A
      unfold wt
      rw [mul_pow, ← Real.exp_nat_mul, mul_assoc]; congr 3; ring
    simp only [Pi.div_apply]
    unfold avg
    rw [div_div_div_cancel_right₀ (tot_pos hc (hw0 n) hn).ne']
    unfold tot
    simp only [hwt]
    congr 1
    apply Finset.sum_congr rfl; intro A _; ring
  · -- rarity under the original law
    obtain ⟨α0, h1, h2, H1, h4⟩ := single_phases hc one_pos (Or.inl one_le_two)
    have hg2 : g/2 < α0 := h4 (g/2) (by positivity) (by linarith) hchi
    obtain ⟨δ, hδ, hfar⟩ := H1.far (show 0 < (α0-g/2)/2 by linarith)
    refine ⟨δ/2, by positivity, ?_⟩
    filter_upwards [hfar, H1.tot_lower (show 0 < δ/2 by positivity)] with n g2 g3
    have hn := g2.1
    have hn0 : (0:ℝ) < n := hc.trans hn
    have ht := tot_pos hc one_pos hn
    have wn := fun A => wt_nonneg hc hn zero_le_one (n := n) A
    rw [average_eq hc _ hn]
    unfold avg
    rw [div_le_iff₀ ht]
    have s1 : ∑ A ∈ Es n, wt c 1 A * (fun z : ℝ × ℝ => if z.2 ≤ g/2 then (1:ℝ) else 0) ((cnt A : ℝ)/n, (lar A : ℝ)/n) ≤
        ∑ A ∈ (Es n).filter (fun A => ¬ Near c 1 α0 ((α0-g/2)/2) A ∧ ¬ Near c 1 α0 ((α0-g/2)/2) A), wt c 1 A := by
      rw [Finset.sum_filter]
      apply Finset.sum_le_sum
      intro A _
      simp only
      by_cases h : (lar A : ℝ)/n ≤ g/2
      · rw [if_pos h, mul_one, if_pos]
        have : ¬ Near c 1 α0 ((α0-g/2)/2) A := by
          intro hN
          have := (abs_le.1 hN.1).1
          linarith
        exact ⟨this, this⟩
      · rw [if_neg h, mul_zero]
        split_ifs
        · exact wn A
        · exact le_rfl
    refine s1.trans (g2.2.trans ?_)
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left g3.2 (Real.exp_pos _).le)
    rw [mul_left_comm, ← Real.exp_add]; congr 2; ring

theorem main_proof : ∀ c : ℝ, 0 < c → (c ≤ 2 → SinglePhase c) ∧ (2 < c → Coexistence c) :=
  fun _ hc => ⟨fun h => single_phase hc h, fun h => coexist h⟩

end final
end Stp

end

theorem OMA.solution : type_of% @OMA.S_mo_270411.main := by
  exact Stp.main_proof
