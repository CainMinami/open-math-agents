import OMAStatements.S_mo_247486_c2
import Mathlib

open OMA.S_mo_247486_c2 Pointwise

namespace P247486

/-- joined inside the open interval -/
def Conn {P : Type} [PartialOrder P] (x y p q : P) : Prop :=
  ∃ (hp : p ∈ Set.Ioo x y) (hq : q ∈ Set.Ioo x y),
    (comparabilityGraph (Set.Ioo x y)).Reachable ⟨p, hp⟩ ⟨q, hq⟩

lemma Conn.symm {P : Type} [PartialOrder P] {x y p q : P} (h : Conn x y p q) : Conn x y q p := by
  obtain ⟨a, b, c⟩ := h; exact ⟨b, a, c.symm⟩

lemma Conn.trans {P : Type} [PartialOrder P] {x y p q r : P} (h : Conn x y p q)
    (h' : Conn x y q r) : Conn x y p r := by
  obtain ⟨a, b, c⟩ := h; obtain ⟨a', b', c'⟩ := h'; exact ⟨a, b', c.trans c'⟩

lemma Conn.of_le {P : Type} [PartialOrder P] {x y p q : P} (h1 : x < p) (h2 : q < y)
    (h : p ≤ q) : Conn x y p q := by
  refine ⟨⟨h1, h.trans_lt h2⟩, ⟨h1.trans_le h, h2⟩, ?_⟩
  by_cases e : p = q
  · subst e; exact SimpleGraph.Reachable.refl _
  · apply SimpleGraph.Adj.reachable
    rw [comparabilityGraph, SimpleGraph.fromRel_adj]
    exact ⟨fun h => e (congrArg Subtype.val h), Or.inl h⟩

/-- Open intervals of length at least 3 in a distributive lattice are connected. -/
lemma dist {L : Type} [DistribLattice L] (C : L → L → Prop) (hs : ∀ a b, C a b → C b a)
    (ht : ∀ a b c, C a b → C b c → C a c) {x y : L}
    (hC : ∀ a b, x < a → b < y → a ≤ b → C a b) {u v : L} (hu : x < u) (huv : u < v) (hv : v < y)
    {a b : L} (ha : x < a) (ha' : a < y) (hb : x < b) (hb' : b < y) : C a b := by
  by_cases h1 : x < a ⊓ b
  · exact ht _ _ _ (hs _ _ (hC _ _ h1 ha' inf_le_left)) (hC _ _ h1 hb' inf_le_right)
  by_cases h2 : a ⊔ b < y
  · exact ht _ _ _ (hC _ _ ha h2 le_sup_left) (hs _ _ (hC _ _ hb h2 le_sup_right))
  have e1 : a ⊓ b = x := by
    by_contra h; exact h1 (lt_of_le_of_ne (le_inf ha.le hb.le) (Ne.symm h))
  have e2 : a ⊔ b = y := by
    by_contra h; exact h2 (lt_of_le_of_ne (sup_le ha'.le hb'.le) h)
  have step : ∀ a b : L, x < a → a < y → x < b → b < y → a ⊓ b = x → a ⊔ b = y →
      ∀ c, x < c → c < a → C a b := by
    intro a b ha ha' hb hb' e1 e2 c hc hca
    have h3 : c ⊔ b < y := by
      refine lt_of_le_of_ne (sup_le (hca.le.trans ha'.le) hb'.le) fun h => hca.ne ?_
      have : a = a ⊓ (c ⊔ b) := by rw [h]; exact (inf_eq_left.2 ha'.le).symm
      rw [inf_sup_left, e1, inf_eq_right.2 hca.le, sup_eq_left.2 hc.le] at this
      exact this.symm
    exact ht _ _ _ (hs _ _ (hC _ _ hc ha' hca.le))
      (ht _ _ _ (hC _ _ hc h3 le_sup_left) (hs _ _ (hC _ _ hb h3 le_sup_right)))
  by_cases h3 : ∃ c, x < c ∧ c < a
  · obtain ⟨c, h, h'⟩ := h3
    exact step a b ha ha' hb hb' e1 e2 c h h'
  by_cases h4 : ∃ c, x < c ∧ c < b
  · obtain ⟨c, h, h'⟩ := h4
    exact hs _ _ (step b a hb hb' ha ha' (by rw [inf_comm, e1]) (by rw [sup_comm, e2]) c h h')
  exfalso
  have key : ∀ w, x < w → w < y → w = a ∨ w = b := by
    intro w hw hw'
    have e : w = (w ⊓ a) ⊔ (w ⊓ b) := by rw [← inf_sup_left, e2, inf_eq_left.2 hw'.le]
    have k1 : w ⊓ a = x ∨ w ⊓ a = a := by
      by_contra h; push Not at h
      exact h3 ⟨w ⊓ a, lt_of_le_of_ne (le_inf hw.le ha.le) (Ne.symm h.1), lt_of_le_of_ne inf_le_right h.2⟩
    have k2 : w ⊓ b = x ∨ w ⊓ b = b := by
      by_contra h; push Not at h
      exact h4 ⟨w ⊓ b, lt_of_le_of_ne (le_inf hw.le hb.le) (Ne.symm h.1), lt_of_le_of_ne inf_le_right h.2⟩
    rcases k1 with k1 | k1 <;> rcases k2 with k2 | k2 <;> rw [k1, k2] at e
    · simp at e; exact absurd e hw.ne'
    · right; rw [e]; exact sup_eq_right.2 hb.le
    · left; rw [e]; exact sup_eq_left.2 ha.le
    · rw [e2] at e; exact absurd e hw'.ne
  rcases key u hu (huv.trans hv) with rfl | rfl <;> rcases key v (hu.trans huv) hv with rfl | rfl
  · exact lt_irrefl _ huv
  · rw [inf_eq_left.2 huv.le] at e1; exact ha.ne' e1
  · rw [inf_eq_right.2 huv.le] at e1; exact hb.ne' e1
  · exact lt_irrefl _ huv

variable {G : Type} [Group G] {H : Subgroup G} {n : ℕ}
  (e : Set.Icc H (⊤ : Subgroup G) ≃o Finset (Fin n))

/-- subgroup attached to an element of the Boolean lattice -/
def S (A : Finset (Fin n)) : Subgroup G := (e.symm A).1

lemma S_le {A B : Finset (Fin n)} : S e A ≤ S e B ↔ A ≤ B :=
  (Subtype.coe_le_coe (x := e.symm A) (y := e.symm B)).trans e.symm.le_iff_le

lemma S_surj {K : Subgroup G} (hK : H ≤ K) : ∃ A, S e A = K :=
  ⟨e ⟨K, hK, le_top⟩, by simp [S]⟩

def F (g : G) (A : Finset (Fin n)) : BoundedCosetPoset H :=
  ⟨MulOpposite.op g • (S e A : Set G), Or.inr ⟨S e A, (e.symm A).2.1, g, rfl⟩⟩

lemma mem_F {g h : G} {A : Finset (Fin n)} : h ∈ (F e g A).1 ↔ h * g⁻¹ ∈ S e A :=
  mem_rightCoset_iff g

lemma F_le {g : G} {A B : Finset (Fin n)} : F e g A ≤ F e g B ↔ A ≤ B := by
  rw [← S_le e]
  constructor
  · intro h k hk
    have : k * g ∈ (F e g B).1 := h ((mem_F e).2 (by simpa using hk))
    simpa using (mem_F e).1 this
  · intro h k hk
    exact (mem_F e).2 (h ((mem_F e).1 hk))

lemma F_lt {g : G} {A B : Finset (Fin n)} : F e g A < F e g B ↔ A < B := by
  rw [lt_iff_le_not_ge, lt_iff_le_not_ge, F_le, F_le]

lemma F_self (g : G) (A : Finset (Fin n)) : g ∈ (F e g A).1 := (mem_F e).2 (by simp [one_mem])

lemma F_eq {g h : G} {A : Finset (Fin n)} (hh : h ∈ (F e g A).1) : F e g A = F e h A := by
  have h1 := (mem_F e).1 hh
  refine Subtype.ext (Set.ext fun k => ?_)
  rw [mem_F, mem_F]
  constructor
  · intro hk
    have := mul_mem hk (inv_mem h1)
    simpa [mul_assoc] using this
  · intro hk
    have := mul_mem hk h1
    simpa [mul_assoc] using this

/-- every element containing `g` is the coset through `g` of some `S A` -/
lemma lift {p : BoundedCosetPoset H} {g : G} (hg : g ∈ p.1) : ∃ A, p = F e g A := by
  obtain ⟨s, rfl | ⟨K, hK, k, rfl⟩⟩ := p
  · exact absurd hg (Set.notMem_empty g)
  · obtain ⟨A, rfl⟩ := S_surj e hK
    exact ⟨A, F_eq e hg⟩

lemma core {g : G} {U V L : Finset (Fin n)} (h1 : U < V) (h2 : V < L)
    {x : BoundedCosetPoset H} (hx : x.1 = ∅) {l : G} (hl : l ∈ S e L) :
    ∀ h ∈ (F e g L).1, Conn x (F e g L) (F e h ⊥) (F e (l * h) ⊥) := by
  have bot : ∀ h A, x < F e h A := by
    intro h A
    refine lt_of_le_of_ne (fun k hk => ?_) fun hh => ?_
    · rw [hx] at hk; exact absurd hk (Set.notMem_empty k)
    · have := F_self e h A
      rw [← hh, hx] at this; exact Set.notMem_empty _ this
  have hVne : V ≠ ⊥ := ((bot_le (a := U)).trans_lt h1).ne'
  have hcl : S e L ≤ Subgroup.closure ((S e V : Set G) ∪ (S e (L \ V) : Set G)) := by
    rw [Subgroup.closure_union, Subgroup.closure_eq, Subgroup.closure_eq]
    obtain ⟨A, hA⟩ := S_surj e (K := S e V ⊔ S e (L \ V)) ((e.symm V).2.1.trans le_sup_left)
    rw [← hA, S_le]
    have a1 : V ≤ A := by rw [← S_le e, hA]; exact le_sup_left
    have a2 : L \ V ≤ A := by rw [← S_le e, hA]; exact le_sup_right
    exact sdiff_le_iff.1 a2 |>.trans (sup_le a1 le_rfl)
  have gen : ∀ M, M < L → ∀ m ∈ S e M, ∀ h ∈ (F e g L).1,
      Conn x (F e g L) (F e h ⊥) (F e (m * h) ⊥) := by
    intro M hM m hm h hh
    have b1 : F e h M < F e g L := by rw [F_eq e hh, F_lt]; exact hM
    have b2 : F e h M = F e (m * h) M := F_eq e ((mem_F e).2 (by simpa using hm))
    refine (Conn.of_le (bot _ _) b1 ((F_le e).2 bot_le)).trans (Conn.symm ?_)
    refine Conn.of_le (bot _ _) b1 ?_
    rw [b2]; exact (F_le e).2 bot_le
  have hW : L \ V < L := by
    refine lt_of_le_of_ne sdiff_le fun h => hVne ?_
    have : Disjoint V L := (sdiff_eq_self_iff_disjoint.1 h)
    exact (this.mono_right h2.le).eq_bot_of_self
  have hmem : ∀ m ∈ S e L, ∀ h ∈ (F e g L).1, m * h ∈ (F e g L).1 := by
    intro m hm h hh
    rw [mem_F] at hh ⊢
    rw [mul_assoc]; exact mul_mem hm hh
  have hle : Subgroup.closure ((S e V : Set G) ∪ (S e (L \ V) : Set G)) ≤ S e L := by
    rw [Subgroup.closure_le]
    exact Set.union_subset ((S_le e).2 h2.le) ((S_le e).2 hW.le)
  have := hcl hl
  induction this using Subgroup.closure_induction with
  | mem m hm =>
    rcases hm with hm | hm
    · exact gen V h2 m hm
    · exact gen _ hW m hm
  | one =>
    intro h hh
    rw [one_mul]
    exact Conn.of_le (bot _ _)
      (by rw [F_eq e hh, F_lt]; exact (bot_le.trans_lt h1).trans h2) le_rfl
  | mul a b ha hb iha ihb =>
    intro h hh
    rw [mul_assoc]
    exact (ihb (hle hb) h hh).trans (iha (hle ha) _ (hmem b (hle hb) h hh))
  | inv a ha iha =>
    intro h hh
    have := iha (hle ha) (a⁻¹ * h) (hmem _ (inv_mem (hle ha)) h hh)
    rw [mul_inv_cancel_left] at this
    exact this.symm

end P247486

open P247486 in
theorem OMA.solution : type_of% @OMA.S_mo_247486_c2.main := by
  rintro G _ H n ⟨e⟩ x y ⟨⟨u, hu⟩, ⟨v, hv⟩, huv⟩
  replace huv : u < v := huv
  have main : ∀ a b, a ∈ Set.Ioo x y → b ∈ Set.Ioo x y → Conn x y a b := by
    intro a b ha hb
    have ne : ∀ {p q : BoundedCosetPoset H}, p < q → q.1.Nonempty := by
      intro p q h
      by_contra hq
      rw [Set.not_nonempty_iff_eq_empty] at hq
      refine h.not_ge fun k hk => ?_
      rw [hq] at hk; exact absurd hk (Set.notMem_empty k)
    by_cases hx : x.1 = ∅
    · obtain ⟨g, hg⟩ := ne hu.1
      obtain ⟨U, rfl⟩ := lift e hg
      obtain ⟨V, rfl⟩ := lift e (huv.le hg)
      obtain ⟨L, rfl⟩ := lift e (hv.2.le (huv.le hg))
      have h1 := (F_lt e).1 huv
      have h2 := (F_lt e).1 hv.2
      obtain ⟨p, hp⟩ := ne ha.1
      obtain ⟨q, hq⟩ := ne hb.1
      have hpL := ha.2.le hp
      have hqL := hb.2.le hq
      obtain ⟨A, rfl⟩ := lift e hp
      obtain ⟨B, rfl⟩ := lift e hq
      have hl : q * p⁻¹ ∈ S e L := by
        have := mul_mem ((mem_F e).1 hqL) (inv_mem ((mem_F e).1 hpL))
        simpa [mul_assoc] using this
      have c := core e h1 h2 hx hl p hpL
      rw [inv_mul_cancel_right] at c
      obtain ⟨c1, c2, -⟩ := id c
      exact ((Conn.of_le c1.1 ha.2 ((F_le e).2 bot_le)).symm.trans c).trans
        (Conn.of_le c2.1 hb.2 ((F_le e).2 bot_le))
    · obtain ⟨g, hg⟩ := Set.nonempty_iff_ne_empty.2 hx
      obtain ⟨U, rfl⟩ := lift e (hu.1.le hg)
      obtain ⟨V, rfl⟩ := lift e (hv.1.le hg)
      obtain ⟨L, rfl⟩ := lift e (hu.2.le (hu.1.le hg))
      obtain ⟨A, rfl⟩ := lift e (ha.1.le hg)
      obtain ⟨B, rfl⟩ := lift e (hb.1.le hg)
      obtain ⟨X, rfl⟩ := lift e hg
      refine dist (fun A B => Conn (F e g X) (F e g L) (F e g A) (F e g B))
        (fun _ _ h => h.symm) (fun _ _ _ h h' => h.trans h')
        (fun a b h h' h'' => Conn.of_le ((F_lt e).2 h) ((F_lt e).2 h') ((F_le e).2 h''))
        ((F_lt e).1 hu.1) ((F_lt e).1 huv) ((F_lt e).1 hv.2)
        ((F_lt e).1 ha.1) ((F_lt e).1 ha.2) ((F_lt e).1 hb.1) ((F_lt e).1 hb.2)
  haveI : Nonempty (Set.Ioo x y) := ⟨⟨u, hu⟩⟩
  refine SimpleGraph.Connected.mk fun a b => ?_
  obtain ⟨_, _, h⟩ := main a b a.2 b.2
  exact h
