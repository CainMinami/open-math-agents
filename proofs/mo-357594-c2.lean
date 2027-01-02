import OMAStatements.S_mo_357594_c2
import Mathlib

open Finset
open scoped Classical
open OMA.S_mo_357594_c2

namespace OMAProof357594

def nx {n : ℕ} (i : Fin n) : Fin n :=
  if h : i.val + 1 < n then ⟨i.val + 1, h⟩ else ⟨0, by have := i.isLt; omega⟩

def pv {n : ℕ} (i : Fin n) : Fin n :=
  if h : i.val = 0 then ⟨n - 1, by have := i.isLt; omega⟩ else ⟨i.val - 1, by have := i.isLt; omega⟩

lemma nx_val {n : ℕ} (i : Fin n) : (nx i).val = if i.val + 1 < n then i.val + 1 else 0 := by
  unfold nx; split_ifs <;> rfl

lemma pv_val {n : ℕ} (i : Fin n) : (pv i).val = if i.val = 0 then n - 1 else i.val - 1 := by
  unfold pv; split_ifs <;> rfl

lemma nx_pv {n : ℕ} (i : Fin n) : nx (pv i) = i := by
  apply Fin.ext; rw [nx_val, pv_val]; have := i.isLt; split_ifs <;> omega

lemma pv_nx {n : ℕ} (i : Fin n) : pv (nx i) = i := by
  apply Fin.ext; rw [pv_val, nx_val]; have := i.isLt
  by_cases h : i.val + 1 < n
  · rw [if_pos h, if_neg (by omega)]; omega
  · rw [if_neg h, if_pos rfl]; omega

lemma nx_ne {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : nx i ≠ i := by
  intro h; have h' := congrArg Fin.val h; rw [nx_val] at h'; have := i.isLt
  split_ifs at h' <;> omega

lemma pv_ne {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : pv i ≠ i := by
  intro h; have h' := congrArg Fin.val h; rw [pv_val] at h'; have := i.isLt
  split_ifs at h' <;> omega

def fS {n k : ℕ} (s : Fin n → Bool) (i : Fin n) (b : Fin 3) (j : Fin k) : Fin 3 :=
  if b = 1 ∧ j.val = 0 then 1 else if b = 0 ∧ j.val = 0 ∧ s i = true then 1 else 0

lemma fS_ne2 {n k : ℕ} (s : Fin n → Bool) (i : Fin n) (b : Fin 3) (j : Fin k) :
    fS s i b j ≠ 2 := by
  unfold fS; split_ifs <;> decide

def tgt {n k : ℕ} (s : Fin n → Bool) (i : Fin n) (a b : Fin 3) (j : Fin k) : Fin n :=
  if a = fS s i b j then nx i else i

lemma tgt_cases {n k : ℕ} (s : Fin n → Bool) (i : Fin n) (a b : Fin 3) (j : Fin k) :
    tgt s i a b j = i ∨ tgt s i a b j = nx i := by
  unfold tgt; split_ifs
  · right; rfl
  · left; rfl

def R {n k : ℕ} (s : Fin n → Bool) : V n k → V n k → Prop
  | (i, Sum.inl a), (i', Sum.inr (b, j)) => i' = tgt s i a b j
  | _, _ => False

def Gs {n k : ℕ} (s : Fin n → Bool) : SimpleGraph (V n k) where
  Adj x y := R s x y ∨ R s y x
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨by
    intro x h
    rcases x with ⟨i, a | ⟨b, j⟩⟩ <;> simp [R] at h⟩

lemma adj_hn {n k : ℕ} (s : Fin n → Bool) (i i' : Fin n) (a b : Fin 3) (j : Fin k) :
    (Gs s).Adj ((i, Sum.inl a) : V n k) (i', Sum.inr (b, j)) ↔ i' = tgt s i a b j :=
  ⟨fun h => Or.elim h id False.elim, Or.inl⟩

lemma adj_nh {n k : ℕ} (s : Fin n → Bool) (i i' : Fin n) (a b : Fin 3) (j : Fin k) :
    (Gs s).Adj ((i', Sum.inr (b, j)) : V n k) (i, Sum.inl a) ↔ i' = tgt s i a b j :=
  ⟨fun h => Or.elim h False.elim id, Or.inr⟩

lemma adj_hh {n k : ℕ} (s : Fin n → Bool) (i i' : Fin n) (a a' : Fin 3) :
    ¬ (Gs s).Adj ((i, Sum.inl a) : V n k) (i', Sum.inl a') :=
  fun h => Or.elim h id id

lemma adj_nn {n k : ℕ} (s : Fin n → Bool) (i i' : Fin n) (p p' : Fin 3 × Fin k) :
    ¬ (Gs s).Adj ((i, Sum.inr p) : V n k) (i', Sum.inr p') :=
  fun h => Or.elim h id id

lemma deg_hub {n k : ℕ} (s : Fin n → Bool) (i : Fin n) (a : Fin 3) :
    (Gs s).degree ((i, Sum.inl a) : V n k) = 3 * k := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have key : (Gs s).neighborFinset ((i, Sum.inl a) : V n k) =
      univ.image (fun p : Fin 3 × Fin k => ((tgt s i a p.1 p.2, Sum.inr p) : V n k)) := by
    ext ⟨i', c | ⟨b, j⟩⟩
    · rw [SimpleGraph.mem_neighborFinset, mem_image]
      constructor
      · intro h; exact absurd h (adj_hh s i i' a c)
      · rintro ⟨p, _, hp⟩; simp at hp
    · rw [SimpleGraph.mem_neighborFinset, adj_hn, mem_image]
      constructor
      · intro h; subst h; exact ⟨(b, j), mem_univ _, rfl⟩
      · rintro ⟨p, _, hp⟩
        simp only [Prod.mk.injEq, Sum.inr.injEq] at hp
        obtain ⟨h1, rfl⟩ := hp
        exact h1.symm
  rw [key, card_image_of_injective]
  · simp
  · intro p q h; simp only [Prod.mk.injEq, Sum.inr.injEq] at h; exact h.2

lemma deg_non {n k : ℕ} (hn : 2 ≤ n) (s : Fin n → Bool) (i' : Fin n) (b : Fin 3) (j : Fin k) :
    (Gs s).degree ((i', Sum.inr (b, j)) : V n k) = 3 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have key : (Gs s).neighborFinset ((i', Sum.inr (b, j)) : V n k) =
      univ.image (fun a : Fin 3 => if a = fS s i' b j then
        ((pv i', Sum.inl (fS s (pv i') b j)) : V n k) else (i', Sum.inl a)) := by
    ext ⟨i, c | ⟨b', j'⟩⟩
    · rw [SimpleGraph.mem_neighborFinset, adj_nh, mem_image]
      simp only [mem_univ, true_and]
      constructor
      · intro h
        unfold tgt at h
        split_ifs at h with hc
        · subst h
          refine ⟨fS s (nx i) b j, ?_⟩
          rw [if_pos rfl, pv_nx, hc]
        · subst h
          exact ⟨c, by rw [if_neg hc]⟩
      · rintro ⟨a, ha⟩
        unfold tgt
        split_ifs at ha with h1
        · simp only [Prod.mk.injEq, Sum.inl.injEq] at ha
          obtain ⟨rfl, rfl⟩ := ha
          rw [if_pos rfl, nx_pv]
        · simp only [Prod.mk.injEq, Sum.inl.injEq] at ha
          obtain ⟨rfl, rfl⟩ := ha
          rw [if_neg h1]
    · rw [SimpleGraph.mem_neighborFinset, mem_image]
      constructor
      · intro h; exact absurd h (adj_nn _ _ _ _ _)
      · rintro ⟨a, _, ha⟩
        split_ifs at ha <;> simp at ha
  rw [key, card_image_of_injective]
  · simp
  · intro a a' h
    simp only at h
    split_ifs at h with h1 h2 h2
    · rw [h1, h2]
    · simp only [Prod.mk.injEq] at h; exact absurd h.1 (pv_ne hn i')
    · simp only [Prod.mk.injEq] at h; exact absurd h.1.symm (pv_ne hn i')
    · simpa using h

lemma conn {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) (s : Fin n → Bool) :
    (Gs (k := k) s).Connected := by
  have f10 : ∀ i, fS s i 1 (⟨0, hk⟩ : Fin k) = 1 := by intro i; simp [fS]
  have f20 : ∀ i, fS s i 2 (⟨0, hk⟩ : Fin k) = 0 := by intro i; simp [fS]
  have lay : ∀ (i : Fin n) (c : Layer k), (Gs (k := k) s).Reachable (i, Sum.inl 2) (i, c) := by
    intro i c
    rcases c with c | ⟨b, j⟩
    · have hc : c = 0 ∨ c = 1 ∨ c = 2 := by fin_cases c <;> simp
      rcases hc with rfl | rfl | rfl
      · have h1 : (Gs (k := k) s).Adj (i, Sum.inl 2) (i, Sum.inr (1, ⟨0, hk⟩)) := by
          rw [adj_hn]; unfold tgt; rw [if_neg (fS_ne2 s i 1 _).symm]
        have h2 : (Gs (k := k) s).Adj (i, Sum.inr (1, ⟨0, hk⟩)) (i, Sum.inl 0) := by
          rw [adj_nh]; unfold tgt; rw [f10, if_neg (by decide)]
        exact h1.reachable.trans h2.reachable
      · have h1 : (Gs (k := k) s).Adj (i, Sum.inl 2) (i, Sum.inr (2, ⟨0, hk⟩)) := by
          rw [adj_hn]; unfold tgt; rw [if_neg (fS_ne2 s i 2 _).symm]
        have h2 : (Gs (k := k) s).Adj (i, Sum.inr (2, ⟨0, hk⟩)) (i, Sum.inl 1) := by
          rw [adj_nh]; unfold tgt; rw [f20, if_neg (by decide)]
        exact h1.reachable.trans h2.reachable
      · exact SimpleGraph.Reachable.refl _
    · have h1 : (Gs (k := k) s).Adj (i, Sum.inl 2) (i, Sum.inr (b, j)) := by
        rw [adj_hn]; unfold tgt; rw [if_neg (fS_ne2 s i b j).symm]
      exact h1.reachable
  have step : ∀ i : Fin n, (Gs (k := k) s).Reachable (i, Sum.inl 2) (nx i, Sum.inl 2) := by
    intro i
    have h1 : (Gs (k := k) s).Adj (i, Sum.inl 0) (nx i, Sum.inr (2, ⟨0, hk⟩)) := by
      rw [adj_hn]; unfold tgt; rw [f20, if_pos rfl]
    have h2 : (Gs (k := k) s).Adj (nx i, Sum.inr (2, ⟨0, hk⟩)) (nx i, Sum.inl 2) := by
      rw [adj_nh]; unfold tgt; rw [if_neg (fS_ne2 s _ 2 _).symm]
    exact (lay i (Sum.inl 0)).trans (h1.reachable.trans h2.reachable)
  have base : ∀ m (hm : m < n), (Gs (k := k) s).Reachable ((⟨0, by omega⟩ : Fin n), Sum.inl 2)
      ((⟨m, hm⟩ : Fin n), Sum.inl 2) := by
    intro m
    induction m with
    | zero => intro hm; exact SimpleGraph.Reachable.refl _
    | succ m ih =>
      intro hm
      have e : nx (⟨m, by omega⟩ : Fin n) = ⟨m + 1, hm⟩ := by
        apply Fin.ext; rw [nx_val]; simp [hm]
      rw [← e]
      exact (ih (by omega)).trans (step _)
  have hu : ∀ w : V n k, (Gs (k := k) s).Reachable ((⟨0, by omega⟩ : Fin n), Sum.inl 2) w := by
    rintro ⟨i, c⟩
    exact (base i.val i.isLt).trans (lay i c)
  refine @SimpleGraph.Connected.mk _ _ ?_ ⟨((⟨0, by omega⟩ : Fin n), Sum.inl 2)⟩
  intro u v
  exact (hu u).symm.trans (hu v)

lemma gs_inj {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) :
    Function.Injective (fun s : Fin n → Bool => Gs (k := k) s) := by
  intro s s' h
  simp only at h
  funext i
  have key : ∀ t : Fin n → Bool,
      (Gs (k := k) t).Adj (i, Sum.inl 0) (nx i, Sum.inr (0, ⟨0, hk⟩)) ↔ t i = false := by
    intro t
    rw [adj_hn]; unfold tgt fS
    cases ht : t i <;> simp [nx_ne hn i]
  have e : (s i = false) ↔ (s' i = false) := by rw [← key s, ← key s', h]
  cases hs : s i <;> cases hs' : s' i <;> simp_all

lemma loc_step {n : ℕ} (r : ℕ) (hr : 1 ≤ r) (u v : Fin n) (h : v = u ∨ v = nx u) :
    (u.val ≤ v.val + r ∧ v.val ≤ u.val + r) ∨ n + v.val ≤ u.val + r ∨ n + u.val ≤ v.val + r := by
  have := u.isLt
  rcases h with rfl | rfl
  · left; omega
  · rw [nx_val]; split_ifs <;> omega

lemma prob_one {X : Type} [Fintype X] (P E : SimpleGraph X → Prop) (hne : 0 < (sample P).card)
    (h : ∀ G, P G → E G) : probability P E = 1 := by
  unfold probability
  rw [Finset.filter_true_of_mem (fun G hG => h G (by simpa [sample] using hG))]
  have : ((sample P).card : ℚ) ≠ 0 := by exact_mod_cast hne.ne'
  exact div_self this

lemma frag_one {X : Type} [Fintype X] (G : SimpleGraph X) (S : Finset X)
    (hb : ∀ x y, G.Adj x y → x ∉ S → y ∈ S) : Fragments G S 1 := by
  intro x hx
  have key : ∀ y, Survives G S x y → y = x := by
    intro y h
    rcases Relation.ReflTransGen.cases_head h with h' | ⟨b, ⟨hab, hxS, hbS⟩, _⟩
    · exact h'.symm
    · exact absurd (hb x b hab hxS) hbS
  apply Finset.card_le_one.mpr
  intro a ha b hb'
  simp only [mem_filter, mem_univ, true_and] at ha hb'
  rw [key a ha, key b hb']

lemma block_eq (q r a b : ℕ) (hq : 0 < q) (ha : r ≤ a % q) (hb : r ≤ b % q)
    (h1 : a ≤ b + r) (h2 : b ≤ a + r) : b / q = a / q := by
  have ea := Nat.div_add_mod a q
  have eb := Nat.div_add_mod b q
  have la := Nat.mod_lt a hq
  have lb := Nat.mod_lt b hq
  rcases lt_trichotomy (a / q) (b / q) with h | h | h
  · have h' : q * (a / q + 1) ≤ q * (b / q) := Nat.mul_le_mul_left q h
    rw [mul_add, mul_one] at h'
    omega
  · exact h.symm
  · have h' : q * (b / q + 1) ≤ q * (a / q) := Nat.mul_le_mul_left q h
    rw [mul_add, mul_one] at h'
    omega

lemma block_card {n : ℕ} (q c : ℕ) (hq : 0 < q) :
    (univ.filter (fun y : V n 1 => y.1.val / q = c)).card ≤ q * 6 := by
  have : (univ.filter (fun y : V n 1 => y.1.val / q = c)).card ≤
      ((range q) ×ˢ (univ : Finset (Layer 1))).card := by
    apply card_le_card_of_injOn (fun y : V n 1 => (y.1.val % q, y.2))
    · intro y _
      simp [Nat.mod_lt _ hq]
    · intro y hy y' hy' h
      simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hy hy'
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      have e1 := Nat.div_add_mod y.1.val q
      have e2 := Nat.div_add_mod y'.1.val q
      rw [hy] at e1; rw [hy'] at e2
      exact Prod.ext (Fin.ext (by omega)) h2
  simpa using this

lemma part3 (X : Type) [Fintype X] (G : SimpleGraph X) (D m : ℕ) (S : Finset X)
    (hc : G.Connected) (hD : ∀ x, G.degree x ≤ D) (hF : Fragments G S m) :
    Fintype.card X ≤ max m (S.card * (1 + D * m)) := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨s0, hs0⟩
  · have x0 : X := hc.nonempty.some
    have hall : (univ.filter (Survives G ∅ x0)) = univ := by
      apply filter_true_of_mem
      intro y _
      have hr := hc.preconnected x0 y
      rw [SimpleGraph.reachable_iff_reflTransGen] at hr
      exact Relation.ReflTransGen.mono (r := G.Adj)
        (p := fun a b => G.Adj a b ∧ a ∉ (∅ : Finset X) ∧ b ∉ (∅ : Finset X))
        (fun a b h => ⟨h, by simp, by simp⟩) _ _ hr
    have h := hF x0 (by simp)
    rw [hall, card_univ] at h
    exact le_max_of_le_left h
  · have key : ∀ x, Relation.ReflTransGen G.Adj x s0 → x ∉ S →
        ∃ s ∈ S, ∃ y, G.Adj s y ∧ y ∉ S ∧ Survives G S y x := by
      intro x hr
      induction hr using Relation.ReflTransGen.head_induction_on with
      | refl => intro hx; exact absurd hs0 hx
      | @head a b hab hbc ih =>
        intro hx
        by_cases hb : b ∈ S
        · exact ⟨b, hb, a, hab.symm, hx, Relation.ReflTransGen.refl⟩
        · obtain ⟨s, hs, y, hsy, hy, hsurv⟩ := ih hb
          exact ⟨s, hs, y, hsy, hy, hsurv.tail ⟨hab.symm, hb, hx⟩⟩
    have sub : Sᶜ ⊆ S.biUnion (fun s => ((G.neighborFinset s).filter (· ∉ S)).biUnion
        (fun y => univ.filter (Survives G S y))) := by
      intro x hx
      rw [mem_compl] at hx
      have hr := hc.preconnected x s0
      rw [SimpleGraph.reachable_iff_reflTransGen] at hr
      obtain ⟨s, hs, y, hsy, hy, hsurv⟩ := key x hr hx
      simp only [mem_biUnion, mem_filter, mem_univ, true_and, SimpleGraph.mem_neighborFinset]
      exact ⟨s, hs, y, ⟨hsy, hy⟩, hsurv⟩
    have bound : (S.biUnion (fun s => ((G.neighborFinset s).filter (· ∉ S)).biUnion
        (fun y => univ.filter (Survives G S y)))).card ≤ S.card * (D * m) := by
      calc _ ≤ ∑ s ∈ S, (((G.neighborFinset s).filter (· ∉ S)).biUnion
              (fun y => univ.filter (Survives G S y))).card := card_biUnion_le
        _ ≤ ∑ s ∈ S, D * m := by
          apply sum_le_sum
          intro s _
          calc _ ≤ ∑ y ∈ (G.neighborFinset s).filter (· ∉ S),
                  (univ.filter (Survives G S y)).card := card_biUnion_le
            _ ≤ ∑ y ∈ (G.neighborFinset s).filter (· ∉ S), m := by
              apply sum_le_sum
              intro y hy
              simp only [mem_filter] at hy
              exact hF y hy.2
            _ = ((G.neighborFinset s).filter (· ∉ S)).card * m := by
              rw [sum_const, smul_eq_mul]
            _ ≤ D * m := by
              apply Nat.mul_le_mul_right
              exact (card_filter_le _ _).trans
                ((SimpleGraph.card_neighborFinset_eq_degree G s).le.trans (hD s))
        _ = S.card * (D * m) := by rw [sum_const, smul_eq_mul]
    have hcomp := Finset.card_compl S
    have hle : S.card ≤ Fintype.card X := card_le_univ S
    have hsub := card_le_card sub
    calc Fintype.card X ≤ S.card + S.card * (D * m) := by omega
      _ = S.card * (1 + D * m) := by ring
      _ ≤ _ := le_max_right _ _

end OMAProof357594

open OMAProof357594

theorem OMA.solution : type_of% @OMA.S_mo_357594_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro k hk n hn
    have hn2 : 2 ≤ n := by omega
    have hk1 : 1 ≤ k := by omega
    have hubs_eq : ∀ s : Fin n → Bool, hubs (Gs (k := k) s) = high n k := by
      intro s
      ext ⟨i, c | ⟨b, j⟩⟩
      · simp [hubs, high, deg_hub]
      · simp [hubs, high, deg_non hn2]
        omega
    have card_high : (high n k).card = 3 * n := by
      unfold high
      rw [card_image_of_injective]
      · rw [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.mul_comm]
      · intro p q h
        simp only [Prod.mk.injEq, Sum.inl.injEq] at h
        exact Prod.ext h.1 h.2
    have joint : ∀ s : Fin n → Bool, Joint (Gs (k := k) s) := by
      intro s
      refine ⟨conn hn2 hk1 s, by rw [hubs_eq s, card_high], ?_, ?_⟩
      · rintro ⟨i, c | ⟨b, j⟩⟩ hx
        · exfalso; apply hx; rw [hubs_eq s]; simp [high]
        · exact deg_non hn2 s i b j
      · rintro ⟨i, c | ⟨b, j⟩⟩ ⟨i', c' | ⟨b', j'⟩⟩ h
        · exact absurd h (adj_hh _ _ _ _ _)
        · rw [hubs_eq s]; simp [high]
        · rw [hubs_eq s]; simp [high]
        · exact absurd h (adj_nn _ _ _ _ _)
    have cardV : Fintype.card (V n k) = n * (3 + 3 * k) := by
      simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
    have card_joint : 2 ^ n ≤ (sample (@Joint n k)).card := by
      have := card_le_card_of_injOn (s := (univ : Finset (Fin n → Bool)))
        (t := sample (@Joint n k)) (fun s => Gs (k := k) s)
        (by intro s _; simp [sample, joint s]) (by intro s _ s' _ h; exact gs_inj hn2 hk1 h)
      simpa using this
    have card_pres : 2 ^ n ≤ (sample (@Prescribed n k)).card := by
      have := card_le_card_of_injOn (s := (univ : Finset (Fin n → Bool)))
        (t := sample (@Prescribed n k)) (fun s => Gs (k := k) s)
        (by intro s _; simp [sample, Prescribed, joint s, hubs_eq s])
        (by intro s _ s' _ h; exact gs_inj hn2 hk1 h)
      simpa using this
    have two_pos : 0 < 2 ^ n := pow_pos (by norm_num) n
    refine ⟨card_joint, ?_, card_pres, ?_, ?_⟩
    · apply prob_one _ _ (lt_of_lt_of_le two_pos card_joint)
      intro G hG
      obtain ⟨_, hcard, _, hbip⟩ := hG
      refine ⟨?_, frag_one G (hubs G) ?_⟩
      · rw [hcard, cardV]; ring
      · intro x y hxy hx
        by_contra hy
        exact hx ((hbip x y hxy).mpr hy)
    · rw [card_high, cardV]; ring
    · apply prob_one _ _ (lt_of_lt_of_le two_pos card_pres)
      intro G hG
      obtain ⟨⟨_, _, _, hbip⟩, hh⟩ := hG
      rw [← hh]
      apply frag_one G (hubs G)
      intro x y hxy hx
      by_contra hy
      exact hx ((hbip x y hxy).mpr hy)
  · intro r hr n
    have hn : n = r * (r * r) := rfl
    clear_value n
    have hq0 : 0 < r * r := by positivity
    have hn2 : 2 ≤ n := by rw [hn]; nlinarith
    have loc : ∀ s : Fin n → Bool, LocalCubic r (Gs (k := 1) s) := by
      intro s
      refine ⟨conn hn2 le_rfl s, ?_, ?_⟩
      · rintro ⟨i, a | ⟨b, j⟩⟩
        · exact (deg_hub s i a).trans (by norm_num)
        · exact deg_non hn2 s i b j
      · rintro ⟨i, a | ⟨b, j⟩⟩ ⟨i', a' | ⟨b', j'⟩⟩ h
        · exact absurd h (adj_hh _ _ _ _ _)
        · rw [adj_hn] at h
          exact loc_step r (by omega) i i' (by rw [h]; exact tgt_cases s i a b' j')
        · rw [adj_nh] at h
          have := loc_step r (by omega) i' i (by rw [h]; exact tgt_cases s i' a' b j)
          dsimp only
          omega
        · exact absurd h (adj_nn _ _ _ _ _)
    have card_loc : 2 ^ n ≤ (sample (@LocalCubic r n)).card := by
      have := card_le_card_of_injOn (s := (univ : Finset (Fin n → Bool)))
        (t := sample (@LocalCubic r n)) (fun s => Gs (k := 1) s)
        (by intro s _; simp [sample, loc s]) (by intro s _ s' _ h; exact gs_inj hn2 le_rfl h)
      simpa using this
    have two_pos : 0 < 2 ^ n := pow_pos (by norm_num) n
    have hSmem : ∀ y : V n 1,
        y ∈ (univ.filter (fun i : Fin n => i.val % (r * r) < r)) ×ˢ (univ : Finset (Layer 1)) ↔
          y.1.val % (r * r) < r := by
      intro y; simp
    refine ⟨card_loc, (univ.filter (fun i : Fin n => i.val % (r * r) < r)) ×ˢ
      (univ : Finset (Layer 1)), ?_, ?_⟩
    · rw [card_product, card_univ]
      have hA : (univ.filter (fun i : Fin n => i.val % (r * r) < r)).card ≤ r * r := by
        have : (univ.filter (fun i : Fin n => i.val % (r * r) < r)).card ≤
            ((range r) ×ˢ (range r)).card := by
          apply card_le_card_of_injOn (fun i : Fin n => (i.val / (r * r), i.val % (r * r)))
          · intro i hi
            simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hi
            simp only [mem_coe, mem_product, mem_range]
            refine ⟨?_, hi⟩
            rw [Nat.div_lt_iff_lt_mul hq0]
            exact lt_of_lt_of_le i.isLt hn.le
          · intro i _ i' _ h
            simp only [Prod.mk.injEq] at h
            apply Fin.ext
            have e1 := Nat.div_add_mod i.val (r * r)
            have e2 := Nat.div_add_mod i'.val (r * r)
            rw [h.1, h.2] at e1
            omega
        simpa using this
      have hV : Fintype.card (V n 1) = n * 6 := by
        simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
      have hL : Fintype.card (Layer 1) = 6 := by
        simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
      rw [hV, hL]
      calc r * ((univ.filter (fun i : Fin n => i.val % (r * r) < r)).card * 6)
          ≤ r * ((r * r) * 6) := Nat.mul_le_mul_left r (Nat.mul_le_mul_right 6 hA)
        _ = n * 6 := by rw [hn]; ring
    · apply prob_one _ _ (lt_of_lt_of_le two_pos card_loc)
      intro G hG x hx
      have blk : ∀ a b : V n 1, G.Adj a b →
          a ∉ (univ.filter (fun i : Fin n => i.val % (r * r) < r)) ×ˢ (univ : Finset (Layer 1)) →
          b ∉ (univ.filter (fun i : Fin n => i.val % (r * r) < r)) ×ˢ (univ : Finset (Layer 1)) →
          b.1.val / (r * r) = a.1.val / (r * r) := by
        intro a b hab ha hb
        rw [hSmem] at ha hb
        simp only [not_lt] at ha hb
        have hl := hG.2.2 a b hab
        have := a.1.isLt
        have := b.1.isLt
        have := Nat.mod_le a.1.val (r * r)
        have := Nat.mod_le b.1.val (r * r)
        rcases hl with ⟨h1, h2⟩ | h | h
        · exact block_eq (r * r) r a.1.val b.1.val hq0 ha hb h1 h2
        · omega
        · omega
      have key : ∀ y, Survives G ((univ.filter (fun i : Fin n => i.val % (r * r) < r)) ×ˢ
          (univ : Finset (Layer 1))) x y → y.1.val / (r * r) = x.1.val / (r * r) := by
        intro y h
        unfold Survives at h
        induction h with
        | refl => rfl
        | tail _ hbc ih => exact (blk _ _ hbc.1 hbc.2.1 hbc.2.2).trans ih
      calc _ ≤ (univ.filter (fun y : V n 1 => y.1.val / (r * r) = x.1.val / (r * r))).card := by
            apply card_le_card
            intro y hy
            simp only [mem_filter, mem_univ, true_and] at hy ⊢
            exact key y hy
        _ ≤ (r * r) * 6 := block_card (r * r) _ hq0
        _ = 6 * (r * r) := by ring
  · intro X _ G D m S hc hD hF
    exact part3 X G D m S hc hD hF
