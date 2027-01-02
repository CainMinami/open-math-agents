import OMAStatements.S_arxiv_2603_07808_c2
import Mathlib

namespace P260307808
open OMA.S_arxiv_2603_07808_c2 Finset

lemma two (a : ZMod 2) : a + a = 0 := CharTwo.add_self_eq_zero a

lemma symm_sum {V : Type} [Fintype V] [DecidableEq V] (S : V → V → ZMod 2)
    (h : ∀ u v, S u v = S v u) (h0 : ∀ u, S u u = 0) : ∑ u, ∑ v, S u v = 0 := by
  rw [← Finset.sum_product']
  refine Finset.sum_involution (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
  · rintro ⟨u, v⟩ -
    simp only
    rw [h u v]; exact two _
  · rintro ⟨u, v⟩ - h1 h2
    simp only [Prod.mk.injEq] at h2 h1
    rw [h2.1] at h1
    exact h1 (h0 _)
  · intro _ _; simp
  · intro _ _; rfl

section
variable {V : Type} [Fintype V] [LinearOrder V] [Nonempty V]

noncomputable def m (s : Finset V) : V := if h : s.Nonempty then s.min' h else Classical.arbitrary V

/-- `v` lies below all of `τ`. -/
def L (v : V) (τ : Finset V) : Prop := ∀ t ∈ τ, v < t
instance (v : V) (τ : Finset V) : Decidable (L v τ) := inferInstanceAs (Decidable (∀ t ∈ τ, v < t))

lemma m_mem {s : Finset V} (h : s.Nonempty) : m s ∈ s := by
  unfold m; rw [dif_pos h]; exact s.min'_mem h
lemma m_le {s : Finset V} {v : V} (h : v ∈ s) : m s ≤ v := by
  unfold m; rw [dif_pos ⟨v, h⟩]; exact s.min'_le v h
lemma L_not {v : V} {τ : Finset V} (h : L v τ) : v ∉ τ := fun h' => lt_irrefl _ (h v h')
lemma m_ins {v : V} {τ : Finset V} (h : L v τ) : m (insert v τ) = v := by
  apply le_antisymm (m_le (mem_insert_self _ _))
  rcases mem_insert.1 (m_mem (insert_nonempty v τ)) with h' | h'
  · exact h'.ge
  · exact (h _ h').le
lemma L_m {s : Finset V} : L (m s) (s.erase (m s)) := fun t ht =>
  lt_of_le_of_ne (m_le (mem_of_mem_erase ht)) (ne_of_mem_erase ht).symm
lemma L_iff {v : V} {τ : Finset V} (h : τ.Nonempty) : L v τ ↔ v < m τ :=
  ⟨fun h' => h' _ (m_mem h), fun h' _ ht => h'.trans_le (m_le ht)⟩

/-- Iterated cup product of `x` on a simplex. -/
noncomputable def W (x : V → V → ZMod 2) : ℕ → Finset V → ZMod 2
  | 0, _ => 1
  | n + 1, σ => x (m σ) (m (σ.erase (m σ))) * W x n (σ.erase (m σ))

lemma W_ins (x : V → V → ZMod 2) (n : ℕ) {v : V} {τ : Finset V} (h : L v τ) :
    W x (n + 1) (insert v τ) = x v (m τ) * W x n τ := by
  rw [W, m_ins h, erase_insert (L_not h)]

lemma W_cocycle (x : V → V → ZMod 2) : ∀ (n : ℕ) (σ : Finset V), σ.card = n + 2 →
    (∀ a ∈ σ, ∀ b ∈ σ, ∀ c ∈ σ, x a b + x b c = x a c) → ∑ v ∈ σ, W x n (σ.erase v) = 0 := by
  intro n
  induction n with
  | zero =>
    intro σ h _
    simp only [W, sum_const, h]
    decide
  | succ n ih =>
    intro σ h hx
    obtain ⟨a, τ, haτ, rfl⟩ : ∃ a τ, L a τ ∧ σ = insert a τ :=
      ⟨m σ, σ.erase (m σ), L_m, (insert_erase (m_mem (card_pos.1 (by omega)))).symm⟩
    have hτ : τ.card = n + 2 := by rw [card_insert_of_notMem (L_not haτ)] at h; omega
    obtain ⟨b, ρ, hbρ, rfl⟩ : ∃ a ρ, L a ρ ∧ τ = insert a ρ :=
      ⟨m τ, τ.erase (m τ), L_m, (insert_erase (m_mem (card_pos.1 (by omega)))).symm⟩
    have hρ : ρ.card = n + 1 := by rw [card_insert_of_notMem (L_not hbρ)] at hτ; omega
    have hρn : ρ.Nonempty := card_pos.1 (by omega)
    have hab : a < b := haτ b (mem_insert_self _ _)
    have haρ : L a ρ := fun t ht => haτ t (mem_insert_of_mem ht)
    have h1 := ih _ hτ (fun p hp q hq r hr =>
      hx p (mem_insert_of_mem hp) q (mem_insert_of_mem hq) r (mem_insert_of_mem hr))
    rw [sum_insert (L_not hbρ), erase_insert (L_not hbρ)] at h1
    rw [sum_insert (L_not haτ), sum_insert (L_not hbρ), erase_insert (L_not haτ)]
    have e1 : (insert a (insert b ρ)).erase b = insert a ρ := by
      ext t; simp only [mem_erase, mem_insert]
      constructor
      · tauto
      · rintro (rfl | h)
        · exact ⟨hab.ne, Or.inl rfl⟩
        · exact ⟨(hbρ t h).ne', Or.inr (Or.inr h)⟩
    have e2 : ∀ r ∈ ρ, W x (n + 1) ((insert a (insert b ρ)).erase r) =
        x a b * W x n ((insert b ρ).erase r) := by
      intro r hr
      rw [erase_insert_of_ne (haρ r hr).ne, W_ins]
      · congr 2
        rw [erase_insert_of_ne (hbρ r hr).ne]
        exact m_ins fun t ht => hbρ t (mem_of_mem_erase ht)
      · exact fun t ht => haτ t (mem_of_mem_erase ht)
    rw [e1, sum_congr rfl e2, ← mul_sum, W_ins x n hbρ, W_ins x n haρ]
    have hmρ := m_mem hρn
    have hc := hx a (by simp) b (by simp) (m ρ) (by simp [hmρ])
    rw [← hc]
    have h2 : ∑ r ∈ ρ, W x n ((insert b ρ).erase r) = W x n ρ := by
      have := two (W x n ρ)
      linear_combination h1 - this
    rw [h2]
    linear_combination two (x b (m ρ) * W x n ρ) + two (x a b * W x n ρ)

lemma re1 (g : Finset V → ZMod 2) : ∑ σ with σ.Nonempty, g σ =
    ∑ τ, ∑ v, if L v τ then g (insert v τ) else 0 := by
  rw [← Finset.sum_product', ← Finset.sum_filter (fun p : Finset V × V => L p.2 p.1) (fun p => g (insert p.2 p.1))]
  refine Finset.sum_bij' (fun σ _ => (σ.erase (m σ), m σ)) (fun p _ => insert p.2 p.1) ?_ ?_ ?_ ?_ ?_
  · intro σ _; simpa using L_m
  · intro p _; simp
  · intro σ h; exact insert_erase (m_mem (by simpa using h))
  · rintro ⟨τ, v⟩ h
    have h' : L v τ := by simpa using h
    simp only [m_ins h', erase_insert (L_not h')]
  · intro σ h; simp only; rw [insert_erase (m_mem (by simpa using h))]

lemma re2 (g : V → Finset V → ZMod 2) : ∑ σ : Finset V, ∑ v ∈ σ, g v (σ.erase v) =
    ∑ τ, ∑ v, if v ∉ τ then g v τ else 0 := by
  rw [← Finset.sum_product', ← Finset.sum_filter (fun p : Finset V × V => p.2 ∉ p.1) (fun p => g p.2 p.1),
    Finset.sum_sigma']
  refine Finset.sum_bij' (fun p _ => (p.1.erase p.2, p.2)) (fun p _ => ⟨insert p.2 p.1, p.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨σ, v⟩ _; simp
  · rintro ⟨τ, v⟩ _; simp
  · rintro ⟨σ, v⟩ h
    have h' : v ∈ σ := by simpa using h
    simp only [insert_erase h']
  · rintro ⟨τ, v⟩ h
    have h' : v ∉ τ := by simpa using h
    simp only [erase_insert h']
  · rintro ⟨σ, v⟩ _; rfl

/-- Cap product of a chain of `(n+1)`-simplices with a one-cochain. -/
noncomputable def cap (n : ℕ) (z : Finset V → ZMod 2) (y : V → V → ZMod 2) (τ : Finset V) : ZMod 2 :=
  if τ.card = n + 1 then ∑ v, if L v τ then z (insert v τ) * y v (m τ) else 0 else 0

variable {K : Finset V → Prop} {x : V → V → ZMod 2}

lemma cap_cycle (n : ℕ) (z : Finset V → ZMod 2) (y : V → V → ZMod 2)
    (hz : ∀ σ, z σ ≠ 0 → K σ ∧ σ.card = n + 2)
    (hy : ∀ σ, K σ → ∀ a ∈ σ, ∀ b ∈ σ, ∀ c ∈ σ, y a b + y b c = y a c)
    (hc : ∀ τ : Finset V, τ.card = n + 1 → ∑ v, z (insert v τ) = 0)
    (ρ : Finset V) (hρ : ρ.card = n) (hn : 1 ≤ n) : ∑ u, cap n z y (insert u ρ) = 0 := by
  have hne : ρ.Nonempty := card_pos.1 (by omega)
  have z0 : ∀ σ : Finset V, σ.card ≠ n + 2 → z σ = 0 := fun σ h => by
    by_contra h'; exact h (hz σ h').2
  let T : V → V → ZMod 2 := fun u v =>
    if u ∉ ρ ∧ L v (insert u ρ) then z (insert v (insert u ρ)) * y v (m (insert u ρ)) else 0
  let T' : V → V → ZMod 2 := fun u v => if L v ρ then z (insert u (insert v ρ)) * y v (m ρ) else 0
  have e1 : ∑ u, cap n z y (insert u ρ) = ∑ u, ∑ v, T u v := by
    refine sum_congr rfl fun u _ => ?_
    by_cases hu : u ∈ ρ
    · simp [T, hu, cap, insert_eq_of_mem hu, hρ]
    · simp only [cap, card_insert_of_notMem hu, hρ, if_true, T, hu, not_false_eq_true, true_and]
  have e2 : ∑ u, ∑ v, T' u v = 0 := by
    rw [sum_comm]
    refine sum_eq_zero fun v _ => ?_
    by_cases hv : L v ρ
    · simp only [T', if_pos hv]
      rw [← sum_mul, hc _ (by rw [card_insert_of_notMem (L_not hv), hρ]), zero_mul]
    · simp [T', hv]
  have e3 : ∑ u, ∑ v, (T u v + T' u v) = 0 := by
    have hS : ∀ u v, v < u → T u v + T' u v = T v u + T' v u := by
      intro u v hvu
      by_cases hv : L v ρ
      · have hvu' : L v (insert u ρ) := fun t ht => by
          rcases mem_insert.1 ht with rfl | h
          · exact hvu
          · exact hv t h
        by_cases hu : L u ρ
        · have hu' : ¬ L u (insert v ρ) := fun h => absurd (h v (by simp)) (not_lt.2 hvu.le)
          simp only [T, T', L_not hu, hvu', hv, hu, hu', m_ins hu, if_true, if_false, and_false,
            not_false_eq_true, and_self, zero_add]
          rw [Finset.insert_comm v u ρ]
          by_cases h0 : z (insert u (insert v ρ)) = 0
          · simp [h0]
          · have hK := (hz _ h0).1
            have := hy _ hK v (by simp) u (by simp) (m ρ) (by simp [m_mem hne])
            rw [← this]
            linear_combination two (z (insert u (insert v ρ)) * y v u)
        · have hu' : ¬ L u (insert v ρ) := fun h => hu fun t ht => h t (mem_insert_of_mem ht)
          simp only [T, T', hvu', hv, hu, hu', if_true, if_false, and_false, and_true, add_zero]
          by_cases huρ : u ∈ ρ
          · have : z (insert u (insert v ρ)) = 0 := z0 _ (by
              rw [insert_eq_of_mem (mem_insert_of_mem huρ), card_insert_of_notMem (L_not hv)]; omega)
            rw [this, zero_mul]; simp [huρ]
          · have hm : m (insert u ρ) = m ρ := by
              have h1 : m ρ < u := by
                rw [L_iff hne, not_lt] at hu
                exact lt_of_le_of_ne hu fun h => huρ (h ▸ m_mem hne)
              apply le_antisymm (m_le (mem_insert_of_mem (m_mem hne)))
              rcases mem_insert.1 (m_mem (insert_nonempty u ρ)) with h | h
              · rw [h]; exact h1.le
              · exact m_le h
            simp only [huρ, not_false_eq_true, if_true, hm]
            rw [Finset.insert_comm v u ρ]; exact two _
      · have hu : ¬ L u ρ := fun h => hv fun t ht => hvu.trans (h t ht)
        have hv' : ¬ L v (insert u ρ) := fun h => hv fun t ht => h t (mem_insert_of_mem ht)
        have hu' : ¬ L u (insert v ρ) := fun h => hu fun t ht => h t (mem_insert_of_mem ht)
        simp [T, T', hu, hv, hu', hv']
    refine symm_sum _ (fun u v => ?_) (fun u => ?_)
    · rcases lt_trichotomy u v with h | h | h
      · exact (hS v u h).symm
      · rw [h]
      · exact hS u v h
    · have h1 : ¬ L u (insert u ρ) := fun h => lt_irrefl _ (h u (by simp))
      simp only [T, T', h1, and_false, if_false, zero_add, insert_idem]
      split_ifs with h
      · rw [z0 _ (by rw [card_insert_of_notMem (L_not h)]; omega), zero_mul]
      · rfl
  rw [e1]
  simp only [sum_add_distrib] at e3
  rwa [e2, add_zero] at e3

lemma cap_pair (n : ℕ) (z : Finset V → ZMod 2) (f : V → ZMod 2)
    (hz : ∀ σ, z σ ≠ 0 → K σ ∧ σ.card = n + 2)
    (hx : ∀ σ, K σ → ∀ a ∈ σ, ∀ b ∈ σ, ∀ c ∈ σ, x a b + x b c = x a c)
    (hc : ∀ τ : Finset V, τ.card = n + 1 → ∑ v, z (insert v τ) = 0) :
    ∑ τ, cap n z (fun a b => x a b + (f a + f b)) τ * W x n τ = ∑ σ, z σ * W x (n + 1) σ := by
  have z0 : ∀ σ : Finset V, σ.card ≠ n + 2 → z σ = 0 := fun σ h => by
    by_contra h'; exact h (hz σ h').2
  have nn : ∀ g : Finset V → ZMod 2, (∀ σ, z σ = 0 → g σ = 0) →
      ∑ σ, g σ = ∑ σ with σ.Nonempty, g σ := by
    intro g hg
    rw [sum_filter]
    refine sum_congr rfl fun σ _ => ?_
    split_ifs with h
    · rfl
    · refine hg σ (z0 σ ?_)
      rw [not_nonempty_iff_eq_empty.1 h]; simp
  have key : ∑ σ, z σ * ((f (m σ) + f (m (σ.erase (m σ)))) * W x n (σ.erase (m σ))) = 0 := by
    have h1 : ∑ σ : Finset V, ∑ v ∈ σ, z (insert v (σ.erase v)) * (f (m (σ.erase v)) * W x n (σ.erase v)) = 0 := by
      rw [re2 (fun v τ => z (insert v τ) * (f (m τ) * W x n τ))]
      refine sum_eq_zero fun τ _ => ?_
      by_cases hτ : τ.card = n + 1
      · have : ∀ v, (if v ∉ τ then z (insert v τ) * (f (m τ) * W x n τ) else 0) =
            z (insert v τ) * (f (m τ) * W x n τ) := by
          intro v
          split_ifs with h
          · rw [insert_eq_of_mem h, z0 τ (by omega), zero_mul]
          · rfl
        rw [sum_congr rfl fun v _ => this v, ← sum_mul, hc τ hτ, zero_mul]
      · refine sum_eq_zero fun v _ => ?_
        split_ifs with h
        · rfl
        · rw [z0 _ (by rw [card_insert_of_notMem h]; omega), zero_mul]
    rw [← h1]
    refine sum_congr rfl fun σ _ => ?_
    by_cases h0 : z σ = 0
    · rw [h0, zero_mul]
      refine (sum_eq_zero fun v hv => ?_).symm
      rw [insert_erase hv, h0, zero_mul]
    · obtain ⟨hK, hcard⟩ := hz σ h0
      have hmem : m σ ∈ σ := m_mem (card_pos.1 (by omega))
      have hW := W_cocycle x n σ hcard (hx σ hK)
      rw [← add_sum_erase _ _ hmem] at hW ⊢
      have : ∀ v ∈ σ.erase (m σ), z (insert v (σ.erase v)) * (f (m (σ.erase v)) * W x n (σ.erase v)) =
          z σ * f (m σ) * W x n (σ.erase v) := by
        intro v hv
        have hne := ne_of_mem_erase hv
        have hm : m (σ.erase v) = m σ := by
          apply le_antisymm (m_le (mem_erase.2 ⟨hne.symm, hmem⟩))
          exact m_le (mem_of_mem_erase (m_mem ⟨m σ, mem_erase.2 ⟨hne.symm, hmem⟩⟩))
        rw [insert_erase (mem_of_mem_erase hv), hm, mul_assoc]
      rw [sum_congr rfl this, ← mul_sum, insert_erase hmem]
      linear_combination (-(z σ * f (m σ))) * hW + two (z σ * f (m σ) * W x n (σ.erase (m σ)))
  have lhs : ∑ τ, cap n z (fun a b => x a b + (f a + f b)) τ * W x n τ =
      ∑ σ, z σ * ((x (m σ) (m (σ.erase (m σ))) + (f (m σ) + f (m (σ.erase (m σ))))) * W x n (σ.erase (m σ))) := by
    rw [nn (fun σ => z σ * ((x (m σ) (m (σ.erase (m σ))) + (f (m σ) + f (m (σ.erase (m σ))))) *
      W x n (σ.erase (m σ)))) (fun σ h => by simp [h]), re1]
    refine sum_congr rfl fun τ _ => ?_
    unfold cap
    split_ifs with hτ
    · rw [sum_mul]
      refine sum_congr rfl fun v _ => ?_
      split_ifs with h
      · rw [m_ins h, erase_insert (L_not h)]; ring
      · rw [zero_mul]
    · rw [zero_mul]
      refine (sum_eq_zero fun v _ => ?_).symm
      split_ifs with h
      · rw [z0 _ (by rw [card_insert_of_notMem (L_not h)]; omega), zero_mul]
      · rfl
  rw [lhs, ← add_zero (∑ σ, z σ * W x (n + 1) σ), ← key, ← sum_add_distrib]
  refine sum_congr rfl fun σ _ => ?_
  rw [W]; ring

/-- Capping once for each block of the vertex order leaves a simplex beyond all blocks. -/
lemma blocks (r : V → ℕ) (hr : ∀ a b : V, a < b → r a ≤ r b)
    (hdown : ∀ σ τ : Finset V, K σ → τ ⊆ σ → K τ)
    (hx : ∀ σ, K σ → ∀ a ∈ σ, ∀ b ∈ σ, ∀ c ∈ σ, x a b + x b c = x a c) :
    ∀ (k n j : ℕ) (z : Finset V → ZMod 2), k ≤ n →
    (∀ σ, z σ ≠ 0 → K σ ∧ σ.card = n + 1 ∧ ∀ v ∈ σ, j ≤ r v) →
    (1 ≤ n → ∀ τ : Finset V, τ.card = n → ∑ v, z (insert v τ) = 0) →
    ∑ σ, z σ * W x n σ ≠ 0 →
    (∀ i, j ≤ i → i < j + k → ∃ f : V → ZMod 2, ∀ a b, r a = i → r b = i → K {a, b} → x a b = f a + f b) →
    ∃ σ, K σ ∧ σ.card = n - k + 1 ∧ ∀ v ∈ σ, j + k ≤ r v := by
  intro k
  induction k with
  | zero =>
    intro n j z _ hz _ h1 _
    obtain ⟨σ, -, hσ⟩ := exists_ne_zero_of_sum_ne_zero h1
    exact ⟨σ, by simpa using hz σ (left_ne_zero_of_mul hσ)⟩
  | succ k ih =>
    intro n j z hkn hz hc h1 hf
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    obtain ⟨f, hf0⟩ := hf j le_rfl (by omega)
    have hz' : ∀ σ, z σ ≠ 0 → K σ ∧ σ.card = n + 2 := fun σ h => ⟨(hz σ h).1, (hz σ h).2.1⟩
    have hc' := hc (by omega)
    have hpair := cap_pair (x := x) n z f hz' hx hc'
    have hxf : ∀ σ, K σ → ∀ a ∈ σ, ∀ b ∈ σ, ∀ c ∈ σ,
        (fun a b => x a b + (f a + f b)) a b + (fun a b => x a b + (f a + f b)) b c =
        (fun a b => x a b + (f a + f b)) a c := by
      intro σ h a ha b hb c hc
      simp only
      rw [← hx σ h a ha b hb c hc]
      linear_combination two (f b)
    obtain ⟨σ, h2, h3, h4⟩ := ih n (j + 1) (cap n z (fun a b => x a b + (f a + f b))) (by omega)
      (by
        intro τ hτ
        unfold cap at hτ
        split_ifs at hτ with hcard
        · obtain ⟨v, -, hv⟩ := exists_ne_zero_of_sum_ne_zero hτ
          split_ifs at hv with hL
          · obtain ⟨h5, h6, h7⟩ := hz _ (left_ne_zero_of_mul hv)
            refine ⟨hdown _ _ h5 (subset_insert _ _), hcard, fun t ht => ?_⟩
            by_contra hlt
            have hne : τ.Nonempty := ⟨t, ht⟩
            have e1 := h7 t (mem_insert_of_mem ht)
            have e2 := h7 v (mem_insert_self _ _)
            have e3 := h7 (m τ) (mem_insert_of_mem (m_mem hne))
            have e4 := hr v (m τ) (hL _ (m_mem hne))
            have e5 : r (m τ) ≤ r t := by
              rcases (m_le ht).lt_or_eq with h | h
              · exact hr _ _ h
              · rw [h]
            apply right_ne_zero_of_mul hv
            simp only
            rw [hf0 v (m τ) (by omega) (by omega) (hdown _ _ h5 (by
              intro s hs
              rcases mem_insert.1 hs with rfl | h
              · exact mem_insert_self _ _
              · rw [mem_singleton.1 h]; exact mem_insert_of_mem (m_mem hne)))]
            exact two _
          · exact absurd rfl hv
        · exact absurd rfl hτ)
      (fun hn τ hτ => cap_cycle n z _ hz' hxf hc' τ hτ hn)
      (by rw [hpair]; exact h1)
      (fun i h h' => hf i (by omega) (by omega))
    exact ⟨σ, h2, by omega, fun v hv => by have := h4 v hv; omega⟩

lemma W_sort (x : V → V → ZMod 2) : ∀ (n : ℕ) (σ : Finset V), σ.card = n + 1 →
    W x n σ = if (σ.sort (fun a b => a ≤ b)).IsChain (fun a b => x a b = 1) then 1 else 0 := by
  intro n
  induction n with
  | zero =>
    intro σ h
    obtain ⟨a, rfl⟩ := card_eq_one.1 h
    simp [W]
  | succ n ih =>
    intro σ h
    obtain ⟨a, τ, haτ, rfl⟩ : ∃ a τ, L a τ ∧ σ = insert a τ :=
      ⟨m σ, σ.erase (m σ), L_m, (insert_erase (m_mem (card_pos.1 (by omega)))).symm⟩
    have hτ : τ.card = n + 1 := by rw [card_insert_of_notMem (L_not haτ)] at h; omega
    obtain ⟨b, ρ, hbρ, rfl⟩ : ∃ a ρ, L a ρ ∧ τ = insert a ρ :=
      ⟨m τ, τ.erase (m τ), L_m, (insert_erase (m_mem (card_pos.1 (by omega)))).symm⟩
    rw [W_ins x n haτ, ih _ hτ, m_ins hbρ,
      sort_insert (fun a b => a ≤ b) (fun t ht => (haτ t ht).le) (L_not haτ),
      sort_insert (fun a b => a ≤ b) (fun t ht => (hbρ t ht).le) (L_not hbρ)]
    have : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
    rcases this (x a b) with h | h <;> simp [h, List.isChain_cons_cons]

end

/-- One ordering of the vertices, blocks first. -/
lemma one_order {V : Type} [Fintype V] (o : LinearOrder V) (d : ℕ) (F : Finset (Finset V))
    (x : V → V → ZMod 2) (hd : 1 ≤ d) (hF : IsCycle F d) (hx : IsCocycle F x) (ho : CupPowerOdd o F x)
    (r : V → ℕ) (hr : ∀ a b : V, o.lt a b → r a ≤ r b) (k : ℕ) (hk : k ≤ d)
    (hb : ∀ i < k, ∃ σ ∈ F, ∀ v, r v = i → v ∈ σ) :
    ∃ σ : Finset V, (∃ φ ∈ F, σ ⊆ φ) ∧ σ.card = d + 1 - k ∧ ∀ v ∈ σ, k ≤ r v := by
  classical
  letI := o
  have hne : Nonempty V := by
    have : 0 < {σ : Finset V | σ ∈ F ∧ (σ.sort (fun a b => o.le a b)).IsChain (fun a b => x a b = 1)}.ncard :=
      ho.pos
    obtain ⟨σ, hσ, -⟩ := (Set.ncard_pos (Set.toFinite _)).1 this
    obtain ⟨v, -⟩ := card_pos.1 (by rw [hF.1 σ hσ]; omega)
    exact ⟨v⟩
  have hnat : ∀ P : Finset V → Prop, [DecidablePred P] →
      (({σ : Finset V | σ ∈ F ∧ P σ}.ncard : ℕ) : ZMod 2) = ∑ σ ∈ F, if P σ then 1 else 0 := by
    intro P _
    have : {σ : Finset V | σ ∈ F ∧ P σ} = ((F.filter P : Finset (Finset V)) : Set (Finset V)) := by
      ext; simp
    rw [this, Set.ncard_coe_finset, card_filter]; push_cast; rfl
  have hxK : ∀ σ : Finset V, (∃ φ ∈ F, σ ⊆ φ) → ∀ a ∈ σ, ∀ b ∈ σ, ∀ c ∈ σ, x a b + x b c = x a c := by
    rintro σ ⟨φ, hφ, hs⟩ a ha b hb c hc
    exact hx φ hφ a (hs ha) b (hs hb) c (hs hc)
  obtain ⟨σ, h1, h2, h3⟩ := blocks (K := fun σ => ∃ φ ∈ F, σ ⊆ φ) (x := x) r hr
    (fun σ τ ⟨φ, h, h'⟩ hs => ⟨φ, h, hs.trans h'⟩) hxK k d 0 (fun σ => if σ ∈ F then 1 else 0) hk
    (fun σ h => by
      have : σ ∈ F := by by_contra h'; simp [h'] at h
      exact ⟨⟨σ, this, Subset.refl _⟩, hF.1 σ this, fun _ _ => Nat.zero_le _⟩)
    (fun _ τ hτ => by
      have h := (ZMod.natCast_eq_zero_iff_even).2 (hF.2 τ hτ)
      rw [hnat] at h
      refine Eq.trans ?_ h
      rw [← sum_filter, ← sum_filter]
      have h0 : ∀ v, insert v τ ∈ F → v ∉ τ := fun v h hv => by
        have := hF.1 _ h; rw [insert_eq_of_mem hv] at this; omega
      refine sum_bij (fun v _ => insert v τ) ?_ ?_ ?_ ?_
      · intro v hv; simp only [mem_filter, mem_univ, true_and] at hv ⊢
        exact ⟨hv, subset_insert _ _⟩
      · intro v hv w hw h
        simp only [mem_filter, mem_univ, true_and] at hv hw
        have : v ∈ insert w τ := h ▸ mem_insert_self _ _
        exact (mem_insert.1 this).resolve_right (h0 v hv)
      · intro σ hσ
        rw [mem_filter] at hσ
        obtain ⟨v, hv⟩ := card_eq_one.1 (show (σ \ τ).card = 1 by
          rw [card_sdiff_of_subset hσ.2, hF.1 σ hσ.1]; omega)
        have : insert v τ = σ := by
          rw [insert_eq, ← hv, sdiff_union_of_subset hσ.2]
        exact ⟨v, by simpa [this] using hσ.1, this⟩
      · intros; rfl)
    (by
      have h := (ZMod.natCast_eq_one_iff_odd).2 ho
      rw [hnat] at h
      have e : ∑ σ : Finset V, (if σ ∈ F then (1 : ZMod 2) else 0) * W x d σ = 1 := by
        refine Eq.trans ?_ h
        simp only [ite_mul, one_mul, zero_mul]
        rw [Finset.sum_ite_mem, univ_inter]
        refine sum_congr rfl fun σ hσ => ?_
        rw [W_sort x d σ (hF.1 σ hσ)]
      rw [e]; exact one_ne_zero)
    (fun i _ hi => by
      obtain ⟨σ, hσ, hi'⟩ := hb i (by omega)
      by_cases hv : ∃ a0, r a0 = i
      · obtain ⟨a0, ha0⟩ := hv
        refine ⟨fun a => x a0 a, fun a b ha hb _ => ?_⟩
        show x a b = x a0 a + x a0 b
        rw [← hx σ hσ a0 (hi' _ ha0) a (hi' _ ha) b (hi' _ hb), ← add_assoc, two, zero_add]
      · exact ⟨fun _ => 0, fun a b ha => absurd ⟨a, ha⟩ hv⟩)
  exact ⟨σ, h1, by omega, fun v hv => by simpa using h3 v hv⟩

lemma bound {V : Type} [Fintype V] (d : ℕ) (F : Finset (Finset V))
    (x : V → V → ZMod 2) (hd : 1 ≤ d) (hF : IsCycle F d) (hx : IsCocycle F x)
    (ho : ∀ o, CupPowerOdd o F x) : (d + 1) * (d + 2) / 2 ≤ Fintype.card V := by
  classical
  have main : ∀ k ≤ d + 1, ∃ r : V → ℕ, (∀ v, r v ≤ k) ∧
      ∀ i < k, (∃ σ ∈ F, ∀ v, r v = i → v ∈ σ) ∧ (univ.filter fun v => r v = i).card = d + 1 - i := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨fun _ => 0, fun _ => le_rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
    | succ k ih =>
      intro hk
      obtain ⟨r, hr, hb⟩ := ih (by omega)
      let g : V → ℕ ×ₗ Fin (Fintype.card V) := fun v => toLex (r v, Fintype.equivFin V v)
      have hg : Function.Injective g := fun a b h => by
        have := congrArg (fun p => (ofLex p).2) h
        exact (Fintype.equivFin V).injective this
      let o : LinearOrder V := LinearOrder.lift' g hg
      have hlt : ∀ a b : V, o.lt a b → r a ≤ r b := by
        intro a b h
        have h' : g a < g b := h
        rcases Prod.Lex.lt_iff.1 h' with h | h
        · exact h.le
        · exact h.1.le
      obtain ⟨σ, ⟨φ, hφ, hs⟩, h2, h3⟩ := one_order o d F x hd hF hx (ho o) r hlt k (by omega)
        (fun i hi => (hb i hi).1)
      refine ⟨fun v => if r v < k then r v else if v ∈ σ then k else k + 1, fun v => ?_, fun i hi => ?_⟩
      · have := hr v
        dsimp only
        split_ifs <;> omega
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
        · have e : ∀ v, (if r v < k then r v else if v ∈ σ then k else k + 1) = i ↔ r v = i := by
            intro v; split_ifs <;> omega
          simp only [e]
          exact hb i h
        · have e : ∀ v, (if r v < i then r v else if v ∈ σ then i else i + 1) = i ↔ v ∈ σ := by
            intro v
            by_cases hv : v ∈ σ
            · have := h3 v hv
              simp [hv, not_lt.2 this]
            · simp only [hv, if_false, iff_false]
              split_ifs <;> omega
          simp only [e]
          exact ⟨⟨φ, hφ, fun v hv => hs hv⟩, by rw [filter_mem_eq_inter, univ_inter, h2]⟩
  obtain ⟨r, -, hb⟩ := main (d + 1) le_rfl
  have h1 : ∑ i ∈ range (d + 1), (univ.filter fun v => r v = i).card ≤ Fintype.card V := by
    rw [← card_biUnion]
    · exact card_le_univ _
    · intro i _ j _ hij
      exact disjoint_left.2 fun v hv hw => hij (by simp at hv hw; omega)
  rw [sum_congr rfl fun i hi => (hb i (mem_range.1 hi)).2] at h1
  have h2 : ∀ n : ℕ, ∑ i ∈ range n, (n - i) = n * (n + 1) / 2 := by
    intro n
    have h3 := sum_range_reflect (fun i => i + 1) n
    have h4 : ∑ i ∈ range n, (n - i) = ∑ i ∈ range n, (n - 1 - i + 1) :=
      sum_congr rfl fun i hi => by have := mem_range.1 hi; omega
    rw [h4, h3]
    have h5 := sum_range_succ' (fun i => i) n
    have h6 := Finset.sum_range_id (n + 1)
    simp only [add_zero] at h5
    rw [← h5, h6, Nat.add_sub_cancel, mul_comm]
  rwa [h2 (d + 1)] at h1

end P260307808

theorem OMA.solution : type_of% @OMA.S_arxiv_2603_07808_c2.main :=
  ⟨fun _ _ d F x hd hF hx ho => P260307808.bound d F x hd hF hx ho,
    fun _ _ F x hF hx ho => P260307808.bound 5 F x (by norm_num) hF hx ho⟩
