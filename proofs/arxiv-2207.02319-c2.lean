import OMAStatements.S_arxiv_2207_02319_c2
import Mathlib

namespace Meander
open Filter Topology OMA.S_arxiv_2207_02319_c2

/-! ### LIS and LDS -/

open scoped Classical in
noncomputable def maxc {N : ℕ} (P : Finset (Fin N) → Prop) : ℕ := (Finset.univ.filter P).sup Finset.card

lemma le_maxc {N : ℕ} {P : Finset (Fin N) → Prop} {s : Finset (Fin N)} (h : P s) : s.card ≤ maxc P := by
  classical
  unfold maxc
  have h1 : s ∈ Finset.univ.filter P := Finset.mem_filter.2 ⟨Finset.mem_univ s, h⟩
  convert Finset.le_sup (f := Finset.card) h1

lemma exists_maxc {N : ℕ} {P : Finset (Fin N) → Prop} {s0 : Finset (Fin N)} (h0 : P s0) :
    ∃ s, P s ∧ s.card = maxc P := by
  classical
  obtain ⟨s, hs, h⟩ := Finset.exists_mem_eq_sup (Finset.univ.filter P)
    ⟨s0, Finset.mem_filter.2 ⟨Finset.mem_univ s0, h0⟩⟩ Finset.card
  refine ⟨s, (Finset.mem_filter.1 hs).2, ?_⟩
  unfold maxc
  convert h.symm

lemma LIS_eq {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    LIS σ = maxc fun s : Finset (Fin N) => StrictMonoOn σ (s : Set (Fin N)) := by
  unfold LIS maxc; congr!

lemma LDS_eq {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    LDS σ = maxc fun s : Finset (Fin N) => StrictAntiOn σ (s : Set (Fin N)) := by
  unfold LDS maxc; congr!

lemma card_le_LIS {N : ℕ} {σ : Equiv.Perm (Fin N)} {s : Finset (Fin N)}
    (h : StrictMonoOn σ (s : Set (Fin N))) : s.card ≤ LIS σ :=
  LIS_eq σ ▸ le_maxc (P := fun s : Finset (Fin N) => StrictMonoOn σ (s : Set (Fin N))) h

lemma card_le_LDS {N : ℕ} {σ : Equiv.Perm (Fin N)} {s : Finset (Fin N)}
    (h : StrictAntiOn σ (s : Set (Fin N))) : s.card ≤ LDS σ :=
  LDS_eq σ ▸ le_maxc (P := fun s : Finset (Fin N) => StrictAntiOn σ (s : Set (Fin N))) h

lemma exists_LIS {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    ∃ s : Finset (Fin N), StrictMonoOn σ (s : Set (Fin N)) ∧ s.card = LIS σ :=
  LIS_eq σ ▸ exists_maxc (P := fun s : Finset (Fin N) => StrictMonoOn σ (s : Set (Fin N))) (s0 := ∅)
    (fun a ha => absurd ha (by simp))

lemma exists_LDS {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    ∃ s : Finset (Fin N), StrictAntiOn σ (s : Set (Fin N)) ∧ s.card = LDS σ :=
  LDS_eq σ ▸ exists_maxc (P := fun s : Finset (Fin N) => StrictAntiOn σ (s : Set (Fin N))) (s0 := ∅)
    (fun a ha => absurd ha (by simp))

lemma add_le {N : ℕ} (σ : Equiv.Perm (Fin N)) : LIS σ + LDS σ ≤ N + 1 := by
  classical
  obtain ⟨s, hs, hsc⟩ := exists_LIS σ
  obtain ⟨t, ht, htc⟩ := exists_LDS σ
  have h1 : (s ∩ t).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    rw [Finset.mem_inter] at ha hb
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact lt_asymm (hs ha.1 hb.1 h) (ht ha.2 hb.2 h)
    · exact lt_asymm (hs hb.1 ha.1 h) (ht hb.2 ha.2 h)
  have h2 := Finset.card_union_add_card_inter s t
  have h3 := Finset.card_le_univ (s ∪ t)
  rw [Fintype.card_fin] at h3
  omega

def EP {N : ℕ} (R : Fin N → Fin N → Prop) (i : Fin N) (s : Finset (Fin N)) : Prop :=
  i ∈ s ∧ (∀ a ∈ s, a ≤ i) ∧ ∀ a ∈ s, ∀ b ∈ s, a < b → R a b

lemma EP_single {N : ℕ} (R : Fin N → Fin N → Prop) (i : Fin N) : EP R i {i} := by simp [EP]

noncomputable def endInc {N : ℕ} (R : Fin N → Fin N → Prop) (i : Fin N) : ℕ := maxc (EP R i)

lemma endInc_step {N : ℕ} {R : Fin N → Fin N → Prop} (htr : ∀ a b c, R a b → R b c → R a c)
    {i j : Fin N} (hij : i < j) (h : R i j) : endInc R i < endInc R j := by
  classical
  obtain ⟨s, ⟨h1, h2, h3⟩, hc⟩ := exists_maxc (EP_single R i)
  have hj : j ∉ s := fun hj => absurd (h2 j hj) (not_le.2 hij)
  have hmem : EP R j (insert j s) := by
    refine ⟨Finset.mem_insert_self _ _, ?_, ?_⟩
    · intro a ha
      rcases Finset.mem_insert.1 ha with ha' | ha'
      · exact ha'.le
      · exact (h2 a ha').trans hij.le
    · intro a ha b hb hab
      rcases Finset.mem_insert.1 ha with ha' | ha'
      · rcases Finset.mem_insert.1 hb with hb' | hb'
        · exact absurd hab (by rw [ha', hb']; exact lt_irrefl _)
        · exact absurd (hab.trans_le (h2 b hb')) (by rw [ha']; exact not_lt.2 hij.le)
      · rcases Finset.mem_insert.1 hb with hb' | hb'
        · rw [hb']
          rcases eq_or_lt_of_le (h2 a ha') with h' | h'
          · rw [h']; exact h
          · exact htr _ _ _ (h3 a ha' i h1 h') h
        · exact h3 a ha' b hb' hab
  have h5 := le_maxc hmem
  rw [Finset.card_insert_of_notMem hj] at h5
  unfold endInc
  rw [← hc]; exact h5

lemma endInc_pos {N : ℕ} (R : Fin N → Fin N → Prop) (i : Fin N) : 1 ≤ endInc R i := by
  have := le_maxc (EP_single R i)
  rwa [Finset.card_singleton] at this

lemma erdos_szekeres {N : ℕ} (σ : Equiv.Perm (Fin N)) : N ≤ LIS σ * LDS σ := by
  classical
  let f : Fin N → ℕ × ℕ := fun i => (endInc (fun a b => σ a < σ b) i, endInc (fun a b => σ b < σ a) i)
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have key : ∀ i j : Fin N, i < j → f i ≠ f j := by
      intro i j hlt he
      rcases lt_or_gt_of_ne (fun h => hlt.ne (σ.injective h) : σ i ≠ σ j) with h | h
      · exact (endInc_step (R := fun a b => σ a < σ b) (fun _ _ _ h1 h2 => h1.trans h2) hlt h).ne
          (congrArg Prod.fst he)
      · exact (endInc_step (R := fun a b => σ b < σ a) (fun _ _ _ h1 h2 => h2.trans h1) hlt h).ne
          (congrArg Prod.snd he)
    rcases lt_or_gt_of_ne hne with h | h
    · exact key i j h hij
    · exact key j i h hij.symm
  have hsub : Finset.univ.image f ⊆ Finset.Icc 1 (LIS σ) ×ˢ Finset.Icc 1 (LDS σ) := by
    intro p hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hp
    simp only [Finset.mem_product, Finset.mem_Icc, f]
    refine ⟨⟨endInc_pos _ _, ?_⟩, ⟨endInc_pos _ _, ?_⟩⟩
    · obtain ⟨s, hs, hc⟩ := exists_maxc (EP_single (fun a b => σ a < σ b) i)
      unfold endInc; rw [← hc]
      exact card_le_LIS fun a ha b hb hab => hs.2.2 a ha b hb hab
    · obtain ⟨s, hs, hc⟩ := exists_maxc (EP_single (fun a b => σ b < σ a) i)
      unfold endInc; rw [← hc]
      exact card_le_LDS fun a ha b hb hab => hs.2.2 a ha b hb hab
  have := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj] at this
  simpa using this

/-! ### the reflection -/

def rr (n : ℕ) (i : Fin (2 * n)) : Fin (2 * n) :=
  ⟨if i.val = 0 then 0 else 2 * n - i.val, by have := i.2; split_ifs <;> omega⟩

lemma rr_rr (n : ℕ) (i : Fin (2 * n)) : rr n (rr n i) = i := by
  have := i.2
  ext; simp only [rr]; split_ifs <;> omega

def refl (n : ℕ) : Equiv.Perm (Fin (2 * n)) := ⟨rr n, rr n, rr_rr n, rr_rr n⟩

lemma refl_val (n : ℕ) (i : Fin (2 * n)) : (refl n i).val = if i.val = 0 then 0 else 2 * n - i.val := rfl

lemma refl_refl (n : ℕ) (i : Fin (2 * n)) : refl n (refl n i) = i := rr_rr n i

lemma nc_refl {n : ℕ} {arc : Fin (2 * n) → ℕ} (h : NonCrossing arc) : NonCrossing (fun i => arc (refl n i)) := by
  intro a b c d hab hbc hcd h1 h2
  have := d.2
  rw [Fin.lt_def] at hab hbc hcd
  by_cases ha : a.val = 0
  · refine h (refl n a) (refl n d) (refl n c) (refl n b) ?_ ?_ ?_ h1 h2.symm <;>
    · rw [Fin.lt_def]; simp only [refl_val]; split_ifs <;> omega
  · refine h (refl n d) (refl n c) (refl n b) (refl n a) ?_ ?_ ?_ h2.symm h1.symm <;>
    · rw [Fin.lt_def]; simp only [refl_val]; split_ifs <;> omega

def psi (n : ℕ) (σ : Equiv.Perm (Fin (2 * n))) : Equiv.Perm (Fin (2 * n)) := (refl n).trans σ

lemma psi_apply (n : ℕ) (σ : Equiv.Perm (Fin (2 * n))) (i) : psi n σ i = σ (refl n i) := rfl

lemma psi_psi (n : ℕ) (σ : Equiv.Perm (Fin (2 * n))) : psi n (psi n σ) = σ := by
  ext i; simp [psi_apply, refl_refl]

lemma psi_mem {n : ℕ} {σ : Equiv.Perm (Fin (2 * n))} (h : IsMeandric n σ) : IsMeandric n (psi n σ) := by
  refine ⟨fun i hi => ?_, nc_refl h.2.1, nc_refl h.2.2⟩
  rw [psi_apply]
  exact h.1 _ (by rw [refl_val, if_pos hi])

lemma mem_mea {n : ℕ} {σ : Equiv.Perm (Fin (2 * n))} : σ ∈ meandric n ↔ IsMeandric n σ := by
  simp [meandric]

lemma LIS_psi {n : ℕ} (hn : 1 ≤ n) {σ : Equiv.Perm (Fin (2 * n))} (h : IsMeandric n σ) :
    LIS (psi n σ) = LDS σ + 1 := by
  classical
  let z : Fin (2 * n) := ⟨0, by omega⟩
  have hz0 : (σ z).val = 0 := h.1 z rfl
  have hrz : refl n z = z := by ext; simp [refl_val, z]
  have hanti : ∀ a b : Fin (2 * n), a ≠ z → b ≠ z → a < b → refl n b < refl n a := by
    intro a b ha hb hab
    have := b.2
    rw [Fin.lt_def] at hab ⊢
    have ha' : a.val ≠ 0 := fun h => ha (Fin.ext h)
    have hb' : b.val ≠ 0 := fun h => hb (Fin.ext h)
    simp only [refl_val, if_neg ha', if_neg hb']; omega
  have hrne : ∀ a, a ≠ z → refl n a ≠ z := fun a ha h' => ha (by rw [← refl_refl n a, h', hrz])
  apply le_antisymm
  · obtain ⟨s, hs, hc⟩ := exists_LIS (psi n σ)
    have h1 : ((s.erase z).image (refl n)).card ≤ LDS σ := by
      refine card_le_LDS ?_
      intro a ha b hb hab
      obtain ⟨a', ha', rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 ha)
      obtain ⟨b', hb', rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hb)
      have hlt : b' < a' := by
        have := hanti _ _ (hrne _ (Finset.ne_of_mem_erase ha')) (hrne _ (Finset.ne_of_mem_erase hb')) hab
        rwa [refl_refl, refl_refl] at this
      exact hs (Finset.mem_of_mem_erase hb') (Finset.mem_of_mem_erase ha') hlt
    rw [Finset.card_image_of_injective _ (refl n).injective] at h1
    have h2 := Finset.pred_card_le_card_erase (s := s) (a := z)
    omega
  · obtain ⟨t, ht, hc, hzt⟩ : ∃ t : Finset (Fin (2 * n)), StrictAntiOn σ (t : Set _) ∧ t.card = LDS σ ∧ z ∉ t := by
      obtain ⟨t, ht, hc⟩ := exists_LDS σ
      by_cases hzt : z ∈ t
      · have h1 : t = {z} := by
          refine Finset.eq_singleton_iff_unique_mem.2 ⟨hzt, fun a ha => ?_⟩
          by_contra hne
          have hlt : z < a := by
            rw [Fin.lt_def]; have : a.val ≠ 0 := fun h => hne (Fin.ext h)
            show 0 < a.val; omega
          have := ht hzt ha hlt
          rw [Fin.lt_def, hz0] at this; omega
        refine ⟨{⟨1, by omega⟩}, by simp, by rw [← hc, h1]; simp, ?_⟩
        rw [Finset.mem_singleton]; intro h'; exact absurd (congrArg Fin.val h') (by simp [z])
      · exact ⟨t, ht, hc, hzt⟩
    have hz' : z ∉ t.image (refl n) := by
      intro h'
      obtain ⟨a, ha, he⟩ := Finset.mem_image.1 h'
      exact hrne a (fun h => hzt (h ▸ ha)) he
    have h1 : (insert z (t.image (refl n))).card ≤ LIS (psi n σ) := by
      refine card_le_LIS ?_
      intro a ha b hb hab
      rw [psi_apply, psi_apply]
      rcases Finset.mem_insert.1 (Finset.mem_coe.1 hb) with rfl | hb
      · exact absurd hab (by rw [Fin.lt_def]; simp [z])
      obtain ⟨b', hb', rfl⟩ := Finset.mem_image.1 hb
      have hbz : b' ≠ z := fun h => hzt (h ▸ hb')
      rcases Finset.mem_insert.1 (Finset.mem_coe.1 ha) with rfl | ha
      · rw [hrz, refl_refl, Fin.lt_def, hz0]
        have : (σ b').val ≠ 0 := fun h' => hbz (σ.injective (Fin.ext (by rw [h', hz0])))
        omega
      · obtain ⟨a', ha', rfl⟩ := Finset.mem_image.1 ha
        have haz : a' ≠ z := fun h => hzt (h ▸ ha')
        rw [refl_refl, refl_refl]
        have := hanti _ _ (hrne _ haz) (hrne _ hbz) hab
        rw [refl_refl, refl_refl] at this
        exact ht hb' ha' this
    rw [Finset.card_insert_of_notMem hz', Finset.card_image_of_injective _ (refl n).injective] at h1
    omega

lemma id_mem (n : ℕ) : IsMeandric n 1 := by
  refine ⟨fun i hi => hi, ?_, ?_⟩
  · intro a b c d hab hbc hcd h1 h2
    rw [Fin.lt_def] at *
    simp only [Equiv.Perm.one_apply] at h1 h2
    omega
  · intro a b c d hab hbc hcd h1 h2
    have := d.2
    rw [Fin.lt_def] at *
    simp only [Equiv.Perm.one_apply] at h1 h2
    have e : ∀ x : ℕ, x < 2 * n → (x + 1) % (2 * n) = if x + 1 = 2 * n then 0 else x + 1 := by
      intro x hx; split_ifs with h
      · rw [h, Nat.mod_self]
      · exact Nat.mod_eq_of_lt (by omega)
    rw [e _ a.2, e _ c.2] at h1
    rw [e _ b.2, e _ d.2] at h2
    split_ifs at h1 h2 <;> omega

lemma prob_psi {n : ℕ} (A B : Equiv.Perm (Fin (2 * n)) → Prop)
    (h : ∀ σ, IsMeandric n σ → (A (psi n σ) ↔ B σ)) : prob n A = prob n B := by
  classical
  unfold prob
  congr 2
  refine Finset.card_bij' (fun σ _ => psi n σ) (fun σ _ => psi n σ) ?_ ?_ (fun σ _ => psi_psi n σ)
    (fun σ _ => psi_psi n σ)
  · intro σ hσ
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hσ
    rw [mem_mea] at h1
    refine Finset.mem_filter.2 ⟨mem_mea.2 (psi_mem h1), ?_⟩
    rw [← h _ (psi_mem h1), psi_psi]; exact h2
  · intro σ hσ
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hσ
    rw [mem_mea] at h1
    exact Finset.mem_filter.2 ⟨mem_mea.2 (psi_mem h1), (h _ h1).2 h2⟩

lemma prob_nonneg (n : ℕ) (A : Equiv.Perm (Fin (2 * n)) → Prop) : 0 ≤ prob n A := by
  unfold prob; positivity

lemma prob_mono {n : ℕ} {A B : Equiv.Perm (Fin (2 * n)) → Prop} (h : ∀ σ, A σ → B σ) :
    prob n A ≤ prob n B := by
  classical
  unfold prob
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact_mod_cast Finset.card_le_card fun σ hσ =>
    Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hσ).1, h _ (Finset.mem_filter.1 hσ).2⟩

end Meander

open Meander OMA.S_arxiv_2207_02319_c2 Filter Topology in
theorem OMA.solution : type_of% @OMA.S_arxiv_2207_02319_c2.main := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · intro n k hn
    exact prob_psi _ _ fun σ hσ => by rw [LIS_psi hn hσ]
  · intro h ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (h ε hε)
      (Eventually.of_forall fun n => prob_nonneg _ _) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    rw [prob_psi (fun σ => ε < (LIS σ : ℝ) / n) (fun σ => ε < ((LDS σ + 1 : ℕ) : ℝ) / n)
      (fun σ hσ => by rw [LIS_psi hn hσ])]
    refine prob_mono fun σ hσ => hσ.trans_le ?_
    push_cast; gcongr; linarith
  · intro h ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (h (ε / 2) (by positivity))
      (Eventually.of_forall fun n => prob_nonneg _ _) ?_
    filter_upwards [eventually_ge_atTop 1, tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2 / ε))]
      with n hn hn2
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    rw [prob_psi (fun σ => ε < (LIS σ : ℝ) / n) (fun σ => ε < ((LDS σ + 1 : ℕ) : ℝ) / n)
      (fun σ hσ => by rw [LIS_psi hn hσ])]
    refine prob_mono fun σ hσ => ?_
    rw [lt_div_iff₀ hn'] at hσ ⊢
    rw [div_le_iff₀ hε] at hn2
    push_cast at hσ
    linarith
  · intro n hn
    have hpos : (0:ℝ) < (meandric n).card := by
      exact_mod_cast Finset.card_pos.2 ⟨1, mem_mea.2 (id_mem n)⟩
    have hsum : ∑ σ ∈ meandric n, (LIS σ : ℝ) = ∑ σ ∈ meandric n, ((LDS σ : ℝ) + 1) := by
      refine Finset.sum_bij' (fun σ _ => psi n σ) (fun σ _ => psi n σ) ?_ ?_ (fun σ _ => psi_psi n σ)
        (fun σ _ => psi_psi n σ) ?_
      · intro σ hσ; exact mem_mea.2 (psi_mem (mem_mea.1 hσ))
      · intro σ hσ; exact mem_mea.2 (psi_mem (mem_mea.1 hσ))
      · intro σ hσ
        have := LIS_psi hn (psi_mem (mem_mea.1 hσ))
        rw [psi_psi] at this
        rw [this]; push_cast; rfl
    have h2 : 2 * ∑ σ ∈ meandric n, (LIS σ : ℝ) = ∑ σ ∈ meandric n, ((LIS σ : ℝ) + LDS σ + 1) := by
      rw [two_mul]; nth_rewrite 2 [hsum]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun σ _ => by ring
    unfold expect
    constructor
    · rw [le_div_iff₀ hpos]
      have : ∑ σ ∈ meandric n, (2 * Real.sqrt (2 * n) + 1) ≤ ∑ σ ∈ meandric n, ((LIS σ : ℝ) + LDS σ + 1) := by
        refine Finset.sum_le_sum fun σ _ => ?_
        have h3 : ((2 * n : ℕ) : ℝ) ≤ (LIS σ : ℝ) * LDS σ := by exact_mod_cast erdos_szekeres σ
        push_cast at h3
        have h4 : 2 * Real.sqrt (2 * n) ≤ (LIS σ : ℝ) + LDS σ := by
          refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
          rw [mul_pow, Real.sq_sqrt (by positivity)]
          nlinarith [sq_nonneg ((LIS σ : ℝ) - LDS σ)]
        linarith
      rw [Finset.sum_const, nsmul_eq_mul, ← h2] at this
      linarith
    · rw [div_le_iff₀ hpos]
      have : ∑ σ ∈ meandric n, ((LIS σ : ℝ) + LDS σ + 1) ≤ ∑ σ ∈ meandric n, (2 * (n:ℝ) + 2) := by
        refine Finset.sum_le_sum fun σ _ => ?_
        have h3 : (LIS σ : ℝ) + LDS σ ≤ ((2 * n : ℕ) : ℝ) + 1 := by exact_mod_cast add_le σ
        push_cast at h3; linarith
      rw [Finset.sum_const, nsmul_eq_mul, ← h2] at this
      linarith
